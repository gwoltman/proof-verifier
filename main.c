/*----------------------------------------------------------------------
| Copyright 2020 Mersenne Research, Inc.  All rights reserved
|
| This program verifies a PRP proof.
+---------------------------------------------------------------------*/

static const char JUNK[]="Copyright 2020 Mersenne Research, Inc. All rights reserved";

#include "fcntl.h"
#include "io.h"
#include "malloc.h"
#include "math.h"
#include "stdlib.h"
#include "stdio.h"
#include "time.h"
#include "gmp.h"
#include "common.h"
#include "gwnum.h"
#include "exponentiate.c"
#include "proof_hash.c"

// Read a residue from the proof file
void readResidue (
	gwhandle *gwdata,
	FILE	*fd,
	int	header_size,		/* Size of the proof file header */
	int	residue_number,		/* From 0 to N.  Residue 0 is the final residue, the rest are middle residues. */
	gwnum	x,			/* Returned residue as a gwnum */
	mpz_t	*mpz_res)		/* Returned residue as a GMP mpz_t */
{
	int	i, residue_size;
	uint32_t *array;		/* Array to contain the binary value */
	uint32_t arraylen;		/* Size of the array */

// BUGs - what do we do about errors writing proof residues?  Try again? Abort proof, delete file? Set flag saying no more PRP Proof work allowed?
// Is their a way to check available disk space before the PRP test begins?  Should we pre-allocate the disk space?
// hash or checksum residues?  

	// Allocate an array for binary value
	residue_size = divide_rounding_up ((int) ceil(gwdata->bit_length), 8);
	arraylen = divide_rounding_up (residue_size, 4);
	array = (uint32_t *) malloc (arraylen * sizeof(uint32_t));
	if (array == NULL) goto err2;

	// Read the residue
	if (fseek (fd, (int64_t) residue_number * (int64_t) residue_size + header_size, SEEK_SET) < 0) goto err1;
	array[arraylen-1] = 0;
	if (fread (array, 1, residue_size, fd) != residue_size) goto err1;

	// Convert from an array of bytes (LSB to MSB) to an array of uint32_t
	for (i = 0; i < (int) arraylen; i++) {
		uint32_t val;
		val = ((unsigned char *)&array[i])[3];
		val = (val << 8) + ((unsigned char *)&array[i])[2];
		val = (val << 8) + ((unsigned char *)&array[i])[1];
		val = (val << 8) + ((unsigned char *)&array[i])[0];
		array[i] = val;
	}

	// Convert binary to mpz
	if (mpz_res != NULL) {
		mpz_init (*mpz_res);
		mpz_import (*mpz_res, arraylen, -1, sizeof (array[0]), 0, 0, array);
	}
	
	// Convert binary to gwnum
	binarytogw (gwdata, array, arraylen, x);
	free (array);
	return;

	// BUG print error messages
err1:	free (array);
err2:	return;
}

// Generate next prime > 32 bits, < 49 bits
uint64_t nextprime48 (uint64_t r) {
	mpz_t	a;
	r = r & 0xFFFFFFFFFFFFULL;	// 48 bits
	if (r < 0x100000000ULL) r = r | 0x100000000ULL;
	r = r | 1;
	mpz_init (a);
	mpz_set_d (a, (double) r);
	mpz_nextprime (a, a);
	r = (uint64_t) mpz_get_d (a);
	mpz_clear (a);
	return (r);
}

// Mihai's explanation for how a proof verification works:
//	The verifier obtains the proof consisting of:
//		{kbnc, N, topK, B, M[0 .. N-1]}
//		(i.e.: the number k*b^n+c, the proof power N, the upper bound of the proof topK,
//		"B" the final residue at iteration topK, and a vector of middles containing N middles)
//	The verifier sets:
//		A0 = 3 (the PRP base), B0 = B
//		rootHash = hash(B)
//		And iteratively computes:
//		h0 = hash(rootH, M0)
//		A1 = A0^h0 * M0, B1 = M0^h0 * B0
//		h1 = hash(h0, M1)
//		A2 = A1^h1 * M1, B2 = M1^h1 * B1
//	And continues thus for the full set of middles, obtaining A[N] and B[N].
//	At this point, topK/(2^N) PRP iterations on A[N] should match B[N].  That is:
//		A[N] ^ (2 ^ (topK/(2^N))) == B[N]
//	If this equality holds, the proof is valid, otherwise it isn't.
//
// However, Pavel Atnashev enhanced the process by:
//		1) set r=random number
//		2) compute A[N]^r, B[N]^r
//		3) save hash(B[N]^r)
//		4) send to any random user the value x=A[N]^r and task them with computing x^(2^(topK/2^N))
//		5) user returns the hash of the result which must match our saved hash
//
// One final step, we must insure the original tester did not misreport a PRP as a composite.
// Assume the iteration that checks for a Fermat-PRP 3^((k*b^n+c)-1) is 1.  Run the PRP test
// forward to iteration topK.  If the result matches B, then the user PRP test result was misreported.

int main (int argc, char** argv)
{
	FILE	*fd;
	int	header_size, version, i, power, prp_base, hashlen, excess_squarings, isPRP, retcode;
	uint64_t topK, h, r;
	hash256_t rooth, *prevh, thish;
	gwhandle gwdata;
	gwnum	A, B, M;
	hash256_t hashA, hashB;
	mpz_t	mpz_known_factors, mpz_B;
	char	number[2048];
	double k; unsigned long b; unsigned long n; signed long c;	// k*b^n+c inputs to gwsetup

// Open the PRP proof file and parse the header

	if (argc <= 1) goto noarg;
	fd = fopen (argv[1], "rb");

	fscanf (fd, "PRP PROOF\n");
	if (fscanf (fd, "VERSION=%d\n", &version) != 1 || version != 1) {
		printf ("Error getting version number from proof header\n");
		goto end;
	}
	if (fscanf (fd, "HASHSIZE=%d\n", &hashlen) != 1 || hashlen < 32 || hashlen > 64) {
		printf ("Error getting hash size from proof header\n");
		goto end;
	}
	if (fscanf (fd, "POWER=%d\n", &power) != 1 || power <= 0 || power >= 16) {
		printf ("Error getting power from proof header\n");
		goto end;
	}
	if (fscanf (fd, "BASE=%d\n", &prp_base) != 1) prp_base = 3;		// BASE is an optional prime95-only construct
	if (fscanf (fd, "NUMBER=%2047s\n", number) != 1) {
		printf ("Error getting number from proof header\n");
		goto end;
	}
	header_size = ftell (fd);

// Parse the number.  Handle various number formats:
//	Mn
//	[k*]2^n+c
//	([k*]2^n+c)
// Followed by 0 or more "/factor"

	if (sscanf (number, "M%ld", &n) == 1) { k = 1.0; b = 2; c = -1; }
	else if (sscanf (number, "2^%ld%ld", &n, &c) == 2) { k = 1.0; b = 2; }
	else if (sscanf (number, "(2^%ld%ld)", &n, &c) == 2) { k = 1.0; b = 2; }
	else if (sscanf (number, "%lf*2^%ld%ld", &k, &n, &c) == 3) { b = 2; }
	else if (sscanf (number, "(%lf*2^%ld%ld)", &k, &n, &c) == 3) { b = 2; }
	else {
		printf ("Error parsing number: %s\n", number);
		goto end;
	}

	mpz_init_set_ui (mpz_known_factors, 1);
	for (char *p = strchr (number, '/'); p != NULL; p = strchr (p+1, '/')) {
		mpz_t	mpz_factor;
//		char	factor[2048];
//		sscanf (p, "/%2047s[0-9]", %factor);
		mpz_init_set_str (mpz_factor, p+1, 10);
		mpz_mul (mpz_known_factors, mpz_known_factors, mpz_factor);
		mpz_clear (mpz_factor);
	}

	topK = round_up_to_multiple_of (n, 1 << power);
	
// Init the gwnum library

	gwinit (&gwdata);
	gwset_safety_margin (&gwdata, 0.1);	// Just to be safe, allow 0.1 fewer bits per word
	retcode = gwsetup(&gwdata, k, b, n, c);
	if (retcode) goto init_failed;
	gwsetnormroutine (&gwdata, 0, 1, 0);	// Error checking on

	printf ("Certifying proof for %s.  Proof power = %d, TopK = %d, hash length = %d\n", number, power, (int) topK, hashlen);

	{
		char	buf[256];
		gwfft_description(&gwdata, buf);
		printf("Using %s\n", buf);
	}

	A = gwalloc (&gwdata);
	if (A == NULL) goto oom;

// See if this is the residue one would get for a positive PRP test
// The comments below show how we derive the PRP residue we are looking for.
// We start with a Fermat PRP test where we residue is one and change to
// a Gerbicz / proof generating test where the exponent end in many zero bits.
//
// Test of a Mersenne number: 2^n-1
// Fermat PRP test is 3 ^ ((2^n - 1) - 1)		PRP residue: 1
// Instead calc 3 ^ (2^n - 1)				PRP residue: 3
// Instead calc 3 ^ (2^n)				PRP residue: 9
// Instead calc 3 ^ (2^(n + x))				PRP residue: 9 ^ (2^x)	where x is round_up_to_multiple_of(n,2^proof_power)-n
//
// Test of k * 2^n + c
// Fermat PRP test is 3 ^ ((k * 2^n + c) - 1)		PRP residue: 1
// Instead calc 3 ^ (k * 2^n + c)			PRP residue: 3
// Instead calc 3 ^ (k * 2^n)				PRP residue: 3 * 3^-c = 3^(1-c)
// Instead calc (3^k) ^ (2^n)				PRP residue: 3^(1-c)
// Instead calc (3^k) ^ (2^(n + x))			PRP residue: (3^(1-c)) ^ (2^x)	where x is round_up_to_multiple_of(n,2^proof_power)-n
//
// Test of (k * 2^n + c) / kf
// Fermat PRP test is 3 ^ ((k * 2^n + c) / kf - 1)	PRP residue: 1
// Instead calc 3 ^ ((k * 2^n + c) / kf)		PRP residue: 3
// Instead calc 3 ^ (k * 2^n + c)			PRP residue: 3^kf
// Instead calc 3 ^ (k * 2^n)				PRP residue: 3^kf * 3^-c = 3^(kf-c)
// Instead calc (3^k) ^ (2^n)				PRP residue: 3^(kf-c)
// Instead calc (3^k) ^ (2^(n + x))			PRP residue: (3^(kf-c)) ^ (2^x)	where x is round_up_to_multiple_of(n,2^proof_power)-n

	// Calculate the excess squarings performed during the original PRP test
	excess_squarings = topK - n;
	printf ("Prover did %d excess squarings\n", excess_squarings);

	// Read the final PRP residue as both a gwnum and an mpz_t
	B = gwalloc (&gwdata);
	if (B == NULL) goto oom;
	readResidue (&gwdata, fd, header_size, 0, B, &mpz_B);

	// We want this to be as fast as possible for Mersenne case.  Create a separate code path even though it is not necessary.
	// We do the first ten squarings using GMP, then switch to gwnum for the remaining squarings
	if (k == 1.0 && b == 2 && n > 4000 && c == -1 && mpz_eq_ui (mpz_known_factors, 1)) {
		mpz_t	mpz_tmp;
		mpz_init_set_ui (mpz_tmp, prp_base); mpz_mul (mpz_tmp, mpz_tmp, mpz_tmp);
		for (i = 0; i < 10 && i < excess_squarings; i++) mpz_mul (mpz_tmp, mpz_tmp, mpz_tmp);

		// Convert the mpz to a gwnum for the remaining squarings
		giant g = popg (&gwdata.gdata, (n >> 5) + 5);
		if (g == NULL) goto oom;
		mpztog (mpz_tmp, g);
		gianttogw (&gwdata, g, A);

		// Do remaining squarings
		for ( ; i < excess_squarings; i++) gwsquare (&gwdata, A);

		// Convert the result back to GMP mpz_t
		retcode = gwtogiant (&gwdata, A, g);
		if (retcode < 0) goto oom;		/* Should not happen */
		gtompz (g, mpz_tmp);

		// Compare the is-a-PRP residue to the result of the PRP test
		isPRP = mpz_eq (mpz_tmp, mpz_B);

		// Cleanup
		pushg (&gwdata.gdata, 1);
		mpz_clear (mpz_tmp);
	}

	// Do the general case here
	else {
		mpz_t	mpz_modulus, mpz_prp_residue;

		// modulus = kbnc / known_factors
		mpz_init_set_d (mpz_modulus, k);
		mpz_mul_2exp (mpz_modulus, mpz_modulus, n);
		mpz_add_si (mpz_modulus, mpz_modulus, c);
		mpz_divexact (mpz_modulus, mpz_modulus, mpz_known_factors);

		// Calc the residue a PRP would generate
		mpz_init_set_ui (mpz_prp_residue, prp_base);
		mpz_sub_si (mpz_known_factors, mpz_known_factors, c);
		mpz_powm (mpz_prp_residue, mpz_prp_residue, mpz_known_factors, mpz_modulus);

		// Now do the squarings
		for (i = 0; i < excess_squarings; i++) {
			mpz_mul (mpz_prp_residue, mpz_prp_residue, mpz_prp_residue);
			mpz_mod (mpz_prp_residue, mpz_prp_residue, mpz_modulus);
		}

		// Compare the is-a-PRP residue to the result of the PRP test
		mpz_mod (mpz_B, mpz_B, mpz_modulus);
		isPRP = mpz_eq (mpz_prp_residue, mpz_B);

		// Cleanup
		mpz_clear (mpz_prp_residue);
		mpz_clear (mpz_modulus);
	}
	mpz_clear (mpz_B);

// Print out our PRP determination

	if (isPRP) printf ("Certifying a positive PRP test\n");
	else printf ("Certifying a negative PRP test\n");

// Allocate more memory

	M = gwalloc (&gwdata);
	if (M == NULL) goto oom;

// Start with A = 3^k, B = final residue, roothash = hash(B)

	dbltogw (&gwdata, (double) prp_base, A);
	exponentiate (&gwdata, A, (uint64_t) k);
	roothash (&gwdata, B, &rooth);
	printf ("Root hash = %s\n", hash_to_string (rooth));

// Iteratively computes:
//	h0 = hash(rootH, M0)
//	A1 = A0^h0 * M0, B1 = M0^h0 * B0
//	h1 = hash(h0, M1)
//	A2 = A1^h1 * M1, B2 = M1^h1 * B1
// Note that since we process one middle residue at a time, we could design a scheme where the client
// sends one residue at a time to the server.  Might make sense in cases where client has trouble uploading
// one big proof file because of a spotty internet connection.

	for (i = 0, prevh = &rooth; i < power; i++, prevh = &thish) {
		readResidue (&gwdata, fd, header_size, i + 1, M, NULL);
		if (i != power - 1) {	// Proof generator only used power-1 hashes
			hash (&gwdata, prevh, M, &thish);
			h = truncate_hash (thish, hashlen);
			printf ("h%d = %" PRIX64 "\n", i, h);
			exponentiate (&gwdata, A, h);
			gwsafemul (&gwdata, M, A);
			exponentiate (&gwdata, M, h);
			gwmul (&gwdata, M, B);
		} else {		// Apply last middle value without a hash
			gwmul (&gwdata, M, A);
			gwfftmul (&gwdata, M, B);
		}
	}

// Select a random exponent, raise A,B to the random power

	{
		struct {
			time_t	timeval;
			clock_t clockval;
			char	random_stack_data[32];
		} seed;
		hash256_t hashSeed;
		time (&seed.timeval);
		seed.clockval = clock ();
		sha3 (&seed, sizeof (seed), &hashSeed, sizeof (hash256_t));
		sha3_hash_and_gwnum (&gwdata, &hashSeed, B, &hashSeed);
		r = truncate_hash (hashSeed, 48);
	}
	r = nextprime48(r);
	printf ("Random exponent = %" PRIu64 "\n", r);
	exponentiate (&gwdata, A, r);
	exponentiate (&gwdata, B, r);

// Check if an error occurred before publishing our A[n]^random and hashB
// In production code, switch to bigger FFT size if round off error was too high

	if (gw_test_for_error (&gwdata)) printf ("Some kind of gwerror happened.\n");
#ifdef NOT_CODED_YET
	if (gw_get_maxerr (&gwdata) > 0.4) goto somewhere;
#endif

// Hash final B value

	sha3_hash_and_gwnum (&gwdata, NULL, B, &hashB);
	printf ("Hash B = %s\n", hash_to_string (hashB));

// Server work complete

	printf ("Server certification cost %d squarings\n", (int) ceil (gwdata.fft_count / 2.0));

// Do the step a random user would be tasked with

//BUG - server would write A to a file here and write the comparison value, hashB, to the database
	for (i = 0; i < (topK >> power); i++) {
		gwsquare (&gwdata, A);
	}
	sha3_hash_and_gwnum (&gwdata, NULL, A, &hashA);
	printf ("Hash A = %s\n", hash_to_string (hashA));

// Check if an error occurred during the simulated user task

	if (gw_test_for_error (&gwdata)) printf ("Some kind of gwerror happened.\n");
	printf ("Max roe during calculations: %g\n", gw_get_maxerr (&gwdata));

// Compare hashes

	if (memcmp (hashA, hashB, sizeof (hash256_t)) == 0) printf ("PROOF CERTIFICATION SUCCESS!\n");
	else printf("FAILED PROOF CERTIFICATION\n");

// End program

	printf ("User certification cost %d squarings\n", (int) (topK >> power));
	return (0);

noarg:	printf ("Proof file name not given\n");
	return (1);
init_failed:
	printf ("gwsetup failed: %d\n", retcode);
	return (1);
oom:	printf ("Out of memory\n");
end:	return (1);
}
