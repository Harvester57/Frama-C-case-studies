/*
 * x509-pki-bridge.c -- Formally verified ISO C99 P-384 / SHA-384 PKI
 * cryptographic bridge between ANSSI x509-parser contexts and the verified
 * NIST P-384 ECDSA and FIPS 180-4 SHA-384 C99 libraries.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero ACSL axioms.
 */
#include "x509-pki-bridge.h"

/*@
  requires \valid_read(in + (0 .. 47));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \forall integer i; 0 <= i < 48 ==> \result.b[i] == in[i];
  ensures bytes48_val(\result) == x509_be_val(in, 48);
*/
static p384_bytes48_t x509_p384_load_bytes48(const u8 *in)
{
	p384_bytes48_t out = { {
		0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
		0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
		0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
		0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
	} };
	u32 i;

	/*@
	  loop invariant 0 <= i <= 48;
	  loop invariant \forall integer k; 0 <= k < i ==> out.b[k] == in[k];
	  loop invariant bytes48_val_prefix(out, i) == x509_be_val(in, i);
	  loop assigns i, out;
	  loop variant 48 - i;
	*/
	for (i = 0U; i < 48U; i++) {
		/*@ ghost p384_bytes48_t prev = out; */
		out.b[i] = in[i];
		/*@ ghost
		  u32 t = 0U;
		  /@
		    loop invariant 0 <= t <= i;
		    loop invariant bytes48_val_prefix(out, t) == bytes48_val_prefix(prev, t);
		    loop assigns t;
		    loop variant i - t;
		  @/
		  while (t < i) {
		    /@ assert out.b[t] == prev.b[t]; @/
		    /@ assert bytes48_val_prefix(out, t + 1) == bytes48_val_prefix(out, t) * 256 + out.b[t]; @/
		    /@ assert bytes48_val_prefix(prev, t + 1) == bytes48_val_prefix(prev, t) * 256 + prev.b[t]; @/
		    t++;
		  }
		*/
		/*@ assert bytes48_val_prefix(out, i) == bytes48_val_prefix(prev, i); */
		/*@ assert bytes48_val_prefix(out, i + 1) == bytes48_val_prefix(out, i) * 256 + out.b[i]; */
		/*@ assert x509_be_val(in, i + 1) == x509_be_val(in, i) * 256 + in[i]; */
	}
	return out;
}

/*@
  requires \valid_read(buf + (0 .. 47));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures (\result == 1) <==> (\forall integer i; 0 <= i < 48 ==> a.b[i] == buf[i]);
  ensures (\result == 1) ==> bytes48_val(a) == x509_be_val(buf, 48);
*/
static int x509_p384_bytes48_eq_buf(p384_bytes48_t a, const u8 *buf)
{
	u32 i;

	/*@
	  loop invariant 0 <= i <= 48;
	  loop invariant \forall integer k; 0 <= k < i ==> a.b[k] == buf[k];
	  loop invariant bytes48_val_prefix(a, i) == x509_be_val(buf, i);
	  loop assigns i;
	  loop variant 48 - i;
	*/
	for (i = 0U; i < 48U; i++) {
		if (a.b[i] != buf[i]) {
			return 0;
		}
		/*@ assert bytes48_val_prefix(a, i + 1) == bytes48_val_prefix(a, i) * 256 + a.b[i]; */
		/*@ assert x509_be_val(buf, i + 1) == x509_be_val(buf, i) * 256 + buf[i]; */
	}
	return 1;
}

/*@
  requires \valid(dst);
  terminates \true;
  exits \false;
  assigns *dst;
  ensures *dst == src;
*/
static void x509_p384_store_point(p384_point_t *dst, p384_point_t src)
{
	*dst = src;
}

typedef struct {
	int ok;
	p384_fe_t fe;
} x509_p384_fe_opt_t;

/*@
  requires \valid_read(in + (0 .. 47));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result.ok == 0 || \result.ok == 1;
  ensures (\result.ok == 1) ==> fe_valid(\result.fe);
  ensures (\result.ok == 1) ==> fe_val(\result.fe) == x509_be_val(in, 48);
  ensures (\result.ok == 1) ==> 0 <= x509_be_val(in, 48) < P384_MOD;
*/
static x509_p384_fe_opt_t x509_p384_parse_canonical_fe_val(const u8 *in)
{
	x509_p384_fe_opt_t res;
	p384_bytes48_t b;
	p384_fe_t fe;
	p384_bytes48_t rt;

	b = x509_p384_load_bytes48(in);
	fe = p384_fe_from_bytes(b);
	rt = p384_fe_to_bytes(fe);
	res.fe = fe;
	if (x509_p384_bytes48_eq_buf(rt, in) != 1) {
		res.ok = 0;
		return res;
	}

	res.ok = 1;
	return res;
}

int x509_p384_parse_canonical_fe(const u8 in[48], p384_fe_t *out)
{
	x509_p384_fe_opt_t opt;

	if ((in == NULL) || (out == NULL)) {
		return -1;
	}

	opt = x509_p384_parse_canonical_fe_val(in);
	if (opt.ok != 1) {
		return -2;
	}

	*out = opt.fe;
	return 0;
}

int x509_p384_parse_der_int_to_sc(const u8 *der, u32 der_len, u32 off, u32 len,
                                  p384_sc_t *out_sc, u8 out_be48[48])
{
	const u8 *p;
	u32 n;
	u32 i;
	p384_bytes48_t b;
	p384_sc_t sc;
	p384_bytes48_t rt;

	if ((der == NULL) || (out_sc == NULL) || (out_be48 == NULL)) {
		return -1;
	}
	if ((off > der_len) || (len > der_len - off) || (len == 0U) || (len > 49U)) {
		return -2;
	}

	p = der + off;
	n = len;

	/* Enforce canonical DER positive sign padding and reject negative values */
	if (n == 49U) {
		if ((p[0] != 0x00U) || ((p[1] & 0x80U) == 0U)) {
			return -3;
		}
		p = p + 1;
		n = 48U;
	} else if ((n > 1U) && (p[0] == 0x00U)) {
		if ((p[1] & 0x80U) == 0U) {
			return -4;
		}
		p = p + 1;
		n = n - 1U;
	} else {
		if ((p[0] & 0x80U) != 0U) {
			return -5;
		}
	}

	/*@
	  loop invariant 0 <= i <= 48;
	  loop assigns i, out_be48[0 .. 47];
	  loop variant 48 - i;
	*/
	for (i = 0U; i < 48U; i++) {
		out_be48[i] = 0U;
	}

	/*@
	  loop invariant 0 <= i <= n;
	  loop assigns i, out_be48[0 .. 47];
	  loop variant n - i;
	*/
	for (i = 0U; i < n; i++) {
		out_be48[48U - n + i] = p[i];
	}

	b = x509_p384_load_bytes48(out_be48);
	sc = p384_sc_from_bytes_mod_n(b);
	rt = p384_sc_to_bytes(sc);
	if (x509_p384_bytes48_eq_buf(rt, out_be48) != 1) {
		return -6;
	}
	if (p384_sc_is_zero(sc) != 0U) {
		return -7;
	}

	*out_sc = sc;
	return 0;
}

int x509_p384_extract_spki_point(const u8 *der, u32 der_len,
                                 const cert_parsing_ctx *ctx,
                                 p384_point_t *out_Q)
{
	u32 x_off;
	u32 x_len;
	u32 y_off;
	u32 y_len;
	u32 pk_start;
	u32 pk_len;
	p384_affine_t aff;

	if ((der == NULL) || (ctx == NULL) || (out_Q == NULL) || (der_len < 97U)) {
		return -1;
	}

	/*@ assert \separated(&ctx->spki_alg, out_Q); */
	/*@ assert \separated(&ctx->spki_alg_params.ecpubkey.curve, out_Q); */
	/*@ assert \separated(&ctx->spki_alg_params.ecpubkey.curve_order_bit_len, out_Q); */
	/*@ assert \separated(&ctx->spki_alg_params.ecpubkey.ecc_raw_x_len, out_Q); */
	/*@ assert \separated(&ctx->spki_alg_params.ecpubkey.ecc_raw_y_len, out_Q); */
	/*@ assert \separated(&ctx->spki_alg_params.ecpubkey.ecc_raw_x_off, out_Q); */
	/*@ assert \separated(&ctx->spki_alg_params.ecpubkey.ecc_raw_y_off, out_Q); */
	/*@ assert \separated(&ctx->spki_pub_key_start, out_Q); */
	/*@ assert \separated(&ctx->spki_pub_key_len, out_Q); */

	if ((ctx->spki_alg != SPKI_ALG_ECPUBKEY) ||
	    (ctx->spki_alg_params.ecpubkey.curve != CURVE_SECP384R1) ||
	    (ctx->spki_alg_params.ecpubkey.curve_order_bit_len != 384U) ||
	    (ctx->spki_alg_params.ecpubkey.compression != 0x04)) {
		return -2;
	}

	x_off = ctx->spki_alg_params.ecpubkey.ecc_raw_x_off;
	x_len = ctx->spki_alg_params.ecpubkey.ecc_raw_x_len;
	y_off = ctx->spki_alg_params.ecpubkey.ecc_raw_y_off;
	y_len = ctx->spki_alg_params.ecpubkey.ecc_raw_y_len;
	pk_start = ctx->spki_pub_key_start;
	pk_len = ctx->spki_pub_key_len;

	if ((x_len != 48U) || (y_len != 48U)) {
		return -3;
	}
	if ((pk_start > der_len) || (pk_len > der_len - pk_start)) {
		return -4;
	}
	if ((x_off <= pk_start) || (x_off > der_len - 96U)) {
		return -5;
	}
	if ((y_off != x_off + 48U) || (y_off + 48U != pk_start + pk_len)) {
		return -6;
	}
	if (der[x_off - 1U] != 0x04U) {
		return -7;
	}

	{
		x509_p384_fe_opt_t ox = x509_p384_parse_canonical_fe_val(der + x_off);
		x509_p384_fe_opt_t oy;
		if (ox.ok != 1) {
			return -8;
		}
		oy = x509_p384_parse_canonical_fe_val(der + y_off);
		if (oy.ok != 1) {
			return -9;
		}
		aff.x = ox.fe;
		aff.y = oy.fe;
	}
	if (p384_ec_is_point_affine(aff) != 1U) {
		return -10;
	}

	{
		p384_point_t Q = p384_ec_projectify(aff);
		x509_p384_store_point(out_Q, Q);
	}
	/*@ assert ctx->spki_alg_params.ecpubkey.ecc_raw_x_off == x_off; */
	/*@ assert ctx->spki_alg_params.ecpubkey.ecc_raw_y_off == y_off; */
	/*@ assert ctx->spki_pub_key_start == pk_start; */
	/*@ assert ctx->spki_pub_key_len == pk_len; */
	return 0;
}

int x509_p384_verify_tbs_sig(const u8 *der, u32 der_len,
                             u32 tbs_start, u32 tbs_len,
                             u32 r_off, u32 r_len,
                             u32 s_off, u32 s_len,
                             const p384_point_t *Q,
                             u8 out_digest[48],
                             u8 out_r_be48[48],
                             u8 out_s_be48[48])
{
	p384_sig_t sig;
	p384_sc_t r_sc;
	p384_sc_t s_sc;
	p384_bytes48_t d48;
	p384_point_t q_val;
	uint32_t ok;

	if ((der == NULL) || (Q == NULL) || (out_digest == NULL) ||
	    (out_r_be48 == NULL) || (out_s_be48 == NULL)) {
		return -1;
	}
	if ((tbs_start > der_len) || (tbs_len == 0U) ||
	    (tbs_len > der_len - tbs_start) || (tbs_len > SHA384_MAX_MSG_LEN)) {
		return -2;
	}

	q_val = *Q;
	sha384_hash(der + tbs_start, tbs_len, out_digest);

	if (x509_p384_parse_der_int_to_sc(der, der_len, r_off, r_len,
	                                  &r_sc, out_r_be48) != 0) {
		return -3;
	}
	sig.r = r_sc;
	/*@ ghost AfterR: ; */
	if (x509_p384_parse_der_int_to_sc(der, der_len, s_off, s_len,
	                                  &s_sc, out_s_be48) != 0) {
		return -4;
	}
	sig.s = s_sc;

	/*@ ghost
	  u32 tr = 0U;
	  /@
	    loop invariant 0 <= tr <= 48;
	    loop invariant x509_be_val{Here}(out_r_be48, tr) == x509_be_val{AfterR}(out_r_be48, tr);
	    loop assigns tr;
	    loop variant 48 - tr;
	  @/
	  while (tr < 48U) {
	    /@ assert \let kr = tr; out_r_be48[kr] == \at(out_r_be48[kr], AfterR); @/
	    /@ assert x509_be_val{Here}(out_r_be48, tr + 1) == x509_be_val{Here}(out_r_be48, tr) * 256 + out_r_be48[tr]; @/
	    /@ assert \let kr = tr; x509_be_val{AfterR}(out_r_be48, tr + 1) == x509_be_val{AfterR}(out_r_be48, tr) * 256 + \at(out_r_be48[kr], AfterR); @/
	    tr++;
	  }
	*/
	/*@ assert *Q == q_val; */
	/*@ assert Q->x == q_val.x && Q->y == q_val.y && Q->z == q_val.z; */
	/*@ assert sc_val(sig.r) == x509_be_val(out_r_be48, 48); */
	/*@ assert sc_val(sig.s) == x509_be_val(out_s_be48, 48); */
	d48 = x509_p384_load_bytes48(out_digest);
	/*@ assert bytes48_val(d48) == x509_be_val(out_digest, 48); */
	ok = p384_ecdsa_verify_digest(d48, sig, q_val);
	if (ok != 1U) {
		return -5;
	}

	return 0;
}

int x509_p384_verify_cert_sig(const u8 *der, u32 der_len,
                              const cert_parsing_ctx *ctx,
                              const p384_point_t *issuer_Q,
                              u8 out_digest[48],
                              u8 out_r_be48[48],
                              u8 out_s_be48[48])
{
	if ((der == NULL) || (ctx == NULL) || (issuer_Q == NULL) ||
	    (out_digest == NULL) || (out_r_be48 == NULL) || (out_s_be48 == NULL)) {
		return -1;
	}
	if ((ctx->sig_alg != SIG_ALG_ECDSA) || (ctx->hash_alg != HASH_ALG_SHA384)) {
		return -2;
	}
	return x509_p384_verify_tbs_sig(
		der, der_len,
		ctx->tbs_start, ctx->tbs_len,
		ctx->sig_alg_params.ecdsa.r_raw_off,
		ctx->sig_alg_params.ecdsa.r_raw_len,
		ctx->sig_alg_params.ecdsa.s_raw_off,
		ctx->sig_alg_params.ecdsa.s_raw_len,
		issuer_Q, out_digest, out_r_be48, out_s_be48);
}

int x509_p384_verify_crl_sig(const u8 *der, u32 der_len,
                             const crl_parsing_ctx *ctx,
                             const p384_point_t *issuer_Q,
                             u8 out_digest[48],
                             u8 out_r_be48[48],
                             u8 out_s_be48[48])
{
	if ((der == NULL) || (ctx == NULL) || (issuer_Q == NULL) ||
	    (out_digest == NULL) || (out_r_be48 == NULL) || (out_s_be48 == NULL)) {
		return -1;
	}
	if ((ctx->sig_alg != SIG_ALG_ECDSA) || (ctx->hash_alg != HASH_ALG_SHA384)) {
		return -2;
	}
	return x509_p384_verify_tbs_sig(
		der, der_len,
		ctx->tbs_start, ctx->tbs_len,
		ctx->sig_alg_params.ecdsa.r_raw_off,
		ctx->sig_alg_params.ecdsa.r_raw_len,
		ctx->sig_alg_params.ecdsa.s_raw_off,
		ctx->sig_alg_params.ecdsa.s_raw_len,
		issuer_Q, out_digest, out_r_be48, out_s_be48);
}
