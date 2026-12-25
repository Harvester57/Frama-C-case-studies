/*
 *  Copyright (C) 2022 - This file is part of x509-parser project
 *
 *  Author:
 *      Arnaud EBALARD <arnaud.ebalard@ssi.gouv.fr>
 *
 *  This software is licensed under a dual GPLv2/BSD license. See
 *  LICENSE file at the root folder of the project.
 */

#include "x509-utils.h"

#define X509_FILE_NUM 0 /* See x509-utils.h for rationale */

/*@
  @ requires (n > 0) ==> \valid_read(b1 + (0 .. n - 1));
  @ requires (n > 0) ==> \valid_read(b2 + (0 .. n - 1));
  @
  @ terminates \true;
  @ exits \false;
  @
  @ ensures \result == 0 || \result == 1;
  @ ensures (\result == 0) <==> (\forall integer i; 0 <= i < n ==> b1[i] == b2[i]);
  @ ensures (\result == 1) <==> (\exists integer i; 0 <= i < n && b1[i] != b2[i]);
  @
  @ assigns \nothing;
  @*/
int bufs_differ(const u8 *b1, const u8 *b2, u32 n)
{
	int ret = 0;
	u32 i = 0;

	/*@
	  @ loop invariant 0 <= i <= n;
	  @ loop invariant \forall integer j; 0 <= j < i ==> b1[j] == b2[j];
	  @ loop assigns i;
	  @ loop variant n - i;
	  @*/
	for (i = 0; i < n; i++) {
		if(b1[i] != b2[i]) {
			ret = 1;
			break;
		}
	}

	return ret;
}
