From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat.
Require Import common.types.
Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

Class sealing_syscall_addrs mt := {
  mkkey_addr  : mword mt;
  seal_addr   : mword mt;
  unseal_addr : mword mt
}.
