From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat.
From extructures Require Import ord.
From MicroPolicies Require Import lib.word.
Require Import common.types.
Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

Section WithClasses.

Context {mt   : machine_types}
        {ops  : machine_ops mt}
        {spec : machine_ops_spec ops}.

Local Abbreviation word := (mword mt).
Open Scope word_scope.
Open Scope ord_scope.

Definition range (l h : word) := [pred e | l <= e <= h].

End WithClasses.
