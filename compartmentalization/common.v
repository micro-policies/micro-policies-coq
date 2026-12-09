From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From extructures Require Import ord fmap.
From MicroPolicies Require Import lib.word.
Require Import lib.utils common.types.
Set Bullet Behavior "Strict Subproofs".
Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

Generalizable All Variables.

Class compartmentalization_syscall_addrs (mt : machine_types) := {
  isolate_addr              : mword mt;
  add_to_jump_targets_addr  : mword mt;
  add_to_store_targets_addr : mword mt
}.

Definition syscall_addrs {mt} {c : compartmentalization_syscall_addrs mt} : seq (mword mt) :=
  [:: isolate_addr; add_to_jump_targets_addr; add_to_store_targets_addr].

Inductive where_from :=
| INTERNAL : where_from
| JUMPED   : where_from.

Definition where_from_eq (S1 S2 : where_from) : bool :=
  match S1, S2 with
    | INTERNAL , INTERNAL | JUMPED , JUMPED => true
    | _ , _                                 => false
  end.

Lemma where_from_eqP : Equality.axiom where_from_eq.
Proof. by move=> [|] [|] /=; apply: (iffP idP). Qed.

HB.instance Definition _ := hasDecEq.Build where_from where_from_eqP.

Notation "x ?= y" := (x = Some y) (at level 70, no associativity).
