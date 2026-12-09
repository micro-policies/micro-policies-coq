From HB Require Import structures.
From mathcomp
Require Import ssreflect ssrfun ssrbool ssrnat eqtype choice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

Declare Scope label_scope.
Delimit Scope label_scope with lab.

(* Join semilattices with top and bottom elements. *)
HB.mixin Record Choice_isLabel T of Choice T := {
  join : T -> T -> T;
  top  : T;
  bot  : T;
  joinC : commutative join;
  joinA : associative join;
  joinll : idempotent_op join;
  joinBl : left_id bot join;
  joinTl : left_zero top join;
}.

#[short(type="labType")]
HB.structure Definition Label := {T of Choice T & Choice_isLabel T}.

Section Theory.

Local Open Scope label_scope.

Variable L : labType.

Implicit Types (l : L).

Local Notation "l1 ⊔ l2" :=
  (join l1 l2) (at level 40, left associativity) : label_scope.
Local Notation "⊤" := (@top L) : label_scope.
Local Notation "⊥" := (@bot L) : label_scope.

Lemma joinlB : right_id ⊥ join.
Proof. by move=> l; rewrite joinC joinBl. Qed.

Lemma joinlT : right_zero ⊤ join.
Proof. by move=> l; rewrite joinC joinTl. Qed.

(* XXX: Should this be a notation? *)
Definition flows l1 l2 := l1 ⊔ l2 == l2.

Local Notation "l1 ⊑ l2" :=
  (flows l1 l2) (at level 50, no associativity) : label_scope.

Lemma flowsll : reflexive flows.
Proof. by move=> l; rewrite /flows joinll eqxx. Qed.

Lemma flows_trans : transitive flows.
Proof.
by move=> ???; rewrite /flows => /eqP e /eqP <-; rewrite joinA e.
Qed.

Lemma flows_antisym : antisymmetric flows.
Proof.
move=> l l'; rewrite /flows => /andP [/eqP e1 /eqP e2].
by rewrite -e2 joinC.
Qed.

Lemma flows_join l l1 l2 : (l1 ⊔ l2 ⊑ l) = (l1 ⊑ l) && (l2 ⊑ l).
Proof.
rewrite /flows; apply/(sameP idP)/(iffP andP).
  by case=> [e1 /eqP e2]; rewrite -joinA e2.
move=> /eqP e; rewrite -{}e 2!joinA joinll; split=> //.
by rewrite 2!joinA [l2 ⊔ _]joinC -3!joinA [l2 ⊔ _]joinA joinll.
Qed.

Lemma botP l : ⊥ ⊑ l.
Proof. by rewrite /flows joinBl. Qed.

Lemma topP l : l ⊑ ⊤.
Proof. by rewrite /flows joinlT. Qed.

End Theory.

Notation "l1 ⊔ l2" :=
  (join l1 l2) (at level 40, left associativity) : label_scope.
Notation "⊤" := top : label_scope.
Notation "⊥" := bot : label_scope.
Notation "l1 ⊑ l2" :=
  (flows l1 l2) (at level 50, no associativity) : label_scope.
