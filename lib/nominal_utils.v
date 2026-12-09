(* Lemmas about rocq-nom that are convenient for proofs written against the
   nominal library of CoqUtils, which rocq-nom replaces. *)

From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype seq.
From extructures Require Import ord fset fmap ffun fperm.
From nominal Require Import nominal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope fset_scope.

Section Names.

Variables (T : decNominalOrdType) (S : decNominalType).

(* An inductive view on the names of a finite map. *)
Variant namesm_spec n (m : {fmap T -> S}) : Prop :=
| PMFreeNamesKey k v of m k = Some v & n \in names k
| PMFreeNamesVal k v of m k = Some v & n \in names v.

Lemma namesm_specP n m : reflect (namesm_spec n m) (n \in names m).
Proof.
apply: (iffP (namesmP n m)).
- case=> k /dommP [v mk] /fsetUP [nk|]; first exact: (PMFreeNamesKey mk nk).
  by rewrite mk names_Some => nv; exact: (PMFreeNamesVal mk nv).
- case=> k v mk nkv; exists k; rewrite ?mem_domm ?mk // in_fsetU.
    by rewrite nkv.
  by rewrite names_Some nkv orbT.
Qed.

Lemma names_rename (U : decNominalType) s (x : U) :
  names (rename s x) = s @` names x.
Proof.
rewrite -(rename_funEV (@names_eqvar U)) renamefsE.
by apply: eq_imfset => n; rewrite renamenE.
Qed.

End Names.

Lemma namesm_domm (S : decNominalType) (m : {fmap name -> S}) :
  domm m `<=` names m.
Proof.
apply/fsubsetP=> k /dommP [v mk]; apply/namesm_specP.
by apply: (PMFreeNamesKey mk); rewrite namesnE in_fset1.
Qed.

Section Rename.

Implicit Types (s : {fperm name}).

Lemma rename_fst (T S : renamingType) s (p : T * S) :
  rename s p.1 = (rename s p).1.
Proof. by []. Qed.

Lemma rename_getm (T : renamingOrdType) (S : renamingType) s
  (m : {fmap T -> S}) k :
  rename s (m k) = rename s m (rename s k).
Proof. by rewrite renamemE renameK. Qed.

Lemma rename_setm (T : renamingOrdType) (S : renamingType) s
  (m : {fmap T -> S}) k v :
  rename s (setm m k v) = setm (rename s m) (rename s k) (rename s v).
Proof. exact: (rename_funEV3 (@setm_eqvar T S)). Qed.

Lemma namesNNE (T : decNominalType) n n' (x : T) :
  n \notin names x -> n' \notin names x ->
  rename (fperm2 n n') x = x.
Proof.
move=> nn nn'; apply: renameJ; apply/fdisjointP => y.
move=> /(fsubsetP (fsubset_finsupp_fperm2 n n')).
by case/fset2P=> ->.
Qed.

End Rename.
