From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun.

Require Import lib.utils.
Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

(* Monadic function composition *)
Definition opt_compose {A B C}
                       (f : B -> option C)
                       (g : A -> option B)
                       : A -> option C :=
  obind f \o g.
Infix "<=<" := opt_compose (at level 30).
Arguments opt_compose {A B C} f g / x.

Infix "$"   := (fun f x => f x) (at level 150, left associativity).
Infix "<$>" := option_map       (at level 130, left associativity).
Infix "=<<" := obind            (at level 130, left associativity).
