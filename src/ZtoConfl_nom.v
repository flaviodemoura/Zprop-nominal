(* begin hide *)
Require Import Metalib.Metatheory.
Require Import Metalib.LibDefaultSimp.
Require Import Metalib.LibLNgen.

Require Import infra_nom.
Require Import aeq_equiv_es.
Require Import msubst.
Require Export Zprop.
(* end hide *)

(** * The nominal instance of the Z property

This file instantiates the abstract development of [Zprop] with the nominal terms [n_sexp] and $\alpha$-equivalence, and collects the facts about contextual closures that do not depend on any particular reduction rule. Everything here holds for an arbitrary relation [R: Rel n_sexp]. *)

(** ** Closure, confluence and Z property modulo $\alpha$-equivalence *)

Notation refltrans := (Zprop.refltrans aeq).
Notation refl := (@Zprop.refl n_sexp aeq _).
Notation rtrans := (@Zprop.rtrans n_sexp aeq _).
Notation rtrans_aeq := (@Zprop.rtrans_aeq n_sexp aeq _).
Notation Confl := (Zprop.Confl aeq).
Notation SemiConfl := (Zprop.SemiConfl aeq).
Notation f_is_Z := (Zprop.f_is_Z aeq).
Notation f_is_weak_Z := (Zprop.f_is_weak_Z aeq).

Definition Z_prop_aeq (R: Rel n_sexp) := Z_prop aeq R.
Definition Z_comp_aeq (R: Rel n_sexp) := Z_comp aeq R.
Definition Z_comp_gen_aeq (R: Rel n_sexp) := Z_comp_gen aeq R.

(* begin hide *)
Lemma refltrans_refl {R: Rel n_sexp}: forall t, refltrans R t t.
Proof. exact (Zprop.refltrans_refl aeq_refl). Qed.

Lemma refltrans_composition {R: Rel n_sexp}: forall t1 t2 t3, refltrans R t1 t2 -> refltrans R t2 t3 -> refltrans R t1 t3.
Proof. exact Zprop.refltrans_composition. Qed.

Lemma refltrans_mono (R R': Rel n_sexp): (forall t u, R t u -> R' t u) -> forall t u, refltrans R t u -> refltrans R' t u.
Proof. exact (Zprop.refltrans_mono R R'). Qed.

Lemma refltrans_union: forall (R R': Rel n_sexp) (t1 t2: n_sexp), refltrans R t1 t2 -> refltrans (R !_! R') t1 t2.
Proof. exact Zprop.refltrans_union. Qed.

Lemma refltrans_union_equiv: forall (R R1 R2: Rel n_sexp), (forall (t1 t2: n_sexp), (R t1 t2 <-> (R1 !_! R2) t1 t2)) -> forall (t1 t2: n_sexp), refltrans (R1 !_! R2) t1 t2 -> refltrans R t1 t2.
Proof. exact Zprop.refltrans_union_equiv. Qed.
(* end hide *)

Theorem Z_prop_aeq_implies_SemiConfl: forall R, Z_prop_aeq R -> SemiConfl R.
Proof. intro R. apply Zprop.Z_prop_implies_SemiConfl; auto using aeq_refl, aeq_sym. Qed.

Theorem Z_prop_aeq_implies_Confl: forall R, Z_prop_aeq R -> Confl R.
Proof. intro R. apply Zprop.Z_prop_implies_Confl; auto using aeq_refl, aeq_sym. Qed.

Theorem Semi_equiv_Confl_aeq: forall R, Confl R <-> SemiConfl R.
Proof. intro R. apply Zprop.Semi_equiv_Confl; auto using aeq_refl, aeq_sym. Qed.

Theorem Z_comp_gen_aeq_implies_Z_prop_aeq: forall R, Z_comp_gen_aeq R -> Z_prop_aeq R.
Proof. intro R. apply Zprop.Z_comp_gen_implies_Z_prop; auto using aeq_refl, aeq_sym. Qed.

Lemma Z_comp_aeq_implies_Z_comp_gen_aeq: forall R, Z_comp_aeq R -> Z_comp_gen_aeq R.
Proof. intro R. apply Zprop.Z_comp_implies_Z_comp_gen; auto using aeq_refl, aeq_sym. Qed.

Theorem Z_comp_aeq_implies_Z_prop_aeq: forall R, Z_comp_aeq R -> Z_prop_aeq R.
Proof. intro R. apply Zprop.Z_comp_implies_Z_prop; auto using aeq_refl, aeq_sym. Qed.

Corollary Z_comp_aeq_implies_Confl: forall R, Z_comp_aeq R -> Confl R.
Proof. intros R H. apply Z_prop_aeq_implies_Confl. apply Z_comp_aeq_implies_Z_prop_aeq. assumption. Qed.

(** ** Rules modulo $\alpha$-equivalence

A rewrite rule [R] is applied modulo $\alpha$-equivalence at the redex: [aeq_rule R t u] holds when [t =α t'], [R t' u'] and [u' =α u]. The reduction of a calculus is then the contextual closure [ctx (aeq_rule R)] of its rules. *)

Inductive aeq_rule (R: Rel n_sexp): Rel n_sexp :=
| aeq_rule_step: forall t t' u u', t =α t' -> R t' u' -> u' =α u -> aeq_rule R t u.

(* begin hide *)
Lemma aeq_rule_intro (R: Rel n_sexp): forall t u, R t u -> aeq_rule R t u.
Proof. intros t u H. apply aeq_rule_step with t u; auto using aeq_refl. Qed.

Lemma aeq_rule_union (R1 R2: Rel n_sexp): forall t u, aeq_rule (R1 !_! R2) t u <-> (aeq_rule R1 !_! aeq_rule R2) t u.
Proof.
  intros t u. split.
  - intros [t0 t' u0 u' H1 H2 H3]. destruct H2 as [H2|H2].
    + left. apply aeq_rule_step with t' u'; assumption.
    + right. apply aeq_rule_step with t' u'; assumption.
  - intro H. destruct H as [H'|H']; destruct H' as [t0 t' u0 u' H1 H2 H3];
      apply aeq_rule_step with t' u'; auto; [left|right]; assumption.
Qed.
(* end hide *)

(** ** Congruence of the contextual closure *)

(* begin hide *)
Lemma ctx_mono (R S: Rel n_sexp): (forall a b, R a b -> S a b) -> forall t u, ctx R t u -> ctx S t u.
Proof.
  intros HRS t u H. induction H;
    [apply step_redex|apply step_n_abs|apply step_n_app_left|apply step_n_app_right|apply step_n_sub_out|apply step_n_sub_in]; auto.
Qed.

Lemma ctx_union (R1 R2: Rel n_sexp): forall t u, ctx (R1 !_! R2) t u <-> (ctx R1 !_! ctx R2) t u.
Proof.
  intros t u. split.
  - intro H. induction H.
    + destruct H as [H|H]; [left|right]; apply step_redex; assumption.
    + destruct IHctx as [IHctx|IHctx]; [left|right]; apply step_n_abs; assumption.
    + destruct IHctx as [IHctx|IHctx]; [left|right]; apply step_n_app_left; assumption.
    + destruct IHctx as [IHctx|IHctx]; [left|right]; apply step_n_app_right; assumption.
    + destruct IHctx as [IHctx|IHctx]; [left|right]; apply step_n_sub_out; assumption.
    + destruct IHctx as [IHctx|IHctx]; [left|right]; apply step_n_sub_in; assumption.
  - intro H. inversion H; subst; eapply ctx_mono; try eassumption; intros a b Hab;
      [left|right]; assumption.
Qed.

Lemma refltrans_n_app_left {R: Rel n_sexp}: forall t1 t1' t2, (refltrans (ctx R) t1 t1') -> refltrans (ctx R) (n_app t1 t2) (n_app t1' t2).
Proof.
  induction 1.
  - apply refl. apply aeq_app; [assumption | apply aeq_refl].
  - apply rtrans with (n_app t0 t2); [apply step_n_app_left; assumption | apply IHrefltrans].
  - apply rtrans_aeq with (n_app t0 t2); [apply aeq_app; [assumption | apply aeq_refl] | apply IHrefltrans].
Qed.

Lemma refltrans_n_app_right {R: Rel n_sexp}: forall t1 t2 t2', refltrans (ctx R) t2 t2' -> refltrans (ctx R) (n_app t1 t2) (n_app t1 t2').
Proof.
  induction 1.
  - apply refl. apply aeq_app; [apply aeq_refl | assumption].
  - apply rtrans with (n_app t1 t2); [apply step_n_app_right; assumption | apply IHrefltrans].
  - apply rtrans_aeq with (n_app t1 t2); [apply aeq_app; [apply aeq_refl | assumption] | apply IHrefltrans].
Qed.

Lemma refltrans_n_app (R: Rel n_sexp): forall t1 t2 t3 t4, refltrans (ctx R) t1 t2 -> refltrans (ctx R) t3 t4 -> refltrans (ctx R) (n_app t1 t3) (n_app t2 t4).
Proof.
  intros. apply refltrans_composition with (n_app t2 t3).
  - apply refltrans_n_app_left. assumption.
  - apply refltrans_n_app_right. assumption.
Qed.

Lemma refltrans_n_abs {R: Rel n_sexp}: forall t t' x, refltrans (ctx R) t t' -> refltrans (ctx R) (n_abs x t) (n_abs x t').
Proof.
  induction 1.
  - apply refl. apply aeq_abs_same. assumption.
  - apply rtrans with (n_abs x t2); [apply step_n_abs; assumption | apply IHrefltrans].
  - apply rtrans_aeq with (n_abs x t2); [apply aeq_abs_same; assumption | apply IHrefltrans].
Qed.

Lemma refltrans_n_sub_in (R: Rel n_sexp): forall t1 t2 t3 x, refltrans (ctx R) t2 t3 -> refltrans (ctx R) ([x := t2] t1) ([x := t3] t1).
Proof.
  intros t1 t2 t3 x H. induction H.
  - apply refl. apply aeq_sub_same; [apply aeq_refl | assumption].
  - apply rtrans with ([x := t2] t1); [apply step_n_sub_in; assumption | assumption].
  - apply refltrans_composition with ([x := t2] t1); [apply refl; apply aeq_sub_same; [apply aeq_refl | assumption] | assumption].
Qed.

Lemma refltrans_n_sub_out (R: Rel n_sexp): forall t1 t2 t3 x, refltrans (ctx R) t2 t3 -> refltrans (ctx R) ([x := t1] t2) ([x := t1] t3).
Proof.
  intros t1 t2 t3 x H. induction H.
  - apply refl. apply aeq_sub_same; [assumption | apply aeq_refl].
  - apply rtrans with ([x := t1] t2); [apply step_n_sub_out; assumption | assumption].
  - apply refltrans_composition with ([x := t1] t2); [apply refl; apply aeq_sub_same; [assumption | apply aeq_refl] | assumption].
Qed.

Lemma refltrans_n_sub (R: Rel n_sexp): forall t1 t2 t3 t4 x, refltrans (ctx R) t1 t3 -> refltrans (ctx R) t2 t4 -> refltrans (ctx R) (n_sub t1 x t2) (n_sub t3 x t4).
Proof.
  intros. apply refltrans_composition with (n_sub t3 x t2).
  - apply refltrans_n_sub_out. assumption.
  - apply refltrans_n_sub_in. assumption.
Qed.

Lemma refltrans_m_subst1 (R: Rel n_sexp): forall t1 t2 t3 x, refltrans (ctx R) t1 t2 -> refltrans (ctx R) ({x := t1}t3) ({x := t2}t3).
Proof.
  intros t1 t2 t3 x H. induction t3 using n_sexp_size_induction.
    - destruct (x0 == x).
      + subst. repeat rewrite m_subst_var_eq. assumption.
      + repeat rewrite m_subst_var_neq.
        * apply refltrans_refl.
        * assumption.
        * assumption.
    - destruct (x == z).
      + subst. repeat rewrite m_subst_abs_eq. apply refltrans_n_abs. apply refltrans_refl.
      + apply refltrans_composition with (let (z',_) := (atom_fresh (singleton z \u singleton x \u
        fv_nom t3 \u fv_nom t1 \u fv_nom t2)) in (n_abs z' ({x := t1} swap z z' t3))).
          * default_simp. apply refl. apply aeq_m_subst_abs_neq; default_simp.
          * default_simp. pose proof aeq_m_subst_abs_neq. apply refltrans_composition with (n_abs x0 ({x := t2} swap z x0 t3)).
            ** apply refltrans_n_abs. apply H0. rewrite swap_size_eq. lia.
            ** apply refl. apply aeq_sym. apply aeq_m_subst_abs_neq; default_simp.
    - repeat rewrite m_subst_app. apply refltrans_n_app.
      + apply H0. simpl. lia.
      + apply H0. simpl. lia.
    - destruct (x == z).
      * subst. repeat rewrite m_subst_sub_eq. apply refltrans_n_sub_in. apply H0. simpl. lia.
      * apply refltrans_composition with (let (z',_) := (atom_fresh (singleton z \u singleton x \u
        fv_nom ([z := t3_2] t3_1) \u fv_nom t1 \u fv_nom t2)) in ([z' := {x := t1} t3_2] ({x := t1} swap z z' t3_1))).
            *** default_simp. apply refl. apply aeq_m_subst_sub_neq; default_simp.
            *** default_simp. apply refltrans_composition with ([x0 := {x := t2} t3_2] ({x := t2} swap z x0 t3_1)).
              **** apply refltrans_n_sub.
                ***** apply H0. rewrite swap_size_eq. lia.
                ***** apply H0. lia.
              **** apply refl. apply aeq_sym. apply aeq_m_subst_sub_neq; default_simp.
Qed.
(* end hide *)

(** ** Equivariance and free variables

If the rules of [R] are equivariant (up to $\alpha$-equivalence), so is its contextual closure; if they do not create free variables, neither does its contextual closure. *)

Lemma ctx_swap (R: Rel n_sexp): (forall t u x y, R t u -> R (swap x y t) (swap x y u)) -> forall t u x y, ctx R t u -> ctx R (swap x y t) (swap x y u).
Proof.
  intros HR t u x y H. induction H; simpl;
    [apply step_redex; auto|apply step_n_abs|apply step_n_app_left|apply step_n_app_right|apply step_n_sub_out|apply step_n_sub_in]; assumption.
Qed.

Lemma aeq_rule_swap (R: Rel n_sexp): (forall t u x y, R t u -> aeq_rule R (swap x y t) (swap x y u)) -> forall t u x y, aeq_rule R t u -> aeq_rule R (swap x y t) (swap x y u).
Proof.
  intros HR t u x y [t0 t' u0 u' H1 H2 H3]. pose proof (HR _ _ x y H2) as H. inversion H as [a a' b b' H4 H5 H6 Ha Hb]; subst.
  apply aeq_rule_step with a' b'.
  - apply aeq_trans with (swap x y t'); [apply (proj1 (aeq_swap _ _ x y)); exact H1 | exact H4].
  - exact H5.
  - apply aeq_trans with (swap x y u'); [exact H6 | apply (proj1 (aeq_swap _ _ x y)); exact H3].
Qed.

Lemma ctx_fv_nom (R: Rel n_sexp): (forall t u x, x `notin` fv_nom t -> R t u -> x `notin` fv_nom u) -> forall t u x, x `notin` fv_nom t -> ctx R t u -> x `notin` fv_nom u.
Proof.
  intros HR t u x Hnotin H. induction H; simpl in *.
  - apply HR with t1; assumption.
  - apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin].
    + subst. apply notin_remove_3. reflexivity.
    + apply notin_remove_2. auto.
  - apply notin_union; [apply IHctx; apply notin_union_1 in Hnotin | apply notin_union_2 in Hnotin]; assumption.
  - apply notin_union; [apply notin_union_1 in Hnotin | apply IHctx; apply notin_union_2 in Hnotin]; assumption.
  - apply notin_union.
    + apply notin_union_1 in Hnotin. apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin].
      * subst. apply notin_remove_3. reflexivity.
      * apply notin_remove_2. auto.
    + apply notin_union_2 in Hnotin. assumption.
  - apply notin_union; [apply notin_union_1 in Hnotin | apply IHctx; apply notin_union_2 in Hnotin]; assumption.
Qed.

Lemma aeq_rule_fv_nom (R: Rel n_sexp): (forall t u x, x `notin` fv_nom t -> R t u -> x `notin` fv_nom u) -> forall t u x, x `notin` fv_nom t -> aeq_rule R t u -> x `notin` fv_nom u.
Proof.
  intros HR t u x Hnotin H. inversion H as [t0 t' u0 u' H1 H2 H3 Ht Hu]; subst. apply aeq_fv_nom in H1. apply aeq_fv_nom in H3.
  rewrite <- H3. apply HR with t'; [rewrite <- H1 |]; assumption.
Qed.

(** ** $\alpha$-equivalence inside or outside the contextual closure

The relation [ctx (aeq_rule R)] applies $\alpha$-equivalence at the redex, inside the contextual closure, as in the definition of the $\lambda_x$-calculus. A common alternative, e.g. %\cite{kesnerTheoryCalculiExplicit2007}%, applies it to the whole term, outside the contextual closure ([kstep R]). Since [=α] is a congruence, the two styles generate the same reflexive-transitive closure modulo $\alpha$-equivalence ([same_closure]). *)

Definition kstep (R: Rel n_sexp) t u := exists t' u', t =α t' /\ ctx R t' u' /\ u' =α u.

(* begin hide *)
Lemma ctx_aeq_out (R: Rel n_sexp): forall t u, ctx (aeq_rule R) t u -> kstep R t u.
Proof.
  intros t u H. induction H.
  - inversion H as [t0 a u0 b H1 H2 H3 Ht Hu]; subst. exists a, b. split; [|split]; auto using step_redex.
  - destruct IHctx as [a [b [H1 [H2 H3]]]]. exists (n_abs x a), (n_abs x b). split; [|split].
    + apply aeq_abs_same. assumption.
    + apply step_n_abs. assumption.
    + apply aeq_abs_same. assumption.
  - destruct IHctx as [a [b [H1 [H2 H3]]]]. exists (n_app a t2), (n_app b t2). split; [|split].
    + apply aeq_app; auto using aeq_refl.
    + apply step_n_app_left. assumption.
    + apply aeq_app; auto using aeq_refl.
  - destruct IHctx as [a [b [H1 [H2 H3]]]]. exists (n_app t1 a), (n_app t1 b). split; [|split].
    + apply aeq_app; auto using aeq_refl.
    + apply step_n_app_right. assumption.
    + apply aeq_app; auto using aeq_refl.
  - destruct IHctx as [a [b [H1 [H2 H3]]]]. exists ([x := t2] a), ([x := t2] b). split; [|split].
    + apply aeq_sub_same; auto using aeq_refl.
    + apply step_n_sub_out. assumption.
    + apply aeq_sub_same; auto using aeq_refl.
  - destruct IHctx as [a [b [H1 [H2 H3]]]]. exists ([x := a] t1), ([x := b] t1). split; [|split].
    + apply aeq_sub_same; auto using aeq_refl.
    + apply step_n_sub_in. assumption.
    + apply aeq_sub_same; auto using aeq_refl.
Qed.
(* end hide *)

Theorem same_closure (R: Rel n_sexp): forall t u, refltrans (ctx (aeq_rule R)) t u <-> refltrans (kstep R) t u.
Proof.
  intros t u. split; intro H; induction H.
  - apply refl. assumption.
  - apply rtrans with t2; auto. apply ctx_aeq_out. assumption.
  - apply rtrans_aeq with t2; auto.
  - apply refl. assumption.
  - destruct H as [a [b [H1 [H2 H3]]]]. apply rtrans_aeq with a; auto. apply rtrans with b.
    + apply ctx_mono with R; auto. apply aeq_rule_intro.
    + apply rtrans_aeq with t2; auto.
  - apply rtrans_aeq with t2; auto.
Qed.
