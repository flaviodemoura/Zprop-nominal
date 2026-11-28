(* begin hide *)
From Stdlib Require Export Arith Lia.
Require Export Metalib.Metatheory.
Require Export Metalib.LibDefaultSimp.
Require Export Metalib.LibLNgen.

Require Import infra_nom.
Require Import aeq_equiv_es.
Require Import msubst.
Require Import ZtoConfl_nom.
(* end hide *)

(** * $\beta$-reduction and the complete development

This file collects the facts about the $\lambda$-calculus side of the confluence proofs: $\beta$-reduction on [n_sexp] terms, and the complete development [B]. Nothing here depends on a particular calculus with explicit substitutions, so these results are shared by every calculus whose rules simulate $\beta$-reduction (see [es_nom]). *)

Fixpoint B (t : n_sexp) :=
  match t with
  | n_var x => n_var x
  | n_abs x t1 => n_abs x (B t1)
  | n_app t1 t2 =>
      match t1 with
      | n_abs x t3 => {x := (B t2)}(B t3)
      | _ => n_app (B t1) (B t2)
      end
  | n_sub t1 x t2 => n_sub (B t1) x (B t2)
  end.

(** The function [B] is the complete development of %\cite{takahashiParallelReductionsLCalculus1995}%, the function used in %\cite{dehornoy2008z}% to prove the Z property of the $\lambda$-calculus: it contracts simultaneously all the redexes of its argument, and only them. In particular, [B] does not contract the redexes that are created along the way. Following Lévy's classification of redex creation %\cite{levyReductionsCorrectesOptimales1978}%, the redexes created upwards are not contracted, as in $B(((\lambda_x.\lambda_y.x)\ t_1)\ t_2) =_\alpha (\lambda_y.B\ t_1)\ (B\ t_2)$ with $y \notin fv(t_1)$, and neither are the redexes created by substitution, as in $B((\lambda_x.x\ y)\ (\lambda_z.z)) = (\lambda_z.z)\ y$. This is because the application case of [B] tests the syntax of [t1], and not [B t1]. The superdevelopments of Aczel %\cite{aczelGeneralChurchRosserTheorem1978}% and van Raamsdonk %\cite{raamsdonkConfluenceSuperdevelopments1993,raamsdonkConfluenceNormalizationHigherOrder1996}% make the other choice, i.e. $(t_1\ t_2)^\circ = \metasub{s}{x}{t_2^\circ}$ if $t_1^\circ = \lambda_x.s$, and $(t_1\ t_2)^\circ = t_1^\circ\ t_2^\circ$ otherwise. Hence, they also contract the redexes created upwards, but still not the redexes created by substitution, since contracting all of them amounts to computing the normal form, which may not exist. The complete development is enough for our purposes: the Z property only requires [B] to be one step ahead, and the key property of [B] (Lemma %\rocqsrc*{beta_nom.pure_m_subst_refltrans_beta_B}{\coqdoclemma{pure\_m\_subst\_refltrans\_beta\_B}}% below) is the classical inequality of complete developments. Note also that, in the $\lambda_x$-calculus, the $b$-rule only applies when the function is syntactically an abstraction, so [B] does not contract $(\esub{(\lambda_x.t_1)}{y}{u})\ t_2$. In calculi with explicit substitutions where the $b$-rule acts at a distance, such as the structural $\lambda$-calculus %\cite{accattoliStructuralLambdacalculus2010}%, this term is a redex. This difference is harmless here, because in the confluence proof [B] is only applied to pure terms, i.e. to the results of [P].
*)

(** Similarly, [B] does not introduce explicit substitutions into a pure term:
 *)
Lemma pure_B: forall t, pure t -> pure (B t).
Proof.
  intros t H. induction H as [ x | t1 t2 | x t1].
  - simpl. apply pure_var.
  - simpl. destruct t1.
    + simpl in *. apply pure_app;assumption.
    + apply pure_m_subst.
       * simpl in IHpure1. inversion IHpure1. assumption.
       * assumption.
    + apply pure_app;assumption.
    + simpl in IHpure1. inversion IHpure1.
  - simpl. apply pure_abs. assumption.
Qed.

(* begin hide *)
Lemma fv_nom_B_n_app: forall t1 t2 x, x `notin` fv_nom (B t1) -> x `notin` fv_nom (B t2) -> x `notin` fv_nom (B (n_app t1 t2)).
Proof.
  induction t1 as [ y | y t1 IHt1 | t1 IHt1 t2 IHt2 | t1 IHt1 z t2  IHt2].
  - intros t2 x Hnotin Hnotin'. simpl in *. apply notin_union.
    + assumption.
    + assumption.
  - intros t2 x Hnotin Hnotin'. simpl in Hnotin. simpl B. apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin].
    + subst. apply fv_nom_remove_eq. assumption.
    + apply fv_nom_remove.
        * assumption.
        * apply notin_remove_2. assumption.
  - intros t' x Hnotin Hnotin'. change (B (n_app (n_app t1 t2) t')) with (n_app (B (n_app t1 t2)) (B t')). change (fv_nom (n_app (B (n_app t1 t2)) (B t'))) with (fv_nom (B (n_app t1 t2)) `union` fv_nom (B t')). apply notin_union; assumption.
  - intros t' x Hnotin Hnotin'. simpl. apply notin_union.
    + apply notin_union.
      * simpl in Hnotin. apply notin_union_1 in Hnotin. assumption.
      * simpl in Hnotin. apply notin_union_2 in Hnotin. assumption.
    + assumption.
Qed.

Lemma notin_B: forall t x, x `notin` (fv_nom t) -> x `notin` (fv_nom (B t)).
Proof.
  induction t as [ z | z t1 IHt1 | t1 IHt1 t2 IHt2 | t1 IHt1 z t2  IHt2].
  - intros x Hnotin. simpl in *. assumption.
  - intros x Hnotin. simpl in *. apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin].
    + apply notin_remove_3. assumption.
    + apply notin_remove_2. apply IHt1. assumption.
  - intros x Hnotin. simpl in Hnotin. apply fv_nom_B_n_app.
    + apply IHt1. apply notin_union_1 in Hnotin. assumption.
    + apply IHt2. apply notin_union_2 in Hnotin. assumption.
  - intros x Hnotin. simpl in *. apply notin_union.
    + apply notin_union_1 in Hnotin. apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin].
      * apply notin_remove_3. assumption.
      * apply notin_remove_2. apply IHt1. assumption.
    + apply IHt2. apply notin_union_2 in Hnotin. assumption.
Qed.    
(* end hide *)

(* begin hide *)
Lemma aeq_swap_B: forall t x y, (swap x y (B t)) =α (B (swap x y t)).
Proof.
  induction t as [ z | z t1 IHt1 | t1 IHt1 t2 IHt2 | t1 IHt1 z t2  IHt2].
  - intros x y. simpl. apply aeq_refl.
  - intros x y. simpl. apply aeq_abs_same. apply IHt1.
  - intros x y. generalize dependent t1. intro t1. case t1.
    + intros x' IH. simpl in *. apply aeq_app. 
       * apply aeq_refl. 
       * apply IHt2. 
    + intros x' t IH. simpl B. apply aeq_trans with ({vswap x y x' := (swap x y (B t2))} (swap x y (B t))).
      * apply aeq_swap_m_subst.
      * apply aeq_m_subst_eq.
        ** simpl in IH. specialize (IH x y). inversion IH; subst.
           *** assumption.
           *** contradiction.
        ** apply IHt2.
    + intros t' t'' IH. change (swap x y (B (n_app (n_app t' t'') t2))) with (n_app (swap x y ((B(n_app t' t'')))) (swap x y ((B t2)))). change (B (swap x y (n_app (n_app t' t'') t2))) with (n_app (B (n_app (swap x y t') (swap x y t''))) (B (swap x y t2))). apply aeq_app.
      * apply IH.
      * apply IHt2.
    + intros t' x' t'' IH. change (swap x y (B (n_app ([x' := t''] t') t2))) with (n_app (swap x y (B ([x' := t''] t'))) (swap x y (B t2))). change (B (swap x y (n_app ([x' := t''] t') t2))) with (n_app (B (swap x y (([x' := t''] t')))) (B (swap x y (t2)))). apply aeq_app.
      * apply IH.
      * apply IHt2.
  - intros x y. simpl. apply aeq_sub_same.
    + apply IHt1.
    + apply IHt2.
Qed.
(* end hide *)

(** [B] is stable under $\alpha$-equivalence: *)
Lemma aeq_B: forall t1 t2, t1 =α t2 -> (B t1) =α (B t2).
Proof.
  induction t1 as [x | t1' x IH | t1' t2' IH1 IH2 | t1' t2' x IH2 IH1 ] using n_sexp_induction.
  - intros t2 H. inversion H; subst. apply aeq_refl.
  - intros t2 H0. inversion H0; subst.
    + simpl. apply aeq_abs_same. replace t1' with (swap x x t1'). 
      * apply IH.
        ** reflexivity.
        ** rewrite swap_id. assumption.
      * rewrite swap_id. reflexivity.
    + simpl. apply aeq_abs_diff.
       * assumption.
       * apply notin_B. assumption.
       * apply (aeq_trans _ (B (swap y x t0))).
           ** apply aeq_sym. apply IH.
              *** apply aeq_size in H5. rewrite swap_size_eq in H5. symmetry; assumption.
              *** apply aeq_sym; assumption.
           ** apply aeq_sym. apply aeq_swap_B.
  - intros t2 H. inversion H; subst. 
    + generalize dependent t1'. intro t1'. case t1'.
      * intros x IH1 Haeq1 Haeq2. inversion Haeq2; subst. simpl. apply aeq_app.
        ** apply aeq_var.
        ** apply IH2; assumption.
      * intros x t IH1 Haeq1 Haeq2. inversion Haeq2; subst.
        ** simpl. apply aeq_m_subst_eq.
           *** specialize (IH1 (n_abs x t2)). simpl in IH1. apply (aeq_abs_same x) in H2. apply IH1 in H2. inversion H2; subst.
               **** assumption.
               **** rewrite swap_id in H7. assumption.
           *** apply IH2; assumption.
        ** simpl. apply aeq_m_subst_neq.
           *** apply IH2; assumption.
           *** assumption.
           *** simpl. apply notin_B. assumption.
           *** apply IH1 in Haeq2. simpl in Haeq2. inversion Haeq2; subst.
                **** contradiction.
                **** rewrite (swap_symmetric _ x y). assumption.
      * intros t1 t2 IH Haeq1 Haeq2. inversion Haeq2; subst. change (B (n_app (n_app t1 t2) t2')) with (n_app (B (n_app t1 t2)) (B t2')). change (B (n_app (n_app t1'1 t2'1) t2'0)) with (n_app (B (n_app t1'1 t2'1)) (B t2'0)). apply aeq_app.
        ** apply IH. assumption.
        ** apply IH2. assumption.
      * intros t1 x t2 IH Haeq1 Haeq2. inversion Haeq2; subst. 
        ** simpl. apply aeq_app.
           *** simpl in IH. apply IH in Haeq2. simpl in Haeq2. assumption.
           *** apply IH2. assumption.
        ** simpl. apply aeq_app.
           *** apply IH in Haeq2. simpl in Haeq2. assumption.
           *** apply IH2. assumption.
  - intros t2 H. inversion H; subst.
    + simpl. apply aeq_sub_same.
      * replace t1' with (swap x x t1').
        ** apply IH1.
           *** reflexivity.
           *** rewrite swap_id. assumption.
        ** rewrite swap_id. reflexivity.
      * apply IH2; assumption.
    + simpl. apply aeq_sub_diff.
      * apply IH2; assumption.
      * assumption.
      * apply notin_B. assumption.
      * rewrite <- (swap_id t1' x) in H7. apply IH1 in H7.
        ** rewrite swap_id in H7. apply (aeq_trans _ (B (swap y x t1'0))).
           *** assumption.
           *** apply aeq_sym. apply aeq_swap_B.
        ** reflexivity.
Qed.

(** $\beta$-reduction on [n_sexp] terms, modulo $\alpha$-equivalence at the redex: *)
(* begin hide *)
Inductive beta_redex : Rel n_sexp :=
| step_beta : forall (t1 t2: n_sexp) (x: atom),
    beta_redex (n_app  (n_abs x t1) t2)  ({x := t2}t1).

Notation beta_aeq := (aeq_rule beta_redex).
Notation beta_aeq_step := (aeq_rule_step beta_redex).

Definition beta_ctx t u := ctx beta_aeq t u. 
Notation "t →β u" := (beta_ctx t u) (at level 60).
Notation "t ↠β u" := (refltrans beta_ctx t u) (at level 60).
(* end hide *)

(* begin hide *)
Lemma pure_beta_trans: forall t1 t2, pure t1 -> t1 →β t2 -> pure t2.
Proof.
  intros. induction H0.
  - inversion H0; subst. inversion H2; subst. assert (Hpure: pure(n_app(n_abs x t0) t3)).
      + apply aeq_pure with t1; assumption.
      + apply aeq_pure with ({x := t3} t0).
        * assumption.
        * apply pure_m_subst.
          ** inversion Hpure. inversion H6. assumption.
          ** inversion Hpure. assumption.  
  - inversion H. apply pure_abs. apply IHctx. assumption.
  - inversion H. apply pure_app.
    + apply IHctx. assumption.
    + assumption.
  - inversion H. apply pure_app.
    + assumption.
    + apply IHctx. assumption.
  - inversion H.
  - inversion H.
Qed.

Lemma n_app_refltrans_beta_B: forall t1 t2, (n_app (B t1) (B t2)) ↠β (B (n_app t1 t2)).
Proof.
  induction t1 as [ x | x t1 IHt1 | t1 IHt1 t2 IHt2 | t1 IHt1 x t2  IHt2].
  - intro t2. simpl. apply refltrans_n_app_right. apply refl. apply aeq_refl.
  - intro t2. simpl. apply rtrans with ({x := B t2} B t1).
    + apply step_redex. apply beta_aeq_step with (n_app (n_abs x (B t1)) (B t2)) ({x := B t2} B t1).
      * apply aeq_refl.
      * apply step_beta.
      * apply aeq_refl.
    + apply refl. apply aeq_refl.
  - intro t'. change (B (n_app (n_app t1 t2) t')) with (n_app (B (n_app t1 t2)) (B t')). apply refltrans_n_app_left. apply refl. apply aeq_refl.
  - intro t'. simpl. apply refl. apply aeq_refl.
Qed.

Lemma ctx_beta_swap: forall t1 t2 x y, t1 →β t2 -> (swap x y t1) →β (swap x y t2).
Proof.
  intros t1 t2 x y H. induction H.
    - inversion H; subst. inversion H1; subst. apply step_redex. apply beta_aeq_step with (swap x y (n_app (n_abs x0 t0) t3)) ({vswap x y x0 := swap x y t3} swap x y t0).
      + apply aeq_swap. assumption.
      + simpl. apply step_beta.
      + apply aeq_trans with (swap x y ({x0 := t3} t0)).
        * apply aeq_sym. apply aeq_swap_m_subst.        
        * apply aeq_swap. assumption.
    - simpl. apply step_n_abs. apply IHctx.
    - simpl. apply step_n_app_left. apply IHctx.
    - simpl. apply step_n_app_right. apply IHctx.
    - simpl. apply step_n_sub_out. apply IHctx.
    - simpl. apply step_n_sub_in. apply IHctx.
Qed.

Lemma pure_beta_m_subst_compat: forall t1 t2 t3 x, pure t1 -> t1 →β t2 -> ({x := t3} t1) ↠β ({x := t3} t2).
Proof.
  intros t1 t2 t3 x Hpure Hbeta. induction Hbeta using n_sexp_induction_ctx.
  - inversion H; subst. induction H1. apply refltrans_composition with ({x := t3} (n_app (n_abs x0 t0) t4)).
    + apply refl. apply aeq_m_subst_out. assumption.
    + apply refltrans_composition with ({x := t3} ({x0 := t4} t0)).
      * rewrite m_subst_app. destruct (x == x0).
        ** subst. rewrite m_subst_abs_eq. apply rtrans with ({x0 := t3} ({x0 := t4} t0)).
           *** apply step_redex. apply beta_aeq_step with (n_app (n_abs x0 t0) ({x0 := t3} t4)) ({x0 := {x0 := t3} t4} t0).
               **** apply aeq_refl.
               **** apply step_beta.
               **** apply aeq_sym. apply aeq_double_m_subst.
           *** apply refltrans_refl.
        ** apply refltrans_composition with (let (z,_) := (atom_fresh (Metatheory.union (singleton x) (Metatheory.union (singleton x0) 
                                                                                                         (Metatheory.union (fv_nom t3) (Metatheory.union (fv_nom t0) (fv_nom t4)))))) in 
                                             n_app (n_abs z ({x := t3} swap x0 z t0)) ({x := t3} t4)).
           *** default_simp. apply refltrans_n_app_left. apply refl. apply aeq_m_subst_abs_neq.
               **** assumption.
               **** repeat apply notin_union_3; auto. default_simp.
           *** destruct (atom_fresh (Metatheory.union (singleton x) (Metatheory.union (singleton x0) 
                                                                       (Metatheory.union (fv_nom t3) (Metatheory.union (fv_nom t0) (fv_nom t4)))))). apply rtrans with ({x := t3} ({x0 := t4} t0)).
               **** apply step_redex. apply beta_aeq_step with (n_app (n_abs x1 ({x := t3} swap x0 x1 t0)) ({x := t3} t4))
                                                               ({x1 := {x := t3} t4} ({x := t3} swap x0 x1 t0)).
                    ***** apply aeq_refl.
                    ***** apply step_beta.
                    ***** pose proof m_subst_lemma as Hsubst. specialize (Hsubst (swap x0 x1 t0) t4 t3 x1 x). apply aeq_trans with ({x := t3} ({x1 := t4} swap x0 x1 t0)).
                    ****** apply aeq_sym. apply m_subst_lemma; auto.
                    ****** apply aeq_m_subst_out. apply aeq_m_subst_neq; auto. apply aeq_refl. rewrite swap_symmetric. apply aeq_refl.
               **** apply refltrans_refl.
      * apply refl. apply aeq_m_subst_out. assumption.
  - case (x0 == x).
    + intro Heq. subst. repeat rewrite m_subst_abs_eq. apply rtrans with (n_abs x t2).
      ** apply step_n_abs. assumption.
      ** apply refl. apply aeq_refl.
    + intro Hneq. apply refltrans_composition with (let (z,_) := (atom_fresh (Metatheory.union (singleton x) (Metatheory.union (singleton x0) 
                                                                                                                (Metatheory.union (fv_nom t1) (Metatheory.union (fv_nom t2) (fv_nom t3)))))) in 
                                                    (n_abs z ({x := t3} swap x0 z t1))).
      * default_simp. apply refl. apply aeq_m_subst_abs_neq.
        ** symmetry; assumption.
        ** apply notin_union.
           *** repeat apply notin_union_2 in n. assumption.
           *** apply notin_union.
               **** simpl. apply notin_remove_2. apply notin_union_2 in n. apply notin_union_2 in n. apply notin_union_1 in n. assumption.
               **** apply notin_union_1 in n. assumption.
      * default_simp. apply refltrans_composition with (n_abs x1 ({x := t3} swap x0 x1 t2)).
        ** apply refltrans_n_abs. apply H. 
           *** rewrite swap_size_eq. reflexivity.
           *** rewrite swap_size_eq. reflexivity.
           *** apply ctx_beta_swap. assumption.
           *** apply pure_swap. assumption.
        ** apply refl. apply aeq_sym. apply aeq_m_subst_abs_neq.
           **** symmetry; assumption.
           **** apply notin_union.
                ***** repeat apply notin_union_2 in n. assumption.
                ***** apply notin_union.
                ****** apply notin_union_2 in n. apply notin_union_2 in n. apply notin_union_2 in n. apply notin_union_1 in n. simpl. apply notin_remove_2. assumption.
                ****** apply notin_union_1 in n. assumption.
  - repeat rewrite m_subst_app. apply refltrans_n_app_left. apply IHHbeta. inversion Hpure. assumption.
  - repeat rewrite m_subst_app. apply refltrans_n_app_right. apply IHHbeta. inversion Hpure. assumption.
  - inversion Hpure.
  - inversion Hpure.
Qed.

Corollary pure_beta_refltrans_m_subst_compat: forall t1 t2 t3 x,  pure t1 -> t1 ↠β t2 -> ({x := t3}t1) ↠β ({x := t3}t2).
Proof.
  intros t1 t2 t3 x Hpure Hbeta. induction Hbeta.
    - apply refl. apply aeq_m_subst_out. assumption.
    - apply refltrans_composition with ({x := t3} t2).
      + apply pure_beta_m_subst_compat; assumption.
      + apply IHHbeta. apply pure_beta_trans with t1; assumption. 
    - apply refltrans_composition with ({x := t3} t2).
      + apply refl. apply aeq_m_subst_out. assumption.
      + apply IHHbeta. apply aeq_pure in H; assumption.
Qed.

Corollary pure_refltrans_beta_m_subst_compat: forall t1 t2 t3 t4 x, pure t3 -> t1 ↠β t2 -> t3 ↠β t4 -> ({x := t1} t3) ↠β ({x := t2} t4).
Proof.
  intros t1 t2 t3 t4 x Hpure Hbeta1 Hbeta2. apply refltrans_composition with ({x := t2} t3).
    - apply refltrans_m_subst1; assumption.
    - apply pure_beta_refltrans_m_subst_compat; assumption.
Qed.
(* end hide *)

Lemma pure_m_subst_refltrans_beta_B: forall t1 t2 x, pure t1 -> pure t2 ->
                       ({x := B t2} B t1) ↠β (B ({x := t2} t1)).
Proof.
  induction t1 as [y | t1' y IH | t1' t2' IH1 IH2 | t1' t2' y IH2 IH1 ] using n_sexp_size_induction.
  - intros t2 x Hpure1 Hpure2. simpl. case (x == y).
    + intro Heq. subst. repeat rewrite m_subst_var_eq. apply refltrans_refl.
    + intro Hneq. repeat rewrite m_subst_var_neq; try assumption.
      * simpl. apply refltrans_refl.
      * symmetry; assumption.
      * symmetry; assumption.
  - intros t2 x Hpure1 Hpure2. simpl in *. case (x == y).
    + intro Heq. subst. repeat rewrite m_subst_abs_eq. simpl. apply refltrans_refl.
    + intro Hneq. apply refltrans_composition with (let (z,_) := (atom_fresh (Metatheory.union (singleton y) (Metatheory.union (singleton x) (Metatheory.union (fv_nom t2) (fv_nom t1'))))) in (n_abs z ({x := (B t2)} (swap y z (B t1'))))).
      * destruct (atom_fresh (Metatheory.union (singleton y) (Metatheory.union (singleton x) (Metatheory.union (fv_nom t2) (fv_nom t1'))))). apply refl. apply aeq_m_subst_abs_neq.
        ** assumption.
        ** apply notin_union.
           *** apply notin_B. do 2 apply notin_union_2 in n. apply notin_union_1 in n. assumption.
           *** apply notin_union.
               **** simpl. apply notin_remove_2. repeat apply notin_union_2 in n. apply notin_B. assumption.
               **** apply notin_union_2 in n. apply notin_union_1 in n. assumption.
      * destruct (atom_fresh (Metatheory.union (singleton y) (Metatheory.union (singleton x) (Metatheory.union (fv_nom t2) (fv_nom t1'))))). apply refltrans_composition with (n_abs x0 ({x := B t2} B (swap y x0 t1'))).
        ** apply refltrans_n_abs. apply refl. apply aeq_m_subst_out. apply aeq_swap_B.
        ** apply refltrans_composition with (n_abs x0 (B ({x := t2} swap y x0 t1'))).
           *** apply refltrans_n_abs. apply IH.
               **** rewrite swap_size_eq. simpl. lia.
               **** apply pure_swap. inversion Hpure1; subst. assumption.
               **** assumption.
           *** pose proof aeq_m_subst_abs_neq. simpl in *. apply refltrans_composition with (B (n_abs x0 ({x := t2} swap y x0 t1'))).
               **** simpl. apply refltrans_refl.
               **** apply refl. apply aeq_B. apply aeq_sym. apply H. 
                    ***** assumption.
                    ***** auto.
  - intros t2 x Hpure1 Hpure2. rewrite m_subst_app. generalize dependent t1'. intro t1'. case t1'.
    + intros x' IH Hpure. case (x == x').
      * intro Heq. subst. simpl ({x' := B t2} B (n_app (n_var x') t2')). rewrite m_subst_app. repeat rewrite m_subst_var_eq. apply refltrans_composition with (n_app (B t2) (B ({x' := t2} t2'))).
        ** apply refltrans_n_app_right. apply IH.
           *** simpl. lia.
           *** inversion Hpure; subst. assumption.
           *** assumption.
        ** apply n_app_refltrans_beta_B. 
      * intro Hneq. rewrite m_subst_var_neq.
        ** simpl. rewrite m_subst_app. rewrite m_subst_var_neq.
           *** apply refltrans_n_app_right. apply IH.
               **** simpl. lia.
               **** inversion Hpure; subst. assumption.
               **** assumption. 
           *** symmetry; assumption.
        ** symmetry; assumption.
    + intros x' t IH Hpure. inversion Hpure; subst. simpl (B (n_app (n_abs x' t) t2')). case (x == x').
      * intros Heq. subst. apply refltrans_composition with (B (n_app (n_abs x' t) ({x' := t2} t2'))).
        ** simpl. apply refltrans_composition with ({x' := ({x' := (B t2)} (B t2'))} B t).
           *** apply refl. apply aeq_double_m_subst. 
           *** apply refltrans_m_subst1. apply IH.
               **** simpl. lia.
               **** assumption.
               **** assumption.
        ** apply refl. apply aeq_B. apply aeq_app; try apply aeq_refl. rewrite aeq_m_subst_abs. rewrite eq_dec_refl. apply aeq_refl.           
      * intro Hneq. apply refltrans_composition with (let (z, _) := atom_fresh
                                                          (Metatheory.union (fv_nom t2) (Metatheory.union (fv_nom (n_abs x' t)) (singleton x))) in
                                          (B (n_app (n_abs z ({x := t2} swap x' z t)) ({x := t2} t2')))).
        ** destruct (atom_fresh (Metatheory.union (fv_nom t2) (Metatheory.union (fv_nom (n_abs x' t)) (singleton x)))) as [z]. simpl. 
           apply refltrans_composition with ({z := ({x := B t2} B t2')} ({x := B t2} swap x' z (B t))).
           *** apply refltrans_composition with ({x := B t2} ({z := B t2'} swap x' z (B t))).
               **** apply pure_beta_refltrans_m_subst_compat.
                    ***** apply pure_m_subst.
                    ****** apply pure_B. inversion H1; subst.  assumption.
                    ****** apply pure_B; assumption.
                    ***** apply refl. apply aeq_sym. destruct (x' == z).
                    ****** subst. rewrite swap_id. apply aeq_refl. 
                    ****** apply aeq_m_subst_neq.
                    ******* apply aeq_refl.
                    ******* symmetry; assumption.
                    ******* apply notin_B. apply notin_union_2 in n. apply notin_union_1 in n. simpl in n. apply notin_remove_1 in n. destruct n.
                    ******** contradiction.
                    ******** assumption.
                    ******* rewrite swap_symmetric. apply aeq_refl.
               **** apply refl. apply m_subst_lemma.
                    ***** repeat apply notin_union_2 in n. apply notin_singleton_1 in n. symmetry; assumption.
                    ***** apply notin_union_1 in n. apply notin_B. assumption.
           *** apply pure_refltrans_beta_m_subst_compat. 
               **** apply pure_m_subst.
                    ***** apply pure_swap. inversion H1; subst. apply pure_B. assumption.
                    ***** apply pure_B. assumption.
               **** apply IH.
                    ***** simpl. lia.
                    ***** assumption.
                    ***** assumption. 
               **** apply refltrans_composition with ({x := B t2} B (swap x' z t)).
                    ***** apply refl. apply aeq_m_subst_out. apply aeq_swap_B.
                    ***** apply IH.
                    ****** simpl. rewrite swap_size_eq. lia.
                    ****** apply pure_swap. inversion H1; subst. assumption.
                    ****** assumption.
        ** destruct (atom_fresh (Metatheory.union (fv_nom t2) (Metatheory.union (fv_nom (n_abs x' t)) (singleton x)))) as [z]. apply refl. apply aeq_B. apply aeq_app.
           *** apply aeq_sym. apply aeq_m_subst_abs_neq; assumption.
           *** apply aeq_refl.
    + intros t t' IH Hpure. repeat rewrite m_subst_app. change (B (n_app (n_app t t') t2')) with (n_app (B (n_app t t')) (B t2')). rewrite m_subst_app. change (B (n_app (n_app ({x := t2} t) ({x := t2} t')) ({x := t2} t2'))) with ((n_app (B (n_app ({x := t2} t) ({x := t2} t'))) (B ({x := t2} t2')))). apply refltrans_n_app.
      * specialize (IH (n_app t t')). apply refltrans_composition with (B ({x := t2} n_app t t')).
        ** apply IH.
           *** simpl. lia.
           *** inversion Hpure; subst. assumption.
           *** assumption.
        ** rewrite m_subst_app. apply refltrans_refl. 
      * apply IH.
        ** simpl. lia.
        ** inversion Hpure; subst. assumption.
        ** assumption.
    + intros t x' t' IH Hpure. inversion Hpure; subst. inversion H1.
  - intros t x Hpure. inversion Hpure.
Qed.
(**
%\begin{proofbox}% The proof is by induction on the size of [t1]. The first interesting case is when [t1] is an application $t_{11}\ t_{12}$, where we need to prove that %\begin{center}$\metasub{(B (t_{11}\ t_{12}))}{x}{B\ t_2} \tto_{\beta} B (\metasub{(t_{11}\ t_{12})}{x}{t_2})$\end{center}% We proceed by case analysis on $t_{11}$. If $t_{11}$ is the variable $x$, then the goal becomes %\begin{center}$(B\ t_2)\ (\metasub{(B\ t_{12})}{x}{B\ t_2}) \tto_{\beta} B\ (t_2\ (\metasub{t_{12}}{x}{t_2}))$\end{center}% which is proved by the reduction
%\[\begin{array}{rl}
(B\ t_2)\ (\metasub{(B\ t_{12})}{x}{B\ t_2}) & \stackrel{(\sf i.h.)}{\tto_{\beta}} (B\ t_2)\ (B(\metasub{t_{12}}{x}{t_2}))\\[1ex]
& \stackrel{(\diamond)}{\tto_{\beta}} B\ (t_2\ (\metasub{t_{12}}{x}{t_2}))
\end{array}\]
\noindent% where the first step applies the induction hypothesis to $t_{12}$ in the argument of the application (Lemma %\rocqsrc*{ZtoConfl_nom.refltrans_n_app_right}{\coqdoclemma{refltrans\_n\_app\_right}}%), and ($\diamond$) is Lemma %\rocqsrc*{beta_nom.n_app_refltrans_beta_B}{\coqdoclemma{n\_app\_refltrans\_beta\_B}}%.

%\par\smallskip\noindent The other non-trivial case is when $t_{11}$ is an abstraction $\lambda_y.t_{11}'$ (the remaining cases follow directly from the induction hypothesis). By definition of $B$, the goal is
\begin{center}$\metasub{(\metasub{(B\ t_{11}')}{y}{B\ t_{12}})}{x}{B\ t_2} \tto_{\beta} B (\metasub{((\lambda_y.t_{11}')\ t_{12})}{x}{t_2})$\end{center}
\noindent If $x = y$, the result follows from Lemma \rocqsrc*{msubst.aeq_double_m_subst}{\coqdoclemma{aeq\_double\_m\_subst}} and the induction hypothesis applied to $t_{12}$. If $x \neq y$, let $z$ be a fresh name. Then
{\small\[\begin{array}{l}
\metasub{(\metasub{(B\ t_{11}')}{y}{B\ t_{12}})}{x}{B\ t_2}\\[1ex]
\quad =_{\alpha} \metasub{(\metasub{(\swap{y}{z}{(B\ t_{11}')})}{x}{B\ t_2})}{z}{\metasub{(B\ t_{12})}{x}{B\ t_2}}\\[1ex]
\quad \stackrel{(\star)}{\tto_{\beta}} \metasub{(B(\metasub{(\swap{y}{z}{t_{11}'})}{x}{t_2}))}{z}{B(\metasub{t_{12}}{x}{t_2})}\\[1ex]
\quad =_{\alpha} B (\metasub{((\lambda_y.t_{11}')\ t_{12})}{x}{t_2})
\end{array}\]}
\noindent where the first $\alpha$-equivalence step renames $y$ to $z$ and applies the Substitution Lemma (\rocqsrc*{msubst.m_subst_lemma}{\coqdoclemma{m\_subst\_lemma}}) formalized in \cite{limaFormalizedExtensionSubstitution2023}; ($\star$) applies the induction hypothesis to $t_{12}$ and to $\swap{y}{z}{t_{11}'}$, which has the same size as $t_{11}'$ (Lemma \rocqsrc*{beta_nom.pure_refltrans_beta_m_subst_compat}{\coqdoclemma{pure\_refltrans\_beta\_m\_subst\_compat}}); and the last step follows from the definition of $B$ and Lemma \rocqsrc*{msubst.aeq_m_subst_abs_neq}{\coqdoclemma{aeq\_m\_subst\_abs\_neq}}.
%$\hfill\Box$
%\end{proofbox}% *)

(* begin hide *)
Lemma refltrans_beta_aeq_beta: forall t1 t2 t3, (t1 ↠β t2) -> (t2 =α t3) -> t1 ↠β t3.
Proof.
  intros t1 t2 t3 Hrefl Haeq. apply refltrans_composition with t2.
  - assumption.
  - apply refl. assumption.
Qed.

(* tbr
Lemma beta_n_abs_alpha: forall t t' x, n_abs x t →β t' -> exists y t'', t' = n_abs y t''.
Proof.  
  intros t t' x H. remember (n_abs x t) as t''. induction H.
  - inversion H; subst. apply aeq_n_abs in H0. destruct H0 as [y Habs]. destruct Habs as [t'' Habs]. rewrite Habs in H1. inversion H1.
  - inversion Heqt''; subst. exists x, t2. reflexivity.
  - inversion Heqt''.
  - inversion Heqt''.
  - inversion Heqt''.
  - inversion Heqt''.
Qed. *)

Lemma beta_n_abs: forall t t' x, n_abs x t →β t' -> exists t'', t' = n_abs x t''.
Proof.  
  intros t t' x H. remember (n_abs x t) as t''. induction H.
  - inversion H; subst. apply aeq_n_abs in H0. destruct H0 as [y Habs]. destruct Habs as [t'' Habs]. rewrite Habs in H1. inversion H1.
  - inversion Heqt''; subst. exists t2. reflexivity.
  - inversion Heqt''.
  - inversion Heqt''.
  - inversion Heqt''.
  - inversion Heqt''.
Qed.

Lemma n_abs_step_beta: forall t1 t2 x, n_abs x t1 →β n_abs x t2 -> t1 →β t2.
Proof.
  intros t1 t2 x H. unfold beta_ctx in H. inversion H.
  - clear H1 H2 H. inversion H0. apply aeq_n_abs in H. destruct H as [y H]. destruct H as [t'' H]. rewrite H in H1. inversion H1.
  - assumption.
Qed.

Lemma fv_nom_beta: forall t1 t2 x, x `notin` fv_nom t1 -> t1 →β t2 -> x `notin` fv_nom t2.
Proof.
  intros t1 t2 x Hnotin Hbeta. induction Hbeta.
  - inversion H; subst. inversion H1; subst. apply aeq_fv_nom in H0. simpl in H0. apply aeq_fv_nom in H2. simpl in H2. rewrite H0 in Hnotin. rewrite <- H2. clear H H0 H1 H2. apply fv_nom_remove.
    + apply notin_union_2 in Hnotin. assumption.
    + apply notin_union_1 in Hnotin. assumption.
  - simpl in *. apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin].
    + subst. apply notin_remove_3. reflexivity.
    + apply notin_remove_2. apply IHHbeta. assumption.
  - simpl in *. apply notin_union.
    + apply notin_union_1 in Hnotin. apply IHHbeta. assumption.
    + apply notin_union_2 in Hnotin. assumption.
  - simpl in *. apply notin_union.
    + apply notin_union_1 in Hnotin. assumption.
    + apply notin_union_2 in Hnotin. apply IHHbeta. assumption.
  - simpl in *. apply notin_union.
    + apply notin_union_1 in Hnotin. apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin].
      * subst. apply notin_remove_3. reflexivity.
      * apply notin_remove_2. apply IHHbeta. assumption.
    + apply notin_union_2 in Hnotin. assumption.
  - simpl in *. apply notin_union.
    + apply notin_union_1 in Hnotin. assumption.
    + apply notin_union_2 in Hnotin. apply IHHbeta. assumption.
Qed.

Lemma refltrans_n_abs_step_beta: forall t1 t2 x y, n_abs x t1 ↠β n_abs y t2 -> t1 ↠β (swap x y t2).
Proof.
  intros t1 t2 x y H. remember (n_abs x t1) as t. remember (n_abs y t2) as t'. apply eq_aeq in Heqt. apply eq_aeq in Heqt'. generalize dependent y. generalize dependent x. generalize dependent t2. generalize dependent t1. induction H.
  - intros t3 t4 x H1 y H2. apply refl.
    assert (Haeq: n_abs x t3 =α n_abs y t4).
    {
      apply aeq_trans with t1.
      - apply aeq_sym; assumption.
      - rewrite H2 in H. assumption.
    }
    inversion Haeq; subst.
    + rewrite swap_id. assumption.
    + rewrite (swap_symmetric _ x y). assumption.
  - intros t4 t5 x Haeq1 y Haeq2. apply aeq_sym in Haeq1. assert (Haeq1' := Haeq1).
    apply aeq_n_abs in Haeq1. destruct Haeq1 as [z Haeq1]. destruct Haeq1 as [t6 Haeq1]. subst. assert (Hbeta := H).
    assert (Hrefl: t2 ↠β n_abs y t5).
    {
     apply refltrans_beta_aeq_beta with t3; assumption. 
    }
    apply refltrans_composition with (swap x z t6).
    + apply refl. inversion Haeq1'; subst.
      * rewrite swap_id. assumption.
      * rewrite (swap_symmetric _ x z). assumption.
    + apply beta_n_abs in H. destruct H as [t7 H]. inversion Haeq1'; subst.
      * rewrite swap_id. apply refltrans_composition with t7. apply rtrans with t7.
        ** apply n_abs_step_beta in Hbeta. assumption.
        ** apply refl. apply aeq_refl.
        ** apply IHrefltrans.
           *** apply aeq_refl.
           *** assumption.
      * apply rtrans with (swap x z t7).
        ** apply n_abs_step_beta in Hbeta. apply ctx_beta_swap. assumption.
        ** apply IHrefltrans.
           *** apply aeq_sym. rewrite (swap_symmetric _ x z). apply aeq_abs_swap.
               **** assumption.
               **** apply n_abs_step_beta  in Hbeta. apply fv_nom_beta with t6; assumption.
           *** assumption.              
  - intros t4 t5 x H1 y H2.
    assert (Haeq: n_abs x t4 =α t2).
    {
      apply aeq_trans with t1.
      - apply aeq_sym; assumption.
      - assumption.
    }
    assert (Haeq' := Haeq). apply aeq_n_abs in Haeq. destruct Haeq as [z Haeq]. destruct Haeq as [t6 Haeq]. subst. inversion Haeq'; subst.
    + apply refltrans_composition with t6.
      * apply refl. assumption.
      * apply IHrefltrans.
      ** apply aeq_refl.
      ** assumption.
    + apply refltrans_composition with (swap z x t6).
      * apply refl. assumption.
      * apply IHrefltrans.
        ** apply aeq_abs_diff.
           *** symmetry; assumption.
           *** apply notin_fv_nom_remove_swap_inc. assumption.
           *** rewrite (swap_symmetric _ x z). rewrite swap_involutive. apply aeq_refl.
        ** assumption.
Qed.

Lemma beta_implies_refltrans_B: forall t1 t2, pure t1 -> (t1 →β t2) -> (B t1) ↠β (B t2). 
Proof. 
  intros t1 t2 Hpure Hbeta. induction Hbeta.
  - inversion H; subst. inversion H1; subst. apply refltrans_composition with (B (n_app (n_abs x t0) t3)).
    + apply refl. apply aeq_B. assumption.
    + simpl. apply refltrans_composition with (B ({x := t3} t0)).
      * assert (Hpure2: pure(n_app (n_abs x t0) t3)). 
        ** apply aeq_pure with t1; assumption.
        ** inversion Hpure2. inversion H5. apply pure_m_subst_refltrans_beta_B; assumption.
      * apply refl. apply aeq_B. assumption.
  - simpl. apply refltrans_n_abs. apply IHHbeta. inversion Hpure; subst. assumption.
  - inversion Hbeta; subst.
    + inversion H; subst. inversion H1; subst. apply refltrans_composition with (B (n_app (n_app (n_abs x t0) t3) t2)).
      * apply refl. apply aeq_B. apply aeq_app.
        ** assumption.
        ** apply aeq_refl.
      * apply refltrans_composition with (B (n_app ({x := t3} t0) t2)).
        ** change (B (n_app (n_app (n_abs x t0) t3) t2) ) with (n_app (B (n_app (n_abs x t0) t3)) (B t2)). simpl (B (n_app (n_abs x t0) t3)). apply refltrans_composition with (n_app (B ({x := t3} t0)) (B t2)).
           *** apply refltrans_n_app.
               **** assert (Hpure2: pure(n_app (n_abs x t0) t3)). 
                    ***** inversion Hpure. apply aeq_pure with t1; assumption.
                    ***** inversion Hpure2. inversion H5. apply pure_m_subst_refltrans_beta_B; assumption.
               **** apply refl. apply aeq_refl.
           *** apply n_app_refltrans_beta_B.
        ** apply refl. apply aeq_B. apply aeq_app.
           *** assumption.
           *** apply aeq_refl.
    + inversion Hpure; subst. apply IHHbeta in H2. simpl in *. apply pure_refltrans_beta_m_subst_compat. 
      * apply pure_B. inversion Hpure; subst. inversion H4; subst. assumption.
      * apply refl. apply aeq_refl.
      * clear IHHbeta Hpure H H3. replace (B t3) with (swap x x (B t3)).
        ** apply refltrans_n_abs_step_beta. assumption.
        ** rewrite swap_id. reflexivity.
    + change (B (n_app (n_app t0 t3) t2)) with (n_app (B (n_app t0 t3)) (B t2)). change (B (n_app (n_app t1'0 t3) t2)) with (n_app (B (n_app t1'0 t3)) (B t2)). apply refltrans_n_app.
      * apply IHHbeta. inversion Hpure; subst. assumption.
      * apply refl. apply aeq_refl.
    + change (B (n_app (n_app t0 t3) t2)) with (n_app (B (n_app t0 t3)) (B t2)). change (B (n_app (n_app t0 t2') t2)) with (n_app (B (n_app t0 t2')) (B t2)). apply refltrans_n_app.
      * apply IHHbeta. inversion Hpure; subst. assumption.
      * apply refl. apply aeq_refl.
    + inversion Hpure; subst. inversion H2.
    + inversion Hpure; subst. inversion H2.
  - generalize dependent t2'. generalize dependent t2. case t1.
    + intros x t2 Hpure t2' Hbeta IH. simpl. apply refltrans_n_app.
      * apply refl. apply aeq_refl.
      * apply IH. inversion Hpure; subst. assumption.
    + intros x t t2 Hpure t2' Hbeta IH. simpl. apply refltrans_m_subst1. apply IH. inversion Hpure; subst. assumption.
    + intros t0 t2 t3 Hpure t2' Hbeta IH. change (B (n_app (n_app t0 t2) t3)) with (n_app (B (n_app t0 t2)) (B t3)). change (B (n_app (n_app t0 t2) t2')) with (n_app (B (n_app t0 t2)) (B t2')). apply refltrans_n_app.
      * apply refl. apply aeq_refl.
      * apply IH. inversion Hpure; subst. assumption.
    + intros t0 x t2 t3 Hpure t2' Hbeta IH. inversion Hpure; subst. inversion H1.
  - inversion Hpure.
  - inversion Hpure.
Qed.

Corollary refltrans_beta_B: forall t1 t2, pure t1 -> t1 ↠β t2 -> B t1 ↠β B t2.
Proof.
  intros t1 t2 Hpure Hbeta. induction Hbeta.
  - apply refl. apply aeq_B. assumption.
  - apply refltrans_composition with (B t2).
    + apply beta_implies_refltrans_B; assumption.
    + apply IHHbeta. apply pure_beta_trans with t1; assumption.
  - apply refltrans_composition with (B t2).
    + apply refl. apply aeq_B. assumption.
    + apply IHHbeta. apply aeq_pure in H; assumption.
Qed.
(* end hide *)
