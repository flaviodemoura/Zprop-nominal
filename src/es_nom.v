(* begin hide *)
From Stdlib Require Export Arith Lia.
Require Export Metalib.Metatheory.
Require Export Metalib.LibDefaultSimp.
Require Export Metalib.LibLNgen.

Require Import infra_nom.
Require Import aeq_equiv_es.
Require Import msubst.
Require Import ZtoConfl_nom.
Require Export beta_nom.
(* end hide *)

(** * A confluence framework for calculi with explicit substitutions

A calculus with explicit substitutions on [n_sexp] terms is given here by a rewrite relation [S] (its substitution rules), together with the standard $b$-rule $(\lambda_x.t)\ u \to \esub{t}{x}{u}$. Its reduction [es_red S] is the contextual closure of the $b$-rule and of [S], both applied modulo $\alpha$-equivalence at the redex.

The main result of this file, [es_confluent], states that [es_red S] is confluent as soon as [S] satisfies two conditions:
- full simulation ([s_sim]): on a pure body, an explicit substitution reduces to the corresponding metasubstitution, [[x := t2] t1 ↠s {x := t2} t1];
- projection ([s_proj]): each rule of [S] is collapsed by the complete permutation [P], i.e. [S t u] implies [P t =α P u].

The proof follows %\cite{nakazawaCompositionalConfluenceProofs2016}%: [es_red S] has the compositional Z property, with $f_1 = P$ and $f_2 = B$. *)

(** ** The complete permutation [P]

[P] replaces every explicit substitution by the corresponding metasubstitution. It depends only on the syntax and on the metasubstitution, not on the rules of any calculus. *)

Fixpoint P (t : n_sexp) :=
  match t with
  | n_var x => n_var x
  | n_abs x t1 => n_abs x (P t1)
  | n_app t1 t2 => n_app (P t1) (P t2)
  | n_sub t1 x t2 => {x := (P t2)}(P t1)
  end.

Lemma pure_P: forall t, pure (P t).
Proof.
  induction t.
  - simpl. apply pure_var.
  - simpl. apply pure_abs. assumption.
  - simpl. apply pure_app; assumption.
  - simpl. apply pure_m_subst; assumption.
Qed.

(* begin hide *)
Lemma notin_P: forall t x, x `notin` fv_nom t -> x `notin` fv_nom (P t).
Proof.
  induction t as [ y | y t1 IHt1 | t1 IHt1 t2 IHt2 | t1 IHt1 y t2 IHt2].
  - intros x Hnotin. simpl in *. assumption.
  - intros x Hnotin. simpl in *. apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin].
    + subst. apply notin_remove_3. reflexivity.
    + apply notin_remove_2. apply IHt1. assumption. 
  - intros x Hnotin. simpl in *. apply notin_union.
    + apply notin_union_1 in Hnotin. apply IHt1; assumption.
    + apply notin_union_2 in Hnotin. apply IHt2; assumption.
  - intros x Hnotin. simpl in *. pose proof Hnotin as Hnotin'. apply notin_union_1 in Hnotin. apply notin_union_2 in Hnotin'. unfold m_subst. pose proof in_or_notin as Hor. specialize (Hor x (fv_nom (P t1))). destruct Hor.
    + apply fv_nom_remove.
      * apply IHt2; assumption.
      * apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin]. 
        ** subst. apply notin_remove_3; reflexivity.
        ** apply notin_remove_2. apply IHt1. assumption. 
    + apply fv_nom_remove.
      * apply IHt2; assumption.
      * apply notin_remove_1 in Hnotin. destruct Hnotin as [Heq | Hnotin].
        ** subst. apply notin_remove_3; reflexivity.
        ** apply notin_remove_2. apply IHt1. assumption.
Qed.
(* end hide *)

Lemma aeq_swap_P: forall t x y, (P (swap x y t)) =α (swap x y (P t)).
Proof.
  induction t as [ z | z t1 IHt1 | t1 IHt1 t2 IHt2 | t1 IHt1 z t2  IHt2].
  - intros x y. simpl. apply aeq_refl.
  - intros x y. simpl. apply aeq_abs_same. apply IHt1.
  - intros x y. simpl. apply aeq_app.
    + apply IHt1.
    + apply IHt2.
  - intros x y. simpl. apply aeq_trans with  ({vswap x y z := (swap x y (P t2))} (swap x y (P t1))).
    + apply aeq_m_subst_eq.
      * apply IHt1.
      * apply IHt2.
    + apply aeq_sym. apply aeq_swap_m_subst.
Qed.

Lemma aeq_P: forall t1 t2, t1 =α t2 -> (P t1) =α (P t2).
Proof.
  induction 1.
  - apply aeq_refl.
  - simpl. apply aeq_abs_same. apply IHaeq.
  - simpl. apply aeq_abs_diff.
    + assumption.
    + apply notin_P. assumption.
    + apply aeq_trans with (P (swap y x t2)).
      * assumption.
      * apply aeq_swap_P.
  - simpl. apply aeq_app; assumption.
  - simpl. apply aeq_m_subst_eq; assumption.
  - simpl. apply aeq_m_subst_neq.
    + assumption.
    + assumption.
    + apply notin_P. assumption.
    + apply aeq_trans with (P (swap y x t1')).
      * assumption.
      * rewrite (swap_symmetric _ y x). apply aeq_swap_P.
Qed.

(** %\noindent% Lemma [aeq_swap_P] is proved by induction on [t], and Lemma [aeq_P], by induction on the derivation [t1 =α t2]. We omit their proofs to save space. *)

(** ** The $b$-rule *)

Inductive betax : Rel n_sexp :=
 | step_betax : forall (t1 t2: n_sexp) (x: atom),
     betax (n_app  (n_abs x t1) t2)  ([x:=t2]t1).

Notation betax_aeq := (aeq_rule betax).
Notation betax_aeq_step := (aeq_rule_step betax).
Definition betax_ctx t u := ctx betax_aeq t u.
Notation "t →b u" := (betax_ctx t u) (at level 60).
Notation "t ↠b u" := (refltrans betax_ctx t u) (at level 60).

(* begin hide *)
Lemma b_refltrans_beta_P: forall t1 t2, t1 →b t2 -> (P t1) ↠β (P t2).
Proof.
  intros t1 t2 H. induction H.
  - inversion H; subst. inversion H1; subst. apply refltrans_composition with (P(n_app (n_abs x t0) t3)).
    + apply refl. apply aeq_P. assumption.
    + apply rtrans with (P([x := t3] t0)).
      * simpl. apply step_redex. apply beta_aeq_step with (n_app (n_abs x (P t0)) (P t3)) ({x := P t3} P t0).
        ** apply aeq_refl.
        ** apply step_beta.
        ** apply aeq_refl.
      * apply refl. apply aeq_P. assumption.
  - simpl. apply refltrans_n_abs. assumption.
  - simpl. apply refltrans_n_app_left. assumption.
  - simpl. apply refltrans_n_app_right. assumption.
  - simpl. apply pure_beta_refltrans_m_subst_compat.
    + apply pure_P. 
    + assumption.
  - simpl. apply refltrans_m_subst1. assumption.
Qed.    
(* end hide *)

(** ** The generic confluence proof *)

Section ExplicitSubstitutions.

(** The substitution rules of the calculus: *)
Variable S: Rel n_sexp.

Definition s_ctx t u := ctx (aeq_rule S) t u.
Notation "t →s u" := (s_ctx t u) (at level 60).
Notation "t ↠s u" := (refltrans s_ctx t u) (at level 60).

Definition es_red t u := ctx (aeq_rule betax !_! aeq_rule S) t u.
Notation "t →es u" := (es_red t u) (at level 60).
Notation "t ↠es u" := (refltrans es_red t u) (at level 60).

(* begin hide *)
Lemma b_rule: forall t u, t →b u -> t →es u.
Proof. intros t u. apply ctx_mono. intros. apply union_left. assumption. Qed.

Lemma s_rule: forall t u, t →s u -> t →es u.
Proof. intros t u. apply ctx_mono. intros. apply union_right. assumption. Qed.
(* end hide *)

Lemma es_union: forall t u, t →es u <-> (t →b u \/ t →s u).
Proof.
  intros t u. unfold es_red. rewrite ctx_union. rewrite union_or. reflexivity.
Qed.

(* begin hide *)
Lemma refltrans_es_b: forall t u, t ↠b u -> t ↠es u.
Proof. apply refltrans_mono. apply b_rule. Qed.

Lemma refltrans_es_s: forall t u, t ↠s u -> t ↠es u.
Proof. apply refltrans_mono. apply s_rule. Qed.

Lemma refltrans_n_sub_es: forall (t1 t2 t3 t4: n_sexp) (x : atom), t1 ↠es t3 -> t2 ↠es t4 -> ([x := t1] t2) ↠es ([x := t3] t4).
Proof. intros. apply refltrans_n_sub; assumption. Qed.
(* end hide *)

(** As in [same_closure], applying $\alpha$-equivalence at the redex or to the whole term gives the same reflexive-transitive closure: *)
Theorem es_closure_kesner: forall t u, t ↠es u <-> refltrans (kstep (betax !_! S)) t u.
Proof.
  intros t u. rewrite <- same_closure. split; apply refltrans_mono; apply ctx_mono; intros a b H; apply aeq_rule_union; assumption.
Qed.

(** The two conditions on the substitution rules: *)
Hypothesis s_sim: forall t1 x t2, pure t1 -> ([x := t2]t1) ↠s ({x := t2}t1).
Hypothesis s_proj: forall t u, S t u -> P t =α P u.

(** The projection condition, stated on rules, extends to the contextual closure: *)
Lemma s_P: forall t1 t2, (t1 →s t2) -> (P t1) =α (P t2).
Proof.
  intros t1 t2 H. induction H.
  - inversion H as [t t' u u' H1 H2 H3 Ht Hu]; subst. apply aeq_trans with (P t').
    + apply aeq_P. assumption.
    + apply aeq_trans with (P u').
      * apply s_proj. assumption.
      * apply aeq_P. assumption.
  - simpl. apply aeq_abs_same. assumption.
  - simpl. apply aeq_app; [assumption | apply aeq_refl].
  - simpl. apply aeq_app; [apply aeq_refl | assumption].
  - simpl. apply aeq_m_subst_eq; [assumption | apply aeq_refl].
  - simpl. apply aeq_m_subst_eq; [apply aeq_refl | assumption].
Qed.

Lemma refltrans_P: forall t, t ↠s (P t).
Proof.
  induction t.
    - simpl. apply refltrans_refl.
    - simpl. apply refltrans_n_abs. assumption.
    - simpl. apply refltrans_n_app; assumption.
    - simpl. apply refltrans_composition with ([x :=  t2] P t1).
      + apply refltrans_n_sub_out. assumption.
      + apply refltrans_composition with ([x := P t2] P t1).
        * apply refltrans_n_sub_in. assumption.
        * apply s_sim. apply pure_P.
(** %\begin{proofbox}% The proof is by induction on [t]. The interesting case is when [t] is an explicit substitution, i.e., [t] = $\esub{t_1}{x}{t_2}$. In this case, we have to show that %\[\esub{t_1}{x}{t_2} \tto_x P(\esub{t_1}{x}{t_2})\]%
%\noindent% where $P(\esub{t_1}{x}{t_2}) = \metasub{(P\ t_1)}{x}{P\ t_2}$ by definition of $P$. This is done as follows:
%\begin{mathpar}{\scriptsize 
 \inferrule*[right={(T)}]{\inferrule{(\star)}{\esub{t_1}{x}{t_2} \tto_x \esub{(P\ t_1)}{x}{P\ t_2}} \and \inferrule{(\star\star)}{\esub{(P\ t_1)}{x}{P\ t_2} \tto_x \metasub{(P\ t_1)}{x}{P\ t_2}}}{\esub{t_1}{x}{t_2} \tto_x \metasub{(P\ t_1)}{x}{P\ t_2}}}
\end{mathpar}
\noindent% where (T) is a transitivity step, $(\star)$ follows from the induction hypothesis for $t_1$ and $t_2$, since $\tto_x$ is compatible with explicit substitutions, and $(\star\star)$ follows from Lemma [s_sim], since $P\ t_1$ is pure by Lemma [pure_P]. $\hfill\Box$ %\end{proofbox}% *)
Qed.

Lemma pure_refltrans_B: forall t, pure t ->  t ↠es (B t).
Proof.
  induction t as [x | t1 x IH | t1 t2 IH1 IH2 | t1 t2 x IH2 IH1 ] using n_sexp_size_induction.
    - (* var *) intro Hpure. simpl. apply refltrans_refl.
    - (* abs *) intro Hpure. simpl. apply refltrans_n_abs. apply IH.
      + simpl. lia.
      + inversion Hpure; subst. assumption.
    - (* app *) intro Hpure. inversion Hpure; subst. destruct t1 eqn:Ht1.
      + simpl. apply refltrans_n_app_right. apply IH1.
        * simpl. lia.
        * assumption.
      + simpl. apply refltrans_composition with (n_app (B (n_abs x n)) t2).
        * apply refltrans_n_app_left. apply IH1.
          ** simpl. lia.
          ** assumption.
        * apply refltrans_composition with (n_app (B (n_abs x n)) (B t2)).
          ** apply refltrans_n_app_right. apply IH1.
             *** simpl. lia.
             *** assumption.
          ** apply refltrans_composition with ([x := B t2](B n)).
             *** apply refltrans_es_b. apply rtrans with ([x := B t2] B n); try apply refltrans_refl. apply step_redex. apply betax_aeq_step with (n_app (n_abs x (B n)) (B t2)) ([x := B t2] B n).
                **** apply aeq_refl.
                **** apply step_betax.
                **** apply aeq_refl.
             *** apply refltrans_es_s. apply s_sim. apply pure_B. inversion H1; subst. assumption.
      + change (B (n_app (n_app n1 n2) t2)) with (n_app (B (n_app n1 n2)) (B t2)). apply refltrans_n_app.
        * apply IH1.
          ** simpl. lia.
          ** assumption.
        * apply IH1.
          ** simpl. lia.
          ** assumption.
      + inversion H1.
    - intro Hpure. inversion Hpure.
Qed.
(** %\begin{proofbox}% The proof is by induction on the size of the term [t]. The interesting case is when [t] is an application, i.e., [t] = $t_1\ t_2$, and we have to show that $t_1\ t_2 \tto_{lx} B(t_1\ t_2)$. If $t_1$ is not an abstraction, then $B(t_1\ t_2) = B(t_1)\ B(t_2)$ and we are done by the induction hypothesis. If $t_1$ is an abstraction, say $t_1 = \lambda_x.t_1'$, then we have to show that %\[(\lambda_x.t_1')\ t_2 \tto_{lx} B((\lambda_x.t_1')\ t_2) = \metasub{(B\ t_1')}{x}{(B\ t_2)}\]%
whose derivation is as follows:
%\begin{mathpar}{\scriptsize \inferrule*[right={(T)}]{\inferrule*[right={($\nabla$)}]{\inferrule*[right={(def. $B$)}]{\inferrule*[Right={(i.h.)}]{~}{\lambda_x.t_1' \tto_{lx} \lambda_x.B(t_1')}}{\lambda_x.t_1' \tto_{lx} B(\lambda_x.t_1')}}{(\lambda_x.t_1')\ t_2 \tto_{lx} (B(\lambda_x.t_1'))\ t_2} \and \inferrule{(\star)}{(B(\lambda_x.t_1'))\ t_2 \tto_{lx} \metasub{(B\ t_1')}{x}{(B\ t_2)}}}{(\lambda_x.t_1')\ t_2 \tto_{lx} \metasub{(B\ t_1')}{x}{(B\ t_2)}}}
\end{mathpar}
\noindent% where ($\nabla$) is an application of Lemma %\rocqsrc*{ZtoConfl_nom.refltrans_n_app_left}{\coqdoclemma{refltrans\_n\_app\_left}}% and $(\star)$ is proved as follows:
%\begin{mathpar}{\scriptsize
\inferrule*[right={(T)}]{
(\star\star) \and \inferrule{(\dagger)}{(B(\lambda_x.t_1'))\ (B\ t_2) \tto_{lx} \metasub{(B\ t_1')}{x}{(B\ t_2)}}}
{(B(\lambda_x.t_1'))\ t_2 \tto_{lx} \metasub{(B\ t_1')}{x}{(B\ t_2)}}}
\end{mathpar}
\noindent% where (T) is a transitivity step and ($\star\star$) is given by:

%\begin{mathpar}{\scriptsize
\inferrule*[left={($\diamond$)}]{\inferrule*[right={(i.h.)}]{~}{t_2 \tto_{lx} (B\ t_2)}}{(B(\lambda_x.t_1'))\ t_2 \tto_{lx} (B(\lambda_x.t_1'))\ (B\ t_2)}}
\end{mathpar}
\noindent% where ($\diamond$) is an application of Lemma %\rocqsrc*{ZtoConfl_nom.refltrans_n_app_right}{\coqdoclemma{refltrans\_n\_app\_right}}%. Finally, ($\dagger$) is given by the reduction:
%\[(B(\lambda_x.t_1'))\ (B\ t_2) \to_{b} \esub{(B\ t_1')}{x}{B\ t_2} \stackrel{(\star\star\star)}{\tto_{lx}} \metasub{(B\ t_1')}{x}{(B\ t_2)}\]
\noindent% where ($\star\star\star$) follows from Lemma [s_sim], since $B\ t_1'$ is pure by Lemma %\rocqsrc*{beta_nom.pure_B}{\coqdoclemma{pure\_B}}%. $\hfill\Box$ %\end{proofbox}% 

*)

(** On pure terms, every $\beta$-step can be simulated by a $\tto_{lx}$-reduction. This allows us to reduce the proof of %(\ref{eq:lx:beta})% to a statement about $\beta$-reduction: *)

Lemma pure_beta_es: forall t1 t2, pure t1 -> (t1 →β t2) -> (t1 ↠es t2).
Proof.
  intros t1 t2 Hpure1 H. induction H.
    - inversion H; subst. inversion H1; subst. apply refltrans_composition with (n_app (n_abs x t0) t3).
      + apply refl. assumption.
      + apply refltrans_composition with ({x := t3} t0).
        * apply rtrans with ([x := t3] t0).
          ** apply b_rule. apply step_redex. apply betax_aeq_step with (n_app (n_abs x t0) t3) ([x := t3] t0); try apply aeq_refl. apply step_betax.
          ** apply refltrans_es_s. apply s_sim. assert (Hpure3: pure (n_app (n_abs x t0) t3)).
            *** apply aeq_pure with t1; assumption.
            *** inversion Hpure3.  inversion H5. assumption. 
        * apply refl. assumption.
    - apply refltrans_n_abs. inversion Hpure1. apply IHctx; assumption.
    - apply refltrans_n_app_left. inversion Hpure1. apply IHctx; assumption.
    - apply refltrans_n_app_right. inversion Hpure1. apply IHctx; assumption.
    - inversion Hpure1.
    - inversion Hpure1.
Qed.

(* begin hide *)
Corollary pure_refltrans_beta_es: forall t1 t2, pure t1 -> (t1 ↠β t2) -> (t1 ↠es t2).
Proof.
  intros t1 t2 H H1. induction H1.
    - apply refl. assumption.
    - apply refltrans_composition with t2.
      + apply pure_beta_es; try assumption.
      + apply IHrefltrans. pose proof pure_beta_trans. apply (pure_beta_trans _ t2) in H; assumption.
    - apply refltrans_composition with t2.
      + apply refl. assumption.
      + apply IHrefltrans. apply aeq_pure with t1; assumption.
Qed.

Lemma refltrans_n_app_B_es: forall t1 t2, pure t1 -> n_app (B t1) (B t2) ↠es (B (n_app t1 t2)).
Proof.
  induction t1.
  - intros t2 Hpure. simpl. apply refltrans_n_app_right. apply refl. apply aeq_refl.
  - intros t2 Hpure. simpl. apply refltrans_composition with ([x := B t2] B t1).
    + apply rtrans with ([x := B t2] B t1).
      * apply b_rule. apply step_redex. apply betax_aeq_step with (n_app (n_abs x (B t1)) (B t2)) ([x := B t2] B t1).
        ** apply aeq_refl.
        ** apply step_betax.
        ** apply aeq_refl.
      * apply refl. apply aeq_refl.
    + apply refltrans_es_s. apply s_sim. apply pure_B. inversion Hpure; subst. assumption.
  - intros t2 Hpure. inversion Hpure; subst; clear Hpure. change (B (n_app (n_app t1_1 t1_2) t2)) with (n_app (B (n_app t1_1 t1_2)) (B t2)). apply refl. apply aeq_refl.
  - intros t2 Hpure. inversion Hpure.
Qed. 
(* end hide *)

(** We can now prove the first part of the right diagram in %(\ref{lx:zprop-proof})%: *)

Lemma step_b_refltrans_es_B_P: forall t1 t2, (t1 →b t2) -> (t2 ↠es (B(P t1))).
Proof. 
  intros t1 t2 H. induction H.
  - inversion H; subst. inversion H1; subst. apply refltrans_composition with ([x := t3] t0).
    + apply refl. apply aeq_sym; assumption.
    + apply refltrans_composition with (B (P (n_app (n_abs x t0) t3))).
      * simpl. apply refltrans_composition with ([x := (B (P t3))] (B (P t0))).
        ** apply refltrans_n_sub_es.
           *** apply refltrans_composition with (P t3).
               **** apply refltrans_es_s. apply refltrans_P.
               **** apply pure_refltrans_B. apply pure_P.
           *** apply refltrans_composition with (P t0).
               **** apply refltrans_es_s. apply refltrans_P.
               **** apply pure_refltrans_B. apply pure_P.
        ** apply refltrans_es_s. apply s_sim. apply pure_B. apply pure_P.
      * apply refl. apply aeq_B. apply aeq_P. apply aeq_sym. assumption.
  - simpl. apply refltrans_n_abs. apply IHctx.
  - apply refltrans_composition with (n_app (B (P t1)) (B (P t2))).
    + apply refltrans_n_app.
      * assumption.
      * apply refltrans_composition with (P t2).
        ** apply refltrans_es_s. apply refltrans_P.
        ** apply pure_refltrans_B. apply pure_P.
    + apply refltrans_n_app_B_es. apply pure_P.
  - simpl P. apply refltrans_composition with (n_app (B (P t1)) (B (P t2))).
    * apply refltrans_n_app.
      ** apply refltrans_composition with (P t1).
         *** apply refltrans_es_s. apply refltrans_P.
         *** apply pure_refltrans_B. apply pure_P.
      ** assumption.
    * apply refltrans_n_app_B_es. apply pure_P.
  - simpl. apply refltrans_composition with (B([x := (P t2)] (P t1))).
    + simpl. apply refltrans_n_sub_es.
      * apply refltrans_composition with (P t2).
        ** apply refltrans_es_s. apply refltrans_P.
        ** apply pure_refltrans_B. apply pure_P.
      * apply IHctx. 
    + simpl. apply refltrans_composition with ({x := B (P t2)} B (P t1)).
      * apply refltrans_es_s. apply s_sim. apply pure_B. apply pure_P.
      * apply pure_refltrans_beta_es.
        ** apply pure_m_subst; apply pure_B; apply pure_P.
        ** apply pure_m_subst_refltrans_beta_B; apply pure_P.
  - apply refltrans_composition with (([x := (B (P t2))] (B (P t1)))).
    + apply refltrans_n_sub_es.
      * assumption.
      * apply refltrans_composition with (P t1).
        ** apply refltrans_es_s. apply refltrans_P.
        ** apply pure_refltrans_B. apply pure_P.
    + simpl. apply refltrans_composition with ({x := (B (P t2))} (B (P t1))).
      * apply refltrans_es_s. apply s_sim. apply pure_B. apply pure_P.
      * apply pure_refltrans_beta_es.
        ** apply pure_m_subst; apply pure_B; apply pure_P.
        ** apply pure_m_subst_refltrans_beta_B; apply pure_P.
(** %\begin{proofbox}%
The interesting case is when $t_1$ is an explicit substitution, that is, either
%\begin{center}$t_1 = \esub{t_{11}}{x}{t_{12}} \to_{b} \esub{t_{11}'}{x}{t_{12}} = t_2$, with $t_{11} \to_{b} t_{11}'$\end{center}% or
%\begin{center}$t_1 = \esub{t_{11}}{x}{t_{12}} \to_{b} \esub{t_{11}}{x}{t_{12}'} = t_2$, with $t_{12} \to_{b} t_{12}'$.\end{center}%

Both cases are similar, so we consider only the first one. Since $P(\esub{t_{11}}{x}{t_{12}}) = \metasub{(P\ t_{11})}{x}{P\ t_{12}}$, the proof proceeds as follows:

%{\scriptsize \begin{mathpar}
\inferrule*[right={(T)}]{\inferrule*[right={(def. $B$)}]{\inferrule*[right={(sub)}]{\inferrule*[left={(i.h.)}]{~}{t_{11}' \tto_{lx} B (P\ t_{11})} \and \inferrule*[Right={$(\star)$}]{~}{t_{12} \tto_{lx} B (P\ t_{12})}}{\esub{t_{11}'}{x}{t_{12}} \tto_{lx} \esub{(B (P\ t_{11}))}{x}{B (P\ t_{12})}}}{\esub{t_{11}'}{x}{t_{12}} \tto_{lx} B(\esub{(P\ t_{11})}{x}{P\ t_{12}})} \and (\star\star)}{\esub{t_{11}'}{x}{t_{12}} \tto_{lx} B(\metasub{(P\ t_{11})}{x}{P\ t_{12}})}
\end{mathpar}}%

%\noindent% where (sub) is Lemma %\rocqsrc*{es_nom.refltrans_n_sub_es}{\coqdoclemma{refltrans\_n\_sub\_es}}%, (T) is transitivity, and $(\star)$ is the composition of $t_{12} \tto_x P\ t_{12}$ (Lemma %\rocqsrc*{es_nom.refltrans_P}{\coqdoclemma{refltrans\_P}}%) with $P\ t_{12} \tto_{lx} B(P\ t_{12})$ (Lemma %\rocqsrc*{es_nom.pure_refltrans_B}{\coqdoclemma{pure\_refltrans\_B}}%, since $P\ t_{12}$ is pure by Lemma %\rocqsrc*{es_nom.pure_P}{\coqdoclemma{pure\_P}}%). The reduction $(\star\star)$, that is, $B(\esub{(P\ t_{11})}{x}{P\ t_{12}}) \tto_{lx} B(\metasub{(P\ t_{11})}{x}{P\ t_{12}})$, is proved as follows:

%{\small\begin{mathpar}
\inferrule*[right={(def. $B$)}]{\inferrule*[right={(T)}]{(\star\star\star) \and (\dagger)}{\esub{(B(P\ t_{11}))}{x}{B(P\ t_{12})} \tto_{lx} B(\metasub{(P\ t_{11})}{x}{P\ t_{12}})}}{B(\esub{(P\ t_{11})}{x}{P\ t_{12}}) \tto_{lx} B(\metasub{(P\ t_{11})}{x}{P\ t_{12}})}
\end{mathpar}}%

%\noindent% where $(\star\star\star)$ is the reduction $\esub{(B(P\ t_{11}))}{x}{B(P\ t_{12})} \tto_{lx} \metasub{(B(P\ t_{11}))}{x}{B(P\ t_{12})}$, an $x$-reduction given by Lemma [s_sim], since $B(P\ t_{11})$ is pure (Lemmas %\rocqsrc*{beta_nom.pure_B}{\coqdoclemma{pure\_B}}% and %\rocqsrc*{es_nom.pure_P}{\coqdoclemma{pure\_P}}%), and ${\to_x} \subseteq {\to_{lx}}$. The reduction $(\dagger)$ is the tricky part of the proof: Lemma %\rocqsrc*{beta_nom.pure_m_subst_refltrans_beta_B}{\coqdoclemma{pure\_m\_subst\_refltrans\_beta\_B}}% gives $\metasub{(B(P\ t_{11}))}{x}{B(P\ t_{12})} \tto_{\beta} B(\metasub{(P\ t_{11})}{x}{P\ t_{12}})$, and this $\beta$-reduction is simulated by an $lx$-reduction because $\to_{lx}$-steps simulate $\beta$-steps on pure terms (Lemma %\rocqsrc*{es_nom.pure_beta_es}{\coqdoclemma{pure\_beta\_es}}%). $\hfill\Box$ %\end{proofbox}% *)
Qed.  

(** Finally, the last part of the right diagram in %(\ref{lx:zprop-proof})% is the following lemma: *)

Lemma refltrans_es_B_P: forall t1 t2, (t1 →b t2) -> (B (P t1)) ↠es (B (P t2)).
Proof. 
 intros t1 t2 H. apply  pure_refltrans_beta_es. 
    - apply pure_B. apply pure_P.
    - apply b_refltrans_beta_P in H. apply refltrans_beta_B.
      + apply pure_P.
      + assumption.
Qed.
(** %\begin{proofbox}% The proof goes through $\beta$-reduction, and it is summarized by the following derivation:
%\begin{mathpar} \inferrule*[Right={($c$)}]{\inferrule*[Right={($b$)}]{\inferrule*[Right={($a$)}]{t_1 \to_b t_2}{P\ t_1 \tto_{\beta} P\ t_2}}{B(P\ t_1) \tto_{\beta} B(P\ t_2)}}{B(P\ t_1) \tto_{lx} B(P\ t_2)}
\end{mathpar}%
%\noindent% where
%\begin{itemize}
\item (a) is Lemma \rocqsrc*{es_nom.b_refltrans_beta_P}{\coqdoclemma{b\_refltrans\_beta\_P}}: $P$ maps each $b$-step to a $\beta$-reduction. In fact, $P$ turns every explicit substitution into a metasubstitution, so the $b$-step $(\lambda_x.t)\ u \to_b \esub{t}{x}{u}$ becomes the $\beta$-step $(\lambda_x.P\ t)\ (P\ u) \to_{\beta} \metasub{(P\ t)}{x}{P\ u}$;
\item (b) is Lemma \rocqsrc*{beta_nom.refltrans_beta_B}{\coqdoclemma{refltrans\_beta\_B}}: $B$ preserves $\beta$-reductions that start from a pure term, and $P\ t_1$ is pure by Lemma \rocqsrc*{es_nom.pure_P}{\coqdoclemma{pure\_P}};
\item (c) is Lemma \rocqsrc*{es_nom.pure_refltrans_beta_es}{\coqdoclemma{pure\_refltrans\_beta\_es}}: on pure terms, every $\beta$-reduction is simulated by an $lx$-reduction, and $B(P\ t_1)$ is pure by Lemmas \rocqsrc*{beta_nom.pure_B}{\coqdoclemma{pure\_B}} and \rocqsrc*{es_nom.pure_P}{\coqdoclemma{pure\_P}}.
\end{itemize}
\vspace{-\baselineskip}%
$\hfill\Box$ %\end{proofbox}% *)

(** The diagrams in (%\ref{lx:zprop-proof}%) are formalized as the predicate [Z_comp_aeq] used in the next lemma: *)
Lemma es_Z_comp_aeq: Z_comp_aeq es_red.
Proof.
  unfold Z_comp_aeq. exists s_ctx, betax_ctx, P, B. split.
  - intros t1 t2; split.
    + intro Hes. apply union_or. apply es_union in Hes. tauto.
    + intro Hunion. inversion Hunion; subst.
      * apply s_rule. assumption.
      * apply b_rule. assumption.
  - split.
    + intros t1 t2 Hx. split.
      * apply s_P. assumption.
      * unfold comp. apply s_P in Hx. apply aeq_B. assumption. 
    + split.
      * intros t1 t2 Haeq. unfold comp. apply aeq_B. apply aeq_P. assumption.
      * split.
        ** intro t. apply refltrans_P.
        ** split.
        *** intros t1 t2 H. rewrite H. apply pure_refltrans_B. apply pure_P.
        *** unfold f_is_weak_Z. unfold comp. intros t1 t2 H. split.
            **** apply step_b_refltrans_es_B_P. assumption.
            **** apply refltrans_es_B_P. assumption.
Qed.
(** %\begin{proofbox}% We take $R_1 = {\to_x}$, $R_2 = {\to_b}$, $f_1 = P$ and $f_2 = B$, and check the conditions of [Z_comp_aeq] against the diagrams in %(\ref{lx:zprop-proof})%:
%\begin{itemize}
\item ${\to_{lx}} = {\to_x} \cup {\to_b}$, by the definition of $\to_{lx}$;
\item left diagram: if $t_1 \to_x t_2$, then $P\ t_1 =_{\alpha} P\ t_2$ by Lemma \coqdoclemma{s\_proj}, so the green arrow is an $\alpha$-equivalence, and then $B(P\ t_1) =_{\alpha} B(P\ t_2)$ (orange arrow) by Lemma \rocqsrc*{beta_nom.aeq_B}{\coqdoclemma{aeq\_B}}. The blue arrows follow from $t \tto_x P\ t$, for every $t$ (Lemma \rocqsrc*{es_nom.refltrans_P}{\coqdoclemma{refltrans\_P}}): we get $t_2 \tto_x P\ t_2 =_{\alpha} P\ t_1$. The red arrow follows from Lemma \rocqsrc*{es_nom.pure_refltrans_B}{\coqdoclemma{pure\_refltrans\_B}}, since $P\ t_1$ is pure (Lemma \rocqsrc*{es_nom.pure_P}{\coqdoclemma{pure\_P}});
\item right diagram: if $t_1 \to_b t_2$, then Lemmas \rocqsrc*{es_nom.step_b_refltrans_es_B_P}{\coqdoclemma{step\_b\_refltrans\_es\_B\_P}} and \rocqsrc*{es_nom.refltrans_es_B_P}{\coqdoclemma{refltrans\_es\_B\_P}} give $t_2 \tto_{lx} B(P\ t_1)$ and $B(P\ t_1) \tto_{lx} B(P\ t_2)$, respectively. That is, $B \circ P$ has the weak Z property for $\to_b$ with respect to $\to_{lx}$;
\item finally, $B \circ P$ is compatible with $\alpha$-equivalence, by Lemmas \rocqsrc*{es_nom.aeq_P}{\coqdoclemma{aeq\_P}} and \rocqsrc*{beta_nom.aeq_B}{\coqdoclemma{aeq\_B}}.
\end{itemize}
\vspace{-\baselineskip}%
$\hfill\Box$ %\end{proofbox}% *)

Theorem es_confluent: Confl es_red.
Proof.
  apply Z_comp_aeq_implies_Confl. apply es_Z_comp_aeq.
Qed.

End ExplicitSubstitutions.

(* begin hide *)
Arguments b_rule {S}.
Arguments s_rule {S}.
(* end hide *)
