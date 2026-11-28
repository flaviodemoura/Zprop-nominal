(* begin hide *)
From Stdlib Require Export Arith Lia.
Require Export Metalib.Metatheory.
Require Export Metalib.LibDefaultSimp.
Require Export Metalib.LibLNgen.

Require Import infra_nom.
Require Import aeq_equiv_es.
Require Import msubst.
Require Import ZtoConfl_nom.
Require Import beta_nom.
Require Import es_nom.
Require Import lx_nom.
(* end hide *)

(** * A second instance: the $\lambda_{xgc}$-calculus

This file tests the framework of [es_nom] on a second calculus, the $\lambda_{xgc}$-calculus of Bloo and Rose %\cite{blooPreservationStrongNormalisation1995}%. It differs from $\lambda_x$ in its garbage collection. The rules $gc$ ($\esub{x}{y}{t} \to x$, if $x \neq y$) and $abs1$ ($\esub{(\lambda_y.t_1)}{y}{t_2} \to \lambda_y.t_1$) are replaced by one general rule, which erases a substitution whose variable does not occur free in its body:
%\[ \esub{t_1}{x}{t_2} \to_{gc} t_1, \quad \mbox{if } x \notin fv(t_1). \]%
This rule overlaps with all the other rules. For instance, $\esub{(t_1\ t_2)}{x}{u}$ reduces both by $app$ and, when $x \notin fv(t_1\ t_2)$, by $gc$, and it also applies to bodies that are explicit substitutions.

To apply [es_confluent], we only need the two conditions of the framework for the substitution rules [gcx]:
- simulation: every rule of [scx] is a rule of [gcx], so it follows from [pure_scx] by monotonicity;
- projection: [P] collapses [gc] steps because $\metasub{(P\ t_1)}{x}{P\ t_2} =_\alpha P\ t_1$ when $x \notin fv(t_1)$. For the other rules we reuse [scx_P]. *)

Inductive gcx : Rel n_sexp :=
| gcx_var : forall (t: n_sexp) (y: atom),
    gcx (n_sub (n_var y) y t) t
| gcx_gc : forall (t1 t2: n_sexp) (x: atom),
    x `notin` fv_nom t1 -> gcx (n_sub t1 x t2) t1
| gcx_abs2 : forall (t1 t2: n_sexp) (x y: atom),
    x <> y -> x `notin` fv_nom t2 ->
    gcx (n_sub (n_abs x t1) y t2) (n_abs x (n_sub t1 y t2))
| gcx_abs3 : forall (t1 t2: n_sexp) (x y z: atom), x <> y -> z <> x -> z <> y ->
    x `in` fv_nom t2 -> z `notin` fv_nom t1 -> z `notin` fv_nom t2 ->
    gcx (n_sub (n_abs x t1) y t2) (n_abs z (n_sub (swap x z t1) y t2))
| gcx_app : forall (t1 t2 t3: n_sexp) (y: atom),
    gcx (n_sub (n_app t1 t2) y t3) (n_app (n_sub t1 y t3) (n_sub t2 y t3)).

Definition gcx_ctx t u := ctx (aeq_rule gcx) t u.
Notation "t →gc u" := (gcx_ctx t u) (at level 60).
Notation "t ↠gc u" := (refltrans gcx_ctx t u) (at level 60).

Notation lambdaxgc := (es_red gcx).
Notation "t →lxgc u" := (lambdaxgc t u) (at level 60).
Notation "t ↠lxgc u" := (refltrans lambdaxgc t u) (at level 60).

(** Every [scx] rule is a [gcx] rule. The rules $gc$ and $abs1$ of $\lambda_x$ are instances of the general garbage collection: *)

Lemma scx_gcx: forall t u, scx t u -> gcx t u.
Proof.
  intros t u H. inversion H; subst.
  - apply gcx_var.
  - apply gcx_gc. simpl. apply notin_singleton. assumption.
  - apply gcx_gc. simpl. apply notin_remove_3. reflexivity.
  - apply gcx_abs2; assumption.
  - apply gcx_abs3; assumption.
  - apply gcx_app.
Qed.

(* begin hide *)
Lemma scx_ctx_gcx_ctx: forall t u, t →x u -> t →gc u.
Proof.
  apply ctx_mono. intros a b [t t' u u' H1 H2 H3]. apply aeq_rule_step with t' u'; auto using scx_gcx.
Qed.
(* end hide *)

(** First condition: full simulation of the metasubstitution on pure bodies. *)

Lemma pure_gcx: forall t1 x t2, pure t1 -> ([x := t2]t1) ↠gc ({x := t2}t1).
Proof.
  intros t1 x t2 Hpure. apply refltrans_mono with scx_ctx.
  - apply scx_ctx_gcx_ctx.
  - apply pure_scx. assumption.
Qed.

(** Second condition: projection. The only new case is the general $gc$ rule. *)

Lemma gcx_P: forall t1 t2, gcx t1 t2 -> (P t1) =α (P t2).
Proof.
  intros t1 t2 H. inversion H; subst.
  - apply scx_rule_P. apply step_var.
  - simpl. apply aeq_m_subst_notin. apply notin_P. assumption.
  - apply scx_rule_P. apply step_abs2; assumption.
  - apply scx_rule_P. apply step_abs3; assumption.
  - apply scx_rule_P. apply step_app.
Qed.

(** Hence $\to_{lxgc}$ is confluent: *)

Theorem lambda_xgc_is_confluent: Confl lambdaxgc.
Proof.
  apply es_confluent.
  - exact pure_gcx.
  - exact gcx_P.
Qed.

(** As a sanity check, $\lambda_{xgc}$ extends $\lambda_x$: *)

Lemma lambdax_lambdaxgc: forall t u, t →lx u -> t →lxgc u.
Proof.
  apply ctx_mono. intros a b H. inversion H as [a' b' H'|a' b' H']; subst.
  - apply union_left. assumption.
  - apply union_right. destruct H' as [t t' u u' H1 H2 H3]. apply aeq_rule_step with t' u'; auto using scx_gcx.
Qed.
