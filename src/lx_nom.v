(* begin hide *)
From Stdlib Require Export Arith Lia.
Require Export Metalib.Metatheory.
Require Export Metalib.LibDefaultSimp.
Require Export Metalib.LibLNgen.

Require Import infra_nom.
Require Import aeq_equiv_es.
Require Import msubst.
Require Import ZtoConfl_nom.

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
      + apply refltrans_composition with (let (z',_) := (atom_fresh (Metatheory.union (singleton z) (Metatheory.union (singleton x) 
        (Metatheory.union (fv_nom t3) (Metatheory.union (fv_nom t1) (fv_nom t2)))))) in (n_abs z' ({x := t1} swap z z' t3))).
          * default_simp. apply refl. apply aeq_m_subst_abs_neq; default_simp.
          * default_simp. pose proof aeq_m_subst_abs_neq. apply refltrans_composition with (n_abs x0 ({x := t2} swap z x0 t3)).
            ** apply refltrans_n_abs. apply H0. rewrite swap_size_eq. lia.
            ** apply refl. apply aeq_sym. apply aeq_m_subst_abs_neq; default_simp.
    - repeat rewrite m_subst_app. apply refltrans_n_app.
      + apply H0. simpl. lia.
      + apply H0. simpl. lia. 
    - destruct (x == z).
      * subst. repeat rewrite m_subst_sub_eq. apply refltrans_n_sub_in. apply H0. simpl. lia.
      * apply refltrans_composition with (let (z',_) := (atom_fresh (Metatheory.union (singleton z) (Metatheory.union (singleton x) 
        (Metatheory.union (fv_nom ([z := t3_2] t3_1)) (Metatheory.union (fv_nom t1) (fv_nom t2)))))) in ([z' := {x := t1} t3_2] ({x := t1} swap z z' t3_1))).
            *** default_simp. apply refl. apply aeq_m_subst_sub_neq; default_simp.
            *** default_simp. apply refltrans_composition with ([x0 := {x := t2} t3_2] ({x := t2} swap z x0 t3_1)).
              **** apply refltrans_n_sub.
                ***** apply H0. rewrite swap_size_eq. lia.
                ***** apply H0. lia. 
              **** apply refl. apply aeq_sym. apply aeq_m_subst_sub_neq; default_simp.
Qed.
(* end hide *)

(** * The $\lambda_x$-Calculus with Explicit Substitutions *)

(** In this section, we formalize a version of the $\lambda_x$-calculus %\cite{linsNewFormulaExecution1986,linsPartialCategoricalMulticombinators1992,roseExplicitCyclicSubstitutions1992,blooPreservationStrongNormalisation1995}% in a nominal framework and prove its confluence via the compositional Z property %\cite{nakazawaCompositionalConfluenceProofs2016}%. This task can be seen as an application of our formalizations of the compositional Z property %\cite{fmm2021}% and of the extension of the Substitution Lemma for calculi with explicit substitutions %\cite{limaFormalizedExtensionSubstitution2023}%.

As discussed in Subsection 1.1, calculi with explicit substitutions deconstruct $\beta$-reduction into finer-grained steps. In the $\lambda_x$-calculus, a $\beta$-step is divided into two parts, one that initiates its simulation and another that completes it, as illustrated by the following figure:

%\begin{tcolorbox}
$\centerline{\xymatrix{(\lambda_x.t_1)\ t_2 \ar@{->}[rr]_{\beta} & & \metasub{t_1}{x}{t_2} \\
    (\lambda_x.t_1)\ t_2 \ar@{->}[r]_{\tt b} & \esub{t_1}{x}{t_2} \ar@{->>}[r]_{\tt sc} & \metasub{t_1}{x}{t_2} \\}}$
\end{tcolorbox}
\noindent where the {\tt b}% step initiates the simulation and the %{\tt sc}% steps complete it. Here, the metasubstitution is extended to terms with explicit substitutions as follows:

%\begin{equation}\label{msubst-es}
\metasub{t}{x}{u} = \left\{
 \begin{array}{ll}
  u, & \mbox{ if } t = x; \\
  t, & \mbox{ if } t = y \mbox{ and } x \neq y; \\
  \metasub{t_1}{x}{u}\ \metasub{t_2}{x}{u}, & \mbox{ if } t = t_1\ t_2; \\
  \lambda_x.t_1, & \mbox{ if } t = \lambda_x.t_1; \\
  \lambda_z.(\metasub{(\swap{y}{z}{t_1})}{x}{u}), & \mbox{ if } t = \lambda_y.t_1, x \neq y \\ & \mbox{ and } \\ & z\notin fv(t\ u) \cup \{x\}; \\
  \esub{t_1}{x}{\metasub{t_2}{x}{u}}, & \mbox{ if } t = \esub{t_1}{x}{t_2}; \\
  \esub{\metasub{(\swap{y}{z}{t_1})}{x}{u}}{z}{\metasub{t_2}{x}{u}}, & \mbox{ if } t = \esub{t_1}{y}{t_2}, \\ & x \neq y \mbox{ and } \\ & z\notin fv(t\ u) \cup \{x\}.
 \end{array}\right.
\end{equation}%

The %{\tt b}% step is inductively defined as the reduction of a $\beta$-redex $(\lambda_x.t_1)\ t_2$, written [(n_app  (n_abs x t1) t2)] in Rocq, to an explicit substitution:

*)

Inductive betax : Rel n_sexp :=
 | step_betax : forall (t1 t2: n_sexp) (x: atom),
     betax (n_app  (n_abs x t1) t2)  ([x:=t2]t1).

(**
%\noindent% This reduction is then performed modulo $\alpha$-equivalence (cf. %\cite{limaFormalizedExtensionSubstitution2023}%).
*)
(* begin hide *)
Inductive betax_aeq: Rel n_sexp :=
| betax_aeq_step: forall t t' u u', t =α t' -> betax t' u' -> u' =α u -> betax_aeq t u.

(**

The contextual closure of the [beta_aeq] reduction is given by the following notation:

*)

Definition betax_ctx t u := ctx betax_aeq t u.
Notation "t →b u" := (betax_ctx t u) (at level 60).
Notation "t ↠b u" := (refltrans betax_ctx t u) (at level 60).
(* end hide *)
(** We write $\to_b$ for the contextual closure of the $b$-step modulo $\alpha$-equivalence, and $\to_{x}$ for the contextual closure of the reduction rules of the substitution calculus that are given below, where $x \neq y$:

%\begin{tcolorbox}
\begin{equation}\label{x:rules}
 \begin{array}{llll}
 \esub{y}{y}{t} & \to_{var} & t & \\
 \esub{x}{y}{t} & \to_{gc} & x & \\
 \esub{(\lambda_y.t_1)}{y}{t_2} & \to_{abs1} & \lambda_y.t_1 & \\
 \esub{(\lambda_x.t_1)}{y}{t_2} & \to_{abs2} & \lambda_x.(\esub{t_1}{y}{t_2}) & \mbox{, if } x \notin fv(t_2). \\
 \esub{(\lambda_x.t_1)}{y}{t_2} & \to_{abs3} & \lambda_z.(\esub{\swap{x}{z}{t_1}}{y}{t_2}) & \mbox{, where } z \mbox{ is fresh} \\ &&& \mbox{and } x \in fv(t_2). \\
 \esub{(t_1\ t_2)}{y}{t_3} & \to_{app} & (\esub{t_1}{y}{t_3})\ (\esub{t_2}{y}{t_3}) &
\end{array}
\end{equation}
\end{tcolorbox}%

The propagation of a substitution through an abstraction is split into three rules, which ensure that free variables are not captured. In $abs1$, $y$ does not occur free in $\lambda_y.t_1$, so the substitution $[y:= t_2]$ has no effect. In $abs2$, the substitution is propagated inside the abstraction without renaming $x$, since $x$ does not occur free in $t_2$. Finally, in $abs3$, $x$ must be renamed to a fresh variable, since $x$ occurs free in $t_2$. Note that %\cite{nakazawaCompositionalConfluenceProofs2016}% works modulo $\alpha$-equivalence and therefore needs only one rule for abstraction: $\esub{(\lambda_x.t_1)}{y}{t_2} \to \lambda_x.(\esub{t_1}{y}{t_2})$, i.e., it assumes that bound variables are renamed as needed to avoid capturing free variables.

To summarize the notation, ${\to_x} = {\to_{var}} \cup {\to_{gc}} \cup {\to_{abs1}} \cup {\to_{abs2}} \cup {\to_{abs3}} \cup {\to_{app}}$ and ${\to_{lx}} = {\to_b} \cup {\to_x}$.

*)

(* begin hide *)
Inductive scx : Rel n_sexp :=
| step_var : forall (t: n_sexp) (y: atom),
    scx (n_sub (n_var y) y t) t
| step_gc : forall (t: n_sexp) (x y: atom),
    x <> y -> scx (n_sub (n_var x) y t) (n_var x)
| step_abs1 : forall (t1 t2: n_sexp) (y : atom),
    scx (n_sub (n_abs y t1) y t2)  (n_abs y t1)
| step_abs2 : forall (t1 t2: n_sexp) (x y: atom),
    x <> y -> x `notin` fv_nom t2 ->
    scx (n_sub (n_abs x t1) y t2)  (n_abs x (n_sub t1 y t2))
| step_abs3 : forall (t1 t2: n_sexp) (x y z: atom), x <> y -> z <> x -> z <> y ->
    x `in` fv_nom t2 -> z `notin` fv_nom t1 -> z `notin` fv_nom t2 ->
    scx (n_sub (n_abs x t1) y t2)  (n_abs z (n_sub (swap x z t1) y t2))
| step_app : forall (t1 t2 t3: n_sexp) (y: atom),
    scx (n_sub (n_app t1 t2) y t3) (n_app (n_sub t1 y t3) (n_sub t2 y t3)).

(**

Similarly to the rule [-->b], the contextual closure of the rules of the inductive definition [scx] modulo $\alpha$-equivalence is written as [-->x], and [-->lx] represents the union of [-->b] and [-->x].
 *)

Inductive scx_aeq: Rel n_sexp :=
| scx_aeq_step: forall t t' u u', t =α t' -> scx t' u' -> u' =α u -> scx_aeq t u.

Definition scx_ctx t u := ctx scx_aeq t u. 
Notation "t →x u" := (scx_ctx t u) (at level 60).
Notation "t ↠x u" := (refltrans scx_ctx t u) (at level 60).

Inductive lambdax: Rel n_sexp :=
| b_rule : forall t u, t →b u -> lambdax t u
| x_rule : forall t u, t →x u -> lambdax t u.

Notation "t →lx u" := (lambdax t u) (at level 60).
Notation "t ↠lx u" := (refltrans lambdax t u) (at level 60).

Lemma lambdax_kstep: forall t u, t →lx u -> kstep (fun a b => betax a b \/ scx a b) t u.
Proof.
  intros t u Hs. destruct Hs as [t0 u0 H|t0 u0 H]; unfold betax_ctx, scx_ctx in H; apply ctx_aeq_out.
  - apply ctx_mono with betax_aeq; [|exact H]. intros a b Hab.
    destruct Hab as [x1 x2 x3 x4 H1 H2 H3]. exists x2, x4. auto.
  - apply ctx_mono with scx_aeq; [|exact H]. intros a b Hab.
    destruct Hab as [x1 x2 x3 x4 H1 H2 H3]. exists x2, x4. auto.
Qed.

Lemma kstep_lambdax: forall t u, kstep (fun a b => betax a b \/ scx a b) t u -> t ↠lx u.
Proof.
  intros t u [a [b [H1 [H2 H3]]]]. apply rtrans_aeq with a; auto.
  apply rtrans with b; [|apply refl; auto].
  clear H1 H3. induction H2.
  - destruct H as [H|H]; [apply b_rule|apply x_rule]; apply step_redex.
    + apply betax_aeq_step with t1 t2; auto using aeq_refl.
    + apply scx_aeq_step with t1 t2; auto using aeq_refl.
  - destruct IHctx; [apply b_rule|apply x_rule]; apply step_n_abs; auto.
  - destruct IHctx; [apply b_rule|apply x_rule]; apply step_n_app_left; auto.
  - destruct IHctx; [apply b_rule|apply x_rule]; apply step_n_app_right; auto.
  - destruct IHctx; [apply b_rule|apply x_rule]; apply step_n_sub_out; auto.
  - destruct IHctx; [apply b_rule|apply x_rule]; apply step_n_sub_in; auto.
Qed.
(* end hide *)

(** In our definition, the $\alpha$-equivalence is applied at the redex, inside the contextual closure, and $\tto_{lx}$ is the reflexive-transitive closure of $\to_{lx}$ modulo $\alpha$-equivalence, i.e., a reduction sequence may also contain $\alpha$-steps (%\rocqsrc*{ZtoConfl_nom.refltrans}{\coqdocinductive{refltrans}}%). In the literature, e.g. %\cite{kesnerTheoryCalculiExplicit2007}%, the $\alpha$-equivalence is usually taken out of the contextual closure: $t \to u$ if and only if $t =_\alpha t' \to u' =_\alpha u$, where $t' \to u'$ is the contextual closure of the rules on raw terms. A single step of our relation is more restrictive, since it cannot rename the binders above the redex, but since $=_\alpha$ is a congruence, both definitions generate the same reflexive-transitive closure (%\rocqsrc*{ZtoConfl_nom.same_closure}{\coqdoclemma{same\_closure}}%):
*)

Theorem lx_closure_kesner: forall t u, t ↠lx u <-> refltrans (kstep (fun a b => betax a b \/ scx a b)) t u.
(* begin hide *)
Proof.
  intros t u. split; intro H; induction H.
  - apply refl. assumption.
  - apply rtrans with t2; auto. apply lambdax_kstep. assumption.
  - apply rtrans_aeq with t2; auto.
  - apply refl. assumption.
  - apply refltrans_composition with t2; auto. apply kstep_lambdax. assumption.
  - apply rtrans_aeq with t2; auto.
Qed.
(* end hide *)

(** Therefore, confluence of $\to_{lx}$ in our formalization is confluence in the usual sense. Our goal is to prove that $\to_{lx}$ is confluent. To this end, we show that it satisfies the compositional Z property, which is a sufficient condition for confluence.
*)

(* begin hide *)

(* tbr
Lemma ctx_betax_beta_scx: forall t t', (t →lx t') <-> (t →b t' \/ t →x t'). 
Proof.
  intros t t'. split.
    - intro H. induction H.
      + left. assumption.
      + right. assumption.
    - intro H. destruct H.
      + apply b_rule. assumption.
      + apply x_rule. assumption.  
Qed. *)

Lemma refltrans_lx_b: forall t t', (t ↠b t') -> (t ↠lx t'). 
Proof.
  intros t t' H. induction H.
    - apply refl. assumption.
    - apply rtrans with t2.
      + apply b_rule. assumption.
      + assumption.
    - apply refltrans_composition with t2.
      + apply refl. assumption.
      + assumption.
Qed. 

Lemma refltrans_lx_x: forall t t', t ↠x t' -> (t ↠lx t'). 
Proof.
    intros t t' H. induction H.
    - apply refl. assumption.
    - apply rtrans with t2.
      + apply x_rule. assumption.
      + assumption.
    - apply refltrans_composition with t2.
      + apply refl. assumption.
      + assumption.
Qed.

Lemma refltrans_n_abs_lx: forall t1 t2 x, t1 ↠lx t2 -> n_abs x t1 ↠lx n_abs x t2.
Proof.
  intros t1 t2 x H. induction H.
    - apply refl. apply aeq_abs_same. assumption.
    - apply refltrans_composition with (n_abs x t2).
      + clear H0 IHrefltrans. inversion H; subst.
        * clear H. apply refltrans_lx_b. apply rtrans with (n_abs x t2).
          ** apply step_n_abs. assumption.
          ** apply refl. apply aeq_refl.
        * clear H. apply refltrans_lx_x. apply rtrans with (n_abs x t2).
          ** apply step_n_abs. assumption.
          ** apply refl. apply aeq_refl.
      + assumption.
    - clear H0. apply refltrans_composition with (n_abs x t2).
      + apply refl. apply aeq_abs_same. assumption.
      + assumption. 
Qed. 

Lemma refltrans_n_app_left_lx: forall (t1 t1' t2 : n_sexp), t1 ↠lx t1' -> (n_app t1 t2) ↠lx (n_app t1' t2).
Proof.
  intros t1 t1' t2 H. induction H.
    - apply refl. apply aeq_app; try assumption. apply aeq_refl.
    - apply refltrans_composition with (n_app t0 t2).
      + clear H0 IHrefltrans. inversion H; subst.
        * clear H. apply refltrans_lx_b. apply rtrans with (n_app t0 t2).
          ** apply step_n_app_left. assumption.
          ** apply refltrans_refl.
        * clear H. apply refltrans_lx_x. apply rtrans with (n_app t0 t2).
          ** apply step_n_app_left. assumption.
          ** apply refltrans_refl. 
      + assumption.
    - apply refltrans_composition with (n_app t0 t2).
      + apply refl. apply aeq_app; try assumption. apply aeq_refl.
      + assumption. 
Qed.

Lemma refltrans_n_app_right_lx: forall (t1 t1' t2 : n_sexp), t1' ↠lx t2 -> (n_app t1 t1') ↠lx (n_app t1 t2).
Proof.
  intros t1 t1' t2 H. induction H.
    - apply refl. apply aeq_app; try assumption. apply aeq_refl.
    - apply refltrans_composition with (n_app t1 t2).
      + clear H0 IHrefltrans. inversion H; subst.
        * clear H. apply refltrans_lx_b. apply refltrans_n_app_right. apply rtrans with t2; try apply refltrans_refl. assumption.
        * clear H. apply refltrans_lx_x. apply refltrans_n_app_right. apply rtrans with t2; try apply refltrans_refl. assumption.
      + assumption.
    - apply refltrans_composition with (n_app t1 t2).
      + apply refl. apply aeq_app; try assumption. apply aeq_refl.
      + assumption. 
Qed. 
 
Lemma refltrans_n_app_lx: forall (t1 t2 t3 t4 : n_sexp), t1 ↠lx t3 -> t2 ↠lx t4 -> (n_app t1 t2) ↠lx (n_app t3 t4).
Proof.
  intros t1 t2 t3 t4 H1 H2. apply refltrans_composition with (n_app t1 t4).
    - apply refltrans_n_app_right_lx. assumption.
    - apply refltrans_n_app_left_lx. assumption.
Qed.

Lemma refltrans_n_sub_in_lx: forall (t1 t2 t3 : n_sexp) (x : atom), t2 ↠lx t3 -> ([x := t2] t1) ↠lx ([x := t3] t1).
Proof.
  intros t1 t2 t3 x H. induction H.
    - apply refl. apply aeq_sub_same; try assumption. apply aeq_refl.
    - apply refltrans_composition with ([x := t2] t1).
      + clear H0 IHrefltrans. inversion H; subst.
        * clear H. apply refltrans_lx_b. apply refltrans_n_sub_in. apply rtrans with t2; try apply refltrans_refl. assumption.
        * clear H. apply refltrans_lx_x. apply refltrans_n_sub_in. apply rtrans with t2; try apply refltrans_refl. assumption.
      + assumption.
    - apply refltrans_composition with ([x := t2] t1).
      + apply refl. apply aeq_sub_same; try assumption. apply aeq_refl.
      + assumption. 
Qed.

Lemma refltrans_n_sub_out_lx: forall (t1 t2 t3 : n_sexp) (x : atom), t2 ↠lx t3 -> ([x := t1] t2) ↠lx ([x := t1] t3).
Proof.
  intros t1 t2 t3 x H. induction H.
    - apply refl. apply aeq_sub_same; try assumption. apply aeq_refl.
    - apply refltrans_composition with ([x := t1] t2).
      + clear H0 IHrefltrans. inversion H; subst.
        * clear H. apply refltrans_lx_b. apply refltrans_n_sub_out. apply rtrans with t2; try apply refltrans_refl. assumption.
        * clear H. apply refltrans_lx_x. apply refltrans_n_sub_out. apply rtrans with t2; try apply refltrans_refl. assumption.
      + assumption.
    - apply refltrans_composition with ([x := t1] t2).
      + apply refl. apply aeq_sub_same; try assumption. apply aeq_refl.
      + assumption. 
Qed.  
 
Lemma refltrans_n_sub_lx: forall (t1 t2 t3 t4: n_sexp) (x : atom), t1 ↠lx t3 -> t2 ↠lx t4 -> ([x := t1] t2) ↠lx ([x := t3] t4).
Proof.
  intros t1 t2 t3 t4 x H1 H2. apply refltrans_composition with ([x := t1] t4).
    - apply refltrans_n_sub_out_lx. assumption.
    - apply refltrans_n_sub_in_lx. assumption.
Qed.

(* tbr
Lemma refltrans_m_subst_lx: forall t1 t2 t3 x, t1 ↠lx t2 -> ({x := t1}t3) ↠lx ({x := t2}t3).
Proof.
  intros t1 t2 t3 x H. induction H.
    - apply refl. apply aeq_m_subst_in. assumption.
    - apply refltrans_composition with ({x := t2} t3).
      + inversion H; subst.
        * apply refltrans_lx_b. apply refltrans_m_subst1. apply rtrans with t2; try apply refltrans_refl. assumption.
        * apply refltrans_lx_x. apply refltrans_m_subst1. apply rtrans with t2; try apply refltrans_refl. assumption.
      + assumption.
    - apply refltrans_composition with ({x := t2} t3).
      + apply refl. apply aeq_m_subst_in. assumption.
      + assumption.
Qed. *)
(* end hide *)
(**
Our proof strategy is similar to that of %\cite{nakazawaCompositionalConfluenceProofs2016}%, where the authors prove that the $\lambda_x$-calculus satisfies the compositional Z property. We take $R$ in the Z property (Section %\ref{sec:intro}%) as the reduction relation $\to_{lx}$, and [f] as the composition of two functions, the complete permutation [P] and the complete development [B], recursively defined as:
*)

(** %\noindent\begin{minipage}[t]{0.485\textwidth}\tcbset{coqdoc local/.style={unbreakable,left=5pt,right=4pt,equal height group=PB,fontupper=\scriptsize}}% *)
Fixpoint P (t : n_sexp) :=
  match t with
  | n_var x => n_var x
  | n_abs x t1 => n_abs x (P t1)
  | n_app t1 t2 => n_app (P t1) (P t2)
  | n_sub t1 x t2 => {x := (P t2)}(P t1)
  end.
(** %\end{minipage}\hfill\begin{minipage}[t]{0.495\textwidth}\tcbset{coqdoc local/.style={unbreakable,left=5pt,right=4pt,equal height group=PB,fontupper=\scriptsize}}% *)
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
(** %\end{minipage}\par\medskip% *)

(** The function [B] is the complete development of %\cite{takahashiParallelReductionsLCalculus1995}%, the function used in %\cite{dehornoy2008z}% to prove the Z property of the $\lambda$-calculus: it contracts simultaneously all the redexes of its argument, and only them. In particular, [B] does not contract the redexes that are created along the way. Following Lévy's classification of redex creation %\cite{levyReductionsCorrectesOptimales1978}%, the redexes created upwards are not contracted, as in $B(((\lambda_x.\lambda_y.x)\ t_1)\ t_2) =_\alpha (\lambda_y.B\ t_1)\ (B\ t_2)$ with $y \notin fv(t_1)$, and neither are the redexes created by substitution, as in $B((\lambda_x.x\ y)\ (\lambda_z.z)) = (\lambda_z.z)\ y$. This is because the application case of [B] tests the syntax of [t1], and not [B t1]. The superdevelopments of Aczel %\cite{aczelGeneralChurchRosserTheorem1978}% and van Raamsdonk %\cite{raamsdonkConfluenceSuperdevelopments1993,raamsdonkConfluenceNormalizationHigherOrder1996}% make the other choice, i.e. $(t_1\ t_2)^\circ = \metasub{s}{x}{t_2^\circ}$ if $t_1^\circ = \lambda_x.s$, and $(t_1\ t_2)^\circ = t_1^\circ\ t_2^\circ$ otherwise. Hence, they also contract the redexes created upwards, but still not the redexes created by substitution, since contracting all of them amounts to computing the normal form, which may not exist. The complete development is enough for our purposes: the Z property only requires [B] to be one step ahead, and the key property of [B] (Lemma %\rocqsrc*{lx_nom.pure_m_subst_refltrans_beta_B}{\coqdoclemma{pure\_m\_subst\_refltrans\_beta\_B}}% below) is the classical inequality of complete developments. Note also that, in the $\lambda_x$-calculus, the $b$-rule only applies when the function is syntactically an abstraction, so [B] does not contract $(\esub{(\lambda_x.t_1)}{y}{u})\ t_2$. In calculi with explicit substitutions where the $b$-rule acts at a distance, such as the structural $\lambda$-calculus %\cite{accattoliStructuralLambdacalculus2010}%, this term is a redex. This difference is harmless here, because in the confluence proof [B] is only applied to pure terms, i.e. to the results of [P].
*)

(** In what follows, we list the properties of [P] and [B] that are needed for the confluence proof, and sketch the proofs of the most interesting ones. First, [P t] is a pure term, since [P] removes all explicit substitutions of [t]. This is proved by induction on [t]:
 *)

Lemma pure_P: forall t, pure (P t).
Proof.
  induction t.
  - simpl. apply pure_var.
  - simpl. apply pure_abs. assumption.
  - simpl. apply pure_app; assumption.
  - simpl. apply pure_m_subst; assumption.
Qed.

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
(** As explained in Section %\ref{sec:intro}%, the compositional Z property decomposes the reduction relation into two subrelations and requires a Z-like property for each of them. For the $\lambda_x$-calculus, we have ${\to_{lx}} = {\to_b} \cup {\to_x}$, and the proof of the compositional Z property is summarized by the following diagrams:
%\begin{equation}\label{lx:zprop-proof}
 \xymatrix{ t_1 \ar@[blue][r]_{x} & t_2 \ar@[blue]@{.>>}[dl]^{x} & & & t_1 \ar[r]_{b} & t_2 \ar@{.>>}[dl]^{lx}\\
P\ t_1 \ar@[green]@{.>>}[r]_{x} \ar@[red]@{.>>}[d]_{lx} & P\ t_2 & & & B(P\ t_1) \ar@{.>>}[r]_{lx} & B(P\ t_2) \\
 B(P\ t_1) \ar@[orange]@{.>>}[r]_{lx} & B(P\ t_2) & & & & \\}
\end{equation}%

The proof that the complete permutation function [P] is a Z function for the relation $\to_x$ (blue and green arrows) uses the fact that the explicit substitution implements the metasubstitution when its body is pure, i.e., when the body has no explicit substitution operator. This is formalized in the next lemma. Note that the hypothesis that [t1] is pure is needed because the $\lambda_x$-calculus does not have composition of explicit substitutions (cf. %\cite{kesnerTheoryExplicitSubstitutions2009a}%), and hence the propagation of the outermost substitution $[y := t_2]$ in the term $[y := t_2]([x := t_1]t)$ must be delayed until the inner substitution $[x := t_1]$ is completely propagated.
 *)

Lemma pure_scx: forall t1 x t2, pure t1 -> ([x := t2]t1) ↠x ({x := t2}t1).
Proof.
  induction t1 as [y | t1' y IH | t1' t2' IH1 IH2 | t1' t2' y IH2 IH1 ] using n_sexp_size_induction. 
  - intros x t2 Hpure. unfold m_subst. rewrite subst_rec_fun_equation. destruct (x == y).
    + subst. apply rtrans with t2.
      * apply step_redex. apply scx_aeq_step with ([y := t2] n_var y) t2.
        ** apply aeq_refl.
        ** apply step_var.
        ** apply aeq_refl.
      * apply refltrans_refl.
    + apply rtrans with (n_var y).
      * apply step_redex. apply scx_aeq_step with  ([x := t2] n_var y) (n_var y).
        ** apply aeq_refl.
        ** apply step_gc. symmetry; assumption.
        ** apply aeq_refl.        
      * apply refltrans_refl.
  - intros x t2 Hpure. case (x == y).
    + intro Heq. subst. apply rtrans with (n_abs y t1').
      * apply step_redex. apply scx_aeq_step with ([y := t2] n_abs y t1') (n_abs y t1').
        ** apply aeq_refl.
        ** apply step_abs1.
        ** apply aeq_refl.
      * unfold m_subst. rewrite subst_rec_fun_equation. rewrite eq_dec_refl. apply refltrans_refl.
    + intro Hneq. pose proof in_or_notin as Hin. specialize (Hin y (fv_nom t2)). destruct Hin as [Hin | Hnotin].
      * pick fresh z for ({{x}} \u {{y}} \u fv_nom t1' \u fv_nom t2). apply rtrans with (n_abs z ([x := t2] (swap y z t1'))).
        ** apply step_redex. apply scx_aeq_step with ([x := t2] n_abs y t1') (n_abs z ([x := t2] swap y z t1')).
           *** apply aeq_refl.
           *** apply step_abs3.
               **** symmetry; assumption.
               **** apply notin_union_2 in Fr. apply notin_union_1 in Fr. apply notin_singleton_1 in Fr. symmetry; assumption.
               **** apply notin_union_1 in Fr. apply notin_singleton_1 in Fr. symmetry; assumption.
               **** assumption.
               **** do 2 apply notin_union_2 in Fr. apply notin_union_1 in Fr. assumption.
               **** repeat apply notin_union_2 in Fr. assumption.
           *** apply aeq_refl.
        ** apply refltrans_composition with (n_abs z ({x := t2} swap y z t1')).
           *** apply refltrans_n_abs. apply IH.
               **** simpl. rewrite swap_size_eq. lia.
               **** apply pure_swap. inversion Hpure; subst. assumption.
           *** apply refl. apply aeq_sym. apply aeq_m_subst_abs_neq.
               **** assumption.
               **** apply notin_union.
                    ***** repeat apply notin_union_2 in Fr. assumption.
                    ***** apply notin_union.
                    ****** simpl. apply notin_remove_2. do 2 apply notin_union_2 in Fr. apply notin_union_1 in Fr. assumption.
                    ****** apply notin_union_1 in Fr. assumption.
      * apply rtrans with (n_abs y ([x := t2] t1')).
        ** apply step_redex. apply scx_aeq_step with ([x := t2] n_abs y t1') (n_abs y ([x := t2] t1')).
           *** apply aeq_refl.
           *** apply step_abs2.
               **** symmetry; assumption.
               **** assumption.
           *** apply aeq_refl.
        ** apply refltrans_composition with (n_abs y ({x := t2} t1')).
           *** apply refltrans_n_abs. apply IH.
               **** simpl. lia.
               **** inversion Hpure; subst. assumption.
           *** apply refl. pick fresh z for (fv_nom t2 \u fv_nom t1' \u {{x}} \u {{y}}). apply aeq_trans with (n_abs z ({x := t2} (swap y z t1'))).
               **** apply aeq_abs_diff.
                    ***** repeat apply notin_union_2 in Fr. apply notin_singleton_1 in Fr. assumption.
                    ***** apply fv_nom_remove.
                    ****** assumption.
                    ****** apply notin_remove_2. apply notin_fv_nom_swap. apply notin_union_2 in Fr. apply notin_union_1 in Fr. assumption.
                    ***** apply aeq_trans with ({vswap z y x := swap z y t2} swap z y (swap y z t1')).
                  ******** rewrite (swap_symmetric _ y z). rewrite swap_involutive. rewrite vswap_not.
                  ********* apply aeq_m_subst_in. apply aeq_sym. apply aeq_swap_reduction.
                  ********** apply notin_union_1 in Fr. assumption.
                  ********** assumption.
                  ********* do 2 apply notin_union_2 in Fr. apply notin_union_1 in Fr. apply notin_singleton_1 in Fr. symmetry; assumption.
                  ********* symmetry; assumption.
                  ******** apply aeq_sym. apply aeq_swap_m_subst.
               **** apply aeq_sym. unfold m_subst at 1. rewrite subst_rec_fun_equation. destruct (x == y).
                    ***** contradiction.
                    ***** destruct (atom_fresh
                                      (Metatheory.union (fv_nom t2) (Metatheory.union (fv_nom (n_abs y t1')) (singleton x)))) as [z']. assert (Hnotin' := n0). apply notin_union_2 in n0. apply notin_union_1 in n0. simpl in n0. apply notin_remove_1 in n0. case (y == z'). 
                    ****** intro Heq. subst. rewrite swap_id. case (z == z').
                    ******* intro Heq. subst. rewrite swap_id. apply aeq_refl.
                    ******* intro Hneq'. apply aeq_abs_diff.
                    ******** symmetry; assumption.
                    ******** apply fv_nom_remove.
                    ********* apply notin_union_1 in Hnotin'. assumption.
                    ********* apply notin_remove_2. apply notin_fv_nom_swap. apply notin_union_2 in Fr. apply notin_union_1 in Fr. assumption.
                    ******** apply aeq_trans with ({ vswap z z' x := swap z z' t2} swap z z' (swap z' z t1')).
                    ********* rewrite vswap_not.
                    ********** rewrite (swap_symmetric _ z' z). rewrite swap_involutive. apply aeq_m_subst_in. apply aeq_sym. apply aeq_swap_reduction.
                    *********** apply notin_union_1 in Fr; assumption.
                    *********** apply notin_union_1 in Hnotin'; assumption.
                    ********** do 2 apply notin_union_2 in Fr. apply notin_union_1 in Fr. apply notin_singleton_1 in Fr. symmetry; assumption.
                    ********** repeat apply notin_union_2 in Hnotin'. apply notin_singleton_1 in Hnotin'. symmetry; assumption.
                    ********* apply aeq_sym. apply aeq_swap_m_subst.
                    ****** intro Hneq'. destruct n0. 
                    ******* contradiction. 
                    ******* case (z == z'). 
                    ******** intro Heq. subst. apply aeq_refl. 
                    ******** intro Hneq''. apply aeq_abs_diff. 
                    ********* symmetry; assumption. 
                    ********* apply fv_nom_remove.
                    ********** apply notin_union_1 in Hnotin'. assumption.
                    ********** apply notin_remove_2. apply notin_fv_nom_swap_neq.
                    *********** symmetry; assumption.
                    *********** symmetry; assumption.
                    *********** assumption.
                    ********* apply aeq_trans with ({ vswap z z' x := swap z z' t2} swap z z' (swap y z t1')).
                    ********** rewrite vswap_not.
                    *********** apply aeq_trans with ({x := t2} swap z z' (swap y z t1')).
                    ************ apply aeq_m_subst_out. apply aeq_sym. rewrite (swap_symmetric _ z z'). rewrite (swap_symmetric _ y z). rewrite (swap_symmetric _ y z'). apply aeq_swap_swap.
                    ************* apply notin_union_2 in Hnotin'. apply notin_union_1 in Hnotin'. simpl in Hnotin'.  apply notin_remove_1 in Hnotin'. destruct Hnotin'; assumption.
                    ************* apply notin_union_2 in Fr. apply notin_union_1 in Fr. assumption.
                    ************ apply aeq_m_subst_in. apply aeq_sym. apply aeq_swap_reduction.
                    ************* apply notin_union_1 in Fr; assumption.
                    ************* apply notin_union_1 in Hnotin'; assumption.
                    *********** do 2 apply notin_union_2 in Fr. apply notin_union_1 in Fr. apply notin_singleton_1 in Fr. symmetry; assumption.
                    *********** repeat apply notin_union_2 in Hnotin'. apply notin_singleton_1 in Hnotin'. symmetry; assumption.
                    ********** apply aeq_sym. apply aeq_swap_m_subst.                      
  (** %\begin{proofbox}% The proof is by induction on the size of [t1]. The interesting case is when $t_1 = \lambda_y.t_1'$, where we need to prove that $[x := t_2](\lambda_y.t_1') \tto_x \metasub{(\lambda_y.t_1')}{x}{t_2}$. There are two cases:
%\begin{enumerate}
 \item $(x = y)$: $[y := t_2](\lambda_y.t_1') \longrightarrow_{abs1} \lambda_y.t_1' = \metasub{(\lambda_y.t_1')}{y}{t_2}$.
 \item $(x \neq y)$: Consider the following subcases:
  \begin{enumerate}
   \item If $y\in fv(t_2)$, let $z$ be a fresh variable. Then
     $\begin{array}{llll}
       [x := t_2](\lambda_y.t_1') & \longrightarrow_{abs3} &       \lambda_z. [x := t_2](\swap{y}{z}{t_1'}) & \tto_x^{(i.h.)} \\ \lambda_z.\metasub{(\swap{y}{z}{t_1'})}{x}{t_2} & \stackrel{(\star)}{=_\alpha} & \metasub{(\lambda_y.t_1')}{x}{t_2}. & \end{array}$
   \item If $y\notin fv(t_2)$ then $[x := t_2](\lambda_y.t_1') \longrightarrow_{abs2} \lambda_y.([x := t_2] t_1') \tto_x^{(i.h.)} \lambda_y.(\metasub{t_1'}{x}{t_2}) \stackrel{(\star)}{=_\alpha}  \metasub{(\lambda_y.t_1')}{x}{t_2}$. 
  \end{enumerate}
\noindent where the ($\star$) step (in both subcases) is intuitively simple but has a tricky proof since the definition (\ref{msubst}) of metasubstitution systematically renames variables whenever it crosses an abstraction. \hfill$\Box$
 \end{enumerate}% %\end{proofbox}% *)
  - intros x t2 Hpure. apply rtrans with (n_app ([x := t2]t1') ([x := t2]t2')).
    + apply step_redex. apply scx_aeq_step with ([x := t2] n_app t1' t2') (n_app ([x := t2] t1') ([x := t2] t2')).
      * apply aeq_refl.
      * apply step_app.
      * apply aeq_refl.
    + apply refltrans_composition with (n_app ({x := t2}t1') ({x := t2}t2')).
      * apply refltrans_composition with (n_app ({x := t2} t1') ([x := t2] t2')).
        ** apply refltrans_n_app_left. apply IH1.
           *** simpl. lia.
           *** inversion Hpure; subst. assumption.
        ** apply refltrans_n_app_right. apply IH1.
           *** simpl. lia.
           *** inversion Hpure; subst. assumption.           
      * apply refl. rewrite m_subst_app. apply aeq_refl.
  - intros x t2 Hpure. inversion Hpure.
Qed.

Lemma refltrans_P: forall t, t ↠x (P t).
Proof.
  induction t.
    - simpl. apply refltrans_refl.
    - simpl. apply refltrans_n_abs. assumption.
    - simpl. apply refltrans_n_app; assumption.
    - simpl. apply refltrans_composition with ([x :=  t2] P t1).
      + apply refltrans_n_sub_out. assumption.
      + apply refltrans_composition with ([x := P t2] P t1).
        * apply refltrans_n_sub_in. assumption.
        * apply pure_scx. apply pure_P.
(** %\begin{proofbox}% The proof is by induction on [t]. The interesting case is when [t] is an explicit substitution, i.e., [t] = $\esub{t_1}{x}{t_2}$. In this case, we have to show that %\[\esub{t_1}{x}{t_2} \tto_x P(\esub{t_1}{x}{t_2})\]%
%\noindent% where $P(\esub{t_1}{x}{t_2}) = \metasub{(P\ t_1)}{x}{P\ t_2}$ by definition of $P$. This is done as follows:
%\begin{mathpar}{\scriptsize 
 \inferrule*[right={(T)}]{\inferrule{(\star)}{\esub{t_1}{x}{t_2} \tto_x \esub{(P\ t_1)}{x}{P\ t_2}} \and \inferrule{(\star\star)}{\esub{(P\ t_1)}{x}{P\ t_2} \tto_x \metasub{(P\ t_1)}{x}{P\ t_2}}}{\esub{t_1}{x}{t_2} \tto_x \metasub{(P\ t_1)}{x}{P\ t_2}}}
\end{mathpar}
\noindent% where (T) is a transitivity step, $(\star)$ follows from the induction hypothesis for $t_1$ and $t_2$, since $\tto_x$ is compatible with explicit substitutions, and $(\star\star)$ follows from Lemma [pure_scx], since $P\ t_1$ is pure by Lemma [pure_P]. $\hfill\Box$ %\end{proofbox}% *)
Qed.

(** Therefore, Lemma [refltrans_P] proves the blue arrows in %(\ref{lx:zprop-proof})%. The green arrow in %(\ref{lx:zprop-proof})% is given by Lemma [scx_P] below, which shows that $P\ t_1 =_{\alpha} P\ t_2$. The main auxiliary results needed for [scx_P] are: *)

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

Lemma scx_P: forall t1 t2, (t1 →x t2) -> (P t1) =α (P t2).
Proof.
  intros t1 t2 H. induction H.
  - induction H. inversion H0; subst.
    + (* var *) apply aeq_P in H. simpl in H. rewrite m_subst_var_eq in H. apply aeq_P in H1. apply aeq_trans with (P u'); assumption.
    + (* gc *) apply aeq_P in H. simpl in H. rewrite m_subst_var_neq in H.
      * apply aeq_P in H1. apply aeq_trans with (n_var x); assumption.
      * assumption.
    + (* abs1 *) apply aeq_P in H. apply aeq_P in H1. simpl in *. rewrite m_subst_abs_eq in H. apply aeq_trans with (n_abs y (P t1)); assumption.
    + (* abs2 *) apply aeq_P in H. apply aeq_P in H1. simpl in *. apply aeq_trans with ({y := P t2} n_abs x (P t1)).
        ** assumption.
        ** apply aeq_trans with (n_abs x ({y := P t2} P t1)).
           *** apply aeq_m_subst_n_abs_neq_notin.
               **** assumption.
               **** apply notin_P. assumption.
           *** assumption.
    + (* abs3 *) apply aeq_trans with (P ([y := t2] (n_abs x t1))).
      ** apply aeq_P in H. assumption.
      ** apply aeq_trans with (P (n_abs z ([y := t2] (swap x z t1)))).
         *** simpl. apply aeq_trans with (n_abs z
                                            ({y := P t2} (swap x z (P t1)))).
             **** apply aeq_m_subst_abs_neq.
                  ***** symmetry; assumption.
                  ***** apply notin_union.
                       ****** apply notin_P; assumption.
                       ****** apply notin_union.
                            ******* simpl. apply notin_remove_2. apply notin_P; assumption.
                            ******* apply notin_singleton. symmetry; assumption.
             **** apply aeq_abs_same. apply aeq_m_subst_out. apply aeq_sym. apply aeq_swap_P.
         *** apply aeq_P in H1. assumption.
    + apply aeq_P in H. apply aeq_P in H1. simpl in *. rewrite m_subst_app in H. apply aeq_trans with (n_app ({y := P t3} P t1) ({y := P t3} P t2)); assumption.
  - simpl. apply aeq_abs_same. assumption.
  - simpl. apply aeq_app.
    + assumption.
    + apply aeq_refl.
  - simpl. apply aeq_app.
    + apply aeq_refl.
    + assumption.
  - simpl. apply aeq_m_subst_eq.
    + assumption.
    + apply aeq_refl.
  - simpl. apply aeq_m_subst_eq.
    + apply aeq_refl.
    + assumption.
Qed.
(** %\begin{proofbox}% The proof is by induction on the reduction [(t1 →x t2)]. The non-trivial case is when [t1] $\to_{abs3}$ [t2]. In this case, %\vspace{0.3cm}%

 [t1] $= \esub{(\lambda_x.t_1')}{y}{t_2'} \to_{abs3} \lambda_z.\esub{(\swap{x}{z}{t_1'})}{y}{t_2'} =$ [t2], %\vspace{0.3cm}%

%\noindent% where $x \neq y$ and $z$ is a fresh variable. We proceed as follows:
%\begin{mathpar}{\scriptsize
 \inferrule*[right={(def. $P$)}]{\inferrule*[right={$(aeq\_swap\_P)$}]{\inferrule*[right={$(\diamond)$}]{~}{\metasub{\lambda_x.(P\ t_1')}{y}{P\ t_2'} =_{\alpha}  \lambda_z.\metasub{(\swap{x}{z}{P\ t_1'})}{y}{P\ t_2'}}}{\metasub{\lambda_x.(P\ t_1')}{y}{P\ t_2'} =_{\alpha}  \lambda_z.\metasub{P\ (\swap{x}{z}{t_1'})}{y}{P\ t_2'}}} {P\ (\esub{(\lambda_x.t_1')}{y}{t_2'}) =_{\alpha} P\ (\lambda_z.\esub{(\swap{x}{z}{t_1'})}{y}{t_2'})}} 
\end{mathpar}
\noindent% where $(\diamond)$ is an application of Lemma [aeq_m_subst_abs_neq]. %\hfill% $\Box$ %\end{proofbox}%

The red arrow in %(\ref{lx:zprop-proof})% is given by Lemma [pure_refltrans_B]: *)

Lemma pure_refltrans_B: forall t, pure t ->  t ↠lx (B t).
Proof.
  induction t as [x | t1 x IH | t1 t2 IH1 IH2 | t1 t2 x IH2 IH1 ] using n_sexp_size_induction.
    - (* var *) intro Hpure. simpl. apply refltrans_refl.
    - (* abs *) intro Hpure. simpl. apply refltrans_n_abs_lx. apply IH.
      + simpl. lia.
      + inversion Hpure; subst. assumption.
    - (* app *) intro Hpure. inversion Hpure; subst. destruct t1 eqn:Ht1.
      + simpl. apply refltrans_n_app_right_lx. apply IH1.
        * simpl. lia.
        * assumption.
      + simpl. apply refltrans_composition with (n_app (B (n_abs x n)) t2).
        * apply refltrans_n_app_left_lx. apply IH1.
          ** simpl. lia.
          ** assumption.
        * apply refltrans_composition with (n_app (B (n_abs x n)) (B t2)).
          ** apply refltrans_n_app_right_lx. apply IH1.
             *** simpl. lia.
             *** assumption.
          ** apply refltrans_composition with ([x := B t2](B n)).
             *** apply refltrans_lx_b. apply rtrans with ([x := B t2] B n); try apply refltrans_refl. apply step_redex. apply betax_aeq_step with (n_app (n_abs x (B n)) (B t2)) ([x := B t2] B n).
                **** apply aeq_refl.
                **** apply step_betax.
                **** apply aeq_refl.
             *** apply refltrans_lx_x. apply pure_scx. apply pure_B. inversion H1; subst. assumption.
      + change (B (n_app (n_app n1 n2) t2)) with (n_app (B (n_app n1 n2)) (B t2)). apply refltrans_n_app_lx.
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
\noindent% where ($\nabla$) is an application of Lemma %\rocqsrc*{lx_nom.refltrans_n_app_left_lx}{\coqdoclemma{refltrans\_n\_app\_left\_lx}}% and $(\star)$ is proved as follows:
%\begin{mathpar}{\scriptsize
\inferrule*[right={(T)}]{
(\star\star) \and \inferrule{(\dagger)}{(B(\lambda_x.t_1'))\ (B\ t_2) \tto_{lx} \metasub{(B\ t_1')}{x}{(B\ t_2)}}}
{(B(\lambda_x.t_1'))\ t_2 \tto_{lx} \metasub{(B\ t_1')}{x}{(B\ t_2)}}}
\end{mathpar}
\noindent% where (T) is a transitivity step and ($\star\star$) is given by:

%\begin{mathpar}{\scriptsize
\inferrule*[left={($\diamond$)}]{\inferrule*[right={(i.h.)}]{~}{t_2 \tto_{lx} (B\ t_2)}}{(B(\lambda_x.t_1'))\ t_2 \tto_{lx} (B(\lambda_x.t_1'))\ (B\ t_2)}}
\end{mathpar}
\noindent% where ($\diamond$) is an application of Lemma %\rocqsrc*{lx_nom.refltrans_n_app_right_lx}{\coqdoclemma{refltrans\_n\_app\_right\_lx}}%. Finally, ($\dagger$) is given by the reduction:
%\[(B(\lambda_x.t_1'))\ (B\ t_2) \to_{b} \esub{(B\ t_1')}{x}{B\ t_2} \stackrel{(\star\star\star)}{\tto_{lx}} \metasub{(B\ t_1')}{x}{(B\ t_2)}\]
\noindent% where ($\star\star\star$) follows from Lemma %\rocqsrc*{lx_nom.pure_scx}{\coqdoclemma{pure\_scx}}%, since $B\ t_1'$ is pure by Lemma %\rocqsrc*{lx_nom.pure_B}{\coqdoclemma{pure\_B}}%. $\hfill\Box$ %\end{proofbox}% 

In order to complete the proof of the left diagram in %(\ref{lx:zprop-proof})%, we need to show that $B(P\ t_1) \tto_{lx} B(P\ t_2)$ (orange arrow). By Lemma %\rocqsrc*{lx_nom.scx_P}{\coqdoclemma{scx\_P}}%, $P\ t_1 =_{\alpha} P\ t_2$, and we conclude because [B] is stable under $\alpha$-equivalence, as shown by the following lemma: *)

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

(** We now turn to the right diagram in (%\ref{lx:zprop-proof}%): given $t_1 \to_{b} t_2$, we want to prove that $t_2 \tto_{lx} B(P\ t_1) \tto_{lx} B(P\ t_2)$. The first part is Lemma [step_b_refltrans_lx_B_P] below, which is proved by induction on the reduction $t_1 \to_{b} t_2$; its tricky step is to prove that %\begin{equation}\label{eq:lx:beta}
\metasub{(B(P\ t_1))}{x}{B(P\ t_2)} \tto_{lx} B(\metasub{(P\ t_1)}{x}{P\ t_2})
\end{equation}
\noindent% To prove it, we use the fact that $\to_{lx}$ simulates $\to_{\beta}$, which is now defined as in %(\ref{lambda:beta})%, but over [n_sexp] terms.
 *)

(* begin hide *)
Inductive beta_redex : Rel n_sexp :=
| step_beta : forall (t1 t2: n_sexp) (x: atom),
    beta_redex (n_app  (n_abs x t1) t2)  ({x := t2}t1).

Inductive beta_aeq: Rel n_sexp :=
| beta_aeq_step: forall t t' u u', t =α t' -> beta_redex t' u' -> u' =α u -> beta_aeq t u.

Definition beta_ctx t u := ctx beta_aeq t u. 
Notation "t →β u" := (beta_ctx t u) (at level 60).
Notation "t ↠β u" := (refltrans beta_ctx t u) (at level 60).
(* end hide *)

(** On pure terms, every $\beta$-step can be simulated by a $\tto_{lx}$-reduction. This allows us to reduce the proof of %(\ref{eq:lx:beta})% to a statement about $\beta$-reduction: *)

Lemma pure_beta_lx: forall t1 t2, pure t1 -> (t1 →β t2) -> (t1 ↠lx t2).
Proof.
  intros t1 t2 Hpure1 H. induction H.
    - inversion H; subst. inversion H1; subst. apply refltrans_composition with (n_app (n_abs x t0) t3).
      + apply refl. assumption.
      + apply refltrans_composition with ({x := t3} t0).
        * apply rtrans with ([x := t3] t0).
          ** apply b_rule. apply step_redex. apply betax_aeq_step with (n_app (n_abs x t0) t3) ([x := t3] t0); try apply aeq_refl. apply step_betax.
          ** apply refltrans_lx_x. apply pure_scx. assert (Hpure3: pure (n_app (n_abs x t0) t3)).
            *** apply aeq_pure with t1; assumption.
            *** inversion Hpure3.  inversion H5. assumption. 
        * apply refl. assumption.
    - apply refltrans_n_abs_lx. inversion Hpure1. apply IHctx; assumption.
    - apply refltrans_n_app_left_lx. inversion Hpure1. apply IHctx; assumption.
    - apply refltrans_n_app_right_lx. inversion Hpure1. apply IHctx; assumption.
    - inversion Hpure1.
    - inversion Hpure1.
Qed.

(** Since this lemma extends to $\tto_{\beta}$ by a straightforward induction on the number of steps, it remains to show that
%\[
\metasub{(B(P\ t_1))}{x}{B(P\ t_2)} \tto_{\beta} B(\metasub{(P\ t_1)}{x}{P\ t_2})
\]
\noindent% which is the statement of the following lemma: *)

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

Corollary pure_refltrans_beta_lx: forall t1 t2, pure t1 -> (t1 ↠β t2) -> (t1 ↠lx t2).
Proof.
  intros t1 t2 H H1. induction H1.
    - apply refl. assumption.
    - apply refltrans_composition with t2.
      + apply pure_beta_lx; try assumption.
      + apply IHrefltrans. pose proof pure_beta_trans. apply (pure_beta_trans _ t2) in H; assumption.
    - apply refltrans_composition with t2.
      + apply refl. assumption.
      + apply IHrefltrans. apply aeq_pure with t1; assumption.
Qed.

Lemma refltrans_n_app_B_lx: forall t1 t2, pure t1 -> n_app (B t1) (B t2) ↠lx (B (n_app t1 t2)).
Proof.
  induction t1.
  - intros t2 Hpure. simpl. apply refltrans_n_app_right_lx. apply refl. apply aeq_refl.
  - intros t2 Hpure. simpl. apply refltrans_composition with ([x := B t2] B t1).
    + apply rtrans with ([x := B t2] B t1).
      * apply b_rule. apply step_redex. apply betax_aeq_step with (n_app (n_abs x (B t1)) (B t2)) ([x := B t2] B t1).
        ** apply aeq_refl.
        ** apply step_betax.
        ** apply aeq_refl.
      * apply refl. apply aeq_refl.
    + apply refltrans_lx_x. apply pure_scx. apply pure_B. inversion Hpure; subst. assumption.
  - intros t2 Hpure. inversion Hpure; subst; clear Hpure. change (B (n_app (n_app t1_1 t1_2) t2)) with (n_app (B (n_app t1_1 t1_2)) (B t2)). apply refl. apply aeq_refl.
  - intros t2 Hpure. inversion Hpure.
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
\noindent% where the first step applies the induction hypothesis to $t_{12}$ in the argument of the application (Lemma %\rocqsrc*{ZtoConfl_nom.refltrans_n_app_right}{\coqdoclemma{refltrans\_n\_app\_right}}%), and ($\diamond$) is Lemma %\rocqsrc*{lx_nom.n_app_refltrans_beta_B}{\coqdoclemma{n\_app\_refltrans\_beta\_B}}%.

%\par\smallskip\noindent The other non-trivial case is when $t_{11}$ is an abstraction $\lambda_y.t_{11}'$ (the remaining cases follow directly from the induction hypothesis). By definition of $B$, the goal is
\begin{center}$\metasub{(\metasub{(B\ t_{11}')}{y}{B\ t_{12}})}{x}{B\ t_2} \tto_{\beta} B (\metasub{((\lambda_y.t_{11}')\ t_{12})}{x}{t_2})$\end{center}
\noindent If $x = y$, the result follows from Lemma \rocqsrc*{msubst.aeq_double_m_subst}{\coqdoclemma{aeq\_double\_m\_subst}} and the induction hypothesis applied to $t_{12}$. If $x \neq y$, let $z$ be a fresh name. Then
{\small\[\begin{array}{l}
\metasub{(\metasub{(B\ t_{11}')}{y}{B\ t_{12}})}{x}{B\ t_2}\\[1ex]
\quad =_{\alpha} \metasub{(\metasub{(\swap{y}{z}{(B\ t_{11}')})}{x}{B\ t_2})}{z}{\metasub{(B\ t_{12})}{x}{B\ t_2}}\\[1ex]
\quad \stackrel{(\star)}{\tto_{\beta}} \metasub{(B(\metasub{(\swap{y}{z}{t_{11}'})}{x}{t_2}))}{z}{B(\metasub{t_{12}}{x}{t_2})}\\[1ex]
\quad =_{\alpha} B (\metasub{((\lambda_y.t_{11}')\ t_{12})}{x}{t_2})
\end{array}\]}
\noindent where the first $\alpha$-equivalence step renames $y$ to $z$ and applies the Substitution Lemma (\rocqsrc*{msubst.m_subst_lemma}{\coqdoclemma{m\_subst\_lemma}}) formalized in \cite{limaFormalizedExtensionSubstitution2023}; ($\star$) applies the induction hypothesis to $t_{12}$ and to $\swap{y}{z}{t_{11}'}$, which has the same size as $t_{11}'$ (Lemma \rocqsrc*{lx_nom.pure_refltrans_beta_m_subst_compat}{\coqdoclemma{pure\_refltrans\_beta\_m\_subst\_compat}}); and the last step follows from the definition of $B$ and Lemma \rocqsrc*{msubst.aeq_m_subst_abs_neq}{\coqdoclemma{aeq\_m\_subst\_abs\_neq}}.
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

(** We can now prove the first part of the right diagram in %(\ref{lx:zprop-proof})%: *)

Lemma step_b_refltrans_lx_B_P: forall t1 t2, (t1 →b t2) -> (t2 ↠lx (B(P t1))).
Proof. 
  intros t1 t2 H. induction H.
  - inversion H; subst. inversion H1; subst. apply refltrans_composition with ([x := t3] t0).
    + apply refl. apply aeq_sym; assumption.
    + apply refltrans_composition with (B (P (n_app (n_abs x t0) t3))).
      * simpl. apply refltrans_composition with ([x := (B (P t3))] (B (P t0))).
        ** apply refltrans_n_sub_lx.
           *** apply refltrans_composition with (P t3).
               **** apply refltrans_lx_x. apply refltrans_P.
               **** apply pure_refltrans_B. apply pure_P.
           *** apply refltrans_composition with (P t0).
               **** apply refltrans_lx_x. apply refltrans_P.
               **** apply pure_refltrans_B. apply pure_P.
        ** apply refltrans_lx_x. apply pure_scx. apply pure_B. apply pure_P.
      * apply refl. apply aeq_B. apply aeq_P. apply aeq_sym. assumption.
  - simpl. apply refltrans_n_abs_lx. apply IHctx.
  - apply refltrans_composition with (n_app (B (P t1)) (B (P t2))).
    + apply refltrans_n_app_lx.
      * assumption.
      * apply refltrans_composition with (P t2).
        ** apply refltrans_lx_x. apply refltrans_P.
        ** apply pure_refltrans_B. apply pure_P.
    + apply refltrans_n_app_B_lx. apply pure_P.
  - simpl P. apply refltrans_composition with (n_app (B (P t1)) (B (P t2))).
    * apply refltrans_n_app_lx.
      ** apply refltrans_composition with (P t1).
         *** apply refltrans_lx_x. apply refltrans_P.
         *** apply pure_refltrans_B. apply pure_P.
      ** assumption.
    * apply refltrans_n_app_B_lx. apply pure_P.
  - simpl. apply refltrans_composition with (B([x := (P t2)] (P t1))).
    + simpl. apply refltrans_n_sub_lx.
      * apply refltrans_composition with (P t2).
        ** apply refltrans_lx_x. apply refltrans_P.
        ** apply pure_refltrans_B. apply pure_P.
      * apply IHctx. 
    + simpl. apply refltrans_composition with ({x := B (P t2)} B (P t1)).
      * apply refltrans_lx_x. apply pure_scx. apply pure_B. apply pure_P.
      * apply pure_refltrans_beta_lx.
        ** apply pure_m_subst; apply pure_B; apply pure_P.
        ** apply pure_m_subst_refltrans_beta_B; apply pure_P.
  - apply refltrans_composition with (([x := (B (P t2))] (B (P t1)))).
    + apply refltrans_n_sub_lx.
      * assumption.
      * apply refltrans_composition with (P t1).
        ** apply refltrans_lx_x. apply refltrans_P.
        ** apply pure_refltrans_B. apply pure_P.
    + simpl. apply refltrans_composition with ({x := (B (P t2))} (B (P t1))).
      * apply refltrans_lx_x. apply pure_scx. apply pure_B. apply pure_P.
      * apply pure_refltrans_beta_lx.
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

%\noindent% where (sub) is Lemma %\rocqsrc*{lx_nom.refltrans_n_sub_lx}{\coqdoclemma{refltrans\_n\_sub\_lx}}%, (T) is transitivity, and $(\star)$ is the composition of $t_{12} \tto_x P\ t_{12}$ (Lemma %\rocqsrc*{lx_nom.refltrans_P}{\coqdoclemma{refltrans\_P}}%) with $P\ t_{12} \tto_{lx} B(P\ t_{12})$ (Lemma %\rocqsrc*{lx_nom.pure_refltrans_B}{\coqdoclemma{pure\_refltrans\_B}}%, since $P\ t_{12}$ is pure by Lemma %\rocqsrc*{lx_nom.pure_P}{\coqdoclemma{pure\_P}}%). The reduction $(\star\star)$, that is, $B(\esub{(P\ t_{11})}{x}{P\ t_{12}}) \tto_{lx} B(\metasub{(P\ t_{11})}{x}{P\ t_{12}})$, is proved as follows:

%{\small\begin{mathpar}
\inferrule*[right={(def. $B$)}]{\inferrule*[right={(T)}]{(\star\star\star) \and (\dagger)}{\esub{(B(P\ t_{11}))}{x}{B(P\ t_{12})} \tto_{lx} B(\metasub{(P\ t_{11})}{x}{P\ t_{12}})}}{B(\esub{(P\ t_{11})}{x}{P\ t_{12}}) \tto_{lx} B(\metasub{(P\ t_{11})}{x}{P\ t_{12}})}
\end{mathpar}}%

%\noindent% where $(\star\star\star)$ is the reduction $\esub{(B(P\ t_{11}))}{x}{B(P\ t_{12})} \tto_{lx} \metasub{(B(P\ t_{11}))}{x}{B(P\ t_{12})}$, an $x$-reduction given by Lemma %\rocqsrc*{lx_nom.pure_scx}{\coqdoclemma{pure\_scx}}%, since $B(P\ t_{11})$ is pure (Lemmas %\rocqsrc*{lx_nom.pure_B}{\coqdoclemma{pure\_B}}% and %\rocqsrc*{lx_nom.pure_P}{\coqdoclemma{pure\_P}}%), and ${\to_x} \subseteq {\to_{lx}}$. The reduction $(\dagger)$ is the tricky part of the proof: Lemma %\rocqsrc*{lx_nom.pure_m_subst_refltrans_beta_B}{\coqdoclemma{pure\_m\_subst\_refltrans\_beta\_B}}% gives $\metasub{(B(P\ t_{11}))}{x}{B(P\ t_{12})} \tto_{\beta} B(\metasub{(P\ t_{11})}{x}{P\ t_{12}})$, and this $\beta$-reduction is simulated by an $lx$-reduction because $\to_{lx}$-steps simulate $\beta$-steps on pure terms (Lemma %\rocqsrc*{lx_nom.pure_beta_lx}{\coqdoclemma{pure\_beta\_lx}}%). $\hfill\Box$ %\end{proofbox}% *)
Qed.  

(** Finally, the last part of the right diagram in %(\ref{lx:zprop-proof})% is the following lemma: *)

Lemma refltrans_lx_B_P: forall t1 t2, (t1 →b t2) -> (B (P t1)) ↠lx (B (P t2)).
Proof. 
 intros t1 t2 H. apply  pure_refltrans_beta_lx. 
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
\item (a) is Lemma \rocqsrc*{lx_nom.b_refltrans_beta_P}{\coqdoclemma{b\_refltrans\_beta\_P}}: $P$ maps each $b$-step to a $\beta$-reduction. In fact, $P$ turns every explicit substitution into a metasubstitution, so the $b$-step $(\lambda_x.t)\ u \to_b \esub{t}{x}{u}$ becomes the $\beta$-step $(\lambda_x.P\ t)\ (P\ u) \to_{\beta} \metasub{(P\ t)}{x}{P\ u}$;
\item (b) is Lemma \rocqsrc*{lx_nom.refltrans_beta_B}{\coqdoclemma{refltrans\_beta\_B}}: $B$ preserves $\beta$-reductions that start from a pure term, and $P\ t_1$ is pure by Lemma \rocqsrc*{lx_nom.pure_P}{\coqdoclemma{pure\_P}};
\item (c) is Lemma \rocqsrc*{lx_nom.pure_refltrans_beta_lx}{\coqdoclemma{pure\_refltrans\_beta\_lx}}: on pure terms, every $\beta$-reduction is simulated by an $lx$-reduction, and $B(P\ t_1)$ is pure by Lemmas \rocqsrc*{lx_nom.pure_B}{\coqdoclemma{pure\_B}} and \rocqsrc*{lx_nom.pure_P}{\coqdoclemma{pure\_P}}.
\end{itemize}
\vspace{-\baselineskip}%
$\hfill\Box$ %\end{proofbox}% *)

(** The diagrams in (%\ref{lx:zprop-proof}%) are formalized as the predicate [Z_comp_aeq] used in the next lemma: *)
Lemma lambda_x_Z_comp_aeq: Z_comp_aeq lambdax.
Proof.
  unfold Z_comp_aeq. exists scx_ctx, betax_ctx, P, B. split.
  - intros t1 t2; split.
    + intro Hlx. apply union_or. apply or_comm. inversion Hlx; subst.
      * left. assumption.
      * right. assumption.
    + intro Hunion. inversion Hunion; subst.
      * apply x_rule. assumption.
      * apply b_rule. assumption.
  - split.
    + intros t1 t2 Hx. split.
      * apply scx_P. assumption.
      * unfold comp. apply scx_P in Hx. apply aeq_B. assumption. 
    + split.
      * intros t1 t2 Haeq. unfold comp. apply aeq_B. apply aeq_P. assumption.
      * split.
        ** intro t. apply refltrans_P.
        ** split.
        *** intros t1 t2 H. rewrite H. apply pure_refltrans_B. apply pure_P.
        *** unfold f_is_weak_Z. unfold comp. intros t1 t2 H. split.
            **** apply step_b_refltrans_lx_B_P. assumption.
            **** apply refltrans_lx_B_P. assumption.
Qed.
(** %\begin{proofbox}% We take $R_1 = {\to_x}$, $R_2 = {\to_b}$, $f_1 = P$ and $f_2 = B$, and check the conditions of [Z_comp_aeq] against the diagrams in %(\ref{lx:zprop-proof})%:
%\begin{itemize}
\item ${\to_{lx}} = {\to_x} \cup {\to_b}$, by the definition of $\to_{lx}$;
\item left diagram: if $t_1 \to_x t_2$, then $P\ t_1 =_{\alpha} P\ t_2$ by Lemma \rocqsrc*{lx_nom.scx_P}{\coqdoclemma{scx\_P}}, so the green arrow is an $\alpha$-equivalence, and then $B(P\ t_1) =_{\alpha} B(P\ t_2)$ (orange arrow) by Lemma \rocqsrc*{lx_nom.aeq_B}{\coqdoclemma{aeq\_B}}. The blue arrows follow from $t \tto_x P\ t$, for every $t$ (Lemma \rocqsrc*{lx_nom.refltrans_P}{\coqdoclemma{refltrans\_P}}): we get $t_2 \tto_x P\ t_2 =_{\alpha} P\ t_1$. The red arrow follows from Lemma \rocqsrc*{lx_nom.pure_refltrans_B}{\coqdoclemma{pure\_refltrans\_B}}, since $P\ t_1$ is pure (Lemma \rocqsrc*{lx_nom.pure_P}{\coqdoclemma{pure\_P}});
\item right diagram: if $t_1 \to_b t_2$, then Lemmas \rocqsrc*{lx_nom.step_b_refltrans_lx_B_P}{\coqdoclemma{step\_b\_refltrans\_lx\_B\_P}} and \rocqsrc*{lx_nom.refltrans_lx_B_P}{\coqdoclemma{refltrans\_lx\_B\_P}} give $t_2 \tto_{lx} B(P\ t_1)$ and $B(P\ t_1) \tto_{lx} B(P\ t_2)$, respectively. That is, $B \circ P$ has the weak Z property for $\to_b$ with respect to $\to_{lx}$;
\item finally, $B \circ P$ is compatible with $\alpha$-equivalence, by Lemmas \rocqsrc*{lx_nom.aeq_P}{\coqdoclemma{aeq\_P}} and \rocqsrc*{lx_nom.aeq_B}{\coqdoclemma{aeq\_B}}.
\end{itemize}
\vspace{-\baselineskip}%
$\hfill\Box$ %\end{proofbox}% *)
(** Therefore, we can conclude that the reduction $\to_{lx}$ satisfies the compositional Z property modulo $\alpha$-equivalence. In %\cite{fmm2021}%, we proved that the compositional Z property implies the Z property, which in turn implies confluence. The versions of these results modulo $\alpha$-equivalence give the confluence of $\to_{lx}$: *)
Theorem lambda_x_is_confluent: Confl lambdax.
(* begin show *)
Proof.
  apply Z_prop_aeq_implies_Confl.
  apply Z_comp_aeq_implies_Z_prop_aeq.
  apply lambda_x_Z_comp_aeq.
Qed.
(* end show *)
