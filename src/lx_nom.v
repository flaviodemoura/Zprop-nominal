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

The %{\tt b}% step, defined in [es_nom] as [betax], is as the reduction of a $\beta$-redex $(\lambda_x.t_1)\ t_2$, written [(n_app  (n_abs x t1) t2)] in Rocq, to an explicit substitution:

*)

(** %\noindent% It is performed modulo $\alpha$-equivalence (cf. %\cite{limaFormalizedExtensionSubstitution2023}%). *)

(* end hide *)
(** We write $\to_b$ for the contextual closure of the $b$-step modulo $\alpha$-equivalence, and $\to_{x}$ for the contextual closure of the reduction rules of the substitution calculus that are given below, where $x \neq y$:

%\begin{tcolorbox}
\begin{equation}\label{x:rules}
 \begin{array}{llll}
 \esub{y}{y}{t} & \to_{var} & t & \\
 \esub{x}{y}{t} & \to_{gc} & x & \\
 \esub{(\lambda_y.t_1)}{y}{t_2} & \to_{abs1} & \lambda_y.t_1 & \\
 \esub{(\lambda_x.t_1)}{y}{t_2} & \to_{abs2} & \lambda_x.(\esub{t_1}{y}{t_2}) & \mbox{, if } x \notin fv(t_2). \\
 \esub{(t_1\ t_2)}{y}{t_3} & \to_{app} & (\esub{t_1}{y}{t_3})\ (\esub{t_2}{y}{t_3}) &
\end{array}
\end{equation}
\end{tcolorbox}%

The propagation of a substitution through an abstraction is given by two rules. In $abs1$, $y$ does not occur free in $\lambda_y.t_1$, so the substitution $[y:= t_2]$ has no effect. In $abs2$, the substitution is propagated inside the abstraction, provided that $x$ does not occur free in $t_2$. When $x \in fv(t_2)$, no extra rule is needed: since the rules are applied modulo $\alpha$-equivalence (see [aeq_rule] in [ZtoConfl_nom]), the bound variable $x$ is first renamed to a fresh variable, and then $abs2$ applies (Lemma [scx_abs_rename] below). This is as close as we can get to %\cite{nakazawaCompositionalConfluenceProofs2016}%, which works modulo $\alpha$-equivalence and needs only one rule for abstraction, $\esub{(\lambda_x.t_1)}{y}{t_2} \to \lambda_x.(\esub{t_1}{y}{t_2})$, assuming that bound variables are renamed as needed. The rule $abs1$ is still needed, because without composition of substitutions the term $\esub{t_1}{y}{t_2}$ cannot in general be reduced to $t_1$ when $y \notin fv(t_1)$.

To summarize the notation, ${\to_x} = {\to_{var}} \cup {\to_{gc}} \cup {\to_{abs1}} \cup {\to_{abs2}} \cup {\to_{app}}$ and ${\to_{lx}} = {\to_b} \cup {\to_x}$.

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
| step_app : forall (t1 t2 t3: n_sexp) (y: atom),
    scx (n_sub (n_app t1 t2) y t3) (n_app (n_sub t1 y t3) (n_sub t2 y t3)).

(**

Similarly to the rule [-->b], the contextual closure of the rules of the inductive definition [scx] modulo $\alpha$-equivalence is written as [-->x], and [-->lx] represents the union of [-->b] and [-->x].
 *)

Notation scx_aeq := (aeq_rule scx).
Notation scx_aeq_step := (aeq_rule_step scx).

(** Since rules are applied modulo $\alpha$-equivalence, there is no need for a rule that renames the bound variable when it occurs free in the substitute: the renaming is an $\alpha$-step at the redex, followed by an $abs2$-step. The usual rule
%\[ \esub{(\lambda_x.t_1)}{y}{t_2} \to \lambda_z.(\esub{\swap{x}{z}{t_1}}{y}{t_2}), \quad \mbox{where } z \mbox{ is fresh}, \]%
is therefore derivable in one step, even without the condition $x \in fv(t_2)$: *)

Lemma scx_abs_rename: forall (t1 t2: n_sexp) (x y z: atom), x <> y -> z <> x -> z <> y ->
    z `notin` fv_nom t1 -> z `notin` fv_nom t2 ->
    scx_aeq (n_sub (n_abs x t1) y t2) (n_abs z (n_sub (swap x z t1) y t2)).
Proof.
  intros t1 t2 x y z Hxy Hzx Hzy Hz1 Hz2.
  apply scx_aeq_step with (n_sub (n_abs z (swap x z t1)) y t2) (n_abs z (n_sub (swap x z t1) y t2)).
  - apply aeq_sub_same.
    + apply aeq_sym. apply aeq_abs_diff; [assumption | assumption | apply aeq_refl].
    + apply aeq_refl.
  - apply step_abs2; assumption.
  - apply aeq_refl.
Qed.

Definition scx_ctx t u := ctx scx_aeq t u. 
Notation "t →x u" := (scx_ctx t u) (at level 60).
Notation "t ↠x u" := (refltrans scx_ctx t u) (at level 60).

(** The $\lambda_x$-calculus is the instance of the framework of [es_nom] with the substitution rules [scx]: *)
Notation lambdax := (es_red scx).
Notation "t →lx u" := (lambdax t u) (at level 60).
Notation "t ↠lx u" := (refltrans lambdax t u) (at level 60).

Lemma lambdax_union: forall t u, t →lx u <-> (t →b u \/ t →x u).
Proof. exact (es_union scx). Qed.
(* end hide *)

(** In our definition, the $\alpha$-equivalence is applied at the redex, inside the contextual closure, and $\tto_{lx}$ is the reflexive-transitive closure of $\to_{lx}$ modulo $\alpha$-equivalence, i.e., a reduction sequence may also contain $\alpha$-steps (%\rocqsrc*{ZtoConfl_nom.refltrans}{\coqdocinductive{refltrans}}%). In the literature, e.g. %\cite{kesnerTheoryCalculiExplicit2007}%, the $\alpha$-equivalence is usually taken out of the contextual closure: $t \to u$ if and only if $t =_\alpha t' \to u' =_\alpha u$, where $t' \to u'$ is the contextual closure of the rules on raw terms. A single step of our relation is more restrictive, since it cannot rename the binders above the redex, but since $=_\alpha$ is a congruence, both definitions generate the same reflexive-transitive closure (%\rocqsrc*{ZtoConfl_nom.same_closure}{\coqdoclemma{same\_closure}}%):
*)

Theorem lx_closure_kesner: forall t u, t ↠lx u <-> refltrans (kstep (betax !_! scx)) t u.
(* begin hide *)
Proof. exact (es_closure_kesner scx). Qed.
(* end hide *)

(** Therefore, confluence of $\to_{lx}$ in our formalization is confluence in the usual sense. Our goal is to prove that $\to_{lx}$ is confluent. To this end, we show that it satisfies the compositional Z property, which is a sufficient condition for confluence.
*)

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
        ** apply step_redex. apply scx_abs_rename.
           *** symmetry; assumption.
           *** apply notin_union_2 in Fr. apply notin_union_1 in Fr. apply notin_singleton_1 in Fr. symmetry; assumption.
           *** apply notin_union_1 in Fr. apply notin_singleton_1 in Fr. symmetry; assumption.
           *** do 2 apply notin_union_2 in Fr. apply notin_union_1 in Fr. assumption.
           *** repeat apply notin_union_2 in Fr. assumption.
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
                                      (fv_nom t2 \u fv_nom (n_abs y t1') \u singleton x)) as [z']. assert (Hnotin' := n0). apply notin_union_2 in n0. apply notin_union_1 in n0. simpl in n0. apply notin_remove_1 in n0. case (y == z'). 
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
       [x := t_2](\lambda_y.t_1') & =_\alpha\longrightarrow_{abs2} &       \lambda_z. [x := t_2](\swap{y}{z}{t_1'}) & \tto_x^{(i.h.)} \\ \lambda_z.\metasub{(\swap{y}{z}{t_1'})}{x}{t_2} & \stackrel{(\star)}{=_\alpha} & \metasub{(\lambda_y.t_1')}{x}{t_2}. & \end{array}$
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
(** %\begin{proofbox}% The proof is by induction on the reduction [(t1 →x t2)]. The $\alpha$-steps at the redex are handled by Lemma [aeq_P], and the contextual cases follow from the definition of [P]. The non-trivial rule is $abs2$, i.e. $\esub{(\lambda_x.t_1')}{y}{t_2'} \to_{abs2} \lambda_x.\esub{t_1'}{y}{t_2'}$ with $x \neq y$ and $x \notin fv(t_2')$. By definition of [P], we need $\metasub{(\lambda_x.P\ t_1')}{y}{P\ t_2'} =_\alpha \lambda_x.\metasub{(P\ t_1')}{y}{P\ t_2'}$, which is Lemma [aeq_m_subst_n_abs_neq_notin], since $x \notin fv(P\ t_2')$ by Lemma [notin_P]. %\hfill% $\Box$ %\end{proofbox}%
 *)

(* begin hide *)
Lemma scx_rule_P: forall t1 t2, scx t1 t2 -> (P t1) =α (P t2).
Proof. intros t1 t2 H. apply scx_P. apply step_redex. apply aeq_rule_intro. assumption. Qed.
(* end hide *)

(** The two conditions of the framework are Lemmas [pure_scx] and [scx_P]. Hence $\to_{lx}$ has the compositional Z property modulo $\alpha$-equivalence: *)
Lemma lambda_x_Z_comp_aeq: Z_comp_aeq lambdax.
Proof. exact (es_Z_comp_aeq scx pure_scx scx_rule_P). Qed.

(** and it is confluent: *)
Theorem lambda_x_is_confluent: Confl lambdax.
(* begin show *)
Proof.
  apply Z_comp_aeq_implies_Confl.
  apply lambda_x_Z_comp_aeq.
Qed.
(* end show *)
