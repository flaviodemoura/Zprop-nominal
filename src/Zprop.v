(** * The Z property modulo an equivalence

This file is the abstract part of the framework: it does not depend on any
syntax. Given a type [A], an equivalence-like relation [eqv] on [A] (only
reflexivity and symmetry are needed) and a reduction relation [R] on [A], we
define the reflexive-transitive closure of [R] modulo [eqv], confluence modulo
[eqv], the Z property and the compositional Z property, and prove that the
compositional Z property implies the Z property, which implies confluence
%\cite{fmm2021,nakazawaCompositionalConfluenceProofs2016,vanoostrom:LIPIcs.FSCD.2021.24}%.

The nominal instance, where [A] is the type of terms and [eqv] is
$\alpha$-equivalence, is in [ZtoConfl_nom]. *)

Definition Rel (A: Type) := A -> A -> Prop.

(* begin hide *)
Inductive union {A} (red1 red2: Rel A) : Rel A :=
| union_left: forall t1 t2, red1 t1 t2 -> union red1 red2 t1 t2
| union_right: forall t1 t2, red2 t1 t2 -> union red1 red2 t1 t2.
Notation "R1 !_! R2" := (union R1 R2) (at level 40).

Lemma union_or {A}: forall (r1 r2: Rel A) (t1 t2: A), (r1 !_! r2) t1 t2 <-> (r1 t1 t2) \/ (r2 t1 t2).
Proof.
  intros r1 r2 t1 t2; split.
  - intro Hunion. inversion Hunion; subst; [left|right]; assumption.
  - intros [H|H]; [apply union_left|apply union_right]; assumption.
Qed.

Lemma union_comm {A}: forall (r1 r2: Rel A) (t1 t2: A), (r1 !_! r2) t1 t2 -> (r2 !_! r1) t1 t2.
Proof.
  intros r1 r2 t1 t2 H. inversion H; subst; [apply union_right|apply union_left]; assumption.
Qed.

Definition comp {A} (f1 f2: A -> A) := fun x:A => f1 (f2 x).
Notation "f1 # f2" := (comp f1 f2) (at level 40).
(* end hide *)

Section ZProperty.

Variable A: Type.
Variable eqv: Rel A.
Hypothesis eqv_refl: forall a, eqv a a.
Hypothesis eqv_sym: forall a b, eqv a b -> eqv b a.

(** The reflexive-transitive closure of [R] modulo [eqv]: a reduction sequence may contain [eqv]-steps. *)

Inductive refltrans (R: Rel A) : Rel A :=
| refl: forall t1 t2, eqv t1 t2 -> refltrans R t1 t2
| rtrans: forall t1 t2 t3, R t1 t2 -> refltrans R t2 t3 -> refltrans R t1 t3
| rtrans_aeq: forall t1 t2 t3, eqv t1 t2 -> refltrans R t2 t3 -> refltrans R t1 t3.

Lemma refltrans_refl {R: Rel A}: forall t, refltrans R t t.
Proof.
  intro t. apply refl. apply eqv_refl.
Qed.

Lemma refltrans_composition {R: Rel A}: forall t1 t2 t3, refltrans R t1 t2 -> refltrans R t2 t3 -> refltrans R t1 t3.
Proof.
  intros t1 t2 t3 H1 H2. generalize dependent t3. induction H1.
  - intros t3 H'. apply rtrans_aeq with t2; assumption.
  - intros t' H'. apply rtrans with t2; auto.
  - intros t' H'. apply rtrans_aeq with t2; auto.
Qed.

Lemma refltrans_mono (R R': Rel A): (forall t u, R t u -> R' t u) -> forall t u, refltrans R t u -> refltrans R' t u.
Proof.
  intros HR t u H. induction H.
  - apply refl. assumption.
  - apply rtrans with t2; auto.
  - apply rtrans_aeq with t2; auto.
Qed.

Lemma refltrans_union: forall (R R': Rel A) (t1 t2: A), refltrans R t1 t2 -> refltrans (R !_! R') t1 t2.
Proof.
  intros R R'. apply refltrans_mono. intros. apply union_left. assumption.
Qed.

Lemma refltrans_union_equiv: forall (R R1 R2: Rel A), (forall (t1 t2: A), (R t1 t2 <-> (R1 !_! R2) t1 t2)) -> forall (t1 t2: A), refltrans (R1 !_! R2) t1 t2 -> refltrans R t1 t2.
Proof.
  intros R R1 R2 H1. apply refltrans_mono. intros. apply H1. assumption.
Qed.

(** Confluence and semi-confluence modulo [eqv]: *)

Definition Confl (R: Rel A) := forall t1 t2 t3, refltrans R t1 t2 -> refltrans R t1 t3 -> (exists t4, refltrans R t2 t4 /\ refltrans R t3 t4).

Definition SemiConfl (R: Rel A) := forall t1 t2 t3, R t1 t2 -> refltrans R t1 t3 -> (exists t4, refltrans R t2 t4 /\ refltrans R t3 t4).

(** A function [f] has the Z property for [R] if [t1 -> t2] implies [t2 ->> f t1 ->> f t2]. A relation has the Z property modulo [eqv] if it has a Z function that is compatible with [eqv]. *)

Definition f_is_Z (R: Rel A) (f: A -> A) := forall t1 t2, R t1 t2 -> (refltrans R t2 (f t1) /\ refltrans R (f t1) (f t2)).

Definition Z_prop (R: Rel A) := exists f, f_is_Z R f /\ (forall t1 t2, eqv t1 t2 -> eqv (f t1) (f t2)).

Theorem Z_prop_implies_SemiConfl: forall R, Z_prop R -> SemiConfl R.
Proof.
  intros R HZ_prop. unfold Z_prop, SemiConfl in *. intros t1 t2 t3 HR Hrefl. destruct HZ_prop as [f [Z_prop Heqv]]. unfold f_is_Z in Z_prop.
  assert (Ht2: refltrans R t2 (f t1)) by (apply Z_prop; assumption).
  assert (Ht1: refltrans R t1 (f t1)) by (apply rtrans with t2; assumption).
  clear HR. revert Ht1. generalize dependent t2.
  induction Hrefl as [t1 t3 Heqv' | t1 t1' t3 HR Hrefl' IH | t1 t1' t3 Heqv' Hrefl' IH].
  - intros t2 Ht2 Ht1. exists (f t1). split.
    + assumption.
    + apply refltrans_composition with t1; [apply refl; apply eqv_sym; assumption | assumption].
  - intros t2 Ht2 Ht1. apply Z_prop in HR. destruct HR as [Ht1' Hf]. apply IH.
    + apply refltrans_composition with (f t1); assumption.
    + apply refltrans_composition with (f t1); assumption.
  - intros t2 Ht2 Ht1. apply IH.
    + apply refltrans_composition with (f t1); [assumption | apply refl; apply Heqv; assumption].
    + apply refltrans_composition with (f t1).
      * apply refltrans_composition with t1; [apply refl; apply eqv_sym; assumption | assumption].
      * apply refl. apply Heqv. assumption.
Qed.

Theorem Z_prop_implies_Confl: forall R, Z_prop R -> Confl R.
Proof.
  intros R HZ_prop. unfold Z_prop, Confl in *. intros t1 t2 t3 Hrefl1 Hrefl2. destruct HZ_prop as [f [Z_prop Heqv]]. unfold f_is_Z in Z_prop. generalize dependent t3. induction Hrefl1 as [t1 t2 Heqv' | t1 t1' t2 HR Hrefl1' | t1 t1' t2 Heqv' Hrefl1'].
  - intros t3 Hrefl2. exists t3. split.
    + apply refltrans_composition with t1; [apply refl; apply eqv_sym; assumption | assumption].
    + apply refltrans_refl.
  - intros t3 Hrefl2. assert (HR' := HR). apply Z_prop in HR.
    assert (Ht1: refltrans R t1 (f t1)) by (apply rtrans with t1'; [assumption | apply HR]).
    destruct HR as [Ht1' HR]. clear HR' HR. generalize dependent t1'.
    induction Hrefl2 as [t1 t3 Heqv' | t1 t1'' t3 HR Hrefl2' | t1 t1'' t3 Heqv' Hrefl2'].
    + intros t1' Ht1' Hrefl1' IHHrefl1'. apply IHHrefl1' in Ht1'. destruct Ht1' as [t4' [IH1 IH1']]. exists t4'. split.
      * assumption.
      * apply refltrans_composition with (f t1); [| assumption].
        apply refltrans_composition with t1; [apply refl; apply eqv_sym; assumption | assumption].
    + intros t1' Ht1' Hrefl1' IHHrefl1'.
      assert (Hft1'': refltrans R t1' (f t1'')).
      { apply Z_prop in HR. apply refltrans_composition with (f t1); [assumption | apply HR]. }
      apply Z_prop in HR. destruct HR as [HR HR'].
      apply IHHrefl2' in Hft1''.
      * assumption.
      * apply refltrans_composition with (f t1); assumption.
      * assumption.
      * apply IHHrefl1'.
    + intros t1' Ht1' Hrefl1' IHHrefl1'.
      assert (Ht1'': refltrans R t1' (f t1'')).
      { apply refltrans_composition with (f t1); [assumption | apply refl; apply Heqv; assumption]. }
      assert (Ht1''': refltrans R t1'' (f t1'')).
      { apply refltrans_composition with (f t1).
        - apply refltrans_composition with t1; [apply refl; apply eqv_sym; assumption | assumption].
        - apply refl. apply Heqv. assumption. }
      apply IHHrefl2' with t1'; [apply Ht1''' | assumption | assumption | apply IHHrefl1'].
  - intros t3 Hrefl2. apply IHHrefl1'.
    apply refltrans_composition with t1; [apply refl; apply eqv_sym; assumption | assumption].
Qed.

(** The compositional Z property modulo [eqv]: [R] is the union of [R1] and [R2], [f1] collapses [R1]-steps up to [eqv] and is reached by [R1]-reductions, [f2] is reached from the image of [f1], and [f2 # f1] has the weak Z property for [R2] with respect to [R]. *)

Definition f_is_weak_Z (R R': Rel A) (f: A -> A) := forall t1 t2, R t1 t2 -> (refltrans R' t2 (f t1) /\ refltrans R' (f t1) (f t2)).

Definition Z_comp (R: Rel A) := exists (R1 R2: Rel A) (f1 f2: A -> A),
    (forall x y, R x y <-> (R1 !_! R2) x y) /\
    (forall t1 t2, R1 t1 t2 -> eqv (f1 t1) (f1 t2) /\ eqv ((f2 # f1) t1) ((f2 # f1) t2)) /\
    (forall t1 t2, eqv t1 t2 -> eqv ((f2 # f1) t1) ((f2 # f1) t2)) /\
    (forall a, refltrans R1 a (f1 a)) /\
    (forall b a, a = f1 b -> refltrans R a (f2 a)) /\
    (f_is_weak_Z R2 R (f2 # f1)).

Theorem Z_comp_implies_Z_prop: forall R, Z_comp R -> Z_prop R.
Proof.
  intros R HZ_comp. unfold Z_comp, Z_prop in *. destruct HZ_comp as [R1 [R2 [f1 [f2 [Hunion [H1 [H2 [H3 [H4 H5]]]]]]]]]. unfold f_is_weak_Z in H5. exists (f2 # f1). unfold comp in *. split.
  - unfold f_is_Z. intros t1 t2 HR. split.
    + apply Hunion in HR. inversion HR; subst.
      * apply refltrans_composition with (f2 (f1 t2)).
        ** apply refltrans_composition with (f1 t2).
           *** apply refltrans_union_equiv with R1 R2; [apply Hunion | apply refltrans_union; apply H3].
           *** apply H4 with t2. reflexivity.
        ** apply refl. apply eqv_sym. apply H1. assumption.
      * apply H5. assumption.
    + apply Hunion in HR. inversion HR; subst.
      * apply refl. apply H1. assumption.
      * apply H5. assumption.
  - intros t1 t2 Heqv. apply H2. assumption.
Qed.

Corollary Z_comp_implies_Confl: forall R, Z_comp R -> Confl R.
Proof.
  intros R H. apply Z_prop_implies_Confl. apply Z_comp_implies_Z_prop. assumption.
Qed.

End ZProperty.

Arguments refltrans {A} eqv R.
Arguments refl {A eqv R}.
Arguments rtrans {A eqv R}.
Arguments rtrans_aeq {A eqv R}.
Arguments Confl {A} eqv R.
Arguments SemiConfl {A} eqv R.
Arguments f_is_Z {A} eqv R f.
Arguments Z_prop {A} eqv R.
Arguments f_is_weak_Z {A} eqv R R' f.
Arguments Z_comp {A} eqv R.
Arguments refltrans_refl {A eqv} eqv_refl {R}.
Arguments refltrans_composition {A eqv R}.
Arguments refltrans_mono {A eqv}.
Arguments refltrans_union {A eqv}.
Arguments refltrans_union_equiv {A eqv}.
Arguments Z_prop_implies_SemiConfl {A eqv}.
Arguments Z_prop_implies_Confl {A eqv}.
Arguments Z_comp_implies_Z_prop {A eqv}.
Arguments Z_comp_implies_Confl {A eqv}.
