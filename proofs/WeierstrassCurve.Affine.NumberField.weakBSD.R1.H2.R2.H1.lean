import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R2.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R2
-- Credit: @kulltc

/-!
# A finite `2`-primary part has stabilising `2 ^ n`-torsion layers

This step is an implication: finiteness of the `2`-primary part of the Tate-Shafarevich group (for
all elliptic curves over number fields) implies that the layer counts `#Ш(E)[2 ^ n]` are nonzero and
eventually constant. Only the group structure is used, through one lemma on additive monoids: the
layers are finite, their sizes are monotone in `n` and bounded by the size of the `2`-primary
part, so the sizes attain their maximum and stay there. Nothing about elliptic curves is proved
here, and the finiteness of the `2`-primary part itself is the other hypothesis of the reduction.

The file is self-contained: one lemma proved from Mathlib and the final theorem.
-/

/-- **The `2`-power torsion layers of a finite `2`-primary part stabilise.** If the elements of an
additive monoid killed by some power of `2` form a finite set, then the number of elements killed by
`2 ^ n` is never zero and does not change with `n` from some level on. The layer counts are monotone
in `n` and bounded by the size of the `2`-primary part, so they attain their maximum. -/
private lemma two_pow_torsion_card_stabilises {M : Type*} [AddMonoid M]
    (h : Finite {x : M // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}) :
    ∃ N, ∀ n, N ≤ n →
      Nat.card {x : M // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : M // (2 ^ (n + 1) : ℕ) • x = 0} = Nat.card {x : M // (2 ^ n : ℕ) • x = 0} := by
  have hfin : ∀ n : ℕ, Finite {x : M // (2 ^ n : ℕ) • x = 0} := fun n =>
    Finite.of_injective (fun x => (⟨x.1, n, x.2⟩ : {x : M // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}))
      (fun x y hxy => by
        have hval := congrArg Subtype.val hxy
        exact Subtype.ext hval)
  have hbdd : ∀ n : ℕ, Nat.card {x : M // (2 ^ n : ℕ) • x = 0} ≤
      Nat.card {x : M // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} := fun n =>
    Nat.card_le_card_of_injective
      (fun x => (⟨x.1, n, x.2⟩ : {x : M // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}))
      (fun x y hxy => by
        have hval := congrArg Subtype.val hxy
        exact Subtype.ext hval)
  have hstep : ∀ n : ℕ, Nat.card {x : M // (2 ^ n : ℕ) • x = 0} ≤
      Nat.card {x : M // (2 ^ (n + 1) : ℕ) • x = 0} := fun n => by
    have := hfin (n + 1)
    refine Nat.card_le_card_of_injective
      (fun x => (⟨x.1, ?_⟩ : {x : M // (2 ^ (n + 1) : ℕ) • x = 0}))
      (fun x y hxy => by
        have hval := congrArg Subtype.val hxy
        exact Subtype.ext hval)
    rw [pow_succ, mul_nsmul, x.2, nsmul_zero]
  have hmono : Monotone fun n : ℕ => Nat.card {x : M // (2 ^ n : ℕ) • x = 0} :=
    monotone_nat_of_le_succ hstep
  have hpos : ∀ n : ℕ, Nat.card {x : M // (2 ^ n : ℕ) • x = 0} ≠ 0 := fun n =>
    Nat.card_ne_zero.mpr ⟨⟨⟨0, nsmul_zero _⟩⟩, hfin n⟩
  have hbd : BddAbove (Set.range fun n : ℕ => Nat.card {x : M // (2 ^ n : ℕ) • x = 0}) :=
    ⟨_, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty _) hbd
  refine ⟨N, fun n hn => ⟨hpos n, ?_⟩⟩
  have h1 : Nat.card {x : M // (2 ^ (n + 1) : ℕ) • x = 0} ≤
      Nat.card {x : M // (2 ^ N : ℕ) • x = 0} := by
    have := le_csSup hbd (Set.mem_range_self (f := fun n : ℕ =>
      Nat.card {x : M // (2 ^ n : ℕ) • x = 0}) (n + 1))
    rw [← hN] at this
    exact this
  have h3 : Nat.card {x : M // (2 ^ N : ℕ) • x = 0} ≤ Nat.card {x : M // (2 ^ n : ℕ) • x = 0} :=
    hmono hn
  have h4 := hstep n
  omega

/-- **Finiteness of the `2`-primary part gives stabilisation of the torsion layers**: if for every
elliptic curve `E` over a number field the elements of its Tate-Shafarevich group killed by a power
of `2` form a finite set, then for every such `E` the counts `#Ш(E)[2 ^ n]` are nonzero and constant
from some level on: step `H1` of the reduction `WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R2`.
This is an implication between two statements; it does not prove either of them. -/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2.H1 := by
  intro h K _ _ _ E _
  exact two_pow_torsion_card_stabilises (h K E)
