module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group

#click_suggestions

/-
* Hand in the solutions to the exercises below. Deadline: **Wednesday**, 25.11.2025 at 16.00.

* Make sure the file you hand-in compiles without error.
  Use `sorry` if you get stuck on an exercise.
-/



variable {G H K : Type*} [Group G] [Group H] [Group K]
open Subgroup

-- Prove that the trivial subgroup of the integers has index zero.
example : (⊥ : AddSubgroup ℤ).index = 0 := by
  -- sorry
  -- `simp` also works
  have : Nat.card ℤ = 0 := Nat.card_eq_zero_of_infinite
  rw [← this, AddSubgroup.index_bot]
  -- sorry

/- State and prove that the preimage of `U` under the composition of `φ` and `ψ` is a preimage
of a preimage of `U`. This should be an equality of subgroups! -/
-- Note: `(ψ ∘ φ) ⁻¹' U = φ ⁻¹' (ψ ⁻¹' U)` is the **wrong** statement, this is an equality of sets!
example (φ : G →* H) (ψ : H →* K) (U : Subgroup K) : Subgroup.comap φ (Subgroup.comap ψ U) = Subgroup.comap (ψ.comp φ) U /- inline sorry -/ := by
  ext
  rw [mem_comap, mem_comap, mem_comap]
  rfl


/- State and prove that the image of `S` under the composition of `φ` and `ψ`
is a image of an image of `S`. -/
example (φ : G →* H) (ψ : H →* K) (S : Subgroup G) : Subgroup.map ψ (Subgroup.map φ S) = Subgroup.map (ψ.comp φ) S /- inline sorry -/ := by
  ext
  constructor
  . intro hx
    obtain ⟨y, hy₁, hy₂⟩ := hx
    obtain ⟨z, hz₁, hz₂⟩ := hy₁
    use z
    simpa [hy₂, hz₂]
  . intro hx
    obtain ⟨z, hz₁, hz₂⟩ := hx
    use φ z
    constructor
    . use z
    . apply hz₂

#click_suggestions

/- A ring has characteristic `p` if `1 + ⋯ + 1 = 0`, where we add `1` `p` times to itself.
This is written `CharP` in Lean.
In a module over a ring with characteristic 2, for every element `m` we have `m + m = 0`. -/
example {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [CharP R 2] (m : M) :
    m + m = 0 := by
  -- sorry
  have : ((2 : ℕ) : R) • m = (0 : R) • m := by rw [CharP.cast_eq_zero R 2]
  simpa [two_smul] using this
  -- sorry

section Frobenius
variable (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]
/- Let's define the Frobenius morphism `x ↦ x ^ p`.
You can use lemmas from the library.
We state that `p` is prime using `Fact p.Prime`.
This allows type-class inference to see that this is true.
You can access the fact that `p` is prime using `hp.out`. -/

def frobeniusMorphism (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R] [CharP R p] :
    R →+* R :=
  -- sorry
  {
  toFun := fun x ↦ x^p
  map_one' := by simp
  map_mul' x y := mul_pow x y p
  map_zero' := by simp [hp.out.ne_zero]
  map_add' x y := add_pow_char x y p
  }
  -- sorry

@[simp]
lemma frobeniusMorphism_def (x : R) : frobeniusMorphism p R x = x ^ p :=
  -- sorry
  rfl
  -- sorry

/- Prove the following equality for iterating the frobenius morphism. -/
lemma iterate_frobeniusMorphism (n : ℕ) (x : R) : (frobeniusMorphism p R)^[n] x = x ^ p ^ n := by
  -- sorry
  induction n with
  | zero => simp
  | succ n ih =>
    simp [ih, pow_succ, pow_mul]
  -- sorry

/- Show that the Frobenius morphism is injective on a domain. -/
lemma frobeniusMorphism_injective [IsDomain R] :
    Function.Injective (frobeniusMorphism p R) := by
  -- sorry
  have : ∀ x : R, x ^ p = 0 → x = 0 := by exact?
  intro x y h
  rw [← sub_eq_zero, ← (frobeniusMorphism p R).map_sub, frobeniusMorphism_def] at h
  specialize this _ h
  rwa [sub_eq_zero] at this
  -- sorry

/- Show that the Frobenius morphism is bijective on a finite domain. -/
lemma frobeniusMorphism_bijective [IsDomain R] [Finite R] :
    Function.Bijective (frobeniusMorphism p R) := by
  -- sorry
  have := frobeniusMorphism_injective p R
  exact Finite.injective_iff_bijective.mp this
  -- sorry

example [IsDomain R] [Finite R] (k : ℕ) (x : R) : x ^ p ^ k = 1 ↔ x = 1 := by
  -- sorry
  rw [← iterate_frobeniusMorphism]
  convert ((frobeniusMorphism_injective p R).iterate k).eq_iff
  rw [iterate_map_one]
  done
  -- sorry

example {R : Type*} [CommRing R] [IsDomain R] [Finite R] [CharP R 2] (x : R) : IsSquare x := by
  -- sorry
  obtain ⟨y, hy⟩ := (frobeniusMorphism_bijective 2 (R := R)).surjective x
  use y
  simp [← hy]
  ring
  -- sorry

end Frobenius

section Ring
variable {R : Type*} [CommRing R]


/- Let's define ourselves what it means to be a unit in a ring and then
prove that the units of a ring form a group.
Hint: To define the inverse of a unit, you need to use `Exists.choose`. -/

#check Exists.choose
#check Exists.choose_spec
def IsAUnit (x : R) : Prop := ∃ y, y * x = 1

lemma IsAUnit.mul {x y : R} (hx : IsAUnit x) (hy : IsAUnit y) : IsAUnit (x * y) := by
  -- sorry
  obtain ⟨x', hx'⟩ := hx
  obtain ⟨y', hy'⟩ := hy
  use y' * x'
  rw [mul_assoc, ← mul_assoc x', hx', one_mul, hy']
  -- sorry

noncomputable instance groupUnits : Group {x : R // IsAUnit x} :=
  -- sorry
  {
  mul := fun x y ↦ ⟨x.1 * y.1, x.2.mul y.2⟩
  mul_assoc := by intros; ext; apply mul_assoc
  one := ⟨1, ⟨1, one_mul 1⟩⟩
  one_mul := by intros; ext; apply one_mul
  mul_one := by intros; ext; apply mul_one
  inv := fun x ↦ ⟨x.2.choose, ⟨x, by rw [mul_comm]; exact x.2.choose_spec⟩⟩
  inv_mul_cancel := by intro x; ext; exact x.2.choose_spec
  }
  -- sorry

-- you have the correct group structure if this is true by `rfl`
lemma aux (x y : {x : R // IsAUnit x}) : (↑(x * y) : R) = ↑x * ↑y := by rfl

end Ring

-- Here's an example of using `rfl` inside rintro. This will be useful in the exercises below.
example { x y : ℝ} (h : x ≤ y) : ¬y ≤ x → x ≠ y := by
  contrapose!
  rintro ⟨rfl⟩
  assumption



/-! # Exercises to hand in -/

section conjugate

/- Define the conjugate of a subgroup, as the elements of the form `xhx⁻¹` for `h ∈ H`. -/
-- THIS
def conjugate (x : G) (H : Subgroup G) : Subgroup G :=
  {
  carrier := {x * h * x⁻¹ | h ∈ H}
  mul_mem' a b := by
    obtain ⟨a, ha, rfl⟩ := a
    obtain ⟨b, hb, rfl⟩ := b
    simp
    exact mul_mem ha hb
  one_mem' := by simp
  inv_mem' {g} hg := by
    obtain ⟨h, hh, rfl⟩ := hg
    simp
    use h⁻¹
    exact ⟨inv_mem hh, by group⟩
  }

-- Characterise normal subgroups in terms of your definition.
example {H : Subgroup G} : H.Normal ↔ ∀ x, conjugate x H = H := by
  constructor
  · intro hnormal x
    ext h
    constructor
    · rintro ⟨h, hH, rfl⟩
      apply hnormal.conj_mem _ hH
    · intro hconj
      simp [conjugate]
      use x⁻¹ * h * x
      constructor
      · have aux := hnormal.conj_mem h hconj (x⁻¹)
        group at aux ⊢
        exact aux
      group
  · intro H
    exact normal_iff_map_conj_eq.mpr H

/- Prove the following lemmas. In the language of group action (next Tuesday), they prove that
a group acts on its own subgroups by conjugation. -/

-- THIS
lemma conjugate_one (H : Subgroup G) : conjugate 1 H = H := by
  ext
  simp [conjugate]

-- THIS
lemma conjugate_mul (x y : G) (H : Subgroup G) :
    conjugate (x * y) H = conjugate x (conjugate y H) := by
  ext
  simp [conjugate]
  group

end conjugate

section finite

section

variable {G : AddSubgroup ℚ}

-- In this section, you will prove a nice group theory fact: `(ℚ, +)` has no non-trivial subgroup
-- of finite index: any finite index subgroup must be `⊤`. Follow the steps below.

-- In the proof we will consider the following subgroup, consisting of all `n`-fold multiples
-- of rational numbers.
-- THIS
def multiple (n : ℕ) : AddSubgroup ℚ :=
{
  carrier := {n * q | q : ℚ}
  add_mem' x y := by
    obtain ⟨x, hx, rfl⟩ := x
    obtain ⟨y, hy, rfl⟩ := y
    use x + y
    linarith
  zero_mem' := by simp
  neg_mem' x := by
    obtain ⟨x, hx, rfl⟩ := x
    simp
    use -x
    linarith
}

-- If your definition above is correct, this proof is true by rfl.
lemma mem_multiple_iff (n : ℕ) (q : ℚ) : q ∈ multiple n ↔ ∃ r, n * r = q := by rfl

-- The next lemma is a general fact from group theory: use mathlib to find the right lemma.
-- Hint: it's similar to `Subgroup.pow_index_mem`.

-- One approach: do `#check Subgroup.pow_index_mem`, go to definition and find the additive version.
#check AddSubgroup.nsmul_index_mem

lemma step1 {n : ℕ} (hG : G.index = n) (q : ℚ) : n • q ∈ G := by
  rw [← hG]
  exact AddSubgroup.nsmul_index_mem G q

lemma step2 {n : ℕ} (hG : G.index = n) : multiple n ≤ G := by
  intro x ⟨y, hy⟩
  rw [← hy]
  apply step1 hG


lemma step3 {n : ℕ} (hn : n ≠ 0) : multiple n = ⊤ := by
  ext q
  simp [multiple]
  use q / n
  field


-- The goal of this exercise: (ℚ, +) has no non-trivial subgroups of finite index.
-- THIS
example (hG : G.index ≠ 0) : G = ⊤ := by
  apply le_antisymm
  · simp
  · rw [← step3 hG]
    exact step2 rfl

end

section frobenius

/- The Frobenius morphism in a domain of characteristic `p` is the map `x ↦ x ^ p`.
Let's prove that the Frobenius morphism is additive, without using that
fact from the library. A proof sketch is given, and the following results will be useful. -/

#check add_pow
#check CharP.cast_eq_zero_iff

variable (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]
open Nat Finset

-- THIS
lemma add_pow_eq_pow_add_pow (x y : R) : (x + y) ^ p = x ^ p + y ^ p := by
  have hp' : p.Prime := hp.out
  have range_eq_insert_Ioo : range p = insert 0 (Ioo 0 p) := by
    ext a
    cases a with
    | zero => simp [hp'.pos]
    | succ n => simp
  have dvd_choose : ∀ i ∈ Ioo 0 p, p ∣ Nat.choose p i := by
    intro i hi
    simp at hi
    apply hp'.dvd_choose_self hi.1.ne' hi.2
  have : ∑ i ∈ Ioo 0 p, x ^ i * y ^ (p - i) * Nat.choose p i = 0 :=
    calc
     _ =  ∑ i ∈ Ioo 0 p, x ^ i * y ^ (p - i) * 0 := by
       congr! with i hi
       exact (CharP.cast_eq_zero_iff R p (p.choose i)).mpr (dvd_choose i hi)
     _ = 0 := by
       simp
  simp [add_pow, Finset.sum_range_succ, range_eq_insert_Ioo, sum_insert, this, add_comm]

end frobenius
