import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Choose

namespace PEqualNP.Outside.L_lib_2662

def rel {T E V : Type*} (ι : T → V) (tail head : E → V) : T ⊕ E → T ⊕ E → Prop
  | .inl i, .inr e => tail e = ι i
  | .inr e, .inl i => head e = ι i
  | _, _ => False

theorem permOfEnds {T E V : Type*} (ι : T → V) (tail head : E → V)
    (f g : E ≃ T) (hf : ∀ e, tail e = ι (f e)) (hg : ∀ e, head e = ι (g e)) :
    ∃ τ : Equiv.Perm (T ⊕ E), ∀ u, rel ι tail head u (τ u) := by
  let τ : Equiv.Perm (T ⊕ E) :=
    { toFun := Sum.elim (fun i => Sum.inr (f.symm i)) (fun e => Sum.inl (g e))
      invFun := Sum.elim (fun i => Sum.inr (g.symm i)) (fun e => Sum.inl (f e))
      left_inv := by rintro (i | e) <;> simp
      right_inv := by rintro (i | e) <;> simp }
  refine ⟨τ, ?_⟩
  rintro (i | e)
  · change tail (f.symm i) = ι i
    rw [hf, f.apply_symm_apply]
  · exact hg e

theorem uniqOfEnds {T E V : Type*} (ι : T → V) (hi : Function.Injective ι)
    (tail head : E → V) (f g : E ≃ T) (hf : ∀ e, tail e = ι (f e))
    (hg : ∀ e, head e = ι (g e)) (σ τ : Equiv.Perm (T ⊕ E))
    (hs : ∀ u, rel ι tail head u (σ u)) (ht : ∀ u, rel ι tail head u (τ u)) : σ = τ := by
  apply Equiv.ext
  intro u
  have hσ := hs u
  have hτ := ht u
  generalize σ u = y at hσ ⊢
  generalize τ u = z at hτ ⊢
  clear hs ht
  cases u <;> cases y <;> cases z <;> simp_all [rel, hi.eq_iff]
  exact f.injective (hσ.trans hτ.symm)


theorem endsOfPerm {T E V : Type*} (ι : T → V) (_hι : Function.Injective ι)
    (tail head : E → V) (τ : Equiv.Perm (T ⊕ E))
    (hτ : ∀ u, match u, τ u with
      | .inl i, .inr e => tail e = ι i
      | .inr e, .inl i => head e = ι i
      | _, _ => False) :
    ∃ f g : E ≃ T, (∀ e, tail e = ι (f e)) ∧ (∀ e, head e = ι (g e)) := by
  classical
  have enters (e : E) : ∃ i : T, τ (.inl i) = .inr e ∧ tail e = ι i := by
    obtain ⟨u, hu⟩ := τ.surjective (.inr e)
    cases u with
    | inl i => exact ⟨i, hu, by simpa [hu] using hτ (.inl i)⟩
    | inr a => simpa [hu] using hτ (.inr a)
  have leaves (e : E) : ∃ i : T, τ (.inr e) = .inl i ∧ head e = ι i := by
    cases hu : τ (.inr e) with
    | inl i => exact ⟨i, rfl, by simpa [hu] using hτ (.inr e)⟩
    | inr a => simpa [hu] using hτ (.inr e)
  choose f hfe hft using enters
  choose g hge hgh using leaves
  have hfb : Function.Bijective f := by
    constructor
    · intro a b h
      exact Sum.inr.inj ((hfe a).symm.trans ((congrArg (fun i => τ (.inl i)) h).trans (hfe b)))
    · intro i
      cases hu : τ (.inl i) with
      | inl j => simpa [hu] using hτ (.inl i)
      | inr e => exact ⟨e, Sum.inl.inj (τ.injective ((hfe e).trans hu.symm))⟩
  have hgb : Function.Bijective g := by
    constructor
    · intro a b h
      exact Sum.inr.inj (τ.injective ((hge a).trans ((congrArg Sum.inl h).trans (hge b).symm)))
    · intro i
      obtain ⟨u, hu⟩ := τ.surjective (.inl i)
      cases u with
      | inl j => simpa [hu] using hτ (.inl j)
      | inr e => exact ⟨e, Sum.inl.inj ((hge e).symm.trans hu)⟩
  exact ⟨Equiv.ofBijective f hfb, Equiv.ofBijective g hgb, hft, hgh⟩


theorem detSq {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (R : V → V → Prop) [DecidableRel R] (M : Matrix V V K)
    (hM : ∀ i j, M i j = if R i j then 1 else 0)
    (uniq : ∀ σ τ : Equiv.Perm V, (∀ i, R i (σ i)) → (∀ i, R i (τ i)) → σ = τ) :
    M.det ^ 2 = if ∃ σ : Equiv.Perm V, ∀ i, R i (σ i) then 1 else 0 := by
  classical
  have hz (σ : Equiv.Perm V) (hn : ¬∀ i, R i (σ i)) :
      (∏ i, M i (σ i)) = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hM, hi])
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  by_cases hex : ∃ σ : Equiv.Perm V, ∀ i, R i (σ i)
  · rw [ite_eq_left hex]
    obtain ⟨σ, hσ⟩ := hex
    rw [Finset.sum_eq_single σ]
    · simp only [hM, ite_eq_left (hσ _), Finset.prod_const_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · intro τ _ hne
      rw [hz τ (fun hτ => hne (uniq τ σ hτ hσ)), mul_zero]
    · simp
  · rw [ite_eq_right hex, Finset.sum_eq_zero (fun σ _ => by
        rw [hz σ (fun hσ => hex ⟨σ, hσ⟩), mul_zero])]
    simp


theorem wordIff {n : Nat} (G : Finset (Fin n × Fin n)) (T : Finset (Fin n))
    (H : Finset ↥G) :
    (∃ σ : Equiv.Perm ↥T, ∀ e : Fin n × Fin n,
      (∃ z ∈ H, (z : Fin n × Fin n) = e) ↔
        ∃ u : ↥T, e = (u.val, (σ u).val)) ↔
    (∃ f g : ↥H ≃ ↥T, (∀ e : ↥H, e.val.val.1 = (f e).val) ∧
      (∀ e : ↥H, e.val.val.2 = (g e).val)) := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    have hrow (e : ↥H) : ∃ u : ↥T, e.val.val = (u.val, (σ u).val) :=
      (hσ _).mp ⟨e.val, e.property, rfl⟩
    choose atRow hAtRow using hrow
    have hbij : Function.Bijective atRow := by
      constructor
      · intro e e' he
        apply Subtype.ext
        apply Subtype.ext
        exact (hAtRow e).trans ((he ▸ hAtRow e').symm)
      · intro u
        obtain ⟨z, hz, he⟩ := (hσ (u.val, (σ u).val)).mpr ⟨u, rfl⟩
        refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
        exact congrArg Prod.fst ((hAtRow ⟨z, hz⟩).symm.trans he)
    let f := Equiv.ofBijective atRow hbij
    exact ⟨f, f.trans σ, fun e => congrArg Prod.fst (hAtRow e),
      fun e => congrArg Prod.snd (hAtRow e)⟩
  · rintro ⟨f, g, h₁, h₂⟩
    let σ := f.symm.trans g
    refine ⟨σ, fun xy => ⟨?_, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      let e : ↥H := ⟨z, hz⟩
      refine ⟨f e, Prod.ext (h₁ e) ?_⟩
      simpa [σ] using h₂ e
    · rintro ⟨u, rfl⟩
      let e := f.symm u
      refine ⟨e.val, e.property, Prod.ext ?_ (h₂ e)⟩
      simpa [e] using h₁ e


def sumIndex {α β : Type*} (s : Finset α) (t : Finset β) :
    (↥s ⊕ ↥t) ≃ ↥(s.disjSum t) where
  toFun
    | .inl a => ⟨.inl a.val, Finset.inl_mem_disjSum.mpr a.property⟩
    | .inr b => ⟨.inr b.val, Finset.inr_mem_disjSum.mpr b.property⟩
  invFun
    | ⟨.inl a, h⟩ => .inl ⟨a, Finset.inl_mem_disjSum.mp h⟩
    | ⟨.inr b, h⟩ => .inr ⟨b, Finset.inr_mem_disjSum.mp h⟩
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨(a | b), h⟩ <;> rfl

end PEqualNP.Outside.L_lib_2662

open PEqualNP.Outside

theorem PEqualNP.Outside.L_lib_2662 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] (n : Nat) (G : Finset (Fin n × Fin n)),
  let E := ↥G
  let V := Sum (Fin n) E
  let C : Matrix V V K := Sum.elim
    (fun u => Sum.elim (fun _ => 0) (fun e : E => if u = e.val.1 then 1 else 0))
    (fun e : E => Sum.elim (fun v => if e.val.2 = v then 1 else 0) (fun _ => 0))
  ∀ (T : Finset (Fin n)) (H : Finset E),
    let S : Finset V := T.disjSum H
    (Matrix.det (C.submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)))^2 =
      if ∃ σ : Equiv.Perm ↥T, ∀ e : Fin n × Fin n,
        (∃ z ∈ H, (z : Fin n × Fin n) = e) ↔ ∃ u : ↥T, e = (u.val, (σ u).val)
      then 1 else 0) := by
  intro K _ n G E V C T H S
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  let inc : ↥T → Fin n := Subtype.val
  let src : ↥H → Fin n := fun e => e.val.val.1
  let dst : ↥H → Fin n := fun e => e.val.val.2
  let R := L_lib_2662.rel inc src dst
  let J := L_lib_2662.sumIndex T H
  let A : Matrix ↥(T.disjSum H) ↥(T.disjSum H) K := C.submatrix Subtype.val Subtype.val
  change A.det ^ 2 = _
  rw [← Matrix.det_submatrix_equiv_self J A]
  have entries : ∀ i j, (A.submatrix J J) i j = if R i j then 1 else 0 := by
    rintro (i | e) (j | f) <;>
      simp [A, C, J, L_lib_2662.sumIndex, Matrix.submatrix, R, L_lib_2662.rel, inc, src, dst, eq_comm]
  have back (τ : Equiv.Perm (↥T ⊕ ↥H)) (hτ : ∀ u, R u (τ u)) :=
    L_lib_2662.endsOfPerm inc Subtype.val_injective src dst τ hτ
  rw [L_lib_2662.detSq R (A.submatrix J J) entries (by
    intro σ τ hσ hτ
    obtain ⟨f, g, hf, hg⟩ := back σ hσ
    exact L_lib_2662.uniqOfEnds inc Subtype.val_injective src dst f g hf hg σ τ hσ hτ)]
  have hcond : (∃ τ : Equiv.Perm (↥T ⊕ ↥H), ∀ u, R u (τ u)) ↔
      ∃ σ : Equiv.Perm ↥T, ∀ e : Fin n × Fin n,
        (∃ z ∈ H, (z : Fin n × Fin n) = e) ↔ ∃ u : ↥T, e = (u.val, (σ u).val) := by
    rw [L_lib_2662.wordIff G T H]
    constructor
    · rintro ⟨τ, ht⟩
      exact back τ ht
    · rintro ⟨f, g, hf, hg⟩
      exact L_lib_2662.permOfEnds inc src dst f g hf hg
  simp only [hcond]
