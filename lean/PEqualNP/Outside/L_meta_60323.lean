import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60323

namespace Probe60323
open Finset

def budget (t : Nat) : Nat :=
  if h : t = 0 then 0 else t + budget (t/2)
termination_by t
decreasing_by omega

private def wt {α C : Type*} (w : C → α → Bool) (s : Finset α) (c : C) : Nat :=
  (s.filter (fun x => w c x = true)).card

private theorem split_card {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Bool) :
    (s.filter (fun x => f x = true)).card + (s.filter (fun x => f x = false)).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    cases h : f a <;> simp [Finset.filter_insert,h,ha,Finset.mem_filter] <;> omega

private theorem weight_identity {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Bool) :
    (s.filter (fun x => g x = true)).card +
    (s.filter (fun x => xor (f x) (g x) = true)).card =
    (s.filter (fun x => f x = true)).card +
    2*((s.filter (fun x => f x = false)).filter (fun x => g x = true)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    cases hf : f a <;> cases hg : g a <;>
      simp [Finset.filter_insert,hf,hg,ha,Finset.mem_filter] at ih ⊢ <;> omega

theorem code_bound {α C : Type*} [DecidableEq α] [Nonempty C] (w : C → α → Bool)
    (add : ∀ a b, ∃ c, ∀ x, w c x = xor (w a x) (w b x)) (t : Nat) (s : Finset α)
    (detect : ∀ x ∈ s, ∃ c, w c x = true) (small : ∀ c, (s.filter (fun x => w c x = true)).card ≤ t) :
    s.card ≤ budget t := by
  classical
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases ht : t=0
    · subst t
      have hs : s = ∅ := by
        by_contra hs
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        obtain ⟨c,hc⟩ := detect x hx
        have nn : (s.filter (fun x => w c x = true)).Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,hc⟩⟩
        have := Finset.card_pos.mpr nn
        have := small c
        omega
      simp [hs]
    · let S := s.powerset.filter fun A => ∃ c, A = s.filter (fun x => w c x = true)
      have hm (c : C) : s.filter (fun x => w c x = true) ∈ S := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), c,rfl⟩
      obtain ⟨A,hA,large⟩ := S.exists_max_image Finset.card ⟨_,hm (Classical.arbitrary C)⟩
      obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hA).2
      subst A
      let rest := s.filter (fun x => w a x = false)
      have resBound (b : C) : (rest.filter (fun x => w b x=true)).card ≤ t/2 := by
        obtain ⟨c,hc⟩ := add a b
        have id := weight_identity s (w a) (w b)
        have cmpb := large _ (hm b)
        have cmpc := large _ (hm c)
        have heq : (fun x => xor (w a x) (w b x)) = w c := funext (fun x => (hc x).symm)
        simp only [← heq] at cmpc
        have cap := small a
        dsimp [rest]
        omega
      have sub := ih (t/2) (by omega) rest (fun x hx => detect x (Finset.mem_filter.mp hx).1) resBound
      have hsum := split_card s (w a)
      have cap := small a
      change (s.filter (fun x => w a x = false)).card ≤ budget (t/2) at sub
      rw [budget]; simp only [ht, ↓reduceDIte, ↓reduceIte]
      omega
theorem score (t : Nat) : budget t + t.bitIndices.length = 2*t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases z : t=0
    · subst t
      simp [budget,Nat.bitIndices_zero]
    · have prev := ih (t/2) (by omega)
      have unfoldBudget : budget t = t+budget (t/2) := by rw [budget]; simp only [z, ↓reduceDIte, ↓reduceIte]
      rw [unfoldBudget]
      by_cases odd : t%2=0
      · have e : 2*(t/2)=t := by omega
        have bits := Nat.bitIndices_two_mul (t/2)
        rw [e] at bits
        rw [bits,List.length_map]
        omega
      · have e : 2*(t/2)+1=t := by omega
        have bits := Nat.bitIndices_two_mul_add_one (t/2)
        rw [e] at bits
        simp only [bits,List.length_cons,List.length_map]
        omega

theorem dims (L : List Nat) :
    (L.map (fun i => i+1)).sum ≤ (L.map (fun i => 2^i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    have hi := Nat.lt_two_pow_self (n:=i)
    omega

theorem blockCard (L : List Nat) : (L.map (fun i => 2^(i+1)-1)).sum + L.length =
    2*(L.map (fun i => 2^i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,pow_succ] at ih ⊢
    have := Nat.two_pow_pos i
    omega

end Probe60323

namespace Probe60323.Blocks
abbrev F := ZMod 2

def Code {A : Type*} [AddCommGroup A] [Module F A] (s : Finset A) (q t : Nat) : Prop :=
  (0:A) ∉ s ∧ s.card = q ∧ ∀ f : A →ₗ[F] F, (s.filter (fun x => f x ≠ 0)).card ≤ t

theorem transfer {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module F A] [Module F B]
    [DecidableEq B] {s : Finset A} {q t} (h : Code s q t) (φ : A →ₗ[F] B) (hi : Function.Injective φ) :
    Code (s.image φ) q t := by
  classical
  refine ⟨?_,(Finset.card_image_of_injective _ hi).trans h.2.1,?_⟩
  · rintro bad
    obtain ⟨x,hx,hz⟩ := Finset.mem_image.mp bad
    exact h.1 ((hi (hz.trans φ.map_zero.symm)) ▸ hx)
  · intro f
    have eq : (s.image φ).filter (fun x => f x ≠ 0) =
        (s.filter (fun x => (f.comp φ) x ≠ 0)).image φ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image,LinearMap.comp_apply]
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,hf⟩
        exact ⟨a,⟨ha,hf⟩,rfl⟩
      · rintro ⟨a,⟨ha,hf⟩,rfl⟩
        exact ⟨⟨a,ha,rfl⟩,hf⟩
    rw [eq,Finset.card_image_of_injective _ hi]
    exact h.2.2 _

theorem merge {A : Type*} [AddCommGroup A] [Module F A] [DecidableEq A] {s t : Finset A}
    {n m a b : Nat} (hs : Code s n a) (ht : Code t m b) (dis : Disjoint s t) :
    Code (s ∪ t) (n+m) (a+b) := by
  refine ⟨by simpa using And.intro hs.1 ht.1,?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,hs.2.1,ht.2.1]
  · intro f
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hs.2.2 f) (ht.2.2 f))

private theorem uniform {E : Type} [AddCommGroup E] [Module F E] [Fintype E]
    (q : E →ₗ[F] F) (hq : Function.Surjective q) (S : Finset F) :
    (Finset.univ.filter (fun x => q x ∈ S)).card * Fintype.card F = Fintype.card E * S.card := by
  classical
  let c := (Finset.univ.filter (fun x => q x = 0)).card
  have he (y : F) : (Finset.univ.filter (fun x => q x = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range q (hq y) (hq 0)
  have hc (T : Finset F) : (Finset.univ.filter (fun x => q x ∈ T)).card = T.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [he]
  have ht := hc Finset.univ
  simp at ht
  rw [hc, ht,show Fintype.card F = 2 by decide]
  ring

abbrev Space (d : Nat) := Fin d → F

theorem simplex (j : Nat) : Code ((Finset.univ : Finset (Space (j+1))).erase 0)
    (2^(j+1)-1) (2^j) := by
  classical
  have dim : Fintype.card (Space (j+1)) = 2^(j+1) := by simp [Space,F,ZMod.card]
  refine ⟨Finset.notMem_erase _ _,?_,?_⟩
  · simp [Finset.card_erase_of_mem,dim]
  · intro f
    by_cases zero : f=0
    · simp [zero]
    · have hx : ∃ x, f x ≠ 0 := by
        by_contra! z
        exact zero (LinearMap.ext z)
      obtain ⟨x,hx⟩ := hx
      have bin : ∀ c : F, c=0 ∨ c=1 := by decide
      have onto : Function.Surjective f := by
        intro c
        rcases bin c with rfl|rfl
        · exact ⟨0,f.map_zero⟩
        · exact ⟨x,(bin (f x)).resolve_left hx⟩
      have eq : ((Finset.univ : Finset (Space (j+1))).erase 0).filter (fun v => f v ≠ 0) =
          Finset.univ.filter (fun v => f v ∈ ({1}:Finset F)) := by
        ext v
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and,Finset.mem_singleton]
        constructor
        · exact fun h => (bin _).resolve_left h.2
        · intro h
          refine ⟨?_,?_⟩
          · rintro rfl
            simpa using h
          · rw [h]; decide
      have z := uniform f onto ({1}:Finset F)
      rw [dim,show Fintype.card F=2 by decide,Finset.card_singleton,mul_one,pow_succ] at z
      rw [eq]
      omega

theorem family (L : List Nat) {A : Type} [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] [DecidableEq A] (room : (L.map (fun j => j+1)).sum ≤ Module.finrank F A) :
    ∃ s : Finset A, Code s (L.map (fun j => 2^(j+1)-1)).sum (L.map (fun j => 2^j)).sum := by
  classical
  induction L generalizing A with
  | nil => exact ⟨∅,by simp [Code]⟩
  | cons j L ih =>
    let d := Module.finrank F A - (j+1)
    have enough : (L.map (fun j => j+1)).sum ≤ d := by
      simp only [List.map_cons,List.sum_cons] at room
      dsimp [d]; omega
    have dj : j+1 ≤ Module.finrank F A := by
      simp only [List.map_cons,List.sum_cons] at room
      omega
    obtain ⟨v,hv⟩ := ih (A:=Space d) (by simpa [Space] using enough)
    let e : (Space (j+1) × Space d) ≃ₗ[F] A := LinearEquiv.ofFinrankEq _ _ (by simp [Space,dj,d])
    let i := LinearMap.inl F (Space (j+1)) (Space d)
    let u := LinearMap.inr F (Space (j+1)) (Space d)
    have ia : Function.Injective i := by intro x y h; exact congrArg Prod.fst h
    have ib : Function.Injective u := by intro x y h; exact congrArg Prod.snd h
    let S := (Finset.univ : Finset (Space (j+1))).erase 0
    have hS := transfer (s:=S) (simplex j) i ia
    have hT := transfer hv u ib
    have apart : Disjoint (S.image i) (v.image u) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,h⟩ := Finset.mem_image.mp hy
      have zz : (0:Space (j+1))=a := congrArg Prod.fst h
      exact (Finset.mem_erase.mp ha).1 zz.symm
    exact ⟨_, transfer (merge hS hT apart) e.toLinearMap e.injective⟩
end Probe60323.Blocks
namespace Probe60323
open Finset

theorem omission_upper {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (s : Finset K) (t : Nat) (noZero : (0:K) ∉ s)
    (h : ∀ f : K →ₗ[ZMod 2] ZMod 2, (s.filter (fun x => f x ≠ 0)).card ≤ t) :
    s.card ≤ 2*t-t.bitIndices.length := by
  classical
  let b := Module.finBasis (ZMod 2) K
  let w := fun (f : K →ₗ[ZMod 2] ZMod 2) (x : K) => decide (f x ≠ 0)
  have add (f g : K →ₗ[ZMod 2] ZMod 2) : ∃ h, ∀ x, w h x = xor (w f x) (w g x) := by
    refine ⟨f+g,fun x => ?_⟩
    exact (by decide : ∀ a d : ZMod 2, decide (a+d ≠ 0) = xor (decide (a ≠ 0)) (decide (d ≠ 0))) _ _
  have detects (x : K) (hx : x ∈ s) : ∃ f, w f x=true := by
    by_contra! hh
    have hz : b.repr x = 0 := by
      ext j
      have eq := hh (b.coord j)
      simpa [w,Module.Basis.coord_apply] using eq
    exact noZero ((b.repr.injective (hz.trans b.repr.map_zero.symm)) ▸ hx)
  have bd := code_bound w add t s detects (fun f => by simpa [w] using h f)
  have sc := score t
  omega

theorem omission_optimal {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    [DecidableEq K] (t : Nat) (room : t ≤ Module.finrank (ZMod 2) K) :
    ∃ s : Finset K, Blocks.Code s (2*t-t.bitIndices.length) t := by
  have sum := Nat.sum_map_two_pow_bitIndices t
  have h := dims t.bitIndices
  rw [sum] at h
  obtain ⟨s,hs⟩ := Blocks.family (A:=K) t.bitIndices (h.trans room)
  have cnt := blockCard t.bitIndices
  rw [sum] at cnt hs
  have id : (t.bitIndices.map (fun j => 2^(j+1)-1)).sum = 2*t-t.bitIndices.length := by omega
  exact ⟨s,id ▸ hs⟩

theorem missing_min {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    [DecidableEq K] (t : Nat) (room : t ≤ Module.finrank (ZMod 2) K) (P : Finset K → Prop)
    (nonzero : ∀ U, P U → (0 : K) ∉ U)
    (criterion : ∀ U : Finset K, (0 : K) ∉ U →
      (P U ↔ ∀ f : K →ₗ[ZMod 2] ZMod 2, Nat.card {x : K // f x=1 ∧ x⁻¹ ∉ U} ≤ t)) :
    IsLeast {m : Nat | ∃ U : Finset K, P U ∧ U.card = m}
      (2^Module.finrank (ZMod 2) K - 1 - (2*t-t.bitIndices.length)) := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  let Ω := (Finset.univ : Finset K).erase 0
  let omitted (U : Finset K) := Ω \ U.image Inv.inv
  have spec (U : Finset K) (x : K) : x ∈ omitted U ↔ x ≠ 0 ∧ x⁻¹ ∉ U := by
    have img : x ∈ U.image Inv.inv ↔ x⁻¹ ∈ U := by
      constructor
      · rintro hx
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        simpa only [inv_inv] using hz
      · exact fun hx => Finset.mem_image.mpr ⟨x⁻¹,hx,inv_inv _⟩
    simp only [omitted,Ω,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,and_true,img]
  have dim : Fintype.card K = 2^Module.finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2), ZMod.card]
  have sz (U : Finset K) (hU : (0:K) ∉ U) : (omitted U).card + U.card = 2^Module.finrank (ZMod 2) K-1 := by
    have sb : U.image Inv.inv ⊆ Ω := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨inv_ne_zero (fun eq => hU (eq ▸ hu)),Finset.mem_univ _⟩
    have card := Finset.card_sdiff_add_card_eq_card sb
    simpa [omitted,Ω,Finset.card_image_of_injective _ inv_injective,dim,Finset.card_erase_of_mem] using card
  have weights (U : Finset K) (f : K →ₗ[ZMod 2] ZMod 2) :
      ((omitted U).filter (fun x => f x≠0)).card = Nat.card {x : K // f x=1 ∧ x⁻¹ ∉ U} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter,spec,Finset.mem_univ,true_and]
    have bin : ∀ a : ZMod 2, a≠0 ↔ a=1 := by decide
    rw [bin]
    constructor
    · rintro ⟨⟨_,h⟩,q⟩; exact ⟨q,h⟩
    · rintro ⟨q,h⟩
      refine ⟨⟨?_,h⟩,q⟩
      rintro rfl
      simpa using q
  constructor
  · obtain ⟨s,h0,hcard,hsmall⟩ := omission_optimal (K:=K) t room
    let U := omitted s
    have hu : (0:K) ∉ U := fun hz => ((spec s 0).mp hz).1 rfl
    have inv : omitted U = s := by
      ext x
      simp only [spec,U,inv_ne_zero,inv_inv,not_and]
      by_cases h : x=0 <;> simp [h,h0]
    refine ⟨U,(criterion U hu).mpr (fun f => ?_),?_⟩
    · rw [←weights,inv]
      exact hsmall f
    · have h := sz U hu
      rw [inv,hcard] at h
      omega
  · intro m hm
    obtain ⟨U,hU,rfl⟩ := hm
    have h0 := nonzero U hU
    have bb := (criterion U h0).mp hU
    have bound := omission_upper (omitted U) t (fun hz => ((spec U 0).mp hz).1 rfl)
      (fun f => (weights U f).trans_le (bb f))
    have card := sz U h0
    omega
end Probe60323

theorem Probe60323.conditional (hyperplanes : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 → ∀ t : ℕ, 2*t+5 ≤ k →
    let delta : ℕ := 2^(k-4)
    let e := delta-1-t
    let robust := fun (U : Finset K) =>
      (0 : K) ∉ U ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ S : Finset K, maximal basis bit S →
          ∀ E : Finset K, E.card ≤ e → ∀ T : Finset K, (0 : K) ∉ T →
            (serves basis bit (((U ∩ S) \ E) ∪ T) ↔ T ⊆ S)
    ∀ U : Finset K, (0 : K) ∉ U →
      (robust U ↔ ∀ f : K →ₗ[F] F,
        Nat.card {w : K // f w = 1 ∧ w⁻¹ ∉ U} ≤ t)
)) : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 → ∀ t : ℕ, 2*t+5 ≤ k →
    let delta : ℕ := 2^(k-4)
    let e := delta-1-t
    let robust := fun (U : Finset K) =>
      (0 : K) ∉ U ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ S : Finset K, maximal basis bit S →
          ∀ E : Finset K, E.card ≤ e → ∀ T : Finset K, (0 : K) ∉ T →
            (serves basis bit (((U ∩ S) \ E) ∪ T) ↔ T ⊆ S)
    IsLeast {m : ℕ | ∃ U : Finset K, robust U ∧ U.card = m}
      (2^k - 1 - (2*t - t.bitIndices.length))
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd t room delta e robust
  exact Probe60323.missing_min t (by change t ≤ k; omega) robust
    (fun U hu => hu.1) (hyperplanes K odd t room)

namespace Probe60323.P
abbrev V := Fin 4 → ZMod 2

def detects (x : V) : Prop :=
  x 0 + x 3 + x 0 * x 3 - x 1 * x 2 ≠ 0

instance (x : V) : Decidable (detects x) := inferInstanceAs (Decidable (_ ≠ _))

abbrev IJ := Fin 1 × Fin 2

def named (v : V) (i j : IJ) : ZMod 2 :=
  ![![v 0, v 1], ![v 2, v 3]] i.2 j.2

noncomputable def oneMinor (v : V) (J : Finset IJ) : ZMod 2 :=
  Matrix.det (Matrix.of (named v) |>.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))

theorem all_minors : ∀ v : V,
    (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter
       (fun J => J.image Prod.fst = Finset.univ)), oneMinor v J) ≠ 0 ↔ detects v := by decide

def pack (H : Matrix IJ IJ (ZMod 2)) : V :=
  ![H (0,0) (0,0), H (0,0) (0,1), H (0,1) (0,0), H (0,1) (0,1)]

theorem named_pack (H : Matrix IJ IJ (ZMod 2)) : Matrix.of (named (pack H)) = H := by
  ext ⟨i,j⟩ ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

theorem minor_iff (H : Matrix IJ IJ (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter (fun J => J.image Prod.fst = U)),
        Matrix.det (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0)
      ↔ detects (pack H) := by
  have h := all_minors (pack H)
  simp only [oneMinor, named_pack] at h
  constructor
  · rintro ⟨U, hU, hsum⟩
    have he : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      apply Finset.eq_univ_of_forall
      intro x
      rwa [Subsingleton.elim x a]
    exact h.mp (he ▸ hsum)
  · intro hp
    exact ⟨Finset.univ, Finset.univ_nonempty, h.mpr hp⟩



noncomputable def detector {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) : K →ₗ[ZMod 2] V :=
  LinearMap.pi ![(f 0).comp (LinearMap.mulRight _ (u 0)),
    (f 0).comp (LinearMap.mulRight _ (u 1)), (f 1).comp (LinearMap.mulRight _ (u 0)),
    (f 1).comp (LinearMap.mulRight _ (u 1))]

theorem detector_apply {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (x : K) :
    detector u f x = ![f 0 (x*u 0), f 0 (x*u 1), f 1 (x*u 0), f 1 (x*u 1)] := by
  ext i
  fin_cases i <;> rfl

def admissible {K : Type} [Field K] [Algebra (ZMod 2) K] (Z : Finset K) : Prop :=
  (0 : K) ∉ Z ∧ ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, detects (detector u f z⁻¹)



variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
noncomputable def score (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2) (x : K) : ZMod 2 :=
  let a := f 0 (x*u 0)
  let b := f 0 (x*u 1)
  let c := f 1 (x*u 0)
  let d := f 1 (x*u 1)
  a+d+a*d+b*c

theorem visible_score (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2) (x : K) :
    detects (detector u f x) ↔ score u f x ≠ 0 := by
  rw [detector_apply]
  change (_+_+_*_ - _*_:ZMod 2) ≠ 0 ↔ _
  simp [score,sub_eq_add_neg,CharTwo.neg_eq]

theorem score_zero (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2) : score u f 0=0 := by
  simp [score]

theorem profile [DecidableEq K] {s : Finset K} (maximal : (0:K) ∉ s ∧ admissible s ∧
      ∀ z, z≠0 → z∉s → ¬admissible (insert z s)) :
    ∃ (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2),
      ∀ z, z ∈ s ↔ score u f z⁻¹ ≠ 0 := by
  obtain ⟨h0,⟨_,u,f,yes⟩,maxi⟩ := maximal
  refine ⟨u,f,fun z => ⟨fun hz => (visible_score _ _ _).mp (yes z hz),?_⟩⟩
  intro seen
  have nz : z ≠ 0 := by
    rintro rfl
    simpa [score_zero] using seen
  by_contra miss
  apply maxi z nz miss
  refine ⟨by simpa [nz.symm] using h0, u,f,?_⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl|h
  · exact (visible_score _ _ _).mpr seen
  · exact yes _ h
end Probe60323.P
theorem Probe60323.profiles :
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 → ∀ basis bit, bit ≠ 0 → ∀ s, maximal basis bit s →
    ∃ (u : Fin 2 → K) (f : Fin 2 → K →ₗ[F] F), ∀ z,
      z ∈ s ↔ Probe60323.P.score u f z⁻¹ ≠ 0
:= by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd basis bit hbit s maximalS
  change (0:K) ∉ s ∧ serves basis bit s ∧ _ at maximalS
  have char (Z : Finset K) (h0 : (0:K) ∉ Z) : serves basis bit Z ↔ Probe60323.P.admissible Z := by
    change _ ↔ (_ ∧ _)
    rw [show serves basis bit Z ↔ _ from PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Z h0]
    constructor
    · rintro ⟨u,f,hh⟩
      refine ⟨h0,(fun j => u (0,j)),(fun i => f (0,i)),?_⟩
      intro z hz
      rw [Probe60323.P.detector_apply]
      exact (Probe60323.P.minor_iff _).mp (hh z hz)
    · rintro ⟨_,u,f,hh⟩
      refine ⟨(fun j => u j.2),(fun i=>f i.2),?_⟩
      intro z hz
      apply (Probe60323.P.minor_iff _).mpr
      simpa only [Probe60323.P.detector_apply, Probe60323.P.pack] using hh z hz
  apply Probe60323.P.profile
  refine ⟨maximalS.1,(char _ maximalS.1).mp maximalS.2.1,?_⟩
  intro z hz miss had
  exact maximalS.2.2 z hz miss ((char _ had.1).mpr had)

namespace Probe60323.Q
variable {A : Type*} [AddCommGroup A]
abbrev F := ZMod 2
def diff (f : A → F) (v x : A) := f (x+v) - f x
def deg : Nat → (A → F) → Prop
  | 0, f => ∀ x y, f x=f y
  | n+1, f => ∀ v, deg n (diff f v)

theorem const (n : Nat) (c : F) : deg n (fun _ : A => c) := by
  induction n generalizing c with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro v
    change deg n (fun _ : A => c-c)
    simpa only [sub_self] using ih 0

theorem shift {f : A → F} (n : Nat) (h : deg n f) (u : A) : deg n (fun x => f (x+u)) := by
  induction n generalizing f with
  | zero => intro x y; exact h _ _
  | succ n ih =>
    intro v
    change deg n (fun x => f (x+v+u)-f (x+u))
    simpa only [diff, add_right_comm _ v u] using ih (f:=diff f v) (h v)

theorem plus {f g : A → F} (n : Nat) (h : deg n f) (j : deg n g) :
    deg n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero => intro x y; exact congrArg₂ (·+·) (h x y) (j x y)
  | succ n ih =>
    intro v
    convert ih (h v) (j v) using 1
    funext x
    dsimp only [diff]
    ring

theorem timesConst {f : A → F} (n : Nat) (c : F) (h : deg n f) : deg n (fun x => c*f x) := by
  induction n generalizing f with
  | zero => intro x y; exact congrArg (c*·) (h x y)
  | succ n ih =>
    intro v
    convert ih (h v) using 1
    funext x
    dsimp only [diff]
    ring

theorem promote {f : A → F} (n : Nat) (h : deg n f) : deg (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro v
    have ee : diff f v = fun _ => 0 := by funext x; simp [diff,h (x+v) x]
    rw [ee]
    exact const 0 0
  | succ n ih => exact fun v => ih (h v)

theorem mul {f g : A → F} (m n : Nat) (h : deg m f) (j : deg n g) :
    deg (m+n) (fun x => f x*g x) := by
  match m, n with
  | 0, n =>
    have hh (x : A) : f x = f 0 := h x 0
    simpa only [Nat.zero_add,hh] using timesConst n (f 0) j
  | m+1, 0 =>
    have jj (x : A) : g x = g 0 := j x 0
    simpa only [Nat.add_zero,jj,mul_comm (g 0)] using timesConst (m+1) (g 0) h
  | m+1, n+1 =>
    intro v
    have h₁ := mul m (n+1) (h v) (shift (n+1) j v)
    have h₂ := mul (m+1) n h (j v)
    have sum := plus (m+1+n) (by simpa only [Nat.add_succ,Nat.succ_add] using h₁) h₂
    convert sum using 1
    funext x
    dsimp only [diff]
    ring
termination_by m+n

theorem linear [Module F A] (l : A →ₗ[F] F) : deg 1 l := by
  intro v x y
  simp [diff,map_add]

theorem detector [Module F A] (a b c d : A →ₗ[F] F) :
    deg 2 (fun x => a x+d x+a x*d x+b x*c x) :=
  plus 2 (plus 2 (promote 1 (plus 1 (linear a) (linear d))) (mul 1 1 (linear a) (linear d)))
    (mul 1 1 (linear b) (linear c))

theorem diff_count [Fintype A] (f : A → F) (v : A) :
    (Finset.univ.filter (fun x => diff f v x ≠ 0)).card ≤ 2*(Finset.univ.filter (fun x => f x ≠ 0)).card := by
  classical
  let S := Finset.univ.filter (fun x => f x ≠ 0)
  have h : Finset.univ.filter (fun x => diff f v x ≠ 0) ⊆ S ∪ S.image (fun y => y-v) := by
    intro x hx
    by_cases hh : f x ≠ 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    · have ff : f (x+v) ≠ 0 := by
        intro hv
        exact (Finset.mem_filter.mp hx).2 (by simp [diff,hv,not_not.mp hh])
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ff⟩, by simp⟩)
  have h₁ := Finset.card_le_card h
  have h₂ := Finset.card_union_le S (S.image (fun y => y-v))
  have h₃ : (S.image (fun y => y-v)).card ≤ S.card := Finset.card_image_le
  change _ ≤ 2*S.card
  omega

theorem distance [Fintype A] {f : A → F} (d : Nat) (h : deg d f) (nz : ∃ x, f x ≠ 0) :
    Fintype.card A ≤ 2^d*(Finset.univ.filter (fun x => f x≠0)).card := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := nz
    have on (y : A) : f y ≠ 0 := by rwa [h y x]
    simp [on]
  | succ d ih =>
    by_cases constant : ∀ x y, f x=f y
    · obtain ⟨x,hx⟩ := nz
      have on (y : A) : f y ≠ 0 := by rwa [constant y x]
      rw [Finset.filter_true_of_mem (fun x _ => on x), Finset.card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · push_neg at constant
      obtain ⟨x,y,hxy⟩ := constant
      have dn : diff f (y-x) x ≠ 0 := by
        simpa [diff,add_sub_cancel_left,sub_ne_zero] using Ne.symm hxy
      have b := ih (h (y-x)) ⟨x,dn⟩
      have c := Nat.mul_le_mul_left (2^d) (diff_count f (y-x))
      rw [pow_succ]
      simpa only [Nat.mul_assoc] using b.trans c

end Probe60323.Q

namespace Probe60323
open Finset
section
variable {α : Type*} [DecidableEq α]
def MaximalIn (Ω : Finset α) (P : Finset α → Prop) (s : Finset α) : Prop :=
  s ⊆ Ω ∧ P s ∧ ∀ x ∈ Ω, x ∉ s → ¬P (insert x s)

theorem extend {Ω : Finset α} {P : Finset α → Prop} (hered : ∀ {a b}, a ⊆ b → P b → P a)
    {s : Finset α} (hs : s ⊆ Ω) (ok : P s) : ∃ y, MaximalIn Ω P y ∧ s ⊆ y := by
  classical
  let A := Ω.powerset.filter fun y => s ⊆ y ∧ P y
  have h : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,Finset.Subset.rfl,ok⟩
  obtain ⟨y,hy,largest⟩ := A.exists_max_image Finset.card ⟨s,h⟩
  obtain ⟨hΩ,sub,Py⟩ := Finset.mem_filter.mp hy
  refine ⟨y,⟨Finset.mem_powerset.mp hΩ,Py,?_⟩,sub⟩
  intro x hx nx good
  have member : insert x y ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx (Finset.mem_powerset.mp hΩ)),
      sub.trans (Finset.subset_insert _ _),good⟩
  have bad := largest _ member
  rw [Finset.card_insert_of_notMem nx] at bad
  omega

theorem erosion {Ω u : Finset α} {e : Nat} {P : Finset α → Prop}
    (hered : ∀ {a b}, a ⊆ b → P b → P a) :
    (∀ s, MaximalIn Ω P s → ∀ E : Finset α, E.card ≤ e → ∀ T ⊆ Ω,
      (P (((u ∩ s) \ E) ∪ T) ↔ T ⊆ s)) ↔
    (∀ s y, MaximalIn Ω P s → MaximalIn Ω P y → y ≠ s →
       e < ((u ∩ s) \ y).card) := by
  classical
  constructor
  · intro robust s y hs hy ne
    by_contra! small
    have kle : (u ∩ s) \ ((u ∩ s) \ y) ⊆ y := by
      intro x hx
      obtain ⟨h,miss⟩ := Finset.mem_sdiff.mp hx
      by_contra ny
      exact miss (Finset.mem_sdiff.mpr ⟨h,ny⟩)
    have united : P (((u ∩ s) \ ((u ∩ s) \ y)) ∪ y) :=
      hered (Finset.union_subset kle Finset.Subset.rfl) hy.2.1
    have ys := (robust s hs _ small y hy.1).mp united
    apply ne
    apply Finset.Subset.antisymm ys
    intro x hx
    by_contra nx
    exact hy.2.2 x (hs.1 hx) nx (hered (Finset.insert_subset hx ys) hs.2.1)
  · intro sep s hs E he T hT
    constructor
    · intro serves
      have coreΩ : (u ∩ s) \ E ⊆ Ω := fun x hx => hs.1 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
      obtain ⟨y,hy,hsub⟩ := extend hered (Finset.union_subset coreΩ hT) serves
      have eq : y = s := by
        by_contra ne
        have contained : (u ∩ s) \ y ⊆ E := by
          intro x hx
          obtain ⟨good,nx⟩ := Finset.mem_sdiff.mp hx
          by_contra miss
          exact nx (hsub (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨good,miss⟩)))
        have big := sep s y hs hy ne
        have sm := Finset.card_le_card contained
        omega
      subst y
      exact fun x hx => hsub (Finset.mem_union_right _ hx)
    · intro sub
      exact hered (Finset.union_subset (fun x hx => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2) sub) hs.2.1
end
end Probe60323

namespace Probe60323
open Finset
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

theorem score_deg (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2) :
    Q.deg 2 (P.score u f) := Q.detector
      ((f 0).comp (LinearMap.mulRight _ (u 0))) ((f 0).comp (LinearMap.mulRight _ (u 1)))
      ((f 1).comp (LinearMap.mulRight _ (u 0))) ((f 1).comp (LinearMap.mulRight _ (u 1)))

theorem directed [Fintype K] [DecidableEq K] (k : Nat) (hk : 4 ≤ k) (hc : Fintype.card K = 2^k)
    (s y : Finset K) (A B : K → ZMod 2) (da : Q.deg 2 A) (db : Q.deg 2 B)
    (aspec : ∀ z, z ∈ s ↔ A z⁻¹ ≠ 0) (bspec : ∀ z, z ∈ y ↔ B z⁻¹ ≠ 0)
    (differs : ¬s ⊆ y) : 2^(k-4) ≤ (s \ y).card := by
  classical
  let D := fun x => A x * (1+B x)
  have dg : Q.deg 4 D := Q.mul 2 2 da (Q.plus 2 (Q.const 2 1) db)
  have char (x : K) : D x ≠ 0 ↔ x⁻¹ ∈ s \ y := by
    rw [Finset.mem_sdiff,aspec,bspec,inv_inv]
    change (_*(_+_) ≠ 0) ↔ _
    exact (by decide : ∀ a b : ZMod 2, a*(1+b) ≠ 0 ↔ a ≠ 0 ∧ ¬b ≠ 0) _ _
  obtain ⟨x,hx,hy⟩ := Finset.not_subset.mp differs
  have nz : ∃ w, D w ≠ 0 := ⟨x⁻¹, (char _).mpr (by simpa using Finset.mem_sdiff.mpr ⟨hx,hy⟩)⟩
  have eq : Finset.univ.filter (fun x => D x ≠ 0) = (s \ y).image Inv.inv := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,char,Finset.mem_image]
    exact ⟨fun h => ⟨z⁻¹,h,inv_inv _⟩,fun ⟨x,h,eq⟩ => by subst z; simpa only [inv_inv] using h⟩
  have bd := Q.distance 4 dg nz
  rw [hc,eq,Finset.card_image_of_injective _ inv_injective,show k = (k-4)+4 by omega,pow_add] at bd
  norm_num at bd
  omega

theorem omitted_bound {α : Type*} [DecidableEq α] {Ω u s y : Finset α} (hs : s ⊆ Ω) :
    (s \ y).card ≤ ((u ∩ s) \ y).card + (Ω \ u).card := by
  classical
  have sub : s \ y ⊆ ((u ∩ s) \ y) ∪ (Ω \ u) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hx
    by_cases c : x ∈ u
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨c,a⟩,b⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs a,c⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
end Probe60323

namespace Probe60323.Fiber
theorem uniform_count {E D : Type} [AddCommGroup E] [AddCommGroup D]
    [Module (ZMod 2) E] [Module (ZMod 2) D] [Fintype E] [Fintype D] [DecidableEq D]
    (q : E →ₗ[ZMod 2] D) (hq : Function.Surjective q) (S : Finset D) :
    (Finset.univ.filter (fun x => q x ∈ S)).card * Fintype.card D = Fintype.card E * S.card := by
  classical
  let c := (Finset.univ.filter (fun x => q x = 0)).card
  have he (y : D) : (Finset.univ.filter (fun x => q x = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range q (hq y) (hq 0)
  have hc (T : Finset D) : (Finset.univ.filter (fun x => q x ∈ T)).card = T.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [he]
  have ht := hc Finset.univ
  simp at ht
  rw [hc, ht]
  ring


abbrev F := ZMod 2
abbrev V (d : Nat) := Fin d → F

theorem multiple {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [Fintype K]
    (k d : Nat) (dim : Module.finrank F K = k) (p : K →ₗ[F] V d)
    (value : V d → Bool) : 2^(k-d) ∣ (Finset.univ.filter (fun x => value (p x) = true)).card := by
  classical
  let W := LinearMap.range p
  letI : Fintype W := Fintype.ofFinite W
  let r := Module.finrank F W
  let T := Finset.univ.filter (fun y : W => value y.val=true)
  have hr : r ≤ d := by simpa [r,W,V] using (LinearMap.range p).finrank_le
  have rk : r ≤ k := by simpa [r,W,dim] using p.finrank_range_le
  have powR : Fintype.card W = 2^r := by rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
  have powK : Fintype.card K = 2^k := by rw [Module.card_eq_pow_finrank (K:=F),ZMod.card,dim]
  let p' : K →ₗ[F] W := p.codRestrict W (fun x => ⟨x,rfl⟩)
  have onto : Function.Surjective p' := by
    rintro ⟨y, x, h⟩
    exact ⟨x,Subtype.ext h⟩
  have q := uniform_count p' onto T
  rw [powR,powK] at q
  simp only [T,Finset.mem_filter,Finset.mem_univ,true_and] at q
  change (Finset.univ.filter (fun x => value (p x)=true)).card * 2^r = 2^k * T.card at q
  have pow : 2^k = 2^(k-r)*2^r := by rw [←pow_add]; congr 1; omega
  rw [pow] at q
  let a := (Finset.univ.filter (fun x => value (p x)=true)).card
  have eq : a = 2^(k-r)*T.card := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos r)
    simpa [a,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using q
  have any : 2^(k-r) ∣ a := ⟨_, eq⟩
  exact (pow_dvd_pow 2 (show k-d ≤ k-r by omega)).trans any

theorem gap (k t w : Nat) (hk : 2*t+5 ≤ k) (bound : 2^(k-4) ≤ w) (mult : 2^(k-8) ∣ w) :
    w = 2^(k-4) ∨ 2^(k-4)+t ≤ w := by
  have step : t ≤ 2^(k-8) := by
    by_cases big : 11 ≤ k
    · have hh := Nat.lt_two_pow_self (n:=k-8)
      omega
    · interval_cases k <;> norm_num at * <;> omega
  have dv : 2^(k-8) ∣ 2^(k-4) := pow_dvd_pow 2 (by omega)
  by_cases eq : w = 2^(k-4)
  · exact Or.inl eq
  · apply Or.inr
    obtain ⟨a,ha⟩ := mult
    obtain ⟨b,hb⟩ := dv
    have pos := Nat.two_pow_pos (k-8)
    have lt : b<a := by
      by_contra! h
      have hh := Nat.mul_le_mul_left (2^(k-8)) h
      omega
    have a1 := Nat.mul_le_mul_left (2^(k-8)) (show b+1 ≤ a by omega)
    rw [Nat.mul_add,Nat.mul_one] at a1
    omega
end Probe60323.Fiber
namespace Probe60323
open Finset

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] [Fintype K]
theorem minimal_hyperplane (f : K → ZMod 2) (deg4 : Q.deg 4 f) (f0 : f 0 = 0)
    (k : Nat) (hk : 4≤k) (dim : Fintype.card K = 2^k)
    (tight : (univ.filter (fun x => f x ≠ 0)).card = 2^(k-4)) :
    ∃ l : K →ₗ[ZMod 2] ZMod 2, ∀ x, f x ≠ 0 → l x = 1 := by
  classical
  let S := univ.filter (fun x => f x ≠ 0)
  have is (x : K) : x ∈ S ↔ f x≠0 := by simp [S]
  have eq : S.card=2^(k-4) := tight
  have stable (v y : K) (hy : y ∈ S) (hvy : y+v ∈ S) : ∀ x, f (x+v)=f x := by
    by_contra! broken
    obtain ⟨x,hx⟩ := broken
    let T := S.image (fun a => a-v)
    have tn : T.card=S.card := Finset.card_image_of_injective _ (fun a b => sub_left_inj.mp)
    have overlap : (S∩T).Nonempty := ⟨y,Finset.mem_inter.mpr ⟨hy,Finset.mem_image.mpr ⟨y+v,hvy,by simp⟩⟩⟩
    have dg3 := Q.distance 3 (deg4 v) ⟨x, (sub_ne_zero.mpr hx : Q.diff f v x ≠ 0)⟩
    have incl : univ.filter (fun x => Q.diff f v x ≠ 0) ⊆ S ∪ T := by
      intro z hz
      by_cases one : f z ≠ 0
      · exact mem_union_left _ ((is _).mpr one)
      · have nz : f (z+v) ≠ 0 := by
          intro hh
          exact (mem_filter.mp hz).2 (by simp [Q.diff,hh,not_not.mp one])
        exact mem_union_right _ (mem_image.mpr ⟨z+v,(is _).mpr nz,by simp⟩)
    have ub := Finset.card_le_card incl
    have un := Finset.card_union_add_card_inter S T
    have non := Finset.card_pos.mpr overlap
    have field : Fintype.card K = 2^(k-4)*16 := by
      rw [dim,show k=k-4+4 by omega,pow_add]
      norm_num
    norm_num only [Nat.reducePow] at dg3
    omega
  let H : Submodule (ZMod 2) K := {
    carrier := {v | ∀ x, f (x+v)=f x}
    zero_mem' := by simp, add_mem' := by intro a b ha hb x; rw [←add_assoc,hb,ha]
    smul_mem' := by
      intro c a ha
      rcases (by decide : ∀ c : ZMod 2, c=0 ∨ c=1) c with rfl | rfl
      · simp
      · simpa using ha }
  have ns : S.Nonempty := Finset.card_pos.mp (eq ▸ Nat.two_pow_pos _)
  obtain ⟨a,ha⟩ := ns
  have na : H.mkQ a ≠ 0 := by
    intro ha0
    have mem : a∈H := (Submodule.Quotient.mk_eq_zero H).mp ha0
    have z := mem (0:K)
    exact (is a).mp ha (by simpa only [zero_add,f0] using z)
  let b := Module.finBasis (ZMod 2) (K ⧸ H)
  obtain ⟨i,hi⟩ : ∃ i, b.coord i (H.mkQ a) ≠ 0 := by
    by_contra! h
    have he : b.repr (H.mkQ a)=0 := by ext i; exact h i
    exact na (b.repr.injective (he.trans b.repr.map_zero.symm))
  refine ⟨(b.coord i).comp H.mkQ,?_⟩
  intro x fx
  have mem : x-a ∈ H := stable (x-a) a ha (by simpa [add_sub_cancel_left] using (is x).mpr fx)
  have z := (Submodule.Quotient.mk_eq_zero H).mpr mem
  change H.mkQ (x-a)=0 at z
  rw [map_sub,sub_eq_zero] at z
  change b.coord i (H.mkQ x)=1
  rw [z]
  exact ((by decide : ∀ c : ZMod 2, c≠0 → c=1) _ hi)
end Probe60323

namespace Probe60323.Geometry

abbrev V := Fin 4 → ZMod 2

def detects (x : V) : Prop :=
  x 0 + x 3 + x 0 * x 3 - x 1 * x 2 ≠ 0

instance (x : V) : Decidable (detects x) := inferInstanceAs (Decidable (_ ≠ _))

def visible : Finset V := Finset.univ.filter detects

theorem ten_visible : visible.card = 10 := by decide

theorem zero_blind : ¬ detects 0 := by decide

theorem sum_of_blind : ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y →
    ¬ detects x → ¬ detects y → detects (x + y) := by decide

theorem split_visible : ∀ z : V, detects z →
    ∃ x y : V, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ¬ detects x ∧ ¬ detects y ∧ x + y = z := by
  have cert : ∀ z : V, detects z →
      ∃ x ∈ (Finset.univ : Finset V), ∃ y ∈ (Finset.univ : Finset V),
        x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ¬ detects x ∧ ¬ detects y ∧ x + y = z := by decide
  intro z hz
  obtain ⟨x, _, y, _, h⟩ := cert z hz
  exact ⟨x, y, h⟩

theorem small_sample (S : Finset V) (hs : S ⊆ visible) (hc : S.card ≤ 9) :
    ∃ x y : V, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x ∉ S ∧ y ∉ S ∧ (x + y) ∉ S := by
  have hproper : ¬ visible ⊆ S := by
    intro h
    have he := Finset.card_le_card h
    rw [ten_visible] at he
    omega
  obtain ⟨z, hz, hzs⟩ := Finset.not_subset.mp hproper
  obtain ⟨x, y, hx, hy, hxy, hbx, hby, hsum⟩ :=
    split_visible z ((Finset.mem_filter.mp hz).2)
  refine ⟨x, y, hx, hy, hxy, ?_, ?_, by rwa [hsum]⟩
  · exact fun h => hbx (Finset.mem_filter.mp (hs h)).2
  · exact fun h => hby (Finset.mem_filter.mp (hs h)).2

def dot4 (a x : V) : ZMod 2 :=
  a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3

theorem blind_in_hyperplane : ∀ a : V, a ≠ 0 →
    ∃ x ∈ (Finset.univ : Finset V), x ≠ 0 ∧ dot4 a x = 0 ∧ ¬ detects x := by decide

theorem plane_hits_visible (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    detects x ∨ detects y ∨ detects (x + y) := by
  by_cases h : detects x
  · exact Or.inl h
  by_cases h' : detects y
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr (sum_of_blind x y hx hy hxy h h'))


def hitsAll (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y → x ∈ S ∨ y ∈ S ∨ x + y ∈ S

theorem least_visible_blocker :
    IsLeast {m : ℕ | ∃ S : Finset V, S ⊆ visible ∧ S.card = m ∧ hitsAll S} 10 := by
  constructor
  · refine ⟨visible, fun _ h => h, ten_visible, ?_⟩
    intro x y hx hy hxy
    simpa [visible] using plane_hits_visible x y hx hy hxy
  · intro m hm
    obtain ⟨S, hs, rfl, hh⟩ := hm
    by_contra! h
    obtain ⟨x, y, hx, hy, hxy, ha, hb, hc⟩ := small_sample S hs (by omega)
    exact (hh x y hx hy hxy).elim ha (fun h' => h'.elim hb hc)


theorem prescribed_kernel : ∀ a b c : ZMod 2,
    detects ![a, b, a+b, b+c] ↔ a ≠ 0 ∨ c ≠ 0 := by decide

theorem field_kernel {K : Type} [Field K] [Algebra (ZMod 2) K]
    (f : K →ₗ[ZMod 2] ZMod 2) (t x : K) :
    detects ![f x, f (t*x), f x + f (t*x), f (t*x) + f (t*(t*x))] ↔
      f x ≠ 0 ∨ f ((t*t)*x) ≠ 0 := by
  rw [mul_assoc t t x]
  exact prescribed_kernel _ _ _

open Module
variable {F K : Type*} [Field F] [Field K] [Algebra F K] {k : ℕ}

private noncomputable def actionCoords (b : Basis (Fin k) F K) (bit : K →ₗ[F] F) :
    K →ₗ[F] (Fin k → F) :=
  LinearMap.pi fun i => bit.comp (LinearMap.mulLeft F (b i))

private theorem actionCoords_apply (b : Basis (Fin k) F K)
    (bit : K →ₗ[F] F) (x : K) (i : Fin k) :
    actionCoords b bit x i = bit (b i * x) := rfl

private noncomputable def actionEquiv (b : Basis (Fin k) F K) (bit : K →ₗ[F] F) (hbit : bit ≠ 0) :
    K ≃ₗ[F] (Fin k → F) := by
  letI : FiniteDimensional F K := b.finiteDimensional_of_finite
  have dim : finrank F K = finrank F (Fin k → F) := by
    simp [Module.finrank_eq_card_basis b]
  have hinj : Function.Injective (actionCoords b bit) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    have hz : bit.comp (LinearMap.mulLeft F x) = 0 := by
      apply b.ext
      intro i
      have hi := congrFun (LinearMap.mem_ker.mp hx) i
      simpa [actionCoords_apply, mul_comm x (b i)] using hi
    apply hbit
    ext y
    have hy := DFunLike.congr_fun hz (x⁻¹ * y)
    simpa [← mul_assoc, mul_inv_cancel₀ hn] using hy
  exact LinearEquiv.ofBijective (actionCoords b bit)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hinj⟩


theorem rotate_dual (b : Basis (Fin k) F K) (f g : K →ₗ[F] F) (hf : f ≠ 0) :
    ∃ s : K, ∀ x : K, f (s*x) = g x := by
  let e := actionEquiv b f hf
  obtain ⟨s, hs⟩ := e.surjective (fun i => g (b i))
  refine ⟨s, ?_⟩
  have h : f.comp (LinearMap.mulLeft F s) = g := by
    apply b.ext
    intro i
    have hi := congrFun hs i
    change f (b i * s) = g (b i) at hi
    simpa [mul_comm] using hi
  exact fun x => DFunLike.congr_fun h x

theorem realize_two_forms {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {k : ℕ} (b : Basis (Fin k) (ZMod 2) K)
    (f g : K →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) :
    ∃ (u : Fin 2 → K) (l : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)), ∀ x : K,
      detects ![l 0 (x*u 0), l 0 (x*u 1), l 1 (x*u 0), l 1 (x*u 1)] ↔
        f x ≠ 0 ∨ g x ≠ 0 := by
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI : CharP K 2 := (Algebra.charP_iff (ZMod 2) K 2).mp inferInstance
  obtain ⟨s, hs⟩ := rotate_dual b f g hf
  obtain ⟨t, ht⟩ := surjective_frobenius K 2 s
  change t^2 = s at ht
  refine ⟨![1,t], ![f, f + f.comp (LinearMap.mulLeft (ZMod 2) t)], ?_⟩
  intro x
  change detects ![f (x*1), f (x*t), f (x*1) + f (t*(x*1)), f (x*t) + f (t*(x*t))] ↔ _
  rw [mul_one, mul_comm x t, ← hs, ← ht, pow_two]
  exact field_kernel f t x


abbrev IJ := Fin 1 × Fin 2

def named (v : V) (i j : IJ) : ZMod 2 :=
  ![![v 0, v 1], ![v 2, v 3]] i.2 j.2

noncomputable def oneMinor (v : V) (J : Finset IJ) : ZMod 2 :=
  Matrix.det (Matrix.of (named v) |>.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))

theorem all_minors : ∀ v : V,
    (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter
       (fun J => J.image Prod.fst = Finset.univ)), oneMinor v J) ≠ 0 ↔ detects v := by decide

def pack (H : Matrix IJ IJ (ZMod 2)) : V :=
  ![H (0,0) (0,0), H (0,0) (0,1), H (0,1) (0,0), H (0,1) (0,1)]

theorem named_pack (H : Matrix IJ IJ (ZMod 2)) : Matrix.of (named (pack H)) = H := by
  ext ⟨i,j⟩ ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

theorem minor_iff (H : Matrix IJ IJ (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter (fun J => J.image Prod.fst = U)),
        Matrix.det (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0)
      ↔ detects (pack H) := by
  have h := all_minors (pack H)
  simp only [oneMinor, named_pack] at h
  constructor
  · rintro ⟨U, hU, hsum⟩
    have he : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      apply Finset.eq_univ_of_forall
      intro x
      rwa [Subsingleton.elim x a]
    exact h.mp (he ▸ hsum)
  · intro hp
    exact ⟨Finset.univ, Finset.univ_nonempty, h.mpr hp⟩



noncomputable def detector {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) : K →ₗ[ZMod 2] V :=
  LinearMap.pi ![(f 0).comp (LinearMap.mulRight _ (u 0)),
    (f 0).comp (LinearMap.mulRight _ (u 1)), (f 1).comp (LinearMap.mulRight _ (u 0)),
    (f 1).comp (LinearMap.mulRight _ (u 1))]

theorem detector_apply {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (x : K) :
    detector u f x = ![f 0 (x*u 0), f 0 (x*u 1), f 1 (x*u 0), f 1 (x*u 1)] := by
  ext i
  fin_cases i <;> rfl

def admissible {K : Type} [Field K] [Algebra (ZMod 2) K] (Z : Finset K) : Prop :=
  (0 : K) ∉ Z ∧ ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, detects (detector u f z⁻¹)



def form4 (a : V) : V →ₗ[ZMod 2] ZMod 2 where
  toFun := dot4 a
  map_add' x y := by simp [dot4, mul_add]; ring
  map_smul' c x := by simp [dot4]; ring

theorem separate_omission : ∀ z : V, detects z →
    ∃ a ∈ (Finset.univ : Finset V), ∃ b ∈ (Finset.univ : Finset V),
      ∀ x : V, detects x → x ≠ z → dot4 a x ≠ 0 ∨ dot4 b x ≠ 0 := by decide

theorem forms_on_sample (S : Finset V) (hs : S ⊆ visible) (hn : ¬ visible ⊆ S) :
    ∃ (a b : V →ₗ[ZMod 2] ZMod 2), ∀ x ∈ S, a x ≠ 0 ∨ b x ≠ 0 := by
  obtain ⟨z, hz, hnz⟩ := Finset.not_subset.mp hn
  obtain ⟨a, _, b, _, hab⟩ := separate_omission z (Finset.mem_filter.mp hz).2
  exact ⟨form4 a, form4 b, fun x hx => hab x (Finset.mem_filter.mp (hs hx)).2
    (fun e => hnz (e ▸ hx))⟩

abbrev Two := Fin 2 → ZMod 2

theorem refine_kernel {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (k : ℕ) (h : Module.finrank (ZMod 2) E = k)
    (hk : 2 ≤ k) (p : E →ₗ[ZMod 2] Two) :
    ∃ q : E →ₗ[ZMod 2] Two, Function.Surjective q ∧ LinearMap.ker q ≤ LinearMap.ker p := by
  classical
  have hd := p.finrank_range_add_finrank_ker
  have htwo : Module.finrank (ZMod 2) Two = 2 := by simp [Two]
  have hr := (LinearMap.range p).finrank_le
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ZMod 2) (M := LinearMap.ker p)
    (n := k-2) (by omega)
  let w : Fin (k-2) → E := fun i => (v i).val
  have hw : LinearIndependent (ZMod 2) w := hv.map' _ (Submodule.ker_subtype _)
  let W := Submodule.span (ZMod 2) (Set.range w)
  have hl : W ≤ LinearMap.ker p := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (v i).property)
  have hdim : Module.finrank (ZMod 2) W = k-2 := by simpa [W] using finrank_span_eq_card hw
  have hdq := W.finrank_quotient_add_finrank
  let e : (E ⧸ W) ≃ₗ[ZMod 2] Two := LinearEquiv.ofFinrankEq _ _ (by omega)
  refine ⟨e.toLinearMap.comp W.mkQ, e.surjective.comp W.mkQ_surjective, ?_⟩
  simpa [LinearMap.ker_comp] using hl



theorem uniform_count {E D : Type} [AddCommGroup E] [AddCommGroup D]
    [Module (ZMod 2) E] [Module (ZMod 2) D] [Fintype E] [Fintype D] [DecidableEq D]
    (q : E →ₗ[ZMod 2] D) (hq : Function.Surjective q) (S : Finset D) :
    (Finset.univ.filter (fun x => q x ∈ S)).card * Fintype.card D = Fintype.card E * S.card := by
  classical
  let c := (Finset.univ.filter (fun x => q x = 0)).card
  have he (y : D) : (Finset.univ.filter (fun x => q x = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range q (hq y) (hq 0)
  have hc (T : Finset D) : (Finset.univ.filter (fun x => q x ∈ T)).card = T.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [he]
  have ht := hc Finset.univ
  simp at ht
  rw [hc, ht]
  ring

theorem full_detector {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (f : K →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) (hk : 4 ≤ Module.finrank (ZMod 2) K) :
    ∃ (u : Fin 2 → K) (l : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      Function.Surjective (detector u l) := by
  classical
  let p := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K
  have hdim : 4 ≤ p.dim := by simpa [Module.finrank_eq_card_basis p.basis] using hk
  let t := p.gen
  let u : Fin 2 → K := ![1,t]
  let l : Fin 2 → (K →ₗ[ZMod 2] ZMod 2) := ![f, f.comp (LinearMap.mulLeft _ (t^2))]
  refine ⟨u, l, ?_⟩
  intro y
  let val : Fin p.dim → ZMod 2 := fun i => if h : i.val < 4 then y ⟨i.val,h⟩ else 0
  obtain ⟨x, hx⟩ := (actionEquiv p.basis f hf).surjective val
  have coord (i : Fin p.dim) : f (t^i.val * x) = val i := by
    have h := congrFun hx i
    change f (p.basis i * x) = val i at h
    rwa [p.basis_eq_pow] at h
  have h0 := coord ⟨0, by omega⟩
  have h1 := coord ⟨1, by omega⟩
  have h2 := coord ⟨2, by omega⟩
  have h3 := coord ⟨3, by omega⟩
  simp [val] at h0 h1 h2 h3
  refine ⟨x, ?_⟩
  rw [detector_apply]
  change ![f (x*1), f (x*t), f (t^2*(x*1)), f (t^2*(x*t))] = y
  rw [mul_one, mul_comm x t, ← mul_assoc, ← pow_succ]
  ext i
  fin_cases i <;> assumption



theorem extension {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (hk : 2 ≤ k)
    (Z : Finset K) (p : K →ₗ[ZMod 2] Two) (hp : ∀ z ∈ Z, p z⁻¹ ≠ 0) :
    ∃ Y : Finset K, admissible Y ∧ Z ⊆ Y ∧ Y.card = 3 * 2^(k-2) := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  have hdim : Module.finrank (ZMod 2) K = k := by simp [Module.finrank_eq_card_basis basis]
  obtain ⟨q, hq, hker⟩ := refine_kernel k hdim hk p
  let f : K →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj 0).comp q
  let g : K →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj 1).comp q
  have hf : f ≠ 0 := by
    obtain ⟨x, hx⟩ := hq ![1,0]
    intro h
    have ht := DFunLike.congr_fun h x
    change q x 0 = 0 at ht
    rw [hx] at ht
    exact one_ne_zero ht
  obtain ⟨u, l, hu⟩ := realize_two_forms basis f g hf
  let T : Finset Two := Finset.univ.erase 0
  let X := Finset.univ.filter (fun x => q x ∈ T)
  let Y := X.image Inv.inv
  have hmem (z : K) : z ∈ Y ↔ q z⁻¹ ≠ 0 := by simp [Y, X, T, Finset.mem_image, inv_eq_iff_eq_inv]
  refine ⟨Y, ⟨?_, u, l, ?_⟩, ?_, ?_⟩
  · simp [hmem]
  · intro z hz
    rw [detector_apply, hu]
    by_contra! hh
    apply (hmem z).mp hz
    ext i
    fin_cases i
    · exact hh.1
    · exact hh.2
  · intro z hz
    apply (hmem z).mpr
    exact fun e => hp z hz (hker (show z⁻¹ ∈ LinearMap.ker q from e))
  · have ht : T.card = 3 := by decide
    have htwo : Fintype.card Two = 4 := by decide
    have hc := uniform_count q hq T
    have hK : Fintype.card K = 2^k := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdim]
    rw [ht, htwo, hK, show k = k-2+2 by omega, pow_add] at hc
    change X.card * 4 = _ at hc
    rw [show Y.card = X.card from Finset.card_image_of_injective _ inv_injective]
    omega

theorem sample_map {K : Type} [Field K] [Algebra (ZMod 2) K] (Z : Finset K)
    (d : K →ₗ[ZMod 2] V) (pos : ∀ z ∈ Z, detects (d z⁻¹))
    (miss : ¬ visible ⊆ Z.image (fun z => d z⁻¹)) :
    ∃ p : K →ₗ[ZMod 2] Two, ∀ z ∈ Z, p z⁻¹ ≠ 0 := by
  classical
  let S := Z.image (fun z => d z⁻¹)
  have hs : S ⊆ visible := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos z hz⟩
  obtain ⟨a,b,hab⟩ := forms_on_sample S hs miss
  let p := (LinearMap.pi ![a,b]).comp d
  refine ⟨p, ?_⟩
  intro z hz he
  rcases hab (d z⁻¹) (Finset.mem_image_of_mem _ hz) with h | h
  · exact h (congrFun he 0)
  · exact h (congrFun he 1)

theorem small_extends {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (hk : 2 ≤ k)
    (Z : Finset K) (hz : admissible Z) (hc : Z.card < 10) :
    ∃ Y : Finset K, admissible Y ∧ Z ⊆ Y ∧ Y.card = 3 * 2^(k-2) := by
  obtain ⟨_, u, f, h⟩ := hz
  have miss : ¬ visible ⊆ Z.image (fun z => detector u f z⁻¹) := by
    intro he
    have ha := Finset.card_le_card he
    rw [ten_visible] at ha
    have hb := Finset.card_image_le (s := Z) (f := fun z => detector u f z⁻¹)
    omega
  obtain ⟨p,hp⟩ := sample_map Z _ h miss
  exact extension basis hk Z p hp



theorem visible_sums : ∀ v : V, ∃ a ∈ visible, ∃ b ∈ visible, a+b=v := by decide

theorem hit_kernel (p : V →ₗ[ZMod 2] Two) : ∃ v ∈ visible, p v = 0 := by
  have hdim := p.finrank_range_add_finrank_ker
  have hr := (LinearMap.range p).finrank_le
  have h4 : Module.finrank (ZMod 2) V = 4 := by simp [V]
  have h2 : Module.finrank (ZMod 2) Two = 2 := by simp [Two]
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R := ZMod 2)
    (M := LinearMap.ker p) (n := 2) (by omega)
  let w : Fin 2 → V := fun i => (v i).val
  have hw : LinearIndependent (ZMod 2) w := hv.map' _ (Submodule.ker_subtype _)
  have hxy : w 0 ≠ w 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (hw.injective e)
  have hmem (i : Fin 2) : p (w i) = 0 := (v i).property
  rcases plane_hits_visible _ _ (hw.ne_zero 0) (hw.ne_zero 1) hxy with h | h | h
  · exact ⟨w 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hmem 0⟩
  · exact ⟨w 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hmem 1⟩
  · exact ⟨w 0+w 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp [hmem]⟩

theorem large_avoids_kernel {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (hk : 4 ≤ k)
    (Y : Finset K) (hy : admissible Y) (hc : Y.card = 3*2^(k-2)) :
    ∃ p : K →ₗ[ZMod 2] Two, ∀ z ∈ Y, p z⁻¹ ≠ 0 := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  obtain ⟨_, u, f, hh⟩ := hy
  let d := detector u f
  apply sample_map Y d hh
  intro hall
  have surj : Function.Surjective d := by
    intro v
    obtain ⟨a,ha,b,hb,rfl⟩ := visible_sums v
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (hall ha)
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp (hall hb)
    exact ⟨_, d.map_add _ _⟩
  have hsub : Y.image Inv.inv ⊆ Finset.univ.filter (fun x => d x ∈ visible) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh z hz⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inv_injective, hc] at hle
  have hcount := uniform_count d surj visible
  have hd : Fintype.card V = 16 := by decide
  have hK : Fintype.card K = 2^k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Module.finrank_eq_card_basis basis, Fintype.card_fin]
  rw [hd, ten_visible, hK, show k = (k-2)+2 by omega, pow_add] at hcount
  have hpos : 0 < 2^(k-2) := Nat.two_pow_pos _
  omega


def e0 : V := ![1,0,0,0]
def e1 : V := ![0,1,0,0]

def L (v : V) : ZMod 2 := v 1+v 2
def R (v : V) : ZMod 2 := v 1+v 3

theorem puncture : ∀ v : V, detects v ∧ L v = 0 ∧ R v = 0 ↔ v=e0 := by decide
theorem outsider : ¬ detects e1 ∧ L e1 ≠ 0 := by decide

theorem maximal_full {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] [Fintype K] {k : Nat}
    (b : Module.Basis (Fin k) (ZMod 2) K) (hk : 4 ≤ k)
    (u : Fin 2 → K) (g : Fin 2 → K →ₗ[ZMod 2] ZMod 2) (surj : Function.Surjective (detector u g)) :
    let S := Finset.univ.filter (fun z => detects (detector u g z⁻¹))
    admissible S ∧ ∀ Y : Finset K, admissible Y → S ⊆ Y → Y=S := by
  classical
  let d := detector u g
  let S := Finset.univ.filter (fun z => detects (d z⁻¹))
  change admissible S ∧ _
  have mem (z:K) : z ∈ S ↔ detects (d z⁻¹) := by simp [S]
  have card_pre (p : K →ₗ[ZMod 2] V) (hp : Function.Surjective p) :
       (Finset.univ.filter (fun x => p x ∈ visible)).card * 16 = Fintype.card K*10 := by
    simpa only [ten_visible,show Fintype.card V = 16 by decide] using uniform_count p hp visible
  have cardS : S.card * 16 = Fintype.card K*10 := by
    have equ : S.image Inv.inv = Finset.univ.filter (fun x => d x ∈ visible) := by
      ext x
      simp [S,visible,Finset.mem_image,inv_eq_iff_eq_inv]
    have c := card_pre d surj
    rw [←equ,Finset.card_image_of_injective _ inv_injective] at c
    exact c
  refine ⟨⟨fun hz => zero_blind (by simpa using (mem 0).mp hz), u,g,fun z hz => (mem z).mp hz⟩,?_⟩
  intro Y hy sub
  change S ⊆ Y at sub
  change Y=S
  obtain ⟨h0,a,f,pos⟩ := hy
  let p := detector a f
  by_cases all : visible ⊆ Y.image (fun z => p z⁻¹)
  · have onto : Function.Surjective p := by
      intro v
      obtain ⟨x,hx,y,hy,rfl⟩ := visible_sums v
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (all hx)
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp (all hy)
      exact ⟨_,p.map_add _ _⟩
    have subp : Y.image Inv.inv ⊆ Finset.univ.filter (fun x => p x ∈ visible) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos _ hz⟩⟩
    have hcard := Finset.card_le_card subp
    rw [Finset.card_image_of_injective _ inv_injective] at hcard
    have count := card_pre p onto
    exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  · obtain ⟨q,hq⟩ := sample_map Y p pos all
    obtain ⟨sectionD,hs⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
    obtain ⟨v,hv,v0⟩ := hit_kernel (q.comp sectionD)
    have found : (sectionD v)⁻¹ ∈ S := (mem _).mpr (by
      rw [inv_inv,show d (sectionD v)=v from DFunLike.congr_fun hs v]
      exact (Finset.mem_filter.mp hv).2)
    exact ((hq _ (sub found)) (by simpa only [inv_inv,LinearMap.comp_apply] using v0)).elim

theorem separating {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] [Fintype K] {k : Nat} (b : Module.Basis (Fin k) (ZMod 2) K)
    (u : Fin 2 → K) (g : Fin 2 → K →ₗ[ZMod 2] ZMod 2) (surj : Function.Surjective (detector u g)) :
    let d := detector u g
    let S := Finset.univ.filter (fun z => detects (d z⁻¹))
    ∃ Y : Finset K, admissible Y ∧ ¬Y⊆S ∧ S \ Y = Finset.univ.filter (fun z => d z⁻¹=e0) := by
  classical
  let d := detector u g
  let S := Finset.univ.filter (fun z => detects (d z⁻¹))
  let Y := Finset.univ.filter (fun z => L (d z⁻¹) ≠ 0 ∨ R (d z⁻¹) ≠ 0)
  let coord (i : Fin 4) : V →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  let a : K →ₗ[ZMod 2] ZMod 2 := (coord 1 + coord 2).comp d
  let c : K →ₗ[ZMod 2] ZMod 2 := (coord 1 + coord 3).comp d
  obtain ⟨v,hv⟩ := surj e1
  change d v = e1 at hv
  have ne : a ≠ 0 := by
    intro h
    have hh : L (d v) = 0 := DFunLike.congr_fun h v
    exact outsider.2 (hv ▸ hh)
  obtain ⟨v₀,f,hf⟩ := realize_two_forms b a c ne
  change ∃ Y : Finset K, admissible Y ∧ ¬Y ⊆ S ∧ _
  refine ⟨Y,⟨?_,v₀,f,?_⟩,?_,?_⟩
  · intro hz
    have no := (Finset.mem_filter.mp hz).2
    simp [L,R] at no
  · intro z hz
    rw [detector_apply,hf]
    exact (Finset.mem_filter.mp hz).2
  · intro sub
    have yy : v⁻¹ ∈ Y := by simp [Y,hv,outsider.2]
    have ss := (Finset.mem_filter.mp (sub yy)).2
    exact outsider.1 (by simpa only [inv_inv,hv] using ss)
  · ext z
    simp only [S,Y,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,not_or,not_not]
    exact puncture _
end Probe60323.Geometry

namespace Probe60323.Inter
open Module
abbrev F := ZMod 2
theorem paired {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {N : Type} [AddCommGroup N] [Module F N] [Module.Finite F N]
    (ι : N →ₗ[F] K) (hι : Function.Injective ι)
    (xne : ∃ x : N, x≠0) (hdim : 2 * finrank F N < finrank F K) :
    ∃ (t : K) (g : K →ₗ[F] N × N), t ≠ 0 ∧ t ≠ 1 ∧
      ∀ x y, g (ι x + ι y*t)=(x,y) := by
  have : Finite K := Module.finite_of_finite F
  have : Finite N := Module.finite_of_finite F
  have hcard : Nat.card (N × N) < Nat.card K := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F) (V := N),
      Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_add, Nat.card_zmod]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t : K, ∀ x y : N, ι x * (ι y)⁻¹ ≠ t := by
    by_contra hcon
    push_neg at hcon
    have hsurj : Function.Surjective (fun p : N × N => ι p.1 * (ι p.2)⁻¹) := fun t => by
      obtain ⟨x, y, h⟩ := hcon t
      exact ⟨(x, y), h⟩
    exact absurd (Nat.card_le_card_of_surjective _ hsurj) (not_le.mpr hcard)
  let T : N × N →ₗ[F] K := ι.coprod ((LinearMap.mulRight F t) ∘ₗ ι)
  have hT : ∀ x y, T (x, y) = ι x + ι y * t := fun x y => by
    simp [T, LinearMap.coprod_apply]
  have hTker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    rw [hT] at h
    by_cases hy : ι y = 0
    · rw [hy, zero_mul, add_zero] at h
      rw [hι (h.trans (map_zero ι).symm), hι (hy.trans (map_zero ι).symm)]
      rfl
    · exfalso
      apply ht (-x) y
      rw [map_neg, eq_comm]
      field_simp
      linear_combination h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hTker
  have hg' : ∀ p, g (T p) = p := fun p => LinearMap.congr_fun hg p

  have tz : t≠0 := by
    intro eq
    exact ht 0 0 (by simp [eq])
  have tone : t≠1 := by
    obtain ⟨x,hx⟩ := xne
    have nz : ι x ≠ 0 := fun h => hx (hι (h.trans ι.map_zero.symm))
    intro eq
    exact ht x x (by simp [eq,nz])
  exact ⟨t,g,tz,tone,fun x y => by rw [←hT]; exact hg' _⟩

def rot {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) (a : K) : K →ₗ[F] F :=
  f.comp (LinearMap.mulRight F a)

theorem radd {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) (a b : K) :
    rot f (a+b) = rot f a + rot f b := by ext x; simp [rot,mul_add]

theorem rmul {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) (a b : K) :
    rot (rot f a) b = rot f (a*b) := by ext x; simp [rot,mul_assoc,mul_comm a b]

theorem rone {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) : rot f 1=f := by ext x; simp [rot]

theorem rot_inj {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) (nf : f≠0) :
    Function.Injective (rot f) := by
  intro a b h
  by_contra ne
  have z : ∀ x : K, f (x*(a-b))=0 := by
    intro x
    simpa [mul_sub,map_sub,sub_eq_zero,rot] using DFunLike.congr_fun h x
  apply nf
  ext y
  simpa [ne,sub_ne_zero.mpr ne] using z (y/(a-b))

theorem pick_forms {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (V : Submodule F K) (φ : V →ₗ[F] F) (w : V) (hw : φ w=1)
    (room : 2*finrank F V+3 ≤ finrank F K) :
    ∃ (a : K) (f g : K →ₗ[F] F), a≠0 ∧ a≠1 ∧
      (∀ x : V, f x=φ x ∧ rot f a x=0 ∧ g x=0 ∧ rot g a x=0) ∧
      g≠0 ∧ rot f a≠g ∧ rot f a≠rot g a ∧ rot f a≠g+rot g a := by
  classical
  haveI : Finite K := Module.finite_of_finite F
  haveI := Fintype.ofFinite K
  have wn : w ≠ 0 := by rintro rfl; simpa using hw
  obtain ⟨a,proj,an,ao,h⟩ := paired V.subtype Subtype.val_injective ⟨w,wn⟩ (by omega)
  let T := V.subtype.coprod ((LinearMap.mulRight F a).comp V.subtype)
  let W := LinearMap.range T
  let f := (φ.comp (LinearMap.fst F V V)).comp proj
  have fst₀ (x : V) : f x = φ x := by
    have eq := h x 0
    simp at eq
    change φ (proj (x:K)).1=φ x
    rw [eq]
  have fst₁ (x : V) : rot f a x=0 := by
    have eq := h 0 x
    simp at eq
    change φ (proj ((x:K)*a)).1=0
    simp [eq]
  have dw := T.finrank_range_le
  change finrank F W ≤ finrank F (V×V) at dw
  rw [Module.finrank_prod] at dw
  have dh := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  let D := W.dualAnnihilator
  have dim : 3 ≤ finrank F D := by dsimp [D]; omega
  letI : Finite D := Module.finite_of_finite F
  letI : Fintype D := Fintype.ofFinite D
  have ct : 8 ≤ Fintype.card D := by
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) dim
  let B : Finset (K →ₗ[F] F) := {0,rot f a,f,rot f (a/(1+a))}
  have cb : B.card ≤ 4 := by
    dsimp [B]
    have h₁ := Finset.card_insert_le (0:K →ₗ[F] F) ({rot f a,f,rot f (a/(1+a))}:Finset _)
    have h₂ := Finset.card_insert_le (rot f a) ({f,rot f (a/(1+a))}:Finset _)
    have h₃ := Finset.card_insert_le f ({rot f (a/(1+a))}:Finset _)
    simp only [Finset.card_singleton] at h₃
    omega
  obtain ⟨g,ng⟩ : ∃ g : D, g.val ∉ B := by
    by_contra! all
    have sub : Finset.univ.image (fun g:D => g.val) ⊆ B := by
      intro x hx
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
      exact all g
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ] at c
    omega
  have van (x y : V) : g.val (T (x,y))=0 := by
    have mem : g.val ∈ W.dualAnnihilator := g.property
    let z : W := ⟨T (x,y),⟨(x,y),rfl⟩⟩
    first
    | exact DFunLike.congr_fun (show g.val.comp W.subtype = 0 from mem) z
    | exact (show ∀ z ∈ W, g.val z = 0 from mem) _ z.property
    | exact (show ∀ z : W, g.val z = 0 from mem) z
  have non : (1+a : K) ≠ 0 := by
    haveI : CharP K 2 := (Algebra.charP_iff F K 2).mp inferInstance
    intro aa
    exact ao (by rw [add_comm] at aa; simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left aa)
  have clean : g.val≠0 ∧ g.val≠rot f a ∧ g.val≠f ∧ g.val≠rot f (a/(1+a)) := by
    simpa [B] using ng
  refine ⟨a,f,g.val,an,ao,fun x => ⟨fst₀ x,fst₁ x,?_,?_⟩,clean.1,Ne.symm clean.2.1,?_,?_⟩
  · simpa [T,LinearMap.coprod_apply] using van x 0
  · simpa [T,rot,LinearMap.coprod_apply] using van 0 x
  · intro hh
    have eq := congrArg (fun l => rot l a⁻¹) hh
    rw [rmul,rmul,mul_inv_cancel₀ an,rone,rone] at eq
    exact clean.2.2.1 eq.symm
  · intro hh
    have rep : g.val+rot g.val a=rot g.val (1+a) := by rw [radd,rone]
    rw [rep] at hh
    have eq := congrArg (fun l => rot l (1+a)⁻¹) hh
    rw [rmul,rmul,mul_inv_cancel₀ non,rone] at eq
    exact clean.2.2.2 (by simpa [div_eq_mul_inv] using eq.symm)
end Probe60323.Inter
namespace Probe60323.Rank
abbrev F := ZMod 2

theorem surjective_of_rows {A : Type} [AddCommGroup A] [Module F A]
    (r : Fin 4 → A →ₗ[F] F) (ind : LinearIndependent F r) :
    Function.Surjective (LinearMap.pi r) := by
  rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
  intro l h
  let c : Fin 4 → F := fun i => l (fun j => if i=j then 1 else 0)
  have relation : ∑ i, c i • r i = 0 := by
    ext x
    have z : l ((LinearMap.pi r) x)=0 := DFunLike.congr_fun h x
    rw [LinearMap.pi_apply_eq_sum_univ l] at z
    simpa [c,LinearMap.pi_apply,Pi.single_apply,smul_eq_mul,mul_comm,eq_comm] using z
  have c0 := Fintype.linearIndependent_iff.mp ind c relation
  refine LinearMap.ext (fun x => ?_)
  rw [LinearMap.pi_apply_eq_sum_univ l]
  have zero (i : Fin 4) : l (fun j => if i=j then 1 else 0)=0 := c0 i
  simp [zero]

theorem four {K : Type} [Field K] [Algebra F K]
    (a : K) (f g : K →ₗ[F] F) (an : a≠0) (ao : a≠1)
    (w : K) (fw : f w=1) (faw : Inter.rot f a w=0) (gw : g w=0) (gaw : Inter.rot g a w=0)
    (gn : g≠0) (h1 : Inter.rot f a ≠ g) (h2 : Inter.rot f a ≠ Inter.rot g a)
    (h3 : Inter.rot f a ≠ g+Inter.rot g a) :
    Function.Surjective (LinearMap.pi ![f, Inter.rot f a,g,Inter.rot g a]) := by
  apply surjective_of_rows
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let fa := Inter.rot f a
  let ga := Inter.rot g a
  have cw := DFunLike.congr_fun hc w
  rw [Fin.sum_univ_four] at hc
  have base : c 0 • f + c 1 • fa + c 2 • g + c 3 • ga = 0 := hc
  have w0 : c 0=0 := by
    have ww := DFunLike.congr_fun base w
    simpa [fa,ga,fw,faw,gw,gaw,smul_eq_mul] using ww
  have rot0 (l : K →ₗ[F] F) : Inter.rot l 0=0 := by ext x; simp [Inter.rot]
  have zero_f : f ≠ 0 := fun eq => (by simpa [eq] using fw : False)
  have fan : fa ≠ 0 := fun e => an (Inter.rot_inj f zero_f (e.trans (rot0 f).symm))
  have gan : ga ≠ 0 := fun e => an (Inter.rot_inj g gn (e.trans (rot0 g).symm))
  have neq : ga ≠ g := fun e => ao (Inter.rot_inj g gn (e.trans (Inter.rone g).symm))
  have neg (l : K →ₗ[F] F) : -l = l := by ext x; simp [CharTwo.neg_eq]
  have two (l m : K →ₗ[F] F) (z : l+m=0) : l=m := by simpa only [neg] using eq_neg_of_add_eq_zero_left z
  have binary : ∀ c : F, c=0 ∨ c=1 := by decide
  rcases binary (c 1) with c1|c1 <;> rcases binary (c 2) with c2|c2 <;> rcases binary (c 3) with c3|c3
  all_goals simp only [w0,c1,c2,c3,zero_smul,one_smul,zero_add,add_zero] at base
  · intro i; fin_cases i <;> assumption
  · exact (gan base).elim
  · exact (gn base).elim
  · exact (neq (two _ _ base).symm).elim
  · exact (fan base).elim
  · exact (h2 (two _ _ base)).elim
  · exact (h1 (two _ _ base)).elim
  · exact (h3 (two _ _ (by simpa only [add_assoc] using base))).elim
end Probe60323.Rank
namespace Probe60323.Nec
open Finset Module Geometry
abbrev F := ZMod 2
variable {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K] [Fintype K]

theorem fit_fiber (X : Finset K) (f : K →ₗ[F] F) (h : ∀ x∈X, f x=1) (nonempty : X.Nonempty)
    (budget : 2*X.card+3 ≤ finrank F K) :
    ∃ (u : Fin 2 → K) (g : Fin 2 → K →ₗ[F] F), Function.Surjective (detector u g) ∧
      ∀ x∈X, detector u g x=e0 := by
  classical
  let H := Submodule.span F (X : Set K)
  have inside {x : K} (hx : x∈X) : x∈H := Submodule.subset_span hx
  have dim : finrank F H ≤ X.card := finrank_span_finset_le_card X
  obtain ⟨x,hx⟩ := nonempty
  let wx : H := ⟨x,inside hx⟩
  obtain ⟨a,f₀,f₁,an,ao,pts,g1,g2,g3,g4⟩ :=
    Inter.pick_forms H (f.comp H.subtype) wx (h _ hx) (show 2 * finrank F H + 3 ≤ finrank F K by omega)
  have p := pts wx
  have onto := Rank.four a f₀ f₁ an ao x (p.1.trans (h _ hx)) p.2.1 p.2.2.1 p.2.2.2 g1 g2 g3 g4
  let u : Fin 2 → K := ![1,a]
  let g : Fin 2 → K →ₗ[F] F := ![f₀,f₁]
  have vec (z:K) : detector u g z = ![f₀ z,Inter.rot f₀ a z,f₁ z,Inter.rot f₁ a z] := by
    rw [detector_apply]
    simp [u,g,Inter.rot]
  refine ⟨u,g,?_,?_⟩
  · intro v
    obtain ⟨z,hz⟩ := onto v
    refine ⟨z,(vec z).trans ?_⟩
    convert hz using 1
    funext i; fin_cases i <;> rfl
  · intro z hz
    obtain ⟨q₀,q₁,q₂,q₃⟩ := pts ⟨z,inside hz⟩
    rw [vec]
    change f₀ z = f z at q₀
    change Inter.rot f₀ a z = 0 at q₁
    change f₁ z=0 at q₂
    change Inter.rot f₁ a z=0 at q₃
    rw [q₀,h z hz,q₁,q₂,q₃]
    rfl

theorem sharp_failure (U : Finset K) (t k : Nat) (room : 2*t+5 ≤ k) (b : Basis (Fin k) F K)
    (f : K →ₗ[F] F) (fail : t < (univ.filter (fun x : K => f x=1 ∧ x⁻¹∉U)).card) :
    ∃ S : Finset K, admissible S ∧ (∀ z, z≠0 → z∉S → ¬admissible (insert z S)) ∧
      ∃ E : Finset K, E.card ≤ 2^(k-4)-1-t ∧ ∃ Y : Finset K, (0:K) ∉ Y ∧
      admissible (((U ∩ S) \ E) ∪ Y) ∧ ¬Y⊆S := by
  classical
  obtain ⟨X,hX,card⟩ := Finset.exists_subset_card_eq (show t+1 ≤ _ from fail)
  have hdim : finrank F K=k := by simp [finrank_eq_card_basis b]
  obtain ⟨u,g,onto,selected⟩ := fit_fiber X f (fun x hx => (mem_filter.mp (hX hx)).2.1)
    (Finset.card_pos.mp (by omega)) (by omega)
  let d := detector u g
  let S := univ.filter (fun z => detects (d z⁻¹))
  obtain ⟨hs,hsmax⟩ := maximal_full b (by omega) u g onto
  obtain ⟨Y,hy,outs,eq⟩ := separating b u g onto
  change ¬Y⊆S at outs
  change S \ Y = univ.filter (fun z => d z⁻¹=e0) at eq
  let E := (U ∩ S) \ Y
  have fib := uniform_count d onto ({e0}:Finset V)
  have sizeK : Fintype.card K=2^k := by rw [Module.card_fintype b,ZMod.card,Fintype.card_fin]
  have Vsize : Fintype.card V=16 := by decide
  simp only [Vsize,sizeK,mem_singleton,card_singleton,mul_one] at fib
  have pows : 2^k=2^(k-4)*16 := by rw [show k=k-4+4 by omega,pow_add]; norm_num
  have q : (univ.filter (fun x => d x=e0)).card=2^(k-4) := by omega
  have invset : (S \ Y).image Inv.inv = univ.filter (fun z=>d z=e0) := by
    rw [eq]
    ext z
    simp [Finset.mem_image,inv_eq_iff_eq_inv]
  have cardD : (S \ Y).card=2^(k-4) := by
    rw [←q,←invset,Finset.card_image_of_injective _ inv_injective]
  have Esub : E ⊆ S \ Y := by
    intro z hz
    obtain ⟨H,n⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp H).2,n⟩
  have Om : X.image Inv.inv ⊆ (S \ Y) \ E := by
    intro z hz
    obtain ⟨x,xx,rfl⟩ := mem_image.mp hz
    apply mem_sdiff.mpr
    constructor
    · rw [eq]
      simpa only [mem_filter,mem_univ,true_and,inv_inv] using selected x xx
    · exact fun hE => (mem_filter.mp (hX xx)).2.2 (mem_inter.mp (mem_sdiff.mp hE).1).1
  have m := card_le_card Om
  rw [card_image_of_injective _ inv_injective,card] at m
  have count := Finset.card_sdiff_add_card_eq_card Esub
  have Eprice : E.card ≤ 2^(k-4)-1-t := by omega
  refine ⟨S,hs,?_,E,Eprice,Y,hy.1,?_,outs⟩
  · intro z nz miss hyp
    have equal := hsmax (insert z S) hyp (subset_insert _ _)
    change insert z S = S at equal
    exact miss (equal ▸ mem_insert_self z S)
  · have small : (U∩S) \ E ⊆ Y := by
      intro z hz
      by_contra n
      obtain ⟨hh,hE⟩ := mem_sdiff.mp hz
      exact hE (mem_sdiff.mpr ⟨hh,n⟩)
    rwa [Finset.union_eq_right.mpr small]
end Probe60323.Nec
namespace Probe60323
open Finset
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    [DecidableEq K] [Fintype K]
theorem exact_sep (k t : Nat) (room : 2*t+5 ≤ k) (dim : Module.finrank (ZMod 2) K=k)
    (U S Y : Finset K) (h0 : (0:K)∉S) (notSub : ¬S⊆Y)
    (u v : Fin 2 → K) (f g : Fin 2 → K →ₗ[ZMod 2] ZMod 2)
    (hs : ∀ z, z∈S ↔ P.score u f z⁻¹≠0) (hy : ∀ z, z∈Y ↔ P.score v g z⁻¹≠0)
    (hyp : ∀ l : K →ₗ[ZMod 2] ZMod 2, Nat.card {x : K // l x=1 ∧ x⁻¹∉U} ≤ t) :
    2^(k-4)-1-t < ((U∩S) \ Y).card := by
  classical
  let A := P.score u f; let B := P.score v g
  let D := fun x => A x * (1+B x)
  have deg4 : Q.deg 4 D := Q.mul 2 2 (score_deg u f) (Q.plus 2 (Q.const 2 1) (score_deg v g))
  have chart (x : K) : D x ≠ 0 ↔ x⁻¹∈S \ Y := by
    rw [mem_sdiff,hs,hy,inv_inv]
    exact (by decide : ∀ a b : ZMod 2, a*(1+b)≠0 ↔ a≠0 ∧ ¬b≠0) _ _
  let X := S \ Y
  have support : univ.filter (fun x => D x≠0) = X.image Inv.inv := by
    ext z
    simp only [mem_filter,mem_univ,true_and,chart,mem_image]
    exact ⟨fun h => ⟨z⁻¹,h,inv_inv _⟩,fun ⟨x,h,eq⟩ => by subst z; simpa only [inv_inv] using h⟩
  have sz : Fintype.card K = 2^k := by rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,dim]
  have bd := directed k (by omega) sz S Y A B (score_deg u f) (score_deg v g) hs hy notSub
  let p : K →ₗ[ZMod 2] (Fin 8 → ZMod 2) := LinearMap.pi ![
    (f 0).comp (LinearMap.mulRight _ (u 0)),(f 0).comp (LinearMap.mulRight _ (u 1)),
    (f 1).comp (LinearMap.mulRight _ (u 0)),(f 1).comp (LinearMap.mulRight _ (u 1)),
    (g 0).comp (LinearMap.mulRight _ (v 0)),(g 0).comp (LinearMap.mulRight _ (v 1)),
    (g 1).comp (LinearMap.mulRight _ (v 0)),(g 1).comp (LinearMap.mulRight _ (v 1))]
  let value := fun x : Fin 8 → ZMod 2 => decide ((x 0+x 3+x 0*x 3+x 1*x 2) *
    (1+(x 4+x 7+x 4*x 7+x 5*x 6))≠0)
  have dv := Fiber.multiple k 8 dim p value
  change 2^(k-8) ∣ (univ.filter (fun x => decide (D x≠0)=true)).card at dv
  simp only [decide_eq_true_eq,support,card_image_of_injective _ inv_injective] at dv
  have classification := Fiber.gap k t X.card room bd dv
  let R := X \ U
  have remain : X \ R = (U∩S) \ Y := by ext z; simp [X,R,Finset.mem_sdiff]; tauto
  have count := card_sdiff_add_card_eq_card (Finset.sdiff_subset : R ⊆ X)
  rw [remain] at count
  let O := R.image Inv.inv
  have inject : O.card=R.card := Finset.card_image_of_injective _ inv_injective
  have probe (l : K →ₗ[ZMod 2] ZMod 2) : (O.filter (fun x => l x ≠ 0)).card ≤ t := by
    have sub : O.filter (fun x => l x≠0) ⊆ univ.filter (fun x => l x=1 ∧ x⁻¹ ∉ U) := by
      intro z hz
      obtain ⟨inO,nz⟩ := mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp inO
      exact mem_filter.mpr ⟨mem_univ _,(by decide : ∀ a : ZMod 2, a≠0 → a=1) _ nz,by simpa using (mem_sdiff.mp hx).2⟩
    apply (card_le_card sub).trans
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hyp l
  have sizeO : R.card ≤ 2*t := by
    have zz : (0:K)∉O := by
      intro hz
      obtain ⟨x,hx,h⟩ := mem_image.mp hz
      exact h0 (inv_eq_zero.mp h ▸ (mem_sdiff.mp (mem_sdiff.mp hx).1).1)
    have big := omission_upper O t zz probe
    omega
  have tt : t < 2^(k-4) := by have := Nat.lt_two_pow_self (n:=k-4); omega
  rcases classification with eq|greater
  · have tight : (univ.filter (fun x => D x≠0)).card = 2^(k-4) := by
      rw [support,card_image_of_injective _ inv_injective,eq]
    obtain ⟨l,h⟩ := minimal_hyperplane D deg4 (by simp [D,A,B,P.score_zero]) k (by omega) sz tight
    have all : O.filter (fun x => l x≠0) = O := by
      apply filter_true_of_mem
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have nx := h x⁻¹ ((chart _).mpr (by simpa only [inv_inv] using (mem_sdiff.mp hx).1))
      rw [nx]; decide
    have pc := probe l
    rw [all,inject] at pc
    exact (show ∀ (δ m r s j : Nat), j<δ → m=δ → r+s=m → s≤j → δ-1-j<r by
      intro δ m r s j hδ hm hc hs; omega) _ _ _ _ _ tt eq count pc
  · have enough (d m r s j : Nat) (positive : j < d) (large : d + j ≤ m)
        (partition : r + s = m) (loss : s ≤ 2 * j) : d - 1 - j < r := by omega
    exact enough _ _ _ _ _ tt greater count sizeO
end Probe60323

end PEqualNP.Outside.L_meta_60323

theorem PEqualNP.Outside.L_meta_60323 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 → ∀ t : ℕ, 2*t+5 ≤ k →
    let delta : ℕ := 2^(k-4)
    let e := delta-1-t
    let robust := fun (U : Finset K) =>
      (0 : K) ∉ U ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ S : Finset K, maximal basis bit S →
          ∀ E : Finset K, E.card ≤ e → ∀ T : Finset K, (0 : K) ∉ T →
            (serves basis bit (((U ∩ S) \ E) ∪ T) ↔ T ⊆ S)
    IsLeast {m : ℕ | ∃ U : Finset K, robust U ∧ U.card = m}
      (2^k - 1 - (2*t - t.bitIndices.length))
) 
:= by
  apply PEqualNP.Outside.L_meta_60323.Probe60323.conditional
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd t room delta e robust U hU
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  let Ω := (Finset.univ : Finset K).erase 0
  have Ωiff (Z : Finset K) : Z ⊆ Ω ↔ (0:K) ∉ Z := by
    constructor
    · intro h hz
      exact (Finset.mem_erase.mp (h hz)).1 rfl
    · intro h z hz
      exact Finset.mem_erase.mpr ⟨fun eq => h (eq ▸ hz),Finset.mem_univ _⟩
  constructor
  · intro ok f
    by_contra! failure
    have ht : t < (Finset.univ.filter (fun w : K => f w = 1 ∧ w⁻¹ ∉ U)).card := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using failure
    let b := Module.finBasis F K
    let i : Fin k := ⟨0,by omega⟩
    let bit := b.coord i
    have nbit : bit ≠ 0 := by
      intro h
      have bad := DFunLike.congr_fun h (b i)
      simpa [bit,Module.Basis.coord_apply] using bad
    have char (Z : Finset K) (nz : (0:K)∉Z) : serves b bit Z ↔ PEqualNP.Outside.L_meta_60323.Probe60323.Geometry.admissible Z := by
      change _ ↔ (_ ∧ _)
      rw [show serves b bit Z ↔ _ from PEqualNP.Outside.L_meta_29768 K k b bit nbit odd 1 Z nz]
      constructor
      · rintro ⟨u,g,hh⟩
        refine ⟨nz,(fun j => u (0,j)),(fun i => g (0,i)),?_⟩
        intro z hz
        rw [PEqualNP.Outside.L_meta_60323.Probe60323.Geometry.detector_apply]
        exact (PEqualNP.Outside.L_meta_60323.Probe60323.Geometry.minor_iff _).mp (hh z hz)
      · rintro ⟨_,u,g,hh⟩
        refine ⟨(fun j => u j.2),(fun i=>g i.2),?_⟩
        intro z hz
        apply (PEqualNP.Outside.L_meta_60323.Probe60323.Geometry.minor_iff _).mpr
        simpa only [PEqualNP.Outside.L_meta_60323.Probe60323.Geometry.detector_apply, PEqualNP.Outside.L_meta_60323.Probe60323.Geometry.pack] using hh z hz
    obtain ⟨S,hS,maxS,E,hE,Y,hY,yes,no⟩ := PEqualNP.Outside.L_meta_60323.Probe60323.Nec.sharp_failure U t k room b f ht
    have M : maximal b bit S := by
      refine ⟨hS.1,(char S hS.1).mpr hS,?_⟩
      intro z nz nmem ser
      exact maxS z nz nmem ((char _ (by simp [Ne.symm nz,hS.1])).mp ser)
    exact no ((ok.2 b bit nbit S M E hE Y hY).mp ((char _ yes.1).mpr yes))
  · intro hyp
    refine ⟨hU,?_⟩
    intro basis bit hbit
    let P := serves basis bit
    have down {a b : Finset K} (h : a ⊆ b) (good : P b) : P a := by
      obtain ⟨p,T,ok,hh⟩ := good
      exact ⟨p,T,ok,fun z hz => hh z (h hz)⟩
    have maxiff (Z : Finset K) : PEqualNP.Outside.L_meta_60323.Probe60323.MaximalIn Ω P Z ↔ maximal basis bit Z := by
      change (Z ⊆ Ω ∧ P Z ∧ _) ↔ ((0:K) ∉ Z ∧ P Z ∧ _)
      rw [Ωiff]
      constructor
      · rintro ⟨nz,hz,ext⟩
        exact ⟨nz,hz,fun x nx => ext x (Finset.mem_erase.mpr ⟨nx,Finset.mem_univ _⟩)⟩
      · rintro ⟨nz,hz,ext⟩
        exact ⟨nz,hz,fun x nx => ext x (Finset.mem_erase.mp nx).1⟩
    have sep : ∀ S Y, PEqualNP.Outside.L_meta_60323.Probe60323.MaximalIn Ω P S → PEqualNP.Outside.L_meta_60323.Probe60323.MaximalIn Ω P Y → Y ≠ S →
        e < ((U ∩ S) \ Y).card := by
      intro S Y hs hy ny
      have notsub : ¬S ⊆ Y := by
        intro sy
        apply ny
        apply Finset.Subset.antisymm _ sy
        intro z hz
        by_contra miss
        exact hs.2.2 z (hy.1 hz) miss (down (Finset.insert_subset hz sy) hy.2.1)
      obtain ⟨u,f,hf⟩ := PEqualNP.Outside.L_meta_60323.Probe60323.profiles K odd basis bit hbit S ((maxiff S).mp hs)
      obtain ⟨v,g,hg⟩ := PEqualNP.Outside.L_meta_60323.Probe60323.profiles K odd basis bit hbit Y ((maxiff Y).mp hy)
      exact PEqualNP.Outside.L_meta_60323.Probe60323.exact_sep k t room rfl U S Y ((Ωiff _).mp hs.1) notsub u v f g hf hg hyp
    intro S hs E he T hT
    exact (PEqualNP.Outside.L_meta_60323.Probe60323.erosion (Ω:=Ω) (u:=U) (e:=e) down).mpr sep S ((maxiff _).mpr hs) E he T ((Ωiff _).mpr hT)
