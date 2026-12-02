import Mathlib

namespace PEqualNP.Outside.L_pcx_600_aux

abbrev Boards (t : ℕ) := Fin t → Equiv.Perm (Fin 3)
abbrev Query (t : ℕ) := Finset (Fin t × (Fin 3 × Fin 3))

def rd {t : ℕ} (M : Query t) (π : Boards t) : Bool :=
  decide (((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card % 2) = 1)

def lab {t : ℕ} (π : Boards t) : Bool :=
  decide (((∏ i, (Equiv.Perm.sign (π i) : ℤ)) : ℤ) = -1)

def past {d : ℕ} (a : Fin d → Bool) (i : Fin d) (j : Fin i.val) : Bool :=
  a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

def Fixed (t d : ℕ) : Prop :=
  ∃ (M : Fin d → Query t) (f : (Fin d → Bool) → Bool),
    ∀ π : Boards t, f (fun i => rd (M i) π) = lab π

def Adapt (t d : ℕ) : Prop :=
  ∃ (ask : (i : Fin d) → (Fin i.val → Bool) → Query t)
    (out : (Fin d → Bool) → Bool), ∀ (π : Boards t) (a : Fin d → Bool),
    (∀ i, a i = rd (ask i (past a i)) π) → out a = lab π

end PEqualNP.Outside.L_pcx_600_aux

namespace PEqualNP.Outside.L_pcx_600_aux.Upper

def localRead (M : Finset (Fin 3 × Fin 3)) (σ : Equiv.Perm (Fin 3)) : Bool :=
  decide (((M.filter (fun e => σ e.1 = e.2)).card % 2) = 1)

def maskA : Finset (Fin 3 × Fin 3) := {(0,1),(1,0)}
def maskB : Finset (Fin 3 × Fin 3) := {(0,2),(1,1)}

lemma local_sign : ∀ σ : Equiv.Perm (Fin 3),
    decide ((Equiv.Perm.sign σ : ℤ) = -1) =
      (Bool.not (localRead maskA σ) && Bool.not (localRead maskB σ)) := by
  decide


def sgn (b : Bool) : ℤ := if b then -1 else 1

lemma sgn_inj : Function.Injective sgn := by
  intro a b h
  cases a <;> cases b <;> simp_all [sgn]

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> decide

lemma pow_parity (n : ℕ) : sgn (decide (n % 2 = 1)) = (-1 : ℤ)^n := by
  rw [neg_one_pow_eq_pow_mod_two]
  have hn : n % 2 < 2 := Nat.mod_lt n (by decide)
  interval_cases h : n % 2 <;> simp [sgn, h]

lemma sgn_rd {t : ℕ} (M : Query t) (π : Boards t) :
    sgn (rd M π) = ∏ e ∈ M, if π e.1 e.2.1 = e.2.2 then (-1 : ℤ) else 1 := by
  rw [rd, pow_parity]
  rw [Finset.prod_ite]
  simp

lemma sgn_localRead (M : Finset (Fin 3 × Fin 3)) (σ : Equiv.Perm (Fin 3)) :
    sgn (localRead M σ) = ∏ e ∈ M, if σ e.1 = e.2 then (-1 : ℤ) else 1 := by
  rw [localRead, pow_parity]
  rw [Finset.prod_ite]
  simp

def assemble {t : ℕ} (M : Fin t → Finset (Fin 3 × Fin 3)) : Query t :=
  Finset.univ.filter (fun e => e.2 ∈ M e.1)

lemma assemble_read {t : ℕ} (M : Fin t → Finset (Fin 3 × Fin 3)) (π : Boards t) :
    sgn (rd (assemble M) π) = ∏ i, sgn (localRead (M i) (π i)) := by
  rw [sgn_rd]
  simp only [assemble, Finset.prod_filter]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [sgn_localRead]
  exact Finset.prod_ite_mem_eq (M i) _

def tag {t : ℕ} (i : Fin t) (M : Finset (Fin 3 × Fin 3)) : Query t :=
  M.image (fun e => (i,e))

lemma tag_read {t : ℕ} (i : Fin t) (M : Finset (Fin 3 × Fin 3)) (π : Boards t) :
    rd (tag i M) π = localRead M (π i) := by
  apply sgn_inj
  rw [sgn_rd, sgn_localRead, tag, Finset.prod_image]
  intro a _ b _ h
  exact Prod.mk.inj h |>.2

def parity {t : ℕ} (a : Fin t → Bool) : Bool :=
  decide ((∏ i, sgn (a i)) = -1)

lemma prod_sgn_cases {α : Type*} [DecidableEq α] (s : Finset α) (a : α → Bool) :
    (∏ i ∈ s, sgn (a i)) = 1 ∨ (∏ i ∈ s, sgn (a i)) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rcases ih with h | h <;> rw [h] <;> cases a i <;> decide

lemma sgn_parity {t : ℕ} (a : Fin t → Bool) :
    sgn (parity a) = ∏ i, sgn (a i) := by
  unfold parity
  rcases prod_sgn_cases Finset.univ a with h | h <;> rw [h] <;> decide

lemma local_sign_int : ∀ σ : Equiv.Perm (Fin 3),
    (Equiv.Perm.sign σ : ℤ) =
      sgn (Bool.not (localRead maskA σ) && Bool.not (localRead maskB σ)) := by
  decide

lemma lab_parity {t : ℕ} (π : Boards t) :
    lab π = parity (fun i => Bool.not (localRead maskA (π i)) &&
      Bool.not (localRead maskB (π i))) := by
  unfold lab parity
  apply congrArg (fun z : ℤ => decide (z = -1))
  apply Finset.prod_congr rfl
  intro i _
  exact local_sign_int (π i)

lemma fixed_upper {t d : ℕ} (h : 2*t ≤ d) : Fixed t d := by
  let M : Fin d → Query t := fun j =>
    if hj : j.val < t then tag ⟨j.val,hj⟩ maskA
    else if hk : j.val < 2*t then tag ⟨j.val-t,by omega⟩ maskB else ∅
  let f : (Fin d → Bool) → Bool := fun a =>
    parity (fun i : Fin t =>
      Bool.not (a ⟨i.val,by omega⟩) && Bool.not (a ⟨t+i.val,by omega⟩))
  refine ⟨M,f,fun π => ?_⟩
  rw [lab_parity]
  apply congrArg parity
  funext i
  simp [M, f, i.isLt, show ¬t+i.val < t by omega,
    show t+i.val < 2*t by omega, tag_read]

def chosen {t : ℕ} (a : Fin t → Bool) : Query t :=
  assemble (fun i => if a i then ∅ else maskB)

lemma affine_witness {t : ℕ} (π : Boards t) :
    lab π = xor (parity (fun i => Bool.not (localRead maskA (π i))))
      (rd (chosen (fun i => localRead maskA (π i))) π) := by
  rw [lab_parity]
  apply sgn_inj
  rw [sgn_parity, sgn_xor, sgn_parity, chosen, assemble_read,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hA : localRead maskA (π i) <;>
    cases hB : localRead maskB (π i) <;>
    simp [hA,hB,sgn,show localRead ∅ (π i) = false by simp [localRead]]

lemma final_witness (t : ℕ) :
    ∃ (M : Fin t → Query t) (N : (Fin t → Bool) → Query t)
      (c : (Fin t → Bool) → Bool), ∀ π : Boards t,
      lab π = xor (c (fun i => rd (M i) π)) (rd (N (fun i => rd (M i) π)) π) := by
  refine ⟨fun i => tag i maskA, chosen, fun a => parity (fun i => Bool.not (a i)), ?_⟩
  intro π
  simp only [tag_read]
  exact affine_witness π

lemma adapt_upper {t d : ℕ} (h : (if t = 0 then 0 else t+1) ≤ d) : Adapt t d := by
  by_cases ht : t = 0
  · subst t
    refine ⟨fun _ _ => ∅, fun _ => false, ?_⟩
    intro π a ha
    simp [lab]
  · have hd : t+1 ≤ d := by simpa [ht] using h
    let ask : (i : Fin d) → (Fin i.val → Bool) → Query t := fun i hist =>
      if hi : i.val < t then tag ⟨i.val,hi⟩ maskA
      else if he : i.val = t then chosen (fun j => hist ⟨j.val,by omega⟩) else ∅
    let out : (Fin d → Bool) → Bool := fun a =>
      xor (parity (fun i : Fin t => Bool.not (a ⟨i.val,by omega⟩))) (a ⟨t,by omega⟩)
    refine ⟨ask,out,fun π a ha => ?_⟩
    have first (i : Fin t) : a ⟨i.val,by omega⟩ = localRead maskA (π i) := by
      have hi := ha ⟨i.val,by omega⟩
      simpa [ask,i.isLt,tag_read] using hi
    have last : a ⟨t,by omega⟩ = rd (chosen (fun i => localRead maskA (π i))) π := by
      have hi := ha ⟨t,by omega⟩
      simpa [ask,past,first] using hi
    dsimp only [out]
    simp only [first,last]
    exact (affine_witness π).symm
end PEqualNP.Outside.L_pcx_600_aux.Upper

namespace PEqualNP.Outside.L_pcx_600_aux

private abbrev F₂ := ZMod 2
private abbrev Plane := Fin 2 → F₂
private abbrev Block := Plane × Plane
private abbrev GX (t : ℕ) := Fin t → Block
private def pure (p : Block) : Prop :=
  (p.1 ≠ 0 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 ≠ 0)
private def phase (z : F₂) : ℤ := if z = 0 then 1 else -1
private def bit (b : Bool) : F₂ := if b then 1 else 0
private def incidence (π : Equiv.Perm (Fin 3)) (e : Fin 3 × Fin 3) : F₂ :=
  if π e.1 = e.2 then 1 else 0
private def translated (π : Equiv.Perm (Fin 3)) (e : Fin 3 × Fin 3) : F₂ :=
  1 + incidence π e

-- The odd and even triples, translated by the all-ones matrix, are
-- the nonzero vectors of two complementary binary planes.
private def encode (p : Block) (e : Fin 3 × Fin 3) : F₂ :=
  p.1 0 * translated (Equiv.swap 0 1) e +
  p.1 1 * translated (Equiv.swap 0 2) e +
  p.2 0 * translated 1 e +
  p.2 1 * translated (Equiv.swap 0 1 * Equiv.swap 0 2) e

private theorem local_transfer : ∀ p : Block, pure p →
    ∃ π : Equiv.Perm (Fin 3),
      (∀ e, incidence π e = 1 + encode p e) ∧
      (Equiv.Perm.sign π : ℤ) = phase (if p.1 = 0 then 0 else 1) := by
  unfold pure
  decide

private theorem phase_add : ∀ a b : F₂, phase (a + b) = phase a * phase b := by
  decide
private theorem phase_eq_neg : ∀ a : F₂, phase a = -1 ↔ a = 1 := by
  decide
private theorem bit_decide : ∀ a : F₂, bit (decide (a = 1)) = a := by
  decide

private theorem phase_sum {I : Type*} [DecidableEq I] (s : Finset I) (a : I → F₂) :
    phase (∑ i ∈ s, a i) = ∏ i ∈ s, phase (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih => simp [hi, phase_add, ih]

private def queryMap {t d : ℕ} (M : Fin d → Query t) : GX t →ₗ[F₂] (Fin d → F₂) where
  toFun x j := ∑ e ∈ M j, encode (x e.1) e.2
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [encode, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [encode, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

private theorem reading_field {t : ℕ} (M : Query t) (π : Boards t) :
    rd M π = decide ((∑ e ∈ M, incidence (π e.1) e.2) = 1) := by
  have hsum : (∑ e ∈ M, incidence (π e.1) e.2) =
      ((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card : F₂) := by
    simp [incidence, Finset.sum_boole]
  rw [hsum]
  unfold rd
  congr 1
  apply propext
  simpa only [Nat.one_mod, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (M.filter (fun e => π e.1 e.2.1 = e.2.2)).card 1 2).symm

-- Specialized block-difference lemma from L_pcx_598.lean, pin
-- dd314179747a135839e64edaa1d1995fcd05b2f4. Its finite r=2 instance
-- is checked directly rather than carrying the general splitting argument.
private theorem block_difference : ∀ δ : Block, ∃ p q : Block,
    pure p ∧ pure q ∧ p + q = δ ∧
      (if p.1 = 0 then (0 : F₂) else 1) +
      (if q.1 = 0 then (0 : F₂) else 1) =
      if δ.1 ≠ 0 ∧ δ.2 ≠ 0 then 1 else 0 := by
  simp only [pure, Prod.ext_iff, funext_iff]
  decide

-- Ported verbatim (apart from visibility and name) from pcx598_greedy,
-- lean/PEqualNP/Outside/L_pcx_598.lean at the same exact pin above.
private theorem plane_greedy {V Z : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup Z] [Module (ZMod 2) Z] [FiniteDimensional (ZMod 2) Z]
    (t : ℕ) (A : (Fin t → V × V) →ₗ[ZMod 2] Z)
    (hker : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ x, A x = 0 →
      (∑ i, if (x i).1 ≠ 0 ∧ (x i).2 ≠ 0 then (1 : ZMod 2) else 0) = 0) :
    ∃ U : Submodule (ZMod 2) Z, t * Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) U ∧
      ∀ z ∈ U, ∃ x, A x = z ∧ ∀ i, (x i).1 = 0 ∨ (x i).2 = 0 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  induction t with
  | zero =>
    refine ⟨⊥, by simp, ?_⟩
    intro z hz
    have hz' : z = 0 := by simpa using hz
    exact ⟨0, A.map_zero.trans hz'.symm, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let tail : (Fin n → V × V) →ₗ[ZMod 2] (Fin (n + 1) → V × V) :=
      { toFun := Fin.cons (α := fun _ : Fin (n + 1) => V × V) 0
        map_add' := by
          intro x y
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := by
          intro c x
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    let head : V × V →ₗ[ZMod 2] (Fin (n + 1) → V × V) :=
      LinearMap.single (ZMod 2) (fun _ => V × V) 0
    have tail_apply (x : Fin n → V × V) : tail x = Fin.cons 0 x := rfl
    have combine (x : Fin n → V × V) (p : V × V) :
        tail x + head p = Fin.cons p x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [tail_apply, head, Fin.succ_ne_zero]
    obtain ⟨U, hdim, hU⟩ := ih (A.comp tail) (by
      intro x hx
      have htail := hker (tail x) hx
      rw [tail_apply, Fin.sum_univ_succ] at htail
      have hzero : ¬ ((0 : V × V).1 ≠ 0 ∧ (0 : V × V).2 ≠ 0) := fun h => h.1 rfl
      simpa only [Fin.cons_zero, Fin.cons_succ, ite_eq_right hzero, zero_add] using htail)
    let C := A.comp head
    have hleft_or_right :
        (∀ u : V, C (u, 0) ∈ U → u = 0) ∨ (∀ v : V, C (0, v) ∈ U → v = 0) := by
      by_contra! h
      obtain ⟨⟨u, hu, hun⟩, ⟨v, hv, hvn⟩⟩ := h
      have huv : C (u, v) ∈ U := by
        have hp : (u, v) = (u, (0 : V)) + ((0 : V), v) := by simp
        rw [hp, map_add]
        exact U.add_mem hu hv
      obtain ⟨x, hx, hpure⟩ := hU _ (U.neg_mem huv)
      have hsum : A (tail x + head (u, v)) = 0 := by
        change A (tail x) = -A (head (u, v)) at hx
        rw [map_add, hx, neg_add_cancel]
      have hrest : (∑ i, if (x i).1 ≠ 0 ∧ (x i).2 ≠ 0 then (1 : ZMod 2) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rcases hpure i with hi | hi <;> simp [hi]
      have hbad := hker _ hsum
      rw [combine, Fin.sum_univ_succ] at hbad
      have hboth : u ≠ 0 ∧ v ≠ 0 := ⟨hun, hvn⟩
      simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_left hboth, hrest, add_zero] at hbad
      exact one_ne_zero hbad
    have extend (L : V →ₗ[ZMod 2] V × V)
        (hgood : ∀ u, C (L u) ∈ U → u = 0)
        (hpure : ∀ u, (L u).1 = 0 ∨ (L u).2 = 0) :
        ∃ U' : Submodule (ZMod 2) Z,
          (n + 1) * Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) U' ∧
          ∀ z ∈ U', ∃ x, A x = z ∧ ∀ i, (x i).1 = 0 ∨ (x i).2 = 0 := by
      let D := C.comp L
      have hgood' (u : V) (hu : D u ∈ U) : u = 0 := hgood u hu
      have hinj : Function.Injective D := LinearMap.ker_eq_bot.mp <| (LinearMap.ker D).eq_bot_iff.mpr (by
        intro u hu
        exact hgood' u ((LinearMap.mem_ker.mp hu).symm ▸ U.zero_mem))
      have hdisj : Disjoint U (LinearMap.range D) := Submodule.disjoint_def.mpr (by
        intro z hz hDz
        obtain ⟨u, rfl⟩ := hDz
        rw [hgood' u hz, map_zero])
      refine ⟨U ⊔ LinearMap.range D, ?_, ?_⟩
      · have hrank := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range D)
        rw [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hinj] at hrank
        rw [hrank, Nat.succ_mul]
        exact Nat.add_le_add_right hdim _
      · intro z hz
        obtain ⟨w, hw, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨x, hx, hx_pure⟩ := hU w hw
        change A (tail x) = w at hx
        refine ⟨tail x + head (L u), by rw [map_add, hx]; rfl, ?_⟩
        intro i
        rw [combine]
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using hpure u
        · simpa only [Fin.cons_succ] using hx_pure j
    rcases hleft_or_right with hleft | hright
    · exact extend (LinearMap.inl (ZMod 2) V V) hleft (fun _ => Or.inr rfl)
    · exact extend (LinearMap.inr (ZMod 2) V V) hright (fun _ => Or.inl rfl)

end PEqualNP.Outside.L_pcx_600_aux

namespace PEqualNP.Outside.L_pcx_600_aux

private noncomputable def gadgetLabel {t : ℕ} (x : GX t) : F₂ := by
  classical
  exact ∑ i, if (x i).1 = 0 then 0 else 1

private theorem fixed_transfer {t d : ℕ} (hf : Fixed t d) :
    ∃ (A : GX t →ₗ[F₂] (Fin d → F₂)) (g : (Fin d → F₂) → F₂),
      ∀ x, (∀ i, pure (x i)) → g (A x) = gadgetLabel x := by
  classical
  obtain ⟨M, f, hf⟩ := hf
  let A := queryMap M
  let c : Fin d → F₂ := fun j => (M j).card
  let g : (Fin d → F₂) → F₂ :=
    fun z => bit (f (fun j => decide (c j + z j = 1)))
  refine ⟨A, g, ?_⟩
  intro x hx
  choose π hinc hsign using fun i => local_transfer (x i) (hx i)
  have hread (j : Fin d) :
      rd (M j) π = decide (c j + A x j = 1) := by
    rw [reading_field]
    congr 1
    have hsum : (∑ e ∈ M j, incidence (π e.1) e.2) =
        ∑ e ∈ M j, (1 + encode (x e.1) e.2) :=
      Finset.sum_congr rfl (fun e _ => hinc e.1 e.2)
    rw [hsum, Finset.sum_add_distrib]
    simp [c, A, queryMap]
  have hs : (∏ i, (Equiv.Perm.sign (π i) : ℤ)) = phase (gadgetLabel x) := by
    rw [gadgetLabel, phase_sum]
    exact Finset.prod_congr rfl (fun i _ => hsign i)
  have hl : lab π = decide (gadgetLabel x = 1) := by
    unfold lab
    rw [hs]
    congr 1
    exact propext (phase_eq_neg _)
  change bit (f (fun j => decide (c j + A x j = 1))) = gadgetLabel x
  rw [← show (fun j => rd (M j) π) =
    (fun j => decide (c j + A x j = 1)) from funext hread]
  rw [hf π, hl, bit_decide]

theorem fixed_lower {t d : ℕ} : Fixed t d → 2 * t ≤ d := by
  classical
  intro hf
  obtain ⟨A, g, fit⟩ := fixed_transfer hf
  have ker (δ : GX t) (hz : A δ = 0) :
      (∑ i, if (δ i).1 ≠ 0 ∧ (δ i).2 ≠ 0 then (1 : F₂) else 0) = 0 := by
    choose x y hx hy hxy hl using fun i => block_difference (δ i)
    have hsum : x + y = δ := funext hxy
    have collision : A x = A y := by
      apply sub_eq_zero.mp
      rw [← A.map_sub, ZModModule.sub_eq_add x y, hsum]
      exact hz
    have heq : gadgetLabel x = gadgetLabel y :=
      (fit x hx).symm.trans ((congrArg g collision).trans (fit y hy))
    have hlabels : gadgetLabel x + gadgetLabel y =
        ∑ i, if (δ i).1 ≠ 0 ∧ (δ i).2 ≠ 0 then (1 : F₂) else 0 := by
      unfold gadgetLabel
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hl i)
    calc
      (∑ i, if (δ i).1 ≠ 0 ∧ (δ i).2 ≠ 0 then (1 : F₂) else 0) =
          gadgetLabel x + gadgetLabel y := hlabels.symm
      _ = gadgetLabel x - gadgetLabel y := (ZModModule.sub_eq_add _ _).symm
      _ = 0 := sub_eq_zero.mpr heq
  obtain ⟨U, hdim, _⟩ := plane_greedy t A (by
    intro δ hz
    convert ker δ hz using 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl)
  have hdim' : t * 2 ≤ Module.finrank F₂ U := by
    simpa only [Module.finrank_fin_fun] using hdim
  have hle : Module.finrank F₂ U ≤ d := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le U
  omega

end PEqualNP.Outside.L_pcx_600_aux

-- Ported from lean/PEqualNP/Outside/L_pcx_606.lean at
-- dd314179747a135839e64edaa1d1995fcd05b2f4; helpers nested locally.
namespace PEqualNP.Outside.L_pcx_600_aux.AdaptiveLower

private def evenPerm (k : Fin 3) : Equiv.Perm (Fin 3) where
  toFun r := r + k
  invFun r := r - k
  left_inv r := by simp
  right_inv r := by simp

private def oddPerm (k : Fin 3) : Equiv.Perm (Fin 3) where
  toFun r := k - r
  invFun r := k - r
  left_inv r := by simp
  right_inv r := by simp

private lemma evenPerm_injective : Function.Injective evenPerm := by
  intro a b h
  have h0 : evenPerm a 0 = evenPerm b 0 := congrArg (fun f => f 0) h
  simpa [evenPerm] using h0

private lemma oddPerm_injective : Function.Injective oddPerm := by
  intro a b h
  have h0 : oddPerm a 0 = oddPerm b 0 := congrArg (fun f => f 0) h
  simpa [oddPerm] using h0

private lemma evenPerm_sign (k : Fin 3) : (Equiv.Perm.sign (evenPerm k) : ℤ) = 1 := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have h : evenPerm ⟨0, hk⟩ = 1 := by ext r; fin_cases r <;> rfl
    rw [h]; simp
  · have h : evenPerm ⟨1, hk⟩ = Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 := by
      ext r; fin_cases r <;> rfl
    rw [h, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  · have h : evenPerm ⟨2, hk⟩ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 := by
      ext r; fin_cases r <;> rfl
    rw [h, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    norm_num

private lemma oddPerm_sign (k : Fin 3) : (Equiv.Perm.sign (oddPerm k) : ℤ) = -1 := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have h : oddPerm ⟨0, hk⟩ = Equiv.swap (1 : Fin 3) 2 := by ext r; fin_cases r <;> rfl
    rw [h, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  · have h : oddPerm ⟨1, hk⟩ = Equiv.swap (0 : Fin 3) 1 := by ext r; fin_cases r <;> rfl
    rw [h, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  · have h : oddPerm ⟨2, hk⟩ = Equiv.swap (0 : Fin 3) 2 := by ext r; fin_cases r <;> rfl
    rw [h, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    norm_num

private lemma evenPerm_ne_oddPerm (a b : Fin 3) : evenPerm a ≠ oddPerm b := by
  intro h
  have h1 := evenPerm_sign a
  have h2 := oddPerm_sign b
  rw [h] at h1
  linarith

private lemma perm3_eq_even_or_odd (σ : Equiv.Perm (Fin 3)) :
    (∃ k : Fin 3, σ = evenPerm k) ∨ (∃ k : Fin 3, σ = oddPerm k) := by
  let S_even : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image evenPerm
  let S_odd : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image oddPerm
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
    exact evenPerm_ne_oddPerm a b hab.symm
  have hcard : (S_even ∪ S_odd).card = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ evenPerm_injective,
        Finset.card_image_of_injective _ oddPerm_injective,
        Finset.card_univ, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
    decide
  have huniv : S_even ∪ S_odd = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hmem : σ ∈ S_even ∪ S_odd := by rw [huniv]; exact Finset.mem_univ σ
  rcases Finset.mem_union.mp hmem with h1 | h2
  · left
    rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · right
    rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

private def oddSignStd (σ : Equiv.Perm (Fin 3)) : Bool :=
  decide ((Equiv.Perm.sign σ : ℤ) = -1)

private lemma filter_oddSign_false_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => oddSignStd σ = false) =
      Finset.univ.image evenPerm := by
  ext σ
  simp only [oddSignStd, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
             Finset.mem_image]
  constructor
  · intro hne
    rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, rfl⟩
    · exfalso; exact hne (oddPerm_sign k)
  · rintro ⟨k, rfl⟩
    rw [evenPerm_sign k]
    norm_num

private lemma filter_oddSign_true_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => oddSignStd σ = true) =
      Finset.univ.image oddPerm := by
  ext σ
  simp only [oddSignStd, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
             Finset.mem_image]
  constructor
  · intro heq
    rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exfalso; rw [evenPerm_sign k] at heq; norm_num at heq
    · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact oddPerm_sign k

private lemma card_filter_oddSign (b : Bool) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => oddSignStd σ = b)).card = 3 := by
  cases b
  · rw [filter_oddSign_false_eq, Finset.card_image_of_injective _ evenPerm_injective]
    simp
  · rw [filter_oddSign_true_eq, Finset.card_image_of_injective _ oddPerm_injective]
    simp

private lemma neg_one_pow_eq_one_sub_two_mod (n : ℕ) :
    (-1 : ℤ) ^ n = 1 - 2 * ((n % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hm : (k + k) % 2 = 0 := by omega
    rw [hm]
    have h2 : k + k = 2 * k := by omega
    rw [h2, pow_mul]
    norm_num
  · have hm : (2 * k + 1) % 2 = 1 := by omega
    rw [hm, pow_add, pow_mul]
    norm_num

private lemma neg_one_pow_eq_ite_mod (n : ℕ) :
    (-1 : ℤ) ^ n = if n % 2 = 1 then (-1 : ℤ) else 1 := by
  rw [neg_one_pow_eq_one_sub_two_mod]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  interval_cases h : n % 2 <;> norm_num

private lemma ite_decide_mod_two (n : ℕ) :
    (if decide (n % 2 = 1) = true then (-1 : ℤ) else 1) = (-1 : ℤ) ^ n := by
  rw [neg_one_pow_eq_ite_mod]
  by_cases h : n % 2 = 1 <;> simp [h]

private lemma four_dvd_sub_sum_neg_one_pow (c d : Fin 3 → ℕ)
    (h : ∑ k : Fin 3, c k = ∑ k : Fin 3, d k) :
    (4 : ℤ) ∣ (∑ k : Fin 3, (-1 : ℤ) ^ (c k)) - (∑ k : Fin 3, (-1 : ℤ) ^ (d k)) := by
  have hrewrite :
      (∑ k : Fin 3, (-1 : ℤ) ^ (c k)) - (∑ k : Fin 3, (-1 : ℤ) ^ (d k)) =
      2 * ((∑ k : Fin 3, ((d k % 2 : ℕ) : ℤ)) - (∑ k : Fin 3, ((c k % 2 : ℕ) : ℤ))) := by
    simp_rw [neg_one_pow_eq_one_sub_two_mod, Finset.sum_sub_distrib, Finset.sum_const,
             Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    ring
  rw [hrewrite]
  have hdiff_even : (2 : ℤ) ∣
      (∑ k : Fin 3, ((d k % 2 : ℕ) : ℤ)) - (∑ k : Fin 3, ((c k % 2 : ℕ) : ℤ)) := by
    refine ⟨(∑ k : Fin 3, ((c k / 2 : ℕ) : ℤ)) - (∑ k : Fin 3, ((d k / 2 : ℕ) : ℤ)), ?_⟩
    have hc : ∑ k : Fin 3, (c k : ℤ) =
        2 * (∑ k : Fin 3, ((c k / 2 : ℕ) : ℤ)) + ∑ k : Fin 3, ((c k % 2 : ℕ) : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiv := Nat.div_add_mod (c k) 2
      omega
    have hd : ∑ k : Fin 3, (d k : ℤ) =
        2 * (∑ k : Fin 3, ((d k / 2 : ℕ) : ℤ)) + ∑ k : Fin 3, ((d k % 2 : ℕ) : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiv := Nat.div_add_mod (d k) 2
      omega
    have heq : ∑ k : Fin 3, (c k : ℤ) = ∑ k : Fin 3, (d k : ℤ) := by
      exact_mod_cast h
    linarith
  rcases hdiff_even with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hq]
  ring

private lemma sum_card_filter_evenPerm (M : Finset (Fin 3 × Fin 3)) :
    ∑ k : Fin 3, (M.filter (fun p => evenPerm k p.1 = p.2)).card = M.card := by
  have h1 : ∀ k : Fin 3, (M.filter (fun p => evenPerm k p.1 = p.2)).card =
      ∑ p ∈ M, if evenPerm k p.1 = p.2 then 1 else 0 := fun k => by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ M, (∑ k : Fin 3, if evenPerm k p.1 = p.2 then 1 else 0) = 1 := by
    intro p _
    have huniq : ∀ k : Fin 3, (evenPerm k p.1 = p.2) ↔ k = p.2 - p.1 := by
      intro k
      simp only [evenPerm, Equiv.coe_fn_mk]
      constructor
      · intro h; rw [← h]; simp
      · intro h; rw [h]; simp
    simp_rw [huniq]
    simp
  rw [Finset.sum_congr rfl h2]
  simp

private lemma sum_card_filter_oddPerm (M : Finset (Fin 3 × Fin 3)) :
    ∑ k : Fin 3, (M.filter (fun p => oddPerm k p.1 = p.2)).card = M.card := by
  have h1 : ∀ k : Fin 3, (M.filter (fun p => oddPerm k p.1 = p.2)).card =
      ∑ p ∈ M, if oddPerm k p.1 = p.2 then 1 else 0 := fun k => by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ M, (∑ k : Fin 3, if oddPerm k p.1 = p.2 then 1 else 0) = 1 := by
    intro p _
    have huniq : ∀ k : Fin 3, (oddPerm k p.1 = p.2) ↔ k = p.2 + p.1 := by
      intro k
      simp only [oddPerm, Equiv.coe_fn_mk]
      constructor
      · intro h; rw [← h]; simp
      · intro h; rw [h]; simp
    simp_rw [huniq]
    simp
  rw [Finset.sum_congr rfl h2]
  simp

private lemma four_dvd_full_coord_sum {d : ℕ} (J : Finset (Fin d))
    (N : Fin d → Finset (Fin 3 × Fin 3)) :
    (4 : ℤ) ∣ ∑ σ : Equiv.Perm (Fin 3),
      (if oddSignStd σ = true then (-1 : ℤ) else 1) *
        (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => σ p.1 = p.2)).card) := by
  let f : Equiv.Perm (Fin 3) → ℤ := fun σ =>
    (if oddSignStd σ = true then (-1 : ℤ) else 1) *
      (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => σ p.1 = p.2)).card)
  let S_even : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image evenPerm
  let S_odd : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image oddPerm
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
    exact evenPerm_ne_oddPerm a b hab.symm
  have huniv : S_even ∪ S_odd = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S_even, S_odd, Finset.mem_image,
               true_and]
    rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; exact ⟨k, rfl⟩
    · right; exact ⟨k, rfl⟩
  have hsplit : ∑ σ : Equiv.Perm (Fin 3), f σ =
      (∑ k : Fin 3, (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card)) -
      (∑ k : Fin 3, (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card)) := by
    rw [← huniv, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => evenPerm_injective h),
        Finset.sum_image (fun a _ b _ h => oddPerm_injective h)]
    have hev : ∀ k : Fin 3, f (evenPerm k) =
        (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card) := by
      intro k
      simp only [f, oddSignStd, decide_eq_true_eq, evenPerm_sign k]
      norm_num
    have hod : ∀ k : Fin 3, f (oddPerm k) =
        -((-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card)) := by
      intro k
      simp only [f, oddSignStd, decide_eq_true_eq, oddPerm_sign k, ↓reduceIte]
      ring
    simp_rw [hev, hod, Finset.sum_neg_distrib]
    ring
  rw [hsplit]
  apply four_dvd_sub_sum_neg_one_pow
  calc
    ∑ k : Fin 3, ∑ j ∈ J, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card
        = ∑ j ∈ J, ∑ k : Fin 3, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card := Finset.sum_comm
    _ = ∑ j ∈ J, (N j).card := Finset.sum_congr rfl fun j _ => sum_card_filter_evenPerm (N j)
    _ = ∑ j ∈ J, ∑ k : Fin 3, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card :=
        Finset.sum_congr rfl fun j _ => (sum_card_filter_oddPerm (N j)).symm
    _ = ∑ k : Fin 3, ∑ j ∈ J, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card := Finset.sum_comm

private lemma two_dvd_neg_one_pow_sub (a b : ℕ) :
    (2 : ℤ) ∣ (-1 : ℤ) ^ a - (-1 : ℤ) ^ b := by
  rw [neg_one_pow_eq_one_sub_two_mod a, neg_one_pow_eq_one_sub_two_mod b]
  refine ⟨((b % 2 : ℕ) : ℤ) - ((a % 2 : ℕ) : ℤ), ?_⟩
  ring

private def runAux {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (read : Finset (Fin t × (Fin 3 × Fin 3)) → (Fin t → Equiv.Perm (Fin 3)) → Bool)
    (π : Fin t → Equiv.Perm (Fin 3)) : (k : ℕ) → k < d → Bool
  | k, hk => read (ask ⟨k, hk⟩ (fun j => runAux ask read π j.val (Nat.lt_trans j.isLt hk))) π

private def runTree {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (read : Finset (Fin t × (Fin 3 × Fin 3)) → (Fin t → Equiv.Perm (Fin 3)) → Bool)
    (π : Fin t → Equiv.Perm (Fin 3)) : Fin d → Bool :=
  fun i => runAux ask read π i.val i.isLt

private lemma runTree_spec {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (read : Finset (Fin t × (Fin 3 × Fin 3)) → (Fin t → Equiv.Perm (Fin 3)) → Bool)
    (π : Fin t → Equiv.Perm (Fin 3)) (i : Fin d) :
    runTree ask read π i =
      read (ask i (fun j : Fin i.val => runTree ask read π ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) π := by
  cases i with
  | mk k hk =>
    simp only [runTree]
    rw [runAux]

private lemma runTree_unique {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (read : Finset (Fin t × (Fin 3 × Fin 3)) → (Fin t → Equiv.Perm (Fin 3)) → Bool)
    (π : Fin t → Equiv.Perm (Fin 3)) (a : Fin d → Bool)
    (ha : ∀ i : Fin d, a i =
      read (ask i (fun j : Fin i.val => a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) π) :
    a = runTree ask read π := by
  funext i
  cases i with
  | mk k hk =>
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [ha ⟨k, hk⟩, runTree_spec]
      congr 2
      funext j
      exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

private lemma prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℤ) :
    ∏ i ∈ s, (1 + g i) = ∑ J ∈ s.powerset, ∏ j ∈ J, g j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ J ∈ s.powerset, ∏ j ∈ insert a J, g j =
            g a * ∑ J ∈ s.powerset, ∏ j ∈ J, g j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          have hna : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
          rw [Finset.prod_insert hna]
        rw [h1]; ring
      · intro x hx y hy hxy
        have hnx : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hny : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        ext z
        by_cases hz : z = a
        · subst hz; simp [hnx, hny]
        · have := Finset.ext_iff.mp hxy z
          simp only [Finset.mem_insert, hz, false_or] at this
          exact this
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))

private lemma card_filter_slice_sum {t : ℕ}
    (M : Finset (Fin t × (Fin 3 × Fin 3))) (π : Fin t → Equiv.Perm (Fin 3)) :
    (M.filter (fun e => π e.1 e.2.1 = e.2.2)).card =
      ∑ i : Fin t, (((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => (i, p) ∈ M)).filter
        (fun p => π i p.1 = p.2)).card := by
  have h1 : (M.filter (fun e => π e.1 e.2.1 = e.2.2)).card =
      ∑ i : Fin t, ((M.filter (fun e => π e.1 e.2.1 = e.2.2)).filter (fun e => e.1 = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter] at he1 he2
      exact hij (he1.2.symm.trans he2.2)
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨⟨heM, hpe⟩, rfl⟩
    exact ⟨heM, hpe⟩
  · intro e1 he1 e2 he2 heq
    simp only [Finset.mem_filter] at he1 he2
    exact Prod.ext (he1.2.trans he2.2.symm) heq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(i, p), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1, hp.2⟩, rfl⟩

private lemma prod_dvd_prod_of_dvd {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℤ)
    (h : ∀ i ∈ s, a i ∣ b i) : (∏ i ∈ s, a i) ∣ (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact mul_dvd_mul (h x (Finset.mem_insert_self x s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma natAbs_sum_le_sum_natAbs {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_sum_le_card_filter {α : Type*} [DecidableEq α] (s : Finset α)
    (w : α → ℤ) (P Q : α → Bool) (hw : ∀ x ∈ s, (w x).natAbs = 1) :
    ((∑ x ∈ s, if P x = true then w x else 0) -
     (∑ x ∈ s, if Q x = true then w x else 0)).natAbs ≤
      (s.filter (fun x => Q x ≠ P x)).card := by
  rw [← Finset.sum_sub_distrib]
  refine (natAbs_sum_le_sum_natAbs s _).trans ?_
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun x hx => ?_
  cases hP : P x <;> cases hQ : Q x <;> simp [hw x hx]

private lemma exists_min_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℕ) :
    ∃ k : ι, Fintype.card ι * f k ≤ ∑ j : ι, f j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset ι) f Finset.univ_nonempty
  refine ⟨k, ?_⟩
  have h1 : Fintype.card ι * f k = ∑ _j : ι, f k := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [h1]
  exact Finset.sum_le_sum fun j _ => hk j (Finset.mem_univ j)

private lemma main_proof (t d : ℕ) (H : Fin t → Finset (Fin 3 × Fin 3))
    (vote : (Fin t → Bool) → Bool)
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (out : (Fin d → Bool) → Bool) :
    let E := Fin t × (Fin 3 × Fin 3)
    let S := Fin t → Equiv.Perm (Fin 3)
    let legal := fun (i : Fin t) (σ : Equiv.Perm (Fin 3)) => ∀ r, (r, σ r) ∈ H i
    let count := fun (i : Fin t) (b : Bool) =>
      ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => legal i σ ∧ oddSignStd σ = b)).card
    let full := (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)
    let copies := ∏ i ∈ (Finset.univ : Finset (Fin t)) \ full, min (count i false) (count i true)
    let alt := ∑ s ∈ (Finset.univ : Finset (Fin t → Bool)).filter (fun s => vote s = true),
      (-1 : ℤ) ^ ((Finset.univ : Finset (Fin t)).filter (fun i => s i = true)).card
    let read := fun (M : Finset E) (π : S) =>
      decide (((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card % 2) = 1)
    let past := fun (a : Fin d → Bool) (i : Fin d) (j : Fin i.val) =>
      a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
    let errors := ((Finset.univ : Finset S).filter (fun π =>
      (∀ i, legal i (π i)) ∧ ∃ a : Fin d → Bool,
        (∀ i, a i = read (ask i (past a i)) π) ∧ out a ≠ vote (fun i => oddSignStd (π i)))).card
    ∃ z : ℤ, copies * ((3 : ℤ) ^ full.card * alt - (2 : ℤ) ^ (t + full.card - d) * z).natAbs ≤ errors := by
  intro E S legal count full copies alt read past errors
  by_cases hcop : copies = 0
  · refine ⟨0, ?_⟩
    rw [hcop, zero_mul]
    exact Nat.zero_le _
  let m : Fin t → ℕ := fun i => min (count i false) (count i true)
  let L : Fin t → Bool → Finset (Equiv.Perm (Fin 3)) := fun i b =>
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => legal i σ ∧ oddSignStd σ = b)
  let eL : (i : Fin t) → (b : Bool) → {σ // σ ∈ L i b} ≃ Fin (count i b) := fun i b =>
    (L i b).equivFin
  let pick : (i : Fin t) → (b : Bool) → Fin (m i) → Equiv.Perm (Fin 3) := fun i b k =>
    match b with
    | false => ((eL i false).symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)⟩).val
    | true => ((eL i true).symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right _ _)⟩).val
  have hpick_mem : ∀ i b k, pick i b k ∈ L i b := by
    intro i b k
    cases b <;> exact Subtype.coe_prop _
  have hpick_legal : ∀ i b k, legal i (pick i b k) := fun i b k =>
    (Finset.mem_filter.mp (hpick_mem i b k)).2.1
  have hpick_sign : ∀ i b k, oddSignStd (pick i b k) = b := fun i b k =>
    (Finset.mem_filter.mp (hpick_mem i b k)).2.2
  have hpick_inj : ∀ i b, Function.Injective (pick i b) := by
    intro i b k1 k2 h
    cases b
    · have h1 := Subtype.ext h
      have h2 := (eL i false).symm.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · have h1 := Subtype.ext h
      have h2 := (eL i true).symm.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hpick_ne : ∀ i k1 k2, pick i false k1 ≠ pick i true k2 := by
    intro i k1 k2 h
    have h1 := hpick_sign i false k1
    have h2 := hpick_sign i true k2
    rw [h] at h1
    rw [h1] at h2
    exact Bool.false_ne_true h2
  let NonFull := {i : Fin t // i ∉ full}
  let K := (i : NonFull) → Fin (m i.val)
  have hcardK : Fintype.card K = copies := by
    simp only [K, Fintype.card_pi, Fintype.card_fin]
    have hnf : (Finset.univ : Finset (Fin t)) \ full =
        Finset.univ.image (fun x : NonFull => x.val) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, NonFull]
      constructor
      · intro hi; exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩; exact hj
    rw [show copies = ∏ i ∈ (Finset.univ : Finset (Fin t)) \ full, m i from rfl, hnf,
        Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
  have hK_nonempty : Nonempty K := by
    rw [← Fintype.card_pos_iff, hcardK]
    exact Nat.pos_of_ne_zero hcop
  let coordBox : K → (i : Fin t) → Finset (Equiv.Perm (Fin 3)) := fun k i =>
    if h : i ∈ full then Finset.univ else {pick i false (k ⟨i, h⟩), pick i true (k ⟨i, h⟩)}
  let box : K → Finset S := fun k => Fintype.piFinset (coordBox k)
  have hbox_legal : ∀ k : K, ∀ π ∈ box k, ∀ i : Fin t, legal i (π i) := by
    intro k π hπ i
    have hi := Fintype.mem_piFinset.mp hπ i
    simp only [coordBox] at hi
    split_ifs at hi with hfull
    · have hHi : H i = Finset.univ := (Finset.mem_filter.mp hfull).2
      intro r
      rw [hHi]
      exact Finset.mem_univ _
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h
      · rw [h]; exact hpick_legal i false _
      · rw [h]; exact hpick_legal i true _
  have hbox_disj : ∀ k1 k2 : K, k1 ≠ k2 → Disjoint (box k1) (box k2) := by
    intro k1 k2 hne
    rw [Finset.disjoint_left]
    intro π h1 h2
    have hex : ∃ x : NonFull, k1 x ≠ k2 x := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hex with ⟨⟨i, hi⟩, hik⟩
    have hm1 := Fintype.mem_piFinset.mp h1 i
    have hm2 := Fintype.mem_piFinset.mp h2 i
    simp only [coordBox, hi, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1e | h1o <;> rcases hm2 with h2e | h2o
    · exact hik (hpick_inj i false (h1e.symm.trans h2e))
    · exact hpick_ne i _ _ (h1e.symm.trans h2o)
    · exact hpick_ne i _ _ (h2e.symm.trans h1o)
    · exact hik (hpick_inj i true (h1o.symm.trans h2o))
  let w : S → ℤ := fun π =>
    ∏ i : Fin t, if oddSignStd (π i) = true then (-1 : ℤ) else 1
  have hw_eq : ∀ π : S, w π =
      (-1 : ℤ) ^ ((Finset.univ : Finset (Fin t)).filter (fun i => oddSignStd (π i) = true)).card := by
    intro π
    simp only [w]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin t => oddSignStd (π i) = true)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin t => oddSignStd (π i) = true),
        (if oddSignStd (π i) = true then (-1 : ℤ) else 1) =
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin t => oddSignStd (π i) = true)).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_filter] at hi
      simp [hi.2]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin t => ¬oddSignStd (π i) = true),
        (if oddSignStd (π i) = true then (-1 : ℤ) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Finset.mem_filter] at hi
      simp [hi.2]
    rw [h1, h2, mul_one]
  have hw_abs : ∀ π : S, (w π).natAbs = 1 := by
    intro π
    rw [hw_eq]
    simp
  have hvote_sum : ∀ k : K,
      (∑ π ∈ box k, if vote (fun i => oddSignStd (π i)) = true then w π else 0) =
        (3 : ℤ) ^ full.card * alt := by
    intro k
    have hfib : (∑ π ∈ box k, if vote (fun i => oddSignStd (π i)) = true then w π else 0) =
        ∑ s : Fin t → Bool, ∑ π ∈ (box k).filter (fun π => (fun i => oddSignStd (π i)) = s),
          if vote (fun i => oddSignStd (π i)) = true then w π else 0 := by
      symm
      exact Finset.sum_fiberwise (box k) (fun π => fun i => oddSignStd (π i)) _
    rw [hfib]
    have hterm : ∀ s : Fin t → Bool,
        (∑ π ∈ (box k).filter (fun π => (fun i => oddSignStd (π i)) = s),
          if vote (fun i => oddSignStd (π i)) = true then w π else 0) =
        if vote s = true then
          (3 : ℤ) ^ full.card *
            (-1 : ℤ) ^ ((Finset.univ : Finset (Fin t)).filter (fun i => s i = true)).card
        else 0 := by
      intro s
      have hcongr : ∀ π ∈ (box k).filter (fun π => (fun i => oddSignStd (π i)) = s),
          (if vote (fun i => oddSignStd (π i)) = true then w π else 0) =
          (if vote s = true then
            (-1 : ℤ) ^ ((Finset.univ : Finset (Fin t)).filter (fun i => s i = true)).card
          else 0) := by
        intro π hπ
        have hs : (fun i => oddSignStd (π i)) = s := (Finset.mem_filter.mp hπ).2
        have hs' : ∀ i, oddSignStd (π i) = s i := congrFun hs
        rw [hw_eq, hs]
        simp_rw [hs']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
      have hset : (box k).filter (fun π => (fun i => oddSignStd (π i)) = s) =
          Fintype.piFinset (fun i => (coordBox k i).filter (fun σ => oddSignStd σ = s i)) := by
        ext π
        dsimp only [box]
        rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
        constructor
        · rintro ⟨h1, h2⟩ i
          exact Finset.mem_filter.mpr ⟨h1 i, congrFun h2 i⟩
        · intro h
          exact ⟨fun i => (Finset.mem_filter.mp (h i)).1,
                 funext fun i => (Finset.mem_filter.mp (h i)).2⟩
      have hcard_fib : ((box k).filter (fun π => (fun i => oddSignStd (π i)) = s)).card =
          3 ^ full.card := by
        rw [hset, Fintype.card_piFinset]
        have hcf : ∀ i : Fin t,
            ((coordBox k i).filter (fun σ => oddSignStd σ = s i)).card =
              if i ∈ full then 3 else 1 := by
          intro i
          simp only [coordBox]
          split_ifs with hf
          · exact card_filter_oddSign (s i)
          · have hflt : ({pick i false (k ⟨i, hf⟩), pick i true (k ⟨i, hf⟩)} : Finset _).filter
                (fun σ => oddSignStd σ = s i) = {pick i (s i) (k ⟨i, hf⟩)} := by
              ext σ
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              cases hsi : s i
              · constructor
                · rintro ⟨rfl | rfl, hs⟩
                  · rfl
                  · exfalso; rw [hpick_sign i true (k ⟨i, hf⟩)] at hs; cases hs
                · rintro rfl; exact ⟨Or.inl rfl, hpick_sign i false _⟩
              · constructor
                · rintro ⟨rfl | rfl, hs⟩
                  · exfalso; rw [hpick_sign i false (k ⟨i, hf⟩)] at hs; exact Bool.false_ne_true hs
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, hpick_sign i true _⟩
            rw [hflt, Finset.card_singleton]
        simp_rw [hcf]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2
        ext i
        simp
      rw [hcard_fib, nsmul_eq_mul]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hleaf_dvd : ∀ (k : K) (a : Fin d → Bool),
      (2 : ℤ) ^ (t + full.card - d) ∣
        ∑ π ∈ (box k).filter (fun π => runTree ask read π = a), w π := by
    intro k a
    by_cases hd : d ≤ t + full.card
    · have h2d_ne : (2 : ℤ) ^ d ≠ 0 := by positivity
      rw [← Int.mul_dvd_mul_iff_left h2d_ne, ← pow_add, Nat.add_sub_of_le hd]
      have hmul : (2 : ℤ) ^ d *
          (∑ π ∈ (box k).filter (fun π => runTree ask read π = a), w π) =
          ∑ π ∈ box k, w π *
            (if a = runTree ask read π then (2 : ℤ) ^ d else 0) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun π _ => ?_
        by_cases h : runTree ask read π = a
        · simp [h]
          ring
        · have h' : a ≠ runTree ask read π := Ne.symm h
          simp [h, h']
      rw [hmul]
      have hind : ∀ π : S,
          (if a = runTree ask read π then (2 : ℤ) ^ d else 0) =
          ∑ J ∈ (Finset.univ : Finset (Fin d)).powerset,
            (∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
              ∏ i : Fin t, (-1 : ℤ) ^ (∑ j ∈ J,
                (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                  (fun p => (i, p) ∈ ask j (past a j))).filter
                  (fun p => π i p.1 = p.2)).card) := by
        intro π
        have hbi : (if a = runTree ask read π then (2 : ℤ) ^ d else 0) =
            ∏ j : Fin d, (1 + (if a j then (-1 : ℤ) else 1) *
              (if read (ask j (past a j)) π then (-1 : ℤ) else 1)) := by
          by_cases h : a = runTree ask read π
          · simp only [h, ↓reduceIte]
            have hfac : ∀ j : Fin d,
                (1 : ℤ) + (if runTree ask read π j then (-1 : ℤ) else 1) *
                  (if read (ask j (past (runTree ask read π) j)) π then (-1 : ℤ) else 1) = 2 := by
              intro j
              have hspec := runTree_spec ask read π j
              rw [hspec]
              cases read (ask j (past (runTree ask read π) j)) π <;> norm_num
            simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          · simp only [h, ↓reduceIte]
            have hex : ∃ j : Fin d, a j ≠ read (ask j (past a j)) π := by
              by_contra hall
              push Not at hall
              exact h (runTree_unique ask read π a hall)
            rcases hex with ⟨j, hj⟩
            symm
            apply Finset.prod_eq_zero (Finset.mem_univ j)
            cases ha : a j <;> cases hr : read (ask j (past a j)) π <;> simp_all
        rw [hbi, prod_one_add_eq_sum_powerset]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        have hread : ∀ j ∈ J,
            (if read (ask j (past a j)) π then (-1 : ℤ) else 1) =
              ∏ i : Fin t, (-1 : ℤ) ^
                (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                  (fun p => (i, p) ∈ ask j (past a j))).filter
                  (fun p => π i p.1 = p.2)).card := by
          intro j _
          have hr : (if read (ask j (past a j)) π then (-1 : ℤ) else 1) =
              (-1 : ℤ) ^ (((ask j (past a j)).filter (fun e => π e.1 e.2.1 = e.2.2)).card) := by
            exact ite_decide_mod_two _
          rw [hr, card_filter_slice_sum, Finset.prod_pow_eq_pow_sum]
        rw [Finset.prod_congr rfl hread, Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]
      simp_rw [hind, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.dvd_sum
      intro J _
      have hfactor :
          (∑ π ∈ box k, w π * ((∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
            ∏ i : Fin t, (-1 : ℤ) ^ (∑ j ∈ J,
              (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                (fun p => (i, p) ∈ ask j (past a j))).filter
                (fun p => π i p.1 = p.2)).card))) =
          (∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
            ∏ i : Fin t, ∑ σ ∈ coordBox k i,
              (if oddSignStd σ = true then (-1 : ℤ) else 1) *
                (-1 : ℤ) ^ (∑ j ∈ J,
                  (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                    (fun p => (i, p) ∈ ask j (past a j))).filter
                    (fun p => σ p.1 = p.2)).card) := by
        have hpull : ∀ π ∈ box k,
            w π * ((∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
              ∏ i : Fin t, (-1 : ℤ) ^ (∑ j ∈ J,
                (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                  (fun p => (i, p) ∈ ask j (past a j))).filter
                  (fun p => π i p.1 = p.2)).card)) =
            (∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
              ∏ i : Fin t,
                (if oddSignStd (π i) = true then (-1 : ℤ) else 1) *
                  (-1 : ℤ) ^ (∑ j ∈ J,
                    (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                      (fun p => (i, p) ∈ ask j (past a j))).filter
                      (fun p => π i p.1 = p.2)).card) := by
          intro π _
          rw [Finset.prod_mul_distrib]
          simp only [w]
          ring
        rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
        congr 1
        symm
        exact Finset.prod_univ_sum (t := coordBox k) (f := fun i σ =>
          (if oddSignStd σ = true then (-1 : ℤ) else 1) *
            (-1 : ℤ) ^ (∑ j ∈ J,
              (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                (fun p => (i, p) ∈ ask j (past a j))).filter
                (fun p => σ p.1 = p.2)).card))
      rw [hfactor]
      apply dvd_mul_of_dvd_right
      have hpow : (2 : ℤ) ^ (t + full.card) =
          ∏ i : Fin t, if i ∈ full then (4 : ℤ) else 2 := by
        have h1 : ∀ i : Fin t, (if i ∈ full then (4 : ℤ) else 2) =
            (2 : ℤ) ^ (if i ∈ full then 2 else 1) := by
          intro i; split_ifs <;> norm_num
        simp_rw [h1, Finset.prod_pow_eq_pow_sum]
        congr 1
        have hsum : ∑ i : Fin t, (if i ∈ full then 2 else 1) =
            ∑ i : Fin t, ((if i ∈ full then 1 else 0) + 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> omega
        rw [hsum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        have hflt : (Finset.univ.filter (fun i : Fin t => i ∈ full)) = full := by
          ext i; simp
        rw [hflt]
        simp only [Nat.cast_id]
        omega
      rw [hpow]
      apply prod_dvd_prod_of_dvd
      intro i _
      simp only [coordBox]
      split_ifs with hf
      · exact four_dvd_full_coord_sum J
          (fun j => (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => (i, p) ∈ ask j (past a j)))
      · rw [Finset.sum_pair (hpick_ne i _ _)]
        rw [hpick_sign i false _, hpick_sign i true _]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
        simpa [sub_eq_add_neg] using two_dvd_neg_one_pow_sub _ _
    · have hzero : t + full.card - d = 0 := by omega
      rw [hzero, pow_zero]
      exact one_dvd _
  have hbox_bound : ∀ k : K, ∃ z : ℤ,
      ((3 : ℤ) ^ full.card * alt - (2 : ℤ) ^ (t + full.card - d) * z).natAbs ≤
        ((box k).filter (fun π =>
          out (runTree ask read π) ≠ vote (fun i => oddSignStd (π i)))).card := by
    intro k
    have hdiv_out : (2 : ℤ) ^ (t + full.card - d) ∣
        ∑ π ∈ box k, if out (runTree ask read π) = true then w π else 0 := by
      have hfib : (∑ π ∈ box k,
            if out (runTree ask read π) = true then w π else 0) =
          ∑ a : Fin d → Bool,
            ∑ π ∈ (box k).filter (fun π => runTree ask read π = a),
              if out (runTree ask read π) = true then w π else 0 := by
        symm
        exact Finset.sum_fiberwise (box k) (runTree ask read) _
      rw [hfib]
      apply Finset.dvd_sum
      intro a _
      by_cases hoa : out a = true
      · have hcongr : ∀ π ∈ (box k).filter (fun π => runTree ask read π = a),
            (if out (runTree ask read π) = true then w π else 0) = w π := by
          intro π hπ
          rw [(Finset.mem_filter.mp hπ).2]
          simp [hoa]
        rw [Finset.sum_congr rfl hcongr]
        exact hleaf_dvd k a
      · have hcongr : ∀ π ∈ (box k).filter (fun π => runTree ask read π = a),
            (if out (runTree ask read π) = true then w π else 0) = 0 := by
          intro π hπ
          rw [(Finset.mem_filter.mp hπ).2]
          simp [hoa]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const_zero]
        exact dvd_zero _
    rcases hdiv_out with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← hvote_sum k, ← hz]
    exact natAbs_sum_le_card_filter (box k) w
      (fun π => vote (fun i => oddSignStd (π i)))
      (fun π => out (runTree ask read π))
      (fun π _ => hw_abs π)
  let boxErr : K → ℕ := fun k =>
    ((box k).filter (fun π =>
      out (runTree ask read π) ≠ vote (fun i => oddSignStd (π i)))).card
  obtain ⟨k0, hk0⟩ := exists_min_le_sum boxErr
  obtain ⟨z0, hz0⟩ := hbox_bound k0
  refine ⟨z0, ?_⟩
  have hsum_le : (∑ k : K, boxErr k) ≤ errors := by
    have hdisj_err : ((Finset.univ : Finset K) : Set K).PairwiseDisjoint (fun k =>
        (box k).filter (fun π =>
          out (runTree ask read π) ≠ vote (fun i => oddSignStd (π i)))) := by
      intro k1 _ k2 _ hne
      exact Finset.disjoint_filter_filter (hbox_disj k1 k2 hne)
    rw [← Finset.card_biUnion hdisj_err]
    apply Finset.card_le_card
    intro π hπ
    rcases Finset.mem_biUnion.mp hπ with ⟨k, _, hkπ⟩
    rcases Finset.mem_filter.mp hkπ with ⟨hπbox, hneq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hbox_legal k π hπbox, runTree ask read π,
            fun i => runTree_spec ask read π i, hneq⟩
  calc
    copies * ((3 : ℤ) ^ full.card * alt - (2 : ℤ) ^ (t + full.card - d) * z0).natAbs
        ≤ copies * boxErr k0 := Nat.mul_le_mul_left copies hz0
    _ = Fintype.card K * boxErr k0 := by rw [hcardK]
    _ ≤ ∑ k : K, boxErr k := hk0
    _ ≤ errors := hsum_le

end PEqualNP.Outside.L_pcx_600_aux.AdaptiveLower

namespace PEqualNP.Outside.L_pcx_600_aux
namespace AdaptiveLower

private def wt {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => s i = true)).card

private def vote {n : ℕ} (s : Fin n → Bool) : Bool := decide (wt s % 2 = 1)

private lemma wt_cons {n : ℕ} (b : Bool) (s : Fin n → Bool) :
    wt (Fin.cons b s) = (if b then 1 else 0) + wt s := by
  simp only [wt, Finset.card_filter, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ]

private lemma sign_eq_odd (σ : Equiv.Perm (Fin 3)) :
    (Equiv.Perm.sign σ : ℤ) = if oddSignStd σ = true then -1 else 1 := by
  rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    simp [oddSignStd, evenPerm_sign, oddPerm_sign]

private lemma label_vote {t : ℕ} (π : Boards t) :
    lab π = vote (fun i => oddSignStd (π i)) := by
  have hprod : (∏ i, (Equiv.Perm.sign (π i) : ℤ)) =
      (-1 : ℤ) ^ wt (fun i => oddSignStd (π i)) := by
    simp_rw [sign_eq_odd]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  unfold lab vote
  rw [hprod, neg_one_pow_eq_ite_mod]
  by_cases h : wt (fun i => oddSignStd (π i)) % 2 = 1 <;> simp [h]

private lemma alt_value (n : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin (n+1) → Bool)).filter
      (fun s => vote s = true), (-1 : ℤ) ^ wt s) = -(2 : ℤ)^n := by
  rw [Finset.sum_filter,
    ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  change (∑ s : Fin n → Bool,
    ((if vote (Fin.cons true s) = true then (-1 : ℤ)^wt (Fin.cons true s) else 0) +
    (if vote (Fin.cons false s) = true then (-1 : ℤ)^wt (Fin.cons false s) else 0))) = _
  have hterm : ∀ s : Fin n → Bool,
      (if vote (Fin.cons true s) = true then (-1 : ℤ)^wt (Fin.cons true s) else 0) +
      (if vote (Fin.cons false s) = true then (-1 : ℤ)^wt (Fin.cons false s) else 0) = -1 := by
    intro s
    have hm : wt s % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show wt s % 2 = 0 ∨ wt s % 2 = 1 by omega) with h | h
    · have h' : (1 + wt s) % 2 = 1 := by omega
      simp [vote, wt_cons, h, h', neg_one_pow_eq_ite_mod]
    · have h' : (1 + wt s) % 2 = 0 := by omega
      simp [vote, wt_cons, h, h', neg_one_pow_eq_ite_mod]
  simp_rw [hterm]
  simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

private lemma error_zero {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Query t)
    (out : (Fin d → Bool) → Bool)
    (h : ∀ (π : Boards t) (a : Fin d → Bool),
      (∀ i, a i = rd (ask i (past a i)) π) → out a = lab π) :
    ((Finset.univ : Finset (Boards t)).filter (fun π =>
      (∀ i, ∀ r : Fin 3, (r, π i r) ∈ (Finset.univ : Finset (Fin 3 × Fin 3))) ∧
      ∃ a : Fin d → Bool, (∀ i, a i = rd (ask i (past a i)) π) ∧
        out a ≠ vote (fun i => oddSignStd (π i)))).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨_, a, ha, hne⟩
  exact hne ((h π a ha).trans (label_vote π))

end AdaptiveLower

lemma adapt_lower {t d : ℕ} : Adapt t d → (if t = 0 then 0 else t+1) ≤ d := by
  classical
  intro hadapt
  by_cases ht : t = 0
  · simp [ht]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  rcases hadapt with ⟨ask, out, hout⟩
  obtain ⟨z, hz⟩ := AdaptiveLower.main_proof (n+1) d
    (fun _ => Finset.univ) (@AdaptiveLower.vote (n+1)) ask out
  dsimp only at hz
  have herr := AdaptiveLower.error_zero ask out hout
  simp only [Finset.filter_true, Finset.sdiff_self, Finset.prod_empty, one_mul,
    Finset.card_univ, Fintype.card_fin] at hz
  change ((3 : ℤ)^(n+1) *
    (∑ s ∈ (Finset.univ : Finset (Fin (n+1) → Bool)).filter
      (fun s => AdaptiveLower.vote s = true), (-1 : ℤ)^AdaptiveLower.wt s) -
      (2 : ℤ)^((n+1)+(n+1)-d)*z).natAbs ≤ _ at hz
  unfold rd past at herr
  have herr' : ((Finset.univ : Finset (Boards (n+1))).filter (fun π =>
      (∀ i, ∀ r : Fin 3, (r, π i r) ∈ (Finset.univ : Finset (Fin 3 × Fin 3))) ∧
      ∃ a : Fin d → Bool, (∀ i, a i =
        decide (((ask i (fun j => a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)).filter
          (fun e => π e.1 e.2.1 = e.2.2)).card % 2 = 1)) ∧
        out a ≠ AdaptiveLower.vote (fun i => AdaptiveLower.oddSignStd (π i)))).card = 0 := by
    convert herr using 1 <;> congr! 20
  rw [AdaptiveLower.alt_value] at hz
  have hz' : ((3 : ℤ)^(n+1) * -(2 : ℤ)^n -
      (2 : ℤ)^((n+1)+(n+1)-d)*z).natAbs ≤ 0 := by
    convert hz using 1
    · symm
      convert herr' using 1 <;> congr! 20 <;> congr 1 <;> ext e <;> simp
  have heq : (3 : ℤ)^(n+1) * -(2 : ℤ)^n =
      (2 : ℤ)^((n+1)+(n+1)-d)*z := by
    have hh := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hz')
    exact sub_eq_zero.mp hh
  have hd : n+2 ≤ d := by
    by_contra hnot
    have hexp : n+1 ≤ (n+1)+(n+1)-d := by omega
    have hdiv : (2 : ℤ)^(n+1) ∣ (3 : ℤ)^(n+1) * -(2 : ℤ)^n := by
      rw [heq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hexp) _
    have hdiv' : (2 : ℤ)^n * 2 ∣ (2 : ℤ)^n * (-(3 : ℤ)^(n+1)) := by
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hdiv
    have htwo : (2 : ℤ) ∣ -(3 : ℤ)^(n+1) :=
      (Int.mul_dvd_mul_iff_left (by positivity : (2 : ℤ)^n ≠ 0)).mp hdiv'
    have hodd : ¬ (2 : ℤ) ∣ (3 : ℤ)^(n+1) := by
      exact_mod_cast (show ¬ (2 : ℕ) ∣ 3^(n+1) by
        intro hpow
        have hthree := Nat.prime_two.dvd_of_dvd_pow hpow
        norm_num at hthree)
    exact hodd (dvd_neg.mp htwo)
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  omega

end PEqualNP.Outside.L_pcx_600_aux

theorem PEqualNP.Outside.L_pcx_600 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (t d : ℕ),
  let E := Fin t × (Fin 3 × Fin 3)
  let S := Fin t → Equiv.Perm (Fin 3)
  let read := fun (M : Finset E) (π : S) =>
    decide (((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card % 2) = 1)
  let label := fun (π : S) =>
    decide (((∏ i, (Equiv.Perm.sign (π i) : ℤ)) : ℤ) = -1)
  let past := fun (a : Fin d → Bool) (i : Fin d) (j : Fin i.val) =>
    a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
  let adapt := ∃ (ask : (i : Fin d) → (Fin i.val → Bool) → Finset E)
    (out : (Fin d → Bool) → Bool), ∀ (π : S) (a : Fin d → Bool),
    (∀ i, a i = read (ask i (past a i)) π) → out a = label π
  let fixed := ∃ (M : Fin d → Finset E) (f : (Fin d → Bool) → Bool),
    ∀ π : S, f (fun i => read (M i) π) = label π
  (fixed ↔ 2*t ≤ d) ∧ (adapt ↔ (if t = 0 then 0 else t+1) ≤ d) ∧
    ∃ (M : Fin t → Finset E) (N : (Fin t → Bool) → Finset E)
      (c : (Fin t → Bool) → Bool), ∀ π : S,
      let a := fun i => read (M i) π
      label π = xor (c a) (read (N a) π)) := by
  dsimp only
  intro t d
  have hfixed : PEqualNP.Outside.L_pcx_600_aux.Fixed t d ↔ 2*t ≤ d :=
    ⟨PEqualNP.Outside.L_pcx_600_aux.fixed_lower,
      PEqualNP.Outside.L_pcx_600_aux.Upper.fixed_upper⟩
  have hadapt : PEqualNP.Outside.L_pcx_600_aux.Adapt t d ↔
      (if t = 0 then 0 else t+1) ≤ d :=
    ⟨PEqualNP.Outside.L_pcx_600_aux.adapt_lower,
      PEqualNP.Outside.L_pcx_600_aux.Upper.adapt_upper⟩
  have hfinal := PEqualNP.Outside.L_pcx_600_aux.Upper.final_witness t
  unfold PEqualNP.Outside.L_pcx_600_aux.Fixed
    PEqualNP.Outside.L_pcx_600_aux.Adapt PEqualNP.Outside.L_pcx_600_aux.rd
    PEqualNP.Outside.L_pcx_600_aux.lab PEqualNP.Outside.L_pcx_600_aux.past at *
  convert And.intro hfixed (And.intro hadapt hfinal) using 1 <;>
    congr! 20 <;> congr 1 <;> ext e <;> simp
