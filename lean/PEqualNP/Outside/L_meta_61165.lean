import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61165_aux

open Finset MvPolynomial

lemma card_tail_powerset (b i : Nat) :
    (Finset.univ.filter (fun R : Finset (Fin b) => ∀ x ∈ R, i ≤ x.val)).card = 2 ^ (b - i) := by
  let T : Finset (Fin b) := Finset.univ.filter (fun x : Fin b => i ≤ x.val)
  have h1 : Finset.univ.filter (fun R : Finset (Fin b) => ∀ x ∈ R, i ≤ x.val) = T.powerset := by
    ext R; simp [T, Finset.subset_iff]
  rw [h1, Finset.card_powerset]
  congr 1
  have hT : T = Finset.univ.filter (fun x : Fin b => ¬ x.val < i) := by ext x; simp [T]
  have hcomp : (Finset.univ.filter (fun x : Fin b => x.val < i)).card = min i b := by
    let f : Fin (min i b) ↪ Fin b :=
      ⟨fun x => ⟨x.val, by omega⟩, fun x y h => by ext; simpa using congrArg Fin.val h⟩
    have himg : Finset.univ.filter (fun x : Fin b => x.val < i) = Finset.univ.map f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
      constructor
      · intro hx; exact ⟨⟨x.val, by omega⟩, by ext; rfl⟩
      · rintro ⟨y, rfl⟩; exact y.isLt.trans_le (Nat.min_le_left _ _)
    rw [himg, Finset.card_map, Finset.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b))) (p := fun x => x.val < i)
  rw [Finset.card_fin] at hsum
  rw [hT]; omega

lemma card_le_powerset (b i : Nat) :
    (Finset.univ.filter (fun C : Finset (Fin b) => C.card ≤ i)).card =
      ∑ k ∈ Finset.range (i + 1), Nat.choose b k := by
  have h : Finset.univ.filter (fun C : Finset (Fin b) => C.card ≤ i) =
      (Finset.range (i + 1)).biUnion (fun k => (Finset.univ : Finset (Fin b)).powersetCard k) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hC; exact ⟨C.card, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [h, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_fin]
  · intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun C hCx hCy => by
      simp only [Finset.mem_powersetCard] at hCx hCy
      exact hxy (hCx.2.symm.trans hCy.2)

def validPairs (b i : Nat) : Finset (Finset (Fin b) × Finset (Fin b)) :=
  (Finset.univ.filter (fun R : Finset (Fin b) => ∀ x ∈ R, i ≤ x.val)) ×ˢ
  (Finset.univ.filter (fun C : Finset (Fin b) => C.card ≤ i))

lemma sum_validPairs_le (b : Nat) :
    ∑ i ∈ Finset.range (b + 1), (validPairs b i).card ≤ 2 * 3 ^ b := by
  simp only [validPairs, Finset.card_product, card_tail_powerset, card_le_powerset]
  have hrewrite :
      ∑ i ∈ Finset.range (b + 1), 2 ^ (b - i) * ∑ k ∈ Finset.range (i + 1), Nat.choose b k =
      ∑ i ∈ Finset.range (b + 1), ∑ k ∈ Finset.range (b + 1),
        (if k ≤ i then 2 ^ (b - i) * Nat.choose b k else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => rfl
    ext k; simp only [Finset.mem_range, Finset.mem_filter] at hi ⊢; omega
  rw [hrewrite, Finset.sum_comm]
  have hbound : ∀ k ∈ Finset.range (b + 1),
      (∑ i ∈ Finset.range (b + 1), if k ≤ i then 2 ^ (b - i) * Nat.choose b k else 0) ≤
        2 * (Nat.choose b k * 2 ^ (b - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hsplit : (∑ i ∈ Finset.range (b + 1), if k ≤ i then 2 ^ (b - i) * Nat.choose b k else 0) =
        Nat.choose b k * ∑ i ∈ (Finset.range (b + 1)).filter (fun i => k ≤ i), 2 ^ (b - i) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
    rw [hsplit]
    have hgeom : (∑ i ∈ (Finset.range (b + 1)).filter (fun i => k ≤ i), 2 ^ (b - i)) ≤ 2 * 2 ^ (b - k) := by
      let f : Nat → Nat := fun t => b - t
      have hbij : (Finset.range (b + 1)).filter (fun i => k ≤ i) =
          (Finset.range (b - k + 1)).image f := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, f]
        constructor
        · intro hi; exact ⟨b - i, by omega, by omega⟩
        · rintro ⟨t, ht, rfl⟩; omega
      rw [hbij, Finset.sum_image]
      · have hsimp : ∑ t ∈ Finset.range (b - k + 1), 2 ^ (b - f t) =
            ∑ t ∈ Finset.range (b - k + 1), 2 ^ t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht
          simp only [f]; congr 1; omega
        rw [hsimp]
        clear hsimp hbij f
        induction (b - k) with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_range] at hx hy
        simp only [f] at hxy; omega
    calc Nat.choose b k * ∑ i ∈ (Finset.range (b + 1)).filter (fun i => k ≤ i), 2 ^ (b - i)
        ≤ Nat.choose b k * (2 * 2 ^ (b - k)) := Nat.mul_le_mul_left _ hgeom
      _ = 2 * (Nat.choose b k * 2 ^ (b - k)) := by ring
  have hpow : ∑ k ∈ Finset.range (b + 1), 1 ^ k * 2 ^ (b - k) * Nat.choose b k = (1 + 2) ^ b := by
    have h := add_pow (1 : Nat) 2 b
    simpa using h.symm
  calc ∑ k ∈ Finset.range (b + 1), ∑ i ∈ Finset.range (b + 1),
        (if k ≤ i then 2 ^ (b - i) * Nat.choose b k else 0)
      ≤ ∑ k ∈ Finset.range (b + 1), 2 * (Nat.choose b k * 2 ^ (b - k)) := Finset.sum_le_sum hbound
    _ = 2 * ∑ k ∈ Finset.range (b + 1), 1 ^ k * 2 ^ (b - k) * Nat.choose b k := by
        rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    _ = 2 * (1 + 2) ^ b := by rw [hpow]
    _ = 2 * 3 ^ b := by norm_num

lemma pderiv_bind1_chain {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ Nat) (z : τ) (P : MvPolynomial σ Nat) :
    MvPolynomial.pderiv z (MvPolynomial.bind₁ f P) =
      ∑ u : σ, MvPolynomial.bind₁ f (MvPolynomial.pderiv u P) * MvPolynomial.pderiv z (f u) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p v hp =>
    simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.pderiv_mul, hp]
    have h1 : ∀ u : σ,
        MvPolynomial.bind₁ f (MvPolynomial.pderiv u p * MvPolynomial.X v + p * MvPolynomial.pderiv u (MvPolynomial.X v)) *
          MvPolynomial.pderiv z (f u) =
        MvPolynomial.bind₁ f (MvPolynomial.pderiv u p) * MvPolynomial.pderiv z (f u) * f v +
          (if u = v then MvPolynomial.bind₁ f p * MvPolynomial.pderiv z (f v) else 0) := by
      intro u
      rw [map_add, map_mul, map_mul, MvPolynomial.bind₁_X_right]
      by_cases huv : u = v
      · subst huv
        simp only [MvPolynomial.pderiv_X_self, map_one, mul_one, ite_true]
        ring
      · have hne : v ≠ u := Ne.symm huv
        simp only [MvPolynomial.pderiv_X_of_ne hne, map_zero, mul_zero, add_zero, huv, ite_false]
        ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
    simp

abbrev Gate := Bool × Nat × Nat

def slotOf (m b : Nat) (z : Fin (m + b) × Fin (m + b)) : Nat :=
  2 + z.1.val * (m + b) + z.2.val

def baseOf (m b : Nat) : Nat := 2 + (m + b) ^ 2

def GoodWire (m b u : Nat) : Prop :=
  u < baseOf m b → u = 0 ∨ u = 1 ∨ ∃ z : Fin (m + b) × Fin (m + b), u = slotOf m b z

lemma goodWire_zero (m b : Nat) : GoodWire m b 0 := fun _ => Or.inl rfl

lemma goodWire_one (m b : Nat) : GoodWire m b 1 := fun _ => Or.inr (Or.inl rfl)

lemma goodWire_slot (m b : Nat) (z : Fin (m + b) × Fin (m + b)) : GoodWire m b (slotOf m b z) :=
  fun _ => Or.inr (Or.inr ⟨z, rfl⟩)

lemma goodWire_ge (m b u : Nat) (hu : baseOf m b ≤ u) : GoodWire m b u :=
  fun h => False.elim (Nat.not_lt_of_le hu h)

lemma slotOf_lt_base (m b : Nat) (z : Fin (m + b) × Fin (m + b)) :
    slotOf m b z < baseOf m b := by
  dsimp only [slotOf, baseOf]
  have h1 : z.1.val < m + b := z.1.isLt
  have h2 : z.2.val < m + b := z.2.isLt
  have hpos : 0 < m + b := Nat.zero_lt_of_lt h1
  have hmul : z.1.val * (m + b) + z.2.val ≤ (m + b - 1) * (m + b) + (m + b - 1) := by
    have : z.1.val ≤ m + b - 1 := by omega
    have : z.2.val ≤ m + b - 1 := by omega
    nlinarith
  have hsq : (m + b - 1) * (m + b) + (m + b - 1) + 1 = (m + b) ^ 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hk]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  omega

lemma slotOf_inj (m b : Nat) {z1 z2 : Fin (m + b) × Fin (m + b)}
    (h : slotOf m b z1 = slotOf m b z2) : z1 = z2 := by
  dsimp only [slotOf] at h
  have hmod1 : z1.2.val < m + b := z1.2.isLt
  have hmod2 : z2.2.val < m + b := z2.2.isLt
  have heq : (m + b) * z1.1.val + z1.2.val = (m + b) * z2.1.val + z2.2.val := by
    nlinarith
  have hd : ((m + b) * z1.1.val + z1.2.val) / (m + b) = ((m + b) * z2.1.val + z2.2.val) / (m + b) :=
    congrArg (· / (m + b)) heq
  have hm : ((m + b) * z1.1.val + z1.2.val) % (m + b) = ((m + b) * z2.1.val + z2.2.val) % (m + b) :=
    congrArg (· % (m + b)) heq
  have hpos : 0 < m + b := Nat.zero_lt_of_lt hmod1
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt hmod1, Nat.div_eq_of_lt hmod2] at hd
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod1, Nat.mod_eq_of_lt hmod2] at hm
  ext <;> omega

lemma slotOf_ne_zero (m b : Nat) (z : Fin (m + b) × Fin (m + b)) : slotOf m b z ≠ 0 := by
  dsimp only [slotOf]; omega

lemma slotOf_ne_one (m b : Nat) (z : Fin (m + b) × Fin (m + b)) : slotOf m b z ≠ 1 := by
  dsimp only [slotOf]; omega

def Valid (m b : Nat) : List Gate → Prop
  | [] => True
  | g :: rest =>
      g.2.1 < baseOf m b + rest.length ∧ g.2.2 < baseOf m b + rest.length ∧
      GoodWire m b g.2.1 ∧ GoodWire m b g.2.2 ∧ Valid m b rest

def evalRev {R : Type} [Add R] [Mul R] (base : Nat) (init : Nat → R) : List Gate → (Nat → R)
  | [] => init
  | g :: rest =>
      let a := evalRev base init rest
      let idx := base + rest.length
      fun u => if u = idx then (if g.1 then a g.2.1 * a g.2.2 else a g.2.1 + a g.2.2) else a u

def IsExt (s s' : List Gate) : Prop := ∃ pref, s' = pref ++ s

lemma isExt_refl (s : List Gate) : IsExt s s := ⟨[], rfl⟩

lemma isExt_trans {s1 s2 s3 : List Gate} (h12 : IsExt s1 s2) (h23 : IsExt s2 s3) : IsExt s1 s3 := by
  rcases h12 with ⟨p1, rfl⟩
  rcases h23 with ⟨p2, rfl⟩
  exact ⟨p2 ++ p1, by simp [List.append_assoc]⟩

lemma isExt_length_le {s s' : List Gate} (h : IsExt s s') : s.length ≤ s'.length := by
  rcases h with ⟨p, rfl⟩
  simp

lemma valid_of_isExt {m b : Nat} {s s' : List Gate} (hext : IsExt s s') (hs' : Valid m b s') :
    Valid m b s := by
  rcases hext with ⟨pref, rfl⟩
  induction pref with
  | nil => exact hs'
  | cons _ _ ih => exact ih hs'.2.2.2.2

lemma evalRev_append_lt {R : Type} [Add R] [Mul R] (base : Nat) (init : Nat → R)
    (pref s : List Gate) {u : Nat} (hu : u < base + s.length) :
    evalRev base init (pref ++ s) u = evalRev base init s u := by
  induction pref with
  | nil => rfl
  | cons g rest ih =>
      simp only [List.cons_append, evalRev]
      have hne : u ≠ base + (rest ++ s).length := by simp; omega
      simp only [hne, ite_false]
      exact ih

lemma evalRev_ext_lt {R : Type} [Add R] [Mul R] (base : Nat) (init : Nat → R)
    {s s' : List Gate} (hext : IsExt s s') {u : Nat} (hu : u < base + s.length) :
    evalRev base init s' u = evalRev base init s u := by
  rcases hext with ⟨pref, rfl⟩
  exact evalRev_append_lt base init pref s hu

lemma evalRev_lt_base {R : Type} [Add R] [Mul R] (base : Nat) (init : Nat → R)
    (s : List Gate) {u : Nat} (hu : u < base) :
    evalRev base init s u = init u := by
  have h : s = s ++ [] := by simp
  rw [h]
  exact evalRev_append_lt base init s [] (by simpa using hu)

lemma evalRev_congr_init {R : Type} [Add R] [Mul R] (m b : Nat) (init1 init2 : Nat → R)
    (h0 : init1 0 = init2 0) (h1 : init1 1 = init2 1)
    (hz : ∀ z : Fin (m + b) × Fin (m + b), init1 (slotOf m b z) = init2 (slotOf m b z))
    (s : List Gate) (hs : Valid m b s) {u : Nat} (hu : u < baseOf m b + s.length)
    (hgu : GoodWire m b u) :
    evalRev (baseOf m b) init1 s u = evalRev (baseOf m b) init2 s u := by
  induction s generalizing u with
  | nil =>
      simp only [List.length_nil, Nat.add_zero] at hu
      rcases hgu hu with rfl | rfl | ⟨z, rfl⟩
      · exact h0
      · exact h1
      · exact hz z
  | cons g rest ih =>
      rcases hs with ⟨hl, hr, hgl, hgr, hrest⟩
      simp only [evalRev]
      by_cases heq : u = baseOf m b + rest.length
      · subst heq
        simp only [ite_true]
        rw [ih hrest hl hgl, ih hrest hr hgr]
      · simp only [heq, ite_false]
        simp only [List.length_cons] at hu
        exact ih hrest (by omega) hgu

def pushGate (base : Nat) (isMul : Bool) (l r : Nat) (s : List Gate) : List Gate × Nat :=
  ((isMul, l, r) :: s, base + s.length)

lemma pushGate_spec (m b : Nat) (isMul : Bool) (l r : Nat) (s : List Gate)
    (hs : Valid m b s) (hl : l < baseOf m b + s.length) (hr : r < baseOf m b + s.length)
    (hgl : GoodWire m b l) (hgr : GoodWire m b r) :
    let res := pushGate (baseOf m b) isMul l r s
    IsExt s res.1 ∧ res.1.length = s.length + 1 ∧ Valid m b res.1 ∧
      res.2 < baseOf m b + res.1.length ∧ GoodWire m b res.2 ∧
      ∀ {R : Type} [Add R] [Mul R] (init : Nat → R),
        evalRev (baseOf m b) init res.1 res.2 =
          if isMul then evalRev (baseOf m b) init s l * evalRev (baseOf m b) init s r
          else evalRev (baseOf m b) init s l + evalRev (baseOf m b) init s r := by
  refine ⟨⟨[(isMul, l, r)], rfl⟩, rfl, ⟨hl, hr, hgl, hgr, hs⟩, by simp [pushGate],
    goodWire_ge m b _ (by simp [pushGate]), ?_⟩
  intro R _ _ init
  simp [pushGate, evalRev]

def sumWires (base : Nat) : List Nat → List Gate → List Gate × Nat
  | [], s => (s, 0)
  | [w], s => (s, w)
  | w :: rest, s =>
      let res1 := sumWires base rest s
      pushGate base false w res1.2 res1.1

lemma sumWires_spec (m b : Nat) (ws : List Nat) (s : List Gate)
    (hs : Valid m b s)
    (hws : ∀ w ∈ ws, w < baseOf m b + s.length ∧ GoodWire m b w) :
    let res := sumWires (baseOf m b) ws s
    IsExt s res.1 ∧ res.1.length ≤ s.length + ws.length ∧ Valid m b res.1 ∧
      res.2 < baseOf m b + res.1.length ∧ GoodWire m b res.2 ∧
      ∀ {R : Type} [AddCommMonoid R] [Mul R] (init : Nat → R), init 0 = 0 →
        evalRev (baseOf m b) init res.1 res.2 = (ws.map (evalRev (baseOf m b) init s)).sum := by
  have hb : 0 < baseOf m b := by dsimp only [baseOf]; omega
  induction ws generalizing s with
  | nil =>
      refine ⟨isExt_refl s, by simp [sumWires], hs, by simp [sumWires]; omega, goodWire_zero m b, ?_⟩
      intro R _ _ init h0
      simp [sumWires, evalRev_lt_base (baseOf m b) init s hb, h0]
  | cons w rest ih =>
      cases rest with
      | nil =>
          have hw := hws w (by simp)
          refine ⟨isExt_refl s, by simp [sumWires], hs, hw.1, hw.2, ?_⟩
          intro R _ _ init _
          simp [sumWires]
      | cons w2 rest2 =>
          have hw := hws w (by simp)
          have hrest : ∀ x ∈ (w2 :: rest2), x < baseOf m b + s.length ∧ GoodWire m b x :=
            fun x hx => hws x (by simp [hx])
          obtain ⟨hext1, hlen1, hval1, hout1, hgout1, heval1⟩ := ih s hs hrest
          have hw1 : w < baseOf m b + (sumWires (baseOf m b) (w2 :: rest2) s).1.length :=
            lt_of_lt_of_le hw.1 (Nat.add_le_add_left (isExt_length_le hext1) (baseOf m b))
          obtain ⟨hext2, hlen2, hval2, hout2, hgout2, heval2⟩ :=
            pushGate_spec m b false w (sumWires (baseOf m b) (w2 :: rest2) s).2
              (sumWires (baseOf m b) (w2 :: rest2) s).1 hval1 hw1 hout1 hw.2 hgout1
          refine ⟨isExt_trans hext1 hext2, ?_, hval2, hout2, hgout2, ?_⟩
          · dsimp only [sumWires] at hlen2 ⊢
            simp only [List.length_cons] at hlen1 ⊢
            omega
          · intro R _ _ init h0
            dsimp only [sumWires]
            rw [heval2 init]
            simp only [Bool.false_eq_true, ite_false]
            rw [evalRev_ext_lt (baseOf m b) init hext1 hw.1, heval1 init h0]
            simp

def buildTable {α : Type} [DecidableEq α] (xs : List α)
    (step : α → List Gate → List Gate × Nat)
    (s : List Gate) (f : α → Nat) : List Gate × (α → Nat) :=
  match xs with
  | [] => (s, f)
  | x :: rest =>
      let res1 := step x s
      buildTable rest step res1.1 (fun y => if y = x then res1.2 else f y)

lemma buildTable_spec {α : Type} [DecidableEq α] (m b : Nat) (xs : List α) (hnodup : xs.Nodup)
    (step : α → List Gate → List Gate × Nat)
    (B : Nat) (s0 s : List Gate) (f : α → Nat)
    (hext0 : IsExt s0 s) (hs : Valid m b s)
    (hstep : ∀ x ∈ xs, ∀ s', IsExt s0 s' → Valid m b s' →
      let res := step x s'
      IsExt s' res.1 ∧ res.1.length ≤ s'.length + B ∧ Valid m b res.1 ∧
        res.2 < baseOf m b + res.1.length ∧ GoodWire m b res.2) :
    let res := buildTable xs step s f
    IsExt s res.1 ∧ res.1.length ≤ s.length + xs.length * B ∧ Valid m b res.1 ∧
      (∀ x ∈ xs, res.2 x < baseOf m b + res.1.length ∧ GoodWire m b (res.2 x)) ∧
      (∀ y, y ∉ xs → res.2 y = f y) ∧
      (∀ x ∈ xs, ∃ s', IsExt s0 s' ∧ Valid m b s' ∧ IsExt (step x s').1 res.1 ∧ res.2 x = (step x s').2) := by
  induction xs generalizing s f with
  | nil =>
      refine ⟨isExt_refl s, by simp [buildTable], hs, fun _ h => by simp at h, fun _ _ => rfl,
        fun _ h => by simp at h⟩
  | cons x rest ih =>
      simp only [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hx_not, hrest_nodup⟩
      obtain ⟨hext1, hlen1, hval1, hw1, hgw1⟩ := hstep x (by simp) s hext0 hs
      have hstep_rest : ∀ y ∈ rest, ∀ s', IsExt s0 s' → Valid m b s' →
          let res := step y s'
          IsExt s' res.1 ∧ res.1.length ≤ s'.length + B ∧ Valid m b res.1 ∧
            res.2 < baseOf m b + res.1.length ∧ GoodWire m b res.2 :=
        fun y hy => hstep y (by simp [hy])
      obtain ⟨hext2, hlen2, hval2, hdom2, hmiss2, hrec2⟩ :=
        ih hrest_nodup (step x s).1 (fun y => if y = x then (step x s).2 else f y)
          (isExt_trans hext0 hext1) hval1 hstep_rest
      refine ⟨isExt_trans hext1 hext2, ?_, hval2, ?_, ?_, ?_⟩
      · dsimp only [buildTable] at hlen2 ⊢
        simp only [List.length_cons, Nat.succ_mul]
        omega
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · dsimp only [buildTable]
          rw [hmiss2 y hx_not]
          simp only [ite_true]
          exact ⟨lt_of_lt_of_le hw1 (Nat.add_le_add_left (isExt_length_le hext2) (baseOf m b)), hgw1⟩
        · exact hdom2 y hy
      · intro y hy
        simp only [List.mem_cons, not_or] at hy
        dsimp only [buildTable]
        rw [hmiss2 y hy.2]
        simp [hy.1]
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · dsimp only [buildTable]
          rw [hmiss2 y hx_not]
          simp only [ite_true]
          exact ⟨s, hext0, hs, hext2, rfl⟩
        · exact hrec2 y hy

lemma gateAt_bounds (m b : Nat) (rev : List Gate) (hval : Valid m b rev) :
    ∀ j : Fin rev.length,
      (rev.reverse[j]).2.1 < baseOf m b + j.val ∧ (rev.reverse[j]).2.2 < baseOf m b + j.val := by
  induction rev with
  | nil => intro j; exact Fin.elim0 j
  | cons g rest ih =>
      rcases hval with ⟨hl, hr, _, _, hrest⟩
      intro j
      simp only [List.length_cons] at j
      simp only [Fin.getElem_fin, List.reverse_cons]
      by_cases hj : j.val < rest.length
      · have hj' : j.val < rest.reverse.length := by simp [hj]
        rw [List.getElem_append_left hj']
        exact ih hrest ⟨j.val, hj⟩
      · have heq : j.val = rest.length := by omega
        have hlen : rest.reverse.length ≤ j.val := by simp [heq]
        rw [List.getElem_append_right hlen]
        have hzero : j.val - rest.reverse.length = 0 := by simp [heq]
        simp only [hzero, List.getElem_cons_zero]
        rw [heq]
        exact ⟨hl, hr⟩

lemma evalRev_gateAt {R : Type} [Add R] [Mul R] (m b : Nat) (init : Nat → R)
    (rev : List Gate) (hval : Valid m b rev) :
    ∀ j : Fin rev.length,
      evalRev (baseOf m b) init rev (baseOf m b + j.val) =
        if (rev.reverse[j]).1 then
          evalRev (baseOf m b) init rev (rev.reverse[j]).2.1 *
          evalRev (baseOf m b) init rev (rev.reverse[j]).2.2
        else
          evalRev (baseOf m b) init rev (rev.reverse[j]).2.1 +
          evalRev (baseOf m b) init rev (rev.reverse[j]).2.2 := by
  induction rev with
  | nil => intro j; exact Fin.elim0 j
  | cons g rest ih =>
      rcases hval with ⟨hl, hr, _, _, hrest⟩
      intro j
      simp only [List.length_cons] at j
      simp only [Fin.getElem_fin, List.reverse_cons]
      by_cases hj : j.val < rest.length
      · have hj' : j.val < rest.reverse.length := by simp [hj]
        have hb := gateAt_bounds m b rest hrest ⟨j.val, hj⟩
        simp only [Fin.getElem_fin] at hb
        have hl' : (rest.reverse[j.val]).2.1 < baseOf m b + rest.length := by
          have := hb.1; omega
        have hr' : (rest.reverse[j.val]).2.2 < baseOf m b + rest.length := by
          have := hb.2; omega
        have hext : IsExt rest (g :: rest) := ⟨[g], rfl⟩
        rw [List.getElem_append_left hj']
        rw [evalRev_ext_lt (baseOf m b) init hext (by omega)]
        rw [evalRev_ext_lt (baseOf m b) init hext hl']
        rw [evalRev_ext_lt (baseOf m b) init hext hr']
        exact ih hrest ⟨j.val, hj⟩
      · have heq : j.val = rest.length := by omega
        have hlen : rest.reverse.length ≤ j.val := by simp [heq]
        have hext : IsExt rest (g :: rest) := ⟨[g], rfl⟩
        rw [List.getElem_append_right hlen]
        have hzero : j.val - rest.reverse.length = 0 := by simp [heq]
        simp only [hzero, List.getElem_cons_zero]
        rw [evalRev_ext_lt (baseOf m b) init hext hl, evalRev_ext_lt (baseOf m b) init hext hr]
        simp only [heq, evalRev, ite_true]

lemma run_eq_evalRev (m b : Nat) (rev : List Gate) (hval : Valid m b rev) (a : Nat → Nat)
    (hrun : ∀ j : Fin rev.length,
      a (baseOf m b + j.val) =
        if (rev.reverse[j]).1 then a (rev.reverse[j]).2.1 * a (rev.reverse[j]).2.2
        else a (rev.reverse[j]).2.1 + a (rev.reverse[j]).2.2) :
    ∀ u, u < baseOf m b + rev.length → a u = evalRev (baseOf m b) a rev u := by
  induction rev with
  | nil =>
      intro u _
      rfl
  | cons g rest ih =>
      rcases hval with ⟨hl, hr, _, _, hrest⟩
      have hrun_rest : ∀ j : Fin rest.length,
          a (baseOf m b + j.val) =
            if (rest.reverse[j]).1 then a (rest.reverse[j]).2.1 * a (rest.reverse[j]).2.2
            else a (rest.reverse[j]).2.1 + a (rest.reverse[j]).2.2 := by
        intro j
        have hj' : j.val < rest.reverse.length := by simp
        have h := hrun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        simp only [Fin.getElem_fin, List.reverse_cons] at h
        rw [List.getElem_append_left hj'] at h
        exact h
      have ih' := ih hrest hrun_rest
      intro u hu
      simp only [List.length_cons] at hu
      by_cases heq : u = baseOf m b + rest.length
      · subst heq
        have h := hrun ⟨rest.length, by simp⟩
        simp only [Fin.getElem_fin, List.reverse_cons] at h
        have hlen : rest.reverse.length ≤ rest.length := by simp
        rw [List.getElem_append_right hlen] at h
        have hzero : rest.length - rest.reverse.length = 0 := by simp
        simp only [hzero, List.getElem_cons_zero] at h
        simp only [evalRev, ite_true]
        rw [h, ih' _ hl, ih' _ hr]
      · simp only [evalRev, heq, ite_false]
        exact ih' u (by omega)

def mkL (m b : Nat) (i : Fin b) : Fin (m + b) := ⟨i.val, by omega⟩
def mkR (m b : Nat) (r : Fin m) : Fin (m + b) := ⟨b + r.val, by omega⟩

def buildNumLoop (m b : Nat) : Nat → List Gate → List Gate × (Nat → Nat)
  | 0, s => (s, fun _ => 0)
  | t + 1, s =>
      let res1 := buildNumLoop m b t s
      let res2 := pushGate (baseOf m b) false (res1.2 t) 1 res1.1
      (res2.1, fun k => if k = t + 1 then res2.2 else res1.2 k)

lemma buildNumLoop_spec (m b n : Nat) (s : List Gate) (hs : Valid m b s) :
    let res := buildNumLoop m b n s
    IsExt s res.1 ∧ res.1.length ≤ s.length + n ∧ Valid m b res.1 ∧
      (∀ t ≤ n, res.2 t < baseOf m b + res.1.length ∧ GoodWire m b (res.2 t)) ∧
      (∀ {R : Type} [Semiring R] (init : Nat → R), init 0 = 0 → init 1 = 1 →
        ∀ t ≤ n, evalRev (baseOf m b) init res.1 (res.2 t) = (t : R)) := by
  have hb : 0 < baseOf m b := by dsimp only [baseOf]; omega
  have hb1 : 1 < baseOf m b := by dsimp only [baseOf]; omega
  induction n generalizing s with
  | zero =>
      refine ⟨isExt_refl s, by simp [buildNumLoop], hs, ?_, ?_⟩
      · intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        exact ⟨by simp [buildNumLoop]; omega, goodWire_zero m b⟩
      · intro R _ init h0 _ t ht
        have ht0 : t = 0 := by omega
        subst ht0
        simp [buildNumLoop, evalRev_lt_base (baseOf m b) init s hb, h0]
  | succ n ih =>
      obtain ⟨hext1, hlen1, hval1, hdom1, heval1⟩ := ih s hs
      have hn := hdom1 n (le_refl n)
      have h1 : 1 < baseOf m b + (buildNumLoop m b n s).1.length := by omega
      obtain ⟨hext2, hlen2, hval2, hw2, hgw2, heval2⟩ :=
        pushGate_spec m b false ((buildNumLoop m b n s).2 n) 1
          (buildNumLoop m b n s).1 hval1 hn.1 h1 hn.2 (goodWire_one m b)
      refine ⟨isExt_trans hext1 hext2, ?_, hval2, ?_, ?_⟩
      · dsimp only [buildNumLoop]; omega
      · intro t ht
        dsimp only [buildNumLoop]
        by_cases htn : t = n + 1
        · subst htn; simp only [ite_true]; exact ⟨hw2, hgw2⟩
        · simp only [htn, ite_false]
          have htn' : t ≤ n := by omega
          exact ⟨lt_of_lt_of_le (hdom1 t htn').1 (Nat.add_le_add_left (isExt_length_le hext2) _),
            (hdom1 t htn').2⟩
      · intro R _ init h0 h1init t ht
        dsimp only [buildNumLoop]
        by_cases htn : t = n + 1
        · subst htn
          simp only [ite_true]
          rw [heval2 init]
          simp only [Bool.false_eq_true, ite_false]
          rw [heval1 init h0 h1init n (le_refl n)]
          rw [evalRev_lt_base (baseOf m b) init _ hb1, h1init]
          simp
        · simp only [htn, ite_false]
          have htn' : t ≤ n := by omega
          rw [evalRev_ext_lt (baseOf m b) init hext2 (hdom1 t htn').1]
          exact heval1 init h0 h1init t htn'

def buildFactLoop (m b : Nat) (numW : Nat → Nat) : Nat → List Gate → List Gate × (Nat → Nat)
  | 0, s => (s, fun _ => 1)
  | t + 1, s =>
      let res1 := buildFactLoop m b numW t s
      let res2 := pushGate (baseOf m b) true (res1.2 t) (numW (t + 1)) res1.1
      (res2.1, fun k => if k = t + 1 then res2.2 else res1.2 k)

lemma buildFactLoop_spec (m b n : Nat) (numW : Nat → Nat) (s : List Gate) (hs : Valid m b s)
    (hnum : ∀ t ≤ n, numW t < baseOf m b + s.length ∧ GoodWire m b (numW t))
    (hnum_eval : ∀ {R : Type} [Semiring R] (init : Nat → R), init 0 = 0 → init 1 = 1 →
      ∀ t ≤ n, evalRev (baseOf m b) init s (numW t) = (t : R)) :
    let res := buildFactLoop m b numW n s
    IsExt s res.1 ∧ res.1.length ≤ s.length + n ∧ Valid m b res.1 ∧
      (∀ t ≤ n, res.2 t < baseOf m b + res.1.length ∧ GoodWire m b (res.2 t)) ∧
      (∀ {R : Type} [Semiring R] (init : Nat → R), init 0 = 0 → init 1 = 1 →
        ∀ t ≤ n, evalRev (baseOf m b) init res.1 (res.2 t) = ((t.factorial : Nat) : R)) := by
  have hb1 : 1 < baseOf m b := by dsimp only [baseOf]; omega
  induction n generalizing s with
  | zero =>
      refine ⟨isExt_refl s, by simp [buildFactLoop], hs, ?_, ?_⟩
      · intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        exact ⟨by simp [buildFactLoop]; omega, goodWire_one m b⟩
      · intro R _ init _ h1init t ht
        have ht0 : t = 0 := by omega
        subst ht0
        simp [buildFactLoop, evalRev_lt_base (baseOf m b) init s hb1, h1init]
  | succ n ih =>
      have hnum_n : ∀ t ≤ n, numW t < baseOf m b + s.length ∧ GoodWire m b (numW t) :=
        fun t ht => hnum t (by omega)
      have hnum_eval_n : ∀ {R : Type} [Semiring R] (init : Nat → R), init 0 = 0 → init 1 = 1 →
          ∀ t ≤ n, evalRev (baseOf m b) init s (numW t) = (t : R) :=
        fun init h0 h1 t ht => hnum_eval init h0 h1 t (by omega)
      obtain ⟨hext1, hlen1, hval1, hdom1, heval1⟩ := ih s hs hnum_n hnum_eval_n
      have hn := hdom1 n (le_refl n)
      have hnw := hnum (n + 1) (le_refl (n + 1))
      have hnw' : numW (n + 1) < baseOf m b + (buildFactLoop m b numW n s).1.length :=
        lt_of_lt_of_le hnw.1 (Nat.add_le_add_left (isExt_length_le hext1) _)
      obtain ⟨hext2, hlen2, hval2, hw2, hgw2, heval2⟩ :=
        pushGate_spec m b true ((buildFactLoop m b numW n s).2 n) (numW (n + 1))
          (buildFactLoop m b numW n s).1 hval1 hn.1 hnw' hn.2 hnw.2
      refine ⟨isExt_trans hext1 hext2, ?_, hval2, ?_, ?_⟩
      · dsimp only [buildFactLoop]; omega
      · intro t ht
        dsimp only [buildFactLoop]
        by_cases htn : t = n + 1
        · subst htn; simp only [ite_true]; exact ⟨hw2, hgw2⟩
        · simp only [htn, ite_false]
          have htn' : t ≤ n := by omega
          exact ⟨lt_of_lt_of_le (hdom1 t htn').1 (Nat.add_le_add_left (isExt_length_le hext2) _),
            (hdom1 t htn').2⟩
      · intro R _ init h0 h1init t ht
        dsimp only [buildFactLoop]
        by_cases htn : t = n + 1
        · subst htn
          simp only [ite_true]
          rw [heval2 init]
          simp only [ite_true]
          rw [heval1 init h0 h1init n (le_refl n)]
          rw [evalRev_ext_lt (baseOf m b) init hext1 hnw.1, hnum_eval init h0 h1init (n + 1) (le_refl _)]
          rw [Nat.factorial_succ, mul_comm]
          push_cast
          rfl
        · simp only [htn, ite_false]
          have htn' : t ≤ n := by omega
          rw [evalRev_ext_lt (baseOf m b) init hext2 (hdom1 t htn').1]
          exact heval1 init h0 h1init t htn'

def buildInjTerms (m b : Nat) (edgeSlot : Fin b → Nat) (prev : Finset (Fin b) → Nat)
    (S : Finset (Fin b)) : List (Fin b) → List Gate → List Gate × List Nat
  | [], s => (s, [])
  | i :: rest, s =>
      let res1 := buildInjTerms m b edgeSlot prev S rest s
      let res2 := pushGate (baseOf m b) true (edgeSlot i) (prev (S.erase i)) res1.1
      (res2.1, res2.2 :: res1.2)

lemma buildInjTerms_len (m b : Nat) (edgeSlot : Fin b → Nat) (prev : Finset (Fin b) → Nat)
    (S : Finset (Fin b)) (is : List (Fin b)) (s : List Gate) :
    (buildInjTerms m b edgeSlot prev S is s).2.length = is.length := by
  induction is generalizing s with
  | nil => simp [buildInjTerms]
  | cons i rest ih => simp [buildInjTerms, ih]

lemma buildInjTerms_spec (m b : Nat) (edgeSlot : Fin b → Nat) (prev : Finset (Fin b) → Nat)
    (S : Finset (Fin b)) (is : List (Fin b)) (s : List Gate) (hs : Valid m b s)
    (hedge : ∀ i : Fin b, edgeSlot i < baseOf m b ∧ GoodWire m b (edgeSlot i))
    (hprev : ∀ T ∈ S, prev (S.erase T) < baseOf m b + s.length ∧ GoodWire m b (prev (S.erase T)))
    (his : ∀ i ∈ is, i ∈ S) :
    let res := buildInjTerms m b edgeSlot prev S is s
    IsExt s res.1 ∧ res.1.length ≤ s.length + is.length ∧ Valid m b res.1 ∧
      (∀ w ∈ res.2, w < baseOf m b + res.1.length ∧ GoodWire m b w) ∧
      ∀ {R : Type} [CommSemiring R] (init : Nat → R),
        (res.2.map (evalRev (baseOf m b) init res.1)).sum =
          (is.map (fun i => init (edgeSlot i) * evalRev (baseOf m b) init s (prev (S.erase i)))).sum := by
  induction is generalizing s with
  | nil =>
      refine ⟨isExt_refl s, by simp [buildInjTerms], hs, fun _ h => by simp [buildInjTerms] at h, ?_⟩
      intro R _ init
      simp [buildInjTerms]
  | cons i rest ih =>
      have hrest_sub : ∀ j ∈ rest, j ∈ S := fun j hj => his j (by simp [hj])
      obtain ⟨hext1, hlen1, hval1, hws1, heval1⟩ := ih s hs hprev hrest_sub
      have hei := hedge i
      have hpi := hprev i (his i (by simp))
      have hei' : edgeSlot i < baseOf m b + (buildInjTerms m b edgeSlot prev S rest s).1.length := by omega
      have hpi' : prev (S.erase i) < baseOf m b + (buildInjTerms m b edgeSlot prev S rest s).1.length :=
        lt_of_lt_of_le hpi.1 (Nat.add_le_add_left (isExt_length_le hext1) _)
      obtain ⟨hext2, hlen2, hval2, hw2, hgw2, heval2⟩ :=
        pushGate_spec m b true (edgeSlot i) (prev (S.erase i))
          (buildInjTerms m b edgeSlot prev S rest s).1 hval1 hei' hpi' hei.2 hpi.2
      refine ⟨isExt_trans hext1 hext2, ?_, hval2, ?_, ?_⟩
      · dsimp only [buildInjTerms]; simp only [List.length_cons]; omega
      · intro w hw
        dsimp only [buildInjTerms] at hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ⟨hw2, hgw2⟩
        · exact ⟨lt_of_lt_of_le (hws1 w hw).1 (Nat.add_le_add_left (isExt_length_le hext2) _), (hws1 w hw).2⟩
      · intro R _ init
        dsimp only [buildInjTerms]
        simp only [List.map_cons, List.sum_cons]
        rw [heval2 init]
        simp only [ite_true]
        rw [evalRev_lt_base (baseOf m b) init _ hei.1]
        rw [evalRev_ext_lt (baseOf m b) init hext1 hpi.1]
        have hmap : List.map (evalRev (baseOf m b) init
            (pushGate (baseOf m b) true (edgeSlot i) (prev (S.erase i))
              (buildInjTerms m b edgeSlot prev S rest s).1).1)
            (buildInjTerms m b edgeSlot prev S rest s).2 =
            List.map (evalRev (baseOf m b) init (buildInjTerms m b edgeSlot prev S rest s).1)
              (buildInjTerms m b edgeSlot prev S rest s).2 := by
          refine List.map_congr_left fun w hw => ?_
          exact evalRev_ext_lt (baseOf m b) init hext2 (hws1 w hw).1
        rw [hmap, heval1 init]

noncomputable def buildInjStep (m b : Nat) (edgeSlot : Fin b → Nat) (prev : Finset (Fin b) → Nat)
    (S : Finset (Fin b)) (s : List Gate) : List Gate × Nat :=
  let res1 := buildInjTerms m b edgeSlot prev S S.toList s
  sumWires (baseOf m b) (prev S :: res1.2) res1.1

noncomputable def buildInjLoop (m b : Nat) (edgeSlot : Nat → Fin b → Nat) :
    Nat → List Gate → List Gate × (Finset (Fin b) → Nat)
  | 0, s => (s, fun S => if S = ∅ then 1 else 0)
  | c + 1, s =>
      let res1 := buildInjLoop m b edgeSlot c s
      let allSub := (Finset.univ : Finset (Finset (Fin b))).toList
      buildTable allSub (buildInjStep m b (edgeSlot c) res1.2) res1.1 res1.2

def injVal {R : Type} [CommSemiring R] (b : Nat) (M : Fin b → Nat → R) :
    Nat → Finset (Fin b) → R
  | 0, S => if S = ∅ then 1 else 0
  | c + 1, S => injVal b M c S + ∑ i ∈ S, M i c * injVal b M c (S.erase i)

lemma buildInjLoop_spec (m b n : Nat) (edgeSlot : Nat → Fin b → Nat) (s : List Gate) (hs : Valid m b s)
    (hedge : ∀ c < n, ∀ i : Fin b, edgeSlot c i < baseOf m b ∧ GoodWire m b (edgeSlot c i)) :
    let res := buildInjLoop m b edgeSlot n s
    IsExt s res.1 ∧ res.1.length ≤ s.length + n * 2 ^ b * (2 * b + 1) ∧ Valid m b res.1 ∧
      (∀ S : Finset (Fin b), res.2 S < baseOf m b + res.1.length ∧ GoodWire m b (res.2 S)) ∧
      ∀ {R : Type} [CommSemiring R] (init : Nat → R), init 0 = 0 → init 1 = 1 →
        ∀ S : Finset (Fin b),
          evalRev (baseOf m b) init res.1 (res.2 S) =
            injVal b (fun i c => init (edgeSlot c i)) n S := by
  have hb0 : 0 < baseOf m b := by dsimp only [baseOf]; omega
  have hb1 : 1 < baseOf m b := by dsimp only [baseOf]; omega
  induction n generalizing s with
  | zero =>
      refine ⟨isExt_refl s, by simp [buildInjLoop], hs, ?_, ?_⟩
      · intro S
        dsimp only [buildInjLoop]
        by_cases hS : S = ∅
        · simp [hS, goodWire_one]; omega
        · simp [hS, goodWire_zero]; omega
      · intro R _ init h0 h1 S
        dsimp only [buildInjLoop, injVal]
        by_cases hS : S = ∅
        · simp [hS, evalRev_lt_base (baseOf m b) init s hb1, h1]
        · simp [hS, evalRev_lt_base (baseOf m b) init s hb0, h0]
  | succ n ih =>
      have hedge_n : ∀ c < n, ∀ i : Fin b, edgeSlot c i < baseOf m b ∧ GoodWire m b (edgeSlot c i) :=
        fun c hc => hedge c (by omega)
      obtain ⟨hext1, hlen1, hval1, hdom1, heval1⟩ := ih s hs hedge_n
      have hall_len : (Finset.univ : Finset (Finset (Fin b))).toList.length = 2 ^ b := by
        simp [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
      have hstep : ∀ S ∈ (Finset.univ : Finset (Finset (Fin b))).toList, ∀ s',
          IsExt (buildInjLoop m b edgeSlot n s).1 s' → Valid m b s' →
          let r := buildInjStep m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S s'
          IsExt s' r.1 ∧ r.1.length ≤ s'.length + (2 * b + 1) ∧ Valid m b r.1 ∧
            r.2 < baseOf m b + r.1.length ∧ GoodWire m b r.2 := by
        intro S _ s' hext' hs'
        have hed := hedge n (by omega)
        have hprev' : ∀ T ∈ S, (buildInjLoop m b edgeSlot n s).2 (S.erase T) < baseOf m b + s'.length ∧
            GoodWire m b ((buildInjLoop m b edgeSlot n s).2 (S.erase T)) :=
          fun T _ => ⟨lt_of_lt_of_le (hdom1 (S.erase T)).1 (Nat.add_le_add_left (isExt_length_le hext') _), (hdom1 _).2⟩
        obtain ⟨hext_t, hlen_t, hval_t, hws_t, _⟩ :=
          buildInjTerms_spec m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s' hs' hed hprev'
            (fun i hi => Finset.mem_toList.mp hi)
        have hpS' : (buildInjLoop m b edgeSlot n s).2 S <
            baseOf m b + (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').1.length := by
          have := isExt_length_le hext'; have := isExt_length_le hext_t
          have := (hdom1 S).1; omega
        have hws_all : ∀ w ∈ ((buildInjLoop m b edgeSlot n s).2 S ::
              (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').2),
            w < baseOf m b + (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').1.length ∧
            GoodWire m b w := by
          intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact ⟨hpS', (hdom1 S).2⟩
          · exact hws_t w hw
        obtain ⟨hext_s, hlen_s, hval_s, hw_s, hgw_s, _⟩ :=
          sumWires_spec m b ((buildInjLoop m b edgeSlot n s).2 S ::
              (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').2)
            (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').1 hval_t hws_all
        have hSlen : S.toList.length ≤ b := by
          rw [Finset.length_toList]
          simpa using S.card_le_univ
        have hmul_len : (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').2.length ≤ b := by
          rw [buildInjTerms_len]; exact hSlen
        refine ⟨isExt_trans hext_t hext_s, ?_, hval_s, hw_s, hgw_s⟩
        dsimp only [buildInjStep]
        simp only [List.length_cons] at hlen_s
        omega
      obtain ⟨hext2, hlen2, hval2, hdom2, _, hrec2⟩ :=
        buildTable_spec m b (Finset.univ : Finset (Finset (Fin b))).toList (Finset.nodup_toList _)
          (buildInjStep m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2) (2 * b + 1)
          (buildInjLoop m b edgeSlot n s).1 (buildInjLoop m b edgeSlot n s).1
          (buildInjLoop m b edgeSlot n s).2 (isExt_refl _) hval1 hstep
      refine ⟨isExt_trans hext1 hext2, ?_, hval2, ?_, ?_⟩
      · dsimp only [buildInjLoop]
        rw [hall_len] at hlen2
        have : (n + 1) * 2 ^ b * (2 * b + 1) = n * 2 ^ b * (2 * b + 1) + 2 ^ b * (2 * b + 1) := by ring
        omega
      · intro S
        exact hdom2 S (Finset.mem_toList.mpr (Finset.mem_univ S))
      · intro R _ init h0 h1 S
        dsimp only [buildInjLoop]
        obtain ⟨s', hext_s', hs'_val, hext_out, heq_w⟩ := hrec2 S (Finset.mem_toList.mpr (Finset.mem_univ S))
        rw [heq_w]
        have hbound_step := (hstep S (Finset.mem_toList.mpr (Finset.mem_univ S)) s' hext_s' hs'_val).2.2.2.1
        rw [evalRev_ext_lt (baseOf m b) init hext_out hbound_step]
        have hed := hedge n (by omega)
        have hprev' : ∀ T ∈ S, (buildInjLoop m b edgeSlot n s).2 (S.erase T) < baseOf m b + s'.length ∧
            GoodWire m b ((buildInjLoop m b edgeSlot n s).2 (S.erase T)) :=
          fun T _ => ⟨lt_of_lt_of_le (hdom1 (S.erase T)).1 (Nat.add_le_add_left (isExt_length_le hext_s') _), (hdom1 _).2⟩
        obtain ⟨hext_t, _, hval_t, hws_t, heval_t⟩ :=
          buildInjTerms_spec m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s' hs'_val hed hprev'
            (fun i hi => Finset.mem_toList.mp hi)
        have hpS' : (buildInjLoop m b edgeSlot n s).2 S <
            baseOf m b + (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').1.length := by
          have := isExt_length_le hext_s'; have := isExt_length_le hext_t
          have := (hdom1 S).1; omega
        have hws_all : ∀ w ∈ ((buildInjLoop m b edgeSlot n s).2 S ::
              (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').2),
            w < baseOf m b + (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').1.length ∧
            GoodWire m b w := by
          intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact ⟨hpS', (hdom1 S).2⟩
          · exact hws_t w hw
        obtain ⟨_, _, _, _, _, heval_s⟩ :=
          sumWires_spec m b ((buildInjLoop m b edgeSlot n s).2 S ::
              (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').2)
            (buildInjTerms m b (edgeSlot n) (buildInjLoop m b edgeSlot n s).2 S S.toList s').1 hval_t hws_all
        dsimp only [buildInjStep]
        rw [heval_s init h0]
        simp only [List.map_cons, List.sum_cons]
        rw [evalRev_ext_lt (baseOf m b) init (isExt_trans hext_s' hext_t) (hdom1 S).1]
        rw [heval1 init h0 h1 S]
        rw [heval_t init]
        dsimp only [injVal]
        congr 1
        have hmap : List.map (fun i => init (edgeSlot n i) *
              evalRev (baseOf m b) init s' ((buildInjLoop m b edgeSlot n s).2 (S.erase i))) S.toList =
            List.map (fun i => init (edgeSlot n i) *
              injVal b (fun i c => init (edgeSlot c i)) n (S.erase i)) S.toList := by
          refine List.map_congr_left fun i _ => ?_
          rw [evalRev_ext_lt (baseOf m b) init hext_s' (hdom1 (S.erase i)).1, heval1 init h0 h1 (S.erase i)]
        rw [hmap]
        have hfin : (S.toList).toFinset = S := by ext x; simp
        rw [← List.sum_toFinset _ (Finset.nodup_toList S), hfin]

noncomputable def buildDPStep (m b i : Nat) (hi : i < b)
    (prev : Finset (Fin b) × Finset (Fin b) → Nat)
    (p : Finset (Fin b) × Finset (Fin b)) (s : List Gate) : List Gate × Nat :=
  let res1 := buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨i, hi⟩, mkL m b c))
    (fun C' => prev (p.1, C')) p.2 p.2.toList s
  let ws := if p.2.card ≤ i then prev (insert ⟨i, hi⟩ p.1, p.2) :: res1.2 else res1.2
  sumWires (baseOf m b) ws res1.1

noncomputable def buildDPLoop (m b : Nat) (rowW : Finset (Fin b) → Nat) :
    Nat → List Gate → List Gate × (Finset (Fin b) × Finset (Fin b) → Nat)
  | 0, s => (s, fun p => rowW p.1)
  | i + 1, s =>
      let res1 := buildDPLoop m b rowW i s
      if hi : i < b then
        buildTable (validPairs b (i + 1)).toList (buildDPStep m b i hi res1.2) res1.1 res1.2
      else res1

def dpVal {R : Type} [CommSemiring R] (m b : Nat)
    (E : Fin (m + b) → Fin (m + b) → R) (rowV : Finset (Fin b) → R) :
    Nat → Finset (Fin b) → Finset (Fin b) → R
  | 0, Rset, _ => rowV Rset
  | i + 1, Rset, Cset =>
      if hi : i < b then
        (if Cset.card ≤ i then dpVal m b E rowV i (insert ⟨i, hi⟩ Rset) Cset else 0) +
        ∑ c ∈ Cset, E (mkL m b ⟨i, hi⟩) (mkL m b c) * dpVal m b E rowV i Rset (Cset.erase c)
      else 0

lemma validPairs_insert {b i : Nat} (hi : i < b) {Rset Cset : Finset (Fin b)}
    (hp : (Rset, Cset) ∈ validPairs b (i + 1)) (hc : Cset.card ≤ i) :
    (insert ⟨i, hi⟩ Rset, Cset) ∈ validPairs b i := by
  simp only [validPairs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  refine ⟨fun x hx => ?_, hc⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact le_refl i
  · exact Nat.le_of_succ_le (hp.1 x hx)

lemma validPairs_erase {b i : Nat} {Rset Cset : Finset (Fin b)}
    (hp : (Rset, Cset) ∈ validPairs b (i + 1)) {c : Fin b} (hc : c ∈ Cset) :
    (Rset, Cset.erase c) ∈ validPairs b i := by
  simp only [validPairs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  refine ⟨fun x hx => Nat.le_of_succ_le (hp.1 x hx), ?_⟩
  rw [Finset.card_erase_of_mem hc]
  have hpos : 0 < Cset.card := Finset.card_pos.mpr ⟨c, hc⟩
  omega

lemma buildDPLoop_spec (m b n : Nat) (hn : n ≤ b) (rowW : Finset (Fin b) → Nat)
    (s : List Gate) (hs : Valid m b s)
    (hrow : ∀ Rset : Finset (Fin b), rowW Rset < baseOf m b + s.length ∧ GoodWire m b (rowW Rset)) :
    let res := buildDPLoop m b rowW n s
    IsExt s res.1 ∧
      res.1.length ≤ s.length + (∑ j ∈ Finset.range n, (validPairs b (j + 1)).card) * (2 * b + 1) ∧
      Valid m b res.1 ∧
      (∀ p ∈ validPairs b n, res.2 p < baseOf m b + res.1.length ∧ GoodWire m b (res.2 p)) ∧
      ∀ {R : Type} [CommSemiring R] (init : Nat → R), init 0 = 0 →
        ∀ p ∈ validPairs b n,
          evalRev (baseOf m b) init res.1 (res.2 p) =
            dpVal m b (fun x y => init (slotOf m b (x, y))) (fun Rset => evalRev (baseOf m b) init s (rowW Rset)) n p.1 p.2 := by
  induction n generalizing s with
  | zero =>
      refine ⟨isExt_refl s, by simp [buildDPLoop], hs, ?_, ?_⟩
      · intro p _; exact hrow p.1
      · intro R _ init _ p _; simp [buildDPLoop, dpVal]
  | succ n ih =>
      have hn' : n ≤ b := by omega
      have hnb : n < b := by omega
      obtain ⟨hext1, hlen1, hval1, hdom1, heval1⟩ := ih hn' s hs hrow
      have hstep : ∀ p ∈ (validPairs b (n + 1)).toList, ∀ s',
          IsExt (buildDPLoop m b rowW n s).1 s' → Valid m b s' →
          let r := buildDPStep m b n hnb (buildDPLoop m b rowW n s).2 p s'
          IsExt s' r.1 ∧ r.1.length ≤ s'.length + (2 * b + 1) ∧ Valid m b r.1 ∧
            r.2 < baseOf m b + r.1.length ∧ GoodWire m b r.2 := by
        intro p hp s' hext' hs'
        have hp' : p ∈ validPairs b (n + 1) := Finset.mem_toList.mp hp
        have hed : ∀ c : Fin b,
            slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c) < baseOf m b ∧
            GoodWire m b (slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c)) :=
          fun c => ⟨slotOf_lt_base m b _, goodWire_slot m b _⟩
        have hprev' : ∀ c ∈ p.2,
            (buildDPLoop m b rowW n s).2 (p.1, p.2.erase c) < baseOf m b + s'.length ∧
            GoodWire m b ((buildDPLoop m b rowW n s).2 (p.1, p.2.erase c)) := by
          intro c hc
          have hmem := validPairs_erase hp' hc
          exact ⟨lt_of_lt_of_le (hdom1 _ hmem).1 (Nat.add_le_add_left (isExt_length_le hext') _),
            (hdom1 _ hmem).2⟩
        obtain ⟨hext_t, hlen_t, hval_t, hws_t, _⟩ :=
          buildInjTerms_spec m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
            (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s' hs' hed hprev'
            (fun c hc => Finset.mem_toList.mp hc)
        let ws := if p.2.card ≤ n then
            (buildDPLoop m b rowW n s).2 (insert ⟨n, hnb⟩ p.1, p.2) ::
            (buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
              (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s').2
          else
            (buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
              (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s').2
        have hws_all : ∀ w ∈ ws,
            w < baseOf m b + (buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
              (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s').1.length ∧
            GoodWire m b w := by
          intro w hw
          by_cases hc : p.2.card ≤ n
          · simp only [ws, hc, ite_true, List.mem_cons] at hw
            rcases hw with rfl | hw
            · have hmem := validPairs_insert hnb hp' hc
              have := isExt_length_le hext'; have := isExt_length_le hext_t
              have := (hdom1 _ hmem).1
              exact ⟨by omega, (hdom1 _ hmem).2⟩
            · exact hws_t w hw
          · simp only [ws, hc, ite_false] at hw
            exact hws_t w hw
        obtain ⟨hext_s, hlen_s, hval_s, hw_s, hgw_s, _⟩ :=
          sumWires_spec m b ws _ hval_t hws_all
        have hplen : p.2.toList.length ≤ b := by
          rw [Finset.length_toList]
          simpa using p.2.card_le_univ
        have hwslen : ws.length ≤ b + 1 := by
          have hlen_m : (buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
              (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s').2.length ≤ b := by
            rw [buildInjTerms_len]; exact hplen
          by_cases hc : p.2.card ≤ n
          · simp only [ws, hc, ite_true, List.length_cons]; omega
          · simp only [ws, hc, ite_false]; omega
        refine ⟨isExt_trans hext_t hext_s, ?_, hval_s, hw_s, hgw_s⟩
        dsimp only [buildDPStep]
        change (sumWires (baseOf m b) ws _).1.length ≤ s'.length + (2 * b + 1)
        omega
      obtain ⟨hext2, hlen2, hval2, hdom2, _, hrec2⟩ :=
        buildTable_spec m b (validPairs b (n + 1)).toList (Finset.nodup_toList _)
          (buildDPStep m b n hnb (buildDPLoop m b rowW n s).2) (2 * b + 1)
          (buildDPLoop m b rowW n s).1 (buildDPLoop m b rowW n s).1
          (buildDPLoop m b rowW n s).2 (isExt_refl _) hval1 hstep
      have hdp_eq : buildDPLoop m b rowW (n + 1) s =
          buildTable (validPairs b (n + 1)).toList
            (buildDPStep m b n hnb (buildDPLoop m b rowW n s).2)
            (buildDPLoop m b rowW n s).1 (buildDPLoop m b rowW n s).2 := by
        dsimp only [buildDPLoop]
        simp [hnb]
      rw [hdp_eq]
      refine ⟨isExt_trans hext1 hext2, ?_, hval2, ?_, ?_⟩
      · rw [Finset.length_toList] at hlen2
        rw [Finset.sum_range_succ, Nat.add_mul]
        omega
      · intro p hp
        exact hdom2 p (Finset.mem_toList.mpr hp)
      · intro R _ init h0 p hp
        obtain ⟨s', hext_s', hs'_val, hext_out, heq_w⟩ := hrec2 p (Finset.mem_toList.mpr hp)
        rw [heq_w]
        have hbound_step := (hstep p (Finset.mem_toList.mpr hp) s' hext_s' hs'_val).2.2.2.1
        rw [evalRev_ext_lt (baseOf m b) init hext_out hbound_step]
        have hed : ∀ c : Fin b,
            slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c) < baseOf m b ∧
            GoodWire m b (slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c)) :=
          fun c => ⟨slotOf_lt_base m b _, goodWire_slot m b _⟩
        have hprev' : ∀ c ∈ p.2,
            (buildDPLoop m b rowW n s).2 (p.1, p.2.erase c) < baseOf m b + s'.length ∧
            GoodWire m b ((buildDPLoop m b rowW n s).2 (p.1, p.2.erase c)) := by
          intro c hc
          have hmem := validPairs_erase hp hc
          exact ⟨lt_of_lt_of_le (hdom1 _ hmem).1 (Nat.add_le_add_left (isExt_length_le hext_s') _),
            (hdom1 _ hmem).2⟩
        obtain ⟨hext_t, _, hval_t, hws_t, heval_t⟩ :=
          buildInjTerms_spec m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
            (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s' hs'_val hed hprev'
            (fun c hc => Finset.mem_toList.mp hc)
        let ws := if p.2.card ≤ n then
            (buildDPLoop m b rowW n s).2 (insert ⟨n, hnb⟩ p.1, p.2) ::
            (buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
              (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s').2
          else
            (buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
              (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s').2
        have hws_all : ∀ w ∈ ws,
            w < baseOf m b + (buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
              (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s').1.length ∧
            GoodWire m b w := by
          intro w hw
          by_cases hc : p.2.card ≤ n
          · simp only [ws, hc, ite_true, List.mem_cons] at hw
            rcases hw with rfl | hw
            · have hmem := validPairs_insert hnb hp hc
              have := isExt_length_le hext_s'; have := isExt_length_le hext_t
              have := (hdom1 _ hmem).1
              exact ⟨by omega, (hdom1 _ hmem).2⟩
            · exact hws_t w hw
          · simp only [ws, hc, ite_false] at hw
            exact hws_t w hw
        obtain ⟨_, _, _, _, _, heval_s⟩ :=
          sumWires_spec m b ws _ hval_t hws_all
        dsimp only [buildDPStep]
        change evalRev (baseOf m b) init (sumWires (baseOf m b) ws _).1 (sumWires (baseOf m b) ws _).2 = _
        rw [heval_s init h0]
        have hmul_sum :
            ((buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
              (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s').2.map
              (evalRev (baseOf m b) init
                (buildInjTerms m b (fun c => slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c))
                  (fun C' => (buildDPLoop m b rowW n s).2 (p.1, C')) p.2 p.2.toList s').1)).sum =
            ∑ c ∈ p.2, init (slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c)) *
              dpVal m b (fun x y => init (slotOf m b (x, y))) (fun Rset => evalRev (baseOf m b) init s (rowW Rset)) n p.1 (p.2.erase c) := by
          rw [heval_t init]
          have hmap : List.map (fun c => init (slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c)) *
                evalRev (baseOf m b) init s' ((buildDPLoop m b rowW n s).2 (p.1, p.2.erase c))) p.2.toList =
              List.map (fun c => init (slotOf m b (mkL m b ⟨n, hnb⟩, mkL m b c)) *
                dpVal m b (fun x y => init (slotOf m b (x, y))) (fun Rset => evalRev (baseOf m b) init s (rowW Rset)) n p.1 (p.2.erase c)) p.2.toList := by
            refine List.map_congr_left fun c hc => ?_
            have hmem := validPairs_erase hp (Finset.mem_toList.mp hc)
            rw [evalRev_ext_lt (baseOf m b) init hext_s' (hdom1 _ hmem).1, heval1 init h0 _ hmem]
          rw [hmap]
          have hfin : p.2.toList.toFinset = p.2 := by ext x; simp
          rw [← List.sum_toFinset _ (Finset.nodup_toList p.2), hfin]
        dsimp only [dpVal]
        simp only [hnb]
        by_cases hc : p.2.card ≤ n
        · simp only [ws, hc, ite_true, List.map_cons, List.sum_cons, dite_true]
          have hmem := validPairs_insert hnb hp hc
          rw [evalRev_ext_lt (baseOf m b) init (isExt_trans hext_s' hext_t) (hdom1 _ hmem).1]
          rw [heval1 init h0 _ hmem, hmul_sum]
        · simp only [ws, hc, ite_false, dite_true, zero_add]
          exact hmul_sum

def buildTotalTerms (m b : Nat) (dpW : Finset (Fin b) × Finset (Fin b) → Nat)
    (colW : Finset (Fin b) → Nat) (factW : Nat → Nat) :
    List (Finset (Fin b)) → List Gate → List Gate × List Nat
  | [], s => (s, [])
  | B :: rest, s =>
      let res1 := buildTotalTerms m b dpW colW factW rest s
      let res2 := pushGate (baseOf m b) true (dpW (∅, B)) (colW (Finset.univ \ B)) res1.1
      let res3 := pushGate (baseOf m b) true res2.2 (factW (m - (b - B.card))) res2.1
      (res3.1, res3.2 :: res1.2)

lemma buildTotalTerms_spec (m b : Nat) (dpW : Finset (Fin b) × Finset (Fin b) → Nat)
    (colW : Finset (Fin b) → Nat) (factW : Nat → Nat)
    (Bs : List (Finset (Fin b))) (s : List Gate) (hs : Valid m b s)
    (hdp : ∀ B : Finset (Fin b), dpW (∅, B) < baseOf m b + s.length ∧ GoodWire m b (dpW (∅, B)))
    (hcol : ∀ U : Finset (Fin b), colW U < baseOf m b + s.length ∧ GoodWire m b (colW U))
    (hfact : ∀ t ≤ m, factW t < baseOf m b + s.length ∧ GoodWire m b (factW t)) :
    let res := buildTotalTerms m b dpW colW factW Bs s
    IsExt s res.1 ∧ res.1.length ≤ s.length + 2 * Bs.length ∧ Valid m b res.1 ∧
      (∀ w ∈ res.2, w < baseOf m b + res.1.length ∧ GoodWire m b w) ∧
      ∀ {R : Type} [CommSemiring R] (init : Nat → R),
        (res.2.map (evalRev (baseOf m b) init res.1)).sum =
          (Bs.map (fun B => evalRev (baseOf m b) init s (dpW (∅, B)) *
            evalRev (baseOf m b) init s (colW (Finset.univ \ B)) *
            evalRev (baseOf m b) init s (factW (m - (b - B.card))))).sum := by
  induction Bs generalizing s with
  | nil =>
      refine ⟨isExt_refl s, by simp [buildTotalTerms], hs, fun _ h => by simp [buildTotalTerms] at h, ?_⟩
      intro R _ init; simp [buildTotalTerms]
  | cons B rest ih =>
      obtain ⟨hext1, hlen1, hval1, hws1, heval1⟩ := ih s hs hdp hcol hfact
      have hdpB := hdp B
      have hcolB := hcol (Finset.univ \ B)
      have hfactB := hfact (m - (b - B.card)) (Nat.sub_le _ _)
      have hdpB' : dpW (∅, B) < baseOf m b + (buildTotalTerms m b dpW colW factW rest s).1.length :=
        lt_of_lt_of_le hdpB.1 (Nat.add_le_add_left (isExt_length_le hext1) _)
      have hcolB' : colW (Finset.univ \ B) < baseOf m b + (buildTotalTerms m b dpW colW factW rest s).1.length :=
        lt_of_lt_of_le hcolB.1 (Nat.add_le_add_left (isExt_length_le hext1) _)
      obtain ⟨hext2, hlen2, hval2, hw2, hgw2, heval2⟩ :=
        pushGate_spec m b true (dpW (∅, B)) (colW (Finset.univ \ B))
          (buildTotalTerms m b dpW colW factW rest s).1 hval1 hdpB' hcolB' hdpB.2 hcolB.2
      have hfactB' : factW (m - (b - B.card)) <
          baseOf m b + (pushGate (baseOf m b) true (dpW (∅, B)) (colW (Finset.univ \ B))
            (buildTotalTerms m b dpW colW factW rest s).1).1.length :=
        lt_of_lt_of_le hfactB.1 (Nat.add_le_add_left (isExt_length_le (isExt_trans hext1 hext2)) _)
      obtain ⟨hext3, hlen3, hval3, hw3, hgw3, heval3⟩ :=
        pushGate_spec m b true
          (pushGate (baseOf m b) true (dpW (∅, B)) (colW (Finset.univ \ B))
            (buildTotalTerms m b dpW colW factW rest s).1).2
          (factW (m - (b - B.card)))
          (pushGate (baseOf m b) true (dpW (∅, B)) (colW (Finset.univ \ B))
            (buildTotalTerms m b dpW colW factW rest s).1).1
          hval2 hw2 hfactB' hgw2 hfactB.2
      refine ⟨isExt_trans hext1 (isExt_trans hext2 hext3), ?_, hval3, ?_, ?_⟩
      · dsimp only [buildTotalTerms]; simp only [List.length_cons]; omega
      · intro w hw
        dsimp only [buildTotalTerms] at hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ⟨hw3, hgw3⟩
        · exact ⟨lt_of_lt_of_le (hws1 w hw).1
            (Nat.add_le_add_left (isExt_length_le (isExt_trans hext2 hext3)) _), (hws1 w hw).2⟩
      · intro R _ init
        dsimp only [buildTotalTerms]
        simp only [List.map_cons, List.sum_cons]
        rw [heval3 init, heval2 init]
        simp only [ite_true]
        rw [evalRev_ext_lt (baseOf m b) init hext1 hdpB.1]
        rw [evalRev_ext_lt (baseOf m b) init hext1 hcolB.1]
        rw [evalRev_ext_lt (baseOf m b) init (isExt_trans hext1 hext2) hfactB.1]
        have hmap : List.map (evalRev (baseOf m b) init
            (pushGate (baseOf m b) true
              (pushGate (baseOf m b) true (dpW (∅, B)) (colW (Finset.univ \ B))
                (buildTotalTerms m b dpW colW factW rest s).1).2
              (factW (m - (b - B.card)))
              (pushGate (baseOf m b) true (dpW (∅, B)) (colW (Finset.univ \ B))
                (buildTotalTerms m b dpW colW factW rest s).1).1).1)
            (buildTotalTerms m b dpW colW factW rest s).2 =
            List.map (evalRev (baseOf m b) init (buildTotalTerms m b dpW colW factW rest s).1)
              (buildTotalTerms m b dpW colW factW rest s).2 := by
          refine List.map_congr_left fun w hw => ?_
          exact evalRev_ext_lt (baseOf m b) init (isExt_trans hext2 hext3) (hws1 w hw).1
        rw [hmap, heval1 init]

noncomputable def buildFwd (m b : Nat) : List Gate × Nat :=
  let s0 : List Gate := []
  let numRes := buildNumLoop m b m s0
  let factRes := buildFactLoop m b numRes.2 m numRes.1
  let rowRes := buildInjLoop m b
    (fun c i => if hc : c < m then slotOf m b (mkL m b i, mkR m b ⟨c, hc⟩) else 0) m factRes.1
  let colRes := buildInjLoop m b
    (fun r j => if hr : r < m then slotOf m b (mkR m b ⟨r, hr⟩, mkL m b j) else 0) m rowRes.1
  let dpRes := buildDPLoop m b rowRes.2 b colRes.1
  let allB := (Finset.univ : Finset (Finset (Fin b))).toList
  let totTerms := buildTotalTerms m b dpRes.2 colRes.2 factRes.2 allB dpRes.1
  sumWires (baseOf m b) totTerms.2 totTerms.1

lemma buildFwd_spec (m b : Nat) :
    let res := buildFwd m b
    res.1.length ≤ 6 * (m + 1) * (b + 1) * 2 ^ b + 7 * (b + 1) * 3 ^ b ∧
      Valid m b res.1 ∧ res.2 < baseOf m b + res.1.length ∧ GoodWire m b res.2 ∧
      ∀ {R : Type} [CommSemiring R] (init : Nat → R), init 0 = 0 → init 1 = 1 →
        evalRev (baseOf m b) init res.1 res.2 =
          let E : Fin (m + b) → Fin (m + b) → R := fun x y => init (slotOf m b (x, y))
          let rowV : Finset (Fin b) → R :=
            injVal b (fun i c => if hc : c < m then E (mkL m b i) (mkR m b ⟨c, hc⟩) else 0) m
          let colV : Finset (Fin b) → R :=
            injVal b (fun j r => if hr : r < m then E (mkR m b ⟨r, hr⟩) (mkL m b j) else 0) m
          ∑ B : Finset (Fin b), dpVal m b E rowV b ∅ B * colV (Finset.univ \ B) *
            (((m - (b - B.card)).factorial : Nat) : R) := by
  have hs0 : Valid m b ([] : List Gate) := trivial
  obtain ⟨hext_num, hlen_num, hval_num, hdom_num, heval_num⟩ := buildNumLoop_spec m b m [] hs0
  let numRes := buildNumLoop m b m []
  obtain ⟨hext_fact, hlen_fact, hval_fact, hdom_fact, heval_fact⟩ :=
    buildFactLoop_spec m b m numRes.2 numRes.1 hval_num hdom_num heval_num
  let factRes := buildFactLoop m b numRes.2 m numRes.1
  have hedge_row : ∀ c < m, ∀ i : Fin b,
      (if hc : c < m then slotOf m b (mkL m b i, mkR m b ⟨c, hc⟩) else 0) < baseOf m b ∧
      GoodWire m b (if hc : c < m then slotOf m b (mkL m b i, mkR m b ⟨c, hc⟩) else 0) := by
    intro c hc i
    simp only [hc, dite_true]
    exact ⟨slotOf_lt_base m b _, goodWire_slot m b _⟩
  obtain ⟨hext_row, hlen_row, hval_row, hdom_row, heval_row⟩ :=
    buildInjLoop_spec m b m _ factRes.1 hval_fact hedge_row
  let rowRes := buildInjLoop m b
    (fun c i => if hc : c < m then slotOf m b (mkL m b i, mkR m b ⟨c, hc⟩) else 0) m factRes.1
  have hedge_col : ∀ r < m, ∀ j : Fin b,
      (if hr : r < m then slotOf m b (mkR m b ⟨r, hr⟩, mkL m b j) else 0) < baseOf m b ∧
      GoodWire m b (if hr : r < m then slotOf m b (mkR m b ⟨r, hr⟩, mkL m b j) else 0) := by
    intro r hr j
    simp only [hr, dite_true]
    exact ⟨slotOf_lt_base m b _, goodWire_slot m b _⟩
  obtain ⟨hext_col, hlen_col, hval_col, hdom_col, heval_col⟩ :=
    buildInjLoop_spec m b m _ rowRes.1 hval_row hedge_col
  let colRes := buildInjLoop m b
    (fun r j => if hr : r < m then slotOf m b (mkR m b ⟨r, hr⟩, mkL m b j) else 0) m rowRes.1
  have hrow_col : ∀ Rset : Finset (Fin b),
      rowRes.2 Rset < baseOf m b + colRes.1.length ∧ GoodWire m b (rowRes.2 Rset) :=
    fun Rset => ⟨lt_of_lt_of_le (hdom_row Rset).1 (Nat.add_le_add_left (isExt_length_le hext_col) _),
      (hdom_row Rset).2⟩
  obtain ⟨hext_dp, hlen_dp, hval_dp, hdom_dp, heval_dp⟩ :=
    buildDPLoop_spec m b b (le_refl b) rowRes.2 colRes.1 hval_col hrow_col
  let dpRes := buildDPLoop m b rowRes.2 b colRes.1
  have hdp_all : ∀ B : Finset (Fin b),
      dpRes.2 (∅, B) < baseOf m b + dpRes.1.length ∧ GoodWire m b (dpRes.2 (∅, B)) := by
    intro B
    refine hdom_dp (∅, B) ?_
    simp [validPairs]
    exact B.card_le_univ.trans_eq (Fintype.card_fin b)
  have hcol_all : ∀ U : Finset (Fin b),
      colRes.2 U < baseOf m b + dpRes.1.length ∧ GoodWire m b (colRes.2 U) :=
    fun U => ⟨lt_of_lt_of_le (hdom_col U).1 (Nat.add_le_add_left (isExt_length_le hext_dp) _),
      (hdom_col U).2⟩
  have hfact_all : ∀ t ≤ m,
      factRes.2 t < baseOf m b + dpRes.1.length ∧ GoodWire m b (factRes.2 t) :=
    fun t ht => ⟨lt_of_lt_of_le (hdom_fact t ht).1
      (Nat.add_le_add_left (isExt_length_le (isExt_trans hext_row (isExt_trans hext_col hext_dp))) _),
      (hdom_fact t ht).2⟩
  let allB := (Finset.univ : Finset (Finset (Fin b))).toList
  obtain ⟨hext_tot, hlen_tot, hval_tot, hws_tot, heval_tot⟩ :=
    buildTotalTerms_spec m b dpRes.2 colRes.2 factRes.2 allB dpRes.1 hval_dp hdp_all hcol_all hfact_all
  let totTerms := buildTotalTerms m b dpRes.2 colRes.2 factRes.2 allB dpRes.1
  obtain ⟨hext_sum, hlen_sum, hval_sum, hw_sum, hgw_sum, heval_sum⟩ :=
    sumWires_spec m b totTerms.2 totTerms.1 hval_tot hws_tot
  refine ⟨?_, hval_sum, hw_sum, hgw_sum, ?_⟩
  · have hallB_len : allB.length = 2 ^ b := by
      simp [allB, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    have hterms_len : totTerms.2.length = allB.length := by
      clear hext_sum hlen_sum hval_sum hw_sum hgw_sum heval_sum hlen_tot hval_tot hws_tot heval_tot hext_tot
      dsimp only [totTerms]
      induction allB with
      | nil => rfl
      | cons _ _ ih => simp only [buildTotalTerms, List.length_cons, ih]
    have hdp_sum : ∑ j ∈ Finset.range b, (validPairs b (j + 1)).card ≤ 2 * 3 ^ b := by
      have hsub : ∑ j ∈ Finset.range b, (validPairs b (j + 1)).card ≤
          ∑ j ∈ Finset.range (b + 1), (validPairs b j).card := by
        rw [Finset.sum_range_succ']
        omega
      exact hsub.trans (sum_validPairs_le b)
    have hpow23 : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by omega) b
    have h_b1 : 1 ≤ b + 1 := by omega
    have h_2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
    have h_m : 2 * m ≤ 2 * (m + 1) * (b + 1) * 2 ^ b := by
      calc 2 * m ≤ 2 * (m + 1) := by omega
        _ = 2 * (m + 1) * 1 * 1 := by ring
        _ ≤ 2 * (m + 1) * (b + 1) * 2 ^ b := by gcongr
    have hterm1 : m * 2 ^ b * (2 * b + 1) ≤ 2 * (m + 1) * (b + 1) * 2 ^ b := by
      have h1 : m * (2 * b + 1) ≤ (m + 1) * (2 * (b + 1)) := by nlinarith
      calc m * 2 ^ b * (2 * b + 1) = (m * (2 * b + 1)) * 2 ^ b := by ring
        _ ≤ ((m + 1) * (2 * (b + 1))) * 2 ^ b := by gcongr
        _ = 2 * (m + 1) * (b + 1) * 2 ^ b := by ring
    have hterm2 : (∑ j ∈ Finset.range b, (validPairs b (j + 1)).card) * (2 * b + 1) ≤ 4 * (b + 1) * 3 ^ b := by
      calc (∑ j ∈ Finset.range b, (validPairs b (j + 1)).card) * (2 * b + 1)
          ≤ (2 * 3 ^ b) * (2 * (b + 1)) := Nat.mul_le_mul hdp_sum (by omega)
        _ = 4 * (b + 1) * 3 ^ b := by ring
    have hterm3 : 3 * 2 ^ b ≤ 3 * (b + 1) * 3 ^ b := by
      calc 3 * 2 ^ b = 3 * 1 * 2 ^ b := by ring
        _ ≤ 3 * (b + 1) * 3 ^ b := by gcongr
    simp only [List.length_nil, Nat.zero_add] at hlen_num
    dsimp only [buildFwd]
    change (sumWires (baseOf m b) totTerms.2 totTerms.1).1.length ≤ _
    have hlen_num' : numRes.1.length ≤ m := by
      simpa only [numRes] using hlen_num
    have hlen_fact' : factRes.1.length ≤ 2 * m := by
      have hf : factRes.1.length ≤ numRes.1.length + m := hlen_fact
      linarith
    have hlen_row' : rowRes.1.length ≤ 2 * m + m * 2 ^ b * (2 * b + 1) := by
      have hr : rowRes.1.length ≤ factRes.1.length + m * 2 ^ b * (2 * b + 1) := hlen_row
      linarith
    have hlen_col' : colRes.1.length ≤ 2 * m + 2 * (m * 2 ^ b * (2 * b + 1)) := by
      have hc : colRes.1.length ≤ rowRes.1.length + m * 2 ^ b * (2 * b + 1) := by
        simpa only [colRes] using hlen_col
      linarith
    have hlen_dp' : dpRes.1.length ≤ 2 * m + 2 * (m * 2 ^ b * (2 * b + 1)) +
        (∑ j ∈ Finset.range b, (validPairs b (j + 1)).card) * (2 * b + 1) := by
      have hd : dpRes.1.length ≤ colRes.1.length +
          (∑ j ∈ Finset.range b, (validPairs b (j + 1)).card) * (2 * b + 1) := hlen_dp
      linarith
    have hlen_tot' : totTerms.1.length ≤ dpRes.1.length + 2 * 2 ^ b := by
      have ht : totTerms.1.length ≤ dpRes.1.length + 2 * allB.length := hlen_tot
      rw [hallB_len] at ht
      exact ht
    have hlen_sum' : (sumWires (baseOf m b) totTerms.2 totTerms.1).1.length ≤ totTerms.1.length + 2 ^ b := by
      have hs : (sumWires (baseOf m b) totTerms.2 totTerms.1).1.length ≤
          totTerms.1.length + totTerms.2.length := hlen_sum
      rw [hterms_len, hallB_len] at hs
      exact hs
    have h1 : (sumWires (baseOf m b) totTerms.2 totTerms.1).1.length ≤
        2 * m + 2 * (m * 2 ^ b * (2 * b + 1)) +
        (∑ j ∈ Finset.range b, (validPairs b (j + 1)).card) * (2 * b + 1) + 3 * 2 ^ b := by
      linarith [hlen_sum', hlen_tot', hlen_dp']
    linarith [h1, h_m, hterm1, hterm2, hterm3]
  · intro R _ init h0 h1
    dsimp only [buildFwd]
    change evalRev (baseOf m b) init (sumWires (baseOf m b) totTerms.2 totTerms.1).1
      (sumWires (baseOf m b) totTerms.2 totTerms.1).2 = _
    rw [heval_sum init h0]
    rw [heval_tot init]
    have hmap : List.map (fun B =>
        evalRev (baseOf m b) init dpRes.1 (dpRes.2 (∅, B)) *
        evalRev (baseOf m b) init dpRes.1 (colRes.2 (Finset.univ \ B)) *
        evalRev (baseOf m b) init dpRes.1 (factRes.2 (m - (b - B.card)))) allB =
        List.map (fun B =>
          dpVal m b (fun x y => init (slotOf m b (x, y)))
            (injVal b (fun i c => if hc : c < m then init (slotOf m b (mkL m b i, mkR m b ⟨c, hc⟩)) else 0) m) b ∅ B *
          injVal b (fun j r => if hr : r < m then init (slotOf m b (mkR m b ⟨r, hr⟩, mkL m b j)) else 0) m (Finset.univ \ B) *
          (((m - (b - B.card)).factorial : Nat) : R)) allB := by
      refine List.map_congr_left fun B _ => ?_
      have hdpB : (∅, B) ∈ validPairs b b := by
        simp [validPairs]
        exact B.card_le_univ.trans_eq (Fintype.card_fin b)
      rw [heval_dp init h0 (∅, B) hdpB]
      have hrow_eq : (fun Rset => evalRev (baseOf m b) init colRes.1 (rowRes.2 Rset)) =
          injVal b (fun i c => if hc : c < m then init (slotOf m b (mkL m b i, mkR m b ⟨c, hc⟩)) else 0) m := by
        ext Rset
        rw [evalRev_ext_lt (baseOf m b) init hext_col (hdom_row Rset).1, heval_row init h0 h1 Rset]
        congr 1; ext i c; by_cases hc : c < m <;> simp [hc, h0]
      rw [hrow_eq]
      rw [evalRev_ext_lt (baseOf m b) init hext_dp (hdom_col _).1, heval_col init h0 h1 _]
      have hcol_eq :
          injVal b (fun i c => init (if hr : c < m then slotOf m b (mkR m b ⟨c, hr⟩, mkL m b i) else 0)) m
            (Finset.univ \ B) =
          injVal b (fun j r => if hr : r < m then init (slotOf m b (mkR m b ⟨r, hr⟩, mkL m b j)) else 0) m
            (Finset.univ \ B) := by
        congr 1; ext j r; by_cases hr : r < m <;> simp [hr, h0]
      rw [hcol_eq]
      rw [evalRev_ext_lt (baseOf m b) init (isExt_trans hext_row (isExt_trans hext_col hext_dp))
        (hdom_fact _ (Nat.sub_le _ _)).1, heval_fact init h0 h1 _ (Nat.sub_le _ _)]
    rw [hmap]
    have hfin : allB.toFinset = Finset.univ := by ext B; simp [allB]
    rw [← List.sum_toFinset _ (Finset.nodup_toList _), hfin]

lemma sigma_ext_emb {b c : Nat} {S : Finset (Fin b)} {i1 i2 : ↥S} (h : i1 = i2)
    (g1 : ↥(S.erase i1.1) ↪ Fin c) (g2 : ↥(S.erase i2.1) ↪ Fin c)
    (hg : ∀ x (hx1 : x ∈ S.erase i1.1) (hx2 : x ∈ S.erase i2.1), g1 ⟨x, hx1⟩ = g2 ⟨x, hx2⟩) :
    (⟨i1, g1⟩ : Σ i : ↥S, ↥(S.erase i.1) ↪ Fin c) = ⟨i2, g2⟩ := by
  subst h
  congr 1
  ext x
  exact congrArg Fin.val (hg x.1 x.2 x.2)

def embEraseFun {b c : Nat} {S : Finset (Fin b)} (f : ↥S ↪ Fin (c + 1)) (i : ↥S)
    (hi : f i = Fin.last c) : ↥(S.erase i.1) ↪ Fin c where
  toFun j :=
    let j' : ↥S := ⟨j.1, Finset.mem_of_mem_erase j.2⟩
    have hjne : j' ≠ i := fun heq => Finset.ne_of_mem_erase j.2 (congrArg Subtype.val heq)
    have hne : f j' ≠ Fin.last c := fun heq => hjne (f.injective (heq.trans hi.symm))
    have h1 := (f j').isLt
    have h2 := Fin.val_ne_of_ne hne
    ⟨(f j').val, by simp only [Fin.val_last] at h2; omega⟩
  inj' j1 j2 h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    have h12 : f ⟨j1.1, Finset.mem_of_mem_erase j1.2⟩ = f ⟨j2.1, Finset.mem_of_mem_erase j2.2⟩ := Fin.ext hv
    exact Subtype.ext (congrArg (fun x : ↥S => x.1) (f.injective h12))

lemma embEraseFun_val {b c : Nat} {S : Finset (Fin b)} (f : ↥S ↪ Fin (c + 1)) (i : ↥S)
    (hi : f i = Fin.last c) (j : ↥(S.erase i.1)) :
    (embEraseFun f i hi j).val = (f ⟨j.1, Finset.mem_of_mem_erase j.2⟩).val := rfl

def embLtFun {b c : Nat} {S : Finset (Fin b)} (f : ↥S ↪ Fin (c + 1))
    (h : ¬ ∃ i : ↥S, f i = Fin.last c) : ↥S ↪ Fin c where
  toFun i :=
    have hne : f i ≠ Fin.last c := fun heq => h ⟨i, heq⟩
    have h1 := (f i).isLt
    have h2 := Fin.val_ne_of_ne hne
    ⟨(f i).val, by simp only [Fin.val_last] at h2; omega⟩
  inj' i1 i2 h := f.injective (Fin.ext (by simpa using congrArg Fin.val h))

lemma embLtFun_val {b c : Nat} {S : Finset (Fin b)} (f : ↥S ↪ Fin (c + 1))
    (h : ¬ ∃ i : ↥S, f i = Fin.last c) (i : ↥S) :
    (embLtFun f h i).val = (f i).val := rfl

def embCastFun {b c : Nat} {S : Finset (Fin b)} (g : ↥S ↪ Fin c) : ↥S ↪ Fin (c + 1) where
  toFun i := (g i).castSucc
  inj' i1 i2 h := g.injective (Fin.ext (by simpa using congrArg Fin.val h))

lemma embCastFun_apply {b c : Nat} {S : Finset (Fin b)} (g : ↥S ↪ Fin c) (i : ↥S) :
    embCastFun g i = (g i).castSucc := rfl

def embInrFun {b c : Nat} {S : Finset (Fin b)} (i : ↥S) (g : ↥(S.erase i.1) ↪ Fin c) :
    ↥S ↪ Fin (c + 1) where
  toFun j :=
    if hj : j = i then Fin.last c
    else (g ⟨j.1, Finset.mem_erase.mpr ⟨fun heq => hj (Subtype.ext heq), j.2⟩⟩).castSucc
  inj' j1 j2 h := by
    by_cases h1 : j1 = i <;> by_cases h2 : j2 = i
    · exact h1.trans h2.symm
    · exfalso
      simp only [h1, dite_true, h2, dite_false] at h
      have hlt := (g ⟨j2.1, Finset.mem_erase.mpr ⟨fun heq => h2 (Subtype.ext heq), j2.2⟩⟩).isLt
      have := congrArg Fin.val h
      simp at this; omega
    · exfalso
      simp only [h1, dite_false, h2, dite_true] at h
      have hlt := (g ⟨j1.1, Finset.mem_erase.mpr ⟨fun heq => h1 (Subtype.ext heq), j1.2⟩⟩).isLt
      have := congrArg Fin.val h
      simp at this; omega
    · simp only [h1, dite_false, h2] at h
      have hg := g.injective (Fin.ext (by simpa using congrArg Fin.val h))
      exact Subtype.ext (congrArg (fun x : ↥(S.erase i.1) => x.1) hg)

lemma embInrFun_apply {b c : Nat} {S : Finset (Fin b)} (i : ↥S) (g : ↥(S.erase i.1) ↪ Fin c)
    (j : ↥S) :
    embInrFun i g j =
      if hj : j = i then Fin.last c
      else (g ⟨j.1, Finset.mem_erase.mpr ⟨fun heq => hj (Subtype.ext heq), j.2⟩⟩).castSucc := rfl

noncomputable def embSuccEquiv {b : Nat} (S : Finset (Fin b)) (c : Nat) :
    (↥S ↪ Fin (c + 1)) ≃ (↥S ↪ Fin c) ⊕ Σ i : ↥S, (↥(S.erase i.1) ↪ Fin c) where
  toFun f :=
    if h : ∃ i : ↥S, f i = Fin.last c then
      Sum.inr ⟨Classical.choose h, embEraseFun f (Classical.choose h) (Classical.choose_spec h)⟩
    else
      Sum.inl (embLtFun f h)
  invFun
    | Sum.inl g => embCastFun g
    | Sum.inr ⟨i, g⟩ => embInrFun i g
  left_inv f := by
    by_cases h : ∃ i : ↥S, f i = Fin.last c
    · simp only [h, dite_true]
      ext j
      rw [embInrFun_apply]
      by_cases hj : j = Classical.choose h
      · simp only [hj, dite_true]
        exact congrArg Fin.val (Classical.choose_spec h).symm
      · simp only [hj, dite_false, Fin.val_castSucc]
        rfl
    · simp only [h, dite_false]
      ext j; rfl
  right_inv x := by
    rcases x with g | ⟨i, g⟩
    · have hno : ¬ ∃ i : ↥S, embCastFun g i = Fin.last c := by
        rintro ⟨i, hi⟩
        rw [embCastFun_apply] at hi
        have hlt := (g i).isLt
        have := congrArg Fin.val hi
        simp at this; omega
      dsimp only
      simp only [hno, dite_false]
      refine congrArg Sum.inl ?_
      ext j; rfl
    · have hyes : ∃ j : ↥S, embInrFun i g j = Fin.last c := ⟨i, by simp [embInrFun_apply]⟩
      dsimp only
      simp only [hyes, dite_true]
      refine congrArg Sum.inr ?_
      have hc : Classical.choose hyes = i := by
        have hsp := Classical.choose_spec hyes
        rw [embInrFun_apply] at hsp
        by_contra hne
        simp only [hne, dite_false] at hsp
        have hlt := (g ⟨(Classical.choose hyes).1, Finset.mem_erase.mpr ⟨fun heq => hne (Subtype.ext heq), (Classical.choose hyes).2⟩⟩).isLt
        have := congrArg Fin.val hsp
        simp at this; omega
      refine sigma_ext_emb hc _ _ fun x hx1 hx2 => ?_
      have hxne : (⟨x, Finset.mem_of_mem_erase hx2⟩ : ↥S) ≠ i :=
        fun heq => Finset.ne_of_mem_erase hx2 (congrArg Subtype.val heq)
      ext
      rw [embEraseFun_val, embInrFun_apply]
      simp [hxne]

lemma injVal_eq_sum_emb {R : Type} [CommSemiring R] (b : Nat) (M : Fin b → Nat → R)
    (c : Nat) (S : Finset (Fin b)) :
    injVal b M c S = ∑ f : ↥S ↪ Fin c, ∏ i : ↥S, M i.1 (f i).val := by
  induction c generalizing S with
  | zero =>
      dsimp only [injVal]
      by_cases hS : S = ∅
      · subst hS
        simp only [ite_true]
        let f0 : ↥(∅ : Finset (Fin b)) ↪ Fin 0 :=
          ⟨fun x => absurd x.2 (Finset.notMem_empty _), fun x => absurd x.2 (Finset.notMem_empty _)⟩
        have huniq : ∀ g : ↥(∅ : Finset (Fin b)) ↪ Fin 0, g = f0 := by
          intro g; ext x; exact absurd x.2 (Finset.notMem_empty _)
        rw [Fintype.sum_eq_single f0 (fun g hg => absurd (huniq g) hg)]
        simp
      · simp only [hS, ite_false]
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hempty : ∀ f : ↥S ↪ Fin 0, False := fun f => Fin.elim0 (f ⟨x, hx⟩)
        exact (Finset.sum_eq_zero fun f _ => (hempty f).elim).symm
  | succ c ih =>
      dsimp only [injVal]
      conv_rhs =>
        rw [Fintype.sum_equiv (embSuccEquiv S c)
          (fun f : ↥S ↪ Fin (c + 1) => ∏ i : ↥S, M i.1 (f i).val)
          (fun y => match y with
            | Sum.inl g => ∏ i : ↥S, M i.1 (g i).val
            | Sum.inr ⟨i, g⟩ => M i.1 c * ∏ j : ↥(S.erase i.1), M j.1 (g j).val)
          (fun f => by
            by_cases h : ∃ i : ↥S, f i = Fin.last c
            · simp only [embSuccEquiv, Equiv.coe_fn_mk, h, dite_true]
              set i := Classical.choose h
              have hi : f i = Fin.last c := Classical.choose_spec h
              rw [← Finset.mul_prod_erase Finset.univ (fun x : ↥S => M x.1 (f x).val) (Finset.mem_univ i)]
              rw [hi, Fin.val_last]
              congr 1
              refine Finset.prod_bij (fun (x : ↥S) (hx : x ∈ Finset.univ.erase i) =>
                  (⟨x.1, Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hx).1 (Subtype.ext heq), x.2⟩⟩ : ↥(S.erase i.1)))
                (fun x _ => Finset.mem_univ _)
                (fun x1 _ x2 _ heq => Subtype.ext (congrArg (fun z : ↥(S.erase i.1) => z.1) heq))
                (fun j _ => ⟨⟨j.1, Finset.mem_of_mem_erase j.2⟩,
                  Finset.mem_erase.mpr ⟨fun heq => Finset.ne_of_mem_erase j.2 (congrArg Subtype.val heq), Finset.mem_univ _⟩, rfl⟩)
                (fun x hx => rfl)
            · simp only [embSuccEquiv, Equiv.coe_fn_mk, h, dite_false]
              rfl)]
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      rw [ih S]
      congr 1
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ih (S.erase i.1)]

def prefRows (b i : Nat) : Finset (Fin b) := Finset.univ.filter (fun x : Fin b => x.val < i)

noncomputable def permMatch {R : Type} [CommSemiring R] (m b : Nat)
    (E : Fin (m + b) → Fin (m + b) → R) (A B : Finset (Fin b)) : R :=
  ∑ σ : ↥A ≃ ↥B, ∏ x : ↥A, E (mkL m b x.1) (mkL m b (σ x).1)

lemma equiv_erase_ext {b : Nat} {A B : Finset (Fin b)} {c1 c2 : ↥B} (h : c1 = c2)
    (τ1 : ↥A ≃ ↥(B.erase c1.1)) (τ2 : ↥A ≃ ↥(B.erase c2.1))
    (hτ : ∀ x : ↥A, (τ1 x).1 = (τ2 x).1) :
    (⟨c1, τ1⟩ : Σ c : ↥B, ↥A ≃ ↥(B.erase c.1)) = ⟨c2, τ2⟩ := by
  subst h
  congr 1
  ext x
  exact congrArg Fin.val (hτ x)

noncomputable def equivInsertEquiv {b : Nat} {r0 : Fin b} {A B : Finset (Fin b)} (hr0 : r0 ∉ A) :
    (↥(insert r0 A) ≃ ↥B) ≃ Σ c : ↥B, (↥A ≃ ↥(B.erase c.1)) where
  toFun σ :=
    let c := σ ⟨r0, Finset.mem_insert_self r0 A⟩
    ⟨c,
      { toFun := fun x =>
          have hne : (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ↥(insert r0 A)) ≠ ⟨r0, Finset.mem_insert_self r0 A⟩ :=
            fun heq => hr0 (by
              have hx : x.1 = r0 := congrArg Subtype.val heq
              simpa [hx] using x.2)
          ⟨(σ ⟨x.1, Finset.mem_insert_of_mem x.2⟩).1,
            Finset.mem_erase.mpr ⟨fun heq => hne (σ.injective (Subtype.ext heq)),
              (σ ⟨x.1, Finset.mem_insert_of_mem x.2⟩).2⟩⟩
        invFun := fun y =>
          have hne : (⟨y.1, Finset.mem_of_mem_erase y.2⟩ : ↥B) ≠ c :=
            fun heq => Finset.ne_of_mem_erase y.2 (congrArg Subtype.val heq)
          have hne' : σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ ≠ ⟨r0, Finset.mem_insert_self r0 A⟩ :=
            fun heq => hne (by simpa [c] using congrArg σ heq)
          ⟨(σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).1, by
            rcases Finset.mem_insert.mp (σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).2 with h | h
            · exact absurd (Subtype.ext h) hne'
            · exact h⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }⟩
  invFun p :=
    { toFun := fun x =>
        if hx : x.1 = r0 then p.1
        else ⟨(p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).1,
          Finset.mem_of_mem_erase (p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).2⟩
      invFun := fun y =>
        if hy : y.1 = p.1.1 then ⟨r0, Finset.mem_insert_self r0 A⟩
        else ⟨(p.2.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
          Finset.mem_insert_of_mem (p.2.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
      left_inv := fun x => by
        by_cases hx : x.1 = r0
        · simp [hx]; exact Subtype.ext hx.symm
        · have hyne : (p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).1 ≠ p.1.1 :=
            Finset.ne_of_mem_erase (p.2 _).2
          simp [hx, hyne]
      right_inv := fun y => by
        by_cases hy : y.1 = p.1.1
        · simp [hy]; exact Subtype.ext hy.symm
        · have hxne : (p.2.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1 ≠ r0 :=
            fun heq => hr0 (by simpa [heq] using (p.2.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2)
          simp [hy, hxne] }
  left_inv σ := by
    ext x
    by_cases hx : x.1 = r0
    · have : x = ⟨r0, Finset.mem_insert_self r0 A⟩ := Subtype.ext hx
      subst this; simp
    · simp [hx]
  right_inv p := by
    rcases p with ⟨c, τ⟩
    refine equiv_erase_ext (by simp) _ _ fun x => ?_
    have hx : x.1 ≠ r0 := fun heq => hr0 (by simpa [heq] using x.2)
    simp [hx]

lemma permMatch_insert {R : Type} [CommSemiring R] (m b : Nat)
    (E : Fin (m + b) → Fin (m + b) → R) {r0 : Fin b} {A B : Finset (Fin b)} (hr0 : r0 ∉ A) :
    permMatch m b E (insert r0 A) B =
      ∑ c ∈ B, E (mkL m b r0) (mkL m b c) * permMatch m b E A (B.erase c) := by
  dsimp only [permMatch]
  rw [Fintype.sum_equiv (equivInsertEquiv hr0)
    (fun σ : ↥(insert r0 A) ≃ ↥B => ∏ x : ↥(insert r0 A), E (mkL m b x.1) (mkL m b (σ x).1))
    (fun p : Σ c : ↥B, ↥A ≃ ↥(B.erase c.1) =>
      E (mkL m b r0) (mkL m b p.1.1) * ∏ x : ↥A, E (mkL m b x.1) (mkL m b (p.2 x).1))
    (fun σ => by
      dsimp only [equivInsertEquiv, Equiv.coe_fn_mk]
      let x0 : ↥(insert r0 A) := ⟨r0, Finset.mem_insert_self r0 A⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun x : ↥(insert r0 A) => E (mkL m b x.1) (mkL m b (σ x).1)) (Finset.mem_univ x0)]
      congr 1
      refine Finset.prod_bij (fun (x : ↥(insert r0 A)) (hx : x ∈ Finset.univ.erase x0) =>
          (⟨x.1, (Finset.mem_insert.mp x.2).resolve_left (fun heq => (Finset.mem_erase.mp hx).1 (Subtype.ext heq))⟩ : ↥A))
        (fun x _ => Finset.mem_univ _)
        (fun x1 _ x2 _ heq => Subtype.ext (congrArg (fun z : ↥A => z.1) heq))
        (fun y _ => ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
          Finset.mem_erase.mpr ⟨fun heq => hr0 (by
            have hyr0 : y.1 = r0 := congrArg (fun z : ↥(insert r0 A) => z.1) heq
            rw [← hyr0]; exact y.2), Finset.mem_univ _⟩, rfl⟩)
        (fun x hx => rfl))]
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only
  rw [← Finset.mul_sum]

lemma dpVal_eq_sum_powerset {R : Type} [CommSemiring R] (m b : Nat)
    (E : Fin (m + b) → Fin (m + b) → R) (rowV : Finset (Fin b) → R) :
    ∀ i ≤ b, ∀ Rset Cset : Finset (Fin b), (Rset, Cset) ∈ validPairs b i →
      dpVal m b E rowV i Rset Cset =
        ∑ S0 ∈ (prefRows b i).powerset,
          rowV (S0 ∪ Rset) * permMatch m b E (prefRows b i \ S0) Cset := by
  intro i hi
  induction i with
  | zero =>
      intro Rset Cset hp
      simp only [validPairs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hC : Cset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hp.2)
      subst hC
      have hpref : prefRows b 0 = ∅ := by ext x; simp [prefRows]
      simp only [dpVal, hpref, Finset.powerset_empty, Finset.sum_singleton, Finset.empty_union, Finset.sdiff_empty]
      let σ0 : ↥(∅ : Finset (Fin b)) ≃ ↥(∅ : Finset (Fin b)) := Equiv.refl _
      have huniq : ∀ σ : ↥(∅ : Finset (Fin b)) ≃ ↥(∅ : Finset (Fin b)), σ = σ0 := by
        intro σ; ext x; exact absurd x.2 (Finset.notMem_empty _)
      dsimp only [permMatch]
      rw [Fintype.sum_eq_single σ0 (fun σ hσ => absurd (huniq σ) hσ)]
      simp
  | succ i ih =>
      intro Rset Cset hp
      have hbi : i < b := by omega
      let r0 : Fin b := ⟨i, hbi⟩
      have hpref_succ : prefRows b (i + 1) = insert r0 (prefRows b i) := by
        ext x
        simp only [prefRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, r0]
        omega
      have hr0_not : r0 ∉ prefRows b i := by
        simp [prefRows, r0]
      have hr0_not_R : r0 ∉ Rset := by
        simp only [validPairs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        intro hmem
        have := hp.1 r0 hmem
        simp [r0] at this
      have hpow_split : (insert r0 (prefRows b i)).powerset =
          (prefRows b i).powerset ∪ (prefRows b i).powerset.image (insert r0) :=
        Finset.powerset_insert (prefRows b i) r0
      have hdisj : Disjoint (prefRows b i).powerset ((prefRows b i).powerset.image (insert r0)) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        rw [Finset.mem_image] at h2
        rcases h2 with ⟨S0, _, rfl⟩
        rw [Finset.mem_powerset] at h1
        exact hr0_not (h1 (Finset.mem_insert_self r0 S0))
      rw [hpref_succ, hpow_split, Finset.sum_union hdisj]
      rw [Finset.sum_image (fun S1 h1 S2 h2 heq => by
        rw [Finset.mem_coe, Finset.mem_powerset] at h1 h2
        have hn1 : r0 ∉ S1 := fun h => hr0_not (h1 h)
        have hn2 : r0 ∉ S2 := fun h => hr0_not (h2 h)
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_insert] at hx
        by_cases hxr : x = r0
        · subst hxr; exact ⟨fun h => absurd h hn1, fun h => absurd h hn2⟩
        · simpa [hxr] using hx)]
      have h_in : (∑ S0 ∈ (prefRows b i).powerset,
            rowV (insert r0 S0 ∪ Rset) * permMatch m b E (insert r0 (prefRows b i) \ insert r0 S0) Cset) =
          if Cset.card ≤ i then dpVal m b E rowV i (insert r0 Rset) Cset else 0 := by
        have hsimp : ∑ S0 ∈ (prefRows b i).powerset,
              rowV (insert r0 S0 ∪ Rset) * permMatch m b E (insert r0 (prefRows b i) \ insert r0 S0) Cset =
            ∑ S0 ∈ (prefRows b i).powerset,
              rowV (S0 ∪ insert r0 Rset) * permMatch m b E (prefRows b i \ S0) Cset := by
          refine Finset.sum_congr rfl fun S0 hS0 => ?_
          rw [Finset.mem_powerset] at hS0
          have hn0 : r0 ∉ S0 := fun h => hr0_not (hS0 h)
          have h1 : insert r0 S0 ∪ Rset = S0 ∪ insert r0 Rset := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          have h2 : insert r0 (prefRows b i) \ insert r0 S0 = prefRows b i \ S0 := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxa, hxb⟩
              · exact absurd (Or.inl rfl) hxb
              · exact ⟨hxa, fun hx => hxb (Or.inr hx)⟩
            · rintro ⟨hxa, hxb⟩
              refine ⟨Or.inr hxa, ?_⟩
              rintro (rfl | hx)
              · exact hr0_not hxa
              · exact hxb hx
          rw [h1, h2]
        rw [hsimp]
        by_cases hc : Cset.card ≤ i
        · simp only [hc, ite_true]
          exact (ih (by omega) (insert r0 Rset) Cset (validPairs_insert hbi hp hc)).symm
        · simp only [hc, ite_false]
          refine Finset.sum_eq_zero fun S0 _ => ?_
          have hcard_lt : (prefRows b i \ S0).card < Cset.card := by
            have hle1 : (prefRows b i \ S0).card ≤ (prefRows b i).card := Finset.card_le_card Finset.sdiff_subset
            have hle2 : (prefRows b i).card ≤ i := by
              let f : Fin i ↪ Fin b := ⟨fun x => ⟨x.1, by omega⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
              have himg : prefRows b i ⊆ Finset.univ.map f := by
                intro x hx
                simp only [prefRows, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                simp only [Finset.mem_map, Finset.mem_univ, true_and, f]
                exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
              exact (Finset.card_le_card himg).trans (by rw [Finset.card_map, Finset.card_fin])
            omega
          have hzero : permMatch m b E (prefRows b i \ S0) Cset = 0 := by
            dsimp only [permMatch]
            have hempty : ∀ σ : ↥(prefRows b i \ S0) ≃ ↥Cset, False := fun σ => by
              have hcard := Fintype.card_congr σ
              simp only [Fintype.card_coe] at hcard
              omega
            exact Finset.sum_eq_zero fun σ _ => (hempty σ).elim
          rw [hzero, mul_zero]
      have h_out : (∑ S0 ∈ (prefRows b i).powerset,
            rowV (S0 ∪ Rset) * permMatch m b E (insert r0 (prefRows b i) \ S0) Cset) =
          ∑ c ∈ Cset, E (mkL m b r0) (mkL m b c) * dpVal m b E rowV i Rset (Cset.erase c) := by
        have hperm_step : ∀ S0 ∈ (prefRows b i).powerset,
            permMatch m b E (insert r0 (prefRows b i) \ S0) Cset =
              ∑ c ∈ Cset, E (mkL m b r0) (mkL m b c) * permMatch m b E (prefRows b i \ S0) (Cset.erase c) := by
          intro S0 hS0
          rw [Finset.mem_powerset] at hS0
          have hn0 : r0 ∉ S0 := fun h => hr0_not (hS0 h)
          have hsdiff : insert r0 (prefRows b i) \ S0 = insert r0 (prefRows b i \ S0) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hnx⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hnx⟩
            · rintro (rfl | ⟨hx, hnx⟩)
              · exact ⟨Or.inl rfl, hn0⟩
              · exact ⟨Or.inr hx, hnx⟩
          rw [hsdiff]
          exact permMatch_insert m b E (fun h => hr0_not (Finset.mem_sdiff.mp h).1)
        calc ∑ S0 ∈ (prefRows b i).powerset,
              rowV (S0 ∪ Rset) * permMatch m b E (insert r0 (prefRows b i) \ S0) Cset
            = ∑ S0 ∈ (prefRows b i).powerset,
                rowV (S0 ∪ Rset) * ∑ c ∈ Cset, E (mkL m b r0) (mkL m b c) * permMatch m b E (prefRows b i \ S0) (Cset.erase c) := by
                refine Finset.sum_congr rfl fun S0 hS0 => by rw [hperm_step S0 hS0]
          _ = ∑ S0 ∈ (prefRows b i).powerset, ∑ c ∈ Cset,
                E (mkL m b r0) (mkL m b c) * (rowV (S0 ∪ Rset) * permMatch m b E (prefRows b i \ S0) (Cset.erase c)) := by
                refine Finset.sum_congr rfl fun S0 _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => by ring
          _ = ∑ c ∈ Cset, E (mkL m b r0) (mkL m b c) *
                ∑ S0 ∈ (prefRows b i).powerset, rowV (S0 ∪ Rset) * permMatch m b E (prefRows b i \ S0) (Cset.erase c) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum]
          _ = ∑ c ∈ Cset, E (mkL m b r0) (mkL m b c) * dpVal m b E rowV i Rset (Cset.erase c) := by
                refine Finset.sum_congr rfl fun c hc => ?_
                rw [ih (by omega) Rset (Cset.erase c) (validPairs_erase hp hc)]
      dsimp only [dpVal]
      simp only [hbi, dite_true]
      rw [h_out, h_in, add_comm]

def splitEquiv (m b : Nat) : Fin (m + b) ≃ Fin b ⊕ Fin m where
  toFun x := if hx : x.val < b then Sum.inl ⟨x.val, hx⟩ else Sum.inr ⟨x.val - b, by omega⟩
  invFun := Sum.elim (mkL m b) (mkR m b)
  left_inv x := by
    by_cases hx : x.val < b
    · simp [hx, mkL]
    · simp only [hx, dite_false, Sum.elim_inr]
      exact Fin.ext (by dsimp [mkR]; omega)
  right_inv y := by
    rcases y with i | r
    · simp [mkL]
    · dsimp only [Sum.elim, mkR]
      have : ¬ b + r.val < b := by omega
      simp only [this, dite_false]
      congr 1; exact Fin.ext (by dsimp; omega)

def BOf (m b : Nat) (π : Equiv.Perm (Fin (m + b))) : Finset (Fin b) :=
  Finset.univ.filter (fun j : Fin b => (π.symm (mkL m b j)).val < b)

def SOf (m b : Nat) (π : Equiv.Perm (Fin (m + b))) : Finset (Fin b) :=
  Finset.univ.filter (fun i : Fin b => b ≤ (π (mkL m b i)).val)

noncomputable def permFiberEquiv1 (m b : Nat) :
    Equiv.Perm (Fin (m + b)) ≃
      Σ p : Finset (Fin b) × Finset (Fin b),
        { π : Equiv.Perm (Fin (m + b)) // BOf m b π = p.1 ∧ SOf m b π = p.2 } where
  toFun π := ⟨(BOf m b π, SOf m b π), ⟨π, rfl, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨B, S⟩, ⟨π, h1, h2⟩⟩; cases h1; cases h2; rfl

def fOf {m b : Nat} {S : Finset (Fin b)} (π : Equiv.Perm (Fin (m + b))) (hS : SOf m b π = S) :
    ↥S ↪ Fin m where
  toFun i :=
    have hi : b ≤ (π (mkL m b i.1)).val := by
      have hm : i.1 ∈ SOf m b π := by rw [hS]; exact i.2
      exact (Finset.mem_filter.mp hm).2
    have hlt := (π (mkL m b i.1)).isLt
    ⟨(π (mkL m b i.1)).val - b, by omega⟩
  inj' i1 i2 h := by
    have hi1 : b ≤ (π (mkL m b i1.1)).val := by
      have hm : i1.1 ∈ SOf m b π := by rw [hS]; exact i1.2
      exact (Finset.mem_filter.mp hm).2
    have hi2 : b ≤ (π (mkL m b i2.1)).val := by
      have hm : i2.1 ∈ SOf m b π := by rw [hS]; exact i2.2
      exact (Finset.mem_filter.mp hm).2
    have hv := congrArg Fin.val h
    dsimp only at hv
    have heq : π (mkL m b i1.1) = π (mkL m b i2.1) := Fin.ext (by omega)
    exact Subtype.ext (Fin.ext (by simpa [mkL] using congrArg Fin.val (π.injective heq)))

def gOf {m b : Nat} {B : Finset (Fin b)} (π : Equiv.Perm (Fin (m + b))) (hB : BOf m b π = B) :
    ↥(Finset.univ \ B) ↪ Fin m where
  toFun j :=
    have hj : b ≤ (π.symm (mkL m b j.1)).val := by
      have hm : j.1 ∉ BOf m b π := by rw [hB]; exact (Finset.mem_sdiff.mp j.2).2
      simp only [BOf, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      exact hm
    have hlt := (π.symm (mkL m b j.1)).isLt
    ⟨(π.symm (mkL m b j.1)).val - b, by omega⟩
  inj' j1 j2 h := by
    have hj1 : b ≤ (π.symm (mkL m b j1.1)).val := by
      have hm : j1.1 ∉ BOf m b π := by rw [hB]; exact (Finset.mem_sdiff.mp j1.2).2
      simp only [BOf, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm; exact hm
    have hj2 : b ≤ (π.symm (mkL m b j2.1)).val := by
      have hm : j2.1 ∉ BOf m b π := by rw [hB]; exact (Finset.mem_sdiff.mp j2.2).2
      simp only [BOf, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm; exact hm
    have hv := congrArg Fin.val h
    dsimp only at hv
    have heq : π.symm (mkL m b j1.1) = π.symm (mkL m b j2.1) := Fin.ext (by omega)
    exact Subtype.ext (Fin.ext (by simpa [mkL] using congrArg Fin.val (π.symm.injective heq)))

lemma fOf_val {m b : Nat} {S : Finset (Fin b)} (π : Equiv.Perm (Fin (m + b))) (hS : SOf m b π = S)
    (i : ↥S) : (fOf π hS i).val = (π (mkL m b i.1)).val - b := rfl

lemma gOf_val {m b : Nat} {B : Finset (Fin b)} (π : Equiv.Perm (Fin (m + b))) (hB : BOf m b π = B)
    (j : ↥(Finset.univ \ B)) : (gOf π hB j).val = (π.symm (mkL m b j.1)).val - b := rfl

lemma sigma_ext_fg {m b : Nat} {B S : Finset (Fin b)}
    {f1 f2 : ↥S ↪ Fin m} {g1 g2 : ↥(Finset.univ \ B) ↪ Fin m}
    (hf : f1 = f2) (hg : g1 = g2)
    (π1 : { π : Equiv.Perm (Fin (m + b)) //
      BOf m b π = B ∧ SOf m b π = S ∧
      (∀ i : ↥S, π (mkL m b i.1) = mkR m b (f1 i)) ∧
      (∀ j : ↥(Finset.univ \ B), π.symm (mkL m b j.1) = mkR m b (g1 j)) })
    (π2 : { π : Equiv.Perm (Fin (m + b)) //
      BOf m b π = B ∧ SOf m b π = S ∧
      (∀ i : ↥S, π (mkL m b i.1) = mkR m b (f2 i)) ∧
      (∀ j : ↥(Finset.univ \ B), π.symm (mkL m b j.1) = mkR m b (g2 j)) })
    (hπ : π1.1 = π2.1) :
    (⟨(f1, g1), π1⟩ : Σ p : (↥S ↪ Fin m) × (↥(Finset.univ \ B) ↪ Fin m),
      { π : Equiv.Perm (Fin (m + b)) //
        BOf m b π = B ∧ SOf m b π = S ∧
        (∀ i : ↥S, π (mkL m b i.1) = mkR m b (p.1 i)) ∧
        (∀ j : ↥(Finset.univ \ B), π.symm (mkL m b j.1) = mkR m b (p.2 j)) }) =
    ⟨(f2, g2), π2⟩ := by
  subst hf; subst hg
  congr 1
  exact Subtype.ext hπ

noncomputable def permFiberEquiv2 (m b : Nat) (B S : Finset (Fin b)) :
    { π : Equiv.Perm (Fin (m + b)) // BOf m b π = B ∧ SOf m b π = S } ≃
      Σ p : (↥S ↪ Fin m) × (↥(Finset.univ \ B) ↪ Fin m),
        { π : Equiv.Perm (Fin (m + b)) //
            BOf m b π = B ∧ SOf m b π = S ∧
            (∀ i : ↥S, π (mkL m b i.1) = mkR m b (p.1 i)) ∧
            (∀ j : ↥(Finset.univ \ B), π.symm (mkL m b j.1) = mkR m b (p.2 j)) } where
  toFun π :=
    ⟨(fOf π.1 π.2.2, gOf π.1 π.2.1), ⟨π.1, π.2.1, π.2.2,
      fun i => by
        have hi : i.1 ∈ SOf m b π.1 := by rw [π.2.2]; exact i.2
        have hge := (Finset.mem_filter.mp hi).2
        exact Fin.ext (by simp only [mkR, fOf_val]; omega),
      fun j => by
        have hj : j.1 ∉ BOf m b π.1 := by rw [π.2.1]; exact (Finset.mem_sdiff.mp j.2).2
        simp only [BOf, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact Fin.ext (by simp only [mkR, gOf_val]; omega)⟩⟩
  invFun q := ⟨q.2.1, q.2.2.1, q.2.2.2.1⟩
  left_inv _ := Subtype.ext rfl
  right_inv q := by
    rcases q with ⟨⟨f, g⟩, ⟨π, hB, hS, hf, hg⟩⟩
    refine sigma_ext_fg ?_ ?_ _ _ rfl
    · ext i; dsimp only; rw [fOf_val]; have := congrArg Fin.val (hf i); simp [mkR] at this; omega
    · ext j; dsimp only; rw [gOf_val]; have := congrArg Fin.val (hg j); simp [mkR] at this; omega

noncomputable def pieceFwd {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f)) :
    Fin b ⊕ Fin m → Fin b ⊕ Fin m
  | Sum.inl i =>
      if hi : i ∈ S then Sum.inr (f ⟨i, hi⟩)
      else Sum.inl (σ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1
  | Sum.inr r =>
      if hr : ∃ j : ↥(Finset.univ \ B), g j = r then
        Sum.inl (Classical.choose hr).1
      else
        Sum.inr (τ ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
          rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩
          exact hr ⟨j, hj⟩⟩⟩).1

noncomputable def pieceBwd {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f)) :
    Fin b ⊕ Fin m → Fin b ⊕ Fin m
  | Sum.inl j =>
      if hj : j ∈ B then Sum.inl (σ.symm ⟨j, hj⟩).1
      else Sum.inr (g ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  | Sum.inr c =>
      if hc : ∃ i : ↥S, f i = c then
        Sum.inl (Classical.choose hc).1
      else
        Sum.inr (τ.symm ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
          rcases Finset.mem_map.mp hm with ⟨i, _, hi⟩
          exact hc ⟨i, hi⟩⟩⟩).1

lemma pieceBwd_pieceFwd {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f))
    (x : Fin b ⊕ Fin m) :
    pieceBwd f g σ τ (pieceFwd f g σ τ x) = x := by
  rcases x with i | r
  · by_cases hi : i ∈ S
    · simp only [pieceFwd, hi, dite_true, pieceBwd]
      have hc : ∃ i' : ↥S, f i' = f ⟨i, hi⟩ := ⟨⟨i, hi⟩, rfl⟩
      simp only [hc, dite_true]
      have hch : Classical.choose hc = ⟨i, hi⟩ := f.injective (Classical.choose_spec hc)
      rw [hch]
    · simp only [pieceFwd, hi, dite_false, pieceBwd]
      have hj : (σ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1 ∈ B := (σ _).2
      simp [hj]
  · by_cases hr : ∃ j : ↥(Finset.univ \ B), g j = r
    · simp only [pieceFwd, hr, dite_true, pieceBwd]
      have hj : (Classical.choose hr).1 ∉ B := (Finset.mem_sdiff.mp (Classical.choose hr).2).2
      simp only [hj, dite_false]
      have hch : (⟨(Classical.choose hr).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩ :
          ↥(Finset.univ \ B)) = Classical.choose hr := Subtype.ext rfl
      rw [hch, Classical.choose_spec hr]
    · simp only [pieceFwd, hr, dite_false, pieceBwd]
      let r0 : ↥(Finset.univ \ Finset.univ.map g) := ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
        rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩
        exact hr ⟨j, hj⟩⟩⟩
      let c := τ r0
      have hc : ¬ ∃ i : ↥S, f i = c.1 := by
        rintro ⟨i, hi⟩
        exact (Finset.mem_sdiff.mp c.2).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
      split_ifs with h
      · exact absurd h hc
      · have hc2 : (⟨c.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
            rcases Finset.mem_map.mp hm with ⟨i, _, hi⟩
            exact h ⟨i, hi⟩⟩⟩ : ↥(Finset.univ \ Finset.univ.map f)) = c := Subtype.ext rfl
        rw [hc2]
        exact congrArg Sum.inr (congrArg Subtype.val (τ.symm_apply_apply r0))

lemma pieceFwd_pieceBwd {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f))
    (y : Fin b ⊕ Fin m) :
    pieceFwd f g σ τ (pieceBwd f g σ τ y) = y := by
  rcases y with j | c
  · by_cases hj : j ∈ B
    · simp only [pieceBwd, hj, dite_true, pieceFwd]
      have hi : (σ.symm ⟨j, hj⟩).1 ∉ S := (Finset.mem_sdiff.mp (σ.symm ⟨j, hj⟩).2).2
      simp [hi]
    · simp only [pieceBwd, hj, dite_false, pieceFwd]
      have hr : ∃ j' : ↥(Finset.univ \ B), g j' = g ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩ :=
        ⟨⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩, rfl⟩
      simp only [hr, dite_true]
      have hch : Classical.choose hr = ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩ :=
        g.injective (Classical.choose_spec hr)
      rw [hch]
  · by_cases hc : ∃ i : ↥S, f i = c
    · simp only [pieceBwd, hc, dite_true, pieceFwd]
      have hi : (Classical.choose hc).1 ∈ S := (Classical.choose hc).2
      simp only [hi, dite_true]
      have hch : (⟨(Classical.choose hc).1, hi⟩ : ↥S) = Classical.choose hc := Subtype.ext rfl
      rw [hch, Classical.choose_spec hc]
    · simp only [pieceBwd, hc, dite_false, pieceFwd]
      let c0 : ↥(Finset.univ \ Finset.univ.map f) := ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
        rcases Finset.mem_map.mp hm with ⟨i, _, hi⟩
        exact hc ⟨i, hi⟩⟩⟩
      let r := τ.symm c0
      have hr : ¬ ∃ j : ↥(Finset.univ \ B), g j = r.1 := by
        rintro ⟨j, hj⟩
        exact (Finset.mem_sdiff.mp r.2).2 (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
      split_ifs with h
      · exact absurd h hr
      · have hr2 : (⟨r.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
            rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩
            exact h ⟨j, hj⟩⟩⟩ : ↥(Finset.univ \ Finset.univ.map g)) = r := Subtype.ext rfl
        rw [hr2]
        exact congrArg Sum.inr (congrArg Subtype.val (τ.apply_symm_apply c0))

noncomputable def permFromPieces {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f)) :
    Equiv.Perm (Fin (m + b)) :=
  (splitEquiv m b).trans
    (Equiv.trans
      ⟨pieceFwd f g σ τ, pieceBwd f g σ τ, pieceBwd_pieceFwd f g σ τ, pieceFwd_pieceBwd f g σ τ⟩
      (splitEquiv m b).symm)

lemma permFromPieces_mkL_mem {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f))
    (i : ↥S) :
    permFromPieces f g σ τ (mkL m b i.1) = mkR m b (f i) := by
  simp only [permFromPieces, Equiv.trans_apply, splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    mkL, Fin.isLt, dite_true, pieceFwd, i.2, Sum.elim_inr]

lemma permFromPieces_mkL_notMem {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f))
    {i : Fin b} (hi : i ∉ S) :
    permFromPieces f g σ τ (mkL m b i) =
      mkL m b (σ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1 := by
  simp only [permFromPieces, Equiv.trans_apply, splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    mkL, Fin.isLt, dite_true, pieceFwd, hi, dite_false, Sum.elim_inl]

lemma permFromPieces_mkR_mem {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f))
    (j : ↥(Finset.univ \ B)) :
    permFromPieces f g σ τ (mkR m b (g j)) = mkL m b j.1 := by
  have h1 : ¬ (mkR m b (g j)).val < b := by simp [mkR]
  have hr : ∃ j' : ↥(Finset.univ \ B), g j' = g j := ⟨j, rfl⟩
  have hch : Classical.choose hr = j := g.injective (Classical.choose_spec hr)
  simp only [permFromPieces, Equiv.trans_apply, splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    h1, dite_false]
  have hsub : (⟨(mkR m b (g j)).val - b, by dsimp [mkR]; omega⟩ : Fin m) = g j := by
    ext; dsimp [mkR]; omega
  rw [hsub]
  simp only [pieceFwd, hr, dite_true, hch, Sum.elim_inl]

lemma permFromPieces_mkR_notMem {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f))
    (r : ↥(Finset.univ \ Finset.univ.map g)) :
    permFromPieces f g σ τ (mkR m b r.1) = mkR m b (τ r).1 := by
  have h1 : ¬ (mkR m b r.1).val < b := by simp [mkR]
  have hr : ¬ ∃ j : ↥(Finset.univ \ B), g j = r.1 := by
    rintro ⟨j, hj⟩
    exact (Finset.mem_sdiff.mp r.2).2 (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
  simp only [permFromPieces, Equiv.trans_apply, splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    h1, dite_false]
  have hsub : (⟨(mkR m b r.1).val - b, by dsimp [mkR]; omega⟩ : Fin m) = r.1 := by
    ext; dsimp [mkR]; omega
  rw [hsub]
  simp only [pieceFwd, hr, dite_false, Sum.elim_inr]

lemma permFromPieces_symm_mkL_mem {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f))
    {j : Fin b} (hj : j ∈ B) :
    (permFromPieces f g σ τ).symm (mkL m b j) = mkL m b (σ.symm ⟨j, hj⟩).1 := by
  rw [Equiv.symm_apply_eq]
  have hi : (σ.symm ⟨j, hj⟩).1 ∉ S := (Finset.mem_sdiff.mp (σ.symm ⟨j, hj⟩).2).2
  rw [permFromPieces_mkL_notMem f g σ τ hi]
  congr 1
  have hsub : (⟨(σ.symm ⟨j, hj⟩).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ : ↥(Finset.univ \ S)) =
      σ.symm ⟨j, hj⟩ := Subtype.ext rfl
  rw [hsub, σ.apply_symm_apply]

lemma permFromPieces_symm_mkL_notMem {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f))
    (j : ↥(Finset.univ \ B)) :
    (permFromPieces f g σ τ).symm (mkL m b j.1) = mkR m b (g j) := by
  rw [Equiv.symm_apply_eq, permFromPieces_mkR_mem]

lemma permFromPieces_BOf {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f)) :
    BOf m b (permFromPieces f g σ τ) = B := by
  ext j
  simp only [BOf, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j ∈ B
  · rw [permFromPieces_symm_mkL_mem f g σ τ hj]
    exact ⟨fun _ => hj, fun _ => ((σ.symm ⟨j, hj⟩).1).isLt⟩
  · have hjm : j ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
    rw [permFromPieces_symm_mkL_notMem f g σ τ ⟨j, hjm⟩]
    simp only [mkR]
    constructor
    · intro hlt; omega
    · intro hmem; exact absurd hmem hj

lemma permFromPieces_SOf {m b : Nat} {B S : Finset (Fin b)}
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f)) :
    SOf m b (permFromPieces f g σ τ) = S := by
  ext i
  simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ S
  · rw [permFromPieces_mkL_mem f g σ τ ⟨i, hi⟩]
    simp only [mkR]
    exact ⟨fun _ => hi, fun _ => Nat.le_add_right b _⟩
  · rw [permFromPieces_mkL_notMem f g σ τ hi]
    simp only [mkL]
    constructor
    · intro hge; have := (σ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1.isLt; omega
    · intro hmem; exact absurd hmem hi

lemma pi_mkR_ge {m b : Nat} {B : Finset (Fin b)} {g : ↥(Finset.univ \ B) ↪ Fin m}
    (π : Equiv.Perm (Fin (m + b))) (hB : BOf m b π = B)
    (hg : ∀ j : ↥(Finset.univ \ B), π.symm (mkL m b j.1) = mkR m b (g j))
    (r : ↥(Finset.univ \ Finset.univ.map g)) :
    b ≤ (π (mkR m b r.1)).val := by
  by_contra hlt
  simp only [not_le] at hlt
  let j : Fin b := ⟨(π (mkR m b r.1)).val, hlt⟩
  have hmk : π (mkR m b r.1) = mkL m b j := Fin.ext rfl
  have hsymm : π.symm (mkL m b j) = mkR m b r.1 := π.symm_apply_eq.mpr hmk.symm
  have hjB : j ∉ B := by
    rw [← hB]
    simp only [BOf, Finset.mem_filter, Finset.mem_univ, true_and, hsymm, mkR, not_lt]
    omega
  have hgr : g ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩⟩ = r.1 := by
    have h1 := hg ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩⟩
    rw [hsymm] at h1
    exact Fin.ext (by simpa [mkR] using congrArg Fin.val h1.symm)
  exact (Finset.mem_sdiff.mp r.2).2 (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hgr⟩)

lemma pi_symm_mkR_ge {m b : Nat} {S : Finset (Fin b)} {f : ↥S ↪ Fin m}
    (π : Equiv.Perm (Fin (m + b))) (hS : SOf m b π = S)
    (hf : ∀ i : ↥S, π (mkL m b i.1) = mkR m b (f i))
    (c : ↥(Finset.univ \ Finset.univ.map f)) :
    b ≤ (π.symm (mkR m b c.1)).val := by
  by_contra hlt
  simp only [not_le] at hlt
  let i : Fin b := ⟨(π.symm (mkR m b c.1)).val, hlt⟩
  have hmk : π.symm (mkR m b c.1) = mkL m b i := Fin.ext rfl
  have hfwd : π (mkL m b i) = mkR m b c.1 := π.eq_symm_apply.mp hmk.symm
  have hiS : i ∈ S := by
    rw [← hS]
    simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and, hfwd, mkR]
    omega
  have hfc : f ⟨i, hiS⟩ = c.1 := by
    have h1 := hf ⟨i, hiS⟩
    rw [hfwd] at h1
    exact Fin.ext (by simpa [mkR] using congrArg Fin.val h1.symm)
  exact (Finset.mem_sdiff.mp c.2).2 (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hfc⟩)

lemma mkL_lt {m b : Nat} (x : Fin (m + b)) (hx : x.val < b) :
    mkL m b ⟨x.val, hx⟩ = x := Fin.ext rfl

lemma mkR_sub {m b : Nat} (x : Fin (m + b)) (hge : b ≤ x.val) (hlt : x.val - b < m) :
    mkR m b ⟨x.val - b, hlt⟩ = x := Fin.ext (by dsimp [mkR]; omega)

def σOf {m b : Nat} {B S : Finset (Fin b)} (π : Equiv.Perm (Fin (m + b)))
    (hB : BOf m b π = B) (hS : SOf m b π = S) :
    ↥(Finset.univ \ S) ≃ ↥B where
  toFun i :=
    have hiS : i.1 ∉ SOf m b π := by rw [hS]; exact (Finset.mem_sdiff.mp i.2).2
    have hlt : (π (mkL m b i.1)).val < b := by
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hiS
      exact hiS
    have hm : ⟨(π (mkL m b i.1)).val, hlt⟩ ∈ B := by
      rw [← hB]
      simp only [BOf, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mkL_lt _ hlt, π.symm_apply_apply]
      exact i.1.isLt
    ⟨⟨(π (mkL m b i.1)).val, hlt⟩, hm⟩
  invFun j :=
    have hjB : j.1 ∈ BOf m b π := by rw [hB]; exact j.2
    have hlt : (π.symm (mkL m b j.1)).val < b := (Finset.mem_filter.mp hjB).2
    have hm : ⟨(π.symm (mkL m b j.1)).val, hlt⟩ ∈ Finset.univ \ S := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hS]
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      rw [mkL_lt _ hlt, π.apply_symm_apply]
      exact j.1.isLt
    ⟨⟨(π.symm (mkL m b j.1)).val, hlt⟩, hm⟩
  left_inv i := by
    refine Subtype.ext (Fin.ext ?_)
    dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [mkL_lt _ _, π.symm_apply_apply]
    rfl
  right_inv j := by
    refine Subtype.ext (Fin.ext ?_)
    dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [mkL_lt _ _, π.apply_symm_apply]
    rfl

def τOf {m b : Nat} {B S : Finset (Fin b)} {f : ↥S ↪ Fin m} {g : ↥(Finset.univ \ B) ↪ Fin m}
    (π : Equiv.Perm (Fin (m + b))) (hB : BOf m b π = B) (hS : SOf m b π = S)
    (hf : ∀ i : ↥S, π (mkL m b i.1) = mkR m b (f i))
    (hg : ∀ j : ↥(Finset.univ \ B), π.symm (mkL m b j.1) = mkR m b (g j)) :
    ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f) where
  toFun r :=
    have hge := pi_mkR_ge π hB hg r
    have hlt := (π (mkR m b r.1)).isLt
    let c : Fin m := ⟨(π (mkR m b r.1)).val - b, by omega⟩
    have hc : c ∉ Finset.univ.map f := by
      intro hm
      rcases Finset.mem_map.mp hm with ⟨i, _, hi⟩
      have heq1 : π (mkL m b i.1) = mkR m b c := by rw [hf i, hi]
      have heq2 : π (mkR m b r.1) = mkR m b c := Fin.ext (by
        change (π (mkR m b r.1)).val = b + ((π (mkR m b r.1)).val - b); omega)
      have heq3 := π.injective (heq1.trans heq2.symm)
      have hv := congrArg Fin.val heq3
      dsimp [mkL, mkR] at hv
      omega
    ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩⟩
  invFun c :=
    have hge := pi_symm_mkR_ge π hS hf c
    have hlt := (π.symm (mkR m b c.1)).isLt
    let r : Fin m := ⟨(π.symm (mkR m b c.1)).val - b, by omega⟩
    have hr : r ∉ Finset.univ.map g := by
      intro hm
      rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩
      have heq1 : π.symm (mkL m b j.1) = mkR m b r := by rw [hg j, hj]
      have heq2 : π.symm (mkR m b c.1) = mkR m b r := Fin.ext (by
        change (π.symm (mkR m b c.1)).val = b + ((π.symm (mkR m b c.1)).val - b); omega)
      have heq3 := π.symm.injective (heq1.trans heq2.symm)
      have hv := congrArg Fin.val heq3
      dsimp [mkL, mkR] at hv
      omega
    ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩
  left_inv r := by
    refine Subtype.ext (Fin.ext ?_)
    dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    have hge := pi_mkR_ge π hB hg r
    rw [mkR_sub _ hge _, π.symm_apply_apply]
    dsimp [mkR]; omega
  right_inv c := by
    refine Subtype.ext (Fin.ext ?_)
    dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    have hge := pi_symm_mkR_ge π hS hf c
    rw [mkR_sub _ hge _, π.apply_symm_apply]
    dsimp [mkR]; omega

noncomputable def permFiberEquiv3 (m b : Nat) (B S : Finset (Fin b))
    (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m) :
    { π : Equiv.Perm (Fin (m + b)) //
        BOf m b π = B ∧ SOf m b π = S ∧
        (∀ i : ↥S, π (mkL m b i.1) = mkR m b (f i)) ∧
        (∀ j : ↥(Finset.univ \ B), π.symm (mkL m b j.1) = mkR m b (g j)) } ≃
      (↥(Finset.univ \ S) ≃ ↥B) ×
      (↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f)) where
  toFun q := (σOf q.1 q.2.1 q.2.2.1, τOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  invFun p :=
    ⟨permFromPieces f g p.1 p.2,
      permFromPieces_BOf f g p.1 p.2,
      permFromPieces_SOf f g p.1 p.2,
      permFromPieces_mkL_mem f g p.1 p.2,
      permFromPieces_symm_mkL_notMem f g p.1 p.2⟩
  left_inv q := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    dsimp only
    by_cases hx : x.val < b
    · have hmk : x = mkL m b ⟨x.val, hx⟩ := Fin.ext rfl
      rw [hmk]
      by_cases hi : (⟨x.val, hx⟩ : Fin b) ∈ S
      · rw [permFromPieces_mkL_mem _ _ _ _ ⟨⟨x.val, hx⟩, hi⟩]
        exact (q.2.2.2.1 ⟨⟨x.val, hx⟩, hi⟩).symm
      · rw [permFromPieces_mkL_notMem _ _ _ _ hi]
        refine Fin.ext ?_
        dsimp [σOf, mkL]; rfl
    · have hlt := x.isLt
      let r : Fin m := ⟨x.val - b, by omega⟩
      have hmk : x = mkR m b r := Fin.ext (by dsimp [r, mkR]; omega)
      rw [hmk]
      by_cases hr : r ∈ Finset.univ.map g
      · rcases Finset.mem_map.mp hr with ⟨j, _, hj⟩
        rw [← hj, permFromPieces_mkR_mem]
        have hq := q.2.2.2.2 j
        exact (q.1.eq_symm_apply.mp hq.symm).symm
      · have hrm : r ∈ Finset.univ \ Finset.univ.map g := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩
        rw [permFromPieces_mkR_notMem _ _ _ _ ⟨r, hrm⟩]
        refine Fin.ext ?_
        have hge := pi_mkR_ge q.1 q.2.1 q.2.2.2.2 ⟨r, hrm⟩
        have hge' : b ≤ (q.1 (mkR m b r)).val := hge
        change b + ((q.1 (mkR m b r)).val - b) = (q.1 (mkR m b r)).val
        omega
  right_inv p := by
    rcases p with ⟨σ, τ⟩
    refine Prod.ext ?_ ?_
    · refine Equiv.ext fun i => Subtype.ext (Fin.ext ?_)
      dsimp only [σOf, Equiv.coe_fn_mk]
      have hi : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
      rw [permFromPieces_mkL_notMem f g σ τ hi]
      have hsub : (⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ : ↥(Finset.univ \ S)) = i :=
        Subtype.ext rfl
      rw [hsub]
      rfl
    · refine Equiv.ext fun r => Subtype.ext (Fin.ext ?_)
      dsimp only [τOf, Equiv.coe_fn_mk]
      rw [permFromPieces_mkR_notMem f g σ τ r]
      simp only [mkR]
      omega

lemma prod_permFromPieces_eq {R : Type} [CommSemiring R] (m b : Nat)
    (E : Fin (m + b) → Fin (m + b) → R)
    (hcore : ∀ r c : Fin m, E (mkR m b r) (mkR m b c) = 1)
    {B S : Finset (Fin b)} (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m)
    (σ : ↥(Finset.univ \ S) ≃ ↥B)
    (τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f)) :
    (∏ x : Fin (m + b), E x (permFromPieces f g σ τ x)) =
      (∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
      (∏ i : ↥(Finset.univ \ S), E (mkL m b i.1) (mkL m b (σ i).1)) *
      (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1)) := by
  rw [← Fintype.prod_equiv (splitEquiv m b).symm
    (fun y : Fin b ⊕ Fin m => E ((splitEquiv m b).symm y) (permFromPieces f g σ τ ((splitEquiv m b).symm y)))
    (fun x : Fin (m + b) => E x (permFromPieces f g σ τ x))
    (fun _ => rfl)]
  rw [Fintype.prod_sum_type]
  have h1 : (∏ i : Fin b, E ((splitEquiv m b).symm (Sum.inl i))
        (permFromPieces f g σ τ ((splitEquiv m b).symm (Sum.inl i)))) =
      (∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
      (∏ i : ↥(Finset.univ \ S), E (mkL m b i.1) (mkL m b (σ i).1)) := by
    dsimp only [splitEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl]
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    rw [mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [permFromPieces_mkL_mem f g σ τ i]
    · rw [← Finset.prod_coe_sort (Finset.univ \ S)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
      rw [permFromPieces_mkL_notMem f g σ τ hi]
  have h2 : (∏ r : Fin m, E ((splitEquiv m b).symm (Sum.inr r))
        (permFromPieces f g σ τ ((splitEquiv m b).symm (Sum.inr r)))) =
      ∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1) := by
    dsimp only [splitEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inr]
    rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map g))]
    have hrest : (∏ r ∈ Finset.univ \ Finset.univ.map g, E (mkR m b r) (permFromPieces f g σ τ (mkR m b r))) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      rw [permFromPieces_mkR_notMem f g σ τ ⟨r, hr⟩]
      exact hcore r (τ ⟨r, hr⟩).1
    rw [hrest, one_mul, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [permFromPieces_mkR_mem]
  rw [h1, h2]

lemma card_equiv_eq_factorial {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {k : Nat} (ha : Fintype.card α = k) (hb : Fintype.card β = k) :
    Fintype.card (α ≃ β) = k.factorial := by
  have e1 : α ≃ Fin k := (Fintype.equivFin α).trans (Fin.castOrderIso ha).toEquiv
  have e2 : β ≃ Fin k := (Fintype.equivFin β).trans (Fin.castOrderIso hb).toEquiv
  have e : (α ≃ β) ≃ Equiv.Perm (Fin k) :=
    { toFun := fun φ => (e1.symm.trans φ).trans e2
      invFun := fun ψ => (e1.trans ψ).trans e2.symm
      left_inv := fun φ => by ext x; simp
      right_inv := fun ψ => by ext y; simp }
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

lemma perm_eq_dp_sum {R : Type} [CommSemiring R] (m b : Nat)
    (E : Fin (m + b) → Fin (m + b) → R)
    (hcore : ∀ r c : Fin m, E (mkR m b r) (mkR m b c) = 1) :
    (∑ π : Equiv.Perm (Fin (m + b)), ∏ x : Fin (m + b), E x (π x)) =
      let rowV : Finset (Fin b) → R :=
        injVal b (fun i c => if hc : c < m then E (mkL m b i) (mkR m b ⟨c, hc⟩) else 0) m
      let colV : Finset (Fin b) → R :=
        injVal b (fun j r => if hr : r < m then E (mkR m b ⟨r, hr⟩) (mkL m b j) else 0) m
      ∑ B : Finset (Fin b), dpVal m b E rowV b ∅ B * colV (Finset.univ \ B) *
        (((m - (b - B.card)).factorial : Nat) : R) := by
  dsimp only
  let rowV : Finset (Fin b) → R :=
    injVal b (fun i c => if hc : c < m then E (mkL m b i) (mkR m b ⟨c, hc⟩) else 0) m
  let colV : Finset (Fin b) → R :=
    injVal b (fun j r => if hr : r < m then E (mkR m b ⟨r, hr⟩) (mkL m b j) else 0) m
  rw [Fintype.sum_equiv (permFiberEquiv1 m b)
    (fun π => ∏ x : Fin (m + b), E x (π x))
    (fun p => ∏ x : Fin (m + b), E x (p.2.1 x))
    (fun _ => rfl)]
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hS : ∀ S : Finset (Fin b),
      (∑ q : { π : Equiv.Perm (Fin (m + b)) // BOf m b π = B ∧ SOf m b π = S },
          ∏ x : Fin (m + b), E x (q.1 x)) =
        rowV S * permMatch m b E (Finset.univ \ S) B *
          colV (Finset.univ \ B) * (((m - (b - B.card)).factorial : Nat) : R) := by
    intro S
    rw [Fintype.sum_equiv (permFiberEquiv2 m b B S)
      (fun q => ∏ x : Fin (m + b), E x (q.1 x))
      (fun p => ∏ x : Fin (m + b), E x (p.2.1 x))
      (fun _ => rfl)]
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    have hinner : ∀ (f : ↥S ↪ Fin m) (g : ↥(Finset.univ \ B) ↪ Fin m),
        (∑ q : { π : Equiv.Perm (Fin (m + b)) //
            BOf m b π = B ∧ SOf m b π = S ∧
            (∀ i : ↥S, π (mkL m b i.1) = mkR m b (f i)) ∧
            (∀ j : ↥(Finset.univ \ B), π.symm (mkL m b j.1) = mkR m b (g j)) },
          ∏ x : Fin (m + b), E x (q.1 x)) =
        (∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
        (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1)) *
        (∑ σ : ↥(Finset.univ \ S) ≃ ↥B,
          ∏ i : ↥(Finset.univ \ S), E (mkL m b i.1) (mkL m b (σ i).1)) *
        (((m - (b - B.card)).factorial : Nat) : R) := by
      intro f g
      rw [Fintype.sum_equiv (permFiberEquiv3 m b B S f g)
        (fun q => ∏ x : Fin (m + b), E x (q.1 x))
        (fun p =>
          (∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
          (∏ i : ↥(Finset.univ \ S), E (mkL m b i.1) (mkL m b (p.1 i).1)) *
          (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1)))
        (fun q => by
          have hq := (permFiberEquiv3 m b B S f g).left_inv q
          have hq1 : q.1 = permFromPieces f g (σOf q.1 q.2.1 q.2.2.1)
              (τOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
            have := congrArg Subtype.val hq
            exact this.symm
          conv_lhs => rw [hq1]
          exact prod_permFromPieces_eq m b E hcore f g _ _)]
      rw [Fintype.sum_prod_type]
      have hconst : ∀ σ : ↥(Finset.univ \ S) ≃ ↥B,
          (∑ _τ : ↥(Finset.univ \ Finset.univ.map g) ≃ ↥(Finset.univ \ Finset.univ.map f),
            (∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
            (∏ i : ↥(Finset.univ \ S), E (mkL m b i.1) (mkL m b (σ i).1)) *
            (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1))) =
          ((∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
           (∏ i : ↥(Finset.univ \ S), E (mkL m b i.1) (mkL m b (σ i).1)) *
           (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1))) *
          (((m - (b - B.card)).factorial : Nat) : R) := by
        intro σ
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        congr 2
        have hcardσ : (Finset.univ \ S).card = B.card := by
          have h := Fintype.card_congr σ
          simpa only [Fintype.card_coe] using h
        have hScard : S.card = b - B.card := by
          have hsdiff : (Finset.univ \ S).card = b - S.card := by
            simp [Finset.card_sdiff]
          have hSle : S.card ≤ b := S.card_le_univ.trans_eq (Fintype.card_fin b)
          omega
        have ha : Fintype.card ↥(Finset.univ \ Finset.univ.map g) = m - (b - B.card) := by
          rw [Fintype.card_coe]
          have hs : (Finset.univ \ Finset.univ.map g).card = m - (Finset.univ \ B).card := by
            simp [Finset.card_sdiff]
          have hsB : (Finset.univ \ B).card = b - B.card := by
            simp [Finset.card_sdiff]
          omega
        have hb : Fintype.card ↥(Finset.univ \ Finset.univ.map f) = m - (b - B.card) := by
          rw [Fintype.card_coe]
          have hs : (Finset.univ \ Finset.univ.map f).card = m - S.card := by
            simp [Finset.card_sdiff]
          omega
        exact card_equiv_eq_factorial ha hb
      refine (Finset.sum_congr rfl fun σ _ => hconst σ).trans ?_
      rw [← Finset.sum_mul]
      have hfactor : ∀ σ : ↥(Finset.univ \ S) ≃ ↥B,
          (∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
          (∏ i : ↥(Finset.univ \ S), E (mkL m b i.1) (mkL m b (σ i).1)) *
          (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1)) =
          ((∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
           (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1))) *
          (∏ i : ↥(Finset.univ \ S), E (mkL m b i.1) (mkL m b (σ i).1)) := by
        intro σ; ring
      rw [Finset.sum_congr rfl fun σ _ => hfactor σ, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => hinner f g]
    have hrow : (∑ f : ↥S ↪ Fin m, ∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) = rowV S := by
      dsimp only [rowV]
      rw [injVal_eq_sum_emb]
      refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun i _ => ?_
      simp [(f i).isLt]
    have hcol : (∑ g : ↥(Finset.univ \ B) ↪ Fin m,
        ∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1)) = colV (Finset.univ \ B) := by
      dsimp only [colV]
      rw [injVal_eq_sum_emb]
      refine Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun j _ => ?_
      simp [(g j).isLt]
    calc (∑ f : ↥S ↪ Fin m, ∑ g : ↥(Finset.univ \ B) ↪ Fin m,
            (∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
            (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1)) *
            (∑ σ : ↥(Finset.univ \ S) ≃ ↥B,
              ∏ i : ↥(Finset.univ \ S), E (mkL m b i.1) (mkL m b (σ i).1)) *
            (((m - (b - B.card)).factorial : Nat) : R))
        = (∑ f : ↥S ↪ Fin m, ∑ g : ↥(Finset.univ \ B) ↪ Fin m,
            ((∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
             (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1))) *
            (permMatch m b E (Finset.univ \ S) B * (((m - (b - B.card)).factorial : Nat) : R))) := by
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
            dsimp only [permMatch]
            ring
      _ = (∑ f : ↥S ↪ Fin m, ∑ g : ↥(Finset.univ \ B) ↪ Fin m,
            (∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
            (∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1))) *
          (permMatch m b E (Finset.univ \ S) B * (((m - (b - B.card)).factorial : Nat) : R)) := by
            simp_rw [← Finset.sum_mul]
      _ = ((∑ f : ↥S ↪ Fin m, ∏ i : ↥S, E (mkL m b i.1) (mkR m b (f i))) *
           (∑ g : ↥(Finset.univ \ B) ↪ Fin m, ∏ j : ↥(Finset.univ \ B), E (mkR m b (g j)) (mkL m b j.1))) *
          (permMatch m b E (Finset.univ \ S) B * (((m - (b - B.card)).factorial : Nat) : R)) := by
            rw [Finset.sum_mul_sum]
      _ = rowV S * permMatch m b E (Finset.univ \ S) B *
          colV (Finset.univ \ B) * (((m - (b - B.card)).factorial : Nat) : R) := by
            rw [hrow, hcol]
            ring
  rw [Finset.sum_congr rfl fun S _ => hS S]
  have hpref : prefRows b b = Finset.univ := by ext x; simp [prefRows]
  have hvp : (∅, B) ∈ validPairs b b := by
    simp [validPairs]
    exact B.card_le_univ.trans_eq (Fintype.card_fin b)
  rw [dpVal_eq_sum_powerset m b E rowV b (le_refl b) ∅ B hvp, hpref, Finset.powerset_univ]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  refine congrArg (· * (((m - (b - B.card)).factorial : Nat) : R))
    (congrArg (· * colV (Finset.univ \ B)) ?_)
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.union_empty]

lemma bind1_bind1 {σ τ υ : Type} (g : τ → MvPolynomial υ Nat) (f : σ → MvPolynomial τ Nat)
    (P : MvPolynomial σ Nat) :
    MvPolynomial.bind₁ g (MvPolynomial.bind₁ f P) =
      MvPolynomial.bind₁ (fun x => MvPolynomial.bind₁ g (f x)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

lemma map_evalRev {R S : Type} [Semiring R] [Semiring S] (φ : R →+* S)
    (base : Nat) (init : Nat → R) (s : List Gate) (u : Nat) :
    φ (evalRev base init s u) = evalRev base (fun k => φ (init k)) s u := by
  induction s generalizing u with
  | nil => rfl
  | cons g rest ih =>
      simp only [evalRev]
      split_ifs with hu hmul
      · simp [map_mul, ih]
      · simp [map_add, ih]
      · exact ih u

lemma pderiv_finset_prod {R σ α : Type} [CommSemiring R] [DecidableEq σ] [DecidableEq α]
    (x : σ) (s : Finset α) (f : α → MvPolynomial σ R) :
    MvPolynomial.pderiv x (∏ a ∈ s, f a) =
      ∑ a ∈ s, MvPolynomial.pderiv x (f a) * ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha,
        Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := fun heq => ha (heq ▸ hb)
      have hasb : a ∉ s.erase b := fun h => ha (Finset.mem_of_mem_erase h)
      have her : (insert a s).erase b = insert a (s.erase b) := Finset.erase_insert_of_ne hab
      rw [her, Finset.prod_insert hasb]
      ring

noncomputable def polyInit (m b : Nat) (k : Nat) : MvPolynomial (Fin (m + b) × Fin (m + b)) Nat :=
  if k = 1 then 1
  else if hk : ∃ z : Fin (m + b) × Fin (m + b), slotOf m b z = k then
    let z := Classical.choose hk
    if z.1.val < b ∨ z.2.val < b then MvPolynomial.X z else 1
  else 0

lemma polyInit_zero (m b : Nat) : polyInit m b 0 = 0 := by
  dsimp only [polyInit]
  have h1 : (0 : Nat) ≠ 1 := by omega
  have h2 : ¬ ∃ z : Fin (m + b) × Fin (m + b), slotOf m b z = 0 := by
    rintro ⟨z, hz⟩
    exact slotOf_ne_zero m b z hz
  simp [h1, h2]

lemma polyInit_one (m b : Nat) : polyInit m b 1 = 1 := by
  simp [polyInit]

lemma polyInit_slot (m b : Nat) (z : Fin (m + b) × Fin (m + b)) :
    polyInit m b (slotOf m b z) =
      if z.1.val < b ∨ z.2.val < b then MvPolynomial.X z else 1 := by
  dsimp only [polyInit]
  have h1 : slotOf m b z ≠ 1 := slotOf_ne_one m b z
  have hk : ∃ z' : Fin (m + b) × Fin (m + b), slotOf m b z' = slotOf m b z := ⟨z, rfl⟩
  simp only [h1, ite_false, hk, dite_true]
  have heq : Classical.choose hk = z := slotOf_inj m b (Classical.choose_spec hk)
  rw [heq]

lemma pderiv_polyInit (m b : Nat) {z0 : Fin (m + b) × Fin (m + b)}
    (hz0 : z0.1.val < b ∨ z0.2.val < b) (k : Nat) :
    MvPolynomial.pderiv z0 (polyInit m b k) =
      if k = slotOf m b z0 then 1 else 0 := by
  by_cases h1 : k = 1
  · subst h1
    rw [polyInit_one]
    have hne : (1 : Nat) ≠ slotOf m b z0 := (slotOf_ne_one m b z0).symm
    simp [hne]
  · by_cases hk : ∃ z : Fin (m + b) × Fin (m + b), slotOf m b z = k
    · rcases hk with ⟨z, rfl⟩
      rw [polyInit_slot]
      by_cases heq : z = z0
      · subst heq
        simp [hz0]
      · have hne_slot : slotOf m b z ≠ slotOf m b z0 := fun h => heq (slotOf_inj m b h)
        simp only [hne_slot, ite_false]
        split_ifs
        · exact MvPolynomial.pderiv_X_of_ne heq
        · simp
    · have hne : k ≠ slotOf m b z0 := fun h => hk ⟨z0, h.symm⟩
      dsimp only [polyInit]
      simp only [h1, ite_false, hk, dite_false]
      simp [hne]

lemma eval_polyInit (m b : Nat) (w : Fin (m + b) × Fin (m + b) → Nat) :
    MvPolynomial.eval w (polyInit m b 0) = 0 ∧
    MvPolynomial.eval w (polyInit m b 1) = 1 ∧
    ∀ z : Fin (m + b) × Fin (m + b),
      MvPolynomial.eval w (polyInit m b (slotOf m b z)) =
        if z.1.val < b ∨ z.2.val < b then w z else 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polyInit_zero, map_zero]
  · rw [polyInit_one, map_one]
  · intro z
    rw [polyInit_slot]
    split_ifs <;> simp

def bwdStep (base k : Nat) (g : Gate) (sens : Nat → Nat) (cur : List Gate) :
    List Gate × (Nat → Nat) :=
  let l := g.2.1
  let r := g.2.2
  let adj := sens k
  if g.1 then
    let t1 := pushGate base true adj r cur
    let s1 := pushGate base false (sens l) t1.2 t1.1
    let sens1 := fun u => if u = l then s1.2 else sens u
    let t2 := pushGate base true adj l s1.1
    let s2 := pushGate base false (sens1 r) t2.2 t2.1
    (s2.1, fun u => if u = r then s2.2 else sens1 u)
  else
    let s1 := pushGate base false (sens l) adj cur
    let sens1 := fun u => if u = l then s1.2 else sens u
    let s2 := pushGate base false (sens1 r) adj s1.1
    (s2.1, fun u => if u = r then s2.2 else sens1 u)

lemma isExt_of_cons {g : Gate} {rest cur : List Gate} (h : IsExt (g :: rest) cur) :
    IsExt rest cur := by
  rcases h with ⟨p, rfl⟩
  exact ⟨p ++ [g], by simp [List.append_assoc]⟩

lemma bwdStep_spec (m b : Nat) (g : Gate) (rest cur : List Gate) (sens : Nat → Nat)
    (hs_cur : Valid m b cur) (hext_todo : IsExt (g :: rest) cur)
    (hsens : ∀ u < baseOf m b + (g :: rest).length,
      sens u < baseOf m b + cur.length ∧ GoodWire m b (sens u)) :
    let res := bwdStep (baseOf m b) (baseOf m b + rest.length) g sens cur
    IsExt cur res.1 ∧ res.1.length ≤ cur.length + 4 ∧ Valid m b res.1 ∧
      (∀ u < baseOf m b + rest.length,
        res.2 u < baseOf m b + res.1.length ∧ GoodWire m b (res.2 u)) ∧
      (∀ {R : Type} [CommSemiring R] (init : Nat → R) (u : Nat),
        u < baseOf m b + rest.length →
        evalRev (baseOf m b) init res.1 (res.2 u) =
          evalRev (baseOf m b) init cur (sens u) +
          evalRev (baseOf m b) init cur (sens (baseOf m b + rest.length)) *
            (if g.1 then
              (if u = g.2.1 then evalRev (baseOf m b) init rest g.2.2 else 0) +
              (if u = g.2.2 then evalRev (baseOf m b) init rest g.2.1 else 0)
            else
              (if u = g.2.1 then 1 else 0) + (if u = g.2.2 then 1 else 0))) := by
  have hval_todo : Valid m b (g :: rest) := valid_of_isExt hext_todo hs_cur
  rcases hval_todo with ⟨hl, hr, hgl, hgr, _⟩
  have hext_rest : IsExt rest cur := isExt_of_cons hext_todo
  have hlen_rest : rest.length ≤ cur.length := isExt_length_le hext_rest
  have hk_lt : baseOf m b + rest.length < baseOf m b + (g :: rest).length := by
    simp only [List.length_cons]; omega
  have hl_lt : g.2.1 < baseOf m b + (g :: rest).length := by
    simp only [List.length_cons]; omega
  have hr_lt : g.2.2 < baseOf m b + (g :: rest).length := by
    simp only [List.length_cons]; omega
  have hadj := hsens (baseOf m b + rest.length) hk_lt
  have hsl := hsens g.2.1 hl_lt
  have hsr := hsens g.2.2 hr_lt
  have hl_cur : g.2.1 < baseOf m b + cur.length := by omega
  have hr_cur : g.2.2 < baseOf m b + cur.length := by omega
  cases hmul : g.1
  · obtain ⟨hext_s1, hlen_s1, hval_s1, hw_s1, hgw_s1, heval_s1⟩ :=
      pushGate_spec m b false (sens g.2.1) (sens (baseOf m b + rest.length)) cur hs_cur hsl.1 hadj.1 hsl.2 hadj.2
    let s1 := pushGate (baseOf m b) false (sens g.2.1) (sens (baseOf m b + rest.length)) cur
    have hs1_len : s1.1.length = cur.length + 1 := hlen_s1
    let sens1 := fun u => if u = g.2.1 then s1.2 else sens u
    have hsens1_dom : ∀ u < baseOf m b + rest.length,
        sens1 u < baseOf m b + s1.1.length ∧ GoodWire m b (sens1 u) := by
      intro u hu
      dsimp only [sens1]
      by_cases hul : u = g.2.1
      · simp only [hul, ite_true]; exact ⟨hw_s1, hgw_s1⟩
      · simp only [hul, ite_false]
        have hu' := hsens u (by simp only [List.length_cons]; omega)
        exact ⟨by omega, hu'.2⟩
    have hsr1 := hsens1_dom g.2.2 hr
    have hadj_s1 : sens (baseOf m b + rest.length) < baseOf m b + s1.1.length := by omega
    obtain ⟨hext_s2, hlen_s2, hval_s2, hw_s2, hgw_s2, heval_s2⟩ :=
      pushGate_spec m b false (sens1 g.2.2) (sens (baseOf m b + rest.length)) s1.1 hval_s1 hsr1.1 hadj_s1 hsr1.2 hadj.2
    let s2 := pushGate (baseOf m b) false (sens1 g.2.2) (sens (baseOf m b + rest.length)) s1.1
    have hs2_len : s2.1.length = s1.1.length + 1 := hlen_s2
    have hext_full : IsExt cur s2.1 := isExt_trans hext_s1 hext_s2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [bwdStep, hmul, Bool.false_eq_true, ite_false]; exact hext_full
    · simp only [bwdStep, hmul, Bool.false_eq_true, ite_false]; change s2.1.length ≤ cur.length + 4; omega
    · simp only [bwdStep, hmul, Bool.false_eq_true, ite_false]; exact hval_s2
    · intro u hu
      simp only [bwdStep, hmul, Bool.false_eq_true, ite_false]
      by_cases hur : u = g.2.2
      · simp only [hur, ite_true]; exact ⟨hw_s2, hgw_s2⟩
      · simp only [hur, ite_false]
        have hu1 := hsens1_dom u hu
        have hlen12 : s1.1.length ≤ s2.1.length := isExt_length_le hext_s2
        change sens1 u < baseOf m b + s2.1.length ∧ GoodWire m b (sens1 u)
        exact ⟨by omega, hu1.2⟩
    · intro R _ init u hu
      simp only [bwdStep, hmul, Bool.false_eq_true, ite_false]
      change evalRev (baseOf m b) init s2.1 (if u = g.2.2 then s2.2 else sens1 u) = _
      have heval_sens1 : ∀ x, x < baseOf m b + rest.length →
          evalRev (baseOf m b) init s1.1 (sens1 x) =
            evalRev (baseOf m b) init cur (sens x) +
            (if x = g.2.1 then
              evalRev (baseOf m b) init cur (sens (baseOf m b + rest.length))
             else 0) := by
        intro x hx
        dsimp only [sens1]
        by_cases hxl : x = g.2.1
        · subst hxl
          simp only [ite_true]
          rw [heval_s1 init]
          simp only [Bool.false_eq_true, ite_false]
        · simp only [hxl, ite_false]
          have hx_lt := (hsens x (by simp only [List.length_cons]; omega)).1
          rw [evalRev_ext_lt (baseOf m b) init hext_s1 hx_lt]
          ring
      by_cases hur : u = g.2.2
      · simp only [hur, ite_true]
        rw [heval_s2 init]
        simp only [Bool.false_eq_true, ite_false]
        rw [heval_sens1 g.2.2 hr]
        rw [evalRev_ext_lt (baseOf m b) init hext_s1 hadj.1]
        by_cases hul : g.2.2 = g.2.1
        · simp [hul]; ring
        · simp [hul]
      · simp only [hur, ite_false]
        rw [evalRev_ext_lt (baseOf m b) init hext_s2 (hsens1_dom u hu).1]
        rw [heval_sens1 u hu]
        by_cases hul : u = g.2.1 <;> simp [hul]
  · obtain ⟨hext_t1, hlen_t1, hval_t1, hw_t1, hgw_t1, heval_t1⟩ :=
      pushGate_spec m b true (sens (baseOf m b + rest.length)) g.2.2 cur hs_cur hadj.1 hr_cur hadj.2 hgr
    let t1 := pushGate (baseOf m b) true (sens (baseOf m b + rest.length)) g.2.2 cur
    have ht1_len : t1.1.length = cur.length + 1 := hlen_t1
    have hsl1 : sens g.2.1 < baseOf m b + t1.1.length := by omega
    have hwt1_1 : t1.2 < baseOf m b + t1.1.length := hw_t1
    obtain ⟨hext_s1, hlen_s1, hval_s1, hw_s1, hgw_s1, heval_s1⟩ :=
      pushGate_spec m b false (sens g.2.1) t1.2 t1.1 hval_t1 hsl1 hwt1_1 hsl.2 hgw_t1
    let s1 := pushGate (baseOf m b) false (sens g.2.1) t1.2 t1.1
    have hs1_len : s1.1.length = t1.1.length + 1 := hlen_s1
    let sens1 := fun u => if u = g.2.1 then s1.2 else sens u
    have hsens1_dom : ∀ u < baseOf m b + rest.length,
        sens1 u < baseOf m b + s1.1.length ∧ GoodWire m b (sens1 u) := by
      intro u hu
      dsimp only [sens1]
      by_cases hul : u = g.2.1
      · simp only [hul, ite_true]; exact ⟨hw_s1, hgw_s1⟩
      · simp only [hul, ite_false]
        have hu' := hsens u (by simp only [List.length_cons]; omega)
        exact ⟨by omega, hu'.2⟩
    have hsr1 := hsens1_dom g.2.2 hr
    have hadj_s1 : sens (baseOf m b + rest.length) < baseOf m b + s1.1.length := by omega
    have hl_s1 : g.2.1 < baseOf m b + s1.1.length := by omega
    obtain ⟨hext_t2, hlen_t2, hval_t2, hw_t2, hgw_t2, heval_t2⟩ :=
      pushGate_spec m b true (sens (baseOf m b + rest.length)) g.2.1 s1.1 hval_s1 hadj_s1 hl_s1 hadj.2 hgl
    let t2 := pushGate (baseOf m b) true (sens (baseOf m b + rest.length)) g.2.1 s1.1
    have ht2_len : t2.1.length = s1.1.length + 1 := hlen_t2
    have hsr2 : sens1 g.2.2 < baseOf m b + t2.1.length := by omega
    have hwt2_2 : t2.2 < baseOf m b + t2.1.length := hw_t2
    obtain ⟨hext_s2, hlen_s2, hval_s2, hw_s2, hgw_s2, heval_s2⟩ :=
      pushGate_spec m b false (sens1 g.2.2) t2.2 t2.1 hval_t2 hsr2 hwt2_2 hsr1.2 hgw_t2
    let s2 := pushGate (baseOf m b) false (sens1 g.2.2) t2.2 t2.1
    have hs2_len : s2.1.length = t2.1.length + 1 := hlen_s2
    have hext_full : IsExt cur s2.1 :=
      isExt_trans hext_t1 (isExt_trans hext_s1 (isExt_trans hext_t2 hext_s2))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [bwdStep, hmul, ite_true]; exact hext_full
    · simp only [bwdStep, hmul, ite_true]; change s2.1.length ≤ cur.length + 4; omega
    · simp only [bwdStep, hmul, ite_true]; exact hval_s2
    · intro u hu
      simp only [bwdStep, hmul, ite_true]
      by_cases hur : u = g.2.2
      · simp only [hur, ite_true]; exact ⟨hw_s2, hgw_s2⟩
      · simp only [hur, ite_false]
        have hu1 := hsens1_dom u hu
        have hlen12 : s1.1.length ≤ s2.1.length := isExt_length_le (isExt_trans hext_t2 hext_s2)
        change sens1 u < baseOf m b + s2.1.length ∧ GoodWire m b (sens1 u)
        exact ⟨by omega, hu1.2⟩
    · intro R _ init u hu
      simp only [bwdStep, hmul, ite_true]
      change evalRev (baseOf m b) init s2.1 (if u = g.2.2 then s2.2 else sens1 u) = _
      have heval_sens1 : ∀ x, x < baseOf m b + rest.length →
          evalRev (baseOf m b) init s1.1 (sens1 x) =
            evalRev (baseOf m b) init cur (sens x) +
            (if x = g.2.1 then
              evalRev (baseOf m b) init cur (sens (baseOf m b + rest.length)) *
              evalRev (baseOf m b) init rest g.2.2
             else 0) := by
        intro x hx
        dsimp only [sens1]
        by_cases hxl : x = g.2.1
        · subst hxl
          simp only [ite_true]
          rw [heval_s1 init]
          simp only [Bool.false_eq_true, ite_false]
          rw [evalRev_ext_lt (baseOf m b) init hext_t1 hsl.1]
          rw [heval_t1 init]
          simp only [ite_true]
          rw [evalRev_ext_lt (baseOf m b) init hext_rest hr]
        · simp only [hxl, ite_false]
          have hx_lt := (hsens x (by simp only [List.length_cons]; omega)).1
          rw [evalRev_ext_lt (baseOf m b) init (isExt_trans hext_t1 hext_s1) hx_lt]
          ring
      by_cases hur : u = g.2.2
      · simp only [hur, ite_true]
        rw [heval_s2 init]
        simp only [Bool.false_eq_true, ite_false]
        rw [evalRev_ext_lt (baseOf m b) init hext_t2 hsr1.1, heval_sens1 g.2.2 hr]
        rw [heval_t2 init]
        simp only [ite_true]
        rw [evalRev_ext_lt (baseOf m b) init (isExt_trans hext_t1 hext_s1) hadj.1]
        rw [evalRev_ext_lt (baseOf m b) init (isExt_trans hext_rest (isExt_trans hext_t1 hext_s1)) hl]
        by_cases hul : g.2.2 = g.2.1
        · simp [hul]; ring
        · simp [hul]
      · simp only [hur, ite_false]
        rw [evalRev_ext_lt (baseOf m b) init (isExt_trans hext_t2 hext_s2) (hsens1_dom u hu).1]
        rw [heval_sens1 u hu]
        by_cases hul : u = g.2.1 <;> simp [hul]

def bwdLoop (base : Nat) : List Gate → List Gate → (Nat → Nat) → List Gate × (Nat → Nat)
  | [], cur, sens => (cur, sens)
  | g :: rest, cur, sens =>
      let res1 := bwdStep base (base + rest.length) g sens cur
      bwdLoop base rest res1.1 res1.2

lemma bwdLoop_spec (m b n : Nat) :
    ∀ (todo : List Gate), todo.length = n →
    ∀ (cur : List Gate) (sens : Nat → Nat)
      (P : MvPolynomial (Fin (baseOf m b + n)) Nat),
      Valid m b cur → IsExt todo cur →
      (∀ u < baseOf m b + n, sens u < baseOf m b + cur.length ∧ GoodWire m b (sens u)) →
      (∀ u : Fin (baseOf m b + n),
        evalRev (baseOf m b) (polyInit m b) cur (sens u.1) =
          MvPolynomial.bind₁
            (fun v : Fin (baseOf m b + n) => evalRev (baseOf m b) (polyInit m b) todo v.1)
            (MvPolynomial.pderiv u P)) →
      let res := bwdLoop (baseOf m b) todo cur sens
      IsExt cur res.1 ∧ res.1.length ≤ cur.length + 4 * n ∧ Valid m b res.1 ∧
        (∀ u < baseOf m b, res.2 u < baseOf m b + res.1.length ∧ GoodWire m b (res.2 u)) ∧
        (∀ z : Fin (m + b) × Fin (m + b), (z.1.val < b ∨ z.2.val < b) →
          evalRev (baseOf m b) (polyInit m b) res.1 (res.2 (slotOf m b z)) =
            MvPolynomial.pderiv z
              (MvPolynomial.bind₁
                (fun v : Fin (baseOf m b + n) => evalRev (baseOf m b) (polyInit m b) todo v.1)
                P)) := by
  induction n with
  | zero =>
      intro todo htlen cur sens P hcur _ hsens hderiv
      cases todo with
      | cons g rest => simp at htlen
      | nil =>
          refine ⟨isExt_refl cur, by simp [bwdLoop], hcur, ?_, ?_⟩
          · intro u hu
            exact hsens u (by simpa using hu)
          · intro z hz
            dsimp only [bwdLoop]
            rw [pderiv_bind1_chain]
            have hterm : ∀ v : Fin (baseOf m b + 0),
                MvPolynomial.bind₁
                  (fun v' : Fin (baseOf m b + 0) => evalRev (baseOf m b) (polyInit m b) [] v'.1)
                  (MvPolynomial.pderiv v P) *
                  MvPolynomial.pderiv z (evalRev (baseOf m b) (polyInit m b) [] v.1) =
                if v = ⟨slotOf m b z, by simpa using slotOf_lt_base m b z⟩ then
                  MvPolynomial.bind₁
                    (fun v' : Fin (baseOf m b + 0) => evalRev (baseOf m b) (polyInit m b) [] v'.1)
                    (MvPolynomial.pderiv v P)
                else 0 := by
              intro v
              dsimp only [evalRev]
              rw [pderiv_polyInit m b hz]
              by_cases hv : v = ⟨slotOf m b z, by simpa using slotOf_lt_base m b z⟩
              · subst hv; simp
              · have hv' : v.1 ≠ slotOf m b z := fun heq => hv (Fin.ext heq)
                simp [hv, hv']
            simp_rw [hterm]
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ite_true]
            exact hderiv ⟨slotOf m b z, by simpa using slotOf_lt_base m b z⟩
  | succ k ih =>
      intro todo htlen cur sens P hcur hext hsens hderiv
      cases todo with
      | nil => simp at htlen
      | cons g rest =>
          have hrl : rest.length = k := by simpa using htlen
          subst hrl
          have hval_todo : Valid m b (g :: rest) := valid_of_isExt hext hcur
          rcases hval_todo with ⟨hl, hr, _, _, _⟩
          have hext_rest : IsExt rest cur := isExt_of_cons hext
          obtain ⟨hext1, hlen1, hval1, hsens1, heval1⟩ :=
            bwdStep_spec m b g rest cur sens hcur hext (by simpa using hsens)
          let res1 := bwdStep (baseOf m b) (baseOf m b + rest.length) g sens cur
          let σ : Fin (baseOf m b + (rest.length + 1)) → MvPolynomial (Fin (baseOf m b + rest.length)) Nat :=
            fun u =>
              if hu : u.val < baseOf m b + rest.length then MvPolynomial.X ⟨u.val, hu⟩
              else if g.1 then
                MvPolynomial.X ⟨g.2.1, hl⟩ * MvPolynomial.X ⟨g.2.2, hr⟩
              else
                MvPolynomial.X ⟨g.2.1, hl⟩ + MvPolynomial.X ⟨g.2.2, hr⟩
          let P' := MvPolynomial.bind₁ σ P
          have hcomp : ∀ Q : MvPolynomial (Fin (baseOf m b + (rest.length + 1))) Nat,
              MvPolynomial.bind₁
                (fun v : Fin (baseOf m b + rest.length) => evalRev (baseOf m b) (polyInit m b) rest v.1)
                (MvPolynomial.bind₁ σ Q) =
              MvPolynomial.bind₁
                (fun v : Fin (baseOf m b + (rest.length + 1)) =>
                  evalRev (baseOf m b) (polyInit m b) (g :: rest) v.1)
                Q := by
            intro Q
            rw [bind1_bind1]
            congr 2
            funext u
            dsimp only [σ]
            cases hmul : g.1 <;> by_cases hu : u.val < baseOf m b + rest.length
            · simp only [hu, dite_true, MvPolynomial.bind₁_X_right, evalRev]
              have hne : u.val ≠ baseOf m b + rest.length := by omega
              simp [hne]
            · have heq : u.val = baseOf m b + rest.length := by have := u.isLt; omega
              simp only [heq, lt_self_iff_false, dite_false, hmul, Bool.false_eq_true, ite_false,
                map_add, MvPolynomial.bind₁_X_right, evalRev, ite_true]
            · simp only [hu, dite_true, MvPolynomial.bind₁_X_right, evalRev]
              have hne : u.val ≠ baseOf m b + rest.length := by omega
              simp [hne]
            · have heq : u.val = baseOf m b + rest.length := by have := u.isLt; omega
              simp only [heq, lt_self_iff_false, dite_false, hmul, ite_true, map_mul,
                MvPolynomial.bind₁_X_right, evalRev]
          have hderiv' : ∀ v : Fin (baseOf m b + rest.length),
              evalRev (baseOf m b) (polyInit m b) res1.1 (res1.2 v.1) =
                MvPolynomial.bind₁
                  (fun v' : Fin (baseOf m b + rest.length) => evalRev (baseOf m b) (polyInit m b) rest v'.1)
                  (MvPolynomial.pderiv v P') := by
            intro v
            dsimp only [P']
            rw [pderiv_bind1_chain, map_sum]
            have hsum_step : ∀ u : Fin (baseOf m b + (rest.length + 1)),
                MvPolynomial.bind₁
                  (fun v' : Fin (baseOf m b + rest.length) => evalRev (baseOf m b) (polyInit m b) rest v'.1)
                  (MvPolynomial.bind₁ σ (MvPolynomial.pderiv u P) * MvPolynomial.pderiv v (σ u)) =
                evalRev (baseOf m b) (polyInit m b) cur (sens u.1) *
                  MvPolynomial.bind₁
                    (fun v' : Fin (baseOf m b + rest.length) => evalRev (baseOf m b) (polyInit m b) rest v'.1)
                    (MvPolynomial.pderiv v (σ u)) := by
              intro u
              rw [map_mul, hcomp, ← hderiv u]
            simp_rw [hsum_step]
            change _ = ∑ u : Fin (baseOf m b + rest.length + 1), _
            rw [Fin.sum_univ_castSucc]
            have hcast : ∀ u : Fin (baseOf m b + rest.length),
                evalRev (baseOf m b) (polyInit m b) cur (sens u.castSucc.1) *
                  MvPolynomial.bind₁
                    (fun v' : Fin (baseOf m b + rest.length) => evalRev (baseOf m b) (polyInit m b) rest v'.1)
                    (MvPolynomial.pderiv v (σ u.castSucc)) =
                if u = v then evalRev (baseOf m b) (polyInit m b) cur (sens v.1) else 0 := by
              intro u
              have hu : u.castSucc.val < baseOf m b + rest.length := u.isLt
              dsimp only [σ]
              simp only [hu, dite_true]
              by_cases huv : u = v
              · subst huv
                have hfin : (⟨u.castSucc.val, hu⟩ : Fin (baseOf m b + rest.length)) = u := Fin.ext rfl
                rw [hfin, MvPolynomial.pderiv_X_self, map_one, mul_one]
                simp
              · have hne : (⟨u.castSucc.val, hu⟩ : Fin (baseOf m b + rest.length)) ≠ v :=
                  fun h => huv (Fin.ext (congrArg Fin.val h))
                rw [MvPolynomial.pderiv_X_of_ne hne, map_zero, mul_zero]
                simp [huv]
            simp_rw [hcast]
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ite_true]
            have hlast_val : (Fin.last (baseOf m b + rest.length) : Fin (baseOf m b + (rest.length + 1))).val =
                baseOf m b + rest.length := by simp
            have hσlast : σ (Fin.last (baseOf m b + rest.length)) =
                if g.1 then MvPolynomial.X ⟨g.2.1, hl⟩ * MvPolynomial.X ⟨g.2.2, hr⟩
                else MvPolynomial.X ⟨g.2.1, hl⟩ + MvPolynomial.X ⟨g.2.2, hr⟩ := by
              dsimp only [σ]
              simp only [hlast_val, lt_self_iff_false, dite_false]
            rw [hσlast, heval1 (polyInit m b) v.1 v.isLt]
            congr 2
            have hx1 : MvPolynomial.pderiv v (MvPolynomial.X ⟨g.2.1, hl⟩ : MvPolynomial (Fin (baseOf m b + rest.length)) Nat) =
                if v.1 = g.2.1 then 1 else 0 := by
              by_cases hv1 : v.1 = g.2.1
              · have hfv : ⟨g.2.1, hl⟩ = v := Fin.ext hv1.symm
                rw [hfv, MvPolynomial.pderiv_X_self]
                simp [hv1]
              · have hne : (⟨g.2.1, hl⟩ : Fin (baseOf m b + rest.length)) ≠ v := fun h => hv1 (congrArg Fin.val h).symm
                rw [MvPolynomial.pderiv_X_of_ne hne]
                simp [hv1]
            have hx2 : MvPolynomial.pderiv v (MvPolynomial.X ⟨g.2.2, hr⟩ : MvPolynomial (Fin (baseOf m b + rest.length)) Nat) =
                if v.1 = g.2.2 then 1 else 0 := by
              by_cases hv2 : v.1 = g.2.2
              · have hfv : ⟨g.2.2, hr⟩ = v := Fin.ext hv2.symm
                rw [hfv, MvPolynomial.pderiv_X_self]
                simp [hv2]
              · have hne : (⟨g.2.2, hr⟩ : Fin (baseOf m b + rest.length)) ≠ v := fun h => hv2 (congrArg Fin.val h).symm
                rw [MvPolynomial.pderiv_X_of_ne hne]
                simp [hv2]
            cases hmul : g.1
            · simp only [Bool.false_eq_true, ite_false, map_add, hx1, hx2]
              by_cases hv1 : v.1 = g.2.1 <;> by_cases hv2 : v.1 = g.2.2 <;> simp [hv1, hv2]
            · simp only [ite_true, MvPolynomial.pderiv_mul, map_add, map_mul,
                MvPolynomial.bind₁_X_right, hx1, hx2]
              by_cases hv1 : v.1 = g.2.1 <;> by_cases hv2 : v.1 = g.2.2 <;> simp [hv1, hv2]
          obtain ⟨hext2, hlen2, hval2, hdom2, heval2⟩ :=
            ih rest rfl res1.1 res1.2 P' hval1 (isExt_trans hext_rest hext1) hsens1 hderiv'
          refine ⟨isExt_trans hext1 hext2, ?_, hval2, hdom2, ?_⟩
          · dsimp only [res1] at hlen2
            change (bwdLoop (baseOf m b) rest (bwdStep (baseOf m b) (baseOf m b + rest.length) g sens cur).1
              (bwdStep (baseOf m b) (baseOf m b + rest.length) g sens cur).2).1.length ≤
                cur.length + 4 * (rest.length + 1)
            omega
          · intro z hz
            dsimp only [bwdLoop]
            rw [heval2 z hz, hcomp P]

lemma pderiv_perm_poly (m b : Nat) {z : Fin (m + b) × Fin (m + b)}
    (hz : z.1.val < b ∨ z.2.val < b) :
    let E : Fin (m + b) → Fin (m + b) → MvPolynomial (Fin (m + b) × Fin (m + b)) Nat :=
      fun i j => polyInit m b (slotOf m b (i, j))
    MvPolynomial.pderiv z (∑ π : Equiv.Perm (Fin (m + b)), ∏ i : Fin (m + b), E i (π i)) =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + b)) => π z.1 = z.2),
        ∏ i ∈ Finset.univ.erase z.1, E i (π i) := by
  intro E
  rw [map_sum]
  have hterm : ∀ π : Equiv.Perm (Fin (m + b)),
      MvPolynomial.pderiv z (∏ i : Fin (m + b), E i (π i)) =
        if π z.1 = z.2 then ∏ i ∈ Finset.univ.erase z.1, E i (π i) else 0 := by
    intro π
    rw [pderiv_finset_prod]
    have hfac : ∀ i : Fin (m + b),
        MvPolynomial.pderiv z (E i (π i)) * ∏ k ∈ Finset.univ.erase i, E k (π k) =
          if i = z.1 ∧ π z.1 = z.2 then ∏ k ∈ Finset.univ.erase z.1, E k (π k) else 0 := by
      intro i
      dsimp only [E]
      rw [polyInit_slot]
      by_cases hiz : i = z.1 ∧ π z.1 = z.2
      · rcases hiz with ⟨hi, hπ⟩
        have hz_eq : (i, π i) = z := Prod.ext hi (by rw [hi]; exact hπ)
        rw [hz_eq]
        simp only [hz, ite_true, MvPolynomial.pderiv_X_self, one_mul, hi, hπ, and_self]
      · simp only [hiz, ite_false]
        have hne : (i, π i) ≠ z := by
          intro heq
          exact hiz ⟨congrArg Prod.fst heq, (congrArg Prod.fst heq ▸ congrArg Prod.snd heq)⟩
        have hpd : MvPolynomial.pderiv z
            (if i.val < b ∨ (π i).val < b then MvPolynomial.X (i, π i) else (1 : MvPolynomial _ Nat)) = 0 := by
          split_ifs
          · exact MvPolynomial.pderiv_X_of_ne hne
          · simp
        rw [hpd, zero_mul]
    simp_rw [hfac]
    by_cases hπ : π z.1 = z.2
    · simp only [hπ, and_true, ite_true]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    · simp only [hπ, and_false, ite_false, Finset.sum_const_zero]
  simp_rw [hterm]
  rw [Finset.sum_filter]

lemma main_proof (m b : Nat) :
    ∃ g : Nat, g ≤ 64 * ((m + 1) * (b + 1) * 2 ^ b + (b + 1) * 3 ^ b) ∧
      ∃ mul : Fin g → Bool, ∃ l r : Fin g → Nat,
        (∀ j, l j < 2 + (m + b) ^ 2 + j.val ∧ r j < 2 + (m + b) ^ 2 + j.val) ∧
        ∃ total : Nat, ∃ tap : (Fin (m + b) × Fin (m + b)) → Nat, total < 2 + (m + b) ^ 2 + g ∧
          (∀ z : Fin (m + b) × Fin (m + b), (z.1.val < b ∨ z.2.val < b) →
            tap z < 2 + (m + b) ^ 2 + g) ∧
          ∀ w : (Fin (m + b) × Fin (m + b)) → Nat,
            (∃ a : Nat → Nat, a 0 = 0 ∧ a 1 = 1 ∧
              (∀ z : Fin (m + b) × Fin (m + b), a (2 + z.1.val * (m + b) + z.2.val) =
                if z.1.val < b ∨ z.2.val < b then w (z.1, z.2) else 1) ∧
              ∀ j : Fin g, a (2 + (m + b) ^ 2 + j.val) =
                if mul j then a (l j) * a (r j) else a (l j) + a (r j)) ∧
            ∀ a : Nat → Nat,
              (a 0 = 0 ∧ a 1 = 1 ∧
                (∀ z : Fin (m + b) × Fin (m + b), a (2 + z.1.val * (m + b) + z.2.val) =
                  if z.1.val < b ∨ z.2.val < b then w (z.1, z.2) else 1) ∧
                ∀ j : Fin g, a (2 + (m + b) ^ 2 + j.val) =
                  if mul j then a (l j) * a (r j) else a (l j) + a (r j)) →
              a total = (∑ π : Equiv.Perm (Fin (m + b)), ∏ i : Fin (m + b),
                if i.val < b ∨ (π i).val < b then w (i, π i) else 1) ∧
              ∀ z : Fin (m + b) × Fin (m + b), (z.1.val < b ∨ z.2.val < b) → a (tap z) =
                ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + b)) => π z.1 = z.2),
                  ∏ i ∈ Finset.univ.erase z.1,
                    if i.val < b ∨ (π i).val < b then w (i, π i) else 1 := by
  let fwd := buildFwd m b
  obtain ⟨hfwd_len, hfwd_val, hfwd_lt, hfwd_gw, hfwd_eval⟩ := buildFwd_spec m b
  let sens0 : Nat → Nat := fun u => if u = fwd.2 then 1 else 0
  have hbase_ge2 : 2 ≤ baseOf m b := by dsimp only [baseOf]; omega
  have hsens0_dom : ∀ u < baseOf m b + fwd.1.length,
      sens0 u < baseOf m b + fwd.1.length ∧ GoodWire m b (sens0 u) := by
    intro u _
    dsimp only [sens0]
    split_ifs
    · exact ⟨by omega, goodWire_one m b⟩
    · exact ⟨by omega, goodWire_zero m b⟩
  have hderiv0 : ∀ u : Fin (baseOf m b + fwd.1.length),
      evalRev (baseOf m b) (polyInit m b) fwd.1 (sens0 u.1) =
        MvPolynomial.bind₁
          (fun v : Fin (baseOf m b + fwd.1.length) => evalRev (baseOf m b) (polyInit m b) fwd.1 v.1)
          (MvPolynomial.pderiv u (MvPolynomial.X ⟨fwd.2, hfwd_lt⟩)) := by
    intro u
    dsimp only [sens0]
    by_cases hu : u.1 = fwd.2
    · have hfu : ⟨fwd.2, hfwd_lt⟩ = u := Fin.ext hu.symm
      simp only [hu, ite_true]
      rw [hfu, MvPolynomial.pderiv_X_self, map_one]
      rw [evalRev_lt_base (baseOf m b) (polyInit m b) fwd.1 (by omega), polyInit_one]
    · have hne : (⟨fwd.2, hfwd_lt⟩ : Fin (baseOf m b + fwd.1.length)) ≠ u :=
        fun h => hu (congrArg Fin.val h).symm
      simp only [hu, ite_false]
      rw [MvPolynomial.pderiv_X_of_ne hne, map_zero]
      rw [evalRev_lt_base (baseOf m b) (polyInit m b) fwd.1 (by omega), polyInit_zero]
  obtain ⟨hext_bwd, hlen_bwd, hval_bwd, hdom_bwd, heval_bwd⟩ :=
    bwdLoop_spec m b fwd.1.length fwd.1 rfl fwd.1 sens0 (MvPolynomial.X ⟨fwd.2, hfwd_lt⟩)
      hfwd_val (isExt_refl fwd.1) hsens0_dom hderiv0
  let full := bwdLoop (baseOf m b) fwd.1 fwd.1 sens0
  let g := full.1.length
  have hg_le : g ≤ 64 * ((m + 1) * (b + 1) * 2 ^ b + (b + 1) * 3 ^ b) := by
    have hfull_len : g ≤ fwd.1.length + 4 * fwd.1.length := hlen_bwd
    have hfwd_len' : fwd.1.length ≤ 6 * (m + 1) * (b + 1) * 2 ^ b + 7 * (b + 1) * 3 ^ b := hfwd_len
    calc g ≤ 5 * fwd.1.length := by omega
      _ ≤ 5 * (6 * (m + 1) * (b + 1) * 2 ^ b + 7 * (b + 1) * 3 ^ b) := Nat.mul_le_mul_left 5 hfwd_len'
      _ = 30 * ((m + 1) * (b + 1) * 2 ^ b) + 35 * ((b + 1) * 3 ^ b) := by ring
      _ ≤ 64 * ((m + 1) * (b + 1) * 2 ^ b + (b + 1) * 3 ^ b) := by omega
  have hbounds := gateAt_bounds m b full.1 hval_bwd
  let mul : Fin g → Bool := fun j => (full.1.reverse[j.val]'(by rw [List.length_reverse]; exact j.isLt)).1
  let l : Fin g → Nat := fun j => (full.1.reverse[j.val]'(by rw [List.length_reverse]; exact j.isLt)).2.1
  let r : Fin g → Nat := fun j => (full.1.reverse[j.val]'(by rw [List.length_reverse]; exact j.isLt)).2.2
  have hbounds' : ∀ j : Fin g, l j < 2 + (m + b) ^ 2 + j.val ∧ r j < 2 + (m + b) ^ 2 + j.val := by
    intro j
    simpa [mul, l, r, baseOf] using hbounds ⟨j.val, j.isLt⟩
  have htotal_lt : fwd.2 < baseOf m b + g :=
    lt_of_lt_of_le hfwd_lt (Nat.add_le_add_left (isExt_length_le hext_bwd) _)
  let tap : Fin (m + b) × Fin (m + b) → Nat := fun z => full.2 (slotOf m b z)
  have htap_lt : ∀ z : Fin (m + b) × Fin (m + b), (z.1.val < b ∨ z.2.val < b) → tap z < baseOf m b + g :=
    fun z _ => (hdom_bwd (slotOf m b z) (slotOf_lt_base m b z)).1
  have hfwd_poly :
      evalRev (baseOf m b) (polyInit m b) fwd.1 fwd.2 =
        ∑ π : Equiv.Perm (Fin (m + b)), ∏ i : Fin (m + b), polyInit m b (slotOf m b (i, π i)) := by
    rw [hfwd_eval (polyInit m b) (polyInit_zero m b) (polyInit_one m b)]
    symm
    refine perm_eq_dp_sum m b (fun x y => polyInit m b (slotOf m b (x, y))) fun r c => ?_
    rw [polyInit_slot]
    have hnb : ¬ ((mkR m b r).val < b ∨ (mkR m b c).val < b) := by simp [mkR]
    simp [hnb]
  refine ⟨g, hg_le, mul, l, r, hbounds', fwd.2, tap, htotal_lt, htap_lt, ?_⟩
  intro w
  let initW : Nat → Nat := fun k =>
    if k = 0 then 0
    else if k = 1 then 1
    else if hk : ∃ z : Fin (m + b) × Fin (m + b), slotOf m b z = k then
      let z := Classical.choose hk
      if z.1.val < b ∨ z.2.val < b then w z else 1
    else 0
  have hinitW_eval : ∀ k, MvPolynomial.eval w (polyInit m b k) = initW k := by
    intro k
    dsimp only [polyInit, initW]
    by_cases hk0 : k = 0
    · subst hk0
      have hne : ¬ ∃ z : Fin (m + b) × Fin (m + b), slotOf m b z = 0 := by
        rintro ⟨z, hz⟩; exact slotOf_ne_zero m b z hz
      simp [hne]
    · simp only [hk0, ite_false]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · simp only [hk1, ite_false]
        by_cases hk : ∃ z : Fin (m + b) × Fin (m + b), slotOf m b z = k
        · simp only [hk, dite_true]
          split_ifs <;> simp
        · simp only [hk, dite_false, map_zero]
  have hinitW_0 : initW 0 = 0 := by simp [initW]
  have hinitW_1 : initW 1 = 1 := by simp [initW]
  have hinitW_slot : ∀ z : Fin (m + b) × Fin (m + b),
      initW (slotOf m b z) = if z.1.val < b ∨ z.2.val < b then w z else 1 := by
    intro z
    rw [← hinitW_eval (slotOf m b z), polyInit_slot]
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · refine ⟨evalRev (baseOf m b) initW full.1, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [evalRev_lt_base (baseOf m b) initW full.1 (by omega), hinitW_0]
    · rw [evalRev_lt_base (baseOf m b) initW full.1 (by omega), hinitW_1]
    · intro z
      change evalRev (baseOf m b) initW full.1 (slotOf m b z) = _
      rw [evalRev_lt_base (baseOf m b) initW full.1 (slotOf_lt_base m b z), hinitW_slot z]
    · intro j
      simpa [mul, l, r, baseOf] using evalRev_gateAt m b initW full.1 hval_bwd ⟨j.val, j.isLt⟩
  · intro a hrun
    rcases hrun with ⟨ha0, ha1, haslot, hagates⟩
    have ha_eq : ∀ u < baseOf m b + g, a u = evalRev (baseOf m b) initW full.1 u := by
      intro u hu
      have hagates' : ∀ j : Fin full.1.length,
          a (baseOf m b + j.val) =
            if (full.1.reverse[j]).1 then a (full.1.reverse[j]).2.1 * a (full.1.reverse[j]).2.2
            else a (full.1.reverse[j]).2.1 + a (full.1.reverse[j]).2.2 := by
        intro j
        simpa [mul, l, r, baseOf] using hagates ⟨j.val, j.isLt⟩
      rw [run_eq_evalRev m b full.1 hval_bwd a hagates' u hu]
      refine evalRev_congr_init m b a initW (ha0.trans hinitW_0.symm) (ha1.trans hinitW_1.symm)
        (fun z => (haslot z).trans (hinitW_slot z).symm) full.1 hval_bwd hu ?_
      by_cases hu_base : u < baseOf m b
      · have hd : u = 0 ∨ u = 1 ∨ ∃ z : Fin (m + b) × Fin (m + b), u = slotOf m b z := by
          by_cases hu0 : u = 0
          · exact Or.inl hu0
          · by_cases hu1 : u = 1
            · exact Or.inr (Or.inl hu1)
            · have h2le : 2 ≤ u := by omega
              dsimp only [baseOf] at hu_base
              have hmb_pos : 0 < m + b := by
                by_contra h0
                have h0' : m + b = 0 := by omega
                rw [h0'] at hu_base
                omega
              let d := u - 2
              have hd_lt : d < (m + b) * (m + b) := by
                have : (m + b) ^ 2 = (m + b) * (m + b) := by ring
                omega
              let r0 : Fin (m + b) := ⟨d / (m + b), Nat.div_lt_of_lt_mul hd_lt⟩
              let c0 : Fin (m + b) := ⟨d % (m + b), Nat.mod_lt d hmb_pos⟩
              refine Or.inr (Or.inr ⟨(r0, c0), ?_⟩)
              dsimp only [slotOf, r0, c0]
              have hdiv := Nat.div_add_mod d (m + b)
              have hcomm : d / (m + b) * (m + b) + d % (m + b) = d := by linarith
              omega
        intro _; exact hd
      · exact goodWire_ge m b u (by omega)
    have ha_poly : ∀ u < baseOf m b + g,
        a u = MvPolynomial.eval w (evalRev (baseOf m b) (polyInit m b) full.1 u) := by
      intro u hu
      rw [ha_eq u hu, map_evalRev]
      congr 1
      ext k
      exact (hinitW_eval k).symm
    constructor
    · rw [ha_poly fwd.2 htotal_lt, evalRev_ext_lt (baseOf m b) (polyInit m b) hext_bwd hfwd_lt, hfwd_poly]
      simp only [map_sum, map_prod]
      refine Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun i _ => ?_
      rw [polyInit_slot]
      split_ifs <;> simp
    · intro z hz
      rw [ha_poly (tap z) (htap_lt z hz)]
      dsimp only [tap]
      rw [heval_bwd z hz, MvPolynomial.bind₁_X_right, hfwd_poly, pderiv_perm_poly m b hz]
      simp only [map_sum, map_prod]
      refine Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun i _ => ?_
      rw [polyInit_slot]
      split_ifs <;> simp

end PEqualNP.Outside.L_meta_61165_aux

theorem PEqualNP.Outside.L_meta_61165 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m b : Nat,
  let I := Fin (m+b)
  let C := I × I
  let border := fun (z : C) => z.1.val < b ∨ z.2.val < b
  let slot := fun (z : C) => 2 + z.1.val*(m+b) + z.2.val
  let base := 2+(m+b)^2
  ∃ g : Nat, g ≤ 64*((m+1)*(b+1)*2^b + (b+1)*3^b) ∧
    ∃ mul : Fin g → Bool, ∃ l r : Fin g → Nat,
      (∀ j, l j < base+j.val ∧ r j < base+j.val) ∧
      ∃ total : Nat, ∃ tap : C → Nat, total < base+g ∧
        (∀ z, border z → tap z < base+g) ∧
        ∀ w : C → Nat,
          let entry := fun (i j : I) => if border (i,j) then w (i,j) else 1
          let run := fun (a : Nat → Nat) => a 0 = 0 ∧ a 1 = 1 ∧
            (∀ z, a (slot z) = entry z.1 z.2) ∧ ∀ j : Fin g,
              a (base+j.val) = if mul j then a (l j)*a (r j) else a (l j)+a (r j)
          (∃ a, run a) ∧ ∀ a, run a →
            a total = (∑ π : Equiv.Perm I, ∏ i : I, entry i (π i)) ∧
            ∀ z, border z → a (tap z) =
              ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm I => π z.1 = z.2),
                ∏ i ∈ Finset.univ.erase z.1, entry i (π i)) := by
  intro m b
  dsimp only
  convert PEqualNP.Outside.L_meta_61165_aux.main_proof m b
