import PEqualNP.Defs

-- L-lib-3209 (lane O1): outcome counts of rooted trees of three-colored triangles.

namespace PEqualNP.Outside.L_lib_3209_aux

def pv : Fin 6 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]
def invI : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
def dI : Fin 6 → Fin 6 → Fin 6 := ![![0, 1, 2, 3, 4, 5], ![1, 0, 4, 5, 2, 3], ![2, 3, 0, 1, 5, 4], ![4, 5, 1, 0, 3, 2], ![3, 2, 5, 4, 0, 1], ![5, 4, 3, 2, 1, 0]]

def okB (B : Fin 3 → Fin 3 → Bool) (x y : Fin 6) : Bool :=
  decide (∀ a b : Fin 3, B a b = true → pv x a ≠ pv y b)

def bdV (v : Fin 9 → Bool) : Fin 3 → Fin 3 → Bool := fun a b => v ⟨3*a.val+b.val, by omega⟩

def encV (x y : Fin 3) : Fin 6 :=
  if x = 0 then (if y = 1 then 0 else 1) else if x = 1 then (if y = 0 then 2 else 3)
  else (if y = 0 then 4 else 5)

theorem encV_spec : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
    pv (encV x y) 0 = x ∧ pv (encV x y) 1 = y ∧ pv (encV x y) 2 = z := by
  decide

theorem encV_pv : ∀ k : Fin 6, encV (pv k 0) (pv k 1) = k := by decide

theorem inv_left : ∀ (k : Fin 6) (a : Fin 3), pv (invI k) (pv k a) = a := by decide
theorem inv_right : ∀ (k : Fin 6) (a : Fin 3), pv k (pv (invI k) a) = a := by decide

def dec (k : Fin 6) : Equiv.Perm (Fin 3) :=
  ⟨pv k, pv (invI k), fun a => inv_left k a, fun a => inv_right k a⟩

def enc (g : Equiv.Perm (Fin 3)) : Fin 6 := encV (g 0) (g 1)

theorem enc_spec (g : Equiv.Perm (Fin 3)) (a : Fin 3) : pv (enc g) a = g a := by
  have h01 : g 0 ≠ g 1 := fun h => by have := g.injective h; exact absurd this (by decide)
  have h02 : g 0 ≠ g 2 := fun h => by have := g.injective h; exact absurd this (by decide)
  have h12 : g 1 ≠ g 2 := fun h => by have := g.injective h; exact absurd this (by decide)
  obtain ⟨e0, e1, e2⟩ := encV_spec (g 0) (g 1) (g 2) h01 h02 h12
  fin_cases a
  · exact e0
  · exact e1
  · exact e2

theorem dec_apply (k : Fin 6) (a : Fin 3) : dec k a = pv k a := rfl

theorem dec_enc (g : Equiv.Perm (Fin 3)) : dec (enc g) = g :=
  Equiv.ext (fun a => enc_spec g a)

theorem enc_dec (k : Fin 6) : enc (dec k) = k := encV_pv k

theorem dec_inj {k k' : Fin 6} (h : dec k = dec k') : k = k' := by
  rw [← enc_dec k, ← enc_dec k', h]

theorem symm_dec (k : Fin 6) : (dec k).symm = dec (invI k) := Equiv.ext (fun _ => rfl)

theorem pv0 : ∀ a : Fin 3, pv 0 a = a := by decide
theorem dI0 : ∀ y : Fin 6, dI 0 y = y := by decide

theorem ok_enc (B : Fin 3 → Fin 3 → Bool) (x y : Equiv.Perm (Fin 3)) :
    (∀ a b : Fin 3, B a b = true → x a ≠ y b) ↔ okB B (enc x) (enc y) = true := by
  unfold okB
  rw [decide_eq_true_iff]
  simp only [enc_spec]

theorem board_eq (B : Fin 3 → Fin 3 → Bool) :
    B = bdV ![B 0 0, B 0 1, B 0 2, B 1 0, B 1 1, B 1 2, B 2 0, B 2 1, B 2 2] := by
  funext a b
  fin_cases a <;> fin_cases b <;> rfl


theorem enc_one : enc 1 = 0 := by decide

def cnt6 (r : Fin 6 → Bool) : ℕ :=
  (r 0).toNat + (r 1).toNat + (r 2).toNat + (r 3).toNat + (r 4).toNat + (r 5).toNat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool,
    cnt6 (fun h => okB (bdV ![c0, c1, c2, c3, c4, c5, c6, c7, c8]) 0 h) ∈ [0, 1, 2, 3, 4, 6] := by
  decide +kernel

theorem ite_bool (b : Bool) [Decidable (b = true)] : (if b = true then 1 else 0) = b.toNat := by
  cases b <;> simp

theorem card_cnt (r : Fin 6 → Bool) (inst : DecidablePred (fun h : Fin 6 => r h = true)) :
    (@Finset.filter _ (fun h : Fin 6 => r h = true) inst Finset.univ).card = cnt6 r := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  simp only [ite_bool]
  rfl

def B2 : Fin 3 → Fin 3 → Bool := fun a b => decide (a = 0 ∧ b.val ≤ 1)
def B3 : Fin 3 → Fin 3 → Bool := fun a b => decide ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1))

theorem cnt_B2 : cnt6 (fun h => okB B2 0 h) = 2 := by decide
theorem cnt_B3 : cnt6 (fun h => okB B3 0 h) = 3 := by decide


def linkA (B : Fin 3 → Fin 3 → Bool) (x y : Equiv.Perm (Fin 3)) : Prop :=
  ∀ a b : Fin 3, B a b = true → x a ≠ y b

noncomputable def goodA (n : ℕ) (p : Fin n → Fin (n+1)) (B : Fin n → Fin 3 → Fin 3 → Bool) :
    Finset (Fin (n+1) → Equiv.Perm (Fin 3)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ : Finset (Fin (n+1) → Equiv.Perm (Fin 3))).filter
    (fun c => c 0 = 1 ∧ ∀ i : Fin n, linkA (B i) (c (p i)) (c i.succ))

noncomputable def choicesA (B : Fin 3 → Fin 3 → Bool) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun d => linkA B 1 d)).card

theorem mem_good (n : ℕ) (p : Fin n → Fin (n+1)) (B : Fin n → Fin 3 → Fin 3 → Bool)
    (c : Fin (n+1) → Equiv.Perm (Fin 3)) :
    c ∈ goodA n p B ↔ c 0 = 1 ∧ ∀ i : Fin n, linkA (B i) (c (p i)) (c i.succ) := by
  unfold goodA
  simp

theorem mem_choices (B : Fin 3 → Fin 3 → Bool) (d : Equiv.Perm (Fin 3)) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     d ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun d => linkA B 1 d)) ↔ linkA B 1 d := by
  simp

theorem choices_eq (B : Fin 3 → Fin 3 → Bool) : choicesA B = cnt6 (fun h => okB B 0 h) := by
  rw [← card_cnt (fun h => okB B 0 h) (fun _ => Classical.propDecidable _)]
  unfold choicesA
  apply Finset.card_bij (fun d _ => enc d)
  · intro d hd
    rw [mem_choices] at hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← enc_one]
    exact (ok_enc B 1 d).1 hd
  · intro d1 _ d2 _ h
    rw [← dec_enc d1, ← dec_enc d2, h]
  · intro h hh
    refine ⟨dec h, ?_, enc_dec h⟩
    rw [mem_choices]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    have := (ok_enc B 1 (dec h)).2
    rw [enc_one, enc_dec] at this
    exact this hh

theorem choices_val (B : Fin 3 → Fin 3 → Bool) : choicesA B ∈ [0, 1, 2, 3, 4, 6] := by
  rw [choices_eq, board_eq B]
  exact check6 _ _ _ _ _ _ _ _ _

theorem trans_inv (B : Fin 3 → Fin 3 → Bool) (x : Equiv.Perm (Fin 3)) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun d => linkA B x d)).card) = choicesA B := by
  unfold choicesA
  apply Finset.card_bij (fun d _ => d.trans x.symm)
  · intro d hd
    rw [mem_choices]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    intro a b hab e
    apply hd a b hab
    simp only [Equiv.Perm.one_apply, Equiv.trans_apply] at e
    rw [e, Equiv.apply_symm_apply]
  · intro d1 _ d2 _ h
    apply Equiv.ext
    intro b
    have := congrArg (fun f : Equiv.Perm (Fin 3) => f b) h
    simp only [Equiv.trans_apply] at this
    exact x.symm.injective this
  · intro e he
    rw [mem_choices] at he
    refine ⟨e.trans x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro a b hab h'
      apply he a b hab
      simp only [Equiv.Perm.one_apply, Equiv.trans_apply] at h' ⊢
      exact x.injective h'
    · apply Equiv.ext
      intro b
      simp

theorem good_succ (n : ℕ) (p : Fin (n+1) → Fin (n+2)) (hp : ∀ i, (p i).val ≤ i.val)
    (B : Fin (n+1) → Fin 3 → Fin 3 → Bool) :
    (goodA (n+1) p B).card =
      (goodA n (fun j => ⟨(p j.castSucc).val, by have := hp j.castSucc; simp at this; omega⟩)
        (fun j => B j.castSucc)).card * choicesA (B (Fin.last n)) := by
  set p' : Fin n → Fin (n+1) :=
    fun j => ⟨(p j.castSucc).val, by have := hp j.castSucc; simp at this; omega⟩ with hp'
  set q : Fin (n+1) := ⟨(p (Fin.last n)).val, by have := hp (Fin.last n); simp at this; omega⟩ with hq
  have hpc : ∀ j : Fin n, p j.castSucc = (p' j).castSucc := fun j => Fin.ext rfl
  have hpl : p (Fin.last n) = q.castSucc := Fin.ext rfl
  have H : ∀ c ∈ goodA (n+1) p B, Fin.init c ∈ goodA n p' (fun j => B j.castSucc) := by
    intro c hc
    rw [mem_good] at hc ⊢
    refine ⟨hc.1, ?_⟩
    intro j
    have := hc.2 j.castSucc
    rw [hpc j] at this
    simp only [Fin.init]
    rw [Fin.succ_castSucc] at this
    exact this
  rw [Finset.card_eq_sum_card_fiberwise H]
  rw [Finset.sum_const_nat (m := choicesA (B (Fin.last n)))]
  intro c' hc'
  rw [← trans_inv (B (Fin.last n)) (c' q)]
  symm
  apply Finset.card_bij (fun d _ => (Fin.snoc c' d : Fin (n+2) → Equiv.Perm (Fin 3)))
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [Finset.mem_filter, mem_good]
    rw [mem_good] at hc'
    refine ⟨⟨?_, ?_⟩, Fin.init_snoc _ _⟩
    · have : (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
      exact hc'.1
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [hpl, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        exact hd
      | cast j =>
        rw [hpc j, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hc'.2 j
  · intro d1 _ d2 _ h
    have := congrArg (fun f => f (Fin.last (n+1))) h
    simp only [Fin.snoc_last] at this
    exact this
  · intro c hc
    rw [Finset.mem_filter, mem_good] at hc
    obtain ⟨⟨h0, hl⟩, hi⟩ := hc
    refine ⟨c (Fin.last (n+1)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hl (Fin.last n)
      rw [hpl, Fin.succ_last] at this
      rw [← hi]
      exact this
    · rw [← hi]
      exact Fin.snoc_init_self c

theorem part1 (n : ℕ) : ∀ (p : Fin n → Fin (n+1)) (B : Fin n → Fin 3 → Fin 3 → Bool),
    (∀ i, (p i).val ≤ i.val) → (goodA n p B).card = ∏ i, choicesA (B i) := by
  induction n with
  | zero =>
    intro p B _
    rw [Fin.prod_univ_zero, Finset.card_eq_one]
    refine ⟨fun _ => 1, ?_⟩
    ext c
    rw [mem_good, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, -⟩
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact h0
    · rintro rfl
      exact ⟨rfl, fun i => i.elim0⟩
    -- product over the empty index set
  | succ n ih =>
    intro p B hp
    rw [good_succ n p hp B, ih, Fin.prod_univ_castSucc]
    intro j
    have := hp j.castSucc
    simp only [Fin.coe_castSucc] at this
    exact this


theorem smooth_of_mem (v : ℕ) (h : v ∈ [0, 1, 2, 3, 4, 6]) (h0 : v ≠ 0) : ∃ a b : ℕ, v = 2^a * 3^b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact ⟨0, 0, rfl⟩
  · exact ⟨1, 0, rfl⟩
  · exact ⟨0, 1, rfl⟩
  · exact ⟨2, 0, rfl⟩
  · exact ⟨1, 1, rfl⟩

theorem part1b (n : ℕ) (p : Fin n → Fin (n+1)) (hp : ∀ i, (p i).val ≤ i.val)
    (B : Fin n → Fin 3 → Fin 3 → Bool) (M k : ℕ) (observe : (Fin (n+1) → Equiv.Perm (Fin 3)) → Fin M)
    (hM : 0 < M) (hk : 0 < k)
    (hf : ∀ y : Fin M, (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      ((goodA n p B).filter (fun c => observe c = y)).card) = k) :
    ∃ a b : ℕ, M * k = 2^a * 3^b := by
  have hsum : (goodA n p B).card = M * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := observe) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have : ∀ y ∈ (Finset.univ : Finset (Fin M)), ((goodA n p B).filter (fun c => observe c = y)).card = k := by
      intro y _
      convert hf y using 2
      ext c
      simp only [Finset.mem_filter]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [part1 n p B hp] at hsum
  have hpos : 0 < M * k := Nat.mul_pos hM hk
  have hne : ∀ i, choicesA (B i) ≠ 0 := by
    intro i h
    have := Finset.prod_eq_zero (Finset.mem_univ i) h (f := fun i => choicesA (B i))
    omega
  have := Finset.prod_induction (s := Finset.univ) (fun i => choicesA (B i)) (fun x => ∃ a b : ℕ, x = 2^a * 3^b)
    (fun x y ⟨a1, b1, h1⟩ ⟨a2, b2, h2⟩ => ⟨a1 + a2, b1 + b2, by rw [h1, h2]; ring⟩)
    ⟨0, 0, rfl⟩ (fun i _ => smooth_of_mem _ (choices_val (B i)) (hne i))
  obtain ⟨a, b, hab⟩ := this
  exact ⟨a, b, by rw [← hsum, hab]⟩

theorem div_fin (y k r : ℕ) (hr : r < k) : (y * k + r) / k = y := by
  have hk : 0 < k := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, zero_add]

theorem mod_fin (y k r : ℕ) (hr : r < k) : (y * k + r) % k = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem part2 (M k a b : ℕ) (hM : 0 < M) (hk : 0 < k) (h : M * k = 2^a * 3^b) :
    ∃ (B : Fin (a+b) → Fin 3 → Fin 3 → Bool) (observe : (Fin (a+b+1) → Equiv.Perm (Fin 3)) → Fin M),
      ∀ y : Fin M, (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        ((goodA (a+b) (fun _ => 0) B).filter (fun c => observe c = y)).card) = k := by
  let Bs : Fin (a+b) → Fin 3 → Fin 3 → Bool := fun i => if i.val < a then B2 else B3
  set G := goodA (a+b) (fun _ => 0) Bs with hGd
  have hG : G.card = M * k := by
    rw [hGd, part1 (a+b) (fun _ => 0) Bs (fun i => Nat.zero_le _), Fin.prod_univ_add, h]
    have e1 : ∀ i : Fin a, choicesA (Bs (Fin.castAdd b i)) = 2 := by
      intro i
      simp only [Bs, Fin.coe_castAdd, i.isLt, if_true]
      rw [choices_eq, cnt_B2]
    have e2 : ∀ i : Fin b, choicesA (Bs (Fin.natAdd a i)) = 3 := by
      intro i
      have : ¬ (Fin.natAdd a i).val < a := by simp
      simp only [Bs, this, if_false]
      rw [choices_eq, cnt_B3]
    simp only [e1, e2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let e := G.equivFin
  have hlt : ∀ c (hc : c ∈ G), (e ⟨c, hc⟩).val / k < M := by
    intro c hc
    have := lt_of_lt_of_eq (e ⟨c, hc⟩).isLt hG
    exact (Nat.div_lt_iff_lt_mul hk).2 this
  let obs : (Fin (a+b+1) → Equiv.Perm (Fin 3)) → Fin M := fun c =>
    if hc : c ∈ G then ⟨(e ⟨c, hc⟩).val / k, hlt c hc⟩ else ⟨0, hM⟩
  refine ⟨Bs, obs, ?_⟩
  intro y
  rw [← hGd]
  suffices key : (G.filter (fun c => obs c = y)).card = k by
    convert key using 2
    ext c
    simp only [Finset.mem_filter]
  have hidx : ∀ r : Fin k, y.val * k + r.val < G.card := by
    intro r
    rw [hG]
    have := y.isLt
    have : (y.val + 1) * k ≤ M * k := Nat.mul_le_mul_right k this
    have := r.isLt
    nlinarith
  rw [← Fintype.card_fin k, ← Finset.card_univ]
  apply Finset.card_bij (fun c hc => (⟨(e ⟨c, (Finset.mem_filter.1 hc).1⟩).val % k, Nat.mod_lt _ hk⟩ : Fin k))
  · intro c hc
    exact Finset.mem_univ _
  · intro c1 h1 c2 h2 he
    have f1 := (Finset.mem_filter.1 h1).2
    have f2 := (Finset.mem_filter.1 h2).2
    simp only [obs, dif_pos (Finset.mem_filter.1 h1).1, dif_pos (Finset.mem_filter.1 h2).1] at f1 f2
    have q1 := congrArg Fin.val f1
    have q2 := congrArg Fin.val f2
    simp only at q1 q2
    have he' := congrArg Fin.val he
    simp only at he'
    have hv : (e ⟨c1, (Finset.mem_filter.1 h1).1⟩).val = (e ⟨c2, (Finset.mem_filter.1 h2).1⟩).val := by
      rw [← Nat.div_add_mod (e ⟨c1, _⟩).val k, ← Nat.div_add_mod (e ⟨c2, _⟩).val k, q1, q2, he']
    have := e.injective (Fin.ext hv)
    exact congrArg Subtype.val this
  · intro r _
    let c := (e.symm ⟨y.val * k + r.val, hidx r⟩).val
    have hc : c ∈ G := (e.symm ⟨y.val * k + r.val, hidx r⟩).property
    have hec : e ⟨c, hc⟩ = ⟨y.val * k + r.val, hidx r⟩ := by
      simp only [c, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine ⟨c, Finset.mem_filter.2 ⟨hc, ?_⟩, ?_⟩
    · simp only [obs, dif_pos hc]
      apply Fin.ext
      simp only [hec]
      exact div_fin _ _ _ r.isLt
    · apply Fin.ext
      simp only [hec]
      exact mod_fin _ _ _ r.isLt

end PEqualNP.Outside.L_lib_3209_aux

theorem PEqualNP.Outside.L_lib_3209 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let P := Equiv.Perm (Fin 3)
let Board := Fin 3 → Fin 3 → Bool
let link := fun (B : Board) (x y : P) =>
  ∀ a b : Fin 3, B a b = true → x a ≠ y b
let good := fun (n : Nat) (p : Fin n → Fin (n+1)) (B : Fin n → Board) =>
  (Finset.univ : Finset (Fin (n+1) → P)).filter
    (fun c => c 0 = 1 ∧ ∀ i : Fin n, link (B i) (c (p i)) (c i.succ))
let choices := fun (B : Board) =>
  ((Finset.univ : Finset P).filter (fun d => link B 1 d)).card
(∀ (n : Nat) (p : Fin n → Fin (n+1)), (∀ i : Fin n, (p i).val ≤ i.val) →
  ∀ B : Fin n → Board,
    (good n p B).card = Finset.univ.prod (fun i => choices (B i)) ∧
      ∀ (M k : Nat) (observe : (Fin (n+1) → P) → Fin M), 0 < M → 0 < k →
        (∀ y : Fin M, ((good n p B).filter (fun c => observe c = y)).card = k) →
        ∃ a b : Nat, M * k = 2 ^ a * 3 ^ b) ∧
  (∀ M k a b : Nat, 0 < M → 0 < k → M * k = 2 ^ a * 3 ^ b →
    ∃ (B : Fin (a+b) → Board) (observe : (Fin (a+b+1) → P) → Fin M),
      ∀ y : Fin M,
        ((good (a+b) (fun _ => 0) B).filter (fun c => observe c = y)).card = k) := by
  intro P Board link good choices
  exact ⟨fun n p hp B => ⟨PEqualNP.Outside.L_lib_3209_aux.part1 n p B hp,
      fun M k observe hM hk hf => PEqualNP.Outside.L_lib_3209_aux.part1b n p hp B M k observe hM hk hf⟩,
    fun M k a b hM hk h => PEqualNP.Outside.L_lib_3209_aux.part2 M k a b hM hk h⟩
