import PEqualNP.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange

namespace PEqualNP.Outside.L_lib_1853.Space

open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

def raw (k t : ℕ) (j : Fin k) : List Bool :=
  List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true]

def Has (k t c : ℕ) (F : Set (Fin k → Bool)) : Prop :=
  ∃ gs : List Gate, gs.length ≤ c ∧
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
    (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < t + 2 + j) ∧
    ∀ f ∈ F, ∃ p < t + 2 + gs.length, ∀ e : Fin k, (wf gs (raw k t e)).getD p false = f e

def Base (k t : ℕ) : Set (Fin k → Bool) :=
  {f | (∃ i < t, f = fun j => j.val.testBit i) ∨ f = (fun _ => false) ∨ f = (fun _ => true)}

def bz (x : Bool) : ZMod 2 := if x then 1 else 0

def zb (z : ZMod 2) : Bool := decide (z = 1)

noncomputable def pt {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (j : ℕ) : Fld :=
  ∑ i : Fin t, if j.testBit i.val then b i else 0

noncomputable def yfun (k r : ℕ) {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (C : Fin r → Fin t → ZMod 2) : Fin k → Bool :=
  fun j => zb (∑ i : Fin r, ∑ a : Fin t, C i a * b.repr ((pt b j.val) ^ i.val) a)

def Joined (k t s : ℕ) (x y : Fin k → Bool) : Prop :=
  ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧ C.size ≤ s ∧
    ∃ p q : Fin (t+2+C.size), ∀ j : Fin k,
      (C.wires (raw k t j)).getD p.val false = x j ∧ (C.wires (raw k t j)).getD q.val false = y j

theorem fw_wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem fw_wf_length (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have h := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at h ⊢
    rw [h]
    simp
    omega

theorem fw_raw_length (k t : ℕ) (j : Fin k) : (raw k t j).length = t + 2 := by
  simp [raw]

theorem fw_getD_snoc_lt (l : List Bool) (x : Bool) (i : ℕ) (h : i < l.length) :
    (l ++ [x]).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem fw_getD_snoc_eq (l : List Bool) (x : Bool) :
    (l ++ [x]).getD l.length false = x := by
  simp [List.getD_eq_getElem?_getD]

theorem has_gate2 {k t c : ℕ} {F : Set (Fin k → Bool)} {f g : Fin k → Bool} (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (h : Has k t c F)
    (hf : f ∈ F) (hg : g ∈ F) :
    Has k t (c + 1) (insert (fun e => op.eval [f e, g e]) F) := by
  obtain ⟨gs, hlen, hok, hrb, hF⟩ := h
  obtain ⟨p, hp, hpv⟩ := hF f hf
  obtain ⟨q, hq, hqv⟩ := hF g hg
  refine ⟨gs ++ [⟨op, [p, q]⟩], by simp; omega, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact hok g' h1
    · simp only [List.mem_singleton] at h1
      subst h1
      exact ⟨hop, by simp⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hj' : j < gs.length
    · have e1 : (gs ++ [(⟨op, [p, q]⟩ : Gate)]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
      rw [e1] at hi
      exact hrb j hj' i hi
    · have hj2 : j = gs.length := by omega
      subst hj2
      have e1 : (gs ++ [(⟨op, [p, q]⟩ : Gate)]).getD gs.length ⟨GateOp.or, []⟩ = ⟨op, [p, q]⟩ := by
        simp [List.getD_eq_getElem?_getD]
      rw [e1] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro f' hf'
    rcases hf' with rfl | hf'
    · refine ⟨t + 2 + gs.length, by simp, ?_⟩
      intro e
      rw [fw_wf_snoc]
      have hl : (wf gs (raw k t e)).length = t + 2 + gs.length := by
        rw [fw_wf_length, fw_raw_length]
      rw [← hl, fw_getD_snoc_eq]
      simp only [List.map_cons, List.map_nil, hpv e, hqv e]
    · obtain ⟨p', hp', hpv'⟩ := hF f' hf'
      refine ⟨p', by simp; omega, ?_⟩
      intro e
      rw [fw_wf_snoc, fw_getD_snoc_lt _ _ _ (by rw [fw_wf_length, fw_raw_length]; exact hp')]
      exact hpv' e

theorem has_base (k t : ℕ) : Has k t 0 (Base k t) := by
  refine ⟨[], le_refl _, by simp, by simp, ?_⟩
  intro f hf
  rcases hf with ⟨i, hi, rfl⟩ | rfl | rfl
  · refine ⟨i, by simp; omega, ?_⟩
    intro e
    simp [wf, raw, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
  · refine ⟨t, by simp, ?_⟩
    intro e
    simp [wf, raw, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  · refine ⟨t + 1, by simp, ?_⟩
    intro e
    simp [wf, raw, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem has_mono {k t c c' : ℕ} {F G : Set (Fin k → Bool)} (h : Has k t c F) (hc : c ≤ c')
    (hG : G ⊆ F) : Has k t c' G := by
  obtain ⟨gs, hlen, hok, hrb, hF⟩ := h
  exact ⟨gs, hlen.trans hc, hok, hrb, fun f hf => hF f (hG hf)⟩

theorem has_and {k t c : ℕ} {F : Set (Fin k → Bool)} {f g : Fin k → Bool} (h : Has k t c F)
    (hf : f ∈ F) (hg : g ∈ F) : Has k t (c + 1) (insert (fun e => f e && g e) F) := by
  have h1 := has_gate2 GateOp.and (by simp) h hf hg
  have e1 : (fun e => GateOp.and.eval [f e, g e]) = (fun e => f e && g e) := by
    funext e
    simp [GateOp.eval]
  rwa [e1] at h1

theorem has_or {k t c : ℕ} {F : Set (Fin k → Bool)} {f g : Fin k → Bool} (h : Has k t c F)
    (hf : f ∈ F) (hg : g ∈ F) : Has k t (c + 1) (insert (fun e => f e || g e) F) := by
  have h1 := has_gate2 GateOp.or (by simp) h hf hg
  have e1 : (fun e => GateOp.or.eval [f e, g e]) = (fun e => f e || g e) := by
    funext e
    simp [GateOp.eval]
  rwa [e1] at h1

theorem has_not {k t c : ℕ} {F : Set (Fin k → Bool)} {f : Fin k → Bool} (h : Has k t c F)
    (hf : f ∈ F) : Has k t (c + 1) (insert (fun e => !f e) F) := by
  have h1 := has_gate2 GateOp.not (by simp) h hf hf
  have e1 : (fun e => GateOp.not.eval [f e, f e]) = (fun e => !f e) := by
    funext e
    simp [GateOp.eval]
  rwa [e1] at h1

theorem has_xor {k t c : ℕ} {F : Set (Fin k → Bool)} {f g : Fin k → Bool} (h : Has k t c F)
    (hf : f ∈ F) (hg : g ∈ F) : Has k t (c + 4) (insert (fun e => xor (f e) (g e)) F) := by
  have h1 := has_or h hf hg
  have h2 := has_and h1 (Set.mem_insert_of_mem _ hf) (Set.mem_insert_of_mem _ hg)
  have h3 := has_not h2 (Set.mem_insert _ _)
  have h4 := has_and h3 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Set.mem_insert _ _)
  refine has_mono h4 (le_refl _) ?_
  intro x hx
  rcases hx with rfl | hx
  · left
    funext e
    cases f e <;> cases g e <;> rfl
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ hx)))

theorem has_joined {k t c : ℕ} {F : Set (Fin k → Bool)} {x y : Fin k → Bool} (h : Has k t c F)
    (hx : x ∈ F) (hy : y ∈ F) : Joined k t c x y := by
  obtain ⟨gs, hlen, hok, hrb, hF⟩ := h
  obtain ⟨p, hp, hpv⟩ := hF x hx
  obtain ⟨q, hq, hqv⟩ := hF y hy
  refine ⟨⟨gs, 0⟩, hok, ?_, hlen, ⟨p, hp⟩, ⟨q, hq⟩, fun j => ⟨hpv j, hqv j⟩⟩
  intro j hj i hi
  exact hrb j hj i hi

def lup_Gen {k : ℕ} (F : Set (Fin k → Bool)) (f : Fin k → Bool) : Prop :=
  f ∈ F ∨ (∃ g ∈ F, ∃ h ∈ F, f = fun e => g e && h e) ∨
    (∃ g ∈ F, ∃ h ∈ F, f = fun e => g e || h e) ∨ ∃ g ∈ F, f = fun e => !g e

theorem lup_gen_step {k t c : ℕ} {F : Set (Fin k → Bool)} {f : Fin k → Bool}
    (h : Has k t c F) (hf : lup_Gen F f) : Has k t (c + 1) (insert f F) := by
  rcases hf with hf | ⟨g, hg, g', hg', rfl⟩ | ⟨g, hg, g', hg', rfl⟩ | ⟨g, hg, rfl⟩
  · exact has_mono h (Nat.le_succ c) (Set.insert_subset hf (subset_refl F))
  · exact has_and h hg hg'
  · exact has_or h hg hg'
  · exact has_not h hg

theorem lup_gen_mono {k : ℕ} {F G : Set (Fin k → Bool)} {f : Fin k → Bool} (hFG : F ⊆ G)
    (hf : lup_Gen F f) : lup_Gen G f := by
  rcases hf with hf | ⟨g, hg, g', hg', rfl⟩ | ⟨g, hg, g', hg', rfl⟩ | ⟨g, hg, rfl⟩
  · exact Or.inl (hFG hf)
  · exact Or.inr (Or.inl ⟨g, hFG hg, g', hFG hg', rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨g, hFG hg, g', hFG hg', rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨g, hFG hg, rfl⟩))

theorem lup_par {k t c : ℕ} {F : Set (Fin k → Bool)} (h : Has k t c F)
    (G : Finset (Fin k → Bool)) (hG : ∀ f ∈ G, lup_Gen F f) :
    Has k t (c + G.card) (F ∪ ↑G) := by
  classical
  induction G using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    have h1 := ih (fun f hf => hG f (Finset.mem_insert_of_mem hf))
    have h2 := lup_gen_step h1
      (lup_gen_mono Set.subset_union_left (hG a (Finset.mem_insert_self a s)))
    rw [Finset.card_insert_of_notMem ha, Finset.coe_insert, Set.union_insert]
    exact h2

theorem lup_parm {k t c m : ℕ} {F : Set (Fin k → Bool)} (h : Has k t c F)
    (G : Finset (Fin k → Bool)) (hG : ∀ f ∈ G, lup_Gen F f) (hm : G.card ≤ m) :
    Has k t (c + m) (F ∪ ↑G) :=
  has_mono (lup_par h G hG) (by omega) (subset_refl _)

def lup_gm (k l d v : ℕ) : Fin k → Bool := fun j => decide ((j.val / 2^l) % 2^d = v)

theorem lup_mod_succ (n d v : ℕ) (hv : v < 2^(d+1)) :
    decide (n % 2^(d+1) = v) = (decide (n % 2^d = v % 2^d) && (n.testBit d == v.testBit d)) := by
  have hv2 : v % 2^(d+1) = v := Nat.mod_eq_of_lt hv
  have e1 : n % 2^(d+1) = n % 2^d + 2^d * (n / 2^d % 2) := Nat.mod_pow_succ
  have e2 : v = v % 2^d + 2^d * (v / 2^d % 2) := by
    have := @Nat.mod_pow_succ v 2 d
    rw [hv2] at this
    exact this
  have a1 : n % 2^d < 2^d := Nat.mod_lt _ (by positivity)
  have a2 : v % 2^d < 2^d := Nat.mod_lt _ (by positivity)
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [e1]
  rcases Nat.mod_two_eq_zero_or_one (n / 2^d) with hn | hn <;>
    rcases Nat.mod_two_eq_zero_or_one (v / 2^d) with hw | hw <;>
    rw [hn] <;> rw [hw] at e2 <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at e2 ⊢ <;>
    constructor <;> intro hh <;> simp at hh ⊢ <;> omega

theorem lup_minterms (k t l : ℕ) : ∀ d, l + d ≤ t → ∀ (c : ℕ) (F : Set (Fin k → Bool)),
    Has k t c F → Base k t ⊆ F →
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ v, lup_gm k l d v ∈ F') ∧
      Has k t (c + (2*2^d + d)) F' := by
  intro d
  induction d with
  | zero =>
    intro _ c F h hB
    refine ⟨F, subset_refl F, ?_, has_mono h (by omega) (subset_refl F)⟩
    intro v
    apply hB
    by_cases hv : v = 0
    · right; right; funext j; simp [lup_gm, hv, Nat.mod_one]
    · right; left; funext j; simp [lup_gm, Nat.mod_one]; exact fun h => hv h.symm
  | succ d ih =>
    intro hd c F h hB
    obtain ⟨F1, hF1, hm1, h1⟩ := ih (by omega) c F h hB
    have hbit : (fun j : Fin k => j.val.testBit (d+l)) ∈ F1 :=
      hF1 (hB (Or.inl ⟨d+l, by omega, rfl⟩))
    have h2 := has_not h1 hbit
    classical
    have hG : ∀ f ∈ (Finset.range (2^(d+1))).image (fun v => lup_gm k l (d+1) v),
        lup_Gen (insert (fun e : Fin k => !e.val.testBit (d+l)) F1) f := by
      intro f hf
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
      have hv' : v < 2^(d+1) := Finset.mem_range.1 hv
      right; left
      by_cases hb : v.testBit d = true
      · refine ⟨lup_gm k l d (v % 2^d), Or.inr (hm1 _), fun j => j.val.testBit (d+l),
          Or.inr hbit, ?_⟩
        funext j
        simp only [lup_gm]
        rw [lup_mod_succ _ _ _ hv', hb, Nat.testBit_div_two_pow]
        simp
      · refine ⟨lup_gm k l d (v % 2^d), Or.inr (hm1 _), fun j => !j.val.testBit (d+l),
          Or.inl rfl, ?_⟩
        have hb' : v.testBit d = false := by simpa using hb
        funext j
        simp only [lup_gm]
        rw [lup_mod_succ _ _ _ hv', hb', Nat.testBit_div_two_pow]
        simp
    have h3 := lup_parm h2 _ hG (m := 2^(d+1))
      (le_trans Finset.card_image_le (by simp))
    refine ⟨_, ?_, ?_, has_mono h3 (by rw [pow_succ]; omega) (subset_refl _)⟩
    · exact fun f hf => Or.inl (Or.inr (hF1 hf))
    · intro v
      by_cases hv : v < 2^(d+1)
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨v, Finset.mem_range.2 hv, rfl⟩))
      · refine Or.inl (Or.inr (hF1 (hB (Or.inr (Or.inl ?_)))))
        funext j
        simp only [lup_gm, decide_eq_false_iff_not]
        intro hh
        have := Nat.mod_lt (j.val / 2^l) (show 0 < 2^(d+1) by positivity)
        omega

def lup_pat (k l h i : ℕ) (T : Finset ℕ) : Fin k → Bool :=
  fun j => decide (j.val % 2^l / h = i ∧ j.val % 2^l % h ∈ T)

theorem lup_strip (k t l h i : ℕ) : ∀ d, d ≤ h → ∀ (c : ℕ) (F : Set (Fin k → Bool)),
    Has k t c F → (fun _ => false) ∈ F → (∀ u, lup_gm k 0 l u ∈ F) →
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ T, T ⊆ Finset.range d → lup_pat k l h i T ∈ F') ∧
      Has k t (c + 2^d) F' := by
  intro d
  induction d with
  | zero =>
    intro _ c F hH h0 _
    refine ⟨F, subset_refl F, ?_, has_mono hH (by omega) (subset_refl F)⟩
    intro T hT
    have : T = ∅ := by simpa using hT
    subst this
    have : lup_pat k l h i ∅ = fun _ => false := by funext j; simp [lup_pat]
    rw [this]; exact h0
  | succ d ih =>
    intro hd c F hH h0 hm
    obtain ⟨F1, hF1, hp1, h1⟩ := ih (by omega) c F hH h0 hm
    classical
    have hG : ∀ f ∈ (Finset.range d).powerset.image (fun T => lup_pat k l h i (insert d T)),
        lup_Gen F1 f := by
      intro f hf
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hf
      right; right; left
      refine ⟨lup_pat k l h i T, hp1 T (Finset.mem_powerset.1 hT), lup_gm k 0 l (i*h+d),
        hF1 (hm _), ?_⟩
      funext j
      have hu := @Nat.div_mod_unique h (j.val % 2^l) i d (by omega)
      rw [Bool.eq_iff_iff]
      simp only [lup_pat, lup_gm, pow_zero, Nat.div_one, decide_eq_true_eq, Bool.or_eq_true,
        Finset.mem_insert]
      constructor
      · rintro ⟨a, b | b⟩
        · right
          have := hu.1 ⟨a, b⟩
          rw [Nat.mul_comm]; omega
        · exact Or.inl ⟨a, b⟩
      · rintro (⟨a, b⟩ | b)
        · exact ⟨a, Or.inr b⟩
        · have := hu.2 ⟨by rw [Nat.mul_comm h i]; omega, by omega⟩
          exact ⟨this.1, Or.inl this.2⟩
    have h3 := lup_parm h1 _ hG (m := 2^d) (le_trans Finset.card_image_le (by simp))
    refine ⟨_, ?_, ?_, has_mono h3 (by rw [pow_succ]; omega) (subset_refl _)⟩
    · exact fun f hf => Or.inl (hF1 hf)
    · intro T hT
      by_cases hdT : d ∈ T
      · refine Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨T.erase d, ?_, ?_⟩))
        · rw [Finset.mem_powerset]
          intro x hx
          have h1 := Finset.mem_erase.1 hx
          have h2 := Finset.mem_range.1 (hT h1.2)
          exact Finset.mem_range.2 (by omega)
        · rw [Finset.insert_erase hdT]
      · refine Or.inl (hp1 T ?_)
        intro x hx
        have h2 := Finset.mem_range.1 (hT hx)
        have : x ≠ d := fun hxd => hdT (hxd ▸ hx)
        exact Finset.mem_range.2 (by omega)

theorem lup_strips (k t l h : ℕ) : ∀ n, ∀ (c : ℕ) (F : Set (Fin k → Bool)),
    Has k t c F → (fun _ => false) ∈ F → (∀ u, lup_gm k 0 l u ∈ F) →
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧
      (∀ i < n, ∀ T, T ⊆ Finset.range h → lup_pat k l h i T ∈ F') ∧
      Has k t (c + n * 2^h) F' := by
  intro n
  induction n with
  | zero =>
    intro c F hH _ _
    exact ⟨F, subset_refl F, fun i hi => absurd hi (Nat.not_lt_zero i),
      has_mono hH (by omega) (subset_refl F)⟩
  | succ n ih =>
    intro c F hH h0 hm
    obtain ⟨F1, hF1, hp1, h1⟩ := ih c F hH h0 hm
    obtain ⟨F2, hF2, hp2, h2⟩ := lup_strip k t l h n h (le_refl h) _ F1 h1 (hF1 h0)
      (fun u => hF1 (hm u))
    refine ⟨F2, hF1.trans hF2, ?_, has_mono h2 (by rw [Nat.succ_mul]; omega) (subset_refl _)⟩
    intro i hi T hT
    by_cases hin : i < n
    · exact hF2 (hp1 i hin T hT)
    · have : i = n := by omega
      subst this
      exact hp2 T hT

def lup_orN {k : ℕ} (f : ℕ → Fin k → Bool) (n : ℕ) : Fin k → Bool :=
  fun j => decide (∃ i < n, f i j = true)

theorem lup_bigor {k t : ℕ} (f : ℕ → Fin k → Bool) : ∀ n, ∀ (c : ℕ) (F : Set (Fin k → Bool)),
    Has k t c F → (fun _ => false) ∈ F → (∀ i < n, f i ∈ F) →
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ lup_orN f n ∈ F' ∧ Has k t (c + n) F' := by
  intro n
  induction n with
  | zero =>
    intro c F hH h0 _
    refine ⟨F, subset_refl F, ?_, hH⟩
    have : lup_orN f 0 = fun _ => false := by funext j; simp [lup_orN]
    rw [this]; exact h0
  | succ n ih =>
    intro c F hH h0 hf
    obtain ⟨F1, hF1, ho, h1⟩ := ih c F hH h0 (fun i hi => hf i (by omega))
    have h2 := has_or h1 ho (hF1 (hf n (by omega)))
    refine ⟨_, fun g hg => Or.inr (hF1 hg), Or.inl ?_, h2⟩
    funext j
    rw [Bool.eq_iff_iff]
    simp only [lup_orN, decide_eq_true_eq, Bool.or_eq_true]
    constructor
    · rintro ⟨i, hi, hfi⟩
      by_cases hin : i < n
      · exact Or.inl ⟨i, hin, hfi⟩
      · have : i = n := by omega
        subst this
        exact Or.inr hfi
    · rintro (⟨i, hi, hfi⟩ | hfn)
      · exact ⟨i, by omega, hfi⟩
      · exact ⟨n, by omega, hfn⟩

theorem lup_cols {k t : ℕ} (P : ℕ) (m : ℕ → Fin k → Bool) (fam : ℕ → ℕ → Fin k → Bool) :
    ∀ n, ∀ (c : ℕ) (F : Set (Fin k → Bool)),
    Has k t c F → (fun _ => false) ∈ F → (∀ v, m v ∈ F) → (∀ v, ∀ i < P, fam v i ∈ F) →
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧
      (∀ v < n, (fun j => m v j && lup_orN (fam v) P j) ∈ F') ∧
      Has k t (c + n * (P + 1)) F' := by
  intro n
  induction n with
  | zero =>
    intro c F hH _ _ _
    exact ⟨F, subset_refl F, fun i hi => absurd hi (Nat.not_lt_zero i),
      has_mono hH (by omega) (subset_refl F)⟩
  | succ n ih =>
    intro c F hH h0 hm hfam
    obtain ⟨F1, hF1, hp1, h1⟩ := ih c F hH h0 hm hfam
    obtain ⟨F2, hF2, ho, h2⟩ := lup_bigor (fam n) P _ F1 h1 (hF1 h0)
      (fun i hi => hF1 (hfam n i hi))
    have h3 := has_and h2 (hF2 (hF1 (hm n))) ho
    refine ⟨_, fun g hg => Or.inr (hF2 (hF1 hg)), ?_,
      has_mono h3 (by rw [Nat.succ_mul]; omega) (subset_refl _)⟩
    intro v hv
    by_cases hvn : v < n
    · exact Or.inr (hF2 (hp1 v hvn))
    · have : v = n := by omega
      subst this
      exact Or.inl rfl

noncomputable def lup_X {k : ℕ} (x : Fin k → Bool) (n : ℕ) : Bool :=
  if hn : n < k then x ⟨n, hn⟩ else false

noncomputable def lup_T {k : ℕ} (x : Fin k → Bool) (l h v i : ℕ) : Finset ℕ :=
  (Finset.range h).filter (fun ρ => lup_X x (i*h+ρ + 2^l*v) = true)

theorem lup_correct (k t l h P V : ℕ) (hh : 0 < h) (hl : l ≤ t) (hk : k ≤ 2^t)
    (hP : 2^l / h < P) (hV : k / 2^l < V) (x : Fin k → Bool) :
    x = lup_orN (fun v => fun j => lup_gm k l (t-l) v j &&
      lup_orN (fun i => lup_pat k l h i (lup_T x l h v i)) P j) V := by
  funext j
  have hj : j.val < 2^l * 2^(t-l) := by
    rw [← pow_add, Nat.add_sub_cancel' hl]; exact lt_of_lt_of_le j.isLt hk
  have hdiv : j.val / 2^l < 2^(t-l) := Nat.div_lt_of_lt_mul hj
  have hmod : (j.val / 2^l) % 2^(t-l) = j.val / 2^l := Nat.mod_eq_of_lt hdiv
  have hrec : j.val % 2^l / h * h + j.val % 2^l % h + 2^l * (j.val / 2^l) = j.val := by
    rw [Nat.div_add_mod', Nat.mod_add_div]
  have hXj : lup_X x j.val = x j := by simp [lup_X]
  rw [Bool.eq_iff_iff]
  simp only [lup_orN, lup_gm, lup_pat, lup_T, decide_eq_true_eq, Bool.and_eq_true,
    Finset.mem_filter, Finset.mem_range, hmod]
  constructor
  · intro hx
    refine ⟨j.val / 2^l, ?_, rfl, j.val % 2^l / h, ?_, rfl, Nat.mod_lt _ hh, ?_⟩
    · exact lt_of_le_of_lt (Nat.div_le_div_right (le_of_lt j.isLt)) hV
    · refine lt_of_le_of_lt (Nat.div_le_div_right (le_of_lt (Nat.mod_lt _ (by positivity)))) hP
    · rw [hrec, hXj]; exact hx
  · rintro ⟨v, _, hv, i, _, hi, _, hX⟩
    subst hv; subst hi
    rw [hrec, hXj] at hX
    exact hX

theorem lup_pow_bound : ∀ t : ℕ, 32 ≤ t → 20000 * (t*t) ≤ 2^t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem lup_log_bound : ∀ L : ℕ, 8 ≤ L → 10*L + 85 ≤ 2^L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem lup_arith (k t : ℕ) (ht : 256 ≤ t) (hk1 : 2^(t-1) < k) (hk2 : k ≤ 2^t) :
    Nat.log 2 t + 8 ≤ t ∧ 0 < t - 2 * Nat.log 2 t - 17 ∧
    (2*2^(Nat.log 2 t + 8) + (Nat.log 2 t + 8)) + (2*2^(t-(Nat.log 2 t + 8)) +
      (t-(Nat.log 2 t + 8))) +
      (2^(Nat.log 2 t + 8) / (t - 2 * Nat.log 2 t - 17) + 1) * 2^(t - 2 * Nat.log 2 t - 17) +
      (k / 2^(Nat.log 2 t + 8) + 1) *
        ((2^(Nat.log 2 t + 8) / (t - 2 * Nat.log 2 t - 17) + 1) + 1) +
      (k / 2^(Nat.log 2 t + 8) + 1) ≤ 7*k/(5*t) := by
  have hL1 : 2^(Nat.log 2 t) ≤ t := Nat.pow_log_le_self 2 (by omega)
  have hL2 : t < 2^(Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  have hL8 : 8 ≤ Nat.log 2 t := by
    by_contra hc
    have : 2^(Nat.log 2 t + 1) ≤ 2^8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  have hLb := lup_log_bound _ hL8
  generalize Nat.log 2 t = L at *
  obtain ⟨h, hh⟩ : ∃ h, h = t - 2*L - 17 := ⟨_, rfl⟩
  have hh5 : 4*t ≤ 5*h := by omega
  have hsum : (L+8) + h + (L+9) = t := by omega
  have hl : L + 8 ≤ t := by omega
  rw [← hh]
  refine ⟨hl, by omega, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2^(L+8) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2^(t-(L+8)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 2^h := ⟨_, rfl⟩
  have hA1 : A = 256 * 2^L := by rw [hA, pow_add]; ring
  have hA2 : A ≤ 256 * t := by omega
  have hA3 : 128 * t < A := by rw [pow_succ] at hL2; omega
  have h2t : 2^t < 2 * k := by
    have : 2^t = 2 * 2^(t-1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hAB : A * B = 2^t := by rw [hA, hB, ← pow_add]; congr 1; omega
  have hAH : A * H * 2^(L+9) = 2^t := by rw [hA, hH, ← pow_add, ← pow_add, hsum]
  have hL9 : 256 * t ≤ 2^(L+9) := by
    have : 2^(L+9) = 256 * 2^(L+1) := by rw [pow_add 2 (L+1) 8]; ring
    omega
  rw [← hA, ← hB, ← hH]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A / h := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = k / A := ⟨_, rfl⟩
  rw [← hQ, ← hV]
  have hQh : Q * h ≤ A := by rw [hQ]; exact Nat.div_mul_le_self A h
  have hVA : V * A ≤ k := by rw [hV]; exact Nat.div_mul_le_self k A
  have hQ2 : 2 * Q ≤ Q * h := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Q (by omega)
  have hQA : Q + 1 ≤ A := by omega
  have hpb := lup_pow_bound t (by omega)
  have ht2 : 10000 * (t*t) < k := by omega
  have e2 : 64 * (t * B) < k := by
    have : 128 * t * B ≤ A * B := Nat.mul_le_mul_right B (le_of_lt hA3)
    have h' : 128 * t * B = 128 * (t * B) := by ring
    omega
  have e3 : 128 * (t * (A * H)) < k := by
    have : A * H * (256 * t) ≤ A * H * 2^(L+9) := Nat.mul_le_mul_left _ hL9
    have h' : A * H * (256 * t) = 256 * (t * (A * H)) := by ring
    omega
  have e3' : t * ((Q + 1) * H) ≤ t * (A * H) :=
    Nat.mul_le_mul_left t (Nat.mul_le_mul_right H hQA)
  have e4 : 4 * (t * (V * Q)) ≤ 5 * k := by
    have a1 : V * (Q * h) ≤ V * A := Nat.mul_le_mul_left V hQh
    have a2 : (4 * t) * (V * Q) ≤ (5 * h) * (V * Q) := Nat.mul_le_mul_right _ hh5
    have a3 : (5 * h) * (V * Q) = 5 * (V * (Q * h)) := by ring
    have a4 : (4 * t) * (V * Q) = 4 * (t * (V * Q)) := by ring
    omega
  have e5 : 128 * (t * V) ≤ k := by
    have : V * (128 * t) ≤ V * A := Nat.mul_le_mul_left V (le_of_lt hA3)
    have h' : V * (128 * t) = 128 * (t * V) := by ring
    omega
  have e1 : t * A ≤ 256 * (t * t) := by
    have := Nat.mul_le_mul_left t hA2
    have h' : t * (256 * t) = 256 * (t * t) := by ring
    omega
  have e6 : t * Q ≤ t * A := Nat.mul_le_mul_left t (by omega)
  have e7 : t ≤ t * t := Nat.le_mul_self t
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hsub : L + 8 + (t - (L + 8)) = t := by omega
  have key : (2*A + (L+8) + (2*B + (t-(L+8))) + (Q+1)*H + (V+1)*((Q+1)+1) + (V+1)) * (5*t)
      = 10 * (t*A) + 5 * (t*t) + 10 * (t*B) + 5 * (t*((Q+1)*H)) + 5 * (t*(V*Q))
        + 15 * (t*V) + 5 * (t*Q) + 15 * t := by
    have : 2*A + (L+8) + (2*B + (t-(L+8))) = 2*A + 2*B + t := by omega
    rw [this]; ring
  rw [key]
  omega

theorem lupanov : ∃ T0 : ℕ, ∀ k t : ℕ, T0 ≤ t → 2^(t-1) < k → k ≤ 2^t →
    ∀ (x : Fin k → Bool) (c : ℕ) (F : Set (Fin k → Bool)), Has k t c F → Base k t ⊆ F →
      ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ x ∈ F' ∧ Has k t (c + 7*k/(5*t)) F' := by
  refine ⟨256, ?_⟩
  intro k t ht hk1 hk2 x c F hH hB
  obtain ⟨hl, hh, har⟩ := lup_arith k t ht hk1 hk2
  generalize Nat.log 2 t + 8 = l at *
  generalize t - 2 * Nat.log 2 t - 17 = h at *
  have h0 : (fun _ : Fin k => false) ∈ F := hB (Or.inr (Or.inl rfl))
  obtain ⟨F1, hF1, hm1, h1⟩ := lup_minterms k t 0 l (by omega) c F hH hB
  obtain ⟨F2, hF2, hm2, h2⟩ := lup_minterms k t l (t-l) (by omega) _ F1 h1 (hB.trans hF1)
  obtain ⟨F3, hF3, hp3, h3⟩ := lup_strips k t l h (2^l/h+1) _ F2 h2 (hF2 (hF1 h0))
    (fun u => hF2 (hm1 u))
  obtain ⟨F4, hF4, hc4, h4⟩ := lup_cols (2^l/h+1) (fun v => lup_gm k l (t-l) v)
    (fun v i => lup_pat k l h i (lup_T x l h v i)) (k/2^l+1) _ F3 h3 (hF3 (hF2 (hF1 h0)))
    (fun v => hF3 (hm2 v))
    (fun v i hi => hp3 i hi _ (Finset.filter_subset _ _))
  obtain ⟨F5, hF5, ho5, h5⟩ := lup_bigor (fun v => fun j => lup_gm k l (t-l) v j &&
      lup_orN (fun i => lup_pat k l h i (lup_T x l h v i)) (2^l/h+1) j) (k/2^l+1) _ F4 h4
    (hF4 (hF3 (hF2 (hF1 h0)))) hc4
  refine ⟨F5, hF1.trans (hF2.trans (hF3.trans (hF4.trans hF5))), ?_,
    has_mono h5 (by omega) (subset_refl _)⟩
  rw [lup_correct k t l h (2^l/h+1) (k/2^l+1) hh hl hk2 (Nat.lt_succ_self _)
    (Nat.lt_succ_self _) x]
  exact ho5

theorem xm_zb_add (a b : ZMod 2) : zb (a + b) = xor (zb a) (zb b) := by
  revert a b; unfold zb; decide +kernel

def xm_xs {k N : ℕ} (g : Fin N → (Fin k → Bool)) (T : Finset (Fin N)) : Fin k → Bool :=
  fun e => zb (∑ i ∈ T, bz (g i e))

theorem xm_xs_empty {k N : ℕ} (g : Fin N → (Fin k → Bool)) :
    xm_xs g ∅ = fun _ => false := by
  funext e; simp [xm_xs, zb]

theorem xm_xs_union {k N : ℕ} (g : Fin N → (Fin k → Bool)) (T U : Finset (Fin N))
    (h : Disjoint T U) : xm_xs g (T ∪ U) = fun e => xor (xm_xs g T e) (xm_xs g U e) := by
  funext e
  simp only [xm_xs]
  rw [Finset.sum_union h, xm_zb_add]

theorem xm_xs_single {k N : ℕ} (g : Fin N → (Fin k → Bool)) (a : Fin N) :
    xm_xs g {a} = g a := by
  funext e
  simp only [xm_xs, Finset.sum_singleton, bz, zb]
  cases g a e <;> simp

theorem xm_many {k t : ℕ} {ι : Type} (f h : ι → (Fin k → Bool)) (S : Finset ι) :
    ∀ (c : ℕ) (F : Set (Fin k → Bool)), Has k t c F → (∀ i ∈ S, f i ∈ F ∧ h i ∈ F) →
      ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ i ∈ S, (fun e => xor (f i e) (h i e)) ∈ F') ∧
        Has k t (c + 4 * S.card) F' := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro c F hH _
    exact ⟨F, subset_rfl, by simp, by simpa using hH⟩
  | insert a S ha ih =>
    intro c F hH hS
    obtain ⟨F1, hF1, h1, hH1⟩ := ih c F hH (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    have ha' := hS a (Finset.mem_insert_self a S)
    refine ⟨insert (fun e => xor (f a e) (h a e)) F1,
      hF1.trans (Set.subset_insert _ _), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (h1 i hi)
    · have := has_xor hH1 (hF1 ha'.1) (hF1 ha'.2)
      rw [Finset.card_insert_of_notMem ha]
      exact has_mono this (by omega) subset_rfl

theorem xm_subsets {k t N : ℕ} (g : Fin N → (Fin k → Bool)) (B : Finset (Fin N)) :
    ∀ (c : ℕ) (F : Set (Fin k → Bool)), Has k t c F → (fun _ => false) ∈ F → (∀ i, g i ∈ F) →
      ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ T, T ⊆ B → xm_xs g T ∈ F') ∧
        Has k t (c + 4 * 2 ^ B.card) F' := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro c F hH h0 _
    refine ⟨F, subset_rfl, ?_, has_mono hH (by omega) subset_rfl⟩
    intro T hT
    rw [Finset.subset_empty.1 hT, xm_xs_empty]
    exact h0
  | insert a B ha ih =>
    intro c F hH h0 hg
    obtain ⟨F1, hF1, h1, hH1⟩ := ih c F hH h0 hg
    obtain ⟨F2, hF2, h2, hH2⟩ := xm_many (t := t) (fun T => xm_xs g T) (fun _ => g a) B.powerset
      _ F1 hH1 (fun T hT => ⟨h1 T (Finset.mem_powerset.1 hT), hF1 (hg a)⟩)
    refine ⟨F2, hF1.trans hF2, ?_, ?_⟩
    · intro T hT
      by_cases haT : a ∈ T
      · have hsub : T.erase a ⊆ B := by
          intro x hx
          have hx' := Finset.mem_erase.1 hx
          rcases Finset.mem_insert.1 (hT hx'.2) with h | h
          · exact absurd h hx'.1
          · exact h
        have hd : Disjoint (T.erase a) {a} := by simp
        have hTe : T = T.erase a ∪ {a} := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases hxa : x = a
            · exact Or.inr hxa
            · exact Or.inl ⟨hxa, hx⟩
          · rintro (hx | rfl)
            · exact hx.2
            · exact haT
        rw [hTe, xm_xs_union g _ _ hd, xm_xs_single]
        exact h2 _ (Finset.mem_powerset.2 hsub)
      · apply hF2
        apply h1
        intro x hx
        rcases Finset.mem_insert.1 (hT hx) with h | h
        · exact absurd (h ▸ hx) haT
        · exact h
    · rw [Finset.card_powerset] at hH2
      rw [Finset.card_insert_of_notMem ha, pow_succ]
      exact has_mono hH2 (by omega) subset_rfl

def xm_blk (N β q : ℕ) : Finset (Fin N) := Finset.univ.filter (fun i => i.val / β = q)

theorem xm_blk_card (N β q : ℕ) (hβ : 1 ≤ β) : (xm_blk N β q).card ≤ β := by
  have h : ((xm_blk N β q).image Fin.val) ⊆ Finset.Ico (β * q) (β * q + β) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    simp only [xm_blk, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_Ico]
    subst hi
    have h1 := Nat.mul_div_le i.val β
    have h2 := Nat.lt_mul_div_succ i.val (show 0 < β by omega)
    rw [Nat.mul_succ] at h2
    exact ⟨h1, h2⟩
  have h2 := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h2
  omega

theorem xm_blocks {k t N β : ℕ} (g : Fin N → (Fin k → Bool)) (hβ : 1 ≤ β) (n : ℕ) :
    ∀ (c : ℕ) (F : Set (Fin k → Bool)), Has k t c F → (fun _ => false) ∈ F → (∀ i, g i ∈ F) →
      ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ q < n, ∀ T, T ⊆ xm_blk N β q → xm_xs g T ∈ F') ∧
        Has k t (c + 4 * n * 2 ^ β) F' := by
  induction n with
  | zero =>
    intro c F hH _ _
    exact ⟨F, subset_rfl, by simp, by simpa using hH⟩
  | succ n ih =>
    intro c F hH h0 hg
    obtain ⟨F1, hF1, h1, hH1⟩ := ih c F hH h0 hg
    obtain ⟨F2, hF2, h2, hH2⟩ := xm_subsets (t := t) g (xm_blk N β n) _ F1 hH1 (hF1 h0)
      (fun i => hF1 (hg i))
    refine ⟨F2, hF1.trans hF2, ?_, ?_⟩
    · intro q hq T hT
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | rfl
      · exact hF2 (h1 q h T hT)
      · exact h2 T hT
    · have hp : 2 ^ (xm_blk N β n).card ≤ 2 ^ β :=
        Nat.pow_le_pow_right (by norm_num) (xm_blk_card N β n hβ)
      refine has_mono hH2 ?_ subset_rfl
      have : 4 * (n + 1) * 2 ^ β = 4 * n * 2 ^ β + 4 * 2 ^ β := by ring
      omega

theorem xm_row {k t N β : ℕ} (g : Fin N → (Fin k → Bool)) (A : Finset (Fin N)) (Q : ℕ)
    (c : ℕ) (F : Set (Fin k → Bool)) (hH : Has k t c F) (h0 : (fun _ => false) ∈ F)
    (hb : ∀ q < Q, ∀ T, T ⊆ xm_blk N β q → xm_xs g T ∈ F) (n : ℕ) (hn : n ≤ Q) :
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ xm_xs g (A.filter (fun i => i.val / β < n)) ∈ F' ∧
      Has k t (c + 4 * n) F' := by
  classical
  induction n with
  | zero =>
    refine ⟨F, subset_rfl, ?_, by simpa using hH⟩
    have : A.filter (fun i => i.val / β < 0) = ∅ := by simp
    rw [this, xm_xs_empty]
    exact h0
  | succ n ih =>
    obtain ⟨F1, hF1, h1, hH1⟩ := ih (by omega)
    have hsplit : A.filter (fun i => i.val / β < n + 1) =
        A.filter (fun i => i.val / β < n) ∪ A.filter (fun i => i.val / β = n) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
        · exact ⟨hx, by omega⟩
        · exact ⟨hx, by omega⟩
    have hd : Disjoint (A.filter (fun i => i.val / β < n)) (A.filter (fun i => i.val / β = n)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have a1 := (Finset.mem_filter.1 hx).2
      have a2 := (Finset.mem_filter.1 hx').2
      omega
    have hblk : xm_xs g (A.filter (fun i => i.val / β = n)) ∈ F1 := by
      apply hF1
      apply hb n (by omega)
      intro x hx
      simp only [xm_blk, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.1 hx).2
    have hx := has_xor hH1 h1 hblk
    refine ⟨_, hF1.trans (Set.subset_insert _ _), ?_, has_mono hx (by omega) subset_rfl⟩
    rw [hsplit, xm_xs_union g _ _ hd]
    exact Set.mem_insert _ _

theorem xm_rows {k t N R β : ℕ} (g : Fin N → (Fin k → Bool)) (A : Fin R → Finset (Fin N))
    (Q : ℕ) (hQ : ∀ i : Fin N, i.val / β < Q) (n : ℕ) :
    ∀ (c : ℕ) (F : Set (Fin k → Bool)), Has k t c F → (fun _ => false) ∈ F →
      (∀ q < Q, ∀ T, T ⊆ xm_blk N β q → xm_xs g T ∈ F) →
      ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ ρ : Fin R, ρ.val < n → xm_xs g (A ρ) ∈ F') ∧
        Has k t (c + 4 * n * Q) F' := by
  classical
  induction n with
  | zero =>
    intro c F hH _ _
    exact ⟨F, subset_rfl, by simp, by simpa using hH⟩
  | succ n ih =>
    intro c F hH h0 hb
    obtain ⟨F1, hF1, h1, hH1⟩ := ih c F hH h0 hb
    by_cases hn : n < R
    · obtain ⟨F2, hF2, h2, hH2⟩ := xm_row (β := β) g (A ⟨n, hn⟩) Q _ F1 hH1 (hF1 h0)
        (fun q hq T hT => hF1 (hb q hq T hT)) Q le_rfl
      have hall : (A ⟨n, hn⟩).filter (fun i => i.val / β < Q) = A ⟨n, hn⟩ :=
        Finset.filter_true_of_mem (fun i _ => hQ i)
      rw [hall] at h2
      refine ⟨F2, hF1.trans hF2, ?_, ?_⟩
      · intro ρ hρ
        rcases Nat.lt_succ_iff_lt_or_eq.1 hρ with h | h
        · exact hF2 (h1 ρ h)
        · have : ρ = ⟨n, hn⟩ := Fin.ext h
          rw [this]; exact h2
      · refine has_mono hH2 ?_ subset_rfl
        have : 4 * (n + 1) * Q = 4 * n * Q + 4 * Q := by ring
        omega
    · refine ⟨F1, hF1, ?_, ?_⟩
      · intro ρ hρ
        exact h1 ρ (by have := ρ.isLt; omega)
      · refine has_mono hH1 ?_ subset_rfl
        have : 4 * (n + 1) * Q = 4 * n * Q + 4 * Q := by ring
        omega

theorem xor_map (k t c N R β : ℕ) (F : Set (Fin k → Bool)) (g : Fin N → (Fin k → Bool))
    (A : Fin R → Finset (Fin N)) (hβ : 1 ≤ β) (h : Has k t c F) (h0 : (fun _ => false) ∈ F)
    (hg : ∀ i, g i ∈ F) :
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ ρ, (fun e => zb (∑ i ∈ A ρ, bz (g i e))) ∈ F') ∧
      Has k t (c + 4*(N/β+1)*2^β + 4*R*(N/β+1)) F' := by
  obtain ⟨F1, hF1, h1, hH1⟩ := xm_blocks (t := t) (N := N) g hβ (N/β+1) c F h h0 hg
  have hQ : ∀ i : Fin N, i.val / β < N/β+1 := fun i =>
    Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt i.isLt))
  obtain ⟨F2, hF2, h2, hH2⟩ := xm_rows g A (N/β+1) hQ R _ F1 hH1 (hF1 h0) h1
  exact ⟨F2, hF1.trans hF2, fun ρ => h2 ρ ρ.isLt, hH2⟩

theorem ev_z2 (d : ZMod 2) : d = 0 ∨ d = 1 := by
  revert d; decide +kernel

theorem ev_bz_zb (z : ZMod 2) : bz (zb z) = z := by
  revert z; decide +kernel

theorem ev_bz_and (x y : Bool) : bz (x && y) = bz x * bz y := by
  revert x y; decide +kernel

theorem ev_const_mem {k t : ℕ} {F : Set (Fin k → Bool)} (hB : Base k t ⊆ F) (x : Bool) :
    (fun _ : Fin k => x) ∈ F := by
  apply hB
  cases x
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem ev_and_fam {k t : ℕ} : ∀ (n c : ℕ) (F : Set (Fin k → Bool)) (f g : Fin n → Fin k → Bool),
    Has k t c F → (∀ i, f i ∈ F) → (∀ i, g i ∈ F) →
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ i, (fun e => f i e && g i e) ∈ F') ∧
      Has k t (c + n) F' := by
  intro n
  induction n with
  | zero =>
    intro c F f g h _ _
    exact ⟨F, subset_rfl, fun i => i.elim0, h⟩
  | succ n ih =>
    intro c F f g h hf hg
    obtain ⟨F1, hs, hm, hh⟩ := ih c F (fun i => f i.castSucc) (fun i => g i.castSucc) h
      (fun i => hf _) (fun i => hg _)
    refine ⟨insert (fun e => f (Fin.last n) e && g (Fin.last n) e) F1,
      hs.trans (Set.subset_insert _ _), ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hm j)
    · have := has_and hh (hs (hf (Fin.last n))) (hs (hg (Fin.last n)))
      rwa [Nat.add_assoc] at this

theorem ev_and_fam' {k t : ℕ} {ι : Type} [Fintype ι] (n c : ℕ) (hn : Fintype.card ι = n)
    (F : Set (Fin k → Bool)) (f g : ι → Fin k → Bool)
    (h : Has k t c F) (hf : ∀ i, f i ∈ F) (hg : ∀ i, g i ∈ F) :
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ i, (fun e => f i e && g i e) ∈ F') ∧
      Has k t (c + n) F' := by
  subst hn
  obtain ⟨F1, hs, hm, hh⟩ := ev_and_fam (Fintype.card ι) c F
    (fun i => f ((Fintype.equivFin ι).symm i)) (fun i => g ((Fintype.equivFin ι).symm i)) h
    (fun i => hf _) (fun i => hg _)
  refine ⟨F1, hs, fun i => ?_, hh⟩
  have := hm (Fintype.equivFin ι i)
  simpa using this

theorem ev_lin {k t : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (N R c β : ℕ)
    (hN : Fintype.card ι = N) (hR : Fintype.card κ = R)
    (F : Set (Fin k → Bool)) (g : ι → Fin k → Bool) (D : κ → ι → ZMod 2) (hβ : 1 ≤ β)
    (h : Has k t c F) (h0 : (fun _ => false) ∈ F) (hg : ∀ i, g i ∈ F) :
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ ρ, (fun e => zb (∑ i, D ρ i * bz (g i e))) ∈ F') ∧
      Has k t (c + 4*(N/β+1)*2^β + 4*R*(N/β+1)) F' := by
  classical
  subst hN hR
  obtain ⟨F1, hs, hm, hh⟩ := xor_map k t c (Fintype.card ι) (Fintype.card κ) β F
    (fun i => g ((Fintype.equivFin ι).symm i))
    (fun ρ => Finset.univ.filter
      (fun i => D ((Fintype.equivFin κ).symm ρ) ((Fintype.equivFin ι).symm i) = 1))
    hβ h h0 (fun i => hg _)
  refine ⟨F1, hs, fun ρ => ?_, hh⟩
  have := hm (Fintype.equivFin κ ρ)
  convert this using 3
  rename_i e
  rw [Finset.sum_filter, ← Equiv.sum_comp (Fintype.equivFin ι).symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply]
  rcases ev_z2 (D ρ ((Fintype.equivFin ι).symm i)) with h1 | h1 <;> simp [h1]

def ev_Rep {k t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (F : Set (Fin k → Bool)) (u : Fin k → Fld) : Prop :=
  ∀ a : Fin t, (fun e => zb (b.repr (u e) a)) ∈ F

theorem ev_rep_mono {k t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) {F F' : Set (Fin k → Bool)} {u : Fin k → Fld}
    (h : ev_Rep b F u) (hs : F ⊆ F') : ev_Rep b F' u := fun a => hs (h a)

theorem ev_repr_pt {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (j : ℕ) (a : Fin t) :
    b.repr (pt b j) a = bz (j.testBit a.val) := by
  classical
  unfold pt bz
  rw [map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single a]
  · split_ifs <;> simp
  · intro i _ hi
    split_ifs <;> simp [hi]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem ev_rep_pt {k t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) {F : Set (Fin k → Bool)} (hB : Base k t ⊆ F) :
    ev_Rep b F (fun e : Fin k => pt b e.val) := by
  intro a
  apply hB
  left
  refine ⟨a.val, a.isLt, ?_⟩
  funext e
  rw [ev_repr_pt]
  cases (e.val.testBit a.val) <;> decide +kernel

theorem ev_repr_mul {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (x y : Fld) (a : Fin t) :
    b.repr (x * y) a = ∑ pq : Fin t × Fin t,
      b.repr (b pq.1 * b pq.2) a * (b.repr x pq.1 * b.repr y pq.2) := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

def ev_MC (t : ℕ) : ℕ := t*t + (4*(t*t/1+1)*2^1 + 4*t*(t*t/1+1))

theorem ev_mul {k t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (c : ℕ) (F : Set (Fin k → Bool)) (u w : Fin k → Fld)
    (h : Has k t c F) (h0 : (fun _ => false) ∈ F) (hu : ev_Rep b F u) (hw : ev_Rep b F w) :
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ ev_Rep b F' (fun e => u e * w e) ∧
      Has k t (c + ev_MC t) F' := by
  obtain ⟨F1, hs1, hm1, hh1⟩ := ev_and_fam' (ι := Fin t × Fin t) (t*t) c (by simp) F
    (fun pq e => zb (b.repr (u e) pq.1)) (fun pq e => zb (b.repr (w e) pq.2)) h
    (fun pq => hu pq.1) (fun pq => hw pq.2)
  obtain ⟨F2, hs2, hm2, hh2⟩ := ev_lin (ι := Fin t × Fin t) (κ := Fin t) (t*t) t (c + t*t) 1
    (by simp) (by simp) F1
    (fun pq e => zb (b.repr (u e) pq.1) && zb (b.repr (w e) pq.2))
    (fun a pq => b.repr (b pq.1 * b pq.2) a) le_rfl hh1 (hs1 h0) hm1
  refine ⟨F2, hs1.trans hs2, fun a => ?_, ?_⟩
  · have := hm2 a
    convert this using 3
    rename_i e
    rw [ev_repr_mul]
    refine Finset.sum_congr rfl fun pq _ => ?_
    rw [ev_bz_and, ev_bz_zb, ev_bz_zb]
  · unfold ev_MC
    convert hh2 using 1
    ring

theorem ev_pow {k t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (c : ℕ) (F : Set (Fin k → Bool)) (u : Fin k → Fld)
    (h : Has k t c F) (hB : Base k t ⊆ F) (hu : ev_Rep b F u) : ∀ n : ℕ,
    ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ (∀ i ≤ n, ev_Rep b F' (fun e => u e ^ i)) ∧
      Has k t (c + n * ev_MC t) F' := by
  intro n
  induction n with
  | zero =>
    refine ⟨F, subset_rfl, ?_, by simpa using h⟩
    intro i hi a
    obtain rfl : i = 0 := by omega
    simp only [pow_zero]
    exact ev_const_mem hB _
  | succ n ih =>
    obtain ⟨F1, hs1, hm1, hh1⟩ := ih
    obtain ⟨F2, hs2, hm2, hh2⟩ := ev_mul b _ F1 (fun e => u e ^ n) u hh1
      (hs1 (ev_const_mem hB false)) (hm1 n le_rfl) (ev_rep_mono b hu hs1)
    refine ⟨F2, hs1.trans hs2, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge i (n+1) with h1 | h1
      · exact ev_rep_mono b (hm1 i (by omega)) hs2
      · obtain rfl : i = n + 1 := by omega
        simpa [pow_succ] using hm2
    · convert hh2 using 1
      ring

theorem ev_swap4 {α β γ δ M : Type} [AddCommMonoid M] (s1 : Finset α) (s2 : Finset β)
    (s3 : Finset γ) (s4 : Finset δ) (f : α → β → γ → δ → M) :
    ∑ i ∈ s1, ∑ a ∈ s2, ∑ p ∈ s3, ∑ q ∈ s4, f i a p q
      = ∑ q ∈ s4, ∑ i ∈ s1, ∑ p ∈ s3, ∑ a ∈ s2, f i a p q := by
  have e1 : ∀ i ∈ s1, ∑ a ∈ s2, ∑ p ∈ s3, ∑ q ∈ s4, f i a p q
      = ∑ q ∈ s4, ∑ p ∈ s3, ∑ a ∈ s2, f i a p q := by
    intro i _
    rw [Finset.sum_comm (s := s2) (t := s3)]
    rw [Finset.sum_congr rfl (fun p _ => Finset.sum_comm (s := s2) (t := s4) (f := fun a q => f i a p q))]
    rw [Finset.sum_comm (s := s3) (t := s4)]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm (s := s1) (t := s4)]

theorem ev_ident {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (r m : ℕ) (hr : r ≤ m * m)
    (C : Fin r → Fin t → ZMod 2) (z : Fld) :
    ∑ i : Fin r, ∑ a : Fin t, C i a * b.repr (z ^ i.val) a
      = ∑ x : Fin m × Fin t, b.repr ((z ^ m) ^ x.1.val) x.2 *
          ∑ y : Fin m × Fin t,
            (∑ a : Fin t, (if h : y.1.val + m * x.1.val < r then C ⟨_, h⟩ a else 0) *
              b.repr (b y.2 * b x.2) a) * b.repr (z ^ y.1.val) y.2 := by
  have e1 : ∑ i : Fin r, ∑ a : Fin t, C i a * b.repr (z ^ i.val) a
      = ∑ i ∈ Finset.range (m * m), ∑ a : Fin t,
          (if h : i < r then C ⟨i, h⟩ a else 0) * b.repr (z ^ i) a := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hr), Finset.sum_range]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp
    · intro i _ hi
      have : ¬ i < r := by simpa using hi
      simp [this]
  rw [e1, Finset.sum_range, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [finProdFinEquiv_apply_val, Fintype.sum_prod_type]
  have e2 : ∀ i0 : Fin m, z ^ (i0.val + m * l.val) = z ^ i0.val * (z ^ m) ^ l.val := by
    intro i0; rw [pow_add, pow_mul]
  have e3 : ∀ (i0 : Fin m) (a : Fin t), b.repr (z ^ i0.val * (z ^ m) ^ l.val) a
      = ∑ pq : Fin t × Fin t,
        b.repr (b pq.1 * b pq.2) a * (b.repr (z ^ i0.val) pq.1 * b.repr ((z ^ m) ^ l.val) pq.2) :=
    fun i0 a => ev_repr_mul b _ _ a
  simp only [e2, e3, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [ev_swap4]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr rfl fun i0 _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem ev_core1 (t m B D MC : ℕ) (hMC : MC ≤ 13 * (t*t*t)) (hD : D ≤ 6 * m) :
    m*MC + m*MC + (4*D*B + 4*(m*t)*D) + m*t + (4*(m*t+1)*2 + 4*(m*t+1))
      ≤ 26*(m*(t*t*t)) + 24*(m*B) + 24*(m*(m*t)) + m*t + 12*(m*t+1) := by
  have h1 : m*MC ≤ 13*(m*(t*t*t)) :=
    le_trans (Nat.mul_le_mul_left _ hMC) (le_of_eq (by ring))
  have h2 : 4*D*B ≤ 24*(m*B) :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)) (le_of_eq (by ring))
  have h3 : 4*(m*t)*D ≤ 24*(m*(m*t)) :=
    le_trans (Nat.mul_le_mul_left _ hD) (le_of_eq (by ring))
  omega

theorem ev_core2 (t A B : ℕ) (ht : 1 ≤ t) (hA : t*t ≤ A) (hB : 1 ≤ B) :
    260*(t*t*t*t) + 240*(t*B) + 130*(t*t) + 120*t ≤ t*t*(1024*A*B) := by
  have hA1 : 1 ≤ A := le_trans (Nat.mul_pos ht ht) hA
  have h1 : t*t*(t*t) ≤ t*t*(A*B) :=
    Nat.mul_le_mul_left _ (le_trans hA (Nat.le_mul_of_pos_right _ hB))
  have h2 : t*B ≤ t*t*(A*B) := by
    calc t*B ≤ t*t*B := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ht)
      _ ≤ t*t*(A*B) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hA1)
  have h3 : t*t ≤ t*t*(A*B) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hA1 hB)
  have h4 : t ≤ t*t := Nat.le_mul_of_pos_right _ ht
  have e1 : t*t*t*t = t*t*(t*t) := by ring
  have e2 : t*t*(1024*A*B) = 1024*(t*t*(A*B)) := by ring
  omega

theorem ev_core (k t m A B D MC E : ℕ) (ht : 1 ≤ t) (hm : 1 ≤ m) (hA : t*t ≤ A) (hB : 1 ≤ B)
    (hE : E = 1024*A*B) (hEm : E ≤ 512*m) (hk : 1024*(t*t)*(m*m) ≤ k)
    (hMC : MC ≤ 13 * (t*t*t)) (hD : D ≤ 6 * m) :
    10*t*(m*MC + m*MC + (4*D*B + 4*(m*t)*D) + m*t + (4*(m*t+1)*2 + 4*(m*t+1))) ≤ k := by
  have h1 := ev_core1 t m B D MC hMC hD
  have h2 := ev_core2 t A B ht hA hB
  rw [← hE] at h2
  have h3 : 10*t*(26*(m*(t*t*t)) + 24*(m*B) + 24*(m*(m*t)) + m*t + 12*(m*t+1))
      ≤ m*(260*(t*t*t*t) + 240*(t*B) + 130*(t*t) + 120*t) + 240*((t*t)*(m*m)) := by
    have : 120*t ≤ m*(120*t) := Nat.le_mul_of_pos_left _ hm
    have e : 10*t*(26*(m*(t*t*t)) + 24*(m*B) + 24*(m*(m*t)) + m*t + 12*(m*t+1))
      = m*(260*(t*t*t*t) + 240*(t*B) + 130*(t*t)) + 120*t + 240*((t*t)*(m*m)) := by ring
    rw [e, Nat.mul_add m _ (120*t)]
    omega
  have h4 : m*(260*(t*t*t*t) + 240*(t*B) + 130*(t*t) + 120*t) ≤ m*(t*t*E) :=
    Nat.mul_le_mul_left _ h2
  have h5 : m*(t*t*E) ≤ m*(t*t*(512*m)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hEm)
  have e5 : m*(t*t*(512*m)) = 512*((t*t)*(m*m)) := by ring
  have e6 : 1024*(t*t)*(m*m) = 1024*((t*t)*(m*m)) := by ring
  calc _ ≤ 10*t*(26*(m*(t*t*t)) + 24*(m*B) + 24*(m*(m*t)) + m*t + 12*(m*t+1)) :=
        Nat.mul_le_mul_left _ h1
    _ ≤ k := by omega

theorem ev_lin_pow : ∀ q : ℕ, 9 ≤ q → 32*(q+1) ≤ 2^q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem ev_MC_le (t : ℕ) (ht : 2 ≤ t) : ev_MC t ≤ 13*(t*t*t) := by
  unfold ev_MC
  rw [Nat.div_one]
  have h1 : 2*(t*t) ≤ t*t*t := by nlinarith
  have h2 : 4 ≤ t*t := by nlinarith
  have h3 : 2*t ≤ t*t := by nlinarith
  have e : t*t + (4*(t*t+1)*2^1 + 4*t*(t*t+1)) = 9*(t*t) + 8 + 4*(t*t*t) + 4*t := by ring
  rw [e]
  nlinarith

theorem ev_arith : ∃ T0 : ℕ, ∀ k t m : ℕ, T0 ≤ t → 2^(t-1) < k → k ≤ 2^t →
    m = Nat.sqrt (k/(4096*t^2)) + 1 →
    1 ≤ t/4 ∧ k/(4096*t^2) ≤ m*m ∧
    m * ev_MC t + m * ev_MC t + (4*(m*t/(t/4)+1)*2^(t/4) + 4*(m*t)*(m*t/(t/4)+1)) + m*t
      + (4*(m*t/1+1)*2^1 + 4*1*(m*t/1+1)) ≤ k/(10*t) := by
  refine ⟨2000, ?_⟩
  intro k t m ht hk1 hk2 hm
  have ht1 : 1 ≤ t := by omega
  obtain ⟨q, hq⟩ : ∃ q, q = t/32 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = (t-13-2*q)/2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = t/4 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = k/(4096*t^2) := ⟨_, rfl⟩
  rw [← hr] at hm ⊢
  rw [← hβ]
  have f1 : t ≤ 2^q := le_trans (by omega) (ev_lin_pow q (by omega))
  have ftt : t*t ≤ 2^(2*q) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul f1 f1
  have f2 : 4096*t^2 ≤ 2^(12+2*q) := by
    rw [pow_add, sq]; exact Nat.mul_le_mul (by norm_num) ftt
  have f2' : 4096*t^2 ≤ k :=
    le_trans f2 (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hk1.le)
  have hpos : 0 < 4096*t^2 := by positivity
  have hr1 : 1 ≤ r := by rw [hr]; exact Nat.div_pos f2' hpos
  have hs1 : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.2 hr1
  have hss : Nat.sqrt r * Nat.sqrt r ≤ r := Nat.sqrt_le r
  have hm1 : 1 ≤ m := by omega
  have f3 : m*m ≤ 4*r := by
    have : m ≤ 2 * Nat.sqrt r := by omega
    calc m*m ≤ (2*Nat.sqrt r)*(2*Nat.sqrt r) := Nat.mul_le_mul this this
      _ = 4*(Nat.sqrt r * Nat.sqrt r) := by ring
      _ ≤ 4*r := Nat.mul_le_mul_left _ hss
  have f5 : r < m*m := by rw [hm]; exact Nat.lt_succ_sqrt r
  have f4 : 1024*(t*t)*(m*m) ≤ k := by
    have h1 : r*(4096*t^2) ≤ k := by rw [hr]; exact Nat.div_mul_le_self _ _
    calc 1024*(t*t)*(m*m) ≤ 1024*(t*t)*(4*r) := Nat.mul_le_mul_left _ f3
      _ = r*(4096*t^2) := by ring
      _ ≤ k := h1
  have f5' : k < (m*m)*(4096*t^2) := by
    have h1 : k < (r+1)*(4096*t^2) := by
      rw [hr, Nat.mul_comm]; exact Nat.lt_mul_div_succ k hpos
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ f5)
  have f6 : 2^j ≤ m := by
    by_contra hcon
    have hlt : m < 2^j := not_le.1 hcon
    have h1 : m*m < 2^j*2^j := Nat.mul_lt_mul'' hlt hlt
    have h2 : 2^j*2^j ≤ 2^(t-13-2*q) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (m*m)*(4096*t^2) ≤ 2^(t-13-2*q) * 2^(12+2*q) :=
      Nat.mul_le_mul (le_trans h1.le h2) f2
    have h4 : 2^(t-13-2*q) * 2^(12+2*q) = 2^(t-1) := by
      rw [← pow_add]; congr 1; omega
    omega
  have f7 : 1024*2^(2*q)*2^β ≤ 512*m := by
    have h1 : 1024*2^(2*q)*2^β = 512*2^(2*q+β+1) := by
      rw [pow_add, pow_add]; ring
    rw [h1]
    exact Nat.mul_le_mul_left _
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) f6)
  have f9 : m*t/β + 1 ≤ 6*m := by
    have : m*t/β ≤ 5*m := by
      apply Nat.div_le_of_le_mul
      calc m*t ≤ m*(5*β) := Nat.mul_le_mul_left _ (by omega)
        _ = β*(5*m) := by ring
    omega
  refine ⟨by omega, f5.le, ?_⟩
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have core := ev_core k t m (2^(2*q)) (2^β) (m*t/β+1) (ev_MC t) (1024*2^(2*q)*2^β) ht1 hm1 ftt
    Nat.one_le_two_pow rfl f7 f4 (ev_MC_le t (by omega)) f9
  rw [Nat.div_one, pow_one, Nat.mul_comm _ (10*t)]
  convert core using 3

theorem evaluator : ∃ T0 : ℕ, ∀ k t : ℕ, T0 ≤ t → 2^(t-1) < k → k ≤ 2^t →
    ∀ {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld] (b : Module.Basis (Fin t) (ZMod 2) Fld)
      (C : Fin (k/(4096*t^2)) → Fin t → ZMod 2) (c : ℕ) (F : Set (Fin k → Bool)),
      Has k t c F → Base k t ⊆ F →
      ∃ F' : Set (Fin k → Bool), F ⊆ F' ∧ yfun k (k/(4096*t^2)) b C ∈ F' ∧
        Has k t (c + k/(10*t)) F' := by
  obtain ⟨T0, hT⟩ := ev_arith
  refine ⟨T0, ?_⟩
  intro k t ht hk1 hk2 Fld _ _ b C c F h hB
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.sqrt (k/(4096*t^2)) + 1 := ⟨_, rfl⟩
  obtain ⟨hβ, hrm, hcost⟩ := hT k t m ht hk1 hk2 hm
  have hu : ev_Rep b F (fun e : Fin k => pt b e.val) := ev_rep_pt b hB
  obtain ⟨F1, hs1, hm1, hh1⟩ := ev_pow b c F _ h hB hu m
  obtain ⟨F2, hs2, hm2, hh2⟩ := ev_pow b _ F1 (fun e : Fin k => pt b e.val ^ m) hh1
    (hB.trans hs1) (hm1 m le_rfl) m
  obtain ⟨F3, hs3, hm3, hh3⟩ := ev_lin (ι := Fin m × Fin t) (κ := Fin m × Fin t) (m*t) (m*t)
    _ (t/4) (by simp) (by simp) F2
    (fun y e => zb (b.repr (pt b e.val ^ y.1.val) y.2))
    (fun x y => ∑ a : Fin t,
      (if h : y.1.val + m * x.1.val < k/(4096*t^2) then C ⟨_, h⟩ a else 0) *
        b.repr (b y.2 * b x.2) a) hβ hh2 (hs2 (hs1 (ev_const_mem hB false)))
    (fun y => hs2 (hm1 y.1.val y.1.isLt.le y.2))
  obtain ⟨F4, hs4, hm4, hh4⟩ := ev_and_fam' (ι := Fin m × Fin t) (m*t) _ (by simp) F3
    (fun x e => zb (b.repr ((pt b e.val ^ m) ^ x.1.val) x.2)) _ hh3
    (fun x => hs3 (hm2 x.1.val x.1.isLt.le x.2)) hm3
  obtain ⟨F5, hs5, hm5, hh5⟩ := ev_lin (ι := Fin m × Fin t) (κ := Unit) (m*t) 1
    _ 1 (by simp) (by simp) F4 _ (fun _ _ => 1) le_rfl hh4
    (hs4 (hs3 (hs2 (hs1 (ev_const_mem hB false))))) hm4
  refine ⟨F5, hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5))), ?_, has_mono hh5 (by omega)
    subset_rfl⟩
  have := hm5 ()
  convert this using 1
  funext e
  unfold yfun
  congr 1
  rw [ev_ident b _ m hrm C (pt b e.val)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [one_mul, ev_bz_and, ev_bz_zb, ev_bz_zb]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ev_bz_zb]

theorem un_zb_add (x y : ZMod 2) : zb (x + y) = xor (zb x) (zb y) := by
  unfold zb
  revert x y
  decide +kernel

theorem un_zb_bz (x : Bool) : zb (bz x) = x := by
  cases x <;> simp [zb, bz]

theorem yfun_zero (k r : ℕ) {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) : yfun k r b 0 = fun _ => false := by
  funext j
  simp [yfun, zb]

theorem yfun_add (k r : ℕ) {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (C C' : Fin r → Fin t → ZMod 2) :
    yfun k r b (C + C') = fun j => xor (yfun k r b C j) (yfun k r b C' j) := by
  funext j
  unfold yfun
  rw [← un_zb_add]
  congr 1
  simp [add_mul, Finset.sum_add_distrib]

theorem un_repr_pt {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (j : ℕ) (a : Fin t) :
    b.repr (pt b j) a = bz (j.testBit a.val) := by
  unfold pt bz
  rw [map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single a]
  · split_ifs <;> simp
  · intro i _ hi
    split_ifs <;> simp [hi]
  · simp

theorem un_pt_inj {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (j j' : ℕ) (hj : j < 2^t) (hj' : j' < 2^t)
    (h : pt b j = pt b j') : j = j' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < t
  · have h1 := un_repr_pt b j ⟨i, hi⟩
    have h2 := un_repr_pt b j' ⟨i, hi⟩
    rw [h] at h1
    rw [h1] at h2
    have h3 := congrArg zb h2
    rw [un_zb_bz, un_zb_bz] at h3
    exact h3
  · have hp : 2^t ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj' hp)]

theorem un_lin {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (c w : Fld) (a0 : Fin t) :
    ∑ a : Fin t, b.repr (c * b a) a0 * b.repr w a = b.repr (c * w) a0 := by
  conv_rhs => rw [← b.sum_repr w]
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem interp (k r : ℕ) {t : ℕ} {Fld : Type} [Field Fld] [Algebra (ZMod 2) Fld]
    (b : Module.Basis (Fin t) (ZMod 2) Fld) (hk : k ≤ 2^t) (ht : 0 < t)
    (S : Finset (Fin k)) (hS : S.card ≤ r) (v : Fin k → Bool) :
    ∃ C : Fin r → Fin t → ZMod 2, ∀ j ∈ S, yfun k r b C j = v j := by
  classical
  by_cases hr : r = 0
  · have : S = ∅ := by
      apply Finset.card_eq_zero.1
      omega
    subst this
    exact ⟨0, by simp⟩
  let a0 : Fin t := ⟨0, ht⟩
  let nd : Fin k → Fld := fun j => pt b j.val
  let vl : Fin k → Fld := fun j => if v j then b a0 else 0
  have hinj : Set.InjOn nd (S : Set (Fin k)) := by
    intro x _ y _ hxy
    exact Fin.ext (un_pt_inj b x.val y.val (lt_of_lt_of_le x.isLt hk) (lt_of_lt_of_le y.isLt hk) hxy)
  let P : Polynomial Fld := Lagrange.interpolate S nd vl
  have hdeg : P.natDegree < r := by
    by_cases hP : P = 0
    · rw [hP, Polynomial.natDegree_zero]
      omega
    · rw [Polynomial.natDegree_lt_iff_degree_lt hP]
      refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt (r := vl) hinj) ?_
      exact_mod_cast hS
  refine ⟨fun i a => b.repr (P.coeff i.val * b a) a0, ?_⟩
  intro j hj
  have hev : Polynomial.eval (nd j) P = vl j := Lagrange.eval_interpolate_at_node vl hinj hj
  rw [Polynomial.eval_eq_sum_range' hdeg] at hev
  unfold yfun
  have h1 : (∑ i : Fin r, ∑ a : Fin t,
      b.repr (P.coeff i.val * b a) a0 * b.repr ((pt b j.val) ^ i.val) a) = b.repr (vl j) a0 := by
    rw [← hev, map_sum, Finsupp.finsetSum_apply, ← Fin.sum_univ_eq_sum_range
      (fun i => b.repr (P.coeff i * nd j ^ i) a0) r]
    apply Finset.sum_congr rfl
    intro i _
    exact un_lin b _ _ a0
  rw [h1]
  show zb (b.repr (if v j then b a0 else 0) a0) = v j
  cases v j <;> simp [zb]

open Classical in
theorem un_fib_le (k : ℕ) (H : Finset (Fin k → Bool))
    (hadd : ∀ x ∈ H, ∀ y ∈ H, (fun j => xor (x j) (y j)) ∈ H) (S : Finset (Fin k))
    (hS : ∀ v : Fin k → Bool, ∃ y ∈ H, ∀ i ∈ S, y i = v i) (w w' : Fin k → Bool) :
    (H.filter (fun y => ∀ i ∈ S, y i = w i)).card ≤
      (H.filter (fun y => ∀ i ∈ S, y i = w' i)).card := by
  obtain ⟨z, hz, hzS⟩ := hS (fun i => xor (w i) (w' i))
  apply Finset.card_le_card_of_injOn (fun y => fun j => xor (y j) (z j))
  · intro y hy
    simp only [Finset.coe_filter] at hy ⊢
    refine ⟨hadd y hy.1 z hz, ?_⟩
    intro i hi
    show xor (y i) (z i) = w' i
    rw [hy.2 i hi, hzS i hi]
    cases w i <;> cases w' i <;> rfl
  · intro y _ y' _ hyy
    funext j
    have := congrFun hyy j
    simp only at this
    revert this
    cases y j <;> cases y' j <;> cases z j <;> simp

open Classical in
theorem fiber_count (k : ℕ) (H : Finset (Fin k → Bool)) (h0 : (fun _ => false) ∈ H)
    (hadd : ∀ x ∈ H, ∀ y ∈ H, (fun j => xor (x j) (y j)) ∈ H) (S : Finset (Fin k))
    (hS : ∀ v : Fin k → Bool, ∃ y ∈ H, ∀ i ∈ S, y i = v i) (v : Fin k → Bool) :
    2^S.card * (H.filter (fun y => ∀ i ∈ S, y i = v i)).card = H.card := by
  have hsum := Finset.card_eq_sum_card_fiberwise (s := H)
    (t := (Finset.univ : Finset (S → Bool))) (f := fun y => fun i : S => y i.val)
    (fun _ _ => Finset.mem_univ _)
  rw [hsum]
  have hfib : ∀ u : S → Bool, (H.filter (fun y => (fun i : S => y i.val) = u)).card =
      (H.filter (fun y => ∀ i ∈ S, y i = v i)).card := by
    intro u
    have he : H.filter (fun y => (fun i : S => y i.val) = u) =
        H.filter (fun y => ∀ i ∈ S, y i = (fun i => if h : i ∈ S then u ⟨i, h⟩ else false) i) := by
      apply Finset.filter_congr
      intro y _
      constructor
      · intro h i hi
        simp [hi, ← h]
      · intro h
        funext i
        have := h i.val i.property
        simpa using this
    rw [he]
    exact le_antisymm (un_fib_le k H hadd S hS _ _) (un_fib_le k H hadd S hS _ _)
  rw [Finset.sum_congr rfl (fun u _ => hfib u)]
  simp

def cn_run {k : ℕ} (L : List (Fin k → Bool)) (G : List ((Bool → Bool → Bool) × ℕ × ℕ)) :
    List (Fin k → Bool) :=
  G.foldl (fun L g => L ++ [fun j => g.1 (L.getD g.2.1 (fun _ => false) j)
    (L.getD g.2.2 (fun _ => false) j)]) L

theorem cn_run_cons {k : ℕ} (L : List (Fin k → Bool)) (g : (Bool → Bool → Bool) × ℕ × ℕ)
    (G : List ((Bool → Bool → Bool) × ℕ × ℕ)) :
    cn_run L (g :: G) = cn_run (L ++ [fun j => g.1 (L.getD g.2.1 (fun _ => false) j)
      (L.getD g.2.2 (fun _ => false) j)]) G := rfl

theorem cn_run_append {k : ℕ} (L : List (Fin k → Bool))
    (G1 G2 : List ((Bool → Bool → Bool) × ℕ × ℕ)) :
    cn_run L (G1 ++ G2) = cn_run (cn_run L G1) G2 := by
  simp [cn_run, List.foldl_append]

theorem cn_run_pre {k : ℕ} (G : List ((Bool → Bool → Bool) × ℕ × ℕ)) :
    ∀ L : List (Fin k → Bool), ∃ T, cn_run L G = L ++ T ∧ T.length = G.length := by
  induction G with
  | nil => intro L; exact ⟨[], by simp [cn_run], rfl⟩
  | cons g G ih =>
    intro L
    obtain ⟨T, hT, hl⟩ := ih (L ++ [fun j => g.1 (L.getD g.2.1 (fun _ => false) j)
      (L.getD g.2.2 (fun _ => false) j)])
    refine ⟨(fun j => g.1 (L.getD g.2.1 (fun _ => false) j)
      (L.getD g.2.2 (fun _ => false) j)) :: T, ?_, by simp [hl]⟩
    rw [cn_run_cons, hT]; simp

theorem cn_run_length {k : ℕ} (L : List (Fin k → Bool))
    (G : List ((Bool → Bool → Bool) × ℕ × ℕ)) : (cn_run L G).length = L.length + G.length := by
  obtain ⟨T, hT, hl⟩ := cn_run_pre G L
  rw [hT]; simp [hl]

theorem cn_run_getD {k : ℕ} (L : List (Fin k → Bool))
    (G : List ((Bool → Bool → Bool) × ℕ × ℕ)) (i : ℕ) (h : i < L.length) (d : Fin k → Bool) :
    (cn_run L G).getD i d = L.getD i d := by
  obtain ⟨T, hT, _⟩ := cn_run_pre G L
  rw [hT]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

def cn_bump (q a : ℕ) : ℕ := if a < q then a else a + 1

def cn_sh (q : ℕ) (g : (Bool → Bool → Bool) × ℕ × ℕ) : (Bool → Bool → Bool) × ℕ × ℕ :=
  (g.1, cn_bump q g.2.1, cn_bump q g.2.2)

def cn_ins {α : Type} (q : ℕ) (v : α) (L : List α) : List α := L.take q ++ v :: L.drop q

theorem cn_ins_getD {α : Type} (q a : ℕ) (v d : α) (L : List α) (hq : q ≤ L.length) :
    (cn_ins q v L).getD (cn_bump q a) d = L.getD a d := by
  unfold cn_ins cn_bump
  simp only [List.getD_eq_getElem?_getD]
  split
  · rename_i h
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rename_i h
    rw [List.getElem?_append_right (by simp; omega)]
    have e : a + 1 - (List.take q L).length = (a - q) + 1 := by simp; omega
    rw [e, List.getElem?_cons_succ, List.getElem?_drop]
    congr 2; omega

theorem cn_ins_append {α : Type} (q : ℕ) (v x : α) (L : List α) (hq : q ≤ L.length) :
    cn_ins q v (L ++ [x]) = cn_ins q v L ++ [x] := by
  unfold cn_ins
  rw [List.take_append_of_le_length hq, List.drop_append_of_le_length hq]
  simp

theorem cn_ins_length_self {α : Type} (v : α) (L : List α) : cn_ins L.length v L = L ++ [v] := by
  simp [cn_ins]

theorem cn_mem_ins {α : Type} (q : ℕ) (v x : α) (L : List α) :
    x ∈ cn_ins q v L ↔ x = v ∨ x ∈ L := by
  unfold cn_ins
  have h : x ∈ L ↔ x ∈ L.take q ++ L.drop q := by rw [List.take_append_drop]
  rw [h]; simp only [List.mem_append, List.mem_cons]; tauto

theorem cn_run_insert {k : ℕ} (q : ℕ) (v : Fin k → Bool)
    (G : List ((Bool → Bool → Bool) × ℕ × ℕ)) :
    ∀ L : List (Fin k → Bool), q ≤ L.length →
      cn_run (cn_ins q v L) (G.map (cn_sh q)) = cn_ins q v (cn_run L G) := by
  induction G with
  | nil => intro L _; rfl
  | cons g G ih =>
    intro L hq
    rw [List.map_cons, cn_run_cons, cn_run_cons, ← ih _ (by simp; omega),
      cn_ins_append _ _ _ _ hq]
    simp only [cn_sh, cn_ins_getD _ _ _ _ _ hq]

def cn_canon (n : ℕ) (G : List ((Bool → Bool → Bool) × ℕ × ℕ)) : Prop :=
  (∀ i x, G[i]? = some x → x.2.1 ≤ x.2.2 ∧ x.2.2 < n + i) ∧
    (G.map (fun g => g.2.2)).Pairwise (· ≤ ·)

theorem cn_split (m : ℕ) : ∀ G : List ((Bool → Bool → Bool) × ℕ × ℕ),
    (G.map (fun g => g.2.2)).Pairwise (· ≤ ·) →
    ∃ G1 G2, G = G1 ++ G2 ∧ (∀ x ∈ G1, x.2.2 ≤ m) ∧ (∀ x ∈ G2, m < x.2.2) := by
  intro G
  induction G with
  | nil => intro _; exact ⟨[], [], rfl, by simp, by simp⟩
  | cons g G ih =>
    intro hp
    rw [List.map_cons, List.pairwise_cons] at hp
    by_cases hg : g.2.2 ≤ m
    · obtain ⟨G1, G2, rfl, h1, h2⟩ := ih hp.2
      refine ⟨g :: G1, G2, rfl, ?_, h2⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hg
      · exact h1 x hx
    · refine ⟨[], g :: G, rfl, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hp.1 x.2.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
        omega

theorem cn_bump_mono (q : ℕ) {a b : ℕ} (h : a ≤ b) : cn_bump q a ≤ cn_bump q b := by
  unfold cn_bump; split <;> split <;> omega

theorem cn_bump_le (q a : ℕ) : a ≤ cn_bump q a ∧ cn_bump q a ≤ a + 1 := by
  unfold cn_bump; split <;> omega

theorem cn_insert_canon (n : ℕ) (G : List ((Bool → Bool → Bool) × ℕ × ℕ))
    (g : (Bool → Bool → Bool) × ℕ × ℕ) (hc : cn_canon n G) (h1 : g.2.1 ≤ g.2.2)
    (h2 : g.2.2 < n + G.length) :
    ∃ G1 G2, G = G1 ++ G2 ∧ g.2.2 < n + G1.length ∧
      cn_canon n (G1 ++ g :: G2.map (cn_sh (n + G1.length))) := by
  obtain ⟨hb, hp⟩ := hc
  obtain ⟨G1, G2, rfl, hl, hr⟩ := cn_split g.2.2 G hp
  have hlt : g.2.2 < n + G1.length := by
    by_contra hcon
    have hi : g.2.2 - n - G1.length < G2.length := by
      simp only [List.length_append] at h2; omega
    have hx : (G1 ++ G2)[g.2.2 - n]? = some G2[g.2.2 - n - G1.length] := by
      rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem hi]
    have := (hb _ _ hx).2
    have := hr _ (List.getElem_mem hi)
    omega
  refine ⟨G1, G2, rfl, hlt, ?_, ?_⟩
  · intro i x hx
    rw [List.getElem?_append] at hx
    split at hx
    · rename_i hi
      exact hb i x (by rw [List.getElem?_append_left hi]; exact hx)
    · rename_i hi
      rcases Nat.eq_zero_or_eq_succ_pred (i - G1.length) with h0 | hs
      · rw [h0] at hx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        exact ⟨h1, by omega⟩
      · rw [hs, List.getElem?_cons_succ, List.getElem?_map] at hx
        rcases hy : G2[(i - G1.length).pred]? with _ | y
        · rw [hy] at hx; simp at hx
        · rw [hy] at hx
          simp only [Option.map_some, Option.some.injEq] at hx
          subst hx
          have hy' : (G1 ++ G2)[G1.length + (i - G1.length).pred]? = some y := by
            rw [List.getElem?_append_right (by omega)]
            rw [← hy]; congr 1; omega
          have hbb := hb _ _ hy'
          have b1 := cn_bump_le (n + G1.length) y.2.2
          have b2 := cn_bump_mono (n + G1.length) hbb.1
          simp only [cn_sh]
          have : (i - G1.length).pred + 1 = i - G1.length := by omega
          refine ⟨b2, ?_⟩
          omega
  · rw [List.map_append, List.pairwise_append] at hp
    obtain ⟨p1, p2, p3⟩ := hp
    rw [List.map_append, List.pairwise_append]
    refine ⟨p1, ?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      constructor
      · intro a ha
        simp only [List.map_map, List.mem_map, Function.comp] at ha
        obtain ⟨y, hy, rfl⟩ := ha
        have := hr y hy
        have := cn_bump_le (n + G1.length) y.2.2
        simp only [cn_sh]; omega
      · have : (G2.map (cn_sh (n + G1.length))).map (fun g => g.2.2)
            = (G2.map (fun g => g.2.2)).map (cn_bump (n + G1.length)) := by
          simp [List.map_map, Function.comp_def, cn_sh]
        rw [this]
        exact List.Pairwise.map _ (fun a b hab => cn_bump_mono _ hab) p2
    · intro a ha b hb'
      simp only [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      have hxm := hl x hx
      rw [List.map_cons, List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · exact hxm
      · simp only [List.map_map, List.mem_map, Function.comp] at hb'
        obtain ⟨y, hy, rfl⟩ := hb'
        have := hr y hy
        have := cn_bump_le (n + G1.length) y.2.2
        simp only [cn_sh]; omega

theorem cn_insert_sem {k : ℕ} (I : List (Fin k → Bool))
    (G1 G2 : List ((Bool → Bool → Bool) × ℕ × ℕ)) (g : (Bool → Bool → Bool) × ℕ × ℕ)
    (h1 : g.2.1 < I.length + G1.length) (h2 : g.2.2 < I.length + G1.length) :
    cn_run I (G1 ++ g :: G2.map (cn_sh (I.length + G1.length))) =
      cn_ins (I.length + G1.length)
        (fun j => g.1 ((cn_run I (G1 ++ G2)).getD g.2.1 (fun _ => false) j)
          ((cn_run I (G1 ++ G2)).getD g.2.2 (fun _ => false) j)) (cn_run I (G1 ++ G2)) := by
  have hlen : (cn_run I G1).length = I.length + G1.length := cn_run_length I G1
  rw [cn_run_append, cn_run_cons, cn_run_append,
    cn_run_getD (cn_run I G1) G2 _ (by omega), cn_run_getD (cn_run I G1) G2 _ (by omega),
    ← cn_ins_length_self, hlen, cn_run_insert _ _ _ _ (by omega)]

theorem cn_canonize {k : ℕ} (I : List (Fin k → Bool)) :
    ∀ G : List ((Bool → Bool → Bool) × ℕ × ℕ),
    (∀ i x, G[i]? = some x → x.2.1 < I.length + i ∧ x.2.2 < I.length + i) →
    ∃ G', G'.length = G.length ∧ cn_canon I.length G' ∧
      ∀ x ∈ cn_run I G, x ∈ cn_run I G' := by
  intro G
  induction G using List.reverseRecOn with
  | nil =>
    intro _
    exact ⟨[], rfl, ⟨by simp, by simp⟩, fun x hx => hx⟩
  | append_singleton G g ih =>
    intro hb
    have hbG : ∀ i x, G[i]? = some x → x.2.1 < I.length + i ∧ x.2.2 < I.length + i := by
      intro i x hx
      have hi : i < G.length := (List.getElem?_eq_some_iff.1 hx).1
      exact hb i x (by rw [List.getElem?_append_left hi]; exact hx)
    have hg := hb G.length g (by simp)
    obtain ⟨G', hl, hc, hm⟩ := ih hbG
    have key : ∀ a, a < I.length + G.length → ∃ a', a' < I.length + G'.length ∧
        (cn_run I G').getD a' (fun _ => false) = (cn_run I G).getD a (fun _ => false) := by
      intro a ha
      have hlen : a < (cn_run I G).length := by rw [cn_run_length]; exact ha
      have hmem : (cn_run I G).getD a (fun _ => false) ∈ cn_run I G := by
        rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
      obtain ⟨a', ha', he⟩ := List.mem_iff_getElem.1 (hm _ hmem)
      refine ⟨a', by rw [cn_run_length] at ha'; exact ha', ?_⟩
      rw [List.getD_eq_getElem _ _ ha', he]
    obtain ⟨a', ha', hea⟩ := key g.2.1 hg.1
    obtain ⟨b', hb', heb⟩ := key g.2.2 hg.2
    obtain ⟨g', q1, q2, q3⟩ : ∃ g' : (Bool → Bool → Bool) × ℕ × ℕ, g'.2.1 ≤ g'.2.2 ∧
        g'.2.2 < I.length + G'.length ∧
        (fun j => g'.1 ((cn_run I G').getD g'.2.1 (fun _ => false) j)
          ((cn_run I G').getD g'.2.2 (fun _ => false) j)) =
        (fun j => g.1 ((cn_run I G).getD g.2.1 (fun _ => false) j)
          ((cn_run I G).getD g.2.2 (fun _ => false) j)) := by
      by_cases hab : a' ≤ b'
      · exact ⟨(g.1, a', b'), hab, hb', by simp only [hea, heb]⟩
      · exact ⟨(fun x y => g.1 y x, b', a'), by simp only; omega, ha', by simp only [hea, heb]⟩
    obtain ⟨G1, G2, rfl, hlt, hcan⟩ := cn_insert_canon I.length G' g' hc q1 q2
    refine ⟨G1 ++ g' :: G2.map (cn_sh (I.length + G1.length)), ?_, hcan, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_map, List.length_nil] at hl ⊢
      omega
    · intro x hx
      rw [cn_insert_sem I G1 G2 g' (by omega) hlt, cn_mem_ins, q3]
      rw [cn_run_append] at hx
      simp only [cn_run, List.foldl_cons, List.foldl_nil, List.mem_append,
        List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact Or.inr (hm x hx)
      · exact Or.inl hx

def cn_conv (g : Gate) : (Bool → Bool → Bool) × ℕ × ℕ :=
  (fun x y => g.op.eval (match g.inputs with
    | [] => []
    | [_] => [x]
    | _ => [x, y]), g.inputs.getD 0 0, g.inputs.getD 1 0)

theorem cn_conv_step (g : Gate) (hg : g.inputs.length ≤ 2) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) =
      (cn_conv g).1 (W.getD (cn_conv g).2.1 false) (W.getD (cn_conv g).2.2 false) := by
  obtain ⟨op, inputs⟩ := g
  match inputs, hg with
  | [], _ => rfl
  | [a], _ => simp [cn_conv]
  | [a, b], _ => simp [cn_conv]
  | _ :: _ :: _ :: _, h => simp at h

theorem cn_trans {k : ℕ} : ∀ (gs : List Gate) (L : List (Fin k → Bool)) (W : Fin k → List Bool),
    (∀ g ∈ gs, g.inputs.length ≤ 2) → (∀ j, (W j).length = L.length) →
    (∀ w j, L.getD w (fun _ => false) j = (W j).getD w false) →
    ∀ w j, (cn_run L (gs.map cn_conv)).getD w (fun _ => false) j = (wf gs (W j)).getD w false := by
  intro gs
  induction gs with
  | nil => intro L W _ _ h w j; exact h w j
  | cons g gs ih =>
    intro L W hg hl h w j
    rw [List.map_cons, cn_run_cons]
    have := ih (L ++ [fun j => (cn_conv g).1 (L.getD (cn_conv g).2.1 (fun _ => false) j)
        (L.getD (cn_conv g).2.2 (fun _ => false) j)])
      (fun j => W j ++ [g.op.eval (g.inputs.map fun i => (W j).getD i false)])
      (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) (by intro j; simp [hl j]) ?_ w j
    · exact this
    · intro w j
      have hl' := hl j
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append] at h ⊢
      split
      · rename_i hw
        rw [if_pos (by omega)]; exact h w j
      · rename_i hw
        rw [if_neg (by omega), hl']
        rcases Nat.eq_zero_or_pos (w - L.length) with h0 | hp
        · rw [h0]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          have e := cn_conv_step g (hg g (by simp)) (W j)
          simp only [List.getD_eq_getElem?_getD] at e
          simp only [h]
          exact e.symm
        · have : ∀ {α : Type} (x : α), [x][w - L.length]? = none := by
            intro α x; simp; omega
          rw [this, this]; rfl

def cn_I (k t : ℕ) : List (Fin k → Bool) :=
  (List.range (t + 2)).map (fun w j => (raw k t j).getD w false)

theorem cn_raw_length (k t : ℕ) (j : Fin k) : (raw k t j).length = t + 2 := by
  simp [raw]

theorem cn_I_getD (k t : ℕ) (w : ℕ) (j : Fin k) :
    (cn_I k t).getD w (fun _ => false) j = (raw k t j).getD w false := by
  unfold cn_I
  by_cases hw : w < t + 2
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw]
  · rw [List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by rw [cn_raw_length]; omega)]

theorem cn_getD_lt (l : List ℕ) (B j : ℕ) (h : ∀ x ∈ l, x < B) (hB : 0 < B) : l.getD j 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : l[j]? with _ | x
  · simpa using hB
  · simpa using h x (List.mem_of_getElem? hx)

theorem cn_joined_canon (k t s : ℕ) (x y : Fin k → Bool) (h : Joined k t s x y) :
    ∃ G p q, G.length ≤ s ∧ cn_canon (t + 2) G ∧ p < t + 2 + G.length ∧ q < t + 2 + G.length ∧
      (cn_run (cn_I k t) G).getD p (fun _ => false) = x ∧
      (cn_run (cn_I k t) G).getD q (fun _ => false) = y := by
  obtain ⟨C, hF, hR, hs, p, q, hpq⟩ := h
  have hIl : (cn_I k t).length = t + 2 := by simp [cn_I]
  have htr := cn_trans (k := k) C.gates (cn_I k t) (raw k t) (fun g hg => (hF g hg).2)
    (fun j => by rw [cn_raw_length, hIl]) (cn_I_getD k t)
  have hbd : ∀ i z, (C.gates.map cn_conv)[i]? = some z →
      z.2.1 < (cn_I k t).length + i ∧ z.2.2 < (cn_I k t).length + i := by
    intro i z hz
    rw [List.getElem?_map] at hz
    rcases hg : C.gates[i]? with _ | g
    · rw [hg] at hz; simp at hz
    · rw [hg] at hz
      simp only [Option.map_some, Option.some.injEq] at hz
      subst hz
      have hi : i < C.gates.length := (List.getElem?_eq_some_iff.1 hg).1
      have hr := hR i hi
      have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C i = g := by
        simp [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD, hg]
      rw [hga] at hr
      rw [hIl]
      exact ⟨cn_getD_lt _ _ _ hr (by omega), cn_getD_lt _ _ _ hr (by omega)⟩
  obtain ⟨G', hl, hc, hm⟩ := cn_canonize (cn_I k t) (C.gates.map cn_conv) hbd
  rw [hIl] at hc
  have hlen : (cn_run (cn_I k t) (C.gates.map cn_conv)).length = t + 2 + C.size := by
    rw [cn_run_length, hIl]; simp [Circuit.size]
  have key : ∀ (p : Fin (t + 2 + C.size)) (x : Fin k → Bool),
      (∀ j, (C.wires (raw k t j)).getD p.val false = x j) →
      ∃ p', p' < t + 2 + G'.length ∧ (cn_run (cn_I k t) G').getD p' (fun _ => false) = x := by
    intro p x hx
    have hp : p.val < (cn_run (cn_I k t) (C.gates.map cn_conv)).length := by
      rw [hlen]; exact p.isLt
    have hmem : x ∈ cn_run (cn_I k t) (C.gates.map cn_conv) := by
      have : x = (cn_run (cn_I k t) (C.gates.map cn_conv)).getD p.val (fun _ => false) := by
        funext j
        rw [htr p.val j, ← hx j]; rfl
      rw [this, List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
    obtain ⟨p', hp', he⟩ := List.mem_iff_getElem.1 (hm x hmem)
    refine ⟨p', by rw [cn_run_length, hIl] at hp'; exact hp', ?_⟩
    rw [List.getD_eq_getElem _ _ hp', he]
  obtain ⟨p', hp', hpe⟩ := key p x (fun j => (hpq j).1)
  obtain ⟨q', hq', hqe⟩ := key q y (fun j => (hpq j).2)
  refine ⟨G', p', q', ?_, hc, hp', hq', hpe, hqe⟩
  rw [hl, List.length_map]; exact hs

def cn_d (s M : ℕ) (d : Fin s → (Bool → Bool → Bool) × Fin M) (i : ℕ) :
    (Bool → Bool → Bool) × ℕ :=
  if h : i < s then ((d ⟨i, h⟩).1, ((d ⟨i, h⟩).2 : ℕ)) else (fun _ _ => false, 0)

def cn_G (s M : ℕ) (c : ℕ × Finset ℕ × (Fin s → (Bool → Bool → Bool) × Fin M) × ℕ × ℕ) :
    List ((Bool → Bool → Bool) × ℕ × ℕ) :=
  (List.range c.1).map (fun i => ((cn_d s M c.2.2.1 i).1, (cn_d s M c.2.2.1 i).2,
    (c.2.1.sort (· ≤ ·)).getD i 0 - i))

def cn_dec (k t s : ℕ)
    (c : ℕ × Finset ℕ × (Fin s → (Bool → Bool → Bool) × Fin (t + 2 + s)) × ℕ × ℕ) :
    (Fin k → Bool) × (Fin k → Bool) :=
  ((cn_run (cn_I k t) (cn_G s (t + 2 + s) c)).getD c.2.2.2.1 (fun _ => false),
    (cn_run (cn_I k t) (cn_G s (t + 2 + s) c)).getD c.2.2.2.2 (fun _ => false))

theorem cn_encode (n s : ℕ) (G : List ((Bool → Bool → Bool) × ℕ × ℕ)) (hc : cn_canon n G)
    (hs : G.length ≤ s) (hn : 0 < n) :
    ∃ A ∈ (Finset.range (n + s + s)).powerset,
      ∃ d : Fin s → (Bool → Bool → Bool) × Fin (n + s), ∀ p q : ℕ,
        cn_G s (n + s) (G.length, A, d, p, q) = G := by
  obtain ⟨hb, hp⟩ := hc
  have hb' : ∀ i (h : i < G.length), G[i].2.1 ≤ G[i].2.2 ∧ G[i].2.2 < n + i :=
    fun i h => hb i _ (List.getElem?_eq_getElem h)
  have hmono : ∀ i j (hi : i < j) (hj : j < G.length), G[i].2.2 ≤ G[j].2.2 := by
    intro i j hi hj
    have := List.pairwise_iff_getElem.1 hp i j (by simp; omega) (by simpa using hj) hi
    simpa using this
  let d0 : (Bool → Bool → Bool) × ℕ × ℕ := (fun _ _ => false, 0, 0)
  let l : List ℕ := (List.range G.length).map (fun i => (G.getD i d0).2.2 + i)
  have hlt : l.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb2 hab
    rw [List.mem_range] at ha hb2
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb2]
    have := hmono a b hab hb2
    omega
  have hsort : l.toFinset.sort (· ≤ ·) = l :=
    (List.toFinset_sort (r := (· ≤ ·)) (hlt.imp (fun h => Nat.ne_of_lt h))).2
      (hlt.imp (fun h => Nat.le_of_lt h))
  refine ⟨l.toFinset, ?_, fun i => ((G.getD i.val d0).1,
    if h : (G.getD i.val d0).2.1 < n + s then ⟨_, h⟩ else ⟨0, by omega⟩), ?_⟩
  · rw [Finset.mem_powerset]
    intro a ha
    rw [List.mem_toFinset, List.mem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [List.mem_range] at hi
    rw [List.getD_eq_getElem _ _ hi, Finset.mem_range]
    have := (hb' i hi).2
    omega
  · intro p q
    unfold cn_G
    simp only [hsort]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < s := by omega
      have hbi := hb' i h2
      have hai : (G.getD i d0).2.1 < n + s := by
        rw [List.getD_eq_getElem _ _ h2]; omega
      have hai' : G[i].2.1 < n + s := by omega
      simp only [List.getElem_map, List.getElem_range, cn_d, dif_pos hi, l,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h2,
        List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some, Nat.add_sub_cancel,
        dif_pos hai']

open Classical in
theorem pairs_card (k t s : ℕ) :
    (Finset.univ.filter (fun p : (Fin k → Bool) × (Fin k → Bool) => Joined k t s p.1 p.2)).card
      ≤ (s+1) * 2^(t+2+2*s) * (16*(t+2+s))^s * (t+2+s)^2 := by
  let codes : Finset (ℕ × Finset ℕ × (Fin s → (Bool → Bool → Bool) × Fin (t + 2 + s)) × ℕ × ℕ) :=
    Finset.range (s + 1) ×ˢ (Finset.range (t + 2 + s + s)).powerset ×ˢ Finset.univ ×ˢ
      Finset.range (t + 2 + s) ×ˢ Finset.range (t + 2 + s)
  have hsub : Finset.univ.filter (fun p : (Fin k → Bool) × (Fin k → Bool) => Joined k t s p.1 p.2)
      ⊆ codes.image (cn_dec k t s) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨G, p', q', hl, hc, hp', hq', hpe, hqe⟩ := cn_joined_canon k t s p.1 p.2 hp.2
    obtain ⟨A, hA, d, hd⟩ := cn_encode (t + 2) s G hc hl (by omega)
    rw [Finset.mem_image]
    refine ⟨(G.length, A, d, p', q'), ?_, ?_⟩
    · simp only [codes, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
      exact ⟨by omega, hA, by omega, by omega⟩
    · unfold cn_dec
      rw [hd p' q']
      exact Prod.ext hpe hqe
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have h16 : Fintype.card (Bool → Bool → Bool) = 16 := by decide +kernel
  simp only [codes, Finset.card_product, Finset.card_range, Finset.card_powerset,
    Finset.card_univ, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, h16,
    Finset.prod_const]
  apply le_of_eq
  have : t + 2 + s + s = t + 2 + 2 * s := by ring
  rw [this]; ring

theorem ar_sq (u : ℕ) (h : 16 ≤ u) : 16 * u * u ≤ 2 ^ u := by
  induction u, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith

theorem arith_count : ∃ K : ℕ, ∀ k t : ℕ, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
    2^(k/2) * (2^(k/(4096*t^2)*t) * ((3*k/(2*t)+1) * 2^(t+2+2*(3*k/(2*t))) *
      (16*(t+2+3*k/(2*t)))^(3*k/(2*t)) * (t+2+3*k/(2*t))^2)) ≤ 2^k * 2^k := by
  refine ⟨2 ^ 800, ?_⟩
  intro k t hK h1 h2
  have ht : 800 ≤ t := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hK.trans h2)
  have hs1 : 2 * t * (3 * k / (2 * t)) ≤ 3 * k := Nat.mul_div_le _ _
  have hs2 : 3 * k < 2 * t * (3 * k / (2 * t) + 1) := Nat.lt_mul_div_succ _ (by omega)
  have hr : 4096 * t ^ 2 * (k / (4096 * t ^ 2)) ≤ k := Nat.mul_div_le _ _
  generalize 3 * k / (2 * t) = s at *
  generalize k / (4096 * t ^ 2) = r at *
  have hsq : 16 * (t - 1) * (t - 1) ≤ 2 ^ (t - 1) := ar_sq _ (by omega)
  have hB : 4 * t + 2 ≤ s := by
    by_contra hc
    have hc' : s + 1 ≤ 4 * t + 2 := by omega
    have h3 : 2 * t * (s + 1) ≤ 2 * t * (4 * t + 2) := Nat.mul_le_mul_left _ hc'
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hsq h1
    have h7 : 799 * u ≤ u * u := Nat.mul_le_mul_right u (by omega)
    have h8 : 2 * (u + 1) * (4 * (u + 1) + 2) = 8 * (u * u) + 20 * u + 12 := by ring
    have h9 : 16 * u * u = 16 * (u * u) := by ring
    omega
  have hX : 2 * 800 * s ≤ 2 * t * s := Nat.mul_le_mul_right _ (by omega)
  have hA : 512 * s ≤ 2 ^ t := by omega
  have hC : r * t ≤ s := by
    have h4 : r * t * (2 * t) ≤ 4096 * t ^ 2 * r := by nlinarith [Nat.zero_le (r * t ^ 2)]
    have h5 : r * t * (2 * t) ≤ 3 * k := by omega
    have h6 : 2 * t * (r * t) < 2 * t * (s + 1) := by
      calc 2 * t * (r * t) = r * t * (2 * t) := by ring
        _ ≤ 3 * k := h5
        _ < _ := hs2
    have := Nat.lt_of_mul_lt_mul_left h6
    omega
  have hp : 2 ^ t = 2 ^ (t - 4) * 16 := by
    conv_lhs => rw [show t = t - 4 + 4 by omega]
    rw [pow_add]; norm_num
  have e1 : 16 * (t + 2 + s) ≤ 2 ^ (t - 4) := by omega
  have e2 : (16 * (t + 2 + s)) ^ s ≤ 2 ^ ((t - 4) * s) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left e1 s
  have e3 : (t + 2 + s) ^ 2 ≤ 2 ^ (t * 2) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) 2
  have e4 : s + 1 ≤ 2 ^ t := by omega
  have hY : (t - 4) * s + 4 * s = t * s := by
    rw [← Nat.add_mul]; congr 1; omega
  have hZ : 2 * (t * s) ≤ 3 * k := by
    calc 2 * (t * s) = 2 * t * s := by ring
      _ ≤ 3 * k := hs1
  calc 2^(k/2) * (2^(r*t) * ((s+1) * 2^(t+2+2*s) * (16*(t+2+s))^s * (t+2+s)^2))
      ≤ 2^(k/2) * (2^(r*t) * (2^t * 2^(t+2+2*s) * 2^((t-4)*s) * 2^(t*2))) := by gcongr
    _ = 2^(k/2 + (r*t + (t + (t+2+2*s) + (t-4)*s + t*2))) := by
      simp only [pow_add]
    _ ≤ 2^(k+k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2^k * 2^k := by rw [pow_add]

open Classical in
theorem ar_key (k : ℕ) (J : (Fin k → Bool) → (Fin k → Bool) → Prop) (y : Fin k → Bool) :
    ∑ b : Fin k → Bool, (Finset.univ.filter (fun x => J x (fun j => xor (b j) (y j)))).card
      = (Finset.univ.filter (fun p : (Fin k → Bool) × (Fin k → Bool) => J p.1 p.2)).card := by
  have hinv : Function.Involutive (fun (b : Fin k → Bool) (j : Fin k) => xor (b j) (y j)) := by
    intro b; funext j; simp
  have h1 : (Finset.univ.filter (fun p : (Fin k → Bool) × (Fin k → Bool) => J p.1 p.2)).card
      = ∑ b : Fin k → Bool, (Finset.univ.filter (fun x => J x b)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1]
  exact Equiv.sum_comp hinv.toPerm (fun b => (Finset.univ.filter (fun x => J x b)).card)

open Classical in
theorem average (k : ℕ) (H : Finset (Fin k → Bool)) (J : (Fin k → Bool) → (Fin k → Bool) → Prop) :
    ∃ b : Fin k → Bool,
      2^k * (Finset.univ.filter (fun x => ∃ y ∈ H, J x (fun j => xor (b j) (y j)))).card
        ≤ H.card * (Finset.univ.filter
          (fun p : (Fin k → Bool) × (Fin k → Bool) => J p.1 p.2)).card := by
  have hle : ∀ b : Fin k → Bool,
      (Finset.univ.filter (fun x => ∃ y ∈ H, J x (fun j => xor (b j) (y j)))).card
        ≤ ∑ y ∈ H, (Finset.univ.filter (fun x => J x (fun j => xor (b j) (y j)))).card := by
    intro b
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have hsum : ∑ b : Fin k → Bool,
      2^k * (Finset.univ.filter (fun x => ∃ y ∈ H, J x (fun j => xor (b j) (y j)))).card
        ≤ ∑ _b : Fin k → Bool, H.card * (Finset.univ.filter
          (fun p : (Fin k → Bool) × (Fin k → Bool) => J p.1 p.2)).card := by
    rw [← Finset.mul_sum]
    have h2 : ∑ b : Fin k → Bool,
        (Finset.univ.filter (fun x => ∃ y ∈ H, J x (fun j => xor (b j) (y j)))).card
          ≤ H.card * (Finset.univ.filter
            (fun p : (Fin k → Bool) × (Fin k → Bool) => J p.1 p.2)).card := by
      refine le_trans (Finset.sum_le_sum (fun b _ => hle b)) ?_
      rw [Finset.sum_comm]
      simp only [ar_key, Finset.sum_const, smul_eq_mul]
      exact le_refl _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_left _ h2
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨b, hb⟩

theorem main_clean : ∃ K : ℕ, ∀ k t : ℕ, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
    ∃ (H : Finset (Fin k → Bool)) (b : Fin k → Bool),
      (fun _ => false) ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, (fun j => xor (x j) (y j)) ∈ H) ∧
      H.card ≤ 2^(k/(4096*t^2)*t) ∧
      (∀ (S : Finset (Fin k)) (v : Fin k → Bool), S.card ≤ k/(4096*t^2) →
        2^S.card * (@Finset.filter _ (fun y => ∀ i ∈ S, y i = v i)
          (fun _ => Classical.propDecidable _) H).card = H.card) ∧
      (∀ x, ∀ y ∈ H, Joined k t (3*k/(2*t)) x y) ∧
      ∀ a : ℕ, 2^(k/2-k/a) * (@Finset.filter _
        (fun x => ∃ y ∈ H, Joined k t (3*k/(2*t)) x (fun j => xor (b j) (y j)))
        (fun _ => Classical.propDecidable _) Finset.univ).card ≤ 2^k := by
  classical
  obtain ⟨T1, hL⟩ := lupanov
  obtain ⟨T2, hE⟩ := evaluator
  obtain ⟨K0, hA⟩ := arith_count
  refine ⟨max K0 (2^(max T1 T2 + 1)), ?_⟩
  intro k t hK hlo hhi
  have hK0 : K0 ≤ k := le_trans (le_max_left _ _) hK
  have ht : max T1 T2 + 1 ≤ t := by
    have h1 : 2^(max T1 T2 + 1) ≤ 2^t := le_trans (le_trans (le_max_right _ _) hK) hhi
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hm1 := le_max_left T1 T2
  have hm2 := le_max_right T1 T2
  have hT1 : T1 ≤ t := by omega
  have hT2 : T2 ≤ t := by omega
  have htpos : 0 < t := by omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 t) = t := GaloisField.finrank 2 (by omega)
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin t) (ZMod 2) (GaloisField 2 t)) :=
    ⟨Module.finBasisOfFinrankEq _ _ hfr⟩
  obtain ⟨H, hHdef⟩ : ∃ H : Finset (Fin k → Bool),
      H = Finset.univ.image (yfun k (k/(4096*t^2)) b) := ⟨_, rfl⟩
  have hmem : ∀ C, yfun k (k/(4096*t^2)) b C ∈ H := by
    intro C
    rw [hHdef]
    exact Finset.mem_image.2 ⟨C, Finset.mem_univ _, rfl⟩
  have hmem' : ∀ y ∈ H, ∃ C, yfun k (k/(4096*t^2)) b C = y := by
    intro y hy
    rw [hHdef] at hy
    obtain ⟨C, -, hC⟩ := Finset.mem_image.1 hy
    exact ⟨C, hC⟩
  have hHc : H.card ≤ 2^(k/(4096*t^2)*t) := by
    rw [hHdef]
    refine le_trans Finset.card_image_le ?_
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  obtain ⟨bb, hbb⟩ := average k H (Joined k t (3*k/(2*t)))
  have h0 : (fun _ => false) ∈ H := by
    rw [← yfun_zero k (k/(4096*t^2)) b]
    exact hmem 0
  have hadd : ∀ x ∈ H, ∀ y ∈ H, (fun j => xor (x j) (y j)) ∈ H := by
    intro x hx y hy
    obtain ⟨C, rfl⟩ := hmem' x hx
    obtain ⟨C', rfl⟩ := hmem' y hy
    rw [← yfun_add k (k/(4096*t^2)) b C C']
    exact hmem _
  refine ⟨H, bb, h0, hadd, hHc, ?_, ?_, ?_⟩
  · intro S v hS
    have hs : ∀ v : Fin k → Bool, ∃ y ∈ H, ∀ i ∈ S, y i = v i := by
      intro v
      obtain ⟨C, hC⟩ := interp k (k/(4096*t^2)) b hhi htpos S hS v
      exact ⟨_, hmem C, hC⟩
    have h1 := fiber_count k H h0 hadd S hs v
    rw [← h1]
    congr 3
  · intro x y hy
    obtain ⟨C, rfl⟩ := hmem' y hy
    obtain ⟨F1, hF1, hx1, hH1⟩ := hL k t hT1 hlo hhi x 0 (Base k t) (has_base k t) (le_refl _)
    obtain ⟨F2, hF2, hy2, hH2⟩ := hE k t hT2 hlo hhi b C _ F1 hH1 hF1
    have hc : 0 + 7*k/(5*t) + k/(10*t) ≤ 3*k/(2*t) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have e1 : 7*k/(5*t) * (5*t) ≤ 7*k := Nat.div_mul_le_self _ _
      have e2 : k/(10*t) * (10*t) ≤ k := Nat.div_mul_le_self _ _
      have e3 : 7*k/(5*t) * (5*t) = 5 * (7*k/(5*t) * t) := by ring
      have e4 : k/(10*t) * (10*t) = 10 * (k/(10*t) * t) := by ring
      have e5 : (0 + 7*k/(5*t) + k/(10*t)) * (2*t) = 2 * (7*k/(5*t) * t) + 2 * (k/(10*t) * t) := by
        ring
      omega
    exact has_joined (has_mono hH2 hc (le_refl _)) (hF2 hx1) hy2
  · intro a
    have hp := pairs_card k t (3*k/(2*t))
    have hA' := hA k t hK0 hlo hhi
    have hpw : 2^(k/2-k/a) ≤ 2^(k/2) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    obtain ⟨n1, hn1⟩ : ∃ n1 : ℕ, n1 = (@Finset.filter _
        (fun x => ∃ y ∈ H, Joined k t (3*k/(2*t)) x (fun j => xor (bb j) (y j)))
        (fun _ => Classical.propDecidable _) Finset.univ).card := ⟨_, rfl⟩
    obtain ⟨n2, hn2⟩ : ∃ n2 : ℕ, n2 = (Finset.univ.filter
          (fun p : (Fin k → Bool) × (Fin k → Bool) => Joined k t (3*k/(2*t)) p.1 p.2)).card :=
      ⟨_, rfl⟩
    have hbb' : 2 ^ k * n1 ≤ H.card * n2 := by
      rw [hn1, hn2]
      refine le_trans (le_of_eq ?_) hbb
      congr 3
    rw [← hn1]
    rw [← hn2] at hp
    refine (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^k)).1 ?_
    calc 2^k * (2^(k/2-k/a) * n1) = 2^(k/2-k/a) * (2^k * n1) := by ring
      _ ≤ 2^(k/2) * (H.card * n2) := Nat.mul_le_mul hpw hbb'
      _ ≤ 2^(k/2) * (2^(k/(4096*t^2)*t) * ((3*k/(2*t)+1) * 2^(t+2+2*(3*k/(2*t))) *
            (16*(t+2+3*k/(2*t)))^(3*k/(2*t)) * (t+2+3*k/(2*t))^2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hHc hp)
      _ ≤ 2^k * 2^k := hA'


theorem cylinders : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ a : Nat, 1 ≤ a → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let r := k/(4096*t^2)
  let name := Fin k → Bool
  let add := fun (x y : name) (j : Fin k) => Bool.xor (x j) (y j)
  let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false,true]
  let joined := fun (x y : name) => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
    C.size ≤ 3*k/(2*t) ∧ ∃ p q : Fin (t+2+C.size), ∀ j,
      (C.wires (raw j)).getD p.val false = x j ∧ (C.wires (raw j)).getD q.val false = y j
  ∃ (H : Finset name) (b : name),
    (fun _ => false) ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, add x y ∈ H) ∧ H.card ≤ 2^(r*t) ∧
    (∀ (S : Finset (Fin k)) (v : name), S.card ≤ r →
      2^S.card * (H.filter (fun y => ∀ i ∈ S, y i = v i)).card = H.card) ∧
    (∀ x, ∀ y ∈ H, joined x y) ∧
    2^(k/2-k/a) * ((Finset.univ : Finset name).filter
      (fun x => ∃ y ∈ H, joined x (add b y))).card ≤ 2^k) := by
  intro a ha
  obtain ⟨K, hK⟩ := main_clean
  refine ⟨K, ?_⟩
  intro k t h1 h2 h3
  obtain ⟨H, b, p1, p2, p3, p4, p5, p6⟩ := hK k t h1 h2 h3
  refine ⟨H, b, p1, p2, p3, p4, p5, ?_⟩
  have h6 := p6 a
  refine le_trans (le_of_eq ?_) h6
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

end PEqualNP.Outside.L_lib_1853.Space

namespace PEqualNP.Outside.L_lib_1853

abbrev Name (k : ℕ) := Fin k → Bool

def Agree {k : ℕ} (T : Finset (Fin k)) (x y : Name k) := ∀ i ∈ T, x i = y i

def shift {k : ℕ} (b y : Name k) : Name k := fun i => xor (b i) (y i)

private lemma swap_eq (a b c : Bool) : xor a b = c ↔ b = xor a c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

private lemma shift_agree {k : ℕ} (b x v : Name k) (T : Finset (Fin k)) :
    Agree T (shift b x) v ↔ Agree T x (shift b v) := by
  constructor <;> intro h i hi
  · exact (swap_eq _ _ _).mp (h i hi)
  · exact (swap_eq _ _ _).mpr (h i hi)

private def merged {k : ℕ} (T : Finset (Fin k)) (v w : Name k) : Name k :=
  fun i => if i ∈ T then v i else w i

private lemma mixed_iff {k : ℕ} (T S : Finset (Fin k)) (v f w : Name k)
    (ok : ∀ i ∈ T, i ∈ S → v i = w i) :
    (Agree T f v ∧ Agree S f w) ↔ Agree (T ∪ S) f (merged T v w) := by
  unfold merged
  constructor
  · rintro ⟨a,b⟩ i hi
    by_cases h : i ∈ T
    · simpa only [ite_eq_left h] using a i h
    · simpa only [ite_eq_right h] using b i ((Finset.mem_union.mp hi).resolve_left h)
  · intro h
    constructor
    · intro i hi; simpa only [ite_eq_left hi] using h i (Finset.mem_union_left S hi)
    · intro i hi; have t := h i (Finset.mem_union_right T hi)
      by_cases mem : i ∈ T
      · exact (t.trans (ite_eq_left mem)).trans (ok i mem hi)
      · simpa only [ite_eq_right mem] using t

private lemma moment {k : ℕ} (H : Finset (Name k)) (r : ℕ)
    (unif : ∀ T : Finset (Fin k), ∀ v : Name k, T.card ≤ r →
      2^T.card * (@Finset.filter _ (fun y => Agree T y v) (fun _ => Classical.propDecidable _) H).card = H.card)
    (b v w : Name k) (T S : Finset (Fin k)) (bound : T.card + S.card ≤ r) :
    (@Finset.filter _ (fun y => Agree T y v ∧ Agree S y w) (fun _ => Classical.propDecidable _) H).card =
    (@Finset.filter _ (fun y => Agree T (shift b y) v ∧ Agree S (shift b y) w) (fun _ => Classical.propDecidable _) H).card := by
  classical
  by_cases ok : ∀ i ∈ T, i ∈ S → v i = w i
  · let Q := T ∪ S
    let pat : Name k := merged T v w
    have B : Q.card ≤ r := (Finset.card_union_le _ _).trans bound
    have eq (y : Name k) := mixed_iff T S v y w ok
    have one : @Finset.filter _ (fun y => Agree T y v ∧ Agree S y w) (fun _ => Classical.propDecidable _) H = @Finset.filter _ (fun y => Agree Q y pat) (fun _ => Classical.propDecidable _) H := by
      ext y; simp only [Finset.mem_filter,eq,Q,pat]
    have two : @Finset.filter _ (fun y => Agree T (shift b y) v ∧ Agree S (shift b y) w) (fun _ => Classical.propDecidable _) H = @Finset.filter _ (fun y => Agree Q y (shift b pat)) (fun _ => Classical.propDecidable _) H := by
      ext y
      simp only [Finset.mem_filter]
      apply and_congr_right; intro _
      have step : (Agree T (shift b y) v ∧ Agree S (shift b y) w) ↔ Agree Q (shift b y) pat := by
        convert! eq (shift b y) using 1
      exact step.trans (shift_agree b y pat Q)
    rw [one,two]
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos Q.card) ((unif Q pat B).trans (unif Q (shift b pat) B).symm)
  · have no (y : Name k) : ¬(Agree T y v ∧ Agree S y w) := fun h => ok (fun i ht hs => (h.1 i ht).symm.trans (h.2 i hs))
    simp [no]

noncomputable def poly {k : ℕ} (d : ℕ) (c : Finset (Fin k) → ℝ) (y : Name k) : ℝ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ d)).sum (fun S => if Agree S y (fun _ => true) then c S else 0)

private lemma sum_mono {k : ℕ} (A : Finset (Name k)) (g : Name k → Name k) (S : Finset (Fin k)) (c : ℝ) :
    (∑ y ∈ A, @ite ℝ (Agree S (g y) (fun _ => true)) (Classical.propDecidable _) c 0) =
    ((@Finset.filter _ (fun y => Agree S (g y) (fun _ => true)) (fun _ => Classical.propDecidable _) A).card : ℝ) * c := by
  classical
  rw [Finset.sum_ite]; simp

lemma row_bad {k r : ℕ} (H : Finset (Name k)) (b : Name k) (Hne : H.Nonempty)
    (unif : ∀ T : Finset (Fin k), ∀ v : Name k, T.card ≤ r →
      2^T.card * (@Finset.filter _ (fun y => Agree T y v) (fun _ => Classical.propDecidable _) H).card = H.card)
    (row : Name k → Prop) (acc : ∀ y ∈ H, row y) (L : Finset (Fin k)) (v : Name k) (d : ℕ)
    (c : Finset (Fin k) → ℝ) (cap : L.card+d ≤ r)
    (thresh : ∀ y, Agree L y v → (row y ↔ 0 < poly d c y)) : ∃ y ∈ H, row (shift b y) := by
  classical
  let P := H.filter (fun y => Agree L y v)
  let N := H.filter (fun y => Agree L (shift b y) v)
  have Ppos : P.Nonempty := by
    have h := unif L v (by omega)
    have hp := Finset.card_pos.mpr Hne
    by_contra z
    have h0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp z)
    change P.card = 0 at h0
    change 2^L.card * P.card = H.card at h
    rw [h0,mul_zero] at h; omega
  by_contra! no
  have ppos : 0 < ∑ y ∈ P, poly d c y := Finset.sum_pos (fun y hy =>
    (thresh y (Finset.mem_filter.mp hy).2).mp (acc y (Finset.mem_filter.mp hy).1)) Ppos
  have nneg : (∑ y ∈ N, poly d c (shift b y)) ≤ 0 := Finset.sum_nonpos (fun y hy =>
    not_lt.mp (fun h => no y (Finset.mem_filter.mp hy).1 ((thresh _ (Finset.mem_filter.mp hy).2).mpr h)))
  have eq : (∑ y ∈ P, poly d c y) = (∑ y ∈ N, poly d c (shift b y)) := by
    unfold poly
    rw [Finset.sum_comm,Finset.sum_comm (s:=N)]
    apply Finset.sum_congr rfl
    intro S hS
    have hSc := (Finset.mem_filter.mp hS).2
    have counts := moment H r unif b v (fun _ => true) L S (by omega)
    have aa := sum_mono P id S (c S)
    have bb := sum_mono N (shift b) S (c S)
    simp only [id_eq,P,N,Finset.filter_filter] at aa bb
    refine aa.trans (Eq.trans ?_ bb.symm)
    convert! congrArg (fun m : ℕ => (m : ℝ) * c S) counts using 1 <;> congr!
  exact (not_lt_of_ge nneg) (ppos.trans_eq eq)

end PEqualNP.Outside.L_lib_1853


theorem PEqualNP.Outside.L_lib_1853 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ a : Nat, 1 ≤ a → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let r := k/(4096*t^2)
  let name := Fin k → Bool
  let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false,true]
  let joined := fun (x y : name) => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
    C.size ≤ 3*k/(2*t) ∧ ∃ p q : Fin (t+2+C.size), ∀ j,
      (C.wires (raw j)).getD p.val false = x j ∧ (C.wires (raw j)).getD q.val false = y j
  let easy := fun (x : name) => ∃ (L : Finset (Fin k)) (v : name) (d : Nat)
      (c : Finset (Fin k) → ℝ), L.card+d ≤ r ∧
      ∀ y : name, (∀ i ∈ L, y i = v i) →
        (joined x y ↔ 0 < ((Finset.univ : Finset (Finset (Fin k))).filter
          (fun S => S.card ≤ d)).sum (fun S => if (∀ i ∈ S, y i = true) then c S else 0))
  2^(k/2-k/a) * ((Finset.univ : Finset name).filter easy).card ≤ 2^k) := by
  intro a ha
  classical
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  obtain ⟨K,hK⟩ := PEqualNP.Outside.L_lib_1853.Space.cylinders a ha
  refine ⟨K,?_⟩
  intro k t hk hlo hhi
  intro r name raw joined easy
  obtain ⟨H,b,h0,_,_,U,acc,hcount⟩ := hK k t hk hlo hhi
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) hcount
  intro x hx
  obtain ⟨L,v,d,c,cap,h⟩ := (Finset.mem_filter.mp hx).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  exact PEqualNP.Outside.L_lib_1853.row_bad H b ⟨_,h0⟩ U (joined x) (acc x) L v d c cap (fun y hy => by
    convert! h y hy using 1
    unfold PEqualNP.Outside.L_lib_1853.poly PEqualNP.Outside.L_lib_1853.Agree
    congr!)
