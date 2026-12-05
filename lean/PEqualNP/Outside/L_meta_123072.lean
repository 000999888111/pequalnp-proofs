import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123072_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def wiresL (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stepW x

def Fan2 (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_ofFn {α : Type} {n : ℕ} (F : Fin n → α) (k : Fin n) (d : α) :
    (List.ofFn F).getD k.val d = F k := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

section Abstract

variable {ι : Type} [DecidableEq ι]

abbrev Wire (ι : Type) := Bool → Option ι → Bool

def inE (u : Wire ι) (v : Bool × ι) : Prop := u v.1 (some v.2) ≠ u v.1 none

def Good (V : Finset (Bool × ι)) (col : Bool × ι → Bool × ι) (u : Wire ι) : Prop :=
  ∀ v ∈ V, ∀ v' ∈ V, inE u v → inE u v' → (v.1 = v'.1 ∨ u false none = u true none) →
    col v = col v'

def nc (V : Finset (Bool × ι)) (col : Bool × ι → Bool × ι) : ℕ := (V.image col).card

def Coarser (col col' : Bool × ι → Bool × ι) : Prop := ∀ x y, col x = col y → col' x = col' y

theorem good_coarse {V : Finset (Bool × ι)} {col col' : Bool × ι → Bool × ι} {u : Wire ι}
    (hc : Coarser col col') (h : Good V col u) : Good V col' u :=
  fun v hv v' hv' h1 h2 h3 => hc _ _ (h v hv v' hv' h1 h2 h3)

theorem good_of_not_inE {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι} {u : Wire ι}
    (h : ∀ v, ¬ inE u v) : Good V col u :=
  fun v _ _ _ h1 _ _ => absurd h1 (h v)

theorem good_congr {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι} {u u' : Wire ι}
    (h1 : ∀ v, inE u' v → inE u v) (h2 : u' false none = u' true none → u false none = u true none)
    (h : Good V col u) : Good V col u' :=
  fun v hv v' hv' e1 e2 e3 => h v hv v' hv' (h1 v e1) (h1 v' e2) (e3.imp id h2)

theorem good_not {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι} {u : Wire ι}
    (h : Good V col u) : Good V col (fun s o => !u s o) := by
  refine good_congr ?_ ?_ h
  · intro v
    simp only [inE]
    intro h h'
    exact h (by rw [h'])
  · cases u false none <;> cases u true none <;> simp

theorem glue (V : Finset (Bool × ι)) (col : Bool × ι → Bool × ι) (S1 S2 : Bool × ι → Prop)
    (h1 : ∀ v ∈ V, ∀ v' ∈ V, S1 v → S1 v' → col v = col v')
    (h2 : ∀ v ∈ V, ∀ v' ∈ V, S2 v → S2 v' → col v = col v') :
    ∃ col', Coarser col col' ∧
      (∀ v ∈ V, ∀ v' ∈ V, (S1 v ∨ S2 v) → (S1 v' ∨ S2 v') → col' v = col' v') ∧
      nc V col ≤ nc V col' + 1 := by
  classical
  by_cases h : ∃ a ∈ V, ∃ b ∈ V, S1 a ∧ S2 b
  · obtain ⟨a, ha, b, hb, hSa, hSb⟩ := h
    refine ⟨fun x => if col x = col b then col a else col x, ?_, ?_, ?_⟩
    · intro x y hxy; simp only [hxy]
    · have key : ∀ v ∈ V, (S1 v ∨ S2 v) → (if col v = col b then col a else col v) = col a := by
        intro v hv hS
        rcases hS with hS | hS
        · rw [h1 v hv a ha hS hSa]; split_ifs <;> rfl
        · rw [if_pos (h2 v hv b hb hS hSb)]
      intro v hv v' hv' hS hS'
      show (if col v = col b then col a else col v) = (if col v' = col b then col a else col v')
      rw [key v hv hS, key v' hv' hS']
    · unfold nc
      have : V.image col ⊆
          insert (col b) (V.image fun x => if col x = col b then col a else col x) := by
        intro c hc
        rw [Finset.mem_image] at hc
        obtain ⟨x, hx, rfl⟩ := hc
        by_cases e : col x = col b
        · rw [e]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_image]; exact ⟨x, hx, by rw [if_neg e]⟩
      exact le_trans (Finset.card_le_card this) (Finset.card_insert_le _ _)
  · refine ⟨col, fun _ _ h => h, ?_, Nat.le_succ _⟩
    intro v hv v' hv' hS hS'
    rcases hS with hS | hS <;> rcases hS' with hS' | hS'
    · exact h1 v hv v' hv' hS hS'
    · exact absurd ⟨v, hv, v', hv', hS, hS'⟩ h
    · exact (absurd ⟨v', hv', v, hv, hS', hS⟩ h)
    · exact h2 v hv v' hv' hS hS'

theorem and_side (a b : Wire ι) (s : Bool) :
    (a s none = true ∧ b s none = true ∧
      ∀ v : Bool × ι, v.1 = s → inE (fun s o => a s o && b s o) v → inE a v ∨ inE b v) ∨
    (∃ c : Wire ι, (c = a ∨ c = b) ∧ (a s none && b s none) = false ∧
      ∀ v : Bool × ι, v.1 = s → inE (fun s o => a s o && b s o) v → inE c v) := by
  by_cases ha : a s none = true
  · by_cases hb : b s none = true
    · refine Or.inl ⟨ha, hb, ?_⟩
      rintro ⟨s', i⟩ rfl
      simp only [inE, ha, hb]
      cases a s' (some i) <;> cases b s' (some i) <;> simp
    · refine Or.inr ⟨b, Or.inr rfl, by simp [hb], ?_⟩
      rintro ⟨s', i⟩ rfl
      simp only [Bool.not_eq_true] at hb
      simp only [inE, hb]
      cases a s' (some i) <;> cases b s' (some i) <;> simp
  · refine Or.inr ⟨a, Or.inl rfl, by simp [ha], ?_⟩
    rintro ⟨s', i⟩ rfl
    simp only [Bool.not_eq_true] at ha
    simp only [inE, ha]
    cases a s' (some i) <;> cases b s' (some i) <;> simp

theorem and_mixed {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι} {a b c g : Wire ι} (s : Bool)
    (ha : Good V col a) (hb : Good V col b) (hc : Good V col c)
    (gs : g s none = true) (gn : g (!s) none = false)
    (es : ∀ v : Bool × ι, v.1 = s → inE g v → inE a v ∨ inE b v)
    (en : ∀ v : Bool × ι, v.1 = (!s) → inE g v → inE c v) :
    ∃ col', Coarser col col' ∧ Good V col' g ∧ nc V col ≤ nc V col' + 1 := by
  obtain ⟨col', hco, hm, hn⟩ := glue V col (fun v => v.1 = s ∧ inE a v) (fun v => v.1 = s ∧ inE b v)
    (fun v hv v' hv' h h' => ha v hv v' hv' h.2 h'.2 (Or.inl (h.1.trans h'.1.symm)))
    (fun v hv v' hv' h h' => hb v hv v' hv' h.2 h'.2 (Or.inl (h.1.trans h'.1.symm)))
  refine ⟨col', hco, ?_, hn⟩
  intro v hv v' hv' h1 h2 h3
  have h3' : v.1 = v'.1 := by
    rcases h3 with h3 | h3
    · exact h3
    · exfalso; cases s <;> simp_all
  by_cases hs : v.1 = s
  · have hs' : v'.1 = s := h3' ▸ hs
    exact hm v hv v' hv' ((es v hs h1).imp (fun h => ⟨hs, h⟩) (fun h => ⟨hs, h⟩))
      ((es v' hs' h2).imp (fun h => ⟨hs', h⟩) (fun h => ⟨hs', h⟩))
  · have hs1 : v.1 = (!s) := by cases s <;> cases hv1 : v.1 <;> simp_all
    have hs' : v'.1 = (!s) := h3' ▸ hs1
    exact hco _ _ (hc v hv v' hv' (en v hs1 h1) (en v' hs' h2) (Or.inl h3'))

theorem and_step {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι} {a b : Wire ι}
    (ha : Good V col a) (hb : Good V col b) :
    ∃ col', Coarser col col' ∧ Good V col' (fun s o => a s o && b s o) ∧
      nc V col ≤ nc V col' + 1 := by
  rcases and_side a b false with ⟨pa, pb, pe⟩ | ⟨c, hc, pg, pe⟩ <;>
    rcases and_side a b true with ⟨qa, qb, qe⟩ | ⟨c', hc', qg, qe⟩
  ·
    obtain ⟨col', hco, hm, hn⟩ := glue V col (inE a) (inE b)
      (fun v hv v' hv' h h' => ha v hv v' hv' h h' (Or.inr (pa.trans qa.symm)))
      (fun v hv v' hv' h h' => hb v hv v' hv' h h' (Or.inr (pb.trans qb.symm)))
    refine ⟨col', hco, ?_, hn⟩
    have e : ∀ v : Bool × ι, inE (fun s o => a s o && b s o) v → inE a v ∨ inE b v := by
      rintro ⟨s, i⟩ h
      cases s
      · exact pe _ rfl h
      · exact qe _ rfl h
    intro v hv v' hv' h1 h2 _
    exact hm v hv v' hv' (e v h1) (e v' h2)
  ·
    have hgc : Good V col c' := by rcases hc' with rfl | rfl <;> assumption
    exact and_mixed false ha hb hgc (by simp [pa, pb]) qg pe qe
  ·
    have hgc : Good V col c := by rcases hc with rfl | rfl <;> assumption
    exact and_mixed true ha hb hgc (by simp [qa, qb]) pg qe pe
  ·
    have hgc : Good V col c := by rcases hc with rfl | rfl <;> assumption
    have hgc' : Good V col c' := by rcases hc' with rfl | rfl <;> assumption
    obtain ⟨col', hco, hm, hn⟩ := glue V col (fun v => v.1 = false ∧ inE c v)
      (fun v => v.1 = true ∧ inE c' v)
      (fun v hv v' hv' h h' => hgc v hv v' hv' h.2 h'.2 (Or.inl (h.1.trans h'.1.symm)))
      (fun v hv v' hv' h h' => hgc' v hv v' hv' h.2 h'.2 (Or.inl (h.1.trans h'.1.symm)))
    refine ⟨col', hco, ?_, hn⟩
    have e : ∀ v : Bool × ι, inE (fun s o => a s o && b s o) v →
        (v.1 = false ∧ inE c v) ∨ (v.1 = true ∧ inE c' v) := by
      rintro ⟨s, i⟩ h
      cases s
      · exact Or.inl ⟨rfl, pe _ rfl h⟩
      · exact Or.inr ⟨rfl, qe _ rfl h⟩
    intro v hv v' hv' h1 h2 _
    exact hm v hv v' hv' (e v h1) (e v' h2)

theorem or_step {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι} {a b : Wire ι}
    (ha : Good V col a) (hb : Good V col b) :
    ∃ col', Coarser col col' ∧ Good V col' (fun s o => a s o || b s o) ∧
      nc V col ≤ nc V col' + 1 := by
  obtain ⟨col', hco, hg, hn⟩ := and_step (good_not ha) (good_not hb)
  refine ⟨col', hco, ?_, hn⟩
  have e : (fun s o => !(!a s o && !b s o)) = fun s o => a s o || b s o := by
    funext s o; cases a s o <;> cases b s o <;> rfl
  rw [← e]; exact good_not hg

def wf (w : Bool → Option ι → List Bool) (k : ℕ) : Wire ι := fun s o => (w s o).getD k false

def newW (w : Bool → Option ι → List Bool) (g : Gate) : Wire ι :=
  fun s o => g.op.eval (g.inputs.map fun i => (w s o).getD i false)

def Inv (V : Finset (Bool × ι)) (col : Bool × ι → Bool × ι) (w : Bool → Option ι → List Bool) :
    Prop := ∀ k, Good V col (wf w k)

def isBin : Gate → Bool
  | ⟨.and, [i, j]⟩ => i != j
  | ⟨.or, [i, j]⟩ => i != j
  | _ => false

theorem gate_cases (w : Bool → Option ι → List Bool) (g : Gate) (hg : Fan2 g) :
    (isBin g = false ∧ ((∃ c, ∀ s o, newW w g s o = c) ∨ (∃ i, newW w g = wf w i) ∨
      ∃ i, newW w g = fun s o => !wf w i s o)) ∨
    (isBin g = true ∧ ∃ i j,
      (g = ⟨GateOp.and, [i, j]⟩ ∧ newW w g = fun s o => wf w i s o && wf w j s o) ∨
      (g = ⟨GateOp.or, [i, j]⟩ ∧ newW w g = fun s o => wf w i s o || wf w j s o)) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨true, fun s o => rfl⟩⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨i, by funext s o; simp [newW, wf, GateOp.eval]⟩)⟩
    · by_cases hij : i = j
      · subst hij
        exact Or.inl ⟨by simp [isBin], Or.inr (Or.inl ⟨i, by funext s o; simp [newW, wf, GateOp.eval]⟩)⟩
      · exact Or.inr ⟨by simp [isBin, hij], i, j, Or.inl ⟨rfl, by funext s o; simp [newW, wf, GateOp.eval]⟩⟩
    · simp at hlen
  · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨false, fun s o => rfl⟩⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨i, by funext s o; simp [newW, wf, GateOp.eval]⟩)⟩
    · by_cases hij : i = j
      · subst hij
        exact Or.inl ⟨by simp [isBin], Or.inr (Or.inl ⟨i, by funext s o; simp [newW, wf, GateOp.eval]⟩)⟩
      · exact Or.inr ⟨by simp [isBin, hij], i, j, Or.inr ⟨rfl, by funext s o; simp [newW, wf, GateOp.eval]⟩⟩
    · simp at hlen
  · rcases ins with _ | ⟨i, l⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨true, fun s o => rfl⟩⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨i, by funext s o; simp [newW, wf, GateOp.eval]⟩)⟩

theorem good_new_nonbin {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι}
    {w : Bool → Option ι → List Bool} {g : Gate} (hg : Fan2 g) (hb : isBin g = false)
    (hI : Inv V col w) : Good V col (newW w g) := by
  rcases gate_cases w g hg with ⟨-, ⟨c, hc⟩ | ⟨i, hi⟩ | ⟨i, hi⟩⟩ | ⟨hb', -⟩
  · exact good_of_not_inE (fun v => by simp [inE, hc])
  · rw [hi]; exact hI i
  · rw [hi]; exact good_not (hI i)
  · rw [hb] at hb'; cases hb'

theorem bin_step {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι}
    {w : Bool → Option ι → List Bool} {g : Gate} (hg : Fan2 g) (hI : Inv V col w) :
    ∃ col', Coarser col col' ∧ Good V col' (newW w g) ∧ nc V col ≤ nc V col' + 1 := by
  rcases gate_cases w g hg with ⟨hb, -⟩ | ⟨-, i, j, ⟨-, h⟩ | ⟨-, h⟩⟩
  · exact ⟨col, fun _ _ h => h, good_new_nonbin hg hb hI, Nat.le_succ _⟩
  · rw [h]; exact and_step (hI i) (hI j)
  · rw [h]; exact or_step (hI i) (hI j)

theorem inv_step {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι}
    {w : Bool → Option ι → List Bool} {g : Gate} {L : ℕ} (hlen : ∀ s o, (w s o).length = L)
    (hI : Inv V col w) (hnew : Good V col (newW w g)) :
    Inv V col (fun s o => stepW (w s o) g) := by
  intro k
  rcases lt_trichotomy k L with h | h | h
  · have : wf (fun s o => stepW (w s o) g) k = wf w k := by
      funext s o
      exact List.getD_append _ _ _ _ (by rw [hlen]; exact h)
    rw [this]; exact hI k
  · have : wf (fun s o => stepW (w s o) g) k = newW w g := by
      funext s o
      simp only [wf, stepW, newW]
      rw [List.getD_append_right _ _ _ _ (by rw [hlen, h]), hlen, h]; simp
    rw [this]; exact hnew
  · apply good_of_not_inE
    intro v
    have : ∀ o, wf (fun s o => stepW (w s o) g) k v.1 o = false := fun o =>
      List.getD_eq_default _ _ (by simp [stepW, hlen]; omega)
    simp [inE, this]

def cost (F : Finset ℕ) : ℕ → List Gate → ℕ
  | _, [] => 0
  | L, g :: gs => (if isBin g = true ∧ L ∉ F then 1 else 0) + cost F (L + 1) gs

theorem acct (V : Finset (Bool × ι)) (F : Finset ℕ) : ∀ (gs : List Gate) (L : ℕ)
    (w : Bool → Option ι → List Bool) (col : Bool × ι → Bool × ι),
    (∀ s o, (w s o).length = L) → (∀ g ∈ gs, Fan2 g) → Inv V col w →
    (∀ t (ht : t < gs.length), L + t ∈ F → ∀ col',
      Inv V col' (fun s o => wiresL (gs.take t) (w s o)) →
      Good V col' (newW (fun s o => wiresL (gs.take t) (w s o)) gs[t])) →
    ∃ col', Coarser col col' ∧ Inv V col' (fun s o => wiresL gs (w s o)) ∧
      nc V col ≤ nc V col' + cost F L gs
  | [], L, w, col, _, _, hI, _ => ⟨col, fun _ _ h => h, hI, Nat.le_refl _⟩
  | g :: gs, L, w, col, hlen, hfan, hI, hz => by
    have hg : Fan2 g := hfan g List.mem_cons_self
    have h1 : ∃ col1, Coarser col col1 ∧ Good V col1 (newW w g) ∧
        nc V col ≤ nc V col1 + (if isBin g = true ∧ L ∉ F then 1 else 0) := by
      by_cases hF : L ∈ F
      · exact ⟨col, fun _ _ h => h, hz 0 (by simp) hF col hI, by simp⟩
      · by_cases hb : isBin g = true
        · obtain ⟨col1, a, b, c⟩ := bin_step hg hI
          exact ⟨col1, a, b, by simpa [hb, hF] using c⟩
        · exact ⟨col, fun _ _ h => h, good_new_nonbin hg (by simpa using hb) hI, by simp⟩
    obtain ⟨col1, hco1, hnew, hn1⟩ := h1
    have hI1 : Inv V col1 (fun s o => stepW (w s o) g) :=
      inv_step hlen (fun k => good_coarse hco1 (hI k)) hnew
    obtain ⟨col2, hco2, hI2, hn2⟩ := acct V F gs (L + 1) (fun s o => stepW (w s o) g) col1
      (fun s o => by simp [stepW, hlen]) (fun g' h' => hfan g' (List.mem_cons_of_mem _ h')) hI1
      (fun t ht hF col' hI' => by
        have := hz (t + 1) (by simpa using ht) (by rwa [show L + (t + 1) = L + 1 + t by omega]) col' hI'
        exact this)
    refine ⟨col2, fun x y h => hco2 _ _ (hco1 _ _ h), hI2, ?_⟩
    simp only [cost]
    omega

theorem cost_le (F : Finset ℕ) : ∀ (gs : List Gate) (L : ℕ),
    cost F L gs + (F.filter fun t => L ≤ t ∧ t < L + gs.length).card ≤ gs.length
  | [], L => by
    have : (F.filter fun t => L ≤ t ∧ t < L + ([] : List Gate).length) = ∅ := by
      ext t; simp
    simp [cost, this]
  | g :: gs, L => by
    have ih := cost_le F gs (L + 1)
    have hsub : (F.filter fun t => L ≤ t ∧ t < L + (g :: gs).length) ⊆
        (if L ∈ F then {L} else ∅) ∪ (F.filter fun t => L + 1 ≤ t ∧ t < L + 1 + gs.length) := by
      intro t ht
      simp only [Finset.mem_filter, List.length_cons] at ht
      by_cases e : t = L
      · subst e; simp [ht.1]
      · apply Finset.mem_union_right
        simp only [Finset.mem_filter]; exact ⟨ht.1, by omega, by omega⟩
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    simp only [cost]
    have e : (g :: gs).length = gs.length + 1 := rfl
    by_cases hF : L ∈ F
    · rw [if_pos hF, Finset.card_singleton] at hc
      rw [if_neg (fun h => h.2 hF)]
      omega
    · rw [if_neg hF, Finset.card_empty] at hc
      split_ifs <;> omega

theorem cost_le_countP (F : Finset ℕ) : ∀ (gs : List Gate) (L : ℕ),
    cost F L gs ≤ gs.countP isBin
  | [], _ => by simp [cost]
  | g :: gs, L => by
    have ih := cost_le_countP F gs (L + 1)
    simp only [cost, List.countP_cons]
    split_ifs <;> simp_all <;> omega

end Abstract

section Concrete

variable {n : ℕ}

def base (p q : Fin n → Bool) : Bool → Fin n → Bool
  | false => p
  | true => q

def pt (p q : Fin n → Bool) (s : Bool) : Option (Fin n) → Fin n → Bool
  | none => base p q s
  | some i => Function.update (base p q s) i (!base p q s i)

def W0 (p q : Fin n → Bool) : Bool → Option (Fin n) → List Bool := fun s o => List.ofFn (pt p q s o)

def V0 (A B : Finset (Fin n)) : Finset (Bool × Fin n) :=
  A.image (Prod.mk false) ∪ B.image (Prod.mk true)

theorem mem_V0 {A B : Finset (Fin n)} {v : Bool × Fin n} :
    v ∈ V0 A B ↔ (v.1 = false ∧ v.2 ∈ A) ∨ (v.1 = true ∧ v.2 ∈ B) := by
  obtain ⟨s, i⟩ := v
  simp only [V0, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro (⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, ha⟩
    · exact Or.inr ⟨rfl, ha⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨i, h, rfl, rfl⟩
    · exact Or.inr ⟨i, h, rfl, rfl⟩

def col0 (p q : Fin n → Bool) (v : Bool × Fin n) : Bool × Fin n :=
  (if p v.2 = q v.2 then false else v.1, v.2)

def J (p q : Fin n → Bool) (A B : Finset (Fin n)) : Finset (Fin n) :=
  (A ∩ B).filter fun i => p i = q i

theorem nc_col0 (p q : Fin n → Bool) (A B : Finset (Fin n)) :
    A.card + B.card ≤ (J p q A B).card + nc (V0 A B) (col0 p q) := by
  have hsub : (A ∪ B.filter fun i => p i = q i).image (Prod.mk false) ∪
      (B.filter fun i => ¬ p i = q i).image (Prod.mk true) ⊆ (V0 A B).image (col0 p q) := by
    intro x hx
    rw [Finset.mem_image]
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [Finset.mem_union, Finset.mem_filter] at hi
      rcases hi with hi | ⟨hi, e⟩
      · exact ⟨(false, i), mem_V0.2 (Or.inl ⟨rfl, hi⟩), by simp [col0]⟩
      · exact ⟨(true, i), mem_V0.2 (Or.inr ⟨rfl, hi⟩), by simp [col0, e]⟩
    · rw [Finset.mem_filter] at hi
      exact ⟨(true, i), mem_V0.2 (Or.inr ⟨rfl, hi.1⟩), by simp [col0, hi.2]⟩
  have hdis : Disjoint ((A ∪ B.filter fun i => p i = q i).image (Prod.mk false))
      ((B.filter fun i => ¬ p i = q i).image (Prod.mk true)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨i, -, rfl⟩ := h1
    obtain ⟨j, -, h⟩ := h2
    cases h
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hc
  have h1 := Finset.card_union_add_card_inter A (B.filter fun i => p i = q i)
  have h2 : A ∩ (B.filter fun i => p i = q i) = J p q A B := by
    ext i; simp only [J, Finset.mem_inter, Finset.mem_filter]; tauto
  have h3 := Finset.card_filter_add_card_filter_not (s := B) (fun i => p i = q i)
  rw [h2] at h1
  unfold nc
  omega

theorem inv0 (p q : Fin n → Bool) (A B : Finset (Fin n)) : Inv (V0 A B) (col0 p q) (W0 p q) := by
  intro k
  by_cases hk : k < n
  · have e : ∀ s o, wf (W0 p q) k s o = pt p q s o ⟨k, hk⟩ := fun s o =>
      getD_ofFn (pt p q s o) ⟨k, hk⟩ false
    have key : ∀ v : Bool × Fin n, inE (wf (W0 p q) k) v → v.2 = ⟨k, hk⟩ := by
      intro v h
      unfold inE at h
      rw [e, e] at h
      by_contra hne
      exact h (Function.update_of_ne (Ne.symm hne) _ _)
    intro v _ v' _ h1 h2 h3
    obtain ⟨s, i⟩ := v
    obtain ⟨s', i'⟩ := v'
    have k1 : i = ⟨k, hk⟩ := key _ h1
    have k2 : i' = ⟨k, hk⟩ := key _ h2
    subst k1 k2
    rcases h3 with h3 | h3
    · simp only at h3; subst h3; rfl
    · rw [e, e] at h3
      have h4 : p ⟨k, hk⟩ = q ⟨k, hk⟩ := h3
      simp [col0, h4]
  · apply good_of_not_inE
    intro v
    have : ∀ o, wf (W0 p q) k v.1 o = false := fun o =>
      List.getD_eq_default _ _ (by simp [W0]; omega)
    simp [inE, this]

theorem inE_out (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q) :
    ∀ v ∈ V0 A B, inE (fun s o => f (pt p q s o)) v := by
  rintro ⟨s, i⟩ hv
  rcases mem_V0.1 hv with ⟨h, hi⟩ | ⟨h, hi⟩
  · simp only at h hi; subst h; exact hA i hi
  · simp only at h hi; subst h; exact hB i hi

theorem nc_end (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (col : Bool × Fin n → Bool × Fin n) (hG : Good (V0 A B) col (fun s o => f (pt p q s o))) :
    nc (V0 A B) col ≤ (if f p = f q then 1 else 2) := by
  have hin := inE_out f p q A B hA hB
  unfold nc
  split_ifs with h
  · rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_image] at ha hb
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨v', hv', rfl⟩ := hb
    exact hG v hv v' hv' (hin v hv) (hin v' hv') (Or.inr h)
  · have side : ∀ (s : Bool) (S : Finset (Fin n)), (S.image (Prod.mk s)) ⊆ V0 A B →
        ((S.image (Prod.mk s)).image col).card ≤ 1 := by
      intro s S hS
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_image] at ha hb
      obtain ⟨v, hv, rfl⟩ := ha
      obtain ⟨v', hv', rfl⟩ := hb
      have e1 : v.1 = s := by
        rw [Finset.mem_image] at hv; obtain ⟨i, -, rfl⟩ := hv; rfl
      have e2 : v'.1 = s := by
        rw [Finset.mem_image] at hv'; obtain ⟨i, -, rfl⟩ := hv'; rfl
      exact hG v (hS hv) v' (hS hv') (hin v (hS hv)) (hin v' (hS hv')) (Or.inl (e1.trans e2.symm))
    have h1 := side false A Finset.subset_union_left
    have h2 := side true B Finset.subset_union_right
    have h3 : ((V0 A B).image col).card ≤ ((A.image (Prod.mk false)).image col).card +
        ((B.image (Prod.mk true)).image col).card := by
      unfold V0; rw [Finset.image_union]; exact Finset.card_union_le _ _
    omega

theorem two_point_core (p q : Fin n → Bool) (A B : Finset (Fin n))
    (C : Circuit) (hC : FanInTwo C) (F : Finset ℕ)
    (hz : ∀ t (ht : t < C.gates.length), n + t ∈ F → ∀ col',
      Inv (V0 A B) col' (fun s o => wiresL (C.gates.take t) (W0 p q s o)) →
      Good (V0 A B) col' (newW (fun s o => wiresL (C.gates.take t) (W0 p q s o)) C.gates[t])) :
    ∃ col', Inv (V0 A B) col' (fun s o => wiresL C.gates (W0 p q s o)) ∧
      A.card + B.card ≤ (J p q A B).card + nc (V0 A B) col' + cost F n C.gates := by
  obtain ⟨col', -, hI, hn⟩ := acct (V0 A B) F C.gates n (W0 p q) (col0 p q) (by simp [W0]) hC
    (inv0 p q A B) hz
  have h2 := nc_col0 p q A B
  exact ⟨col', hI, by omega⟩

theorem two_point_core_extra (p q : Fin n → Bool) (A B : Finset (Fin n))
    (C : Circuit) (hC : FanInTwo C) (F : Finset ℕ)
    (hF : ∀ t ∈ F, n ≤ t ∧ t < n + C.gates.length)
    (hz : ∀ t (ht : t < C.gates.length), n + t ∈ F → ∀ col',
      Inv (V0 A B) col' (fun s o => wiresL (C.gates.take t) (W0 p q s o)) →
      Good (V0 A B) col' (newW (fun s o => wiresL (C.gates.take t) (W0 p q s o)) C.gates[t])) :
    ∃ col', Inv (V0 A B) col' (fun s o => wiresL C.gates (W0 p q s o)) ∧
      A.card + B.card + F.card ≤ (J p q A B).card + nc (V0 A B) col' + C.gates.length := by
  obtain ⟨col', hI, h1⟩ := two_point_core p q A B C hC F hz
  have h2 := cost_le F C.gates n
  rw [Finset.filter_true_of_mem hF] at h2
  exact ⟨col', hI, by omega⟩

theorem wf_out (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (C : Circuit)
    (hf : ∀ x, C.eval (List.ofFn x) = f x) :
    wf (fun s o => wiresL C.gates (W0 p q s o)) C.output = fun s o => f (pt p q s o) := by
  funext s o; rw [← hf]; rfl

theorem two_point_cost (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (C : Circuit) (hC : FanInTwo C) (hf : ∀ x, C.eval (List.ofFn x) = f x) (F : Finset ℕ)
    (hz : ∀ t (ht : t < C.gates.length), n + t ∈ F → ∀ col',
      Inv (V0 A B) col' (fun s o => wiresL (C.gates.take t) (W0 p q s o)) →
      Good (V0 A B) col' (newW (fun s o => wiresL (C.gates.take t) (W0 p q s o)) C.gates[t])) :
    A.card + B.card ≤ (J p q A B).card + (if f p = f q then 1 else 2) + cost F n C.gates := by
  obtain ⟨col', hI, hn⟩ := two_point_core p q A B C hC F hz
  have h1 := nc_end f p q A B hA hB col' (wf_out f p q C hf ▸ hI C.output)
  omega

theorem two_point_extra (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (C : Circuit) (hC : FanInTwo C) (hf : ∀ x, C.eval (List.ofFn x) = f x) (F : Finset ℕ)
    (hF : ∀ t ∈ F, n ≤ t ∧ t < n + C.gates.length)
    (hz : ∀ t (ht : t < C.gates.length), n + t ∈ F → ∀ col',
      Inv (V0 A B) col' (fun s o => wiresL (C.gates.take t) (W0 p q s o)) →
      Good (V0 A B) col' (newW (fun s o => wiresL (C.gates.take t) (W0 p q s o)) C.gates[t])) :
    A.card + B.card + F.card ≤ (J p q A B).card + (if f p = f q then 1 else 2) + C.size := by
  obtain ⟨col', hI, hn⟩ := two_point_core_extra p q A B C hC F hF hz
  have h1 := nc_end f p q A B hA hB col' (wf_out f p q C hf ▸ hI C.output)
  unfold Circuit.size
  omega

theorem two_point_bin (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (C : Circuit) (hC : FanInTwo C) (hf : ∀ x, C.eval (List.ofFn x) = f x) :
    A.card + B.card ≤ (J p q A B).card + (if f p = f q then 1 else 2) + C.gates.countP isBin := by
  have h1 := two_point_cost f p q A B hA hB C hC hf ∅ (fun t _ h => by simp at h)
  have h2 := cost_le_countP ∅ C.gates n
  omega

theorem two_point (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (t : ℕ) (h : HasCircuitSize n f t) :
    A.card + B.card ≤ (J p q A B).card + (if f p = f q then 1 else 2) + t := by
  obtain ⟨C, hC, hs, hf⟩ := h
  have h1 := two_point_bin f p q A B hA hB C hC hf
  have h2 : C.gates.countP isBin ≤ C.gates.length := List.countP_le_length
  unfold Circuit.size at hs
  omega

theorem all_mono (fx fy : ℕ → Bool) (h : ∀ k, fx k = true → fy k = true) : ∀ l : List ℕ,
    (l.map fx).all id = true → (l.map fy).all id = true
  | [] => id
  | a :: l => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, id]
    exact fun h' => ⟨h a h'.1, all_mono fx fy h l h'.2⟩

theorem any_mono (fx fy : ℕ → Bool) (h : ∀ k, fx k = true → fy k = true) : ∀ l : List ℕ,
    (l.map fx).any id = true → (l.map fy).any id = true
  | [] => id
  | a :: l => by
    simp only [List.map_cons, List.any_cons, Bool.or_eq_true, id]
    exact fun h' => h'.imp (h a) (any_mono fx fy h l)

theorem mono_wires : ∀ (gs : List Gate) (x y : List Bool), x.length = y.length →
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    (∀ k, x.getD k false = true → y.getD k false = true) →
    ∀ k, (wiresL gs x).getD k false = true → (wiresL gs y).getD k false = true
  | [], _, _, _, _, h => h
  | g :: gs, x, y, hlen, hop, h => by
    apply mono_wires gs (stepW x g) (stepW y g) (by simp [stepW, hlen])
      (fun g' h' => hop g' (List.mem_cons_of_mem _ h'))
    intro k
    simp only [stepW]
    rcases lt_trichotomy k x.length with hk | hk | hk
    · rw [List.getD_append _ _ _ _ hk, List.getD_append _ _ _ _ (hlen ▸ hk)]; exact h k
    · rw [List.getD_append_right _ _ _ _ (le_of_eq hk.symm),
        List.getD_append_right _ _ _ _ (le_of_eq (hlen ▸ hk.symm))]
      simp only [hk, ← hlen, Nat.sub_self, List.getD_cons_zero]
      rcases hop g List.mem_cons_self with e | e
      · rw [e]; exact all_mono _ _ h g.inputs
      · rw [e]; exact any_mono _ _ h g.inputs
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp

theorem exists_not (C : Circuit) (hC : FanInTwo C) (x y : Fin n → Bool)
    (hxy : ∀ i, x i = true → y i = true) (hx : C.eval (List.ofFn x) = true)
    (hy : C.eval (List.ofFn y) = false) :
    ∃ t, ∃ ht : t < C.gates.length, C.gates[t].op = GateOp.not := by
  by_contra hno
  have hop : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hg
    have h1 := (hC _ hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with a | a | a
    · exact Or.inl a
    · exact Or.inr a
    · exact absurd ⟨t, ht, a⟩ hno
  have := mono_wires C.gates (List.ofFn x) (List.ofFn y) (by simp) hop (by
    intro k
    by_cases hk : k < n
    · rw [getD_ofFn x ⟨k, hk⟩ false, getD_ofFn y ⟨k, hk⟩ false]; exact hxy _
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp) C.output hx
  have hy' : (wiresL C.gates (List.ofFn y)).getD C.output false = false := hy
  rw [hy'] at this; cases this

theorem isBin_not {g : Gate} (h : g.op = GateOp.not) : isBin g = false := by
  obtain ⟨op, ins⟩ := g
  simp only at h
  subst h
  rfl

theorem two_point_nonmono (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (x y : Fin n → Bool) (hxy : ∀ i, x i = true → y i = true) (hx : f x = true)
    (hy : f y = false) (t : ℕ) (h : HasCircuitSize n f t) :
    A.card + B.card + 1 ≤ (J p q A B).card + (if f p = f q then 1 else 2) + t := by
  obtain ⟨C, hC, hs, hf⟩ := h
  obtain ⟨t0, ht0, hnot⟩ := exists_not C hC x y hxy (by rw [hf, hx]) (by rw [hf, hy])
  have h1 := two_point_extra f p q A B hA hB C hC hf {n + t0}
    (fun t ht => by rw [Finset.mem_singleton] at ht; omega)
    (fun t ht hF col' hI => by
      rw [Finset.mem_singleton] at hF
      have e : t = t0 := by omega
      subst e
      exact good_new_nonbin (hC _ (List.getElem_mem _)) (isBin_not hnot) hI)
  rw [Finset.card_singleton] at h1
  omega

end Concrete

theorem wiresL_length : ∀ (gs : List Gate) (x : List Bool),
    (wiresL gs x).length = x.length + gs.length
  | [], x => by simp [wiresL]
  | g :: gs, x => by
    have := wiresL_length gs (stepW x g)
    simp only [wiresL, List.foldl_cons] at this ⊢
    rw [this]; simp [stepW]; omega

theorem wiresL_append (gs gs' : List Gate) (x : List Bool) :
    wiresL (gs ++ gs') x = wiresL gs' (wiresL gs x) := by
  simp [wiresL, List.foldl_append]

theorem wiresL_getD_lt : ∀ (gs : List Gate) (x : List Bool) (j : ℕ), j < x.length →
    (wiresL gs x).getD j false = x.getD j false
  | [], x, j, _ => rfl
  | g :: gs, x, j, hj => by
    have := wiresL_getD_lt gs (stepW x g) j (by simp [stepW]; omega)
    simp only [wiresL, List.foldl_cons] at this ⊢
    rw [this]; simp only [stepW]; exact List.getD_append _ _ _ _ hj

theorem stepW_last (w : List Bool) (g : Gate) :
    (stepW w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  unfold stepW
  rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp

theorem getD_gate' (g1 : List Gate) (g : Gate) (g2 : List Gate) (x : List Bool) :
    (wiresL (g1 ++ g :: g2) x).getD (x.length + g1.length) false =
      g.op.eval (g.inputs.map fun i => (wiresL g1 x).getD i false) := by
  rw [wiresL_append]
  show (wiresL g2 (stepW (wiresL g1 x) g)).getD _ _ = _
  rw [wiresL_getD_lt _ _ _ (by simp [stepW, wiresL_length]), ← wiresL_length g1 x, stepW_last]

theorem getD_gate (gs : List Gate) (x : List Bool) (t : ℕ) (ht : t < gs.length) :
    (wiresL gs x).getD (x.length + t) false =
      gs[t].op.eval (gs[t].inputs.map fun i => (wiresL (gs.take t) x).getD i false) := by
  have e : gs.take t ++ gs[t] :: gs.drop (t + 1) = gs := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have h := getD_gate' (gs.take t) gs[t] (gs.drop (t + 1)) x
  rw [e, List.length_take, min_eq_left (le_of_lt ht)] at h
  exact h

theorem take_getD (gs : List Gate) (x : List Bool) (t k : ℕ) (hk : k < x.length + t)
    (ht : t ≤ gs.length) :
    (wiresL (gs.take t) x).getD k false = (wiresL gs x).getD k false := by
  have h := wiresL_append (gs.take t) (gs.drop t) x
  rw [List.take_append_drop] at h
  rw [h, wiresL_getD_lt (gs.drop t) _ _ (by rw [wiresL_length, List.length_take, min_eq_left ht]; exact hk)]

def reads (g : Gate) (a : ℕ) : Prop :=
  match g.op with
  | .not => g.inputs.head? = some a
  | _ => a ∈ g.inputs

theorem eval_congr_reads (D : Set ℕ) (g : Gate) (w w' : List Bool)
    (hag : ∀ j, j ∉ D → w.getD j false = w'.getD j false) (hr : ∀ a ∈ D, ¬ reads g a) :
    g.op.eval (g.inputs.map fun i => w.getD i false) =
      g.op.eval (g.inputs.map fun i => w'.getD i false) := by
  obtain ⟨op, ins⟩ := g
  have gen : (∀ a ∈ D, a ∉ ins) →
      (ins.map fun i => w.getD i false) = (ins.map fun i => w'.getD i false) := by
    intro h
    apply List.map_congr_left
    intro i hi
    exact hag i (fun hD => h i hD hi)
  cases op with
  | not =>
    cases ins with
    | nil => rfl
    | cons a l =>
      have : a ∉ D := fun hD => hr a hD (by simp [reads])
      simp only [GateOp.eval, List.map_cons, List.headD_cons, hag a this]
  | and => rw [gen (fun a ha => by simpa [reads] using hr a ha)]
  | or => rw [gen (fun a ha => by simpa [reads] using hr a ha)]
  | mod m => rw [gen (fun a ha => by simpa [reads] using hr a ha)]
  | maj => rw [gen (fun a ha => by simpa [reads] using hr a ha)]

theorem indep3 (D : Set ℕ) : ∀ (gs : List Gate) (w w' : List Bool), w.length = w'.length →
    (∀ j, j ∉ D → w.getD j false = w'.getD j false) →
    (∀ p (hp : p < gs.length), (∀ a ∈ D, ¬ reads gs[p] a) ∨ w.length + p ∈ D ∨
      (wiresL gs w).getD (w.length + p) false = (wiresL gs w').getD (w.length + p) false) →
    ∀ j, j ∉ D → (wiresL gs w).getD j false = (wiresL gs w').getD j false
  | [], _, _, _, hag, _ => hag
  | g :: gs, w, w', hlen, hag, hr => by
    have e : ∀ v : List Bool, wiresL (g :: gs) v = wiresL gs (stepW v g) := fun _ => rfl
    rw [e, e]
    apply indep3 D gs (stepW w g) (stepW w' g)
    · simp [stepW, hlen]
    · intro j hj
      rcases lt_trichotomy j w.length with h | h | h
      · simp only [stepW]
        rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (hlen ▸ h)]; exact hag j hj
      · subst h
        rcases hr 0 (by simp) with h0 | h0 | h0
        · rw [stepW_last, hlen, stepW_last]
          exact eval_congr_reads D g w w' hag h0
        · exact absurd h0 hj
        · have e1 := wiresL_getD_lt gs (stepW w g) w.length (by simp [stepW])
          have e2 := wiresL_getD_lt gs (stepW w' g) w.length (by simp [stepW, hlen])
          rw [Nat.add_zero, e, e, e1, e2] at h0
          exact h0
      · simp only [stepW]
        rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    · intro p hp
      have := hr (p + 1) (by simpa using hp)
      simp only [List.getElem_cons_succ] at this
      have e2 : (stepW w g).length + p = w.length + (p + 1) := by simp [stepW]; omega
      rw [e2]; exact this

theorem eval_indep {n : ℕ} (C : Circuit) (D : Set ℕ) (z z' : Fin n → Bool)
    (hz : ∀ j : Fin n, j.val ∉ D → z j = z' j) (ho : C.output ∉ D)
    (hr : ∀ t (ht : t < C.gates.length), (∀ a ∈ D, ¬ reads C.gates[t] a) ∨ n + t ∈ D ∨
      (wiresL C.gates (List.ofFn z)).getD (n + t) false =
        (wiresL C.gates (List.ofFn z')).getD (n + t) false) :
    C.eval (List.ofFn z) = C.eval (List.ofFn z') := by
  show (wiresL C.gates (List.ofFn z)).getD C.output false =
    (wiresL C.gates (List.ofFn z')).getD C.output false
  apply indep3 D C.gates _ _ (by simp) ?_ ?_ _ ho
  · intro j hj
    by_cases h : j < n
    · rw [getD_ofFn z ⟨j, h⟩, getD_ofFn z' ⟨j, h⟩]; exact hz ⟨j, h⟩ hj
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  · intro t ht
    simp only [List.length_ofFn]
    exact hr t ht

theorem output_input {n : ℕ} (C : Circuit) (i : Fin n) (ho : C.output = i.val) (x : Fin n → Bool) :
    C.eval (List.ofFn x) = x i := by
  show (wiresL C.gates (List.ofFn x)).getD C.output false = _
  rw [ho, wiresL_getD_lt _ _ _ (by simp), getD_ofFn]

theorem ctrl (g : Gate) (d : ℕ) (hg : Fan2 g) (hr : reads g d) :
    ∃ c b : Bool, ∀ w : List Bool, w.getD d false = c →
      g.op.eval (g.inputs.map fun i => w.getD i false) = b := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, -⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · refine ⟨false, false, fun w hw => ?_⟩
    simp only [GateOp.eval]
    rw [List.all_eq_false]
    exact ⟨w.getD d false, List.mem_map.2 ⟨d, hr, rfl⟩, by rw [hw]; simp⟩
  · refine ⟨true, true, fun w hw => ?_⟩
    simp only [GateOp.eval]
    rw [List.any_eq_true]
    exact ⟨w.getD d false, List.mem_map.2 ⟨d, hr, rfl⟩, by rw [hw]; rfl⟩
  · rcases ins with _ | ⟨a, l⟩
    · simp [reads] at hr
    · have : a = d := by simpa [reads] using hr
      subst this
      exact ⟨false, true, fun w hw => by
        show (!(w.getD a false)) = true
        rw [hw]; rfl⟩

section Abstract

variable {ι : Type} [DecidableEq ι]

theorem good_dead {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι} {a b g : Wire ι}
    (he : ∀ v, inE g v → ¬ inE a v → inE b v ∧ g v.1 none = b v.1 none)
    (hd : ∀ v ∈ V, ¬ inE a v) (hb : Good V col b) : Good V col g := by
  intro v hv v' hv' h1 h2 h3
  obtain ⟨e1, c1⟩ := he v h1 (hd v hv)
  obtain ⟨e2, c2⟩ := he v' h2 (hd v' hv')
  rcases h3 with h3 | h3
  · exact hb v hv v' hv' e1 e2 (Or.inl h3)
  · obtain ⟨s, i⟩ := v
    obtain ⟨s', i'⟩ := v'
    cases s <;> cases s'
    · exact hb _ hv _ hv' e1 e2 (Or.inl rfl)
    · have c1' : g false none = b false none := c1
      have c2' : g true none = b true none := c2
      exact hb _ hv _ hv' e1 e2 (Or.inr (by rw [← c1', ← c2']; exact h3))
    · have c1' : g true none = b true none := c1
      have c2' : g false none = b false none := c2
      exact hb _ hv _ hv' e1 e2 (Or.inr (by rw [← c1', ← c2']; exact h3))
    · exact hb _ hv _ hv' e1 e2 (Or.inl rfl)

theorem bAnd : ∀ a0 a1 b0 b1 : Bool, (a1 && b1) ≠ (a0 && b0) → ¬ (a1 ≠ a0) →
    b1 ≠ b0 ∧ (a0 && b0) = b0 := by decide

theorem bAnd' : ∀ a0 a1 b0 b1 : Bool, (b1 && a1) ≠ (b0 && a0) → ¬ (a1 ≠ a0) →
    b1 ≠ b0 ∧ (b0 && a0) = b0 := by decide

theorem bOr : ∀ a0 a1 b0 b1 : Bool, (a1 || b1) ≠ (a0 || b0) → ¬ (a1 ≠ a0) →
    b1 ≠ b0 ∧ (a0 || b0) = b0 := by decide

theorem bOr' : ∀ a0 a1 b0 b1 : Bool, (b1 || a1) ≠ (b0 || a0) → ¬ (a1 ≠ a0) →
    b1 ≠ b0 ∧ (b0 || a0) = b0 := by decide

def Joint (V : Finset (Bool × ι)) (u : Wire ι) : Prop :=
  u false none = u true none ∧ ∃ v ∈ V, ∃ v' ∈ V, v.1 ≠ v'.1 ∧ inE u v ∧ inE u v'

def Flat (V : Finset (Bool × ι)) (a : Wire ι) : Prop :=
  ∀ v ∈ V, ∀ v' ∈ V, v.1 = v'.1 → a v.1 (some v.2) = a v'.1 (some v'.2)

theorem good_flat {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι} {a b g : Wire ι}
    (he : ∀ v, inE g v → inE a v ∨ inE b v) (ha : Good V col a) (hb : Good V col b)
    (hflat : Flat V a) (hnj : ¬ Joint V g) : Good V col g := by
  intro v hv v' hv' h1 h2 h3
  by_cases hs : v.1 = v'.1
  · have tr : inE a v → inE a v' := by
      intro e
      unfold inE at e ⊢
      rw [← hflat v hv v' hv' hs, ← hs]; exact e
    have tr' : inE a v' → inE a v := by
      intro e
      unfold inE at e ⊢
      rw [hflat v hv v' hv' hs, hs]; exact e
    rcases he v h1 with e1 | e1
    · exact ha v hv v' hv' e1 (tr e1) (Or.inl hs)
    · rcases he v' h2 with e2 | e2
      · exact ha v hv v' hv' (tr' e2) e2 (Or.inl hs)
      · exact hb v hv v' hv' e1 e2 (Or.inl hs)
  · rcases h3 with h3 | h3
    · exact absurd h3 hs
    · exact absurd ⟨h3, v, hv, v', hv', hs, h1, h2⟩ hnj

theorem inE_and (a b : Wire ι) (v : Bool × ι) :
    inE (fun s o => a s o && b s o) v → inE a v ∨ inE b v := by
  simp only [inE]
  intro h
  by_cases e : a v.1 (some v.2) = a v.1 none
  · right; intro e2; exact h (by rw [e, e2])
  · left; exact e

theorem inE_or (a b : Wire ι) (v : Bool × ι) :
    inE (fun s o => a s o || b s o) v → inE a v ∨ inE b v := by
  simp only [inE]
  intro h
  by_cases e : a v.1 (some v.2) = a v.1 none
  · right; intro e2; exact h (by rw [e, e2])
  · left; exact e

theorem good_reads_dead {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι}
    {w : Bool → Option ι → List Bool} {g : Gate} {k : ℕ} (hg : Fan2 g) (hr : reads g k)
    (hd : ∀ v ∈ V, ¬ inE (wf w k) v) (hI : Inv V col w) : Good V col (newW w g) := by
  rcases gate_cases w g hg with ⟨hb, -⟩ | ⟨-, i, j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  · exact good_new_nonbin hg hb hI
  · rw [h]
    have hk : k = i ∨ k = j := by simpa [reads] using hr
    rcases hk with rfl | rfl
    · exact good_dead (fun v h1 h2 => bAnd _ _ _ _ h1 h2) hd (hI j)
    · exact good_dead (fun v h1 h2 => bAnd' _ _ _ _ h1 h2) hd (hI i)
  · rw [h]
    have hk : k = i ∨ k = j := by simpa [reads] using hr
    rcases hk with rfl | rfl
    · exact good_dead (fun v h1 h2 => bOr _ _ _ _ h1 h2) hd (hI j)
    · exact good_dead (fun v h1 h2 => bOr' _ _ _ _ h1 h2) hd (hI i)

theorem good_reads_flat {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι}
    {w : Bool → Option ι → List Bool} {g : Gate} {k : ℕ} (hg : Fan2 g) (hr : reads g k)
    (hflat : Flat V (wf w k)) (hI : Inv V col w) (hnj : ¬ Joint V (newW w g)) :
    Good V col (newW w g) := by
  rcases gate_cases w g hg with ⟨hb, -⟩ | ⟨-, i, j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  · exact good_new_nonbin hg hb hI
  · rw [h] at hnj ⊢
    have hk : k = i ∨ k = j := by simpa [reads] using hr
    rcases hk with rfl | rfl
    · exact good_flat (inE_and _ _) (hI k) (hI j) hflat hnj
    · exact good_flat (fun v h => (inE_and _ _ v h).symm) (hI k) (hI i) hflat hnj
  · rw [h] at hnj ⊢
    have hk : k = i ∨ k = j := by simpa [reads] using hr
    rcases hk with rfl | rfl
    · exact good_flat (inE_or _ _) (hI k) (hI j) hflat hnj
    · exact good_flat (fun v h => (inE_or _ _ v h).symm) (hI k) (hI i) hflat hnj

theorem nc_le_one_of_joint {V : Finset (Bool × ι)} {col : Bool × ι → Bool × ι} {u g : Wire ι}
    (hu : Good V col u) (hin : ∀ v ∈ V, inE u v) (hg : Good V col g) (hj : Joint V g) :
    nc V col ≤ 1 := by
  obtain ⟨e, a, ha, b, hb, hab, ia, ib⟩ := hj
  have hab' : col a = col b := hg a ha b hb ia ib (Or.inr e)
  have same : ∀ v ∈ V, ∀ v' ∈ V, v.1 = v'.1 → col v = col v' := fun v hv v' hv' h =>
    hu v hv v' hv' (hin v hv) (hin v' hv') (Or.inl h)
  have all : ∀ v ∈ V, col v = col a := by
    intro v hv
    by_cases h : v.1 = a.1
    · exact same v hv a ha h
    · have h' : v.1 = b.1 := by
        revert h hab; cases v.1 <;> cases a.1 <;> cases b.1 <;> simp
      exact (same v hv b hb h').trans hab'.symm
  unfold nc
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_image] at hx hy
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨v', hv', rfl⟩ := hy
  rw [all v hv, all v' hv']

theorem newW_take (gs : List Gate) (w : Bool → Option ι → List Bool) {L : ℕ}
    (hlen : ∀ s o, (w s o).length = L) (t : ℕ) (ht : t < gs.length) :
    newW (fun s o => wiresL (gs.take t) (w s o)) gs[t] =
      wf (fun s o => wiresL gs (w s o)) (L + t) := by
  funext s o
  simp only [newW, wf]
  rw [← hlen s o, getD_gate gs (w s o) t ht]

end Abstract

section Concrete

variable {n : ℕ}

theorem wf_input (p q : Fin n → Bool) (g1 : List Gate) (d : Fin n) :
    wf (fun s o => wiresL g1 (W0 p q s o)) d.val = fun s o => pt p q s o d := by
  funext s o
  simp only [wf, W0]
  rw [wiresL_getD_lt _ _ _ (by simp), getD_ofFn]

def gv (C : Circuit) (t : ℕ) (z : Fin n → Bool) : Bool :=
  (wiresL C.gates (List.ofFn z)).getD (n + t) false

theorem two_point_pivot (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (d : Fin n) (hdA : d ∉ A) (hdB : d ∉ B) (hne : (V0 A B).Nonempty)
    (H1 : ∀ v ∈ V0 A B, f (Function.update (pt p q v.1 (some v.2)) d (!pt p q v.1 (some v.2) d)) ≠
      f (pt p q v.1 (some v.2)))
    (H2 : ∀ c : Bool, ∃ z z' : Fin n → Bool, z d = c ∧ z' d = c ∧ f z ≠ f z')
    (t : ℕ) (h : HasCircuitSize n f t) :
    A.card + B.card ≤ (J p q A B).card + t := by
  classical
  obtain ⟨C, hC, hs, hf⟩ := h
  unfold Circuit.size at hs
  have hod : C.output ≠ d.val := by
    intro ho
    obtain ⟨z, z', hz, hz', hne'⟩ := H2 true
    apply hne'
    rw [← hf, ← hf, output_input C d ho, output_input C d ho, hz, hz']
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, ∀ t, t ∈ R ↔ ∃ ht : t < C.gates.length, reads C.gates[t] d.val :=
    ⟨(Finset.range C.gates.length).filter (fun t => ∃ ht : t < C.gates.length, reads C.gates[t] d.val),
      fun t => by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩⟩
  have hvd : ∀ v ∈ V0 A B, v.2 ≠ d := by
    intro v hv e
    rcases mem_V0.1 hv with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact hdA (e ▸ h')
    · exact hdB (e ▸ h')
  have hdead : ∀ (t : ℕ), ∀ v ∈ V0 A B,
      ¬ inE (wf (fun s o => wiresL (C.gates.take t) (W0 p q s o)) d.val) v := by
    intro t v hv h
    rw [wf_input] at h
    exact h (Function.update_of_ne (Ne.symm (hvd v hv)) _ _)
  have hzR : ∀ t (ht : t < C.gates.length), t ∈ R → ∀ col',
      Inv (V0 A B) col' (fun s o => wiresL (C.gates.take t) (W0 p q s o)) →
      Good (V0 A B) col' (newW (fun s o => wiresL (C.gates.take t) (W0 p q s o)) C.gates[t]) := by
    intro t ht htR col' hI
    obtain ⟨_, hrd⟩ := (hR t).1 htR
    exact good_reads_dead (hC _ (List.getElem_mem _)) hrd (hdead t) hI
  have hagree : ∀ (z : Fin n → Bool) (b : Bool),
      (∀ t (ht : t < C.gates.length), reads C.gates[t] d.val →
        gv C t z = gv C t (Function.update z d b)) → f z = f (Function.update z d b) := by
    intro z b hh
    rw [← hf, ← hf]
    apply eval_indep C {d.val} _ _ ?_ hod ?_
    · intro j hj
      exact (Function.update_of_ne (fun e => hj (by rw [e]; rfl)) _ _).symm
    · intro t ht
      by_cases hrd : reads C.gates[t] d.val
      · exact Or.inr (Or.inr (hh t ht hrd))
      · left; intro a ha; rw [Set.mem_singleton_iff] at ha; subst ha; exact hrd
  obtain ⟨v0, hv0⟩ := hne
  have hRne : 1 ≤ R.card := by
    rw [Nat.succ_le_iff, Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply H1 v0 hv0
    symm
    apply hagree
    intro t ht hrd
    have : t ∈ R := (hR t).2 ⟨ht, hrd⟩
    rw [hemp] at this; simp at this
  have hin := inE_out f p q A B hA hB
  have hout := wf_out f p q C hf
  obtain ⟨col1, hI1, hn1⟩ := two_point_core_extra p q A B C hC (R.image (n + ·))
    (fun t' ht' => by
      rw [Finset.mem_image] at ht'
      obtain ⟨t, ht, rfl⟩ := ht'
      obtain ⟨hl, -⟩ := (hR t).1 ht
      omega)
    (fun t ht hF col' hI => by
      rw [Finset.mem_image] at hF
      obtain ⟨t', ht', e⟩ := hF
      have : t' = t := Nat.add_left_cancel e
      subst this
      exact hzR t' ht ht' col' hI)
  rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h)] at hn1
  have hGout1 : Good (V0 A B) col1 (fun s o => f (pt p q s o)) := hout ▸ hI1 C.output
  by_cases hJ : ∃ k, Joint (V0 A B) (wf (fun s o => wiresL C.gates (W0 p q s o)) k)
  · obtain ⟨k, hk⟩ := hJ
    have := nc_le_one_of_joint hGout1 hin (hI1 k) hk
    omega
  · have hc2 : (if f p = f q then 1 else 2) ≤ 2 := by split_ifs <;> omega
    by_cases h2 : 2 ≤ R.card
    · have := nc_end f p q A B hA hB col1 hGout1
      omega
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (by omega : R.card = 1)
      have hrR : r ∈ R := by rw [hr]; exact Finset.mem_singleton_self _
      obtain ⟨hrl, hrd⟩ := (hR r).1 hrR
      have honly : ∀ t (ht : t < C.gates.length), reads C.gates[t] d.val → t = r := by
        intro t ht h
        have : t ∈ R := (hR t).2 ⟨ht, h⟩
        rw [hr] at this; exact Finset.mem_singleton.1 this
      obtain ⟨c, b, hcb⟩ := ctrl C.gates[r] d.val (hC _ (List.getElem_mem _)) hrd
      have hval : ∀ z : Fin n → Bool, z d = c → gv C r z = b := by
        intro z hz
        have h1 := getD_gate C.gates (List.ofFn z) r hrl
        rw [List.length_ofFn] at h1
        unfold gv
        rw [h1]; apply hcb
        rw [wiresL_getD_lt _ _ _ (by simp), getD_ofFn]; exact hz
      have hvalV : ∀ v ∈ V0 A B, gv C r (pt p q v.1 (some v.2)) =
          (if base p q v.1 d = c then b else !b) := by
        intro v hv
        have e0 : pt p q v.1 (some v.2) d = base p q v.1 d :=
          Function.update_of_ne (Ne.symm (hvd v hv)) _ _
        by_cases hc : base p q v.1 d = c
        · rw [if_pos hc]; exact hval _ (e0.trans hc)
        · rw [if_neg hc]
          have h1 : gv C r (pt p q v.1 (some v.2)) ≠
              gv C r (Function.update (pt p q v.1 (some v.2)) d (!pt p q v.1 (some v.2) d)) := by
            intro e
            apply H1 v hv
            symm
            apply hagree
            intro t ht hrd'
            rw [honly t ht hrd']; exact e
          have h2 : gv C r (Function.update (pt p q v.1 (some v.2)) d (!pt p q v.1 (some v.2) d)) = b := by
            apply hval
            rw [Function.update_self, e0]
            revert hc; cases base p q v.1 d <;> cases c <;> simp
          rw [h2] at h1
          revert h1; cases gv C r (pt p q v.1 (some v.2)) <;> cases b <;> simp
      have hor : C.output ≠ n + r := by
        intro ho
        obtain ⟨z, z', hz, hz', hne'⟩ := H2 c
        apply hne'
        have e : ∀ z, f z = gv C r z := fun z => by
          rw [← hf]
          show (wiresL C.gates (List.ofFn z)).getD C.output false = _
          rw [ho]; rfl
        rw [e, e, hval z hz, hval z' hz']
      have hread : ∃ h, ∃ hh : h < C.gates.length, h ≠ r ∧ reads C.gates[h] (n + r) := by
        by_contra hno
        apply H1 v0 hv0
        rw [← hf, ← hf]
        symm
        apply eval_indep C {d.val, n + r} _ _ ?_ ?_ ?_
        · intro j hj
          exact (Function.update_of_ne (fun e => hj (by rw [e]; simp)) _ _).symm
        · intro ho
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
          rcases ho with ho | ho
          · exact hod ho
          · exact hor ho
        · intro t ht
          by_cases htr : t = r
          · right; left; rw [htr]; simp
          · left; intro a ha
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
            rcases ha with rfl | rfl
            · exact fun h => htr (honly t ht h)
            · exact fun h => hno ⟨t, ht, htr, h⟩
      obtain ⟨h, hh, hhr, hrdh⟩ := hread
      have hzh : ∀ col', Inv (V0 A B) col' (fun s o => wiresL (C.gates.take h) (W0 p q s o)) →
          Good (V0 A B) col' (newW (fun s o => wiresL (C.gates.take h) (W0 p q s o)) C.gates[h]) := by
        intro col' hI
        apply good_reads_flat (hC _ (List.getElem_mem _)) hrdh ?_ hI ?_
        · intro v hv v' hv' e
          by_cases hrh : r < h
          · have e1 : ∀ s o, wf (fun s o => wiresL (C.gates.take h) (W0 p q s o)) (n + r) s o =
                gv C r (pt p q s o) := fun s o =>
              take_getD _ _ _ _ (by simp [W0]; omega) (le_of_lt hh)
            rw [e1, e1, hvalV v hv, hvalV v' hv', e]
          · have e1 : ∀ s o, wf (fun s o => wiresL (C.gates.take h) (W0 p q s o)) (n + r) s o =
                false := fun s o =>
              List.getD_eq_default _ _ (by
                rw [wiresL_length, List.length_take]; simp [W0]; omega)
            rw [e1, e1]
        · rw [newW_take C.gates (W0 p q) (L := n) (fun s o => by simp [W0]) h hh]
          exact fun hj => hJ ⟨n + h, hj⟩
      obtain ⟨col2, hI2, hn2⟩ := two_point_core_extra p q A B C hC {n + r, n + h}
        (fun t' ht' => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
          omega)
        (fun t ht hF col' hI => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          have ht' : t = r ∨ t = h := by omega
          rcases ht' with e | e
          · subst e; exact hzR t ht hrR col' hI
          · subst e; exact hzh col' hI)
      have hcard : ({n + r, n + h} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      have := nc_end f p q A B hA hB col2 (hout ▸ hI2 C.output)
      omega

end Concrete

theorem indep4 (D : Set ℕ) : ∀ (gs : List Gate) (w w' : List Bool), w.length = w'.length →
    (∀ j, j ∉ D → w.getD j false = w'.getD j false) →
    (∀ p (hp : p < gs.length), (∀ a ∈ D, a < w.length + p → ¬ reads gs[p] a) ∨ w.length + p ∈ D ∨
      (wiresL gs w).getD (w.length + p) false = (wiresL gs w').getD (w.length + p) false) →
    ∀ j, j ∉ D → (wiresL gs w).getD j false = (wiresL gs w').getD j false
  | [], _, _, _, hag, _ => hag
  | g :: gs, w, w', hlen, hag, hr => by
    have e : ∀ v : List Bool, wiresL (g :: gs) v = wiresL gs (stepW v g) := fun _ => rfl
    rw [e, e]
    apply indep4 D gs (stepW w g) (stepW w' g)
    · simp [stepW, hlen]
    · intro j hj
      rcases lt_trichotomy j w.length with h | h | h
      · simp only [stepW]
        rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (hlen ▸ h)]; exact hag j hj
      · subst h
        rcases hr 0 (by simp) with h0 | h0 | h0
        · rw [stepW_last, hlen, stepW_last]
          apply eval_congr_reads {a | a ∈ D ∧ a < w.length} g w w'
          · intro j hj'
            by_cases hjD : j ∈ D
            · have hge : w.length ≤ j := by
                by_contra hlt
                exact hj' ⟨hjD, by omega⟩
              rw [List.getD_eq_default _ _ hge, List.getD_eq_default _ _ (hlen ▸ hge)]
            · exact hag j hjD
          · intro a ha
            exact h0 a ha.1 (by simpa using ha.2)
        · exact absurd h0 hj
        · have e1 := wiresL_getD_lt gs (stepW w g) w.length (by simp [stepW])
          have e2 := wiresL_getD_lt gs (stepW w' g) w.length (by simp [stepW, hlen])
          rw [Nat.add_zero, e, e, e1, e2] at h0
          exact h0
      · simp only [stepW]
        rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    · intro p hp
      have := hr (p + 1) (by simpa using hp)
      simp only [List.getElem_cons_succ] at this
      have e2 : (stepW w g).length + p = w.length + (p + 1) := by simp [stepW]; omega
      rw [e2]; exact this

section Concrete

variable {n : ℕ}

def val (C : Circuit) (k : ℕ) (z : Fin n → Bool) : Bool :=
  (wiresL C.gates (List.ofFn z)).getD k false

theorem eval_indep4 (C : Circuit) (D : Set ℕ) (z z' : Fin n → Bool)
    (hz : ∀ j : Fin n, j.val ∉ D → z j = z' j) (ho : C.output ∉ D)
    (hr : ∀ t (ht : t < C.gates.length), (∀ a ∈ D, a < n + t → ¬ reads C.gates[t] a) ∨ n + t ∈ D ∨
      val C (n + t) z = val C (n + t) z') :
    C.eval (List.ofFn z) = C.eval (List.ofFn z') := by
  show (wiresL C.gates (List.ofFn z)).getD C.output false =
    (wiresL C.gates (List.ofFn z')).getD C.output false
  apply indep4 D C.gates _ _ (by simp) ?_ ?_ _ ho
  · intro j hj
    by_cases h : j < n
    · rw [getD_ofFn z ⟨j, h⟩, getD_ofFn z' ⟨j, h⟩]; exact hz ⟨j, h⟩ hj
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  · intro t ht
    simp only [List.length_ofFn]
    exact hr t ht

theorem val_input (C : Circuit) (d : Fin n) (z : Fin n → Bool) : val C d.val z = z d := by
  unfold val
  rw [wiresL_getD_lt _ _ _ (by simp), getD_ofFn]

theorem val_gate (C : Circuit) (z : Fin n → Bool) (t : ℕ) (ht : t < C.gates.length) :
    val C (n + t) z = C.gates[t].op.eval
      (C.gates[t].inputs.map fun i => (wiresL (C.gates.take t) (List.ofFn z)).getD i false) := by
  have h1 := getD_gate C.gates (List.ofFn z) t ht
  rw [List.length_ofFn] at h1
  exact h1

theorem take_val (C : Circuit) (z : Fin n → Bool) (t k : ℕ) (ht : t ≤ C.gates.length) :
    (wiresL (C.gates.take t) (List.ofFn z)).getD k false = if k < n + t then val C k z else false := by
  split_ifs with hk
  · exact take_getD _ _ _ _ (by simpa using hk) ht
  · exact List.getD_eq_default _ _ (by
      rw [wiresL_length, List.length_take, List.length_ofFn]; omega)

theorem wf_take (C : Circuit) (p q : Fin n → Bool) (t k : ℕ) (ht : t ≤ C.gates.length) :
    wf (fun s o => wiresL (C.gates.take t) (W0 p q s o)) k =
      fun s o => if k < n + t then val C k (pt p q s o) else false := by
  funext s o
  exact take_val C (pt p q s o) t k ht

theorem not_eval (g : Gate) (a : ℕ) (hop : g.op = GateOp.not) (hr : reads g a) (w : List Bool) :
    g.op.eval (g.inputs.map fun i => w.getD i false) = !w.getD a false := by
  obtain ⟨op, ins⟩ := g
  simp only at hop
  subst hop
  rcases ins with _ | ⟨a', l⟩
  · simp [reads] at hr
  · have : a' = a := by simpa [reads] using hr
    subst this
    rfl

def Dw (C : Circuit) (d : Fin n) (k : ℕ) : Prop :=
  ∀ z z' : Fin n → Bool, z d = z' d → val C k z = val C k z'

def D1 (C : Circuit) (d : Fin n) (k : ℕ) : Prop :=
  Dw C d k ∧ ∃ z z' : Fin n → Bool, val C k z ≠ val C k z'

def FreeG (p q : Fin n → Bool) (A B : Finset (Fin n)) (C : Circuit) (t : ℕ) : Prop :=
  ∃ ht : t < C.gates.length, ∀ col',
    Inv (V0 A B) col' (fun s o => wiresL (C.gates.take t) (W0 p q s o)) →
    Good (V0 A B) col' (newW (fun s o => wiresL (C.gates.take t) (W0 p q s o)) C.gates[t])

theorem core_free (p q : Fin n → Bool) (A B : Finset (Fin n)) (C : Circuit) (hC : FanInTwo C)
    (T : Finset ℕ) (hT : ∀ t ∈ T, FreeG p q A B C t) :
    ∃ col', Inv (V0 A B) col' (fun s o => wiresL C.gates (W0 p q s o)) ∧
      A.card + B.card + T.card ≤ (J p q A B).card + nc (V0 A B) col' + C.gates.length := by
  obtain ⟨col1, hI1, hn1⟩ := two_point_core_extra p q A B C hC (T.image (n + ·))
    (fun t' ht' => by
      rw [Finset.mem_image] at ht'
      obtain ⟨t, ht, rfl⟩ := ht'
      obtain ⟨hl, -⟩ := hT t ht
      omega)
    (fun t ht hF col' hI => by
      rw [Finset.mem_image] at hF
      obtain ⟨t', ht', e⟩ := hF
      have : t' = t := Nat.add_left_cancel e
      subst this
      obtain ⟨_, hfree⟩ := hT t' ht'
      exact hfree col' hI)
  rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h)] at hn1
  exact ⟨col1, hI1, hn1⟩

theorem dead_take (C : Circuit) (p q : Fin n → Bool) (A B : Finset (Fin n)) (d : Fin n)
    (hdA : d ∉ A) (hdB : d ∉ B) (k : ℕ) (hk : Dw C d k) (t : ℕ) (ht : t ≤ C.gates.length) :
    ∀ v ∈ V0 A B, ¬ inE (wf (fun s o => wiresL (C.gates.take t) (W0 p q s o)) k) v := by
  intro v hv h
  have hvd : v.2 ≠ d := by
    intro e
    rcases mem_V0.1 hv with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact hdA (e ▸ h')
    · exact hdB (e ▸ h')
  rw [wf_take C p q t k ht] at h
  apply h
  show (if k < n + t then val C k (pt p q v.1 (some v.2)) else false) =
    (if k < n + t then val C k (pt p q v.1 none) else false)
  split_ifs
  · exact hk _ _ (Function.update_of_ne (Ne.symm hvd) _ _)
  · rfl

theorem flat_take (C : Circuit) (p q : Fin n → Bool) (A B : Finset (Fin n)) (k : ℕ)
    (φ : Bool → Bool) (hφ : ∀ v ∈ V0 A B, val C k (pt p q v.1 (some v.2)) = φ v.1)
    (t : ℕ) (ht : t ≤ C.gates.length) :
    Flat (V0 A B) (wf (fun s o => wiresL (C.gates.take t) (W0 p q s o)) k) := by
  intro v hv v' hv' e
  rw [wf_take C p q t k ht]
  show (if k < n + t then val C k (pt p q v.1 (some v.2)) else false) =
    (if k < n + t then val C k (pt p q v'.1 (some v'.2)) else false)
  split_ifs
  · rw [hφ v hv, hφ v' hv', e]
  · rfl

theorem two_point_pivot_nonmono (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool)
    (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (d : Fin n) (hdA : d ∉ A) (hdB : d ∉ B) (hne : (V0 A B).Nonempty)
    (H1 : ∀ v ∈ V0 A B, f (Function.update (pt p q v.1 (some v.2)) d (!pt p q v.1 (some v.2) d)) ≠
      f (pt p q v.1 (some v.2)))
    (H2 : ∀ c : Bool, ∃ z z' : Fin n → Bool, z d = c ∧ z' d = c ∧ f z ≠ f z')
    (x y : Fin n → Bool) (hxy : ∀ i, x i = true → y i = true) (hx : f x = true)
    (hy : f y = false) (t : ℕ) (h : HasCircuitSize n f t) :
    A.card + B.card + 1 ≤ (J p q A B).card + t := by
  classical
  obtain ⟨C, hC, hs, hf⟩ := h
  unfold Circuit.size at hs
  have hfv : ∀ z, val C C.output z = f z := fun z => hf z
  have hoD : ¬ Dw C d C.output := by
    intro hD
    obtain ⟨z, z', hz, hz', hne'⟩ := H2 true
    exact hne' (by rw [← hfv, ← hfv]; exact hD z z' (hz.trans hz'.symm))
  have hvd : ∀ v ∈ V0 A B, v.2 ≠ d := by
    intro v hv e
    rcases mem_V0.1 hv with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact hdA (e ▸ h')
    · exact hdB (e ▸ h')
  have hd1 : D1 C d d.val := by
    refine ⟨fun z z' e => by rw [val_input, val_input]; exact e, p, Function.update p d (!p d), ?_⟩
    rw [val_input, val_input, Function.update_self]
    cases p d <;> simp

  let PR : ℕ → Prop := fun t => ¬ Dw C d (n + t) ∧
    ∃ a, D1 C d a ∧ a < n + t ∧ ∃ ht : t < C.gates.length, reads C.gates[t] a
  have hfreeN : ∀ t (ht : t < C.gates.length), C.gates[t].op = GateOp.not → FreeG p q A B C t :=
    fun t ht hnot => ⟨ht, fun col' hI =>
      good_new_nonbin (hC _ (List.getElem_mem _)) (isBin_not hnot) hI⟩
  have hfreeR : ∀ t, PR t → FreeG p q A B C t := by
    rintro t ⟨-, a, ha, -, ht, hrd⟩
    exact ⟨ht, fun col' hI => good_reads_dead (hC _ (List.getElem_mem _)) hrd
      (dead_take C p q A B d hdA hdB a ha.1 t (le_of_lt ht)) hI⟩
  have hNR : ∀ t (ht : t < C.gates.length), C.gates[t].op = GateOp.not → ¬ PR t := by
    rintro t ht hnot ⟨hnD, a, ha, hlt, _, hrd⟩
    apply hnD
    intro z z' e
    rw [val_gate C z t ht, val_gate C z' t ht, not_eval _ a hnot hrd, not_eval _ a hnot hrd,
      take_val C z t a (le_of_lt ht), take_val C z' t a (le_of_lt ht), if_pos hlt, if_pos hlt,
      ha.1 z z' e]

  have hind : ∀ (E : Finset ℕ) (z : Fin n → Bool) (b : Bool), C.output ∉ E →
      (∀ t (ht : t < C.gates.length), ¬ Dw C d (n + t) → n + t ∉ E →
        (PR t ∨ ∃ a ∈ E, reads C.gates[t] a) →
        val C (n + t) z = val C (n + t) (Function.update z d b)) →
      f z = f (Function.update z d b) := by
    intro E z b hoE hh
    rw [← hf, ← hf]
    apply eval_indep4 C ({k | D1 C d k} ∪ {k | k ∈ E}) _ _ ?_ ?_ ?_
    · intro j hj
      exact (Function.update_of_ne (fun e => hj (Or.inl (by rw [e]; exact hd1))) _ _).symm
    · rintro (ho | ho)
      · exact hoD ho.1
      · exact hoE ho
    · intro t ht
      by_cases hDw : Dw C d (n + t)
      · by_cases hc : ∃ z z' : Fin n → Bool, val C (n + t) z ≠ val C (n + t) z'
        · exact Or.inr (Or.inl (Or.inl ⟨hDw, hc⟩))
        · push_neg at hc
          exact Or.inr (Or.inr (hc _ _))
      · by_cases hE : n + t ∈ E
        · exact Or.inr (Or.inl (Or.inr hE))
        · by_cases hrd : PR t ∨ ∃ a ∈ E, reads C.gates[t] a
          · exact Or.inr (Or.inr (hh t ht hDw hE hrd))
          · left
            rintro a (ha | ha) hlt hreads
            · exact hrd (Or.inl ⟨hDw, a, ha, hlt, ht, hreads⟩)
            · exact hrd (Or.inr ⟨a, ha, hreads⟩)
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨r, hPRr⟩ : ∃ r, PR r := by
    by_contra hno
    apply H1 v0 hv0
    symm
    apply hind ∅ _ _ (by simp)
    rintro t ht - - (h | ⟨a, ha, -⟩)
    · exact absurd ⟨t, h⟩ hno
    · simp at ha
  obtain ⟨t0, ht0, hnot0⟩ := exists_not C hC x y hxy (by rw [hf, hx]) (by rw [hf, hy])
  have hrt0 : r ≠ t0 := fun e => hNR t0 ht0 hnot0 (e ▸ hPRr)
  have hin := inE_out f p q A B hA hB
  have hout := wf_out f p q C hf
  have hfin3 : ∀ a b c : ℕ, FreeG p q A B C a → FreeG p q A B C b → FreeG p q A B C c →
      a ≠ b → a ≠ c → b ≠ c → A.card + B.card + 1 ≤ (J p q A B).card + t := by
    intro a b c ha hb hc hab hac hbc
    obtain ⟨col, hI, hn⟩ := core_free p q A B C hC {a, b, c} (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption)
    have hcard : ({a, b, c} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 := nc_end f p q A B hA hB col (hout ▸ hI C.output)
    have hc2 : (if f p = f q then 1 else 2) ≤ 2 := by split_ifs <;> omega
    omega
  by_cases hJ : ∃ k, Joint (V0 A B) (wf (fun s o => wiresL C.gates (W0 p q s o)) k)
  · obtain ⟨k, hk⟩ := hJ
    obtain ⟨col, hI, hn⟩ := core_free p q A B C hC {r, t0} (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hfreeR _ hPRr
      · exact hfreeN _ ht0 hnot0)
    have hcard : ({r, t0} : Finset ℕ).card = 2 := Finset.card_pair hrt0
    have := nc_le_one_of_joint (hout ▸ hI C.output) hin (hI k) hk
    omega
  · by_cases h2 : ∃ r', PR r' ∧ r' ≠ r
    · obtain ⟨r', hPRr', hne'⟩ := h2
      exact hfin3 r r' t0 (hfreeR _ hPRr) (hfreeR _ hPRr') (hfreeN _ ht0 hnot0) (Ne.symm hne') hrt0
        (fun e => hNR t0 ht0 hnot0 (e ▸ hPRr'))
    · have honly : ∀ t, PR t → t = r := by
        intro t ht
        by_contra hne'
        exact h2 ⟨t, ht, hne'⟩
      obtain ⟨hrnD, a, haD1, hlt, hrl, hrd⟩ := hPRr
      obtain ⟨c, b, hcb⟩ := ctrl C.gates[r] a (hC _ (List.getElem_mem _)) hrd
      obtain ⟨z0, hz0⟩ : ∃ z0 : Fin n → Bool, val C a z0 = c := by
        obtain ⟨z1, z2, h12⟩ := haD1.2
        by_contra hh
        push_neg at hh
        have e1 := hh z1
        have e2 := hh z2
        revert h12 e1 e2
        cases val C a z1 <;> cases val C a z2 <;> cases c <;> simp
      have hval : ∀ z : Fin n → Bool, z d = z0 d → val C (n + r) z = b := by
        intro z hz
        rw [val_gate C z r hrl]
        apply hcb
        rw [take_val C z r a (le_of_lt hrl), if_pos hlt, haD1.1 z z0 hz, hz0]
      have hagree : ∀ (z : Fin n → Bool) (b' : Bool),
          val C (n + r) z = val C (n + r) (Function.update z d b') →
          f z = f (Function.update z d b') := by
        intro z b' e
        apply hind ∅ _ _ (by simp)
        rintro t ht - - (h | ⟨a', ha', -⟩)
        · rw [honly t h]; exact e
        · simp at ha'
      have hvalV : ∀ v ∈ V0 A B, val C (n + r) (pt p q v.1 (some v.2)) =
          (if base p q v.1 d = z0 d then b else !b) := by
        intro v hv
        have e0 : pt p q v.1 (some v.2) d = base p q v.1 d :=
          Function.update_of_ne (Ne.symm (hvd v hv)) _ _
        by_cases hc : base p q v.1 d = z0 d
        · rw [if_pos hc]; exact hval _ (e0.trans hc)
        · rw [if_neg hc]
          have h1 : val C (n + r) (pt p q v.1 (some v.2)) ≠
              val C (n + r)
                (Function.update (pt p q v.1 (some v.2)) d (!pt p q v.1 (some v.2) d)) := by
            intro e
            apply H1 v hv
            symm
            exact hagree _ _ e
          have h2 : val C (n + r)
              (Function.update (pt p q v.1 (some v.2)) d (!pt p q v.1 (some v.2) d)) = b := by
            apply hval
            rw [Function.update_self, e0]
            revert hc; cases base p q v.1 d <;> cases z0 d <;> simp
          rw [h2] at h1
          revert h1; cases val C (n + r) (pt p q v.1 (some v.2)) <;> cases b <;> simp
      have hor : C.output ≠ n + r := by
        intro ho
        obtain ⟨z, z', hz, hz', hne'⟩ := H2 (z0 d)
        apply hne'
        rw [← hfv, ← hfv, ho, hval z hz, hval z' hz']
      have hflatfree : ∀ (k h : ℕ) (hh : h < C.gates.length), reads C.gates[h] k →
          Flat (V0 A B) (wf (fun s o => wiresL (C.gates.take h) (W0 p q s o)) k) →
          FreeG p q A B C h := by
        intro k h hh hrdh hfl
        refine ⟨hh, fun col' hI => ?_⟩
        apply good_reads_flat (hC _ (List.getElem_mem _)) hrdh hfl hI
        rw [newW_take C.gates (W0 p q) (L := n) (fun s o => by simp [W0]) h hh]
        exact fun hj => hJ ⟨n + h, hj⟩
      have hfreer : FreeG p q A B C r :=
        hfreeR r ⟨hrnD, a, haD1, hlt, hrl, hrd⟩
      obtain ⟨h, hh, hhr, hhD, hrdh⟩ : ∃ h, ∃ hh : h < C.gates.length, h ≠ r ∧
          ¬ Dw C d (n + h) ∧ reads C.gates[h] (n + r) := by
        by_contra hno
        apply H1 v0 hv0
        symm
        apply hind {n + r} _ _ (by simpa using hor)
        rintro t ht hnDw hnE (hPR | ⟨a', ha', hrd'⟩)
        · exfalso
          have := honly t hPR
          subst this
          simp at hnE
        · exfalso
          rw [Finset.mem_singleton] at ha'
          subst ha'
          exact hno ⟨t, ht, fun e => hnE (by simp [e]), hnDw, hrd'⟩
      have hfreeh : FreeG p q A B C h :=
        hflatfree (n + r) h hh hrdh (flat_take C p q A B (n + r) (fun s => if base p q s d = z0 d then b else !b) hvalV h (le_of_lt hh))
      by_cases hht0 : h = t0
      · subst hht0
        have hgh : ∀ z : Fin n → Bool, val C (n + h) z = !val C (n + r) z := by
          intro z
          rw [val_gate C z h hh, not_eval _ (n + r) hnot0 hrdh, take_val C z h (n + r) (le_of_lt hh)]
          by_cases hrh : n + r < n + h
          · rw [if_pos hrh]
          · exfalso
            apply hhD
            intro z1 z2 _
            rw [val_gate C z1 h hh, val_gate C z2 h hh, not_eval _ (n + r) hnot0 hrdh,
              not_eval _ (n + r) hnot0 hrdh, take_val C z1 h (n + r) (le_of_lt hh),
              take_val C z2 h (n + r) (le_of_lt hh), if_neg hrh, if_neg hrh]
        have hvalVh : ∀ v ∈ V0 A B, val C (n + h) (pt p q v.1 (some v.2)) =
            (fun s => !(if base p q s d = z0 d then b else !b)) v.1 := by
          intro v hv
          rw [hgh, hvalV v hv]
        have hoh : C.output ≠ n + h := by
          intro ho
          obtain ⟨z, z', hz, hz', hne'⟩ := H2 (z0 d)
          apply hne'
          rw [← hfv, ← hfv, ho, hgh, hgh, hval z hz, hval z' hz']
        obtain ⟨h', hh', hh'r, hh'h, hrdh'⟩ : ∃ h', ∃ hh' : h' < C.gates.length, h' ≠ r ∧ h' ≠ h ∧
            (reads C.gates[h'] (n + r) ∨ reads C.gates[h'] (n + h)) := by
          by_contra hno
          apply H1 v0 hv0
          symm
          apply hind {n + r, n + h} _ _ (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (e | e)
            · exact hor e
            · exact hoh e)
          rintro t ht hnDw hnE (hPR | ⟨a', ha', hrd'⟩)
          · exfalso
            have := honly t hPR
            subst this
            simp at hnE
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hnE
            refine hno ⟨t, ht, fun e => hnE (Or.inl (by rw [e])), fun e => hnE (Or.inr (by rw [e])), ?_⟩
            rcases ha' with rfl | rfl
            · exact Or.inl hrd'
            · exact Or.inr hrd'
        have hfreeh' : FreeG p q A B C h' := by
          rcases hrdh' with hrd' | hrd'
          · exact hflatfree (n + r) h' hh' hrd'
              (flat_take C p q A B (n + r) (fun s => if base p q s d = z0 d then b else !b) hvalV h' (le_of_lt hh'))
          · exact hflatfree (n + h) h' hh' hrd'
              (flat_take C p q A B (n + h) (fun s => !(if base p q s d = z0 d then b else !b)) hvalVh h' (le_of_lt hh'))
        exact hfin3 r h h' hfreer hfreeh hfreeh' (Ne.symm hhr) (Ne.symm hh'r) (Ne.symm hh'h)
      · exact hfin3 r h t0 hfreer hfreeh (hfreeN _ ht0 hnot0) (Ne.symm hhr) hrt0 hht0

theorem two_point_pivot_nonmono_not (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool)
    (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (d : Fin n) (hdA : d ∉ A) (hdB : d ∉ B) (hne : (V0 A B).Nonempty)
    (H1 : ∀ v ∈ V0 A B, f (Function.update (pt p q v.1 (some v.2)) d (!pt p q v.1 (some v.2) d)) ≠
      f (pt p q v.1 (some v.2)))
    (H2 : ∀ c : Bool, ∃ z z' : Fin n → Bool, z d = c ∧ z' d = c ∧ f z ≠ f z')
    (x y : Fin n → Bool) (hxy : ∀ i, x i = true → y i = true) (hx : f x = false)
    (hy : f y = true) (t : ℕ) (h : HasCircuitSize n (fun v => !f v) t) :
    A.card + B.card + 1 ≤ (J p q A B).card + t :=
  two_point_pivot_nonmono (fun v => !f v) p q A B
    (fun i hi e => hA i hi (Bool.not_inj e)) (fun i hi e => hB i hi (Bool.not_inj e))
    d hdA hdB hne (fun v hv e => H1 v hv (Bool.not_inj e))
    (fun c => by
      obtain ⟨z, z', hz, hz', hzz⟩ := H2 c
      exact ⟨z, z', hz, hz', fun e => hzz (Bool.not_inj e)⟩)
    x y hxy (by simp [hx]) (by simp [hy]) t h

end Concrete

theorem all_ofFn_iff' {n : ℕ} (P : Bool → Bool) (v : Fin n → Bool) :
    (List.ofFn v).all P = true ↔ ∀ i, P (v i) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i; exact h _ ((List.mem_ofFn' v _).2 ⟨i, rfl⟩)
  · intro h b hb
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' v _).1 hb
    exact h i

theorem any_ofFn_iff' {n : ℕ} (P : Bool → Bool) (v : Fin n → Bool) :
    (List.ofFn v).any P = true ↔ ∃ i, P (v i) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' v _).1 hb
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, (List.mem_ofFn' v _).2 ⟨i, rfl⟩, h⟩

def Fm (m : ℕ) (v : Fin (m + 1) → Bool) : Bool :=
  ((List.ofFn v).headD false && (List.ofFn v).tail.any id) || (List.ofFn v).tail.all id

theorem Fm_val (m : ℕ) (v : Fin (m + 1) → Bool) :
    Fm m v = true ↔ (v 0 = true ∧ ∃ j : Fin m, v j.succ = true) ∨ ∀ j : Fin m, v j.succ = true := by
  unfold Fm
  rw [List.ofFn_succ]
  simp only [List.headD_cons, List.tail_cons, Bool.or_eq_true, Bool.and_eq_true]
  rw [any_ofFn_iff', all_ofFn_iff']
  exact Iff.rfl

def cst (m : ℕ) (x0 y0 : Bool) : Fin (m + 1) → Bool := Fin.cons x0 (fun _ => y0)

theorem cst_zero (m : ℕ) (x0 y0 : Bool) : cst m x0 y0 0 = x0 := rfl

theorem cst_succ (m : ℕ) (x0 y0 : Bool) (j : Fin m) : cst m x0 y0 j.succ = y0 := by
  simp [cst]

theorem Fm_cst (m : ℕ) (hm : 1 ≤ m) (x0 y0 : Bool) : Fm m (cst m x0 y0) = y0 := by
  cases y0
  · rw [← Bool.not_eq_true, Fm_val]
    rintro (⟨-, k, hk⟩ | hall)
    · rw [cst_succ] at hk; cases hk
    · have := hall ⟨0, by omega⟩
      rw [cst_succ] at this; cases this
  · rw [Fm_val]
    exact Or.inr fun k => cst_succ m x0 true k

theorem Fm_nb (m : ℕ) (hm : 2 ≤ m) (x0 y0 x1 : Bool) (j : Fin m) :
    Fm m (Function.update (Function.update (cst m x0 y0) j.succ (!y0)) 0 x1) = x1 := by
  have hz0 : Function.update (Function.update (cst m x0 y0) j.succ (!y0)) 0 x1 0 = x1 :=
    Function.update_self _ _ _
  have hzj : Function.update (Function.update (cst m x0 y0) j.succ (!y0)) 0 x1 j.succ = !y0 := by
    rw [Function.update_of_ne (Fin.succ_ne_zero j), Function.update_self]
  have hzk : ∀ k : Fin m, k ≠ j →
      Function.update (Function.update (cst m x0 y0) j.succ (!y0)) 0 x1 k.succ = y0 := by
    intro k hk
    rw [Function.update_of_ne (Fin.succ_ne_zero k),
      Function.update_of_ne (fun e => hk (Fin.succ_injective m e)), cst_succ]
  obtain ⟨j', hj'⟩ : ∃ j' : Fin m, j' ≠ j := by
    by_cases hi : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at hi; simp at hi⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at hi; simp at hi⟩
  cases x1
  · rw [← Bool.not_eq_true, Fm_val]
    rintro (⟨h0, -⟩ | hall)
    · rw [hz0] at h0; cases h0
    · have h1 := hall j
      have h2 := hall j'
      rw [hzj] at h1
      rw [hzk j' hj'] at h2
      rw [h2] at h1; cases h1
  · rw [Fm_val]
    refine Or.inl ⟨hz0, ?_⟩
    cases y0
    · exact ⟨j, by rw [hzj]; rfl⟩
    · exact ⟨j', hzk j' hj'⟩

theorem Fm_nb' (m : ℕ) (hm : 2 ≤ m) (x0 y0 : Bool) (j : Fin m) :
    Fm m (Function.update (cst m x0 y0) j.succ (!y0)) = x0 := by
  have h := Fm_nb m hm x0 y0 x0 j
  rw [Function.update_eq_self_iff.2 (by
    rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; rfl)] at h
  exact h

theorem Fm_lower (m : ℕ) (hm : 2 ≤ m) (t : ℕ) (h : HasCircuitSize (m + 1) (Fm m) t) :
    2 * m ≤ t := by
  have hmemA : ∀ i ∈ (Finset.univ.image Fin.succ : Finset (Fin (m + 1))), ∃ j : Fin m, i = j.succ := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨j, -, rfl⟩ := hi
    exact ⟨j, rfl⟩
  have hmemV : ∀ v ∈ V0 (Finset.univ.image Fin.succ : Finset (Fin (m + 1)))
      (Finset.univ.image Fin.succ), ∃ j : Fin m, v.2 = j.succ := by
    intro v hv
    rcases mem_V0.1 hv with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact hmemA _ h'
    · exact hmemA _ h'
  have hbase : ∀ s : Bool, base (cst m true false) (cst m false true) s = cst m (!s) s := by
    intro s; cases s <;> rfl
  have hj0 : (⟨0, by omega⟩ : Fin m).succ ∈ (Finset.univ.image Fin.succ : Finset (Fin (m + 1))) :=
    Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hne : (V0 (Finset.univ.image Fin.succ : Finset (Fin (m + 1)))
      (Finset.univ.image Fin.succ)).Nonempty :=
    ⟨(false, (⟨0, by omega⟩ : Fin m).succ), mem_V0.2 (Or.inl ⟨rfl, hj0⟩)⟩
  have h1 := two_point_pivot (Fm m) (cst m true false) (cst m false true)
    (Finset.univ.image Fin.succ) (Finset.univ.image Fin.succ)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := hmemA i hi
      rw [cst_succ, Fm_nb' m hm, Fm_cst m (by omega)]; simp)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := hmemA i hi
      rw [cst_succ, Fm_nb' m hm, Fm_cst m (by omega)]; simp)
    0
    (fun h0 => by obtain ⟨j, e⟩ := hmemA 0 h0; exact Fin.succ_ne_zero j e.symm)
    (fun h0 => by obtain ⟨j, e⟩ := hmemA 0 h0; exact Fin.succ_ne_zero j e.symm)
    hne
    (fun v hv => by
      obtain ⟨s, i⟩ := v
      obtain ⟨j, e⟩ := hmemV _ hv
      simp only at e
      subst e
      show Fm m (Function.update (Function.update (base _ _ s) j.succ (!base _ _ s j.succ)) 0
        (!Function.update (base _ _ s) j.succ (!base _ _ s j.succ) 0)) ≠
        Fm m (Function.update (base _ _ s) j.succ (!base _ _ s j.succ))
      rw [hbase, cst_succ, Fm_nb m hm, Fm_nb' m hm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, cst_zero]
      cases s <;> simp)
    (fun c => by
      refine ⟨cst m c (!c), Function.update (cst m c (!c)) (⟨0, by omega⟩ : Fin m).succ (!!c),
        rfl, ?_, ?_⟩
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
      · rw [Fm_nb' m hm, Fm_cst m (by omega)]; cases c <;> simp)
    t h
  have hJ : J (cst m true false) (cst m false true) (Finset.univ.image Fin.succ)
      (Finset.univ.image Fin.succ) = ∅ := by
    unfold J
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    rw [Finset.mem_inter] at hi
    obtain ⟨j, rfl⟩ := hmemA i hi.1
    rw [cst_succ, cst_succ]; simp
  rw [hJ, Finset.card_empty, Finset.card_image_of_injective _ (Fin.succ_injective m),
    Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem Fn_lower : ∀ n : ℕ, 3 ≤ n →
    ¬ PEqualNP.MetaComplexity.HasCircuitSize n
      (fun v : Fin n → Bool =>
        ((List.ofFn v).headD false && (List.ofFn v).tail.any id) || (List.ofFn v).tail.all id)
      (2 * n - 3) := by
  intro n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := Fm_lower m (by omega) _ h
  omega

theorem succ_mem_img {m : ℕ} : ∀ i ∈ (Finset.univ.image Fin.succ : Finset (Fin (m + 1))),
    ∃ j : Fin m, i = j.succ := by
  intro i hi
  rw [Finset.mem_image] at hi
  obtain ⟨j, -, rfl⟩ := hi
  exact ⟨j, rfl⟩

theorem succ_mem_V {m : ℕ} : ∀ v ∈ V0 (Finset.univ.image Fin.succ : Finset (Fin (m + 1)))
    (Finset.univ.image Fin.succ), ∃ j : Fin m, v.2 = j.succ := by
  intro v hv
  rcases mem_V0.1 hv with ⟨-, h'⟩ | ⟨-, h'⟩
  · exact succ_mem_img _ h'
  · exact succ_mem_img _ h'

theorem succ_V_ne {m : ℕ} (hm : 2 ≤ m) : (V0 (Finset.univ.image Fin.succ : Finset (Fin (m + 1)))
    (Finset.univ.image Fin.succ)).Nonempty :=
  ⟨(false, (⟨0, by omega⟩ : Fin m).succ), mem_V0.2 (Or.inl ⟨rfl,
    Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩)⟩

theorem cst_J {m : ℕ} (a b : Bool) : J (cst m a false) (cst m b true) (Finset.univ.image Fin.succ)
    (Finset.univ.image Fin.succ) = ∅ := by
  unfold J
  rw [Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_inter] at hi
  obtain ⟨j, rfl⟩ := succ_mem_img i hi.1
  rw [cst_succ, cst_succ]; simp

theorem notFm_lower (m : ℕ) (hm : 2 ≤ m) (t : ℕ)
    (h : HasCircuitSize (m + 1) (fun v => !Fm m v) t) : 2 * m + 1 ≤ t := by
  have hbase : ∀ s : Bool, base (cst m true false) (cst m false true) s = cst m (!s) s := by
    intro s; cases s <;> rfl
  have h1 := two_point_pivot_nonmono_not (Fm m) (cst m true false) (cst m false true)
    (Finset.univ.image Fin.succ) (Finset.univ.image Fin.succ)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := succ_mem_img i hi
      rw [cst_succ, Fm_nb' m hm, Fm_cst m (by omega)]; simp)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := succ_mem_img i hi
      rw [cst_succ, Fm_nb' m hm, Fm_cst m (by omega)]; simp)
    0
    (fun h0 => by obtain ⟨j, e⟩ := succ_mem_img 0 h0; exact Fin.succ_ne_zero j e.symm)
    (fun h0 => by obtain ⟨j, e⟩ := succ_mem_img 0 h0; exact Fin.succ_ne_zero j e.symm)
    (succ_V_ne hm)
    (fun v hv => by
      obtain ⟨s, i⟩ := v
      obtain ⟨j, e⟩ := succ_mem_V _ hv
      simp only at e
      subst e
      show Fm m (Function.update (Function.update (base _ _ s) j.succ (!base _ _ s j.succ)) 0
        (!Function.update (base _ _ s) j.succ (!base _ _ s j.succ) 0)) ≠
        Fm m (Function.update (base _ _ s) j.succ (!base _ _ s j.succ))
      rw [hbase, cst_succ, Fm_nb m hm, Fm_nb' m hm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, cst_zero]
      cases s <;> simp)
    (fun c => by
      refine ⟨cst m c (!c), Function.update (cst m c (!c)) (⟨0, by omega⟩ : Fin m).succ (!!c),
        rfl, ?_, ?_⟩
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
      · rw [Fm_nb' m hm, Fm_cst m (by omega)]; cases c <;> simp)
    (cst m false false) (cst m true true)
    (fun i _ => by
      refine Fin.cases ?_ (fun k => ?_) i
      · rfl
      · exact cst_succ m true true k)
    (Fm_cst m (by omega) false false) (Fm_cst m (by omega) true true)
    t h
  rw [cst_J, Finset.card_empty, Finset.card_image_of_injective _ (Fin.succ_injective m),
    Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem notFn_lower : ∀ n : ℕ, 3 ≤ n →
    ¬ PEqualNP.MetaComplexity.HasCircuitSize n
      (fun v : Fin n → Bool =>
        !(((List.ofFn v).headD false && (List.ofFn v).tail.any id) || (List.ofFn v).tail.all id))
      (2 * n - 2) := by
  intro n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := notFm_lower m (by omega) _ h
  omega

def Mm (m : ℕ) (v : Fin (m + 1) → Bool) : Bool :=
  (List.ofFn v).tail.all id || (!(List.ofFn v).headD false && (List.ofFn v).tail.any id)

theorem Mm_eq (m : ℕ) (v : Fin (m + 1) → Bool) : Mm m v = Fm m (Function.update v 0 (!v 0)) := by
  have e : (fun i : Fin m => Function.update v 0 (!v 0) i.succ) = fun i => v i.succ :=
    funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
  unfold Mm Fm
  rw [List.ofFn_succ, List.ofFn_succ]
  simp only [List.headD_cons, List.tail_cons, Function.update_self]
  rw [e, Bool.or_comm]

theorem cst_upd (m : ℕ) (x0 y0 b : Bool) : Function.update (cst m x0 y0) 0 b = cst m b y0 := by
  unfold cst
  exact Fin.update_cons_zero _ _ _

theorem Mm_cst (m : ℕ) (hm : 1 ≤ m) (x0 y0 : Bool) : Mm m (cst m x0 y0) = y0 := by
  rw [Mm_eq, cst_upd, Fm_cst m hm]

theorem Mm_nb (m : ℕ) (hm : 2 ≤ m) (x0 y0 x1 : Bool) (j : Fin m) :
    Mm m (Function.update (Function.update (cst m x0 y0) j.succ (!y0)) 0 x1) = !x1 := by
  rw [Mm_eq, Function.update_idem, Function.update_self, Fm_nb m hm]

theorem Mm_nb' (m : ℕ) (hm : 2 ≤ m) (x0 y0 : Bool) (j : Fin m) :
    Mm m (Function.update (cst m x0 y0) j.succ (!y0)) = !x0 := by
  rw [Mm_eq, Function.update_of_ne (Fin.succ_ne_zero j).symm, cst_zero, Fm_nb m hm]

theorem Mm_lower (m : ℕ) (hm : 2 ≤ m) (t : ℕ) (h : HasCircuitSize (m + 1) (Mm m) t) :
    2 * m + 1 ≤ t := by
  have hbase : ∀ s : Bool, base (cst m false false) (cst m true true) s = cst m s s := by
    intro s; cases s <;> rfl
  have h1 := two_point_pivot_nonmono (Mm m) (cst m false false) (cst m true true)
    (Finset.univ.image Fin.succ) (Finset.univ.image Fin.succ)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := succ_mem_img i hi
      rw [cst_succ, Mm_nb' m hm, Mm_cst m (by omega)]; simp)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := succ_mem_img i hi
      rw [cst_succ, Mm_nb' m hm, Mm_cst m (by omega)]; simp)
    0
    (fun h0 => by obtain ⟨j, e⟩ := succ_mem_img 0 h0; exact Fin.succ_ne_zero j e.symm)
    (fun h0 => by obtain ⟨j, e⟩ := succ_mem_img 0 h0; exact Fin.succ_ne_zero j e.symm)
    (succ_V_ne hm)
    (fun v hv => by
      obtain ⟨s, i⟩ := v
      obtain ⟨j, e⟩ := succ_mem_V _ hv
      simp only at e
      subst e
      show Mm m (Function.update (Function.update (base _ _ s) j.succ (!base _ _ s j.succ)) 0
        (!Function.update (base _ _ s) j.succ (!base _ _ s j.succ) 0)) ≠
        Mm m (Function.update (base _ _ s) j.succ (!base _ _ s j.succ))
      rw [hbase, cst_succ, Mm_nb m hm, Mm_nb' m hm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, cst_zero]
      cases s <;> simp)
    (fun c => by
      refine ⟨cst m c c, Function.update (cst m c c) (⟨0, by omega⟩ : Fin m).succ (!c),
        rfl, ?_, ?_⟩
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
      · rw [Mm_nb' m hm, Mm_cst m (by omega)]; cases c <;> simp)
    (Function.update (cst m false false) (⟨0, by omega⟩ : Fin m).succ (!false))
    (Function.update (Function.update (cst m false false) (⟨0, by omega⟩ : Fin m).succ (!false))
      0 true)
    (fun i => by
      refine Fin.cases ?_ (fun k => ?_) i
      · intro _; exact Function.update_self _ _ _
      · intro hk
        rw [Function.update_of_ne (Fin.succ_ne_zero k)]; exact hk)
    (Mm_nb' m hm false false _) (Mm_nb m hm false false true _)
    t h
  have hJ : J (cst m false false) (cst m true true) (Finset.univ.image Fin.succ)
      (Finset.univ.image Fin.succ) = ∅ := cst_J false true
  rw [hJ, Finset.card_empty, Finset.card_image_of_injective _ (Fin.succ_injective m),
    Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem mux_lower : ∀ n : ℕ, 3 ≤ n →
    ¬ PEqualNP.MetaComplexity.HasCircuitSize n
      (fun v : Fin n → Bool =>
        (List.ofFn v).tail.all id || (!(List.ofFn v).headD false && (List.ofFn v).tail.any id))
      (2 * n - 2) := by
  intro n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := Mm_lower m (by omega) _ h
  omega

theorem main : ∀ n : ℕ, 3 ≤ n →
  ¬ PEqualNP.MetaComplexity.HasCircuitSize n
    (fun v : Fin n → Bool =>
      let inputs := List.ofFn v
      let x := inputs.headD false
      let o := inputs.tail.any id
      let a := inputs.tail.all id
      a || ((!x) && o))
    (2 * n - 2) :=
  mux_lower

end PEqualNP.Outside.L_meta_123072_aux

theorem PEqualNP.Outside.L_meta_123072 : ∀ n : ℕ, 3 ≤ n →
  ¬ PEqualNP.MetaComplexity.HasCircuitSize n
    (fun v : Fin n → Bool =>
      let inputs := List.ofFn v
      let x := inputs.headD false
      let o := inputs.tail.any id
      let a := inputs.tail.all id
      a || ((!x) && o))
    (2 * n - 2) :=
  PEqualNP.Outside.L_meta_123072_aux.main
