import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123074_aux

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

def isNot : Gate → Bool
  | ⟨.not, _⟩ => true
  | _ => false

theorem rise_fall (u : ℕ → Bool) : ∀ m : ℕ,
    ((Finset.range m).filter (fun i => u i = false ∧ u (i + 1) = true)).card +
        (if u 0 = true then 1 else 0) =
      ((Finset.range m).filter (fun i => u i = true ∧ u (i + 1) = false)).card +
        (if u m = true then 1 else 0)
  | 0 => by simp
  | m + 1 => by
    have ih := rise_fall u m
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    cases h1 : u m <;> cases h2 : u (m + 1) <;> simp [h1, h2] at ih ⊢ <;> omega

def MInv (m : ℕ) (B : Finset ℕ) (W : ℕ → List Bool) : Prop :=
  ∀ i, i < m → i ∉ B → ∀ k, (W i).getD k false = true → (W (i + 1)).getD k false = true

theorem minv_snoc {m : ℕ} {B : Finset ℕ} {W : ℕ → List Bool} {L : ℕ} (hL : ∀ i, (W i).length = L)
    (h : MInv m B W) (v : ℕ → Bool) (hv : ∀ i, i < m → i ∉ B → v i = true → v (i + 1) = true) :
    MInv m B (fun i => W i ++ [v i]) := by
  intro i hi hB k
  show (W i ++ [v i]).getD k false = true → (W (i + 1) ++ [v (i + 1)]).getD k false = true
  rcases lt_trichotomy k L with hk | hk | hk
  · rw [List.getD_append _ _ _ _ (by rw [hL]; exact hk), List.getD_append _ _ _ _ (by rw [hL]; exact hk)]
    exact h i hi hB k
  · rw [List.getD_append_right _ _ _ _ (by rw [hL]; omega),
      List.getD_append_right _ _ _ _ (by rw [hL]; omega)]
    simp only [hL, hk, Nat.sub_self, List.getD_cons_zero]
    exact hv i hi hB
  · rw [List.getD_eq_default _ _ (by simp [hL]; omega)]; simp

theorem minv_mono {m : ℕ} {B B' : Finset ℕ} {W : ℕ → List Bool} (hB : B ⊆ B') (h : MInv m B W) :
    MInv m B' W := fun i hi hn => h i hi (fun hc => hn (hB hc))

theorem not_step {m : ℕ} {B : Finset ℕ} (u : ℕ → Bool)
    (hu : ∀ i, i < m → i ∉ B → u i = true → u (i + 1) = true) :
    ∃ B' : Finset ℕ, B ⊆ B' ∧ B'.card + 1 ≤ (B.card + 1) * 2 ∧
      ∀ i, i < m → i ∉ B' → (!u i) = true → (!u (i + 1)) = true := by
  classical
  refine ⟨B ∪ (Finset.range m).filter (fun i => u i = false ∧ u (i + 1) = true),
    Finset.subset_union_left, ?_, ?_⟩
  · have h1 := rise_fall u m
    have h2 : (Finset.range m).filter (fun i => u i = true ∧ u (i + 1) = false) ⊆ B := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      by_contra hc
      have := hu i hi.1 hc hi.2.1
      rw [hi.2.2] at this; cases this
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_union_le B ((Finset.range m).filter (fun i => u i = false ∧ u (i + 1) = true))
    have h5 : (if u m = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  · intro i hi hB hv
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hB
    cases h1 : u (i + 1)
    · rfl
    · exfalso
      exact hB (Or.inr ⟨hi, by simpa using hv, h1⟩)

theorem isNot_iff (g : Gate) : isNot g = true ↔ g.op = GateOp.not := by
  obtain ⟨op, ins⟩ := g
  cases op <;> simp [isNot]

theorem markov_core (m : ℕ) : ∀ (gs : List Gate) (W : ℕ → List Bool) (B : Finset ℕ) (L : ℕ),
    (∀ g ∈ gs, Fan2 g) → (∀ i, (W i).length = L) → MInv m B W →
    ∃ B' : Finset ℕ, MInv m B' (fun i => wiresL gs (W i)) ∧
      B'.card + 1 ≤ (B.card + 1) * 2 ^ gs.countP isNot
  | [], W, B, _, _, _, h => ⟨B, h, by simp⟩
  | g :: gs, W, B, L, hg, hL, h => by
    have hL' : ∀ i, (stepW (W i) g).length = L + 1 := fun i => by simp [stepW, hL]
    have hgs : ∀ g' ∈ gs, Fan2 g' := fun g' h' => hg g' (List.mem_cons_of_mem _ h')
    have hop := (hg g List.mem_cons_self).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    by_cases hn : g.op = GateOp.not
    ·
      have hcount : (g :: gs).countP isNot = gs.countP isNot + 1 :=
        List.countP_cons_of_pos ((isNot_iff g).2 hn)
      let u : ℕ → Bool := fun i => (g.inputs.map fun j => (W i).getD j false).headD false
      have hu : ∀ i, i < m → i ∉ B → u i = true → u (i + 1) = true := by
        intro i hi hB
        show (g.inputs.map fun j => (W i).getD j false).headD false = true →
          (g.inputs.map fun j => (W (i + 1)).getD j false).headD false = true
        cases g.inputs with
        | nil => simp
        | cons a l => simpa using h i hi hB a
      obtain ⟨B1, hB1, hc1, hv⟩ := not_step u hu
      have hI : MInv m B1 (fun i => stepW (W i) g) := by
        have e : (fun i => stepW (W i) g) = fun i => W i ++ [!u i] := by
          funext i; simp only [stepW, hn]; rfl
        rw [e]
        exact minv_snoc hL (minv_mono hB1 h) _ hv
      obtain ⟨B', hI', hc'⟩ := markov_core m gs _ B1 (L + 1) hgs hL' hI
      refine ⟨B', hI', ?_⟩
      rw [hcount, pow_succ]
      calc B'.card + 1 ≤ (B1.card + 1) * 2 ^ gs.countP isNot := hc'
        _ ≤ ((B.card + 1) * 2) * 2 ^ gs.countP isNot := Nat.mul_le_mul_right _ hc1
        _ = (B.card + 1) * (2 ^ gs.countP isNot * 2) := by ring
    ·
      have hcount : (g :: gs).countP isNot = gs.countP isNot :=
        List.countP_cons_of_neg (by rw [isNot_iff]; exact hn)
      have hI : MInv m B (fun i => stepW (W i) g) := by
        refine minv_snoc hL h _ ?_
        intro i hi hB
        rcases hop with e | e | e
        · rw [e]; exact all_mono _ _ (h i hi hB) g.inputs
        · rw [e]; exact any_mono _ _ (h i hi hB) g.inputs
        · exact absurd e hn
      obtain ⟨B', hI', hc'⟩ := markov_core m gs _ B (L + 1) hgs hL' hI
      exact ⟨B', hI', by rw [hcount]; exact hc'⟩

variable {n : ℕ}

theorem markov (f : (Fin n → Bool) → Bool) (C : Circuit) (hC : FanInTwo C)
    (hf : ∀ x, C.eval (List.ofFn x) = f x) (m : ℕ) (x : ℕ → Fin n → Bool)
    (hx : ∀ i, i < m → ∀ k, x i k = true → x (i + 1) k = true) :
    ((Finset.range m).filter (fun i => f (x i) = true ∧ f (x (i + 1)) = false)).card + 1 ≤
      2 ^ C.gates.countP isNot := by
  have h0 : MInv m ∅ (fun i => List.ofFn (x i)) := by
    intro i hi _ k
    by_cases hk : k < n
    · rw [getD_ofFn (x i) ⟨k, hk⟩ false, getD_ofFn (x (i + 1)) ⟨k, hk⟩ false]; exact hx i hi _
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp
  obtain ⟨B', hI, hc⟩ := markov_core m C.gates (fun i => List.ofFn (x i)) ∅ n hC (fun i => by simp) h0
  have hsub : (Finset.range m).filter (fun i => f (x i) = true ∧ f (x (i + 1)) = false) ⊆ B' := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    by_contra hcn
    have h1 : C.eval (List.ofFn (x i)) = true → C.eval (List.ofFn (x (i + 1))) = true :=
      hI i hi.1 hcn C.output
    rw [hf, hf] at h1
    have := h1 hi.2.1
    rw [hi.2.2] at this; cases this
  have := Finset.card_le_card hsub
  simp only [Finset.card_empty, zero_add, one_mul] at hc
  omega

theorem markov_count (f : (Fin n → Bool) → Bool) (C : Circuit) (hC : FanInTwo C)
    (hf : ∀ x, C.eval (List.ofFn x) = f x) (m : ℕ) (x : ℕ → Fin n → Bool)
    (hx : ∀ i, i < m → ∀ k, x i k = true → x (i + 1) k = true) (t : ℕ)
    (hD : 2 ^ t ≤ ((Finset.range m).filter (fun i => f (x i) = true ∧ f (x (i + 1)) = false)).card) :
    t + 1 ≤ C.gates.countP isNot := by
  have h := markov f C hC hf m x hx
  have : 2 ^ t < 2 ^ C.gates.countP isNot := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this

theorem bin_not_le : ∀ gs : List Gate, gs.countP isBin + gs.countP isNot ≤ gs.length
  | [] => by simp
  | g :: gs => by
    have ih := bin_not_le gs
    by_cases hn : isNot g = true
    · rw [List.countP_cons_of_pos hn,
        List.countP_cons_of_neg (by rw [isBin_not ((isNot_iff g).1 hn)]; simp)]
      simp only [List.length_cons]; omega
    · have := @List.countP_le_length _ isBin [g]
      rw [List.countP_cons_of_neg hn, List.countP_cons]
      simp only [List.length_cons]
      split_ifs <;> omega

theorem two_point_markov (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (m : ℕ) (x : ℕ → Fin n → Bool)
    (hx : ∀ i, i < m → ∀ k, x i k = true → x (i + 1) k = true) (t : ℕ)
    (hD : 2 ^ t ≤ ((Finset.range m).filter (fun i => f (x i) = true ∧ f (x (i + 1)) = false)).card)
    (s : ℕ) (h : HasCircuitSize n f s) :
    A.card + B.card + (t + 1) ≤ (J p q A B).card + (if f p = f q then 1 else 2) + s := by
  obtain ⟨C, hC, hs, hf⟩ := h
  have h1 := two_point_bin f p q A B hA hB C hC hf
  have h2 := markov_count f C hC hf m x hx t hD
  have h3 := bin_not_le C.gates
  unfold Circuit.size at hs
  omega

def chain4 {α : Type} (z0 z1 z2 z3 : α) : ℕ → α
  | 0 => z0
  | 1 => z1
  | 2 => z2
  | _ => z3

theorem two_not (f : (Fin n → Bool) → Bool) (C : Circuit) (hC : FanInTwo C)
    (hf : ∀ x, C.eval (List.ofFn x) = f x) (z0 z1 z2 z3 : Fin n → Bool)
    (h01 : ∀ k, z0 k = true → z1 k = true) (h12 : ∀ k, z1 k = true → z2 k = true)
    (h23 : ∀ k, z2 k = true → z3 k = true)
    (f0 : f z0 = true) (f1 : f z1 = false) (f2 : f z2 = true) (f3 : f z3 = false) :
    2 ≤ C.gates.countP isNot := by
  refine markov_count f C hC hf 3 (chain4 z0 z1 z2 z3) ?_ 1 ?_
  · intro i hi k
    match i, hi with
    | 0, _ => exact h01 k
    | 1, _ => exact h12 k
    | 2, _ => exact h23 k
  · have hsub : ({0, 2} : Finset ℕ) ⊆ (Finset.range 3).filter
        (fun i => f (chain4 z0 z1 z2 z3 i) = true ∧ f (chain4 z0 z1 z2 z3 (i + 1)) = false) := by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl
      · exact ⟨by norm_num, f0, f1⟩
      · exact ⟨by norm_num, f2, f3⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (by norm_num)] at this
    simpa using this

theorem two_point_two_not (f : (Fin n → Bool) → Bool) (p q : Fin n → Bool) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, f (Function.update p i (!p i)) ≠ f p)
    (hB : ∀ i ∈ B, f (Function.update q i (!q i)) ≠ f q)
    (z0 z1 z2 z3 : Fin n → Bool)
    (h01 : ∀ k, z0 k = true → z1 k = true) (h12 : ∀ k, z1 k = true → z2 k = true)
    (h23 : ∀ k, z2 k = true → z3 k = true)
    (f0 : f z0 = true) (f1 : f z1 = false) (f2 : f z2 = true) (f3 : f z3 = false)
    (s : ℕ) (h : HasCircuitSize n f s) :
    A.card + B.card + 2 ≤ (J p q A B).card + (if f p = f q then 1 else 2) + s := by
  obtain ⟨C, hC, hs, hf⟩ := h
  have h1 := two_point_bin f p q A B hA hB C hC hf
  have h2 := two_not f C hC hf z0 z1 z2 z3 h01 h12 h23 f0 f1 f2 f3
  have h3 := bin_not_le C.gates
  unfold Circuit.size at hs
  omega

def Gf (g : Bool → Bool → Bool → Bool) (m : ℕ) (v : Fin (m + 1) → Bool) : Bool :=
  g ((List.ofFn v).headD false) ((List.ofFn v).tail.all id) ((List.ofFn v).tail.any id)

theorem Gf_eq (g : Bool → Bool → Bool → Bool) (m : ℕ) (v : Fin (m + 1) → Bool) :
    Gf g m v = g (v 0) ((List.ofFn fun j : Fin m => v j.succ).all id)
      ((List.ofFn fun j : Fin m => v j.succ).any id) := by
  unfold Gf
  rw [List.ofFn_succ]
  rfl

theorem all_ofFn_eq {m : ℕ} (w : Fin m → Bool) (b : Bool) (h : ∀ j, w j = b) (hm : 1 ≤ m) :
    (List.ofFn w).all id = b ∧ (List.ofFn w).any id = b := by
  have e : w = fun _ => b := funext h
  subst e
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  cases b <;> simp [List.ofFn_succ]

theorem mixed_ofFn {m : ℕ} (w : Fin m → Bool) (j j' : Fin m) (h : w j ≠ w j') :
    (List.ofFn w).all id = false ∧ (List.ofFn w).any id = true := by
  constructor
  · rw [← Bool.not_eq_true, List.all_eq_true]
    intro hall
    have h1 := hall (w j) ((List.mem_ofFn' w _).2 ⟨j, rfl⟩)
    have h2 := hall (w j') ((List.mem_ofFn' w _).2 ⟨j', rfl⟩)
    simp only [id] at h1 h2
    exact h (h1.trans h2.symm)
  · rw [List.any_eq_true]
    cases hj : w j
    · cases hj' : w j'
      · rw [hj, hj'] at h; exact absurd rfl h
      · exact ⟨true, (List.mem_ofFn' w _).2 ⟨j', hj'⟩, rfl⟩
    · exact ⟨true, (List.mem_ofFn' w _).2 ⟨j, hj⟩, rfl⟩

def pc (m : ℕ) (x0 y0 : Bool) : Fin (m + 1) → Bool := Fin.cons x0 (fun _ => y0)

theorem pc_zero (m : ℕ) (x0 y0 : Bool) : pc m x0 y0 0 = x0 := rfl

theorem pc_succ (m : ℕ) (x0 y0 : Bool) (j : Fin m) : pc m x0 y0 j.succ = y0 := by
  simp [pc]

theorem Gf_pc (g : Bool → Bool → Bool → Bool) (m : ℕ) (hm : 1 ≤ m) (x0 y0 : Bool) :
    Gf g m (pc m x0 y0) = g x0 y0 y0 := by
  rw [Gf_eq]
  obtain ⟨h1, h2⟩ := all_ofFn_eq (fun j : Fin m => pc m x0 y0 j.succ) y0 (pc_succ m x0 y0) hm
  rw [h1, h2]; rfl

theorem Gf_pc_x (g : Bool → Bool → Bool → Bool) (m : ℕ) (hm : 1 ≤ m) (x0 y0 x1 : Bool) :
    Gf g m (Function.update (pc m x0 y0) 0 x1) = g x1 y0 y0 := by
  have : Function.update (pc m x0 y0) 0 x1 = pc m x1 y0 := Fin.update_cons_zero _ _ _
  rw [this, Gf_pc g m hm]

theorem Gf_nb (g : Bool → Bool → Bool → Bool) (m : ℕ) (hm : 2 ≤ m) (x0 y0 : Bool) (j : Fin m) :
    Gf g m (Function.update (pc m x0 y0) j.succ (!y0)) = g x0 false true := by
  obtain ⟨j', hj'⟩ : ∃ j' : Fin m, j' ≠ j := by
    by_cases hi : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at hi; simp at hi⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at hi; simp at hi⟩
  rw [Gf_eq, Function.update_of_ne (Fin.succ_ne_zero j).symm]
  have hj : Function.update (pc m x0 y0) j.succ (!y0) j.succ = !y0 := Function.update_self _ _ _
  have hk : Function.update (pc m x0 y0) j.succ (!y0) j'.succ = y0 := by
    rw [Function.update_of_ne (fun e => hj' (Fin.succ_injective m e)), pc_succ]
  obtain ⟨h1, h2⟩ := mixed_ofFn (fun k : Fin m => Function.update (pc m x0 y0) j.succ (!y0) k.succ)
    j j' (by show Function.update (pc m x0 y0) j.succ (!y0) j.succ ≠ _; rw [hj, hk]; cases y0 <;> simp)
  rw [h1, h2]; rfl

theorem pc_le (m : ℕ) (x0 y0 x1 y1 : Bool) (hx : x0 = true → x1 = true) (hy : y0 = true → y1 = true) :
    ∀ k, pc m x0 y0 k = true → pc m x1 y1 k = true := by
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · exact hx
  · rw [pc_succ, pc_succ]; exact hy

theorem Gf_lower (g : Bool → Bool → Bool → Bool) (m : ℕ) (hm : 2 ≤ m) (xp xq yp : Bool)
    (hpy : g xp false true ≠ g xp yp yp)
    (hqy : g xq false true ≠ g xq (!yp) (!yp))
    (hqx : g (!xq) (!yp) (!yp) ≠ g xq (!yp) (!yp))
    (hc : g xp yp yp = g xq (!yp) (!yp))
    (z1 z2 : Fin (m + 1) → Bool)
    (h01 : ∀ k, pc m false false k = true → z1 k = true) (h12 : ∀ k, z1 k = true → z2 k = true)
    (h23 : ∀ k, z2 k = true → pc m true true k = true)
    (f0 : g false false false = true) (f1 : Gf g m z1 = false) (f2 : Gf g m z2 = true)
    (f3 : g true true true = false)
    (t : ℕ) (h : HasCircuitSize (m + 1) (Gf g m) t) : 2 * m + 2 ≤ t := by
  have h1 := two_point_two_not (Gf g m) (pc m xp yp) (pc m xq (!yp))
    (Finset.univ.image Fin.succ) Finset.univ
    (fun i hi => by
      rw [Finset.mem_image] at hi
      obtain ⟨j, -, rfl⟩ := hi
      rw [pc_succ, Gf_nb g m hm, Gf_pc g m (by omega)]; exact hpy)
    (fun i _ => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [pc_zero, Gf_pc_x g m (by omega), Gf_pc g m (by omega)]; exact hqx
      · rw [pc_succ, Gf_nb g m hm, Gf_pc g m (by omega)]; exact hqy)
    (pc m false false) z1 z2 (pc m true true) h01 h12 h23
    (by rw [Gf_pc g m (by omega)]; exact f0) f1 f2 (by rw [Gf_pc g m (by omega)]; exact f3) t h
  have hJ : J (pc m xp yp) (pc m xq (!yp)) (Finset.univ.image Fin.succ) Finset.univ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [J, Finset.mem_filter, Finset.mem_inter, Finset.mem_image] at hi
    obtain ⟨⟨⟨j, -, rfl⟩, -⟩, he⟩ := hi
    rw [pc_succ, pc_succ] at he
    cases yp <;> simp at he
  rw [hJ, Finset.card_empty, Finset.card_image_of_injective _ (Fin.succ_injective m),
    Gf_pc g m (by omega), Gf_pc g m (by omega)] at h1
  simp only [Finset.card_univ, Fintype.card_fin, hc, ↓reduceIte] at h1
  omega

theorem chainA (g : Bool → Bool → Bool → Bool) (m : ℕ) (hm : 2 ≤ m) :
    ∃ z1 z2 : Fin (m + 1) → Bool, (∀ k, pc m false false k = true → z1 k = true) ∧
      (∀ k, z1 k = true → z2 k = true) ∧ (∀ k, z2 k = true → pc m true true k = true) ∧
      Gf g m z1 = g false false true ∧ Gf g m z2 = g false true true := by
  refine ⟨Function.update (pc m false false) (⟨0, by omega⟩ : Fin m).succ (!false), pc m false true,
    ?_, ?_, pc_le m _ _ _ _ (fun h => by cases h) (fun h => h), Gf_nb g m hm _ _ _,
    Gf_pc g m (by omega) _ _⟩
  · intro k hk
    refine Fin.cases (fun hk => ?_) (fun j hk => ?_) k hk
    · exact absurd hk (by simp [pc_zero])
    · rw [pc_succ] at hk; cases hk
  · intro k
    refine Fin.cases (fun hk => ?_) (fun j _ => pc_succ m false true j) k
    rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, pc_zero] at hk; cases hk

theorem K3_lower (m : ℕ) (hm : 2 ≤ m) (t : ℕ)
    (h : HasCircuitSize (m + 1) (Gf (fun x a o => !o || (!x && a)) m) t) : 2 * m + 2 ≤ t := by
  obtain ⟨z1, z2, h01, h12, h23, e1, e2⟩ := chainA (fun x a o => !o || (!x && a)) m hm
  exact Gf_lower _ m hm false false false (by decide) (by decide) (by decide) (by decide) z1 z2
    h01 h12 h23 (by decide) (by rw [e1]; decide) (by rw [e2]; decide) (by decide) t h

theorem main : ∀ n : ℕ, 3 ≤ n →
  ¬ PEqualNP.MetaComplexity.HasCircuitSize n
    (fun v : Fin n → Bool =>
      let inputs := List.ofFn v
      let x := inputs.headD false
      let o := inputs.tail.any id
      let a := inputs.tail.all id
      (!o) || ((!x) && a))
    (2 * n - 1) := by
  intro n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := K3_lower m (by omega) _ h
  omega

end PEqualNP.Outside.L_meta_123074_aux

theorem PEqualNP.Outside.L_meta_123074 : ∀ n : ℕ, 3 ≤ n →
  ¬ PEqualNP.MetaComplexity.HasCircuitSize n
    (fun v : Fin n → Bool =>
      let inputs := List.ofFn v
      let x := inputs.headD false
      let o := inputs.tail.any id
      let a := inputs.tail.all id
      (!o) || ((!x) && a))
    (2 * n - 1) :=
  PEqualNP.Outside.L_meta_123074_aux.main
