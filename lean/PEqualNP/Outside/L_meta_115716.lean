import PEqualNP.Defs

/-
Antipodal pair. For every n ≥ 2 and every pattern c : Fin n → Bool, neither
  A_c  = the input is c or the complement of c            nor
  A'_c = the input is neither c nor the complement of c
has a circuit with at most 2n - 1 AND/OR/NOT gates (fan-in two, every gate counted).
Corollaries: c constant gives all n inputs are equal (A_c) and NAE_n, not all inputs are equal (A'_c);
c alternating gives every two neighbouring inputs differ.
Proof: two-point bound at the points c and ¬c (every input is sensitive at both, all coordinates differ,
same value: 2n - 1 two-input gates) plus one NOT gate, since neither function is monotone.
-/

namespace PEqualNP.Outside.L_meta_115716_aux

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

def pairFn {n : ℕ} (c : Fin n → Bool) (v : Fin n → Bool) : Bool :=
  decide (v = c) || decide (v = fun i => !c i)

theorem pairFn_self {n : ℕ} (c : Fin n → Bool) : pairFn c c = true := by simp [pairFn]

theorem pairFn_compl {n : ℕ} (c : Fin n → Bool) : pairFn c (fun i => !c i) = true := by simp [pairFn]

theorem pairFn_nb {n : ℕ} (hn : 2 ≤ n) (c c' : Fin n → Bool)
    (hc : c' = c ∨ c' = fun i => !c i) (i : Fin n) :
    pairFn c (Function.update c' i (!c' i)) = false := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at hi; simp at hi⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at hi; simp at hi⟩
  have hi1 : Function.update c' i (!c' i) i = !c' i := Function.update_self _ _ _
  have hj1 : Function.update c' i (!c' i) j = c' j := Function.update_of_ne hj _ _
  unfold pairFn
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
  rcases hc with hc | hc
  · have hk : ∀ k, c' k = c k := fun k => by rw [hc]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have h : Function.update c' i (!c' i) i = c i := congrFun e i
      rw [hi1, hk i] at h; revert h; cases c i <;> decide
    · have h : Function.update c' i (!c' i) j = !c j := congrFun e j
      rw [hj1, hk j] at h; revert h; cases c j <;> decide
  · have hk : ∀ k, c' k = !c k := fun k => by rw [hc]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have h : Function.update c' i (!c' i) j = c j := congrFun e j
      rw [hj1, hk j] at h; revert h; cases c j <;> decide
    · have h : Function.update c' i (!c' i) i = !c i := congrFun e i
      rw [hi1, hk i] at h; revert h; cases c i <;> decide

theorem pair_core {n : ℕ} (f : (Fin n → Bool) → Bool) (c : Fin n → Bool) (b : Bool)
    (h1 : f c = b) (h2 : f (fun i => !c i) = b)
    (h3 : ∀ i, f (Function.update c i (!c i)) = !b)
    (h4 : ∀ i, f (Function.update (fun i => !c i) i (!!c i)) = !b)
    (x y : Fin n → Bool) (hxy : ∀ i, x i = true → y i = true) (hx : f x = true) (hy : f y = false)
    (t : ℕ) (h : HasCircuitSize n f t) : 2 * n ≤ t := by
  have hh := two_point_nonmono f c (fun i => !c i) Finset.univ Finset.univ
    (fun i _ => by rw [h3, h1]; cases b <;> decide)
    (fun i _ => by rw [h4, h2]; cases b <;> decide)
    x y hxy hx hy t h
  have hJ : J c (fun i => !c i) Finset.univ Finset.univ = ∅ := by
    unfold J
    rw [Finset.filter_eq_empty_iff]
    intro i _
    show ¬ c i = !c i
    cases c i <;> decide
  rw [hJ, if_pos (h1.trans h2.symm), Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hh
  omega

theorem low_point {n : ℕ} (hn : 2 ≤ n) (c : Fin n → Bool) :
    ∃ c' : Fin n → Bool, (c' = c ∨ c' = fun i => !c i) ∧ c' ⟨0, by omega⟩ = false := by
  by_cases h0 : c ⟨0, by omega⟩ = false
  · exact ⟨c, Or.inl rfl, h0⟩
  · exact ⟨fun i => !c i, Or.inr rfl, by simpa using h0⟩

theorem pair_lower : ∀ n : ℕ, 2 ≤ n → ∀ c : Fin n → Bool,
    ¬ PEqualNP.MetaComplexity.HasCircuitSize n
      (fun v : Fin n → Bool => decide (v = c) || decide (v = fun i => !c i))
      (2 * n - 1) := by
  intro n hn c h
  obtain ⟨c', hc', h0⟩ := low_point hn c
  have hfc : pairFn c c' = true := by
    rcases hc' with rfl | rfl
    · exact pairFn_self _
    · exact pairFn_compl _
  have := pair_core (pairFn c) c true (pairFn_self c) (pairFn_compl c)
    (fun i => pairFn_nb hn c c (Or.inl rfl) i)
    (fun i => pairFn_nb hn c (fun i => !c i) (Or.inr rfl) i)
    c' (Function.update c' ⟨0, by omega⟩ true)
    (fun i hi => by
      by_cases e : i = ⟨0, by omega⟩
      · rw [e, Function.update_self]
      · rw [Function.update_of_ne e]; exact hi)
    hfc
    (by
      have := pairFn_nb hn c c' hc' ⟨0, by omega⟩
      rw [h0] at this; exact this)
    _ h
  omega

theorem pair_not_lower : ∀ n : ℕ, 2 ≤ n → ∀ c : Fin n → Bool,
    ¬ PEqualNP.MetaComplexity.HasCircuitSize n
      (fun v : Fin n → Bool => !(decide (v = c) || decide (v = fun i => !c i)))
      (2 * n - 1) := by
  intro n hn c h
  obtain ⟨c', hc', h0⟩ := low_point hn c

  have hc'' : (fun i => !c' i) = c ∨ (fun i => !c' i) = fun i => !c i := by
    rcases hc' with rfl | rfl
    · exact Or.inr rfl
    · left; funext i; simp
  have hfc : pairFn c (fun i => !c' i) = true := by
    rcases hc'' with e | e
    · rw [e]; exact pairFn_self _
    · rw [e]; exact pairFn_compl _
  have hnb := pairFn_nb hn c (fun i => !c' i) hc'' ⟨0, by omega⟩
  have := pair_core (fun v => !pairFn c v) c false
    (by show (!pairFn c c) = false; rw [pairFn_self]; rfl)
    (by show (!pairFn c (fun i => !c i)) = false; rw [pairFn_compl]; rfl)
    (fun i => by show (!pairFn c _) = !false; rw [pairFn_nb hn c c (Or.inl rfl) i])
    (fun i => by
      show (!pairFn c _) = !false
      rw [pairFn_nb hn c (fun i => !c i) (Or.inr rfl) i])
    (Function.update (fun i => !c' i) ⟨0, by omega⟩ (!!c' ⟨0, by omega⟩)) (fun i => !c' i)
    (fun i hi => by
      by_cases e : i = ⟨0, by omega⟩
      · rw [e]; simp [h0]
      · rw [Function.update_of_ne e] at hi; exact hi)
    (by show (!pairFn c _) = true; rw [hnb]; rfl)
    (by show (!pairFn c _) = false; rw [hfc]; rfl)
    _ h
  omega

theorem pair_both : ∀ n : ℕ, 2 ≤ n → ∀ c : Fin n → Bool,
    ¬ PEqualNP.MetaComplexity.HasCircuitSize n
        (fun v : Fin n → Bool => decide (v = c) || decide (v = fun i => !c i))
        (2 * n - 1) ∧
    ¬ PEqualNP.MetaComplexity.HasCircuitSize n
        (fun v : Fin n → Bool => !(decide (v = c) || decide (v = fun i => !c i)))
        (2 * n - 1) :=
  fun n hn c => ⟨pair_lower n hn c, pair_not_lower n hn c⟩

end PEqualNP.Outside.L_meta_115716_aux

theorem PEqualNP.Outside.L_meta_115716 : ∀ n : ℕ, 2 ≤ n → ∀ c : Fin n → Bool,
  ¬ PEqualNP.MetaComplexity.HasCircuitSize n
    (fun v : Fin n → Bool => decide (v = c) || decide (v = fun i => !c i)) (2 * n - 1) ∧
  ¬ PEqualNP.MetaComplexity.HasCircuitSize n
    (fun v : Fin n → Bool => !(decide (v = c) || decide (v = fun i => !c i))) (2 * n - 1) :=
  PEqualNP.Outside.L_meta_115716_aux.pair_both
