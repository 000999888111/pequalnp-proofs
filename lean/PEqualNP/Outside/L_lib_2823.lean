import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2823_aux

abbrev V (n : Nat) := Fin (n + 1) × Fin (n + 1)
abbrev E (n : Nat) := (Fin n × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin n)
abbrev Lit (n : Nat) := PEqualNP.ProofComplexity.Literal (E n)

def src {n : Nat} : E n → V n
  | .inl (i, j) => (i.castSucc, j)
  | .inr (i, j) => (i, j.castSucc)

def dst {n : Nat} : E n → V n
  | .inl (i, j) => (i.succ, j)
  | .inr (i, j) => (i, j.succ)

def par {n : Nat} (v : V n) : Nat := (v.1.val + v.2.val) % 2

def h0 {n : Nat} (v : V n) : Int := (par v : Int)

lemma par_src_ne_dst {n : Nat} (e : E n) : par (src e) ≠ par (dst e) := by
  cases e with
  | inl p =>
    rcases p with ⟨i, j⟩
    simp [par, src, dst]
    omega
  | inr p =>
    rcases p with ⟨i, j⟩
    simp [par, src, dst]
    omega

def gradient {n : Nat} (x : E n → Bool) : Prop :=
  ∃ h : V n → Int,
    (∀ i : Fin n, ∀ j : Fin (n + 1),
      h (i.succ, j) - h (i.castSucc, j) = (if x (.inl (i, j)) then 1 else -1)) ∧
    (∀ i : Fin (n + 1), ∀ j : Fin n,
      h (i, j.succ) - h (i, j.castSucc) = (if x (.inr (i, j)) then 1 else -1))

lemma gradient_iff {n : Nat} (x : E n → Bool) :
    gradient x ↔ ∃ h : V n → Int, ∀ e : E n, h (dst e) - h (src e) = if x e then 1 else -1 := by
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, fun e => ?_⟩
    cases e with
    | inl p => exact h1 p.1 p.2
    | inr p => exact h2 p.1 p.2
  · rintro ⟨h, hh⟩
    exact ⟨h, fun i j => hh (.inl (i, j)), fun i j => hh (.inr (i, j))⟩

def fits {n : Nat} (P : Finset (Lit n)) (x : E n → Bool) : Prop :=
  ∀ l ∈ P, x l.1 = l.2

def core {n : Nat} (P : Finset (Lit n)) : Prop :=
  (∃ x, fits P x) ∧ (¬ ∃ x, gradient x ∧ fits P x) ∧
    ∀ l ∈ P, ∃ x, gradient x ∧ fits (P.erase l) x

def GridAdj {n : Nat} (u v : V n) : Prop :=
  ∃ e : E n, (u = src e ∧ v = dst e) ∨ (u = dst e ∧ v = src e)

lemma gridAdj_symm {n : Nat} {u v : V n} (h : GridAdj u v) : GridAdj v u := by
  rcases h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, Or.inl ⟨rfl, rfl⟩⟩

lemma gridAdj_par {n : Nat} {u v : V n} (h : GridAdj u v) : par u ≠ par v := by
  rcases h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact par_src_ne_dst e
  · exact (par_src_ne_dst e).symm

def Step {n : Nat} (P : Finset (Lit n)) (u v : V n) (c : Int) : Prop :=
  (c = 1 ∧ GridAdj u v) ∨
  (c = -1 ∧ ∃ l ∈ P, (l.2 = true ∧ u = dst l.1 ∧ v = src l.1) ∨ (l.2 = false ∧ u = src l.1 ∧ v = dst l.1))

lemma step_par {n : Nat} {P : Finset (Lit n)} {u v : V n} {c : Int}
    (h : Step P u v c) : par u ≠ par v ∧ (c = 1 ∨ c = -1) := by
  rcases h with ⟨rfl, hg⟩ | ⟨rfl, l, _, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
  · exact ⟨gridAdj_par hg, Or.inl rfl⟩
  · exact ⟨(par_src_ne_dst l.1).symm, Or.inr rfl⟩
  · exact ⟨par_src_ne_dst l.1, Or.inr rfl⟩

lemma gradient_of_potential {n : Nat} {P : Finset (Lit n)} (h : V n → Int)
    (hpar : ∀ v, h v % 2 = (par v : Int))
    (hstep : ∀ u v c, Step P u v c → h v ≤ h u + c) :
    ∃ x, gradient x ∧ fits P x := by
  let x : E n → Bool := fun e => decide (h (dst e) - h (src e) = 1)
  have hdiff : ∀ e : E n, h (dst e) - h (src e) = 1 ∨ h (dst e) - h (src e) = -1 := by
    intro e
    have h1 := hstep (src e) (dst e) 1 (Or.inl ⟨rfl, ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩)
    have h2 := hstep (dst e) (src e) 1 (Or.inl ⟨rfl, ⟨e, Or.inr ⟨rfl, rfl⟩⟩⟩)
    have hp1 := hpar (src e)
    have hp2 := hpar (dst e)
    have hne := par_src_ne_dst e
    have hr1 : par (src e) = 0 ∨ par (src e) = 1 := by simp [par]; omega
    have hr2 : par (dst e) = 0 ∨ par (dst e) = 1 := by simp [par]; omega
    omega
  refine ⟨x, (gradient_iff x).2 ⟨h, fun e => ?_⟩, fun l hl => ?_⟩
  · rcases hdiff e with he | he <;> simp [x, he]
  · cases hb : l.2
    · have hle := hstep (src l.1) (dst l.1) (-1) (Or.inr ⟨rfl, l, hl, Or.inr ⟨hb, rfl, rfl⟩⟩)
      have : h (dst l.1) - h (src l.1) ≠ 1 := by omega
      simp [x, this]
    · have hle := hstep (dst l.1) (src l.1) (-1) (Or.inr ⟨rfl, l, hl, Or.inl ⟨hb, rfl, rfl⟩⟩)
      have : h (dst l.1) - h (src l.1) = 1 := by
        rcases hdiff l.1 with he | he <;> omega
      simp [x, this]

inductive Walk {n : Nat} (P : Finset (Lit n)) : V n → V n → Type
  | nil (u : V n) : Walk P u u
  | cons {u v w : V n} {c : Int} (hs : Step P u v c) (rest : Walk P v w) : Walk P u w

def Walk.len {n : Nat} {P : Finset (Lit n)} : ∀ {u w : V n}, Walk P u w → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ r => r.len + 1

def Walk.cost {n : Nat} {P : Finset (Lit n)} : ∀ {u w : V n}, Walk P u w → Int
  | _, _, .nil _ => 0
  | _, _, @Walk.cons _ _ _ _ _ c _ r => c + r.cost

def Walk.append {n : Nat} {P : Finset (Lit n)} :
    ∀ {u v w : V n}, Walk P u v → Walk P v w → Walk P u w
  | _, _, _, .nil _, w2 => w2
  | _, _, _, .cons hs r, w2 => .cons hs (r.append w2)

lemma Walk.len_append {n : Nat} {P : Finset (Lit n)} {u v w : V n}
    (w1 : Walk P u v) (w2 : Walk P v w) : (w1.append w2).len = w1.len + w2.len := by
  induction w1 with
  | nil _ => simp [Walk.append, Walk.len]
  | cons _ r ih => simp [Walk.append, Walk.len, ih]; omega

lemma Walk.cost_append {n : Nat} {P : Finset (Lit n)} {u v w : V n}
    (w1 : Walk P u v) (w2 : Walk P v w) : (w1.append w2).cost = w1.cost + w2.cost := by
  induction w1 with
  | nil _ => simp [Walk.append, Walk.cost]
  | cons _ r ih => simp [Walk.append, Walk.cost, ih]; omega

def Walk.verts {n : Nat} {P : Finset (Lit n)} : ∀ {u w : V n}, Walk P u w → List (V n)
  | u, _, .nil _ => [u]
  | u, _, .cons _ r => u :: r.verts

lemma Walk.verts_length {n : Nat} {P : Finset (Lit n)} {u w : V n} (wk : Walk P u w) :
    wk.verts.length = wk.len + 1 := by
  induction wk with
  | nil _ => rfl
  | cons _ r ih => simp [Walk.verts, Walk.len, ih]

lemma Walk.par_parity {n : Nat} {P : Finset (Lit n)} {u w : V n} (wk : Walk P u w) :
    (par u + wk.len) % 2 = par w := by
  induction wk with
  | nil u => simp [Walk.len, par]
  | @cons u v w c hs r ih =>
    have hne := (step_par hs).1
    have hp1 : par u = 0 ∨ par u = 1 := by simp [par]; omega
    have hp2 : par v = 0 ∨ par v = 1 := by simp [par]; omega
    simp only [Walk.len]
    omega

lemma Walk.cost_parity {n : Nat} {P : Finset (Lit n)} {u w : V n} (wk : Walk P u w) :
    (h0 u + wk.cost) % 2 = (par w : Int) := by
  induction wk with
  | nil u =>
    simp [Walk.cost, h0, par]
  | @cons u v w c hs r ih =>
    have ⟨hne, hc⟩ := step_par hs
    have hp1 : par u = 0 ∨ par u = 1 := by simp [par]; omega
    have hp2 : par v = 0 ∨ par v = 1 := by simp [par]; omega
    simp only [Walk.cost]
    have hstep : (h0 u + c) % 2 = (par v : Int) := by
      simp only [h0]; rcases hc with rfl | rfl <;> omega
    have hmod : (h0 u + (c + r.cost)) % 2 = (h0 v + r.cost) % 2 := by
      simp only [h0] at hstep ⊢
      omega
    rw [hmod]
    exact ih

lemma Walk.split_mem {n : Nat} {P : Finset (Lit n)} {u w : V n} (wk : Walk P u w)
    {x : V n} (hx : x ∈ wk.verts) :
    ∃ (w1 : Walk P u x) (w2 : Walk P x w),
      w1.len + w2.len = wk.len ∧ w1.cost + w2.cost = wk.cost := by
  induction wk with
  | nil u =>
    simp [Walk.verts] at hx
    rcases hx with rfl
    exact ⟨Walk.nil x, Walk.nil x, by simp [Walk.len], by simp [Walk.cost]⟩
  | @cons u v w c hs r ih =>
    simp [Walk.verts] at hx
    rcases hx with rfl | hr
    · exact ⟨Walk.nil x, Walk.cons hs r, by simp [Walk.len], by simp [Walk.cost]⟩
    · obtain ⟨w1, w2, hlen, hcost⟩ := ih hr
      exact ⟨Walk.cons hs w1, w2, by simp [Walk.len]; omega, by simp [Walk.cost]; omega⟩

lemma Walk.split_not_nodup {n : Nat} {P : Finset (Lit n)} {u w : V n} (wk : Walk P u w)
    (hnd : ¬ wk.verts.Nodup) :
    ∃ (x : V n) (w1 : Walk P u x) (cyc : Walk P x x) (w2 : Walk P x w),
      0 < cyc.len ∧
      w1.len + cyc.len + w2.len = wk.len ∧
      w1.cost + cyc.cost + w2.cost = wk.cost := by
  induction wk with
  | nil u => exact (hnd (by simp [Walk.verts])).elim
  | @cons u v w c hs r ih =>
    simp [Walk.verts, List.nodup_cons] at hnd
    by_cases hu : u ∈ r.verts
    · obtain ⟨w1, w2, hlen, hcost⟩ := r.split_mem hu
      refine ⟨u, Walk.nil u, Walk.cons hs w1, w2, by simp [Walk.len], ?_, ?_⟩
      · simp [Walk.len]; omega
      · simp [Walk.cost]; omega
    · obtain ⟨x, w1, cyc, w2, hpos, hlen, hcost⟩ := ih (hnd hu)
      refine ⟨x, Walk.cons hs w1, cyc, w2, hpos, ?_, ?_⟩
      · simp [Walk.len]; omega
      · simp [Walk.cost]; omega

noncomputable def hasWalkCost {n : Nat} (P : Finset (Lit n)) (k : Nat) (v : V n) (z : Int) : Prop :=
  ∃ (u : V n) (wk : Walk P u v), wk.len ≤ k ∧ h0 u + wk.cost = z

lemma hasWalkCost_bdd {n : Nat} (P : Finset (Lit n)) (k : Nat) (v : V n) :
    ∃ B : Int, ∀ z, hasWalkCost P k v z → B ≤ z := by
  refine ⟨-(k : Int), ?_⟩
  rintro z ⟨u, wk, hlen, rfl⟩
  have hge : -(wk.len : Int) ≤ wk.cost := by
    clear hlen
    induction wk with
    | nil _ => simp [Walk.len, Walk.cost]
    | @cons _ _ _ c hs r ih =>
      have hc := (step_par hs).2
      simp only [Walk.len, Walk.cost]
      rcases hc with rfl | rfl <;> omega
  have hh0 : (0 : Int) ≤ h0 u := Int.natCast_nonneg (par u)
  omega

lemma hasWalkCost_nonempty {n : Nat} (P : Finset (Lit n)) (k : Nat) (v : V n) :
    ∃ z, hasWalkCost P k v z :=
  ⟨h0 v, v, Walk.nil v, Nat.zero_le k, by simp [Walk.cost]⟩

lemma exists_min_int {Q : Int → Prop} (hne : ∃ z, Q z) (hbdd : ∃ B, ∀ z, Q z → B ≤ z) :
    ∃ m, Q m ∧ ∀ z, Q z → m ≤ z := by
  rcases hbdd with ⟨B, hB⟩
  rcases hne with ⟨z0, hz0⟩
  let S : Nat → Prop := fun d => Q (B + (d : Int))
  have hSne : ∃ d : Nat, S d := by
    refine ⟨(z0 - B).toNat, ?_⟩
    have hle := hB z0 hz0
    have heq : B + ((z0 - B).toNat : Int) = z0 := by omega
    dsimp only [S]
    rw [heq]
    exact hz0
  classical
  let d0 := Nat.find hSne
  refine ⟨B + (d0 : Int), Nat.find_spec hSne, fun z hz => ?_⟩
  have hle := hB z hz
  have hd : S (z - B).toNat := by
    have heq : B + ((z - B).toNat : Int) = z := by omega
    dsimp only [S]
    rw [heq]
    exact hz
  have hmin : d0 ≤ (z - B).toNat := Nat.find_min' hSne hd
  omega

noncomputable def dp {n : Nat} (P : Finset (Lit n)) (k : Nat) (v : V n) : Int :=
  Classical.choose (exists_min_int (hasWalkCost_nonempty P k v) (hasWalkCost_bdd P k v))

lemma dp_spec {n : Nat} (P : Finset (Lit n)) (k : Nat) (v : V n) :
    hasWalkCost P k v (dp P k v) ∧ ∀ z, hasWalkCost P k v z → dp P k v ≤ z :=
  Classical.choose_spec (exists_min_int (hasWalkCost_nonempty P k v) (hasWalkCost_bdd P k v))

lemma dp_mono {n : Nat} (P : Finset (Lit n)) (k : Nat) (v : V n) :
    dp P (k + 1) v ≤ dp P k v := by
  obtain ⟨u, wk, hlen, heq⟩ := (dp_spec P k v).1
  exact (dp_spec P (k + 1) v).2 _ ⟨u, wk, Nat.le_succ_of_le hlen, heq⟩

lemma dp_par {n : Nat} (P : Finset (Lit n)) (k : Nat) (v : V n) :
    dp P k v % 2 = (par v : Int) := by
  obtain ⟨u, wk, _, heq⟩ := (dp_spec P k v).1
  rw [← heq]
  exact wk.cost_parity

lemma dp_step {n : Nat} (P : Finset (Lit n)) (k : Nat) {u v : V n} {c : Int}
    (hs : Step P u v c) : dp P (k + 1) v ≤ dp P k u + c := by
  obtain ⟨s, wk, hlen, heq⟩ := (dp_spec P k u).1
  refine (dp_spec P (k + 1) v).2 _ ⟨s, wk.append (Walk.cons hs (Walk.nil v)), ?_, ?_⟩
  · rw [Walk.len_append]; simp [Walk.len]; omega
  · rw [Walk.cost_append]; simp [Walk.cost]; omega

lemma exists_neg_cycle {n : Nat} {P : Finset (Lit n)} (hunsat : ¬ ∃ x, gradient x ∧ fits P x) :
    ∃ (u : V n) (cyc : Walk P u u), 0 < cyc.len ∧ cyc.cost < 0 := by
  let N := Fintype.card (V n)
  by_contra hno
  have hnonneg : ∀ (u : V n) (cyc : Walk P u u), 0 < cyc.len → 0 ≤ cyc.cost := by
    intro u cyc hpos
    by_contra hlt
    exact hno ⟨u, cyc, hpos, by omega⟩
  have hstab : ∀ v, dp P (N + 1) v = dp P N v := by
    intro v
    apply le_antisymm (dp_mono P N v)
    obtain ⟨s, wk, hlen, heq⟩ := (dp_spec P (N + 1) v).1
    have hshort : ∀ (L : Nat) (w : Walk P s v), w.len = L →
        ∃ w' : Walk P s v, w'.len ≤ N ∧ w'.cost ≤ w.cost := by
      intro L
      induction L using Nat.strong_induction_on with
      | _ L ih =>
        intro w hLw
        by_cases hle : w.len ≤ N
        · exact ⟨w, hle, le_rfl⟩
        · have hnd : ¬ w.verts.Nodup := by
            intro hnod
            have hcard := hnod.length_le_card
            rw [Walk.verts_length] at hcard
            omega
          obtain ⟨x, w1, cyc, w2, hpos, hlenEq, hcostEq⟩ := w.split_not_nodup hnd
          have hcyc : 0 ≤ cyc.cost := hnonneg x cyc hpos
          let w' := w1.append w2
          have hlt : w'.len < L := by rw [Walk.len_append]; omega
          obtain ⟨w'', hw''len, hw''cost⟩ := ih w'.len hlt w' rfl
          refine ⟨w'', hw''len, ?_⟩
          rw [Walk.cost_append] at hw''cost
          omega
    obtain ⟨w', hw'len, hw'cost⟩ := hshort wk.len wk rfl
    have hdp := (dp_spec P N v).2 (h0 s + w'.cost) ⟨s, w', hw'len, rfl⟩
    omega
  apply hunsat
  refine gradient_of_potential (dp P N) (dp_par P N) (fun u v c hs => ?_)
  have := dp_step P N hs
  rw [hstab v] at this
  exact this

lemma exists_simple_neg_cycle {n : Nat} {P : Finset (Lit n)}
    (hunsat : ¬ ∃ x, gradient x ∧ fits P x) :
    ∃ (u : V n) (cyc : Walk P u u),
      0 < cyc.len ∧ cyc.cost < 0 ∧ cyc.len ≤ (n + 1) ^ 2 := by
  let Q : Nat → Prop := fun L => ∃ (u : V n) (cyc : Walk P u u), 0 < cyc.len ∧ cyc.len = L ∧ cyc.cost < 0
  have hQne : ∃ L, Q L := by
    obtain ⟨u, cyc, hpos, hneg⟩ := exists_neg_cycle hunsat
    exact ⟨cyc.len, u, cyc, hpos, rfl, hneg⟩
  classical
  let L0 := Nat.find hQne
  obtain ⟨u, cyc, hpos, hlen, hneg⟩ := Nat.find_spec hQne
  refine ⟨u, cyc, hpos, hneg, ?_⟩
  cases cyc with
  | nil _ => simp [Walk.len] at hpos
  | @cons u v _ c hs r =>
    have hnd : r.verts.Nodup := by
      by_contra hnot
      obtain ⟨x, w1, c1, w2, hc1pos, hrlen, hrcost⟩ := r.split_not_nodup hnot
      have hlt1 : c1.len < L0 := by simp [Walk.len] at hlen; omega
      have hlt2 : ((Walk.cons hs w1).append w2).len < L0 := by
        rw [Walk.len_append]; simp [Walk.len] at hlen ⊢; omega
      by_cases hc1neg : c1.cost < 0
      · exact Nat.find_min hQne hlt1 ⟨x, c1, hc1pos, rfl, hc1neg⟩
      · have h2neg : ((Walk.cons hs w1).append w2).cost < 0 := by
          rw [Walk.cost_append]; simp [Walk.cost] at hneg ⊢; omega
        have h2pos : 0 < ((Walk.cons hs w1).append w2).len := by
          rw [Walk.len_append]; simp [Walk.len]
        exact Nat.find_min hQne hlt2 ⟨u, (Walk.cons hs w1).append w2, h2pos, rfl, h2neg⟩
    have hcard := hnd.length_le_card
    rw [Walk.verts_length] at hcard
    have hV : Fintype.card (V n) = (n + 1) ^ 2 := by
      simp [V, Fintype.card_prod, sq]
    rw [hV] at hcard
    simp only [Walk.len]
    exact hcard

lemma walk_neg_lits {n : Nat} {P : Finset (Lit n)} {u w : V n} (wk : Walk P u w) :
    ∃ (L : List (Lit n)),
      (∀ l ∈ L, l ∈ P) ∧
      (wk.len : Int) - wk.cost = 2 * (L.length : Int) ∧
      ∀ (k : Nat) (x : E n → Bool) (h : V n → Int),
        k ≤ L.length →
        (∀ e : E n, h (dst e) - h (src e) = if x e then 1 else -1) →
        (∀ l ∈ L.take k, x l.1 = l.2) →
        h w - h u ≤ (wk.len : Int) - 2 * (k : Int) := by
  induction wk with
  | nil u =>
    refine ⟨[], by simp, by simp [Walk.len, Walk.cost], ?_⟩
    intro k x h hk _ _
    simp at hk
    subst hk
    simp [Walk.len]
  | @cons u v w c hs r ih =>
    obtain ⟨L, hLP, hlenL, hbound⟩ := ih
    rcases hs with ⟨rfl, hg⟩ | ⟨rfl, l0, hl0, hdir⟩
    · refine ⟨L, hLP, ?_, ?_⟩
      · simp only [Walk.len, Walk.cost]; omega
      · intro k x h hk hh hfit
        have hstep : h v - h u ≤ 1 := by
          rcases hg with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · have he := hh e; cases hxe : x e <;> rw [hxe] at he <;> simp at he <;> omega
          · have he := hh e; cases hxe : x e <;> rw [hxe] at he <;> simp at he <;> omega
        have hrest := hbound k x h hk hh hfit
        simp only [Walk.len]; omega
    · refine ⟨l0 :: L, ?_, ?_, ?_⟩
      · intro l hl; simp at hl; rcases hl with rfl | hl; exact hl0; exact hLP l hl
      · simp only [Walk.len, Walk.cost, List.length_cons]; omega
      · intro k x h hk hh hfit
        cases k with
        | zero =>
          have hstep : h v - h u ≤ 1 := by
            rcases hdir with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
            · have he := hh l0.1; cases hxe : x l0.1 <;> rw [hxe] at he <;> simp at he <;> omega
            · have he := hh l0.1; cases hxe : x l0.1 <;> rw [hxe] at he <;> simp at he <;> omega
          have hrest := hbound 0 x h (Nat.zero_le _) hh (by simp)
          simp only [Walk.len]; omega
        | succ k' =>
          have hl0fit : x l0.1 = l0.2 := hfit l0 (by simp)
          have hstep : h v - h u = -1 := by
            rcases hdir with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
            · have he := hh l0.1; rw [hl0fit, h2] at he; simp at he; omega
            · have he := hh l0.1; rw [hl0fit, h2] at he; simp at he; omega
          have hfit' : ∀ l ∈ L.take k', x l.1 = l.2 := fun l hl => hfit l (by simp [hl])
          have hk' : k' ≤ L.length := by simp at hk; omega
          have hrest := hbound k' x h hk' hh hfit'
          simp only [Walk.len]; omega

theorem upper_bound {n : Nat} (P : Finset (Lit n)) (hcore : core P) :
    P.card ≤ (n + 1) ^ 2 / 2 + 1 := by
  obtain ⟨_, hunsat, hmin⟩ := hcore
  obtain ⟨u, cyc, hpos, hneg, hleN⟩ := exists_simple_neg_cycle hunsat
  have heven : cyc.len % 2 = 0 := by
    have hp := cyc.par_parity
    have : par u = 0 ∨ par u = 1 := by simp [par]; omega
    omega
  let m := cyc.len / 2
  have h2m : cyc.len = 2 * m := by omega
  obtain ⟨L, hLP, hlenL, hbound⟩ := walk_neg_lits cyc
  have hm1 : m + 1 ≤ L.length := by omega
  let Q : Finset (Lit n) := (L.take (m + 1)).toFinset
  have hQP : Q ⊆ P := by
    intro l hl
    rw [List.mem_toFinset] at hl
    exact hLP l (List.mem_of_mem_take hl)
  have hQcard : Q.card ≤ m + 1 := by
    calc Q.card ≤ (L.take (m + 1)).length := List.toFinset_card_le _
      _ ≤ m + 1 := List.length_take_le _ _
  have hQunsat : ¬ ∃ x, gradient x ∧ fits Q x := by
    rintro ⟨x, hgrad, hfitQ⟩
    obtain ⟨h, hh⟩ := (gradient_iff x).1 hgrad
    have hfitTake : ∀ l ∈ L.take (m + 1), x l.1 = l.2 :=
      fun l hl => hfitQ l (List.mem_toFinset.2 hl)
    have hb := hbound (m + 1) x h hm1 hh hfitTake
    omega
  have hPQ : P ⊆ Q := by
    intro l hlP
    by_contra hlQ
    obtain ⟨x, hgrad, hfitErase⟩ := hmin l hlP
    apply hQunsat
    refine ⟨x, hgrad, fun l' hl' => hfitErase l' (Finset.mem_erase.2 ⟨?_, hQP hl'⟩)⟩
    rintro rfl
    exact hlQ hl'
  have hcardPQ : P.card ≤ Q.card := Finset.card_le_card hPQ
  omega

def baseLen (t : Nat) : Nat := (2 * t - 1) * (4 * t)
def cycLen (t : Nat) : Nat := baseLen t + 8 * t

lemma cycLen_eq {t : Nat} (ht : 1 ≤ t) : cycLen t = 8 * t ^ 2 + 4 * t := by
  unfold cycLen baseLen
  have h1 : (2 * t - 1) * (4 * t) = 8 * t ^ 2 - 4 * t := by
    have : 2 * t * (4 * t) = 8 * t ^ 2 := by ring
    rw [Nat.sub_mul, one_mul, this]
  have h2 : 4 * t ≤ 8 * t ^ 2 := by nlinarith
  omega

def cycCoord (t : Nat) (idx : Nat) : Nat × Nat :=
  let P := baseLen t
  if idx < P then
    let k := idx / (4 * t)
    let r := idx % (4 * t)
    if k % 2 = 0 then
      if r < 4 * t - 1 then (2 * k, 2 + r) else (2 * k + 1, 4 * t)
    else
      if r < 4 * t - 1 then (2 * k, 4 * t - r) else (2 * k + 1, 2)
  else
    let rem := idx - P
    if rem < 4 * t - 1 then
      (4 * t - 2, 4 * t - rem)
    else if rem = 4 * t - 1 then
      (4 * t - 2, 1)
    else if rem = 4 * t then
      (4 * t - 2, 0)
    else if rem < 8 * t - 1 then
      (8 * t - 2 - rem, 0)
    else
      (0, 1)

lemma div_lt_two_t_sub_one {t idx : Nat} (ht : 1 ≤ t) (h : idx < baseLen t) :
    idx / (4 * t) < 2 * t - 1 := by
  unfold baseLen at h
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)

lemma cycCoord_bounds {t idx : Nat} (ht : 1 ≤ t) (hi : idx < cycLen t) :
    (cycCoord t idx).1 ≤ 4 * t - 2 ∧ (cycCoord t idx).2 ≤ 4 * t := by
  unfold cycLen at hi
  unfold cycCoord
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · have := div_lt_two_t_sub_one ht h1; dsimp; omega
  · have := div_lt_two_t_sub_one ht h1; dsimp; omega
  · have := div_lt_two_t_sub_one ht h1; dsimp; omega
  · have := div_lt_two_t_sub_one ht h1; dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega

def cycV {n : Nat} (hn : 4 ≤ n) (idx : Nat) (hi : idx < cycLen (n / 4)) : V n :=
  have ht : 1 ≤ n / 4 := by omega
  have hb := cycCoord_bounds ht hi
  (⟨(cycCoord (n / 4) idx).1, by omega⟩, ⟨(cycCoord (n / 4) idx).2, by omega⟩)

def natAdj (p q : Nat × Nat) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (q.1 + 1 = p.1 ∧ p.2 = q.2) ∨
  (p.2 + 1 = q.2 ∧ p.1 = q.1) ∨ (q.2 + 1 = p.2 ∧ p.1 = q.1)

def cycIdxOpt (t : Nat) (p : Nat × Nat) : Option Nat :=
  let P := baseLen t
  let r := p.1
  let c := p.2
  if r = 0 ∧ c = 1 then some (P + 8 * t - 1)
  else if c = 0 ∧ r ≤ 4 * t - 2 then some (P + 8 * t - 2 - r)
  else if r = 4 * t - 2 ∧ c = 1 then some (P + 4 * t - 1)
  else if r ≤ 4 * t - 2 ∧ r % 2 = 0 ∧ 2 ≤ c ∧ c ≤ 4 * t then
    let k := r / 2
    if k % 2 = 0 then some (k * (4 * t) + (c - 2))
    else some (k * (4 * t) + (4 * t - c))
  else if r < 4 * t - 2 ∧ r % 4 = 1 ∧ c = 4 * t then
    let k := r / 2
    some (k * (4 * t) + (4 * t - 1))
  else if r < 4 * t - 2 ∧ r % 4 = 3 ∧ c = 2 then
    let k := r / 2
    some (k * (4 * t) + (4 * t - 1))
  else none

lemma cycIdxOpt_zero_one {t : Nat} : cycIdxOpt t (0, 1) = some (baseLen t + 8 * t - 1) := by
  simp [cycIdxOpt]

lemma cycIdxOpt_col0 {t r : Nat} (hr : r ≤ 4 * t - 2) :
    cycIdxOpt t (r, 0) = some (baseLen t + 8 * t - 2 - r) := by
  unfold cycIdxOpt; simp [hr]

lemma cycIdxOpt_last_one {t : Nat} (ht : 1 ≤ t) :
    cycIdxOpt t (4 * t - 2, 1) = some (baseLen t + 4 * t - 1) := by
  unfold cycIdxOpt; dsimp only
  have h1 : ¬ (4 * t - 2 = 0 ∧ (1 : Nat) = 1) := by omega
  have h2 : ¬ ((1 : Nat) = 0 ∧ 4 * t - 2 ≤ 4 * t - 2) := by omega
  have h3 : 4 * t - 2 = 4 * t - 2 ∧ (1 : Nat) = 1 := ⟨rfl, rfl⟩
  rw [if_neg h1, if_neg h2, if_pos h3]

lemma cycIdxOpt_even_row {t k c : Nat} (ht : 1 ≤ t) (hk : k ≤ 2 * t - 1) (hc1 : 2 ≤ c) (hc2 : c ≤ 4 * t) :
    cycIdxOpt t (2 * k, c) =
      some (if k % 2 = 0 then k * (4 * t) + (c - 2) else k * (4 * t) + (4 * t - c)) := by
  unfold cycIdxOpt; dsimp only
  have h1 : ¬ (2 * k = 0 ∧ c = 1) := by omega
  have h2 : ¬ (c = 0 ∧ 2 * k ≤ 4 * t - 2) := by omega
  have h3 : ¬ (2 * k = 4 * t - 2 ∧ c = 1) := by omega
  have h4 : 2 * k ≤ 4 * t - 2 ∧ (2 * k) % 2 = 0 ∧ 2 ≤ c ∧ c ≤ 4 * t := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
  have hdiv : 2 * k / 2 = k := by omega
  rw [hdiv]
  split_ifs <;> rfl

lemma cycIdxOpt_turn_right {t k : Nat} (ht : 1 ≤ t) (hk : k < 2 * t - 1) (he : k % 2 = 0) :
    cycIdxOpt t (2 * k + 1, 4 * t) = some (k * (4 * t) + (4 * t - 1)) := by
  unfold cycIdxOpt; dsimp only
  have h1 : ¬ (2 * k + 1 = 0 ∧ 4 * t = 1) := by omega
  have h2 : ¬ (4 * t = 0 ∧ 2 * k + 1 ≤ 4 * t - 2) := by omega
  have h3 : ¬ (2 * k + 1 = 4 * t - 2 ∧ 4 * t = 1) := by omega
  have h4 : ¬ (2 * k + 1 ≤ 4 * t - 2 ∧ (2 * k + 1) % 2 = 0 ∧ 2 ≤ 4 * t ∧ 4 * t ≤ 4 * t) := by omega
  have h5 : 2 * k + 1 < 4 * t - 2 ∧ (2 * k + 1) % 4 = 1 ∧ 4 * t = 4 * t := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv]

lemma cycIdxOpt_turn_left {t k : Nat} (ht : 1 ≤ t) (hk : k < 2 * t - 1) (ho : k % 2 ≠ 0) :
    cycIdxOpt t (2 * k + 1, 2) = some (k * (4 * t) + (4 * t - 1)) := by
  unfold cycIdxOpt; dsimp only
  have h1 : ¬ (2 * k + 1 = 0 ∧ (2 : Nat) = 1) := by omega
  have h2 : ¬ ((2 : Nat) = 0 ∧ 2 * k + 1 ≤ 4 * t - 2) := by omega
  have h3 : ¬ (2 * k + 1 = 4 * t - 2 ∧ (2 : Nat) = 1) := by omega
  have h4 : ¬ (2 * k + 1 ≤ 4 * t - 2 ∧ (2 * k + 1) % 2 = 0 ∧ (2 : Nat) ≤ 2 ∧ 2 ≤ 4 * t) := by omega
  have h5 : ¬ (2 * k + 1 < 4 * t - 2 ∧ (2 * k + 1) % 4 = 1 ∧ 2 = 4 * t) := by omega
  have h6 : 2 * k + 1 < 4 * t - 2 ∧ (2 * k + 1) % 4 = 3 ∧ (2 : Nat) = 2 := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv]

lemma cycIdxOpt_cycCoord {t : Nat} (ht : 1 ≤ t) (idx : Nat) (hi : idx < cycLen t) :
    cycIdxOpt t (cycCoord t idx) = some idx := by
  unfold cycLen at hi
  unfold cycCoord
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · have hdiv := div_lt_two_t_sub_one ht h1
    have hmod : idx % (4 * t) < 4 * t := Nat.mod_lt idx (by omega)
    have hde : idx / (4 * t) * (4 * t) + idx % (4 * t) = idx := by rw [mul_comm]; exact Nat.div_add_mod idx (4 * t)
    rw [cycIdxOpt_even_row ht (by omega) (by omega) (by omega), if_pos h2]
    congr 1; omega
  · have hdiv := div_lt_two_t_sub_one ht h1
    have hmod : idx % (4 * t) < 4 * t := Nat.mod_lt idx (by omega)
    have hde : idx / (4 * t) * (4 * t) + idx % (4 * t) = idx := by rw [mul_comm]; exact Nat.div_add_mod idx (4 * t)
    rw [cycIdxOpt_turn_right ht hdiv h2]
    congr 1; omega
  · have hdiv := div_lt_two_t_sub_one ht h1
    have hmod : idx % (4 * t) < 4 * t := Nat.mod_lt idx (by omega)
    have hde : idx / (4 * t) * (4 * t) + idx % (4 * t) = idx := by rw [mul_comm]; exact Nat.div_add_mod idx (4 * t)
    rw [cycIdxOpt_even_row ht (by omega) (by omega) (by omega), if_neg h2]
    congr 1; omega
  · have hdiv := div_lt_two_t_sub_one ht h1
    have hmod : idx % (4 * t) < 4 * t := Nat.mod_lt idx (by omega)
    have hde : idx / (4 * t) * (4 * t) + idx % (4 * t) = idx := by rw [mul_comm]; exact Nat.div_add_mod idx (4 * t)
    rw [cycIdxOpt_turn_left ht hdiv h2]
    congr 1; omega
  · have hrow : 4 * t - 2 = 2 * (2 * t - 1) := by omega
    rw [hrow, cycIdxOpt_even_row ht le_rfl (by omega) (by omega)]
    have hodd : ¬ (2 * t - 1) % 2 = 0 := by omega
    rw [if_neg hodd]
    congr 1
    change baseLen t + (4 * t - (4 * t - (idx - baseLen t))) = idx
    omega
  · rw [cycIdxOpt_last_one ht]; congr 1; omega
  · rw [cycIdxOpt_col0 le_rfl]; congr 1; omega
  · rw [cycIdxOpt_col0 (by omega)]; congr 1; omega
  · rw [cycIdxOpt_zero_one]; congr 1; omega

lemma cycCoord_inj {t : Nat} (ht : 1 ≤ t) {i j : Nat} (hi : i < cycLen t) (hj : j < cycLen t)
    (heq : cycCoord t i = cycCoord t j) : i = j := by
  have h1 := cycIdxOpt_cycCoord ht i hi
  have h2 := cycIdxOpt_cycCoord ht j hj
  rw [heq] at h1
  rw [h1] at h2
  exact Option.some.inj h2

lemma cycCoord_zero {t : Nat} (ht : 1 ≤ t) : cycCoord t 0 = (0, 2) := by
  unfold cycCoord baseLen
  have h1 : 0 < (2 * t - 1) * (4 * t) := Nat.mul_pos (by omega) (by omega)
  have h2 : 0 < 4 * t - 1 := by omega
  simp [h1, h2]

lemma cycCoord_consec {t : Nat} (ht : 1 ≤ t) (idx : Nat) (hi : idx < cycLen t) :
    natAdj (cycCoord t idx) (cycCoord t ((idx + 1) % cycLen t)) := by
  have hPpos : 0 < baseLen t := Nat.mul_pos (by omega) (by omega)
  by_cases hlast : idx + 1 = cycLen t
  · rw [hlast, Nat.mod_self, cycCoord_zero ht]
    have hlc : cycCoord t idx = (0, 1) := by
      unfold cycCoord
      unfold cycLen at hlast
      have h1 : ¬ idx < baseLen t := by omega
      have hrem : idx - baseLen t = 8 * t - 1 := by omega
      dsimp only
      simp only [h1, ↓reduceIte, hrem]
      split_ifs <;> try omega
      rfl
    rw [hlc]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · have hlt : idx + 1 < cycLen t := by omega
    rw [Nat.mod_eq_of_lt hlt]
    by_cases h1 : idx < baseLen t
    · have hdiv := div_lt_two_t_sub_one ht h1
      have hmod : idx % (4 * t) < 4 * t := Nat.mod_lt idx (by omega)
      have hde : 4 * t * (idx / (4 * t)) + idx % (4 * t) = idx := Nat.div_add_mod idx (4 * t)
      by_cases hr1 : idx % (4 * t) + 1 < 4 * t
      · have h1' : idx + 1 < baseLen t := by
          have hmul : (idx / (4 * t) + 1) * (4 * t) ≤ baseLen t := by
            unfold baseLen; exact Nat.mul_le_mul_right (4 * t) (by omega)
          rw [Nat.add_mul, one_mul] at hmul
          rw [mul_comm] at hde
          omega
        have hdiv' : (idx + 1) / (4 * t) = idx / (4 * t) := by
          have : idx + 1 = 4 * t * (idx / (4 * t)) + (idx % (4 * t) + 1) := by omega
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr1, add_zero]
        have hmod' : (idx + 1) % (4 * t) = idx % (4 * t) + 1 := by
          have : idx + 1 = 4 * t * (idx / (4 * t)) + (idx % (4 * t) + 1) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
        unfold cycCoord; dsimp only
        simp only [h1, h1', hdiv', hmod', ↓reduceIte]
        split_ifs <;> unfold natAdj <;> dsimp <;> omega
      · have hrmax : idx % (4 * t) = 4 * t - 1 := by omega
        have hsucc : idx + 1 = (idx / (4 * t) + 1) * (4 * t) := by
          rw [Nat.add_mul, one_mul, mul_comm (4 * t) _] at *; omega
        by_cases h1' : idx + 1 < baseLen t
        · have hdiv' : (idx + 1) / (4 * t) = idx / (4 * t) + 1 := by
            rw [hsucc, Nat.mul_div_cancel _ (by omega)]
          have hmod' : (idx + 1) % (4 * t) = 0 := by
            rw [hsucc, Nat.mul_mod_left]
          unfold cycCoord; dsimp only
          simp only [h1, h1', hdiv', hmod', hrmax, ↓reduceIte]
          split_ifs <;> unfold natAdj <;> dsimp <;> omega
        · have hk : idx / (4 * t) = 2 * t - 2 := by
            have hle : idx / (4 * t) + 1 ≤ 2 * t - 1 := by omega
            have hmul : (idx / (4 * t) + 1) * (4 * t) ≤ baseLen t := by
              unfold baseLen; exact Nat.mul_le_mul_right (4 * t) hle
            have hbe : (idx / (4 * t) + 1) * (4 * t) = baseLen t := by omega
            unfold baseLen at hbe
            have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4 * t) hbe
            omega
          have hrem0 : idx + 1 - baseLen t = 0 := by omega
          unfold cycCoord; dsimp only
          simp only [h1, h1', hrmax, hk, hrem0, ↓reduceIte]
          split_ifs <;> unfold natAdj <;> dsimp <;> omega
    · have h1' : ¬ idx + 1 < baseLen t := by omega
      unfold cycLen at hlt
      unfold cycCoord; dsimp only
      simp only [h1, h1', ↓reduceIte]
      split_ifs <;> unfold natAdj <;> dsimp <;> omega

lemma cycIdxOpt_some_iff {t r c j : Nat} (ht : 1 ≤ t) :
    cycIdxOpt t (r, c) = some j →
    (r = 0 ∧ c = 1 ∧ j = baseLen t + 8 * t - 1) ∨
    (c = 0 ∧ r ≤ 4 * t - 2 ∧ j = baseLen t + 8 * t - 2 - r) ∨
    (r = 4 * t - 2 ∧ c = 1 ∧ j = baseLen t + 4 * t - 1) ∨
    (r ≤ 4 * t - 2 ∧ r % 2 = 0 ∧ 2 ≤ c ∧ c ≤ 4 * t ∧ (r / 2) % 2 = 0 ∧ j = (r / 2) * (4 * t) + (c - 2)) ∨
    (r ≤ 4 * t - 2 ∧ r % 2 = 0 ∧ 2 ≤ c ∧ c ≤ 4 * t ∧ (r / 2) % 2 ≠ 0 ∧ j = (r / 2) * (4 * t) + (4 * t - c)) ∨
    (r < 4 * t - 2 ∧ r % 4 = 1 ∧ c = 4 * t ∧ j = (r / 2) * (4 * t) + (4 * t - 1)) ∨
    (r < 4 * t - 2 ∧ r % 4 = 3 ∧ c = 2 ∧ j = (r / 2) * (4 * t) + (4 * t - 1)) := by
  unfold cycIdxOpt; dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> intro heq <;> simp at heq
  · exact Or.inl ⟨h1.1, h1.2, heq.symm⟩
  · exact Or.inr (Or.inl ⟨h2.1, h2.2, heq.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2, heq.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h5, heq.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h5, heq.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6.1, h6.2.1, h6.2.2, heq.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7.1, h7.2.1, h7.2.2, heq.symm⟩)))))

lemma adj_consec_helper {L i j : Nat} (hi : i < L) (hj : j < L)
    (h : j = i + 1 ∨ i = j + 1 ∨ (i = L - 1 ∧ j = 0) ∨ (j = L - 1 ∧ i = 0)) :
    j = (i + 1) % L ∨ i = (j + 1) % L := by
  rcases h with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (Nat.mod_eq_of_lt hj).symm
  · exact Or.inr (Nat.mod_eq_of_lt hi).symm
  · left; have : L - 1 + 1 = L := by omega
    rw [this, Nat.mod_self]
  · right; have : L - 1 + 1 = L := by omega
    rw [this, Nat.mod_self]

lemma mul_four_t_eq {t k1 k2 : Nat} (h : k1 = k2) : k1 * (4 * t) = k2 * (4 * t) := by rw [h]

lemma cycCoord_chordless_pair {t r1 c1 r2 c2 i j : Nat} (ht : 1 ≤ t)
    (hi : i < cycLen t) (hj : j < cycLen t)
    (h1 : cycIdxOpt t (r1, c1) = some i) (h2 : cycIdxOpt t (r2, c2) = some j)
    (hadj : (r1 + 1 = r2 ∧ c1 = c2) ∨ (c1 + 1 = c2 ∧ r1 = r2)) :
    j = i + 1 ∨ i = j + 1 ∨ (i = cycLen t - 1 ∧ j = 0) ∨ (j = cycLen t - 1 ∧ i = 0) := by
  have hs1 := cycIdxOpt_some_iff ht h1
  have hs2 := cycIdxOpt_some_iff ht h2
  have hCL : cycLen t = baseLen t + 8 * t := rfl
  rcases hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
  ·
    subst ha; subst hb
    rcases hs1 with ⟨hr1, hc1, hiE⟩ | ⟨hc1, hr1, hiE⟩ | ⟨hr1, hc1, hiE⟩ |
                    ⟨hr1, hre1, hc1a, hc1b, hk1, hiE⟩ | ⟨hr1, hre1, hc1a, hc1b, hk1, hiE⟩ |
                    ⟨hr1, hrm1, hc1, hiE⟩ | ⟨hr1, hrm1, hc1, hiE⟩
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, hjE⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨hr2, hrm2, hc2, hjE⟩ | ⟨_, _, _, _⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · have heq : (r1 + 1) / 2 = r1 / 2 := by omega
        rw [heq] at hjE; omega
      · omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨hr2, hrm2, hc2, hjE⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have heq : (r1 + 1) / 2 = r1 / 2 := by omega
        rw [heq] at hjE; omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨hr2, hre2, hc2a, hc2b, hk2, hjE⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
      · omega
      · omega
      · omega
      · omega
      · have heq : (r1 + 1) / 2 = r1 / 2 + 1 := by omega
        rw [heq, Nat.add_mul, one_mul] at hjE; omega
      · omega
      · omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨hr2, hre2, hc2a, hc2b, hk2, hjE⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
      · omega
      · omega
      · omega
      · have heq : (r1 + 1) / 2 = r1 / 2 + 1 := by omega
        rw [heq, Nat.add_mul, one_mul] at hjE; omega
      · omega
      · omega
      · omega
  ·
    subst ha; subst hb
    rcases hs1 with ⟨hr1, hc1, hiE⟩ | ⟨hc1, hr1, hiE⟩ | ⟨hr1, hc1, hiE⟩ |
                    ⟨hr1, hre1, hc1a, hc1b, hk1, hiE⟩ | ⟨hr1, hre1, hc1a, hc1b, hk1, hiE⟩ |
                    ⟨hr1, hrm1, hc1, hiE⟩ | ⟨hr1, hrm1, hc1, hiE⟩
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, hjE⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
      · omega
      · omega
      · omega
      · subst hr1; simp at hjE; omega
      · omega
      · omega
      · omega
    · rcases hs2 with ⟨_, _, hjE⟩ | ⟨_, _, _⟩ | ⟨_, _, hjE⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hjE⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
      · omega
      · omega
      · omega
      · omega
      · have heq : r1 / 2 = 2 * t - 1 := by omega
        rw [heq] at hjE
        change j = baseLen t + (4 * t - (c1 + 1)) at hjE
        omega
      · omega
      · omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, hjE⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hjE⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega

lemma cycCoord_chordless {t : Nat} (ht : 1 ≤ t) {i j : Nat}
    (hi : i < cycLen t) (hj : j < cycLen t)
    (hadj : natAdj (cycCoord t i) (cycCoord t j)) :
    j = (i + 1) % cycLen t ∨ i = (j + 1) % cycLen t := by
  have h1 := cycIdxOpt_cycCoord ht i hi
  have h2 := cycIdxOpt_cycCoord ht j hj
  rcases hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact adj_consec_helper hi hj (cycCoord_chordless_pair ht hi hj h1 h2 (Or.inl ⟨ha, hb⟩))
  · exact (adj_consec_helper hj hi (cycCoord_chordless_pair ht hj hi h2 h1 (Or.inl ⟨ha, hb.symm⟩))).symm
  · exact adj_consec_helper hi hj (cycCoord_chordless_pair ht hi hj h1 h2 (Or.inr ⟨ha, hb⟩))
  · exact (adj_consec_helper hj hi (cycCoord_chordless_pair ht hj hi h2 h1 (Or.inr ⟨ha, hb.symm⟩))).symm

lemma cycCoord_par {t : Nat} (ht : 1 ≤ t) (idx : Nat) (hi : idx < cycLen t) :
    ((cycCoord t idx).1 + (cycCoord t idx).2) % 2 = idx % 2 := by
  induction idx with
  | zero => rw [cycCoord_zero ht]; decide
  | succ k ih =>
    have hk : k < cycLen t := by omega
    have hadj := cycCoord_consec ht k hk
    rw [Nat.mod_eq_of_lt hi] at hadj
    have ihk := ih hk
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma gridAdj_iff_natAdj {n : Nat} (u v : V n) :
    GridAdj u v ↔ natAdj (u.1.val, u.2.val) (v.1.val, v.2.val) := by
  constructor
  · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · cases e with
      | inl p => exact Or.inl ⟨by simp [src, dst], by simp [src, dst]⟩
      | inr p => exact Or.inr (Or.inr (Or.inl ⟨by simp [src, dst], by simp [src, dst]⟩))
    · cases e with
      | inl p => exact Or.inr (Or.inl ⟨by simp [src, dst], by simp [src, dst]⟩)
      | inr p => exact Or.inr (Or.inr (Or.inr ⟨by simp [src, dst], by simp [src, dst]⟩))
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      have hlt : u.1.val < n := by have := v.1.isLt; omega
      refine ⟨.inl (⟨u.1.val, hlt⟩, u.2), Or.inl ⟨?_, ?_⟩⟩
      · exact Prod.ext (Fin.ext rfl) rfl
      · exact Prod.ext (Fin.ext (by simp [dst]; omega)) (Fin.ext h2.symm)
    · dsimp only at h1 h2
      have hlt : v.1.val < n := by have := u.1.isLt; omega
      refine ⟨.inl (⟨v.1.val, hlt⟩, v.2), Or.inr ⟨?_, ?_⟩⟩
      · exact Prod.ext (Fin.ext (by simp [dst]; omega)) (Fin.ext h2)
      · exact Prod.ext (Fin.ext rfl) rfl
    · dsimp only at h1 h2
      have hlt : u.2.val < n := by have := v.2.isLt; omega
      refine ⟨.inr (u.1, ⟨u.2.val, hlt⟩), Or.inl ⟨?_, ?_⟩⟩
      · exact Prod.ext rfl (Fin.ext rfl)
      · exact Prod.ext (Fin.ext h2.symm) (Fin.ext (by simp [dst]; omega))
    · dsimp only at h1 h2
      have hlt : v.2.val < n := by have := u.2.isLt; omega
      refine ⟨.inr (v.1, ⟨v.2.val, hlt⟩), Or.inr ⟨?_, ?_⟩⟩
      · exact Prod.ext (Fin.ext h2) (Fin.ext (by simp [dst]; omega))
      · exact Prod.ext rfl (Fin.ext rfl)

def dirLit {n : Nat} (hn : 0 < n) (u v : V n) : Lit n :=
  if h1 : u.1.val + 1 = v.1.val then (.inl (⟨u.1.val, by have := v.1.isLt; omega⟩, u.2), false)
  else if h2 : v.1.val + 1 = u.1.val then (.inl (⟨v.1.val, by have := u.1.isLt; omega⟩, v.2), true)
  else if h3 : u.2.val + 1 = v.2.val then (.inr (u.1, ⟨u.2.val, by have := v.2.isLt; omega⟩), false)
  else if h4 : v.2.val + 1 = u.2.val then (.inr (v.1, ⟨v.2.val, by have := u.2.isLt; omega⟩), true)
  else (.inl (⟨0, hn⟩, u.2), false)

lemma dirLit_spec {n : Nat} (hn : 0 < n) {u v : V n}
    (hadj : natAdj (u.1.val, u.2.val) (v.1.val, v.2.val)) :
    let l := dirLit hn u v
    (l.2 = false ∧ src l.1 = u ∧ dst l.1 = v) ∨ (l.2 = true ∧ dst l.1 = u ∧ src l.1 = v) := by
  dsimp only
  unfold dirLit
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only at h1 h2
    rw [dif_pos h1]
    exact Or.inl ⟨rfl, Prod.ext (Fin.ext rfl) rfl, Prod.ext (Fin.ext (by simp [dst]; omega)) (Fin.ext h2)⟩
  · dsimp only at h1 h2
    have h1' : ¬ u.1.val + 1 = v.1.val := by omega
    rw [dif_neg h1', dif_pos h1]
    exact Or.inr ⟨rfl, Prod.ext (Fin.ext (by simp [dst]; omega)) (Fin.ext h2.symm), Prod.ext (Fin.ext rfl) rfl⟩
  · dsimp only at h1 h2
    have h1' : ¬ u.1.val + 1 = v.1.val := by omega
    have h2' : ¬ v.1.val + 1 = u.1.val := by omega
    rw [dif_neg h1', dif_neg h2', dif_pos h1]
    exact Or.inl ⟨rfl, Prod.ext rfl (Fin.ext rfl), Prod.ext (Fin.ext h2) (Fin.ext (by simp [dst]; omega))⟩
  · dsimp only at h1 h2
    have h1' : ¬ u.1.val + 1 = v.1.val := by omega
    have h2' : ¬ v.1.val + 1 = u.1.val := by omega
    have h3' : ¬ u.2.val + 1 = v.2.val := by omega
    rw [dif_neg h1', dif_neg h2', dif_neg h3', dif_pos h1]
    exact Or.inr ⟨rfl, Prod.ext (Fin.ext h2.symm) (Fin.ext (by simp [dst]; omega)), Prod.ext rfl (Fin.ext rfl)⟩

lemma dirLit_fits_iff {n : Nat} (hn : 0 < n) {u v : V n}
    (hadj : natAdj (u.1.val, u.2.val) (v.1.val, v.2.val))
    (h : V n → Int) (x : E n → Bool)
    (hh : ∀ e : E n, h (dst e) - h (src e) = if x e then 1 else -1) :
    x (dirLit hn u v).1 = (dirLit hn u v).2 ↔ h v - h u = -1 := by
  rcases dirLit_spec hn hadj with ⟨hb, hs, hd⟩ | ⟨hb, hd, hs⟩
  · have he := hh (dirLit hn u v).1
    rw [hs, hd] at he
    rw [hb]
    cases hx : x (dirLit hn u v).1 <;> rw [hx] at he <;> simp at he ⊢ <;> omega
  · have he := hh (dirLit hn u v).1
    rw [hs, hd] at he
    rw [hb]
    cases hx : x (dirLit hn u v).1 <;> rw [hx] at he <;> simp at he ⊢ <;> omega

lemma dirLit_edge_eq {n : Nat} (hn : 0 < n) {u1 v1 u2 v2 : V n}
    (h1 : natAdj (u1.1.val, u1.2.val) (v1.1.val, v1.2.val))
    (h2 : natAdj (u2.1.val, u2.2.val) (v2.1.val, v2.2.val))
    (heq : (dirLit hn u1 v1).1 = (dirLit hn u2 v2).1) :
    (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
  rcases dirLit_spec hn h1 with ⟨_, hs1, hd1⟩ | ⟨_, hd1, hs1⟩ <;>
  rcases dirLit_spec hn h2 with ⟨_, hs2, hd2⟩ | ⟨_, hd2, hs2⟩ <;>
  rw [heq] at hs1 hd1
  · exact Or.inl ⟨hs1.symm.trans hs2, hd1.symm.trans hd2⟩
  · exact Or.inr ⟨hs1.symm.trans hs2, hd1.symm.trans hd2⟩
  · exact Or.inr ⟨hd1.symm.trans hd2, hs1.symm.trans hs2⟩
  · exact Or.inl ⟨hd1.symm.trans hd2, hs1.symm.trans hs2⟩

theorem lower_bound {n : Nat} (hn : 4 ≤ n) :
    let t := n / 4
    ∃ P : Finset (Lit n), core P ∧ P.card = 4 * t ^ 2 + 2 * t + 1 := by
  intro t
  have ht : 1 ≤ t := by omega
  have hn0 : 0 < n := by omega
  let L := cycLen t
  have hLdef : L = 8 * t ^ 2 + 4 * t := cycLen_eq ht
  let M := 4 * t ^ 2 + 2 * t
  have hL2M : L = 2 * M := by dsimp [M]; omega
  have hMpos : 1 ≤ M := by dsimp [M]; nlinarith
  have hLge : 12 ≤ L := by dsimp [L]; nlinarith
  have hLpos : 0 < L := by omega
  let v : Nat → V n := fun i => cycV hn (i % L) (Nat.mod_lt i hLpos)
  have hv_mod : ∀ i, v (i % L) = v i := by
    intro i; simp only [v, Nat.mod_mod]
  have hv_L : v L = v 0 := by
    show cycV hn (L % L) _ = cycV hn (0 % L) _
    simp [Nat.mod_self]
  have hv_coord : ∀ i < L, ((v i).1.val, (v i).2.val) = cycCoord t i := by
    intro i hi
    simp only [v, cycV, Nat.mod_eq_of_lt hi]
    rfl
  have hv_adj : ∀ i < L, natAdj ((v i).1.val, (v i).2.val) ((v (i + 1)).1.val, (v (i + 1)).2.val) := by
    intro i hi
    rw [hv_coord i hi]
    have hmod : ((v (i + 1)).1.val, (v (i + 1)).2.val) = cycCoord t ((i + 1) % L) := by
      simp only [v, cycV]; rfl
    rw [hmod]
    exact cycCoord_consec ht i hi
  have hv_inj : ∀ i < L, ∀ j < L, v i = v j → i = j := by
    intro i hi j hj heq
    have h1 := hv_coord i hi
    have h2 := hv_coord j hj
    rw [heq] at h1
    exact cycCoord_inj ht hi hj (h1.symm.trans h2)
  have hv_par : ∀ i < L, par (v i) = i % 2 := by
    intro i hi
    have hc := hv_coord i hi
    have hp := cycCoord_par ht i hi
    simp only [par]
    have h1 : (v i).1.val = (cycCoord t i).1 := congrArg Prod.fst hc
    have h2 : (v i).2.val = (cycCoord t i).2 := congrArg Prod.snd hc
    rw [h1, h2]
    exact hp
  let idxOf : Fin (M + 1) → Nat := fun j => if j.val = 0 then 0 else 2 * (j.val - 1) + 1
  have hidx_lt : ∀ j : Fin (M + 1), idxOf j < L := by
    intro j; dsimp [idxOf]; split_ifs <;> omega
  let litOf : Fin (M + 1) → Lit n := fun j => dirLit hn0 (v (idxOf j)) (v (idxOf j + 1))
  have hlit_edge_inj : Function.Injective (fun j : Fin (M + 1) => (litOf j).1) := by
    intro a b hab
    have ha := hidx_lt a
    have hb := hidx_lt b
    have hpair := dirLit_edge_eq hn0 (hv_adj (idxOf a) ha) (hv_adj (idxOf b) hb) hab
    rcases hpair with ⟨hu, _⟩ | ⟨hu, hv⟩
    · have heq := hv_inj (idxOf a) ha (idxOf b) hb hu
      dsimp [idxOf] at heq
      split_ifs at heq <;> (apply Fin.ext; omega)
    · have hu' : v (idxOf a) = v ((idxOf b + 1) % L) := by rw [hv_mod]; exact hu
      have hv' : v ((idxOf a + 1) % L) = v (idxOf b) := by rw [hv_mod]; exact hv
      have h1 := hv_inj (idxOf a) ha ((idxOf b + 1) % L) (Nat.mod_lt _ hLpos) hu'
      have h2 := hv_inj ((idxOf a + 1) % L) (Nat.mod_lt _ hLpos) (idxOf b) hb hv'
      by_cases ha1 : idxOf a + 1 = L <;> by_cases hb1 : idxOf b + 1 = L
      · dsimp [idxOf] at ha1 hb1 h1 h2; split_ifs at ha1 hb1 h1 h2 <;> omega
      · rw [Nat.mod_eq_of_lt (by omega : idxOf b + 1 < L)] at h1
        rw [ha1, Nat.mod_self] at h2
        dsimp [idxOf] at ha1 hb1 h1 h2; split_ifs at ha1 hb1 h1 h2 <;> omega
      · rw [hb1, Nat.mod_self] at h1
        rw [Nat.mod_eq_of_lt (by omega : idxOf a + 1 < L)] at h2
        dsimp [idxOf] at ha1 hb1 h1 h2; split_ifs at ha1 hb1 h1 h2 <;> omega
      · rw [Nat.mod_eq_of_lt (by omega : idxOf b + 1 < L)] at h1
        rw [Nat.mod_eq_of_lt (by omega : idxOf a + 1 < L)] at h2
        dsimp [idxOf] at ha1 hb1 h1 h2; split_ifs at ha1 hb1 h1 h2 <;> omega
  have hlit_inj : Function.Injective litOf := fun a b h => hlit_edge_inj (congrArg Prod.fst h)
  let P : Finset (Lit n) := Finset.univ.image litOf
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
  ·
    classical
    let x : E n → Bool := fun e => if h : ∃ j : Fin (M + 1), (litOf j).1 = e then (litOf (Classical.choose h)).2 else false
    refine ⟨x, fun l hl => ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hl
    have hex : ∃ j' : Fin (M + 1), (litOf j').1 = (litOf j).1 := ⟨j, rfl⟩
    simp only [x, hex, ↓reduceDIte]
    have heq := hlit_edge_inj (Classical.choose_spec hex)
    rw [heq]
  ·
    rintro ⟨x, hgrad, hfit⟩
    obtain ⟨h, hh⟩ := (gradient_iff x).1 hgrad
    have htele : ∀ k ≤ L, ∑ i ∈ Finset.range k, (h (v (i + 1)) - h (v i)) = h (v k) - h (v 0) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih (by omega)]; omega
    have hsum0 : ∑ i ∈ Finset.range L, (h (v (i + 1)) - h (v i)) = 0 := by
      rw [htele L le_rfl, hv_L]; omega
    have hstep_le : ∀ i < L, h (v (i + 1)) - h (v i) ≤ 1 := by
      intro i hi
      rcases (gridAdj_iff_natAdj _ _).2 (hv_adj i hi) with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have he := hh e; rw [← h1, ← h2] at he; cases hxe : x e <;> rw [hxe] at he <;> simp at he <;> omega
      · have he := hh e; rw [← h1, ← h2] at he; cases hxe : x e <;> rw [hxe] at he <;> simp at he <;> omega
    have hpin_eq : ∀ j : Fin (M + 1), h (v (idxOf j + 1)) - h (v (idxOf j)) = -1 := by
      intro j
      have hlj : litOf j ∈ P := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
      exact (dirLit_fits_iff hn0 (hv_adj (idxOf j) (hidx_lt j)) h x hh).1 (hfit _ hlj)
    have hpair_sum : ∀ k < M,
        (h (v (2 * k + 1)) - h (v (2 * k))) + (h (v (2 * k + 2)) - h (v (2 * k + 1))) ≤
          if k = 0 then -2 else 0 := by
      intro k hk
      have hodd := hpin_eq ⟨k + 1, by omega⟩
      dsimp only [idxOf] at hodd
      have hne0 : ¬ k + 1 = 0 := by omega
      rw [if_neg hne0] at hodd
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hodd
      have h2k : 2 * k + 1 + 1 = 2 * k + 2 := rfl
      rw [h2k] at hodd
      split_ifs with hk0
      · subst hk0
        have h0p := hpin_eq ⟨0, by omega⟩
        dsimp [idxOf] at h0p
        simp only [Nat.mul_zero, Nat.zero_add] at hodd ⊢
        omega
      · have heven := hstep_le (2 * k) (by omega)
        omega
    have hsum_split : ∀ m ≤ M,
        ∑ i ∈ Finset.range (2 * m), (h (v (i + 1)) - h (v i)) =
          ∑ k ∈ Finset.range m, ((h (v (2 * k + 1)) - h (v (2 * k))) + (h (v (2 * k + 2)) - h (v (2 * k + 1)))) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
        have heq : 2 * m + 1 + 1 = 2 * m + 2 := rfl
        rw [heq]
        omega
    rw [hL2M, hsum_split M le_rfl] at hsum0
    have hbound : ∑ k ∈ Finset.range M, ((h (v (2 * k + 1)) - h (v (2 * k))) + (h (v (2 * k + 2)) - h (v (2 * k + 1)))) ≤
        ∑ k ∈ Finset.range M, (if k = 0 then (-2 : Int) else 0) :=
      Finset.sum_le_sum fun k hk => hpair_sum k (Finset.mem_range.1 hk)
    have hrhs : ∑ k ∈ Finset.range M, (if k = 0 then (-2 : Int) else 0) = -2 := by
      have : 0 ∈ Finset.range M := Finset.mem_range.2 (by omega)
      simp [this]
    omega
  ·
    intro l hl
    obtain ⟨j0, _, rfl⟩ := Finset.mem_image.1 hl
    by_cases hj0 : j0.val = 0
    · have h0_diff : ∀ e : E n, h0 (dst e) - h0 (src e) = 1 ∨ h0 (dst e) - h0 (src e) = -1 := by
        intro e
        have hne := par_src_ne_dst e
        have hp1 : par (src e) = 0 ∨ par (src e) = 1 := by simp [par]; omega
        have hp2 : par (dst e) = 0 ∨ par (dst e) = 1 := by simp [par]; omega
        simp only [h0]; omega
      let x : E n → Bool := fun e => decide (h0 (dst e) - h0 (src e) = 1)
      have hh : ∀ e : E n, h0 (dst e) - h0 (src e) = if x e then 1 else -1 := by
        intro e; rcases h0_diff e with h1 | h1 <;> simp [x, h1]
      refine ⟨x, (gradient_iff x).2 ⟨h0, hh⟩, fun l' hl' => ?_⟩
      obtain ⟨hne, hl'P⟩ := Finset.mem_erase.1 hl'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hl'P
      have hjne : j.val ≠ 0 := by intro hz; exact hne (congrArg litOf (Fin.ext (hz.trans hj0.symm)))
      rw [dirLit_fits_iff hn0 (hv_adj (idxOf j) (hidx_lt j)) h0 x hh]
      have h1 : par (v (idxOf j)) = 1 := by
        rw [hv_par _ (hidx_lt j)]; dsimp [idxOf]; simp [hjne]
      have h2 : par (v (idxOf j + 1)) = 0 := by
        have hltj := hidx_lt j
        by_cases hlast : idxOf j + 1 = L
        · rw [hlast, hv_L, hv_par 0 hLpos]
        · rw [hv_par _ (by omega)]; dsimp [idxOf]; simp [hjne]; omega
      simp only [h0, h1, h2]; omega
    · let m := j0.val - 1
      have hmM : m < M := by omega
      classical
      let S : V n → Prop := fun w =>
        (∃ i, 1 ≤ i ∧ i ≤ 2 * m + 1 ∧ w = v i) ∨
        (∃ r, 1 ≤ r ∧ r ≤ m ∧ GridAdj w (v (2 * r)))
      let h' : V n → Int := fun w => if S w then h0 w - 2 else h0 w
      have hS_closed : ∀ u w : V n, par u = 0 → S u → GridAdj u w → S w := by
        intro u w hpu hSu hadj
        rcases hSu with ⟨i, hi1, hi2, rfl⟩ | ⟨r, hr1, hr2, hgr⟩
        · have hip : i % 2 = 0 := by
            have := hv_par i (by omega); omega
          refine Or.inr ⟨i / 2, by omega, by omega, ?_⟩
          have : 2 * (i / 2) = i := by omega
          rw [this]; exact gridAdj_symm hadj
        · exfalso
          have hp2 : par (v (2 * r)) = 0 := by rw [hv_par (2 * r) (by omega)]; omega
          have hne := gridAdj_par hgr
          omega
      have hh'_diff : ∀ e : E n, h' (dst e) - h' (src e) = 1 ∨ h' (dst e) - h' (src e) = -1 := by
        intro e
        have hne := par_src_ne_dst e
        have hp1 : par (src e) = 0 ∨ par (src e) = 1 := by simp [par]; omega
        have hp2 : par (dst e) = 0 ∨ par (dst e) = 1 := by simp [par]; omega
        have hadj1 : GridAdj (src e) (dst e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
        have hadj2 : GridAdj (dst e) (src e) := ⟨e, Or.inr ⟨rfl, rfl⟩⟩
        dsimp only [h', h0]
        by_cases h1 : S (src e) <;> by_cases h2 : S (dst e)
        · rw [if_pos h2, if_pos h1]; rcases hp1 with ha | ha <;> rcases hp2 with hb | hb <;> (rw [ha, hb] at hne ⊢; simp at hne ⊢)
        · have hne0 : par (src e) ≠ 0 := fun hp => h2 (hS_closed _ _ hp h1 hadj1)
          rw [if_neg h2, if_pos h1]; rcases hp1 with ha | ha <;> rcases hp2 with hb | hb <;> (rw [ha] at hne hne0 ⊢; rw [hb] at hne ⊢; simp at hne hne0 ⊢)
        · have hne0 : par (dst e) ≠ 0 := fun hp => h1 (hS_closed _ _ hp h2 hadj2)
          rw [if_pos h2, if_neg h1]; rcases hp1 with ha | ha <;> rcases hp2 with hb | hb <;> (rw [ha] at hne ⊢; rw [hb] at hne hne0 ⊢; simp at hne hne0 ⊢)
        · rw [if_neg h2, if_neg h1]; rcases hp1 with ha | ha <;> rcases hp2 with hb | hb <;> (rw [ha, hb] at hne ⊢; simp at hne ⊢)
      have hS_cyc : ∀ i < L, S (v i) ↔ 1 ≤ i ∧ i ≤ 2 * m + 1 := by
        intro i hi
        constructor
        · rintro (⟨i', h1, h2, heq⟩ | ⟨r, hr1, hr2, hadj⟩)
          · have := hv_inj i hi i' (by omega) heq; omega
          · have hna : natAdj (cycCoord t i) (cycCoord t (2 * r)) := by
              rw [← hv_coord i hi, ← hv_coord (2 * r) (by omega)]
              exact (gridAdj_iff_natAdj _ _).1 hadj
            have hch := cycCoord_chordless ht hi (by omega) hna
            have h2r1 : (2 * r + 1) % L = 2 * r + 1 := Nat.mod_eq_of_lt (by omega)
            rw [h2r1] at hch
            rcases hch with h | h
            · by_cases hi1 : i + 1 = L
              · rw [hi1, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
            · omega
        · rintro ⟨h1, h2⟩
          exact Or.inl ⟨i, h1, h2, rfl⟩
      let x : E n → Bool := fun e => decide (h' (dst e) - h' (src e) = 1)
      have hh' : ∀ e : E n, h' (dst e) - h' (src e) = if x e then 1 else -1 := by
        intro e; rcases hh'_diff e with h1 | h1 <;> simp [x, h1]
      refine ⟨x, (gradient_iff x).2 ⟨h', hh'⟩, fun l' hl' => ?_⟩
      obtain ⟨hne, hl'P⟩ := Finset.mem_erase.1 hl'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hl'P
      have hjne : j.val ≠ j0.val := fun heq => hne (congrArg litOf (Fin.ext heq))
      rw [dirLit_fits_iff hn0 (hv_adj (idxOf j) (hidx_lt j)) h' x hh']
      by_cases hj : j.val = 0
      · dsimp [idxOf]; simp only [hj, ↓reduceIte]
        have hS0 : ¬ S (v 0) := by rw [hS_cyc 0 hLpos]; omega
        have hS1 : S (v 1) := by rw [hS_cyc 1 (by omega)]; omega
        have hp0 : par (v 0) = 0 := hv_par 0 hLpos
        have hp1 : par (v 1) = 1 := hv_par 1 (by omega)
        simp [h', h0, hS0, hS1, hp0, hp1]
      · let k := j.val - 1
        have hkm : k ≠ m := by omega
        have hidxj : idxOf j = 2 * k + 1 := by dsimp only [idxOf, k]; rw [if_neg hj]
        rw [hidxj]
        have hp1 : par (v (2 * k + 1)) = 1 := by rw [hv_par _ (by omega)]; omega
        have hp2 : par (v (2 * k + 2)) = 0 := by
          by_cases hlast : 2 * k + 2 = L
          · rw [hlast, hv_L, hv_par 0 hLpos]
          · rw [hv_par _ (by omega)]; omega
        by_cases hlt : k < m
        · have hS1 : S (v (2 * k + 1)) := by rw [hS_cyc _ (by omega)]; omega
          have hS2 : S (v (2 * k + 2)) := by rw [hS_cyc _ (by omega)]; omega
          simp [h', h0, hS1, hS2, hp1, hp2]
        · have hS1 : ¬ S (v (2 * k + 1)) := by rw [hS_cyc _ (by omega)]; omega
          have hS2 : ¬ S (v (2 * k + 2)) := by
            by_cases hlast : 2 * k + 2 = L
            · rw [hlast, hv_L, hS_cyc 0 hLpos]; omega
            · rw [hS_cyc _ (by omega)]; omega
          simp [h', h0, hS1, hS2, hp1, hp2]
  ·
    rw [Finset.card_image_of_injective _ hlit_inj, Finset.card_univ, Fintype.card_fin]

theorem main :
  ∀ n : Nat, 4 ≤ n →
    let E := (Fin n × Fin (n+1)) ⊕ (Fin (n+1) × Fin n)
    let V := Fin (n+1) × Fin (n+1)
    let I := PEqualNP.ProofComplexity.Literal E
    let gradient := fun x : E → Bool => ∃ h : V → Int,
      (∀ i : Fin n, ∀ j : Fin (n+1),
        h (i.succ,j) - h (i.castSucc,j) = (if x (.inl (i,j)) then 1 else -1)) ∧
      (∀ i : Fin (n+1), ∀ j : Fin n,
        h (i,j.succ) - h (i,j.castSucc) = (if x (.inr (i,j)) then 1 else -1))
    let fits := fun (P : Finset I) (x : E → Bool) => ∀ l ∈ P, x l.1 = l.2
    let core := fun P : Finset I =>
      (∃ x, fits P x) ∧ (¬ ∃ x, gradient x ∧ fits P x) ∧
      ∀ l ∈ P, ∃ x, gradient x ∧ fits (P.erase l) x
    let t := n/4
    (∃ P, core P ∧ P.card = 4*t^2 + 2*t + 1) ∧
      ∀ P, core P → P.card ≤ (n+1)^2 / 2 + 1 := by
  intro n hn
  exact ⟨lower_bound hn, upper_bound⟩

end PEqualNP.Outside.L_lib_2823_aux

theorem PEqualNP.Outside.L_lib_2823 : ∀ n : Nat, 4 ≤ n →
  let E := (Fin n × Fin (n+1)) ⊕ (Fin (n+1) × Fin n)
  let V := Fin (n+1) × Fin (n+1)
  let I := PEqualNP.ProofComplexity.Literal E
  let gradient := fun x : E → Bool => ∃ h : V → Int,
    (∀ i : Fin n, ∀ j : Fin (n+1),
      h (i.succ,j) - h (i.castSucc,j) = (if x (.inl (i,j)) then 1 else -1)) ∧
    (∀ i : Fin (n+1), ∀ j : Fin n,
      h (i,j.succ) - h (i,j.castSucc) = (if x (.inr (i,j)) then 1 else -1))
  let fits := fun (P : Finset I) (x : E → Bool) => ∀ l ∈ P, x l.1 = l.2
  let core := fun P : Finset I =>
    (∃ x, fits P x) ∧ (¬ ∃ x, gradient x ∧ fits P x) ∧
    ∀ l ∈ P, ∃ x, gradient x ∧ fits (P.erase l) x
  let t := n/4
  (∃ P, core P ∧ P.card = 4*t^2 + 2*t + 1) ∧
    ∀ P, core P → P.card ≤ (n+1)^2 / 2 + 1 :=
  PEqualNP.Outside.L_lib_2823_aux.main
