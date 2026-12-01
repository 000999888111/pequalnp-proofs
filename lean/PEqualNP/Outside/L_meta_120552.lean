import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120552

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Gen

variable {α : Type} (A O D : α → α → α)

def Cand (L : List α) (s : α) : Prop :=
  ∃ x ∈ L, ∃ y ∈ L, s = A x y ∨ s = O x y ∨ s = D x y

theorem Cand.mono {L L' : List α} {s : α} (h : ∀ x ∈ L, x ∈ L') :
    Cand A O D L s → Cand A O D L' s := by
  rintro ⟨x, hx, y, hy, h2⟩
  exact ⟨x, h x hx, y, h y hy, h2⟩

theorem consSub {L L' : List α} (h : ∀ x ∈ L, x ∈ L') (s : α) :
    ∀ x ∈ s :: L, x ∈ s :: L' := by
  intro x hx
  simp only [List.mem_cons] at hx ⊢
  exact hx.imp id (h x)

def Reach (T : α) : ℕ → List α → Prop
  | 0, L => T ∈ L
  | k + 1, L => T ∈ L ∨ ∃ s, Cand A O D L s ∧ Reach T k (s :: L)

def ReachN (T : α) : ℕ → List α → List α → Prop
  | 0, L, _ => T ∈ L
  | k + 1, L, F => T ∈ L ∨ ∃ s, Cand A O D L s ∧ s ∉ F ∧ s ∉ L ∧ ReachN T k (s :: L) F

theorem Reach.monoL {T : α} : ∀ (k : ℕ) (L L' : List α), (∀ x ∈ L, x ∈ L') →
    Reach A O D T k L → Reach A O D T k L' := by
  intro k
  induction k with
  | zero => intro L L' h hr; exact h _ hr
  | succ k ih =>
    intro L L' h hr
    rcases hr with h1 | ⟨s, hc, hr⟩
    · exact Or.inl (h _ h1)
    · exact Or.inr ⟨s, hc.mono A O D h, ih _ _ (consSub h s) hr⟩

theorem Reach.monoK {T : α} : ∀ (k : ℕ) (L : List α), Reach A O D T k L →
    Reach A O D T (k + 1) L := by
  intro k
  induction k with
  | zero => intro L hr; exact Or.inl hr
  | succ k ih =>
    intro L hr
    rcases hr with h1 | ⟨s, hc, hr⟩
    · exact Or.inl h1
    · exact Or.inr ⟨s, hc, ih _ hr⟩

theorem Reach.monoLe {T : α} {k k' : ℕ} (h : k ≤ k') (L : List α) (hr : Reach A O D T k L) :
    Reach A O D T k' L := by
  induction h with
  | refl => exact hr
  | step _ ih => exact Reach.monoK A O D _ _ ih

theorem Reach.map {β : Type} (A' O' D' : β → β → β) (φ : α → β)
    (hc : ∀ x y s, (s = A x y ∨ s = O x y ∨ s = D x y) → ∀ L' : List β, φ x ∈ L' →
      φ y ∈ L' → Cand A' O' D' L' (φ s)) {T : α} : ∀ (k : ℕ) (L : List α),
    Reach A O D T k L → Reach A' O' D' (φ T) k (L.map φ) := by
  intro k
  induction k with
  | zero => intro L hr; exact List.mem_map_of_mem hr
  | succ k ih =>
    intro L hr
    rcases hr with h1 | ⟨s, ⟨x, hx, y, hy, hs⟩, hr⟩
    · exact Or.inl (List.mem_map_of_mem h1)
    · exact Or.inr ⟨φ s, hc x y s hs _ (List.mem_map_of_mem hx) (List.mem_map_of_mem hy),
        ih _ hr⟩

theorem ReachN.monoK {T : α} : ∀ (k : ℕ) (L F : List α), ReachN A O D T k L F →
    ReachN A O D T (k + 1) L F := by
  intro k
  induction k with
  | zero => intro L F hr; exact Or.inl hr
  | succ k ih =>
    intro L F hr
    rcases hr with h1 | ⟨s, hc, hf, hl, hr⟩
    · exact Or.inl h1
    · exact Or.inr ⟨s, hc, hf, hl, ih _ _ hr⟩

theorem ReachN.congrL {T : α} : ∀ (k : ℕ) (L L' F : List α), (∀ x, x ∈ L ↔ x ∈ L') →
    ReachN A O D T k L F → ReachN A O D T k L' F := by
  intro k
  induction k with
  | zero => intro L L' F h hr; exact (h _).1 hr
  | succ k ih =>
    intro L L' F h hr
    rcases hr with h1 | ⟨s, hc, hf, hl, hr⟩
    · exact Or.inl ((h _).1 h1)
    · refine Or.inr ⟨s, hc.mono A O D (fun x hx => (h x).1 hx), hf,
        fun hx => hl ((h s).2 hx), ?_⟩
      refine ih _ _ _ ?_ hr
      intro x
      simp only [List.mem_cons, h x]

theorem Reach.toN {T : α} : ∀ (k : ℕ) (L : List α), Reach A O D T k L →
    ReachN A O D T k L [] := by
  intro k
  induction k with
  | zero => intro L hr; exact hr
  | succ k ih =>
    intro L hr
    rcases hr with h1 | ⟨s, hc, hr⟩
    · exact Or.inl h1
    · by_cases hs : s ∈ L
      · refine ReachN.monoK A O D _ _ _ (ih L (Reach.monoL A O D _ _ _ ?_ hr))
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hs
        · exact hx
      · exact Or.inr ⟨s, hc, List.not_mem_nil, hs, ih _ hr⟩

theorem ReachN.dich {T c : α} : ∀ (k : ℕ) (L F : List α), Cand A O D L c → c ∉ L →
    ReachN A O D T k L F →
    ReachN A O D T k L (c :: F) ∨ ∃ k', k = k' + 1 ∧ ReachN A O D T k' (c :: L) F := by
  intro k
  induction k with
  | zero => intro L F _ _ hr; exact Or.inl hr
  | succ k ih =>
    intro L F hc hcL hr
    rcases hr with h1 | ⟨s, hs, hf, hl, hr⟩
    · exact Or.inl (Or.inl h1)
    · by_cases hsc : s = c
      · subst hsc
        exact Or.inr ⟨k, rfl, hr⟩
      · have hc' : Cand A O D (s :: L) c :=
          hc.mono A O D (fun x hx => List.mem_cons_of_mem _ hx)
        have hcL' : c ∉ s :: L := by
          intro hx
          rcases List.mem_cons.mp hx with h | h
          · exact hsc h.symm
          · exact hcL h
        rcases ih (s :: L) F hc' hcL' hr with h | ⟨k', hk, h⟩
        · refine Or.inl (Or.inr ⟨s, hs, ?_, hl, h⟩)
          intro hx
          rcases List.mem_cons.mp hx with h | h
          · exact hsc h
          · exact hf h
        · refine Or.inr ⟨k, rfl, ?_⟩
          subst hk
          refine Or.inr ⟨s, hs.mono A O D (fun x hx => List.mem_cons_of_mem _ hx), hf, ?_, ?_⟩
          · intro hx
            rcases List.mem_cons.mp hx with h | h
            · exact hsc h
            · exact hl h
          · refine ReachN.congrL A O D _ _ _ _ ?_ h
            intro x
            simp only [List.mem_cons]
            tauto

end Gen

abbrev BF (n : ℕ) : Type := (Fin n → Bool) → Bool

abbrev bDiff (a b : Bool) : Bool := a && !b

def x0 (n : ℕ) : Fin n → Bool := fun _ => false

def fT (n : ℕ) : BF n := fun _ => true
def fF (n : ℕ) : BF n := fun _ => false
def fV {n : ℕ} (p : Fin n) : BF n := fun x => x p
def fNot {n : ℕ} (a : BF n) : BF n := fun x => !(a x)
def fBin {n : ℕ} (c : Bool → Bool → Bool) (a b : BF n) : BF n := fun x => c (a x) (b x)

abbrev fAnd {n : ℕ} : BF n → BF n → BF n := fBin and
abbrev fOr {n : ℕ} : BF n → BF n → BF n := fBin or
abbrev fDiff {n : ℕ} : BF n → BF n → BF n := fBin bDiff

abbrev R {n : ℕ} (f : BF n) (k : ℕ) (L : List (BF n)) : Prop := Reach fAnd fOr fDiff f k L

def L0 (n : ℕ) : List (BF n) := fF n :: List.ofFn (fun p : Fin n => fV p)

def ph {n : ℕ} (u : (Fin n → Bool) → (Fin n → Bool)) (g : BF n) : BF n :=
  fun z => xor (g (u z)) (g (u (x0 n)))

abbrev nz {n : ℕ} (g : BF n) : BF n := ph id g

theorem nz_cases (c : Bool → Bool → Bool) (hc : c = and ∨ c = or ∨ c = bDiff) (cx cy : Bool) :
    (∀ a b : Bool, xor (c a b) (c cx cy) = and (xor a cx) (xor b cy)) ∨
    (∀ a b : Bool, xor (c a b) (c cx cy) = or (xor a cx) (xor b cy)) ∨
    (∀ a b : Bool, xor (c a b) (c cx cy) = bDiff (xor a cx) (xor b cy)) ∨
    (∀ a b : Bool, xor (c a b) (c cx cy) = bDiff (xor b cy) (xor a cx)) := by
  rcases hc with rfl | rfl | rfl <;> cases cx <;> cases cy <;> decide

theorem ph_bin {n : ℕ} (u : (Fin n → Bool) → (Fin n → Bool)) (c : Bool → Bool → Bool)
    (hc : c = and ∨ c = or ∨ c = bDiff) (X Y : BF n) :
    ph u (fBin c X Y) = fAnd (ph u X) (ph u Y) ∨ ph u (fBin c X Y) = fOr (ph u X) (ph u Y) ∨
    ph u (fBin c X Y) = fDiff (ph u X) (ph u Y) ∨
    ph u (fBin c X Y) = fDiff (ph u Y) (ph u X) := by
  rcases nz_cases c hc (X (u (x0 n))) (Y (u (x0 n))) with h | h | h | h
  · exact Or.inl (by funext z; exact h _ _)
  · exact Or.inr (Or.inl (by funext z; exact h _ _))
  · exact Or.inr (Or.inr (Or.inl (by funext z; exact h _ _)))
  · exact Or.inr (Or.inr (Or.inr (by funext z; exact h _ _)))

theorem ph_cand {n : ℕ} (u : (Fin n → Bool) → (Fin n → Bool)) (c : Bool → Bool → Bool)
    (hc : c = and ∨ c = or ∨ c = bDiff) (X Y : BF n) (L : List (BF n)) (hX : ph u X ∈ L)
    (hY : ph u Y ∈ L) : Cand fAnd fOr fDiff L (ph u (fBin c X Y)) := by
  rcases ph_bin u c hc X Y with h | h | h | h
  · exact ⟨_, hX, _, hY, Or.inl h⟩
  · exact ⟨_, hX, _, hY, Or.inr (Or.inl h)⟩
  · exact ⟨_, hX, _, hY, Or.inr (Or.inr h)⟩
  · exact ⟨_, hY, _, hX, Or.inr (Or.inr h)⟩

theorem ph_pres {n : ℕ} (u : (Fin n → Bool) → (Fin n → Bool)) (x y s : BF n)
    (hs : s = fAnd x y ∨ s = fOr x y ∨ s = fDiff x y) (L : List (BF n)) (hX : ph u x ∈ L)
    (hY : ph u y ∈ L) : Cand fAnd fOr fDiff L (ph u s) := by
  rcases hs with rfl | rfl | rfl
  · exact ph_cand u and (Or.inl rfl) x y L hX hY
  · exact ph_cand u or (Or.inr (Or.inl rfl)) x y L hX hY
  · exact ph_cand u bDiff (Or.inr (Or.inr rfl)) x y L hX hY

theorem nz_F {n : ℕ} : nz (fF n) = fF n := rfl

theorem nz_T {n : ℕ} : nz (fT n) = fF n := rfl

theorem nz_not {n : ℕ} (w : BF n) : nz (fNot w) = nz w := by
  funext z
  show xor (!(w z)) (!(w (x0 n))) = xor (w z) (w (x0 n))
  cases w z <;> cases w (x0 n) <;> rfl

def isNot : GateOp → Bool
  | GateOp.not => true
  | _ => false

def cnt : List Gate → ℕ
  | [] => 0
  | g :: gs => cond (isNot g.op) (cnt gs) (cnt gs + 1)

theorem cnt_le : ∀ gs : List Gate, cnt gs ≤ gs.length := by
  intro gs
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    show cond (isNot g.op) (cnt gs) (cnt gs + 1) ≤ gs.length + 1
    cases isNot g.op
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

theorem cnt_lt : ∀ gs : List Gate, (∃ g ∈ gs, g.op = GateOp.not) → cnt gs + 1 ≤ gs.length := by
  intro gs
  induction gs with
  | nil => rintro ⟨g, hg, _⟩; exact absurd hg List.not_mem_nil
  | cons g gs ih =>
    rintro ⟨g', hg', hn⟩
    show cond (isNot g.op) (cnt gs) (cnt gs + 1) + 1 ≤ gs.length + 1
    rcases List.mem_cons.mp hg' with rfl | hg'
    · rw [hn]
      exact Nat.succ_le_succ (cnt_le gs)
    · have := ih ⟨g', hg', hn⟩
      have h2 := cnt_le gs
      cases isNot g.op
      · exact Nat.succ_le_succ this
      · exact Nat.succ_le_succ h2

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def wf {n : ℕ} (W : List (BF n)) (i : ℕ) : BF n := fun x => (W.map (fun w => w x)).getD i false

def gf {n : ℕ} (W : List (BF n)) (g : Gate) : BF n :=
  fun x => g.op.eval (g.inputs.map fun i => (W.map (fun w => w x)).getD i false)

theorem wf_mem {n : ℕ} {W L : List (BF n)} (hF : fF n ∈ L) (hW : ∀ w ∈ W, nz w ∈ L) (i : ℕ) :
    nz (wf W i) ∈ L := by
  by_cases h : i < W.length
  · have e : wf W i = W[i] := by
      funext x
      simp [wf, List.getD_eq_getElem?_getD, h]
    rw [e]
    exact hW _ (List.getElem_mem h)
  · have e : wf W i = fF n := by
      funext x
      have : W.length ≤ i := not_lt.mp h
      simp [wf, fF, List.getD_eq_getElem?_getD, this]
    rw [e]
    exact hF

theorem gf_step {n : ℕ} {W L : List (BF n)} (hF : fF n ∈ L) (hW : ∀ w ∈ W, nz w ∈ L)
    (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    nz (gf W g) ∈ L ∨ (isNot g.op = false ∧ Cand fAnd fOr fDiff L (nz (gf W g))) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only at hop hlen
  have hm := fun i => wf_mem hF hW i
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · left
    rcases hop with rfl | rfl | rfl
    · have e : gf W ⟨GateOp.and, []⟩ = fT n := by funext x; simp [gf, GateOp.eval, fT]
      rw [e]; exact hF
    · have e : gf W ⟨GateOp.or, []⟩ = fF n := by funext x; simp [gf, GateOp.eval, fF]
      rw [e]; exact hF
    · have e : gf W ⟨GateOp.not, []⟩ = fT n := by funext x; simp [gf, GateOp.eval, fT]
      rw [e]; exact hF
  · left
    rcases hop with rfl | rfl | rfl
    · have e : gf W ⟨GateOp.and, [a]⟩ = wf W a := by funext x; simp [gf, GateOp.eval, wf]
      rw [e]; exact hm a
    · have e : gf W ⟨GateOp.or, [a]⟩ = wf W a := by funext x; simp [gf, GateOp.eval, wf]
      rw [e]; exact hm a
    · have e : gf W ⟨GateOp.not, [a]⟩ = fNot (wf W a) := by
        funext x; simp [gf, GateOp.eval, wf, fNot]
      rw [e, nz_not]; exact hm a
  · rcases hop with rfl | rfl | rfl
    · right
      have e : gf W ⟨GateOp.and, [a, b]⟩ = fBin and (wf W a) (wf W b) := by
        funext x; simp [gf, GateOp.eval, wf, fBin]
      rw [e]
      exact ⟨rfl, ph_cand id and (Or.inl rfl) _ _ L (hm a) (hm b)⟩
    · right
      have e : gf W ⟨GateOp.or, [a, b]⟩ = fBin or (wf W a) (wf W b) := by
        funext x; simp [gf, GateOp.eval, wf, fBin]
      rw [e]
      exact ⟨rfl, ph_cand id or (Or.inr (Or.inl rfl)) _ _ L (hm a) (hm b)⟩
    · left
      have e : gf W ⟨GateOp.not, [a, b]⟩ = fNot (wf W a) := by
        funext x; simp [gf, GateOp.eval, wf, fNot]
      rw [e, nz_not]; exact hm a
  · simp at hlen

theorem prog_of_gates {n : ℕ} : ∀ (gs : List Gate) (W L : List (BF n)), fF n ∈ L →
    (∀ w ∈ W, nz w ∈ L) →
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2) →
    ∀ o : ℕ, R (nz (fun x => (gs.foldl stepW (W.map (fun w => w x))).getD o false))
      (cnt gs) L := by
  intro gs
  induction gs with
  | nil =>
    intro W L hF hW _ o
    exact wf_mem hF hW o
  | cons g gs ih =>
    intro W L hF hW hg o
    have e : (fun x : Fin n → Bool =>
          ((g :: gs).foldl stepW (W.map (fun w => w x))).getD o false)
        = (fun x => (gs.foldl stepW ((W ++ [gf W g]).map (fun w => w x))).getD o false) := by
      funext x
      simp [stepW, gf]
    rw [e]
    have hg' := fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    show R _ (cond (isNot g.op) (cnt gs) (cnt gs + 1)) L
    rcases gf_step hF hW g (hg g List.mem_cons_self) with hin | ⟨hn, hc⟩
    · have h := ih (W ++ [gf W g]) L hF (by
        intro w hw
        rcases List.mem_append.mp hw with h | h
        · exact hW w h
        · simp only [List.mem_singleton] at h
          rw [h]; exact hin) hg' o
      cases isNot g.op
      · exact Reach.monoK fAnd fOr fDiff _ _ h
      · exact h
    · rw [hn]
      refine Or.inr ⟨nz (gf W g), hc, ?_⟩
      refine ih (W ++ [gf W g]) (nz (gf W g) :: L) (List.mem_cons_of_mem _ hF) ?_ hg' o
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact List.mem_cons_of_mem _ (hW w h)
      · simp only [List.mem_singleton] at h
        rw [h]; exact List.mem_cons_self

theorem prog_of_gatelist {n : ℕ} (f : BF n) (gates : List Gate) (o : ℕ)
    (hok : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (he : ∀ x : Fin n → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = f x) :
    R (nz f) (cnt gates) (L0 n) := by
  have e : f = (fun x => (gates.foldl stepW
      ((List.ofFn (fun p : Fin n => fV p)).map (fun w => w x))).getD o false) := by
    funext x
    rw [← he x]
    have e2 : (List.ofFn (fun p : Fin n => fV p)).map (fun w => w x) = List.ofFn x := by
      rw [List.map_ofFn]; rfl
    rw [e2]
    rfl
  rw [e]
  refine prog_of_gates gates _ (L0 n) List.mem_cons_self ?_ hok o
  intro w hw
  obtain ⟨q, rfl⟩ := (List.mem_ofFn' _ _).mp hw
  have e3 : nz (fV q) = fV q := by
    funext z
    show xor (z q) false = z q
    cases z q <;> rfl
  rw [e3]
  exact List.mem_cons_of_mem _ ((List.mem_ofFn' _ _).mpr ⟨q, rfl⟩)

def upd {n : ℕ} (p : Fin n) (b : Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = p then b else x i

def rho {n : ℕ} (p : Fin n) (b : Bool) (g : BF n) : BF n := fun x => g (upd p b x)

abbrev phi {n : ℕ} (p : Fin n) (b : Bool) (g : BF n) : BF n := ph (upd p b) g

def Fix {n : ℕ} (p : Fin n) (g : BF n) : Prop := (∀ b, rho p b g = g) ∧ g (x0 n) = false

def Good {n : ℕ} (p : Fin n) (L : List (BF n)) : Prop :=
  fF n ∈ L ∧ ∀ g ∈ L, g = fV p ∨ Fix p g

theorem fix_phi {n : ℕ} {p : Fin n} {g : BF n} (h : Fix p g) (b : Bool) : phi p b g = g := by
  funext z
  have h1 := congrFun (h.1 b) z
  have h2 := congrFun (h.1 b) (x0 n)
  simp only [rho] at h1 h2
  show xor (g (upd p b z)) (g (upd p b (x0 n))) = g z
  rw [h1, h2, h.2]
  cases g z <;> rfl

theorem upd_self {n : ℕ} (p : Fin n) (b : Bool) (w : Fin n → Bool) : upd p b w p = b := by
  simp [upd]

theorem phi_var {n : ℕ} (p : Fin n) (b : Bool) : phi p b (fV p) = fF n := by
  funext z
  show xor (upd p b z p) (upd p b (x0 n) p) = false
  rw [upd_self, upd_self]
  cases b <;> rfl

theorem fix_bin {n : ℕ} {p : Fin n} (c : Bool → Bool → Bool) (hc0 : c false false = false)
    {x y : BF n} (hx : Fix p x) (hy : Fix p y) : Fix p (fBin c x y) := by
  refine ⟨fun b => ?_, ?_⟩
  · show fBin c (rho p b x) (rho p b y) = _
    rw [hx.1 b, hy.1 b]
  · show c (x (x0 n)) (y (x0 n)) = false
    rw [hx.2, hy.2, hc0]

theorem xor_false_eq (a b : Bool) (h : xor a b = false) : a = b := by
  revert h; cases a <;> cases b <;> decide

theorem un_const (g : Bool → Bool) (h : g true = g false) (a b : Bool) :
    xor (g a) (g b) = false := by
  cases a <;> cases b <;> simp [h]

theorem un_inj (g : Bool → Bool) (h : ¬ g true = g false) (a b : Bool) :
    xor (g a) (g b) = xor a b := by
  cases a <;> cases b <;> revert h <;> cases g true <;> cases g false <;> decide

theorem absorb_l {n : ℕ} (u : (Fin n → Bool) → (Fin n → Bool)) (c : Bool → Bool → Bool)
    (X Y : BF n) (h : ph u X = fF n) :
    ph u (fBin c X Y) = fF n ∨ ph u (fBin c X Y) = ph u Y := by
  have hX : ∀ z, X (u z) = X (u (x0 n)) := fun z => xor_false_eq _ _ (congrFun h z)
  by_cases hcc : c (X (u (x0 n))) true = c (X (u (x0 n))) false
  · left
    funext z
    show xor (c (X (u z)) (Y (u z))) (c (X (u (x0 n))) (Y (u (x0 n)))) = false
    rw [hX z]
    exact un_const (c (X (u (x0 n)))) hcc _ _
  · right
    funext z
    show xor (c (X (u z)) (Y (u z))) (c (X (u (x0 n))) (Y (u (x0 n))))
      = xor (Y (u z)) (Y (u (x0 n)))
    rw [hX z]
    exact un_inj (c (X (u (x0 n)))) hcc _ _

theorem absorb_r {n : ℕ} (u : (Fin n → Bool) → (Fin n → Bool)) (c : Bool → Bool → Bool)
    (X Y : BF n) (h : ph u Y = fF n) :
    ph u (fBin c X Y) = fF n ∨ ph u (fBin c X Y) = ph u X :=
  absorb_l u (fun a b => c b a) Y X h

theorem Good.cons {n : ℕ} {p : Fin n} {L : List (BF n)} (h : Good p L) {t : BF n}
    (ht : Fix p t) : Good p (t :: L) := by
  obtain ⟨h2, h3⟩ := h
  refine ⟨List.mem_cons_of_mem _ h2, ?_⟩
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact Or.inr ht
  · exact h3 g hg

theorem phase2 {n : ℕ} (p : Fin n) (b : Bool) (f : BF n) (h1 : phi p b f ≠ fF n)
    (h3 : ¬ ∀ b, rho p b f = f) : ∀ (k : ℕ) (L : List (BF n)) (s : BF n),
    Good p L → phi p b s = fF n → R f k (s :: L) →
    ∃ k', k = k' + 1 ∧ R (phi p b f) k' L := by
  have hmemF : ∀ (L : List (BF n)) (s : BF n), Good p L → phi p b s = fF n →
      f ∈ s :: L → False := by
    intro L s hG hs hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h1 hs
    · rcases hG.2 f hf with rfl | h
      · exact h1 (phi_var p b)
      · exact h3 h.1
  intro k
  induction k with
  | zero => intro L s hG hs hr; exact (hmemF L s hG hs hr).elim
  | succ k ih =>
    intro L s hG hs hr
    rcases hr with hr | ⟨t, ⟨x, hx, y, hy, ht⟩, hr⟩
    · exact (hmemF L s hG hs hr).elim
    · obtain ⟨hGF, hGall⟩ := hG
      have cls : ∀ z ∈ s :: L, phi p b z = fF n ∨ (z ∈ L ∧ Fix p z) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl hs
        · rcases hGall z hz with rfl | h
          · exact Or.inl (phi_var p b)
          · exact Or.inr ⟨hz, h⟩
      have rmem : ∀ z ∈ s :: L, phi p b z ∈ L := by
        intro z hz
        rcases cls z hz with h | ⟨h, hi⟩
        · rw [h]; exact hGF
        · rw [fix_phi hi b]; exact h
      have red : phi p b t ∈ L → ∃ k', k + 1 = k' + 1 ∧ R (phi p b f) k' L := by
        intro htL
        refine ⟨k, rfl, ?_⟩
        have hm := Reach.map fAnd fOr fDiff fAnd fOr fDiff (phi p b) (ph_pres (upd p b)) k _ hr
        refine Reach.monoL fAnd fOr fDiff _ _ _ ?_ hm
        intro z hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        rcases List.mem_cons.mp hw with rfl | hw
        · exact htL
        · exact rmem w hw
      have keep : Cand fAnd fOr fDiff L t → Fix p t →
          ∃ k', k + 1 = k' + 1 ∧ R (phi p b f) k' L := by
        intro hc hi
        have hr' : R f k (s :: t :: L) := by
          refine Reach.monoL fAnd fOr fDiff _ _ _ ?_ hr
          intro z hz
          simp only [List.mem_cons] at hz ⊢
          tauto
        obtain ⟨k', rfl, h⟩ := ih (t :: L) s (Good.cons ⟨hGF, hGall⟩ hi) hs hr'
        exact ⟨k' + 1, rfl, Or.inr ⟨t, hc, h⟩⟩
      have main : ∀ c : Bool → Bool → Bool, c false false = false → t = fBin c x y →
          (x ∈ L → y ∈ L → Cand fAnd fOr fDiff L t) →
          ∃ k', k + 1 = k' + 1 ∧ R (phi p b f) k' L := by
        intro c hc0 e hcand
        rcases cls x hx with hxc | ⟨hxL, hxi⟩
        · apply red
          rw [e]
          show ph (upd p b) (fBin c x y) ∈ L
          rcases (absorb_l (upd p b) c x y hxc :
              phi p b (fBin c x y) = fF n ∨ phi p b (fBin c x y) = phi p b y) with h | h
          · rw [h]; exact hGF
          · rw [h]; exact rmem y hy
        · rcases cls y hy with hyc | ⟨hyL, hyi⟩
          · apply red
            rw [e]
            show ph (upd p b) (fBin c x y) ∈ L
            rcases (absorb_r (upd p b) c x y hyc :
                phi p b (fBin c x y) = fF n ∨ phi p b (fBin c x y) = phi p b x) with h | h
            · rw [h]; exact hGF
            · rw [h]; exact rmem x hx
          · exact keep (hcand hxL hyL) (e ▸ fix_bin c hc0 hxi hyi)
      rcases ht with e | e | e
      · exact main and rfl e (fun a b => ⟨x, a, y, b, Or.inl e⟩)
      · exact main or rfl e (fun a b => ⟨x, a, y, b, Or.inr (Or.inl e)⟩)
      · exact main bDiff rfl e (fun a b => ⟨x, a, y, b, Or.inr (Or.inr e)⟩)

theorem one_gate {n : ℕ} (p : Fin n) (b : Bool) (f : BF n) (h1 : phi p b f ≠ fF n)
    (h3 : ¬ ∀ b, rho p b f = f) (k : ℕ) (L : List (BF n)) (hG : Good p L)
    (hr : R f k L) : ∃ k', k = k' + 1 ∧ R (phi p b f) k' L := by
  refine phase2 p b f h1 h3 k L (fF n) hG rfl ?_
  exact Reach.monoL fAnd fOr fDiff _ _ _ (fun x hx => List.mem_cons_of_mem _ hx) hr

theorem kill_l {n : ℕ} (p : Fin n) (b : Bool) (c : Bool → Bool → Bool)
    (hc : c b true = c b false) (y : BF n) : phi p b (fBin c (fV p) y) = fF n := by
  funext z
  show xor (c (upd p b z p) (y (upd p b z))) (c (upd p b (x0 n) p) (y (upd p b (x0 n)))) = false
  rw [upd_self, upd_self]
  exact un_const (c b) hc _ _

theorem kill_r {n : ℕ} (p : Fin n) (b : Bool) (c : Bool → Bool → Bool)
    (hc : c true b = c false b) (y : BF n) : phi p b (fBin c y (fV p)) = fF n :=
  kill_l p b (fun a d => c d a) hc y

theorem two_gates {n : ℕ} (p : Fin n) (f : BF n) (h0 : phi p false f ≠ fF n)
    (h1 : phi p true f ≠ fF n) (h3 : ¬ ∀ b, rho p b f = f) :
    ∀ (k : ℕ) (L : List (BF n)), Good p L → R f k L →
    ∃ k', k = k' + 2 ∧ (R (phi p false f) k' L ∨ R (phi p true f) k' L) := by
  have hmemF : ∀ (L : List (BF n)), Good p L → f ∈ L → False := by
    intro L hG hf
    rcases hG.2 f hf with rfl | h
    · exact h0 (phi_var p false)
    · exact h3 h.1
  intro k
  induction k with
  | zero => intro L hG hr; exact (hmemF L hG hr).elim
  | succ k ih =>
    intro L hG hr
    rcases hr with hr | ⟨t, ⟨x, hx, y, hy, ht⟩, hr⟩
    · exact (hmemF L hG hr).elim
    · have keep : Fix p t → ∃ k', k + 1 = k' + 2 ∧
          (R (phi p false f) k' L ∨ R (phi p true f) k' L) := by
        intro hi
        obtain ⟨k', rfl, h⟩ := ih (t :: L) (Good.cons hG hi) hr
        refine ⟨k' + 1, rfl, ?_⟩
        rcases h with h | h
        · exact Or.inl (Or.inr ⟨t, ⟨x, hx, y, hy, ht⟩, h⟩)
        · exact Or.inr (Or.inr ⟨t, ⟨x, hx, y, hy, ht⟩, h⟩)
      have kill : ∀ b : Bool, phi p b t = fF n → ∃ k', k + 1 = k' + 2 ∧
          (R (phi p false f) k' L ∨ R (phi p true f) k' L) := by
        intro b hc
        cases b
        · obtain ⟨k', rfl, h⟩ := phase2 p false f h0 h3 k L t hG hc hr
          exact ⟨k', rfl, Or.inl h⟩
        · obtain ⟨k', rfl, h⟩ := phase2 p true f h1 h3 k L t hG hc hr
          exact ⟨k', rfl, Or.inr h⟩
      have main : ∀ (c : Bool → Bool → Bool) (bl br : Bool), c false false = false →
          c bl true = c bl false → c true br = c false br → t = fBin c x y →
          ∃ k', k + 1 = k' + 2 ∧ (R (phi p false f) k' L ∨ R (phi p true f) k' L) := by
        intro c bl br hc0 hl hrr e
        rcases hG.2 x hx with rfl | hxi
        · exact kill bl (by rw [e]; exact kill_l p bl c hl y)
        · rcases hG.2 y hy with rfl | hyi
          · exact kill br (by rw [e]; exact kill_r p br c hrr x)
          · exact keep (e ▸ fix_bin c hc0 hxi hyi)
      rcases ht with e | e | e
      · exact main and false false rfl rfl rfl e
      · exact main or true true rfl rfl rfl e
      · exact main bDiff false true rfl rfl rfl e

theorem good_L0 {n : ℕ} (p : Fin n) : Good p (L0 n) := by
  refine ⟨List.mem_cons_self, ?_⟩
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact Or.inr ⟨fun _ => rfl, rfl⟩
  obtain ⟨q, rfl⟩ := (List.mem_ofFn' _ _).mp hg
  by_cases hq : q = p
  · exact Or.inl (by rw [hq])
  · refine Or.inr ⟨fun b => ?_, rfl⟩
    funext z
    simp [rho, upd, fV, hq]

theorem ne_F {n : ℕ} (g : BF n) (x : Fin n → Bool) (h : g x = true) : g ≠ fF n := by
  intro e; rw [e] at h; exact Bool.noConfusion h

theorem reads {n : ℕ} (p : Fin n) (g : BF n) (x : Fin n → Bool)
    (h : (rho p false g x != rho p true g x) = true) : ¬ ∀ b, rho p b g = g := by
  intro hi
  rw [hi false, hi true] at h
  simp at h

def pt {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.val

theorem all_pts {n : ℕ} (P : (Fin n → Bool) → Prop) (h : ∀ m < 2 ^ n, P (pt m)) :
    ∀ x : Fin n → Bool, P x := by
  intro x
  have e : x = pt (Nat.ofBits x) := by
    funext i
    exact (Nat.testBit_ofBits_lt x i.val i.isLt).symm
  rw [e]
  exact h _ (Nat.ofBits_lt_two_pow x)

def nd (FULL x y : ℕ) : ℕ := Nat.land x (Nat.xor FULL y)

abbrev NCand (FULL : ℕ) (L : List ℕ) (s : ℕ) : Prop := Cand Nat.land Nat.lor (nd FULL) L s

abbrev NReach (FULL T k : ℕ) (L : List ℕ) : Prop := Reach Nat.land Nat.lor (nd FULL) T k L

abbrev NReachN (FULL T k : ℕ) (L F : List ℕ) : Prop :=
  ReachN Nat.land Nat.lor (nd FULL) T k L F

def memb (a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: l => cond (Nat.beq a b) true (memb a l)

theorem memb_iff {a : ℕ} {l : List ℕ} : memb a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [memb]
  | cons b l ih =>
    simp only [memb, List.mem_cons]
    by_cases h : a = b
    · subst h; rw [Nat.beq_refl]; simp
    · have : Nat.beq a b = false := by
        rw [← Bool.not_eq_true]; exact fun hb => h (Nat.eq_of_beq_eq_true hb)
      rw [this]; simp [ih, h]

def force (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem force_eq (n : ℕ) (k : ℕ → Bool) : force n k = k n := by
  cases n <;> rfl

def cands2 (FULL : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => l.flatMap (fun y => [Nat.land x y, Nat.lor x y, nd FULL x y, nd FULL y x]) ++
      cands2 FULL l

def cands (FULL : ℕ) (L : List ℕ) : List ℕ := L.map (fun x => nd FULL x x) ++ cands2 FULL L

theorem cands2_sound (FULL : ℕ) : ∀ (L : List ℕ) (s : ℕ), s ∈ cands2 FULL L →
    NCand FULL L s := by
  intro L
  induction L with
  | nil => intro s hs; exact absurd hs List.not_mem_nil
  | cons x l ih =>
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have hx' : x ∈ x :: l := List.mem_cons_self
      have hy' : y ∈ x :: l := List.mem_cons_of_mem _ hy
      rcases h with h | h | h | h
      · exact ⟨x, hx', y, hy', Or.inl h⟩
      · exact ⟨x, hx', y, hy', Or.inr (Or.inl h)⟩
      · exact ⟨x, hx', y, hy', Or.inr (Or.inr h)⟩
      · exact ⟨y, hy', x, hx', Or.inr (Or.inr h)⟩
    · exact (ih s h).mono _ _ _ (fun z hz => List.mem_cons_of_mem _ hz)

theorem cands2_complete (FULL : ℕ) : ∀ (L : List ℕ) (x y : ℕ), x ∈ L → y ∈ L → x ≠ y →
    Nat.land x y ∈ cands2 FULL L ∧ Nat.lor x y ∈ cands2 FULL L ∧ nd FULL x y ∈ cands2 FULL L := by
  intro L
  induction L with
  | nil => intro x y hx; exact absurd hx List.not_mem_nil
  | cons a l ih =>
    intro x y hx hy hxy
    have key : ∀ z ∈ l, Nat.land a z ∈ cands2 FULL (a :: l) ∧ Nat.lor a z ∈ cands2 FULL (a :: l)
        ∧ nd FULL a z ∈ cands2 FULL (a :: l) ∧ nd FULL z a ∈ cands2 FULL (a :: l) := by
      intro z hz
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨z, hz, by simp⟩)
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx]; exact ⟨(key y hy).1, (key y hy).2.1, (key y hy).2.2.1⟩
    · rw [hy, show Nat.land x a = Nat.land a x from Nat.and_comm x a,
        show Nat.lor x a = Nat.lor a x from Nat.or_comm x a]
      exact ⟨(key x hx).1, (key x hx).2.1, (key x hx).2.2.2⟩
    · obtain ⟨h1, h2, h3⟩ := ih x y hx hy hxy
      exact ⟨List.mem_append_right _ h1, List.mem_append_right _ h2, List.mem_append_right _ h3⟩

theorem cands_sound {FULL : ℕ} {L : List ℕ} {s : ℕ} (h : s ∈ cands FULL L) :
    NCand FULL L s := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨x, hx, x, hx, Or.inr (Or.inr rfl)⟩
  · exact cands2_sound FULL L s h

theorem cands_complete {FULL : ℕ} {L : List ℕ} {s : ℕ} (h : NCand FULL L s) (hl : s ∉ L) :
    s ∈ cands FULL L := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  by_cases hxy : x = y
  · subst hxy
    rcases h with h | h | h
    · have e1 : Nat.land x x = x := Nat.and_self x
      rw [e1] at h; rw [h] at hl; exact absurd hx hl
    · have e1 : Nat.lor x x = x := Nat.or_self x
      rw [e1] at h; rw [h] at hl; exact absurd hx hl
    · rw [h]; exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · obtain ⟨h1, h2, h3⟩ := cands2_complete FULL L x y hx hy hxy
    rcases h with h | h | h
    · rw [h]; exact List.mem_append_right _ h1
    · rw [h]; exact List.mem_append_right _ h2
    · rw [h]; exact List.mem_append_right _ h3

def loop (f : ℕ → List ℕ → Bool) (L : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => false
  | c :: cs, F =>
    force c (fun c' => cond (memb c' L) (loop f L cs F)
      (cond (memb c' F) (loop f L cs F)
        (cond (f c' F) true (loop f L cs (c' :: F)))))

theorem loop_cons (f : ℕ → List ℕ → Bool) (L : List ℕ) (c : ℕ) (cs F : List ℕ) :
    loop f L (c :: cs) F = cond (memb c L) (loop f L cs F)
      (cond (memb c F) (loop f L cs F)
        (cond (f c F) true (loop f L cs (c :: F)))) := by
  simp only [loop, force_eq]

theorem land_abs1 (x y : ℕ) : Nat.beq (Nat.land x (Nat.land x y)) (Nat.land x y) = true := by
  have e : Nat.land x (Nat.land x y) = Nat.land x y := by
    show x &&& (x &&& y) = x &&& y
    rw [← Nat.and_assoc, Nat.and_self]
  rw [e]; exact Nat.beq_refl _

theorem land_abs2 (x y : ℕ) : Nat.beq (Nat.land y (Nat.land x y)) (Nat.land x y) = true := by
  have e : Nat.land y (Nat.land x y) = Nat.land x y := by
    show y &&& (x &&& y) = x &&& y
    rw [Nat.and_comm x y, ← Nat.and_assoc, Nat.and_self]
  rw [e]; exact Nat.beq_refl _

theorem lor_abs1 (x y : ℕ) : Nat.beq (Nat.lor x (Nat.lor x y)) (Nat.lor x y) = true := by
  have e : Nat.lor x (Nat.lor x y) = Nat.lor x y := by
    show x ||| (x ||| y) = x ||| y
    rw [← Nat.or_assoc, Nat.or_self]
  rw [e]; exact Nat.beq_refl _

theorem lor_abs2 (x y : ℕ) : Nat.beq (Nat.lor y (Nat.lor x y)) (Nat.lor x y) = true := by
  have e : Nat.lor y (Nat.lor x y) = Nat.lor x y := by
    show y ||| (x ||| y) = x ||| y
    rw [Nat.or_comm x y, ← Nat.or_assoc, Nat.or_self]
  rw [e]; exact Nat.beq_refl _

theorem nd_abs (FULL x y : ℕ) : Nat.beq (Nat.land x (nd FULL x y)) (nd FULL x y) = true :=
  land_abs1 x (Nat.xor FULL y)

def candCheck (FULL T : ℕ) (L U Dn : List ℕ) : Bool :=
  U.any (fun x => U.any (fun y => Nat.beq (Nat.land x y) T) ||
      L.any (fun y => Nat.beq (nd FULL x y) T)) ||
    Dn.any (fun x => Dn.any (fun y => Nat.beq (Nat.lor x y) T))

def upOf (T : ℕ) (L : List ℕ) : List ℕ := L.filter (fun x => Nat.beq (Nat.land x T) T)

def dnOf (T : ℕ) (L : List ℕ) : List ℕ := L.filter (fun x => Nat.beq (Nat.lor x T) T)

theorem candCheck_complete {FULL T : ℕ} {L : List ℕ} (h : NCand FULL L T) :
    candCheck FULL T L (upOf T L) (dnOf T L) = true := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  unfold candCheck
  rw [Bool.or_eq_true]
  rcases h with h | h | h
  · subst h
    left
    rw [List.any_eq_true]
    refine ⟨x, List.mem_filter.mpr ⟨hx, land_abs1 x y⟩, ?_⟩
    rw [Bool.or_eq_true]
    left
    rw [List.any_eq_true]
    exact ⟨y, List.mem_filter.mpr ⟨hy, land_abs2 x y⟩, Nat.beq_refl _⟩
  · subst h
    right
    rw [List.any_eq_true]
    refine ⟨x, List.mem_filter.mpr ⟨hx, lor_abs1 x y⟩, ?_⟩
    rw [List.any_eq_true]
    exact ⟨y, List.mem_filter.mpr ⟨hy, lor_abs2 x y⟩, Nat.beq_refl _⟩
  · subst h
    left
    rw [List.any_eq_true]
    refine ⟨x, List.mem_filter.mpr ⟨hx, nd_abs FULL x y⟩, ?_⟩
    rw [Bool.or_eq_true]
    right
    rw [List.any_eq_true]
    exact ⟨y, hy, Nat.beq_refl _⟩

def test2 (FULL T : ℕ) (L U Dn : List ℕ) (c : ℕ) : Bool :=
  (Nat.beq (Nat.land c T) T &&
      (U.any (fun z => Nat.beq (Nat.land c z) T) || L.any (fun z => Nat.beq (nd FULL c z) T) ||
        Nat.beq (nd FULL c c) T)) ||
    (Nat.beq (Nat.lor c T) T && Dn.any (fun z => Nat.beq (Nat.lor c z) T)) ||
    U.any (fun z => Nat.beq (nd FULL z c) T)

def check2 (FULL T : ℕ) (L : List ℕ) : Bool :=
  cond (candCheck FULL T L (upOf T L) (dnOf T L)) true
    ((cands FULL L).any (test2 FULL T L (upOf T L) (dnOf T L)))

theorem check2_complete {FULL T : ℕ} {L F : List ℕ} (hT : T ∉ L) (h : NReachN FULL T 2 L F) :
    check2 FULL T L = true := by
  rcases h with h | ⟨s, hc, _, hl, hr⟩
  · exact absurd h hT
  · have left : NCand FULL L T → check2 FULL T L = true := by
      intro h
      unfold check2
      rw [candCheck_complete h]; rfl
    have key : test2 FULL T L (upOf T L) (dnOf T L) s = true → check2 FULL T L = true := by
      intro h
      have : (cands FULL L).any (test2 FULL T L (upOf T L) (dnOf T L)) = true := by
        rw [List.any_eq_true]
        exact ⟨s, cands_complete hc hl, h⟩
      unfold check2
      rw [this]
      cases candCheck FULL T L (upOf T L) (dnOf T L) <;> rfl
    have kA : ∀ y ∈ L, T = Nat.land s y → check2 FULL T L = true := by
      intro y hy h
      apply key
      subst h
      unfold test2
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
        List.any_eq_true]
      exact Or.inl (Or.inl ⟨land_abs1 s y,
        Or.inl (Or.inl ⟨y, List.mem_filter.mpr ⟨hy, land_abs2 s y⟩, Nat.beq_refl _⟩)⟩)
    have kO : ∀ y ∈ L, T = Nat.lor s y → check2 FULL T L = true := by
      intro y hy h
      apply key
      subst h
      unfold test2
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true (Nat.beq (Nat.lor s _) _),
        List.any_eq_true]
      exact Or.inl (Or.inr ⟨lor_abs1 s y, y, List.mem_filter.mpr ⟨hy, lor_abs2 s y⟩,
        Nat.beq_refl _⟩)
    have kD1 : ∀ y ∈ L, T = nd FULL s y → check2 FULL T L = true := by
      intro y hy h
      apply key
      subst h
      unfold test2
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
        List.any_eq_true (l := L)]
      exact Or.inl (Or.inl ⟨nd_abs FULL s y, Or.inl (Or.inr ⟨y, hy, Nat.beq_refl _⟩)⟩)
    have kD2 : ∀ x ∈ L, T = nd FULL x s → check2 FULL T L = true := by
      intro x hx h
      apply key
      subst h
      unfold test2
      rw [Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨x, List.mem_filter.mpr ⟨hx, nd_abs FULL x s⟩, Nat.beq_refl _⟩
    have kD3 : T = nd FULL s s → check2 FULL T L = true := by
      intro h
      apply key
      subst h
      unfold test2
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true]
      exact Or.inl (Or.inl ⟨nd_abs FULL s s, Or.inr (Nat.beq_refl _)⟩)
    have hsT : T = s → check2 FULL T L = true := fun e => left (e ▸ hc)
    rcases hr with h | ⟨s2, hc2, _, _, hr2⟩
    · rcases List.mem_cons.mp h with h | h
      · exact hsT h
      · exact absurd h hT
    · have hr2' : T ∈ s2 :: s :: L := hr2
      rcases List.mem_cons.mp hr2' with h | h
      · subst h
        obtain ⟨x, hx, y, hy, hop⟩ := hc2
        have e1 : Nat.land s s = s := Nat.and_self s
        have e2 : Nat.lor s s = s := Nat.or_self s
        rcases hop with hop | hop | hop
        · rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
          · rw [hx, hy, e1] at hop; exact hsT hop
          · rw [hx] at hop; exact kA y hy hop
          · rw [hy, show Nat.land x s = Nat.land s x from Nat.and_comm x s] at hop
            exact kA x hx hop
          · exact left ⟨x, hx, y, hy, Or.inl hop⟩
        · rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
          · rw [hx, hy, e2] at hop; exact hsT hop
          · rw [hx] at hop; exact kO y hy hop
          · rw [hy, show Nat.lor x s = Nat.lor s x from Nat.or_comm x s] at hop
            exact kO x hx hop
          · exact left ⟨x, hx, y, hy, Or.inr (Or.inl hop)⟩
        · rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
          · rw [hx, hy] at hop; exact kD3 hop
          · rw [hx] at hop; exact kD1 y hy hop
          · rw [hy] at hop; exact kD2 x hx hop
          · exact left ⟨x, hx, y, hy, Or.inr (Or.inr hop)⟩
      · rcases List.mem_cons.mp h with h | h
        · exact hsT h
        · exact absurd h hT

def chk (FULL T : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, L, _ => memb T L
  | 1, L, _ => cond (memb T L) true (candCheck FULL T L (upOf T L) (dnOf T L))
  | 2, L, _ => cond (memb T L) true (check2 FULL T L)
  | k + 3, L, F =>
    cond (memb T L) true (loop (fun c F' => chk FULL T (k + 2) (c :: L) F') L (cands FULL L) F)

theorem loop_complete {FULL T : ℕ} (L : List ℕ) (f : ℕ → List ℕ → Bool) (k : ℕ)
    (ih : ∀ c F, NReachN FULL T k (c :: L) F → f c F = true) (hT : T ∉ L) :
    ∀ (cs F : List ℕ), (∀ c ∈ cs, NCand FULL L c) →
      (∀ s, NCand FULL L s → s ∉ L → s ∉ F → s ∈ cs) →
      NReachN FULL T (k + 1) L F → loop f L cs F = true := by
  intro cs
  induction cs with
  | nil =>
    intro F _ hcpl hr
    rcases hr with h | ⟨s, hc, hf, hl, _⟩
    · exact absurd h hT
    · exact absurd (hcpl s hc hl hf) List.not_mem_nil
  | cons c cs ihc =>
    intro F hs hcpl hr
    have hs' : ∀ c ∈ cs, NCand FULL L c := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    rw [loop_cons]
    have skip : c ∈ L ∨ c ∈ F → loop f L cs F = true := by
      intro hin
      refine ihc F hs' ?_ hr
      intro s hc hl hf
      rcases List.mem_cons.mp (hcpl s hc hl hf) with h | h
      · subst h
        rcases hin with h | h
        · exact absurd h hl
        · exact absurd h hf
      · exact h
    by_cases hcL : c ∈ L
    · rw [memb_iff.2 hcL]; exact skip (Or.inl hcL)
    · have hm : memb c L = false := by rw [← Bool.not_eq_true, memb_iff]; exact hcL
      rw [hm]
      by_cases hcF : c ∈ F
      · rw [memb_iff.2 hcF]; exact skip (Or.inr hcF)
      · have hm2 : memb c F = false := by rw [← Bool.not_eq_true, memb_iff]; exact hcF
        rw [hm2]
        rcases ReachN.dich Nat.land Nat.lor (nd FULL) _ _ _ (hs c List.mem_cons_self) hcL hr
          with h | ⟨k', hk, h⟩
        · have : loop f L cs (c :: F) = true := by
            refine ihc (c :: F) hs' ?_ h
            intro s hc hl hf
            rcases List.mem_cons.mp (hcpl s hc hl (fun hx => hf (List.mem_cons_of_mem _ hx)))
              with h | h
            · subst h; exact absurd List.mem_cons_self hf
            · exact h
          rw [this]; cases f c F <;> rfl
        · have hk' : k' = k := by omega
          subst hk'
          rw [ih c F h]; rfl

theorem chk_complete {FULL T : ℕ} : ∀ (k : ℕ) (L F : List ℕ),
    NReachN FULL T k L F → chk FULL T k L F = true := by
  intro k
  induction k with
  | zero => intro L F h; exact memb_iff.2 h
  | succ k ih =>
    intro L F h
    by_cases hT : T ∈ L
    · have hm : memb T L = true := memb_iff.2 hT
      rcases k with _ | _ | k <;> simp only [chk, hm, Bool.cond_true]
    · have hm : memb T L = false := by
        rw [← Bool.not_eq_true, memb_iff]; exact hT
      cases k with
      | zero =>
        simp only [chk, hm, Bool.cond_false]
        rcases h with h | ⟨s, hc, _, _, hr⟩
        · exact absurd h hT
        · rcases List.mem_cons.mp hr with h | h
          · subst h; exact candCheck_complete hc
          · exact absurd h hT
      | succ k =>
        cases k with
        | zero =>
          simp only [chk, hm, Bool.cond_false]
          exact check2_complete hT h
        | succ k =>
        simp only [chk, hm, Bool.cond_false]
        exact loop_complete L _ (k + 2) (fun c F' hr => ih (c :: L) F' hr) hT
          (cands FULL L) F (fun c hc => cands_sound hc)
          (fun s hc hl _ => cands_complete hc hl) h

def tt {n : ℕ} (N : ℕ) (e : ℕ → Fin n → Bool) (g : BF n) : ℕ :=
  Nat.ofBits (fun j : Fin N => g (e j.val))

theorem tt_testBit {n : ℕ} (N : ℕ) (e : ℕ → Fin n → Bool) (g : BF n) (i : ℕ) :
    (tt N e g).testBit i = (decide (i < N) && g (e i)) := by
  unfold tt
  by_cases h : i < N
  · rw [Nat.testBit_ofBits_lt _ _ h]; simp [h]
  · rw [Nat.testBit_ofBits_ge _ _ (not_lt.mp h)]; simp [h]

theorem tt_and {n : ℕ} (N : ℕ) (e : ℕ → Fin n → Bool) (a b : BF n) :
    tt N e (fAnd a b) = Nat.land (tt N e a) (tt N e b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show _ = (tt N e a &&& tt N e b).testBit i
  rw [Nat.testBit_and, tt_testBit, tt_testBit, tt_testBit]
  by_cases h : i < N <;> simp [h, fBin]

theorem tt_or {n : ℕ} (N : ℕ) (e : ℕ → Fin n → Bool) (a b : BF n) :
    tt N e (fOr a b) = Nat.lor (tt N e a) (tt N e b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show _ = (tt N e a ||| tt N e b).testBit i
  rw [Nat.testBit_or, tt_testBit, tt_testBit, tt_testBit]
  by_cases h : i < N <;> simp [h, fBin]

theorem tt_diff {n : ℕ} (N : ℕ) (e : ℕ → Fin n → Bool) (a b : BF n) :
    tt N e (fDiff a b) = nd (2 ^ N - 1) (tt N e a) (tt N e b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show _ = (tt N e a &&& ((2 ^ N - 1) ^^^ tt N e b)).testBit i
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, tt_testBit, tt_testBit,
    tt_testBit]
  by_cases h : i < N <;> simp [h, fBin]

theorem tt_F {n : ℕ} (N : ℕ) (e : ℕ → Fin n → Bool) : tt N e (fF n) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [tt_testBit]
  simp [fF]

theorem leaf {n : ℕ} (N FULL : ℕ) (e : ℕ → Fin n → Bool) (g : BF n) (T k : ℕ) (Ln : List ℕ)
    (hFULL : 2 ^ N - 1 = FULL) (hT : tt N e g = T) (hL0 : 0 ∈ Ln)
    (hLv : ∀ p : Fin n, tt N e (fV p) ∈ Ln)
    (hc : chk FULL T k Ln [] = false) : ∀ j : ℕ, R g j (L0 n) → k + 1 ≤ j := by
  intro j hr
  by_contra hlt
  have hjk : j ≤ k := by omega
  have h1 := Reach.monoLe fAnd fOr fDiff hjk _ hr
  have h2 := Reach.map fAnd fOr fDiff Nat.land Nat.lor (nd FULL) (tt N e) (by
    intro x y s hs L' hx hy
    rcases hs with rfl | rfl | rfl
    · exact ⟨_, hx, _, hy, Or.inl (tt_and N e x y)⟩
    · exact ⟨_, hx, _, hy, Or.inr (Or.inl (tt_or N e x y))⟩
    · exact ⟨_, hx, _, hy, Or.inr (Or.inr (by rw [tt_diff, hFULL]))⟩) k _ h1
  rw [hT] at h2
  have h3 : NReach FULL T k Ln := by
    refine Reach.monoL _ _ _ _ _ _ ?_ h2
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [tt_F]; exact hL0
    obtain ⟨q, rfl⟩ := (List.mem_ofFn' _ _).mp hw
    exact hLv q
  have h4 := chk_complete k Ln [] (Reach.toN Nat.land Nat.lor (nd FULL) k Ln h3)
  rw [hc] at h4
  exact Bool.false_ne_true h4

theorem lb_size {n : ℕ} (f : BF n) (B : ℕ) (hB : ∀ k : ℕ, R (nz f) k (L0 n) → B ≤ k) :
    ∀ t : ℕ, HasCircuitSize n f t → B ≤ t := by
  rintro t ⟨C, hC, hs, he⟩
  have hok : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2 := by
    intro g hg
    have := hC g hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have h1 := hB _ (prog_of_gatelist f C.gates C.output hok he)
  have h2 := cnt_le C.gates
  have h3 : C.gates.length ≤ t := hs
  omega

theorem not_shape {n : ℕ} (f : BF n) (B : ℕ) (hB : ∀ k : ℕ, R (nz f) k (L0 n) → B ≤ k)
    (Wg : List Gate) (wo : ℕ)
    (hWm : ∀ g ∈ Wg, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hWl : Wg.length ≤ B + 1)
    (hWe : ∀ x : Fin n → Bool, Circuit.eval ⟨Wg, wo⟩ (List.ofFn x) = f x)
    (gates : List Gate) (o : ℕ)
    (hok : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (he : ∀ x : Fin n → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = f x) :
    ∃ (gates' : List Gate) (o' : ℕ),
      (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gates'.length ≤ gates.length ∧
      ∀ x : Fin n → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = f x := by
  by_cases hn : ∃ g ∈ gates, g.op = GateOp.not
  · have h1 := hB _ (prog_of_gatelist f gates o hok he)
    have h2 := cnt_lt gates hn
    exact ⟨Wg, wo, hWm, by omega, hWe⟩
  · refine ⟨gates, o, ?_, Nat.le_refl _, he⟩
    intro g hg
    obtain ⟨h1, h2⟩ := hok g hg
    refine ⟨?_, h2⟩
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨g, hg, h⟩ hn

def monoOK (g : Gate) : Bool :=
  (match g.op with
    | GateOp.and => true
    | GateOp.or => true
    | _ => false) && decide (g.inputs.length ≤ 2)

theorem monoOK_sound (Wg : List Gate) (h : Wg.all monoOK = true) :
    ∀ g ∈ Wg, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  have h1 := List.all_eq_true.mp h g hg
  obtain ⟨op, ins⟩ := g
  unfold monoOK at h1
  rw [Bool.and_eq_true] at h1
  obtain ⟨h2, h3⟩ := h1
  refine ⟨?_, of_decide_eq_true h3⟩
  cases op <;> simp at h2 ⊢

def tblOK (c : ℕ) (F : List ℕ) : List (ℕ × List ℕ) → Bool
  | [] => false
  | e :: _ => decide (c = e.1 ∧ F = e.2)

def loopT (L : List ℕ) : List ℕ → List ℕ → List (ℕ × List ℕ) → Bool
  | [], _, _ => true
  | c :: cs, F, tbl =>
    cond (memb c L) (loopT L cs F tbl)
      (cond (memb c F) (loopT L cs F tbl)
        (cond (tblOK c F tbl) (loopT L cs (c :: F) tbl.tail) false))

def AllF (f : ℕ → List ℕ → Bool) : List (ℕ × List ℕ) → Prop
  | [] => True
  | e :: tl => f e.1 e.2 = false ∧ AllF f tl

theorem loop_false (f : ℕ → List ℕ → Bool) (L : List ℕ) : ∀ (cs F : List ℕ)
    (tbl : List (ℕ × List ℕ)), loopT L cs F tbl = true → AllF f tbl → loop f L cs F = false := by
  intro cs
  induction cs with
  | nil => intro F tbl _ _; rfl
  | cons c cs ih =>
    intro F tbl h ha
    rw [loop_cons]
    unfold loopT at h
    cases hL : memb c L
    · rw [hL] at h
      cases hF : memb c F
      · rw [hF] at h
        cases tbl with
        | nil => exact absurd h (by simp [tblOK])
        | cons e tl =>
          cases hk : tblOK c F (e :: tl)
          · rw [hk] at h; exact absurd h (by simp)
          · rw [hk] at h
            obtain ⟨h1, h2⟩ := of_decide_eq_true hk
            obtain ⟨ha1, ha2⟩ := ha
            rw [← h1, ← h2] at ha1
            simp only [Bool.cond_false, ha1]
            exact ih (c :: F) tl h ha2
      · rw [hF] at h
        simp only [Bool.cond_false, Bool.cond_true]
        exact ih F tbl h ha
    · rw [hL] at h
      simp only [Bool.cond_true]
      exact ih F tbl h ha

theorem chk_split (FULL T k : ℕ) (L F : List ℕ) (tbl : List (ℕ × List ℕ))
    (hT : memb T L = false) (hl : loopT L (cands FULL L) F tbl = true)
    (ha : AllF (fun c F' => chk FULL T (k + 2) (c :: L) F') tbl) :
    chk FULL T (k + 3) L F = false := by
  simp only [chk, hT, Bool.cond_false]
  exact loop_false _ L _ F tbl hl ha

theorem mono_shape {n : ℕ} (f : BF n) (B : ℕ) (hB : ∀ k : ℕ, R (nz f) k (L0 n) → B ≤ k)
    (Wg : List Gate) (wo : ℕ)
    (hWm : ∀ g ∈ Wg, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hWl : Wg.length ≤ B)
    (hWe : ∀ x : Fin n → Bool, Circuit.eval ⟨Wg, wo⟩ (List.ofFn x) = f x) :
    ∀ s : ℕ, HasCircuitSize n f s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro s hs
  have h1 := lb_size f B hB s hs
  refine ⟨⟨Wg, wo⟩, ?_, le_trans hWl h1, hWe⟩
  intro g hg
  obtain ⟨h2, h3⟩ := hWm g hg
  refine ⟨?_, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact h2

theorem mono_shape2 {n : ℕ} (f : BF n) (B : ℕ) (hB : ∀ k : ℕ, R (nz f) k (L0 n) → B ≤ k)
    (Wg : List Gate) (wo : ℕ)
    (hWm : ∀ g ∈ Wg, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hWl : Wg.length ≤ B + 1)
    (hWe : ∀ x : Fin n → Bool, Circuit.eval ⟨Wg, wo⟩ (List.ofFn x) = f x) :
    ∀ s : ℕ, HasCircuitSize n f s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  rintro s ⟨⟨gates, o⟩, hC, hs, he⟩
  have hok : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2 := by
    intro g hg
    have := hC g hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  obtain ⟨g2, o2, hm, hl, he2⟩ := not_shape f B hB Wg wo hWm hWl hWe gates o hok he
  have hs2 : gates.length ≤ s := hs
  refine ⟨⟨g2, o2⟩, ?_, le_trans hl hs2, he2⟩
  intro g hg
  obtain ⟨h2, h3⟩ := hm g hg
  refine ⟨?_, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact h2

theorem ReachN.toR {α : Type} (A O D : α → α → α) {T : α} : ∀ (k : ℕ) (L F : List α),
    ReachN A O D T k L F → Reach A O D T k L := by
  intro k
  induction k with
  | zero => intro L F h; exact h
  | succ k ih =>
    intro L F h
    rcases h with h | ⟨s, hc, _, _, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hc, ih _ _ hr⟩

theorem mem_L0 {n : ℕ} {x : BF n} (h : x ∈ L0 n) : x = fF n ∨ ∃ a, x = fV a := by
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · obtain ⟨q, rfl⟩ := (List.mem_ofFn' _ _).mp h
    exact Or.inr ⟨q, rfl⟩

theorem F_L0 {n : ℕ} : fF n ∈ L0 n := List.mem_cons_self

theorem var_L0 {n : ℕ} (a : Fin n) : fV a ∈ L0 n :=
  List.mem_cons_of_mem _ ((List.mem_ofFn' _ _).mpr ⟨a, rfl⟩)

theorem phi_L0 {n : ℕ} (p : Fin n) (b : Bool) (z : BF n) (hz : z ∈ L0 n) : phi p b z ∈ L0 n := by
  rcases (good_L0 p).2 z hz with rfl | hfx
  · rw [phi_var]; exact F_L0
  · rw [fix_phi hfx]; exact hz

theorem degen {n : ℕ} (x y s : BF n) (hx : x ∈ L0 n) (hy : y ∈ L0 n)
    (hd : x = fF n ∨ y = fF n ∨ x = y) (hs : s = fAnd x y ∨ s = fOr x y ∨ s = fDiff x y) :
    s ∈ L0 n := by
  rcases hd with hd | hd | hd
  · subst hd
    rcases hs with hs | hs | hs
    · have e : s = fF n := by rw [hs]; funext z; simp [fBin, fF]
      rw [e]; exact F_L0
    · have e : s = y := by rw [hs]; funext z; simp [fBin, fF]
      rw [e]; exact hy
    · have e : s = fF n := by rw [hs]; funext z; simp [fBin, fF, bDiff]
      rw [e]; exact F_L0
  · subst hd
    rcases hs with hs | hs | hs
    · have e : s = fF n := by rw [hs]; funext z; simp [fBin, fF]
      rw [e]; exact F_L0
    · have e : s = x := by rw [hs]; funext z; simp [fBin, fF]
      rw [e]; exact hx
    · have e : s = x := by rw [hs]; funext z; simp [fBin, fF, bDiff]
      rw [e]; exact hx
  · subst hd
    rcases hs with hs | hs | hs
    · have e : s = x := by rw [hs]; funext z; simp [fBin]
      rw [e]; exact hx
    · have e : s = x := by rw [hs]; funext z; simp [fBin]
      rw [e]; exact hx
    · have e : s = fF n := by rw [hs]; funext z; simp [fBin, fF, bDiff]
      rw [e]; exact F_L0

def opc : ℕ → Bool → Bool → Bool
  | 0 => and
  | 1 => or
  | _ => bDiff

def kL : ℕ → Bool
  | 1 => true
  | _ => false

def kR : ℕ → Bool
  | 0 => false
  | _ => true

theorem kL_ok (o : ℕ) : opc o (kL o) true = opc o (kL o) false := by
  rcases o with _ | _ | o <;> rfl

theorem kR_ok (o : ℕ) : opc o true (kR o) = opc o false (kR o) := by
  rcases o with _ | _ | o <;> rfl

theorem opc_ff (o : ℕ) : opc o false false = false := by
  rcases o with _ | _ | o <;> rfl

theorem first_step {n : ℕ} (f : BF n) (hf : f ∉ L0 n) (k : ℕ) (h : R f k (L0 n)) :
    ∃ k', k = k' + 1 ∧ ∃ (a b : Fin n) (o : ℕ), a ≠ b ∧ o < 3 ∧
      R f k' (fBin (opc o) (fV a) (fV b) :: L0 n) := by
  have h2 := Reach.toN fAnd fOr fDiff k (L0 n) h
  cases k with
  | zero => exact absurd h2 hf
  | succ k =>
    rcases h2 with h2 | ⟨s, ⟨x, hx, y, hy, hs⟩, _, hsL, hr⟩
    · exact absurd h2 hf
    · refine ⟨k, rfl, ?_⟩
      have hr' := ReachN.toR fAnd fOr fDiff k _ _ hr
      rcases mem_L0 hx with ex | ⟨a, ex⟩
      · exact absurd (degen x y s hx hy (Or.inl ex) hs) hsL
      rcases mem_L0 hy with ey | ⟨b, ey⟩
      · exact absurd (degen x y s hx hy (Or.inr (Or.inl ey)) hs) hsL
      by_cases hab : a = b
      · exact absurd (degen x y s hx hy (Or.inr (Or.inr (by rw [ex, ey, hab]))) hs) hsL
      subst ex
      subst ey
      rcases hs with hs | hs | hs
      · exact ⟨a, b, 0, hab, by omega, by rw [hs] at hr'; exact hr'⟩
      · exact ⟨a, b, 1, hab, by omega, by rw [hs] at hr'; exact hr'⟩
      · exact ⟨a, b, 2, hab, by omega, by rw [hs] at hr'; exact hr'⟩

theorem upd_upd {n : ℕ} (p : Fin n) (b b' : Bool) (z : Fin n → Bool) :
    upd p b (upd p b' z) = upd p b z := by
  funext i
  by_cases h : i = p <;> simp [upd, h]

theorem upd_comm {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (b b' : Bool) (z : Fin n → Bool) :
    upd q b (upd p b' z) = upd p b' (upd q b z) := by
  funext i
  simp only [upd]
  by_cases h : i = p
  · have h2 : ¬ i = q := fun e => hpq (h.symm.trans e)
    simp only [eq_false h2, eq_true h, ite_true, ite_false]
  · by_cases h2 : i = q
    · simp only [eq_true h2, eq_false h, ite_true, ite_false]
    · simp only [eq_false h2, eq_false h, ite_false]

theorem fix_F {n : ℕ} (p : Fin n) : Fix p (fF n) := ⟨fun _ => rfl, rfl⟩

theorem fix_same {n : ℕ} (p : Fin n) (b : Bool) (g : BF n) : Fix p (phi p b g) := by
  refine ⟨fun b' => ?_, ?_⟩
  · funext z
    show xor (g (upd p b (upd p b' z))) (g (upd p b (x0 n))) = xor (g (upd p b z)) (g (upd p b (x0 n)))
    rw [upd_upd]
  · show xor (g (upd p b (x0 n))) (g (upd p b (x0 n))) = false
    cases g (upd p b (x0 n)) <;> rfl

theorem fix_other {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (b : Bool) (g : BF n) (h : Fix p g) :
    Fix p (phi q b g) := by
  refine ⟨fun b' => ?_, ?_⟩
  · funext z
    show xor (g (upd q b (upd p b' z))) (g (upd q b (x0 n))) = xor (g (upd q b z)) (g (upd q b (x0 n)))
    rw [upd_comm p q hpq]
    have e := congrFun (h.1 b') (upd q b z)
    simp only [rho] at e
    rw [e]
  · show xor (g (upd q b (x0 n))) (g (upd q b (x0 n))) = false
    cases g (upd q b (x0 n)) <;> rfl

theorem fix_of {n : ℕ} (p : Fin n) (g : BF n) (h0 : ∀ m < 2 ^ n, rho p false g (pt m) = g (pt m))
    (h1 : ∀ m < 2 ^ n, rho p true g (pt m) = g (pt m)) (hz : g (x0 n) = false) : Fix p g := by
  refine ⟨fun b => ?_, hz⟩
  cases b
  · exact funext (all_pts (fun x => rho p false g x = g x) h0)
  · exact funext (all_pts (fun x => rho p true g x = g x) h1)

theorem fix_reach {n : ℕ} (p : Fin n) (g : BF n) : ∀ (k : ℕ) (L : List (BF n)),
    (∀ z ∈ L, Fix p z) → R g k L → Fix p g := by
  intro k
  induction k with
  | zero => intro L hL hr; exact hL g hr
  | succ k ih =>
    intro L hL hr
    rcases hr with hr | ⟨t, ⟨x, hx, y, hy, ht⟩, hr⟩
    · exact hL g hr
    · have htf : Fix p t := by
        rcases ht with ht | ht | ht
        · rw [ht]; exact fix_bin and rfl (hL x hx) (hL y hy)
        · rw [ht]; exact fix_bin or rfl (hL x hx) (hL y hy)
        · rw [ht]; exact fix_bin bDiff rfl (hL x hx) (hL y hy)
      refine ih (t :: L) ?_ hr
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · rw [hz]; exact htf
      · exact hL z hz

theorem not_L0 {n : ℕ} (f : BF n) (i j : Fin n) (hij : i ≠ j) (hi : ¬ ∀ b, rho i b f = f)
    (hj : ¬ ∀ b, rho j b f = f) : f ∉ L0 n := by
  intro h
  rcases mem_L0 h with e | ⟨a, e⟩
  · subst e
    exact hi (fun _ => rfl)
  · subst e
    by_cases hai : a = i
    · subst hai
      exact hj (fun b => by funext z; simp [rho, upd, fV, hij])
    · exact hi (fun b => by funext z; simp [rho, upd, fV, hai])

theorem direct {n : ℕ} (p : Fin n) (b : Bool) (f : BF n) (hfp : f ≠ fV p) :
    ∀ (k : ℕ) (L L' : List (BF n)), fF n ∈ L → (∀ g ∈ L, g = fV p ∨ g ∈ L') → R f k L →
      R f k L' ∨ ∃ k', k = k' + 1 ∧ R (phi p b f) k' (L.map (phi p b)) := by
  intro k
  induction k with
  | zero =>
    intro L L' _ hc hr
    rcases hc f hr with h | h
    · exact absurd h hfp
    · exact Or.inl h
  | succ k ih =>
    intro L L' hF hc hr
    rcases hr with hr | ⟨t, ⟨x, hx, y, hy, ht⟩, hr⟩
    · rcases hc f hr with h | h
      · exact absurd h hfp
      · exact Or.inl (Or.inl h)
    · have red : phi p b t ∈ L.map (phi p b) →
          ∃ k', k + 1 = k' + 1 ∧ R (phi p b f) k' (L.map (phi p b)) := by
        intro hin
        refine ⟨k, rfl, ?_⟩
        have hm := Reach.map fAnd fOr fDiff fAnd fOr fDiff (phi p b) (ph_pres (upd p b)) k _ hr
        refine Reach.monoL fAnd fOr fDiff _ _ _ ?_ hm
        intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · rw [hz]; exact hin
        · exact hz
      have hFm : fF n ∈ L.map (phi p b) := List.mem_map.mpr ⟨fF n, hF, rfl⟩
      by_cases hxp : x = fV p
      · have key : ∀ c : Bool → Bool → Bool, t = fBin c x y → phi p b t ∈ L.map (phi p b) := by
          intro c e
          rw [e]
          show ph (upd p b) (fBin c x y) ∈ L.map (phi p b)
          rcases (absorb_l (upd p b) c x y (by rw [hxp]; exact phi_var p b) :
              phi p b (fBin c x y) = fF n ∨ phi p b (fBin c x y) = phi p b y) with h | h
          · rw [h]; exact hFm
          · rw [h]; exact List.mem_map_of_mem hy
        rcases ht with e | e | e
        · exact Or.inr (red (key and e))
        · exact Or.inr (red (key or e))
        · exact Or.inr (red (key bDiff e))
      by_cases hyp : y = fV p
      · have key : ∀ c : Bool → Bool → Bool, t = fBin c x y → phi p b t ∈ L.map (phi p b) := by
          intro c e
          rw [e]
          show ph (upd p b) (fBin c x y) ∈ L.map (phi p b)
          rcases (absorb_r (upd p b) c x y (by rw [hyp]; exact phi_var p b) :
              phi p b (fBin c x y) = fF n ∨ phi p b (fBin c x y) = phi p b x) with h | h
          · rw [h]; exact hFm
          · rw [h]; exact List.mem_map_of_mem hx
        rcases ht with e | e | e
        · exact Or.inr (red (key and e))
        · exact Or.inr (red (key or e))
        · exact Or.inr (red (key bDiff e))
      have hx' : x ∈ L' := (hc x hx).resolve_left hxp
      have hy' : y ∈ L' := (hc y hy).resolve_left hyp
      have hc' : ∀ g ∈ t :: L, g = fV p ∨ g ∈ t :: L' := by
        intro g hg
        rcases List.mem_cons.mp hg with hg | hg
        · exact Or.inr (hg ▸ List.mem_cons_self)
        · exact (hc g hg).imp id (fun h => List.mem_cons_of_mem _ h)
      rcases ih (t :: L) (t :: L') (List.mem_cons_of_mem _ hF) hc' hr with h | ⟨k', hk, h⟩
      · exact Or.inl (Or.inr ⟨t, ⟨x, hx', y, hy', ht⟩, h⟩)
      · refine Or.inr ⟨k' + 1, by omega, Or.inr ⟨phi p b t, ?_, h⟩⟩
        exact ph_pres (upd p b) x y t ht _ (List.mem_map_of_mem hx) (List.mem_map_of_mem hy)

theorem read_twice {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (bq bp : Bool) (s f : BF n)
    (hs : phi q bq s = fF n) (hsp : phi p bp s ∈ L0 n)
    (hrd : ¬ ∀ b, rho p b (phi q bq f) = phi q bq f) (hfp : f ≠ fV p)
    (k : ℕ) (hr : R f k (s :: L0 n)) : ∃ k', k = k' + 1 ∧ R (phi p bp f) k' (L0 n) := by
  have hcov : ∀ g ∈ s :: L0 n, g = fV p ∨ g ∈ s :: (L0 n).map (phi p false) := by
    intro g hg
    rcases List.mem_cons.mp hg with hg | hg
    · exact Or.inr (hg ▸ List.mem_cons_self)
    · rcases (good_L0 p).2 g hg with e | hfx
      · exact Or.inl e
      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g, hg, fix_phi hfx false⟩))
  rcases direct p bp f hfp k (s :: L0 n) (s :: (L0 n).map (phi p false))
      (List.mem_cons_of_mem _ F_L0) hcov hr with h | ⟨k', hk, h⟩
  · exfalso
    have hm := Reach.map fAnd fOr fDiff fAnd fOr fDiff (phi q bq) (ph_pres (upd q bq)) k _ h
    have hall : ∀ z ∈ (s :: (L0 n).map (phi p false)).map (phi q bq), Fix p z := by
      intro z hz
      obtain ⟨w, hw, e⟩ := List.mem_map.mp hz
      subst e
      rcases List.mem_cons.mp hw with hw | hw
      · rw [hw, hs]; exact fix_F p
      · obtain ⟨v, _, e⟩ := List.mem_map.mp hw
        subst e
        exact fix_other p q hpq bq _ (fix_same p false v)
    exact hrd (fix_reach p _ _ _ hall hm).1
  · refine ⟨k', hk, Reach.monoL fAnd fOr fDiff _ _ _ ?_ h⟩
    intro z hz
    obtain ⟨w, hw, e⟩ := List.mem_map.mp hz
    subst e
    rcases List.mem_cons.mp hw with hw | hw
    · rw [hw]; exact hsp
    · exact phi_L0 p bp w hw

theorem sL {n : ℕ} (a b : Fin n) (o : ℕ) (bb : Bool) :
    phi a bb (fBin (opc o) (fV a) (fV b)) ∈ L0 n := by
  show ph (upd a bb) (fBin (opc o) (fV a) (fV b)) ∈ L0 n
  rcases (absorb_l (upd a bb) (opc o) (fV a) (fV b) (phi_var a bb) :
      phi a bb (fBin (opc o) (fV a) (fV b)) = fF n ∨
        phi a bb (fBin (opc o) (fV a) (fV b)) = phi a bb (fV b)) with h | h
  · rw [h]; exact F_L0
  · rw [h]; exact phi_L0 a bb _ (var_L0 b)

theorem sR {n : ℕ} (a b : Fin n) (o : ℕ) (bb : Bool) :
    phi b bb (fBin (opc o) (fV a) (fV b)) ∈ L0 n := by
  show ph (upd b bb) (fBin (opc o) (fV a) (fV b)) ∈ L0 n
  rcases (absorb_r (upd b bb) (opc o) (fV a) (fV b) (phi_var b bb) :
      phi b bb (fBin (opc o) (fV a) (fV b)) = fF n ∨
        phi b bb (fBin (opc o) (fV a) (fV b)) = phi b bb (fV a)) with h | h
  · rw [h]; exact F_L0
  · rw [h]; exact phi_L0 b bb _ (var_L0 a)

def ansOK {n : ℕ} (f : BF n) (S : List (Fin n × Bool)) (D : List (Fin n)) (a b : Fin n) (o : ℕ)
    (e : ℕ × ℕ × ℕ) : Bool :=
  match e.1 with
  | 0 => S.contains (a, kL o) && (phi a (kL o) f (pt e.2.1) &&
      (rho a false f (pt e.2.2) != rho a true f (pt e.2.2)))
  | 1 => S.contains (b, kR o) && (phi b (kR o) f (pt e.2.1) &&
      (rho b false f (pt e.2.2) != rho b true f (pt e.2.2)))
  | 2 => S.contains (a, e.2.2 != 0) &&
      (rho a false (phi b (kR o) f) (pt e.2.1) != rho a true (phi b (kR o) f) (pt e.2.1))
  | 3 => S.contains (b, e.2.2 != 0) &&
      (rho b false (phi a (kL o) f) (pt e.2.1) != rho b true (phi a (kL o) f) (pt e.2.1))
  | 4 => D.contains a
  | _ => D.contains b

def topOK {n : ℕ} (f : BF n) (S : List (Fin n × Bool)) (D : List (Fin n))
    (tbl : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.finRange n).all fun a => (List.finRange n).all fun b => (a == b) ||
    (List.range 3).all fun o => ansOK f S D a b o (tbl.getD ((a.val * n + b.val) * 3 + o) (9, 0, 0))

theorem top_rule {n : ℕ} (f : BF n) (S : List (Fin n × Bool)) (D : List (Fin n))
    (tbl : List (ℕ × ℕ × ℕ)) (hf : f ∉ L0 n) (hD : ∀ d ∈ D, Fix d f)
    (hOK : topOK f S D tbl = true) :
    ∀ k : ℕ, R f k (L0 n) → ∃ k', k = k' + 2 ∧ ∃ vb ∈ S, R (phi vb.1 vb.2 f) k' (L0 n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h
    obtain ⟨k1, rfl, a, b, o, hab, ho, hr⟩ := first_step f hf k h
    have he : ansOK f S D a b o (tbl.getD ((a.val * n + b.val) * 3 + o) (9, 0, 0)) = true := by
      have h1 := List.all_eq_true.mp hOK a (List.mem_finRange a)
      have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
      rw [Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · exact absurd (eq_of_beq h2) hab
      · exact List.all_eq_true.mp h2 o (List.mem_range.mpr ho)
    have hfa : ∀ v : Fin n, f ≠ fV v := fun v e => hf (e ▸ var_L0 v)
    have dead : ∀ v : Fin n, Fix v f → phi v false (fBin (opc o) (fV a) (fV b)) ∈ L0 n →
        ∃ k', k1 + 1 = k' + 2 ∧ ∃ vb ∈ S, R (phi vb.1 vb.2 f) k' (L0 n) := by
      intro v hv hsv
      have hm := Reach.map fAnd fOr fDiff fAnd fOr fDiff (phi v false) (ph_pres (upd v false)) k1 _ hr
      rw [fix_phi hv false] at hm
      have h0 : R f k1 (L0 n) := by
        refine Reach.monoL fAnd fOr fDiff _ _ _ ?_ hm
        intro z hz
        obtain ⟨w, hw, e⟩ := List.mem_map.mp hz
        subst e
        rcases List.mem_cons.mp hw with hw | hw
        · rw [hw]; exact hsv
        · exact phi_L0 v false w hw
      obtain ⟨k2, hk2, vb, hvb, h2⟩ := ih k1 (Nat.lt_succ_self k1) h0
      exact ⟨k2 + 1, by omega, vb, hvb, Reach.monoK fAnd fOr fDiff _ _ h2⟩
    generalize tbl.getD ((a.val * n + b.val) * 3 + o) (9, 0, 0) = e at he
    obtain ⟨tag, m1, m2⟩ := e
    unfold ansOK at he
    split at he
    · simp only [Bool.and_eq_true] at he
      obtain ⟨hS, h1, h3⟩ := he
      obtain ⟨k2, rfl, h2⟩ := phase2 a (kL o) f (ne_F _ _ h1) (reads a f _ h3) k1 (L0 n) _
        (good_L0 a) (kill_l a (kL o) (opc o) (kL_ok o) (fV b)) hr
      exact ⟨k2, rfl, (a, kL o), List.contains_iff_mem.mp hS, h2⟩
    · simp only [Bool.and_eq_true] at he
      obtain ⟨hS, h1, h3⟩ := he
      obtain ⟨k2, rfl, h2⟩ := phase2 b (kR o) f (ne_F _ _ h1) (reads b f _ h3) k1 (L0 n) _
        (good_L0 b) (kill_r b (kR o) (opc o) (kR_ok o) (fV a)) hr
      exact ⟨k2, rfl, (b, kR o), List.contains_iff_mem.mp hS, h2⟩
    · simp only [Bool.and_eq_true] at he
      obtain ⟨hS, h3⟩ := he
      obtain ⟨k2, rfl, h2⟩ := read_twice a b hab (kR o) (m2 != 0) _ f
        (kill_r b (kR o) (opc o) (kR_ok o) (fV a)) (sL a b o _) (reads a _ _ h3) (hfa a) k1 hr
      exact ⟨k2, rfl, (a, m2 != 0), List.contains_iff_mem.mp hS, h2⟩
    · simp only [Bool.and_eq_true] at he
      obtain ⟨hS, h3⟩ := he
      obtain ⟨k2, rfl, h2⟩ := read_twice b a (Ne.symm hab) (kL o) (m2 != 0) _ f
        (kill_l a (kL o) (opc o) (kL_ok o) (fV b)) (sR a b o _) (reads b _ _ h3) (hfa b) k1 hr
      exact ⟨k2, rfl, (b, m2 != 0), List.contains_iff_mem.mp hS, h2⟩
    · exact dead a (hD a (List.contains_iff_mem.mp he)) (sL a b o false)
    · exact dead b (hD b (List.contains_iff_mem.mp he)) (sR a b o false)

def F0 : BF 8 := fun x : Fin 8 → Bool => decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def F1 : BF 8 := fun x => Nat.testBit 115792089237316195423570985008687907852929702298719625575717435899202610528256 (Nat.ofBits x)

theorem F01 : F0 = F1 := funext (all_pts (fun x => F0 x = F1 x) (by decide +kernel))

def ev147 (j : ℕ) : Fin 8 → Bool := fun i => Nat.testBit j ([9999, 0, 9999, 9999, 1, 9999, 9999, 2].getD i.val 9999)

def ev157 (j : ℕ) : Fin 8 → Bool := fun i => Nat.testBit j ([9999, 0, 9999, 9999, 9999, 1, 9999, 2].getD i.val 9999)

def ev257 (j : ℕ) : Fin 8 → Bool := fun i => Nat.testBit j ([9999, 9999, 0, 9999, 9999, 1, 9999, 2].getD i.val 9999)

def ev267 (j : ℕ) : Fin 8 → Bool := fun i => Nat.testBit j ([9999, 9999, 0, 9999, 9999, 9999, 1, 2].getD i.val 9999)

def ev367 (j : ℕ) : Fin 8 → Bool := fun i => Nat.testBit j ([9999, 9999, 9999, 0, 9999, 9999, 1, 2].getD i.val 9999)

def ev467 (j : ℕ) : Fin 8 → Bool := fun i => Nat.testBit j ([9999, 9999, 9999, 9999, 0, 9999, 1, 2].getD i.val 9999)

def ev567 (j : ℕ) : Fin 8 → Bool := fun i => Nat.testBit j ([9999, 9999, 9999, 9999, 9999, 0, 1, 2].getD i.val 9999)

theorem ck8 : chk 255 232 3 [0, 170, 204, 240] [] = false := by decide +kernel

theorem nd6 : ∀ k : ℕ, R (phi (2 : Fin 8) false (phi (4 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev567 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd7 : ∀ k : ℕ, R (phi (5 : Fin 8) false (phi (4 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev267 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd8 : ∀ k : ℕ, R (phi (6 : Fin 8) false (phi (4 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev257 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd5 : ∀ k : ℕ, R (phi (4 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 6 ≤ k := by
  intro k h
  obtain ⟨k', rfl, vb, hvb, h'⟩ := top_rule (phi (4 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    [((2 : Fin 8), false), ((5 : Fin 8), false), ((6 : Fin 8), false)] [(0 : Fin 8), (1 : Fin 8), (3 : Fin 8), (4 : Fin 8)]
    [(9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 96, 32), (2, 0, 0), (0, 96, 32), (0, 96, 32), (2, 0, 0), (0, 96, 32), (0, 96, 32), (2, 0, 0), (0, 96, 32), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 96, 32), (3, 0, 0), (3, 64, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 68, 4), (2, 0, 0), (0, 68, 4), (0, 68, 4), (2, 0, 0), (0, 68, 4), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 96, 32), (3, 0, 0), (3, 32, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 68, 4), (3, 0, 0), (3, 4, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 36, 4), (2, 0, 0), (0, 36, 4), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 96, 32), (3, 0, 0), (3, 32, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 68, 4), (3, 0, 0), (3, 4, 0), (1, 36, 4), (3, 0, 0), (3, 4, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0)]
    (not_L0 _ (2 : Fin 8) (5 : Fin 8) (by decide) (reads (2 : Fin 8) _ (pt 32) (by decide +kernel)) (reads (5 : Fin 8) _ (pt 4) (by decide +kernel)))
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl; exacts [fix_other (0 : Fin 8) (4 : Fin 8) (by decide) false _ (fix_other (0 : Fin 8) (3 : Fin 8) (by decide) false _ (fix_other (0 : Fin 8) (1 : Fin 8) (by decide) false _ (fix_same (0 : Fin 8) false (nz F1)))), fix_other (1 : Fin 8) (4 : Fin 8) (by decide) false _ (fix_other (1 : Fin 8) (3 : Fin 8) (by decide) false _ (fix_same (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))), fix_other (3 : Fin 8) (4 : Fin 8) (by decide) false _ (fix_same (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))), fix_same (4 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))])
    (by decide +kernel) k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
  rcases hvb with rfl | rfl | rfl
  · have := nd6 k' h'
    omega
  · have := nd7 k' h'
    omega
  · have := nd8 k' h'
    omega

theorem nd4 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))) k (L0 8) → 7 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (4 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))
    (ne_F _ (pt 36) (by decide +kernel)) (reads (4 : Fin 8) _ (pt 64) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd5 k' h'
  omega

theorem nd3 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1))) k (L0 8) → 8 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (3 : Fin 8) false (phi (1 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))
    (ne_F _ (pt 36) (by decide +kernel)) (reads (3 : Fin 8) _ (pt 64) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd4 k' h'
  omega

theorem nd12 : ∀ k : ℕ, R (phi (2 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev567 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd13 : ∀ k : ℕ, R (phi (5 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev267 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd14 : ∀ k : ℕ, R (phi (6 : Fin 8) false (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev257 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd11 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 6 ≤ k := by
  intro k h
  obtain ⟨k', rfl, vb, hvb, h'⟩ := top_rule (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    [((2 : Fin 8), false), ((5 : Fin 8), false), ((6 : Fin 8), false)] [(0 : Fin 8), (1 : Fin 8), (3 : Fin 8), (4 : Fin 8)]
    [(9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 96, 32), (2, 0, 0), (0, 96, 32), (0, 96, 32), (2, 0, 0), (0, 96, 32), (0, 96, 32), (2, 0, 0), (0, 96, 32), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 96, 32), (3, 0, 0), (3, 64, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 68, 4), (2, 0, 0), (0, 68, 4), (0, 68, 4), (2, 0, 0), (0, 68, 4), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 96, 32), (3, 0, 0), (3, 32, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 68, 4), (3, 0, 0), (3, 4, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 36, 4), (2, 0, 0), (0, 36, 4), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 96, 32), (3, 0, 0), (3, 32, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 68, 4), (3, 0, 0), (3, 4, 0), (1, 36, 4), (3, 0, 0), (3, 4, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0)]
    (not_L0 _ (2 : Fin 8) (5 : Fin 8) (by decide) (reads (2 : Fin 8) _ (pt 32) (by decide +kernel)) (reads (5 : Fin 8) _ (pt 4) (by decide +kernel)))
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl; exacts [fix_other (0 : Fin 8) (3 : Fin 8) (by decide) false _ (fix_other (0 : Fin 8) (1 : Fin 8) (by decide) false _ (fix_other (0 : Fin 8) (4 : Fin 8) (by decide) false _ (fix_same (0 : Fin 8) false (nz F1)))), fix_other (1 : Fin 8) (3 : Fin 8) (by decide) false _ (fix_same (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))), fix_same (3 : Fin 8) false (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))), fix_other (4 : Fin 8) (3 : Fin 8) (by decide) false _ (fix_other (4 : Fin 8) (1 : Fin 8) (by decide) false _ (fix_same (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))])
    (by decide +kernel) k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
  rcases hvb with rfl | rfl | rfl
  · have := nd12 k' h'
    omega
  · have := nd13 k' h'
    omega
  · have := nd14 k' h'
    omega

theorem nd10 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))) k (L0 8) → 7 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (3 : Fin 8) false (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))
    (ne_F _ (pt 36) (by decide +kernel)) (reads (3 : Fin 8) _ (pt 64) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd11 k' h'
  omega

theorem nd9 : ∀ k : ℕ, R (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1))) k (L0 8) → 8 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (1 : Fin 8) false (phi (4 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))
    (ne_F _ (pt 36) (by decide +kernel)) (reads (1 : Fin 8) _ (pt 32) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd10 k' h'
  omega

theorem nd18 : ∀ k : ℕ, R (phi (2 : Fin 8) false (phi (4 : Fin 8) false (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev567 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd19 : ∀ k : ℕ, R (phi (5 : Fin 8) false (phi (4 : Fin 8) false (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev267 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd20 : ∀ k : ℕ, R (phi (6 : Fin 8) false (phi (4 : Fin 8) false (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev257 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd17 : ∀ k : ℕ, R (phi (4 : Fin 8) false (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 6 ≤ k := by
  intro k h
  obtain ⟨k', rfl, vb, hvb, h'⟩ := top_rule (phi (4 : Fin 8) false (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    [((2 : Fin 8), false), ((5 : Fin 8), false), ((6 : Fin 8), false)] [(0 : Fin 8), (1 : Fin 8), (3 : Fin 8), (4 : Fin 8)]
    [(9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 96, 32), (2, 0, 0), (0, 96, 32), (0, 96, 32), (2, 0, 0), (0, 96, 32), (0, 96, 32), (2, 0, 0), (0, 96, 32), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 96, 32), (3, 0, 0), (3, 64, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 68, 4), (2, 0, 0), (0, 68, 4), (0, 68, 4), (2, 0, 0), (0, 68, 4), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 96, 32), (3, 0, 0), (3, 32, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 68, 4), (3, 0, 0), (3, 4, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 36, 4), (2, 0, 0), (0, 36, 4), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 96, 32), (3, 0, 0), (3, 32, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 68, 4), (3, 0, 0), (3, 4, 0), (1, 36, 4), (3, 0, 0), (3, 4, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0)]
    (not_L0 _ (2 : Fin 8) (5 : Fin 8) (by decide) (reads (2 : Fin 8) _ (pt 32) (by decide +kernel)) (reads (5 : Fin 8) _ (pt 4) (by decide +kernel)))
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl; exacts [fix_other (0 : Fin 8) (4 : Fin 8) (by decide) false _ (fix_other (0 : Fin 8) (1 : Fin 8) (by decide) false _ (fix_other (0 : Fin 8) (3 : Fin 8) (by decide) false _ (fix_same (0 : Fin 8) false (nz F1)))), fix_other (1 : Fin 8) (4 : Fin 8) (by decide) false _ (fix_same (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))), fix_other (3 : Fin 8) (4 : Fin 8) (by decide) false _ (fix_other (3 : Fin 8) (1 : Fin 8) (by decide) false _ (fix_same (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))), fix_same (4 : Fin 8) false (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))])
    (by decide +kernel) k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
  rcases hvb with rfl | rfl | rfl
  · have := nd18 k' h'
    omega
  · have := nd19 k' h'
    omega
  · have := nd20 k' h'
    omega

theorem nd16 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))) k (L0 8) → 7 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (4 : Fin 8) false (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))
    (ne_F _ (pt 36) (by decide +kernel)) (reads (4 : Fin 8) _ (pt 64) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd17 k' h'
  omega

theorem nd15 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1))) k (L0 8) → 8 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (1 : Fin 8) false (phi (3 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))
    (ne_F _ (pt 36) (by decide +kernel)) (reads (1 : Fin 8) _ (pt 16) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd16 k' h'
  omega

theorem nd24 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev367 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd23 : ∀ k : ℕ, R (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (1 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 72) (by decide +kernel)) (reads (1 : Fin 8) _ (pt 128) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd24 k' h'
  omega

theorem nd26 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev467 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd25 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (1 : Fin 8) false (phi (3 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 80) (by decide +kernel)) (reads (1 : Fin 8) _ (pt 16) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd26 k' h'
  omega

theorem nd28 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev147 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd27 : ∀ k : ℕ, R (phi (6 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (3 : Fin 8) false (phi (6 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 18) (by decide +kernel)) (reads (3 : Fin 8) _ (pt 128) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd28 k' h'
  omega

theorem nd30 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev467 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd29 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (3 : Fin 8) false (phi (1 : Fin 8) false (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 80) (by decide +kernel)) (reads (3 : Fin 8) _ (pt 64) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd30 k' h'
  omega

theorem nd22 : ∀ k : ℕ, R (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))) k (L0 8) → 7 ≤ k := by
  intro k h
  obtain ⟨k', rfl, vb, hvb, h'⟩ := top_rule (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))
    [((4 : Fin 8), false), ((3 : Fin 8), false), ((6 : Fin 8), false), ((1 : Fin 8), false)] [(0 : Fin 8), (2 : Fin 8), (5 : Fin 8)]
    [(9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 18, 64), (3, 64, 0), (3, 64, 0), (1, 72, 2), (3, 0, 0), (3, 64, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 18, 8), (3, 8, 0), (3, 8, 0), (0, 72, 16), (2, 0, 0), (0, 72, 16), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 18, 64), (2, 64, 0), (0, 18, 64), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (1, 72, 2), (3, 2, 0), (3, 2, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 18, 64), (2, 0, 0), (0, 18, 64), (0, 18, 64), (2, 0, 0), (0, 18, 64), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 72, 2), (2, 0, 0), (0, 72, 2), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 72, 2), (2, 2, 0), (0, 72, 2), (9, 0, 0), (9, 0, 0), (9, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 72, 2), (2, 0, 0), (0, 72, 2), (0, 72, 2), (2, 0, 0), (0, 72, 2), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 18, 8), (2, 8, 0), (0, 18, 8), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 18, 64), (3, 0, 0), (3, 128, 0), (1, 72, 2), (3, 0, 0), (3, 2, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 18, 8), (2, 0, 0), (0, 18, 8), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 72, 16), (3, 0, 0), (3, 16, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 18, 64), (3, 0, 0), (3, 64, 0), (1, 72, 2), (3, 0, 0), (3, 2, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 18, 8), (3, 0, 0), (3, 8, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0)]
    (not_L0 _ (1 : Fin 8) (3 : Fin 8) (by decide) (reads (1 : Fin 8) _ (pt 16) (by decide +kernel)) (reads (3 : Fin 8) _ (pt 64) (by decide +kernel)))
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl; exacts [fix_other (0 : Fin 8) (2 : Fin 8) (by decide) false _ (fix_other (0 : Fin 8) (5 : Fin 8) (by decide) false _ (fix_same (0 : Fin 8) false (nz F1))), fix_same (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1))), fix_other (5 : Fin 8) (2 : Fin 8) (by decide) false _ (fix_same (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))])
    (by decide +kernel) k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
  rcases hvb with rfl | rfl | rfl | rfl
  · have := nd23 k' h'
    omega
  · have := nd25 k' h'
    omega
  · have := nd27 k' h'
    omega
  · have := nd29 k' h'
    omega

theorem nd21 : ∀ k : ℕ, R (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1))) k (L0 8) → 8 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (2 : Fin 8) false (phi (5 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))
    (ne_F _ (pt 18) (by decide +kernel)) (reads (2 : Fin 8) _ (pt 64) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd22 k' h'
  omega

theorem nd34 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (5 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev367 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd33 : ∀ k : ℕ, R (phi (5 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (1 : Fin 8) false (phi (5 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 72) (by decide +kernel)) (reads (1 : Fin 8) _ (pt 128) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd34 k' h'
  omega

theorem nd36 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev567 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd35 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (1 : Fin 8) false (phi (3 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 96) (by decide +kernel)) (reads (1 : Fin 8) _ (pt 32) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd36 k' h'
  omega

theorem nd38 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev157 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd37 : ∀ k : ℕ, R (phi (6 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (3 : Fin 8) false (phi (6 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 34) (by decide +kernel)) (reads (3 : Fin 8) _ (pt 128) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd38 k' h'
  omega

theorem nd40 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev567 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd39 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (3 : Fin 8) false (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 96) (by decide +kernel)) (reads (3 : Fin 8) _ (pt 64) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd40 k' h'
  omega

theorem nd32 : ∀ k : ℕ, R (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))) k (L0 8) → 7 ≤ k := by
  intro k h
  obtain ⟨k', rfl, vb, hvb, h'⟩ := top_rule (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))
    [((5 : Fin 8), false), ((3 : Fin 8), false), ((6 : Fin 8), false), ((1 : Fin 8), false)] [(0 : Fin 8), (2 : Fin 8), (4 : Fin 8)]
    [(9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 34, 64), (3, 64, 0), (3, 64, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 72, 2), (3, 0, 0), (3, 64, 0), (1, 34, 8), (3, 8, 0), (3, 8, 0), (0, 72, 32), (2, 0, 0), (0, 72, 32), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 34, 64), (2, 64, 0), (0, 34, 64), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 72, 2), (3, 2, 0), (3, 2, 0), (0, 34, 64), (2, 0, 0), (0, 34, 64), (0, 34, 64), (2, 0, 0), (0, 34, 64), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 72, 2), (2, 0, 0), (0, 72, 2), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 72, 2), (2, 2, 0), (0, 72, 2), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 72, 2), (2, 0, 0), (0, 72, 2), (0, 72, 2), (2, 0, 0), (0, 72, 2), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 34, 8), (2, 8, 0), (0, 34, 8), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 34, 64), (3, 0, 0), (3, 128, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 72, 2), (3, 0, 0), (3, 2, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 34, 8), (2, 0, 0), (0, 34, 8), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 72, 32), (3, 0, 0), (3, 32, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 34, 64), (3, 0, 0), (3, 64, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 72, 2), (3, 0, 0), (3, 2, 0), (1, 34, 8), (3, 0, 0), (3, 8, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0)]
    (not_L0 _ (1 : Fin 8) (3 : Fin 8) (by decide) (reads (1 : Fin 8) _ (pt 32) (by decide +kernel)) (reads (3 : Fin 8) _ (pt 64) (by decide +kernel)))
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl; exacts [fix_other (0 : Fin 8) (4 : Fin 8) (by decide) false _ (fix_other (0 : Fin 8) (2 : Fin 8) (by decide) false _ (fix_same (0 : Fin 8) false (nz F1))), fix_other (2 : Fin 8) (4 : Fin 8) (by decide) false _ (fix_same (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1))), fix_same (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))])
    (by decide +kernel) k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
  rcases hvb with rfl | rfl | rfl | rfl
  · have := nd33 k' h'
    omega
  · have := nd35 k' h'
    omega
  · have := nd37 k' h'
    omega
  · have := nd39 k' h'
    omega

theorem nd31 : ∀ k : ℕ, R (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1))) k (L0 8) → 8 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (4 : Fin 8) false (phi (2 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))
    (ne_F _ (pt 34) (by decide +kernel)) (reads (4 : Fin 8) _ (pt 2) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd32 k' h'
  omega

theorem nd44 : ∀ k : ℕ, R (phi (4 : Fin 8) false (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev257 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd43 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (4 : Fin 8) false (phi (1 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 36) (by decide +kernel)) (reads (4 : Fin 8) _ (pt 128) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd44 k' h'
  omega

theorem nd46 : ∀ k : ℕ, R (phi (4 : Fin 8) false (phi (2 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev157 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd45 : ∀ k : ℕ, R (phi (2 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (4 : Fin 8) false (phi (2 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 34) (by decide +kernel)) (reads (4 : Fin 8) _ (pt 2) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd46 k' h'
  omega

theorem nd48 : ∀ k : ℕ, R (phi (2 : Fin 8) false (phi (5 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev147 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd47 : ∀ k : ℕ, R (phi (5 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (2 : Fin 8) false (phi (5 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 18) (by decide +kernel)) (reads (2 : Fin 8) _ (pt 128) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd48 k' h'
  omega

theorem nd50 : ∀ k : ℕ, R (phi (1 : Fin 8) false (phi (4 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))) k (L0 8) → 3 + 1 ≤ k :=
  leaf 8 255 ev257 _ 232 3 [0, 170, 204, 240] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ck8

theorem nd49 : ∀ k : ℕ, R (phi (4 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))) k (L0 8) → 5 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (1 : Fin 8) false (phi (4 : Fin 8) false (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))))
    (ne_F _ (pt 36) (by decide +kernel)) (reads (1 : Fin 8) _ (pt 32) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd50 k' h'
  omega

theorem nd42 : ∀ k : ℕ, R (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))) k (L0 8) → 7 ≤ k := by
  intro k h
  obtain ⟨k', rfl, vb, hvb, h'⟩ := top_rule (phi (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1))))
    [((1 : Fin 8), false), ((2 : Fin 8), false), ((5 : Fin 8), false), ((4 : Fin 8), false)] [(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)]
    [(9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 36, 16), (2, 16, 0), (0, 36, 16), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 36, 16), (2, 0, 0), (0, 36, 16), (0, 36, 16), (2, 0, 0), (0, 36, 16), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 36, 16), (2, 0, 0), (0, 36, 16), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (3, 16, 0), (3, 16, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 18, 32), (2, 32, 0), (0, 18, 32), (0, 18, 32), (2, 0, 0), (0, 18, 32), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 18, 32), (2, 0, 0), (0, 18, 32), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (3, 0, 0), (3, 32, 0), (1, 18, 32), (3, 32, 0), (3, 32, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (1, 18, 2), (3, 4, 0), (3, 2, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 34, 2), (2, 0, 0), (0, 34, 2), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (3, 0, 0), (3, 16, 0), (1, 18, 32), (3, 0, 0), (3, 128, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 18, 2), (2, 4, 0), (0, 18, 2), (9, 0, 0), (9, 0, 0), (9, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (0, 18, 2), (2, 0, 0), (0, 18, 2), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (3, 0, 0), (3, 16, 0), (1, 18, 32), (3, 0, 0), (3, 32, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 34, 2), (3, 0, 0), (3, 2, 0), (1, 18, 2), (3, 0, 0), (3, 2, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0)]
    (not_L0 _ (1 : Fin 8) (2 : Fin 8) (by decide) (reads (1 : Fin 8) _ (pt 16) (by decide +kernel)) (reads (2 : Fin 8) _ (pt 32) (by decide +kernel)))
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl; exacts [fix_other (0 : Fin 8) (3 : Fin 8) (by decide) false _ (fix_other (0 : Fin 8) (6 : Fin 8) (by decide) false _ (fix_same (0 : Fin 8) false (nz F1))), fix_same (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1))), fix_other (6 : Fin 8) (3 : Fin 8) (by decide) false _ (fix_same (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))])
    (by decide +kernel) k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
  rcases hvb with rfl | rfl | rfl | rfl
  · have := nd43 k' h'
    omega
  · have := nd45 k' h'
    omega
  · have := nd47 k' h'
    omega
  · have := nd49 k' h'
    omega

theorem nd41 : ∀ k : ℕ, R (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1))) k (L0 8) → 8 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (3 : Fin 8) false (phi (6 : Fin 8) false (phi (0 : Fin 8) false (nz F1)))
    (ne_F _ (pt 18) (by decide +kernel)) (reads (3 : Fin 8) _ (pt 128) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd42 k' h'
  omega

theorem nd2 : ∀ k : ℕ, R (phi (0 : Fin 8) false (nz F1)) k (L0 8) → 10 ≤ k := by
  intro k h
  obtain ⟨k', rfl, vb, hvb, h'⟩ := top_rule (phi (0 : Fin 8) false (nz F1))
    [((1 : Fin 8), false), ((4 : Fin 8), false), ((3 : Fin 8), false), ((5 : Fin 8), false), ((2 : Fin 8), false), ((6 : Fin 8), false)] [(0 : Fin 8)]
    [(9, 0, 0), (9, 0, 0), (9, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (4, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 36, 16), (2, 16, 0), (0, 36, 16), (0, 36, 16), (2, 16, 0), (0, 36, 16), (0, 36, 16), (2, 0, 0), (0, 36, 16), (0, 36, 16), (2, 0, 0), (0, 36, 16), (0, 36, 16), (3, 4, 0), (0, 36, 16), (0, 36, 16), (2, 0, 0), (0, 36, 16), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (3, 16, 0), (3, 16, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (1, 18, 64), (2, 32, 0), (3, 64, 0), (1, 34, 2), (3, 2, 0), (3, 2, 0), (1, 18, 2), (3, 0, 0), (3, 2, 0), (0, 18, 32), (2, 0, 0), (0, 18, 32), (0, 18, 32), (2, 0, 0), (0, 18, 32), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (3, 16, 0), (3, 16, 0), (0, 18, 64), (3, 32, 0), (0, 18, 64), (9, 0, 0), (9, 0, 0), (9, 0, 0), (1, 34, 2), (3, 2, 0), (3, 2, 0), (0, 18, 64), (3, 2, 0), (0, 18, 64), (0, 18, 64), (2, 0, 0), (0, 18, 64), (0, 18, 64), (2, 0, 0), (0, 18, 64), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (3, 0, 0), (3, 32, 0), (0, 34, 2), (2, 2, 0), (0, 34, 2), (0, 34, 2), (2, 2, 0), (0, 34, 2), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 34, 2), (3, 4, 0), (0, 34, 2), (0, 34, 2), (2, 0, 0), (0, 34, 2), (0, 34, 2), (2, 0, 0), (0, 34, 2), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (3, 0, 0), (3, 16, 0), (0, 18, 2), (2, 0, 0), (0, 18, 2), (1, 18, 64), (2, 2, 0), (3, 64, 0), (1, 34, 2), (2, 4, 0), (3, 2, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 18, 2), (2, 0, 0), (0, 18, 2), (0, 18, 2), (2, 0, 0), (0, 18, 2), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (2, 4, 0), (3, 16, 0), (1, 18, 32), (3, 0, 0), (3, 32, 0), (1, 18, 64), (3, 0, 0), (3, 128, 0), (1, 34, 2), (3, 0, 0), (3, 2, 0), (1, 18, 2), (3, 0, 0), (3, 2, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0), (0, 18, 4), (2, 0, 0), (0, 18, 4), (5, 0, 0), (5, 0, 0), (5, 0, 0), (1, 36, 16), (3, 0, 0), (3, 16, 0), (1, 18, 32), (3, 0, 0), (3, 32, 0), (1, 18, 64), (3, 0, 0), (3, 64, 0), (1, 34, 2), (3, 0, 0), (3, 2, 0), (1, 18, 2), (3, 0, 0), (3, 2, 0), (1, 18, 4), (3, 0, 0), (3, 4, 0), (9, 0, 0), (9, 0, 0), (9, 0, 0)]
    (not_L0 _ (1 : Fin 8) (2 : Fin 8) (by decide) (reads (1 : Fin 8) _ (pt 16) (by decide +kernel)) (reads (2 : Fin 8) _ (pt 32) (by decide +kernel)))
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl; exacts [fix_same (0 : Fin 8) false (nz F1)])
    (by decide +kernel) k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
  rcases hvb with rfl | rfl | rfl | rfl | rfl | rfl
  · have := nd3 k' h'
    omega
  · have := nd9 k' h'
    omega
  · have := nd15 k' h'
    omega
  · have := nd21 k' h'
    omega
  · have := nd31 k' h'
    omega
  · have := nd41 k' h'
    omega

theorem nd1 : ∀ k : ℕ, R (nz F1) k (L0 8) → 11 ≤ k := by
  intro k h
  obtain ⟨k', rfl, h'⟩ := one_gate (0 : Fin 8) false (nz F1)
    (ne_F _ (pt 18) (by decide +kernel)) (reads (0 : Fin 8) _ (pt 16) (by decide +kernel))
    k (L0 8) (good_L0 _) h
  have := nd2 k' h'
  omega

theorem root : ∀ k : ℕ, R (nz F0) k (L0 8) → 11 ≤ k := by
  intro k h
  rw [F01] at h
  have := nd1 k h
  omega

def Wg : List Gate := [⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.and, [14, 8]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [17, 18]⟩]

theorem hWe : ∀ x : Fin 8 → Bool, Circuit.eval ⟨Wg, 19⟩ (List.ofFn x) = F0 x := by
  rw [F01]
  exact all_pts (fun x => Circuit.eval ⟨Wg, 19⟩ (List.ofFn x) = F1 x) (by decide +kernel)

end PEqualNP.Outside.L_meta_120552

theorem PEqualNP.Outside.L_meta_120552 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  fun gates o h1 _ h3 => PEqualNP.Outside.L_meta_120552.not_shape PEqualNP.Outside.L_meta_120552.F0 11 PEqualNP.Outside.L_meta_120552.root PEqualNP.Outside.L_meta_120552.Wg 19
    (PEqualNP.Outside.L_meta_120552.monoOK_sound _ (by decide +kernel)) (by decide +kernel) PEqualNP.Outside.L_meta_120552.hWe gates o h1 h3
