import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3399

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Wr (gs : List Gate) (w : List Bool) : List Bool := gs.foldl stepW w

theorem Wr_nil (w : List Bool) : Wr [] w = w := rfl
theorem Wr_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    Wr (g :: gs) w = Wr gs (stepW w g) := rfl
theorem Wr_append (gs hs : List Gate) (w : List Bool) : Wr (gs ++ hs) w = Wr hs (Wr gs w) :=
  List.foldl_append

theorem eval_eq (C : Circuit) (x : List Bool) : C.eval x = (Wr C.gates x).getD C.output false :=
  rfl

theorem Wr_prefix (gs : List Gate) (w : List Bool) :
    ∃ e, Wr gs w = w ++ e ∧ e.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [Wr_nil], rfl⟩
  | cons g gs ih =>
    obtain ⟨e, he, hl⟩ := ih (stepW w g)
    refine ⟨(g.op.eval (g.inputs.map fun i => w.getD i false)) :: e, ?_, ?_⟩
    · rw [Wr_cons, he]; simp [stepW]
    · simp [hl]

theorem Wr_length (gs : List Gate) (w : List Bool) : (Wr gs w).length = w.length + gs.length := by
  obtain ⟨e, he, hl⟩ := Wr_prefix gs w
  rw [he]; simp [hl]

theorem Wr_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (Wr gs w).getD i false = w.getD i false := by
  obtain ⟨e, he, _⟩ := Wr_prefix gs w
  rw [he, List.getD_append _ _ _ _ hi]

def LeL (a b : List Bool) : Prop := List.Forall₂ (fun x y : Bool => x = true → y = true) a b

theorem getD_mono {a b : List Bool} (h : LeL a b) (i : ℕ) :
    a.getD i false = true → b.getD i false = true := by
  induction h generalizing i with
  | nil => simp
  | cons hxy _ ih =>
    cases i with
    | zero => simpa using hxy
    | succ i => simpa using ih i

theorem map_le {a b : List Bool} (h : LeL a b) (l : List ℕ) :
    LeL (l.map fun i => a.getD i false) (l.map fun i => b.getD i false) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons i l ih => exact List.Forall₂.cons (getD_mono h i) ih

theorem all_mono {a b : List Bool} (h : LeL a b) : a.all id = true → b.all id = true := by
  induction h with
  | nil => simp
  | cons hxy _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, id]
    exact fun ⟨h1, h2⟩ => ⟨hxy h1, ih h2⟩

theorem any_mono {a b : List Bool} (h : LeL a b) : a.any id = true → b.any id = true := by
  induction h with
  | nil => simp
  | cons hxy _ ih =>
    simp only [List.any_cons, Bool.or_eq_true, id]
    rintro (h1 | h2)
    · exact Or.inl (hxy h1)
    · exact Or.inr (ih h2)

def MonoOp (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or

theorem op_mono {op : GateOp} (hop : MonoOp op) {a b : List Bool} (h : LeL a b) :
    op.eval a = true → op.eval b = true := by
  rcases hop with h1 | h1 <;> subst h1 <;> simp only [GateOp.eval]
  · exact all_mono h
  · exact any_mono h

theorem le_append {a b c d : List Bool} (h1 : LeL a b) (h2 : LeL c d) : LeL (a ++ c) (b ++ d) :=
  List.rel_append h1 h2

theorem le_refl' (a : List Bool) : LeL a a := List.forall₂_same.2 (fun _ _ h => h)

theorem Wr_mono (gs : List Gate) (hgs : ∀ g ∈ gs, MonoOp g.op) {a b : List Bool} (h : LeL a b) :
    LeL (Wr gs a) (Wr gs b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    rw [Wr_cons, Wr_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    exact le_append h (List.Forall₂.cons
      (op_mono (hgs g List.mem_cons_self) (map_le h g.inputs)) List.Forall₂.nil)

theorem mono2_ops {C : Circuit} (hC : Monotone2 C) : ∀ g ∈ C.gates, MonoOp g.op := by
  intro g hg
  have := (hC g hg).1
  simpa [MonoOp] using this

theorem eval_mono {C : Circuit} (hC : Monotone2 C) {a b : List Bool} (h : LeL a b) :
    C.eval a = true → C.eval b = true := by
  rw [eval_eq, eval_eq]
  exact getD_mono (Wr_mono C.gates (mono2_ops hC) h) C.output

theorem ofFn_le {m : ℕ} (p q : Fin m → Bool) (h : ∀ i, p i = true → q i = true) :
    LeL (List.ofFn p) (List.ofFn q) := by
  induction m with
  | zero => simp [LeL]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ (fun i => h i.succ))

theorem take_ofFn_eq {k : ℕ} (a b : Fin k → Bool) (i : ℕ) (h : ∀ j : Fin k, j.val < i → a j = b j) :
    (List.ofFn a).take i = (List.ofFn b).take i := by
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    simp only [List.length_take, List.length_ofFn] at h1
    exact h _ (by simp; omega)

theorem flag_key {n k : ℕ} (raw : Finset (Fin n) → List Bool)
    (hraw : ∀ Y X : Finset (Fin n), Y ⊆ X → LeL (raw Y) (raw X))
    (G : Fin k → Circuit) (hG : ∀ i, Monotone2 (G i)) (t : Finset (Fin n) → Fin k → Bool)
    (ht : ∀ X i, t X i = !((G i).eval (raw X ++ (List.ofFn (t X)).take i.val)))
    (Y Z : Finset (Fin n)) (hYZ : Y ⊆ Z) (i : Fin k)
    (hpre : ∀ j : Fin k, j.val < i.val → t Y j = t Z j) : t Z i = true → t Y i = true := by
  have hp := take_ofFn_eq (t Y) (t Z) i.val hpre
  have hle : LeL (raw Y ++ (List.ofFn (t Y)).take i.val) (raw Z ++ (List.ofFn (t Z)).take i.val) := by
    rw [hp]; exact le_append (hraw Y Z hYZ) (le_refl' _)
  have hm := eval_mono (hG i) hle
  rw [ht Z i, ht Y i]
  intro h1
  cases hy : (G i).eval (raw Y ++ (List.ofFn (t Y)).take i.val)
  · rfl
  · rw [hm hy] at h1; simp at h1

theorem flags_eq_of_le {n k : ℕ} (raw : Finset (Fin n) → List Bool)
    (hraw : ∀ Y X : Finset (Fin n), Y ⊆ X → LeL (raw Y) (raw X))
    (G : Fin k → Circuit) (hG : ∀ i, Monotone2 (G i)) (t : Finset (Fin n) → Fin k → Bool)
    (ht : ∀ X i, t X i = !((G i).eval (raw X ++ (List.ofFn (t X)).take i.val)))
    (Y X : Finset (Fin n)) (hYX : Y ⊆ X) (hle : ∀ i, t Y i = true → t X i = true) :
    t Y = t X := by
  have key : ∀ m, ∀ i : Fin k, i.val = m → t Y i = t X i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have hpre : ∀ j : Fin k, j.val < i.val → t Y j = t X j := fun j hj => ih j.val (by omega) j rfl
      exact Bool.eq_iff_iff.2 ⟨hle i, flag_key raw hraw G hG t ht Y X hYX i hpre⟩
  funext i
  exact key i.val i rfl

theorem flags_between {n k : ℕ} (raw : Finset (Fin n) → List Bool)
    (hraw : ∀ Y X : Finset (Fin n), Y ⊆ X → LeL (raw Y) (raw X))
    (G : Fin k → Circuit) (hG : ∀ i, Monotone2 (G i)) (t : Finset (Fin n) → Fin k → Bool)
    (ht : ∀ X i, t X i = !((G i).eval (raw X ++ (List.ofFn (t X)).take i.val)))
    (Y Z X : Finset (Fin n)) (hYZ : Y ⊆ Z) (hZX : Z ⊆ X) (hYX : t Y = t X) :
    t Z = t X := by
  have key : ∀ m, ∀ i : Fin k, i.val = m → t Z i = t X i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have hpre : ∀ j : Fin k, j.val < i.val → t Z j = t X j := fun j hj => ih j.val (by omega) j rfl
      have hpre' : ∀ j : Fin k, j.val < i.val → t Y j = t Z j := fun j hj => by
        rw [hYX, hpre j hj]
      refine Bool.eq_iff_iff.2 ⟨fun h => ?_, flag_key raw hraw G hG t ht Z X hZX i hpre⟩
      have := flag_key raw hraw G hG t ht Y Z hYZ i hpre' h
      rwa [hYX] at this
  funext i
  exact key i.val i rfl

def rwi (n k i : ℕ) : ℕ := if i < n then i else i + k

def shiftG (n k : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (rwi n k)⟩

theorem getD_rwi {n k : ℕ} (x y e : List Bool) (hx : x.length = n) (hy : y.length = k) (i : ℕ) :
    (x ++ y ++ e).getD (rwi n k i) false = (x ++ e).getD i false := by
  unfold rwi
  split_ifs with h
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
    simp only [List.length_append, hx, hy]
    congr 1
    omega

theorem Wr_shift {n k : ℕ} (gs : List Gate) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = k) (e : List Bool) :
    Wr (gs.map (shiftG n k)) (x ++ y ++ e) = x ++ y ++ (Wr gs (x ++ e)).drop n := by
  induction gs generalizing e with
  | nil => simp [Wr_nil, hx]
  | cons g gs ih =>
    rw [List.map_cons, Wr_cons, Wr_cons]
    have hv : stepW (x ++ y ++ e) (shiftG n k g) =
        x ++ y ++ (e ++ [g.op.eval (g.inputs.map fun i => (x ++ e).getD i false)]) := by
      simp only [stepW, shiftG, List.map_map]
      have : ((fun i => (x ++ y ++ e).getD i false) ∘ rwi n k) = (fun i => (x ++ e).getD i false) :=
        funext (getD_rwi x y e hx hy)
      rw [this]; simp
    have hv2 : stepW (x ++ e) g = x ++ (e ++ [g.op.eval (g.inputs.map fun i => (x ++ e).getD i false)]) := by
      simp [stepW]
    rw [hv, hv2, ih]

def chain (op : GateOp) : ℕ → ℕ → List ℕ → List Gate
  | _, _, [] => []
  | prev, b, z :: zs => ⟨op, [prev, z]⟩ :: chain op b (b + 1) zs

def lastI : ℕ → ℕ → List ℕ → ℕ
  | prev, _, [] => prev
  | _, b, _ :: zs => lastI b (b + 1) zs

theorem chain_length (op : GateOp) (zs : List ℕ) : ∀ prev b, (chain op prev b zs).length = zs.length := by
  induction zs with
  | nil => intro _ _; rfl
  | cons z zs ih => intro prev b; simp [chain, ih]

theorem chain_gates (op : GateOp) (zs : List ℕ) :
    ∀ prev b, ∀ g ∈ chain op prev b zs, g.op = op ∧ g.inputs.length = 2 := by
  induction zs with
  | nil => intro _ _ g hg; simp [chain] at hg
  | cons z zs ih =>
    intro prev b g hg
    simp only [chain, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp
    · exact ih _ _ g hg

theorem chain_val (op : GateOp) (zs : List ℕ) : ∀ (w : List Bool) (prev : ℕ), prev < w.length →
    (∀ z ∈ zs, z < w.length) →
    (Wr (chain op prev w.length zs) w).getD (lastI prev w.length zs) false =
      zs.foldl (fun acc z => op.eval [acc, w.getD z false]) (w.getD prev false) := by
  induction zs with
  | nil => intro w prev _ _; simp [chain, lastI, Wr_nil]
  | cons z zs ih =>
    intro w prev hp hz
    have hz0 : z < w.length := hz z List.mem_cons_self
    simp only [chain, lastI, Wr_cons, List.foldl_cons]
    have hlen : (stepW w ⟨op, [prev, z]⟩).length = w.length + 1 := by simp [stepW]
    have h := ih (stepW w ⟨op, [prev, z]⟩) w.length (by rw [hlen]; omega)
      (fun z' hz' => by rw [hlen]; have := hz z' (List.mem_cons_of_mem _ hz'); omega)
    rw [hlen] at h
    rw [h]
    have hnew : (stepW w ⟨op, [prev, z]⟩).getD w.length false =
        op.eval [w.getD prev false, w.getD z false] := by
      simp [stepW]
    rw [hnew]
    apply List.foldl_ext
    intro a b hb
    have hb' : b < w.length := hz b (List.mem_cons_of_mem _ hb)
    simp only [stepW]
    rw [List.getD_append _ _ _ _ hb']

theorem foldl_or (v : ℕ → Bool) (zs : List ℕ) : ∀ a : Bool,
    zs.foldl (fun acc z => GateOp.or.eval [acc, v z]) a = (a || zs.any v) := by
  induction zs with
  | nil => intro a; simp
  | cons z zs ih =>
    intro a; simp only [List.foldl_cons, ih, List.any_cons]; simp [GateOp.eval, Bool.or_assoc]

theorem foldl_and (v : ℕ → Bool) (zs : List ℕ) : ∀ a : Bool,
    zs.foldl (fun acc z => GateOp.and.eval [acc, v z]) a = (a && zs.all v) := by
  induction zs with
  | nil => intro a; simp
  | cons z zs ih =>
    intro a; simp only [List.foldl_cons, ih, List.all_cons]; simp [GateOp.eval, Bool.and_assoc]

theorem build (n k : ℕ) (C : Circuit) (hC : Monotone2 C) (op1 op2 : GateOp) (h1 : MonoOp op1)
    (h2 : MonoOp op2) (z : ℕ) (zs : List ℕ) (hz : z < n + k) (hzs : ∀ z' ∈ zs, z' < n + k) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = C.size + (zs.length + 1) ∧
      ∀ x y : List Bool, x.length = n → y.length = k →
        D.eval (x ++ y) = op1.eval [C.eval x,
          zs.foldl (fun acc z' => op2.eval [acc, (x ++ y).getD z' false]) ((x ++ y).getD z false)] := by
  let base := n + k + C.size
  let c0 := if C.output < n + C.size then rwi n k C.output else base + zs.length
  refine ⟨⟨C.gates.map (shiftG n k) ++ chain op2 z base zs ++ [⟨op1, [c0, lastI z base zs]⟩],
    base + zs.length⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
    have hop : ∀ op : GateOp, MonoOp op → op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
      intro op h; rcases h with h | h <;> simp [h]
    rcases hg with (⟨g0, hg0, rfl⟩ | hg) | rfl
    · refine ⟨(hC g0 hg0).1, ?_⟩
      simpa [shiftG] using (hC g0 hg0).2
    · obtain ⟨h3, h4⟩ := chain_gates op2 zs z base g hg
      exact ⟨h3 ▸ hop op2 h2, by omega⟩
    · exact ⟨hop op1 h1, by simp⟩
  · simp [Circuit.size, chain_length] <;> omega
  · intro x y hx hy
    obtain ⟨e, he, hel⟩ := Wr_prefix C.gates x
    have hdrop : (Wr C.gates x).drop n = e := by rw [he, List.drop_left' hx]
    have hw1 : Wr (C.gates.map (shiftG n k)) (x ++ y) = x ++ y ++ e := by
      have := Wr_shift C.gates x y hx hy []
      simpa [hdrop] using this
    have hw1len : (x ++ y ++ e).length = base := by simp [hx, hy, hel, Circuit.size, base] <;> omega
    rw [eval_eq, Wr_append, Wr_append, hw1]
    have hzw : z < (x ++ y ++ e).length := by rw [hw1len]; omega
    have hzsw : ∀ z' ∈ zs, z' < (x ++ y ++ e).length := fun z' h => by
      rw [hw1len]; have := hzs z' h; omega
    have hcv := chain_val op2 zs (x ++ y ++ e) z hzw hzsw
    rw [hw1len] at hcv
    have hw2len : (Wr (chain op2 z base zs) (x ++ y ++ e)).length = base + zs.length := by
      rw [Wr_length, hw1len, chain_length]
    have hout : ∀ w2 : List Bool, w2.length = base + zs.length →
        (Wr [⟨op1, [c0, lastI z base zs]⟩] w2).getD (base + zs.length) false =
        op1.eval [w2.getD c0 false, w2.getD (lastI z base zs) false] := by
      intro w2 hw2
      rw [Wr_cons, Wr_nil, stepW, List.getD_append_right _ _ _ _ (by omega)]
      simp [hw2]
    rw [hout _ hw2len, hcv]
    have hxy : ∀ j, j < n + k → (x ++ y ++ e).getD j false = (x ++ y).getD j false := by
      intro j hj
      rw [List.getD_append _ _ _ _ (by simp [hx, hy]; omega)]
    have hc0 : (Wr (chain op2 z base zs) (x ++ y ++ e)).getD c0 false = C.eval x := by
      rw [eval_eq, he]
      by_cases ho : C.output < n + C.size
      · have hc0' : c0 = rwi n k C.output := by simp [c0, ho]
        have hlt : rwi n k C.output < (x ++ y ++ e).length := by
          rw [hw1len]; unfold rwi; split_ifs <;> simp [base] <;> omega
        rw [hc0', Wr_getD_lt _ _ _ hlt, getD_rwi x y e hx hy]
      · have hc0' : c0 = base + zs.length := by simp [c0, ho]
        rw [hc0', List.getD_eq_default _ _ (by omega)]
        rw [List.getD_eq_default _ _ (by simp [hx, hel, Circuit.size] at ho ⊢; omega)]
    rw [hc0, hxy z hz, List.foldl_ext _ (fun acc z' => op2.eval [acc, (x ++ y).getD z' false]) _
      (fun a b hb => by rw [hxy b (hzs b hb)])]

end PEqualNP.Outside.L_lib_3399

namespace PEqualNP.Outside.L_lib_3399

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem const_eval (op : GateOp) (m : ℕ) (x : List Bool) (hx : x.length = m) :
    (⟨[⟨op, []⟩], m⟩ : Circuit).eval x = op.eval [] := by
  subst hx
  rw [eval_eq]
  simp [Wr_cons, Wr_nil, stepW]

theorem const_mono (op : GateOp) (h : MonoOp op) (m : ℕ) : Monotone2 (⟨[⟨op, []⟩], m⟩ : Circuit) := by
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  rcases h with h | h <;> simp [h]

end PEqualNP.Outside.L_lib_3399

theorem PEqualNP.Outside.L_lib_3399 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k : Nat),
  let W := Finset (Fin n)
  let raw := fun X : W => List.ofFn (fun i : Fin n => decide (i ∈ X))
  ∀ (C : PEqualNP.CircuitLowerBounds.Circuit)
    (G : Fin k → PEqualNP.CircuitLowerBounds.Circuit),
    PEqualNP.MetaComplexity.Monotone2 C →
    (∀ i, PEqualNP.MetaComplexity.Monotone2 (G i)) →
    ∀ t : W → Fin k → Bool,
    (∀ X i, t X i = !((G i).eval (raw X ++ (List.ofFn (t X)).take i.val))) →
    let f := fun X : W => C.eval (raw X)
    let bank := (Finset.univ : Finset W).filter (fun X =>
      if f X then
        ∀ i ∈ X, f (X.erase i) = false ∨ t (X.erase i) ≠ t X
      else
        ∀ i : Fin n, i ∉ X → f (insert i X) = true ∨ t (insert i X) ≠ t X)
    let read := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (X : W) =>
      D.eval (raw X ++ List.ofFn (t X))
    ∀ (s : Nat) (Q : Finset W), C.size + max 1 (n+k) ≤ s →
      ((∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
        D.size ≤ s → (∀ X ∈ Q, read D X = f X) → ∀ X, read D X = f X) ↔ bank ⊆ Q)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n k Wt raw C G hC hG t ht f bank read s Q hs
  have hraw_len : ∀ X : Finset (Fin n), (raw X).length = n := fun X => by simp [raw]
  have hraw_get : ∀ (X : Finset (Fin n)) (a : Fin n), (raw X).getD a.val false = true ↔ a ∈ X := by
    intro X a
    rw [List.getD_eq_getElem _ _ (by rw [hraw_len]; exact a.isLt)]
    simp [raw]
  have hraw_mono : ∀ Y X : Finset (Fin n), Y ⊆ X → PEqualNP.Outside.L_lib_3399.LeL (raw Y) (raw X) := by
    intro Y X hYX
    exact PEqualNP.Outside.L_lib_3399.ofFn_le _ _ (fun i h => by simp at h ⊢; exact hYX h)
  have hL_len : ∀ X : Finset (Fin n), (raw X ++ List.ofFn (t X)).length = n + k := by
    intro X; simp [hraw_len]
  have hL_raw : ∀ (X : Finset (Fin n)) (a : Fin n),
      (raw X ++ List.ofFn (t X)).getD a.val false = true ↔ a ∈ X := by
    intro X a
    rw [List.getD_append _ _ _ _ (by rw [hraw_len]; exact a.isLt)]
    exact hraw_get X a
  have hL_flag : ∀ (X : Finset (Fin n)) (i : Fin k),
      (raw X ++ List.ofFn (t X)).getD (n + i.val) false = t X i := by
    intro X i
    rw [List.getD_append_right _ _ _ _ (by rw [hraw_len]; exact Nat.le_add_right n i.val), hraw_len,
      Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hf : ∀ Y X : Finset (Fin n), Y ⊆ X → f Y = true → f X = true :=
    fun Y X h => PEqualNP.Outside.L_lib_3399.eval_mono hC (hraw_mono Y X h)
  have hL_mono : ∀ Y X : Finset (Fin n), Y ⊆ X → t Y = t X →
      PEqualNP.Outside.L_lib_3399.LeL (raw Y ++ List.ofFn (t Y)) (raw X ++ List.ofFn (t X)) := by
    intro Y X h1 h2
    rw [h2]
    exact PEqualNP.Outside.L_lib_3399.le_append (hraw_mono Y X h1) (PEqualNP.Outside.L_lib_3399.le_refl' _)
  have hcoord : ∀ Y X : Finset (Fin n),
      (∀ j < n + k, (raw Y ++ List.ofFn (t Y)).getD j false = true →
        (raw X ++ List.ofFn (t X)).getD j false = true) → Y ⊆ X ∧ t Y = t X := by
    intro Y X h
    have hsub : Y ⊆ X := by
      intro a ha
      exact (hL_raw X a).1 (h a.val (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right n k)) ((hL_raw Y a).2 ha))
    refine ⟨hsub, PEqualNP.Outside.L_lib_3399.flags_eq_of_le raw hraw_mono G hG t ht Y X hsub (fun i hi => ?_)⟩
    have := h (n + i.val) (Nat.add_lt_add_left i.isLt n) (by rw [hL_flag]; exact hi)
    rwa [hL_flag] at this
  have hpos : ∀ X : Finset (Fin n), f X = true →
      (X ∈ bank ↔ ∀ i ∈ X, f (X.erase i) = false ∨ t (X.erase i) ≠ t X) := by
    intro X hX
    simp only [bank, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [if_pos hX]
  have hneg : ∀ X : Finset (Fin n), f X = false →
      (X ∈ bank ↔ ∀ i : Fin n, i ∉ X → f (insert i X) = true ∨ t (insert i X) ≠ t X) := by
    intro X hX
    simp only [bank, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [if_neg (by rw [hX]; simp)]
  constructor
  ·
    intro H X hX
    by_contra hXQ
    have hs1 : 1 ≤ s := ((le_max_left 1 (n + k)).trans (Nat.le_add_left _ _)).trans hs
    cases hfX : f X
    ·
      have hb := (hneg X hfX).1 hX
      have conflict : ∀ Y : Finset (Fin n), Y ≠ X → f Y = false →
          (∀ j < n + k, (raw X ++ List.ofFn (t X)).getD j false = true →
            (raw Y ++ List.ofFn (t Y)).getD j false = true) → False := by
        intro Y hYX hfY hle
        obtain ⟨hsub, htt⟩ := hcoord X Y hle
        obtain ⟨a, haY, haX⟩ : ∃ a ∈ Y, a ∉ X := by
          by_contra hc
          push_neg at hc
          exact hYX (Finset.Subset.antisymm hc hsub)
        have h1 := PEqualNP.Outside.L_lib_3399.flags_between raw hraw_mono G hG t ht X (insert a X) Y
          (Finset.subset_insert _ _) (Finset.insert_subset haY hsub) htt
        rcases hb a haX with h2 | h2
        · have := hf _ _ (Finset.insert_subset haY hsub) h2
          rw [hfY] at this
          exact absurd this (by simp)
        · exact h2 (h1.trans htt.symm)
      cases hz : (List.range (n + k)).filter (fun j => (raw X ++ List.ofFn (t X)).getD j false) with
      | nil =>
        have hnone : ∀ j < n + k, (raw X ++ List.ofFn (t X)).getD j false = false := by
          intro j hj
          have := List.filter_eq_nil_iff.1 hz j (List.mem_range.2 hj)
          simpa using this
        have hD0 : ∀ Y : Finset (Fin n), read ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩], n + k⟩ Y = true := by
          intro Y
          show (⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩], n + k⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (raw Y ++ List.ofFn (t Y)) = true
          rw [PEqualNP.Outside.L_lib_3399.const_eval _ _ _ (hL_len Y)]
          rfl
        have hres := H ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩], n + k⟩ (PEqualNP.Outside.L_lib_3399.const_mono _ (Or.inl rfl) _)
          hs1 (by
            intro Y hY
            rw [hD0 Y]
            by_contra hc
            have hYX : Y ≠ X := fun h => hXQ (h ▸ hY)
            exact conflict Y hYX (by simpa using hc) (fun j hj h => by rw [hnone j hj] at h; simp at h)) X
        rw [hD0 X, hfX] at hres
        simp at hres
      | cons z zs =>
        have hmem : ∀ j ∈ z :: zs, j < n + k ∧ (raw X ++ List.ofFn (t X)).getD j false = true := by
          intro j hj
          rw [← hz, List.mem_filter, List.mem_range] at hj
          exact hj
        obtain ⟨D, hD, hDsize, hDeval⟩ := PEqualNP.Outside.L_lib_3399.build n k C hC PEqualNP.CircuitLowerBounds.GateOp.or PEqualNP.CircuitLowerBounds.GateOp.and (Or.inr rfl)
          (Or.inl rfl) z zs (hmem z List.mem_cons_self).1 (fun j hj => (hmem j (List.mem_cons_of_mem _ hj)).1)
        have hDY : ∀ Y : Finset (Fin n), read D Y =
            (f Y || (z :: zs).all (fun j => (raw Y ++ List.ofFn (t Y)).getD j false)) := by
          intro Y
          show D.eval (raw Y ++ List.ofFn (t Y)) = _
          rw [hDeval _ _ (hraw_len Y) (by simp), PEqualNP.Outside.L_lib_3399.foldl_and]
          simp [PEqualNP.CircuitLowerBounds.GateOp.eval, f, List.all_cons]
        have hlen : (z :: zs).length ≤ n + k := by
          rw [← hz]
          exact (List.length_filter_le _ _).trans (by simp)
        have hres := H D hD (by rw [hDsize]; exact (Nat.add_le_add_left (le_trans hlen (le_max_right 1 (n + k))) _).trans hs) (by
            intro Y hY
            have hYX : Y ≠ X := fun h => hXQ (h ▸ hY)
            rw [hDY Y]
            cases hfY : f Y
            · simp only [Bool.false_or]
              by_contra hc
              have hall : (z :: zs).all (fun j => (raw Y ++ List.ofFn (t Y)).getD j false) = true := by
                simpa using hc
              refine conflict Y hYX hfY (fun j hj h => ?_)
              have hj' : j ∈ z :: zs := by
                rw [← hz, List.mem_filter, List.mem_range]
                exact ⟨hj, h⟩
              exact List.all_eq_true.1 hall j hj'
            · rfl) X
        rw [hDY X, hfX] at hres
        have hall : (z :: zs).all (fun j => (raw X ++ List.ofFn (t X)).getD j false) = true :=
          List.all_eq_true.2 (fun j hj => (hmem j hj).2)
        rw [hall] at hres
        simp at hres
    ·
      have hb := (hpos X hfX).1 hX
      have conflict : ∀ Y : Finset (Fin n), Y ≠ X → f Y = true →
          (∀ j < n + k, (raw Y ++ List.ofFn (t Y)).getD j false = true →
            (raw X ++ List.ofFn (t X)).getD j false = true) → False := by
        intro Y hYX hfY hle
        obtain ⟨hsub, htt⟩ := hcoord Y X hle
        obtain ⟨a, haX, haY⟩ : ∃ a ∈ X, a ∉ Y := by
          by_contra hc
          push_neg at hc
          exact hYX (Finset.Subset.antisymm hsub hc)
        have hYe : Y ⊆ X.erase a := by
          intro b hb'
          rw [Finset.mem_erase]
          exact ⟨fun h => haY (h ▸ hb'), hsub hb'⟩
        have h1 := PEqualNP.Outside.L_lib_3399.flags_between raw hraw_mono G hG t ht Y (X.erase a) X
          hYe (Finset.erase_subset _ _) htt
        rcases hb a haX with h2 | h2
        · have := hf _ _ hYe hfY
          rw [h2] at this
          exact absurd this (by simp)
        · exact h2 h1
      cases hz : (List.range (n + k)).filter (fun j => !((raw X ++ List.ofFn (t X)).getD j false)) with
      | nil =>
        have hall1 : ∀ j < n + k, (raw X ++ List.ofFn (t X)).getD j false = true := by
          intro j hj
          have := List.filter_eq_nil_iff.1 hz j (List.mem_range.2 hj)
          simpa using this
        have hD0 : ∀ Y : Finset (Fin n), read ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩], n + k⟩ Y = false := by
          intro Y
          show (⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩], n + k⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (raw Y ++ List.ofFn (t Y)) = false
          rw [PEqualNP.Outside.L_lib_3399.const_eval _ _ _ (hL_len Y)]
          rfl
        have hres := H ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩], n + k⟩ (PEqualNP.Outside.L_lib_3399.const_mono _ (Or.inr rfl) _)
          hs1 (by
            intro Y hY
            rw [hD0 Y]
            by_contra hc
            have hYX : Y ≠ X := fun h => hXQ (h ▸ hY)
            exact conflict Y hYX (by simpa using hc) (fun j hj _ => hall1 j hj)) X
        rw [hD0 X, hfX] at hres
        simp at hres
      | cons z zs =>
        have hmem : ∀ j ∈ z :: zs, j < n + k ∧ (raw X ++ List.ofFn (t X)).getD j false = false := by
          intro j hj
          rw [← hz, List.mem_filter, List.mem_range] at hj
          simpa using hj
        obtain ⟨D, hD, hDsize, hDeval⟩ := PEqualNP.Outside.L_lib_3399.build n k C hC PEqualNP.CircuitLowerBounds.GateOp.and PEqualNP.CircuitLowerBounds.GateOp.or (Or.inl rfl)
          (Or.inr rfl) z zs (hmem z List.mem_cons_self).1 (fun j hj => (hmem j (List.mem_cons_of_mem _ hj)).1)
        have hDY : ∀ Y : Finset (Fin n), read D Y =
            (f Y && (z :: zs).any (fun j => (raw Y ++ List.ofFn (t Y)).getD j false)) := by
          intro Y
          show D.eval (raw Y ++ List.ofFn (t Y)) = _
          rw [hDeval _ _ (hraw_len Y) (by simp), PEqualNP.Outside.L_lib_3399.foldl_or]
          simp [PEqualNP.CircuitLowerBounds.GateOp.eval, f, List.any_cons]
        have hlen : (z :: zs).length ≤ n + k := by
          rw [← hz]
          exact (List.length_filter_le _ _).trans (by simp)
        have hres := H D hD (by rw [hDsize]; exact (Nat.add_le_add_left (le_trans hlen (le_max_right 1 (n + k))) _).trans hs) (by
            intro Y hY
            have hYX : Y ≠ X := fun h => hXQ (h ▸ hY)
            rw [hDY Y]
            cases hfY : f Y
            · rfl
            · simp only [Bool.true_and]
              by_contra hc
              have hnone : (z :: zs).any (fun j => (raw Y ++ List.ofFn (t Y)).getD j false) = false := by
                simpa using hc
              refine conflict Y hYX hfY (fun j hj h => ?_)
              by_contra hXj
              have hj' : j ∈ z :: zs := by
                rw [← hz, List.mem_filter, List.mem_range]
                exact ⟨hj, by simpa using hXj⟩
              have := List.any_eq_false.1 hnone j hj'
              rw [h] at this
              exact this rfl) X
        rw [hDY X, hfX] at hres
        have hnone : (z :: zs).any (fun j => (raw X ++ List.ofFn (t X)).getD j false) = false :=
          List.any_eq_false.2 (fun j hj => by rw [(hmem j hj).2]; simp)
        rw [hnone] at hres
        simp at hres
  ·
    intro hsub D hD _ hDQ X
    have hreadmono : ∀ Y X : Finset (Fin n), Y ⊆ X → t Y = t X → read D Y = true → read D X = true :=
      fun Y X h1 h2 => PEqualNP.Outside.L_lib_3399.eval_mono hD (hL_mono Y X h1 h2)
    cases hfX : f X
    · obtain ⟨Y, hYS, hYmax⟩ := (Finset.univ.filter
          (fun Y : Finset (Fin n) => X ⊆ Y ∧ t Y = t X ∧ f Y = false)).exists_max_image
          Finset.card ⟨X, by simp [hfX]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hYS
      obtain ⟨hXY, htY, hfY⟩ := hYS
      have hYb : Y ∈ bank := by
        rw [hneg Y hfY]
        intro i hi
        by_contra hc
        push_neg at hc
        have := hYmax (insert i Y) (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hXY.trans (Finset.subset_insert _ _), hc.2.trans htY, by simpa using hc.1⟩)
        rw [Finset.card_insert_of_notMem hi] at this
        exact absurd this (Nat.not_succ_le_self _)
      have hQ := hDQ Y (hsub hYb)
      rw [hfY] at hQ
      cases hr : read D X
      · rfl
      · have := hreadmono X Y hXY htY.symm hr
        rw [hQ] at this
        exact absurd this (by simp)
    · obtain ⟨Y, hYS, hYmin⟩ := (Finset.univ.filter
          (fun Y : Finset (Fin n) => Y ⊆ X ∧ t Y = t X ∧ f Y = true)).exists_min_image
          Finset.card ⟨X, by simp [hfX]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hYS
      obtain ⟨hYX, htY, hfY⟩ := hYS
      have hYb : Y ∈ bank := by
        rw [hpos Y hfY]
        intro i hi
        by_contra hc
        push_neg at hc
        have := hYmin (Y.erase i) (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(Finset.erase_subset _ _).trans hYX, hc.2.trans htY, by simpa using hc.1⟩)
        rw [Finset.card_erase_of_mem hi] at this
        exact absurd this (Nat.not_le.2 (Nat.sub_lt (Finset.card_pos.2 ⟨i, hi⟩) Nat.one_pos))
      have hQ := hDQ Y (hsub hYb)
      rw [hfY] at hQ
      exact hreadmono Y X hYX htY hQ
