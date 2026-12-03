import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131262
open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code,h,mark,ih]

def ordered (x y : List Bool) :=
  x.length=y.length ∧ ∀ i, x.getD i false=true → y.getD i false=true

theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a=true → b=true) : ordered (x++[a]) (y++[b]) := by
  refine ⟨by simp [w.1],?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before,List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by rw [←w.1]; omega),←w.1]
    cases i-x.length <;> simpa using ab <;> simp

theorem output_order {gs : List Gate}
    (ops : ∀ g∈gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x=code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a∈gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    have casesG := ops g (List.mem_cons_self ..)
    rcases casesG with h|h|h
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨z,⟨i,hi,rfl⟩,yes⟩
      exact ⟨_,⟨i,hi,rfl⟩,w.2 i yes⟩
    · simp only [code,h,List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i=true → y i=true) :
    ordered (List.ofFn x ++ [false,true]) (List.ofFn y ++ [false,true]) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases h : i<n
  · rw [List.getD_append _ _ _ _ (by simpa),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h] using xy ⟨i,h⟩
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp

def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2^bs.length) + driverNumber bs

theorem driver_bound (l : List Bool) : driverNumber l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber,pow_succ] <;> omega

theorem driver_injective {a b : List Bool} (len : a.length=b.length)
    (num : driverNumber a=driverNumber b) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length=ys.length := by simpa using len
      have h₁ := driver_bound xs
      have h₂ := driver_bound ys
      rw [sz] at h₁
      cases x <;> cases y <;> simp [driverNumber,sz] at num ⊢ <;> first | exact ih sz num | omega

theorem driver_mono (gs : List Gate) (ops : ∀ g∈gs, g.op=.and ∨ g.op=.or ∨ g.op=.not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    have tailops := fun h (hh : h∈gs) => ops h (by simp [hh])
    have oneops : ∀ u ∈ [g], u.op=.and ∨ u.op=.or ∨ u.op=.not := by
      simpa using ops g (by simp)
    have growth (same : code [g] a=code [g] b) : ordered (tick a g) (tick b g) :=
      output_order oneops ab same
    rcases ops g (by simp) with eq|eq|eq
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b=true → out a=true := by
        cases inp : g.inputs with
        | nil => simp [out,eq,inp,GateOp.eval]
        | cons i more =>
          simp only [out,eq,inp,GateOp.eval,List.map_cons,List.headD_cons,Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length=(code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g::gs) a) ≤ driverNumber (code (g::gs) b)
      simp only [code,eq]
      rw [←eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a=out b
      · have next : ordered (tick a g) (tick b g) := extend_order ab (by change out a=true → out b=true; rw [same]; exact id)
        simpa only [driverNumber,same,len,Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2^(code gs (tick b g)).length)
      · have zero : out b=false := by cases hb : out b <;> simp_all
        have one : out a=true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber,one,zero,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add]
        omega

theorem circuit_rank {n : Nat} (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ h : (Fin n → Bool) → Nat, Monotone h ∧ (∀ x, h x < 2^PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x ≤ y → h x = h y → ∀ w,
        (C.wires (List.ofFn x ++ [false,true])).getD w false=true →
        (C.wires (List.ofFn y ++ [false,true])).getD w false=true := by
  let raw (x : Fin n → Bool) := List.ofFn x ++ [false,true]
  let h (x : Fin n → Bool) := driverNumber (code C.gates (raw x))
  have ops (g : Gate) (mem : g ∈ C.gates) := (fan g mem).1
  have order {x y : Fin n → Bool} (xy : x ≤ y) : ordered (raw x) (raw y) := by
    apply input_order
    intro i hi
    have v := xy i
    rw [hi] at v
    exact le_antisymm (by cases y i <;> decide) v
  have size : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark,eq]
  refine ⟨h,fun x y xy => driver_mono _ ops (order xy),?_,?_⟩
  · intro x
    simpa only [h,code_len,size] using driver_bound (code C.gates (raw x))
  · intro x y xy eq w
    have same : code C.gates (raw x)=code C.gates (raw y) := driver_injective (by simp [code_len]) eq
    exact (output_order ops (order xy) same).2 w

def wmap (w : ℕ) : ℕ := if w < 6 then w else w + 2

def relGate (g : Gate) : Gate := ⟨g.op, g.inputs.map wmap⟩

def relabel (C : Circuit) : Circuit := ⟨C.gates.map relGate, wmap C.output⟩

def Rel (W W' : List Bool) : Prop :=
  6 ≤ W.length ∧ W'.length = W.length + 2 ∧
    ∀ w : ℕ, W'.getD (wmap w) false = W.getD w false

theorem rel_step (W W' : List Bool) (g : Gate) (h : Rel W W') :
    Rel (tick W g) (tick W' (relGate g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate g).op.eval ((relGate g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [tick]; omega, by simp [tick]; omega, ?_⟩
  intro w
  simp only [tick, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap w < W'.length := by
      unfold wmap; split <;> omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap w = W'.length := by
      unfold wmap; split <;> omega
    rw [he, hw]
    simp
  · have hge : W'.length + 1 ≤ wmap w := by
      unfold wmap; split <;> omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (gs : List Gate) :
    ∀ W W' : List Bool, Rel W W' →
      Rel (gs.foldl tick W) ((gs.map relGate).foldl tick W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step W W' g h)

theorem rel_init (x : Fin 6 → Bool) : Rel (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_append _ _ _ _ (by simpa using hw)]
  · rename_i hw
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem relabel_eval (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel C).wires (List.ofFn x ++ [false, true])).getD (relabel C).output false
      = C.eval (List.ofFn x) := by
  have := (rel_fold C.gates _ _ (rel_init x)).2.2 C.output
  exact this

theorem relabel_fan (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    PEqualNP.MetaComplexity.FanInTwo (relabel C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩

theorem relabel_not (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  rw [List.filter_map, List.length_map]
  rfl

def xm (m : ℕ) : Fin 6 → Bool := fun i => decide (i.val < m)

theorem key (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C)
    (e1 : C.eval (List.ofFn (xm 1)) = true) (e2 : C.eval (List.ofFn (xm 2)) = false)
    (e3 : C.eval (List.ofFn (xm 3)) = true) (e4 : C.eval (List.ofFn (xm 4)) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hbound, hsame⟩ := circuit_rank (n := 6) (relabel C) (relabel_fan C fan)
  rw [relabel_not] at hbound
  have le12 : xm 1 ≤ xm 2 := by decide
  have le23 : xm 2 ≤ xm 3 := by decide
  have le34 : xm 3 ≤ xm 4 := by decide
  have ev := relabel_eval C
  have s12 : h (xm 1) < h (xm 2) := by
    rcases lt_or_eq_of_le (hmono le12) with hl | he
    · exact hl
    · have := hsame _ _ le12 he (relabel C).output
      rw [ev, ev, e1, e2] at this
      exact absurd (this rfl) (by simp)
  have s34 : h (xm 3) < h (xm 4) := by
    rcases lt_or_eq_of_le (hmono le34) with hl | he
    · exact hl
    · have := hsame _ _ le34 he (relabel C).output
      rw [ev, ev, e3, e4] at this
      exact absurd (this rfl) (by simp)
  have m23 := hmono le23
  have b := hbound (xm 4)
  by_contra hc
  push Not at hc
  interval_cases k : PEqualNP.NotBracket.notCount C <;> simp at b <;> omega

end PEqualNP.Outside.L_meta_131262

theorem PEqualNP.Outside.L_meta_131262 :
∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18446691038021681859 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan hT
  apply PEqualNP.Outside.L_meta_131262.key C fan
  · rw [hT]; decide
  · rw [hT]; decide
  · rw [hT]; decide
  · rw [hT]; decide
