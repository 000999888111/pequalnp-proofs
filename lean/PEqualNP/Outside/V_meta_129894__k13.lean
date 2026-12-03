import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129894__k13
/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP.Outside.V_meta_127425__k13 (hostiefofostie, PR #146348). -/

namespace Core

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def isStrictAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictAsc (b :: rest)
theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem not_isEmpty_ne_nil {l : List Nat} (h : (!l.isEmpty) = true) : l ≠ [] := by
  cases l <;> simp at h ⊢
private theorem isStrictAsc_lt_all {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) :
    ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    simp only [isStrictAsc, Bool.and_eq_true] at h
    have hab : a < b := blt_lt h.1
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact hab
    | inr mem => exact Nat.lt_trans hab (ih h.2 x mem)
theorem isStrictAsc_nodup {l : List Nat} (h : isStrictAsc l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | cons b tail =>
      have hlt := isStrictAsc_lt_all h
      simp only [isStrictAsc, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl a (hlt a mem), ih h.2⟩
theorem isStrictAsc_tail {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) : isStrictAsc l = true := by
  cases l with
  | nil => rfl
  | cons b rest => simp only [isStrictAsc, Bool.and_eq_true] at h; exact h.2
theorem isStrictAsc_cons_of_lt_all {a : Nat} {l : List Nat}
    (hlt : ∀ x ∈ l, a < x) (hl : isStrictAsc l = true) : isStrictAsc (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b rest =>
    have hab : a < b := hlt b (List.mem_cons_self ..)
    have hblt : Nat.blt a b = true := Nat.ble_eq_true_of_le hab
    simp [isStrictAsc, hblt, hl]
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, m => match Nat.beq m 0 with | true => [] | false => match Nat.beq (Nat.land m 1) 1 with | true => w :: maskWords ws (Nat.shiftRight m 1) | false => maskWords ws (Nat.shiftRight m 1)
theorem maskWords_sub {ws : List Nat} {m : Nat} : ∀ x ∈ maskWords ws m, x ∈ ws := by
  induction ws generalizing m with
  | nil => intro x hx; cases hx
  | cons w ws ih =>
    intro x hx
    simp only [maskWords] at hx
    split at hx
    · cases hx
    · split at hx
      · cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self ..
        | inr h => exact List.mem_cons_of_mem w (ih x h)
      · exact List.mem_cons_of_mem w (ih x hx)
theorem maskWords_strictAsc {ws : List Nat} {m : Nat} (h : isStrictAsc ws = true) :
    isStrictAsc (maskWords ws m) = true := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [maskWords]
    split
    · rfl
    · split
      · apply isStrictAsc_cons_of_lt_all
        · intro x hx; exact isStrictAsc_lt_all h x (maskWords_sub x hx)
        · exact ih (isStrictAsc_tail h)
      · exact ih (isStrictAsc_tail h)
def full : Nat := 18446744073709551615
def target : Nat := 13532678948752558473
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
def insertWordF (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => match Nat.ble w h with | true => w :: h :: t | false => h :: insertWordF w t
theorem insertWordF_eq (w : Nat) (l : List Nat) : insertWordF w l = insertWord w l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [insertWordF, insertWord]
    cases hb : Nat.ble w h with
    | true =>
      have hle : w ≤ h := Nat.le_of_ble_eq_true hb
      simp [hle]
    | false =>
      have hnle : ¬(w ≤ h) := fun hle => by have := Nat.ble_eq_true_of_le hle; simp [hb] at this
      simp [hnle, ih]
def childFilter (a b : Nat) (ka kb : Bool) : List Nat → List Nat
  | [] => []
  | v :: vs =>
    match (ka || !Nat.beq v a) && (kb || !Nat.beq v b) with
    | true => v :: childFilter a b ka kb vs
    | false => childFilter a b ka kb vs
theorem childFilter_eq (a b : Nat) (ka kb : Bool) (l : List Nat) :
    childFilter a b ka kb l = l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have h1 : (ka || !Nat.beq v a) = ((v != a) || ka) := by
      have : (v != a) = !Nat.beq v a := rfl
      rw [this, Bool.or_comm]
    have h2 : (kb || !Nat.beq v b) = ((v != b) || kb) := by
      have : (v != b) = !Nat.beq v b := rfl
      rw [this, Bool.or_comm]
    simp only [childFilter, List.filter_cons, h1, h2]
    cases ((v != a) || ka) && ((v != b) || kb) <;> simp [ih]
def childF (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWordF w (childFilter a b ka kb l)
theorem childF_eq (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    childF l w a b ka kb = child l w a b ka kb := by
  simp [childF, child, insertWordF_eq, childFilter_eq]
def containsNat (z : Nat) : List Nat → Bool
  | [] => false
  | v :: vs => match Nat.beq z v with | true => true | false => containsNat z vs
theorem containsNat_eq (z : Nat) (l : List Nat) : containsNat z l = l.contains z := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have hbeq : (z == v) = Nat.beq z v := rfl
    simp only [containsNat, List.contains_cons, hbeq]
    cases Nat.beq z v <;> simp [ih]
def allowedF (d : Nat) (l : List Nat) (z : Nat) : Bool :=
  match Nat.beq z 0 with
  | true => false
  | false => match Nat.beq z d with
    | true => false
    | false => !containsNat z l
theorem allowedF_eq (d : Nat) (l : List Nat) (z : Nat) : allowedF d l z = allowed d l z := by
  have h0 : (z != 0) = !Nat.beq z 0 := rfl
  have hd : (z != d) = !Nat.beq z d := rfl
  simp only [allowedF, allowed, h0, hd, containsNat_eq]
  cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
private theorem mem_insertWord {z x : Nat} {l : List Nat} (h : x ∈ insertWord z l) : x = z ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord] at h; exact Or.inl h
  | cons a t ih =>
    simp only [insertWord] at h
    split at h
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inl e
      | inr m => exact Or.inr m
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inr (e ▸ List.mem_cons_self ..)
      | inr m =>
        cases ih m with
        | inl e => exact Or.inl e
        | inr mt => exact Or.inr (List.mem_cons_of_mem _ mt)
theorem insertWord_strictAsc {z : Nat} {l : List Nat} (hl : isStrictAsc l = true) (hni : z ∉ l) :
    isStrictAsc (insertWord z l) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [insertWord]
    split
    · rename_i hle
      have hne : z ≠ a := fun e => hni (e ▸ List.mem_cons_self ..)
      have hlt : z < a := Nat.lt_of_le_of_ne hle hne
      apply isStrictAsc_cons_of_lt_all _ hl
      intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact hlt
      | inr m => exact Nat.lt_trans hlt (isStrictAsc_lt_all hl x m)
    · rename_i hnle
      have hlt : a < z := Nat.lt_of_not_le hnle
      have ht_ni : z ∉ t := fun m => hni (List.mem_cons_of_mem _ m)
      apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl) ht_ni)
      intro x hx
      cases mem_insertWord hx with
      | inl e => subst e; exact hlt
      | inr m => exact isStrictAsc_lt_all hl x m
theorem filter_strictAsc (p : Nat → Bool) {l : List Nat} (hl : isStrictAsc l = true) :
    isStrictAsc (l.filter p) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    split
    · apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl))
      intro x hx
      exact isStrictAsc_lt_all hl x (List.mem_filter.mp hx).1
    · exact ih (isStrictAsc_tail hl)
theorem child_strictAsc {ws : List Nat} {z a b : Nat} {ka kb : Bool}
    (hl : isStrictAsc ws = true) (hz : z ∉ ws) : isStrictAsc (child ws z a b ka kb) = true :=
  insertWord_strictAsc (filter_strictAsc _ hl) (fun hm => hz (List.mem_filter.mp hm).1)
theorem allowed_not_mem {d z : Nat} {l : List Nat} (h : allowed d l z = true) : z ∉ l := by
  simp only [allowed, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm
  have hc : l.contains z = true := List.contains_iff_mem.mpr hm
  rw [hc] at h
  cases h.2
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def bitAt (w r : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem bitAt_eq (w r : Nat) : bitAt w r = w.testBit r := by
  simp [bitAt, Nat.testBit]; rfl
def successiveDropsF (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => Nat.add (match bitAt out r && !bitAt out q with | true => 1 | false => 0) (successiveDropsF out q rest)
theorem successiveDropsF_eq (out r : Nat) (xs : List Nat) : successiveDropsF out r xs = successiveDrops out r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons q rest ih =>
    simp only [successiveDropsF, successiveDrops, bitAt_eq, ih]
    cases out.testBit r && !out.testBit q <;> rfl
def rowLeBF : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!bitAt w r || bitAt w q) && rowLeBF ws r q
def chainBF (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => bitAt d r
  | q :: xs => bitAt d r && rowLeBF ws r q && chainBF d ws q xs
def rowLeB : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!w.testBit r || w.testBit q) && rowLeB ws r q
private theorem rowLeB_mem {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    ∀ w ∈ ws, w.testBit r = true → w.testBit q = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons u us ih =>
    simp only [rowLeB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    intro w hw hr
    cases List.mem_cons.mp hw with
    | inl eq =>
      subst eq
      cases ok.1 with
      | inl h => rw [h] at hr; cases hr
      | inr h => exact h
    | inr mem => exact ih ok.2 w mem hr
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  exact rowLeB_mem ok w (List.mem_toFinset.mp hw) hr
theorem rowLeBF_eq (ws : List Nat) (r q : Nat) : rowLeBF ws r q = rowLeB ws r q := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [rowLeBF, rowLeB, bitAt_eq, ih]
theorem chainBF_eq (d : Nat) (ws : List Nat) (r : Nat) (xs : List Nat) : chainBF d ws r xs = chainB d ws r xs := by
  induction xs generalizing r with
  | nil => simp only [chainBF, chainB, bitAt_eq]
  | cons q xs ih => simp only [chainBF, chainB, bitAt_eq, rowLeBF_eq, ih]
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rowGrid : Nat :=
  let a := 1 ||| (1 <<< 66)
  let b := a ||| (a <<< 132)
  let c := b ||| (b <<< 264)
  let d := c ||| (c <<< 528)
  let e := d ||| (d <<< 1056)
  e ||| (e <<< 2112)
def diagonalGrid : Nat :=
  let a := 1 ||| (1 <<< 65)
  let b := a ||| (a <<< 130)
  let c := b ||| (b <<< 260)
  let d := c ||| (c <<< 520)
  let e := d ||| (d <<< 1040)
  e ||| (e <<< 2080)
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := rows target &&& cols (full ^^^ target)
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := rfl
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets : Nat := rows full &&& (rows target ^^^ cols target)
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := rfl
def difTable : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, rows w ^^^ cols w) :: difTable ws
theorem difTable_eq (ws : List Nat) : difTable ws = ws.map (fun w => (w, rows w ^^^ cols w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [difTable, ih]
def except (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => if p.1 == i then except i ps else p.2 ||| except i ps
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => cases mem
  | cons cur tail ih =>
    cases List.mem_cons.mp mem with
    | inl eq =>
      subst eq
      have hne : (w == i) = false := beq_false_of_ne ne
      simp [except, hne, Nat.testBit_or, h]
    | inr later =>
      simp only [except]
      split
      · exact ih later
      · simp only [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws := by
      rw [difTable_eq]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def sensList (ds : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, sensitive ds w) :: sensList ds ws
def allEdge (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdge a b && allEdge a bs
def allPairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdge a rest && allPairs rest
private theorem allEdge_sound {a : Nat × Nat} {bs : List (Nat × Nat)} (h : allEdge a bs = true) :
    ∀ b ∈ bs, sensorEdge a b = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b bs ih =>
    simp only [allEdge, Bool.and_eq_true] at h
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact h.1
    | inr mem => exact ih h.2 x mem
private theorem mem_sensList {ds : List (Nat × Nat)} {vs : List Nat} {w : Nat} (hw : w ∈ vs) :
    (w, sensitive ds w) ∈ sensList ds vs := by
  induction vs with
  | nil => cases hw
  | cons v vs ih =>
    cases List.mem_cons.mp hw with
    | inl eq => subst eq; exact List.mem_cons_self ..
    | inr mem => exact List.mem_cons_of_mem _ (ih mem)
private theorem allPairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allPairs (sensList ds vs) = true) :
    ∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
    simp only [sensList, allPairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
      subst ei
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; omega
      | inr mj => exact allEdge_sound hp.1 _ (mem_sensList mj)
    | inr mi =>
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; have := hlt i mi; omega
      | inr mj => exact ih (isStrictAsc_tail hord) hp.2 i mi j mj hij
def matrixCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  isStrictAsc ws && Nat.blt (budget+2) (ws.length+vs.length) &&
    allPairs (sensList (difTable ws) vs)
theorem matrixCliqueM_sound {s : State} {mask : Nat}
    (pass : matrixCliqueM s.words mask s.bin = true) : ¬Possible full target s := by
  simp only [matrixCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨ndb,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 2 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  have covered := allPairs_sens nvb hp
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (covered i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def allBinatePairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSigns a.1 a.2 && allEdge a rest && allBinatePairs rest
private theorem allBinatePairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allBinatePairs (sensList ds vs) = true) :
    (∀ i ∈ vs, bothSigns i (sensitive ds i) = true) ∧
    (∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true) := by
  induction vs with
  | nil => exact ⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩
  | cons v vs ih =>
    simp only [sensList, allBinatePairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    have hsub := ih (isStrictAsc_tail hord) hp.2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases List.mem_cons.mp hi with
      | inl ei => subst ei; exact hp.1.1
      | inr mi => exact hsub.1 i mi
    · intro i hi j hj hij
      cases List.mem_cons.mp hi with
      | inl ei =>
        subst ei
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; omega
        | inr mj => exact allEdge_sound hp.1.2 _ (mem_sensList mj)
      | inr mi =>
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; have := hlt i mi; omega
        | inr mj => exact hsub.2 i mi j mj hij
def binateCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  (!vs.isEmpty) && isStrictAsc ws && Nat.blt (budget+1) (ws.length+vs.length) &&
    allBinatePairs (sensList (difTable ws) vs)
theorem binateCliqueM_false {s : State} {mask b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateCliqueM s.words mask s.bin=true) : False := by
  simp only [binateCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 1 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  obtain ⟨hboth,hcov⟩ := allBinatePairs_sens nvb hp
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (hboth i hi))
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (hcov i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
theorem binateCliqueM_sound {s : State} {mask : Nat} (pass : binateCliqueM s.words mask s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateCliqueM_false fit small apart pos total pass
def rowsF (w : Nat) : Nat := Nat.mul rowGrid (Nat.land w full)
def colsF (w : Nat) : Nat := Nat.mul (Nat.land (Nat.mul diagonalGrid (Nat.land w full)) rowGrid) full
theorem rowsF_eq (w : Nat) : rowsF w = rows w := rfl
theorem colsF_eq (w : Nat) : colsF w = cols w := rfl
def variesF (scope w : Nat) : Bool :=
  let yes := Nat.land scope w
  match Nat.beq yes 0 with
  | true => false
  | false => match Nat.beq yes scope with | true => false | false => true
private theorem variesF_eq (scope w : Nat) : variesF scope w = varies scope w := by
  have h0 : (Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0 := rfl
  have hs : (Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope := rfl
  simp only [variesF, varies]
  change (match Nat.beq (Nat.land scope w) 0 with | true => false | false => match Nat.beq (Nat.land scope w) scope with | true => false | false => true) = ((Nat.land scope w != 0) && (Nat.land scope w != scope))
  rw [h0, hs]
  cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def sensorEdgeF (a b : Nat × Nat) : Bool :=
  let shared := Nat.land a.2 b.2
  variesF shared a.1 || variesF shared b.1
private theorem sensorEdgeF_eq (a b : Nat × Nat) : sensorEdgeF a b = sensorEdge a b := by
  simp only [sensorEdgeF, sensorEdge, variesF_eq]; rfl
def polarityPartF (m : Nat) (pos : Bool) : Nat :=
  match pos with | true => Nat.land m target | false => Nat.xor m (Nat.land m target)
private theorem polarityPartF_eq (m : Nat) (pos : Bool) : polarityPartF m pos = polarityPart m pos := by
  cases pos <;> rfl
def bothSignsF (w m : Nat) : Bool :=
  variesF (polarityPartF m true) w || variesF (polarityPartF m false) w
private theorem bothSignsF_eq (w m : Nat) : bothSignsF w m = bothSigns w m := by
  simp only [bothSignsF, bothSigns, variesF_eq, polarityPartF_eq]
def allEdgeF (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdgeF a b && allEdgeF a bs
private theorem allEdgeF_eq (a : Nat × Nat) (bs : List (Nat × Nat)) : allEdgeF a bs = allEdge a bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [allEdgeF, allEdge, sensorEdgeF_eq, ih]
def allPairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdgeF a rest && allPairsF rest
private theorem allPairsF_eq (xs : List (Nat × Nat)) : allPairsF xs = allPairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allPairsF, allPairs, allEdgeF_eq, ih]
def allBinatePairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSignsF a.1 a.2 && allEdgeF a rest && allBinatePairsF rest
private theorem allBinatePairsF_eq (xs : List (Nat × Nat)) : allBinatePairsF xs = allBinatePairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allBinatePairsF, allBinatePairs, bothSignsF_eq, allEdgeF_eq, ih]
def collapse66 (x : Nat) : Nat :=
  let a := Nat.lor x (Nat.shiftRight x 66)
  let b := Nat.lor a (Nat.shiftRight a 132)
  let c := Nat.lor b (Nat.shiftRight b 264)
  let d := Nat.lor c (Nat.shiftRight c 528)
  let e := Nat.lor d (Nat.shiftRight d 1056)
  Nat.lor e (Nat.shiftRight e 2112)
private theorem collapse66_eq (x : Nat) : collapse66 x = collapse 66 6 x := rfl
private theorem lor_comm (a b : Nat) : a ||| b = b ||| a :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_comm]
private theorem lor_assoc (a b c : Nat) : (a ||| b) ||| c = a ||| (b ||| c) :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_assoc]
private theorem lor_left_comm (a b c : Nat) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← lor_assoc, lor_comm a b, lor_assoc]
def orAll : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 ||| orAll ps
private theorem except_eq_orAll {i : Nat} {ds : List (Nat × Nat)} (h : ∀ p ∈ ds, p.1 ≠ i) :
    except i ds = orAll ds := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have hne : (p.1 == i) = false := beq_false_of_ne (h p (List.mem_cons_self ..))
    simp only [except, orAll, hne, Bool.false_eq_true, ite_false]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
def DifValid (ds : List (Nat × Nat)) : Prop := ∀ p ∈ ds, p.2 = rows p.1 ^^^ cols p.1
theorem difTable_valid (ws : List Nat) : DifValid (difTable ws) := by
  induction ws with
  | nil => intro p hp; cases hp
  | cons w ws ih =>
    intro p hp
    cases List.mem_cons.mp hp with
    | inl e => subst e; rfl
    | inr m => exact ih p m
def skipLt (w : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => match Nat.blt p.1 w with | true => skipLt w ps | false => p :: ps
private theorem skipLt_valid (w : Nat) {ps : List (Nat × Nat)} (h : DifValid ps) : DifValid (skipLt w ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    simp only [skipLt]
    split
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    · exact h
def mergeSplitMask : List (Nat × Nat) → List Nat → Nat → Nat × List (Nat × Nat)
  | _, [], _ => (0, [])
  | pds, w :: ws, m =>
    match skipLt w pds with
    | (pw, pd) :: ps =>
      match Nat.beq pw w with
      | true =>
        let r := mergeSplitMask ps ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, pd) :: r.2) | false => (Nat.lor r.1 pd, r.2)
      | false =>
        let d := Nat.xor (rows w) (cols w)
        let r := mergeSplitMask ((pw, pd) :: ps) ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
    | [] =>
      let d := Nat.xor (rows w) (cols w)
      let r := mergeSplitMask [] ws (Nat.shiftRight m 1)
      match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
private theorem mergeSplitMask_step {pds : List (Nat × Nat)} (hp : DifValid pds) (w : Nat) (ws : List Nat) (m : Nat) :
    ∃ pds', DifValid pds' ∧
      mergeSplitMask pds (w :: ws) m =
        let r := mergeSplitMask pds' ws (Nat.shiftRight m 1)
        let d := rows w ^^^ cols w
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2) := by
  have hsv := skipLt_valid w hp
  cases hsk : skipLt w pds with
  | nil => exact ⟨[], (fun _ h => nomatch h), by simp [mergeSplitMask, hsk]⟩
  | cons p ps =>
    rcases p with ⟨pw, pd⟩
    cases heq : Nat.beq pw w with
    | true =>
      have hpw : pw = w := Nat.eq_of_beq_eq_true heq
      have hpd : pd = rows w ^^^ cols w := by
        rw [← hpw]; exact hsv (pw, pd) (hsk ▸ List.mem_cons_self ..)
      exact ⟨ps, (fun q hq => hsv q (hsk ▸ List.mem_cons_of_mem _ hq)), by simp [mergeSplitMask, hsk, heq, hpd]⟩
    | false =>
      exact ⟨(pw, pd) :: ps, (hsk ▸ hsv), by simp [mergeSplitMask, hsk, heq]⟩
private theorem maskWords_zero (ws : List Nat) : maskWords ws 0 = [] := by
  cases ws <;> rfl
private theorem mergeSplitMask_spec {ws : List Nat} (hnd : ws.Nodup) :
    ∀ {pds : List (Nat × Nat)} (_hp : DifValid pds) (m : Nat),
      let r := mergeSplitMask pds ws m
      r.2.map Prod.fst = maskWords ws m ∧
      r.1 ||| orAll r.2 = orAll (difTable ws) ∧
      ∀ i ∈ maskWords ws m, r.1 ||| except i r.2 = except i (difTable ws) := by
  induction ws with
  | nil =>
    intro pds _ m
    exact ⟨rfl, by simp [mergeSplitMask, orAll, difTable], fun _ hi => nomatch hi⟩
  | cons w ws ih =>
    intro pds hp m
    obtain ⟨hw_ni, hnd_ws⟩ := List.nodup_cons.mp hnd
    obtain ⟨pds', hp', hstep⟩ := mergeSplitMask_step hp w ws m
    obtain ⟨ih_map, ih_or, ih_ex⟩ := ih hnd_ws hp' (Nat.shiftRight m 1)
    let r' := mergeSplitMask pds' ws (Nat.shiftRight m 1)
    let d := rows w ^^^ cols w
    rw [hstep]
    change
      let r := match Nat.beq (Nat.land m 1) 1 with | true => (r'.1, (w, d) :: r'.2) | false => (Nat.lor r'.1 d, r'.2)
      r.2.map Prod.fst = maskWords (w :: ws) m ∧
      r.1 ||| orAll r.2 = orAll (difTable (w :: ws)) ∧
      ∀ i ∈ maskWords (w :: ws) m, r.1 ||| except i r.2 = except i (difTable (w :: ws))
    cases hbit : Nat.beq (Nat.land m 1) 1 with
    | true =>
      have hm0 : Nat.beq m 0 = false := by
        cases hm : Nat.beq m 0 with
        | false => rfl
        | true => have h0 : m = 0 := Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
      simp only [maskWords, hm0, hbit, List.map_cons, orAll, difTable]
      refine ⟨congrArg (w :: ·) ih_map, ?_, ?_⟩
      · rw [lor_left_comm, ih_or]
      · intro i hi
        cases List.mem_cons.mp hi with
        | inl ei =>
          subst i
          simp only [except, beq_self_eq_true, ite_true]
          have hni_r : ∀ p ∈ r'.2, p.1 ≠ w := fun p hp' hpw =>
            hw_ni (maskWords_sub w (ih_map ▸ List.mem_map.mpr ⟨p, hp', hpw⟩))
          have hni_d : ∀ p ∈ difTable ws, p.1 ≠ w := fun p hp' hpw => by
            rw [difTable_eq] at hp'
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp'
            exact hw_ni (hpw ▸ hu)
          rw [except_eq_orAll hni_r, except_eq_orAll hni_d, ih_or]
        | inr mi =>
          have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
          have hbf : (w == i) = false := beq_false_of_ne hne
          simp only [except, hbf, Bool.false_eq_true, ite_false]
          rw [lor_left_comm, ih_ex i mi]
    | false =>
      simp only [difTable, orAll]
      have hmw : maskWords (w :: ws) m = maskWords ws (Nat.shiftRight m 1) := by
        simp only [maskWords]
        cases hm0 : Nat.beq m 0 with
        | true =>
          have h0 : m = 0 := Nat.eq_of_beq_eq_true hm0
          subst h0
          exact (maskWords_zero ws).symm
        | false => simp only [hbit]
      rw [hmw]
      refine ⟨ih_map, ?_, ?_⟩
      · change (r'.1 ||| d) ||| orAll r'.2 = d ||| orAll (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_or]
      · intro i mi
        have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
        have hbf : (w == i) = false := beq_false_of_ne hne
        simp only [except, hbf, Bool.false_eq_true, ite_false]
        change (r'.1 ||| d) ||| except i r'.2 = d ||| except i (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_ex i mi]
def sensFrom (pt out : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (0, [])
  | (w, d) :: rest =>
    let (suf, acc) := sensFrom pt (Nat.lor out d) rest
    let ex := Nat.lor out suf
    (Nat.lor d suf, (w, Nat.land (collapse66 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
private theorem sensFrom_spec {ins ds : List (Nat × Nat)} (hnd : (ins.map Prod.fst).Nodup) :
    ∀ {out : Nat} (_h : ∀ p ∈ ins, out ||| except p.1 ins = except p.1 ds),
      (sensFrom pairTargets out ins).1 = orAll ins ∧
      (sensFrom pairTargets out ins).2 = sensList ds (ins.map Prod.fst) := by
  induction ins with
  | nil => intro out _; exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    intro out h
    obtain ⟨hw_ni, hnd_r⟩ := List.nodup_cons.mp hnd
    have hrest : ∀ q ∈ rest, (out ||| d) ||| except q.1 rest = except q.1 ds := by
      intro q hq
      have hne : w ≠ q.1 := fun heq => hw_ni (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hbf : (w == q.1) = false := beq_false_of_ne hne
      have h1 := h q (List.mem_cons_of_mem _ hq)
      simp only [except, hbf, Bool.false_eq_true, ite_false] at h1
      rw [lor_assoc, h1]
    obtain ⟨ih1, ih2⟩ := ih hnd_r hrest
    have hni_r : ∀ q ∈ rest, q.1 ≠ w := fun q hq heq => hw_ni (List.mem_map.mpr ⟨q, hq, heq⟩)
    have hex_w : out ||| orAll rest = except w ds := by
      have h0 := h (w, d) (List.mem_cons_self ..)
      simp only [except, beq_self_eq_true, ite_true] at h0
      rw [← except_eq_orAll hni_r, h0]
    simp only [sensFrom, orAll, sensList, List.map_cons]
    change (d ||| (sensFrom pairTargets (out ||| d) rest).1 = d ||| orAll rest) ∧
      ((w, collapse66 (pairTargets ^^^ (pairTargets &&& (out ||| (sensFrom pairTargets (out ||| d) rest).1))) &&& full) :: (sensFrom pairTargets (out ||| d) rest).2 = (w, sensitive ds w) :: sensList ds (rest.map Prod.fst))
    rw [ih1, ih2, hex_w, collapse66_eq]
    exact ⟨rfl, rfl⟩
def matrixCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length) && allPairsF (sensFrom pt out ins).2
def binateCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  match ins with
  | [] => false
  | _ :: _ => Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length) && allBinatePairsF (sensFrom pt out ins).2
private theorem matrixCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    matrixCliqueF pairTargets pds ws mask budget = matrixCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [matrixCliqueF, matrixCliqueM, hnd, Bool.true_and, allPairsF_eq, hlen, hsens, hmap]
  rfl
private theorem binateCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    binateCliqueF pairTargets pds ws mask budget = binateCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [binateCliqueF, binateCliqueM, hnd, Bool.and_true, allBinatePairsF_eq]
  cases hins : (mergeSplitMask pds ws mask).2 with
  | nil =>
    have hmw : maskWords ws mask = [] := by rw [← hmap, hins]; rfl
    simp [hmw]
  | cons a rest =>
    have hmw : maskWords ws mask = a.1 :: rest.map Prod.fst := by rw [← hmap, hins]; rfl
    have hlen' : (a :: rest).length = (a.1 :: rest.map Prod.fst).length := by simp
    rw [hins] at hsens
    simp only [hmw, List.isEmpty_cons, Bool.not_false, Bool.true_and]
    rw [hsens, hlen']
    rfl
theorem matrixCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : matrixCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  matrixCliqueM_sound (matrixCliqueF_eq hp hnd mask s.bin ▸ pass)
theorem binateCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : binateCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  binateCliqueM_sound (binateCliqueF_eq hp hnd mask s.bin ▸ pass)
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 8 u).words 43 (rootState 8 u).bin = true := by
      change Matrix.binateCliqueM roots 43 8 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [2, 34, 42]) run (by decide +kernel)
    have two : successiveDrops target 0 [2, 34, 42] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 9 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end MorningSuffix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := isStrictAsc ws
  pairs.filterMap fun k =>
    if nd && Nat.blt (bin+1) (count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (isStrictAsc_nodup nd) ha hb fresh ka kb (inv==0)] at card
    have greater := blt_lt large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
def gateOutF (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  match conj with | true => Nat.land (Nat.land a b) d | false => Nat.land (Nat.lor a b) d
theorem gateOutF_eq (d : Nat) (conj : Bool) (a b : Nat) : gateOutF d conj a b = gateOut d conj a b := by
  cases conj <;> rfl
def inverterF (d a : Nat) : Nat := Nat.xor d (Nat.land d a)
theorem inverterF_eq (d a : Nat) : inverterF d a = inverter d a := rfl
def failureMaskF (mono : Bool) (pos neg : Nat) : Nat :=
  match mono with | true => Nat.xor pos (Nat.land pos neg) | false => Nat.xor pos neg
theorem failureMaskF_eq (mono : Bool) (pos neg : Nat) : failureMaskF mono pos neg = failureMask mono pos neg := by
  cases mono <;> rfl
def maskF (mode : Bool) (w : Nat) : Nat := failureMaskF mode (Matrix.rowsF w) (Matrix.colsF w)
theorem maskF_eq (mode : Bool) (w : Nat) : maskF mode w = mask mode w := failureMaskF_eq mode _ _
def bankF (mode : Bool) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, maskF mode w) :: bankF mode ws
theorem bankF_eq (mode : Bool) (ws : List Nat) : bankF mode ws = bank mode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [bankF, bank, maskF_eq, ih]
def restCombine (a b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | p :: ps =>
    match Nat.beq p.1 a with
    | true => restCombine a b ps
    | false => match Nat.beq p.1 b with
      | true => restCombine a b ps
      | false =>
        let (cnt, msk) := restCombine a b ps
        (Nat.add cnt 1, Nat.lor p.2 msk)
theorem restCombine_eq (a b : Nat) (ds : List (Nat × Nat)) :
    restCombine a b ds = ((rest ds a b).length, combine (rest ds a b)) := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have ha : (p.1 != a) = !Nat.beq p.1 a := rfl
    have hb : (p.1 != b) = !Nat.beq p.1 b := rfl
    simp only [rest] at ih
    simp only [restCombine, rest, List.filter_cons, ha, hb]
    cases Nat.beq p.1 a with
    | true => simpa using ih
    | false =>
      cases Nat.beq p.1 b with
      | true => simpa using ih
      | false =>
        simp only [Bool.not_false, Bool.and_self, ite_true, List.length_cons, combine, List.foldr_cons]
        rw [ih]
        rfl
def reserveF (pred : Bool) (x : Nat) := match pred with | true => x | false => 0
theorem reserveF_eq (pred : Bool) (x : Nat) : reserveF pred x = reserve pred x := by cases pred <;> rfl
def countF (n : Nat) (a b : Nat) (ka kb : Bool) :=
  Nat.add (Nat.add (Nat.add n 1) (ka && (!Nat.beq a b || kb)).toNat) (kb && !Nat.beq a b).toNat
theorem countF_eq (n a b : Nat) (ka kb : Bool) : countF n a b ka kb = count n a b ka kb := rfl
def flagsMaskF (base zmask amask bmask : Nat) (ka kb : Bool) :=
  Nat.lor (Nat.lor (Nat.lor base zmask) (reserveF ka amask)) (reserveF kb bmask)
theorem flagsMaskF_eq (base zmask amask bmask : Nat) (ka kb : Bool) :
    flagsMaskF base zmask amask bmask ka kb = flagsMask base zmask amask bmask ka kb := by
  simp only [flagsMaskF, flagsMask, reserveF_eq]; rfl
def bothFlagsF : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def oneFlagsF : List (Bool × Bool) := [(false,false),(true,true)]
theorem bothFlagsF_eq : bothFlagsF = bothFlags := rfl
theorem oneFlagsF_eq : oneFlagsF = oneFlags := rfl
def flagsAuxF (st : Nat) (ws : List Nat) (bin inv tlen base zm : Nat) (a b : Nat × Nat) (z : Nat) (nd : Bool) : List (Bool × Bool) → List State
  | [] => []
  | k :: ks =>
    match nd && Nat.blt (Nat.add bin 1) (countF tlen a.1 b.1 k.1 k.2) with
    | true => flagsAuxF st ws bin inv tlen base zm a b z nd ks
    | false =>
      match Nat.beq (Nat.land st (flagsMaskF base zm a.2 b.2 k.1 k.2)) st with
      | false => flagsAuxF st ws bin inv tlen base zm a b z nd ks
      | true => ⟨childF ws z a.1 b.1 k.1 k.2, bin, inv⟩ :: flagsAuxF st ws bin inv tlen base zm a b z nd ks
theorem flagsAuxF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsAuxF Matrix.sparseTarget ws bin inv (rest ds a.1 b.1).length (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a b z (isStrictAsc ws) pairs =
    flags ws bin inv ds a b z pairs := by
  induction pairs with
  | nil => rfl
  | cons k ks ih =>
    simp only [flagsAuxF, flags, List.filterMap_cons, countF_eq, flagsMaskF_eq, childF_eq] at ih ⊢
    cases h1 : (isStrictAsc ws && Nat.blt (bin + 1) (count (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
    | true => simpa [h1] using ih
    | false =>
      have hne : ((Matrix.sparseTarget &&& flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2) != Matrix.sparseTarget) =
          !Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget := rfl
      cases h2 : Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget with
      | false =>
        simp only [h2, hne, Bool.not_false, ite_true]
        exact ih
      | true =>
        simp only [h2, hne, Bool.not_true]
        exact congrArg _ ih
def flagsF (st : Nat) (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (nd : Bool) (pairs : List (Bool × Bool)) : List State :=
  let (tlen, base) := restCombine a.1 b.1 ds
  let zm := maskF (Nat.beq inv 0) z
  flagsAuxF st ws bin inv tlen base zm a b z nd pairs
theorem flagsF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsF Matrix.sparseTarget ws bin inv ds a b z (isStrictAsc ws) pairs = flags ws bin inv ds a b z pairs := by
  simp only [flagsF, restCombine_eq, maskF_eq]
  exact flagsAuxF_eq ws bin inv ds a b z pairs
private theorem flagsAuxF_strictAsc {st : Nat} {ws : List Nat} {bin inv tlen base zm : Nat} {a b : Nat × Nat} {z : Nat} {nd : Bool} {pairs : List (Bool × Bool)}
    (hord : isStrictAsc ws = true) (hz : z ∉ ws) : ∀ t ∈ flagsAuxF st ws bin inv tlen base zm a b z nd pairs, isStrictAsc t.words = true := by
  induction pairs with
  | nil => intro t ht; cases ht
  | cons k ks ih =>
    intro t ht
    simp only [flagsAuxF] at ht
    split at ht
    · exact ih t ht
    · split at ht
      · exact ih t ht
      · cases List.mem_cons.mp ht with
        | inl e => subst e; simpa [childF_eq] using child_strictAsc hord hz
        | inr m => exact ih t m
def unaryLoop (st : Nat) (ws : List Nat) (bin u : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest =>
    let z := inverterF full a.1
    let cur := match allowedF full ws z with | true => flagsF st ws bin u ds a a z nd oneFlagsF | false => []
    cur ++ unaryLoop st ws bin u nd ds rest
theorem unaryLoop_eq (ws : List Nat) (bin u : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else []) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    show (match allowedF full ws (inverterF full a.1) with
      | true => flagsF Matrix.sparseTarget ws bin u ds a a (inverterF full a.1) (isStrictAsc ws) oneFlagsF
      | false => []) ++ unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds rest =
      (if allowed full ws (inverter full a.1) then flags ws bin u ds a a (inverter full a.1) oneFlags else []) ++
      rest.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else [])
    rw [inverterF_eq, allowedF_eq, oneFlagsF_eq, flagsF_eq, ih]
    cases allowed full ws (inverter full a.1) <;> rfl
private theorem unaryLoop_strictAsc {st : Nat} {ws : List Nat} {bin u : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ unaryLoop st ws bin u nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [unaryLoop, List.mem_append] at ht
    cases ht with
    | inl h1 =>
      cases hal : allowedF full ws (inverterF full a.1) with
      | false => simp [hal] at h1
      | true =>
        simp only [hal] at h1
        rw [allowedF_eq] at hal
        exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
    | inr h2 => exact ih t h2
def binInner (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) (a : Nat × Nat) : List (Nat × Nat) → List State
  | [] => []
  | b :: rest =>
    match Nat.blt b.1 a.1 with
    | false => binInner st ws b1 inv nd ds a rest
    | true =>
      let z0 := gateOutF full false a.1 b.1
      let c0 := match allowedF full ws z0 with | true => flagsF st ws b1 inv ds a b z0 nd bothFlagsF | false => []
      let z1 := gateOutF full true a.1 b.1
      let c1 := match allowedF full ws z1 with | true => flagsF st ws b1 inv ds a b z1 nd bothFlagsF | false => []
      c0 ++ c1 ++ binInner st ws b1 inv nd ds a rest
theorem binInner_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (a : Nat × Nat) (xs : List (Nat × Nat)) :
    binInner Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds a xs =
    xs.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else []) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [binInner, List.flatMap_cons, ih]
    cases hlt : Nat.blt b.1 a.1 with
    | false =>
      have hnlt : ¬(b.1 < a.1) := fun h => Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
      simp [hnlt]
    | true =>
      have hlt' : b.1 < a.1 := blt_lt hlt
      dsimp only
      simp only [hlt', ite_true, keepFlags, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        gateOutF_eq, allowedF_eq, bothFlagsF_eq, flagsF_eq]
      cases allowed full ws (gateOut full false a.1 b.1) <;> cases allowed full ws (gateOut full true a.1 b.1) <;> simp [List.append_assoc]
private theorem binInner_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)} {a : Nat × Nat}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binInner st ws b1 inv nd ds a xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons b rest ih =>
    intro t ht
    simp only [binInner] at ht
    cases hlt : Nat.blt b.1 a.1 with
    | false => simp only [hlt] at ht; exact ih t ht
    | true =>
      simp only [hlt, List.mem_append] at ht
      rcases ht with (h0 | h1) | h2
      · cases hal : allowedF full ws (gateOutF full false a.1 b.1) with
        | false => simp [hal] at h0
        | true =>
          simp only [hal] at h0
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h0
      · cases hal : allowedF full ws (gateOutF full true a.1 b.1) with
        | false => simp [hal] at h1
        | true =>
          simp only [hal] at h1
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
      · exact ih t h2
def binOuter (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest => binInner st ws b1 inv nd ds a ds ++ binOuter st ws b1 inv nd ds rest
theorem binOuter_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    binOuter Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => ds.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else [])) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [binOuter, List.flatMap_cons, binInner_eq, ih]
private theorem binOuter_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binOuter st ws b1 inv nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [binOuter, List.mem_append] at ht
    cases ht with
    | inl h1 => exact binInner_strictAsc hord t h1
    | inr h2 => exact ih t h2
def childrenF (s : State) : List State :=
  let st := Matrix.sparseTarget
  let nd := isStrictAsc s.words
  (match s.inv with
   | 0 => []
   | u+1 =>
     let ds := bankF (Nat.beq u 0) s.words
     unaryLoop st s.words s.bin u nd ds ds) ++
  (match s.bin with
   | 0 => []
   | b1+1 =>
     let ds := bankF (Nat.beq s.inv 0) s.words
     binOuter st s.words b1 s.inv nd ds ds)
theorem childrenF_eq (s : State) : childrenF s = children s := by
  simp only [childrenF, children]
  congr 1
  · cases hs : s.inv with
    | zero => rfl
    | succ u =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact unaryLoop_eq s.words s.bin u (bank (u == 0) s.words) (bank (u == 0) s.words)
  · cases hs : s.bin with
    | zero => rfl
    | succ b1 =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact binOuter_eq s.words b1 s.inv (bank (s.inv == 0) s.words) (bank (s.inv == 0) s.words)
theorem completeF {s : State} (pos : Possible full target s) :
    doneAt target s = true ∨ ∃ t ∈ childrenF s, Possible full target t := by
  rw [childrenF_eq]
  exact complete pos
theorem childrenF_strictAsc {s : State} (hord : isStrictAsc s.words = true) :
    ∀ t ∈ childrenF s, isStrictAsc t.words = true := by
  intro t ht
  simp only [childrenF, List.mem_append] at ht
  cases ht with
  | inl h1 =>
    cases hs : s.inv with
    | zero => simp [hs] at h1
    | succ u => simp only [hs] at h1; exact unaryLoop_strictAsc hord t h1
  | inr h2 =>
    cases hs : s.bin with
    | zero => simp [hs] at h2
    | succ b1 => simp only [hs] at h2; exact binOuter_strictAsc hord t h2
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def pAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => pAux (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws : List Nat) : Nat := pAux 0 ws
inductive T8 where
  | z
  | l (v : Nat)
  | n (a0 a1 a2 a3 a4 a5 a6 a7 : T8)
def T8.get : T8 → Nat → Nat
  | T8.z, _ => 0
  | T8.l v, _ => v
  | T8.n a0 a1 a2 a3 a4 a5 a6 a7, i =>
    let j := Nat.shiftRight i 3
    match Nat.beq (Nat.land i 4) 0 with
    | true =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a0 j | false => T8.get a1 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a2 j | false => T8.get a3 j
    | false =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a4 j | false => T8.get a5 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a6 j | false => T8.get a7 j
abbrev Z := T8.z
abbrev L := T8.l
abbrev N := T8.n
structure Codebook where
  lengths : List Nat
  symbols : T8
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => Nat.land v 63 :: extractRows k (Nat.shiftRight v 6)
def packedHint (pt : Nat) (pds : List (Nat × Nat)) (s : State) (code : Nat) : Bool :=
  let tag := Nat.land code 3
  match Nat.beq tag 1 with
  | true => Matrix.matrixCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
    match Nat.beq tag 3 with
    | true => Matrix.binateCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
    | false =>
      let p2 := Nat.shiftLeft 1 s.inv
      let rs := extractRows (Nat.add p2 p2) (Nat.shiftRight code 2)
      chainBF full s.words (rs.headD 0) rs.tail && Nat.ble p2 (successiveDropsF target (rs.headD 0) rs.tail)
theorem packedHint_sound {pds : List (Nat × Nat)} {s : State} {code : Nat} (hv : Matrix.DifValid pds) (hnd : isStrictAsc s.words = true) (pass : packedHint Matrix.pairTargets pds s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueF_sound hv hnd pass
  · split at pass
    · exact Matrix.binateCliqueF_sound hv hnd pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have hp2 : Nat.shiftLeft 1 s.inv = 2^s.inv := by
        change 1 <<< s.inv = 2^s.inv
        simp [Nat.shiftLeft_eq]
      rw [chainBF_eq, hp2] at chain
      rw [successiveDropsF_eq, hp2] at high
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqListNat as bs
  | _, _ => false
theorem eqListNat_eq {xs ys : List Nat} (h : eqListNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [eqListNat] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [eqListNat] at h
    | cons b bs =>
      simp only [eqListNat, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => Nat.beq s.bin t.bin && Nat.beq s.inv t.inv && eqListNat s.words t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true] at h
    have hb := Nat.eq_of_beq_eq_true h.1.1
    have hu := Nat.eq_of_beq_eq_true h.1.2
    have hw := eqListNat_eq h.2
    cases s; cases t; simp_all
def edgesAux (pt : Nat) (pds : List (Nat × Nat)) (syms : T8) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Option Nat
  | [], s => some s
  | t :: ts, s =>
    match Nat.beq (Nat.land s 1) 0 with
    | true =>
      match packedHint pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
      | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
      | false => none
    | false =>
      match Nat.beq (Nat.land s 2) 0 with
      | true =>
        match packedHint pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
        | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
        | false => none
      | false =>
        match Nat.beq (Nat.land s 4) 0 with
        | true =>
          match packedHint pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
          | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
          | false => none
        | false =>
          let r := Nat.shiftRight s 3
          let code := Nat.land r emask
          let tail := Nat.shiftRight r ebits
          match Nat.blt code split with
          | true =>
            match eqOptState (next code) t with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
          | false =>
            match packedHint pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
theorem edgesAux_sound {pds syms next split ebits emask ts s rest}
    (hv : Matrix.DifValid pds) (hord : ∀ t ∈ ts, isStrictAsc t.words = true)
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask ts s = some rest) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    have ht_ord : isStrictAsc t.words = true := hord t (List.mem_cons_self ..)
    have hts_ord : ∀ z ∈ ts, isStrictAsc z.words = true := fun z hz => hord z (List.mem_cons_of_mem _ hz)
    simp only [edgesAux] at ok
    split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound hv ht_ord hcut
        | inr tail => exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact packedHint_sound hv ht_ord hcut
          | inr tail => exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact packedHint_sound hv ht_ord hcut
            | inr tail => exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · split at ok
            · rename_i hfound
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact later _ _ (eqOptState_eq hfound)
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
          · split at ok
            · rename_i hcut
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact packedHint_sound hv ht_ord hcut
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
theorem rowOK_sound {pds syms next split ebits emask s code rest} (hv : Matrix.DifValid pds) (hnd_s : isStrictAsc s.words = true) (past : ∀ i t, next i = some t → ¬Possible full target t) (hnd : doneAt target s = false) (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask (Fused.childrenF s) code = some rest) : ¬Possible full target s := by
  intro run
  rcases Fused.completeF run with terminal | ⟨t,mem,r⟩
  · rw [terminal] at hnd; cases hnd
  · exact edgesAux_sound hv (Fused.childrenF_strictAsc hnd_s) past ok t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : T8) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => match Nat.beq v 0 with | true => [] | false => T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: extras dictionary k (Nat.shiftRight v 9)
def insertAll : List Nat → List Nat → List Nat
  | [], acc => acc
  | w :: ws, acc => insertWordF w (insertAll ws acc)
def decodeState (dict : T8) (total code : Nat) : State :=
  let u := Nat.land code 7
  let xs := maskWords roots (Nat.land (Nat.shiftRight code 3) 63) ++ extras dict 6 (Nat.shiftRight code 9)
  ⟨insertAll xs [],Nat.sub total u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem A {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (_i : Nat) (_t : State) (h : (none : Option State) = some _t) : ¬Possible full target _t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix MorningSuffix
def fieldsAt (pages : T8) (width i : Nat) :=
  let word := T8.get pages (Nat.shiftRight i 4)
  Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def pageBank (dict : T8) (total n width : Nat) (pages : T8) (i : Nat) : Option State :=
  match Nat.blt i n with | true => some (decodeState dict total (fieldsAt pages width i)) | false => none
def chunkAux (pt : Nat) (syms : T8) (bank next : Nat → Option State) (split ebits emask : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      match doneAt target s with
      | true => false
      | false =>
        match isStrictAsc s.words with
        | false => false
        | true =>
          match edgesAux pt (Matrix.difTable s.words) syms next split ebits emask (Fused.childrenF s) code with
          | none => false
          | some rest => chunkAux pt syms bank next split ebits emask (start+1) len rest
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) (start len code : Nat) : Bool :=
  chunkAux Matrix.pairTargets book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem chunkAuxSafe {syms bank next split ebits emask len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunkAux Matrix.pairTargets syms bank next split ebits emask start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    simp only [chunkAux] at pass
    cases e : bank start with
    | none => simp [e] at pass
    | some t =>
      rw [e] at pass
      dsimp only at pass
      cases hnd : doneAt target t with
      | true => simp [hnd] at pass
      | false =>
        rw [hnd] at pass
        dsimp only at pass
        cases hord : isStrictAsc t.words with
        | false => simp [hord] at pass
        | true =>
          rw [hord] at pass
          dsimp only at pass
          cases he : edgesAux Matrix.pairTargets (Matrix.difTable t.words) syms next split ebits emask (Fused.childrenF t) code with
          | none => simp [he] at pass
          | some rest =>
            rw [he] at pass
            dsimp only at pass
            intro i lo hi z get
            by_cases eq : i=start
            · subst i
              rw [e] at get
              exact Option.some.inj get ▸ rowOK_sound (Matrix.difTable_valid t.words) hord later hnd he
            · exact ih pass _ (by omega) (by omega) _ get
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len :=
  chunkAuxSafe later pass
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  cases h : Nat.blt i n with
  | true =>
    have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  | false => simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def B : Codebook := ⟨[], (N (N (N (L 0x7) (L 0x57) (L 0x28aaa0) (L 0xc7) Z Z Z Z) (N (L 0x203) (L 0xd) (L 0x28b) (L 0xcf34c0) Z Z Z Z) (N (L 0x27) (L 0x89) (L 0x24b0c20) (L 0x2a88248) Z Z Z Z) (N (L 0xa3) (L 0x1141470) (L 0x3edb4c0) (L 0x4d) Z Z Z Z) (N (L 0x20b) (L 0x2e5860c) (L 0x22b) (L 0x68e180) Z Z Z Z) (N (L 0x403) (L 0x29) (L 0x218ea88) Z Z Z Z Z) (N (L 0x87) (L 0x9b) (L 0x6b0400) Z Z Z Z Z) (N (L 0x123) (L 0x2e5861c) (L 0x2a68200) Z Z Z Z Z)) (N (N (L 0xb) (L 0x965140) (L 0x2a68a00) (L 0xcb) Z Z Z Z) (N (L 0x17) (L 0x659460) (L 0x10c200) (L 0x114ea48) Z Z Z Z) (N (L 0x2a48200) (L 0x249440) (L 0x2a70c20) (L 0x2a9a480) Z Z Z Z) (N (L 0x5b) (L 0x2a88400) (L 0x2d) (L 0xdb) Z Z Z Z) (N (L 0x10b) (L 0x2e9860c) (L 0x24b) (L 0xc209a4) Z Z Z Z) (N (L 0x1f) (L 0x49) (L 0x2aa0400) Z Z Z Z Z) (N (L 0x2a68a20) (L 0x14f) (L 0x9a2180) Z Z Z Z Z) (N (L 0x207) (L 0x133) (L 0x2ea4100) Z Z Z Z Z)) (N (N (L 0x13) (L 0xab) (L 0x920cb0) (L 0xe3) Z Z Z Z) (N (L 0x2b) (L 0x105) (L 0x10c288) (L 0x11649a0) Z Z Z Z) (N (L 0x2a88200) (L 0x121) (L 0x2ab0c20) (L 0x2e0c100) Z Z Z Z) (N (L 0x8b) (L 0x2a48400) (L 0x5f) (L 0x137) Z Z Z Z) (N (L 0x4f) (L 0x12b) (L 0x303) (L 0x1162a68) Z Z Z Z) (N (L 0x2e70400) (L 0x8f) (L 0x2ab2480) Z Z Z Z Z) (N (L 0x14b) (L 0x2a3) (L 0xa209a4) Z Z Z Z Z) (N (L 0x15) (L 0x400288) (L 0x2ea4920) Z Z Z Z Z)) (N (N (L 0x43) (L 0x2eb2480) (L 0x2a8a480) (L 0x12f) Z Z Z Z) (N (L 0x103) (L 0x111) (L 0x659140) (L 0x1442a48) Z Z Z Z) (N (L 0x2f) (L 0x400248) (L 0x35) (L 0x2e64100) Z Z Z Z) (N (L 0x93) (L 0x3a68a20) (L 0xc5) (L 0x13b) Z Z Z Z) (N (L 0x69a480) (L 0x117) (L 0x671440) (L 0x116492c) Z Z Z Z) (N (L 0x2e9a480) (L 0x2a8820c) (L 0x3a68a00) Z Z Z Z Z) (N (L 0x147) (L 0x60c100) (L 0xeb0400) Z Z Z Z Z) (N (L 0xa7) (L 0x97) (L 0x3a48200) Z Z Z Z Z)) (N (N (L 0x23) (L 0xa1) (L 0x65) (L 0x233) Z Z Z Z) (N (L 0x33) (L 0xaf) (L 0x2e59440) (L 0x218ea48) Z Z Z Z) (N (L 0x47) (L 0x2e98400) (L 0xb7) (L 0x2e71440) Z Z Z Z) (N (L 0x1164920) (L 0x61) (L 0x157) (L 0x173) Z Z Z Z) (N (L 0x10f) (L 0x1441164) (L 0x69a180) (L 0x1460c20) Z Z Z Z) (N (L 0x2eb0400) (L 0xc3) (L 0x51) Z Z Z Z Z) (N (L 0x11b) (L 0x2e9861c) (L 0x154ea48) Z Z Z Z Z) (N (L 0x243) (L 0x141) (L 0x6d) Z Z Z Z Z)) (N (N (L 0xf) (L 0xb3) (L 0x183) (L 0x253) Z Z Z Z) (N (L 0x4b) (L 0x223) (L 0x40020c) (L 0x21a6a60) Z Z Z Z) (N (L 0x283) (L 0x37) (L 0xc9) (L 0x3e58400) Z Z Z Z) (N (L 0x3b) (L 0x181) (L 0x185) (L 0x193) Z Z Z Z) (N (L 0xc71440) (L 0x127) (L 0xc20964) (L 0x1462a68) Z Z Z Z) (N (L 0x213) (L 0x15b) (L 0x67) Z Z Z Z Z) (N (L 0x2eb0c20) (L 0xbb) (L 0x21a4920) Z Z Z Z Z) (N (L 0x45) (L 0x293) (L 0x6f) Z Z Z Z Z)) (N (N (L 0x83) (L 0x9a6180) (L 0xa20cb0) (L 0x92ea88) Z Z Z Z) (N (L 0x53) (L 0x40010c) (L 0x65b4c0) (L 0x2482a88) Z Z Z Z) (N (L 0x1470c20) (L 0x100248) (L 0x1a3) (L 0x3e59440) Z Z Z Z) (N (L 0x63) (L 0x920c70) (L 0x189) (L 0x1b3) Z Z Z Z) (N (L 0xc1) (L 0x163) (L 0xe2c920) (L 0x2eb0c60) Z Z Z Z) (N (L 0x153) (L 0x2a4820c) (L 0x9f) Z Z Z Z Z) (N (L 0xcb2480) (L 0x21b) (L 0x24b0c60) Z Z Z Z Z) (N (L 0x91) (L 0x10c248) (L 0x8d) Z Z Z Z Z)) (N (N (L 0x1b) (L 0x109) (L 0x6b) (L 0xc734c0) Z Z Z Z) (N (L 0x143) (L 0x1141458) (L 0x6db4c0) (L 0x2a0c100) Z Z Z Z) (N (L 0x659440) (L 0xa20c70) (L 0x2e9a180) (L 0x31) Z Z Z Z) (N (L 0x107) (L 0x145860c) (L 0x191) (L 0x221) Z Z Z Z) (N (L 0x113) (L 0x100288) (L 0x1470ca0) (L 0x3a48400) Z Z Z Z) (N (L 0x85) (L 0x2ab0400) (L 0xd3) Z Z Z Z Z) (N (L 0x25) (L 0x2a70400) (L 0x258ea88) Z Z Z Z Z) (N (L 0x73) (L 0x28a480) (L 0x95) Z Z Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xffffffffffff0000) (L 0xffffffffff00ff00) (L 0xbbbbbbbb33333333) (L 0xff01ff0101010101) Z Z Z Z) (N (L 0xffaaffaaaaaaaaaa) (L 0xfcfcfcfcf0f0f0f0) (L 0xffffccccffffcccc) (L 0xef00efefefefef) Z Z Z Z) (N (L 0xffffffffaaaaaaaa) (L 0xffbbffbb00000000) (L 0xaaffaaffaaffaaaa) (L 0xccfeccfeccfefefe) Z Z Z Z) (N (L 0xfefefefefefefefe) (L 0x3332333232323232) (L 0xffffffff0000ffff) Z Z Z Z Z) (N (L 0x3030303030303030) (L 0xffffffff32323232) (L 0x1133113311331133) Z Z Z Z Z) (N (L 0x1111111155555555) (L 0xaaaaaaaa00000000) (L 0x3322332233223322) Z Z Z Z Z) (N (L 0xbb00bb00bb00bb00) (L 0xffffffffcccccccc) (L 0xaa22aa2222222222) Z Z Z Z Z) (N (L 0xff00ff00bb00bb00) (L 0x30303030f0f0f0f) (L 0xeeeeeeee22222222) Z Z Z Z Z)) (N (N (L 0x3333333333333333) (L 0x101010101010101) (L 0xbbbbbbbbaaaaaaaa) (L 0xff11ff1100000000) Z Z Z Z) (N (L 0xcccccccc00000000) (L 0xfefefefefafafafa) (L 0x55005500555555) (L 0x1111111111113333) Z Z Z Z) (N (L 0xeeeeeeeeaaaaaaaa) (L 0xffbbffbbbbbbbbbb) (L 0xf030f03030303030) (L 0xff10ff1010101010) Z Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0x33ff33ffffffffff) (L 0xffffffff11111111) Z Z Z Z Z) (N (L 0x505050505050505) (L 0xaa00aa00aa00aa00) (L 0x1155115511551155) Z Z Z Z Z) (N (L 0xff00ff00aa00aa00) (L 0xbbbbbbbbffffffff) (L 0x3323332323232323) Z Z Z Z Z) (N (L 0xeeeeeeee00000000) (L 0xfa00fafafafafa) (L 0xba00ba00ba00ba00) Z Z Z Z Z) (N (L 0xcd00cdcdcdcdcd) (L 0x1010101010101010) (L 0xeeeeeeeeeeaaeeaa) Z Z Z Z Z)) (N (N (L 0xbbbbbbbbbbbbbbbb) (L 0xabababababababab) (L 0xcc88cc8888888888) (L 0xff11ff11ff11ff11) Z Z Z Z) (N (L 0xff33ff3333333333) (L 0x33003300333333) (L 0xcc00cc00cccccc) (L 0x1111111111551155) Z Z Z Z) (N (L 0x33333333ffffffff) (L 0xffbbffbbffbbffbb) (L 0xfabafabababababa) Z Z Z Z Z) (N (L 0xff00ff00ff00ff) (L 0x5555555500000000) (L 0xf000f000f0f0f) Z Z Z Z Z) (N (L 0xffaaffaaffaaffaa) (L 0xeeeeeeeeeeeeaaaa) (L 0x1155115555555555) Z Z Z Z Z) (N (L 0xfff0fff0f0f0f0f0) (L 0xee00ee0000000000) (L 0x33330000ffff0000) Z Z Z Z Z) (N (L 0xffffccccffff0000) (L 0x3333333377777777) (L 0xbabababafafafafa) Z Z Z Z Z) (N (L 0xff32ff3232323232) (L 0x3333333300000000) (L 0xeeeeeeeeeeeecccc) Z Z Z Z Z)) (N (N (L 0xfafafafafafafafa) (L 0xc8c8c8c8c8c8c8c8) (L 0xcc88cc88cc88cc88) (L 0xff33ff33aa22aa22) Z Z Z Z) (N (L 0xffccffccffccffcc) (L 0x3300330033ffff) (L 0xfc00fcfcfcfcfc) (L 0x3330333033303330) Z Z Z Z) (N (L 0x5555555555555555) (L 0x11111111ffffffff) (L 0xfafafafafafaf0f0) Z Z Z Z Z) (N (L 0xcc00cc00cc00cc00) (L 0xaaffaaffffffffff) (L 0x50005050505050) Z Z Z Z Z) (N (L 0xffccffccffcccccc) (L 0xfff0fff0fff0f0f0) (L 0x11ff11ff11ff11ff) Z Z Z Z Z) (N (L 0xffaaffaa00000000) (L 0xee00ee00ee00ee00) (L 0x3333333333330000) Z Z Z Z Z) (N (L 0x4444444444444444) (L 0xff30ff3030303030) (L 0xbbbbbbbbbbbb3333) Z Z Z Z Z) (N (L 0xffffffffbbbbbbbb) (L 0x33ff33ffffff0000) (L 0xf0faf0fafafafafa) Z Z Z Z Z)) (N (N (L 0xff00ff0000000000) (L 0xcccccccccccc0000) (L 0xcccccccccc00cc00) (L 0xffaaffaa33223322) Z Z Z Z) (N (L 0x1111111111111111) (L 0xb0b0b0b0b0b0b0b0) (L 0xff0000ffff0000) (L 0xa8fca8fcfcfcfcfc) Z Z Z Z) (N (L 0xffffffff) (L 0xaaaaaaaaffffffff) (L 0xff03ff0303030303) Z Z Z Z Z) (N (L 0xff00ff0033003300) (L 0xeeaaeeaaaaaaaaaa) (L 0xaa00aaaaaaaaaa) Z Z Z Z Z) (N (L 0x2222222222222222) (L 0xf000f0f0f0f0f) (L 0x11ff11ffffffffff) Z Z Z Z Z) (N (L 0xfa00fa00fa00fa00) (L 0xfa32fa3232323232) (L 0x3333333333ff33ff) Z Z Z Z Z) (N (L 0xff33ff3300000000) (L 0x5000505050505) (L 0xbbbbbbbbbbbbaaaa) Z Z Z Z Z) (N (L 0xffff0000) (L 0x5500550055005500) (L 0xf2f2f2f2fafafafa) Z Z Z Z Z)) (N (N (L 0xeeeeeeeeeeeeeeee) (L 0x33ff33ff33ff33ff) (L 0xeecceecceecceecc) (L 0xffaaffaabbaabbaa) Z Z Z Z) (N (L 0xff00ff00ff000000) (L 0xff22ff2222222222) (L 0xff00ff00ff0000) (L 0xaafeaafefefefefe) Z Z Z Z) (N (L 0xffffffff33333333) (L 0x33003333333333) (L 0xff11ff1111111111) Z Z Z Z Z) (N (L 0xffffff00ffff0000) (L 0xff00ff0032003200) (L 0xfa00fa00fafafa) Z Z Z Z Z) (N (L 0xcc00cc0000000000) (L 0x550055ffffffff) (L 0x22222222aaaaaaaa) Z Z Z Z Z) (N (L 0xffccffcccccccccc) (L 0xfaf0faf0faf0faf0) (L 0x33333333ffff0000) Z Z Z Z Z) (N (L 0x303030303030303) (L 0x45004545454545) (L 0xccdcccdcdcdcdcdc) Z Z Z Z Z) (N (L 0xffaaffaaffaaaaaa) (L 0xaafaaafafafafafa) (L 0xfaf2faf2f2f2f2f2) Z Z Z Z Z)) (N (N (L 0x3232323232323232) (L 0xcccccccc88888888) (L 0xff32ff3200000000) (L 0xffb0ffb0b0b0b0b0) Z Z Z Z) (N (L 0x8888888888888888) (L 0xffff) (L 0x1111111111115555) (L 0xba30ba30ba30ba30) Z Z Z Z) (N (L 0xbabababababababa) (L 0xff00ff55ff55ff) (L 0xffffaaaaffffaaaa) Z Z Z Z Z) (N (L 0xffccffccffcc0000) (L 0xff33ff33ff333333) (L 0xfe00fefefefefe) Z Z Z Z Z) (N (L 0xff33ff33ff33ff33) (L 0xf000f0f0f0f0f0) (L 0x30303030f0f0f0f0) Z Z Z Z Z) (N (L 0xcc00cccccccccc) (L 0xff32ff32ff32ff32) (L 0x3377337733773377) Z Z Z Z Z) (N (L 0xcdcdcdcdcdcdcdcd) (L 0xff00ffffff0000) (L 0xcceecceeeeeeeeee) Z Z Z Z Z) (N (L 0xffff000000000000) (L 0xaaffaaffaaffaaff) (L 0xfefefefebabababa) Z Z Z Z Z)) (N (N (L 0xff00ffffffffff) (L 0xeeaaeeaaeeaaeeaa) (L 0xff32ff32ff323232) (L 0xffff3333ffff3333) Z Z Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0xffff0000ffff) (L 0xaaaaaaaaaaaa0000) (L 0xbbbbbbbb00000000) Z Z Z Z) (N (L 0x3300330033003300) (L 0x3200320032003200) (L 0xffffeeeeffff0000) Z Z Z Z Z) (N (L 0x55005555555555) (L 0xffbaffbababababa) (L 0x1010101050505050) Z Z Z Z Z) (N (L 0xff00ff00ffffff) (L 0x333333333333ffff) (L 0x32323232fafafafa) Z Z Z Z Z) (N (L 0xfffafffafafafafa) (L 0xfff0fff0fff0fff0) (L 0x3377337777777777) Z Z Z Z Z) (N (L 0xf2f2f2f2f2f2f2f2) (L 0x101010105050505) (L 0xccfcccfcfcfcfcfc) Z Z Z Z Z) (N (L 0xffffff00ffffff00) (L 0xbb33bb33bb33bb33) (L 0xff00ff0011001100) Z Z Z Z Z)))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 15 16 (L (p [0x37b0bfb15fb,0x9db0dfb2bfa2afa,0xa17a37fa37ba35da,0x5fa05ea29fa29f2]))
def p9u3d2 := pageBank E 10 78 25 (N (L (p [0x214,0xbd050a7e85053f40,0xb7fa007dfd040a7,0x483053e40069fa28,0x2fc94017a40852e,0x41429f21414f9142,0xdfc8a1f7e45069f2])) (L (p [0x202,0xbd05017e8500bd41,0x5da0c02f50001f,0xe81057f20837f904,0x1aec81015a8280bd,0x41005ca0602f5020,0xafa4106fd20005f9])) (L (p [0x21b,0xbd050dee8206fb41,0x837fa007ffd1b0af,0xe4086e742837ba08,0x1bcd060deebf86f7,0x404355a0a1aed0a0,0xd768306bb4682bd9])) (L (p [0x215,0x3d050abe85055f40,0x7b7a0815ed060af,0xe80157f4547a7a08,0x156d060abeaa855f,0x414a17a1450bd004,0xcde82142b418a17a])) (L (p [0x13ef40,0x40a7b0009fd80047,0xe80828f60025fb00,0x13fd010256c2813b,0x61015db0022ed010,0x35ec281bf6001bfa])) Z Z Z)
def p9u3d3 := pageBank E 9 169 31 (N (N (L (p [0x3e80bf20340,0x17a40000dfc88500,0x56950a00bd205b01,0x7a40fa02f480081b,0xe9102850e4014047,0xc44141439005027f,0x110a16ce42141a5c,0x942834f9000c29f1])) (L (p [0x102054b4a040,0xab69014156d00107,0xb5a011057b22060a,0x9e940c157d00187b,0x7a006857f20012a9,0xe902a3d2d30547a7,0xa004942f4012285e,0x940850ad2028a15a])) Z Z Z Z Z Z) (N (L (p [0x9053e40140,0x9fe40025b3d08102,0x952502053a480a0a,0x74840c14b9281829,0xf20008d2f40051a7,0xe800834e9000007f,0x910a00af2a14017e,0x682802f4816c05f9])) (L (p [0x213eb42050,0x216c00808ed08101,0x45b00204fb400111,0x56800a22ed002845,0xda0000dfb400627d,0xe840a063d801811f,0xa000836f400506fe,0x8012157d00482afa])) Z Z Z Z Z Z) (N (L (p [0x301057d20550,0x17a402602f488083,0x76940106f926020d,0xfa40fe02f4800405,0x7900280bf200a017,0xa400802ec801805e,0x9102850f40090a7c,0x802808fc8828287a])) (L (p [0x149e,0x7a000824f6000107,0xe8002083d00005ff,0xa00513cf4001091e,0xc00029fd0004267a])) Z Z Z Z Z Z) (L (p [0x60106b920030,0xd76440a023500240,0x5ea00580bd400204,0x7a440802a5281005,0xca00101f94002117,0x2440602b5280c05e,0xa40180b842020a9a,0x40043db4a0082bc9])) (L (p [0x180bd22020,0xa9e5404157c80087,0xb79401057b2c020a,0xfa400615fc815405,0xf900004ff22020dd,0xe50041becb00837e,0x900186ff207f017e,0x44041aaca80835d9])) (L (p [0x102808f40090,0x17e80000bfd00081,0x1f9105008d401201,0x7a840802ad281005,0xda40500b9400003f,0x6800422ec8818056,0xa50300bd400101de,0x800a03fd001007d2])) (L (p [0x10206e3480a0,0xde6840c1b9d08143,0x45a00486bb401a04,0x7644141a2d004835,0xda00986bb22060d5,0x6940c1aed003435d,0x910d054b2a1a0ab6,0x583415ec815435d9])) (L (p [0x4c812b4a062,0x85e813206bd08143,0x63a00486f742040d,0xd694081bcd081837,0x7a50306f7400d0df,0xe4436153ca06c2bd,0x960d857f2000047e,0x44141b1d004837ba])))
def p9u3d4 := pageBank E 8 189 39 (N (N (L (p [0x836f200,0x506fe481428023,0x480485005e100b0a,0xbd20025b011a40,0x4040db48028081b,0xe90010a020e20001,0x4107c40042813388,0x5053f12050a0d,0xe402834047c4004,0x614b880280c29f1])) (L (p [0x60d023b200,0x20d0d5640141a1ae,0xc9030682a59a060d,0x55b2002550d1640,0x412023d00000841,0xf90000082cf40000,0xb017a400404083c8,0x848046a000010a,0x7d240a0401168000,0x1604ed00200811d9])) Z Z Z Z Z Z) (N (L (p [0x60a023e200,0x2051a1e80001234f,0x90000d011f900102,0xd2a400a041a7480,0x203bc80001407,0xf90000200fa240a1,0x4011e40242802f89,0x505004690120a00,0xbc20025b011e4004,0x6802b48028d005e9])) (L (p [0x10686ef240,0x81b0a96481836153,0xc800004107900002,0x23b200006047e40,0x4241b1d10202836,0x1a00104868b40001,0xa1076400434082c8,0x685fd90010906,0x8b4000290d764004,0x261a2c902818345a])) Z Z Z Z Z Z) (N (L (p [0x10200ab200,0xa04017640101402e,0x4800818056900503,0xbd2002090a1c80,0x428083c80000041,0xf900109050e40021,0x4099e40000029fc9,0x281028520040a02,0x3a24080a0a148010,0x2813e89028182872])) (L (p [0x988bb200,0x11bd680000a37e,0xd0028189e7a00103,0x20f400205069e80,0x1a08fc8008882a,0x5900511055b20003,0x70af640041a153c8,0x28342af9000068f,0x6f2002090d8e8814,0x81b0d102818363a])) Z Z Z Z Z Z) (N (L (p [0x4010f69200,0x4070af2480c04153,0x48018087b6980301,0x578200255011a40,0x426023480204c05,0xc92040106e920040,0x70df2480c041bb4c,0x180837c10010280,0x8f200009017e4004,0x14023480004805e9])) (L (p [0x249e7a00000,0x880f400001179e80,0x244f3d00000452,0x7a0050213cb40020,0x404168000082fed0,0x20289e5a0010204,0xcb40020511168000,0x4408ec800828445a])) Z Z Z Z Z Z) (L (p [0xb0200b9400,0x802047240040407a,0x50028080fca0001b,0x80b9200202115240,0x140422e490280c04,0x6a0090180bc40000,0xb01fa800c0408f49,0x200c0542a040180,0xb840000303f0800c,0x422e09020082a49])) (L (p [0x2060106ed200,0x2030dde4010061be,0x8902808345900901,0x6bb20000b0d7648,0x18041aa4d0300835,0xc90010186ab200a0,0x30d7640041202350,0x841e90010580,0x8d40000217fa4004,0x40834902810044a])) (L (p [0x50180bd200,0x8030170481004152,0xcd020082ad900401,0xf6b2000070af648,0x180415348030087b,0x6900101854f200a0,0x30abe4000063dbc8,0x200c2bd10012a80,0x8f200001099e4000,0x813ec9020083759])) (L (p [0x204050089400,0x103d680000a07e,0xd0000080fc900101,0x8ab200a02117640,0x280422e490281804,0x6a00601023d20020,0x5019e80001203f90,0xc11f90010200,0xea400a0401f48000,0x622e880080c0569])))
def p9u3d5 := pageBank E 7 115 46 (N (L (p [0x90,0x1fc4000081007510,0xa0401f4401048,0x5004710042414011,0x8401028d00469000,0x1234017840000814,0x1a79004121401184,0x10585004690040a,0x2069a4000085040,0x710000214149c401,0xa0d010710000034,0x107c4010280c2871])) (L (p [0x404070,0xdd26040180837410,0x6070df0400008,0x2404790000212011,0xa401028100459004,0x80a011240102818,0x4690000001101e4,0x4527900408,0x1404144010205026,0x510040c14041c400,0x8d010790040a04,0x1a14800008140679])) (L (p [0x16021,0x1724000000c5fe90,0x40602041a605020,0xc04420100602047,0x4000080c0f42000,0xa0303f0800000dc,0x7c1004060211504,0x50180845c100404,0x70a924000101c7b,0x4981006020a90404,0x18087b410000607,0xaf04010204c0449])) (L (p [0x412020,0xd164000106841d80,0x20b0d16605030,0x834490040a030d1,0x64000480c35d1000,0x202101a40000808,0x5e69004160401128,0x20085fc900408,0x20412401028080e,0x4a00004070472400,0x8dc05490000a37,0x172401028084449])) (L (p [0x8030,0x4744000080c45510,0xa031174401028,0xc04690001203017,0x84000002c07e9004,0x80301504050200c,0x5c1000000303f04,0x81c2a590000a,0x70ab64010200c2a,0x5101408030ab4400,0x200c7b510000204,0x9964010200c3751])) (L (p [0x2021,0x49a4000082c085a0,0x16040172401020,0x810590000205039,0x68000001c11d9000,0x20203d240002808,0xfc90040a0211164,0x2c45d900004,0x2204760010500844,0x490040c02041a400,0xc41f10000203,0x41e401028100652])) (L (p [0x2131,0x116400008146e5a0,0x370476400008,0x34107900002370a9,0x6400028dc2ad9000,0x204041640000818,0x1079000021a10164,0x8685e5900002,0x290d164010306810,0x590040a0d0d16400,0x686811d80000202,0x101e4000082c0469])) (L (p [0x8105e5a0000222,0x416400000885fd9])))
def p9u3d6 := pageBank E 6 32 46 (N (L (p [0x408021,0x7924010101c10490,0x40a3701124001b8,0x811c80041602111,0x2400010885fc8810,0x60204104010280c,0xe42000060704704,0x8dc07410000a,0x3701f06050180844,0x4100406070a90400,0x181c7b410040607,0xdd0401028100651])) (L (p [0x2221,0x796400008dc10590,0x41a1a0416001058,0x1004490000207041,0x6401028080e49000,0x20b111640101088,0x1058004080304144,0x10280c445100006,0x2204742050200c04,0x41000020303d0400,0x280c0fc1004041a,0x10160000186841d0])) Z Z Z Z Z Z)
def p9u3d7 := pageBank E 5 7 37 (L (p [0x4,0x62204142050181c,0x831b808104880844,0x2f24406070410605,0x1b80c821b80c11c0]))
def p9u3d8 := pageBank E 4 1 37 (L 0x11b80c1040)
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 24 17 (N (L (p [0x11fd,0x207ea27f52ffa70f,0xd0e7e833f4c5fa23,0xfd0876813f409da0,0xffd037e80bf205e9])) (L (p [0x3f,0xfd00fe806f40bfa4,0x1fd057e9c7f4d3fa])) Z Z Z Z Z Z)
def p10u2d2 := pageBank E 10 156 26 (N (N (L (p [0x11017a40,0x8f7e916017a50005,0xe997017a72005e97,0x17a58805e92301,0x7a40831e927017a4,0x1005e90401724084,0x3c90212fa40c05e9])) (L (p [0x902fe80,0x13fa05047e40011,0xf90042fe804157a0,0x1053e804147a0505,0x3e8cc157a0019de9,0x2415da12057e8002,0x5fa0a09fe40027f9])) Z Z Z Z Z Z) (N (L (p [0x4017e41,0x5d90210f643c05,0xf90f017a41805f90,0x6017a4084bf90301,0x7e40007f93f017a4,0x405e901015a4140,0x5e941017a5a405e9])) (L (p [0x22fe8041d7a0,0x1074e8048b7a0148,0x5e8040b7a0102be8,0x40a7a1e02de8003,0xd7a2b02f68b80bfa])) Z Z Z Z Z Z) (L (p [0x11017e45,0x805f940017e62405,0xe997017e5c005f91,0xc017e47005e90c01,0x7e43005e962017e4,0x8c05f9020c7e49c0,0x5f910017644005c9])) (L (p [0x23037e86,0x40dda000cf68400d,0xda0403768181bf90,0x6fe4fc05f90101,0x7e404057905017e5,0x405f90a017e4280,0x5e971017a5a405f9])) (L (p [0xa07fe83,0x1ffa0407f48fc0d,0xfa01037e8040d7a0,0x5037e9040dfa0619,0x7e80065fa06057e8,0x440dfa40037e818d,0x9fa060e7e8300dfa])) (L (p [0x1027680,0x4095a05027690409,0xda0405769c409da1,0x1027690009da8902,0x768105bda040e768,0x3009da2302768108,0x9da0107de8141ffa])) (L (p [0x437e80,0x4477a00167e9c447,0xfa1111fe80109fa0,0x1085681421da1005,0x7684421da100e768,0x6dd901025e8140,0x9fa04057e8fc09da])) (L (p [0x134de80,0x55fa0023fe80422,0x7a1102be804e17a0,0x10e5e8004dfa110e,0x7e80091fa00237e4,0x4197a0c02ee8441,0x9fa01315e800ddda])))
def p10u2d3 := pageBank E 9 531 35 (N (N (L (p [0x6800bd2780,0x3017a4440602f48b,0xc05e9400180bd2,0x631017a54c0602f,0x49180c05e9030106,0x3d24e03017a40c9a,0x2e48200c05e1040,0x180b920803017040,0xc0421e4818084be1])) (L (p [0x110300bd22c0,0x6017a5000c02f483,0x1b005e9230300bd2,0xc020c7a49c0c02f,0x48c81805c9000c80,0xb920806017241804,0x21e4808084b79050,0x1097f2140212fa43,0x425f4800e005d9])) (L (p [0x102809f2020,0x5011e4780a02bc80,0x7805792b0280bb2,0x5c05017a4240a02f,0xc8002405f9000580,0xbf20085017a40414,0x23c8282804f9001,0x980af20012017e40,0x41402b48082804e9])) (L (p [0x10701234020,0x422d68040a04ad00,0x81408da0102810b4,0x3c0502568003c04a,0xd000c00bda2e0281,0x3b40009027681408,0x8ec8001011d9000,0x2217b40204055680,0x4080a6d00810145a])) (L (p [0x892f4000,0x11f5e8000228bc80,0x9901d1a011203a74,0x23e074e8041c289,0xc800045139000711,0x674000131de80002,0x68bc80005295a000,0xaeef4020e028e80,0x2053d008ac0a5a])) Z Z Z) (N (L (p [0x101086920a0,0x210f25880421e481,0x6043c9000b80b92,0x1701704040425b,0x4828084be9270109,0x7d2042112f240070,0x2e49f80c05e9010,0x180bd20203015a41,0x40602f4a080c05e9])) (L (p [0xf0108792000,0x3017a4040c02bc82,0x81805f9060500bd2,0xc1c017a4300c02f,0x48006405d9100300,0xb927e06017a4040c,0x2f4808180569050,0x300bd28206017a41,0x86402f4800c805e9])) (L (p [0x4d037f2004,0x6fe400380dfc80,0x301bf90011837f2,0xc306fe400200de,0xc800101bd900069e,0xbb2000306fc4008a,0x2f4808380579010,0x700a720245015a40,0x52002bc808140579])) (L (p [0x1102841b4021,0xe568002026ed00,0x408dd900008dab2,0x51b764001436e,0xc800446dd9000e0d,0xbb2000021f64040a,0x43d0001011f9010,0x2028f4000409fe40,0x845ed00838095a])) (L (p [0x31fe80,0x68fc80004c95a])) Z Z Z) (N (L (p [0x3f0200b92020,0x401724040802a482,0x81005c9410200b92,0x22040172410047be,0x48b01005c9400200,0xb93900401724105a,0x2e49181005c9040,0x1063924e04017241,0x407e4800080fc9])) (L (p [0x101086b20a0,0x210f64280421e48e,0x843c9000b80bb2,0x1701744041e02b,0xc8283c05f90a0780,0xbd2180f017a4101e,0x2e88000007f9010,0x780ad20a0f017a49,0xc1e02f48203c05c1])) (L (p [0x30dbb2020,0x403568140806ed00,0x1065da0103036f2,0xa0606fe400640df,0xc801b01bf9000c83,0x7b2003f06fe40002,0xdfc800041b79000,0x2837f2004106fe40,0x140dfc800441bf9])) (L (p [0xa1af4000,0x50fe400022c3d00,0xcdf90000027f4,0x211119e8000284b,0xd000015ff9010284,0xb40009087680020,0x8ec80840145a050,0x8029b40010097680,0x2013ec80844205a])) Z Z Z Z) (N (L (p [0x11180ad2002,0xc017a4444602f48b,0x8c05e900012a7d2,0x2020c5a4140418d,0x48880831e9160106,0x3d20227015a4006a,0x2f48889c05e9161,0x380bd20204015a41,0x40802f4800080fe9])) (L (p [0x40500b92e20,0x401724440802ec8b,0x1005d9400200bb3,0x120401724105a02e,0xc8207005d9040e00,0xb921804017643008,0x2e49181005d9040,0x1063b24e04017641,0x8802e4800080fd9])) (L (p [0x311bf2020,0xc035e8300a06dd00,0x88c0d7a001601bf4,0x21903568143206e,0xd0006465da000310,0xbb200010cd68000a,0x19ed0006415da000,0xc873b40000217640,0x42006ad028400dda])) (L (p [0x8821f2000,0x1131e800005dfd00,0xb5f90108870f4,0x1245e80000a2f,0xc800048d79000891,0xbf200000fde80418,0x51d0003013ba000,0x602372000c156e80,0x4220c3d00004dd5a])) Z Z Z Z) (N (L (p [0x13480ad2008,0x1017a4005402f480,0x84404691102809d2,0x2023dda4010402f,0x48007405e9000e80,0xb520216011a4580a,0x274809c00569000,0x1333d20262015a40,0xdc02e48020005e9])) (L (p [0x100500b92201,0xc01724042002a482,0x84005c9110800b92,0x2c1001724400418e,0x4808100579050200,0xbf2080a017a4fc08,0x2ec8081005d9010,0x200ab20a04017650,0x40802ec8202805d9])) (L (p [0x3153f2000,0x1191e8000054fc80,0x818147a0503029f4,0x33035e8000c13f,0xc800a80dfa000004,0xbf40211031e8440a,0x67d00818d97a000,0x31aff40006527e40,0x40c1cbd000184dfa])) (L (p [0x1984ef2004,0x909f64002413fc80,0x42779000084df2,0x1099e4000a137,0xc8004d57790009a9,0xfb20013537e40000,0x6afc80000aff9000,0x1cff20001151e80,0x2473d000148efa])) Z Z Z Z) (N (L (p [0x200fa2000,0x601fc4041c02b480,0x8380529014800ad2,0x202565a4040a02b,0x48081404e9010280,0x8d23c05015a4003c,0x2b49581405c9090,0x280bd20009017a42,0xc0a02f48002c05e9])) (L (p [0x160600bd2026,0x2015e400dc02ec80,0x21805e90000203f2,0x223015e4005802f,0xcb888c05e9111180,0xbf20084017a40404,0x18bc8280831b9011,0x380af20035017e40,0x42002ac8284005d9])) (L (p [0xc0203fa4020,0xe035e8041c069d00,0x8140d7a0102819f4,0x205031e8780a06b,0xd000780d7a2b0281,0xbb45c05037a80012,0x6fd0281811f9000,0x3023f20206191e81,0x40c327d002600d7a])) (L (p [0x5021f2000,0x1051e804920a2d00,0x28f3d90109028f4,0x33095e8009212e,0xd0002853f9000084,0xaf40001093e80002,0x123d0001424fa002,0x504bb4001214fe40,0x29fc808282679])) Z Z Z Z) (N (L (p [0x80ef2000,0x501fe4008203fc80,0x2807f9001e00ff2,0x1101fe4008003f,0xc8007007f9000600,0xff2000318fe400a6,0x3fc8008c07f9000,0x800fb2000326f640,0x803f88001007d9])) (L (p [0x10b008f22c0,0x5013e404e002bc80,0x8700579001300bf2,0x48017e4043802b,0x48009805e9110e00,0xbd22c1c017a40090,0x2f48083005790c0,0x280b72020c015a43,0xa02d48883005e9])) (L (p [0x106012b4180,0x502668044604ad00,0xb009da0102112b4,0xa0422768040a0f3,0xd000241ff2000782,0x3f2020a079e8001e,0x13fc808301f7a0c0,0x283f74020407d481,0x4080fe9020281fd2])) (L (p [0xf022f2002,0xb04764005c08fc80,0x2411f90000822f2,0x1043e40002083,0xc800211b79000419,0xfb2000817fe40010,0x9dfc80000b9f9000,0x2ebf4000056fe40,0x41c0a1d00078147a])) Z Z Z Z) (N (L (p [0x300bd2020,0x3015e4140602fc85,0xc05e9000b00ff2,0x3803017a4300602f,0x48000c31f9001380,0xff22003017241006,0x2e88000c43d9060,0x180bc2000312fc40,0x7e03fc8000407f9])) (L (p [0x105008d20a0,0xa013a4cc1402b480,0xcc0569490500b92,0x240a017a4002402f,0x4809a40579000020,0x7f2002a017e4008e,0x2f4808440479110,0x2809f2001d017e40,0x3a02dc8002805e9])) (L (p [0x502029b4660,0x405568006604ad00,0x12815da000204bb4,0x80a09f64000813e,0xc800a809da000211,0xfb4021102168440a,0x46d008105b5a050,0x20b73402040e5680,0x826ed000108dd9])) (L (p [0x2997b2022,0xe029e8000a56fc80,0x8240a7a000f026f4,0x2b04f68005c09f,0xd0001441f9000082,0x6f4000104be80002,0x93d000c013da000,0x20ff40009107e40,0x20fc808141079])) Z Z Z Z))
def p10u2d4 := pageBank E 8 899 43 (N (N (L (p [0x80040180b821,0x5a0301704200c62,0x2e0d30200c05c10,0x80301063829c0803,0x170400100607e08,0x18080fc1000001,0x81f8204060210d24,0x280c0421e4800185,0xc05c1020301096c2,0x14060212f84000c4,0x225e0801c00c05c1])) (L (p [0x10101ed20,0xa0203fa4083808,0x2a4810701005090,0x204012b292040a04,0x152408140802648,0x10281004493c0502,0xa92003c0401524,0xc00a02e4800481,0x5c916050200b92,0x16040172400a80,0x802e481088100449])) (L (p [0x501887b20,0x40c0301584281806,0x2f0800c80c05c10,0x101896e2000a03,0x12fc400007003e88,0x8380779000107,0xe7200020501de4,0x40a037c800081,0x40679001e0280ef2,0x1e01de400ac0,0xa03ec801701407e9])) (L (p [0x1c0b80b820,0x2eb20174400642e,0x2e0810283c04790,0x90780be204140f,0x11a408301e02b48,0xc0283c05a9020407,0x80aa214080f01744,0x20281e02e08c0203,0xc05c100000080ef2,0x501fe400000,0x803e8810283c0469])) (L (p [0xa06f20,0x22a011e400048e,0x234800291c04e90,0x10e808f200021d,0x10e400041402348,0x898047900002e,0x80bf2000248015e4,0x44c0234800017,0x405e902110e008d2,0x42c1c011a400049,0x2b4800b12005e9])) (L (p [0x10304cf20,0xa0609be400000c,0x57fc800000053f90,0x115018f4000001,0x91e800440c087c8,0x818d67a000003,0x297f2000206525e4,0x40c263d000001,0x8b5f900010311af2,0x1f035e808300,0xa061d000601811b9])) (L (p [0x80a7b20,0x21009964001420,0x136c8000040d5d90,0x1108021b2000210,0x131680000205aec8,0x8408d59000102,0x8d8b20000091b764,0x95ec800082,0x86c590005050d9b2,0x121b76400042,0x2362c80088146cd9])) (L (p [0x47fe400000,0x29bac80000049779]))) (N (L (p [0xa032680b920,0x4080301584281006,0x2f0800000c0fe10,0x2040180a92140803,0x172488100602e0a,0x30200c05c1000001,0x81f92fc080301704,0x8100602e0810200,0xc05410a040180b83,0x4080301705e0100,0x602e0960200c05c1])) (L (p [0x6280bd20,0x42c23011a4005858,0x274800080953690,0x2050106052042202,0xc1a488140418548,0x10b008306900011a,0x808d20000c4017a4,0x8444e023480088d,0x404e900000580bd2,0x42c27011a408140,0x80234800581005e9])) (L (p [0x101862f20,0xa030c6e400044e,0x3bc80000d407f90,0x2100180a92142003,0x172408100602a88,0x50200c05d1080a01,0x80b82002c0401f44,0x20700602e08c0200,0xc05c1000401863a2,0x4e0401f4400000,0x607e8800080c4359])) (L (p [0xb01fb20,0x380203f24003004,0x7e4810280842590,0x901087b200000b,0x10f640000e802ec8,0x1050084249001201,0x879200021701564,0x142e02ec800505,0xc05c9001c0b80b92,0x2170154400142,0xe02e8800505c05c1])) (L (p [0x4180bd20,0x20b011e4000174,0x2f4800084804790,0x509009f2041c0a,0x10a400781402348,0x1248280449021205,0x8d2006612015a4,0x1242402e4800084,0x80569000109009d2,0x212011a400142,0x40274802504805c9])) (L (p [0x20503020f20,0x3c06045e400ac0c,0x8ec801701811e90,0x103022f2000206,0x43e400040c083c8,0x30211b79000604,0x19fb2000c0817fa4,0xc5cfc80030c,0x810f9000103150f2,0xa062a3e400000,0x2543c800302810f9])) (L (p [0x6083720,0x20c040e4000018,0x57dc8000830543a0,0xa86f2000001,0x331e400000020fc8,0x4127a000000,0xabef200020908168,0x2020ec800084,0x1059000000233b2,0x102e76400401,0x4086c8000840245a])) Z) (N (L (p [0x21601808d25,0x80a03013a4080c62,0x2b485018c405a90,0x3c1880bd204a603,0x15a401440602f48,0x11180c0569002c01,0x80bd244460301784,0x80c0418b4850180,0x831a902270180ad2,0x6a03017a400584,0xe03f481019340549])) (L (p [0x105809d20,0x20b011a4002d24,0x2e48005ac405e90,0x14080ad200022a,0x11a400050402b48,0x6307405a9000b0e,0x80b5200021d011a4,0x43a021480009b,0x8054900014000ad2,0x22c011a400001,0x202f4810888c0469])) (L (p [0x90180be20,0xb01fe4082806,0x234850500c04e90,0x330180ad2002403,0x178400003a03fc8,0x7407b900010b,0xcf2002c0501be4,0x8700602b4801300,0xc05e900480180bc2,0x41803015a460140,0x602d4800b03007e9])) (L (p [0x20c0200ab23,0xa0401664083008,0x2a48c0281005892,0xc0c0200b92044604,0x156400b00802ec8,0x10200831590a0401,0x6332044e0401564,0xd40802ec810211,0x5490a042200b92,0x20203d6400140,0x407ec80050080fc9])) (L (p [0x13180ad20,0x29401564000576,0x2b4800000569790,0x20e0280872000205,0x11e408ac0a022c8,0x1170140469020902,0x808f2003c09015e4,0xac1202ec801702,0x405e900010480af2,0x209013e400041,0x2023c801802405d9])) (L (p [0x40784fa20,0x4180407d48601408,0xfc900008900d6a0,0x1030a2f204480e,0x34a808380c289c8,0x8185139020e02,0x81874000205031e8,0x8ac0a062d000281,0x8cbd9022e02818d4,0xa062b7a400041,0x2063d000001841f9])) (L (p [0x5984fb20,0x213531e400017a,0x13ec8000004d4790,0x95cf2000001,0x399e400000a737c8,0x11c10f9000000,0x974f400000051fe4,0x25a3c800000,0x54579000108918f2,0x265e400003,0xe051d0000830123a])) Z) (N (L (p [0x520180bd22,0x40a0301784002406,0x2f4800480c05e10,0xb0280fd2001603,0x17a400001603f48,0x1c80c05e9003901,0x80b52047803011a5,0xe014060274801500,0xc05e9021101808d2,0x440a03013a400740,0x602f4800e80c05a9])) (L (p [0x15a80ad20,0x41c05010a400040a,0x234811581404490,0x20902808d2003c09,0x15a400ac1202e48,0x8240569000104,0x809d2000209011a4,0xc01202e4810581,0x40469001e0580ad2,0x560b0172400241,0x602f4800082c0569])) (L (p [0xa040300b920,0x83201724081804,0x21a4850300843c90,0x20501094f200004e,0x17e408280425348,0x2e405e9020c01,0x96d2300a0212ea4,0x47002ac80028e,0x5d900380500b92,0x206015a400140,0xc02f4810280c0479])) (L (p [0x2a0200bb20,0x84701724084408,0x22c910281004d90,0x1d0200bb2003a04,0x166400101402e48,0x10b01004592c0502,0x9b204082d01564,0x28105a02cc810207,0x55900041300bb2,0x4081c0152400104,0xc02e4960207005c9])) (L (p [0x108036b20,0xa1006f64000408,0xdac80028101bd90,0x1069eab2000a0d,0x3d7640004060db88,0x280c1bf1000031,0x80bd200026401564,0x44802b480008f,0x8057902640700a32,0x4480e014a408f81,0xc029c80071140529])) (L (p [0xf812b40,0x4180502068003008,0x8cc80008b0085a0,0x219bb2040a04,0x2216800108808ec8,0x3c41f1000107,0x820f200020f099e4,0x3e0fbd010601,0x41e3a000c0782372,0x40a040794800101,0xe08e881020281e52])) (L (p [0x125048b40,0x123c764000424,0x293c800012853d90,0x8a6f2000001,0x14be4000002293c8,0x1452f9000014,0xa83b200024909964,0x424133c800083,0x82639000009ab8f2,0x1e099e400000,0x2133c800084d4e59])) Z) (N (L (p [0xb01097d20,0x4e017a4089c04,0x25b481010844b490,0xa021089792000238,0x152400147002e48,0x80fc9020e01,0x80ad2041c03014a4,0x8140602b4810280,0xc04e9020501808d2,0x780a03015a400780,0x602b4ab0280c05c9])) (L (p [0xc0200fa20,0x80318f44014c08,0x3e8800211007c10,0x185fa2000206,0x1dc400140c03f88,0x6407d1000132,0xa9200023e015a4,0x4be02b4813203,0x80509023e0700a52,0x4be0e014a400052,0x802a48000ad00569])) (L (p [0x2c0503009d20,0x40c6c015a40018d6,0x2f4811181805690,0x2c0300bd2040c02,0xc5a428180418d48,0x1138180569003503,0xbd204320601524,0x28640c02e4800c8c,0x805c900010c80a92,0xa190172400640,0x418e481020180549])) (L (p [0x300280bb2b,0x80a0401724002408,0x2ec800581005d90,0x44280b9204080a,0x1164281014026c8,0x198100559020405,0xa9204080a01324,0x810140224850202,0x804c966040500a92,0x66040152401281,0x402e4800204805c9])) (L (p [0x505035f20,0x3306de4000054,0xdfc80008441a790,0x1102835f20000c0,0x6fe40005340d3c8,0x4d0141af900010e,0x36f200002606fe4,0x4180dbc800601,0x41bb9000111836f2,0x2c06fe400058,0x60dbc80003081bf9])) (L (p [0x10204db20,0x20409964001408,0x136c800204d57590,0x9aa3b2000004,0x3576400000857ec8,0x10e7d9000115,0x10b400020423968,0x4408086c810281,0x5a1a00041682332,0x2041316800000,0x85aec80008108d59])) (L (p [0x338bfb20,0x2084e9e4000178,0x8ec80002dc11f90,0x970f2000000,0x65fe4000414281c8,0x828f259000124,0x848b40000123cf64,0x414293c80000c,0xc53790000248a7b2,0x20e090e800003,0xc123d000004810f9])) Z) (N (L (p [0x203963920,0xde0203f24081404,0x2124800480843c90,0xb0108792000074,0x172400019e02e48,0x85c054900050b,0x80b92002e020c724,0x42e02a0800285,0xc05c100175900b82,0x2e020c704005c0,0x407e081028084a69])) (L (p [0x10200ee20,0xa0401fc4000408,0x3ac800281007d90,0x110200fa2004604,0x1f4400fc0803e88,0x81007d1000102,0xea2000a0401f44,0x1040803e8800202,0x807d1003c0200fa2,0x800401f4400105,0xa03e8800207007d1])) (L (p [0x3c050300ad20,0x3c06015a558140c,0x2e4800481805e90,0xb0300bd2040c32,0x11a428186402748,0x4c0180569000119,0x8d2005406017a4,0x2402f4810881,0x80469220503009d2,0x3a06017a400740,0xc02d4810b0180469])) (L (p [0x220508009920,0x42c1001124b01420,0x264810800831490,0xa100106312040a04,0x11e408101402348,0x211405c9020e02,0xab2041c0401464,0x8108a02a4810281,0x559020502009b2,0x40a0401164f0140,0x802ac800f0100559])) (L (p [0x136036f20,0x6b06fe4000432,0xdac80028641bd90,0x107036f200020e,0x6ce400040a0dbc8,0x8141af9000102,0x834f2003c0506de4,0x3c0dbc801581,0x41bd9002e02837d2,0x906fe400012,0xc0dfc80008281a79])) (L (p [0x41cbb20,0x80817f64000008,0x5cec80000115bd90,0x20e0202834003c04,0x5168001014086c8,0x810145a000125,0x28b400000a3c764,0x408122d000001,0x53d902040504cb2,0x660409d6400009,0x413ec80008102759])) (L (p [0x104880f20,0x3010764000002,0x20bc800000440f90,0x880f2000020,0x4e764000456082c8,0x8b81079000104,0x820f200020e040e4,0x10773c800000,0x4107900010419cb2,0xb8047640000f,0xc08ec80008205e79])) Z) (N (L (p [0x2c270200b920,0x4080203d24281004,0x7e480168080fc90,0x3f0101f92000202,0x3f2400040407a48,0x28080fc9004101,0x1f9200220203f24,0x580407e4803080,0x80fc900400101f92,0x460203f2400083,0x7e480138080fc9])) (L (p [0x10e00ef20,0x2601fe4000090,0x3f8800083007790,0xc0280f72000203,0x18de400140631dc8,0x94c0779000028,0x80ff200022301de4,0x5803fc800888,0xc07f100010800eb2,0xa1001f6400040,0x64dac800280c9bd9])) (L (p [0x330300ad20,0x40c1c015a400184c,0x2f4810601805691,0x8050300b52000219,0x156400143202ec8,0xc82805c900190e,0xb9204200601524,0x28400c02e4810701,0x80569020e0300a52,0x40a06015a408140,0xc027481028180469])) (L (p [0x21111808f20,0x284015a4081404,0x181c800480831b90,0x11a808f2040a10,0x116400242002ec8,0x10802804490a1005,0x99200201201724,0x8403802a4800809,0x805c902050800892,0x121001724002c2,0x2e481088400449])) (L (p [0x290bb20,0xa21764000038,0x42ec81028400c5a0,0x1003023b2000206,0x1b56400140c36ec8,0x1887d1020502,0x18b400080604764,0x408322d000001,0xa9d9020503034f2,0x232069e400146,0x40d7c80002601b79])) (L (p [0x20e02810340,0x20502168000460,0x52d0000014ebd90,0x22e02810b4000a04,0x2b764000412042d0,0x1041d9020502,0x20b2003c0404564,0x6008ec801701,0x11d9000102022b2,0x2040436400040,0x8082c80020211b59])) (L (p [0x1028a0720,0x2053296400040a,0x563c80008ac125a0,0x4997b200022e,0x49e800001256fc8,0x814407900000f,0x82f200002b10764,0x5c20fc800082,0x41c3a000118024b4,0x93af6400000,0x2833d000000161f9])) Z) (N (L (p [0x220502009920,0x408023dd24001104,0x2e0800e81005c90,0x1d0200b12042c04,0x1124b0140802648,0x1020b405490a0416,0x80b1204460401524,0xb00802e4810200,0x831490a040106312,0x5808020c724089c0,0x802a4801a81005c9])) (L (p [0x2900ff20,0x120501fc4000012,0x3fc800002407f10,0x10500cf2000a0a,0x1be400006603bc8,0x4807f100001c,0x80ff200003901ee4,0x478033c801e01,0x406f900001500ff2,0x4701fa400042,0x2033c800881406f9])) (L (p [0x90780bc20,0x160f017a4089c1e,0x2b4810203c05410,0xa040780b829c080f,0x1704003c0407e08,0x10780843490a0f01,0x8792002e0f01704,0x40602b4800280,0xc05e900040180b82,0x40a06011e408181,0x40234850302804e9])) (L (p [0xf80af20,0x41805010e4003012,0x2dc800007c05690,0x20c0280852001809,0x16a400301602d48,0x60a805a9021106,0x8d200181d016a4,0x85818023480009b,0x8055900014300ad2,0x1405e400045,0x8023c800002405f9])) (L (p [0x116018f40,0x6337e4081432,0x62d000c81811d90,0x10c8c8b4000019,0x2a76400040c42ac8,0x281885d9000019,0x10bb20002050c968,0x3208ec800086,0x4145a00000c84fb2,0x2190e56800003,0x246ec80000048559])) (L (p [0x10e0dab20,0x261b764000002,0x43ac800001487d90,0x510fb200001c,0x21f64000408083c8,0x8102679000002,0x1a3b200022402568,0x40828ac811203,0x8091a020e020a232,0x2041446400380,0x8458d0000810d159])) (L (p [0xa2af20,0x20e4dc6400041c,0x4b9c80008907d3a0,0x10722a72000264,0x14464000448289c8,0x8f85139000014,0x23a7200022845ce4,0x8a289c800003,0x8c73a000000a3ef2,0xe344e400000,0x2cabc80008900a3a])) Z))
def p10u2d5 := pageBank E 7 677 51 (N (N (L (p [0x530181f8,0x2000006072c70400,0x1bc0607e0820501,0x8084249001203010,0x87820000160310f2,0x40001d00602e4800,0x10185c0541000a03,0xb80b82081406021,0x29840001380602f0,0x8001018844b41000,0xa031089782000470,0x3015040028e0060,0x2e080000000c0fc1])) (L (p [0x26f0101e9,0x200010e0203f2400,0x184de02e4800104,0x808424900020b010,0x849200040a170112,0x4000000c002e4800,0x585c05c9000205,0xb808820000c0170,0x170400002c2e02e0,0x80010b8080f41000,0xa170101f82000416,0x2129a40000049c0,0x2348205010844a49])) (L (p [0x90800fa,0x200040a032696400,0x18e03ec800004,0x80c9bd1000205020,0xce200040a040196,0x40000240803e8800,0x1501007d1000211,0x200ca200440a040,0x1b4400088c0803a8,0x80001601007d1000,0x20e0200ea200041c,0x401c44000814080,0x3a880010281006d1])) (L (p [0x50200fa,0x20004160f011a410,0x28101e0220800b02,0x3c05c1044e04078,0xa8200041e0203d0,0x400283c0407e0820,0x5078084249000217,0x780a8200142e0f0,0x17040008100602a0,0x80050200c05c1000,0x20613008d200003e,0x6015a41060140c0,0x2148001028640459])) (L (p [0x3233b,0x200040a061b16400,0x12a06ec800000,0x8188751000005031,0xfa2000408060416,0x400000408542c800,0x9ac1a79000205,0xc834b2000002240,0x6da40008901c0d94,0x8001070141a39000,0x102834f2000456,0x5069640008b80a0,0xd348000008241a79])) (L (p [0x1338bcb,0x20000007e17f6400,0x578082c800000,0xadc1079000001091,0xe4b2000002491496,0x400000424281c800,0x848f059000001,0x250a4b20000020e1,0x48e40000003c293c,0x8000008a54059000,0x15984cb2000002,0xbd0996400000002a,0x33c800000000f879])) Z Z) (N (L (p [0xa040181f8,0x200005a0303f0400,0x80c0407a0800501,0x8080fc1000016018,0x1f820000061803f0,0x400009c0607e0800,0x1f80c0fc1000001,0x181f82000002030,0x3d040000140607e0,0x80002080c0fc1000,0x3c0181f820000c2,0x303f04000100060,0x7e08000018c40fc1])) (L (p [0x1d0101f1,0x200042c020392400,0xb01404076480002f,0x80fc900005e010,0x1f120004c2020392,0x4030814040764800,0x1118080f4900002c,0x101f92000404180,0x3d240028083007c4,0x80000b0600fc9000,0x2270101e9200006a,0x203f240008080e5,0x8a480050101cb189])) (L (p [0x10480ce,0x20000600901f4400,0x4240338800000,0x8e406790000011c8,0xc720000022a019e,0x40000044c033c800,0x17407f1000001,0x2400ee20000001f0,0x1de40008300a031c,0x80010280c6239000,0x12880cf2000002,0x2c019e4000000120,0x3f88001028400659])) (L (p [0x585fb,0x2000414170112400,0x8142e0228800030,0x5c05d1000000058,0x5fa2000414170110,0x40002fc2e02e0800,0x10c85c0541000a19,0xb80b8200003e0f0,0x15a41060141e0214,0x82050203c0451040,0x80a0780882083008,0xf01504c028101e0,0x2c08000008100751])) (L (p [0x103198f,0x2000432060416400,0xc9fec800000,0x864a859000205031,0x8b2000000c10376,0x400000464422c800,0x8641059000000,0x27fb2000002190,0x99640000043246ac,0x8000008148459000,0x307b2000002,0xa21164000004384,0x2ac8001080181059])) (L (p [0x10292c7,0x2000002093296400,0x412563c800000,0x8ac4059000001170,0x80f200000224048e,0x800000412281c800,0x824ea59000000,0xac0f2000002301,0x1640000041c201c,0x8000008813859000,0x5b083b2000002,0x24040e4000005700,0x82c8000009f81059])) Z Z) (N (L (p [0x3a040180b0,0x2085808030110560,0x2810060260820416,0x80c054114082d018,0xb02081006310150,0x450200c6202c0803,0xc020c405c104a604,0x180a82014408030,0x170410200c0418a0,0x8a04018083181044,0xe040180a8200d408,0x30170400b09c080,0x3e080010200c0f41])) (L (p [0x20e0101e9,0x200041c0203c2400,0x8140407a4800102,0x8080ec9000205010,0x1c9200780a0203d2,0x40000780407a4800,0x48080fc900000b,0x101f92000076050,0x17240000ec0407e4,0x8000000ec05c9000,0x2a0101f92000422,0x203924008814040,0x76480000e8080fc9])) (L (p [0x11200ed,0x20000023e01dc400,0x8901c039480011f,0x38073100020e028,0xc7200000205019e,0x40008ac0a032c800,0x1170140669000001,0x2900cf2000412050,0x19c40000781203b8,0x80001582407d1000,0x2e0480fc2000002,0x9019e4000004120,0x3b880000082406f1])) (L (p [0x1d80bb,0x2000414020392400,0x2828040764800019,0x8080f490000010b0,0x1cb200002c0503b6,0x40008700407a4800,0x130080fc9000016,0xe01f92000418020,0x3d240060140407c4,0x8001048084259000,0x105884b2000424,0x2109240008142e0,0x22c80000018005d9])) (L (p [0x103080f,0x2000456060416400,0x8b80c0834800107,0x181039000006041,0xdcf200000206041e,0x400081810672c800,0x1030205e69000001,0x3170f2000002062,0xb9e400000002293c,0x8000008194a79000,0x103168f2000000,0x6265e400007c0a0,0x61d0001060181039])) (L (p [0x8f89739000,0x11222a72000000,0x91144e4000000c62,0x89c8000000391f39])) Z Z) (N (L (p [0x41c040180a0,0x2081408030150410,0x2810060260820502,0xc0441780a04018,0xa82007808030150,0x40180140602e0805,0x20200c05c1001605,0x200f82002c08030,0x170400002c0803e0,0x80390200c05c1007,0x2040180b0208f008,0x301107c02810060,0x260801d0200c05c1])) (L (p [0xb3680b9,0x2000454040112400,0x8110402a0800b0e,0x810058900021d020,0x89200043a040102,0x41028105a0204800,0x1160100449040a04,0x106012085808020,0xc1240008d4080224,0x80000581005c9042,0xc270200892081408,0x2039240008b4040,0x7a48005168080f89])) (L (p [0x350200fa,0x20000020303d4400,0x140607e8800005,0xc0fc100001c018,0x1f820000180303f0,0x400081406212c800,0x480c43d1000000,0x3a00fb208140c030,0x11840008640602a0,0x80050c80c05c1000,0x20501894e2000000,0x4e01fc4000004700,0x3a88000028e007d1])) (L (p [0x20413008b,0x2000408260112410,0xb01038022480000f,0x8100559041805020,0x83200003e040152,0x4106014080204800,0xc05810058900181d,0x200b12085818040,0x11240008b008022c,0x8205020083019000,0x23502008b2081408,0x4401124000814040,0x72c80000002c0fd9])) (L (p [0x7932f,0x200003e05078e800,0x8301e081c800102,0x3c1051000204078,0x4ca200003e0407d4,0x8106014080f09000,0xc0203c1191000001,0x312ed200041c062,0x5ca40008900c2894,0x8000030a11d39000,0x224028185400040a,0x6140e40008140c6,0x52c800102818ac69])) Z Z Z) (N (L (p [0x40a0401808c,0x20000020303d8400,0x140607f0820502,0xc0449001204018,0xb820000160401f2,0x40150100602e0821,0x10200c0441440a04,0x180982088c08030,0x15040160100602e0,0x80000080c0f49000,0x50181f92000022,0x303f0400008c060,0x7e0820e0200c0541])) (L (p [0x2050101cd,0x20004be040152412,0xf838080284800102,0x2d40541041c05020,0x81200040a040112,0x40008c00a0224800,0x2808b3c9000209,0x200892082c0a040,0x112400f02c0802a4,0x8000029b405c9000,0x300580b92000416,0x40152400082c080,0x2648001058100449])) (L (p [0xb0200fa,0x2081014030110450,0x2028060260803302,0xc054100001d020,0xfa200003a0401e4,0x4000858080328801,0x60281006d104081c,0x180a8200104c030,0x17041060100602a0,0x98050200c0581002,0xc0c0200f82000408,0x30c544002810061,0x8c88001138100751])) (L (p [0x41c05020083,0x200040a040116400,0x8c00a022c822e02,0x8100449000209020,0x8b2000416040116,0x4107010140204801,0xe02028044900024a,0x500892000408120,0x11240008a808022c,0x80010211c0449000,0x21d02008b200043a,0x401064000810140,0x2248205020b40419])) (L (p [0x12504cb,0x200041c040986400,0x1026ae2c80000f,0x102659000001020,0x4cb2000002135416,0x4000004086a2c800,0x810ae59000001,0x21ccb20004082d0,0x4064000004085a2c,0x8000000109959000,0x1f0281034000418,0x404064000004086,0x62c8001021101059])) Z Z Z) (N (L (p [0x22a01808d,0x20000161d01ea400,0x87406023480010e,0x80c0429040a03188,0x85200047831011a,0x4000944060234800,0x11600c0469000009,0x180bc2081406020,0xc0a40008d4060234,0x80000002c07e9040,0xa03268089200018e,0x30172400480c9a0,0x2e080000580c9bc9])) (L (p [0x230048089,0x2000012022cf2400,0x8ac160224800104,0x82c046900020b070,0x852000416920112,0x400002d2602e4800,0x105ac4046900000b,0x5f00b9200058c1d0,0x10a400082c3a0214,0x8000008240469000,0x162808d2000002,0xc4011a4000004160,0x2348001058100469])) (L (p [0x20503008d,0x20000020b019e400,0x848060230800000,0x87406790000010e8,0xc7200044c03011a,0x40001740602f0800,0x12400c056100001f,0x180ad208300a030,0x10a400081406181c,0x8000008d40679040,0xa100180892002420,0x30170400002c200,0x3e482050200c0451])) (L (p [0x20c048085,0x20004180b010a400,0x83054021480000b,0x7c046900020c0e8,0x85200000209011e,0x400082404181c800,0x1048400459000210,0x900892000420260,0x1124000824200224,0x8001058400449040,0xa100106012000448,0x401524112038080,0x284800e021140509])) (L (p [0x205020a03,0x2000002053a96400,0x81408562c800000,0x8104059000001180,0x20b200045c040416,0x400083808080c800,0x2020ee59000001,0x2020b2000002083,0x9164000810102f2c,0x8000001c85fd9000,0x102170b2000408,0xa14064000004147,0x82c8000008105259])) Z Z Z) (N (L (p [0x20901808d,0x2000412030158400,0x824060270800104,0x80c0461006009018,0xb8200041605019a,0x40000781603b4800,0x1582c07c9000009,0x580fc2000416030,0x11a40000041603b4,0x80000082c06e9000,0x10580cd2000016,0x9201f240008e4060,0x23480011c80c0429])) (L (p [0x41300fa,0x20004180401d4400,0x60140803c8800102,0xc6351000a04018,0xc7220004a60401d4,0x40001440803e8800,0x1021100741000a04,0x2200f82000002030,0xbd440000140617e8,0x8001028180671000,0x10c80ea200000a,0x1901f440008ac120,0x2248001048380429])) (L (p [0x219190089,0x200040a190112400,0x2c3202e480010c,0x8083149000a19010,0x6312081408060112,0x4000810640224820,0x5030084249000074,0x300b920000024e0,0x11e4000005720234,0x80000f8084b69041,0x8050109452000018,0x4e016a4000814700,0x22c80011c0280449])) (L (p [0x224028085,0x2000456090116400,0x8b8120234800104,0x8380439000230048,0x8b200000283011a,0x4000924240224800,0x107048042900001e,0x9008d2000494120,0x1124000004ba023c,0x8000009740469000,0x21624008d200003e,0x5010e4000830120,0x21c80000f8140429])) (L (p [0x1090d8b,0x2000002261b16400,0x40a432c800000,0x2487d1000001051,0xcb20000001221f4,0x40000043843ac800,0x810975900020e,0x212e32000448041,0x4464000010508e8c,0x8000008a13d19000,0x2041422e32000008,0x4514464000038086,0x88c800112014081a])) Z Z Z) (N (L (p [0x4e010879,0x200040a380112400,0x2c7002e4800000,0x8080f49000005010,0x1f9200047c030158,0x4000004be03b4823,0xe0700c052100025f,0x700e5208380a030,0x10a4000814060234,0x822b0280c0449000,0x25201808d208240a,0x30118400f024060,0x2b0802b0480c05c1])) (L (p [0x2050200ca,0x200780a0401d4400,0x780803a8800018,0x1407d1005c05020,0xf820000a40401f4,0x4000810140328800,0x50202806d1000033,0x200ea2000072040,0x1f440000e40803c8,0x80011e0100651007,0x8050200da2000408,0x2d01d440028105a0,0x3c88001020700751])) (L (p [0x219050089,0x20004321c0152410,0x28400c0224820e02,0x8180429045605030,0x89200041206011a,0x400082c0c0234800,0x1150180469000001,0x9008d200043a060,0x11a40008740c0214,0x8001031ac0469000,0x22c03008d208140c,0x20c0a40008d40c0,0x23482050c8180449])) (L (p [0x14b034f,0x20000022a069e400,0x5800d3c800000,0x8981a790000000f8,0x36f200041805068e,0x4000004580d3c800,0xb081a79000205,0x8034b200040a040,0x69640008141a7a2c,0x8000003481bd9000,0x20501834e2000000,0x9601fc40008907c0,0x29480000718c0529])) (L (p [0x29307,0x20000001f048e800,0x418201c800000,0x7c1039000001061,0x5c7200000001101e,0x400000420202c800,0x51859000000,0x33bb2000002102,0xe16400000000cdec,0x8000008405259000,0x1081a8b2000002,0x102d164000004123,0x62c8000000052a59])) Z Z Z))
def p10u2d6 := pageBank E 6 243 55 (N (N (L (p [0xa031881f,0x200000783103f04,0x94c0607a0800,0x2880c0fc100002,0x303962820001406,0x72c60400009bc06,0x7a0800004380c0f,0xc100000613780f82,0x81406170110400,0x1800602e080000,0x580c2fc10040a03,0x1089482008147003,0x110400000040607,0xa0800000280c0fc1])) (L (p [0x45c050200c,0x8200004a40401944,0x8e4080328800,0x11c81006110040a,0x41680c220000408,0x2601944000007c08,0x3a88020c0281006,0x110040a04018c422,0x4a2040194401,0x281088032080001,0x280c2e510000000,0x3000fa2000040a19,0x194400008240459,0x248000105a4c0449])) Z Z Z Z Z Z) (N (L (p [0x2050181c,0x82000780a0303d04,0x780607a0800,0x2900c0fc100000,0x3b0280f820000076,0x303f04000000076,0x3e0800001c80c0f,0xc100000390181f02,0x478030390400,0x1e01406076080000,0x2f00c0fc1000005e,0x181f0200004c203,0x390400308140607,0x6080001018c40f41])) (L (p [0x18050181f,0x200814320301104,0x814700328800,0x1120f8072100002,0x240280c520000412,0xe018c400008c012,0x328800000f81406,0x3900002090200ca2,0x454040194400,0x8b008032880001,0x120100741004480e,0x200e02008380a04,0x184400008140803,0x2880001180140651])) Z Z Z Z Z Z) (N (L (p [0xa2d0181f,0x200814060203904,0x2c0607e0800,0x1d80c05c100000,0x1d0181f82000003a,0x303e04000085806,0x720800160280c0e,0xc100002030c01e82,0x14061803e0400,0x89c0607a080000,0x1a80c0fc1000020e,0x181e82000041c03,0x3c0400008140607,0xa0800010280c0ec1])) (L (p [0x20b0200c,0xa2000043a0401944,0x874080308802,0x41300c04410003e,0x40180a830601408,0x301004010281006,0x1808800011a81006,0x5100002050181ca2,0x3b01f4400,0x82806072080005,0x500c0ec10000033,0x181e82000043803,0x3d0400000980607,0xe0800010600c0f41])) Z Z Z Z Z Z) (N (L (p [0x416050200c,0x8200078160401d04,0x14da03e0802,0xb0200c044100002,0xb0200e82008e408,0x301104011c81006,0x2008021d0200c04,0x410043a040180803,0x28105a030100605,0x200c62020080251,0x200c04418140803,0x106002008d40803,0x110401028100607,0x20800011680c0f41])) (L (p [0x17011db,0xa000000020b0b944,0xafc2e0220802,0x50c85c04410003e,0x507808520007c08,0xf015060c028101e,0x2008020b0203c04,0x410040a0f0101c82,0x8142e0f0110400,0xf8140c021480001,0x586404490040a19,0x1060120007c0a02,0x128a400008309c02,0x148001f0280c0429])) Z Z Z Z Z Z) (N (L (p [0x4540401808,0x82008b0080301104,0x814060724800,0x480c0fc100000,0x2a0181f820000422,0x303904000881406,0x760800011180c0f,0x41000002c0181f82,0x4be0401d0401,0x2f838080380c1c05,0x200c04010040a04,0x180882008c00a03,0x110400000140659,0xe0802520200c0441])) (L (p [0x1f04808,0x52000003e0b010a4,0x112014080204800,0x1f0281004190003e,0x502008120083016,0x401024000b07c08,0x2248020c0e81004,0x900000010581cb2,0x21d76000,0x89804072480000,0xf8080f490041805,0x101c12000000002,0x3b76000000041617,0x2c800013005c0451])) Z Z Z Z Z Z) (N (L (p [0x2600b808,0x8200004161701104,0x10285c040720800,0x1d85c05c100002,0x4e01084920000416,0x3801124000081404,0x724802090700c04,0x2100460090180882,0x12032cf0400,0x82416033080001,0x58380629000000b,0x4980f8200004161d,0x18a400008140607,0x30802090200c0441])) (L (p [0x1f07820,0x7200000080f26544,0xf814080f09002,0xc0203c101100000,0x6488a262000040a,0x6258a400008900c,0x8148000000018f8,0x7900000050313072,0x3e06040e400,0x8140c432880001,0x120141a29000001f,0x28347200000000d,0x64f6000008901202,0x14800000f8240439])) Z Z Z Z Z Z) (N (L (p [0x5010eb,0x9000004760203924,0x80e3ae4000,0x8ec054900000,0x10eb900000454,0x203924000087404,0x724800010e8080e,0x9000025e0101c92,0x4bc020382400,0x8b004072480205,0x10600e090000235,0x101c92008140407,0x2c0240000a1c0407,0x24800010585c0449])) (L (p [0x55083,0xb000000027e17964,0x124c1c800,0x7c403900000,0x81f0b20000008,0x91144440000005a2,0x288c8000000a7917,0x1900002050212c32,0x448040406400,0xee722c80000,0x9c85e590000000,0x21f0b2000000a04,0x26064000007c0808,0xc800000283c9839])) Z Z Z Z Z Z) (N (L (p [0x20b5f008,0x92000040a022c924,0x814da0224800,0x11802c044900416,0xe02008120000416,0x6d01124010587408,0x204800010581004,0x490040a2d0101c12,0x2880152400,0xa201c02848020e,0x28080e090000209,0x101c92000041602,0x392400008ec0a02,0x24800000f0ec0549])) (L (p [0x209,0x258e400000044820,0x1c8000000ad84059])) Z Z Z Z Z Z))
def p10u2d7 := pageBank E 5 56 50 (N (L (p [0x47605,0x19040000f0ec074,0x100000a031d70000,0x11d80c0e41000006,0x71d700000008ec0,0x741000000031d700,0x11c80c0e410004,0x7203038040012f00,0xc0e410004bc03038,0x4205018c40e0100,0x4a2030390420501,0x81cb00100050e030,0x39040010280c0e41])) (L (p [0x41203,0x39040011500c0e4,0x1000458030390400,0x10280cb24100040a,0x6d019042051680c0,0xe010004160303904,0x180875c00004,0x3a03039040010e80,0xc0e0108140618038,0x40011a80c0e4100,0x28801d0400144,0x38070108380a030,0x38040012900c0e41])) (L (p [0xf8140803,0x10040000000c75d,0x44c030390400,0xf80c0f4108300a,0x303804001120240,0x62108900a0401804,0x1f0281006110000,0x33b7400010280,0x8744800003c021d5,0x200010101c744800,0x2021d5200011d,0x85c044100002e021,0xd7000010480cb241])) (L (p [0x2aa101600050203,0xc9811007c080f040,0x4401f05810040900,0x7c0a02038240010b,0x808ec50f814080f0,0x10040000f9380429])) Z Z Z Z)
def p10u2d8 := pageBank E 4 6 41 (L (p [0x3e050181c0210b,0x80874400814063a2,0x3c031d5002030,0x38e88000080c7540]))
namespace Cp9u3d8
def R := chunk B p9u3d8 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d8 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0x1a3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d8
namespace Cp9u3d7
def R := chunk B p9u3d7 p9u3d8 1 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe Cp9u3d8.safe ok
theorem a0 : R 0 7 (p [0x3cce67a3,0xf3300e01c038b7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk B p9u3d6 p9u3d7 7 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem a0 : Q 0 [0xb83003c,0x1e0c4807c401c6f,0x820e0410602090e0] := by decide +kernel
theorem a1 : Q 8 [0x34607c,0xba04e03c13827f1,0x807437c0f81fa9a0,0x2f3309e4302fa80f] := by decide +kernel
theorem a2 : Q 16 [0x5a306e03,0xc1b83700f538d805,0xf017c80be52db6db] := by decide +kernel
theorem a3 : Q 24 [0xfccc13c6c46,0xd46c178809c0f837] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk B p9u3d5 p9u3d6 32 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem a0 : Q 0 [0x82,0x2bf1266bcd785,0x28140416da81058,0x107249b6db4db000] := by decide +kernel
theorem a1 : Q 8 [0x12700201,0xf020828115200e0c,0x80010449a0000020,0x930932ce12712] := by decide +kernel
theorem a2 : Q 16 [0x2,0x5029018808105a0,0x31012032452404ff,0xace480cd203a0926,0x8d1ff4db56b72e7f,0xcb396700e024c007] := by decide +kernel
theorem a3 : Q 24 [0x130407a21,0x8280780f21826000,0xc249249249249004,0x1024c0000086102c,0xc6a0038030430a58] := by decide +kernel
theorem a4 : Q 32 [0x209c10,0x41008209c1f1cd89,0xdb01f58ddb03b602,0xeb1bb6c4e58dd80f,0xec0e58dd80be0410,0x40f99f001008380b,0xc049041041002586] := by decide +kernel
theorem a5 : Q 40 [0x17d2f18576df8d,0x209e236023917218,0x4f04e59c0384fc81,0xf820c08f20245c10,0x3e03c860ea083708,0xf29667c8b90c1ff2,0xbe406e0be030180,0xc06030924924134d] := by decide +kernel
theorem a6 : Q 48 [0x8dfec3fd8f0be5,0x7d661fc78c2ba514,0x483bc09e046c238f,0xd84c3bacfd437877,0xc0fd0219c10df810,0x41110208370de0c0,0x5e19d4482f804e02] := by decide +kernel
theorem a7 : Q 56 [0x4902824,0xe08f11e21d2491a9,0x2491af011af0924d,0x24d0874108948db0,0x4084503f831b600] := by decide +kernel
theorem a8 : Q 64 [0x1209f12f0180c06,0x3018492493b13b6,0x8b038dd84cd6c4ed,0xa6364d80081db4c6,0xc9a406606410860a] := by decide +kernel
theorem a9 : Q 72 [0x17f9,0x3e315e08b7c0c80,0x820dc102dc190178,0xaf012693029d2702,0x4c36c114e0820114,0x1044f8a70636c097] := by decide +kernel
theorem a10 : Q 80 [0x8143,0x3d06f16f0638cf90,0x638670ae2bd2510c,0x649b621d217edb0,0x2d64317e2dc539ff] := by decide +kernel
theorem a11 : Q 88 [0x41,0x4a4c0048b5984c6,0x78e72ce39c02db40,0xa1be83f8bf831cd3,0x84584c6f8d7d751b,0xf90208d704104104,0x4f80451ae0b6c4b8] := by decide +kernel
theorem a12 : Q 96 [0x2,0x20220320280223e0,0x82493348180a8a03,0x22408281998ef907,0x78eff9a0502936d0,0x8f09202a090e7893] := by decide +kernel
theorem a13 : Q 104 [0x41c0,0x8208c0a0091f758f,0x7d437ea3df54c33c,0x99a1dfb13b2db6c0,0x480c914062ce49a3] := by decide +kernel
theorem a14 : R 112 3 (p [0x22c263fc3facd,0x6608381041408f71,0xfe90208c71fe0857]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 115 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x11a92,0x4a286c29246c50d3,0x523643242805e459,0xa0409d4804e10420,0x42028135007a48d4,0x925143614928a1a9,0x296432428990d541,0x1f5200fc0104021,0x81409ab241062741,0xf0174bfe9ea00e02,0xf094b30c03d2c000,0x39206149030ca8da,0x4cb6007180208008] := by decide +kernel
theorem a1 : Q 8 [0x64011c9c8,0x6150d96354086c08,0xe3020a4800000020,0x3f015006e003f,0x70150974c0bc0007,0xe00000002a020104,0xdc00003f79d3cd,0x8540002000015080,0x3013200a2a2500,0x1e400bf6430a86cb,0x1a06d80bc6073682] := by decide +kernel
theorem a2 : Q 16 [0x10,0x41dc1bc1c0e07038,0x1c0e0702e82ebaeb,0xb8478479911aaf66,0x590080678b307ff0,0x108de0ae2003823c,0x670408041013d00,0x7ee02a1,0x17c0544089240,0xbe000800000310,0x8040402202440401,0x9301850260542409,0x324a7000af812a8c,0x6c7fe06176cb000,0xae300413c061a038] := by decide +kernel
theorem a3 : Q 24 [0x4fa26683361268,0x23c5ac8612fa82be,0xa10e938d0f6b00f2,0x1bbb82783f84bc25,0x24bacc3c90211fb0,0x20a075af24ba4bb1,0x7e3ffc7ff81dc23c,0x191ffed6c5e92e80,0xe80e0df80087240c,0x2e030ca8d81de498,0x21c60082003f806f] := by decide +kernel
theorem a4 : Q 32 [0x20825a04,0xb40dc09cd600f920,0xbf35052881c94409,0x2a0214f343302493,0x10082950410b792,0x5bc0104021a204d,0x5120124a449047c0,0xdc09c0af87fe7fe7,0xef35902bc0041884,0x6952452480c2925,0xd86a49348b404360,0x84c13ff24fdc10a7,0x759029e002280d2,0xa2d240615a090245,0x84c27d2fd1bd1bf5] := by decide +kernel
theorem a5 : Q 40 [0x18,0x8835c1219e34599,0x22c363b6ab0c74d,0x81dc35c2c202018c,0x31c806f0033c0480,0x188000c70086c006,0x382451b0006c768a,0x60c7181036602410,0x4925127037009e04,0xe6a0ce07f3505288,0x1c0a5102815010af,0x9a198109f0978b30,0x414a82085fc902fc,0x2084084881354480] := by decide +kernel
theorem a6 : Q 48 [0x820,0x904c2482c500a20f,0xf403dd0403fc261d,0x40c0875d75d75d7,0x43bd3a6e75d75d74,0x86b2483dd00f7218,0x7410302e875d75d4,0xe9aeba1deee75d75,0xd402002154342085,0x41ce825980850d75,0xd0031e043873820,0x4020801fc0a00012,0xa004001400cf4,0x6a0037d0a2a2400d,0xf000400000188486] := by decide +kernel
theorem a7 : Q 56 [0x2492,0x512c654928a22449,0xd45091178a584ed8,0x4bd33c0c30d89127,0x73bb087ac6edb6c,0x4a44ba9128935124,0x88f930942824924a,0x58949126a2491172,0x612093b611f43700,0xc362445c1ceac6e,0xc21fb6db01400051,0x404000a801000001,0xa34202a242a00002,0xb8a80008d080020e,0x99099880a890041c,0x4904a50824c8c86] := by decide +kernel
theorem a8 : Q 64 [0x127021b9d7f4c,0x87db04f07f4986da,0x1b9d78bb90fb6c3e,0x98b7a25215fc86c0,0x8b38208045041157,0xc75f847c3dc8784f,0xf1ffe0771670636c,0xa7a1b9d790c57c4,0xdd01c1be415714f8,0xc06030180c24924,0x910f437119d78779,0xc47c88c51c1044f,0xc4dc1c0e070381c0,0xe0702ebaebb9dc23,0xc2e11e11a9524945,0x251da49452544897,0xa8a1223f100e2107] := by decide +kernel
theorem a9 : Q 72 [0x6fc02db4cffd,0x8db84c5fcfdd8690,0xd78092414942890c,0xfa8c815f4300469c,0x1041041157008bbf,0x784bc3fc27959f6b,0x865c69c16d8a784c,0xffd84c67d59f918f,0x4119718f070381c,0xe070381c0baee75,0xd7708f0ba1676118,0x8c51d32928a2430e,0x926626624a28a613,0xf428b19c90c3a492,0x493312505fe04a89,0xb808049a4c0b39d7,0x90c5bfb60afd3087] := by decide +kernel
theorem a10 : Q 80 [0x1921df2,0x52c6e481041db435,0x6c3beb20521d7050,0x104935fb439e,0x826bb600fc39f548,0x73c20808828a1a3a,0x6020124054121bf8,0x9389df071e407ced,0x81bab3a59c838e10,0x404420db8284145d,0xd0011a924a286c29,0x252150d3521af90a,0x90a82df10a0a5404,0xdf8d38b3afda09,0xa1af430e0fdc35f5] := by decide +kernel
theorem a11 : Q 88 [0x26b209021ac9,0x22074081c861d040,0xc0ba1d75d75d763a,0x6bba475d75d89449,0x436030a50d83ff14,0x1ef4879e242823be,0xa4360ffa40a48140,0x75e0fba43de92492,0x35240a50d4966c0c,0x90f3a24d5b240c99,0xa0ed879d64b3608] := by decide +kernel
theorem a12 : Q 96 [0x12912ea44928,0x9651249138208249,0x3094a921001343a2,0x1f0962522512ca24,0x921704104984ed88,0x9c87c00481b1242e,0xe77698dda4db640,0x24801100100c9519,0x1000c02504a824a3,0x5249450d8524a286,0xa4a59083e4281261,0xaa82959083e00228,0xd2a2d0185482409,0xa99206275a4081e4] := by decide +kernel
theorem a13 : Q 104 [0x1338c0,0x10097c95c1238209,0x279238381c0e0703,0x81c0e05d05d75d77,0x622355ec231191fe,0x2520612ea40c2494,0x4ca49246f0952924,0xc950249244e48248,0x241e10210113445e,0x910fc48198948184,0xa265249e612a5261,0x2092490b92093b62,0x3722f048186c4f20,0xe7768b6071bb6c4a,0x44ba912913292483,0x986a0492494b129,0x244ca4920c901249] := by decide +kernel
theorem a14 : Q 112 [0x29f44,0xac8601260a1ed643,0x28f1df267d401d27,0x343daca5c863ae4,0xbeeee51e89489ff0,0xbba181287c0820a0,0x454b5af11390390f,0x13be24fc92e50e0c,0x8087ed64327f26f2,0x4749704127726f07,0x381c0e070381c0b,0xaebaee77430ec231,0x18a3e11e57004ce0,0x6176006146c49fa6] := by decide +kernel
theorem a15 : Q 120 [0x60865fb413,0x454e041c1fb93a82,0x5bf81041050808b9,0x1788ddd613c59fb5,0xda96f83e3045e8b0,0x996b963f3c820967,0x9638381c0e070381,0xc0e073aebaebbb08,0xc4647fb622355e48,0x1857e892a75819a1,0x4819933a6c32e0ec,0x4ee86061c57ea640,0xa0412b7050c7937c,0x2af48a9d48924ca4,0x94502c701852c277,0x84ca7c79c0bd1bf5] := by decide +kernel
theorem a16 : Q 128 [0xa000,0x2f7a5ab5a59a21,0xa1ef460eb346f48c,0x1c04020284050024,0x5df095e251405286,0xc06151250d2e780c,0x281453f011c74094,0x7a921a00000432fd,0xa09aeda2ff00be4e,0xa917fa0104020a28,0x68c060202f705be0,0xa1d16132e72bf3ff,0x2f740c4d16c30995,0xb977a03973a84a05,0x16be436e09ff42af] := by decide +kernel
theorem a17 : Q 136 [0x32784a056ef1,0x8be88c7c9d163620,0x545b6d818618fac0,0xc80c31726425d909,0xc4c3490618082492,0x492200144ca49332,0xc0624a42a28a14d6,0x262562cb10041024,0xd1661e131ff06730,0xf40a06240a5e21f7] := by decide +kernel
theorem a18 : Q 144 [0x29125245013b7,0x4cfc1758fff6c1d,0x66a08267e2288111,0x324050041860fbc,0x86480c0603094e48,0x4180c06167193830,0xd04cde68ce8c8308,0x3219b88a21229bb4,0xa03243628a251404,0xedc1758265e4f6c1,0xd66a08265e0a5144,0xa206489020830c90,0xc90180c25306480c,0x6180cc4830e20c3,0x7467464184140fbc,0xefcc9cc7c79d2ff5] := by decide +kernel
theorem a19 : Q 152 [0x9ac144814,0xc0702b028106320,0x820c041808208208,0x209a7c4818a1a3a3,0x5249450d85248d8a,0x1a6a46c869f21409,0xa3c59a052b21a780,0xc88406952452030,0xa8c3521a3a266833,0x600000022d587580,0x9809809cd400045a,0xb0eb013013013075] := by decide +kernel
theorem a20 : Q 160 [0x1040,0x38e8083a6001102b,0x26ae0a40ed8d7c,0xd5c1209036279073,0xb96db6db13112ec4,0x4924c26180a88924,0x926130d000914589,0x88926130c0544492,0x4c8a488491407560,0x84c17584c26084e6,0xb203109220756084,0xc17584c26084e6aa,0x6ac2677e130984f5] := by decide +kernel
theorem a21 : Q 168 [0x4137f05,0x20620714e0301046,0x41401061041377d,0x8104020e3b7c6bee,0xb75ed70cbed4ddc1,0x86ae76e7ae6dfc8c,0x7f2a6ad167de8b4e,0xf45eb268d1613327,0x36729f09fd524584,0xcd9cc7c0bd1bf536,0x744cdbb88c5c1298,0x381c0e0714d17f03,0x81c0e29838a64e24,0xd7f14c1ccb3b14f6] := by decide +kernel
theorem a22 : Q 176 [0x92406292,0x3ab043609dba2ff,0x6086e6b203245018,0x72f010d821304e3c,0xb9c6bc10af9a9cba,0x89a2c2670e36ec36,0x18209208301076af,0x1dbbbfbc1bc1b075,0x9019819040436084,0xc137f2441c10a707,0x59203143770013b7,0x5d609c795f8c382,0x7ff3504138f03020,0xa00e29c04105026d,0xe70f120410418412,0xaf0410748063b7ce,0xb24a9f1bfe3ff075] := by decide +kernel
theorem a23 : R 184 5 (p [0x289,0x49249010d83ab04e,0xdd17fb0437358140,0xa40620010d821304,0xcfcc3c73c10279aa,0x82491cbad1c96b8,0x43866f071d66b34b,0x35242625203ab04e,0xdc10dbbfb0437358,0x105a03100086c109,0x8265e497f8203f35]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 189 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0xa00,0x100001500050a84,0x6a00546a01f4686c,0xd66f340fcd70f6bf,0xe9ebaa469a07e90a,0x2a49952150d350a9,0x24a286c22b42a491,0xb1434d48d90c86c2,0x4b4280bc8c342820,0x6e950a8000400002,0xa10000602a9984c4,0x6c6436cb37b2e1e3,0x3e9b205faea91a68,0x17a352490a2c50d3,0x524928a1b08ad0a9,0x2514350a94b2190d,0x8496852643550409,0xd2a8d49252249450,0xd495321911321aa1,0xdc2cdf0b87b5ff4,0xc47ab2bbc800f924,0xa24d086d90c2e04c,0x3b937b75b3792e1e,0x4f4c9d4900f01f58,0x2082803dc3bb378,0xbb77f4f9007d803,0xc01f1389c4ab8527,0x1389c4e255c29389,0xc8a28aa88a8e249b,0x4956d5f724526d26,0xd269a4926d949b6d] := by decide +kernel
theorem a1 : Q 8 [0x20114,0x40451010b6940614,0x42da31406141181,0x552548146436435e,0xc11e10f89c4e255c,0x29389c4e2712ae14,0x9c4e251455445451,0x249b6d657255245b,0x7d26d249b6d265b4,0x9240603d81fc1df1,0x389c4e24dc29389c,0x4e27126e149c8a24,0xa249a88a4936924d,0xa49b692c9949a406,0x493280c9b6d00300,0x140a1502a001bc0,0x50280fd0ab8c15,0xc0a800c0028142a0,0x5400a006036470a8,0xd7dc00d4a14a4f4,0xc904f003001bc000,0xa02a000000c0000,0x100310050019c05,0x40c502f80191c054,0x25d3047002aa82b8,0x54000502a6400000,0x1502abea00001502,0xa0000c2a054c8028,0xa894680180a80000,0x1502a000000540a8,0x502a64005b0a8,0x153200a2a451a0a6,0xf604f047c4e27138,0x9370a4e271389c49,0xb8527128a28926a2,0x2924da4da4926da4,0xb2406480c9b49b6d] := by decide +kernel
theorem a2 : Q 16 [0x6403dc9c8934,0x21b60df430a36c4d,0xac9bdbac864ea484,0x793a9219e1eeb004,0x10ef4035c1eed643,0xe7e421f90c70410,0xdf0d7070381c0e07,0x381c0ba0baebaee,0x11e11e3708db9f27,0x6dadb9e1fed657b5,0x95ed0bfd833c31f1,0x389c4ab85271389c,0x4e255c29389c8a28,0xaa88a4a2493692ad,0xabee48a4936da17e,0x4d34934936920251,0x302dc3a14e12265,0x8e84ba0613480944,0xc00901a24964f84,0xd2482494e1200649,0x2d7e49211e480182,0x4d249201e4920fe0,0x93485b8521201c32,0xaf9816186578086,0xa70871001c1de001,0x4e000140000c0000,0xc00c8e02a,0x10028013e02a000e,0x44922409780201a,0x520cd01149620228,0x8080326280c28130,0x2a800d204990d929] := by decide +kernel
theorem a3 : Q 24 [0x2427e8048001,0x499d064b489c0dc,0x9ce60139213f390,0x411370404a205251,0x38471288184a808,0x87cd0c0714e02493,0x100834829504112,0xf061a8d492522494,0x50d49532531024c3,0x541458437090e1d4,0x25c15c47ab2bb4ca,0x4a289093a4a08ba9,0x4a4a28b2661a6e0d,0xf5486e95dbac274b,0x27b27b23d3aa424e,0x948924ca49236031,0x24835e1ee06e04e0,0x8fc6576576479cc8,0x22f12514662d1466,0x2d103130436084c1,0x6572591c110f079c,0x83824504920059,0x9db6d0945937b758,0x4c970f25afc96bf2,0x7510718108147b45,0x84c3fdbbda9da9f9] := by decide +kernel
theorem a4 : Q 32 [0x90cfa410a1,0x208549294040042a,0x868493210a933065,0xd434261808517750,0xd0057e0638028a31,0xe0500008d4280001,0x40a2fa02400140a0,0x2005028be802de8d,0x415030e851513b0b,0xf8bbe27122dfb127,0x136e649c4e2407b1,0x27134e651c896d12,0xd928a29b44d64da4,0x80ed9d936dbc9329,0x3680e764da4d24db,0x685fec2ce2bf89c4,0x8b85271389c4e245,0xc29389c4e445c292,0x8a289229203b6764,0x936936924d329349,0x36c0108021010a0a,0xba04d502824e8135,0x41070f74086c1098,0x229e0ea16e0de90a,0xb80800024684924a,0x77c3dc0dc037813,0x9c857833ce410453,0xc0c9026cd0a0504a,0x20708e029440a054,0x447e686038a7010,0xff0e78c380834829,0x5041147061a08080,0x202048220222eb33,0x124982413f409b3,0x6f04f6ae853e137] := by decide +kernel
theorem a5 : Q 40 [0x124923ded0e0041,0xc689341209489747,0x9f244a289351248e,0xf924924c34942824,0x9249248028a3ae05,0x5550a8151a000,0x2aad8c0a0200054,0xa02015028003468,0x528151202aa8e785,0x400023594cc14000,0x46b22b02a80008d,0x2a000e3a3592581,0x53314a0544a350a9,0x2514350a8d348685,0x492362361a8537d4,0x2a150a8d90a3521b,0xf90a86a160d7c350,0xb0d4aa437e826854,0x928a1ad628542a49,0x452558a35a150a8d,0x71368d688dba86b4,0x3888d3c9516e1ad,0x16c6bc8612470091,0x380489a9134228a2,0x91352288d3a24928,0xc35142828928a288,0x28000140a020000,0x5028080015542a0,0x54680a81402da344,0xa40a9152a490a858,0xa1a85433e92428cc,0x63d0b14b0d42cbea,0x48542c50d42a150b,0x2fb0917f86d24b42,0x92032459c9a490cf] := by decide +kernel
theorem a6 : Q 48 [0x2093,0x79338381c0e07038,0x1c0e073aebaebbb0,0x8c4642fb6223558f,0xbb8fdbfb1b709daf,0x6f6f3692fb2c92b9,0x27b32b36b34b32b3,0x2b34b34b329ad366,0xba4d74da41f2fbed,0x373b70048e061760,0x6146c44fa6257fc,0x91ef1af2193db242,0x3c9e99219e48e300,0x4023f237043ed0eb,0xfe4322fed843f4c3,0x1c10489c87c1c0e0,0x70381c0e0702e82e,0xbaebbb111aaf6118,0x8c85f0efb43db39e,0x34e43b483ed657b4,0x2fcd159a69ac9b09,0xb08af1669ac9b09b,0x8acd646640f0d6c,0xd84d1d8f7c268ebc,0x2c8e79a69a6b26c2,0x69be8acd35936136,0x1359198ffc35b361,0x34763cf08ce111a9,0x54b2903a71f42a15,0xa8552c71a952492,0x8a4a3b1ff58a4945,0x2545b247dd49500e,0x123bf2540392a1c7] := by decide +kernel
theorem a7 : Q 56 [0x6c,0x59e58f89371a4e27,0x1389c49b8d271389,0xc89b8d2514512712,0x53a49a49b4df4929,0x936924da4da4ec57,0xe56f89c4b38d2713,0x89c4e259c69389c8,0xa28b289a4a24e24a,0x65324a64da493693,0x6c24b25926d26d02,0x8000400011a00140,0x2af48a7c02874684,0x48e6aff9a4334a3c,0xded837f4c67f500a,0xbc00000005500822,0x3f4e3ebf68a9d04d,0x76c0338cbf2914f8,0x80405080a00489f,0xe11bc79f8e7f0a5e,0x533ced82fbdba61a,0x469a51e90a2a491b,0x11b0d350a924a286,0xc22b42a49485434d,0x489de42a1b092d0b,0x8be4a850694a8c4,0x200a1c0006286,0x20008626f0b113cb,0xfb9481c6fc27292b,0x80d91c5ff500a1c0,0x310800a8089f,0xc99c87d38fafda09,0xa277449e191c5df9] := by decide +kernel
theorem a8 : Q 64 [0x2469,0xa62e8d492428b143,0x4d4924a286c22b42,0xa49450d42a52c861,0xf0d84968504986aa,0xd2958128a290861,0x43548a1b1494050d,0x50d12030a86a50d3,0x780c2a245ff21a9,0xa097bc521b21a60,0xe13090311c0240c2,0x7221226b489ac220,0xa32388a6d1489ad1,0x4589e224a28d68a3,0xd68a2d828a25de4,0xa28829b4414d97f8,0x4c248e0122700913,0x5014228a29226b45,0x124906230d250a0a,0x24a28a25ee430923,0x80489c0228a45948,0x9a114522ca4512ef,0x249041051451461a,0x8a54945009200248,0x8b7244a320045b,0x8915191226d01422,0xa4a12a0a32990d86,0x8301861a0c85cf21,0xa3bedc34194830c3,0x69258321b0d06030,0xc34184ca4967830c,0x94df49299257e4c9,0x41a6125830c85cf2,0x286a9143649294a2,0x4a1b0185286c9082,0x5bf018542d705465,0x163c48504add486c] := by decide +kernel
theorem a9 : Q 72 [0x3638,0x737fc4e245c29389,0xc4e27122e149c4e2,0x7222a22928a28922,0xdbe922924db69bb9,0x36924d36c1dc921b,0xd06030c3411dc8e,0x486c34180c30d047,0x721b0d1d8ac174db,0xc184475b86831d19,0xba69e08ee115c35d,0x11ba67e0c31f0610,0x477098bc822a9440,0xa4a1b018502840aa,0x86c0a8c9c0aa9934,0x12869b3c06149e7e,0x4350266ea486c924,0x361a0c06186c9477,0x24361a0c06186832,0x1b0d1d8ac174d7c1,0x84475b86831d19ba,0x68e0c3076e88dd32,0xf05d061047649249,0xb79b38013b134006,0x90438e134a40c25,0xd35fc9030944944c,0xa4926af092495292,0x4c949568249264e4,0x9248349209879249,0x269ef3e004e9a80a,0x904a44ba68f9225,0x148994924924184c,0x3494282492492492,0x49267e66e007420e,0x3449a0948974cbf2,0x44a24a259449264e,0x4920820924924c34,0x94a924a463e80403,0x92251900483b4801,0x1200201c44a8c880,0x680a09525095049] := by decide +kernel
theorem a10 : Q 80 [0x1ff8090,0x3100018e010ca26,0xbf68268f3c0e3864,0x72790413f73ef070,0x381c0e070381c0ba,0xee75d7708f08f338,0xed088d566af13b51,0x6c4e13b4f9ede6de,0x763df3d7c49e7e64,0x9c4dba1271389973,0x24e24a7a127226b4,0x4d64a28c8d14d928,0x936cb7326d26926d,0xb497c929936da71e,0x4ca0326d29e2c9b7,0x78e09146c001b1,0xda298973f24d3cbf,0xc2649679209e4b5f,0x93a9e38c081b30f3,0xee7e133bf2c70476,0xa7e70076e48185c0,0x61951b1cfc93136b,0x24cfcbdc86495f92,0x70e4ea48079db8c0,0x10403af072e66f6b,0x219d395b9bff200e,0x8273e72e0e07038,0x1c0e07038174175d,0x75dc23c23cc88d57,0xb32c993e4edb5977,0x90ed38fb4dded6e7] := by decide +kernel
theorem a11 : Q 88 [0x4020,0x2154342085489e8,0x243f010a82ea1a01,0xe3c3b796b843885f,0xb9c2ddafd13c102,0x104075f9345a238,0x4cb7c2bc043f0000,0xa001401000103f,0x66b26ad69868868b,0x5d21bb0da9e442f0,0x143548a1b104a280,0x8ed250d80c2a24a1,0xa80f0185406948ef,0xe0252e90a09d392a,0x4964340a00012000,0xa004001403ff46a0,0x109d0a2a24d5ff34,0x866f6d51cf0a7e98,0xcf50109c00100000,0x62121944d7ed04d,0x76d20f809f279c04,0x482e093ff1a2cc81,0x161b1d8fdd618e9b,0x1cf928b24dbcc1c2,0x649ef92c9e82e161,0x100c40f07de0e5c,0xd9d16134073d7657] := by decide +kernel
theorem a12 : Q 96 [0x490c291f21,0x921a683018610649,0x2030184a75b86832,0x406030c341989061,0xc4186e29c6746418,0x6125830e4921d126,0xa27240e42c9b12c7,0xe4a33bad83c94772,0x4b3c970f27548759,0x404108bec7ec1e8f,0xe8de58eddfcec8ee,0x8df89c4e261c6938,0x9c4e27130e349c8a,0x24a24c289a4e24a7,0x2924d32924da4db6,0x924da4da53c5930c,0x35b86984a7094e12,0x9d6e57e984a7094e,0x129d6e16af46729c,0x22b29d6e16afa5e1,0xca74a2b94ca72192,0x18ac2bef20301809,0x4e1b2420c0602538,0x6ca62a080c1c9838,0xc35555c355c8be0c,0x3418668c83190412,0x492519d17c476181,0x5740240909779d21,0x28e261a4830930d0,0x4124924924924949,0x96515d3292a6434c,0xa4136249290d35b4,0x6c0624a428d8a285,0x346e262564299cb1] := by decide +kernel
theorem a13 : Q 104 [0x2a8,0x2638015042a02a,0x80a8062059d5b21,0x3c5d61309e21375e,0xa026380000150005,0x4000c510eb56189c,0x4c04c04c1e40000,0xa000005408005ab4,0x130c1e026026026e,0xbd51a928a248d8a2,0x4ca912fe21414878,0x85052b0b1fc2c1f0,0xa57973f6f570f375,0x912fd28924a0290b,0x24501c982c0e0a5b,0x82c1e5bfdb0799cc,0x90c295f22aaca603,0x2106030b31592030,0x180c253adc364841,0x80c0616723f830d0,0x529e1ba338a71906,0x184960c299494512,0x49951458989580a4,0xfc4ae58d2c7f4b07,0x8efb74a47eae1ece,0xb224fc4a44928b02,0x90b1405dfc160705,0x83c149727b60f339] := by decide +kernel
theorem a14 : Q 112 [0x283a0101027a,0xb09b0784c2613e53,0xfc26224701113804,0x5108c0aa44d45188,0xc30924151228a289,0x28930d461b2186c9,0x20301861a0c25386,0xc66532106590830c,0x24b90c90820a7b83,0xc341993bc1861a0,0xc30186320c641841,0x8614e7041053dc10,0x4f68620600104630,0x1a520603a1701581,0x40831980a6c10603,0x106030104104106,0x90414df4ef098801,0x30b89220c51129ae,0x91a6a73a428a9265,0x446c34d42a4928a1,0xb08ad0a9246c50d3,0x523644df86c24b42,0x829af186850694a8,0x105000a00a026,0x3a00440267c46a46,0xead560f5486a90c2,0x6cdecea026780000,0xa80040228875a,0xb0c1e02602602739] := by decide +kernel
theorem a15 : Q 120 [0x2496519492,0x5144945164cc6753,0xcd21b0deae960745,0xfee90daca6d261f5,0x68b63f45b9fa2f90,0x30000599d9227925,0x161b8ff258fc9459,0x2e7e4a2d24a286a4,0x8d4ca9145d0a2a46,0xc8a1f102a0f10b14,0x3ab84870b0790c86,0x1366f3759145d080,0x815410922809ec1,0xd582130583c26130,0x427398229143c032,0x28cc00c124522901,0xd829ee0bacc1c6f,0xc175c8a1e0c05011,0x5820541022124409,0xec1d582130589c26,0x1304273950759088,0x6d3bdd69fe5feeb] := by decide +kernel
theorem a16 : Q 128 [0x2492,0x54bd49c00e804c0a,0xa24d8897547f444a,0x2493098612482a22,0x49249249261a4c34,0x2a00002b8a80008d,0x8014a0a52a90092,0xcaed921b28ae63e3,0xaecea235d820e070,0x381c0ba088f0381c,0x2377039ddb6119ed,0xd3ed77f89b8fda7b,0x11f2230dc9017446,0xeba0c06020ba7b74,0xf45d7d189a2f3e8c,0x4dde5d45a5014929,0x2152292480be3821,0xb07560b03a2ff608,0x6e73129014945252,0x4c44c5017bf07560,0xb03821b77f6086e7,0x32030152492420e0,0x602a33202f8e0eac,0x10d82c0e8bfd821b,0x9c8324d01848301a,0x41060324b9eff6af,0x303bbfbc1bc1b079] := by decide +kernel
theorem a17 : Q 136 [0x25324060301a4472,0x30180d309948301,0xa490698083488d76,0x9ee1311aa39b7903,0x88d774eb208a82a4,0x508150408849202,0xf8e09ec13d82a7e6,0xcee3e09ee7208055,0xd010092002ac0421,0x10cf7fa21f3bfbb1,0x3d13d13079924060,0x32334c80c0603099,0x48301a49049041a4,0x467b8584c47c9af8,0xff88f9a436094c12,0x994d51c153f071ce,0xfe080f00c129e018,0x38820e070381c536,0xafe41870381c0e29,0x829bc532712a6f8a,0x60db996714f14f14,0xf14c948975225426,0x9249261aa4249762,0x69de137519dd52f7,0x4d3ddbd93a80808a,0x61c267b45f52779f,0x3df296252509a492,0x6290976270b09bbc,0xbaa3ee9a3bbc928b] := by decide +kernel
theorem a18 : Q 144 [0x20abbab78381c0e,0x70381c0e05d75d7,0x73b84785c23c2353,0x777fb581d89d89ed,0xe6d25fb795674e9a,0x9d2712912a134924,0xc523b130deadd63f,0x7516eb9fba8b2750,0x959d41d57d21d55c,0xf1c41d57d133419b,0x3da2c268fea9e77e,0x1ffce4155c9c8615,0xd96354086c4a2c9,0x52f4ff09928ee482,0x792d7e4eaaae3020,0xa4949d161354f46f,0x476a7e500520205,0x5042492405f1c13d,0x827b07279371f04f,0x7394014848045498,0x8211405efc188705,0xdfc189bb13062739] := by decide +kernel
theorem a19 : Q 152 [0x116fe480ad3c0653,0x19a6406030194932,0x906034920c04111a,0xec37ab11b03a2ff6,0x230dd3aa4944945b,0xf8a1f16de2cba0b9,0x43c127916dc00644,0x2034a9229018545a,0xf52027b0436084c1,0x58f4072770447e73,0x269102b4e0a6382b,0xe49ff82b3e088bc,0x8b3f001140695168,0xc2a412031304360,0x84c157f2471c110f,0x7990c0603019165,0xe02b0f0190830180,0xc06030e072bb82aa,0xa5360729aa3badd6,0x7be4ae5364fa7591,0x65e4064924320208,0x30150d8ade002a7e,0xb0382c4e0ac79eb,0x92782caf39041587,0x6480c0610603818,0xc8c819dff303e62,0x724f3f2bfe657079] := by decide +kernel
theorem a20 : Q 160 [0x241049251,0x79e2efc517897e89,0xe55f055e45df0821,0x212204d5120013d,0x821b04260a5ba239,0x538206f3946a4928,0xa1b0a491b1434d48,0xd916de428155f8ba,0xe814ac21b84870a5,0x7a179478a781f9ba,0xa4bae104024125af,0x410b9b5264e5ae10,0xe253c29761b0d30d,0x24932a2899486693,0x3015a78b3b140573,0xd62cc54eae963f4d,0xaffd21b0d86d9d50,0x412c828b9f133e24,0xfc5c72509e09fc8b,0x8f00410086881354,0x4800626086c10982,0x92e4a0f8204f3946,0xa4928a1b0a49450d,0x494b22cfc85024c3,0x55052b086e121c29,0x1e3b1cf13702f675] := by decide +kernel
theorem a21 : R 168 1 (p [0x1,0x248d8a23523532a4,0x5e7429a91b22dfc4,0xab3c5143ab84370,0xb1fdad7fc361b375]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 169 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x12484f,0x84b92e92e8479203,0x74164cae843932ba,0xb26974974975c64,0x80dd19932ba3b265,0x74464d2e92a395a8,0xe56e82d46635183f,0x926351f2d46cb75c,0x6eb8c16fb7466e82,0xc16b6ee8ec16d374,0x16e88c16bbee8edd,0x5b8df6e82c16c0e,0xe82c160eee82dc6f,0xb74460b69ba0b058,0x3ba0b05837ba230,0x5b4c060306705f01,0xb8c06e37d80fd718,0x2b80fd0580dc6037,0x180dc67301fae3b1,0x80fd1980dc60371b,0xee56839582780d06,0x6395b8ce6e37dbed,0x69dc7637dba7b8df,0x63379b8c66f305f4,0xc1608ee37d8be8a2,0x8aa8a68a281f8a28,0xaa8178a680f8a28a,0xa8a68aa8be9a4b94,0x5e51586c56bb75a,0xe78ad9bd87fa7aea,0xa281f8145002a1,0x1a00a00a0517d000,0x400005400a051556,0x1518a353200a8d40,0x1e8d3d9a1b3573cd,0x373593d81fa7cf2,0x2aa817854000515,0x2a0557d400,0x2a05400018540a,0xafa9984c46c95983,0xf6436cae7b2c9e33,0xe9b204fcf291a680,0xfa3524900e0aaa49,0x2524350a6fa92514,0x350a9532190d4293,0x21a8070c1fc21b85,0x73e164f607e988f9,0x657691a9249490d4,0x2a492524350a9249,0xb82aa926e4321a85,0x4643500e13dc21b8,0x573e164f607e9f2f,0x96617b00b807e271,0x389c49b85271389c,0x4e24dc29391451c8,0x9a88a49369369369,0x26922dbe93680ef7,0x36e0b7d785ae782d,0x93c17d305f20b007] := by decide +kernel
theorem a1 : Q 8 [0x2532,0x40602ac141360b04,0x7e480883c05582d3,0xe82688c3be0b2030,0x1560a09b0506520a,0xb25a439c134a64b9,0x28349219e485fc94,0x461b11aedd61311e,0xa13e0cf208fc8081,0x5409a2492901080,0x2124841c01554117,0x409aa330281be813,0x540c70b7409ec10d,0x82130443c1e425c1,0x7c10441c19004018,0xd20200c01024180,0xd22021aeb3301249,0x8015640ff409b24b,0xa27837827b97423f,0x7ba469a1de8d492,0x40398c152492921a,0x8537d4928a1a854a,0x992986a141261a80,0x7051615dc21b8487,0xf210e0ae23e595d,0xa46a492524350a92,0x49490d42a4926e63,0x54937226e1a8505,0x186a01c14584f708,0x6e185c3c83f827f2,0xf96616cb21ce1bec,0xcac86bb34b32b32b,0x34b34b26b65366b4,0xdb36cb73a4964bb4,0x2be55d9eda61b858,0x4da6b6eb6eb4ed3e,0x760cf0c7c4e245c2,0x9389c4e27122e149,0xc4e27222e151451c,0x48a4cb6dcc926d26,0xd249b6d26d269bdc,0x4c168b8584c16c9e,0xb60705b0382f9d8,0x2fc2df1389c4e24d,0xc29389c4e27126e1,0x49c8a24a289a88a4,0x936924db68579269,0x22dbe920326d26db,0x6f79305dae164305,0xf20b07705f20b0a7] := by decide +kernel
theorem a2 : Q 16 [0x534907903d,0x23bedd24b05d2236,0x9d24b11d23ba4762,0xba49623a4475ba49,0x623a5970365c0c16,0xcbe5b3bb2e07cba4,0x16f3058ff88eb63b,0x798af860b5df058f,0xb82c76f311b4eb6c,0xae23ad8be8a28aa8,0xa68a28f78a28aa8b,0xe9a2fa28aa8a68aa,0x80c73cd258b28d78,0xad57c5632e2ce431,0x5f6c19fa628fa802,0x8a3de05140005405,0x28028145f400100,0x46802814555854,0xf3a350ef8038e8d,0x869cd5e73557cd2,0x19a3ae6f6c17fa62,0x7fce388e78e3e203,0xc4078db880f101e2,0x3c65c4b7880cb66,0xb2dda37e0396d19f,0x18767f79fec57c26,0xf31b77dad3897f3b,0xd78d3e27122e149,0xc4e271389170a4e2,0x7139115114945144,0x916df4914926db46,0x7c9b49269b45fd79,0xc1725e2ae4305f6c,0x160ee0be982c29cd,0x159a2b158cb9abce,0x6aacd559aab657fc,0xd15c33b345669a69,0xac9b09b08af1631e,0x6fa69ac9b09b08ac,0xd41b23318786b66c,0x22b34e63b17f8456,0x68bbc22b645bcd34,0x59cd219aab34d64d,0x84d86066fa6aacd5,0x59a6b26c26c22b37,0xd35566a0d9419b03,0x859dcd81b26315f8,0x59dcd84566a0d962,0xaf0c0cd14f8606ca,0xe3cb28a389fca339,0x46626f2fa0b9476f,0x397d19ca33946673,0x97d1dca3b15cbe8c,0xcc6634198d060b31,0xb2e0663418cce633,0x39bcf863b058978e,0xc56d3657199cc16f,0xb0589382da60b0a7] := by decide +kernel
theorem a3 : Q 24 [0xa5492150b1435,0xa8bfd24851996fa,0x162961a8597d490a,0x858a1a8542a165f6,0x1259f0da49685240,0x649539349252e3bb,0x58ec9dc8dc863b20,0xf09f61f48bfd2085,0x9042a494a020021,0x5434249908549985,0xeea1a117780852c7,0x50d00a7e147c26f9,0x6b84385cf081c25d,0x81c01452df028000,0x46a140000a0517d0,0x12000a0501002814,0x5f402bf46a0a82d7,0x428a8937266aaf9a,0x4337b6a8b7847f4c,0x67cec59e58f89c49,0x5fec49c4db992713,0x8901ec49c4d39947,0x225b44b64a28a6d1,0x359369203b6764db,0x695b93293680e764,0xda4d24db694392fc,0x4c168b22f0982cab,0xc16b6fb15394fe27,0x122e149c4e271389,0x170a4e271391170a,0x4a28a248a480ed9d,0x924da4da4934ca4d,0x24da4aedfe0b69f2,0x270982c7fc1608e0,0xb60705f3b14b947e,0x271389570a4e2713,0x89c4ab8527139145,0x155114944926d255,0xb555c914926db4a1,0xc9a6926926d24fc9,0x82ed643e43058fb8,0x2c9fc17c82c01e0e,0xe0ec764ef09be2b1,0x58ac35379386ab63,0x4b70760c38b43c3,0x4762b92486c34180,0xc30d04772326792c,0x90d868301861a08e,0xe18e1b0d1d8ac174,0x97c184475b86823b,0x8337466e92b823b8,0x4570666bcdd11ba4,0x9e08ee123823b845,0x608ee123f908de10,0xe2b24361a0c06186,0x82cb92c562b24361,0xa0c06186823b92c5,0x64ae1acb81c35970,0x306571960c3cb677,0x86b2e070d86b2e06,0xa8c8bc18796cef0,0xd04770c6a331a8c8,0x9c165c3038633506,0xa3e5a8c87c165c21,0x705970c0c165c303] := by decide +kernel
theorem a4 : Q 32 [0x55537f55537,0x75715646aaaae2ae,0x2ab2a96d568791ab,0x8b4396e469b66461,0x36af5bfd5aebac38,0x4c26bae1385f201b,0x7800502800220002,0x814001002854b6d0,0xe016c02da08c2050,0xaaa8a29109b5798e,0x17e56adf2b09cac2,0x72b09c2f94994924,0xca160312492150b0,0x189291c550b0191c,0x513685c8c4ae671a,0x5abe99dfa561c864,0x3a6174385b30b349,0x66b26c26c269a6ce,0x6b269e6c2692e135,0x936136134a666f09,0xbe94d9557adacfd6,0xcc7dd6ade41fdbd5,0x9bc57aa469a6ce8d,0x3532a236246a46a3,0x4d25a514491b1449,0x94cc861afc850a6a,0xac132f885052b098,0xbc2b3f0ab7c26ae4,0xfdbe593cde52659,0x34f4ca469b144924,0x9946b24b8a249328,0xd8a2c4c4ac841347,0x90a54df72c696bfa,0x567e956f1df6e933,0xfe593d9e7633732f,0xc49b8d271389c4e2,0x4dc69389c4e44dc6,0xa289289389299369,0xbe934d24936924da,0x61ed7e0b59f58756,0xf0599382c7fc16c9,0xe0be61adc35bad98,0xfc262f0aabd2d7f0,0xd8ca715f0d6ca702,0xf0aabc30d3094e12,0x9c253adc5ff3092e,0x984a7094e129d6e1,0x81b0798794e11594,0xeb70bcd83e96e729,0xd6e930729d6ca75b] := by decide +kernel
theorem a5 : Q 40 [0x11a854928a1,0xa85469a7ce854932,0xa2361a8537d42a55,0x328d98a3523643d7,0x86a1413c786a161a,0x95843709d7c2eb23,0x716775bad234d3e7,0x4932a236428542a1,0x4d55a49450d48546,0x8aab4ca16630f7d0,0xa2a46c879f10277f,0x10b1427b8757090e,0x156f2190c26b9e6f,0x321ebc3cf8ac80c0,0x6029b8cc562b2030,0x180d31989b8a8323,0x89b07189b4626c14,0xdc9414da20a6e1ac,0x1a414d9d39ef961b,0xe5ac39178aff2e16,0x78e77e1247009138,0x489a82a8a211511,0x4da28924a30d250b,0x22289289cf9ed461,0xb51ac3a8cedd4644,0xea38580a80000150,0x2a800000540aa000,0x26d1aca660a026d1,0xa0551368d6050516,0x4f6c86d985b2b0e4,0x2e29ecf3cb85c864,0x309d7c8613dc3555,0x578ac56531504072,0x1061c555e1b08ae1,0xb0d92406030c3418,0x4a70b86c36332990,0x832c84186125c361,0x81c908209d3830c3,0x41861b8e7c1861a0,0xc30d0618c830c641,0x86115830c272e28a,0x28b88b0aac514514,0xe3c5c4555c22aac5,0x1556aaa6fe6ab89b,0x7c26b2c92f564b21,0xaabab790c86135cf,0x75ea00a29c780051,0x4080500002814555,0x8080028140a2aac0,0x37740088620e1e42,0x8d48d8ff3756aab7,0xaa435486135cf679] := by decide +kernel
theorem a6 : Q 48 [0x555555c,0x4078aa2342fa5557,0x15715446ab8d5b1b,0x2ae3637188dc6c88,0xe76ede7b6af9db6f,0xc4d9fe767b5df200,0x5028003a84e480,0x5028003a00a1571,0xd8c07180e341d840,0xa1555d09d2dc779e,0xdabcb6d7e5b8996d,0xbfcb713bdf292494,0x869c5a1603294aa4,0x94850b146524238a,0xa1602238a08d0b9d,0x895cce34bb7d2d5f,0x4b5fe4d79e95ddab,0xb65768d3524ca88d,0x90a15248d8a2351a,0x8d34969952c8620f,0xc850a6fa91b2207c,0x409fbc5142e4f0ea,0xe10dc2b3f6b55f0d,0x86cde53292469b14,0xa52a9249946c5124,0x334ca35915c0501e,0x2cec5210505e4295,0x34e7152e3f4eae95,0x9f4daafd21b0d86d,0x9e4514514062d228,0xa28a2aa29a28a2aa,0x29a2aa2fa6ca7ff4,0x9f78af91586c37ab,0x15acfdad57c361b4,0xfa4774a03d223a4,0x4749ffa6e991a6c4,0x69b11d2dae3b8271,0x18ec4704edae231d,0x88c461b76f0deadd,0x7d59d17fb75f0db4,0xf93f725d25d34935,0xd25d25d24fbdd251,0x34935145d45d25d3,0x5d1db6bc13baeb6b,0xbaeb6bbaebb0ba6b,0xa3b1dbaebaea2e3b,0xc370bef7eb3ef7e8,0xb7bf69f7bf4582f9] := by decide +kernel
theorem a7 : Q 56 [0x68acd34d6,0x4d84d84578b34d64,0xd84d84566b268ae1,0x1da3fc2688d15e11,0x59b0b286f8b5d9d7,0x90f1663e4ee32ebb,0x5d8af546a46a14d5,0x5a49452142a491b1,0x4850a85468aab4ca,0x1663123d0a2a46c8,0x8ef10289f0d512b0,0xb93c27b84f7098b9,0x37af39ecf66f2924,0x92650acaae294a55,0x24932858a329219a,0x150acaae028df167,0x62a858a8290e8516,0x2a5c7e98ffa5afd3,0x793a7271383f6793,0x4d34d64d84d37d15,0x9a6b26c26c26b268,0xae11da33c2688d11,0xe119c223c59ee164,0x3c5f24ce31fcf22b,0xdca6534a3fc4778,0xac562a0a37c01838,0xca6490180c06911a,0x33c664060301a61a,0xc994834c941a4906,0x99683483488c3674,0xe1311a2f92f8c388,0xd764924a2ba27801,0x3a6a02ba012912ea,0x23e4894542692492,0x49261a4a16424924,0x9751673e1374c3dd,0x43f7495ddbd80aaa,0x86e1500012a3594c,0xc14000046b22b02a,0x80008d02a00528d0,0x2a94aa40a092caed,0x90db24364c1c91c5,0xdd9e446bb861a612,0x9c25384a70d30e2c,0xa72342f29c25386d,0x42729c2534d94e92,0x9da7b6af5df6bfc9,0xaf39ecf78be7161b] := by decide +kernel
theorem a8 : Q 64 [0x2,0x469aa0e8d492428b,0x1434d4924a286c22,0xb42a49450d42a52c,0x89bf0d8496850498,0x6aa0d2958727086e,0x121c267e3b16f0f7,0x276794ca4a28927,0xba4a273a8994a28b,0x26633a94ffa51fcf,0x5cdfe94d72cf1cfa,0x439d24f74a249265,0x2491b0189288ef10,0x3e1e7c4ef899e58e,0x38f037e44e78928a,0x33168a3322051bc1,0x40704ddc14c724af,0xc14df0435e18535d,0x33e14c784a7094e1,0xa6129c25384a70c8,0xd36534d94d3653c5,0xda53b52fca6aaeaa,0xe8bedbebbeaceb0e,0xb0e55e36ebbeb6ed,0x3e70095e09141380,0xb33b244a5b928ae,0x78e6de499b9293e4,0x9539219e95e30210,0x2913cfdcefd29ccb,0xd25ca7c31f649f49,0x7c4e271389370a4e,0x271389c49b852722,0x8928926a22924da4,0x936926da4b265269,0x1924ca0326db50f,0xe260b459db84c166,0x4e0b04705b0382f9] := by decide +kernel
theorem a9 : R 72 6 (p [0x1aa8e69a6b2,0xa3e6c268acdf4566,0x9ac9b09b09a2b64d,0x15c23b4ff84d11a5,0xbc26c2ce2d761bd5,0xe2d67ed6abe1b0d8,0xaf50280004000054,0x142a1253f00549,0x3de2579aa8e69f39,0xaa5e69b397f8f788,0xf81fa4a7e0200009,0x1a12492891f107e2,0x9bc3df86be5ee3cf,0x45d234d52f48515,0x24ca88d869a85492,0x51436115a15248d8,0xa1a6a46c89df0d84,0x96850529e293a141,0xa52b09ee10dc2438,0x4d5cb9c75c43c0dc,0xde42a000100000a8,0x4000180aa89ce092,0xa28bb2a3ec9c7b26,0x9e332df6541c41c0,0xbd25174024000824,0xce432890f105e1c3,0xc3478a1e496bc0ff]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 78 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x1a715b571,0x599f15c8715e2c56,0x65dabc0d73c0e43c,0xf162bb9b57d3f8b,0xd7e63f16d5e43987,0xc5b57c5dcc3725c3,0x7abd8eb1ed6a1c36,0x1b67fc9a697f34bb,0x9aab34d64d84d860,0x66fa6aacd559a6b2,0x6c26c22b37d35566,0xaef65739b03857f9,0xb0364d81c2cb2df0,0x8acd41f2cb3c3033,0x5070c0d92be55cf7,0x7dc377dd578c711f,0xb85aad5653d56ab,0x28eab5feab73eab5,0x5aafd55a7f5592d5,0x7eaaea3a7f5de4fc,0x96bbd7f93773f035,0xce4bc86f5f57eaf5,0x3a972190c26bde17,0xc92c9649c8f92c8b,0x92d8392eb64b1592,0xe0792eb64bad92d7,0x3c0d83c0dcf92d83,0x90fad8af86c1e07c,0x7720ef9f5bac755e,0xa5c5ff6f96eecff9,0x9651fe3de519ca33,0x1df2fa0b9476f397,0xd19ca3394667397d,0x1dca3b15cbe8ccc6,0x634198d060b31b2e,0x663418cce63339b,0xcf863b058e71d8ad,0xa6dfc667305bec16,0x37c16d3058d719f9,0x377f6b18e4377e2f,0xc1fb2ff7d16e2bfd,0x39fafbf5a7e9cfd3,0x9fb63f457e9cd06f,0xb41c0d07637d8a71,0x5b7f39bcc4f89761,0xecfd4388f21b3fed,0x837e9887e69a43f8,0x77a477486fa446d3,0xa7d11867a7d1dd23,0xba447488ec74fa23,0x15d3e8ee9e5b2c46,0xd365a0f9617e9418,0x8c76d311d8c76f36,0x9857118ad83b7f1d,0xbcc46d30584f0584,0x71dbcd767b6ce1b8,0x584db3f20fc1bfbe,0x82f04fe9cfd03fe8,0x17f4e7e9cfdb1fa2,0xbf4e6835de8301e8,0x3b19cf862b6fef30,0xef35d9ed9f86e16,0xbdd9fb7765fd3e79] := by decide +kernel
theorem a1 : R 8 7 (p [0xbe8a28aa8a,0x68a2a6714515549e,0x29a2fa28aa8a68aa,0x8be9b2a37a50b8ad,0x378acff97f29e2b2,0x4e3fc5b87f05e00a,0x2a67028a00542028,0x140140a2fa000800,0xa80140a2aac2a3,0x146a4be00a922f88,0x3cd3ee69a734bb9a,0x95cd23e3dc578770,0x4e02aaa4f0a8000a,0x2a000000540aafa8,0x540a800030a8,0x155f5444e0928d89,0x1d93dec99f64a3b2,0x45c663bd947e1bc0,0xfb2ca3745eccaca2,0x7669665665669669,0x64d6ca6cd749aed9,0x6e74dced3be6fda6,0x63cb793f69a1f1ce,0x29da615f642e83f1,0x389170a4e271389c,0x48b85271389c88b8,0x5451251245265b6e,0x64936924da4cb29d,0x736e0b30e59c9b82,0xc8782d0382c6f82c,0x279a2b34562b3fe6,0x9f735566aacd55b2,0x7bcd39c33b345669,0xa69ac9b09b08af16,0x79cdf4d359361361,0x159a8364d15c23b3,0xbf08acd3988cebc2,0x2b35f708ad939f8b,0xd95721e2c838cf1,0x2ebb5daad56ab55f,0xa734ff63c59c715a,0xad57eaae76abc5aa,0xfd55ca74feebcdf9,0x2d573b36f8b64f73,0x35f1de4b9edebc77,0x7cf9361e7b3daef9]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 15 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x7be8770,0xdfe9cfd0cfeb4fd3,0x9fa73f6c7e8afd39,0xa0c7ba0da683b19c,0xf862b7985f698570,0x9e11ca383f06e0bc,0xa382703e05c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R := chunk B p10u2d8 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe noNext ok
theorem a0 : R 0 6 0x68f47a3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 6 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : Q 0 [0x499c8dc89f26733] := by decide +kernel
theorem a1 : Q 8 [0xf,0xccc0b81f02f00780,0xf00e01f4697e97a3] := by decide +kernel
theorem a2 : Q 16 [0x2499c] := by decide +kernel
theorem a3 : Q 24 [0x2673394b] := by decide +kernel
theorem a4 : Q 32 [0x29607f4605c078,0x2700e26609c138df] := by decide +kernel
theorem a5 : Q 40 [0x99805,0xf4bd1e8c1782fd18] := by decide +kernel
theorem a6 : Q 48 [0x68e673305e3474b] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 56 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x52e36020740e01d,0x38881c44ce99c03,0xc6c03c00f200794b] := by decide +kernel
theorem a1 : Q 8 [0x9e490e0c03e07e01,0x7805e00f8d80f94b] := by decide +kernel
theorem a2 : Q 16 [0x2407f24811c1f,0x832037a5c80be972,0x480dc17c8dc04e0c] := by decide +kernel
theorem a3 : Q 24 [0x11e,0x9c0b8870fe19ddf,0x8070ef24821e07f0,0xee1bc33c0be15e66,0xefe97243f8c27847] := by decide +kernel
theorem a4 : Q 32 [0x57c1,0x5f0538a7823c0389,0xf9047c825c2b8333] := by decide +kernel
theorem a5 : Q 40 [0xd782b,0xc67a0719f103c18e,0x2fe416f2417e2de4] := by decide +kernel
theorem a6 : Q 48 [0x34b008a0822de360,0x6b8299c027007c14,0x2be360538d78d8d7] := by decide +kernel
theorem a7 : Q 56 [0xdf99c6e,0xdf94b050cf80238,0x201141041fc6c0bf] := by decide +kernel
theorem a8 : Q 64 [0x1,0xdf248d811f1b001c,0xe7998e794b04087] := by decide +kernel
theorem a9 : Q 72 [0x7b81de3fd3,0x38ff1ef20f7920ef] := by decide +kernel
theorem a10 : Q 80 [0x10720f33,0x91b40f00a5c6c0ff] := by decide +kernel
theorem a11 : Q 88 [0x500240e12405112,0x40e88b80722e2964,0x3e3699c08dc6c038] := by decide +kernel
theorem a12 : Q 96 [0x2360dc034b04105e,0x1140ef00a15e853,0x8040ba8d80f00207] := by decide +kernel
theorem a13 : Q 104 [0x4dc9,0x786f043391724e49,0xc2f90f0ae47c8fe8,0xef3e8ea631c2781e,0xe05f8041045b8045] := by decide +kernel
theorem a14 : Q 112 [0x35c09,0xf12f1b11e00ff008,0xcf41fc9bc6c3b92f] := by decide +kernel
theorem a15 : Q 120 [0x46e3639c46c6fc6c,0x4cc46c1a5834b11b] := by decide +kernel
theorem a16 : Q 128 [0x40010,0x3a0704fc020e0207] := by decide +kernel
theorem a17 : Q 136 [0x200041,0x5022a40147051d0] := by decide +kernel
theorem a18 : Q 144 [0xa794f29e00] := by decide +kernel
theorem a19 : Q 152 [0x57e68e360039,0x5729e55c0081c147] := by decide +kernel
theorem a20 : Q 160 [0xaf96f40e81,0xf465dc12df010649,0x216f2df29659e15f] := by decide +kernel
theorem a21 : Q 168 [0xcce362660199820,0xa0454816f8d97f8d,0x82ce5fc4cc15f050] := by decide +kernel
theorem a22 : Q 176 [0x8d80,0x70046d08d81338d8,0x30e0c3840e81c17f] := by decide +kernel
theorem a23 : Q 184 [0x65fc64fc0000a000,0x146c0000a002008d,0xa8da31e0c798f11b] := by decide +kernel
theorem a24 : Q 192 [0x86de,0x8fc65de665bc19f2,0xce0cfcccaf86df8c,0x9fc0120246d03997] := by decide +kernel
theorem a25 : Q 200 [0x240,0xe1240d3c40e0a785,0x98d4c7947001a733,0xe5fcd389988d8133] := by decide +kernel
theorem a26 : Q 208 [0x14934,0x6936c1574048da07] := by decide +kernel
theorem a27 : Q 216 [0x46bd236e6dcd7,0xea63f535f1094f33] := by decide +kernel
theorem a28 : Q 224 [0x3,0x5929c1d819982240,0x6672406290136f20,0x30135eb393346dd2] := by decide +kernel
theorem a29 : Q 232 [0xdfc875,0x1290199c81480ccd,0xa4cc1920333000] := by decide +kernel
theorem a30 : R 240 3 0x4501bf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (A (s a15) (s a16)) (A (s a17) (s a18))) (A (A (s a19) (s a20)) (A (s a21) (s a22)))) (A (A (A (s a23) (s a24)) (A (s a25) (s a26))) (A (A (s a27) (s a28)) (A (s a29) (s a30))))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 243 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x37008000bc09c0,0x1e11d2603e02e939,0xe30407c104104100,0xf01f07c7e3007040,0x5c104104100f0170,0x636c01e400f00780,0xc06030180c249249] := by decide +kernel
theorem a1 : Q 8 [0xde0cf24249,0x2417c15c180c2492,0x413c11e01fc84824,0x92492924d269301f,0x3749a040bd26810,0x2749802f1e304003,0x700114104004100f] := by decide +kernel
theorem a2 : Q 16 [0x84d301,0x80c9041e40603018,0x23e22f0180c10f0f,0xf80c0b70604b8438,0x3782f82788788387,0xfc815e11e08303dc,0x3bc1fc15c10e7043,0x7c35c33e40603249,0x240c70bf9205b857,0xc0410779205384fc,0x64812e11e0c040f,0xe480c0640421c1fc,0x1dc1848309249241] := by decide +kernel
theorem a3 : Q 24 [0xc782,0x2fe0c6d8c38bf830,0x1849248248208305,0xdc1060229e089f89,0x78bb8a38226e08b7,0x8b3c9057c55e0324,0x14f14704113f1370,0x60309249044bc49e,0x480924932030180c] := by decide +kernel
theorem a4 : Q 32 [0x69c100de34e0806,0x719f0509f8cf8284,0xdc65e960812f1970,0x5b6049db64d2e020,0xc18f060208c3c041] := by decide +kernel
theorem a5 : Q 40 [0x8237edb008a082,0x2ae08208238e37e0,0x834b008a08229e08,0x1471b7030e36e0c6,0xc0bf8d7e040438d7,0x820c1f807f181077] := by decide +kernel
theorem a6 : Q 48 [0xff8fb8f7b6c7,0x9c1050b78efc6e47,0xdb6db069063707e0,0x4e3ae031c10473c0,0x2282085f8208208e,0xb8e783802282085b,0x82080af1c76d815f] := by decide +kernel
theorem a7 : Q 56 [0x20913820c22,0xf008a08222f077c0,0x87e8d81072271b71,0xaf19f2172071ff1e,0x791f006e28c78bb8,0x7f90fc1f701ee082,0x8201141043bc85e,0x20f6d90382080e7] := by decide +kernel
theorem a8 : Q 64 [0x2012793b8048e4e,0xe0c047e08309bc10,0x6024ae08248e0824,0xde49e0824cfe3909,0x7e03019212b92782,0x92391fc90124124,0x92489c87e11b811f] := by decide +kernel
theorem a9 : Q 72 [0x52c14782,0xc28f06020830104,0x104a3c10636c0287,0x49826f28780133a4,0xc144ff012f820827,0xf00a040045041257] := by decide +kernel
theorem a10 : Q 80 [0x49c092,0x790cf8498032e930,0xdb0126934981ba4c,0x17849802f498027] := by decide +kernel
theorem a11 : Q 88 [0x12609fca5c36c0,0x93038f8000a5c61,0x46c37fa619269303,0x5e300069c24c0277] := by decide +kernel
theorem a12 : Q 96 [0x2af6d81304879d,0x2708e077e3654e0a,0x5d26211c24d274b4,0x9c8fa4c0253e0003,0xaf80006146c39fa6] := by decide +kernel
theorem a13 : Q 104 [0x50ea0,0x2c7057e1049a4d26,0x932bf056e00c1957,0x8ffa4c0fbe0c36c0] := by decide +kernel
theorem a14 : Q 112 [0x117800b1ca,0x9c113809349821f0,0x42e060f078020721,0x7030655e93830700] := by decide +kernel
theorem a15 : Q 120 [0x5,0xbedbf1801005ae0b,0x3c05cb5c02db04b3,0xc104104100f008a5,0x9e0b6c01c4008de0] := by decide +kernel
theorem a16 : Q 128 [0x50,0x201508d0017fa45,0xee5de06e017f8000,0x500801017a45ee,0x2010140222404e0,0xa05de0828022a008,0x201e5de0148b9c01,0xd16bc2380004816f,0xa49c2396f80fa2cf] := by decide +kernel
theorem a17 : Q 136 [0xc3e9609,0xe0c3c16d82386dd2,0xc0fd2490523ea24c,0x2154911aa449983c,0x2f7000010123e001,0x4c1cb3d01b8123e0,0x210179838040027] := by decide +kernel
theorem a18 : Q 144 [0x32,0xf0411f8327c089f8,0x28c9c10509bac0c3,0x1f12f063e0893831,0x70417d0262e082ba] := by decide +kernel
theorem a19 : Q 152 [0x104d1c10455c0228,0x208209a79a383810,0x453c0228208a3833,0xf6d85380413376d8,0x2084f80450410413,0x3f337041a582084b,0x80450423c1979238] := by decide +kernel
theorem a20 : Q 160 [0x397045,0xbd1c79c386f9bf9b,0xb821ae5ce6de6cf1,0xb91f6d80578c59c3,0x3f366be6ae097c02,0x826ae082082092b,0x80450493c1a78af8] := by decide +kernel
theorem a21 : Q 168 [0x1d39679db88f,0x804104e9c10413af,0x41117008a6ce21e,0x346c41c1d399398b,0x9cf9cb9c79bbc8f9,0x378bb87f82ef14b3,0xce1c3dc020820820,0x821de0114e7c1338] := by decide +kernel
theorem a22 : Q 176 [0x9205058,0x993a19f4b02003c7,0x8c7c65cf1c02db3,0xc700d2cefd36c63c,0x1df8187077e08bf8] := by decide +kernel
theorem a23 : Q 184 [0x3d705b60008006ae,0x4fe0000104f3c16d,0x8000010078e69e38,0xe310000800023cfc,0x68e161bf000b573b,0xf436e0000232f277] := by decide +kernel
theorem a24 : Q 192 [0x11cf94,0x383ef04f9c7fcf1c,0x47dcfbc16d8f79,0xf3b6c06d80011df1,0x1b07bf8f3c627ae2,0xd5c1472e931e791f] := by decide +kernel
theorem a25 : Q 200 [0x26da051e00048dc,0x48bc0008041000,0x401ef9d391380803,0xc72cf21f00fdd03e,0x72173f70086d9078] := by decide +kernel
theorem a26 : Q 208 [0x1ff805b60001,0x10402480a0048f,0x3e14b80000104930,0x14008200008209,0x202a091e3c49854b] := by decide +kernel
theorem a27 : Q 216 [0x20780115fa0,0x78056e02410a7cea,0x2028530601f38055,0xe12490150491efc2,0xa70920284901e24d,0x1c020a7c1ffc238] := by decide +kernel
theorem a28 : Q 224 [0x42f0640,0x40427c0022820020,0x820a1380440107d0,0x5c03905f6060208a,0x920b832000000200,0x2c180000000822c7] := by decide +kernel
theorem a29 : Q 232 [0x457041,0x89e0a23a088e0a0,0x87f81087e08210dc,0x1010dc100a17820a] := by decide +kernel
theorem a30 : Q 240 [0x41041408a9,0x2378041467041408,0xa9020820a37a3382,0xe17020a04548020,0xc08be117c108ae08] := by decide +kernel
theorem a31 : Q 248 [0x49745f4474,0x3f48745747f47742,0xf417484e2a491f20,0x5020820a0454921,0xe048ff123b820819,0x15f6d32b10281408] := by decide +kernel
theorem a32 : Q 256 [0x10525b,0x8c2a05020a045480,0x2a04af0825783024,0xba47c4a7181497c0,0xc49f041408a94830] := by decide +kernel
theorem a33 : Q 264 [0x127000126934,0x2749841f093483e2,0x24bf892fe0412de0] := by decide +kernel
theorem a34 : Q 272 [0x1098,0xe0044f4c78306111,0xc649843f0021b849,0x8095e9380049c417] := by decide +kernel
theorem a35 : Q 280 [0x135d267858,0x349349a4d24cf016,0x4b6c1240008df800,0x30ca8d919e498049,0x84b70115c54ea608] := by decide +kernel
theorem a36 : Q 288 [0x1900,0x8ee90e160f069383,0x700c1a084897ea0] := by decide +kernel
theorem a37 : Q 296 [0x4df4a7,0x8137d39d27e04e70,0x9be026b849701261,0x23c243818318347f] := by decide +kernel
theorem a38 : Q 304 [0x93083e2,0x969ee01c9ef81060,0x208a08201e9ee0c6,0xd800749a77a4e029,0xdf810410524ef064] := by decide +kernel
theorem a39 : Q 312 [0x5470402,0xc53f07297c04151,0x750704104153f527,0x53fd43e29b820a9,0x7a93820830151f50,0xf2418082a2ea1f01,0x8492092492a0f018,0x627fc26984924c24,0x949269342749a41f] := by decide +kernel
theorem a40 : Q 320 [0xace0,0x85175670410a1edb,0x55f0555e960283aa,0xb8226613fe664d2e,0x2a782953c14a8e08] := by decide +kernel
theorem a41 : Q 328 [0xafe08,0x3336d8cacf861765,0x2f04106020852704,0x1008a082a3eaef33,0x82adf33041408a,0x9020820abbab7820,0xe069608281152060] := by decide +kernel
theorem a42 : Q 336 [0x2c384980abeb,0xe060f06155d24f2,0x54f002a3a0934984,0xf749c4126036d55d,0x53d59d5fd3dd29f8] := by decide +kernel
theorem a43 : Q 344 [0x2,0x9630c1849857fa5e,0x36c160c0015df01,0x83030ca8d95be498,0x56715349d4c1008] := by decide +kernel
theorem a44 : Q 352 [0x12600,0x58f835093000080c,0xb2e8059758f0b1e2,0x598d42778006086] := by decide +kernel
theorem a45 : Q 360 [0x62416ded86002cf8,0x169c167a7bad386,0xdb6d67c02b3e052c,0x4a3803019423a4c2] := by decide +kernel
theorem a46 : Q 368 [0x10c00a58c000,0xdb0363b45336e960,0x2cb3e2961b74b947] := by decide +kernel
theorem a47 : Q 376 [0x18905b7,0xb64336d52c014b00,0x46c0c169e11e9600] := by decide +kernel
theorem a48 : Q 384 [0x40,0x455b70400450400,0x450410415b70080d,0xb08121f041008a08,0x201e43e0c6d80076,0xdd2d6bc52c05af11,0xb01f3db716fa8417] := by decide +kernel
theorem a49 : Q 392 [0x24783,0x204025c749300040,0x2e3adfa21f5c700b,0x6c02082b7e082082,0x8201e0822adf82d,0xb00709423ca5adb8] := by decide +kernel
theorem a50 : Q 400 [0x179c02000db5d,0xf082eb85df51b4b9,0xe173e0b971aa4780,0xc105975c2e7ae7,0x80523f0208281152] := by decide +kernel
theorem a51 : Q 408 [0x60,0xf80a000000031003,0x3065900800858a1a,0x215303a097dd6dd,0x79f5427607480204,0x6da0faff80bee000,0x1400080136c0a0,0x480a004005ef428,0xbb00bde001400800,0x5001008230a179c,0x6140208828041041] := by decide +kernel
theorem a52 : Q 416 [0x1989c1,0x61f0541c30f83334,0xff1124d0308e1269,0x2491a924a11c260f,0x4bee9249058e0990,0x849a60f0b6eb548,0x4e930088db41f617] := by decide +kernel
theorem a53 : Q 424 [0x24c0,0x3338db537637c0b1,0x7e041db1d94bc614,0x10410a4e01041054,0x7c022820820eba83,0x81c0828404504317,0xe0a2e18bc16da878] := by decide +kernel
theorem a54 : Q 432 [0x647004cd93c323,0x8a58420d4257a996,0x7f54153c2cc41a85,0x47010bd87f562f63,0xf49adf853f4c7e08] := by decide +kernel
theorem a55 : Q 440 [0xb6f5,0xb345701062f18f1,0xd59c01999c2cc21a,0xaeba27b33c0b31aa,0xe7a2380032f864f0,0x62755f0197c008,0x65761f557657133] := by decide +kernel
theorem a56 : Q 448 [0x182180000c,0x30810d425b800003,0x82c28647882cc6,0xa15df01106478b3c,0x363b6ab0c74d95bc,0x182182cc6a2045f] := by decide +kernel
theorem a57 : Q 456 [0x133,0x7c0b31a8497102cc,0x6a123c6a208b7090,0xe00c8fe10835097f,0x832bc5a763f5c757,0xf180c30430001084] := by decide +kernel
theorem a58 : Q 464 [0x6,0x5145b6050ca36d26,0xd8400000153e0049,0x309202a4285169d4,0x49c92a7d410559f9,0x66f0025380cde0,0x24f8002cc8086086] := by decide +kernel
theorem a59 : Q 472 [0xcfe00,0x100160d26770921,0x524195e60c014001,0x2080a824924c9,0xf12610a020004824,0xc8f3060082049a55,0x3e0a093403e7c093] := by decide +kernel
theorem a60 : Q 480 [0x108000061846dc,0x54c0002010a980,0x104820854d0e8259,0x808566750d0bbeb5,0xfaa63b43c4048de0,0xc014048014067f49,0x9dc065f468597587] := by decide +kernel
theorem a61 : Q 488 [0x10a,0x9249268f499be26f,0x88008306001b0610,0xd1f0409ae350840,0x99e0001010008000,0x2180030030086] := by decide +kernel
theorem a62 : Q 496 [0x924,0x91f126124c2697d8,0x209ce00030010084] := by decide +kernel
theorem a63 : Q 504 [0x13208,0x24934f809a7d2092] := by decide +kernel
theorem a64 : Q 512 [0x920bb53,0xb5386a7492480893] := by decide +kernel
theorem a65 : Q 520 [0x815835,0x7e0016afd8189abc,0x1524d1c80cc0c912] := by decide +kernel
theorem a66 : Q 528 [0x102a060e200850,0x1989c48353d95d16,0x524930714666b244,0x994954d24a04b6c1,0xedb6d8ddb06a09a3] := by decide +kernel
theorem a67 : Q 536 [0x1109a3153071389,0x76cac9aa786ad5f,0xbc626d53db6c2cdb,0x69203245015645bc] := by decide +kernel
theorem a68 : Q 544 [0x49a3114082,0xd01880a9cd1b63d4,0xe68dafd28135fb5b,0xead3eb5fab5bc9a3] := by decide +kernel
theorem a69 : Q 552 [0x229,0x34752eb46986d9f2,0x68c193460d4e6733] := by decide +kernel
theorem a70 : Q 560 [0xdae006d70,0x210031b7c50bb6b,0xb67ead4faa51014b] := by decide +kernel
theorem a71 : Q 568 [0x70749b,0xdd2107e1bbc383b7,0xfeabbfaeadfe9b9d,0x292031b9e4501b97,0x924064c0c11bbe6d,0xdbddd7aaebeaddf6,0xb21b73eab9fab738] := by decide +kernel
theorem a72 : Q 576 [0x410113030412480c,0x628b39202e3f240,0x6a60c5989238b831,0x406480b7ba5126ef,0x8e2f1c3e6accecbf,0x3591c3e03240602d,0xceb392032480c924] := by decide +kernel
theorem a73 : Q 584 [0x480c9a032080c80,0xcd30320909c08201,0x4021001480cc0c8,0x2020e041c3020c80,0xa9818249208a0324] := by decide +kernel
theorem a74 : Q 592 [0x1203,0x245018b380839cbc,0x107605c9ea60831c,0x9e393826480a9248,0xace003018010104,0x1074900820981924] := by decide +kernel
theorem a75 : Q 600 [0x1,0x90180c4240758a48,0xc526a040b3d5412,0x4120324920324064,0x522de54bc91660c8,0xb0e47378a031670,0x1041d81073978301] := by decide +kernel
theorem a76 : Q 608 [0x9cfc2,0x1aa80603020100aa,0xe041041757c083b,0x2082082e8ee9e08,0x80e8e000000300,0x18088a40b03a088,0x1a1773f737d59bf5] := by decide +kernel
theorem a77 : Q 616 [0x320,0x502b21621b4cba40,0x54c21707260c4154,0x9c70d5e94e3a8b60,0xc6185da65c10665e,0x20660c68dcfc21aa] := by decide +kernel
theorem a78 : Q 624 [0x446c0085018000,0x924ac482a04c105b,0x2cac40000006e492,0x8ebe94a9a8aa8148,0x9242c9109271c002,0x8010000805005426] := by decide +kernel
theorem a79 : Q 632 [0x1235,0x32a476f429a91b23,0x8bc85383b5fc40a0,0x920941fc76f8ecf3,0x568767f9ac8ece14,0x52033340246a5243,0x6148d91c3e429bfd,0xade2cd029548d402,0x8a44205029018808,0x140a440ab1001500,0x10006810011204d] := by decide +kernel
theorem a80 : Q 640 [0x824134064901110,0x3305a03100000100,0x2a280cc90209a0,0xa07038104020c064,0x6680c8240a05538,0xc402491b148524e,0xbf238fc40b63c501] := by decide +kernel
theorem a81 : Q 648 [0x1041249,0x9a8eee0c8abbb931,0x480c91480c59c8a6,0x8e28a24a290d8105,0x8440c40000000801,0x492490152690d] := by decide +kernel
theorem a82 : Q 656 [0x250d4a290,0x2020924060924808,0x881363c785203100,0xa80a80c78748104,0xd787893bfa46a494,0xa7f4a27378d9e904,0xa24aa6a2aa005038,0x1c0aa982eee08301] := by decide +kernel
theorem a83 : Q 664 [0x24920857970939,0xfc6d701489252452,0x3204502822060510,0x1244850bbcbbc7ea,0xd1faa80c90188480,0xc524901524935919] := by decide +kernel
theorem a84 : R 672 5 (p [0x80836,0x8a0820c05d5f46,0xdb7e020000001004,0x901104802d01080]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20)))))) (A (A (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25)))) (A (A (s a26) (s a27)) (A (s a28) (A (s a29) (s a30))))) (A (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35)))) (A (A (s a36) (A (s a37) (s a38))) (A (s a39) (A (s a40) (s a41))))))) (A (A (A (A (A (s a42) (s a43)) (A (s a44) (A (s a45) (s a46)))) (A (A (s a47) (s a48)) (A (s a49) (A (s a50) (s a51))))) (A (A (A (s a52) (s a53)) (A (s a54) (A (s a55) (s a56)))) (A (A (s a57) (A (s a58) (s a59))) (A (s a60) (A (s a61) (s a62)))))) (A (A (A (A (s a63) (s a64)) (A (s a65) (A (s a66) (s a67)))) (A (A (s a68) (A (s a69) (s a70))) (A (s a71) (A (s a72) (s a73))))) (A (A (A (s a74) (s a75)) (A (s a76) (A (s a77) (s a78)))) (A (A (s a79) (A (s a80) (s a81))) (A (s a82) (A (s a83) (s a84))))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 677 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x6382fc1,0x6e0af05388c13e23,0x4b88c11e231d88c,0x7608703f81dc0df9,0x2033a58ddb25b009,0xf6023819d649017c,0xae04f00f80fc104,0x8e03f070a08b81c,0xe070a08b81c0ba2,0xba2baebaee1188c0,0xf806fb6db009f60,0xb80df039b017807,0xc01e08202700f838,0x1c0e070381c0e05d,0x773b9dd846230038,0x20805c01e0e07038,0x1c0e07038174175d,0x75dc23d84623003e] := by decide +kernel
theorem a1 : Q 8 [0x1041c0e07,0x20e008a08208f0b,0x3857f0381063ae87,0x4575d07bbb9dc157,0xa7851f02ee05d75,0xd0e8aee75d043bb8,0x27e13704105dc230,0x5d75d743a2bae81f,0xc25e127c0e05d75d,0x4e9aeba0d777047c,0x22e0843c105d7708,0xc1cebaebae874575,0xd067820841c1fe0e,0x11834e070381c230,0x47781c0ba0f70476,0xebaebb8478460820,0xef0738381c23041b,0xf81c0e0708c11de0,0x5d75d06bba0cf75d] := by decide +kernel
theorem a2 : Q 16 [0x8,0x222710f8381c2304,0x42f81c0e0708c11d,0xe05d7708dd107bae,0xe11e11820e070381,0xc0804504106382e8,0x8c1c0e07020821ef,0x41c0e070381008a,0x820bf10387fc1c0,0xe07021f70f38381c,0x865f021770b3821,0x5709f84bc23fb102,0x3aaf608383bc16f8,0x3ee1ef0f3820863c,0x2dfb021df0eb857c,0x29e127c1cf047783,0x8f837e1b70d7801f,0x8a0ff07382bc1070,0x381c082082011410,0x414e0820869c33e0,0x838460820865c31f,0x81d828e011410413,0xe0820861c2fe0838,0x460e041042ee16fd,0x81c10f008a0820df] := by decide +kernel
theorem a3 : Q 24 [0x14f8c0014b8a,0x3c50e03fd8113fe0,0x76c08c2ec2771b6c,0x27fc0e076604de08,0x2277137838460d38,0x1c0e0708c11de070,0x384608edd75d7708,0xf08f08f08f018113,0x381b1c0e123e0308,0xdc6c46c227984ce0,0x47f8020612f895c0,0x87c10449e0e04671,0x82b0208224711fe1,0xb0008a08221711b8,0x8bc1041c08d8bab3,0xae875d0e8aeba20f] := by decide +kernel
theorem a4 : Q 32 [0x58e30200af,0xc01178afc55dc0ad,0xe64825e2b78acdf9,0x49c55e2aef90c00,0x47c55e3002a70022,0xe2a71577010fc00a,0x7c0c2ed80d808fb6] := by decide +kernel
theorem a5 : Q 40 [0x6c86c2ef173e430b,0xb215771851b05df4,0xc32002de2df16be0,0x2ae2dfc359becde,0x29e00b5f00a38b3,0xc60027e2cf180002,0x6e2c715770100237] := by decide +kernel
theorem a6 : Q 48 [0x6c30700000,0x6146c19fd36d8618,0x78c1f0b5c0c28d83,0x2fa6d800c78bfc02,0xafc093f6030bfc,0xc2cc055dc6146c2,0x47d30c0011f8bbc0,0x54e030fb0b9c00,0x17b8c28d82ffa6] := by decide +kernel
theorem a7 : Q 56 [0x3,0x9fd800e38e5c71e1,0xcf0070e067e37f04,0x80097d0ddc6de36,0x7035f047630ab0b3,0x7d9bc51e05f1ab8d,0x3c01a3819f86fc66,0xfb21920db815f363,0x2f1938c7c0bdc62e,0x30b9b82cde287d98,0x95c35e30f00001a7] := by decide +kernel
theorem a8 : Q 64 [0x3b7,0x1d78001007ae3cf0,0x207030bb0edc0c2e,0xc0803c71df8c28d8,0x3ffa6000200ddc65,0xe03ee090001b78c9,0xc07bc76e0016f8a0,0x56e3a70073e28e5c,0x6fe3671ab8cdc63e,0x53e2813f899c3ce,0x6780371d7800803,0x8f1a780efe030bb6,0x1851b075f4c3a,0x70080e780070e347] := by decide +kernel
theorem a9 : Q 72 [0x417587df9,0xb0081e0000001501,0x2407fe805e961a22,0x3eda2c6c5b009f6,0x366c3e7203ad9b83,0xff00fa1ef8c40002,0x7ee00031431000,0x400c70f9c2c01700,0x7ee0000018840054,0x43ef03df0078208,0xf9c7be0e070381c0,0xe070381cebaebaee,0xc2311801f6c446ab] := by decide +kernel
theorem a10 : Q 80 [0x8a,0xe00000a000310000,0x80044f0150054447,0x1efa01fa49209209,0x24684ea11d50d09c,0x62aac55453451487,0xe2aa2aacd1556a8a,0x68a4270238028a43,0xf028a00a80a05005,0x28aab0100a84680,0xa821ba3510bc83e0,0x3f0150a8002a0540,0x2a05400aaa0e3,0x75d46c19a46a3525,0x24350a92524350a9,0xee0a6baec3538c1,0x484e41f070381c6,0x822e070381c6822b,0xaebaeba6ba2e1188,0xc00e908824417411,0x3d101d043f78037] := by decide +kernel
theorem a11 : Q 88 [0x91e487c0e05,0xd75d75d740ee9d37,0x6744647f23b8246f,0x41773b9d75d75d7,0x40de1d151a928a24,0xa42a2488cf2117e2,0x14dc37901c0cf111,0x5cd21fa446749249,0x6502227a805f0859,0x8be944a23565201,0x5c88f085e00a2e1b,0xc000040000040000,0x89e8d4023466c09e,0xa0000200000200,0x2a002b8aad1ab6,0x188002a0540115c0,0x188540b8aad0c400,0xa8150c3e7d8dc047] := by decide +kernel
theorem a12 : Q 96 [0x8381c0e041,0x410410538045041,0x28f8381c0820945c,0xa1e083b020822170,0x8a0820941c9fe0e,0x41049ee4ef07625,0x3820837c02282082,0x4e726f8381c08209,0x35c99f81c46f0410,0x4b8045041070381c,0x83810411e011498,0xe4bf041073b9d041,0x75d75d107874525b,0x92bc94f817702eba,0xebaeba0d7d9d11a7,0x4d77127c92e0820e,0x75d75d75d0678745] := by decide +kernel
theorem a13 : Q 104 [0x5a701d2cf,0x80421fb028165f03,0xb21b12c78280db04,0x1d0d8965c62c3ac0,0xad983fc163cb0f81,0xc0bae8776746746c,0x5d741ee1d1410703,0x81c0e0410418e011,0x4174460e07038104,0x12b38208381c0e07,0x20820bf008a57f2,0xbb8381c0e04ade55,0xf0702517c093df02,0x4d7c4c725b927c91,0xe47fd844e0ef05be,0xd8909d5656f2b395,0x7c104a1e4ef267ec,0x955ca9e4af243e2,0xa3e29fe29b94bca4,0xe21f07382bc107c5] := by decide +kernel
theorem a14 : Q 112 [0xb9e00000006231,0xfe587415f00005c7,0x1000226388dc,0x2e3800018800054,0x40225f88bd20916,0xfd16dd058a0896e8,0x4bd058a45bf5824,0x920505892bd049d2,0x45b7c894e080002d,0x7800b3e062000112,0x7c23e016bc0000c4,0x45a70892e117] := by decide +kernel
theorem a15 : Q 120 [0x62020,0x450f11fa482432,0x19045ef00bde0000,0x2040000408002031,0x18479611805df000,0x40001169ca,0xe187031c4bae000,0x200000200008bcf,0x89fe160bf8c40c40,0x6c40c4bbe5d703,0x100620005b72cfe2,0x7b8582ee00000188,0xc0227785bc000173,0xc000000b1e020167] := by decide +kernel
theorem a16 : Q 128 [0xcae00002002a,0x2317955c3be0620,0x6286231000080,0x218a9e160eb806,0x4f00000054191d00,0x8c3e1cf00c7e0000,0x2a8008a8e25f3,0x1b831783138261f0,0x437e617307981c0c,0x179c620bff84600,0xc7f828a7e2570db8,0x6bc02fb800000200,0x2a02051f1278c40c,0x400310802fb8010c,0x4018843145c2c247] := by decide +kernel
theorem a17 : Q 136 [0x6c0a067fc0e,0xc86170286d8658d1,0xb1d84ee8614cfe32,0xc0ad9a026f000001,0x97c0065700000200,0x54046772bf881c0,0x31431065f00018a,0x1880a808cdf8aee1,0x60ffa432436282c5,0xc8641199c000008,0x40054046172b787,0xdc00000180000020,0x10060f2b387bc197,0xc000200b9e0045bf,0x193c031fa31b98,0x1cb2e55f084ce1e7] := by decide +kernel
theorem a18 : Q 144 [0x5000080140000a9,0x1a3c0011a002d7a3,0x4215780697000000,0x1041000000d2e00,0x5006202080000a,0x48248d1e020101,0x420280122d3c1538,0x41248d1e12150405,0x2459f957700000,0xa0040000d0e67f0,0x2027f3438c005b3] := by decide +kernel
theorem a19 : Q 152 [0x34f800002,0x8000402080000069,0xf000a00100102000,0xa028124128821,0x4208141209252435,0x246a58d791936214,0xdf522dfc8645056f,0x1249048d8821504a,0x2082c544924144a4,0x8223648916dc1416] := by decide +kernel
theorem a20 : Q 160 [0x1235780,0x8040500245e782f7,0x28140a000100281,0x42a0546a14000548,0xd1e0177d1a10bbc5,0xf451455453451455,0x4d6e69abd501975c,0xd258b28b9c0a0001,0x28000150140010,0x31468590010085c,0x132020851a0d00a0,0x1002800500d4e8,0xa0008d00171d1a1,0xb1c035380000000,0xaa01042bf000001a,0x9c00280100105577] := by decide +kernel
theorem a21 : Q 168 [0x12092494,0x51202a09183e0c9d,0xa91b7d251495235,0x78bea46d746c742a,0x51464d50d0e60784,0x5f441719b8c7d236,0xb808040518246cf8,0x3173638c0d7f9b08,0x48042a480010a34,0x1a01401400020050,0xa8d000a01a9d01,0x402fba34217f8000,0xa000000017bd2,0xc8035b8000080082] := by decide +kernel
theorem a22 : Q 176 [0x400010436f028070,0x7000018400a0037f,0xa0280310b1ae0031,0xfa2338437f1b3806,0xff00000dee02010d,0x7c04901420280146,0x5246ef86e750c6f0,0x6ae91a3c042a4900,0x92028405002462f8,0x34f48dde02002141,0x87d45501400a0d1c,0xdce0187c1000cfc0,0x4821421524a25120,0x284050024617832f] := by decide +kernel
theorem a23 : Q 184 [0x518000006,0x6753200015014014,0x46a00500e0e91b7,0xc032fa3421db8140,0x200008d000a01a,0x9d23478065746843,0xaf000a0040000c9e,0x8d002340070f48dd,0xe874e0000000c9e8,0x400387808dce10e,0x5c03538005000000,0xaa010438f00e,0x1e000000a8080402,0x1c38000028028000,0x100000aa0104377] := by decide +kernel
theorem a24 : Q 192 [0x500200500,0x5000a80a05002a8d,0x20810000050000,0xa000aa002087ae,0x2410a1249014202,0x801233bc1e78000a,0x80a05005000a80a0,0x2a8d002481000a00,0x50000005500020,0x878e02152410a124,0x90140092337c1df8,0x14000200500018a1,0x8800200628d0b201,0x2010b90002146834] := by decide +kernel
theorem a25 : Q 200 [0xeee0e29827,0x6f24174460bae82e,0xba3375d75d753a2b,0xae9d9cebf91fc0bb,0x8175d75d763aabba,0x4ce9d5ce9e0820bb,0x8460baeb8dd75d75,0xd753a2bae8209d1c,0xe7e0e070381c0e07,0x381741cebaee11e,0xcce04139b9cbc1c0,0xe541170381c0e541,0x1702ebaeaae8aebb,0x84623c23c23c7272,0x49db1c7f6d8548e4,0xf8104138b804138f,0x9c5c1d48381c0e07,0x57bc1c0e05d1d82e,0xbaebb8462355e659] := by decide +kernel
theorem a26 : Q 208 [0x1,0x3e817070381c0a0,0x3cffe0e071f3c1c0,0x9e9cf2e09e1ceee7,0x673abe3a3e38fe64,0xe6eabd996501e807,0x3ff8209f1cf3fb02,0x7f73f79e3cede75f,0xc7e7047677f3ef82,0x3bc7d739f9c5d1cb,0xc5481070381c0820,0x8208281152d8f9e7,0xc740a981c7bf3bfb,0xbb6d84732b160410,0x413db9ebc10708c1,0x7620827a73cfe04,0x1d91f041408a9020,0x8381c0e041c08281,0x1523cb9e3f038106,0x3aebaea745cebb92,0x3c39dfc1c0baebae,0xbaeece88e3aac59d] := by decide +kernel
theorem a27 : Q 216 [0x36,0x50bf81276076585,0xd96c9217f0381046,0x8b02857262cce072,0xfe2c82fda68549a,0x3390ae906fa020c5,0x909f1020a11c1c08,0xd882b0cc104141fa,0xdf02b2041408a92,0xbd04e0820e043ae,0x305665d75d4ebaea,0x745481070381c0e0,0x4105022a40ba2307,0x381c0820a01f038,0x1c0e070208281152] := by decide +kernel
theorem a28 : Q 224 [0x44f8,0xc00074f44b8abba8,0x417a25c6040447,0x808274478abb8c02,0x21c9240d8e036876,0x38fc93221c600820,0x21fe1c5f00877240,0xcaec06db6d8e6e87,0x71802021bd0ce72f] := by decide +kernel
theorem a29 : Q 232 [0x4678181e1d045f,0xa33f0c0efe8231d1,0x7eea773a2375d196,0x15245be4578801dd,0xd15e341f3076f453,0xd4bf00767453e1ac,0xde0ebe89f1900757] := by decide +kernel
theorem a30 : Q 240 [0x11ce0000f6fb2,0x37c0000c32a363d7,0xc936d86473a37f62,0x69a978c32a363d3c,0x932d8100f3e8d700,0x8088f08474a94a04,0xb058c106d0646ba2,0x69830b055df0ca8d,0x907f24c868080837] := by decide +kernel
theorem a31 : Q 248 [0x49f,0xec803eba4dd25e7e,0x70924e91f4917054,0x12213d243d20e8ff,0x48f7047601585f9a,0xb37a1fd0ce912023,0x3c024904e20924f9,0xe0c84a185249477c,0xc2600f8e26c00006,0x1951b1efe49b6477,0xc8815b08f6196152] := by decide +kernel
theorem a32 : Q 256 [0x240c,0x2e4af9206170296f,0x12cf86546c81792,0x6000208090f080f0,0x4800241c201d2be0,0x22bc229d5094f467,0xa51c049f8a93748b,0xa3fd10e10eea842f,0xa15cfff24393a55c,0x410125e0fefa01,0x85d80030ca8d8fdf,0x24c94f0083f38802,0x49d28e088123e7df] := by decide +kernel
theorem a33 : Q 264 [0x273,0xd640a49c74df9cbf,0x26dc9db64d7edb0b,0xb26df020ecd34e01,0x535e9a707520e07,0x381d5ef07038174,0x760baebaee1188d5,0x784623003e4cf93b,0x6db64c7c9b267f02,0xa65d30e08298f4c,0x38381c0e070381c0,0xe05d05d75d7708f0,0x8f08f6659095f4ab,0x80014bf80977081f] := by decide +kernel
theorem a34 : Q 272 [0x6ca77537c041,0x70394cea37776c2,0x3185d93cf8104104,0x1054bea57041c230,0x41d81041527a91f0,0x20e50f820a045494,0x7ea370702ebaebbb,0x3a230e8aeba9dfce,0xbaea8bc1c530544e,0xa1f05d1182eba0ba,0xeb8dd75d75d0e8ae,0xba9d750ba83f0381,0x75d75d763a6bba47,0x5d503a7fc124105d,0x7708c175dcebaeba,0xebaea74575d0414f,0xba7bc1c9e7069c0e,0x70384608ef03817,0x53beea75dd75d770,0x8c4784623c9273c9,0x4b1bb25b6db6c737] := by decide +kernel
theorem a35 : Q 280 [0xaaf59250baabd2b3,0x7e4a0f5538c06014,0xeaa7180013ff905,0x4f9286c76436c764,0xd7ed32a7c640a0a9,0x754784d3ec0e0550,0xf8953b83b03949ea,0x3f517a85d40fb64d,0x7eccec9f7db62a87,0x537a91f289d41e0a,0x8dc1ca7f4d3a4f78] := by decide +kernel
theorem a36 : Q 288 [0xdb0195cead,0xfd89030bb55dc0c3,0x2a36527c930c0101,0x48ead743051f80ac,0x756be1828dc05678,0xa9d58e1d773a2375,0xd1855957f956e2ae,0xe00517aadc603e7f,0x30a27f98abb82a1f] := by decide +kernel
theorem a37 : Q 296 [0xabb820adf3b37a,0xa5d38e15efb01be6,0x151e14ffb324256b,0x80482454492a7724,0x2c2924abbf684838,0x6014de26c00000c2,0x8d94cfa6d95df002,0x8d847b0c2acae7f,0x9800052fecadf000,0xf98186546ca57926] := by decide +kernel
theorem a38 : Q 304 [0xb274b1f4,0x900163e12c5c6022,0x58782560e3459902,0x2c363b6d5618e9b2,0x63d61e1610100c61,0x8e4261c058380900,0x31000188c021b00a,0xff048a36000d8ed1,0x4caff1810366156e,0x955ead7557757baa,0x7d2a1d39e136e99f] := by decide +kernel
theorem a39 : Q 312 [0x2d5c6040d98b,0x6b80b4f002006200,0x31c021b24b47449,0xab6c96d36c76d995,0xa3ac966d67e12c7c,0x14b359bad561e95f,0xe99f59b82040b178,0x3909974824122504,0xb075104b2f8480b2,0xf002000006210086] := by decide +kernel
theorem a40 : Q 320 [0x5c78c,0x6cc62705c393895,0xbf8d81d98dadaf14,0xcb87d9e05b63676d,0x7d96ffb32502481b,0x105b636190c31000,0x600c02ddc0018031,0xc310a8016ce3623e,0x75935e02ddc00000,0x6202d7c00a8196d,0xe07be9a75b3ad7c1,0xc1d41d743aebae87,0x567447805ab82569,0xe36000d8ed6d78a6] := by decide +kernel
theorem a41 : Q 328 [0xc02e9c6cf2e9f36,0xf6cd73e00802e7c6,0x400b97592d9d0cb,0x974b2d7d71e1b780] := by decide +kernel
theorem a42 : Q 336 [0x500009,0x5002000a02d3d,0x1a805dfa42a2578e,0x2000177e000800,0x31090db01978e,0x95df8980c06c768,0xa61805db8006cc6c,0xbaf000036606c768,0xa6d90d976ebafd89,0x597e41b606c768a6] := by decide +kernel
theorem a43 : Q 344 [0x2bfc0202cc6,0x1051b60000363b45,0x32f7c0200d9af5c0,0x2040bcfd82dbf37b,0x32420174e09256fe,0x49248289c09330db,0x3d80c00006c768a6] := by decide +kernel
theorem a44 : Q 352 [0x5fb82db0,0xe80eba9d743a83b9,0x5f79289946c821b,0x1db68a65f7ac0a1b,0x3017ceaff000202c,0xc02451b2f9c1228d,0x81016606c768a600,0x1016601200a585f3,0x8002e5d7be174e28,0x5ebacd79f7670170,0xeb775abad1e289b7] := by decide +kernel
theorem a45 : Q 360 [0xd800,0x363b453060faf,0xdf307f36f6cd82f9,0x81e1b6860181e308,0xd8c4e19301c9c4af,0xfc6cb320afdc557d,0x6dae18e9b1c7d80f,0xb358555c16d83ac0,0xfc838becbffd9920,0xa240d882db1b0c86] := by decide +kernel
theorem a46 : Q 368 [0xc47592cda9b,0x361b804161fb0dc1,0xc0e5411446abc0e0,0x7039504511aaf02e,0xbb95745119cdd770,0x8f08f08c47801d78,0x185d801851b30bf4,0xc3af180200afc54e,0x184e082c2f613838,0x1c0e070381c0e05d,0x5d75d77622355ec,0x2311801f303f54c1,0xf59b01d7dfac0727,0x2420183e09257fe4,0x9248289d81266db3] := by decide +kernel
theorem a47 : Q 376 [0x176700,0xaa010cda15fb1d,0xd2180098ce854e82,0xc000c5f03100018e,0x18de00031431000,0xc5317f315c66585e,0x31bc00000310020,0x2a02633b13d309d,0x8be03a03aee1180e,0xbae829d75d04162b,0xb13c1c088f0381c0,0xe044781c0e7446eb,0xaebb84623003e118,0x8d5792c6b11f258d,0xd92c6edb30ff6db1] := by decide +kernel
theorem a48 : Q 384 [0x361b2653825,0x93e345990c97d2d2,0xf86c76d56cc87653,0x85991f0100cc2b8e,0x58fe0327c0090031,0x638041664b8,0xd88647ba1dc43ae8,0xc9dcebaebb804ab9,0x206170186546cc87,0x9264ab8c01040447,0x863f820b21d8fe0e,0x70381c0e0703817,0x4175d75dc23c23cc,0x88d57b32c8000a00,0x15002ece00158ee0,0x31bc002b11d483af] := by decide +kernel
theorem a49 : Q 392 [0x140028,0x140480028140482a,0x11a850a871a14575,0xd9008a2022884542,0x9141dbaec0aa8337,0x5d90d49c6082cc76,0x5f8385a55608b81c,0xe070b5eff411703,0x817451d9cc115d75,0xd7708c4784784699,0x5e8115774b30ca75,0xa88957abb82246e0,0xdda23c0005000140,0xc9f000a48003004,0xb0290965ba0caf41,0x92e195e828da6478] := by decide +kernel
theorem a50 : Q 400 [0x1268ba494492594,0xb1c133808818d0f,0x4b3dc68b320cd08,0x110336d8ecc3f599,0xdb5da1bb1cdda1e1,0x4c0100b41e2059fe,0x186eb9472f019ee0,0xa0031000000188,0xa80cc1960000000,0x5000e301500581,0xd4ea652150b14350,0xa99de90b2b35d0b1,0x330d42b2ab42a162,0x86a1730ff331f6b8,0xe6e933bd20850904,0x2a49320200216286,0x808548d8ce750d09,0x9bec3765ff272f00,0x5159ae0501508d42,0x8005028aab012028,0x140402a199e85176] := by decide +kernel
theorem a51 : Q 408 [0x41079e410760410,0x5abed57041cd3f04,0x142022b53da8e0b4,0xff02ebaebb9d75d7,0x5d71baea77c3a2b4,0xdc1c5305a5e0ba23,0x5dc2305d75d05d7,0x5d75d753ae1d1625,0x1250d80c29436349,0xe28d1f52e6ec475a,0x3a82ea9cf687c677,0xb49e2c9a0e81cd84,0xe3a49a3e92492352,0x59259b099fe99be9,0x5cdc040040242b41,0xd434008550d1b359,0xfeed37e8d4949123,0x5251449345e1a6a1,0x4df4926267b9acd7] := by decide +kernel
theorem a52 : Q 416 [0x1b4eb2,0x996bfca0a0f6cf85,0x9e020b4bb17d40ed,0x9f0b0118620e427f,0xf00d97036032c310,0x86c7476cbe008041,0xcff60702d8fc4b5d,0xc1d81cd5fcd4f69b,0xeb697d98afb6c76c,0x9f7d996c7b5bdaaf,0x9a5fcb51c1cd876b,0xfb13c27bd6cd776b,0x7e07607359c16a3b,0xbb020ed8ec9e7185] := by decide +kernel
theorem a53 : Q 424 [0x379f377c2,0xcf4086ac973bbb77,0xc2d030c72c8f3b78,0xdd7000c400dcf0d,0xb7000c4040069ba8,0xbc06e78000188002,0x1b8ed2f51386dfb,0xadb70400a1f6d784,0x4420d420bdb5e16,0x408841c8413b69d,0x54bf28b67d5050be] := by decide +kernel
theorem a54 : Q 432 [0x6,0x18181aae148ee070,0x821a81103cbb81c2,0xc18639101e3c37fd,0x66015fbed423c3b7,0xff005b7b90c33bf8,0xdf701bde1200,0x62d4f01051f80df7,0x62100316a3818b,0x4ea370006f780d3f] := by decide +kernel
theorem a55 : Q 440 [0xe2f1010221c842,0x380e270001884801,0x8800018e031082d8,0xec0689c5e0971388,0xb32068b0d8edaac3,0x1d3641f8584060e4,0x20ddc3e1b7f10118,0x6390a5fd9c2e0440,0x441b7f18786c76e5,0x618e9b295c070780,0x9003100018e010db,0x619670fb85f625c1,0xf9bdedb7a97acf0d,0x8ecd5f5863a6ca4f] := by decide +kernel
theorem a56 : Q 448 [0x4b3200031c02,0x180a420000000b01,0x8218393c0002c006,0xfb801001c7e4b5dc,0x901c6f99c512a770,0x391c0c400800314,0x835bc20a6f01c1e0,0x2400031c02180c46,0x2000100000100004,0x3359c2ca6701c7e0,0x2400c401804300e3,0x7000080000031c86] := by decide +kernel
theorem a57 : Q 456 [0x39bc204722092fae,0xfcee6700803404f,0xbee5f0408841c842,0x7b95f60dc78b6f6c,0x3b19d4fe00080010,0x31c02189181c037,0xfc184924affc9249,0xd4924327c9276641,0x2493e7cc019a6cf9,0x8f8fb0110110116,0x1b1db55863a6c7bf] := by decide +kernel
theorem a58 : Q 464 [0x273fb9d,0xc2022043a5e2cc6a,0x103e097438d1665c,0xfe097278d166410e,0x8f8b3c363b6ab0c7,0x4d902e03a1c24007,0x780b3200031c021,0x8088404031663508,0xf0890221030c721,0xee7f02270380dd,0xf6e7c6d3ea9cde1b,0xfedf7733b97e2cdc,0xaeb36cb8603addf5,0x6c7ea994e18deb57,0x88575439ffdcee10,0x808062cc6a0fef84,0x7238d16670110116,0x1b1db55863a6c7ef] := by decide +kernel
theorem a59 : Q 472 [0xc6010,0x405031000131031,0x17d03101fa062001,0x1018cc4d580000a0,0x18c08052091d3f2,0x4820b208b679205a,0x474fc9048a4c23a8,0x20ab5f910816686a,0x88217c00000000,0x940008908120008,0x6290000c70086] := by decide +kernel
theorem a60 : Q 480 [0x491a1,0xa14410b06cd2d98,0x1b3aff6684040422,0x1b1d81486482493a,0xdc2502fdd21b3012,0x75b80858db4836c2,0x28000800023a7c0,0x140a03abe275380b,0x77829a953e03abc0,0x5701847002,0x54ba4ea7010080a1,0x2140516dea2a3c0a,0x6200188800a000c,0x4188004006331356] := by decide +kernel
theorem a61 : Q 488 [0x3b5d000402,0x82aee00000a0200,0xa80005100012914,0x8a1b1d9f14354954,0x8e9f6d3c0614972e,0xa0a0aabdd9e9611c,0x142cde8041042a48,0x259808550d00215b,0x3ea1a02e3e2a9d20,0x8208552abe1249d6,0xe9d8e82b23b01d43,0x42fbe221dd8e0a18,0xaabc087f52a4a28,0x924eb75144492bff,0x8c9b0975fac71249] := by decide +kernel
theorem a62 : Q 496 [0x280001400eef000,0x1000249dbe10a02,0x8500009049b7f3e,0x612773849215276f,0xa0000a249b6f2aee,0x8041042848214040,0x42e50d034c80082,0x142085012010ba0c,0x94000000005c0000,0x2a32526402090428,0x76ba085010aa1a00,0x42b6bd43405cfc44,0xbbb5c1020104088f] := by decide +kernel
theorem a63 : Q 504 [0x9,0x24f170854904b348,0x2402142410a0215b,0xcea1a196ec17d516,0xe93c5c241435042a,0x787a09660215bbea,0x1a195ec0fd515ef0,0xf88091bf98140a05,0x15e0e0000549dce0,0x5000a0240002a028,0xdd7468593aafc0a,0x2bc1c00024001053,0x4014077fa4ef701b,0x9e8d0b1f55b80eff,0x2002f9a4ef7,0x4124854906e3cf98,0xeef000028010002] := by decide +kernel
theorem a64 : Q 512 [0x1e5e266dc,0x1a008c7416626d9c,0x1a008bf028000480,0x11a001406fba350,0xf27403347a56b80,0xf27000000400c424,0x159e000000284800,0x508000241202a40,0x50a0010adef81e3e,0x100000280f1f0020,0x62120ac700078f8] := by decide +kernel
theorem a65 : Q 520 [0x28005000002a32,0x52648041009dde94,0x3420850ed7410a02,0x15c5ea1a02f1e235,0xc4a0002894088002,0x801202501c4f2940,0x2efd0a2a269004a0,0xa02000a80100092,0x40209042a4edf894,0x342142152412cc04,0x2b87d43405dbc573,0xa95248542c50d42a,0x4854edf8a1a96685,0x42cbec25c2f0da49,0x68524064aebc9a49,0x56f8140002400140,0x800280e0f46a017,0x7e8515128240042a,0x8c8093add37fd464,0x60fbcbc259828cf] := by decide +kernel
theorem a66 : Q 528 [0x1c7e0,0x7a784901b1202ef,0xc0010000000c4243,0xf4f00040000018,0x8090c00000000a00,0xa00580000c424301,0x48080000002c0008,0x60f47000140542c0,0x140542003cdc071,0xba68b92b0a895778,0x1e7e00400480420,0xf37000080000c86] := by decide +kernel
theorem a67 : Q 536 [0x3,0xd5c0028005000a80,0x288000924904a54,0x90a924ef750d0927,0x53b95d468f863baf,0x3d66af7000000000,0xc424312860664003,0x1120925d7e4c2752,0x42949990a4801930,0x9251de08926ce002,0x4a94a00a05002,0x40300501c9e8d403,0xd1d0a2a240a00005,0x1200001000501c8,0xe8d403cfd0a2a040,0xa00012000a004007,0x1fa3500f4f58e289] := by decide +kernel
theorem a68 : Q 544 [0x39bc08047bb,0x87b7c5988126eed7,0x4102040208125ef7,0x704402010249dede,0x1000080e48fa4044,0x810082048781100,0x208120e9ece01312,0x7af84f5711214078,0x7bbff4767ea80763,0xbabdcbf1a4faaabb,0x8bb3af5e245eaee8,0xff7af8e4088408f7] := by decide +kernel
theorem a69 : Q 552 [0xf87002000a00c0,0x6212190082085,0x1904c8080085ca1a,0x699009208519000,0x42e832500000000,0xb800005464a4c10a,0x120854127bfa8684,0x10a9ece825980857,0x3fa8680be7895f40,0x20021543420854ed,0x7412cc042b9dd434,0x57fc4aba010010a,0xe6f50d0021543404,0x2a7bba0ac8e17bf1,0x29e0241014202809,0x292a7b7a4e678947] := by decide +kernel
theorem a70 : Q 560 [0x80000c424,0x32010482142410a8,0x4282a1a00400301,0x85092410a127bfa,0x490140405012493a,0x5e25fd0481020104,0x97708509042a410,0xa12085010a0a8680,0x9000c04214248214,0x24f7f4904050124f,0x8f49d1f12de82410,0x2040f8f8204b3814,0x502812a42cbe8,0x28028090a00a03a,0x1d1a807c3a145249] := by decide +kernel
theorem a71 : Q 568 [0xc83efc9,0x27218543658d5021,0xb3efc604149689f6,0xe4e8b3316d31aa04,0x36643bedd6041893,0x1ff44faf27458dd1,0x20edb63b6ccbebd,0x60647d3859f3e4ed,0xb6d26cf9fc082f97] := by decide +kernel
theorem a72 : Q 576 [0x3f9c649fcfb24,0xfdfcfd719009fae3,0x24fcf41009f9eb02,0x827e3ac93f1c6092] := by decide +kernel
theorem a73 : Q 584 [0x26992d90410d9,0x6354086cff708141,0x6da07fb824d830b9,0x2d96354086c06052,0x7f780525b60fefc4,0xe4b658d5021b6052] := by decide +kernel
theorem a74 : Q 592 [0x81,0x3a0fd74202efe780,0x7c01d27ffacdf7ef,0xb74faf35408255df,0x3f01f008292d3218,0x5c821b2c6a810da0,0x2e01512807831401,0xd0210888f7ffe11f,0x2e4a0fe740924944,0xb249220249265249] := by decide +kernel
theorem a75 : Q 600 [0x1047,0xb21047d96589ca0,0x7e493b2cc8396c6c,0x86c71f81fac0839,0x238b8813c07c200c,0xdd244e430b02727,0x21850605e96cb1aa,0x436401052409412] := by decide +kernel
theorem a76 : Q 608 [0x1,0x24584e0afabedd6a,0xfac15e133459b496,0x8940dc09cd6413c9,0x5a7cd64827c01450,0x1a545a026a914904,0x759c0ff587272508,0x23a04924a24d2492,0x76160409241da243,0x6c82086cb1aa0436] := by decide +kernel
theorem a77 : Q 616 [0x921,0x4f27ce4924864983,0x4180a909f9cc936,0x84bfce4c0cd0ec1c,0xdb6076cced08fc1c,0x7418ec75d75d7417,0x5d76fceeba122c27,0x8783bbefd7df647,0x843a2641fe0cde4a,0xee899513b240e42,0xc9b6d06783baca03,0x6f105f041833c17,0xc1c0e070381c0e07,0x2e82ebb9dd0ec6e] := by decide +kernel
theorem a78 : Q 624 [0x6d0,0xcfddc5a4d0ea9cdb,0x3b6166db2492553,0x4a7ae04e431e429d,0x80eb77955f9218e0,0x4f9c88480d2a48a0,0x30bf52c0fa4c4835,0x3d89f5fcc264c25c,0x95ff930b726abfb4,0x2df7648191309a50,0x3535b43a29aa7ebb,0x5384e11ebf7857d5,0x7e15e0d4d3b13a1d,0x75d75dbf3bb14764,0x33406032190a79a1,0x2f01908321847c06,0x321061db5841861] := by decide +kernel
theorem a79 : Q 632 [0x9,0x170ff09eafcf5cfe,0xb0ff44cc878d1613,0x87bc37e07eb87b23,0xc3df764c3be6cde2,0x41f1ec89f5eec264,0xc33c987392b7f26a,0xbfb439f764859130,0x9a50396c6c8a6da6,0x86fe2619f09db773,0x6c2c9b6bb419e1bf,0xbbd5380c35c7305f] := by decide +kernel
theorem a80 : Q 640 [0x224e4d4f4cd,0xac377954d1613d5f,0xcec1f88feb11f26a,0x7a66d6857e910f01,0x5ee22eebd5fbec17,0xd621e122c27107d5,0xfaec0fd620e049a3] := by decide +kernel
theorem a81 : Q 648 [0x9489752,0xd5124c2dc9249249,0xa490492490377226,0xe84c84912f802080,0x434409aa24000916,0x1389beaff75e3ea8,0x20964140dc09cd64,0x4bc95dfcd6293c68,0xb09eb047893ae9f5] := by decide +kernel
theorem a82 : Q 656 [0x229,0xf090554f771471bb,0xdd889f8266833637,0x60825225d4894493,0xe724924924d9092,0x401bb48d49251436,0x14928a1a92964827,0xc85024c3502951f3] := by decide +kernel
theorem a83 : Q 664 [0x1864c,0x5dd48b7cd6059c55,0xd13340b38bbad341,0x9b8b7acb360861a5,0x340b3012264d1c59,0xd261c57d28839294,0x87bc31e10f0578a7,0xacc159a9167147c3,0xfc4fe455c12415bb] := by decide +kernel
theorem a84 : Q 672 [0x233e106e32f167d6,0x4ebe7d424584e2a,0xfac07d5ffaa08b8c,0x784e2ef0175efeb1,0x8f5940410022e30e,0x138b7eb00fd630e3,0x23668245c5fc27a,0xc01d7afac5fd4c84] := by decide +kernel
theorem a85 : Q 680 [0x4,0x91df80091480d2a4,0x5a030a8248eba8e7,0xdb9ee8eeb75eac97,0xd639eaf5f6b21c71,0xf9647f319f0006d7,0x71bf75eb037d5465,0xd64268166233e000,0xdaee36f1afd605fa,0xac27c65d60846be6,0x816601a0011a7005,0x2a0204018f7] := by decide +kernel
theorem a86 : Q 688 [0xc409a0e8f7c4,0x9a0a06031e78813,0x748b304180c34188,0x1341d1026824c063,0xbf1026e24104020c,0x52b1f700475c2ee,0x3feebd596faeb1f7,0x15cf11cf16b21c7b,0xf5657ebac7bd051c,0x749251cf4a252dcf,0x8723cf35653b1be,0x6b2479c006442406,0x95238f2290185615,0xd49249a406dce090,0xc1d4964f831df075] := by decide +kernel
theorem a87 : Q 696 [0x49290fc4944a3af,0x177244f1d7356f3b,0x75e6a9487d25128e,0x7c45c09c90bcd5bb,0xedcf9ac921780088,0x45419203018e3b0e,0x24a249281b920f81,0x39ab6bcb8f359241,0xe019140695245202,0x6a9148922c27207d,0x5b2faeb2072669a4,0x9887124cc49014a4] := by decide +kernel
theorem a88 : Q 704 [0x24,0x905125037027248f,0x3571797de6b24516,0x9044086c10983a92,0xe270647e0ea00310,0x501229018629125,0x124a06e48de6b357,0x3973e6b248dc002,0x200c0544a30e492a,0x7220436084c1d5bf,0xedf70645e0eb248b,0xe0301a54901a9c06,0x1518624914064519,0x8240615f01854824] := by decide +kernel
theorem a89 : Q 712 [0x1000c080c9203,0x81901a64c0c82493,0xbc901c0c079937c8,0xc0603ac24985b83,0x25780c77c9269941,0x649f0493382a405,0x8025bb064101050,0x20e80c97c184838a,0x7010402082083257,0x4140c80e29c0603,0x86041064927c4a45,0x1a528b406150492,0x48e221148a290135,0x48a49247f0012250,0x1a548b4061514124] := by decide +kernel
theorem a90 : Q 720 [0x124d10,0x21b04260ca3c971f,0x8327f07504194783,0x2020c06106020e06,0x48c80924968a06e0,0x4e6b250e4b8de6b2,0x4a1e01228a45a026,0xa9148083b9060309,0x60327f076b01245,0x20c041924bf20901,0x80d31680c2a41249,0x27f9008a034a9168,0xc32092407992404,0x6064062d01854824] := by decide +kernel
theorem a91 : Q 728 [0x1065,0x6e0838107020e29c,0x41d81953ca98208,0x32af0987254f0492,0x9f9140694a492406,0x14c3524114422d01,0x854824064d348810,0xd8329707525c9e0c,0x9dc1d5449281b813,0x9ac723832679a800,0xab900002be60cd48,0x2144a4d220436084,0xc1d497078325f075] := by decide +kernel
theorem a92 : Q 736 [0x90161c90,0x1a6492df065ae0c9,0x1d5459a92495f88,0xc80c80d32452030,0xa8b352492df00191,0x80c2a480c32297d,0x7524b5e4d2461820,0xc80b0e0920301901,0x92290185459a9200,0x20222b2406032034,0xc92280c61c92cf92,0x30180b0e58f246f,0x1921706034b3207,0x90c70656f018f3c1,0x5e55eb3808329f40,0xe041d0195f820832,0x20e29c058701041] := by decide +kernel
theorem a93 : Q 744 [0x112530,0x7512503725ff259f,0x3573f997e6a92512,0x5037027257f3573b,0x995e6a9251281b92,0xf781392df737993e,0x6b24bde406492432,0x2083143672024b2,0x2e5de1396beae67d,0x65de1680861f2924,0x94492503725cf027,0x3572f98fe6b24b9e,0x45149229013548a4] := by decide +kernel
theorem a94 : Q 752 [0x9,0x4520901516808ed,0x68244a60f924086d,0x7734775eae97d608,0xc80c92ff00c8a33,0x3048a40755166a,0x4494c1f24086d773,0x3f99beae8fd41901,0xc27c92ff00c8a332,0x54199b89203aa8b,0x35200262e0054156,0x65e0094b8015042a,0x2a0cc9c0544c7e2,0x602815225a640de,0xc198b83a92e87066,0x1e0eb24c3e090180,0x8914662d01d56824] := by decide +kernel
theorem a95 : Q 760 [0x92,0x4929bba492026ec2,0x1669e94ddd246a02,0x54c21707219a0301,0x926df34d7e032106,0x4334f80c06038507,0x419e49b7c9f39249,0x219830411050549b,0x3882fed35ff9c80c,0xd0e0e0c08c283b4d,0x5e69f8380c8e8741,0xe8a0baee1fe2524,0x5435492250140c8,0x8322ce44a480a52,0x444828126020c904] := by decide +kernel
theorem a96 : Q 768 [0x46a4a289,0x2362894ddd4938f8,0x853670e0c1dd0a28,0x20cdbe49c7a51249,0x4052164884936700,0x51670e0000200000,0x200002c02802a120,0xdea54945124a6eea,0x2889252a2c266fe8,0x72fa49335f491a9,0x1a924923401bb085,0xf9ed37fdda501492,0x560721621b4d5d1,0xa932920595123529,0x544ca40c881c8514,0x1061492493294004] := by decide +kernel
theorem a97 : Q 776 [0x6d3a7dd8082010,0xd9635448052a4928,0xa4a3b4928a557d12,0x4c2de4b4d4dc9264,0xb292a73e82160502,0x10dda86a4009cf8,0xa80008724024,0x908025208054fc6b,0xd6886a6ee9d6ea72,0xff3aafa539751434,0x252a6a1aa4090492,0x410a1290af50d4a0] := by decide +kernel
theorem a98 : Q 784 [0x2412482142502,0x8a1a121004804124,0x94f5c9e7c09c9c7b,0xb1dd5f2abf24f3c2,0x840848813545804,0x6a4928a1b0a491b1,0x434d06431e1b0cf1,0xd03087964740a9db,0xa46ab3c74928a249,0x28a248d8a2060ff1,0x63019df813b70005,0x404929d788800858,0x97ce41bb43082,0xdb044faf7613266,0xfe4ce9c975f9355f] := by decide +kernel
theorem a99 : Q 792 [0x927df0291480ccd0,0x8d367ce924a286c,0x2902a1b0a46c9217,0x90a8f7c41e2cd029,0x54a7be8208501452,0x2000a00010491682,0x6a7beb54eef9aa08,0x2412085090594340,0x1646a4928a1b0a4,0x91b1435246c920f9,0xa061ff0d40a5649,0xeb841081091026a8,0x9001208249281b93,0xd78139abb5cd4f35] := by decide +kernel
theorem a100 : Q 800 [0x4104978d050370,0x2735940f797bc9e6,0xb2503c20840854e2,0x4d512011a924a28,0x6c340749236286c2,0x94e5e4917c850311,0xf8b35414ac420310,0x82c086ee204d5120,0x1248248214251450,0xd08488d367fe924c,0xa88d8853524ca88d,0x88d48d9244f2151f,0xf88bc40a00501200,0x50a84a7ee00a9487,0xe3ef10f367fe6cf9,0xcdd5e2ef07d754a7,0xee1048255cf88b81,0x393ef9abc3ddff35] := by decide +kernel
theorem a101 : Q 808 [0x20d07c100205207,0x14e0330208041841,0x61a08201d100622,0x41d2034170411090,0x42b2505e002280d2,0xa2d2030a90481500,0x15c540000a8400,0x9cf8c42924f548a0,0x928d492514352152,0x53df905869a91b24,0x91e428189bc35029,0x552a492054347692,0x48150d494b248fe5,0x281245869a082aa0,0xa581408041489000,0x2160002490310110] := by decide +kernel
theorem a102 : Q 816 [0x20d09c14a28944,0xc992041351a924a,0x286c29251435252c,0x927f86c209325541,0x4ac4a40794a44a49,0x3f93203aa44c0612,0x2486a499514b0d85,0x235296486a4a5924,0xef2140930d5414ac,0x9203018683241d82,0xc9bc129c0667418,0x710668c8380a0000,0x90a000022005024,0xce8d00415549546a,0x4928a1b0a49450d4,0x94b2497e4281261a,0xa829590c90180c25,0x306480c06180cc48,0x30e20c974641d41f] := by decide +kernel
theorem a103 : Q 824 [0x924968a0,0x6e04e511e50fc979,0xbcd64a23c9249249,0x2039416690d9248a,0x49149287e4c80ea8,0x12612a4364a1fc82,0x4514916809b22920,0x424901c018811021,0xa204d5120200180a,0x4901c0c409b02d01,0x8809437920381560,0x26c90180ab013602,0x4ce9c192870684f0,0x1a4924d80aaac128,0x5e201000b7701080] := by decide +kernel
theorem a104 : Q 832 [0x104105920a0,0x6e04e517e515c97a,0x7cd64a2fc4a44928,0xb0290b1486821006,0x409060345705666,0x2a0064804912f90,0x2010086881354480,0x928af00410086110,0x26a890014490c964,0x140dca27cd650dc9,0x7a3cd524a20a06e0,0x4e6b285e0bcfe6a0,0x280914ddc052814] := by decide +kernel
theorem a105 : Q 840 [0x4947f114,0x4245376a0ce8ef01,0x921a080744080644,0x83a4068de0ace51,0x9c10ac946f001910,0x80d2a48a480c2a30,0xd4946744cca0cd85,0x4000057150001546,0xb28013b74c85253e,0x9660189fc882010d,0x1026a89000014002,0xc1690050050252e8,0xd004550144f88d49,0x32928a24932a28b1,0x312b01a2fa54dcb1] := by decide +kernel
theorem a106 : Q 848 [0x4a480a4a496fa,0x9019203240755166,0xa492a499511b0d85,0x8691a9525e4869a9,0x1b24b3e42818b3c5,0x9a052b2490830184,0xa6094e490820cb1c,0x129c0668af830d06,0x680e46a4928a1b0a,0x491b1434d48d9257,0xf2140c55e2cd0295,0x90c90180c2530649,0x83018610668a783,0x47f80ca47e8c83a9,0xe9523c049241494,0x24aa6a1a14198c01,0x690e06409a0a081,0xc5380e0554c1a3bc,0x41841061a0c1018,0x8480c50d92af80d1,0xfd450d8a3a0b3501] := by decide +kernel
theorem a107 : Q 856 [0x124914924a5b8,0x3248a480eaa4524b,0x252de45149013648,0xa452408492030031,0x224084881354480,0x8149203018813640,0xa40620252be480c0,0x55809b24064fbc15,0x6026c064f3c192e7,0x694f01c43c5fc13,0x602aaa0834a75144,0xa8819293e90209a,0x9235251436149236,0x496fc36148d8a1ac,0x83177964740a5524,0x94c13a48d491a0c5,0x166928a5af22de90] := by decide +kernel
theorem a108 : Q 864 [0x124f5e0,0x2220440840848813,0x54480929ce104208,0x81354084480a6fc9,0x244902144820a9ae,0x925037295f299f35,0x7b39c1e6a9249449,0x40dca63ca5bc09bd,0x7cdff359298f2492,0x406282c927323200,0x10241b4435aa7,0xabaa5f83aa54bf50,0x28684a0514342420] := by decide +kernel
theorem a109 : Q 872 [0x4932a236,0x1b0a46a65494cf42,0x8a91b24bfe42818c,0xbc428291a928a248,0xd8a24ca929ee8534,0x18c7c42829541009,0x4342085a7784b352,0xef50d11870240904,0x92012503729ef29c,0xf026f77387cd64a7,0xba5124940521648a,0x46424822e9df4df0,0x9eaf6fd69de80220,0x8a042042494e7069,0xbe018a4881354480] := by decide +kernel
theorem a110 : Q 880 [0x2494c06420c1610,0x60b0aae48410665e,0x94e033469c180c3,0x3407545c45640603,0x811592082c98f82,0x84171ee820400281,0x40a0500580500500,0x50262e8d00455015,0xf90a49211249259,0x52f72a1f3595072,0x5f0f3592a0f02101,0x110828434409aa24,0x235249942c52c42,0x9a91a90b2442a52c,0x930f90a24986aa0a,0x5504825904284165,0xd00058014000018,0xd35c4c1e33eaf4ea,0x9fea92eb54f7fd75] := by decide +kernel
theorem a111 : Q 888 [0x20,0x4202221058020244,0x9aa240265446c48,0xd499511b11a94885,0x141d10a0a5421520,0x854a9fe10a9042a0,0x85a9384a67ea1a23,0x6e04890c006d7752,0x7a8feaf8fd411102,0x6880888416547c04,0x24409aa240001900,0x2b15842a03200560,0x540540562a681124,0x91a12152810a1295,0x2410540514cde46b,0xd20841419202a1a0,0x19208154229018a4] := by decide +kernel
theorem a112 : R 896 3 (p [0x48109100868,0x8135448046a4a289,0x1a932a23623528a2,0x141d10a0a5504904,0x953fc21520850854,0x82534750d11bf024]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (s a49) (A (s a50) (s a51))) (A (A (s a52) (s a53)) (A (s a54) (s a55))))))) (A (A (A (A (A (s a56) (A (s a57) (s a58))) (A (A (s a59) (s a60)) (A (s a61) (s a62)))) (A (A (s a63) (A (s a64) (s a65))) (A (A (s a66) (s a67)) (A (s a68) (s a69))))) (A (A (A (s a70) (A (s a71) (s a72))) (A (A (s a73) (s a74)) (A (s a75) (s a76)))) (A (A (s a77) (A (s a78) (s a79))) (A (A (s a80) (s a81)) (A (s a82) (s a83)))))) (A (A (A (A (s a84) (A (s a85) (s a86))) (A (A (s a87) (s a88)) (A (s a89) (s a90)))) (A (A (s a91) (A (s a92) (s a93))) (A (A (s a94) (s a95)) (A (s a96) (s a97))))) (A (A (A (s a98) (A (s a99) (s a100))) (A (A (s a101) (s a102)) (A (s a103) (s a104)))) (A (A (A (s a105) (s a106)) (A (s a107) (s a108))) (A (A (s a109) (s a110)) (A (s a111) (s a112))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 899 11
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x12f049d42728,0x4e511351451489b1,0x14405f4492414492,0x411f045f00087ec0,0x228936e449ac222a,0x24da8a44508a2111,0x422880ae8a28ec08,0x381ff89170a4e271,0x389c48b85271389c,0x88a88a4a24a28a24,0x936da013936924db,0x6ec07b81df89c4db,0x8464e271389c4dba,0x464e272389b748d1,0x45144901dbe924db,0x681ce4938da4da4d,0xa4dbb01be06be271,0x36ec49b7019e4e27,0x138901ec49b748c9,0xc8e44b6896c9b510,0x31d144901db3b240,0x64db6817e4934da0,0x5b815e053813e04b,0xda23b408fb4087b4,0x7fb6476c8ed9180,0xef2301bc067017c0,0x57b676013bc9f6da,0x27808e01fdbb006,0xe017e24dc69389c4,0xe27126e349c4e272,0x26a26928a2892893,0x6da007924db6804f,0xb003e00be271389c,0x4e271389c4e27139,0x1451449449b4926d,0xb400f24926db4007] := by decide +kernel
theorem a1 : Q 8 [0xa00000a90a,0x5028be809000,0x5028080140a05a8d,0x41505b46a35a276c,0xe3837fb136ed81b,0x706bf12292002be0,0x6146c047e9b6069f,0x138125b18584cbb6,0x67c197048a31248,0x26e30a36033f4,0xdb6063c187d89b72,0x24d630b89b76c0bf,0x82ee891462404010,0xf1851b010fa6db00,0x4e048a30a4e27624,0x6146c03fe9816,0xf059c02be4e08939,0x1445451088a89251,0x4406f44925124144,0x157053f01b008936,0xe451151088a11440,0x674514414704ff00,0x9bec0224e0480c2,0x22c2536884450892,0x8844508a2063a311] := by decide +kernel
theorem a2 : Q 16 [0x4de9249248936a4,0x8e90228a0896d147,0x6099c25fc4e27138,0x9871a4e271389c4c,0x38d2514512512614,0x4d26db400f249b6d,0x25930936da123e38,0x84ae127e203c4078,0xdb880f101e203c65,0xc4b7880cb66b2d80,0xc073bb424701cb68,0xfb0001389c0914,0x6149c4e006146c05,0xbe9b236e27024518,0x52713b6089c0c2ec,0x4e27024518527138,0x1851b015fa608fc,0x237c4e245c29389c,0x117843f89c48b850,0x6dfd27033e4e05fc,0x9c0b78a0ab8a4828,0xe097823e48a083fa,0x48a49207b81be053,0x9201b924d200f845,0xe113843fb000d78a,0xcb82ee493821708,0x3c000b38a0127242,0x7d23048a01ff149,0x7dc1ef079c9077c,0x1d7073c01fe2803b,0xc0d7027c02f800be,0xc4e048a30a4e276d,0x800001851b012fa6] := by decide +kernel
theorem a3 : Q 24 [0x692cd64d84,0xd84d342ef3593497,0x9a4b84d25b26c26,0xc2684ce01bc32858,0xe4b0abd234d0bbd1,0xa6a46c46c46a3523,0x51a692d28a24a42a,0x24ca0b9e4302df90,0xa14d0b5c25f00be2,0xafcd0a9d2652493,0x28d8a24924ca3628,0x91acc51124c45b65,0xd5790829b90a54d0,0xb3e4864324041061,0x868324901041861a,0xc924609b0832145,0x106186b06056f085,0x2e0c20c38e216385,0x7f880f101baaf8aa,0xedc407880f101b84,0xf8aae5c4b65b2dba,0xae5b733c2b72dda1,0x23db692ed009d56a,0xb0abc2a755ced578,0xb55faab709d564b5,0x5853ee67852ee678,0x51e013a9524912a1,0xa854143a49296296,0x1a8597d4928137c3,0x50a94a484cea1a80,0x7284ae4d200fa414,0x3a49208549295088,0x24994a04fea1a104,0xee825f41049f0017] := by decide +kernel
theorem a4 : Q 32 [0x31188,0x188000080018c400,0xc628d6311880c001,0x43063e1601fc,0x623103100003005b,0x188c4073b188018c,0x45a000c01b194001,0x14748c2d23003c70,0x1df80000c6202000,0x63101018aa016,0xd02da21b38003003,0x46b05b4880ee0076,0xe03af188000080c4,0x620000200063146b,0x5b05b031551ac22,0x18b848818e9074e8,0x39f4925039792ac5,0x249288c95629246b,0x44b66b4430f461ad,0xe2202fc9500cd7,0x3b0038f01c38c400,0x41bf8c46200002,0x4416c073b1880182,0xd82d80112d9ad10c,0x1c22880afb06ee1b,0x7e26dc2327138997,0x624e26dd23271389,0x9762886cfa464a28,0xa289ad12d9203b49,0x26db404f26524076,0xcec35f0d5c34f0d1,0xc33fb4337b432fb4,0x327b431fb6476c8e,0xd91da18b861e1838,0x5fe17bdb6817e023,0x807f6db3b0a3de4f] := by decide +kernel
theorem a5 : Q 40 [0xc7100001000,0x10003188018c40,0xc62a51880021835,0xf0b016e312dcec62,0x63100318ab4623,0x1c4089e000314310,0x3188018c400c62a,0x5188002183570b01,0x5e23788cf880f101,0xe222fe222b888f88,0xf101e220387ef88,0x7ae1e3e2030edc3a,0x70e3c3770d3c0728,0x1be0538022b889e2,0x238c710000ffd00f,0x3c00c0018c443f10,0xdc001001df801073,0xe000c085f8baae00,0x6042752883e20b86,0xde1a38406b813e31,0x188018c400c62ad1,0x88188c7100040000,0x400010c19f85809,0x7188c4081e310031,0x8ab4620638880e03,0xff0006062aab4000,0x800310860cdc2c,0x67a41fba49256ec,0x654924a692ac6d9d,0xa49452545b26d264,0xa80709b64a8b7687,0xde31188c43e70f7c,0x623101cec6200631,0x31c43d701e78003,0x6c650000100000,0xe5c37fc197858087] := by decide +kernel
theorem a6 : Q 48 [0xa446c88,0xd8a48263c94c0602,0x6842241cb8282c05,0x28140002405144b,0xf02814000095e909,0x2e0517d028018140,0x20a6801c7a3404d,0xe08f8028a25f8028,0x94e90a05028be,0x8000080140a05028,0x540a8d424f800234,0x1c3a342045c000,0x4b700500080012bc,0x129c0010000a00c,0x4041049093e00a90,0xa10142212125d214,0x248040500241bfc0,0x43c00c0140a00631,0x10024780281400c,0x62000d0018140a00,0x6310102447f028c4,0x6a50034481ee009,0x1e00000000003000,0x50020050310006,0x6202121c4770020,0x77ec23f88ef89b7,0x8c9c4e24dc29389,0xb748c9c4e24dc293,0x6e91928a28a26a22,0x9369369369203b49,0x36d259203b676493,0x6da0739329203b7d] := by decide +kernel
theorem a7 : Q 56 [0x5028140002005,0x14517028140000a0,0xe809ee0502a139c0,0xa001554fef8003b7,0x46840a38028a28b8,0x28000a809de0502,0x8be8000080140a05,0x28aab0a8143d1a0,0x5000468003af4684,0x9f8000a1e00a00a,0x400141c0140010,0x20020813700013,0xfc01401400280001,0x3dc013bc00800200,0x204909ce9249490d,0x42a492524350a925,0x20b0d42a46b06472,0x1a8584a6e4a8068d,0x492524350a8d344d,0xf492426bc8263c35,0xa6fa924fefc14d4,0x83a790c86a16025f,0xd40348d344df492,0x133e4a6214d48d49,0x2921a923527afe46,0x4d88537d4839f90c,0x8a024f12491a9291,0x4342152135d2133d,0x28a1a104128820b1] := by decide +kernel
theorem a8 : Q 64 [0x51,0x7df452f145145545,0x3451451455453451,0x45545473453f5406,0x1ef9a4b165061c5f,0x4517d14514062d3e,0x8a2fa29b8a5e28be,0x8a0317d1450189ee,0x263892ea80c3d734,0x96039417f0050281,0x40a00140a00145f4,0x1000094a005021,0xa800f3d1a102ee05,0x28140028080145f,0x40a05000a00a80a1,0x502a340a05140400,0xc51a1648d4923529,0x21a85492352921a8,0x546a4a4161a854ad,0x90c161b092d0a493,0xd45b0a80000a815,0xa8000018540aaf,0xa800c002aa800030,0xa8155149d321128d,0x828f8a28a4e28a28,0xaa8a68a28a28aa8a,0x68a28aa96cd15501,0xcecd73fc596d4851,0xf49242a166899492,0x42a16688b692150b,0x1186a429afd42c26,0xd89b4480c9b49a49] := by decide +kernel
theorem a9 : Q 72 [0x2a0001,0xa8000aaa003000,0xa815000061502ab,0xea642251b055f485,0x5f49242a16686a49,0x242a16689242a162,0x885429afd42c26d8,0x9b4480c9b49a4900,0x5145570050281400,0x1002802814001002,0x8005468028145733,0xc2a050f468140103,0xd1a1034e2fa28be8,0xa28a03f45a451455,0x714516917d145018,0xa0e26b895ea80c40,0x73496039419f0050,0x5010140a00145f4,0x10000426780050,0xa846a003ff46840c,0xba35249488d49254,0xc14d4928a1a85483,0xf790c86a16130d42,0xa7802a78000140a1,0x50b0000140a02c00,0x140a00a80140a016,0xcb61f7a3592a926d,0x569200a28a6e0502,0x8140a00080140a05,0x28002005028540a,0x8d428140a1502a35,0x93e007ce8d0818f] := by decide +kernel
theorem a10 : Q 80 [0xa2fb8a28aa8a68,0xa28aa8a689be28a2,0x8bcea8bbe2db9a2d,0x38aeea891e2239a1,0x778a143843e00a28,0xbde0514000540502,0x8000400011a00a05,0x15561502eba350b3,0xe0087e8d08217145,0xf4514515517d345f,0x45f4514554534514,0x5545345540621b9a,0x4b165083c0145179,0xc0028a00a80a0014,0x140a2aac0400004,0x2f468011a02a05cf,0x46a165d040e00bbe,0x14000000002eb8,0x10bd008002e78,0x18a163c207dc0171,0xc5bf16dc0a050000,0x3080140a0000200,0x5028140b5f8baaea,0x502803109ebf0008,0x4e82e7081ef079d2,0x169c042a49201248,0x59f405080a005194,0x90b2f058f519107e,0x3be90b0e2bf8aee,0x8542a49452548542,0xa49451214fc5f50a,0x856f17d428ace034,0x2a51464d50487105,0xe05be827f075c1cf] := by decide +kernel
theorem a11 : Q 88 [0x3678d,0x8e35f8d6e357da23,0x1a9c4768d3f68d2f,0x6c8ed91db231a3e4,0x63438cfe33b8cdf6,0x8ccf68c8f6dcc65f,0x793edb6e773d8657,0x193f1389c4e27138,0x9c4e271389c8e451,0x451249b6d191c926,0xd26d249b6df49965,0x28a0002a0281451,0x7dc0a05145ef0280,0xa80a05028540a8,0xd028140a28c7e150,0x31ba350c5e008de8,0xd0823f145545f4d1,0x7d145f714515517d,0x345f45146275461f,0x3461754062339a4b,0x16508dc2a000280d,0xa80001407e8540,0xaafa800c0002a054,0x18540aa8c1e99,0x8946c181d1a924a,0x982d28d49254c82d,0x3ec350a6fa925143,0x50a908bf2190d429,0x24c350bfe0500008,0x145028142a05468,0x140011a00a051556,0x1502e3a350b0e008,0xae8d0822f0281400,0x5405028a7302814,0x5028140a1502a340,0xa0008d000a00b7e9,0xafe0089e8d08227] := by decide +kernel
theorem a12 : Q 96 [0x1d9f1,0x2e6fe1d7dd03236e,0x44027228a6c9c8a2,0x222a28845508a23,0x3fa28a288eae3a78,0x707c9c1127228a2a,0xa28847104928a233,0xb8209288289248e8,0xe39fe03601126dc8,0xa26b4514554422a8,0x45119bd145144737,0x1cbf00393ec0224e,0x489af4269088a8c4,0x5508928845508a23,0x6bc911d871f1c5f1,0x389c4dbb1271389c,0x4e255d89391c8a28,0x96d1149449b6dc59,0x24db68c8e4d34934,0x936ec3878e0f89c4,0xe395271389c4e271,0xca9389c8a28e28aa,0x4a24a24db6924da4,0xda4da4936da32fec,0x37f8def89c4db846,0x4e271389c4dba464,0xe272389b748d1451,0x449b49b4996df492,0x6d26d259b49b4996,0x5d86ef1b9f1389c4,0xdb9926dc36f9389c,0x4e269cc936e91a39,0x14514da26b26d446,0xd726d26d269b7164,0xca4d34936d37326d] := by decide +kernel
theorem a13 : Q 104 [0x84720ff1389c,0x4ab8527106e413e2,0x7123efe255c28f5f,0xe93878f270efe3b3,0x8eaea8e8e29239b9,0x248e3e4aa387b84e,0x48a49237f8dde35f,0x934d24d248cae41b,0x905e413ec3eb803d,0x38a3c3924e207c81,0x70075f03a7aa0920,0x3f48c777201f48c1,0x2a81ffc5247f71fb,0xc7e71c5c0e0ea81b,0xdc6e71ade48327ec,0x4e270255185276d8,0xc32a361abe49,0x89247df1f5f400e2,0x9c48f9e00eee880,0x4924936827104923,0x5383212893461492,0x491f1f6c3df8f6fb,0x136ec48f2fb0f5e3,0xd3ec4aa0383e30ca,0x8d869f926d879fc4,0xe448f2fa129b185d,0x878f1e1f42551890,0x201c9f0ca8d86df9,0x26db004e27025518,0x5276240030ca8d86,0x979261dfc777c013,0x8045108e21124946,0xd08e211446870644,0x512684452514476f] := by decide +kernel
theorem a14 : Q 112 [0x47791cf9d036,0x440449b7228824b6,0x1115126d4514422a,0x84422a8451225d14,0x51476237c8d7c4e2,0x6dd89389c4e27122,0xec49c4e47226b445,0x25145126db676493,0x6da433936da4d36e,0xc467918f89c4917f,0x8464e26dc45b9389,0xc4dba464e26dd234,0x722457a2453a28a2,0x44fa244b936936da,0x433936db73249b6d,0x223c9b49b6d9dec4,0x4390ff89c4b38d27,0x1389c4e259c69389,0xc8a28b289a4a24a2,0x4db6936936936da4,0x936da32fec43b90d,0xf89c4e271389c4e2,0x71389c4e47228a28,0x924db690ce4da493,0x6924db6fa4db6ec4,0x2f90af89c4e27138,0x9c4e271389c4e451,0x45125126d26d26d2,0x4926db484f269a49,0xb6dd80009c4e2702,0x55185270186546c3,0x67c93646dc4e2702,0x55185276c4179206,0x171389c4e04aa30a,0x4e030ca8d86c7926] := by decide +kernel
theorem a15 : Q 120 [0xd89,0x97263f1389170a4e,0x271389c48b852713,0x89c88b8525145124,0x524076cec926d26d,0x249a6526926d249c,0x913898725d25bf24,0x4ca4938924fc92f2,0x45d223fc8ef24924,0x8df44ca89248cf24,0x9221c92490192492,0x43b92490be4c392c,0xe89372490f447be2,0x49f244bf924bb91a,0xe88c721fc10de42b,0x92492de4b38c2ad8,0x9c492be1124e8804,0x924da0915124917e,0x4825558524924957,0xda13b6253c947d89,0xb7624125b185c4db,0xb624fc937d812a80,0x907030ca8d88b79,0x2624bc927c113820,0x88a91449251b4222,0xa45122bd104aa911,0x49451247d1462248,0xbe25cdfc48780483,0xe46dc0224e4512d9,0x3914504454514422,0x28451229d145123f,0xc8f7489c91391452,0x44d45148b2914489,0xf249041051451249] := by decide +kernel
theorem a16 : Q 128 [0x31c4a1f2,0x85f101d8f101e36e,0x203c406fbfe203c6,0x5c4b6eabe2032d94,0x1e5bb676123cb690,0xcfb140e4ffe27124,0xfbec49c4e2713890,0x1ec49c4e47225bd8,0x928a28920324076c,0xec9b6d771c926994,0x9a49b7627bc9e7c4,0x9b8d271389c4e24d,0xc69389c4e44dc692,0x8a28928936da4c24,0xdb6cec9b49b4926d,0xb6e6492899113be9,0xd273d120c2698899,0x5137e0bb0f112899,0x49249d6424926bc9,0x52924924cb92490b,0xe4efa88926dc1cb0,0x2c384ebae49a744c,0x790ae9139ea44125,0x2a09209295128226,0x7d2882271e124dfa,0x26544dba49195244,0xa454b89921a30a89,0x28c088a8a28225b4,0x51d89af269f13892,0x67f624e26dcc9389,0xc480f624e269cca3,0x912da25b25145368,0x9ac9b4901db3b249,0xb49b6de49949b407,0x3b26d26926db484f] := by decide +kernel
theorem a17 : Q 136 [0x1b156f89c0,0x92abc616136ed8aa,0x72a7c1328c492001,0x80d8ed14db62a5ca,0x8fd89b76249c7276,0xc54394fe86240418,0x606c768a6db004e0,0x48a30a4e27624000,0xd8ed14c53b84537,0xe089d1182a288451,0x799c9251b5144144,0xa24a20a253394bf8,0xd8027044b630b09,0x4da21114224a2022,0x5b4518a2252b949e,0xa139427244d88a28,0xa451283d14492418,0x4c374141449251b4,0xa4728ff00c3d8045,0x126dc8a25b251411,0x44044b68a28a28a3,0xb146e517e2447892,0x89f624e271389769,0xf1203d89389c8c8f,0x22f33ec49451449b,0x6d771c9a6526926d] := by decide +kernel
theorem a18 : Q 144 [0x362cdcb,0x2fc4e265c29389c4,0xe27122e149c4e472,0x26bc2928a2893292,0x3b6764da4da4db6,0x934ca4d24dbb0001,0x389c09146149c4e0,0xd8ed14d91b7138,0x1228c29389db161e,0x9146c4e27024518,0x52713800363b4531,0x64e58fe27122e149,0xc4e2c5cb07c4e245,0x2b5cabfc2938aa72,0x7150e4e29dc5c292,0x53394ae523922920,0x328dca1f249281c9,0x27bc9269949a4921,0xdcb172c3cb07d815,0x9e282a7ca7f249c5,0x7f95ee0005279257,0x7e91829bc51b124a,0xe7258656fb0c028b,0xca1727fc9e78a10d,0xfb1381228c29389d,0xb6000000d8ed14c4,0x9256b959f3414904,0x2271256380537e04,0x9251392493692482,0x89249c09200a2957,0xe05005004a8d4000,0x5028be809000502,0x8080140a2fa013ee,0x8d4150557a350a89] := by decide +kernel
theorem a19 : Q 152 [0x1b17,0x8e5dfe2712ce36d2,0x59389c4e2712ce36,0xd259389c4a24b289,0xb6b9fe8a24a24da4,0xda4936da5db936da,0x4db6cef62ebcba7c,0x4e245c29389c4e27,0x122e149c4e27222a,0x22928a28922dbe92,0x2924db6973e4da49,0x34da4a44e27172e9,0xd19a25d2e3f124e2,0x566916ee5b3eaec3,0xa2492d5c92492cdc,0x9249d49249a49240,0x649248cae5cba2e1,0xdc1f24b5fe72c5b7,0xe25865a7965fcc03,0x27924971e5c3840e,0x89c496fe016de88,0x2492d1c9249b4924,0x14493b02496ee116,0xdf8227048a21144b,0x3f24946d45105128,0xa2882896cf89737f,0x16be0383f91b7008,0x939126b185449b72,0x28a44508a2880896,0xd14514514762d5cb,0x4fc488f125a3ec49,0xc4db992712ed3e24,0x7b127134e65191e,0x44b3f44b64a28b88,0xe89ac9b6de49b407,0x3b26d26926db4647] := by decide +kernel
theorem a20 : Q 160 [0xc570001,0x540000c002800014,0x300c2f000a480,0x602a04b0290931,0x3c120306238489ac,0x220301226b240c4a,0x460445251451309c,0x44545145147630f,0xcc37c4e24c2fd893,0xad26dcc9389c480f,0x624eb49a7328e44b,0x68984e4a36a29b45,0xf4726d24076cec9b,0x6de49949b6d303f6,0x307cc17c4e2712ae,0x149c4e271389570a,0x4e27228a2aa22928,0x924da4ab6b84e48a,0x4936da607934d24d,0x24da00600002a050,0x1fa4806038000018,0x540a03f500180005,0x40a03f517de000c0,0x65f38540a03f492f,0x1c2949a49a4baf00,0xc070000050000030,0xa001500310017f,0xe02a00a8bf700bdf,0xa5dfa90ba72fb,0xc009135801226b44,0x9b4220068c0a8445,0x8111724512f5c044,0x5451451471c4be72,0xf7f101e203c6776e,0x203c407880f19dcb,0x896f10196e766b2f,0x5ed2f3c076dccb9f] := by decide +kernel
theorem a21 : Q 168 [0x4a64361a0c061,0x8683219cf21a3b33,0x1e1a0ca41861b492,0xc194c361a0c06186,0x83092f1c927be4b4,0xfa4ea4910e09265b,0xd264bc8673c8a1aa,0x450d92494a51250d,0x80c294364841337e,0x30a866b82a199e5,0xdf93cea0bc90fe65,0x7c323d234d331d1a,0x9290c362491a8d34,0x9694912351a94512,0x65197f0d350a6fa4,0x931194e6990e91a9,0x2351a9491248d46a,0x524494861b12651a,0xe1a6a14d733d1462,0x327cd31ff632dcca,0xfc4994fb127129bc,0xc936e849c480f624,0xe269cc9253d0a264,0xfa25b451253689ad,0x1e514d936936db3b,0x26db4bb7265b6e64,0xdb6f24da4db492c9,0xb6d197d964c97323,0xd994c8765576b34d,0xcd955caccbeb2aba,0x59a496caacd663f9,0xadccf31dcd69be4d,0x6e67da5dbda637db,0xcda32f9248889949,0x8633874c5704c44c,0xa0c2690627c44ca0,0xbb0e48240649261f,0xc44ca493ac249018,0x24d24924983e6338,0x5094623a070c62fc,0x40b0c186eb910c17] := by decide +kernel
theorem a22 : Q 176 [0x1b2e0000d8f,0x18808d8700000318,0x809105b00235a26b,0x30032dced133dd,0x100305b44d65b489,0x15e6bfe25cdfc6bb,0x876383f91b704622,0x8e449b7228a6d144,0xb68a29135a2112da,0x28f29144c2745145,0x119fc035bc62037b,0x9c620d6700008d5f,0x1896e76310000122,0xb63105b01cec628,0x96cd60005b44b60b,0x6899de11448a7355,0xcd4fc045b0111382,0x25b1b184a6d226b4,0x4044b7a445369108,0x96d14794882da311,0x446d7351cd3f4e82,0xe0f939220a24e489,0xad145145368a2894,0x1e8a3ca28928a35a,0x28a25b0514489f24,0x946d34dcd2fc1d8c,0x3d82311449b72289,0x6c945144225b4514,0xda2112da28bdae91,0x44bd7451451225f6,0x349cd1fc4e2407b1,0x271389c4e2407b12,0x71391c480d12d928,0xa2893693293680e7,0x6480c994064936da,0x333ec68b9a1f8934,0x1f08c9c4db8cff27,0x1389b748c9c4dba4,0x64e44cf744cef251,0x47945ed745126db4,0xbcf26d26db6764da,0x4db6911e4936db73] := by decide +kernel
theorem a23 : Q 184 [0x1c7e71b9c5e0e270,0x7600423cc800001,0x8c4e1f385c058006,0xc782d8080018019c,0x1f3b24d072400c1c,0xf99c51245f8c462,0xb631003188c4073,0xb18ec6d031000031,0xd88c4000040001d7,0x708c2c23d8dffc4e,0x49bee36309b5667,0x637bcde7240d8e90,0x9b501101a2c363b7,0x2b0c74d86dfdb1bb,0xe6ebec4dbb126e79,0x3b6371cdbf270d8e,0x269022361cd5f707,0xd8786c7633fd618e,0x9b116fb602227024,0xb63624e84a6d6671,0x204404586c76e561,0x8e9b0d2e31188188,0x1802d8c400c62,0x3101cec63b194000,0xc76231000451d23,0xb48cdb736bc9c04,0x44e022c0844b6118,0x9135a2112da28f28,0x12030896c926229b,0x449ad105b462288d,0x1e6d3874d9fc0b83,0xe1127028a28a25b0,0x5191a28a28967e49,0x28da8a3ca2882da2,0x4a28a26b05144687] := by decide +kernel
theorem a24 : Q 192 [0x1d,0xae11284589c3461a,0x1c8022037b807678,0x50024000000180,0xa000c94000c,0x18089010276022,0x222713812031b12,0x74269599022c363b,0x72b0c74d86cfc8db,0x89c093b1c6c49d09,0xb566763a7c1271b8,0xd16649c4e0480c6c,0x49d09a566408b0d8,0xedcac31d361b1ceb,0xf3adf13893abf624,0xe275cc9d4e74be27,0x1271f9cae717ec49,0xc6f793ae64dc7599,0xb6f8da7365cd7f35,0xbc9355cd47d4d377,0x61c9349c90196ae5,0xf93a9a2fa932926,0x1f80cbe724a07269,0x246ef233c6bf3a9c,0xe9f3a5f607279c4e,0xde788dbf707c927,0x1d1e7438111b5e01,0xaee6b3c34ff9449c,0xffa460d9f363ce77,0xd2324e6f84d2c339,0x9d8668f82d3ca17e,0x4d0fe5186e0bdf27,0xfe0dce4638d6fb13,0x81272f8d893a136a,0xcced808808808b0d,0x8edcac31d361abc9,0x24e57393e6803041,0x1de189c49c8e0e00,0xd9f44184924968e4,0x924da493c924830b,0xc9249d99049246a7] := by decide +kernel
theorem a25 : Q 200 [0x252ca7a3a3cfd25,0x1485629248542cbe,0xc51248f2742c5112,0x4968f193600c93cd,0xd638924a4797a492,0x3c9d0b1449248542,0xc5125144da15144b,0x3f8c9b0068bcce85,0x151445f4514501e3,0x4e229e3e28a73140,0x789e0f4e277b8a28,0xc53b9c50180ca1f,0xa7d25ca46f8028a7,0x8f814502800eff80,0xeef028028145f400,0x10000876f8028145,0x5580183c5e528f0f,0xa17829a88d7028,0xc40a0500302ca462,0x6389e0e0eff000c,0x5594800001000080,0xc6626ac05188c45,0xf40a3101fa006310,0x31c4ef7077780009,0x89a0000200011018,0xcc4d5a43b9e1dbf2,0x4060301a60b2480c,0x6026c1626e03137,0x54da28941e0c308,0x34c151441351b494,0x89c04476ba44e0e9,0xd9e0988995227011,0x12a50480c9275485,0x480c1203c4c2694,0x4ca48019309246ff] := by decide +kernel
theorem a26 : Q 208 [0x1f0e90101efe8402,0x1040393807bb800,0x140a02400005028,0x900050296fd011a,0xd0a050296fd00b71,0x36800c16d0a2a44d,0x7148a290f6f50d92,0x28e0fc52550d9143,0x5487739a8f018544,0x8a57505048ff84c8,0x7b7a86c9149548a4,0x52286c3d9e286a92,0xa90edf34fe030a45,0x27a828247ba48241,0x23d7d20854904b34,0xa5490a4a410aa1a0,0x214d3750d05f7948,0xeec391de91ebe821,0x52410a9294041248,0x215216250d098602,0x15434008534bd434,0x28fe11cea549295,0x631495628f574866,0x94a333d1d6314b25,0x58cae9ba48f2f42c,0x51c4f4292496af25,0xa496480c92cdc9a4,0x91c7d23d5d2491e7,0xe1209c4749294041,0x42a8e238493291e,0x4e9330f4f52509cf,0x72d3d434165f0717] := by decide +kernel
theorem a27 : Q 216 [0x921523e,0xdc202844247d7a4c,0x8485482140002892,0x357e120f008a2822,0xa098a4b14a405220,0x200c98a1f4f01850,0x2605543e7c126435,0x23e5d23e9d2490a8,0x58a1a8549242a162,0x86a15242a16230d4,0x2a150a6b733e136c,0x3536e7fa14901936,0x934936a47cfa4921,0x50b1442a492150b1,0x442a48542c46d86a,0x42a14d6e67c26d89,0xb4480c9b61a69349,0x201f2e0000321502,0xac000016c2a05580,0x280a81522016c2a,0x5b709c0a89b51a69,0x34924d24da920104,0x8f8f482141efe827,0x7d208f770855350,0x85010aa29a8010a6,0xaba8680533c1cdd2,0x3e3d0428482707d2,0x528082492642142c,0x61f0ea1a10a02154,0x340085353d434029,0x7e0e5e0002802800,0x10000000100102] := by decide +kernel
theorem a28 : Q 224 [0xa00a90080f800,0xa02010000a10000,0x480a901520284284,0x9202e9042a804002,0x14d8781007080403,0xc0000a0501200e00,0x5028091000a050,0xa846b440a0065b9d,0x805b46b454a88a91,0x247d23ffd20904a5,0x491fee10a9209669,0x1294352152085010,0xa6bfa868313cb67d,0x476748ff74821524,0x10a94a8241435042,0xa3fbd04c3010a6bb,0xa868311cb5fe475f,0x28a7f38140a0001,0x2028be8140a29fbe,0xfbf48faf0281,0x400c0b0534000582,0x814035bd1a09bf24,0x5c01453f7c0a0500,0xc52140a2fa00140,0x12000829a00a01f,0xae91f9e01ace8d04,0xdb921e0002802807,0xe3802000fbf00500,0x6202005000010002] := by decide +kernel
theorem a29 : Q 232 [0x52a52a494a858,0xa4a8552a0be82ba5,0x2a528cd04f254a92,0x405d1f5f14707d2c,0xd0a80729def09371,0xe1b492d00c901925,0x439349249fa49242,0xa494a02092154942,0x4932a1a0047779b7,0xea1a014ff0937492,0x104a54904284821,0x4214216250d08548,0x40042e50d034c82,0x490410a92411d241,0x2cd215464048f2f4,0x94a6d3a8c805bbc4,0xdc21411dfd2411c,0x2402494a80085519,0x123c9d2529b3ea3,0x2016df103f098608,0xeee81ba41d8e0fa4,0x1188a41144b60c45,0x368a251b4228bcce,0x8c45368845b449b6,0x134a2854416d188a,0x23b7814000502809,0x1400051502f0280,0x80fa480b8002350a,0x5028be806cba350,0x54201e8515125e00,0xa2a05e0000240000,0x5028be8090002340,0x140a2fa01b1e8d41,0x50813a01893e8927] := by decide +kernel
theorem a30 : Q 240 [0x1,0x7f0000280a81560,0x2a055800050a,0x815000b6152db84e,0x544da8d349a4926,0x926d490774900824,0x8041008fc74a1a12,0x46b08508587c3a86,0x842808537fd43402,0xade0f3e04b2a0de1,0x67000140b2fa021,0xda140000a0597d02,0x2000a05012028165,0xf4037de52800c155,0xe8515123cba95295,0x24a542932a92a152,0xee92528cd06f42c,0x950b2fa92407d1f7,0xe49eff354ec3a150,0xe53c1e126f7c369,0x25a01920324aa726,0x92478f482419c208,0x5494a02002c54e42,0x9331434008eff37,0x9d43402a7e0f0e92,0xbe9240209240209,0x42a47dbc4a1a10a,0x9042a42c4a1a130c,0x429bbea1a0152f0,0x94f4a59505749242,0xa16286a152490a85,0x8a1a85490a8fb78a,0x1a9868542cbec24d,0xd786d24b42920324,0xa8f2692494700515,0x4f02800046a1400,0xa0517d012000a0,0x5010028145f40373,0xd1a82a0aaf428a89] := by decide +kernel
theorem a31 : Q 248 [0x150,0xd714515594d94514,0x540bc55453451454,0x31d53b3ce2f34cc7,0x19aa85fa12f2fbe9,0x39e4b78140028a86,0x78000a2fa0240002,0x8a02340028028be8,0x8d4280280713a35,0x847a14544b3802,0x8a8278140002350a,0x2400140a0200,0x5028be8070fa3505,0x4216e85151228be8,0xbe8a28aa8a68a28a,0x28aa8a68a28aa8a6,0x8aa80ce1734962ca,0x4af8028a86381400,0x2356200005028be,0x8090005028080070,0x7a35054215eb1c51,0x20217e000b000042,0xdc000000e0f00215,0xe12402bb120214e8,0x4fa12e108f000140,0xa15084780000a050,0x16000a050a8400a0,0x6843cec0381d197,0xe4a970a89255e011,0x41150a4529022880,0x80326292c0614098,0x1552504990d4907f] := by decide +kernel
theorem a32 : Q 256 [0x921ee9248249209,0x4a9295242929247e,0x7a868491e1e733a8,0x66b82fdcadf6192e,0xe00a05000140a024,0x28000140a0240014,0xa02428140a2fa01,0xcbe8d4150877a145,0x44a19a490aa58a32,0x80692150a9047514,0x652a85433199e8e9,0xce3a72bc6477aa7,0x1ba62bba5c7c750e,0x740397d775747df4,0x91a1252a00215251,0x908246a52a868091,0xe7e8e4f51900b874,0x37c21411f5d2954a,0x9242a16286a15249,0xa858a1a85490a85,0x8a1a8542a165f612,0x723c36925a149019,0x25bf934923e7924a,0x1ce86fa430203066,0x11e4869920018912,0x4da0924f372613c9,0x214a4936c269c852,0x400c984923e38140,0x2405028140a151,0x2a350b2fa00140a0,0x2005028be8071fa3,0x5054214e85151205,0x145600011a80a050,0x28140a28142a2546,0xa94002801000500e,0x3746a0109f428a89] := by decide +kernel
theorem a33 : Q 264 [0x90428482,0x15219a492410a10b,0x1286842808550d08,0x215222e826180853,0xa7d43402c3e105e9,0x15f492150b14350a,0x92150a7fb9fbf143,0x4f6fd50a9229e854,0x11d02f48a3c44fd1,0xf86a59a1eeb342a,0x14f573c7e1dae74b,0xc34ce7d50a633980,0xe5cb960e4efea4c3,0x904e922ae9042848,0x215008008550d092,0x64215266226ea1a1,0x2cc0429d1ea1a015,0xff081f4a5492429a,0x867a162961a8597d,0x52a490a858a1a854,0x90a858a1a8542a16,0x5f612743c36925a1,0x49019257b9349240,0xba48a7a410a12085,0x492640400429cfea,0x1a0042a86808548d,0x8897a8684f6382bb,0xe101e9228e10a124,0x900924c8405080a0,0x24a4a9236224ea32,0x8e778403a27e8244,0xdce7f0201112f089,0x3e8c3100fee88fa2,0x2e887a4013124044,0x92441f48c243fc6c,0x6134a42807f79faf,0xa1ecfca00f4f3c5c,0xe6f866ff28c5f05f,0xf95cf07ef25fc7e7] := by decide +kernel
theorem a34 : Q 272 [0xd91df475f1389c4,0xc38d271389c4e261,0xc693914494498513,0x494492994c926db4,0x9b6d9d936da4db6d,0xcf6473d1c7c4e271,0x389c4e271389c4e2,0x7228a28928924da4,0xda4936936934d24d,0xb680281400050280,0x90a05000140a2fa0,0x2350a00140a02005,0x28be80763a35054,0x237e851492520850,0x9042a48afa491574,0x10a1208548214216,0x250d08549236e10a,0x9235f11a750d0966,0x214ebf50d00b278,0x423a48519a30e858,0xa586a165f522be92,0x428cd0d742c52c35,0xb2fa9233e8548cb,0xc463e1a9668542cb,0xec24eb786d24b429,0x20324b1f2692483f,0x28a8c3800046a14,0xa00028a82781409,0x52165f4002814040,0xa0517d00eaf46a0,0xa845fd0a2924c011,0x31411508996292c5,0x2902288080326288,0xbbc0614098155116,0xf04990d491674020,0x92410a10b1286842,0x808550d092642152,0x66223ea1a12cc042,0x9d4ea1a0162f0837] := by decide +kernel
theorem a35 : Q 280 [0x6c92,0xbec4db89c4ed924f,0x491c9db126a096cb,0x1aa0436db204e271,0x391268c2e2504365,0x8d5021b247e91be4,0x9c8228a08924a36,0xa29165144404a28a,0x26b45148bf12e6fe,0x489dd43236e45027,0x224db91268c2a28a,0x28222a28a44d48a2,0x8a28a290fa42f92d,0x9227044b7a126844,0x5451260445451489,0xa9108228a41e903e,0x4b649126dc8e2512,0x5145124d451489aa,0x4451451d91ff47df,0x1389c4e265c29389,0xc4e27126e151c8a2,0x4a24ca88a4da4da4,0xcb692c9949a40649,0x3280c9b6dd91ef47,0x9f1389c4e2537992,0x71389c4e269cca39,0x1449449a51359369,0x36934da4b2652690,0x1924ca0326db4c0f] := by decide +kernel
theorem a36 : Q 288 [0x364bbd2e7c488f13,0x89c4db992712ed3e,0x271389a7328c8f22,0x8928936a26b26db4,0x964d20324994064d,0xb68c8fb2081389c4,0xe27224d18543658d,0x5021b646dc4e2713,0x91268c2ec9639390,0xc29389c4e27224d1,0x8543658d5021b25b,0xe96be271389c49b8,0x54b3d2bfc4e25287,0xc4e499c9370a927f,0xa4e48fd22f2521f2,0x4d483c524947fc92,0x51ef24d477c964ca,0x4d20324994064983,0xe8e7a59e963a57fb,0x24fe92fa09238a49,0x392b74abd0489d02,0x52a7d2348dd29fd2,0x325297449a928f61,0xa3ee8f3a475cd502,0x60ba38fb1389c4e,0x449a30bb64104365,0x8d5021b124a50e93,0xfe88138949dd048d,0xd140924926d2512c,0x9248809249265249,0xd926fc4e04cba126,0x8c2ec933a4bfb130,0x6150c96cb1aa0436] := by decide +kernel
theorem a37 : Q 296 [0x1b26ae9a7e265c6,0x9389c4e27126e349,0xc4e27226bc6a2892,0x8928925326d97d26,0x9a49b6d249b6d4d1,0xf2499fa2532f44e4,0x92ccec9128b26f6e,0xb0993a928f792503,0x93aa67eb029028f6,0x8b09a66fca3ce4ff,0xf29265e920926524,0x933a689489c0dc09,0xce6264e493ef3924,0x9c4e4c7c975317ce,0x924e256697fe25d8,0x7249252ef249249d,0x49909269249195d3,0x1f4c3dc1f2725efb,0x12c34b9f98327924,0xa62e98782092b1b8,0x9c4a60e825ef9024,0x926d249449a49249,0x24ec2c08124a5fe9,0x7be409c8028a2b1a,0x8924a36a28a44d45,0x1249451445810451] := by decide +kernel
theorem a38 : Q 304 [0xd93cf4,0xf1f129dfe849c4e2,0x75a4e269d09389c4,0xeb5179df428a24a2,0x4a36936dbe934d24,0xdb6f24db6a68e994,0xa5594493b74a5593,0xa751328d49cba8a3,0x3a9f5d2ecbbc0e13,0xa53872d5ca1fa5c4,0xf493b7496ed24932,0x92491b5306251d77,0x9eb81389d7c4dfcb,0x4f285e388fb274fb,0xb252262cc83535a6,0x26264fafe6132537,0x724b472539f25cf7,0x4e5c1a9a762753ae,0xc75d9775dd1f5a21,0x34536f44b3f4538f,0x45c478614e1d37f8,0x537784a7094e1c5d,0x3094e129c2538716,0x9b7a6ca69b29a6f1,0x653c5db6f38b29e2,0xf17804d9c90480c1,0x3800b33b244a2c97,0xb3de0709929ab928,0xff9259b92e9ba6ce,0x3021029d774584d3,0x5f4d3d1f72cbdc47] := by decide +kernel
theorem a39 : Q 312 [0x283e93eaf9227,0x248a28a2914538f4,0x51251b494514da20,0xa28928a82f940f00,0x609177b75baf548b,0xcb67d540f1823da2,0xc26a03f291396bfc,0xa7fe100106d76eb2,0x1ea90f94cfaa7fe3,0x2123da2d3f709f2,0x90b94bfce2724fbc,0x9c4a7be89c0e6d24,0x4a2c97b3de070992,0x9e7929779251b92e,0x9ba7df9bc0f8d02e,0xbba2c269f3a78e97,0x3945ee23ec9efe6c,0x94094b320f8d6d32,0x26264faf7613253b,0xf253d724a2725cf7] := by decide +kernel
theorem a40 : Q 320 [0x928ae80480010,0x499c865227037027,0x398a3392557ce764,0x328be89515c42450,0xb0599d9225164ded,0xd6132752526724aa,0x7275430051ed1613,0x513f9497ca9fe428,0x8e3379177b09ea97,0xfa86e53beaa23ef1,0xed134584f94bdd43,0xf29bf950dd247244,0xe09102a28929228b,0xcee8a24a36928a26,0xc88924a2142f4e5f,0x22ef613d523f2ddd,0x41fd542fd53d1345,0x84f948dcb6f509f9] := by decide +kernel
theorem a41 : Q 328 [0x4,0x92a4fa92e1602824,0x94912ef392251449,0x29eb924924da4924,0x9b21249248140002,0x1400800280034,0x932f0a849457849a,0x1b34866ea6a91e33,0x2aff5d5234d523d1,0xa90a92164961a6a4,0x9251436115a1524a,0x286a1529644c9e1b,0x92d0a0930d42826,0xa54900050bc124a7,0x4e492492092ea2dd,0x6137757528774b8f,0x7547f775596dda2c,0x26a43f293f970ea3,0xbf3b000001667648,0x989928b44264ea4a,0x4ee496fe4ea492a3,0xfa8ee9604a489779,0xc9728a2494e7c924,0x926d249269241249,0x249517c004247b45,0x84d46fe526f2adf9] := by decide +kernel
theorem a42 : Q 336 [0x152f00a0a1e,0xd16a9384d4ef4a9c,0xaefe551f00880f68,0xb545c26a73f294ff,0x2a87805208f68b54,0x1c27ca52e573f2a7,0xfa254f7e4953bd45,0x39e73030d4df535d,0x4cf01294e6a521d4,0x4f450489531f9c92,0x80e4a513e74ebd35,0xf4cdc952fed25860,0xb0c942c8c352dd86,0x492a5792000a2382,0x494f7c924924949d,0x45bac26eeaea62ee,0xa93ee95aeeeb30cb,0x368b09a94fca61ea,0x4b959fcec060000b,0x33b244c4c945a213,0x2752530724ac7275] := by decide +kernel
theorem a43 : Q 344 [0x55dd6652adeea75,0x94ebab3aebaf1bbd,0x3e8bbae8be9e8be9,0xe8f28984e8f2153f,0x54dc00084ab3a0da,0xedd6aafea96f964f,0xa824504e54fc1228,0x270212aae1667648,0x90d937b553d54727,0x5252d724b1f27500,0x108148b5d84d4dfd,0x52cf2c5f5048011e,0xf909a9afca58e587,0xf2a9f800281ea978,0x511c54a17aa3ea87,0x849f7a76e9b3a67e,0x9403e8b7584d4ff5,0x33f5d531f4afcb97,0x2c1f5d553700840a,0x3da2c26a7bea95b9,0x5ffae1050b60000b,0x33b2449ec945a213,0x275252af24af7275] := by decide +kernel
theorem a44 : Q 352 [0x4156fc0c0c409,0xa0a1102683847159,0xf88134140c0558f8,0x81341c539230e020,0xd20830d061a0a00a,0xa0a00aa48301561d,0x5524192540101e,0xde21ed5d315f2b6,0xfb5da820ab6e0811,0x2682a204d0708e4,0x409a0c2602abfc40,0x9a0e29c24104020d,0x20830d052aad788a,0xd380abb80daedd6e,0xbd4c4fd75569c40e,0x5f855bc1eed64356,0x7f9311f9e53292ca,0x2652b2e928ac3a89,0x94a2aef1339334bb,0xaf4bc6eeb21d3a98,0x7e5f3d3aa4acba51,0x2493292ade9246c0,0x6251e9f8eebc21c5,0x63e7261b97bf3991,0x5878929146645345,0x19901c982eeb8243,0x7924c2f0557f079] := by decide +kernel
theorem a45 : Q 360 [0x24affa493,0x29257de249465289,0x2aef0371771d71d7,0x3535fcd6f9aa4afb,0xa5124ca4944956f8,0x7b88b8138af7ce4d,0x77359e7292495e74,0xa24a24924a06e2ee,0x3ae3ae6a6ab876f3,0x5495e75124994924,0x6c5124943dc0dc57,0x7e04e726a7875f39,0xd12bae4c5a2536d1,0x944a2c9bdbac264e,0xa49a4e4ea4eaaebe,0x40c051ed1613573f,0x9347f9e62105569d,0x82c054789d082c5,0x1597420a9021b048,0x60ab7e0ea633980e,0xea0ea93c4e9248d,0x4e5fa4943dc0dc57,0x1e10e7262f97ff39] := by decide +kernel
theorem a46 : Q 368 [0x2458de24a2,0x8cc8a3314d146609,0x1940c4c10d821307,0x924df7056470794c,0xa4ca4a28ca4b1fa4,0xa2c6e928a32b2663,0x3a90dd2bb7584e9d,0x4def101e9d528926,0x5249029250f70370,0x27162f9c9bce1ffc,0xe52492c4e944944a,0x28940dc5dc75cd66,0xa6db878f35496274,0xa249249989250f70,0x37161f9cce4daf0e,0xfe732280c0561752,0x289cbc51991021b0,0x576084c1d4da7365,0xc1581c1d64585e28,0xcc9538a332204f60,0x86c10983c9b3e6c7,0x82b0783cc8b03c92,0x2e83017d5e33248,0xa20c0698cc4dc05,0x12da6c180a6e468a,0x29c7834c8f172505,0x368a29b2d834829b] := by decide +kernel
theorem a47 : Q 376 [0x4516d7519,0x914512519ddc8810,0xd8213056cf079393,0xce270566f079916c,0x79148b4519910313,0x436084c1d49387c,0x15a5c1d526532928,0xa24928a24a28b266,0x33a989d21b4d84e9,0xd4e47385e9d645af,0xe44a28cc8b488189,0x821b04260ad6e49c,0x1e0ad1e0b9ee92d5,0xe924924924933a65,0x227037027398b539,0x2703ce410569f041,0xc0838760c0569707,0x730180c24180ad1e,0xee60248a4180832,0x2d0eb3facef166f9,0x1c701d880c180da3,0x3924070301a5667e,0x6332030180f30d64,0x929cf834acbf8b92,0x82abf924d3283482,0xb2ba4b1fa4924904,0x91b144943dc0dc09,0xc593e726ff881f39] := by decide +kernel
theorem a48 : Q 384 [0x5d,0x7d2052531ed16bab,0x84d727e4e77e525d,0x3d24924923624925,0xf703717478139c9,0xcde213ce645cfe40,0x640699245cde03ca,0x92034c9172f05727,0x6480f2a30d4922e,0x3eb8bae1f22aac80,0xad9f018b17829b66,0x2b24060301a5707e,0x633161f80c57bc18,0xd2cab9f13af0695,0xbff17250558f4cdd,0x6f761c941a415bbe,0x45144a2d1466440c,0x4c10d821307924e5,0xf056e70799248b03,0x22d146644086c1bd,0x821307524e3f0568,0x70758a54a4901d01,0x80c9a440c4c1e417,0x7fc1e4938dc159fc,0x1e62dbf240703240,0x602b0bc06124a74e,0xc5afc1561c9062d,0x5eeef86dd613d753,0x95ce2f5a7d677d75] := by decide +kernel
theorem a49 : Q 392 [0x251,0x78f5132977f4945b,0x7d44ca46c5e9e2c9,0x98cea4374aed79f5,0xe5e9d4eb7119e9d6,0x45e3e29015015b1d,0x48b4519d1028b06f,0x6084c1d493abc15e,0x1c1d524945124923,0x6031250371770271,0x71f9a9d4e22bcd52,0x8929524928a24944,0x943dce604e2e2f39,0x3a7c44f9ca5dfd25,0x1449627512bef124,0xbb7c585d75f8974f,0x575d276f15974cfd,0xddf0dbac26b9fae1,0xfaea74b888faea92,0xeee94492491b0189,0x287b81b8138b9bcd,0x4e8f10fe6a932925,0x16d7513299494512,0x514593319d49ee90,0xda6c274ea743886f,0x4ea92ede9449246a,0x4a48943dc0dc5d9e,0x4e2e5e73f885f39] := by decide +kernel
theorem a50 : Q 400 [0x92ffe92497f746,0xc512492651b1448d,0x35c51228a54589b4,0x5e7745b35b99e8a2,0xbebc30afdebf3c2b,0xefc25384a70d3094,0xe129c253857d74d9,0x4d36534d94edf4a7,0x6a68e80482142482,0x4a20a25140dc75c5,0xf3e6b353b5c48f9a,0xc8be7809480c8825,0x2404769435492252,0x34a428320301a54,0x9630d49009009202,0x4404906406204360,0xbac1d41d5d3b3c15,0xf1c1d645f1e20e35,0x2011252404769292,0x244c06948504980c,0x695259049228a45,0x228cc5a28ce88189,0x828b04260f249d8e,0xaf7e0f294492efe,0x925ddd449451248d,0x8bdbc4940dc5dc75,0xc5ebe6a75f88df35] := by decide +kernel
theorem a51 : Q 408 [0xc400,0x9275dd7ad04d30be,0x9807477fc711c000,0x18570004e5d66d,0x7ad3b2e88697ff47,0x97a611dc4f713c06,0x15c0028a9af1a75d,0xd7ad10d2fee8f274,0xc27fcdc474984749,0x24a2905ba1524928,0xa1a8549214d71435,0xa6d14538f86b4db9,0xfe8a30d351a516cd,0x259b2b25366134d6,0xfcd9582764a6cb0,0x1f09a4b5ffcd299b,0x9a534d5e5f7d299,0x4d7ef48d3583f469,0xa981f51300f11a8d,0x48d469a4b4a28923,0x62892fee998538c1,0xbc850a6b05e0a69e,0x85141057e74a5958,0x274c0fa4c9b14492,0x49946ca4b8a2492f,0xee8d8a22494a8b13,0x64b02e8072fa492b,0xefa35328d46a951b,0x214ca4cb2c07a601,0xd24c82cc31249451,0x240c881c85141061] := by decide +kernel
theorem a52 : Q 416 [0x28,0x400005400a050,0xc2b8498b7893b789,0xb39beb34866b14e6,0xb07e7ab9e3ee27b8,0x9e9316e02000091a,0x124928ebbcf5c62b,0xe04e306e7a79e2f1,0xc4748d358a748515,0x1a9311ea2617e1a6,0xa15249450d845685,0x492362869a0c4ebe,0x1b0b13e850535f8e,0x7ba01834a625c00c,0x2000018570812,0x4a74e49289621c67,0xeb781c8633609c66,0x7a38cd877713dc4f,0xa00a0000002ee,0xf36bd6886988f4c0,0xfa3cfd30df03bb88,0xfb310f9b01400081,0x667619131327d7bb,0x992c0b92c3f9279,0xb92e7ba52cac3ba6,0x1bd249622c525352,0x4928a1a3b15a1524,0xa28e23a1492539f9,0x2d24b24992ca4d29,0x8670281880009880,0x2800300060002289,0x99a5f5caecbbc0e1,0x39580f94f07a5c4f] := by decide +kernel
theorem a53 : Q 424 [0x5000000000a,0x34c922d5ed04d6a9,0x8df47cf93aa4c6fa,0x49242c50d42a4924,0x2c50d42a485511b6,0x1a8548d709b61a9b,0x25a149549428a49a,0x4da0500008014002,0x85424c638000a800,0x2a4af3c4ffcd0d9a,0xc6b9a433753e3c51,0x7d7548d358d74854,0x932a4361a6a49251,0x436115a15248d8a1,0xa8548d915df86c24,0xb42829fbc350a09a,0x95498c701000048d,0x924943dc0dc633e,0x4e727c38a1f3908,0x249318e121404124,0x9250371771d71d73,0x53dfc5079a800001,0x5000000a0002c112,0xda5da21ad51eee9,0x8bf075498bf4924a,0x286a1524928a1a85,0x49214d60a86a6d0a,0x91ae44dc35364b42,0x828a6e1a5b069055] := by decide +kernel
theorem a54 : Q 432 [0x49249250d08,0x54991f49450d0804,0xa28a1a10900a0502,0x8ac878002a10140a,0x1404800a840500,0x5495ff56bd417357,0x66b22e6bacdd4fff,0x3f9f5d40a2b21e00,0x100200050a84990,0x7005495f7569d40f,0x36d6690cd63dcdd4,0xff73f7f5d52641d0,0x48241272fe1ee22e,0x4e31ff393fbcfd7,0x9ca469ac7ba350a9,0x21544ac34d429aab,0x49251485240a86c2,0x91b22bdf214acfa8,0xf186814a80c7380,0x14001048f69168,0x2698ef5ca3f1e720,0x140000a00639c01,0x1008241b4bb4eb4e,0xb5aa3efe6a050000,0x80140015080a0009,0x2a4ccc686cd5d9,0xa133753e9c527a75] := by decide +kernel
theorem a55 : Q 440 [0x125521524ca,0x3a86b28549251485,0xa924a8321a6a4c2,0xfc8b17c8502a27c4,0x2834821500008000,0x2a800c2b80aa8b0b,0x82a17a8c9fb21b64,0x86cea823a05ecb25,0xfaea9327e0200048,0x24cf8d0ca1ee06e0,0x4e73193740fd0279,0xca469ac97a492514,0x3614924a286c22b4,0x2a491b143614984f,0x9160f86c24b4282a,0x13c61aa0d2950000,0xa80000059120d,0xa5da09ad5203e991,0xf075402085110090,0x499cda1940dc5dc0,0x9cd6324e81ba01f3,0x59192792405d0602,0x6c164901441809b0,0x590145360ab01360,0xa0a2f3b8313609b2,0x325c9414da289b25,0x55551a924a286a1,0x51a924ca8991f86a,0x14df5248536286c2,0x9308f22c0f0d8496,0x850541f86aa0d295] := by decide +kernel
theorem a56 : Q 448 [0x490c2cc3c86486,0x9a0c06184192480c,0x6129d6e1a0c9018,0xc30d06624187106,0x4b8a7190732fe082,0xcbb829006440e11c,0x8803222410714e48,0xb2de08221208540,0x555659c2a000150a,0xe2a0000015c6c605,0x500002a05400619c,0x2b8b84e055165754,0x8a09291a6b2be90a,0x92514350a8549251,0x4350a854931df21b,0xd352364593e1b09,0x2d0a0a8df0d42826,0xa552965655d329e9,0x24850182a1a3342a,0x49251434762b42a4,0x902a1a854a591647,0x86d24b42824cb0d3,0x41a41540a00a0001,0x28018e74850050,0xa8498c70054963f8,0xa2f9a1b34266b2be,0x6ea83b8aafaea006,0x2a006080000a,0x80400030006a2c6e,0x9228314571986dd,0x64319ea3341bc66c,0xabeba8000600a000,0x2810241b4434c,0xa3ae520ce994f079] := by decide +kernel
theorem a57 : Q 456 [0x91a,0x6b31e8d492429b14,0x3614924a286c22b4,0x928a1a854a591697,0x86c24b42824c3550,0x694aa469acdba352,0x49622c50d3524928,0xa1b08ad0a9251435,0xa94b22d1f0d8496,0x9325541a52b2335,0xf12d240446940794,0x948948b4793203ca,0x44c069848921a8d4,0x92514361e51a8d46,0xa3532859642a586c,0x292514350a94b22d,0xf0d84968504986a,0xa0d295468a734924,0x2c50d851a8d46a35,0x32a590a961b08ad1,0xa9251435252c8b3f,0xc85024c355052a6b,0x34e69a6b32c32c3c,0xb33e69ac9b09b0ea,0x6b23361de15f1d67,0x785987355b751fc7,0x62b15b2eecb2ce8d,0x490a6b32e9251485,0xa9246c52142a46a,0x428b24350a930df2,0x2cdf2140a8ef0d54,0x14ac864921b08301,0x84a60c361663e490,0x180c30d06483b041,0x599c184a75b86833,0x3a0c3883308e320e] := by decide +kernel
theorem a58 : Q 464 [0x40249208508599,0x4402093390ca06e5,0xee04e6b19df250a7,0x9aa5484924825344,0x12c829139cc77fe7,0x319d72509f9ca685,0xd248553435248551,0x43524cffc2588789,0x6af803264a4bbbe1,0xb7584f5d59ef673d,0xe7425f5d524d078,0x924a259b4140dc0,0x9c681e7319c7437d,0x8f9ca4cffa49249,0x249699489c0dc09c,0x67de33ce4a10f1cf,0x7919ef9249149149,0x229233ce4c80f281,0x2612a4364677d9d7,0x673e338f240700c1,0x56026c164901c0c0,0x4d82c80c055809b0,0x504961fc18b53826,0xb37e4b928349249b,0x250555532924a28c,0xd3ca492651b14652,0xa90cd328d659b780,0xad3f19a754ae760c,0xd515c84166bf6ab1] := by decide +kernel
theorem a59 : Q 472 [0x85492490acaae,0x294a152485485162,0x8c9a9311e933015b,0x3e52b290f1542c05,0xa0786a1720a80004,0x2a10000602aa,0x2d8e092a28aec86d,0x921b3a8cd04f6598,0xfd750a8000400002,0xa100006a2d7e092a,0x347ec86d921b2d23,0x8cd0c7659b7d7549,0x965a474ca4c9b144,0x9249946b24b8a249,0x328d8a2c4c4ac841,0x68dd2a6fb9630080,0x45048b5f931468fe,0x2648086c10983a8,0x2d17ba85f82cd783,0xaa4a2ba012010082,0x4ce43291381b8139,0xac689c942de6a934,0x7e80480010499c90,0xca44e06e04e346f1,0xa1f250af8e7b820b,0x45e0e04200c05a27,0x40181024180b43e0,0xaccc05400ab24940] := by decide +kernel
theorem a60 : Q 480 [0x9,0x2185a9f90d365301,0x90830c20c86c9018,0xc253adc34192420,0xc061841994bf05a7,0xf86831a97c538c83,0x9a8f91a879045640,0x6026a90161a88480,0xc50d8b7bc05a7f51,0x4354b740561a8082,0xb4ee9600832204d,0x40e11c88100c8810,0x41c539202d3782c3,0x91a67042a02aab4b,0xe000005715000000,0xae36302a8000aa35,0x9400625d1ac92c0a,0xa2dde98605054af4,0x8000041267219489,0xc0dc09ce634ae4a1,0xdf3948d46a492162,0x86a1524928a1a854,0x9216286a1529645b,0x9e1b092d0a0930d5,0x41a52a00c4200301,0x50006150a0003015,0x516df04951a17643,0x6cb49ecea33435d9,0x669f5d40a0000055,0x10005005496,0xd7894683cd0d9a43,0x375350cf65997d75] := by decide +kernel
theorem a61 : Q 488 [0x1234d6a9d214d493,0x2a2361b0a3524945,0xd84569246c50d35,0x23645cde1b092d0a,0xa9ef166850694aa,0x469ad67a492aaa65,0x446c359492a928a1,0xb092d0a9246c8b97,0xc36125a46c50d641,0x53be3d8e850614aa,0x4d63a46a49235289,0x2525092352468314,0x61a4a25c9d46429c,0xe82c7091abf4a1b2,0x324052901e524a4,0x5cbd480d32406480,0xf2a30d492546a492,0x8a1b0b0d1a85351a,0x8d4ca36428d86c29,0x246c50d3523645c7,0xe1b092d0a0a9bf16,0x6850694aa350a921,0x544ac361429aab46,0xa351a9946c851b0d,0x84568d492362869a,0x91b22e2f2140a9af,0x186814a9ad5b9a69,0xac9b09b0b0daaf34,0xd64d63de13611592,0xd9358a7857cf5c3e,0x16a7cd56fd4cf6a1,0xd666b4eecb4bf21b,0xc92980c84184a60,0xc3616a9e49210603,0xc20c32484105707,0x6129d6e1a0cca63,0x82c38683308e320e] := by decide +kernel
theorem a62 : Q 496 [0x12085085492,0x89440048d0924940,0xdc5dc6bbe04e6a88,0xf8b8f350904924a2,0x8820924a1ee731ae,0x78139ca22e2dfce5,0xa9364e928a4a90a,0x926c7e361e928990,0x78ca898b78974f8f,0x13aa1eeef86daff6,0xb7dd613d75443c5b,0x7d7549b1f4924925,0x124a1ee06e362f1a,0xf7813441c5af9c80,0xd878005000a00028,0xb0448f6836886,0xb9487fa6c1c1e646,0xbfe49149149246bd,0xc192452407952292,0x591aef6b9dadf924,0x602ac04d82c9203,0x1809b059018c7f8,0x2ac04d828318af06,0x2e8e09ad6b92e4a0,0xab8ea83826c94155,0x546a4928a1b0b0d2,0x48d8a1b08ad1a8d3,0x5acf4ca6b1e431ab,0xf48d9173f86c3aa1,0x4153fe2cd0a0ea95] := by decide +kernel
theorem a63 : Q 504 [0x91a6b6ee8d35,0x32a236246a46a34d,0x25a514491b144994,0xcc8636be8535560a,0xa4f10a0a54000002,0x80058800000db570,0xbafaa3ead69b6f44,0x34d63ad5228faea9,0x36de9042a410a925,0x2a012868493210aa,0x369e130d2eaea1a1,0x5170240120024bb7,0x849249b678daba89,0x281b8da3c09c6afe,0x6a89f8bbf35498c7,0x10aa240240048d0,0x924943dc0dc6cfe0,0x4e6a89b8baf3549b,0x6701001235240049,0x287b81b8dafc6cde,0x4d12f173e72daba,0x8249407b45b69ed,0x9784f9449f991b47,0x9011102689246cfd,0x81092366e0b65e0,0x15628cc881354480] := by decide +kernel
theorem a64 : Q 512 [0x150,0xc40a3102a00301,0x50050055000180aa,0x8bc7924a8dd3b37b,0x65baf67519a30ecb,0x72faea9374e02482,0x1444804126721944,0x5cbdc09cd6373e4a,0x2ff35469adcba492,0x14d8a1b0a3524994,0x2c52c350a6fa9251,0x4350a94b22f0f0d8,0x4968524986aa0d29,0x5028000480a000a8,0x4990004001526663,0x4366aecd099baa2e,0xe307d3a8000000a0,0x60000051a64916af,0x6826b54dc7a45bc9,0xd400a840500501b8,0x7480142a126c9c01,0x525dfe2a7e686cd6,0xdfcd6adcdd515f17,0xdf5d40a000100001,0x500050a8498c7005,0x497778a9b9a1b348,0x66b54e6ea8ab8bdf,0xaea00140080000a9,0x2ede00a805424db3,0xc54bcd0d9adbb9a4,0x335acf453c5e7d75] := by decide +kernel
theorem a65 : Q 520 [0x5000000a006e1c,0x18005000162031,0x17b7559d06d2ed3,0x80e9d6b548d7eba8,0x904285124050123,0x424924a06e2ee37f,0xf08735469c6379aa,0x350a6a499511b0d8,0x51a6b6fe854932a2,0x361a8537d42a5532,0x8d98a361a6a46c8b,0xd7c36125a141557e,0x2cd0a0d295002a10,0x140a00a02a101401,0x523404a02686cd80,0x1cd6fdcd6f5d19f1,0x89e1d40140028005,0x370e000c000588,0x18b7ce17a7555d0,0x6d2ed37de9bcf5aa,0x465f5d4042c48214,0x289048d0937ce924,0xa06e2ee37bf1bc79,0xaa31e30fcd524ca8,0x8d86c2f9fa34d6df,0xd0a9265446c350a6,0xfa8546aadeba6537,0x9f318de3a46c8bcf,0xc36125a141553e2c,0xd0a0d29514515baf,0x17115570aadbbf14,0x515a4f171155708a,0xab14555aaaaf2e69,0x2d5c55476edcd659] := by decide +kernel
theorem a66 : R 528 3 (p [0x480480402093,0x390ca44e22e04e73,0x1c17251bf9ca46a3,0x52490b14350a8d49,0x2429b1436142a494,0x50d42a52c8bdfc36,0x125a149261aa834a,0x5400280100280280,0xa840502800548d01,0x809a1b3600735c0,0xf3609f46dc63f875]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32))))))) (A (A (A (A (A (s a33) (s a34)) (A (s a35) (s a36))) (A (A (s a37) (s a38)) (A (s a39) (s a40)))) (A (A (A (s a41) (s a42)) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49)))))) (A (A (A (A (s a50) (s a51)) (A (s a52) (s a53))) (A (A (s a54) (s a55)) (A (s a56) (s a57)))) (A (A (A (s a58) (s a59)) (A (s a60) (s a61))) (A (A (s a62) (s a63)) (A (s a64) (A (s a65) (s a66))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 531 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x5143fe287dc5f451,0x451550f79a1e717d,0x17d1451455656698,0xc5398a8331877c54,0x18a2cad06fb31ccf,0xc556561273606298,0xc08e69a1d73439e6,0x9a6b21c78437f08a,0xcdf4d34d35931c2c,0xb84566fa69ac98e6,0x7ecb41c0d931847e,0x1073b2e1159a8365,0x80fe18198df628a1,0xb71435e2fa28a28a,0xa869cd0cf8be8be8,0xa28a2ab2b34c62a0,0xce7c317d95bec541,0x8a2cac565a0e06ac,0xac22e6c0c505f80d,0xc06030cb863c06e3,0x3980fd71bec073b7,0x180c16037180dc67,0x301fae37d80e24ee,0x3018cc072b4180d0,0x6e37d80e24ee3959,0x8e560b0c3b8ce6e3,0x9b3bec66f371bec6,0x60b01385fc2ee16f,0xb3857df73b7d855,0xc29e1477d84fdf71,0x277dc49de6137097,0xc49df612708f845c,0x21e1077dbcc03e01,0x72592c1fe0f725bc,0xc9712f25d6c962b2,0x5c8dc975b25d6c96,0xef81839e075b818,0x2dc01f5b79837e34,0xe0d7965067831e51,0x9ca33941728ec572,0xfa33946728ce51dc,0xa3b15cbe98e51998,0xd960bf1dc0cc6831,0x98cde60b05b8cc76,0x2b19bede60af05b4,0xc00e0a704f825c11,0xe08705da0b03f81d,0xfd0581bc16067058,0x17c1743059ce87e8,0x2e860ba182e86057,0x41813d060b02380f,0xc06e0b3980bf860b,0x3982c1602700f805,0xc1600f0582da6007] := by decide +kernel
theorem a1 : Q 8 [0x17,0xd17d144de2fa29cc,0x5f69698be8a2fbe8,0x99c512f8a28a03f6,0xc74d0bc514514554,0x53451450187bc38e,0x1a75406157349603,0x940de69a25734d34,0xd669a17d3e8acd34,0xd359a61a61159beb,0x4f8669ac9b09b08a,0xcd41b20b0a7c312f,0x1dc22b34e60b05c2,0x2b05893c5f45f45f,0x448e23f17d17d39f,0xc5f406fb17d145f,0x7d11b8a22f145140,0x62d3e8ac51451551,0x4d14514061e70df8,0x67d501851cd2580e,0x50338be8be8a2fa2,0x8a28aa8a68a29cc5,0xf557d8be9b0317d1,0x7d398a2aa29a28a2,0xaa29a2aa0309f9a4,0xb16502f8be8be8a2,0xfa28a28a03169145,0x418be8a7317d95e6,0x2fa2bec514501fb6,0x395e628a280e5663,0x95aa038939a4b01c,0xb4317d17d145f451,0x4514062d228a8317,0xd17d39f0c5f406fb,0x17d15e628a280c5a,0x7d158a280cc6cb31,0xaa0309b9a4b01cb4,0x31451138be8be8a2,0x8a2c53d514d145f4,0x5f451451506a8a68,0xaabec5419a21f17d,0x1506735453455407,0x12736062cb435551,0xbaaaaaae203c5f6,0xafac80d555557101,0xe36357d6406aab2b,0x41bed995e2e37de3,0x635506fb107b20ef,0x718cc16cc0c16207] := by decide +kernel
theorem a2 : Q 16 [0x4923f71f792e9,0x2e8f9c9b5d05932b,0xa4ba0b247bee92e9,0x2e82c9a1ba332657,0x4974164d0dd25463,0xd7518f3d46635198,0xdd51a8c78ea31dfb,0xa0b74160b1dbba33,0x5bcdd19bae82c16,0x3af74160b1d3ba0b,0x74160b7dba0b7416,0xb1cfba0b058e5c7,0x1e3871bf8ddc6de0,0xbb46cf682f91affa,0xb1ab82c69e0ba18,0x2e860bb1d0fd05d0,0xc17431a38cfc66f1,0x17197a0c16327058,0x2c63e0bb18c5e53e,0xb3982c1630f1838,0xbfc16d36982da60b,0x17b8befa28a28aa8,0xa68a28a28aa8a68a,0x29cc5f45398beab6,0x317d34562fa28aa8,0xa68aa80c2fe692c5,0x9414e2fa83e18be8,0xa7317d55f62fa6b4,0xc5f45f7d1458e28a,0x2aa2fa68be8a7317,0xd14e62faad8c5f4d,0x158be8a2aa29a2aa,0x30bb9a4b16504f8,0xbbc5cfe9cfd16ffa,0x2d7f459e2bff4e7e,0x89ffd133895fd11b,0x9cc44e2170ff875c,0x36f630cb85bc560f,0xf39833c12e28a2cf,0x1638afc5f7d14554,0x512f9a288bc5398a,0x29cc5f456e2af145,0x5453451455453439,0xe28a731454fecdbd,0x57d8a7c52e68ac51,0xe2875431e167341e,0xe2831c11e2fa2fa2,0x9cc5f557d8be9ad3,0x17d145f45f7d1455,0x4534514514554534,0x5145545345540615,0xf34962ca08755513,0xfaaaaaa80fdb1b20,0x3555555c4078d8d5,0xf5f7c36406aab8ab,0x8bed541b2ae2e37d,0xe36354e6fbe1b2f3,0x718cc16c8ac16277] := by decide +kernel
theorem a3 : Q 24 [0x124991cc7e4ba3,0x326574164dae98dc,0x901ba4ba0b265749,0x74664cae82c9a1ba,0xe32406e92e8ec995,0x466324c6e82c9a1a,0x8e56a395baa351b2,0xd466374163379bae,0x305bedd0582f9746,0x63339bae305bedd7,0x182df6ec57c16e8e,0xc16d374660b79ba0,0xb71bedd05ba3b741,0x60b18798bcc4e61f,0x30b983c176981cbf,0xf697dc165ef05f25,0xe784f82cbbe0ba18,0x2df7432eb82e860b,0x69d0e94e5cfa1971,0xcb7e5b72d782cb4e,0x59fe4b2ec305963c,0x16fb26390fc17c96,0x1f905bcc1652f7d9,0x41c1643705b4c163,0x71d78bfe9a4afe5,0x77a47656fa4960ba,0x446d3a49623a4774,0x8ec57492c47488eb,0x7492c474b2cacecb,0x8182d97cbe597031,0x1b2c164ff0590bc7,0x6f369f0c17c82c74,0xe2305957da655724,0x92a7951c974974a7,0xe480dd25d6593282,0xde6e82c9a5d25d25,0xd71920374974764c,0xa0b79ba232697495,0x1cad465377546eb2,0xd466305bcd47cb51,0xb0dd05bae305bedd,0x74160b297ba3b746,0x60b79ba0b05f2e8e,0xdd0582df6e88c16d,0x37416e82c1652701,0x80ca3e51701b8c06,0xe301b8e22e03f5f7,0xc30580dc6037180d,0xc60371d8c07ebef8,0x63301cac06e395b8,0xe22f2b41bef86632,0x87b8dc6fb7d941dc,0x763719cdf7c30593,0xfdc6337982da60b6,0x993dc9249de4e725,0xd25d19932ba4df26,0xd74974164b0dd25d,0x25d19932ba0b2686,0xe92e82c9a1ba4a8c,0xc6498d464d751933,0xdd51a8f951b0dd19,0xba0b05931dd05ba0,0xb0592fdd7416e82c,0x17cba0b74160b69b,0xa0b05bedd05ba0b0,0x58bdc96e4af25392,0x7c92e0bb491e487b,0x7d0591fc16477059,0x1bc1743059ce87e8,0x2e860ba182e86467,0x41d0d060b22f915c,0x89e0b3982df64472,0x1f82c164370590bc,0x160b69bcc16d3058,0xe7c92484e41f25d2,0x5d20b932ba4ba0b2,0x6974764cae92e92e,0x8cc995d25d11934b,0xa3b2657495198d46,0x40f7546a3e5a8d86,0xeb2d46637416e8cc,0x16f375d05ba0b05f,0x2e8edd1dba0b0590,0x1dd058cde6e82dd0,0x582c7fee82c16397] := by decide +kernel
theorem a4 : Q 32 [0x4,0x8e4ea519d01d4a8e,0x3e9242a35c50d509,0xf5298de6a549242a,0x31c50d52b4334635,0x182d18e18d970349,0x18cc68388c70c685,0x31a0d0a8531a0e28,0xcb6f0d65c0d0aa32,0x9ba8c99ea3e54633,0xf14538b8be9ce7ce,0x2fa29c3c514554e0,0xe69bfc5f507c317d,0x1451455656698c53,0x98a8395bec541b2d,0x703145958a8365a,0xc541ab2b2d79b03,0x1481e3cf90def249,0x1580304904172506,0x194c9245600c1241,0x1dc941865324564a,0xd466305830c65c56,0x38c16fb05d05823b,0x863059bbc18417cc,0x1dbae374160b2f18,0x8bc3182cdcee88dd,0x5830b2e07016633,0x6fa46d746cf52a49,0x2151b1e1afe1aa13,0xea552a4921518e28,0xe1aa568668c6a566,0x335ba14c68386365,0xf28531a0d252b429,0x8d06a33182e18d97,0xca150a8531a0e28c,0xb4f0d65c0d0aa395,0xa8c8bea365a8c64f,0x21abe1a9e490d89b,0x6030c84f823b92c,0x9243632c180c30c6,0x8ee4b243597038c,0xb0632e18d970386c,0x65b2cc9e0a8cb3e0,0xc3cbe618c11dc31a,0x8cc6a322bc31b2d0,0x6a3e5a8c78e0b2d4,0x60b48d3e8d2ea549,0x242a35c50d4c352a,0x952490a8c714354a,0xd18c66f352a3198d,0x6a305a31a48c685,0x31a0e286365c0d0a,0x8531a0e28cb2f0d6,0x5c0d0aa3287a8c89,0xea361a8c77f2ca68,0xf343ca33946667f9,0x6e60b9476f39618e,0x33946728cce72c43,0xc7728ec572c49cc6,0x633199dcc6830598,0xd970c731a0c160b2,0x638ede6d38d382df,0x60b25f82da60b18f,0xfbe99bcccfe9cfd7,0xd997da665739fa73,0xf6c712715c43d068,0x37da0cc9e837dbec,0x87ed3e1c69de63b7] := by decide +kernel
theorem a5 : Q 40 [0x14aa54,0x7b752a19a954a333,0xd7a165f64a3b79a1,0x65f529653d3a3cfa,0x494a8597d2651dc9,0x477ca152490a858a,0x1a85491cfd1c1c93,0x5fce530d0a807299,0x7e125ef86d24b403,0x2406491fc9a491ab,0xa954aa53cb9e3d4a,0xa519bcd4aa5199e1,0xc905a9529653bfa3,0xbba494a8597d8a4a,0x3b15a492150b1435,0xa9239ba37fc5213,0xe9868540394caf09,0x2f3c36925a019203,0x248ee4d248f7d4aa,0x54a549242a16286a,0x150cd4a8519a0d0b,0x2fb016a5868ee068,0x597d528cd242a162,0x86a15242a16286a1,0x50a8597d84977e1b,0x492d0a480c923793,0x49234f17d17d145f,0x4514514062d228a8,0x317d14e62fa037d8,0xbed3e8ac51451406,0x2fb4fa2fa28a0331,0xb2cc6a80cbae692c,0x72d0d4aa54a5492,0x52a14952542a31a9,0x50cd4a806337da16,0x5f64a3b79a165f50,0x2d248068597d2651,0xdc9476d342a4a56a,0x564a8e32d18d0a80,0x72c49e134386d24b,0x40324064d0c9a49a,0x1a476f52a95248d6,0x8542c50d42a954a9,0x246342a16286a150,0xa3379a14c68380b4,0x6386b2f942cbea31,0x8cd0a858a1a8542a,0x14c68384d0e1acb8,0x1a14901934326926,0x8691d9d2490a8d68,0xebea58a32a13e924,0x8546343352c51952,0xb4918cc6838a32cb,0x887a95a1518cc667,0x743343331bce28cb,0x8f1965f2a56a395a,0x8c9af196a33aba95,0x98d06a3e5a8c68e2,0x8a74f14514514e8e,0x2faa9cfcd39b8a28,0xa28a7317d5656698,0xc5155959b0331a0c,0x5398a7341f0d5959,0x6fcd2b398d588bca,0xce5e6341a0cc63d7] := by decide +kernel
theorem a6 : Q 48 [0x5298de6a543352,0xa14668af42cbec05,0xa961a3b79a165f54,0xb2a43fa490a33403,0xa162961a8597d433,0x52a19a950a3339a1,0x65f60ed4b0d1d8ad,0xb2fa92150b14350,0xa8542cbec24c4f0d,0xa496852406492bc9,0xa491c3a29d13f28c,0xe519a25e5f511f28,0xef597d443a1de519,0xca33407a0bcfff2f,0xa7c794f4e3bd65f4,0xefeb3199dbcece74,0xf3939c5cdee6d735,0x7ea69f9038cce633,0x399a3ccde3b32398,0x7c762b2bfea33399,0x53ca3e4ef253909f,0x51fb8dfd2443a1fd,0xeea595242a09cfe,0xe8588f3f0d429dde,0x13e86690cd4a86f4,0x33a48542c50d42a4,0x85429c7ce1f1434d,0x4fca150cd217e588,0x7a14ebe747485796,0x21f01684f423c347,0x62b4c341fb0d0a85,0x343999e18fcc2f0d,0x2bbf2852a3945c9c,0xe49f20ff23ef1bba,0x954a866a5428cd06,0xe8597d80b52c3476,0xf342cbea52a96549,0xa858a1a8549242a,0x16286a15242a1628,0x6a150a8597d84983,0xe1b492d0a480c924,0xb9349236f4866334,0x17a413a494a69ce2,0x8cc317f40349242a,0x950cd4a3340fc519,0x403490a85475f463,0x8a329542a198cccf,0xe8668663379c74c0,0xf191df29c6e94fdd,0x26fc65ba81740397,0xd779746ce28a80f4,0x39ffc53fb8a28aa,0xca6e2e5f45145145,0x398be9fbcfceaca6,0xca28a29d1c541aa2,0x9a28a7314e67dfe1,0xaa6372ff9a56f19a,0xb1173eb9f3e5f7d2,0xb8f9c5f45f45418,0xbe8a7317d01bec5f,0x69f5a628be8a28a2,0x80c5f69f45f45145,0x15514d14514066c7,0x4d9ad50197dcd258,0xe5b643e3c924560,0xc994760c3299248,0xac01824823b9282d,0xe60c329922b15060,0x20b86306186c5638,0xc16fb05d05823b83,0x305bcc1841712f83,0xb75c6e82c165e311,0x783305bcdd11ba0b,0x611d8ae02cc67bf] := by decide +kernel
theorem a7 : Q 56 [0x4f3a77f05b044,0xe489ac616229bc91,0x14228921226b4514,0x62ecf6a30da8e16a,0x321a8f951a37d464,0x5f51f3b275d39f89,0x11e2538f99271389,0xc4c89f132e649c4e,0x464791977e651449,0x4499659a7c4c168b,0x94784c169bf05a4f,0xc1644705c5dd9653,0x6e9af66515b29a76,0x69665665a03b34b3,0x4b26b8bfb299f35d,0x26ba6e76c85e3eed,0x3f5ca3c26d34cb93,0x1c87ed3863ec98f4,0xc3e271203c29389c,0x4e27122e149c4e47,0x225bc2a289289203,0x265b6e64da4da4cb,0x2cd3e260b45ca3c2,0x60b4bf82d19e0b25,0xf82e2efb25dd2df8,0x9c4a59f324e27138,0x9c4cb99271391c89,0xaf328a24a24ca4cb,0x6dcc9b49b49965bd,0xc4c168b8584c17c8,0x2d18e0b21b82f924,0x94afa55c97497529,0xe4dae92e92e82c96,0x1ba4ba4ba0b2686e,0x92e92e82c9a1ba4a,0x8d28e4d0d46a3754,0x6e82d46c37416e82,0xc1693f75d05bae82,0xdd0582f97416e8ec,0x76e82c16d374160b,0x17ba4dd25e92748f,0xa45c176a43ed05a4,0x1c170347ffa0b47b,0x82e860ba182e860b,0x15d0fd05d0d1de8e,0x705a37c162b46ba0,0xc160b46782c168c7,0x58ad17f1a705bcc,0x16d37d82c16f37d8,0x2ca4e8b752ca9248,0x542c50d42a492150,0xb14350a866a54335,0x2a14667342cbec1d,0xa961a3b15a165f52,0x42a16286a150a859,0x7d8498be1b492d0a,0x480c925b9349238f] := by decide +kernel
theorem a8 : Q 64 [0x925,0x52ea8f9a0b09009c,0x4aa1c050fe04929c,0x724926d249249249,0x49d89ba8b8584dde,0x5d4a7baa7f7491ee,0xf200a2a9dc0a00a0,0x552018000140a2f,0xa02000140a020050,0x28be8003492ce150,0x346a51fc24d899a,0x1b34866f26a9bc66,0x487e79249533a97c,0xc802712a570140e,0x882494d3924924da,0x4920924bb1375170,0xb09bbcba90f749be,0xea93dde76523e272,0x2547e30b0901ed94,0x6ea2f4480c6c4801,0x60b33b244dec9c99,0x28b8584c9e494839,0x247f279db004e048,0xa30a4e276240002c,0xcec9127b26164a2d,0x4613279251ee491b,0xc9e544e0287f004e,0x88c15144228cbbc9,0x251b51451249452b,0xdc4d468b5184d47c,0xa8d28ea350ba8c8c,0xea3e541e0281f004,0xe01144228a67d124,0x946d45104946f713,0x51a2d461351f2a34,0x77a8c9aea34ffa8f,0x94fbe262bf93de03,0xb91b7008938125b1,0x85449b7044508a28,0x8489ad145146f713,0x51a2d470b51c2d47,0xca8d1cea3267a8f9] := by decide +kernel
theorem a9 : Q 72 [0x82b370644,0x154180d2802a831,0x5524180d301583,0xa00aa4820c92a04d,0x80f64f06f10f72,0xe94ff2cbf73b9593,0xc2698b1f4112dc46,0x988225b260389451,0x41115145157fa088,0xa8a2bb3da8c36a38,0x5a8e16a3e5465375,0x1f2a3e596562eb0f,0x6656560ecd2cdce5,0x66566966966e66b6,0x536affa4d773b65b,0x9cade63ed392bcf3,0xc86d3e4a5e50769f,0x3b0001389c091461,0x49c4e002ccec9131,0x325164f30b0993c9,0x29372496e4f391b7,0x1381228c29389db2,0xb7c1228271389c09,0x146149c4e002ccec,0x9137b26f64f30b09,0x93c9292f2495e4f2,0xaf7577e27122e149,0xc4e573ab5f138915,0x52ea77c292a67c4e,0x51b93944e2e1541e,0x9f7253ce48a4ca9d,0x74db924a63c9252e,0xe4cb2d27d177bbdb,0xac27aea95f49393b,0xc94faeaae756fab5,0xf60a8f14297d45e4,0x93959eac70004f79,0x2abfd230a1f15665,0x40eab7d232555e12,0x73d35e9874b7a4bb,0x3df28b8584d54ea9,0xfe794aba47c9ce49,0xfe79d89c09146149,0xc4edb00000166764,0x8985931324368c9f,0xc9e4948b92497279] := by decide +kernel
theorem a10 : Q 80 [0x994ca4ca49651,0x235a654a998cd373,0x4ca4966698994914,0x62c998cea6274d2b,0xe90dc2e4ff4f3432,0xebd3ca4ba74b9f49,0x29533144924a54cc,0x51264d89b511ad14,0x6b94a35ca54b0d68,0xaecf6cb0db2e1aec,0xbe597c973c25ecbe,0x645cbc9202e82b8f,0x8c8324901441a632,0xc89b889ad360c45,0x14cf834c95377305,0x368834c35aecf7cb,0xdf2c27cbe4b8e5b,0xfe5ae1f97ca4b7f4,0xccb2374ca5bba4a3,0xb1264d7734ca4944,0x6246b4cc35d3734c,0xa489ad3711ad146b,0x455fe8aecf6cb0db,0x2e16cb85b2f92db9,0x6bd97ca4b6f4b674,0xca49451265329251,0x44a54cc4da651ad4,0x46b8c9a8a35c35a2,0xbb3db2c36cb85b2e,0x16cbe4b4e12765f3,0xb2d7d6af89c4e269,0xcc9389c4e27134e6,0x49c8e45126944d64,0xa24cb4936936936d,0x373265bdc4c168b8,0x6b84c17c82cb1e0b,0xe417cca6484c0602,0x6c169f62d3e480ac,0xde032904d82d3ec8,0xac9c1809b05a7d2,0x6520c96958b826c1,0x69f499651186c46b,0xb7590c47a953ca3e,0x23d447ac8b4f9018,0x84164929420ab1f4,0x20b24841c0a8b474,0x9a20b14587a1054,0x813d821b04860acf,0xc1e4a8e517079079] := by decide +kernel
theorem a11 : Q 88 [0x1326,0xbb9a654a998c8f4c,0xca5329965319d251,0x81ea2654a9952a66,0x529994a6528a2c99,0x8cea5774aee9e616,0x13a7931385de9e59,0xec7f665658eecd2,0xcb1bd8beccacb05d,0x80ecd2caedd74eca,0xe5d6ff4adbd6bf2a,0x6de958ba5de4be1b,0x5daedd613d7530f8,0x5bf5d52637b19d8b,0xe996528bff512ebd,0x4a94a9962bb13d28,0xa24b9f512dde252a,0x623b317f8b8f61fc,0x8e52986eb5749af8,0xb0f4b7aecf7c86e1,0x613617b09f9e4c2e,0x167e794ca654a998,0xc1f4cca532932996,0x528a24928a24a28b,0x26633a95dd313a43,0x69b93fd3c983c2bf,0x4f32305d81ec078b,0xff90673332832490,0x1c0d3195fbafbc19,0x203015c7c3583092,0x534e0d3255f3dcc1,0x583920d317bf7b89,0xf21b8584f9e4c0e5,0xff5ebaf3f9e53299,0x46b4ca953319a6e6,0x99499492cccb1329,0x2514493aec593319,0xd4aee93dd28b8584,0xe9e6d2fbd3ca6532,0x978e9952a662efd3,0x2932caedd2ebd295,0x44cc64d4928a24a2,0x8cac998cea5774ae,0xe90dc2c274f25ef0,0xabd3ca6532932925,0x144a54cc4da66529,0x94cca94512514593,0x319d49ee985d28b6,0x584e9e4bbe13fa79] := by decide +kernel
theorem a12 : Q 96 [0xc06d270d1,0xf000c454000000a8,0x1407ea000019de05,0x4092534e4928d64b,0x45c679319fae51e4,0x319b33c6667f19b4,0x3e2ef177028c40a0,0x5003028018140c71,0x683867f8000c6626,0x8000080004513334,0xb21797272fae51e1,0x39598f2997e98638,0xcf70000033bc0a8,0x1502a00014b,0x68228a67d1451ad1,0x977c85e3ee63f598,0xc866365f98ccee63,0x673c31e18e4b25b3,0x7d9ae4b667dce25e,0xcc7ad92c564b91bc,0x43eb71c7ad92d97f,0x3897c0e38f03897,0xa5fde7c3e1c4be25,0xecb752a42a154a99,0x8a24caf48542a953,0x3193ea2950a8552a,0x66288901a9652a58,0xcd32524761b1daed,0xd6eb1dea3bd4c8e1,0x971dea932bd20128,0x924a501208509208,0x54994a54999a20a2,0x5143dc0dc21c653c,0xe67263f0c7ce6464,0xfc09512240491494,0x92204c0aa92824c,0x6952580c881c982,0x1b04860f20f2e98d,0xc164b83ca6594928,0xa24928a252a654a9,0x994a6652994a28b2,0x6633a93dd21ba798,0x584e9e4c5e17fa79] := by decide +kernel
theorem a13 : Q 104 [0x6bf800,0x140a00a80000140,0xa00a800050285424,0x6d02814b714f00b6,0x89b49a49b49349bd,0xc4cc68b3184cc7c9,0x8daee6337382f902,0x8140a00012028ad6,0xf02814001509355c,0xa050d4f028000b0,0x53401525b7c4f39a,0x1b35766bacd219ba,0x9b5c3ffaea00a2b5,0xbc01400a84850281,0x45f40000400a0502,0x814555854628d4d5,0xf000150005496cf1,0x3be69ecd0d9ad673,0x4866f26cf0fbf3c8,0xa00a001100004,0x824bb47b41,0xb50b4435ca363ce4,0x249abe00a90a0209,0x26aba42849200209,0x24928bb99381b90b,0x8439c9afc3df3901,0xa9e00000540a8000,0x1502a0000296c2,0xa052dfa0800b6150,0x296fd51360a29b06,0x986b5d9ecc61b319,0xcc7c98cd6e636a3,0xf2f917d14514078d,0x388ad3f145398a03,0x693e34e2d0714567,0xb8b48b4ca9b7a531,0xe2bf58ae42f28721,0x8ad9be68f337c33e,0x19e00a2b4fc0a281,0x4068f8419fe05005,0x28be800200002a0,0x5028aab0cef18aa,0x534de24d7c4c39b1,0xf737d6690cd6979a,0xcd7343999e18f0c7] := by decide +kernel
theorem a14 : Q 112 [0xa80280ddf00,0x2840000002c892,0xed64d06d04d728e7,0xe9b7e0f29375d249,0xa858ec49248542c,0x462490a85889ae1a,0x90aa535dce232ef8,0x8d70b68db0d68aec,0xf6cb0db2c26cbe59,0x6dcf3ab9cbd97c9a,0x6b71cd34d35935c2,0xdbf867ae6fa69a69,0xac98e165c22b37d3,0x4d64c68381c26386,0x71c764c6ce78596,0xb8784571c78d39a7,0x3e5a7fd970388bf2,0xda6cc45c0a2b6dc0,0xa05000080145f40a,0x515b5e000a841b1,0xe0502ca40a001554,0x5005496feb274fb,0x9a1b35766bacd759,0xba9c9ce2faea00a2,0xb6bc0a05002a1064,0xa2fa00140010020,0x50a849b4e00a92,0xddd63e9ef34f66da,0xcd219ad9f37938f9,0xc3f9e4000500501b,0x2e000006c7802801,0x9010028022010497,0x6b26836a16a16b94,0x7079ca35249490d4,0x2a35249952530d42,0x9bea49414d4a9929,0x86a14d6c3824c353,0x5fe10dc2bb84270e,0xa6f710b88f587514,0x56c38a28a2aa29a2,0x8a28a2aa29a28a2a,0xa29a6b5458a79b2d,0xce9b5767b8186e06,0x1381f26ef107b4f9] := by decide +kernel
theorem a15 : Q 120 [0x23524948,0x8d49265414d4928a,0x1a854a992986a14d,0xf41261a807086e15,0xdc2438753e389fc4,0x7ac3a8028ae17005,0x281400100280281,0x4001002801b2e90a,0x5028b14f0a8151a,0x9abe00a92f1e291c,0xd3d9a1b34266b89c,0xde4f6e26fe790006,0x370787038000140,0x6150280fd0400000,0x150280fd400002a0,0x50400030a81407ea,0x8bbf04901834c51f,0x8cf26330dc2c8633,0xe4667af19b87f9e4,0x5f4517d14514062d,0x3e8a2b85c514501b,0x83c51456efb63e96,0xabaa036839b2aede,0x951b8ac362b5dbac,0x262bd4f4e267d750,0x500500381c01400,0x28be80020000cc40,0xa0630d4033fd25d,0x7c5179a7b3436684,0xcd6ff9bc9e7c4bfc,0xf205028140028080,0x145f40a05000a150,0x80a1502a340a0514,0x40015266634366a,0xecd759a133753b78,0x89e9d42a00002a05,0x402a001880ae2df7,0x2a0ddf000aaa003,0x3dc2a0557d5172e0,0xa83d1b1baec86d95,0xdb2436753b39d3d9,0x6e3eba80aaadf700,0x10000002a0557d,0x4000154006778540,0xaafaa2e3c1503a36,0x37bd93db21b6486c,0xf275f3a3b2de7e79] := by decide +kernel
theorem a16 : Q 128 [0x2a0015,0x5783800002abea00,0xa802aa800a8028,0xa00aafaa00d1f015,0x517fe0a97d4753b2,0x1b6486cbbfd9e504,0xe7f765c9fcf202aa,0xbbdc2a0002aa8000,0x80000540a80003,0xa8155f545fb824a,0x363b5d9c9b21b648,0x6cea333f7b2e7fd7,0x5145f45f45145545,0x3451451455453451,0x45545345545f4d95,0x7df4a95c57931586,0xe064315ea81f3f3e,0xba80aaaeef0a8006,0x22a000000540aafa,0x80000540a8000351,0x7ce0928d8ecf6726,0xc86d921b2ee7199f,0x7d973bc5de2ef23b,0x7e01a40228ed7022,0x8245f39314767c04,0xc90d0626086c1098,0x3c82ec774fae0b9b,0xc1e5275fbaddd5e9,0xd4e9242a166961a9,0x2490a859a2490a85,0x8a1a90aa574fdce1,0x2d17897bf0064db2,0x526f713e4370b09f,0x3cba5dd1e8173e7f,0x3ca4cb2e874ca494,0xacc519a62fe92492,0x651acb9fe28cd3ca,0x55249328d8a32954,0x8669946b2e7780af,0x5e334f295cec19aa,0x2b9082e6fdcac4d3,0x5ccee5f72b9ae4f3,0x4d35997d39c32c2f,0x38bf9a69a6b32c32,0xc22b723f26fa69ac,0x9b09b0f26a0d919b,0x43e164baf3e115b8,0xfe34e69cd65ea4f1,0xd8ac56e3769b2e2f] := by decide +kernel
theorem a17 : Q 136 [0x93f9c04,0x2a51201249fbe004,0x988e124927ebc7e7,0xa8ca4a1ee06e3f1e,0x4e3d9e7284f14fc,0xe527dfbeddf5e854,0x2a49452548542a49,0x4512150a854fa766,0x2ff1f3e994a26d3c,0x6544d378986f168e,0xaaf5d9ef90dbe5df,0x1f0b09f3ca11c52f,0xcf291a6be1d1a6a4,0x99511b0d84568d48,0xd469af7f4928a1b0,0xf28549236286c22b,0x46a34d7bba653dbe,0x431ece91b230be1b,0xf2850554f186850,0x794a9a6bd7deaef4,0xf34d55aacd35977f,0x9b09adff86064b35,0x5669a6b26c26c22b,0x7a3f26fa69ac9ad9,0xf84d84564b64d697,0xc2ca7613c22b79fc,0x69cd39acfd53ef37,0x619a73797b4d9793,0x80a8540000a1502a,0x540a80000a,0x1502a0000c2a0557,0xd5183e0928d8f1f6,0x726c86d921b3c8cd,0x6ecbc5f9e42a000,0x100a8542a150280d,0x320060001502a000,0xc2a0557d5182e09,0x28d8ebf6436cded9,0x21b3a8cd01ecb99f,0x5d42a29cc0000a80,0x542a150a8c400c2b,0x8855320060001508,0x30155181e092a,0x3add9c9b3cb33a76,0x7919a01d972ff3ca,0xaf0f55557101b203,0x555c55c5beeab2ae,0x2e3693e2abbbd964,0xfb01d66ea6765dbe,0xeaf92f86dd643d75,0x4179ffdd0ee57d75] := by decide +kernel
theorem a18 : Q 144 [0x2352,0x49416946a4932a41,0x69f61a8537d4928a,0x1a854a992986a14d,0x813824c35407e10d,0xc2bb84270ea88f16,0xf88f587502800040,0xa28140a1502a340,0xa0002a005028aab0,0xa8c51a9f7e00a931,0xbe2b9cd0d9abb348,0x66bd7cdd510e2cfd,0x750281400a840502,0x8a73028145028140,0xa1502a340a0002a0,0xa15093edc01526,0x33c56f9a7b379348,0x66bd5cde50fe2c7e,0x791602e28a2aa29a,0x28a2aa2b6bcd1451,0x600eab7ddfee6bf9,0xdf5ea8ad3f3595ec,0x5f5a7ab5e4be1b75,0x90df0ef4fd7543b8,0xaff5d40145807814,0x5002a10140a00010,0x1500281455585,0x4628d4fdf005498a,0xf159e69ecd0d9a43,0x35efe6ea86f15beb,0xa8a2fa28a28aabc1,0xc5345f45f4514554,0x5345145545345545,0xf4d9589f4ab1c567,0xb1586e064315ea86,0x7157eba8028b0070,0xa2854202800500,0x5028aab010000152,0x623802a0150aa353,0xf5e2afcd3d9a1b35,0xffe690cd7bba17c5,0x4fcf203fdc014000,0xa00000c40028005,0x880002a000d3f3c3,0xfd56e8f6ad69fde,0x8869edeb94857e79] := by decide +kernel
theorem a19 : R 152 4 (p [0x150a8000142a0540,0x2a00005542a0557d,0x400002a054000185,0x40aafaa323c9251b,0x212ece4d9b5b2436,0x7919a2bd9847f3c8,0x145002a10140a2c0,0x5c0a051601e05002,0xa10140a050a8151a,0x502814584385441,0xfd1aa0ee00a9321e,0x2bdcd0d9abb35d66,0xc1bcdd514e2efd75,0x1455607e29a2fa2c,0x5c514555e1e29a2,0xfa28b067560be6c1,0x5d517d36563fd2ae,0xf1586c56bb827c11,0xc57aa27c5cfaea15,0x5607e0002aa80540,0x3102857177b8150,0x18000540a800030,0xa8155f5463b924a3,0x640dd9b5b37b6486,0xcea3344bb302fd75]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 156 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x514d,0xdc536f17d1451455,0x4d9cd35f17d17d14,0x51455656698c5398,0xa83959ab8a831459,0x58a8365a0da6a8a8,0x334c653ecb1ff5d9,0xed7dc36bef0b5f72,0x1afbf224e07fcf3e,0xfa69e68fe9cfd33f,0x9db4ccdce7e9cfdb,0x1ab78ad55d068332,0xf41b4d06d3798f7b,0x4c79d97d8fd6bfd6,0xdae435af32710f10,0x750f50f96531f317,0x94667397d19bce5b,0x9987ca3b946728cc,0xe72fa3379caaae3b,0x9477298d072a0c66,0xf39555d96631d98c,0x16fb19bcc76d319b,0xcc76cfed31dbcc16,0xbb3db1786d47d47d,0x8bf962fe43fc09d8,0xbf93072ff2f72ef2,0xe779dccb7cb5da65,0x9ef32c779aabb4ca,0xfda6aae56eaae55e,0x54ed329f297798f7,0xb4c9bc77d767be43,0x70b09f3c87b80ff3,0xcd34947943d23ba4,0x9fe911d22381d3eb,0x4f863ba477488e91,0x1d22315d3eb4f86c,0xba7964ee236588e0,0x6cb41b4f860b1db4,0xc463b79b4c9bc462,0xb1d9cda7c305bcde,0x6bb3daeb86e16435,0xd7e439c37d75f95d,0x7e499c97c95c93c9,0x1c17691f91bdbe91,0x7da0b2270590f82e,0x860b39d0fd05d0c1,0x74305d0c85d07434,0x190790382c7fc167,0x305bcc7dc7bc160b,0x1e70582c77c16f37,0x9dee27ca2e1613e7,0x91d71cf0d70cfe79,0x1c71bf1b71af1a76,0x87798cf8cbbcc63c,0x61c5fd8bf91774e7,0x68716f68774f6875,0xcf74f16762f15f62,0xf5af74f8ef687157,0x14f14713f13712f1,0x2711fe445d86d0eb,0x9ed0eb9e21e20ec5,0xe1fe1eec5eb5e1df,0xcb43ae787386f86b,0x867863f217e16e15,0xe14e13e12e11eb9f,0xc308707f07706f5c,0xf0675cf85f72705f,0x5af0575cf04f0470,0x3f03702f72702701,0xf5af0175cf00f007] := by decide +kernel
theorem a1 : Q 8 [0x17d17d14fdc5,0xf45398be80cfbc5f,0x4517df4f9c53df14,0x514062fb4fa2b145,0x1455453451453bf3,0x97a4d7d50199b9b2,0x967d244e2b5d8af2,0x62b0dc2c262be45f,0xc1ff9e45f45f4517,0xd14514554534514e,0x62faaaaf8be9ad31,0x7d17d398a2aa29a2,0x8a2aa29a2aa2fa6c,0xa58f490f8acf62b8,0x58aed6bee4315f22,0xde0cfcf22fa2fa28,0xbe8a28a280c5a451,0x5062fa29cc5f6969,0x8be8a28a280fdb1c,0xa2fa28b2b95d32b5,0x406ade6ca57f4d0c,0x579315c7b8ac370b,0x7ef15f2e9e2cfcf2,0x2fa2fa28be8a28a2,0x80c5a4515062fa29,0xcc5f406fb17d15e6,0x28a280c5f69f4562,0x8acb31d2635406aa,0xe6caaaf4d0c567b1,0x5f22bb5c2db1c57c,0x8af82fc37f228a7a,0xe2fa2fa28a28ab2e,0xa8a68a2fa2fa28a2,0x8a8354534555f62a,0xcd698a831506735,0x45345545419b2aab,0xd3435d9ed7dc36be,0xf0b5f709afbf22ae,0x9f0dfcaaa9e7aaa,0xaaae25bc4f1d5f59,0x3bf555555c6578d8,0xd5f5965aaacad06a,0xbeccaf195997e363,0x54e6abfc3659655f,0xcb20f6606cb3b75d,0x9edd1c36e8e43747,0xe453c51dd1cebf9e,0x4514e9c5f4e705e2,0xfa29cf8a28aa96cd,0x39717d41f0c5f451,0x45155959a6314e62,0xa0d96d3150628b2b,0x41aafb2c541aa2a0,0xcd3195393b903aec,0xf6bee1b5f785afbc,0x2d7df913f137e793,0x4d38f34d34d66986,0x985a66fa69a69acd,0x30d308acdf4d3596,0x5b2d06d36476d384,0x76d384566a0da670,0xe2305c303059bfae,0xcf6bae1b8584d75f,0x912f0475d7e575f9] := by decide +kernel
theorem a2 : Q 16 [0x5f7d145145,0x5453451451455453,0x4514e62fa29cc5f5,0x5b18be9a2b17d145,0x545345545f4d94c1,0xe9267159ec561b15,0xf30b218af91c70af,0xe7917d41f0c5f453,0x98beaa9be2fa6b4c,0x5f45f7d152bc5145,0x5513c5345f45398b,0xe8a7317d56c62fa6,0x8ac5f4515514d155,0x17d3652ffa497c56,0xbb15aec57cc2c862,0xbe46fc29f9e535d3,0x3fd39fa98fea5ffa,0x96e94fe9cfd45744,0x7f4fffd3e7399eb9,0xe79d39c79bbd8ce6,0x69e2b31f2f728f25,0x76a70daed76eb21e,0xba8db84feba8a2a5,0xba57a538befa28aa,0xa1f8a68a7be29cc5,0x14e62fa93e92e28a,0xa8a68a28aa8a73e6,0x8a29cc548ff5edd5,0x3c748756f35a68fe,0x8eea8a68e698b977,0x943927aecf7c86e1,0x64346f467e791af0,0x97e7917d17d14e62,0xfaaa2f8be9ad317d,0x145f45f7d1455453,0x4514514554534514,0x5545345545f4d94b,0x9e924715aec57931,0x586e06fde2be469c,0x23f9e555515d13d1,0x1d543f5555407e9c,0xd901aaaaaae203c6,0xc6afa86e85ec80d5,0x5715713c75506cab,0x8b8ccff1b1aa7342,0x7e1b261e5be4fe45,0xecc0d07d05ef793e,0x4370b21f3c8cf8cb,0xa07a03f3c8be8be8,0xa8317d14e62fb4b4,0xc5f4517d14514501,0xfa73a45f45145155,0x14d14514b65ba4d9,0xd501cecd94b5e9b4,0x56bb159ec576b859,0xc57cbcc63f9e4d3,0x4ffcd34d359a69f4,0x5669a69acd30d308,0xacdf5a7c334d64d8,0x4d85a66a0d91db4e,0x11db4e1159a7369f,0xc460b86060b7dae,0xcf6bae1b8590d75f,0x91870875d7e575f9] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 24 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x5f,0x8b715e29c4f9afe1,0x89711e21c3f9af0e,0xe6be1fb070de63c3,0x39af0be15c278470,0x7ec1cd783731e0bc,0x1381f02ebb3df21b,0x8590f9e407807e79]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (13532678948752558473 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_129894__k13

open PEqualNP.Outside.V_meta_129894__k13 in
theorem PEqualNP.Outside.V_meta_129894__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13532678948752558473 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13532678948752558473 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h9 : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
  ·
    apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
