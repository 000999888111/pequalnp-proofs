import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127487__k14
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
theorem ble_false_of_lt {a b : Nat} (h : a < b) : Nat.ble b a = false := by
  cases e : Nat.ble b a with
  | false => rfl
  | true => have := Nat.le_of_ble_eq_true e; omega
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
def full : Nat := 18446744073709551615
def target : Nat := 17361582247487183155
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
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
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
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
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
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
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
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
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
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+2) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => Nat.ble b.1 a.1 || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨⟨ndb,nvb⟩,highb⟩,included⟩,covered⟩ := pass
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (by rw [ble_false_of_lt lt]; decide))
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
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  (!vs.isEmpty) && isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+1) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => Nat.ble b.1 a.1 || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨neB,ndb⟩,nvb⟩,highb⟩,included⟩,covered⟩ := pass
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (by rw [ble_false_of_lt lt]; decide))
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
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootClique : List Nat := [12297829382473034410,14757395258967641292,18374966859414961920,18446462603027742720,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 9 u).words rootClique (rootState 9 u).bin = true := by
      change Matrix.binateClique roots rootClique 9 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [9, 41, 57]) run (by decide +kernel)
    have two : successiveDrops target 0 [9, 41, 57] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 10 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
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
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def p64 : List Nat → Nat := List.foldl (fun acc w => (acc <<< 64) ||| w) 0
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && Nat.ble (2^s.inv) (successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => s.bin == t.bin && s.inv == t.inv && s.words == t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true, beq_iff_eq] at h
    cases s; cases t; simp_all
def edges (book : Codebook) (next : Nat → Option State) (split ebits : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    if s % 2 == 0 then
      packedHint t (book.symbols[(s >>> 1) % 16]?.getD 0) && edges book next split ebits ts (s >>> 5)
    else
      let r := s >>> 1
      let code := r % (2^ebits)
      let tail := r >>> ebits
      if code < split then
        eqOptState (next code) t && edges book next split ebits ts tail
      else packedHint t (book.symbols[16 + (code - split)]?.getD 0) && edges book next split ebits ts tail
theorem edges_sound {book next split ebits ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next split ebits ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h => subst h; exact packedHint_sound cut
      | inr tail => exact ih rest _ tail
    · split at ok
      · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact later _ _ (eqOptState_eq found)
        | inr tail => exact ih rest _ tail
      · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound cut
        | inr tail => exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (split ebits : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next split ebits (Fused.children s) data
theorem rowOK_sound {book next split ebits s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next split ebits s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 512-1]?.getD 0 :: extras dictionary k (v/512)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 8
  let xs := wordsFor roots ((code/8) % 64) ++ extras dict 4 (code/512)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (_i : Nat) (_t : State) (h : (none : Option State) = some _t) : ¬Possible full target _t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 4096
      let bits := code >>> 12
      rowOK book next split ebits s (bits % (2^n)) && chunk book bank next split ebits (start+1) len (bits >>> n)
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0x7,0xb,0x13,0x23,0xf,0x83,0x43,0x1b,0x103,0x17,0x47,0x27,0x2b,0x203,0x87,0x4b,0x8b,0x53,0x33,0x10b,0x183,0x93,0xc3,0x107,0x113,0x4f,0x2f,0x39a4900,0x213,0x303,0x63,0x5b,0x8f,0xa3,0x123,0x921840,0x143,0x39a6180,0x283,0x20b,0x57,0x223,0x9b,0x1241820,0x403,0x1f,0x306180,0x304920,0xa20904,0x31d6510,0x39a6100,0x39a4920,0x243,0x207,0x10f,0x1c3,0x97,0xab,0x67,0x12b,0x39a4904,0x193,0x11b,0x2282104,0xa7,0x153,0x37,0xa21840,0x14b,0x383,0xcb,0xd3,0x187,0x147,0xb3,0x1820904,0x127,0x6f,0x3b6d240,0xc7,0x117,0x906180,0x32d9650,0x2183040,0x6b,0x323,0x603,0x253,0x293,0x1243080,0x3baeaa0,0x3b,0x3041820,0xcf,0x1a3,0x18b,0xaf,0x24b,0x39a5800,0x25d3040,0x2104920,0x3082104,0x31d6590,0x15b,0x2a3,0x30d2510,0xdb,0x423,0x16d3080,0xd7,0x133,0x1843080,0x32d8610,0x5f,0x28b,0x313,0x21b,0x18f,0x1a2c304,0x14f,0x163,0x9a6180,0xa2c304,0x30d0610,0x38f1c50,0x73,0x392c200,0x19b,0x307,0x503,0xe3,0x39a6104,0x30b,0x22b,0x1a6d344,0x1cf38a0,0x9f,0x1c7,0x413,0x210432c,0x247,0x38f1c30,0x1d3,0x392c304,0xd31c50,0x31d6514,0x3b6d840,0xa21804,0x30d1c10,0x39a6280,0x443,0x716590,0x2c3,0x305820,0x32c920,0x1df79a4,0x38a4900,0x157,0x20f,0x227,0x483,0x392c920,0x39a5820,0x1cb,0x287,0x714d30,0xe30d14,0x21a4920,0x38f1c10,0xef,0x12f,0x233,0x343,0x11f,0x1651c30,0x25d3000,0x39a492c,0xb7,0x1ab,0x23aeaa0,0x25d7144,0x3b2c200,0xeb,0x206180,0x26d3040,0x7b,0x217,0x77,0x1a7,0x16d2280,0x38b,0x282104,0x3080204,0x32da690,0x3bae280,0x1b3,0x29b,0x2692514,0x38a4920,0x396d240,0x39a6aa0,0x3b2c304,0x2283040,0x38a6180,0xbb,0x137,0x31b,0x221840,0xe31c50,0x392ca20,0xdf,0xe7,0xf3,0x197,0x1db,0x241820,0x283040,0x32ca20,0x16da690,0x1820a2c,0x1df38a4,0x25d1240,0x31d4610,0x32d8200,0x38a6100,0x39a5840,0x3b2ca20,0x3b6d344,0x40b,0xa21844,0xe3c714,0x18f38a0,0x26d1240,0x30d2590,0x38f1800,0x392c900,0x13b,0x1cf,0x263,0x2b3,0x3a3,0x204920,0x304200,0x3061a0,0xd16590,0x1806180,0x1a6d944,0x1c30d14,0x2105820,0x21a6aa0,0x25926d8,0x30d1650,0x392c300,0x39a5804,0x3b6c200,0x3bae180,0x167,0x1b7,0x2ab,0xa2c900,0x12da690,0x16d0200,0x196fbac,0x2aa4900,0x30d1c50,0x31a4900,0x33d9650,0x38a4904,0x38a5800,0x392c204,0x396d344,0x39b4d10,0x3b2c920,0xfb,0x173,0x1e3,0x205820,0x3049a0,0x3058a0,0x616590,0x714610,0x715c30,0x904200,0x904280,0xa21944,0xe31c14,0x12418a0,0x12430d0,0x12d3080,0x16d2180,0x16d6590,0x1840280,0x18d3080,0x196f9a4,0x19f79a4,0x1e3c714,0x1ef38a4,0x2141820,0x21a5820,0x2514d30,0x25d1840,0x25d5244,0x26d9650,0x27d9650,0x2aa4920,0x2aa6180,0x3080200,0x30d2514,0x31a5800,0x31a6100,0x31d4614,0x31d4710,0x31d4714,0x38f1820,0x396d840,0x3aaeaa0,0x3b6d944,0x141,0x16b,0x16f,0x1af,0x333,0x353,0x393,0x221804,0x73cd30,0xa209a4,0xa2c200,0xa2c904,0x1204920,0x1346180,0x16d3000,0x17d6510,0x1804280,0x1a6d800,0x1c516d8,0x1cd3080,0x212c920,0x2180240,0x2280304,0x25d3080,0x2690610,0x27d8610,0x2a2c304,0x2aa1840,0x2aa4904,0x2eb4d10,0x30d2690,0x31a4904,0x31a4920,0x31a5820,0x31d2510,0x31d5650,0x31d6550,0x38a4200,0x38a5820,0x38a6280,0x392c220,0x392c240,0x392c904,0x392d820,0x39b6510]⟩
def extraWords : Array Nat := #[0xaa00aa00aa00aa00,0xffff000000000000,0xffffaaaaffffaaaa,0x55ff55ff55ff55ff,0xf0f00000f0f00000,0xffffffffcccccccc,0xffffffffffff,0xffffaaaa00000000,0xeeeeeeeeeeeeeeee,0xffffeeeecccccccc,0x5555ffffffff,0xf0f0f0f000000000,0x3333333333333333,0x8888888888888888,0xff00aa00ff00aa00,0xffffffff,0xff00ff00ff00ff,0xf0f0000000000000,0xffff0000ffff,0xaaaaaaaa00000000,0xff00ff0000000000,0x5555555555555555,0x111133333333,0xffffffffff00ff00,0xaaaaaaaaaaaa,0xffccffccffccffcc,0xeeeeeeeecccccccc,0xaaaaaaaa88888888,0xffffaaaaaaaaaaaa,0xffffff00ff00ff00,0xffffccccffffcccc,0xff00ff00ff00,0xff55ff00ff55ff,0x55555555ffffffff,0xff000000ff000000,0xf0f0f0f0f0f0f0f,0x1111111133333333,0xffffcccccccccccc,0x5555555577777777,0xf0f0a0a0f0f0a0a0,0x333333333333,0xf0f0ffffffffffff,0xaa00aa00aa00,0xffffeeeeffffeeee,0xf0f0a0a000000000,0xf0f0f0f0c0c0c0c0,0xff00ff00cc00cc00,0xffffff00ffffff,0xaaaaaaaaaa00aa00,0xcccccccc00000000,0x1111111111111111,0x2222222222222222,0x3300330033003300,0xffffffff33003300,0x33333333,0x5555555555ff55ff,0xcccc0000cccc0000,0xeecceecceecceecc,0x555500005555,0xaaaa0000aaaa,0xffffaa00aa00aa00,0xffffaa00ffffaa00,0xcccccccccccc,0x8800880088008800,0xaa00aa0088008800,0xf0f00000ffffffff,0x55ff55ff77ff77ff,0xaaaaaa00aa00aa00,0xcc00cc00cc00cc00,0xeeeeeeee00000000,0xff00aa00aa00aa00,0xffccffcccccccccc,0xffffaaaaff00aa00,0xff00ffffffffff,0x1133113311331133,0x3333000033330000,0xccccffffccccffff,0xfafaaaaafafaaaaa,0xffffff00ffffff00,0xffffffff88888888,0xaaaa0000aaaa0000,0xccffccffccffccff,0xdddddddddddddddd,0xf0f0f5f5ffffffff,0xffffffffffccffcc,0xff00ff00,0xff55ff55ff55ff,0x11111111ffffffff,0x3333333300000000,0xccccccccffffffff,0xf0f0aa00aa00aa00,0xf0f0c0c0f0f0c0c0,0xf0f0e0e0c0c0c0c0,0xf0f0ff00ff00ff00,0xffaaffaaffaaffaa,0xffffeeee00000000,0xffffffff00ff00ff,0xffffffff88008800,0x4444cccccccc,0x555500ff55ff,0x55ff55ff55ff,0xf0fffff0f0fffff,0x4444444444444444,0x555555ff55ff55ff,0x7777777777777777,0x88ff88ff88ff88ff,0xc0c0c0c0c0c0c0c0,0xffaaffaa00000000,0xffff5555ffff5555,0xffff55ff55ff55ff,0xffffaa0000000000,0xffffaaaaffff0000,0xffffff0000000000,0xffffffffcc00cc00,0xfffffffff0f00000,0xffffffffffff0000,0x1111ffffffff,0x333300003333,0x55ffffffffff,0xaaaaffffaaaa,0xeeeecccccccc,0xf0fffff00000000,0x44cc44cc44cc44cc,0xbbbbbbbbbbbbbbbb,0xeaeaeaeaeaeaeaea,0xeeeeaaaaeeeeaaaa,0xeeeeeeeeaaaaaaaa,0xf0f00000ffff0000,0xff00ff00aa00aa00,0xffccffcc00000000,0xffff0000cccc0000,0xffff555500000000,0xffffcccc00000000,0xffffffffaa00aa00,0xffffffffaaaaaaaa,0x222222222222,0x330033003300,0x3333ffffffff,0xeeeeeeeeeeee,0xffff3333ffff,0xff00aa00ff00aa,0x5055555ffffffff,0x1111000033330000,0x11ff11ff11ff11ff,0x44ee44ee44ee44ee,0x55ff000055ff0000,0x7700770077007700,0x88aa88aa88aa88aa,0xaaaa888888888888,0xddffddffddffddff,0xee00ee00ee00ee00,0xeeee0000cccc0000,0xf0f0a000f0f0a000,0xf0f0aaaaffffaaaa,0xf0f0f1f1f3f3f3f3,0xf0f0ffff00000000,0xfafaaaaa00000000,0xff00aa0000000000,0xff00ff0088008800,0xff88ff88ff88ff88,0xffff111133333333,0xaaaaaaaa,0x555533337777,0x555555ff55ff,0x55ff77ff77ff,0x777777777777,0x888888888888,0xaaaaffffffff,0xffffcccccccc,0xffffff00ff00,0xff55ffffffffff,0x1111111100000000,0x1111ffff3333ffff,0x5555777777777777,0x55ff00aa55ff00aa,0xaaaaaa00aaaaaa00,0xcccceeeeeeeeeeee,0xf0f05555ffffffff,0xf0f0aaaaaaaaaaaa,0xfcfcccccfcfccccc,0xffaaffaacc88cc88,0xffeeffeecccccccc,0xfff0ff0000000000,0xfff0ff00fff0ff00,0xffff888888888888,0xffff8888ffff8888,0xffffaa0088008800,0xffffaaaaaa00aa00,0xffffaaaacccc8888,0xffffff00cccccc00,0xffffff00ffff0000,0xffffffcccccccccc]
def p10u3d0 := pageBank extraWords 13 1 9 #[0x1fb]
def p10u3d1 := pageBank extraWords 12 20 15 #[p64 [0x7ff61fec1fd9,0xdfb27f687e907d27,0xfa4ef48fe91dd49d,0xa37f46fa96fd2df2],0xbf6afec6fd8bdb]
def p10u3d2 := pageBank extraWords 11 128 25 #[p64 [0x6d,0xfd010b7c8705be42,0x42df20067fd0029f,0xe8b043f25823f904,0x16f9150b7c8305be,0x4142dd23e16f96d0,0xb7c8b19fe54c2df2],p64 [0x1a13,0xfc8206fa8a837d43,0x4b3ea0a0de50306f,0xa86933d4041bea1a,0x35f50d1a7abe037d,0x43427e90416fd060,0xb7e8285bb40c2df2],p64 [0x624,0xed01127687093b42,0x449da2a0dfd0606f,0xa80167f4141bda3e,0xdf500267e80837f,0x4006bfa1c0df5090,0x6fa800d3f400f9fa],p64 [0x1211,0xfd00297e8884ff20,0x823ba0c11dd6108e,0xe82847347c23ba06,0x11dd0e08ee848477,0x54823ba0424ed151,0x27683093b47c49da],p64 [0x2a13,0xbd0609de8084ef43,0x8277a1213bd4d09d,0xe898f2f40823fa2a,0x11dd0608fe80187f,0x41423da3e11fd030,0x8fe80847743823fa],p64 [0x610,0x7d01083e88159f43,0x820fa12107d5a083,0xe8104ef45427fa0a,0x13ad1f09de8184ef,0x40427fa1c13fd002,0x6fe800f3f44c21f9],p64 [0x69,0xfd0604fac4807e60,0x67fa04107d15083,0xe83041f41421da06,0x10fd01087e8015bf,0x43821fa1210fd002,0xd7e82841b47c20fa],p64 [0x7,0xfd00257e800dff45,0x40bdb0066ed003b7,0xe80023f60010fb06,0x2bd801dfe81007f,0x61803fb0a01ed830,0xfcc0013f4141ddb]]
def p10u3d3 := pageBank extraWords 10 184 34 #[p64 [0x529f6,0x8014c03f20416083,0xe4285821d9006d08,0x7e4085821f104160,0x8fe4305823f90a16,0x8f64185823f1121,0x608fc4000009f92a,0x50b74802102df20,0xc1633f88294c2dd2],p64 [0x1a3409fa,0x4003479e9000d3b7,0xa400580ff900161b,0xfe400202df200080,0xb3c818082d720000,0x427e810042df20c0,0x10b7c828042dd20a,0xe0b74801b41df20,0xc090b7880018cfea],p64 [0x806ba,0x818081b6a004d06f,0xa410041bea020d2c,0xfa828041bca06010,0x6f88083499ea0036,0x6fa828346bca020,0xd1aea8283469ca02,0xd1a788a83427e90,0x20d09fa468d427e9],p64 [0x11aee,0x828381bca120106f,0x88001469da00011a,0x7c80018f9ea2a0d0,0x9fe4f8342769004c,0x9de4083427f91c0,0xd09fa4003479f900,0xd03fa4003495e92,0xa0506f2800201bea],p64 [0x81236,0x81808495a0401127,0x68300449da060112,0x748302449ca12011,0x2748003495f92a05,0x6f6830041bea000,0x12cfe828041bda00,0x1267e800101bf90,0x1b7e800146bda],p64 [0x5200ee,0x810442779006109f,0xe4084427b91c1109,0xfe70814239a00080,0x8ee8002022ba0602,0x8ce8004477b90a0,0xe08e6801a823ba0c,0x908ea82948239a0,0x2403f64002049da],p64 [0x1103fe,0x4a814239a006102f,0x680044edf9060208,0xde8004477f904010,0x8ee8300423ba0a01,0x8e68180423b20a0,0xe08f680000d5fa0c,0x908fa8480423b20,0x3308fe40014a5da],p64 [0x409fe,0x42838275a006909f,0xe4013403fa000e1e,0x7c8184c217902130,0x87e4004cadf91c13,0x87e400f021f9000,0x3fe43004277a0c,0x909da8480427729,0xa0109de8704c7972],p64 [0x33087e,0x4016803fa0042083,0x68280420da060108,0x3c82840acda0a0e0,0x8368480420f2b401,0x83e8012827f92a0,0x509d680020277a00,0x8099e81004277a0,0xa0109d6818042772],p64 [0x619fa,0x8000467f22a05083,0x68000085da000808,0x3e81808207a003b0,0x87e4100420fa0c01,0x83e8280421da060,0x1087c8001021f900,0x52b768283821da0,0xc09083a8480421f2],p64 [0x21dde,0x800040ffa00011bf,0xe80004cdda060200,0xdcc000477f200020,0x27e8001809fa0005,0x2768000c09f2000,0xe337680014d3da00,0x49fe800246fea0,0xc0900f8c002409f2],p64 [0x5,0x257680054cdda000,0x3d768000017fa00,0xa043ac002016fa0,0x5be8000c0f7a]]
def p10u3d4 := pageBank extraWords 9 98 39 #[p64 [0xa04059c400,0x547e40042c37f,0x88048586fe100529,0x807a4000420b7640,0x108107ca0085820,0xf1a010b043a2c041,0x608dc70242c11f08,0x809f90000301,0x3f20000502764000,0x604f880002409f1],p64 [0x12604ef201,0xc0d1e7840141a4ae,0x480003417e900806,0x82dd20060d03da40,0x41a07f4b010041b,0x6204d00837d206c0,0x506f280d8020dd55,0x8346b8aa01068d,0x38406c0d09fa4834,0x6a13d49068d027e1],p64 [0x81202db200,0x62403d640044807e,0xcb010044952c0900,0x8938400a0d257640,0x18080df4800010b3,0xf900502037b20000,0x4267e40006c05ed0,0xd803ba005008d,0x734000041aee4014,0x234e900001069f1],p64 [0x181ef200,0x103fe70240213b,0x10018440f7900208,0x8eef2c040108cc80,0xa6aed60480423,0xa200619847d200a5,0x200e6900422139c8,0x502022aa002088e,0xe7200a6a08e68000,0x480bec80502048ca],p64 [0x11d843e200,0xa040876400c0810f,0x88001081ddac0900,0x841c401204087c40,0x186610748008cc21,0xf10002d013f20840,0x1083681081c106d0,0x5020266a0002681,0x3f2000691e7c5804,0x2610b88070f021f1],p64 [0x402df200,0x13d76800c0207b,0x9001004777200002,0x1ff2000041bfe40,0xc0404b9000038f5,0xda00002a4fb40120,0x11bf880181204f10,0xcc6fe9006008c,0xfc40000005fe4000,0x8401ed3010042072],0x10177500002816ea]
def p10u3d5 := pageBank extraWords 8 22 42 #[p64 [0x60103,0xdc40040442ea9001,0x240bb2400509016,0xc90c022403d4401b,0x14039a000036026,0xe40028106b99000a,0x41a7440000202ee,0x90c020d03d876028,0x41b8ad8020d09ea,0x40210042dd100060,0x2025c400302409e1],p64 [0xa05ba40018,0x100f710012041bf8,0x40008cc6fe100004,0x2027646008cc20e1]]
def p10u3d6 := pageBank extraWords 7 1 33 #[0x1b0140999]
def p11u2d0 := pageBank extraWords 13 1 9 #[0x1fa]
def p11u2d1 := pageBank extraWords 12 24 17 #[p64 [0x87fd,0x11fe93ff40bfa05e,0xd1cfe87ff4a3fa03,0xfd22fe86bf403fa5,0xffd35fe83bf413fa],p64 [0x2,0xfd3a7e857f431fa0,0xced197e81bf429fa]]
def p11u2d2 := pageBank extraWords 11 181 26 #[p64 [0xa0077e80,0x813fa1504fe86013,0xfa0c04f68008dfa0,0x604fe81813ea0504,0xf680059fa094bfe8,0x6813fa0900fe8240,0x3f209077c8241dea],p64 [0x18077e83,0x1dda06077e9401d,0xfa00287e88c1dfa4,0xf077e8141dfa0507,0x7687c1dfa51077e8,0xc1df2ba077e8681,0xdfa01077e80081fa],p64 [0x1a00ee80,0x481fa3a00fe80075,0xfa01027e40009f90,0x22ffe800d9fa062f,0xfe97c0bda1535fe9,0xac03fa003efe8081,0xdfa74077e8541dfa],p64 [0x1800ee83,0x3da3200fe81803,0xfa1400fc8010dfa2,0x300ee81403fa0500,0xf68e403fa1f00fe8,0xc03fa0300fc8f80,0x3fa001f7e91403fa],p64 [0x147680,0xc0bda031cfe80ca3,0x7a1522fe800e5fa0,0x522f680835fa0041,0x7e81835fa1a0a7e8,0x680bda1f0d7e80c3,0x5fa0200fe9d003fa],p64 [0x628fe80,0xc11fa00047e80c10,0xfa00043e80c05fa0,0x3015e80c2bfa1801,0xfe80c19da03197e8,0x1807fa8701fc80c1,0xffa0307ee80c51da],p64 [0xb402f693,0x80bda151cfe93c73,0xfa051cf6800fdfa0,0x42fe87c057a1f0a,0xfe8603ffa1f06768,0x183fea1f2e76800b,0x9da1f02f6854a3fa],p64 [0x4f017e81,0x89ffa00587e8540b,0xfa00277e8080bda1,0x502f68600bda0009,0x769cc0bda0519768,0x180bda050a76a1c0,0xbda4f02f6ae00bda],p64 [0x20a7e80,0x828fa150a7e86029,0xfa0c0a7681829fa0,0x387e80037fa000d,0xfa80045f90040fe8,0x8477a0611fe88c2,0x9fa00187e400e3fa],p64 [0x18067685,0x465fa18197e800ff,0xfa0041fe8185ffa0,0x17fe9540dfa0617,0x7681839fa000e7e8,0x1805fa06013e8182,0xbfa18037e81819da],p64 [0x137a87,0x405fa1d017c8003b,0xfa000efc8080ff90,0x3fe4082bfa005f,0xfe9202bfa00247e8,0x63fa0018fc8600,0x5fa02067685419da],p64 [0x7805fa1e016e8082,0x5da26017a8004dfa]]
def p11u2d3 := pageBank extraWords 10 376 35 #[p64 [0x1a02827b40c0,0x900fa8001204fc81,0x2403f2180480764,0x180900f48008c01f,0x90302403f2060480,0x7c40a0900f480058,0x1f90d02403b2090,0x813e20009027c41,0x4120ee90014013ea],p64 [0x306fd40c0,0x90e788180409750c,0x1813ea060602794,0x6237a8000a46e,0xd0301413ca000018,0x3f40000303e80058,0x2bd0001859ea060,0x4a5fd4000900fc80,0x1290fc8306813ea],p64 [0x2800fe4060,0x507748680a0eed0f,0x8681dea0028007f4,0xa0107768001c04f,0xc8001481daa00283,0xbb4000903fe40004,0x467d000308dda000,0x163f20c2f04fa95,0x40c09f5030b813ca],p64 [0x3e807e4002,0x6077a80000b9fd00,0x380ff9180103bf4,0x2a0c0776800009ff,0xd0003861f9003883,0xbf42a0507768600a,0xeed000481dda730,0x283bb4005002f693,0x80a0ee9018081d72],p64 [0x2813b2003,0x9027e4003e04fc80,0xc09f90001813e2,0x4497e4008a04f,0xc8006809b900021e,0xff20096027e400be,0x7fc80008d8fa000,0x2dbf400005afe80,0xd805ed001ac09f9],p64 [0x200813f20c0,0x1027e4140204ec81,0x80409f1001f013f2,0x40027e4007404f,0xc8000809f9003a01,0x3f20018026e40018,0x4ec800c809f9000,0x3013f20014027c40,0x4604dc8001409f9],p64 [0x522807b4041,0xa00ee8183401dd0d,0x14039a1f0d00774,0x61a00ec800c401f,0xd0280481da001f10,0x3f40c3a00fa81474,0x1ed0000497f9000,0x10ebf400061d7a80,0xa3aed0000097f9],p64 [0x180180764060,0xc00f480c6401f903,0xc03f2004300fe4,0x60f00ec80c5001e,0x90181403d2031c80,0x7e4006f00fe8f804,0x1bd0026403da000,0x1807e4000037fe80,0x7c02bd001c803fa],p64 [0x51c807b4007,0xe00fc8010a01fd0f,0x808037a060f807d4,0x5c00f68001001f,0xd0002002fa030100,0x6f4002800f680c10,0x1f90002003f2030,0x4005e4000800bc80,0xc0401f9018080372],p64 [0x60a007e4000,0x1117c40846019d03,0x8c03ba230a00764,0x1186e4009c01f,0x90101403da180280,0x734001200f69cc0a,0x1ed028c803da060,0x2807b40a1400f480,0x10c05ed2701403d2],p64 [0x206007b4303,0x200ee800fe01f900,0x20c03fa550300774,0xc2e00f68183801f,0x90007003f2000310,0x7f4000020fe81804,0x1fd0300802fa180,0x3007740c0c00f680,0x82801790605003d2],p64 [0x3209f4001,0xa117e4010405ed01,0x808357a1e0100774,0x41200f68980401f,0x50009803fa001300,0x7d43a0200fc8003a,0x1f9000f405fa000,0xf7f4040103fe40,0x207fc8c00803ba],p64 [0x1887f2000,0x807ee800100f5d01,0x8081f3a030788772,0x310ee4001028e,0xd0002050da03010a,0x2b40015147680010,0x5ed000200ada030,0x1016b42a0522f680,0xe405ed000680ff9],p64 [0x30101ef2000,0x303de40010157d00,0x93fa180180af4,0x80676800100c6,0xd01808195a00002f,0x7f400030e7c8000c,0x87d0300c047a000,0x1a07e4000807fe80,0x100f7d018081f7a],p64 [0xa01821d4060,0x805be400109e7d00,0x205ada0005021f4,0xa043a8003a087,0x90002016f9000400,0x9f4000303fe40c10,0x23d0f00c057a1e0,0x180a740602095689,0x80602b5018740572],p64 [0x4e817b4000,0x457e4003e07bc83,0x7c046a000a973b4,0x2f28fe8000602b,0xd0002807ea000182,0xff2000816f680014,0x8f50000015fa000,0x2bd4001d047c80,0x100bfc8000017f9],p64 [0x28c7b4000,0x518f48002a12ed00,0x6025da0017817b4,0x50e768182a05e,0xd0001825da000905,0x3b40c050a768000a,0x1bed0001437ca000,0x288bb2008102f680,0xe205ed002dc0bda],p64 [0x308bf2002,0x303de400461cfd01,0x8c287a001188bf2,0x2185e4000c30f,0xc8005061f9000030,0x3f4004f03fe40000,0xbefd00018e2fa000,0x277f4000503f652,0x2a05ed001200bda],p64 [0x38033b4000,0x20dfe800041b7d00,0x3037da0000097f2,0x20dfa800041b7,0x50003037ca000da6,0x3d4001b12fa40000,0x25f48000845f9000,0x1089f20015117e40,0x3022fc8003045d9],p64 [0x17833b4000,0xc0e768182a0c6d00,0x500ff91e0105174,0x4120a3689804147,0x5010500ef9000a01,0xdf2040c0a368005e,0x14fd0300828fa060,0x6051b40000047e80,0x87d001c0057a],p64 [0x601fb2004,0x806768001831e900,0x119f900178bbb4,0x2f0e7e8005c1ce,0xd000184ff9000009,0xff2000217fe80004,0x1cfd000180ff9000,0x1071f4000603be40,0x2a1cfd030082afa],p64 [0x1501fb2000,0x71ffa4000e19fc80,0x33f90003867e2,0xcfc4003a15f,0x9000540ff9000112,0x3f400001c7e40062,0x38f88000071f1000,0x10c7f4000218fc80,0x301df9000600ff9],p64 [0x1d04009e43a0,0x223fc8003a47f900,0x780ff9000f01f72,0x1203f64004c07f,0x4800740ff9000e81,0xfe20002107e40004,0x20dc8000855d9000,0x1067f200020cfc40,0xe20fc8001c41b9],p64 [0x111,0x3f43c02226e80004,0x29f48000053f9001,0x3257d4002614fa40,0x29f4800088ffa]]
def p11u2d4 := pageBank extraWords 9 481 43 #[p64 [0xc0504807840,0x580200dc8001858,0x1f1060d02403a23,0x4050480724181201,0x278400081204f88,0xc02409b1000c04,0x813a2000046027c4,0x181204f8800302,0x409e1000504813a2,0x2c027c400681,0x204d8800001123f1],p64 [0x5181d40,0x603abe4000058,0x7bc80030b0046a0,0x604807c4000009,0x27c400181290f48,0x302409e9000900,0x81fe20000012c7c6,0xa8181201d1061702,0x403c2000604907c4,0x18040900b88c0181,0x201d1060602403c2],p64 [0x7067e20,0x300e03fe400013e,0x5ed00018380f710,0x28013f2000a0e,0x27640000008bfc8,0x2433f1000023,0x1df20000022c3e4,0x1858ec800001,0x84be900060489fc2,0xc0903ba400000,0xa58ec8000000ebf9],p64 [0x1813e20,0x72027e400148a,0x4ec800106809b90,0x60d01372003405,0x2664007c3404dc8,0x186809b1000602,0x1efd2000a043df64,0x152c04ec800025,0x9f100003601df2,0x7d027c400001,0xc29f480000014df9],p64 [0x304013e20,0x8027c4000c10,0x478800002008f10,0x301013e2000602,0x25c400600604d88,0x183009d1000319,0x13e2000c03027c4,0xc1e04d880018a,0x9d10000022bfe2,0x60502744000c7,0x204f880010112579],p64 [0x9013b20,0xe60502764001464,0x4ec800301409d90,0x50a013a2009c05,0x274400147204ec8,0x1f809f1000042,0x813f2003e02025e4,0x183e04f4800017,0x9d9000004013f2,0x8023e4000c0,0x404bc80000a009d9],p64 [0x617013b20,0xc1c027c4000038,0x4f8800300809f90,0x601011f2003006,0x26e400181804ec8,0x105008f1000c0a,0x13a2000c14027c4,0x846049c800308,0xc09b900230a01362,0x4e027c400080,0xa04ec800c0140999],p64 [0x61d013d20,0xa3a02764007804,0x4dc800104809d90,0x2601013d2000026,0x27e400004c04f48,0xe80809f100000e,0x813e200006e017e4,0x600404dc800103,0x9d900181901372,0x7f027c400010,0x604fc802a81809b9],p64 [0x37903f40,0x621f7e8001802,0x4bf4800280497d90,0x1d01ff2000002,0x25fe400000c4bf48,0x1497d9000800,0x813e2001001023c4,0x18080204b880001b,0xc09f9003e01012f2,0x99027640000c,0x404fc800290009d9],p64 [0x60206006a41,0x80602009c800201e,0x1d9000403c02b20,0x6020780664000601,0x10ec418085001a90,0x3010140352000000,0x9dff2007c0103de4,0xc0401b9000000,0xeff900001f01ef2,0x340103ee418083,0x40199003101403da],p64 [0x6080082de20,0x102d00b48002810,0x17100002f010f20,0x80082de2000601,0x3fc418200401391,0xe018080332060209,0x6a498060200d88,0xc7a02b9030100,0x40f7100030081ee2,0x4900ec8c00c0,0x40199000403002d2],p64 [0x50081fb20,0xa1c00f4800000a,0x41ed000304803da0,0x50088ba2000001,0x457e4007c0207bc8,0x60f808026a000000,0x82ff200140800ba8,0x20020b7c800180,0x40f79000a01807c4,0x60105fc400000,0x20bf88a0182002e2],p64 [0x20e005e40,0xc0103be4003038,0x1e9000003083da0,0x140081de2181814,0xb4800080222788,0x600445d1000600,0x88be200460103ce4,0x8c3801d9021185,0x23200230088b62,0x401184e400180,0x230dc800a00461b1],p64 [0x1038ffd20,0x2070cfc400000e,0x2bfc800c0040fb90,0xc0081fb2000001,0x467e400b83801e90,0x30044ff1000000,0x89fe200002e20f68,0xc43fc800000,0x87f900020e007e4,0x220fe800000,0xc3dfd00030040ff9],p64 [0x8a7f20,0x4c0114fa4000002,0x29f48000008cbf90,0x197f2003c01,0x3ee400480207ec8,0x130040fe9001d00,0x81fe200003d03fe4,0x80220dc80010a,0x803d9000200867e2,0x215fe400040,0xe20dc80150040fd9],p64 [0x4085720,0x60210ce4000042,0x8ddc800002851ca0,0x1402fb2001408,0x143280020500b6c8,0x18a00f59000005,0x179400000505f64,0x28100565000401,0x416d900030281eb2,0x1a0cfc4000c3,0x407bc800100453e9],p64 [0x80782df20,0x1002079e8000c1e,0x7bc800002043f90,0x4085f2000602,0x10de40000140fd50,0x3c17b9000a04,0x3d5400100f05ae4,0x20040f1d000183,0xc0f3900080788772,0x100f10ae418081,0xe219c800002043b9],p64 [0xa82df20,0x327e4000092,0x2bd000c00c0f790,0x602fb2001408,0x63280020180b6c8,0x3016d9000306,0x1eb200000051fe4,0x627f8800001,0x816f900060181cf2,0xa07fa800001,0xe0bfc80050201eea],p64 [0x1e0181ef20,0x3c0303ce4000c24,0x7ac801300c0f690,0x30e81ee2000602,0x105e4000c04209c8,0x18085559000301,0x66e2000608039e4,0xe78bc800181,0xc417900030388272,0x62a03d64000c0,0xe3fb4800181c3371],p64 [0x1d0402de20,0x105405b64000010,0x546c800402cc6e90,0x805a89e200000a,0x13a80000040b7c8,0x200ef9000000,0x1e3f2001403011a8,0xc040b3c800180,0x889723c030111264,0x60214da4000c0,0x447b90000008f179],p64 [0x30405dd20,0x140305ba4000010,0xab7c80000202ef90,0xa0417594001408,0x16b2800281017748,0x202ee9000004,0x11de400141d04388,0x13c0b7c80040b,0x416d900001682db2,0x140805ba400001,0x40b7c800002816e9],p64 [0x5021d40,0x30bfa4000010,0xb7c80000285bca0,0x405fd2000000,0xbfe40000145de50,0x282fe9000000,0x5fd200000a0ef88,0x5a0bec800002,0x817e900000e82fe2,0x82a7640000a,0x80bec800002cc7e9],p64 [0x90c7a40,0x513f6400005e,0x12ed000004839da0,0x60a849b4000c12,0xa3680000241bed0,0x144bd9000009,0x6f94000a1b12f24,0xa25e4800004,0x845d900060288bb2,0x54776400183,0xe0734800000c0f79],p64 [0x209089b20,0x4c02113a4000818,0x226c80000bc45f90,0x601089f2000c0c,0x1136400004627fc8,0x118500e79000211,0x888f200001c187e4,0x828303c800000,0x11df90000028e3b2,0xa311c74400000,0xa38e8800012025da],p64 [0x1e0106d540,0x4120db28000836,0x774800006c0ee90,0x20606d9400001b,0x56fa400083625f48,0x106c4ae9000c0d,0x8979200009812fa4,0x425f4800000,0x84ae900000609792,0x25567a400004,0xa8ff4800f00844b9],p64 [0x260a01dd20,0x414102e4000854,0x146c800a01c40b90,0x2a0a01db2002807,0x1fba4003028076c8,0x30500ef9000000,0x2ff200007003de4,0x3607fc800006,0xc0ef9000001097f2,0x212be400001,0x825ec800006c0fe9],p64 [0x1789ff20,0x2e13f64000004,0x27fc80000bc0ff90,0xe01ff2000000,0x54fe400000c19fc8,0x1833f1000001,0x9df200001c03be4,0x2a27fc800305,0x40ef900000609fb2,0x41414ba400782,0x8075c80090500ed9],p64 [0x70c8afe20,0x3f0cf84000032,0xa7f880002c433f10,0xa867e2000048,0x3fe400000438fc8,0x10c471f1000001,0xe3e200003103fe4,0x6207f8800000,0x155f900000c067e2,0xc0cf6400001,0x819e8800003071d1],p64 [0x9083320,0x1e106e4000840,0x2bdc800007855d90,0xf0ab3200001e,0xcee400002419ec8,0x7833f100000f,0x67620000120cf44,0x3a19f8800106,0x457f10007100af72,0x9c03b6400010,0x7ac80000fc33e9],p64 [0x1e011a3720,0x26577a400012a,0x29f480000a513e90,0x14a23d2000002,0x2bfe400283a02710,0xe80816f1001d01,0x15fe200001d2bfc4,0x8807fc800f11,0xfb900002381ff2,0x3a0803bc400748,0xe07f8800004841d9],0x8d1f9]
def p11u2d5 := pageBank extraWords 8 241 43 #[p64 [0xa2fe20,0xc0921f84302402,0x77080160040f710,0xc2c01004c5540c09,0x268430b81204e08,0x60102408e1300604,0x8134218180902704,0x30141204e0801600,0x80971000616013c2,0x18340902684d0141,0x204c8800301123e1],p64 [0x300301012620,0x100c02344180818,0x4a8860180808710,0x8078136200100f,0x22c418081e04988,0x3010a00951060202,0x812a2000602025c4,0x18083404988002a5,0x9d100003005dd2,0xa3aba400185,0x80734800302409e1],p64 [0x230e013620,0x84614020c4001438,0x4e8800304809d90,0xc1f01010d2001408,0x23a400280604f08,0xa0182008e1000816,0x811a200140802384,0x18200404389e0180,0x80931060209012a2,0x98060202584000cd,0xc02b8800012409b1],p64 [0x800885620,0xc040110cc418a002,0x7a883028040f510,0x30081ee20c3401,0x3cc400008077fc8,0x177fa140800,0x811c200c40502764,0xdc12ec801707,0x9d100020e013e2,0x41c023c400303,0x804e8860605008d1],p64 [0x62a0081ea20,0xc02071fd84000c0e,0x2bb88000004c9b10,0x490100664600601,0x3cc40030020b688,0x3060040f510c0300,0x81ce200140f00e88,0x3c020bd88a0403,0xc02a2100f0082d62,0x20040f008c8183c0,0x20798800400443b1],p64 [0x4291e20,0x5a0105b44002802,0xb708a0180802620,0x6020082ce20c0401,0x14d84000c0465b89,0xe018040f31061200,0x81ea298060103d84,0xc7a07b8830100,0x44131060215006a2,0x60215dc418200,0x20738830081c4131],p64 [0x230089f628,0xc2801038c4108c02,0x2218800e00461b10,0x414008c062000a01,0x13f4400000a43ec8,0x907003d2000009,0x107b4183e01039a4,0x20021774800500,0x416e900030085fc2,0xc10010bb84500c0,0x20b7080040042ee1],p64 [0x90afb20,0x1380103b64020002,0x7ac80008fc33e10,0x2e0089fa200002e,0x21f6400080227f88,0x887f9000003,0x197f200380103fc4,0x8207fc800100,0x44ef1001c0081de2,0x180113f4400001,0x843ec860600444d1],p64 [0x801084720,0x42146ce4000050,0x17e480040a02ec90,0xa1402d92000005,0xbf2400200a17648,0x501416c9000004,0x2c9b200022944ea4,0x45288f0800900,0x4419900001e88372,0x3d1576400480,0x219e880000f433f1],p64 [0x20782cf20,0x100f039e4000014,0x21f4800502042e90,0x801084f200000f,0xbea400201e17548,0x503c16a9000a01,0x3c5400040f058e4,0x201e071c800503,0xc43a914080788552,0x20040f108e400001,0x421d4800502042a9],p64 [0x126ab20,0x3c0315464007806,0x1998800184833510,0xa0181cd20c0e20,0x15cc400013407ac8,0x8c979000024,0x81ef200100c0bb24,0x28180b64800602,0xcc6c900000785fd2,0x100f0bba400281,0xe0b7480050081e6a],p64 [0xa04151920,0x5a0b31b24000014,0xb7480000082ee90,0x501dd2000602,0xb9a4000c0468b89,0xe01808d131000301,0x15ee200064403dc4,0xf00c880798800191,0xc0f71000309082b2,0x6121046400780,0x6209c83010805731],p64 [0x9097920,0xc1211364000010,0x177480000b42fc90,0x2e85f9200001d,0xbf840020ba17648,0x502136c9000816,0x85d9200109b0bb24,0x105778800e82,0x2ee1000a1682d92,0x145d05b2400283,0xa0b70800515016c9],p64 [0x1b03881520,0x541b03b2400000e,0x7974800606c0ec90,0x4120d8959208181b,0x12b24000000a1f48,0xf0084aa9000209,0x95920000a1013a4,0x8182564800109,0x51e690000090e3a2,0x1213f6400002,0x425ec800906c4bc9],p64 [0xa0e81dc20,0x5e10664004840,0x2bcc8000000bdd90,0xf17b32000000,0x2f66400016619e88,0x906457d1003f0c,0x8afc201001403964,0x79f4800f06,0xc0ea900120d81d92,0x41b102a400085,0x41b648000008f2e9],0xe8082ee1]
def p11u2d6 := pageBank extraWords 7 39 40 #[p64 [0xa0103c0222207804,0x16318078040e3100,0x500443a1a0400442,0xa180100442310000,0x14bf900907009d1,0xa0180808610019b8,0x2551024808093100,0x503c09a1a0403c08,0xa180103c08316160,0x40e616160080861],p64 [0x103c2e2900503c,0xe29a0103c422900,0x50084229000000b7,0xd90090044fd10000,0x4887d93010042e61,0x18f45551001848,0x5751a018040e6100,0x1004c9310248040f,0x310078042fa18078,0x42ea1a0780416a1],p64 [0x16c,0x419900016c33d100,0x1978411930908057,0x1100103c2e690050,0x3c0e690050084269]]
def p11u2d7 := pageBank extraWords 6 6 40 #[p64 [0x196c411100,0xcb7512078042e,0x21a078040e21a010,0x44221a0103c0821]]
namespace Cp10u3d6
def R := chunk book p10u3d6 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d6 i n := chunkSafe noNext ok
theorem c0 : R 0 1 0x5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u3d6
namespace Cp10u3d5
def R := chunk book p10u3d5 p10u3d6 1 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe Cp10u3d6.safe ok
theorem c0 : R 0 8 (p64 [0x54042141840,0x4c80802602a810,0x800012172c0,0x10000040000080,0x1000008086002e40,0x804,0x1008005a00926a85,0x2f995a7c83209620,0x52063008c842100,0x108800088420000,0x300b38000fa2109,0x8010842108460084,0x2302d19801218c33,0x2028c03098c05f]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x2018,0x8001016808001000,0x10000ac80200000,0x20000000808001,0x4008c1720900000,0x240900801d80000,0x120080090000300,0x60040905f00000,0x900d2b000000,0x2403480090000300,0x67006301a17c00,0x4060,0x6302d003935429,0x7cc191840104b602,0x4c23002630000998,0xc10816a020060284,0x10200840004005a]) = true := by decide +kernel
theorem c16 : R 16 6 (p64 [0x100000889000040,0x2200000100200,0x20803670017c00,0x10,0x3100020370000,0x18000000001400,0x503200000018,0x5000050888,0x5f2108400800208,0x4021000208020098,0x108208000000000,0x14a0004405a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk book p10u3d4 p10u3d5 22 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem c0 : R 0 8 (p64 [0xc0b,0x1816300020204091,0x160104221886308,0xcc14482110c4300a,0xa1323a20846238c2,0x918c4709b1040211,0x4211044138042108,0x41090021182205a4,0x1000021012210442,0x288420061f4a6284,0x47294a6280c5088c,0x60010630c00280a0,0x514c6294a6314a00,0x435c842114014840,0x124420880188ce0,0x10840bc840f48682,0x83930881988ce113,0xc4000821004c0084,0x2624241840bd440d,0xc8a806a45183702a,0xca62944008008318,0x2028006084052801,0x6284900842304210,0x81b903d21a06910c,0xe220922188620666,0x7110426881e98889,0x182fc18862066671,0x11a2067a15741d99,0xce1591202d134420,0xc42105a20cc4461,0x541066240833128,0x419902d709021066,0x2208981084a10664,0xc3882209424a8578,0x421082d106621204,0x4500241090210662,0x1083320882108424,0x22100d49e7084411,0x440cc3d80730136]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x2803,0x101600000e004470,0xa0044000d4008,0x16946198da16a32,0x168c616ab224a122,0x4421204213842120,0x962208ee08427084,0x2212847090210846,0x7088eb0ce2408441,0x11c2438415109e12,0xc17c84114858c0a,0x8000211140268021,0x28c481850806a410,0x8c4806ea1402d040,0x8010a04f1a01b9a1,0xd44601400000a0,0x8e000060934000,0x1400016000400000,0x50108000000814,0x528aa0102578391,0x2254000100101300,0xc83225fe9d7d0c7a,0x22f438e8d7d11615,0xe40bc842102f0bcc,0xc348883388821081,0x790c434898338982,0x1144300a44182f22,0x144348883388850d,0xa4f182f53222d004,0x1004003b40ce0a2,0x67020080201205a,0x4242000050000001,0x4109000000070082,0x10280008483,0x5240159002400000,0x7000220000b0016,0xec00400120,0x12200000300000,0x200041088e118]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x4000004001000,0x38000380020,0x281141ae2020020,0x808030041084202,0x483990ff20a6448c,0x88290ae188430cd6,0x10c6000a6084049,0x98c50e6a3fc0714d,0x49aa8d75246a10c2,0xfa04026028400080,0x1090ae75e8b3d20,0xba35f491e871d18a,0x172a808808000083,0xc40ae75e8b3d18,0xba4174e1e871d1ae,0x1684138024104413,0x84a1188423842410,0x4210820008414c0,0x39044113ca,0x1108209a068c03e9,0x5ad166006801d834,0x1012d6a1a0d742,0x14341ac34216b10d,0x4210d11c209a0434,0x4d28c00ec1ad1660,0x6800008019e8428,0x40c1bea1a0d74a12,0x9d0d4210205b0109]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x2400,0x30000000000,0xed80048000ec,0xc60003858c52942a,0xb14cb298a6298a15,0x58a4328a63049a29,0x8a156106298a5294,0xa50aaaf794a0e7c2,0xa839505e28a2108,0x4e409c21088423a4,0x210844111c240842,0x11844748422088e1,0x214227848307a290,0x870a8240902409c8,0xfc4812048412c4a,0x11ce1084e1084411,0x1c240842708c2238,0x4810882238487082,0xa111d2120c1bc83f,0x1486045412048120,0x4e407e240902c204,0x1258819d0811084e,0x10844111c2408427,0x8c2238481088223,0x848709aa113d21fc,0x48307b20345219a0,0x50080001400100b0,0x38025380a2067002,0x8007004a38000016,0x92100000105e,0x284a05e4680540,0xa28002108081080,0x2008081080058842,0x7004210b42205a01,0x84017342205a032,0x8440b4029401c009,0x6000000000500003,0x30c27dc503880b13,0xfa237c0b6a8d10af]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x21a0,0x404411a020034411,0x89a0683b10944d68,0x112001a208c4d680,0x1dab42a8b419909a,0xd01e6d1033d28551,0x4a318c2208c41180,0x21046108c431304,0x208c422844010863,0x183d311c6306e1d6,0x2000000080000c,0x5443988ff1,0xa6256c458884321,0x5010cd6024c23004,0x63000a998c50c6a3,0xfca914d49aa84351,0x16a04c2fa0205602,0x8401020000341c2b,0x8d3a2cf458e871d1,0x17a047431861e950,0xd5505402d541505,0x27a0455054142ae,0x950c6a1084210842,0x100d61c0d6100df9,0xdc37842dc8621c,0x14f5404214000132,0x20118815cbfd127,0xa18f458e871d01fa,0x22c2fb4a82839806,0xaa82a0a839500cd5,0xa03d505695050670,0x84201ac0390de104,0x72108421080721ac,0x201987707403915e]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x1284912c49138,0x40f640c9a860c6c4,0x89831b1224b10842,0x18c60c4860c48e21,0x181890c430624728,0xc621839b22247188,0xc126c5093060c4c1,0x8862508e60280900,0x5014058140329,0xc0524488000a0280,0x653c0000170000ca,0x181400002a000065,0x492340c60922940,0x3004050c4630040,0x5006002e62303163,0x4c2118a0e4c6512,0xd4cc609ec3118,0xc13d860c58c60a22,0x8042304421084308,0x843193b348e605cd,0x1fa8df31be43442b,0xcc22398c61844608,0xcc128d954a304b54,0xb4aa795392a4242d,0x802088411002110,0x4411044110021104,0x412844305e212146,0x508840cc84707580,0x106028a0700a806a,0x503825614253142,0x2094a14184130426,0x11441108a5289e60,0x8200c602844108c4,0x208c430846218860,0xdc823108a1294421,0x88e3188e318370eb]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x1,0x4c528845298a0314,0x4531800420c3000a,0x518a00298c5294c5,0x92c506bc1400420,0x2018103406346f45,0x9e863d0e3a317431,0xe8630af640860bc4,0x2300cc60aa00401c,0x1801d8808330510,0x18163004261842d1,0x8c26304223052613,0x24e0002c0000820,0x5800b000090840a0,0x1000010080b78,0x1df0d6168d7455e8,0x3185a848870b0210,0x82d1384821882460,0x6716042178541388,0x60dc52b084211044,0x160416889020b8c1,0x6048411818e06714,0xf800500020004002,0x100041ad1bd0d7a1,0xcf439e863d0e7a1c,0xc2f894248962489c,0x248d434ac60c6c48,0x92c60c7042108631,0x8312183123884606,0x24310c1891ca3188,0x60bec4891c623031,0xb13060c4c1886261,0x8d9884211884f085,0x8108442388168842,0x2109e133c2208820,0xdc1b0f4190dd2d0d,0xd57125590b509127]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x280400,0xa0000a02c0b1a9,0xc051033801400014,0x353000000007c06b,0x1000000c40bc1400,0xa803502f23402940,0x18c0102c4118020,0x58c02001f208ce30,0x8c21198279082310,0xc1b914280035218c,0x1b98c60dcc4709b0,0x200000000000,0xa10a6214c059812,0xd04ce024e08485a0,0x0,0x1200000001001000,0x9f8182000c0,0x280307663,0x8208c681006208c,0xe118ca010c420042,0x118cc22c44238c62,0x1a06840c6305e201,0x8867082108c00884,0x210c21018001a393,0x11664fcd1fa9fd32,0x7e43442e60204040,0x418280810601848,0x2c69d167a1cf458e,0x873d117a1c432182,0x2398663044328c20,0xa6754cec0b352,0xd2a315431a9090be]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x8421,0x88450040010c4108,0x6309e4200041188,0x201804410c1e8088,0x1280210758804208,0xc63084c110445084,0x42306963b6c15e55,0x955926b06930ae1a,0x406104c508825088,0x481feedbb7015e02,0xbc25980aea15c2bc,0x580001000002c,0x2440200007804,0x1000405980f0a7e1,0x4c371ae896d1190b,0x50910e2108420040,0x10c421042018809,0x1000208c4100860d,0xc84307a02204a008,0x41d6c6294a1558a6,0x29965314c50aac53,0x152e31824d14c542,0x1ab14c5294a5285,0x5505e17a941cf941,0xcaa4280210620008,0x810100000020204,0xb00421084410041,0xd884220660308020,0xec4201844f004610,0x3e25800000a07000,0x40a000a109825,0x31506294a50aaa22,0x94a33944f294a0e1]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x3013,0x3000c0b181600000,0x10244048c4308823,0x10c1e98467198289,0xc62183d54204108,0xc4718c62384d8000,0x1816302c600040b0,0x80b081211082310,0xc21188660a242104,0x6218232285a21086,0x30a46238c4709d88,0x8e01003480040488,0x900000080820884,0x2108212044210440,0xcc84210c1e888220,0x66c508840b4826c6,0x6304061840600406,0x142ba8533046353,0x96a15d436a8570b9,0x40000000000,0x2940008e500a6067,0x4128802101caa424,0x2f80001012202401,0x3b001403940011,0x8410850210860f4,0x4411033218821215,0x6a22104600000,0x140029c00240a2a,0x9c00014000000595,0x4000000840004000,0xa50720a51401,0x2bc1b8938000302c,0x6058005002100080,0x9008621890308cc1,0x44862183d540d000,0x6a4318c63188e113]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x2020404,0x42020408010057,0x1a7459e873d163a1,0xc7445e8730be0000,0x30000000a0000a,0x1ca014c0ce80d90,0x4a009d48485c998,0x1218c33002028c0,0x3098c504ea396049,0xa8635392a6354848,0x6402800001400000,0x9028c12680002800,0xb08000002500,0x108000000814052,0x8aa0282578370fc4,0xc4cc6098c3304c12,0x944631412a82184c,0xea31553ca98d5212,0x1722a09029090274,0x85d1205c12096222,0x4473842138421108,0x470902108467088e,0x120422088e121c20,0xa884f4841120ce90,0xa42f842108010004,0x10804200001004c0,0x18693126618cce58,0xae2b980530461b80,0x2000c00,0x8404cc034823902,0x7607dc03490d10b9]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x1,0x50481484813a42e8,0x902e083340564b13,0x1210442138421108,0x470902108467088e,0x120422088e121c26,0xa8840e648889060b,0xe43f8a433e030882,0x1108231842311822,0x104c15d849b06378,0x5e16116c72cc2b86,0x9000000000000001,0xc4000821a44998,0x13f002e002c01490,0xd10c3211402108c1,0x8042118a000c999,0x9333116691e10399,0x3321a21860018c01,0x2c411802058c020,0x292303111846108,0xc43304f210462183,0x722850006a4210c6,0xdcc6307a623853c,0xa80002209401680,0xa208c48084a24201,0xa908231201bc0013,0xaa01c88802120680,0x6e623a100d44b042,0x1300210842108c01,0x84620d244cc8149,0x13f21bea5b486886,0x180823104c609822,0x1142ba8539fc6353,0xc2a1b54e5a8570af]) = true := by decide +kernel
theorem c96 : R 96 2 (p64 [0x40,0x20000485cb00,0x40000100000200,0x4000020218094af2,0x14e40ec81ba14616,0xa122300000004000,0x222400010000088,0x40080000820,0xb59c03a5790a721a,0xe40cd06d0cd0911d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96)))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk book p10u3d3 p10u3d4 98 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem c0 : R 0 8 (p64 [0x18c6b18e9,0x31ee666998339864,0x99cc39cc6a9ac6b3,0xccc18dd61926375,0x87398c7358d63f50,0xf31eec3dd0d3ecce,0xb28ac3de89e99c7b,0xa42c333063758649,0x8dd61ce633cfd48c,0xc6eb0f73f66961ee,0x7ec6ec3dcc948587,0x39ee93b0e7325216,0x1ee7b80a604471aa,0x9091c403484910d5,0x21ba4328c4314c63,0x90cb21bae3e49271,0xea4375c9091d032c,0x86e98d5324c6e992,0x7c930e3649224886,0xe90c431aa4354c63,0x930491250e10dd31,0xbb651486e9886218,0xc7278c6ec0c6ec0f,0x1318e6374dd00cb2,0xc8424886a90dd211,0xc471a005988633c8,0x659244910dd211c4,0x374c4310c6793c49,0x124471ba7c91d245,0x7469e8df31bb6514,0x86e91c471886218c,0xf218a6374f731ba6,0x49f24315c6b98ddd,0x1bba33746f98cf31,0xba6e8025320499e6,0xa99e999aa8f99e6f,0x80e74a3e679d27c9,0x9e6b9aaa299e6e80,0xa679be6e9d26e806,0x7b9c6679ae6a9aa6,0xf9aa8f9d26a9ca8a,0x9d299a2e7b9aa749,0xaa749c66a9ae6f9b,0xa009be899be9a9d2,0x7c9f24d800010802,0x80000100400,0x210000010004010,0x900d31385800042,0x229c82b9b171f6e4,0x15c82a769d99e6d8,0xaf0008000080001c,0x10a4802008020084,0x1b20420d90201205,0x4e14b07a8000400,0x14840000044000,0x1008c720ae415cd,0x8b8fb73e286a7663,0x9b638463298c384c,0xc360c70998c61c26,0x61998330cc39ccc3,0x19ec349866298a38,0x58c630d14ecd14ec,0xedb074b3ecd1a4cd,0x1a74d14ec62d8c54,0x1476b1486594c531,0x4c521985314c5314,0x69b10ad28edd290a,0xf294a52bde415db3,0xc69148cfb3c51d3c,0x51d3c51d3c51d186]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0xc6,0x2a0a3b58a432ca62,0x98a6290cc298a629,0x8a34d8856b40bb14,0x85794a5294769daa,0x3b55e8a5573c52b9,0xa6573c5493c4db3c,0x51d3c51d1a9d2a0a,0x346066aa08541505,0x40d3568175415e82,0xa1a8421c82210336,0x108421081a30440d,0x1819b14aae91c1a6,0xf9f66fc5e6fa126f,0xade6fa46366034c0,0xe0000e0100a7191,0x48d345414119663,0x1c16021f64941cb2,0x4a0b00d305389b81,0x1436414b1ea09512,0x9052c7a98c7b0000,0x110501c039860,0x80201202040e0,0x380e0380e08c67b3,0x8649c60e08c5618a,0x64a665506e1ac6b1,0xac639ec9298e761a,0x6ae3314494ceb1ea,0xc32689299d63d4c6,0x61998318ec324c63,0xb0e7318e6340cc03,0xcce61ce6730f7318,0xec3330633d86498c,0xf61ce633ce705608,0x298cf61cf08a6078,0x98cf61ce649c6c39,0xf093b0e7324e361c,0xe64a4e5f04750132,0x3a47f92849124491,0xc791ea491b8ca1a,0xc4c48d92388e218e,0xe38c8e318a431cc6,0x3992631cc938c987,0x2224210c72188631,0xc86398c726084510,0xc6790c6793062188,0x631c9e31d1b520a4,0x521a4f18c731d173,0x18e5506044d6358c,0x73d92531d364f4d6,0x621f05f598a1b267,0x5915619344f4d631,0x926301e661998339,0x8633d87498dd31b4,0x63a587099cc3a4ed,0x584c6ab0ccc19cc3,0x30e931aa74a3fa33,0x7465b3514e8df346,0xe67398749927cb0e,0x9c22ac3a58749928,0xf97718c031a02260,0x44119c6200d6018c,0x22180d230c921886,0x31c06b18c7398c7b,0x999a819a26608637,0x48c3248633ccc39c,0x8633c00018cc3ec4,0x91816119c211046,0x21fa431fa63f4c47,0x18c63988e3180926,0x731a1a37d4639e06,0x3a4d0d1be233a0c3,0xa4503160c3a55033,0x6005420610882528,0xd284a2294c0001,0x840fb1039007050,0x314422094a842005,0xc20f3c150810c554,0xd1510c584007230]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x10,0x10000382a0a40,0x4010040108364084,0x1b2040240a09c292,0x200000858000,0x220000080c1381,0x3703ae3adc81b907,0x434db31d051b8210,0x84500022088e2100,0x220c22108639086,0xa90d051a20348443,0x2cc2278840000c06,0x800302269bcc9198,0xfb345e7eade648cc,0x848ca9090610c751,0xcf22a0668088518,0xcf5298a5100010a0,0xc0018a2000060154,0x52800803705f7506,0xc0fb845f05be091c,0xdb1772108433c86,0xa90d034888338847,0x10c434888310cb21,0x344354c64910621a,0x44418865e8edd1a6,0x6d02e44200f55cf7,0x9bcf73ecf748d6f5,0xbcf748cf74247598,0xc541476b14c54996,0x5314c531526214c3,0xa54c569476e90ad2,0x94a9290a51daa31d,0x476a8ed3b505414f,0x1b75233ecf1414f1,0x4ecf1414f136c6e0,0xc63198c61d266198,0x631d8661d26658c7,0xb3063858661d266,0x199831c2c3314c3a,0x54c631882a0a86d4,0x286a0a789f686be2,0x86a7686a0a352632,0x98c384cca78d7330,0xe131c26384cc630e,0x13329e330cc330e7,0x330c64b0cc328cc3,0x854c6318c384e134,0x419345993b5b102c,0xfb3467134599345a,0x11d13194c61c2667,0x8c6384cc630e1330,0xccc198661ce6618c,0x961a4c328cc51c2c,0x6318c384e1344ef3,0x44ef3b4eb79d0334,0x7133453b3469d1a4]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0xa3c,0x55c86a078aa0a82a,0x64a8c781e2a3460,0x87a90f81e26f9d6a,0xe410f572069ab903,0x24d34a55ee25b051,0xfa10a8fd540f753a,0x78a90d842108193,0x740f1819a78a270,0x314cf81e30336066,0xc0cd819a67a63033,0x4c938ca8fde314c5,0x3152df18be364cf3,0xb4cf487c6c98be31,0x52df18a6bf93733f,0xde4f537317c65ac7,0xe37ccb33cf9f1ca6,0x298a6798a679c662,0x9ae96a7e7898a969,0x9e9898a99901f933,0xf18a6598a96f8c5f,0x19e63a9a679c7e36,0x4f3f18a96f8c5f1c,0xe7af8f5f27a7a98b,0xe3cfc7498e679f27,0x99ca6298a6798a67,0x9c6629ae96a7e669,0x8a67a6262a6e3fc6,0x35ac6318e73315c6,0x6289299cc324ceb1,0xeac39cd3358c639c,0xcc37198318fc6458,0x649a69c98c761cfe,0x31a0662466730e73,0x39874d125318ec33,0x306730c933987398,0xcf39d3381e2633d8,0x73c0f1819bc44cc6,0x7b0e739d2761cf83,0xd58739ce93b0e732,0x4e331157150840cd,0x543869aa066abd03,0x355e51a3c82a078a,0xa0aa40c551a3033d,0x486c0e7518f05435,0xa06d465c0cdd197a,0x37f46ac210316062,0xc0cf818b039e0679,0x9a99c0cd819bc066,0x66f0ef819b033f9,0x334cf4c607399a9,0x9c0e733ce3819a66,0xa265e60401004010,0x42117020120704e,0x14b07a8100401004,0x108364080481ca2,0x32270a4800008000,0x210000011000004,0x231c82b9057362e,0x3edcf89a29d98e6d,0x8f521084211744b8,0xfbb07aa10839512,0xe3b0841a6831ce54,0x490e418e68a0a82a,0x42d8a427da42f8a2,0x69da4e6d8aa0b024,0x842c08863848295,0x85841b221604c160,0x987084628b02218c,0x920a584544260898,0x110441130c31d913,0x1d9131d91034fb31,0xef33451d31d691c7]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x2f20d91204,0x628902f20d912146,0x8890433c58108462,0x885e110447084210,0x5a22308210941588,0x8220882528cf42cc,0xf65c253accf6eccf,0x41d1d96cc536c76c,0x8421086a90c4310c,0xe205a421b46219c4,0x4109a0a484448da3,0x10ce2235a31abaa1,0xdea39eea59eedd9e,0xeceb56b79ba849ba,0x858c5e9503355033,0xd50541505057a0a5,0x5051db0d415076a1,0x84210842066c210,0x4721033790870cd3,0xd4ef60c2352cdf41,0xcdf5bcdf6ecdf424,0xdf5746f58c541476,0xb14c5314e6614c53,0x14c53996533413b3,0x4c51aac4294a529c,0xaa2a9e3bd833c4eb,0x42d5d3c59d3c65b3,0xc4db3c51d186d2a0,0xa346066aa0a82a0e,0x540d556827543505,0x41469c2103361082,0x390842108420669a,0x30870d1364ef60c2,0x152cdf574df41cdf,0x96cdf424df5bc708,0x4e1204e709c21088,0x4238481204813907,0xf89c83fc4e71d624,0x90243c961484210,0x8c2238481384e160,0x5e2192431c8e324f,0x9121c6c8844111c2,0x438e580886289043,0x145221211d624084,0x6588f3109c21604e,0x2688798b82721111,0x204799e6a5890240,0x8f343d6b16106c89,0xc79a424a64487884,0x2738fd08c4432c46,0x9b91110858138822,0x1e6234cf34d4fd08,0x44432cdd58c4879f,0xa7b9fa7890cb324f,0x9121f83d487988df,0x2e431ee6b18c63dc,0xcc330cc324c12b0f,0x7319e6b1ac63dcf7,0x52cd6621e7ea1eca,0x1acc32689499c7ba,0x42631fa1198cec30,0xe931aac330cc324c,0xe61ee6354f747cfd,0x3f587b9fa629fa6f,0x98dd61d2c3a58749,0x927cb0f7324e32a8]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x21084212544ac7,0xab8e167d0841ca89,0x59d6420d339506aa,0x248720d1a06f58a4,0x275a42dda4283a6e,0x9da266d8aa02c040,0xb001404854302,0xc836400b01868800,0xe02c005012118c9,0x188140000406,0x2de51fd33f8357a,0x6f7f20f4474d15a4,0x65506ba10841ae84,0x1ae8366487790841,0xae841ae72ca8ef23,0x26ba10839506c85e,0x83550835d06bc90e,0x470d750d3f41ae67,0x9ae9699bc19a0000,0x1000000040000,0xc40002040002800,0x1a60000069801200,0xd3141476801a003,0x446094711d620cc4,0xae890702de0814fd,0x4246680210842500,0x4210842008501005,0xc108408088e01942,0x2380234c9a190eb2,0x2ba441c4b78a05d1,0xb623bc5000000380,0x34c0040012020500,0x200001a609010200,0x423414800034c,0x1202040d04e0d1ab,0xa3b4ef60cf352cf3,0x574f36750f5bd0f8,0x15094246e008e1ca,0x6200038034c00,0x504c01a60400d30,0x28cd0010001a6005,0x8020000a3b400008,0xa51c277a8e79b56,0x79ad679aba79aee8,0x7c0a78a1237a2108,0x4210802108420004,0x28088e0084204040,0x11a665088e008d32,0x28e4a648ae910712,0xde2817484882f145]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x4a5245,0x65291a72b25323fc,0xe14565294a41fcac,0x94c8ff3865291a66,0x9d92991fe709929c,0x9a669c8d73d4e945,0x5259592934d35455,0x5f3b4d3385154547,0x44fd068fd1688623,0x347ec08043c07e9f,0xaa5804043c403cc0,0x7e810f302c43f4dd,0x6003f3010f3f447e,0x9e6421fa7ea826d6,0x88798846230c7ee8,0xfd37cfd3f4479c0f,0xd3c487e9bba21e7a,0x105e7e9faa0b347e,0x9bfa3f4c6e9fb03c,0x746354fd319fa61e,0xfa61be622a3c55c8,0x6a078aa0a861463c,0x1503c5468c10f521,0xf03c4df3ad5c821e,0xa43789bc30699b2a,0x770e381a6ae4147e,0xaa0789fae3f5503c,0x5486c210c41d0840,0xf1819a78a2703c60,0x62c0f13c43d819b0,0x314c5819a649c703,0x3707ac0cd819a5a0,0xa542103c55031547,0x6c15481cea3b606e,0xabd0540f1540c557,0xa1c572073a8c751a,0x3c82a078e8cbd1be,0xad1bea35606aa8cb,0x818b03161081cf03,0x3e067c0c53c53181,0xe27887b031606799,0xe71c0cd3151381e3,0x39cf149e0669ce9,0x9c0cf39d312e9738,0xff3fdce71c6ec1ca,0xe3252531cc938d25,0x71fee71c6ec78353,0x2525f19271ab6e70,0x66e3ddc649f294b0,0xee3670e325c649c6,0xe35ce34fcf1314cf,0x4b4f5595c6b9ce99,0x9ea9fe0f5230739c,0xe38cff71f2ec38c9,0x33cc93e545739c1d,0xbb1e327c649c6e35,0xdce32dc74b8c93e5,0x39c38c9719271b8d,0x737cc533d2d71ae7,0x4a3f83d46b800021,0x40000108000200,0x8000400000020008,0x20120584e160001,0x140728ee3adcddb,0x83b733bc4ecdb36c,0x5500802008020084,0x24a0402409204e11,0xc204010040100420,0xd90201204ac7a89c,0x2e61290000800002,0x40080000406,0x1c77b83971d6e6e,0xdc83d13b344db1ea]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0xd2,0xa066aa0a818aa82a,0xa127423aa0a828e,0xd86a18d421084210,0x842066c390336067,0xf210b721039ccd38,0xcef4054152cdf41c,0xdf424df48cdf114d,0xf3ec7598c541476b,0x14c549985314c530,0xe9549885314cd314,0x76e91a629476aa4a,0x4294a3b554552877,0xa8e789d685ada78b,0x3a78a76789b6789b,0x635200001c01a600,0x2000009468810001,0xa60000d300040000,0x422066c0000004,0x81a666c20689dec,0x19e6a59e6ae9e683,0x9e6b7a1f029be848,0xd7318a828ed6298a,0x629ccb298a6298a7,0x330a62b5a10d8a32,0xd885294a5395e51d,0xaaa2bd43bd573c52,0xb42e573c5493c4db,0x3c51d3c51d19fd2a,0xa346066aa0a82a0,0xe540cb5684354150,0xd41465c210819b08,0x239084210840d181,0x9b032cd3840cf344,0xd93bd575052b37cf,0xb37d0737d0937c41,0x37d231e03194c61c,0x2661c3e650c6384c,0xc630e1332c661986,0x61ce661a4c3192c3,0x2bc65198c630d13b,0xcd13bced3ade740c,0xd1c4cd1a74d14ec6,0x6880210822104410,0x40488091087580,0x4090812000809080,0x82088220884111c4,0x21ba6510c64889e2,0x18d5113c21104411,0xcb8088431442440,0xd0110865908e1ea9,0x1eb23fe5291eb2e4,0xad2364cf3d6523fe,0x47fc8f54557f91ff,0xc39689bd8f5494cf,0x3d517948f395a467,0xcb9cb48cf3152de7,0xcfe60e73d4f51b8]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x108,0x4010802100020080,0x2008401204232c8c,0x111c015800101405,0x108a390eb22da415,0x48cec13b12c0020c,0x5140e01503340a8,0x19a2021425314220,0x94a1418413042510,0x4a5114c386077c0e,0xfd1d70576083c16f,0x80a7036c5c806301,0x4220846210462184,0x2310c67904621142,0x528c4718c4718c6a,0xb0ef6256c3ed8c2e,0x8db62dec144c778a,0x7c34080882340400,0x688231340d1a6216,0xb4239000d104626b,0x4034d5a3b45a32f5,0xa10cda2197a51da7,0x7b067ea967eaba7e,0xb3a7eade7e89e35c,0x6318441188230004,0x208c211898210462,0x1142200c631aa623,0x8c6355880b03f62b,0xac617484b123609a,0x683c53cfd86a066e,0x8df868df80a7a37e,0x1a3561ed0a303374,0x79c0fd13e1a37e08,0x7ea0789fa67c0c5d,0x9b03775ad1bfa34,0xcdf4d75a32ccbd19,0xa6ae8df37c45d1ab,0xa43f469eb5a33f46,0x2e8f7d1aba37f46f,0xa1f02e8cd37d13d1,0x966fac7a354d5d1b,0xe6f883a3df46f9aa,0xb1e8df3351335205,0x106c8100e0100a20,0xd902012021468810,0x3800500005040,0x258000130000,0x142480001014a31,0x50b31597504eb315,0xf331507314db4759,0x91cc108421196210,0x8822384258842113,0x4470902109024684,0x710844d11c246b42,0x420865e8c73bd013,0x754b3750b3754937,0x5096ad993cd0b1a4]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0xe739d83,0x1461324c938cc93e,0x5ce760c5324c9324,0xf97196e3a4f97192,0xe344c7325c64e05f,0xb8d81715817bd134,0x1d957c52136c62c8,0x6491c4218c709bc4,0x718c9210c972b646,0x10c931924210cf31,0x8c93788e31924610,0xc2c90c461c24310c,0x6385d3386453845d,0x6fe0134507386f33,0x1d691d6318ca1130,0x411846c188616482,0x338c6318e1641468,0xb0863548c3248635,0x4cc39cc61088c110,0x4c74d922b05b6402,0x7ea0ec8bd8839909,0x1a431a0c31c2a819,0xa6540cd119ca61ce,0x6531461104a13184,0x1294212942bb04af,0x10505c612ce9c584,0x3041e117c10781b,0x62ee4719e7c9082c,0x908433ccc313c635,0x4843548e510d531a,0xa423886218c9218d,0x522886a988a38546,0x218d3bba67bc5e7b,0xe067bc0278aee7ba,0xee6ea1239863298c,0xf18e7199870f8cc3,0x84c6384cc633c639,0x98661c2661986325,0x8661c2651942b998,0x66318c3462734659,0x3b5c56fdef347153,0x4671345a11bd2108,0x433c8e21942b9886,0x3548471084354c43,0x10c6a908473a1033,0x4c4312068c0c4319,0x71b4cf7674f76fcf,0x771cdf41cf741cdd,0x42466884210cf910,0xd5211c433cc43192,0x4314c6aa1e421055,0x211c4f1946324862,0x98cf218a4210d523,0xb4431aa4718d53a4,0x8e238c431924718c,0xf218b037e06298cf,0x3a5332196e39606f,0xc0e781e24314c6a9,0xaab198cf324e329e]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x901009000,0xa01004088090000,0x91a4040240002c04,0x102278000004005,0x251812c5c3819f,0x7dda01e5ef63ede,0x95a45df033e308de,0x3c62fb07f98e7498,0xe8de0ff46d87c237,0x8f63c6ca6f831f18,0x5153df63d831f063,0xab783fd1b61ccb58,0xf06a9be63ab665a6,0xa86f91bf1b26c98e,0x8ba1a9ca36c390b8,0x34c0000000901,0x28000001a609010,0x20000001a6090102,0xd340b5a009da1,0x94fb6ccf35b50f3e,0xd0f5b50f3ed0f3ed,0xb36c6574a819aa8,0x2a0a8595e82b432a,0xa0a828ed8495282a,0x108421282210840c,0xd872062c0c584390,0xb40cf8206d9a0681,0x9bedf9be859be7d9,0xbe859be858e38000,0xa001491ea0051005,0x3014002800524000,0x4c0700005800100,0x4050140a18b,0x4b98b4b99681f1ef,0xe2bbc3ede7684604,0x4211962148462884,0x41104240a4211344,0x1090290844d105a3,0x4c48d688e710cbd2,0x6d99ba819ba859b,0xa859ba859f67d9e6,0x858c599264a52949,0x926498e639ea70a8,0x6649c2cf99270b3e,0x92992949926398e7,0xa9c2708ba70b3e64,0x9c2cfa9a679922d9,0x927099270a728cc3,0x664ab6789ce70992,0x73a668cc9a649c67,0x98e68b2a8cc0e63,0xa9a70b3e70b3ecfc,0x7a5642709c2709c2,0xc08c5219247388e3,0x24f91384e1384e13,0x858118be53486491,0xc649c647192ad89c,0x210844211c2108ce,0x1104c210441192b8,0x99231992e2992f79,0xa2839c2f8b8db221]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x69503355051a3,0x5438a82b436ab52,0x5415051db0d42108,0x4210840c584a073c,0x250819b039e0669f,0x6d9a82a59bf009be,0x849beae9be7d9be7,0xd8dc130432486490,0x84354c7090c6491c,0x6b11c4748ff21932,0x4a4864992c092449,0x10d5922a6a18d543,0xd35319364a48e91f,0xe47488e2388e2192,0xc1ac98319263a724,0x71086218c9238c43,0x24fd318c921e6623,0x8c64b0e761306324,0xc649927196809ce3,0x8c4871fe27384e71,0xc6270b0232c86489,0xc4719271890e3644,0xe1204e1384e10844,0x111c240902720ff1,0x39ca5890240904b1,0xd31084231d22238,0xc938c48108822384,0x871afa210c5120c6,0x78a44c4c1ad94621,0xac569463b15e6394,0xc3a5486b0e7621a8,0x6a96ca290f621aae,0x30f743d6b56386cb,0x3086a36a31f89bb2,0x8a6298ac31ca6290,0xd61d286ac27eb0f7,0x3f4f33f4f351faa0,0xa90d64d2a3855e51,0xda86ac2a4355ef28,0xed31d1b521b84a54,0x76a8ed31d1b3113f,0x402d1fa624347ec0,0x4043c4043cfd3f54,0xb000003f40879816,0x200c98010f5010f1,0x847e9fa23f44799,0xfd327443cf4243c,0xc4840fdd1fa6f9fa,0x481fbad1fb0d1fa6,0xfea06324fd3f541d,0x18c9d18c9d40f1d4,0xf12941204813907,0xf8902408c521a624,0x842708422088eb0,0x8442104810884209,0x1021044718c982cc,0x982cc9764c97656d,0x5b4e93edc858ca82,0x4090252454120581,0x40580890b0270100,0x902483fc0802016a,0x2320b011235c5813,0x8120000000800000,0x20000211012c59f,0x840f081d9efe3776,0x3edc6d8f04a52456,0x56a0d3691af87491,0x595a569625695a58,0x97246299664d9154,0xd0346d034f5ef4d,0x5bb4f4fb484db14f]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x18c63,0xa4cc83306658c861,0x8cf6198635592349,0x98330cc31aac91a4,0xc368c6ae8d3d1a6c,0xd0dac3259665ac7d,0xb6686a96869f6aea,0xba869f6869f67ba1,0x23ac4719e7c9083a,0x9086a90cc312c621,0x8a43548a21aa6354,0xc93d4843548621a4,0x4338862188622a8a,0x328ed34a47dd167b,0xa467bad67bc0278a,0xba7b9f66ea123c00,0x8688254000d104a6,0xd681a01a62d3,0xb441295a12b5a528,0x8ed6873565573f54,0xb3f5493f50b3f523,0x3f50b159d2a0a819,0xaa82a0a8395482b4,0x39aa0a828ed83948,0x8421c840cd840d13,0x16108420e8221033,0x6068c390346063d4,0x680a82a59be859be,0xdf9be859be919be8,0x48f2a98a111ca129,0x8a03142231800418,0xc3000a029438818c,0x5314c51c308d611a,0xea39837f01be0058,0x96108435484710ca,0x1c4c4310c521aa42,0x10d5310c43388421,0x8862188632488872,0x10819a6948fb6ccf,0x752cf76fcf7574df,0x574f7574dd4246a4,0xc6358c7498f73320,0x37b0cc324ce61ce6,0x354d6358c7b99866,0x1986498dd61ce631,0xcd635b469e8df61e,0xe86aba6b30c9a252,0x671ee7cb0cc330c9,0x33987398cfd1be6e,0x9b46f9efa33746fb,0xf73dd87bb0e73dd,0x2761ce649f2c3dcc,0x93e4b40000000698,0x80700010000020,0x80005a00014b02c,0x4686d0024040002,0xd68ed0235aa8d013,0xcd4b3cd0b3cd493c,0xd093cd0b8dd9919a]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x2125226086490c9,0x21092350863248e3,0x193623a494930432,0x484248c61e4c6491,0xd23fcc64e08e2388,0xe2192c3ec9831927,0xa724738ff210c43,0x1924718c9238c93e,0x4fd318c921e66356,0xc8f91c6325873b0e,0x9b28a4c18c9324f9,0x3192649c65be0002,0x4000000158480201,0x2000001000804808,0x1a60b0242438000,0x4000082203081e,0x103b207640d6d6ee,0xc7db8db16d020080,0x2100420d90201207,0x4e0200002008020,0x800020001080,0x4000433c0000850,0x139097202e52dcec,0xb94942d0b3552319,0x21aa426086790d5,0x2108679886354862,0x98c92388e26086e9,0x92910c6319e43cc,0x862c88e2388e21aa,0xc43498319263a2e4,0x73911210c4319e43,0x14c6491c6a9f3a31,0x8cf21964748c6ab0,0xe761d2c3dcc649aa,0x7c98c933cf92a820,0x8042284220882700,0x84208480108c1088,0x200004218750104a,0x22884260c8098773,0xf266fe0f4980d14,0x30ee6360c7498f7,0x3320c34987398d56,0x192671ee7c9b06c1,0x8f7330ccb50cc39c,0xc6398cfb1b06c68c,0xb31eec3dd0d48cd8,0x619263ab6671ee7c,0xb0cc330e7319ec32,0x4ce3dcf9d1be661e,0xfa37d864e8df61ee,0xc39cf749d98b30c9,0x39cf961927b9f25e,0x663194226000218c,0x430ea001a42318c7,0x4999051a2c218d50,0x324431aac218c700,0x8006880001945b0,0x6b61f6c804fd5758,0x7db0fb3212348632,0x8c739950334ca819,0xa03218c51a2a528c,0x200190630001000a,0x50e2002a8a200008,0x2b303ef4a5c20182,0xbb03ee07dc0db181]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x1001a6,0x201a600400698000,0xc0b101c800d35,0x382143475884212,0x84629858208c5810,0xcb540f18120a3f54,0x6242103361081e30,0x24210842040c2108,0x18c9818c9818cf81,0x8c9840cd840f1249,0x370d6358d631cf64,0x94d661a6ae328675,0x8f5619344a4cee1c,0x66318e7330ccc18c,0x5318e62b0e7318e6,0x340cc3a4cc324ce6,0x1d2631d866198649,0x9c739c6c39cc679c,0xe93c081330c9319f,0x3c4c67b0e7324e3,0x61cec39cc938d873,0x9920e96ab9c7f9fe,0xe738e3763c6b9929,0x2b8c938d1571fee7,0x1c6ec78d7324c71f,0xcc938d5b738c570f,0xae324f94a58771b3,0x87192e324e371ae7,0x1a7e7899e67a627a,0xc22e35ce749cf559,0x707a9180000b0016,0x69800034c004,0x3000000000000000,0x1ec00020,0x4211047588eb0296,0x714075820d0257a,0x36c5b40005000470,0xff0029c028000028,0x238000140a0000,0x7b008000000a0,0x514688040314eb31,0x4eb8e503e38bcb07,0x8d89dad08c5801c0,0x1a600200000f6001,0x8000000840006988,0x800000000c034cc,0x74801c0080231d70,0x9a1ea5a1ecea1f06,0xa1ea5a1ea59ba848,0xc800000000000000,0x400000000001800b,0xb00080000001,0x8841202052c0ce80,0x3f029608340959a0,0xf13b108466884210,0xa90110421084232c,0x4411042108501196,0x4119708105c32c90,0xe5882e60ff3ad473,0xcd6d3cdc53cceb3c,0xceb3c6a13cd051a4]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0xc95,0x9ac631d263dcccd3,0x30661926730f7319,0xe6c593d358c7b9ee,0x959acc43cc7bb286,0x3750f5ad864a1a9c,0x99d63fcc63f4c7bb,0xcec30e731d87498,0xd5c28ac330cc324c,0xe61ee6354f747cfd,0x31ba7e9e27e9e6c3,0xdcc43b0c93258749,0xee8fb0f761ee64a4,0x2c3a4c938ccd2108,0x19aa82a0a8192af4,0x1505435a540cdd3a,0xa84210336064c1d,0x39f90334c584206,0x6c2064c0c93ad475,0x2d6d37d4937ceb37,0xedd37ceb3c4db1c2,0x51e2ae43503c5505,0x41503255e81e2a34,0x6087a90f81e26f9d,0x6ae40d3572087a90,0xde26f0324d34e54e,0xe1ff0540fd3f547e,0xa82a740f1521b084,0x2103260e81e30334,0xf144e103c4c581ce,0x67c0cd819b03c4f1,0x81e27890b0336066,0x99271c0cd324e32f,0x82108420040010c4,0x2104201880910003,0x1040218cf210c678,0x8812806404c959a,0x69333a6427417992,0x3310e29ec6294a3b,0x58a629965314c51d,0xac53152651870d14,0xc541476c14c5294a,0x528ed528d1f29468,0x98e6c902a39e2759,0xbe7d9e2c29e21e9e,0x242a1a828e108c53,0x14eb13907f890240,0x8c541ca2408d3170,0x5417906bb0c5a24a,0x2e08c572b62708c5,0x71f22709c2315862,0x98e4314c956c5431,0x5371084211062618,0x879890f10842618e,0x7218a2e18a9b88c5,0x110443145c618a23,0x1486299e998b8431,0x587398a3f97c3008,0x881403014602800,0x80a00c0b101660,0x28601d241784c625,0x6210846110661608,0xc32584f1987bb084,0x618986290d3188c3,0x30e961987b9a0461,0x8fd331874b18c261,0x8632586325863258,0x63258c3a58c1f4a1,0x486491c4b1244324,0x84218863248e23a4,0x4712ce56c864992a,0x591c4711c6f18f33,0x19264ab647192719,0x842310d218c9a27,0x2471086218c9238c,0x93e4c6491c649c67,0xe98c6a91c633c8e6,0x1d24c18c9260c649,0x927198c9324e32b2]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x1400000600,0x180002000b000,0x8000000008402020,0x6cc0b880ef030605,0x5c08098ef13b2192,0x4910864b88649084,0x310c64f8c6491c49,0x1244324c93ac9224,0x892350c8798c9b25,0x24748ff21084610c,0x64d0c6491c421886,0x3248e3192471927c,0xc0c633c8e31aa473,0xe72618739306324,0xc93e4c6499271942,0x89ce138421104410,0x84211844109c270b,0x232c86490c72192,0x2708442090881082,0x308c9404c940cc93,0xacc9524eb3ace96c,0x5c6d8c800d307014,0xe2860a0380a0380b,0x50864828040100a2,0xd70200805906b82,0xc0b5119260080000,0x38041000001014,0x40300c53acc53,0xacc940f8e2f0ebe3,0x62e36c7e4d3e7143,0xa72844f288c9934e,0x538699a67cd0c977,0x39ce193c50f9c317,0x873f0eb3ad8140d3,0x5715353ad356c521,0x36c5a0c680898208,0x401816318e90020,0xe008034c80910c6,0xa9006108c2208c45,0x886310c47310162,0x56c1ad9229fa75b2,0x6f62566424640c63,0x9cc749990660cc32,0x4ce618c6d18e933b,0xc36186618d56192,0x6718c9b68c6ae8cd,0xd196c330e9630c96,0x19295a0286a9686a,0x92a5a9686cde86a5,0x67ba123ca0770f90,0x1c01a6000000b1,0x8d5000d302006980,0x34cc69e000000d,0x3311000000621aa0,0xa0040318c720d013,0xcd6b43d6b43f0343,0xd6b43d6b375091d1]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x6e1ac6b1ac639,0xec929acc34d468f0,0x9361a66b30c9a252,0x677143318c739986,0x61986498c761ce63,0x1cc6869848998649,0x9cc3dcc63b0cc330,0xc933987398cf39d2,0x7819a679a0669cf0,0x33788998cf61ce73,0xb0e761cec39cc938,0xd8739928996d1084,0x3108a00800218821,0xc639c84000c410,0xc02208633c04409,0x40320264acc7d997,0x131b7a3bcd1b988f,0x14f739c7fbb1e324,0xc7324e3739c62b88,0xd7192e315c64b88b,0x33ccf719384e5019,0xce734e4ef3bcefb9,0x6f138cef15402000,0x1204808100000,0x2c04205e0000004,0x8120204623400903,0x80408020585805a8,0x80d1b3a202c1b074,0x55e8809de848c082,0x4040240002469010,0x400120000090040,0x9000004858000000,0x81205002009c0b3,0xb76406d45d9d334d,0x47b20277a122e421,0x5842108c22384810,0xac210bc2222c2108,0x4621924709183fc4,0x23108e1208226056,0xf203e82fc809de77,0xf95732509c2022f8,0x501202040,0x1c020400,0xe024040a0458,0x388100401381c34d,0x4755db334d4734d4,0x734d0534d473bcdb,0x1810200090000900,0x800000084000,0x698b000000000040,0x908080700232c020,0x5a13b3676b4ecc1a,0x1ec1da133bd09168]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x2c00580001a60,0xd300100100000,0x100020001,0x2e0001000008412f,0xa03ac07d825901de,0x5f40bec0db17700,0x6058c0b1800102,0xc02024204844208c,0x43084661d2421046,0x218a32285a218c29,0x188e311cc4ad87db,0xef3bcef601ec274,0x6184470080284002,0x244048000004041,0x442104240884208,0x865908635444110c,0xb62844218a4313e6,0x20cc7d9a7781de62,0x6c5f0c809ac6b18e,0x7b24a63a6c9e9acc,0x43e0beb3144f4d66,0x19344f4ceb22a6c1,0x8c4e99866189b619,0x26730e931ba6368c,0x74b0cec30e731d87,0x49dab098d5619866,0x1926730e931aa74a,0x3fa312ba337465e8,0xdf311ec324c961d2,0xc3a708fb0e9324f9,0x61d2649f2622210a,0x42409c2108821210,0x2148422108e12042,0x908463a442110847,0x90e367442784823,0x852325013254b326,0xb32549425093dd2,0x3721634800000a07,0x1400000404840a30,0x8253142d31441294,0xa265425294a513ca,0x23a075ab27dc0ef8,0x1df04160778a5000,0x28002387f8014,0xe0154e0000a0000b,0xaa000000004b8,0x20000000528d1550,0x8500c55f7875c6b,0x4bf259e127c664d1,0x6846540001012202,0x40100d30014025c0,0x1108410850218d5,0x1104432c82121500,0x19a2210c7598fb32,0xe26247477989515e]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0xc65318,0x7099870f8ccf18e1,0x31c2663187099866,0x78c70b0cc39ccc33,0xc67b0ca29ccc531,0x8c630e1384d12a4d,0x124cedb046f574d1,0xc54d1664d1684730,0x84210cf21aa4328a,0x7310ce211c421aa4,0x310c4310cb212103,0x34c6491062188624,0xd1840cd354c6a9a,0xa48b067bc1a7baba,0x7bb8e6fade7bade6,0xea123a2000100400,0x10000000000ac,0x2401004010040240,0x9090800000209c00,0x104205901b207640,0x6c80a8ea3d90571b,0x62d0836508420d93,0x66567210841b2895,0x9d84228828d14439,0x4cf8e33bce33ad5,0x940ce398cef3bc15,0x4144ec4812052120,0x4e41fe24090232d0,0x9892c4c48d912102,0x109c210884238481,0x842338447090211,0x447090e3954421a,0x22418c7922e29192,0xed9927599367992b,0x899a779ce82b8db2,0x26051c7180140001,0x4350c93d40001a60,0xa0000b0240b13120,0x14203100000,0x40a0280113c6a78,0x1c4af880a0370f1d,0x3e28fc644c75a46b,0x8c73f12b358d6358,0xc73d925359869ab8,0xca19d63d5864d129,0x338e738cc631ce66,0x1998f18c63e18739,0x8c739d2731a06613,0xe66192671ce7cb0f,0x7318ec330cc324ce,0x39ce361ce633ce74,0x9e06699864c0cd81,0x9a633d98c30e7324,0xe361cec39cc938d8,0x739925298d800800,0x2840003844000,0x16002c0000069800,0x900120024400000,0x6000000004000840,0x202040414581d302,0x8e0044080990918b]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x1084219e4354868,0x1a44338882488621,0x886599c44109a21a,0xa62224631f062188,0x6599c4468865e8ed,0xd1a667389d404f74,0xacf73ecf75244f81,0x4f748cf742479448,0x314e5108b3108462,0x88cb111841504658,0x90232c4a11964315,0xc240846588822604,0x2128465930e20882,0x51c2a26d01375233,0x756b374fb375773c,0x605375091ea63150,0x5314c5192cc28b16,0x298a629874a8c963,0x946898aad698a3b7,0x4e531476f94a51da,0xa5192a324ef51cf1,0x525493ecf1674f14,0x14f1524f136c7098,0xc541476b14c5314e,0x6594c5314c3a54e6,0x214c56b4cd15ec42,0x94a51daa7290a51d,0xb4518fe51da769de,0xa39e275a167d9e2a,0x49e26d9e2829e26d,0x8e3e950540cd5415,0x541caa415a2bd50,0x541476c1ca44210e,0x42066c2108420e82,0x210336063c110316,0x83bd015054b37d0,0xb37d0737d0937d23,0x37d0b1c705000002,0x8002380001870d00,0x50000580010000,0x568210000001,0x28aa010aa029c5f,0x7875c6b4bf227e15,0x3c064d1684618cc0,0x90c619801014602,0x8ad512f01ed438a8,0x57514ea2ac2d0421,0x8c5119621204451,0x5641090211962108,0xcb20882108424221,0x3349e7084411044,0x32cd581a30256133,0x754b3755d3750737,0x56f37e05375091c2]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x10843,0x1c8661a263148831,0x10639b24219e431c,0x8661c26b1304c488,0x4510c5c90ce218e6,0x21886218ea344865,0x1a26948e74ace74a,0xc7719ce7914cd99c,0xe7644c75a47e4003,0x18020588230040b1,0x80401764119c6118,0x42330e721046218c,0xf22850019a4318cf,0x318c67988e6202c4,0xad87db05b3f43362,0x46c2dcc848d98150,0x4412802d01441,0x189010a103348411,0x89033e002b542818,0xa4040d033e04f1a0,0x67e97d3f4ebd2b3a,0x5c7477e81bd16b03,0x6c654c6318e76419,0x8330c933985e98d8,0x330cc31aac324ce6,0x1cfed18e933b0c36,0x8c6ae8edd196c330,0xe9630c9660ef4050,0xd5250d3ed9d6750d,0x48d0d524f7424780,0x4213002108423004,0x6214242e485d9075,0x20b2a0c485985790,0xb921086790d52194,0x6220ce21aa471086,0xa90c434884f48848,0x10d531106a9ae621,0x88621ab034606819,0xa69489f76cf75acf,0x748cf78bcdf6acf7,0x48cdd42479484211,0x4014840012442088,0x5988ce0108431c84,0x35486828d1308865,0x88ce113c40008210,0x4c00846404c9598,0xb731f6641cfd814c,0x9199091ae2120c21,0x8ea219e4540cd228,0xc6781565314a2004,0x418c1014003042,0x29455b147080428,0x16b05f7495c0fb82,0xf014e091c0db190]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x10,0x8427204e10844111,0xd6108422108e1204,0x2108c223ac211084,0x7090a213c2418c71,0x48c9404c93acc940,0xcc9524550ece7415,0xc6d8ca8842738422,0x88e10842709c211,0x847384230882160,0x46590c9219243244,0xe51082308c9404c9,0x524c940cc95259d6,0x74e7415c6d8c838d,0x9739d8c192e73b18,0x324c93255b779c5e,0xb8c9716263993e32,0x70cf9decf9d78ba0,0x73ccf331a0a719de,0x2942a09029090274,0x8f51205c12096222,0x4473842138421108,0x470902108467088e,0x120422088e121c6c,0xa884f48d9120ce90,0xa464bb6649d664a0,0x6648c66687273a0a,0xe36c80c000001401,0x880b000007002238,0x50022000ca004,0x314c332cc131489,0x31469314613841f1,0x22150481484813a4,0x7a8902e08cb41824,0xb131236442138421,0x1084709021084670,0x88e120422088e121,0xc72a8843464d4890,0x631e48b8a4649d66,0x4a06648be6686e73,0xa0a4068420ff4211,0x6918a842108b1fe8,0xc2108b23083ff923,0x1531460e3b25275a,0x5281a5371a6b58a4,0xa8297e6d8a502804,0xa0000a02c0b1,0xa9c05107f8014000,0x1435300000002ec0,0x6b1000000c431c14,0xa80350c7494062,0xa0262a563c9f7c17,0x781af19131d691c7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk book p10u3d2 p10u3d3 184 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem c0 : R 0 8 (p64 [0x10614c2a10,0x830a8958e2b90615,0x60d0830a8958e2b,0x8c7e1060d0644c19,0xeb41853068450616,0x4686c704e2ac7718,0xfc1c138e8ad08a20,0xb9a248720b99b931,0xe6c4c7a5d31e6c4e,0x79a731ea75099e73,0x9261c9e108418330,0xa83228971c842106,0xd060d001d12e3bc,0x8417f417b420c1a0,0xc2c8d097f3c2e31f,0xe38f243905ecc59c,0xd3626c52e9cd34e7,0x34d89cd53a79cf3a,0x3730e3eb630b630b,0xc3c34307438a60cf,0x5d8c297d3bf638b6,0x38b6e528716d438a,0x60cbeda94a1d1b52,0xc757c65696a70bef,0x294f50be8032fa77,0x4f39dd3ce7659e9c,0xf34e7759f9dd3ce7,0x24c391918530a01c,0xc8983422614d09d1,0x3a6614c19bd3427a,0x4c79c73066f4f19b,0xd3a66f4d09e331e7,0x64e98013626c50fa,0x5d39e69d0f9b13ce,0x79ce49871c3b185b,0x185b1c5b729438b6,0xa58ea973b50c8d0c,0x1d0e2983423630a5,0xcce9e0fcd2943d36,0xa1c5307ec52d4e17,0x3e529ea1732fa774,0xd89dd4ba84d2e9cf,0x34e7754e9dd3ce7f,0xcc3910e002e0c2e3,0x1ef78e3e0b99952e,0x78343e3238307e38,0xe60cf5e0c29733df,0x83f3ec78e3e0b9e0,0xb99c33e3ec1b92e2,0x5cce39712e7e2e7e,0x2e671cdca4548a7f,0xd2e9ff4ba804d39f,0xf63a79cf39ff3924,0xc45ccb997b3025ec,0xe99733265f401993,0x2e664cc797330a5e,0xcb997b3a65ccc997,0x33265cce399331e5,0xccc297b2e65e4c59,0x9331264cef989322,0x74cf59932f664cbd,0x99331e5ecc19793b,0xa774f39e7442ae50,0xda09442cfced9e74,0x4261d109e72e1372,0x5f4c59792f26fcbe,0x9793225f4e29792f,0xa5e4be99d3726740,0x97d2f260cbe9f92,0xf25f4bc9b92f2664,0xbc9e1332644bc98b,0x2f26fcc59793065e,0x4c19792f25e4bc97,0x93ba774d8a87362a,0xe4e79a73b69cced9,0xc93b6724ed9c92c0]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0xc02fc185c6,0x3def1c7c17332a5c,0xf0687c647060fc71,0xcc19ebc1852e67bf,0x7e4b99c331fec78,0xe3e0b9e0b99c3c1c,0x7f60dc9712f67670,0x5cfc5cfc6e412f80,0xba033fed34ff9d74,0x269cffa73392724,0xffa4527c05a5ecc0,0x97b3be604e597b31,0x60acca9c12f660cc,0xa9cb2f6604e697b3,0x120a4bd98b312654,0xd098937a68cbd9d9,0x302604c598139665,0x4f298132268cc099,0x5342604c19953026,0x2cdf98b3c268cc58,0x1d302644c8815406,0x73d5c9fb34e7ed6d,0xa1b4367ece79fb36,0xa6466e4be98b2f25,0xe4df97d2f25f4bc9,0xa12fa714bc97d33a,0x6e4ce8272fa5e4be,0x9793425f4c297937,0x2094bc9992f262cb,0xc9bf316644bc98b2,0xf25e4bc9a12f260c,0xbc9792f274cbc9bf,0x2f26fcdf9b13626c,0x55c9cf34e76d4e9d,0xb3ce76cd89db30e5,0xd9ef1712ee5c4ecf,0x8b89bff1852f65f4,0x1197bf171f1713b3,0xe2e260fc71cbdf8b,0xdf8b8f8cf991f191,0x2f262cbd9d933e5c,0x4c19713065ecb897,0xb2e25ecec9d32f67,0x64bc9d948a8bd00a,0x5d01682500b1d402,0x914ed9c940261cab,0xcb99732f6604bd9d,0x32e664cbe8213265,0xccc998f2e6614bd9,0x732f674cb99932e6,0x64cb99c732663cb9,0x9852f65ccbc98b34,0x65ccc99df312644e,0x99eb3265ecc997b3,0x2663cbd9832f2764,0xbd9d92f6764ec99b,0x35a884cb9b735e88,0x4d99db30e884f3a2,0x130e61a6e4be98b2,0xf25e4df97d2f2644,0xbe9c52f25f4bc97d,0x33a6e4ce81f2fa5e,0x4c197d3f25e4be99,0xd2fa5e4cc9793c26,0x64c897931662c0e9,0x992f260cbc9832f2,0x5e4bc9792f26fcdf,0x97937e5e4ecad540,0x67b4ebb1560676d3,0x99db30e76ce49db3,0x925d864c0d9933a2,0x655479953d265506,0x9e959264ce89994a,0x25e51499941a78d6,0x499331e745159994,0x1a78d6499331e745,0x159953266540c993,0x33264ccc9c33268f,0x4cc9e532605ccca0,0xd3267fcca9933166,0x8cdc815326734cca,0xd346734dc9fb326,0x8dccc99533270cca,0x9a5332794ca9a533,0x2834ca9cb41a9b4c,0x59b132a914cc99b3,0x16b54c59db32ab8c,0xcca0d3ca894cca0d,0x41a9b4cca0d3ca89,0x4cca0d41a9b536c0,0x99953467eccaa0d3,0x467ecca9fd0226e4,0xfd99534a6e4fd995,0x34a6e4fd99539668,0xd4799551e89c0799,0x53fa89cdca5b44e0,0x353eaa732a804dca,0x2132a7fcd19e9346,0x7a4fea513467ecdc,0x9fb55269cd19cd3d,0x2becdc9fb3c6b24d,0x19cd3f693d3e9a33,0x7271cd19cd3728b4,0xd19cd372834d19cb,0x3fa73d1380b4fa6d,0xcfeb153727ecfeae,0x33727ed16a4f3728,0x34fda6d37283516a,0x4f3727ecfd8094ba]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x1892f,0x6604bd9813965ecc,0x597b32a5ecca9a52,0xf613cc097b312134,0xbd9a333a654bd995,0x31e624de98130262,0xc25981302644e099,0x5302654c099531e6,0x4c198b316654e59,0x8b3de66cf98413ee,0x7ed339fb36695d0d,0xa3736a8dcdb9601b,0x92fa62cbc97937e5,0xf4bc97d2f25f4bc9,0xa52fa7e4ce9b933a,0x124be99d2fa5e4be,0x97931e5f4f497933,0x262c23999316664b,0xc9cb332644bc9792,0xf25e4bc98f2f260c,0xbc9e33ba66d1783f,0x32e6dd049db54276,0xd839db30e76ce496,0x529c2ffc3c74e18,0x3a185e50b897d4ab,0xca70f1d3860e8617,0x943d25c69ca1bb3c,0x27c515d0c29bba18,0xb333c307c307ce17,0x1e1793c6774cd9f3,0x46a65cdba6746a6c,0xd4c98753279ced98,0x723f31e65cc7a330,0x8a734d2a1f31e8d4,0xc79e53a67950f98f,0x3d669555a3955669,0x50fa4f32e63d199c,0x356a84d0b9e568a8,0x4d459a531e10d1c8,0x41472a9d2798f54a,0x70cd29e534a7950f,0x9a541687d5183f46,0xa8041e9a547e8041,0xd9c34da59642e65c,0xc84217321985f4d2,0x2e277c88338882e6,0x61485ec842e64310,0xb99a44c173062671,0x9331e4c10bd90c09,0x7b3be42e65ece990,0xb998c9b0ca97d4aa,0x691933424c17338e,0x6719331e4c17338e,0x42288605a4418b99,0x10621a44419c4428,0xdc93c62e6a37264c,0xd9933ae64c1c813,0x34e64d39a9139272,0xc2e6c2e70316a2f,0x6a2fa5ecefb0b9a8,0xbe97937ecb17330a,0xa2fa64cefb2c5f4e,0x2b0beb14a517d628,0xbe97b517d65945f5,0x9653146658a618d5,0x5186355e61955315,0x802b67145f61c52,0x9545515e55145f54,0x5f4be823517d2fa0,0x8545f4bc8372f28a,0x4ce9d702269cbca7,0x32f2724d5cb99732,0xf6604bd9d32e664c,0xcc9933a65ccc2993,0x3a65ccc297b2e664,0xcb99933425cce399,0x331e5cce397b2e66,0x74c49a30525ccde9,0x933a6624de9932f6,0x64cd097b3b264cc7,0x97b3b26741397b3b,0x264ce999d03e0650,0x1a213ae03cd3a213,0xea724e497be01a9c,0x3067830b80638f17,0x7f1c7c17331a5cf0,0x684cf9c73227af06,0xfc71cc1a11c1852,0xfa7bf071cb99c331,0xfec78e3e0b9e0b99,0xc3c1c7f60be99f2e,0x671ccf973f173f17,0x338e5f51ea033fe7,0x24ffa5d01a69cffa,0x73502724ff9872cb]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x5ed0097,0xb3821ccc49814025,0xecc09a52f674d299,0x7b32a794bd9d932a,0x804bd9dd302b1532,0xac53028051b9972f,0x6704c09a53e2becb,0xda133821c4ca9fb5,0x22a64ca9e53d21bc,0xbda133828fcc097b,0x30280532a390da99,0x5139ed2f68e513a3,0x72f684cc09a53026,0x94ca98132a794c09,0xa532a804c0a0f402,0xa5d2986b4a68d4ca,0x9cb4029b4c0a0f34,0xa16d299ed4a68852,0x98693028d4ca9cb4,0x27b4ca9cb3caa5d,0x36d0614c2a10830a,0x891ef438d0e1060d,0x830a89582eb8c7d,0x9060d0644c19eb41,0x8530684506164686,0xc704f4a2b718fc1c,0x13f2acd080b28312,0x8921c8373431e7cc,0xc799731e19cdba67,0x31e6cce49e742661,0xc9e108418330a832,0x28921c5c50841834,0x183406344a8ea210,0x5fd060508306830b,0x238343a2e34a5dce,0x1c90e418be1cd3e6,0x114cb9cd4ce73432,0x9cd366944f398730,0xe3eae342e739c63d,0xd8f1733f2685ce71,0x8f763c5d7c5d4c7b,0x8c2b9c15dc655c5d,0x4d2b8c8e1c5d5c5d,0x4c7b8c19792e25d4,0xd29713c6795ae9e5,0x32e6dd339e536672,0x4f39cb30e694cd91,0x518530a18cc89834,0x22614f198531e70c,0xc19bd3427a4c79e9,0x3066f42a9bd09a6f,0x4d09e331e78c249e,0x33367cd0f99736e9,0x9d0fa4939279cc39,0x871c3b0613a217ec,0x616c176d42ff43d3,0x6a58d0f8c69bb3d2,0x644f5d8c1d0f4983,0x423630a5f4dfd8c2,0xd2d43d36a1d13c7e,0xb52c6ec29d8ce9bb,0xa53d42fb43d266cf,0x9a1339284d0b9b74,0xce84cd9a69392a04,0xc393ab8c7b9ce718,0xf761c5d4b997531e,0xe30ae738c7bb1e2e,0x67a4d0b9c145c655,0xc5d4c7b8c8e1c5d5,0xc5d4c7b8c19792e2,0x5d4c79713c663d08,0x9e53e6795a29b74c,0xe794d99c93ce72cc,0x39a50b648c16785f,0xf87bcbf9e1e17f3c,0x3c2fe707860c2b97,0x92fe6f786ec2af0b,0xf9bb0a65fcd09bb3,0x7a144dd97f2fe5fc,0xc899131612cbf97f,0x2fe5fcd097f30667,0xcbf98b08e6ecc59c,0xb3166fccda2f0867,0xdd2ca094b26cd28a,0x1b4a2ac4da9b52cd]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0xb185,0xb185b1f9b50bfd0f,0x4da96f60ea9bb323,0x630743d260d08d8c,0x2d0f7d8f49733d26,0x3cddda87a6d4b173,0x3d363d34b1bbb17b,0xc529ea17da1df3e6,0x84c1da130e26dd0c,0xa133669a4f39dd30,0xe4a6e31ee739c63d,0xd8f175717531ee30,0xae738c7bb0647c7a,0x4ba973738b8b843b,0x8ba98f7191c38bab,0x8ba98f71832f25ef,0xc714f497531e64ce,0x998f422794d69e50,0xde6dcd79e546272c,0xc39c93626955d933,0x1a986a05e7462e1a,0x317011ba3170d181,0x87b422e05e7467e0,0x6a444c3462e06ef5,0x33ba2f66a4cfe84,0x3c0c4eb5a317a2fe,0x62cf0e8bb977d18b,0x3161ff460746ef45,0xff5ad17bd171d1a3,0xd181d18bd18b3761,0xef45e4c59bfd1773,0x1683f462cc5877d1,0xa3d18b30283f462c,0xbc9bf3368bc369f7,0x3fa824fe9b33fa86,0xcfe8853d733e5c4b,0xb9712ee83cb89772,0xe262cb898134a5c4,0x419772e267c40971,0x2ee5c4c499d30263,0xccf9bd2ee5dcbb99,0x12ee644c587f2ee5,0xdcbb9812ee604c79,0x7730662cc5977322,0x644c0a0f31677ccd,0x9ad3da7dd1b9b746,0xe6cd1b9b54ae9152,0xc9b72ec3725f4c59,0x792f26fcbe9792fa,0x5e4d097d3f25e4be,0x99d3726743e97d33,0xa5f5209793425f4c,0x29792fa5e4cc98b3,0x325e4df98b32262c,0xcc9792f25e4d0979,0x3065e4bc97937e5e,0x4f19793c678ccd9f,0x30d665cdba193b66,0xcced9e73b661ced9,0x872eca5385ff878e,0x9c37f430bca1712f,0xa95794e1e3a70c1d,0xf4f285c69ca1bb3,0x2343226ec3dd0c59,0x99e183e183e70b8f,0xbc9e337e5e4f1f0,0xf199b45e8d4cb9b7,0x4128d550a35392a6,0x4e49db30e49e6e4b,0xe98b2f25e4df97d2,0xf25f4bc97d2f2694,0xbe9c533a6e4ce879,0x2fa5e4be99d2fa5e,0x4c797d38e5e4cc97,0x931662c3b9992f28,0x3ccc9912f25e4bc9,0x792f263cbc9832f2,0x6fcbc9e32f2764f1,0x99b4067b4eb9b760,0x676d189db30e76ce,0x49db3925d85ccb99,0x7b3025ece9973326,0x5f43a9933425ccc2,0x9932e65ecb997b3a,0x65ccc9973326684b,0x99853265cce397b2,0xe65e4c59a339671d,0x1297330a68cb9993,0x2f664cd097b30664,0xcbd97937e78cbc9e,0x32f6764cd9ad4426,0x5cdb9af4426cced9,0x8744261d109e730d]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x5d4509e513e5d5,0x397513a5d4b9981,0x31a634c697531e63,0x5169753128b4d2ac,0x32ea63cbe9dd2ea8,0xb4c6a2d496b0cbaa,0x72e65d4c697531a,0x794ec98d45a5d4be,0x98934625cba98d2e,0xa5f52097331a5ccc,0x698d43a9fd96a736,0x5a7d535a9b5026cd,0x96a733fe61cc8c4d,0x99332a64d2a98b13,0x266506993332794c,0x998f332834c99953,0x8e64cc59a333268c,0x4b99949668ce6999,0x41a68cc599541a65,0x4d29c3332654c59a,0x312662cdf98b41e6,0x64d1999332665259,0x993f28753f9f55e2,0xaa5569b3366aa56d,0xaa93667ecda97b9b,0x92fa62cbc9792fa5,0xe4be9794965f4fc9,0x7937e5f4ce9b92f2,0x5f4ce97d4825e525,0x97d40e5e4df9b92f,0x262cc59992f26fcc,0x59a52f2664bc9bf3,0xb25e4bc9792f25e5,0x259794968759c9f5,0x4e29ad569db36676,0xd4e9db36676cc396,0x1732e65ecc097b3,0x7e5cd039932fa254,0xc997332674cb997b,0x2e65ecc797345a64,0xcb99932e664ce997,0x3312694b99a52f26,0x2cd18932e664cb99,0x934965ecc797937e,0x764c997b32664d0e,0xa7f44292535a6b44,0x29ccedaa1442c750,0x9872cb10845c7c2,0x2ee212045c482238,0x5c10845c445c4423,0xc4240a84511c2e08,0x422ee2468442ee24,0x8b88bc241713062,0x2ee5dd0790c0a8cc,0x91c604d288bff8e8,0x8902410447091031,0x70e40c5c0bd9893e,0x61cccb9894326244,0x89893667f4f396ae,0xc2e0c297141fe30,0x7e3f260cf5e0c297,0xd37f830a5ccfc98f,0xc1f9c171f78fce0b,0xee0b99f9c1f9f7bc,0x70f05ccc6973c1d5,0xf60469712f782e7e,0x2e7e2fa5f43a9df3,0x3677ccd9d332e6dd,0xc9df366724f39dd,0x30e51ce306e739c6,0x3dd8323e3f25d7ce,0x738c7bb1e2ea5ccb,0xa98f7185738b8b84,0x5b8ba9a57191c38b,0xab8ba98f71832f25,0xefc714fc97534a64,0xce99e5336794cb9b,0x735e795189cb30e7,0x24d89a53364a1ef0,0x8f2ee5c4ecf8b898,0x3f1c333be2f663fc,0x744b899f2e260fc7,0xa4bd9b92f663fc7a,0x4b899f2e2764cf9b,0xd11267cc4881f1bd,0x2e260cb89e32f667,0x4bd98f2e278cce87,0xd33a78cce87933a7,0x4ccd9f340265cdba,0x19402924e49e72c1]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x90b33822c646ae,0x42be523e32b52d23,0x7830323e26ad30c,0x8d5f0c8c8f89a33e,0x279515c8d5c8f8ca,0xd2b1c137b895a569,0x625c3c722e2674d1,0xd8f89af4be96c56a,0x5b35ea3d4da994ce,0xa3cd39b730e4c66e,0xf85fcf0f0bff0bff,0xbf9d5e1833165e4,0xdd8abe17fe1bbe1e,0x32fe75786accf9bb,0x2fe5fcbf97f2fe75,0x4bf9ab2ee5fcbf9e,0x137a5dcc598b2fe5,0xdd0398b15269d2fa,0x1943294556a51432,0x944d3a5134e6dcc3,0x9454a523e3291e19,0x1abb7053da583032,0x3e3291ab91f1b4ad,0x2c4a46ae46aed2b4,0xb1234679646acbf9,0xe137a5dcc59a3b1f,0x135e97d2d9af51e9,0xad47a094a282547a,0x936e61c844cf971,0x2ee83cb89773825c,0x4ee9772e262cb898,0x12e267c5297133e6,0xacb89a12ee5c4c49,0x9d3025c4bb9852ee,0x6acbb9773025dcc0,0x977316784bb9ab31,0x662cc09a534a6050,0x798b35e97cd79af4,0x6e9ad1b9b746e6dc,0xd39a74b26dcb01c8,0x1d03b9d8c1f92ea9,0x55c5d503b9c63dd8,0xc1f92ea5d44e9754,0xee718f71a531eb0,0xf07e70694fcac32e,0xa92cba9a545a894b,0xaa07496b0dc81fce,0x136e2eae3725ccba,0xb8bae125a7f4969c,0x5258a34d6a6cff9b,0x34e6a74c79872ba7,0x39c63d03e0b89757,0x17534ae739c63dc6,0x3f05c4ba9732ea69,0x5c5ddc655c5d5d83,0xf25dd079753ca5cc,0xf2975496e40e62cb,0xd9757175c22d4fe7,0xd538a2d5368b4d99,0xb33667ed4e9cd30e,0x487840f840e5c507,0xf8c797d37f840e5c,0xcfca4b587840f83f,0x382e3ef1f931e5f7,0x5ccfce3def61039,0x7331a5ccfce3c5c4,0x4c9712e782fa5f44,0xa973f173f1df43a7,0x7d829d34e29ad4d9,0xdf3669cd9f9dd30e,0x4e9840f840f83f38,0x2e3ef610398dc173,0x3f38f1a5f18f31a9,0x54baa2d2e67e525a,0xc3c207f7bc7e4c79,0x732ea5cce3e3c5c4,0xd19712e782fa5ccb,0x9f8b9f8efb393be7,0xd4ffbad4d6e9cef9,0xb365aa74ee987269]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x84248,0x8604862484711c68,0xc7310c5ec85dc92,0x248862484710c498,0x86218bd93c491244,0x718934a4748e0e8b,0xfe8c598c49a318a4,0x911c471886218bd9,0xb898c497534a42e,0x2e307a31667f45e7,0x462cc624c5ecc49d,0x940a97d139f744e9,0xad138c33fa6dd138,0xb31e377c2ffc2fe,0x78785fcc8f0f797f,0xe18be17fe1bb183c,0x37660f860cbff0cf,0x99d2fe5fcbf9ef3a,0x25fce897f32262c5,0xf97f2fe684bf9832,0xfe5fcbb97f3166fc,0xbf98331662da79ad,0x3da7dd2c9b74b29a,0xd2c9b54b26dd71a4,0x52b02ea2f4ba9d52,0xea6bcbaa2d2eaa9c,0xba973312634ba98d,0x54e5d45d98d54e5d,0x4d297540e7557597,0x54b67557597554ea,0x9cfb9753aa5cd62a,0x6558263534a2742e,0x634f29c55d65d51c,0x9d55565d50397540,0xe9951c97554e9f45,0xc9754b6635169ff5,0xae5d4e6a075565cc,0xba98d2ea634f2975,0x34a6355397539aa9,0xd278b744e63553a6,0x53da89d1b9756e26,0x3553a7d4429f4fd9,0x734b663516aa749e,0x635169e543e9b683,0x566ad06ad084183b,0x1d1461c83568420c,0x1ca42bdd231e8356,0x6ad30a0d5a0c2a0c,0x89833d723ab23227,0xc505b903b8c898f3,0xd684490e41bb938c,0xf975b20756e81cd7,0xa0735e7554dac54c,0xe69cd39b730e4f08,0x356835683066ad19,0xa0d5f0f0a0d597b3,0xcbe3ba8306841834,0x20c19abe20bdf906,0x45084185951c5fd0,0x8921c8e7053b8b89,0x7be1a556e6955b9c,0xd35e7054d9c14326,0x9cd39b730e458e35,0x6e356e31e6ad19b8,0xd5e0c8f8ee9753c2,0xe356e738c7bb1e2e,0xae2ea63ce8b85abb,0x1e2ea604bab8c2e1,0xc5d5c5d5c5e4c097,0x52e25d4c79933caa,0xdcf2ab750aa14f2b,0xdb432865069a734a,0x6dc95cd59ab35698,0x4d59853227a4d5a2,0xd16a614de9d53e28,0x1cf898537a754f8a,0x73e22acf89cd14a,0x8b4f49af4beca4d7,0xaeb35e865339a734,0xe6dcc38e1a0d5a0d,0x5a0c1a1060d08418,0x5b231e4183356985,0x6aec74647c5c736,0x468506f5083066ae,0x5274908921c8e49c,0x5c4bdd8d2a5f34a8,0x651ca19382e9ce0a,0x1951e69cdb98720f]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x4,0xa5234b2b171b4b07,0xa5c60e46ae47c643,0x765695a58948d5c8,0xd5d8c29773c363d3,0x2382e30663ed2b4b,0x1231722ea5dcbad9,0x169af35e6bd169af,0x45aa6d0ca673f669,0xce698721b1384e11,0x712ee83c5e718f11,0x7171a513a062c4e2,0x1712ea694542e27b,0xc45c4422e22f08b8,0x8845c5c4110b88a8,0x2408bf88bb8842f1,0x144f0a8240902408,0xb8c0688b8211044f,0xa9080c72785c217,0x1817d302814c0a05,0x3127dcc0a6b3026d,0xc089cf2f44185418,0x54183322830660cf,0x5a0c2c8f7d0f7b8e,0x5a0c2a1083068306,0x83068951c8420c2a,0x6da254717742388,0x2f677d1243905e4b,0xb9a536a694d68bb3,0xee695429a53666dc,0xdb9cb39e476e7386,0xeb8d2b8e6bb05dcb,0xab8ba9cd70db71ab,0x71f1c19f2ea624ba,0x98f71bd71ab71f13,0x3e6f5c734d18cf71,0xf1c19f2ea624ba98,0xf71bd196624ba9cd,0x33e304ba9cd34674,0xd029ad54e7dd539f,0x536e6dc079cf2851,0x384e117110a42f08,0xb88842f10442e22a,0x90e37a2938d088b,0x8b8e689c632a4312,0x4f17534a2a38c189,0x2908cf8845c5c42,0x13c2376240902408,0xb898d18a4211044f,0xa90213c2e10b898,0xb998135a6046ca65,0x5826053598136e89,0xce796891c604e691,0xc41ae42488604862,0x48651885c4c5cc85,0xdc8625c6949271a1,0x218971cd23a05dc8,0x624c624ba9a5261c,0x6149224886248621,0x8c099f3173260922,0x4a1c218931893463,0x3492310c4317327a,0x67486313033a631,0x262e6624e3a0535a,0x89c6aa2742e89d35,0xa5336e89c069aa0d,0x3326655069933163,0x44cca0d326664f49,0x93306664c99df346,0x33cc998b346664d1,0x8cd332754d19f133,0x271cc99b932a664c,0xa9993aa654d59993,0x2a62cd18c5316784,0xc59e133262c5f999,0x3ca664e89993a274,0x4d3a5f1727dd54aa,0xd412825549a75526,0x9cfd9b53233530d1,0x8b8179d18b86a1a8,0x68bac0b8e8c5c0bc,0xe8ddc0dd9a91970d,0x435033ba2eb0768c,0xec0dce8bfe8bfe8b,0xfe8c5e8c5e8bfe8c,0x597f3c3a718b34ba,0xd6b5a2eba768bce8,0xbce8c599fd179d18,0xbd18bd179d1792ea,0x63f462cc58c940a8,0xc5b9f73fa9acfe9,0xb73fa73cfe9b734c]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x41ab356835684,0x22c82ea842108b21,0xc841ab41ab418541,0xbd91d591a1720741,0xab422482ea83566e,0xcddb91837681cd69,0xd535e754cb9d54e2,0x65ccba8f4ba7b4c3,0x8faa0dea0d5a0c19,0xab4668357c3c2835,0x65ecf2a0d5a10830,0x68418330bc417b41,0x83421081d2872108,0x920bda0c1f3839dc,0x63d05e78694cb9a5,0x32e7dcd79c14e270,0x4cb9d767a764c391,0x65ac746c7a6c6ec7,0x4d0f4da8756c6acd,0xcdad637763d36356,0x617d63d26eed4b50,0xead8d59b9b1e9376,0x6ec729bb3c26ecde,0x99f1c7e38e6efc81,0xcdc9e53ae6b5349f,0x74d2bc4fb9f74d2a,0xe5349d73da6d49b4,0xdd97f2fe78785ff8,0x5ff85fceaf0c198b,0xe17fe17f3766ef85,0xfcf09bb35667cdd9,0x7f2fe5fcbf97f3aa,0x5fcd598b2fe784bf,0x9e13c25dcbf99f1c,0x25fcbba072fe794c,0xb9f33ee86528a714,0xa265d28ab94a265c,0xf69872963765fcbf,0x9e1e17f3c3c3565f,0xf839cbff0caf0bff,0xdd9abe1ab2fe6ec,0xdd8e5e19f3765fcc,0x897f3565fcbf97f2,0xfe654bf9e132a834,0xbf9912fe784f0977,0x2fe67cbf99735a7d,0xcd7a514929455ca5,0x132e9452ea0130e5,0x368420c8a106ad06,0xad082fe82ea64508,0x420c2a0d5a1038d0,0x5d50830a83568417,0xf2fe5d5c694bf991,0x3a28cd0644bf97f3,0x2644e09952fe734,0xd69f735e7c5249f1,0xde7c4cb9d767a69,0x55d923631841b833,0xe5e7d834266705cc,0xe3e0d5e3067f1e38,0xf82e782e681f06ac,0xcfe3d8333838e5cd,0x3e0d59c746667c7,0x99f332654b9a073,0x3e784cc9e13a275c,0xeba135ca84d78997,0x32e84d2ea2169a96,0xceb93a09ce1484e1,0x384211712175111c,0x24090e3562909c21,0x8b890835c8e121c,0x60c4871ab139c63c,0x4e71cd1385811772,0xe277485d485dcc4a,0xf238ba98f121c60,0xc4812048138c34c5,0x2108822384835242,0x3846ec8e31732ea6,0xb4ba8bd2ea37cbaa,0x6b4ca6dc099cf31b]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x859a534a894c79,0xc33ba834c79e531e,0x694e6a0f39a40ce6,0xa2d31e70d079e539,0x669519a331fa72ce,0x59a541a70ccb9ad3,0xee6bd6b9f532e65c,0xeba5d43e61c79106,0xd06ad0841834210,0x617882f660d08356,0x8356830664505a0d,0x5f0e8d0f197b3066,0x9508420d1a0c4a10,0x8e70bd9713b3ce17,0xb306830664f8694f,0x99a532eb050c9c17,0x5a70438a214ba84c,0xc3929d0849ef20f4,0x3566ecbff0f1d394,0xe50e89933a743767,0x8cd5a33a1abe1e33,0x2282e86af8646878,0xcc99e338e6ecddf0,0xdd9bb20343265cf9,0xce70c997b3a7c3c7,0xc2e3c32678f878c7,0xa9ad46a75d0b9af5,0x327d54ca17532974,0xff9872bf3105358c,0x632a634666699833,0xba99cc34662f66c,0x58f49ac634668c81,0x9acc3766346ca18c,0x49bb202c2eb43aa6,0x71a339a631a931a3,0x33b0c32a630383e2,0xc330cc2ea6730d19,0x8c09a33966a4c624,0xd499d35267d868cc,0x3e58654d19cb61a3,0x61952ea695868cba,0x98f1e66b53e8b94f,0xa7d4368434fa73d3,0xe8ff3b0519d5721a,0x819d54150540baab,0xd033aa2fb0376a37,0x7033a62c7eab902f,0xeae40dda8dcf0f1c,0xba97f3aaa770c7c,0x1503526a55033a6a,0x5d033aa373084210,0x2eb0740cec0bc99d,0x37f033a5c605e605,0xe60674ce8f781798,0x1792ea63e05e4ba9,0x8f1de7cc5ba194a6,0x7d52986b4a66c529,0x8fb3704183421083,0x6841834185951c8,0x421060d123426464,0x6468715de4224705,0x617881f2891a141,0x83921c82f660cef9,0xeb41832f25c4d29a,0xd34a65db89af34a9,0x24d298741e16d719,0xb12302e65ccbd97b,0x2f674cb999333264,0xcb9985326734b998,0x52f65ccbd9d32e66,0x4cb99933425ccf19,0x7338e78cbd97333a,0x604ca9cb2e664cd2,0x97332264cbd9932f,0x664cc797b30674cf,0x599d1ee5ecc998f2,0xf66fc76a0344275c,0xfd9a74428c43483d,0x442974ff9c93182e,0xa794e09ad2ea81ce,0xaab32ea6b4ba9d52,0xea794eaab32ea754,0xb99f12f6704c69e3,0x2ea744c69e538aac,0xcba98f382894baa0,0x72ea81cba9e545a6,0x5cbaa072e6734bd9,0xa531a904c98f531a,0x79525ae92ea63cf2,0xa1f2ea5d4c09751e,0x65d4c6a2d2ea63cc,0x68f12ea8e4b99753,0x1a5d4c69e52ea694,0xf2a2531a794ba9a5,0x3ca87c7799532a72,0xcba9a532a804ba9a,0x53323b4b99c331a7,0x94b9a2131a794f2a,0x2531a794f28eb4fc]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x2,0x4684d5a3391ab91a,0x13568ce46af86464,0x684c99a13ca8ce46,0xae5291a197256342,0x644b8c8d0ca5c958,0x8bcb12b4ad2c48d0,0xf0f7c8b8f3063ec7,0x45439d135a6b52f9,0xd14fe784f99d1406,0x66cc392bd8c2dac4,0x66c6eed4b117a1d5,0xb1ab3736b58ddd8f,0x4d8d5985f1d9b52d,0x4b50ead8d5fac7a4,0xddd8889bb3c26ecd,0xe99f21fea1e9f1c7,0xa1e935a6b534a5f4,0xd29fd17a2f4d280d,0x349ad3366d492718,0x3cb822b833f8f60c,0x6e0b9a07c1abc60c,0xf99ff1d9c1753567,0x1ccfe3d831b838e5,0xcd03e0d59c746667,0xf068cba98934a67c,0xde973f17338fe3a2,0x6b4d6a1356e84d3f,0x99b33684d01a2d36,0xa71cd693197fe17f,0x227c2ffc2ffc3de5,0xfceaf0d5977e17fe,0x17f3766ef85fcf09,0xbb35667cdd97f2fe,0x5fcbf97f3aa5fcd5,0x9772fe784bf9e132,0x25dcbf9772fe5dcd,0x297f3ca7ccf9a034,0xbe9459ca513e6944,0xd8a513e666cc3948,0x4a52383291ab91a1,0x2ff2b48bbca5291a,0xb91ab2fe6eec4465,0x8948d5c8d5da5696,0x24704bba0f91ab2f,0xe784c897741e5fcb,0xbd8f49ad4be97cf4,0xa7f3d28bd28a2f3d,0x28bccd9872234210,0x6450830a83568417,0xfe17532284210615,0x6ad0821e82ea841,0x8541ab420bf97f2e,0xae34a5fce8a0d597,0xf2fe604c89c13025,0xfcf89ad35a97cf8a,0x1d3e266cf899b406,0xf74d299b230739c6,0x3dd8f1dd2ea835c5,0xd4e0b8c2b8d5b8d2,0x9ab466e31e69512b,0x8d5e0c8f8e19833d,0x65d4f497338678d7,0xbb8c29ab738b8b88,0x2b8ba9a5761c5d5c,0x5d5c63cce97b2f6e,0x30664f0684f29ad3,0xca65c5e9af3ca9c5,0x9973ae974c7987,0x2d413848139c2708,0x422088e120481204,0xe41ab13906ac4e71,0xb120481209621bb,0x108423088e1204e1,0x3858119f21752173,0x238ba9a5121c6144,0x22088e121c646042,0x177120c5ec522ea6,0xb4ba9af2ea434ba9,0xf50e6114ca9b12a8]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x471,0x7326e4748d590b9d,0x9a9244912442e72,0x342491b8ca1ac4c4,0x8c290b9b8c791c42,0xe6e31e4728b890b9,0x98b997531e4c38de,0x90842e64310c5ccb,0x898b99305cce3908,0xa2189590c6249831,0xc43173278b99c75,0x17d228be93c62e65,0xcce198b999326664,0xc7aa0535e64d0e97,0x933664d1e9b91898,0x9ac6b18c9d8e898c,0xad8f49acc377025e,0xcc50f49acc2eb43a,0xa6758e09b06312d3,0x30cc312b61753398,0x654c624c6d18ca99,0xd86195332834c605,0x8661985d4ce61953,0x18132a72f46243a2,0xf3a2efa316623ac3,0x2ac32b8396c32a5d,0x4d2b0ca97534a3cc,0xeb9b934e6e50e99b,0x3366e40a9b925270,0xce738d2b8d5b8d2b,0xb05c4bab9c60cd5b,0x9c63dc49dd82e25d,0x4c497531ee30ae71,0x77719541aec38bab,0x8ba98f718334a7ac,0xc5989302775c784b,0xa9a5c1df45a6b478,0x9f745aadd169b336,0xa6d4fd9cf34a6dc9,0xdd5c57206ee05fe0,0x5e4bf9e157205fd5,0xc817f57205d4bf9d,0x557b87760a812554,0x150517d817553a05,0xe546e60a86b4a817,0x9d3b462d462e1084,0x205d60e817981792,0xf26fe05e4b8c0bcc,0xbcc0bcc0bcc0bc9,0x7b3bb02f25d4c78e,0xf32e814d398b43a6,0x2ccd98b36262ccd9,0x9b938491244910bd,0xc8e09244717f3c24,0x748d598bfa8bef09,0x198bf9244210bd90,0x8e2173310c4317b2,0x78842388e868c484,0x863124f11c471886,0x218bd90b897b3b26,0x2f65d4c790b8b8de,0xc0bc9718179e1bf2,0x171317b317b32a65,0xd029af32a874ca91,0xf31666ccaa453274,0x18342108306891a1,0x3232323438aea210,0x8306891a14185951,0xde42247050647882,0x3a891a14183921c8,0x2f677d06f4bc9713,0x4a66cd29976e26bc,0xd2a1d34a61d0799b,0x5c66c4868d59ab32,0x260cea9a134a6acd,0x59ab3226ac8c9ab2,0x2a6acc29913aa705,0x39a523644ce09a5,0x32270ce8ab335a6b,0x52fab335a7ccf9a0,0x336266cc38e1a0d5,0xa0d5a0c19ab46683,0x5763a32342e34a83,0x568420c1a1060cc2,0xca4e418342108b23,0x842248720c1f24e,0x31e8c58e09f33827,0xccd6a5f382ce4e09,0xf33a26c4ee987203]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0xdc97d3165e4,0xbc9bf2fa5e4be979,0x2fa5e4c797d38a67,0x4dc99d2925f4bc97,0xd33a5f52097931e5,0xf4c29793325e4c59,0x8b33262ca399930a,0x5e4bc9792f25e4c7,0x9793065e4bc9bf3c,0x65e4e99d92f26fcd,0xf99b3e63eccb9b73,0x4e76cd99db30e76c,0xd89db30e61a63298,0xc31a6653c60ccc31,0xb4318c6998c618d3,0x329e330cc330c999,0x862eac330ca328a1,0x998c630be9452fa4,0x8ccc8e718e29cbe8,0x952fa4fcbe8231c9,0x108422e222ee2120,0x44514320848108bb,0x88422ee411042108,0x4844205e44220882,0x817d812122262472,0x98918a6244998927,0xa62c3d98928235e5,0xccb997b3025ece99,0x733265f49f9932e6,0x64ce697330a5ecb9,0x97b3a65ccc997332,0x65ccc998f2e671cb,0xd9732f262cd193d2,0xe664cc798932264c,0xbd9932f664cc797b,0x3065e4df9d92f65e,0x4df9d332674ce991,0xf45e8855c8c34128,0x85399db39288522a,0x130e63083228418,0x3421060e5426ae34,0xae30a8356837a6ad,0x19a0c19ab4668356,0x8322830a60d08c8e,0xad0f49a1422e30a6,0xad0842098d0bab90,0x8921c8307ce39c60,0xcba98fe1c135a704,0xd69ad56e7053f9c1,0x3e606cd898f30e53,0x12948d5c8d5c89dc,0x8ddcad22eb2948dd,0x9bbb4b071dc61646,0xae46aec614dd9bdb,0x1d591a171853566e,0xe56917591f137723,0x12ec58d69ad51e6b,0xd479ad51e9fcf99f,0x351e6c4e698722d4,0x18341ab41bd41ab4,0x1833568cd06af878,0x506acbd98334a842,0xc1a10830bca17b3,0x684210825e83028,0x4239c2f65c4eef38,0x48cbd98341832f7c,0x34a66ce099740aad,0xce0b0538266d149e,0x73ba61c979c60dc6,0xadc4edc6adc63cd5,0xa33718fc191f1832,0xea745c685cec78ba,0x9732ea63dc615ce2,0xe2e25ae2ea49dc6f,0x705c4ba97b2ea63d,0xc60cc793924a5ecb,0xd9d971832ea63f07,0x4cf299740a6bcf29,0x9b33666c0c9b128e]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x2c090210b02,0x218c6928290b0830,0xa21604c160422e22,0xc08862ea4a0a4213,0x442ae220882618d,0x117326a5ccaf9732,0xc235c5797313a5f4,0x2e9730623985ccaf,0x9732f6604bd9d32e,0x664cbe9932e6614c,0x99cd2e6614e99eb2,0xf65ccbd9d32e664c,0xb99933427a4b9973,0x38e7c4bd9732f262,0x4d19552e664cc798,0x932274d059932f66,0x4cbd99331e5ecc19,0xd33d65e4df97b326,0x63cbc9bf326684d0,0x93350e884eb8d515,0xa885399db392884e,0x49ff30e6e042108a,0xa4200092210442,0xae201104210b9908,0x60486828be98442e,0xe2338442ee400040,0x13006262620a62ba,0x61a661366a42c981,0x698a98d71090610b,0x9a885ec8a817922a,0x5e4044298a51002,0x20c6080a000405,0x28a1b00aa40adc09,0x7e874c068c04cc04,0x6c015c0a88c21084,0x217b218121a06910,0xce22092218862177,0x3388821344302444,0x8c4310bb99c44688,0x5df466745fc96919,0x34640cd18cf34656,0x4448553460a4d194,0xf1d3120b8991108a,0xb88422e222ee2230,0x82a08bb89022ee25,0x8bb890211771104,0x4c0842508bb90441,0x28c6a89591731255,0x4c4901312334c489,0x733a14cc494d1e02,0xa65ecc097b3be604,0xe597b316544ca9cb,0x2f6654d297b30660,0x4f897b31253cbd98,0xb312654c494d3466,0x3cbd983302604c59,0x81396654c0991382,0x654ef9c3346604ca,0x98132a63cc098331,0x6624a098b37e62cf,0x99534a694949ad1,0xfe75cfd9a73f66cc,0x42ab13f673cfd9b5,0x3446315051996298,0xa629ccb298a62986,0x554e6214c56b4c51,0x99d214a528cca9ca,0x428ccd09291333a3,0xf4658ab33a52cce8,0x7d33a09cce9491a8]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x1ce356,0x6adce718f763c60c,0xba9d1717531e705c,0x6adce31eec78c197,0x52e6584ba98f40ee,0x7171715d717534a7,0x5519b8c2e1c5d5c5,0xd4c7b8c198f3d667,0x4bd97b3ba6855eb8,0xc19933a668508e0d,0x9e535a794cb8df3,0x5e79451a010ce0e4,0xd898f30e5eae739c,0x63cd5b8d2bb05c4b,0xab8ba9a53d2e738b,0x7bb05c4ba9732ea6,0x3dc60dce2eee32ae,0x2ea694f2e1c5d5c5,0xd4c7b8c198b2f660,0x4eeb8c89933a7834,0x28b4d690d32e8b4d,0x7a2d366244329fb3,0x62734c393978c1f8,0xbb9712e2777c5c4c,0x1991f179f78e2983,0x2e25c4b89d9f171f,0x1f92f65f4bd98ff1,0x852e3e2e25dcad97,0x730283cbb9912e25,0xc4bd9712f663cb89,0x833ba7acbc97928a,0x5c4c19832f6774bc,0x9df39666d0099740,0xaadce5a1d39666c1,0xb9e73ba61cbf4000,0x2100400001000002,0x80004200000200,0x802012017f13858,0x42509c4edc42d,0xc375c5bdc5b44786,0x32f601c5a103a072,0xda694fc9c348281d,0x2596b40e63ce69f9,0x38e92d16a4b586b0,0xcec9cd2b273516a0,0x729674ce998f4827,0xe4cd9ad6ea7d4fa9,0xaf492924fa9b143e,0x61c793c777c5dcb8,0x9713bbe2e3e3f264,0xfc5ecc7f8c29712e,0x25c4ecf8b8983323,0xe2f65cfc714c1971,0xf1712ee68cbb9813,0x4be3225c4b897b2e,0x25ecc7971306774f,0x59792f65c4c19833,0x2677cc99d33967cd,0x9971b2864e59f5,0x3960ed10a5d3ba61,0xcbb0080200802008,0x41c3020120704e14,0x9004010040100420,0xc281009039438a27,0xa58342000100000,0x4200000220000080,0xc1389bb8b4b884b8,0x59b85097d0c25cc1,0xa8fba108420e1a25,0xc2ceec1a14210645,0x12e3b08417f41813,0x228921c82fbe2ca5,0x8ce690739a2c4e68,0x9f37e17ce9833163]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (cs c120)))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk book p10u3d1 p10u3d2 128 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem c0 : R 0 8 (p64 [0x27df17c685,0x70dcb2765970e677,0xdf170dcb8ec9b8e,0xeb98edcb7c6437c6,0x677c6852649777c9,0x524e4549d3d61d3f,0xb8e0149d2759ded5,0xf5171b8245355748,0xf4d5b5575df4d5e9,0x2358b4d5bd77d352,0x2d5d8ed356bdc922,0x5357a4878dc856f5,0xaf4d5cf575f1575f,0x17a5cb575df62c83,0x5768b7ad5d6f55d6,0xf5b55759b2047f6f,0x5df7a47d6f5df62d,0xfd6553d1ed87d8df,0xb51d470455f2d01e,0x5c37c68570dcb1de,0x5970e671d63b1cdc,0x372c719ec6fae5af,0x8d5f190df19e5f11,0xb46b77c6999e594f,0xdef4fd3fb8e2b6a5,0xf74dd3751d171b81,0x9e53195b589c63c1,0xe53a270394daf6be,0x271870517e89c0eb,0x989ddf175dfa2679,0x16c59a25afa264d6,0xb60f616017ee2b50,0xd4380e2da35171b8,0x68d6d15d9f67e275,0xb59f89d6d1556b5b,0x55b14d6da1dc5715,0xc51456d67e275b44,0xf6461156c4d5b6e1,0x67d6967e277a5cb1,0x2de971c495a5cb67,0xdcf67d9b56d9f56d,0xaf67d9b5ac475ac4,0x55ac435ac414ad83,0xfd2751da9d9d435,0x65772d00f57b0ed9,0xb66e335edf35ec39,0x935cf73dcf0dd7b8,0x6c350cf5d66da10c,0x5cb0bdcb6ed9b6bd,0x9b0b42b4ad830a52,0x751df7a354356577,0x45d171b809d6f71d,0x5b56dfd5bd6b0959,0xd7f56f5ed9d7f56f,0x5ed9163d9108d6f5,0xad8f6c61b63c216c,0x5af63c1f56d635ad,0xc762c1d58dcb675f,0xd71dcb6c55b675bb,0x56d9b675b556d9b5,0xac1b644196c4175a,0xc1504d93a9d67045,0x37b0603565592d00,0x3d7b0359b66e335e,0xdf302dfd5edcf73d,0xcf0257b7cc076bc0,0x566da17cdcb7f5cb,0x86d9b6d59b00c015,0x541505ed57d37a3,0x62d5dd77565171b8]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x5915,0xb22b6556dca5155b,0x52cb2a076a243444,0xe8aaa26d0d91540d,0x6fc2af4a5179b515,0x544fd8a5a9c46794,0xa7a886f96d3056d3,0xd5a32b4871c56d18,0x56d13d8f01c7e707,0x9aa678e115c1df8f,0x20fe55f081a3a81e,0x1314bd574857bc22,0x7e55d1368708aa1a,0xbfe157f63cabe103,0xc206a9ae7ec21a97,0xa3272e103f207e43,0x5d1f19e5fb1e76b1,0xe5590a37b1e2fc22,0x1ab1e109339d685a,0x2285ade88ab685a3,0x674a4aada1692a6a,0x85a2688b0285a327,0x3a168da3292a3272,0xa4a8fa32a6a2288a,0x3688ab688a42a8a6,0x688a4a88a4a8fa22,0x89a368c9b68da9e8,0xdae26697a54936c5,0x906c58ba25862c58,0x3ac59c6564a4a1a8,0xda1284a9e86a1286,0xa1286a128fa1aaaa,0x5aa4a5a70a1a84a1,0xa96a1ae8a128fa1a,0x8aa1294a128da369,0x4a12a7a3690a1284,0xa1284a128fa1289a,0x12a7ae6649725393,0x2408dab58b6b588e,0xb5836b59be501ef2,0x283a02b4f90153f,0xc8aa16869ba85f90,0x1f202b4f90144fca,0xba17e42fc80f92f4,0x87c90a128da326df,0x90144d0144d0b405,0xb4050953d7331cb,0x7644971fc6b64459,0x644d95ac45644192,0x4947cd747dc3574d,0x54d5f14d5b57c685,0x47dc354dcb5b4d36,0x765947dbb4d5354d,0x4d147d535b57533d,0x756d51f8d53547d9,0xf574cd575bd32d5d,0x72d534d5754d5756,0xd53566db58ccc931,0xd5b89d35315756d5,0x9d7f4a149d954fe6,0x76b52b4ac13504bb,0x9f17c5f130dc372c,0xc190cbf99dc37c5c,0x372e3b2f63b2ee3b,0x685f190df19e5f1a,0x14b92dddf2d64596,0x53d4f53d7bee383d,0x8360d935052b45c6,0xe11f2cd1f70cb157,0x5356bd1f54d696c5,0x1f5d5af47d7b4d63,0xb7263b4d5af77caf,0x47dc354dcb68cad5,0xd66763cab4d51f71,0x5c92a5c98dddf47e,0x3554d355d5355d5a,0xf4d59b6be3329d91,0x646274d4a56c4a35,0x4e1b2853d1ed3faf,0xd850fc29a9d412ee]) = true := by decide +kernel
theorem c16 : R 16 4 (p64 [0x108aa2a8421154,0x4acaab96f4211342,0x11544acaabb077a1,0x13424289af684551,0x368508ac931b2a2a,0xacaee47f0a8aaedd,0xa11441d68921c852,0x7c8f9ae8f9668f9f,0xe488f28f8ced187a,0x1381e49284211345,0x5090a25c72108422,0x6844d07ca25c7790,0x843d088a1089a115,0x926287ae2e4d7ca9,0xc90e423680aba6a9,0x624faba47aba7eab,0xa328ae1db8e068eb,0x5915b22bc5c6889d,0x15544d7bb22a86a9,0xf6456caadb94a2ab,0x6a2aa89a1b6a528b,0xda96597c8ed2d4e,0x1d3ca53d44350d37,0x56d3ed6d34d69274,0x8d1dd6d18d6d1542,0x502c83515454f948,0x513685154c56158d,0x1544d4d4c57947d5,0x744d4d5cd4d39d4d,0x4c57347d69385693,0x44c36bcaf224736b,0xcf71443708c0919a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk book p10u3d0 p10u3d1 20 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem c0 : R 0 1 (p64 [0x9ca3094c330d5b28,0xd1b08d2528cf73dc,0xf7084a346c1f35c1,0xd30cc946cf306cf3,0x50cc3374c3064170,0x54130440f0340b6d,0x40901c0500c011b8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d7
def R := chunk book p11u2d7 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe noNext ok
theorem c0 : R 0 6 (p64 [0x4c008400011,0x800c000000230000,0x60300c0280000003,0x18c0283188c63000,0x28218c463082028]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp11u2d7
namespace Cp11u2d6
def R := chunk book p11u2d6 p11u2d7 6 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem c0 : R 0 8 (p64 [0x6218c,0x6600263088a51040,0xa000280000000000,0x4078211842308422,0xdcc630024308c,0x43180c21040aa621,0x8c6300243080c210,0x40a0211980080423,0x18211812c000000,0xa5294082621,0x8c63198452882041]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x10c6,0x2318c01d402b0036,0x1c6c0041a4000004,0x18000084082000,0x2800001880010,0x12cc630066010c63,0x118010000aa63188,0x6300660118010000,0xa043300300886108,0xc00012c000a0005]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xa0001,0x60000002400002d0,0x84a1084220040481,0xe000000000000a00,0x294a50281186210c,0x21008c0001040000,0x20000220080820,0xe0000000000c0,0x3012c0001c000180,0xc0301400000,0x3186046]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x140580004,0x8c08d800000e0528,0x102cc058244000,0x5800b0196a000001,0x40aa000063029605,0x200966198c618065,0x18ca0018c00c0633,0xcc04420816002c0,0x6181400012128290,0x40602c0fa20284,0x2008401012210000,0x2d000140000001,0xc0a000060300c046]) = true := by decide +kernel
theorem c32 : R 32 7 (p64 [0x510402104402c82,0x1090210000c82028,0x4200840101221000,0x12000c840284411,0x841114611098202,0xd114201086113022,0x162102800000018,0x1c0c0000a,0x1a40000000000,0xa0500005294,0xd2c031860194650,0xc6006030800069]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk book p11u2d5 p11u2d6 39 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem c0 : R 0 8 (p64 [0x31816318061,0x1802418c60098431,0x81b8c0121905180a,0x60206600c2630191,0x8a0090a632001014,0x3094a502f884233,0x110844108c0608,0x4605f01ac6218c03,0x18c0090c63198051,0x40e6a3300a4318c,0x31980101460184c6,0x372a00502000305,0x8419004b330cc61,0x9861314603180050]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x42401c1088,0x8100008c00884,0x693306b6298a619,0x825198c632cb0640,0x20000000800,0x1800204200872,0x10e00000000c000,0x60188001017cc,0x4318c62294cb2592,0x4c00364aec495800,0x8439816318066180,0xc418c63004c218c0,0xdc60090c61980101,0x46600c263017d866,0x4860154619800a,0x8d011a003098c082]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x21084c0084210,0x84212802e0842303,0x7084260042108421,0x1802108c0b421098,0x213042108c0108c0,0xa008000000000030,0x400008010017c080,0x400001590000,0x1000004000008010,0x8086002d0000,0x8000044480002,0x110000008010,0x105e6002d0160,0xb0016032d405,0x800b019616c00000,0x6087000031838b07,0x1006b99801218c33,0x2028c03098c05f]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x42,0x2c4210842308421,0x844002f80000200,0x80001c10a8040008,0x210008001044,0x380010a4a5064084,0xc008421084230042,0x1080605f6198c630,0xcc00582340d06184,0x660a60e62100a210,0x8481084f1118400a,0x8210842788cc0248,0x84c108c190201,0x442178427888c01c,0x82a0902109e22089,0x81084a50b64c3882,0x209435a83ac42014,0x4260042113021180,0xc108c0d221098010,0x842108c010846055]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x10007042a01000,0x2000008400200041,0x10e002421494a0be,0x90280618160,0x12070023381400,0x2801180065302005,0xc884028842108466,0x1e0108c01084607,0x3108460084210842,0x1084260056503488,0x50008421084a0080,0xd10842200c0dc631,0xc2310c4318c2629,0x44102d0000040000,0xc00580003,0x5400731784202c42,0x13c443104213c421,0x3c4c30e24f384278,0x882208822098c0dc]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x2000000000,0x8001020000810,0x81cc004010000100,0x205215000001000,0x2242708000004000,0x2521844211037040,0x440000000001820,0x10410020039901,0x1200008180b4cc63,0x6198009943880,0xd030a00018420084,0x1226630cc230cc01,0x8440280611180018,0x4000802104b1806a,0x18c603c86100c621,0x8c660120302c0308,0xa21041540318863,0x1980380c0a00c231,0x80f2184061082091]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0xcc,0x6198661980308ca5,0x142331980004008,0x2212020000602800,0x50108080084c008,0x4210040688400100,0x8c101400020000,0x304002904008,0xe6010000030116,0x3180041009021004,0x400842600001080a,0x4100007810000002,0x2000000030400290,0x400800e600010400,0x200040055]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x80a9082,0xc90cc05cc4b189e2,0xb24310d2219c431,0xc43115452942d9a,0x520e621015230022,0x1086218420300006,0x40000000000000c0,0x31000202a9084000,0x440108431086e088,0xc01082783c000000,0x100c4000,0x80b4000000000000,0x8c400080a001318,0xa10808c000008b04,0xc75234911948f05a]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x180,0x40840001401a4c63,0x3e4308c43180c23,0x271604aa7a580cb1,0x25601214a4003a00,0x1008202400000202,0x8211082028c2230,0x22102bcc4318c60,0x7c86101846046c08,0x54f4b017624ac01c,0x2808007400202440,0x4800600210080811,0x841104f510c2c88,0x82209ec500931108,0x2790410423301f00,0x846030c407480d90,0x152202a3cc80284d,0x8000d80000000000,0x403100020321080,0xa908416486618044,0x1844f10843301901,0x2c611002030000c3]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x42,0x1092808802109621,0xc42184423004204,0x1000000002000020,0x880b442120,0x4100842108430884,0x20840c840a484164,0x866188624882c90c,0x4310c49188621882,0xca94a50b6694835c,0x4231046110044848,0x14902722aec3cc80,0x5843800138000370,0x2000022008,0xdc0400120000000,0x8400200091053000,0x204240002908d,0x2005f00000000000,0x2000c02000405f]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x84808,0x802108621086e184,0x223004205a0fa000,0x0,0xa52940c82008501,0x42108940084011,0x42270020bc01184,0x2400221084071420,0x7044200442037084,0x217a001084288842,0xc084a0082f108423,0x460842800421085,0x81082d500421181a,0x40006c0001b80000,0x158000018800101,0xe0c6800c2018c621,0x84630000300c006e]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x8,0x10000382a20000,0x2000008400000440,0x1010c605c8100,0x480000002100120,0x24414c000580040,0x9080005211a400c3,0x40100000889,0x100020000110000,0x82880002084f570,0x41866218c6603e62,0x294c0c58aac02b62,0xc2c49580784b0000,0xe800030000008003,0x1081a4000000,0x28000180c01814,0x421400210842108,0x42500421084606e0,0x1080110042008620,0x821130a01098078]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x22c75234651,0x948f0cc12c000000,0x6000100,0x1001000210810230,0x30000000,0xa000000280c,0x5043800000000000,0x1400000,0xa501840870010000,0x310000000025000,0x8028000000c0302,0x580008c000200a00,0x18800030000001,0x8060438000000000,0x1080004000a8e,0x4000000c61824408,0x8020000705ca,0x100020000080001,0x51000020214a0be]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x20204210802,0x4802ac4000400,0x370000020004200,0x909c20000000082,0x70008b112000a420,0x5210a42906e000,0x80200002000a2042,0x4000002000e09c24,0x80000a4241,0x841a421384200840,0x1080213884018800,0x1cc4e1084e109c,0x4279c41204220882,0x20882c606d210824,0x1184909061203700,0x20d4021000220000,0x38200800d2a0cc,0x4080810842020419,0x4200c80000e11d,0x485194650d411055]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x2120400,0x206028010000094a,0x1094252811802009,0x4a1294a101b80080,0xb08000000c01,0xa080207300240,0x2002000440,0x100020400082080,0x200841a800211000,0x28200800d2c100,0x336080a529420298,0xa02940c801010010,0x8421084402880055]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x9,0x8002088168804,0x21000308440dc4c0,0x438816000809104,0x6718463084c21044,0x23040318812c6000,0x4091046008c21308,0x41108c100c620410,0x8400404210000408,0x100000084c0100,0x2400244025004280,0x21100000282008,0xd2c508106080a5,0x29420298a02940c8,0x80c0d5906000d,0xd8c130336304c032]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x10000008400,0x1c10a40400080000,0x2100000110002004,0x401820c351190609,0x4a5000a001480506,0x2844801545000a52,0x9806201680200080,0x2038000242610042,0x185120004000c622,0x280000008020a42,0x1220100000c20,0x20c2120801038431,0x420003200010842,0x8080010102101021,0x6ec010029085e10,0x840105e210002100,0x3708000042000004,0x884200060084413,0xd8011084404d8000,0x84010000020420,0x2040401802005210,0xa8200042000400c3]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x480005a81c,0x81004088090000b0,0x1004089e00000100,0x1400946048348ca2,0x882019802104410,0x14a10002300c8082,0x200000100000424,0x400001000002,0x400002021800b4,0x20000010000242e,0x5800020000080000,0x100200001010c005,0xc800000100000889,0x400002200000,0x100200002084f670,0x17c040000020000,0x848020000080000,0x10020000102cc005,0x5010000008000121,0x72c0400001000002,0x400002059800af,0x2000011120,0x2000011000000801,0x10427b3800b4]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x6,0x18c2990c2990c61a,0xcc2890c47188c07c,0x8630d61f8e21e876,0x1c8d6928d68d87a8,0x1c0500005812058,0x98900000001d0188,0x20501400a84,0xf1a9e006e0000a00,0xb503d058163538,0x6c06b1000,0xc41441400a803,0x505128c01f4c6303,0xb019863198c3318c,0x3000a6188003180c,0x80c661982985f318,0x6631866303b01986,0x31800530462000c6,0x2e03198660a617c,0x2118a0ec4220804,0x2304220800028860,0x54041298a210980b,0x905800b5839002c0,0x242302c005800b,0x18605000b004000,0x40602c1ae0b0016,0x2c061816b07200,0x58000484605000b2,0x200002030160cd]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x80000000003a0,0x3100001800008020,0x9600000000430000,0x1b01880,0xc400004e052b1,0x8c1040661846630c,0xc608c0028022000c,0x6032030840100017,0xcc6198c1198c1040,0x6618460014010880,0x3180b80c2100400,0x5f0004628411084,0x211821080000086,0x540412940005002,0xd60fc00002c00024,0x23580005800b0040,0xb00000940a500020,0x5980b06e02d60fc0,0x2c00024614ec0,0x2c005a80102c00,0x23029400081660,0x2c1cc0b000005800,0xb0196a0000b00169,0x196058000042050,0x6306b60d600e1]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x20010000000,0x10001398800009e0,0x9602000400080201,0x20485cb000040000,0x1000002004000081,0x86b600348421084,0x27898620d7210842,0x78886278421284f1,0x104f1118820b827b,0x6be083c00004800,0x80205000048000,0x10000480044842f0,0x9002002d00011400,0x0,0x940a0000002,0xa10001720008a0,0x3000000000,0x11814000,0x4014200030c00,0x0,0x840a00,0x200a0294172c,0x2198c318ca3188c6,0x3e4611422c04353,0xa2a105492a91b0b9]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x1085e1108289282,0x4085e10884144829,0x9c230882888c226,0x4614c41ae21084f,0x10b1e21882909181,0x8c42c38e56089810,0xbce509981130260d,0x620e110842788581,0x10c41091818c42c0,0x98226042f0942208,0x82c3041862c08422,0x1871208581305810,0xb0c1102d1118298a,0xd86082bc00b0000b,0x16032d4058430f,0x400b019616c00005,0x6087000031838b07,0x1007598d03108031,0x8c6318c63088205f,0x2c8000b02c09,0x1adc00a600001600,0xac400002880c4058,0x2a10c2898398042,0x28c0010846004201,0xc14880452800082]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x1084c00842108,0x4230042118168000,0x80001,0x8800101900420044,0x10802188020844c,0x28042601e0000000,0x80401040,0x5a2009011080210,0x401080e00c2113d,0x2102d08c0480007,0x40880048d2000,0x1600104c09272838,0x110c23802f80401,0x1104471012200,0x8020844c4084c043,0x909010084210823a,0x844c089c21042073]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x5340c2620,0x3800001ce088e000,0x1c00880033803700,0x17c0002400004010,0x2800024000080002,0xc044854f11224008,0xb9000000200001,0x1120000800004400,0x200400004109e,0xce002f8080010000,0x2c27000040100002,0x42e5800020040000,0x2021800be0010000,0x1000008890100020,0x5888700004009,0xc00004109ece0034,0x8161143f002c060b,0x6000380b00009185,0x3b00000c40a00002,0x5980b06b8842600,0x421084211802108c,0xb42108c01084210,0x8421084c00aca069]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x8001000481,0x2172c00010000040,0x801000048521,0xace5600320080000,0x4000090b9600008,0x200000400800,0x1800aa000004010,0x3821500800100,0x42000004110e0,0x405282f8000480,0x900c00480000240,0x23a4000240100006,0x4090578842130c,0x41ae421084f110c4,0x13c421284f1104f1,0x1182c8b827b06be0,0x8384000000022240,0x10000088000004,0x800008213d9c00,0x57800000000900d2,0xb000016400900d2e,0x900d20000c21,0x8c2986408421086b,0x7112c3106b908421,0x3c443104f1084a13,0xc441304f133820d7]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x80000000,0x8400000200008020,0x40001210a4c004d,0x8000108421084230,0x1822204005f02000,0x10000242e58000,0x2000008000010020,0x1010c005c8100,0x200090042400004,0x100000200400,0x1214bc44b0017c0,0x4000002000008480,0x8000020000040,0x800004843001680,0x9001200000900449,0x900120180000,0x2401000060040905,0xf010000008000121,0x72c0001000004000,0x80100000908600,0x2e4000001441880b,0x70022380005,0x22000ca00c00aa]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x1,0x2c2700004001,0x210b800200801000,0x484293001540e00,0x7006203800700,0x220a600501c0088e,0x19c00801680400,0x802000b09c00010,0x4010004842e0000,0x400800004260030c,0x42709c210b042788,0x240842708c223842,0x1104412844151c30,0x8618000000020000,0x8400200020000,0x9085263024400100,0xc203035aa40c6098,0xc010401081e00010,0x8000080210042000,0x4610080000440821,0x42000020084010,0x8001184060184078]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0xb0000b001615bc2,0xf000000040b08160,0x4801042b009600,0x5f09c2139c448842,0x89082891c2989c21,0x8ce112c21384670,0x9442484690838412,0x24000282a6040a,0x900080100000,0x1210242400800be,0x1484270902120849,0x11ce1084233844b0,0x8422108243944248,0x469083484000acc1,0x11c0100461004200,0x840008c20300c204,0xd8842000566088e0,0x842008c20080210,0x2101806102941c,0x3800001400880a,0x500620000a0,0x4414c0055002006,0x1810002000400800,0x20000704e0010000,0x24215000101800af]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x848004,0x10822080441000,0x210402204c004380,0x240000520000,0x122080000116,0x2245600ac2170417,0xc040000020000084,0x8000080001610100,0x100200001010c0,0x5f0100020000010,0x222c04000040002,0xc910e00000209c00,0x124034841a427084,0x2144841448e14c42,0x7084670896108582,0x1302439442484690,0x835c120001200242,0xc00120001c001024,0x2000000409000411,0xa400be0200042061,0x30216000401080,0x382148080000440,0x80110060834808,0x100002c2058004,0x10000242b200002,0x400002021800be]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x120001,0x201a560024016400,0x900d2e0071002403,0x4b0002b84318590e,0x1108521084279044,0x709024084213c841,0x248e1204230a0426,0x4830a229070c004,0x100c4308e2100d26,0x1086144861348410,0x9b0000802008,0x200100401000,0x42f0100402c041,0x5102000201420dc,0x200800008000020,0x108224080580820,0xa204010800002160,0x201820dc421089,0x49c842252738e5b2,0x5140d7807810842,0x1204430e24709021,0x902c105823852c0,0x84c1104f1218260a,0x62b0709200100041,0x102d100882100030,0x882788825898009b]) = true := by decide +kernel
theorem c240 : R 240 1 (p64 [0x2409001201800b,0x1200b000028090,0x8e9000c008120b4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c120) (cs c128)) (appendSafe (cs c136) (cs c144))) (appendSafe (appendSafe (cs c152) (cs c160)) (appendSafe (cs c168) (cs c176)))) (appendSafe (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (cs c208))) (appendSafe (appendSafe (cs c216) (cs c224)) (appendSafe (cs c232) (cs c240))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk book p11u2d4 p11u2d5 241 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem c0 : R 0 8 (p64 [0x42108f1890,0x222806904240847a,0x44211e920882108f,0x4884844207ac9e70,0x844820720887a4f9,0xc0f7c05000800008,0x2000052423e2202,0x4000040002100,0x2100020887000,0x80004b87d44e1,0x42025221418a3dea,0x11e91021c12a07ad,0x4a62804928408314,0xc0014a50056094a5,0x298a3fea1098314c,0x2aa026c550f59f5,0x629e4b340458a600,0xf500d62a87ad8a62,0xb8c800b641801e0c,0x5294aa28fff94a52,0x94f24008b8884211,0xe311e91090224005,0x9042408423d24110,0x421084846b400c9e,0x70847a48220887a4,0xf9e905e84d4483c6,0x80c420122108f188,0xf4888c00e4108f48,0x9023d2221e93e624,0x847a44411042129,0x482c9871044128ff,0xa85734a828f7c0f5,0xaa0854140160a821,0x5a006ad2905c15a5,0x4210821103de78e1,0x8421081eb3d703d,0xf03d6282421087b4,0x87cc865001310f19,0x9c421f3210f990c4,0x310f49888212103d,0x663e681cc4470c43,0x10c4840f4c21c155]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x18a,0x90a63200101405,0x4106e94dc104c10c,0xc241c1a1c00585d8,0x8423300b88421180,0xc3119891de900c91,0xf5914aa943900485,0xe00d6310c6018c60,0x2e4318c053106b20,0x2b1eec1beb10cb15,0xcb00386828cc0290,0xc51ef618cc0080a3,0x1483548360d8549,0xed48954a35401435,0x550028100020c820,0xd543a4d3a4f7a577,0xa51ba44fa00615ac,0x52887b54c5314c52,0x88a6298a83150830,0x8a5794a5294a7321,0x802108401234a022,0x120421009110421,0x1e9108f4884211e9,0x24147ac8011f1003,0x421088c11511e342,0x3108f188478c485,0x30f790f1b84211e3,0x109022300790423c,0x62108f1904410844,0x110443c67b54a14c]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x42080ed000d90,0x203884001901082,0x10b4431f3110443d,0x24301f12a003d622,0x10f4904544e1084e,0x13842179042488e3,0xe227084e10844210,0x4810842710f38902,0x1104414204909061,0x48490c0b18c03018,0x8330ff98c01308c9,0x1ac41ac41aa6c2c5,0xd6c686c02a1aa600,0x90c6198010146601,0x48354a6e08254865,0x4a3d4d0d404c2ecc,0xc3fec530cc128ca4,0x1aa5370412a74aa6,0xfea4b2a03a15ac33,0x24300aa30cc02e,0xc340468014fe5482,0x7406d48654dfd4d0,0xd404437cc6058c60,0x1802418c60098462,0x19620d620d520962,0xeb6343600f0ca300,0x4864146029408198,0x520d520dd209521,0x9528f5343500d0c0]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x58,0x6202c0000160088,0x2801100065802,0x7813f8129e3413e,0x443e5727fd118888,0xa8240a42409d2426,0x240b82f201292c49,0x842708422108e12,0x42108ce111c2408,0x44111c243901a884,0x3c7249e2418f28a4,0x3040a01000028000,0x2d40460b00d4e028,0x843a005006a20500,0x1901ac00000,0x310f28280150063,0xca014121e7230c63,0xce431e7230f390c7,0x9c8631ef31ed2188,0xe311805c8631ff81,0x27fe47a0704724db,0x89ff5727fd5b8ac9,0x9801218c33002028,0xc0520d529b820952,0x19537f534350210b,0xb108423c623d2212,0x44502120848108f,0x488423d241104210,0x84844207ac9e7084,0x4110443d27ce07be,0x27ec52887b54251,0x94c5288c3020c619,0x40501826314a5314,0x7fc2ed8a510f6a84,0xc5194c5288a630c0,0x8314c6180a5028c1,0x294c6294e654a0de]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x1c,0x70000210002000,0xe138e000000000e0,0x12c2000000008270,0x1c421d05802e090,0xa4240a42909e0,0x3800500005000a08,0xf1890001f1050000,0x590005a42e090000,0x7008200000100,0x14848350025c2a,0x8429085e3c64248,0x8ec0842708422108,0xe12042108ce111c2,0x408582108e121442,0x7a42419c29099090,0x2408f18902f20fa8,0x90c3de6b13ce1784,0x210bc22189e17842,0x11e3110c41704257,0x8441104413187fc5,0x14c6530f7b0ff998,0x7bccc3ffe31ff331,0x8c3fe6678cc330cc,0x40a6618f3b0cc328,0xca8a2a6318c61ff3,0xfe28200500005000,0x4710e8014e0154e0,0xf5801400016a023,0x28aa1e30000000,0x1b068f880000014a,0x416aa20b4860520b,0xb90a821084e108,0x47a5042488ee0842,0x1108470902108467,0x88e120422108e12,0x14427a42419c2909,0x40a8240a42409d24,0x26240b82f2096248,0x8e70842708422108,0xe12042108ce111c2,0x40844111c2438fba,0x884f48483385216f]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0xc629,0x4a416c5315265a89,0xd4c531482d8a62a,0x4c450fba987fe8a6,0x2a0a41704418a52a,0x4a429482d4a3dfe5,0x20b51ef3ca7dc60d,0x4a5285a1000a5294,0xa102580000000a00,0x4044121f1209,0x12211277126711f9,0xd2230bb050000028,0x28005a8b1d54e,0x28005000051543d,0x6000000a0347c580,0xa520b17802f0,0x498848308795443,0xda4829503d64519c,0x5594c5114260010,0x608ca001821014a6,0x28ff804211286b46,0x82980d188a66980d,0x1347cd42d188a568,0x4ad20b56b4a3395a,0x3e21be4210843ca4,0x33103d1219886711,0x4210f290c4a1894,0x33898a108ad180f9,0xce220c4310ce220,0xf29f7520bf115ea1,0xf7278c794f29f731,0xe51b110842178424,0x904620720842178,0x4240b04110541084,0x81215021e9109024,0x104417947be82120]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x20c52a07b5,0x465614c5294650a0,0xc632061308a6314a,0x5281085dc350d698,0x620b4ad189a3e7ad,0x304a2189a3e7a568,0xc4d6b5af6b46268f,0x4872434486840d10,0x9a1035a3e3a60b5a,0x2134206b40a75ad7,0xb5a0bbd2a0aa40f5,0xaa0a8495055207ad,0x5a052a82a0a46954,0x84210e4208e40f79,0xe38421084210e40f,0x6c39074382960021,0x90012000080024,0x49380000000402c0,0x170480000004802b,0x900000041380024,0x84290a4258210847,0x8c47a4424088a208,0x48108f488423d241,0x10421084844047a4,0x9e70844111c2808f,0x491ce81ef80a1318,0xa528f7b14c549985,0x314c520b62987fd5,0x26214c5320c520b8,0x220c529525214a3d,0xea3deaa2a9413763,0x14a51ef6298ae314,0xe6594c520b6298a6,0x1ff5398853150832,0x7ad885294a53948,0x3de7dd4a3df451e5,0xf290a3de7bd5217c]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x241e34062102d108,0x478c47a444610541,0x1e912047a44a11e9,0x21e37090211e9110,0x44c0842508f4930e,0x2088251ff50b5109,0x610f2a887b49052,0xa07ac8a31e502aca,0x6314400800830405,0xc1080a628ff80,0x42113868d0008003,0x1342013400284626,0x840d2b482c1ad10f,0x4a8c7941a3e22107,0x2908422802900922,0x2844056621087948,0x43e6434147bcc221,0xe93089e00082d304,0x20ff2120c21e5510,0xf69010e11463daa5,0x318a510008318003,0x4a5005628ff8841,0xd6421087b487cc86,0x81a443109221b462,0x1e9310843111231f,0x33d26d1887a4c4d6,0x801e905e8ce70951,0x8a6298004384510,0xf990cc520b641059,0xc969446000c129,0x4c50841b4241e340,0x62102b108478c47a,0x444610423d22408f,0x4894c41643c6e120,0x423d222308210887,0xa7c41104a3fea151]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x1244,0x2118211004210443,0xd241008411084110,0xf490441308217032,0x80c3e22609058946,0x11e3608f489843d2,0xc0338c6039331822,0x300c33003b040818,0xcc308cc3ce24a206,0xe78c1a8840cc4211,0xe311e91118417047,0xa44a11e921e93e68,0xd448108f48882260,0x42129482c9871044,0x128ffa859c483c68,0xc420622108f188f,0x4888c20a823d2242,0x847a4878dc240847,0xa44411302109423d,0x24c388220947fd42,0xaa270842709c2108,0x84238427084e1084,0x42788240842138d2,0x3ce43ce240844110,0x508105c115120f1a,0x31081788423c623,0xd2224082a08f4891,0xa11e921e370907a5,0x1888226047a442d,0x8f4930e20882d20,0x7d0b080922108410,0x8802108201042210,0x8221e92088261098,0x105818d011304110,0x31810010840208,0x63da6108c4313041,0x114281084202d0e3]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x84,0x8108258842178423,0xc62230801504206e,0x101000084210816,0x884211e9108f4888,0x6605320054008421,0x8c2ac0401004010,0x83ea04201e810090,0x38270a878d5e8008,0x1080200007288d,0xc4e1500800100000,0x42000004110e0004,0x5285dc478cf4835,0x120478d080c4851f,0x111e321e37082588,0x42f08f1888c0a241,0x5048108f18882260,0x42128478c9871044,0x128ffa860108420f,0xaa027a25c09ae3c6,0xaf5080d084068971,0xc7a5083e284067cd,0x1a17921c83d67ac,0x4600240842130020,0x8421004810840bc,0x4410898108423d22,0x11e91120c3d64008,0xf888423089882588,0x4207e207622301c9,0x541033108188942,0x1243c6e10824882,0x3888c08a41043109,0x420564c388220947,0xfd42c423c67a4208,0x8478d080c423c626,0x8f190f1b848f1f5,0x1081f88478c44310,0x423c62608f193ce1,0x1e31104411044131,0x82d8241e307a2103,0xb108478c8c20a823,0xd22408f489423d24,0x3c6e120423d22208,0x9810847a5423d24c,0x388a20b8a3fea165]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x42118,0xa00a4201084210f2,0x9087cc86628f7984,0x43d2233804400821,0x80010420098010,0x845c842118a0ae01,0x1ed100043e241100,0x490c794042118210,0x9400104200980108,0x3c18c3dec6198c60,0x18c6302b99801000,0xc3300399481c0081,0x840000c2100420ea,0x210843da43e64328,0xd2219c44124421f3,0x2188621e93388821,0x2043e66222463cb8,0x310c43d267111021,0xe981ef870ce70b89,0x84210f69087cc86,0x500d211102338443,0xc64210843ca421f3,0x2198a3de0348443d,0x2233844400801084,0x420004100020284c,0x6084324421087b48,0x7cc865055348878c,0xce21e3248843e643,0x10d221e333898212,0x43e663e64448c79,0x70621a44419c4440,0xf590f4c0f7c0f799,0xce1ad21084510478,0xc4411087b484219c,0x4230821104420804,0x110441284c61081c,0x6421087b487cc865,0x1a4433888248843e,0x64310c43d2671104,0x24087ccc4448c797,0x621887a4ce22204,0x3d303df0e19ce171]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x42108,0x7b4c164d2219c441,0x244310c43d267110,0x421f3d10f9988891,0x8f2e0da40e621e93,0x3887a7443d3a417a,0x3e267385bc84210c,0x401a44119c022084,0x2100200042010002,0x84200980108320c,0x681002000c420806,0x310c7cc00308c420,0x804500c421e9119c,0x220420de2134a21,0xed810f9921a0b648,0x18f982165282cc08,0x100108081000182,0x8404084005b20e64,0x210948240002409,0x158880480000,0x81100000240022,0x4696000001022000,0x7c6480f5a1388811,0xf108423c6240847a,0x444810521204211e,0x9208981084810b42,0x3d24f3b423d24c38,0x822605a417a12831,0x8c40080021882018,0xc431f3000c221884,0x1008a018843d2233,0x8043e22107488421,0x1e311e9109022288,0x24090211e910847a,0x4822384210848440,0x47a49e7084411050,0x11e9239d03df0147]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x9000,0x9490e8001845822,0x120024000000408,0x80048009000891a5,0x8000001110007247,0xd610138881390000,0x4800900ca00000,0xc20008000000000,0x20028a1002e800,0x9481200007c41240,0x5d0088004a484c12,0x1c00102b13c00,0x1c001121608800,0x1000040a06938,0x5200090000050009,0xbe0328003e2,0x14,0x40003820083a0,0x12405d0001204800,0xac404800000081,0x58800001c001123e,0xa2c100000040000f,0x8c9018a027104c04,0x2108f1890211e911,0x1441484810847a44,0x7a44411302109021,0x4047a49e708f48a0,0x23d24c3882260503,0xdf01522108422802,0x9080024882202f11,0x9c021087cc843e64,0x34347acc221e9119,0xc221e92000410840,0x1300210a090f6c91,0x99087b49021ed31e,0xd248c7b704210f69,0xca34886710c4310,0xf19888310c43c662,0x22043c70819ce14f]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x1090610f2,0xaa01a48a31ed02ac,0xa629440080083182,0x294003042029404,0xd8a3fe01084274a8,0x15454034aa00559,0x40528800020c0000,0x30405514010031,0x338655415480635,0x415092a0ab402fab,0x416d5054148d2a90,0x8421c8411c81ef3c,0x70842108421c3d67,0xd607b61c83956172,0x210819c805334010,0xc60981658c1334,0x60845118a50832a8,0x81f1531415d8a0,0x7228780cd118c169,0x400304202940458a,0x40e01084298461e5,0x6028c63180608846,0x10f2900aa11863ca,0xc63184009463018c,0x1ec1083d0848308,0x795500c64518f681,0x56d418a302018440,0x55801658c1014a00,0x1821014a01ac51ff,0x8425204482e801,0x200007b400448581,0x120480001f1001,0x124062b0bc000012,0x10493800000400,0x3923ea410888159]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x241e340,0x62108423c623d222,0x3098150423d22121,0x23d22508f490f1b,0x848108f488822605,0x2109423d24c38822,0x605651ff51ff18d0,0x4210b420784040,0x42101006004210b,0xc2100410c4216042,0xd6224188148011f,0x11000011c2024421,0x411084600c8110,0x841101f980421ed2,0x194c3fe6110f1984,0x4c08420f42109a00,0xa420009221082203,0xb119c02108794843,0xe6434147bcc221e9,0x119c227884000821,0x4c00842766058c,0x6300c233080118c4,0x200c4218843c6620,0x841382108478c47a,0x4424088a3de47084,0x8108f488423d2411,0x5610842422023d2,0x4f384220882808f4,0x91ce81ef80a91084,0x2100200092230822,0x20b119c021087948,0x43e6434147bcc221,0xe9119c0250800104,0x2009801084c580a3,0x18062884610f2900,0xaa11863cac631840,0x28c66300ab0420c6]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x418a540f6a,0xa078d405514c5288,0xa10150630405184a,0x5080a5021528ffa9,0x41d50d1090d081a2,0x13420109a3e7ad30,0x5ad109a100da21e9,0xd6905eb5a068f8eb,0x41e842108c00a420,0x1012210002088411,0x2488ce01087cc86,0x530ff98443d22338,0x44c0802800421212,0x109a00a420009220,0x8811c467008421f3,0x34347acc221e9119,0xc2206b21000208c2,0x1084c008424ec631,0x50008f8880c54146,0x21c841811450c0,0x14a61ff840f5b150,0x61eb143106205000,0xc21004212d2298a5,0x300201090610f2a8,0x87cc90610f4b207b,0xc0aa034a63040529,0x47bc006094a1014a,0x51eb629038154108,0x5598c8314c3fea3d,0xec5718a3c6c9418a,0x61ff51eb629882d4,0x81d96871903d6c53,0xf5c30ce294a5528,0xa3ffe529585595ef,0xbb8048108426080,0x2102d00042108024,0x84226002108f488,0x47a444830f588980,0x8f88842100c6127]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x8421087b4843,0xe643280690888119,0xc221e321084628f7,0x80443d2233844200,0x4211086700020294,0xa509d908421ed21f,0x321941bcd221e333,0x8878c87cc843e643,0x10d221e933887a48,0x4810f998f9a0742e,0x621a44419c4440f5,0xc0f5c0f5c0f58ce1,0x845104411084219,0xc423082208843388,0x22094a5282948421,0xed24006908ce1108,0x4210f29087cc8682,0x8f798443d2233844,0x4009220840200041,0x8023f201084f084,0x228823da211087b4,0x841101690ce21084,0x81842110f1904020,0x8401680420779084,0x21ed21f321a06910,0xce22092210f990f9,0x988621e933888213,0x443e66222463cb83,0x10c43d267111a21e,0x9d20bd1f1339c304,0x4241843caa21ed24,0x14a81eb228ce02ad,0xa8314a32a07ad405,0x5801b58262800608,0x4053147fc0210994,0x35a306dd301a3115,0xad300a168c456b4a,0xd20bd6b5ad1f10b7]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x1406304610,0x7143e1cd04a2144a,0x7e5119f90860e200,0x40c0220d41a,0x97d2fa1944a7e520,0x84ac18a540f6aa07,0xac4a5298a5104a52,0xa0c2098622882529,0x4a3fe18d0d434411,0x89ad104626b4c21b,0x58268823135ad690,0x58b5a369c6d69058,0x6f00021084040040,0x84202000108421,0x81c0084200b8620,0x8878c02410443c60,0x500f880444421085,0xe108021098223802,0x10bc211e910842f1,0xcc3fe223802a084,0x100801088202210,0x8f1885e133c7bd27,0x889e1785e10842f0,0x9822785e108478c4,0x4310561094a20882,0x2098c3fe25821084,0x23d22108f1a84470,0x90210844611c23e2,0x2108f48b5a238481,0x88a23847c5482d4,0x23e27a54e51e5149]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x181630040b,0x108091842058c420,0x8c43084662052104,0x6218f690398a003d,0x64318f698c67188e,0x12c018c0302c4218,0x6058c02003b9846,0x208cc3e24110c7b4,0x9a100c63da631ed2,0x7a8842600421084,0x6008c443e45d240e,0xe45ea452aa50e405,0xa16c2120427204e1,0x848258847384810,0x9c21088423848108,0x423088eb09021104,0x47090e3eea213d23,0xee2418f2c8521611,0x9021384e1084835,0x8847384e421d109c,0x2109062508e70842,0x1188475919884220,0x88243901a884908c,0x79647d442c60018c,0x103060081830080,0xea630842330f590,0xc431edd2a003d643,0x18f698c63da61051,0x84c109821180623,0xad244b207523b322,0x955287202b0ac212,0x100004041a83524a,0x194ce7e52086d080]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x42600,0x4210846008403110,0xf91749048917a91c,0xaa943901d85db0cc,0x631866017340d061,0x98a75aa683a11ea7,0x66a52aa50ea07218,0xc210851084240847,0x8c44610029084211,0xe3119823402a0042,0x6188834822c8a248,0x2048a5547e480dc4,0xdc421442178478c4,0x4608920a82408478,0xc44113021094a3de,0x41104a3fea10ebe4,0xf9a893e61fcf9a95,0x3d689cf983516610,0x842884c008421180,0xc3110f9120904190,0x3e914aa943901986,0x90409ed0fe4207d,0x210f990cc312c621,0xe321f322887ccc7c,0xd03a1321f3218869,0x10ce218862188aa2,0x94a4166948584421,0x300210846008c443,0xe45d240f645ea485,0x2a50e40621622108,0x4c008421084a2004,0x6221f22e9207922f,0x52267d287202f0c5]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x428004210,0x94400844018887c8,0xba482bc8bd48a1f4,0xa1c811c300c62184,0x6218863314a621f6,0xb562e980ad62f56,0x2b960450b6000008,0x60000050,0x487c4ba442cc42a,0xc4bd44a574f6c328,0x842684401ed21084,0x31ed21082c48415e,0x404002b4c220ab21,0xc2a44411053b140,0x50e221052904b002,0x8c00009500910000,0x23c00b18f9e0020c,0xf600000c98f6e,0x3a98509000,0xc413e0a004274,0x613661621784212,0xe211e3110c4108f1,0x88478c4c320511e3,0x1104411044131883,0x55a9f31327ce0d9f,0x35d682cfc9f30822,0xae21097108423104,0x2110045ea456a45d,0x2412a45d6c50e407,0xe178000008020000,0x7042a01000200000,0x8400200040002121,0x4a70937209721973,0x953d689cf983d125]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x420871104e10884,0x32272005b8004048,0x809000c00c300808,0x11084110f190863d,0xa2208878d8a02271,0x10878c82b0000008,0x38215008001000,0x42001000200090,0x852529c2f5c825c8,0x65c89cf5a273e613,0xc46c0000240a0186,0x58000481c008ce0,0x5000a004a000403c,0x6304f48bb3c6824f,0x1a193c6ae43784d1,0x2e00012002803100,0x4800a004470000,0xa0040000c0100f18,0xbf3d2decf1a093c6,0x864f1a953febec4b,0x84e1205213908744,0xe90bd12047c447a5,0x2ec9621e9937b13,0x842708422108e120,0x42109c471e744e24,0x844111c243901c2,0x43d7244e2418f9c,0x9638a43aa2238800,0x1080110041108431,0xed111c42103c9000,0x21884110863e6220,0x887a58a022711087,0xa482502108510842,0x3305c80423004622,0xe920b720a322f522,0x955287204b0d1108,0x4600842108426100,0xa221f22f522e920b,0x122ebd28720490c0]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x6058c0b0000,0x102c404880b10123,0x84611084310c211,0x988148411046218f,0x6c08a54007ac8631,0x846338c470b0998c,0x3308c330061100a0,0x184400040101432d,0x4326092548654ae5,0x4b8541543b400018,0x16302c0028032440,0xb1012202c4048461,0x1084310c2119881c,0x8411046218f9c08a,0x54007ac8631f330a,0x4631f3311c2fa000,0x24000000002,0xc000040001800000,0x600000000c7c4063,0x671806a18c61724,0x30806310c6330468,0xc0b000a2319eb06,0x3b170c1beb10cb15,0xcb029884088e2010,0x400b700080910120,0x10104110822c,0x4413842210c22108,0x221e3210c7cc4411,0xf4b14044e2210f1,0x905944e120521390,0x8744e909312047c4,0x4825888911ce1384,0x2708422108240842,0x138879c481088220,0x9d08124241a4290b,0x380c6218c6608901,0x814018c2e4861018,0x460c562e160c3537,0xd621962b960510ef]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x180,0x6318020588230046,0xc18860f24119c661,0x8423310390841188,0x63da450b4044e431,0x8f998c63e6623850,0x4401a20000000000,0x20800b8c22106,0xa75d209d219d267d,0x1f9d0d5d05b0ea50,0xcf10202042020418,0x82106a1fd209d22,0x1d267d1f9d223d0d,0x30cc20d119e000a0,0x41a83504a193f27,0xe52085908c138421,0x384e108442224475,0x84e1084421048108,0x42710f3890211084,0x1235a24848348481,0x14018ca00816208c,0x1188411886108cc,0x40a4208c431ed228,0x50010c63da6311c6,0x238408000000019a,0x580000000b0000,0x320001001000060,0x60000001f13188,0x1d2663180030cc02,0xe6032c6818500004,0x54095467d0cd537,0x152b9534150570e9]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x8,0x42109c2138502088,0x7a44210870884050,0x8421080220144000,0x1940022c0b00003,0xd20b506e800025a4,0x80024800116,0x43a270a400000001,0x58001c000a42160,0x42b0ac2900020000,0x80010055,0x800408824ea24d22,0x1b2244a23f221bf0,0xbe1d00020080000,0x8001021510000008,0x10112108f1800200,0x80204a47d442119c,0x375c35dc895c7e70,0x36cf985d14913903,0x6c421384e1084422,0x8eb09c210884710,0x48108423c6421ed2,0x1e71204220882240,0x92120c2409a8b021,0x8f48b0e1ae22189,0x214858108478c427,0x10c7b50292829084,0x4110441104e24082,0x910f38accb0ac28c,0x2160421604210d91,0x40c400a4211e9108,0x420084200840108f,0x1a880200000e9161,0xc35c42c0842219c4,0x148581084213886c,0x1314108822088220,0x8f4e10b92041488c,0x40a43ce2b3056140]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x902100401584213,0x14800a8c220,0x920e722192225222,0x780e920650e80000,0x73800000007a,0x40000cd000478000,0x4004000340068000,0x36000100d735a208,0x4880000068800000,0x290015184441,0x3aa5f4130433051f,0x3f301cb00c61d4c,0x10067b0405284053,0xa4410fa5f41304,0x43051f03f3044701,0xc61980b486e80160,0x1600112002c4b6,0x3000585e100,0x4160004590,0xe800290800b09c2b,0xac2b0a100004000,0x14212a11,0x373127b13cb11f91,0xe180610bb020f88,0xdb001c0000f68007,0xb4479c48001c0700,0x3d2007a42b0900,0xe21e71000000,0x80000a4241a4214c,0x1384213a4874421c,0x24222447604e109c,0x2108842090213842,0x710f389021108820,0xa102484834848134]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x3,0xcc74aa0af4072aa0,0xa82ad072a037d5a1,0xaaa82a1a3e305221,0x840f1c0f6c11084,0x2108421ce26181e3,0x8221e82058d8a102,0xc1014a1014c0291,0x43fa4130443051f,0x3f3044701ea18ba,0x5418a3dea80f5541,0x4a81ed5314a20810,0x6304052942029407,0x58a3fe05283ac78a,0xa0a3df01c6a82a0a,0x8395682b434d5054,0x1482f4e52210840f,0x5c2103d67ae10842,0xe822103d703de7a,0xe0881eb3d62ea010,0x3068b1900000,0x835048ed432894fc,0x8f30ce148c0300c1,0x9ec60838810fa091,0xd6885129f94463c4,0x26c3880428000001,0x20835068ef412865,0x129f948212a03187,0x68eb16800d088200,0x252b4252942089]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x1200000d001200,0x27400048420000,0x1eb0000000007a,0xc0210f9000423d60,0x4946127108c6d00,0x61100e20b063000,0x6918843077319881,0x48200006218f6994,0xd087c908631ed30,0x246319c2762118da,0xac611040158c62,0x184d9884119c6000,0xcc40a4310c7b4823,0x389011eb2284631e,0xd30911858318c233,0x10380060098e230c,0x23008012a2338c23,0x10c7948a01f9218c,0x794c631e5308a00c,0x6d0898208c0102c6,0x300801224119c611,0x8c21198814841188,0x63da450a003d6431,0x8f698c63da623850,0x4063088231040b18,0x200f890463d261,0x1842331029082310,0xc7b48a11804318f6,0x98c43c662384a040,0x5000080000000000,0x2900151844413ae9,0x4c10cc147c0fcc0,0x7bc034871e95012b,0xca80f75400ab2a07,0xb5425288010a0c00,0x4400154500400cf]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x44700042008220,0x40ee21108431ed,0x111c401044c10442,0x18f9888220887a58,0xc5011388843d2426,0x4f04220084d1052,0x2004413884138827,0x94230898218f690,0x87b4841105590c41,0x88620e220884145,0xa0227110840482ca,0x631b4226000218c4,0x30a9000d21330631,0x93320a3dec218f9,0x81922188390c7940,0x310002000631102,0x7842108465ba00a4,0x2000922111390441,0x4e201104210f2908,0x7ccd051ef30887a4,0x4670884148400084,0x2004c00a91084268,0x101c2238840008,0x81114390843ca421,0x321a0a3de034844,0x202221e920000011,0x8011084409e10842,0x6802908002488411,0x528804410843ca4,0x20ff21a0a3de6110,0xf48887a480008044,0x9801231099a20bc,0x3046630cc14200,0x32cc2108e0018662,0x561800800f598cc,0x62056080c6205602,0x4c619c2766318c61,0xfba1130411802360,0xc61f662184f90467,0x1986308466205218,0xc611142800f590c6,0x3da6318f6988e151]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x2a00508,0x823285a001441189,0x438214207ac800,0x1046240f6c2003e2,0xa820b140f1901081,0xeb340878e0a3de2a,0x40531422094c0020,0xc051403e2083007c,0x59041625785a6104,0xa8084a52bf5104a5,0x28f7a94afd4a2794,0xc40e298000014070,0x400120204a0200,0x3e20000f8824040,0x80000108810d0000,0x90102072042c103,0xdb041627842109a0,0xa42000922104416,0x6233804210f99087,0xcc86868f598443d2,0x2278800104010088,0x130021004ec84210,0xf690f990c3bcd2b1,0xce2209291087cc8,0x621887a4ce22084d,0x10f99888918f2e08,0x8310c4338883e67d,0xf443d3a3dfae19ce,0x348680c001802260,0x82300c2c18c21198,0x814c021858904671,0x844118863ca480b4,0x44e4318f298c63c,0xa62384f0c636844c,0x1046008d8310c2bc,0x82338cc318423308,0x49184210863da450,0xb4044e43188198c6,0x1fe62384f00002a0,0x221e920a0002a0a6,0xb403d6281e38400,0x2b48281e35084254,0xf7a88282a07bd50,0x3dea540f7c09814e]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x5000b00000,0x5002200000028031,0x140088002a80118,0xf1b3d3d2454f1a09,0x3c6884f1bb940a88,0xc4b854120521204e,0x92131385c1209622,0x2447384e10844211,0xc240842119c22384,0x81088423848726b5,0x109e91f7120ce90a,0x42ea000000a00c40,0x58000038011300a0,0x4400154008c78c8,0x99e922278d049e34,0x4278ddca05446248,0x2a09029090274909,0x89c2e08f4a08892c,0x4c48fb89c2108842,0x3848108423384470,0x902110847090e21e,0xa21105c8fc89063c,0xb246a290cf10f291,0xc4210f29246650d6,0x260c797843cae402,0x4510f298f2a05211,0x443079218f9d9199,0xc4310c4f1e5520b,0x22a8431e53ca8d4c,0x32c0001004000040,0x1000802000020,0x847c40802087,0x940800008a10f680,0x10110808b00000,0x200002,0x80000280300,0x3a988000087,0xc436400000004000,0x1000005a80004,0x800050003e20000,0x7c40090007c61a4,0x160068000688c122]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x2447e,0x524672b5090da47d,0x707b648ce5695919,0xa039625695a58971,0x30c8f19eb40f6466,0x22209488f8100900,0xa0100408809210,0xe810040246911d04,0x8000580802044f00,0x800a004a3024,0x268623a632073314,0xc31ed658c7959833,0x8c81ccc333143330,0x693306930cc33306,0x931c6440f59a078e,0x7ad878e07ad879d,0x96c3102b2c81d0e8,0xd902c005800002c0,0x1100000016018800,0x280110006580237,0x99ef88d9e3413e44,0x3e7727fd118900a8,0x240a42409d242629,0xb82412c44488e70,0x842708422108e120,0x42108ce111c24084,0x4211c2438fba884f,0x48fb89067485217f,0x5006202c00,0x1c0088e0001400,0x88003280118f1919,0x3d245cf1a093c688,0x4f1bb93fe88c4b85,0x4120521204e92131,0x485c11e941172589,0x891f71084e108442,0x11c240842119c223,0x8481088423848720,0x351087be47e44831,0xe592351486a01402,0x500005016058,0xd4e028e402000286,0xa20500000007b01a,0xc400000310f28280,0x15006a1e54860146]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x10f3,0x918631e7218f3908,0x79cf392f218c63ce,0x4311c6218f290c79,0xec431182248631ff,0x2667fc98a056a249,0xc909ff5727fd578c,0x410f2d0969244912,0x443cb2426491b8c3,0xff42626b13123ee4,0x210f290c431e53c6,0x431e5260f2a35211,0x503087218f993062,0x18863ca4f1e546aa,0x3de451efa1f9278c,0x794f2a3531e522b1,0x858110c79cff92f,0x2505210bc2c08863,0xce4a0a421314410a,0x22088261ff11e525,0xa7949592523e7951,0x29ef50e795578ba8,0x294256040000a000,0xa02c0b1a9c05388,0x414020143530000,0x1060358800000,0x621e505002a00d43,0xca90c02b44212520,0x92210f69087cc86,0x518443c6431e5110,0xf1904e20052210f9,0x904e1098a2526110,0xf190c79442400042,0x8820000a2184080,0x8253144213039042,0x4a424887b487cc86,0x5127310f198f290f,0x19244910f990c431,0xf33d2431e5260922,0x4a1c81eb31f340e1,0xfc92310c431e527a,0x7ac903df03d663e,0x663ca7cd1a8f9108,0x4944021142110441,0x3842210ca1c04230,0x4220800028860fa0,0x2094c51084c07c02,0x5223e09025246609,0x2c0a02c0448fa8b,0x43da09210e82409,0x210e8100402d4246,0xb01123ea2c11c09,0x49001000000,0x4005002518121bb]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x1004fc040,0x4880908122024404,0x800500a180404108,0x22108220887a4845,0x108610e4218f9889,0x810850219c4218f9,0x884820887a610022,0x711087a4838c2108,0x4c51410004210980,0x84c10882144a10,0x94427e427a460e42,0x6e444b050e455e21,0x13d0000000000,0x2000700000,0x800000001060310,0xee031080,0x87c445c8426e4,0x124421ed210f990,0xca30888119c221e3,0x209c400a44238827,0x84c513b308878c4,0x6708480008010840,0x8430810104202,0x84a100036a426e42,0x4887b487cc865139,0x310f199c43c64912,0x443e64310d23d243,0x38982489287087cc,0xc7cd0387f248c797,0x621886711103d64,0x81e981eb338d290e,0x91084dc402114211,0x44138044104e108,0x8430084608441000,0x210c1f4041104a6,0x2884260454879c84,0x3ce79c9790c631e7,0x2188e21e7230c63c,0xe431e7218863ca43,0x1e72188c11a4318f,0xfb3d3fe4d502b932,0x5248cffab93feabc,0x660879684b492248,0x9221e59213248dc6,0x50d626247dcc7970,0x4210f290c431e5b1,0xce2624422a06116,0x433898310c433888,0x3ca7dd47bc8af50f,0xb93c63ca794d21ea]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x5008000,0xa0380b1a9c0510,0x87400a0100050d4c,0x4880d6200,0x50c43ca0a0054,0x1a8795908052854,0x108423de21704465,0x88e15a82108f4884,0x2b29847090210850,0x3d2221e312042208,0x8e120f49f752a847,0x38485795216e31ff,0x358c7fec8dccc630,0xff9986618f3a8fff,0x11b9987fccc31ff6,0x1fff30cc40e66199,0x831ff6198a520b53,0x18c6331860ba8100,0x401004010843a040,0x380411078c000200,0x20002200000000,0x4008000000208f78,0x14220f79f702bc0,0x14f0500800014002,0x9c3ea055380a20fa,0x801400016a023550,0xf58000000478347c,0x4000000a520b0501,0x41780a416015c631,0x85048601986630c0,0x331862008a2188c6,0x8d2000c6588a67a,0xa28f0726a6caa276,0xa572a55e2564013f,0x101220242048804,0x1012000001010411,0x822108010804228,0x84308b208ce11302,0x10a0433882338424,0x804440404088400,0xc931860198c630a0,0x98c0330c62008a20,0xc46304490006328,0x451455143837d536,0x5513952b952af12b]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x1202012000,0x1000000009005,0x6120120201602016,0x224270908000002,0x24001242148024e,0x42a2424a4421f321,0x946220ce22244248,0x87cc8621a56219c4,0xc4884810c7cd0389,0x9219c4448c4310ce,0x220f99f781eb243d,0x3d6671a521a9100,0x4213080101026084,0x2118001104bb08ad,0x48544853c905c889,0x54a1c8abc3b80029,0xe00028000000a000,0x63e2000000000001,0x8000020004a98,0x800009e0ee1504e1,0x385217047bc879c8,0x8911d81084e10844,0x211c240842119c22,0x384810884411c243,0x8fba884f48fb8906,0x7485216c00000070,0x62038007000e028,0x23c6470000e00440,0x19c008d63fe534f,0x494b3d2824f4a213,0xd31e4ffa23148150,0x4e1385213a484c4e,0x17047a4f794b21e7,0x26247dc421384211,0x847090210846708,0x8e12042211c47090,0xe406a210f7c8fc89,0x63cb246a290dcca,0x524272e4ad23c6e9,0x4b92b09391e795b9,0x6921dc390ea1de48,0xf1949720540360fb]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x160,0x4810858110c81c94,0x1485841f710b0260,0xb02a08f1f8ad8b1e,0x2b22b12863db6466,0x2958426088294441,0x105861ff10b88284,0xf495801400014351,0x2a610001400016a,0x1570581635380000,0x14603588000006,0x21e505002a00d43c,0xa8dc02c4210b0210,0x8f58bc293307a487,0xc4481084216044f0,0x88ea24710842130c,0x81482c08f58a078c,0xc4170879d9c21e71,0x5859cc2018da110c,0x2300c2700c6310c4,0x70000018cc142020,0xc6110c79740100c,0x63e26309b008b82c,0x902c0000f882409,0x2c8118160001616,0x3ccb1e748e000000,0x16016102c03e2012,0x230b1840606155,0xa810f291c4210f,0x29ed4266620b31e3,0x260c797843cae402,0x421e53da54d443ca,0x63ca814879c8a218,0x4f90d62614794863,0xca4520b22a8431e5,0x3ca90cc3940a0240,0x28007016053821,0x7814921300280150,0xf190140000274004,0x8000000a081415,0x3cc84043ca014521,0xe52488421e521988,0x2cc794f19b84b10f,0x2c9099087948a21e,0x531e53ce4228863e,0x384064c184d90c43,0x1e5250f2a43310f2,0xaa9e6424a2bc41bc]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x401004210001,0x10022380421e5000,0x4316d010c414884,0x10442408430b121,0xc58c8227b40213c,0x2604210f991043da,0x4328f598f493063d,0xa7c48e3ca804843d,0xa4810c5ac862c762,0x1ed24087b4c79706,0x21886278f695d81e,0xb2438431e53da56c,0xc37043ca47108662,0xb31e3260c797843,0xcae4024510f298f2,0xa05210f2a88615e4,0x3167b16521947fcc,0x4f13c795482c8aa1,0xc794f295930cf00,0x1605808000160028,0x932d4002c0002c0,0x580cb50163c69ac,0xb01963de000056,0x821c3000c6205659,0x2a3300b002c0b02,0xc0b0000b0000b12d,0x4058f1a6b002c000,0x2c4b1e564202d200,0x5800a00963ca90c0,0x921000416056,0xb0104021342110,0x44138042108e1008,0x42c6421678104220,0x210c2a4041131,0xa6088414a4117048,0x80480001f102008,0x1101200012348f3a,0x1d002522ca000380,0x901043c658c00000,0x40900f8804431610,0xa68b0240842c793,0x590c81c941485841,0xf710b1e2bec16042,0x3c7e2ba2c78863da,0x4f0a427098220a71,0x33022604c40e2167]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x10f29244210f,0x290cca1ac4419dc2,0x208421e521886912,0x86713142114431ed,0x219d643a44188621,0x9c441e53eea41645,0x789e31e53ca7dcc7,0x946d4843cec318f3,0x90c79c8c3ce50497,0x90c79c8631ef31ed,0x2188e31182e48631,0xff2ea7fd24a072ae,0xd950c9ff5727fd57,0x8b78284fc9680140,0x1435102a13000f,0x88280002c0902c4c,0x480000002dc06200,0x81405002a13c,0x6a78028c21098010,0x84211802108c443e,0x45d242da45ea452a,0xa50e42e61802108c,0x108421084c20144,0x43e45ea45d242d64,0x5d7a85642e21800b,0x100002c00501215,0xc0b20fb8016030f,0x78000e02c0050123,0x1e7b000016a05000,0x102cc0584ac0000,0x1800000001806121,0xf12e9116912f5116,0xf129553db0b62108,0x79486620b31e3220,0xdc220843ca43ca43,0x31029898a3212628,0x4228863da433ac87,0x4862188621e5520b,0x2289e31e531e5184]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x84,0x2c085813044c491a,0x8ac24090240b083e,0xe2412863cf630621,0xb02208981484260,0x8878c522089815b0,0x84d87fecbec5617f,0x1504e1484e139c84,0xc5c11e93de604879,0xc9891f71084e1084,0x4211c240842119c2,0x2384813846709442,0x1ef92c7120c79648,0xd452190421084235,0x43b23fe5fdd84268,0x42101a25c761083e,0x283e680d07c501a0,0xf2a0341eff086824,0x90240902522fa09,0x2c0b51bd90f49ef,0x2f60002400004e02,0x40a000090012020,0xc0000120224b1c40,0x90bc858e042802fc,0x902409024094900,0x8240b00f89ef8264,0xc1e53ee000240000,0x12020443ca000000,0x9010690000048089,0x235102403de858e0,0x4288320005800058,0x6202800580221e7,0x240e00447000cb,0x40f179f2093d25,0xdfc887cae4ffa231,0x2107000a0000a001,0x411e31201201f142,0x1d052484c0807016,0x42030481691f7121,0x700820000,0x1028000a4241a92,0xbe885440842708,0x423d282ee4b13047,0x704e109c210a8425,0x8e3c62108467088,0xeb233120422088e1,0x21c80d4421ef92c7,0x120c796480c521a3]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x240,0x5012008878c1600,0x90040000c0900,0xa508186f7841384,0x327a4c5e14a9eb70,0x6242210846211c21,0x8c78c447084e110,0x84708822604411e7,0x31279d119e730679,0x5049eb44279d5c89,0x5000090100900000,0x800000004802b0,0x90090100b03883ea,0xb01123ee2420000,0x80900049085200,0x9c0a82709c290b82,0x3d27bcc390f39312,0x3ee2109c21088423,0x8481084233844709,0x216084c090e406a,0x210f7c8fc89063cb,0x246a290c84a52427,0x2e4ad23c6e94b92b,0xbd91e795b88ded2,0x3eae43a877923c65,0xf5c81500d8404421,0x847a44c310ffc96,0x388f489023d22408,0xf49e930e23c643e6,0x63cf63062108f488,0x8621e91704251e91,0x10f48b84110f488f,0x89e92fec3fe7c643,0x88f88ef810040100,0x4010843a04038091,0x1078c00020004010,0x11000000802008,0x10004010001047b,0xc14050883deb1c08,0x51ef00bc2108420c,0x2a2963deb1d27a10,0x82228a58f9bcd421,0x3245da0f9a2943e,0x67a4c09ef8274113]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x58a2,0x9330201641190218,0x7bc0805ac5d40000,0x2c0002463cf60001,0x6002d4102c000062,0x814000040b301614,0xc0201605800002c0,0x580cb50162864c4,0x8059045c08658f7,0xbcd00016002d2658,0x16000030c0a0000c,0x61ff61ff00b08842,0x13902708423d2426,0x8eb084270842210,0x8e12042108ce111d,0x6108822384851087,0xbe490c4831e59235,0x14856454108423de,0x2123823c6461ff11,0xffa08423d2212056,0x2308e11f110847a4,0x4881e9110f489024,0x904111c241e9406,0xa3deaa090851ef51,0xe51b200000310160,0xe004470000a0,0x4400194008c78cc,0x99e930a78d049e34,0x4278d5f9ff44623e,0x62038007002,0x3c6470000e004400,0x19c008c78cff98f3,0xd261cf4a093d2884,0xf4abf3fe88c4ac48,0x15847a44811e3419,0x312187bcd6178421,0x8ff88863ce23ce7,0x8d2b88423c622188,0x78c5c109478c443c,0x62e10443c62e1e33,0x22c3fec3fe36282f,0x28421063d12b1893,0xfeaf51ba10822689,0x59d6420658c141f3,0x4490e418d3df4101]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x4179421,0x83ea8959de3ea84,0x208aa25675908e1f,0x541ed4490e41f53d,0xf40e4138427084e1,0x108470842108c423,0x84211b0223844113,0xc2208f3c8b3ce654,0xf3a233da824ffa21,0x3ceae4508541384e,0x1485c11ef21e7222,0x4476042138421108,0x470902108467088e,0x12042c1098121c7d,0xd4427a47dc4833a4,0x290b388f489023d2,0x2408f489023c67a4,0xa588f190f998f3d8,0x878dc2108423c626,0x1887fe47dc4211e3,0x110c4f0b82128f18,0x8878c542089e170f,0x1abd61ffe0a83b42,0xc090815848120481,0x6107dc48250d6261,0xc210b021604c1131,0x21085811044c0a42,0x130443c6291044c0,0xad8426c3ff64262b,0xc30100401004010,0x846a0900ff89c292,0x8020080200841f,0x70481c3feaf44e14,0xb084c00020000084,0x44000801100,0x6085f45413852138,0x4e721317047bc879,0xc88911ce1084e108,0x44211c240842119c,0x2238481384670944,0x27a47dc4833a4290,0xb382409024090252,0x2920902c0b4812b0,0xb043de0002400004,0xe02040a000090012,0x20c00001202247d,0xc4090bc80214016b]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0xa00c405800003,0x80111c0002801100,0x6500201e33367a4,0xbd9e341278d109e3,0x5727fd1189701163,0x360b02d62ea00001,0x60001211ac0b1472,0x6a0402c82360430f,0x78100002c005a820,0x580000c702800008,0x16602c2d42a09029,0x902749098902e08,0xf4a0bd92c4c48fb8,0x842708422108e120,0x42108ce111c24084,0x4111c243901a8843,0xdf258e2418f2c91a,0x8a43500b001c0028,0x11e320000018800,0x280110006580236,0x3cbb7c664f1a09f2,0x21f2bf3fe88c45c0,0x80200802008414d0,0x201204902708ff81,0x40100401083320,0x40240958ca8b87fd,0x2380004000010000,0x200400002021801,0x8215042108f18848,0xe0bc4611c2b50421,0x1e910902b1184708,0xf888423c62440f18,0x8878c48120482088,0xe120f19f751ed550,0x4842bca3ca33e0b0,0x1600000b0044000,0x31000050022000,0xcb0046f33df1973c,0x6827c887cafcffa2,0x3111123c09c5e178,0x4210bc22189e15bc,0x8dc48158478c4817,0x9065c4861ef35842,0x11e9110c4f08f888,0x4af089e150822785,0x4f23761ff61ff1a4]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x2000000,0x210000008400200,0x22000048429304e,0x4eae412e442e57e6,0x84cf9e544620e23c,0x62108468442408f1,0x918470902884240a,0xc4611c23e22108f4,0x891a3d2221e91204,0x81508a23847c5482,0xd54520b51e517941,0xf54210833e8959c8,0x1508959d6420f8a0,0x341f344a8ea20ba0,0x628a8210a42119d2,0x111223b021084421,0x1c24084e108ce111,0xc240858213047090,0xa213d23ee2419d21,0x3310842109c25104,0x43d22108ce884000,0x8421004200840608,0x98008019e2a08424,0x9c2708482111223,0x9c210844211c2408,0x42119c2238481088,0x79c847090e5109e9,0x1f7120ce90a42988,0x421083ee8a20f29f,0x74268420fba29604,0x6794fba0142066a0,0xf9a334528797c8d5,0x5a43a08f0280400,0xa0000a02c0b1a9,0xc051087400a0000a,0x1a9800000007701a,0xc400000310f28280,0x15006a1e5486014f]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0x8000000210008,0x80002421498c7,0x2b57209721971f9f,0x1f93e669c3dd9462,0xa0a34ac5314cb29c,0xcb298a629881d4e6,0x214c56b43559a44f,0xa4294a520b539485,0x2905d14797ca42bd,0xe156000000000000,0x33c402090f8904,0x8910893b88fc88fc,0xa3b4b218e0008061,0x1834467818c1318,0x601885275520945,0x286547e547e5488d,0x46943ac000000010,0x8c12651373128b1,0x27711f911f953410,0xa200002108021180,0xc1088a848dcc89ec,0x87e487e549648674,0x2d80000000000000,0x198210,0x84a84482449ec47e,0x4468c47e549643a0,0x5410842346212047,0x8c8c238561084815,0x88c23847c44211e9,0x12347a4443d22409,0x2a1144708f8a905,0xaa824215e51e5176]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x7,0xc400a03800028005,0x4240000000f8a06,0xd808200000a00141,0x1e31200000040000,0x52120dc909828478,0xd422094c0014c209,0x408086cc04a0104a,0x5284a129ca51ef52,0x947bd4a239429084,0x847a4478c421788,0x2f108e20a8210844,0xc386b88c421e7908,0x44110441104421e9,0x3ce85c82e105c370,0x5c147150421204e1,0x204241088911ce10,0x84e10844211c2408,0x42119c2238481088,0x79c447090e5109e9,0x1f7120ce90a42b64,0x210843e64330d222,0xce22084310d221e,0x9338982114431f32,0x20c79488310d221e,0x93389e520b21e952,0xb520b339c2d8421,0x843e64330d2220c,0xe22084310d221e93,0x3887a484510c7cc8,0x831f3220c434887a,0x4ce21e9520b520b5,0x20b520b169421084,0x1a744ace42112b38,0xf4a107c507cd12a3,0x8f4a0b4161760000,0x30400008,0x6126512091277128,0xb11f911f962590c5]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0x7000,0x5000a08f1890001,0xf19233002d448600,0x5a42c09000500003,0x8041001400282120,0x14848352427e00,0x58000580000a42b0,0x280058000585e158,0x3e20b512180009,0x585e1580001e9010,0x400080cb1f113507,0xa028005000a08,0xf1890001f1921305,0x14002d4486005a4,0x2c09000000070082,0x40848000521,0x20d490ae88421080,0x100421080210887,0x8c02108502089e00,0x902008878c02006a,0x4210840a014010,0x842108ffb044f004,0x2119d108c0108021,0x406089800801e4,0x2a08429299221ef3,0xc62108ce88423fe4,0x613c21084280e111,0xf1884222a441514,0xa3de4f1ef3ea257b,0xc288a0714c500406,0x314c102021bf0029,0x8a63102a98c40a25,0x380c4080a0104010,0x83cc0000012a0dd0,0x2908000038005,0x8004585e10000000,0x411e9000004590e,0x8ac2158423e22126]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x11b51084240bc,0x4611c2a084234221,0x20562308e1604211,0xe3122078c443c624,0x9023c64511c2e28,0xf7aa8a3dea3ca2ce,0x400000200040100,0x84000100002827,0xb80001004010020,0x80200010012050,0x5cb2802300420080,0x200841ab02012020,0x4e1200800100002c,0x27000802107dc084,0x19f0201204ac8cc4,0xe171039b30000801,0x80c00c12101,0xa107d512b23771a9,0xb2106c506bd12b24,0x771ff35a8470faa0,0xf6a248720f7d0405,0x6ad0844acef2108,0x33e8959d642387d5,0x7b512a38f19efa0,0x5f89c21084e10844,0xf504213842110447,0x902109c23088e12,0x1c7d4422088e1214,0x2151c7d44544e71a,0x910842708422108e,0x1204213842112ce1,0x84e118447090211,0x447090a111c2a39,0x188f80f88007c40,0x1c020807c4000,0x1f1000f888f48900,0x3e324660000f8800,0x7c642c0900000020,0x2909063e3215f]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0x40008,0x440008000161,0x8f1810000242148,0x10182722172097,0x1c972ebf1b13e688,0xc46c080001810b00,0x2000e0852001000,0x1100002421498272,0x971c7722172bf36,0xe6bcf2a231161384,0x2708423ca421e523,0x8f3a171484e41c91,0x39c71c4e17047a50,0x5dc9626287dc4210,0x8ce111d638a24084,0x4111c2438e1a8843,0xdf23822418f2c935,0x8a43b6843a8421d4,0x21084ed242679d0e,0xa7942108b21d460d,0xfa108b48f3b8def3,0x878cdda308078238,0x4000802000a0858,0x10040100070429,0x11000004260,0x9c825c6e5c885cd1,0x4da9ab3ca88c4bc4,0xe10842708422108e,0x1204213842159042,0x508e70842119c223,0x8481088223848510,0x87a6463ca2909988,0x4210846d44012042,0xf104223802408400,0xacc111c01085e10,0x8d088024085e2198,0x7fc44700481c4010,0x8000080c03082ec2,0x3d2211e310902b1e,0x346e461ef238f9ab,0xf15042f08db88481,0x788c3fe4708ff884,0x23c62440f188878c,0x48120482088e1214,0x7bd5451ef51e51b9]) = true := by decide +kernel
theorem c400 : R 400 8 (p64 [0xa8240a4240,0x9d2426240b82412c,0x44488e7084270842,0x2108e12042108ce1,0x11c240844111c243,0x8fba884f48fb8906,0x7485217f05008000,0x1400008058162538,0x400140000800284,0xa60000000e012c20,0x209c000a4035,0x247dc026e2000001,0x9028840e0808102,0xc202000108021080,0x8108080084210842,0x103801084210047b,0xd441110580482104,0x43de014940416019,0x5020004000042008,0x21087400e110e00,0x200802002a00,0x20080008240a0,0xe005c002c0e08f18,0x1023c60158108421,0x280001021788010,0x8001080015982238,0x210bc211a310048,0x10bc4330ff888e00,0x9038802100001008,0x4417007000a0,0x802287d400a08f,0x18a8001f10500040,0x2c0058423fe00028,0x400f18082020080,0x40048141210aa0,0x578541084240bc4,0x611c2b0842346212,0x562308e1604211e,0x3122078c443c6240,0x9023c64511c2a28f,0x6aa824215e51e516,0xa1384840a42409ce,0x372270b82412c4a1,0x1ce1484270842410,0x94239c2108467088,0xeb213120422088e1,0x21c9ad44220b91cb,0x120c79648d4521b0]) = true := by decide +kernel
theorem c408 : R 408 8 (p64 [0x10a,0x8210bc22088441f3,0x2ee4f58478c42f08,0x82a1088a13c78c42,0x21e9118849088220,0x89e17887c4543505,0x4150020000200040,0x12409c002000020,0x420009591988f8,0x9e70000000040400,0x5ac7144225802,0x209a838005387e40,0xa081410914000f8,0x829c002c205a4212,0x1c80c16000029008,0x2050029009400802,0x11e571c314f04800,0x48009001690a981,0x6000000000081210,0x24000014a1bf1200,0x210a804128012008,0x10847847a4423c67,0xa4e688478c823c64,0x238f190f19f31784,0x21130231092108f1,0x8898118f18882211,0x29e737a4b089615,0x8dc15860016002c0,0x38004ac2e7840e,0x900000200400,0x16102c2402,0x4400b809085c3c68,0x4c49056108f18ac2,0x17082e108ee10f1f,0x842108981188490a,0x421104e211c4170f,0x1904422053ce6e49,0x614896158dc15859,0x400008401e31004,0x4100840500400104,0x1088000044228802,0x20863de0008000f2]) = true := by decide +kernel
theorem c416 : R 416 8 (p64 [0x1c002800028005,0xa88dc478d88000f8,0x8280002c00584c3f,0xe0000001d2084000,0x4000294179485,0x53c28a03d2007000,0x7000470fa8008e1,0x387a400000039c00,0xa4000000000823,0xc600238002388744,0x78c023c6017002b8,0xa531401014c53040,0x8400a6298a631028,0x94e0338202804100,0x420c900042008801,0x8108080084000,0x420100200042508,0x878c017eca314a53,0x14cb29ccb298a34a,0xc5314c3fea7310a8,0x2a101cac82278214,0xa52a8a72a8a51efa,0x28f2f94857bc2a00,0x9001200014001121,0x60000481241f5000,0x1640008920315a80,0x10000080000001,0x24400a82a09708f,0x48847a4421130231,0x879e423d22108f4,0x9047a48441e921e9,0xf084411044c08f49,0x44220f39c925844,0xb0ac63e22b0ba08f,0x488423c6411e3211,0xc78c878cf988478c,0x4226046212429084,0x78c823c642385c3c,0x641108814f39c725,0x852258563705617f]) = true := by decide +kernel
theorem c424 : R 424 8 (p64 [0x8294,0xc800405334a10210,0x840f5814c5321062,0x5828f2820810210,0x840021074b28c529,0x47bd8a6299653996,0x531482d8a62987fd,0x4e6215054203dd90,0x44f04294a5514e55,0x14a3df451e5f290a,0xf785958c52980a00,0xc500021000a630c,0xc3fe25380a828f7b,0x146958a330ffa8cc,0x3fe2538cc40e3cd1,0x380406008200842c,0x2000808108081000,0x2100420204000842,0x110f180421087590,0x443c601204017044,0x3c60800f88049c40,0xa11e31000010,0x80b08145080a030,0x1420814508768eb1,0x401c6104a528f7a8,0x4a129ca51ef52948,0x2d4a520b50a42f22,0x4090210bc2120482,0x88e159024085e10,0x85641f7232847090,0x810842d08878c481,0x88223848f1f752a,0x84f1e53ee2a29058,0xa431842408c21e52,0x31482c04431482c0,0x44318a416c50000b,0x800618060584602,0x80a00002032cc631,0x3b18c3fe2a00401,0x3e20402c83ee04,0x31058100b000005a,0x890c00b5040b0000,0xb0000908d6000005,0x102cc6207145]) = true := by decide +kernel
theorem c432 : R 432 8 (p64 [0x21004000800016,0x1010040008000161,0x3840401083ee0420,0xd381009025648e27,0xb9e486000004000,0x203182a60000c02,0x2c2202c23080601,0x80a1080a1846118,0x460708411046218f,0x6a88a52807bc8631,0xed30a4631ed30a42,0xb02121029084e108,0x482584473848109c,0x2109042508e70842,0x11844748fa890211,0x447090e3eaa513d,0x24d62418f6c9018a,0x42f8212052109c21,0x882238481205213,0x842120843e247384,0x8108423207111c79,0xd0e8902110447090,0xe3efa213c2418f6c,0x9018a43100420fb8,0x100420fb8100a010,0x441ed40604000042,0x80000200008020,0x85e0000021e5,0x202142145210,0x84331059a44419c4,0x410843ca4310d226,0x28c84ce262842288,0x63da4418f6910651,0xa44419c441e53eea,0x4164f28f793c2f68,0x42112b2437210841,0xf744acec32142288,0x3da8951c83ee82fc,0x188842112b390842,0xd3a25677908e20f,0x6a254720f79ef0a9]) = true := by decide +kernel
theorem c440 : R 440 8 (p64 [0x8431b46200,0x5610004b18c6310c,0x26c40348c6620520,0x6218f6984034b4,0x439e4228021a8421,0x83ee895921b9084,0x20fba1d63eeec321,0x4228839e8920fbb9,0x7dd05f83bd8c529,0x482d8a6298a732c8,0x2d21a98a416c5314,0xc3ffe539884167dd,0x4c5420c520b8214a,0x52905a9ca420b3ee,0xa417416a10842178,0x4240904620720842,0x1784490b04110541,0x8921215021e9112,0x4241044179482e82,0x3600010802000008,0x100401000004,0x23e2000004001004,0x2403e2270b00008,0x850842c00108080,0x840008421010010,0x808008421084a208,0x878c0240840e0040,0x1718221e303007c4,0x24a42108c01a401,0x842100221ff119,0xc22108794843e643,0x1987fc0690887a44,0x67089e2008000040,0x6098c10853c84211,0x8034802011042100,0x221ff119c2210879,0x4843e6431987fc06,0x90887a4467089e20,0x80000406318c14a]) = true := by decide +kernel
theorem c448 : R 448 8 (p64 [0x2108420fa,0xa25472107d5083ea,0x8e20f2a107d512e3,0x8f195b921c83ea82,0xcf1878210844ac90,0xdc842256486ec159,0x420fbd1074512a24,0x7f2473a6a9505f83,0x8448c20312042b20,0x421604435898a0a4,0x240ad848623c6240,0xb083ee2431058b02,0xf08581105626052b,0x84c110f48a44113,0x2b6109b0ff8ac36,0x242109a00a420009,0x22104414a2011042,0x10f290874486828f,0x78887a4442024000,0x820110260048c846,0x6804a30861018c33,0xaab0c2378406598,0x662056080c91a023,0xd663080c62056000,0x21ae42ee7390ee30,0x7dcf39e542679d00,0xa7973bce1fae3ce9,0x1dd83c679dc79dc8,0x74f79ed3ca84dc81,0x509e051dce7390ee,0x3c7d4f39cd71e740,0x28cdce3c6e1f6e3c,0xe91dd83c679cf69e,0x7721d3d67b4f6a13,0x7205427814210842,0x1784240904620b23,0x8481085e10902c51,0x90905e23856a0842,0x1f22428443d62409,0x24105e23848f1f7,0x520b17947bc54188]) = true := by decide +kernel
theorem c456 : R 456 8 (p64 [0x1084,0x2101d918721080e5,0x22cae92107de523e,0xee3ee774ea9f1939,0xc76ec1c22909c212,0x10270842410f3888,0xe1204e421d1484e4,0x21d12048138c8145,0x213842120842c647,0x3848108822384871,0xf5d10878c4831e51,0x4869cc636804b104,0x318862c22660403,0x48c63b6664147bd8,0x431f3218f290c41c,0xc201904208000091,0x8100400004010042,0x1000841f70200,0x841d90500821ed02,0x8401004200010b,0xc040100e01043ca0,0x401002200a10b621,0x8420faa03951c84,0x1f5420eba1d3abc4,0x1e5420fa9f5971c7,0x8caef0faa0f29f54,0x20b3c623c4210843,0xca4330d2220ce220,0x8794843ca4510c79,0x48831e522087b486,0x21a443c6794ad99c,0x43c6794c43488833,0x8883ca7d5482c878,0xd47bc878c6fc8421,0xcc4166911067110,0x42188794d2260f29,0x59338983ca421e55,0x10c40c8830ff220c,0xa3fe6913c4f1e546,0xaa4164f290593c31,0x2040100001004010,0x4002107dc080,0x2107dc080500821e,0xd020084010040000,0x10bc040100e01043,0xca04000202142171]) = true := by decide +kernel
theorem c464 : R 464 8 (p64 [0x120421098200845b,0xc001084200902108,0x98008423d2211e91,0x120c3d62260023e2,0x21084031849c483c,0x662c42108478c47a,0x44461302a0847a44,0x242047a44a11e921,0xe37090211e911044,0xc0a4212847a49871,0x44c0aca3fea3fe3,0x1a0018c0102c4118,0x2058c0218b69046,0x71846108c2338cc4,0xa4208c431ed2285,0xa0227218c7b4c631,0xed30a42a06000c01,0x130411806160c610,0x8cc40a6010c5ac82,0x338c2208c431e524,0x5a042d218c794c6,0x31e530a427800104,0x2200809100404842,0x23880100b4904410,0x8863da2109423089,0x8218f68848208878,0xc5001eb110878c82,0xa021585810b02608,0x98920310ac810858,0x110c7cec77c98a0b,0xc21604415898f084,0xc110f1c8fa8a4411,0x302b6109b0ffd97d,0x8ac3082160001084,0x2008001169108421,0x10f1885e10858100,0x4210887a402130c2,0x21e900a42008f8a8,0xe0c0278210a4270,0x847a482238481205,0x2108f490859c8e12,0x4813848138c4245,0x210b042604871d9d,0x109e120c3fc52155]) = true := by decide +kernel
theorem c472 : R 472 8 (p64 [0x1084230,0x290804048840008,0x2210442e22338042,0x1f32194c3fe6110f,0x488ce1130200a001,0x8484c63198c61ff,0x330ccc1a463318c3,0xfe6618f3d987ffcc,0x3310399863cecc1a,0x4c328ca57e69318c,0xc32cc3fe7fc5618c,0x52947bd8a62a4cc2,0x98a62905b14c3fea,0x9310a6299062905c,0x1106294a9290a51e,0xf51ef55154a09b90,0x84210f690c4310ce,0x2788421f32194621,0x9c44109021a42224,0x621887b4ce220f69,0xf7840c7b61413363,0x14a51ef6298a629c,0xcc298a416c5314c5,0x39963de8dd4c810b,0x6418a3dac4294a51,0xef539483de7dd54f,0xa49084228029080,0x24884110b788ce0,0x10843ca421f321a0,0xa3de6110f488ce11,0x3c4000821004c008,0x4013b10842718847,0x842718f1888e110,0xf6888e11187fc878,0xc4411e73c279d119,0xe74127ccef9eb442,0x79d5c8a080160600,0xb000025a40a0016,0x161785202007c,0x5080c1641f702014,0x4ac8cc524000001,0x400081615856153]) = true := by decide +kernel
theorem c480 : R 480 1 (p64 [0x10,0x8422802908002488,0x4110b988ce010843,0xca421f321a0a3de6,0x110f488ce113c400,0x82008026004213b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112))))) (appendSafe (appendSafe (appendSafe (cs c120) (appendSafe (cs c128) (cs c136))) (appendSafe (appendSafe (cs c144) (cs c152)) (appendSafe (cs c160) (cs c168)))) (appendSafe (appendSafe (appendSafe (cs c176) (cs c184)) (appendSafe (cs c192) (cs c200))) (appendSafe (appendSafe (cs c208) (cs c216)) (appendSafe (cs c224) (cs c232)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))) (appendSafe (appendSafe (cs c264) (cs c272)) (appendSafe (cs c280) (cs c288)))) (appendSafe (appendSafe (appendSafe (cs c296) (cs c304)) (appendSafe (cs c312) (cs c320))) (appendSafe (appendSafe (cs c328) (cs c336)) (appendSafe (cs c344) (cs c352))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (cs c384))) (appendSafe (appendSafe (cs c392) (cs c400)) (appendSafe (cs c408) (cs c416)))) (appendSafe (appendSafe (appendSafe (cs c424) (cs c432)) (appendSafe (cs c440) (cs c448))) (appendSafe (appendSafe (cs c456) (cs c464)) (appendSafe (cs c472) (cs c480)))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk book p11u2d3 p11u2d4 481 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem c0 : R 0 8 (p64 [0x20c53015a8,0x14b154796f558a04,0xecd025629808d408,0x58aa3cb6298ae320,0x7d90601b5414a52,0xa8a5294fb5f6bed8,0xf785df4ce57f327e,0xafdbda46054048ed,0x884213c313c91090,0x22400f9042408427,0x924110421084846b,0x405c4279241105a7,0xd7a7db445edc497b,0x716dedc9b7b71b60,0x3c077b601c694487,0x86f8c4203a2109e1,0x89e4888c0364109e,0x4890279221204279,0x22208821094a7d64,0x1104a7bea7db445e,0xdca97b71a5edbf97,0xb71d5f7c077b6014,0x7334a829e7c1e5aa,0x854140660a8215a,0x2ead29f5c150d42,0x108211084210841e,0x7bcb83ed90331e24,0xbdd8b6f7602bdd8d,0xaf7603bdd00634a4,0x2108f4c8f6c847ba,0x43400a99ed91e499,0xed91e491ed908f6c,0x8423db310cf6c8fc,0x4cf6c8fc484211e2,0xbdbd69ee99edbf58,0x3e4218867b647e26,0x7b647e267b6fd5ec,0xe9eee9eee9eee9ee,0x923013792fc5e481,0x17e203de4bdd01af,0x25ee80b012f6de4b,0xf181efc5f88077e2,0xfc5f88057bafc5ed,0xbf17e2fc5f8bf17c,0x703deebdd006f6e1,0x5c1f7e2fc5edbf17,0xb6fc5edda9002f76,0x8bdd2476315053e,0xb6298a6298a6298f,0x9d4c5314cd315a53,0xebd294fad4a52b02,0xd117defa701d857d,0xf26df7c397def65f,0x7db11703194c63df,0x333c6650c67be663,0x18f7cccf1994330c,0xc7ca661986619465,0x198c631e7dd779f6,0x1df5c29b0efe5e7d,0xd379f305e7e51198]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0xa1a0020,0x2103421014f44024,0x694f2440d3d10695,0xad01706b5a7db205,0xfdc497f7025fdcd7,0x7f726dfdca97f701,0xdfdc971776294479,0xaa131465314a2298,0xc3020c5318602814,0x5298c84cd847bd42,0x983f9848384c184c,0x18031130210847a6,0x47b6423dd23cd340,0x1899ee91e499e691,0xe4924423db211ed9,0x1ed98867b647e267,0x9a4f10847a647a72,0x827ad3dd33db23f1,0x940f33cdc11ed91e,0x998867b647e2679a,0x478667b6fd5ece9e,0xebf1d3cbd3cb33db,0x7b65562108401234,0xa04a012042101d10,0x84213c9109e48842,0x13c92414f2c8013d,0x10034c251123e920,0x2f23f92405246d7f,0x701c804c61c4f0d0,0xf8c42786213c3121,0x4c79e2109e188481,0x11808c8213c31084,0xf0c8220842208825,0x29e9bf97db255e9b,0xe97a732de9c6d796,0xf65e98111b610842,0x78624088a0424109,0x213c91084f24822,0x84279221211083c,0xb108907ce4141e7c,0x1f6d117b7125edc5,0xb7b71bdedc6d7bb0,0x1ded80f1b0020000,0x2008000149085c02,0x4000040002100,0x2100020000004,0x25c7aa213c984,0x1d155cfa5cfe5d01,0x5c0b5e4bd97ba034,0x658428314f3d4279,0x2204382541e5a94c,0x5009250810629800,0x294a032a5314a83e,0xd83edd3e9845b840,0x5846d83d9800b16a]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x2008020,0x802110540804816,0xa09c2a0100401004,0x1087ae040240b52,0xb89c2c000040000,0x1080000088000020,0x304e7dae082e7d2e,0x802e80af0decbc58,0x63ce84210882a89,0x501fbb08421f1a25,0x476108e21e9be344,0x90e43cff03d9b307,0xdf4c1f80307e02c6,0x17b3096018a90b02,0x40842c088678ef7c,0x1c92821610f5c42c,0x8427862c088678e,0x4148426288074441,0x104c7be278affde2,0xd6578a0ee73d5178,0xb015e7c6778b25c7,0x249678f05c8478e4,0x618cf1c8678e4259,0xe3908f1de3839218,0xc678e43118f1c867,0x8e4310cf34862188,0xc0364319efccd7bf,0x475efcc17cf5ce72,0xc017bf265efc971f,0x26294479aa3280a6,0x294461850630ca12,0x84c62940dd9099b0,0x8f7aa6f07f309070,0x9830067092e24e21,0x84f0c4f24424088,0xa06e41090213c910,0x84f2482208421090,0x8841e58844110507,0x9f07db445edc497b,0x716dedc057b71b5e,0xec077b60d46bc842,0x11e991ed908f748e,0x34019988679a4792,0x49108f6c84711ed9,0x886219e693c4211c,0x47b727fbad3dd33d,0xb248cf3704711c62,0x188679a478667b6f,0xd5fbe9eebf1d3cbd,0x3cb33db33cd7b70a,0xc940d07bec541e5a,0x81042a0f2d466314,0x118d0630c0650ca,0x63df3014a501983e,0xd847bd3e984e584d,0x7840584c18497166]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x200,0x8070080510f54086,0x3cf3601400000a00,0x14408c000380002c,0x23000002a8000040,0x631efbc399af0e3d,0xbc97d2f0e00bc390,0x6f0c24bcf87237e6,0x3298f3d8f7ccc79e,0x633df3318c7be667,0x8cc330cc7ca6619e,0x3b0cc328ca04ea63,0x18c79f335e7c7b7d,0x6fa672d8579f20de,0x7c3979e11c6acc67,0xbea631ef9994f3d5,0x331efd0cc7d6663d,0xf330cf1def839619,0xefb18f2d8f9cccf1,0x9e3b0cf1d8651940,0x94cc6318f3eecbcf,0x7d302c22ce5802f3,0xe41bcf982f3e4b90,0x3998c33df3318f7c,0xcc63df3318f7ccc6,0x486018c3300232,0x8cc63011aa72aa66,0xaa66c1f4ab22aa41,0xaa60aa4b8ae18ca6,0x329e7aa663dfa18c,0xf9ccc7d6c651e799,0x8f3ccc331f399867,0x8ec3314a32810998,0xc631e7ccd79f3360,0x5be99cb005e7d257,0x9f305e7c971bb000,0x500c300000028,0x11900001e88000b,0x8c00000aa000010,0x4c7bef0e66bc38f,0x6fc5f4bc3802f0f2,0x6bc3c0ef3e018be8,0x100000080000f464,0x2150000200800042,0x802000220004,0x100008409024f45,0xf189c2f284e8aae7,0xd2e802e936e086fb,0xdecbcd80634c6341,0x4c7ca6673cf8ccc7,0xcb4319ef998a63e7,0x331e8f8cc330cc33,0xcd6198681a007ccc,0x63e5631f5ccd8171,0xedf5be99cb005f5c,0x477d7305f5c971c5]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0xc,0x86840633420298ad,0x298ad694faf4206b,0x4fb62abfb892fee0,0x4bfb812fee23bfb8,0xefee10bfb80e270,0x427244211e6908e7,0xa213c8e32a05f022,0x99e890cf35e891e9,0x908f3484711e2f01,0xd989c3138679af24,0x842388e83fb302f2,0x19edda2193c4711c,0x62188679a4786f36,0x1599e6be50a64786,0xe7ab07def0e0f2f9,0x448f0ccf35e6851,0x33cd2d1020004000,0x42000e085e00100,0x40000421f1800f46,0x4215a80000000110,0x10000971ea,0x8a82309cfa5c13dd,0x5d3cdc135f2bd9,0x79b00c6e80800008,0x29c10a80001000,0x2008000420000802,0x2200040100058,0x4204812e3d51385e,0x509d155cfa5d005d,0x1bdc12de4bd979b0,0xc691c135ce73825,0xbb0f0f03c1178ef1,0x5f9bc783f0cdce70,0x43761e1bc778af1d,0xf0ba07b9cf25cf74,0x16b9e3bf773e3c39,0xe3b9e3be173d5796,0xf35e9c2f822e7c6f,0x95f0e1f9907b14f3,0xd408715053186500,0x4c3418a619465281,0x39a133611ef4fa61,0x614ce120e13061,0x25c475867be6631e,0xf998c7be6631ef99,0x8a79ec0290c53cf6,0x30025198c602b54e,0x554cd547b83e954d,0x7548354c1549715e,0x3194c653cf54cc7b,0xf4319ef998c63df3,0x329e330cc331f299,0x8678ec3314a32814,0x998c631e7ccd79f1,0xedf5be99cb005e7d,0x2579f305e7c971b4]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x23c,0x7211e3c88c7d6633,0xc7219ef908f1c847,0x8ef1e1890c633c72,0x1ac463c7219e390c,0x4310cf1486218866,0x18cf7e9cbdfa72f7,0xe01be58d34be00bd,0xf8eaf7e6d8f899f2,0x98cf9ccc831f3998,0x6619e2e9f399867c,0xec7d6661998330cc,0xd31f3e98c6329cc4,0x581700e05c3fa5f1,0xae05c4781736e05c,0xdb197643420319ad,0x80a6299a56b4a7d,0x60d6840d69f6c457,0xf7125fdc097f7025,0xfdc477f701dfdc6d,0x7f701c5094c500d0,0x7cac8298a3334c10,0x14a63e78445843f7,0xf744e1026135e101,0x6100e101c4008483,0x8f154479a482950,0x7964541e58088531,0x4450980041823280,0x1014a6015483ed8,0x3edd42983f984058,0x3d98421805717e86,0xb4a61a02d2986269,0x82d134f4f4a5189a,0x295a7d7a53eb329,0xe2bed8aafee14bfb,0x7f2fee23bfb80efe,0xe10bfb0aafee038c,0xbfb86a0f2f4f761,0xa869eec34f9e015f,0x4f760f3f50360fec,0x2ac350d41f7e9f3c,0x1edbfb7df0817ad6,0xb4f775a7d6f474f7,0x74f4deec1dd3cb79,0x3ad6b5a7cfa7a7a7,0x97a797a7bafc74f2,0xdeec11d3cbd3dd7b,0xba796f9df0e9e5bd,0xd866594c66a0a7d6,0xc5314c539965694c,0x531f3a9cc42b4ad3,0xebd314a529f5a9ca,0x4294fadf6bff7def,0xa604c017df11df7b,0xd97df00df7bd9199]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x6314c628406518,0xc5314f3d8a79ec53,0x14663df129c06518,0xc3080a0080c02a22,0xaa2ba9f4c1fcaa02,0xa9ecaa01a9ec8b4c,0x18a1014c6081a029,0x8a6298c7ce25380c,0x7cea10140844583e,0x97f6fe6115e111e0,0xf66100e0f644b60c,0x7d6c829f5b150829,0xf5b20a7d608220c8,0x810808108401010,0x200d4097db2574fa,0x753c7511f4f67500,0xf4f645718c5414c5,0x314e6594c5314c7c,0xea7310ad3eb56b4c,0x53ebd214a7d6a53e,0xb5394fad4fae8fb6,0x22bef7d3025fcbef,0x7b2fbdecbef806fb,0xdec8d7b18a6298a6,0x94e0310c6284030,0x80c030406014fb54,0xfb54fa604bf95447,0x53d9540353d91170,0x2008005b0201643d,0x7020140598fac080,0x5800002c00500ca0,0x4678a00001,0x263c7631f2f,0x9f6f9f6f9f4c097f,0x3e88fe7b2fae018d,0xeb18a8298a7d6c53,0x14c78ea6298f9d4c,0x5619a6298ad29f5e,0x94a7d6a52b0a7db1,0x15f7be9812fe5f7c,0x37def65f7bd97de,0xf64614cf7ccc631e,0xf99867bec33c77bf,0xc54f7ccc7be6619,0xefb34f2d8f9ccc33,0xc7619e3b0cc531ef,0xa98c631e7c4579f0,0xe05859a5f8d5e7c,0x7579f36de7cdb1de]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x42109e189e488481,0x11441090213c9108,0x4f24822084210908,0x809e48844111c280,0x9e4c1e7c1f6bff7b,0x70a5edbf97b7015e,0xdc217bb01ded8651,0xbe318c66318f7ccc,0x33306918cc631ef9,0x98678f66198f9ccc,0x33c7660d26194663,0xe75518c6619679f1,0x15e7863816fa604b,0xf979f265e7c0379e,0xf64708c8358c6631,0x8f7ccc33286320c8,0x63cf6218f7d0f5cc,0x863cf33c7b42763c,0xf33c7c3f36198f9c,0xcc330cf1d8662946,0x6318c631efbdf79f,0x115e7861816fa604,0xbf979f015e7bd979,0xf00c8e14ae720176,0xfbd505720f45507,0x8eaf7215c1f7bd18,0x3dd541f7aa0ae415,0x2f81660f1d4ee3e,0x183cb7930541fdbf,0xb541f7bfb73fb7bb,0x3619a9f5c210841,0xe3c1d07df0796fbe,0x8c1f7bc383cb7df,0x460f2e0fbdf785f,0x83cb83cb7df0460f,0x2de3be13026318c0,0x1806418c13204c9,0x57d217678c057b30,0xdec854a98a1015c,0x5314c101500298a6,0x298c7ca25380ce08,0xa04222c1f4e9fcc,0x22bc237c1ecc201c,0x1ec8980000050080,0x581c000100000040,0x1000b600004a7d60,0x1c80008020140,0x720f2e1800040841,0xe4bff87efa5e4c01,0x79315de4c05792f6,0x5eec031bf53ef542,0x107dea82a0a83c75,0x7a0f2d4f3e0fee06,0xc0d83ef54150540b,0x83c753a0fbe06c15,0xd69edaa0fbf4ed3,0xef81b08421078f07,0x41e5c1e5c1f7bc38,0x3cb7df0460f2e0f2,0xdf7c1183cb83cb78,0xef860f2de3be1290]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x7f70d,0x41e5e9eec3500dfa,0x7bb0d3dd83cfd3f5,0x83cdd3f183fb0db0,0xd43507defedf7c1f,0x7e9fabfb7b7ad69e,0xee9eeeb4fade4e9e,0x5bd3d3e7d3d37bb0,0x775ad6b4f2f4f2f4,0xfd74f4f4f774f774,0xf75eec2fd3dd7bba,0x7cfa7b6f741a962b,0xfb86a0f2f4f761a7,0xa70797a869eec34f,0x261cd3dd83fb0d70,0x7f6f6e0f3750d41f,0x7bfb7df0e6b5a7ba,0xf7619eb4f775a7d6,0xf274f75eee9e9e9e,0x9eb5ad69e4e9e8e9,0xeebdd0d3ad3ddd3d,0xd7bb0bf4f75ee93c,0x848409d20ce2708,0x4270842412c423b8,0x2749f089c29084e1,0x848212847384e13,0x84f0c4e239e3c251,0x21cf5c42108cec11,0xd6886240844111c2,0x43a07a8847d728be,0x2419e2ca078a4464,0x2100400080001c,0x10b000210f540042,0x80000f44429200,0xe0a8200000,0x220000080c139f4b,0x833ba2bba00ba41b,0xcf7b2f16018d5038,0x20160001c00280,0x118080200003d100,0x141181c02008021,0x8f3cd80001c04380,0x40631efbc9902,0xfc5f4bc98aef262d,0xbc980af25ecbeb87,0x239c0e0008058000,0x7000008c04010000,0x1e880001181c0200,0x8020140718f3cd80,0x870000080c63,0xdf793155f8be9793,0x15de4bf979320de4,0xbd97d70e474c0800,0x80200000848020,0x800000108080200,0x80201203d1138580,0x220000084c13,0xa2ab9f4ba2bba00b,0xa23bd97b2f16018c,0x598c633e733f5332,0xc7ea679acb19983,0x48d6319fa998663f,0x533db619edb30691,0x8da33f563e733d37,0xeb075869598f97da,0x7a6f9d86660dcd19,0xede9e5e9e8b1f399,0xedbdb0cacc3f57c2,0x67a2f4df1b31826f]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0xc3,0x7a6f6de98c17b62f,0xc5e8bb172fd45bbd,0x37eaf65e9c077b71,0xded8b37b6fd5ed8,0x857eaf85edc0f7b6,0xf6c3dbdb0eafd5ed,0xc0f886fd612c197e,0xaf6dfabdb16afd5f,0xbdb81e155ed8070,0xdaf6435d0d7eb07e,0xf94a18c633cb33d,0xd3320c7ba679acb1,0x998348d63185999f,0xdbdb7eac3083660d,0xc31b467bac7ce67a,0x6f760eb0d2b31f2f,0x98663f533d361998,0x34b467bba797a7a2,0xc7ce67baf6c58b30,0xfd5f099e8bd3866c,0xc609d482bc8f3482,0xb48423d323db2194,0x2accf6c8678a4b12,0x6bd383a479a47b6,0xf6c5491e699f391f,0x8bdb00a67b6fd612,0x928f35ea9206908f,0x6c8fededbf5311f8,0x9bc481a424201ccc,0x4e48cf170621886f,0x129023f1840b870c,0xf0de195f9053bd31,0x4a479a41464211e9,0x91ed90ca33db23c9,0x33c523c923db7a70,0x748f348f6ded8a12,0x3cd83dd23db33db7,0xeaf6492211ed90c4,0x33db7e2678a4c109,0x23db33db23f1919,0xe2e0c433db23f133,0xc527a0fbc8fc60f3,0xe0f3ccf6ded96609,0xf13a26c4cbc912e2,0x55e4bf179224df88,0x9179223c46bdb793,0xddf888b7e2f55f8,0x8897e2fbdf88057b,0x6f6443bf181efc5f,0x88857e220df8bdb8,0x2afc5f8bf17defc4,0x38bdb83307dedbf1,0x7b6fc5f7c937de4f,0xc61026319f399fa9,0x99a660cc78e6731f,0xa99e69b16876633f,0x535986650cf6ccf6,0xecff4c67f667eac3,0x3b0c7caf158f9de2,0xc1533cd6198663c7,0x3398fd4cf4dfd99e,0xdbfb7defedf7b1fa,0xbfb7bac78ef1d8f9,0xccf6ded87f2a57f7,0xd41e5e9eec350d3,0xe7807dd3dd869e4c,0x39a81b07f61ee1a8,0x69f3c1edea0fbdfd,0xbc38735ad3d37bba,0xd3d17a3a796f275a,0xd3e7d3d3d6b4f0f5,0xcd69eee9e5bdd823,0xa7a3a7bba7baf4e3,0xe9e5be7863a7a2f,0x7619e9e4bc92b80f,0x2f35e9bcd862f4e0,0xebcd7ba1ddf3c137,0x9af9de6bdb886f35,0xed87579af7439be7,0x7b61c5fabcd7a6f4,0xdf3bd37c704df3c1,0xd8c2fd5e9be77a6f,0x9de9bdd7ba00deec,0x117baf9dfbbf723c]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x249e9c1d23cd,0x23cd7a70748f34cf,0x748f34d27cf0748f,0x34ce7cefdc8879af,0x5c8f35e6908f148f,0x348651a443388824,0x8847a64310c47926,0x711042408f34c444,0x8cf1706218867111,0x23c983cf870ce71,0x36bd386310e3ebc5,0x79b0c5e2bcb78b0c,0x5f2c3178afcdf2c3,0x18be3ade2bcd862f,0x14738d57cafcde2b,0xe57c2f15e98c178a,0xf2de9be57a624df3,0xbc57aef9de6be579,0xaf95e6bcb7a6045e,0x5bcb7caf85f09340,0xe979af4de6c317ba,0x34df38cf79af9dfb,0xbcd7aaf4e21bcd7b,0x62fdedbdd7b6f9de,0xd8917eaf85e6bd57,0xa6f4e0ebdd7a7075,0xf3bd37c704df3c31,0x82afd5eebe77a6f9,0xdf0bd37c6f75ed80,0xf7bb045eec337cef,0xddfb94a18c630e73,0x3dd341e5be7658cc,0xc1a86b18c2eccc33,0x1ee99edb0c23d983,0x70c6d19eeb1f399e,0x9bdd83ac34acc7cb,0xe6198fd4cf4d8666,0xd2d19eee9e5e9e8,0xb1f399eebdb1cacc,0x3f57c267a2f4df1b,0x31826fd0e353cd83,0xdd50e179b0c6037d,0xe9c1d53cd80dd7ba,0x36d4f360f65f3c1d,0x559e5c171b235d50,0x50d580d3541e5be7,0x80cd541e1aad0192,0xad0b954142ae0a11,0xbaf2a9084201de10,0xe720f3de1c210843,0xd0a42002c1880983,0xcf0df5e61c83c378,0x65d721a32949f9c8,0x67cac33710ede6bd,0x590c79485bcacf6e,0xd281f879b293dd94,0x13b49f1c137cf0c6,0xada56962567bb0c,0xe0ec5d7baf770fdd,0xe6bd51c590cb94a4,0xfce510e56193618f,0x2c3cd944395a06da,0x503f10ede6bd594a,0xd03619da503e09e2,0xabcd7ab695a5894,0xd940f7e2f75f3c4,0x383e35e42108f4c8,0xf6c8f4c8f6c8f34d,0xa34886711049108f,0x6de3988623f13388,0x823db23db23d323d,0x37f647b662224679,0xb833f523db33f523,0xdb339fabe1221edb,0xd533f523db33e723,0xf17b6314ce7eaf84,0x887a6f8dfd91f8bf,0xb7defee0699ce2d9]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x18c6340c47,0xce62188633e73188,0x621662188399901c,0x86319f298cfd4ccd,0x41e5b0867b6663e7,0x219ed998fd48679a,0x6210ccc1886211fd,0xbfb7f6fecc670ec1,0x8da519f2c0cf9cd0,0xd3dd3434f754679b,0x63e7541e5c15081,0xa1054150d2950d69,0x5061210787084210,0x801584203fe10af3,0x841e18ce18c633e,0x733f53334c7ea663,0xf533d363f533d333,0xf5330cc33db63f53,0x3db63f533db319fd,0x99fa99e2bc763f58,0x1706586619edb1fa,0x99edb1fa99edbfb3,0x3db7f6405fd8fd7f,0x701dfdd0d63f57eb,0x7c994843de990d2,0x108590847a647b64,0x328cf6c8f24cf6c8,0xf248f6c8f148f6c9,0x23db33db7eaf648,0xf6c847b64310cf6c,0x8fc4cf6c8fc48481,0x1ed99edbf583e621,0x9ed91f899ed91f8c,0x1f7c1f7c1f7c1f79,0x33908491e6908390,0x847a647b64368cf6,0xc86711e491edbd38,0x3a479a47b6f6c829,0x1e6bfb7ba47b667c,0xe47e2f6c3f99edbf,0x57c247b6f4e21908,0xf6c8f34c433e723f,0x133db221e9be3211,0xfd91ed9898919e2e,0xc4310ce221fd91f,0x8bfb80efee0699ed,0xbdb3037f70d41e5e,0x9eec350d3dd869f3,0xc081e9eec1e7ea06,0xc1fd90186a1a83ef,0xd3e77f6f6dfdbef8,0x3efd6b5a7bbad3eb,0x7a3a796f275ad6b4,0xf9f4f4f4f2f4f2f5,0xa7bba796f7608e9e,0xee9eebddd3dd7bb0,0xcc9b9fdc350797a7,0xbb0d3dd83cdd407f,0xe9eec34f261cd3dd,0x83fb1fb0d3db83db,0xd43507defedf7c39,0xad69e9e9e9bdd83b,0xa7bba7bbad3eb793,0xa7baf774f6f4f4f5,0xad6b4f274f474f9f,0x4f75ed835d3dd7bb,0x474f774f774f774,0xf45eec33d3dd7ba5,0xd2479af34841d641,0xd2430d91ae693e71,0xa2433888249e98cb,0x2106190c415a6209,0x7146254ce102f848,0x823d320fb79b0948,0x3e5ed8bf23cd33dd,0x7f63dc7a8f333e72,0xf17b63bcce7eaf8,0x483b5e6c2b211fd9,0x3c9888919e2e0c4,0x310ce221fd9009bf,0xb816fee8699ce32d]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x11f66a1ad08,0x8eea0f3d5a53eb62,0x950d31efa95a5134,0x4068c2069f6bff7f,0x70fdfdc3f7f6fe5f,0xdc057f701dfdc217,0xf701c5f60c52a0f3,0x550786a83cb0298a,0x5114202a0c6080a3,0x8405281bc1f6c23,0xdea14c1fcc202c08,0xdc210c07f8a3c344,0x2434206884d08042,0x69e9eb4c1109a100,0xda23c9d6b5a7d6fb,0x640bfb892fee2dbf,0xb936fec8cbfb80ef,0xee36bfb1fa2ecfee,0x1a83cbd3dd86a046,0xf4f761a7a70787a7,0xeb079ba7bb07f646,0x61a86a0fbf4f4dfd,0xbf1d3f583dbd6b4f,0x774f774fade9e9f3,0xbdd82ba7a7ad6b5a,0x7a7a793a7eba7a7a,0x7bba7bba7baf7608,0xe9e4e9eebddd3e77,0xbafdf4fd74f75eec,0x112d500000000140,0x28060000a0,0xf440002000a000,0xa08cc7be0000002,0x8427fe27d2222e2,0x9ae280a222a280ea,0x92e2ee0003800500,0xa71ea819479f104,0xa000005000a200,0xc00000e0000b08c0,0xa500020318f7,0xde1bed7871ede4be,0x978735de1c057864,0x4de7c971c5000000,0x3d1001004001c500,0x200f440013000,0x200803d106b4040,0x1e88002529e2abca,0x7d6a7db205f8c497,0xe316df8c9b7e2445,0xf8c077df1b47088a,0xbc3792f0de4c6178,0x6f25e1913796f0de,0x9c1f786f55e4bc37,0xe2445e1bc9786fbd,0xe7bd37c2f0e1abc9,0x792f2630bc97baf7,0x5e9be1792f8de4bc,0x97a6f25e9be1792f,0x55e5c11796f2619c,0x61796fdde5c2527e]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x10d1a0010006268,0x4026800313420694,0xd3d1d688f255a7d,0x60221f6bff7f7125,0xfdbf97f711dfdc07,0x7f701dfdc217f61e,0xc5ec842114014804,0x9114221232108478,0xa423d321a0a79e61,0x11e4984479200698,0x67fe6a82624a68b6,0x680afee039a10983,0xc8bb9090611e2a88,0xf34808708a83cb22,0x98c528800418c001,0x4a032c541f6c1f6e,0xaa0c22dc202c1ecc,0x236c03b8a6108423,0xcd23d321a06910c4,0x24886d188f24c421,0xc4448da311e4989,0xad017d3ebd3ed902,0xfd6a0bf58b6fd64d,0xc0780efd636bf50e,0xa33442298a60010e,0x11447a643314fad8,0x679aa0325a511800,0x294c53e7844584c7,0x7f744e116e101610,0x1e11b601cc55c487,0x86f8c422462109e1,0x89e4888c2084f244,0x813c91298fac4810,0x9e4888c208422088,0x253df53ed7fef6e1,0xbdb8d2f6e2dbdb8,0xeafbe03bdb0e2382,0x42418478aa23cd24,0x14a83cb22a0f2c04,0x46a0c528ca83cb54,0x1e18004858223aa0,0x405300aa41f6c1,0xf6c3f85307f3080b,0x7b3084302063610,0xd6b4c31211695a31,0x34c1695a3135ad3e,0xb7daffdfdc297f6f,0xe5fdc477f701dfdc,0x217f6405fdc07139]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x4910842084401080,0x2084421044792413,0x84c08cffcd084d1,0xa4d16cd1d6101cd0,0x1cc20c4708423cd2,0x4006908444108421,0x1e2908f4c86829e7,0x9844792233844792,0x248821008000802,0x23e033ff312f3429,0x33f9340580f01cd0,0x84c4246d08422882,0x79a21108f3484110,0x959084240c2119c2,0x2080200b4033ff34,0x29312d33f934057f,0x719cd084c41c5308,0x4211e691e990d034,0x886711049108f4c8,0xf4cc4311e499c441,0x9a23d3222462188,0xf24ce22344793a7d,0x7a7a2fb5ffbf5852,0xfd5fcbf588f01e03,0xbf5842fd4828f989,0xf0df18844ac4213,0xc313c9111841504f,0x244813c91284f244,0x8109e48882260421,0x284f24822094f7d4,0xfb5ffbdb842f6e34,0xbdb7f2f6e3abef80,0xef6c3f8f00008001,0x8020000704e1010,0x40100421eb81087,0xae040240e520b89c,0x2961f98100020000,0x840000040000203,0x4e7fee252e7d2e8,0x2e80af65ecbc580,0x63bc002000401000,0x28478a20210f5c0,0x40000a105802008,0x20080038270a400,0x4100020304e7f,0xee852e24ee7f2e80,0xb19e33bc58423404,0x2418478aa23cd241,0x4a83cb22a0f2c044,0x298c510020020c10,0x1400080a6015483e,0xd83edd3e983f9840,0x583d98421807d179]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x9,0xe1bc928a213c343e,0x3109e18982786247,0x9ea88450c4278622,0x188213c31304f0c4,0xf0c44110441104c6,0x3d37f2fb64abd384,0x2f4efdbd3996fade,0xcbd31263c4243c32,0x822113f1084f0c8c,0x20a827922409e489,0x4279224084f24441,0x1302109e4a84f248,0xa20b8a7bea7daffd,0xedc217b71a5edbf9,0x7b75d5f7c077b624,0x476c049108460844,0x1084111e4808411,0x84111e4904c2084,0xf44cffcd084d1a4c,0xfe4d1d6101cd01cc,0x23c4f00c7a22609f,0x5894613c3609e489,0x8a7d620338c613d3,0x31822300c3300d82,0x6330cc53ed53ed5,0x421d46953f954755,0x3d9508d186051e8c,0x9d00292003800500,0x67be005280050009,0x1400880e001401,0x8000028010000300,0x407874e5e1c95793,0x85e1c69786fe5e1,0xc757bf36c6e844ed,0xe19391089b884278,0x62792223082e09e4,0x894279224084f244,0x4113021094a7d641,0x104a7bea7daffded,0xc217b71a5ed9357b,0x71d5f7c077b622c7,0x3048786f8c422662,0x109e189e4888c20a,0x8279224284f24481,0x9e4888226042128,0x4f24822094f7d4fb,0x5ffbdb842f6e34bd,0xb7f2f6f04bef80ef,0x6c448e5890f0df18,0x844c44213c313c91,0x12041504f2448d09,0xe4890f25f1888226,0x1e98842d09e49044,0x169f3e9f6bff7b70,0x85edc3f7b6fe5edc,0x4780f01ded8851d7]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x842114413c31,0x104423cd21084610,0x4220882010441284,0xc619ff9a1498b499,0xfc9a02c2339a5498,0x5189d908423cd23d,0x321946910ce22092,0x211e990c4311e499,0xc44109023d322246,0x2188f24ce2220479,0x3079f0e3ed7fefd6,0x14bf57f2fd662bdd,0x80efd610bf51423c,0x42120422a621085e,0x109e1888c2005410,0x89d8040400021089,0x5884213c9109e488,0x8661672004f44021,0x8c47da483642ca4,0x8d247f248eaa7b24,0x13e3900401004010,0x87aa0420a0810090,0x38270a8800100021,0x40000e520b885c,0x7932740800100000,0x4200000400020294,0xe7dae2c6e7d2e7f2,0xe8eaf65ec90f13a3,0xc82786f249c89027,0x8687c62429e889e1,0x88a98842f09e1888,0xc2c2415048109e18,0x882260421284f0c8,0x22094f7d4f4e5495,0xf9b2f4e34bd37f2f,0x4e3abcb80ef4c4d8,0xfb210843d5415d44,0xb856dcf0caca1f1a,0x10f8d12e39e4a10f,0x450f8e48721e5bcb,0x2af3660fbe983efe,0x60fc7580f01c8689,0x917b009021084c00,0x8021004810844c44,0x4108821084f24427,0x9222418f2c8013d1,0x1188ffc908490fc8,0x5548fe491d5fdc07,0x2097180115310845,0xc44fc44613d20a8,0x226e211331284074,0x422a2229e2230a69,0x452c42508919044,0x129efa9f6bffb3b3,0x24a49479cf35633c,0x758cf19c858951d8]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x18c6,0x20040010c4100c62,0x19e9800431082011,0x403108f244670088,0x63ff6429645b649b,0x7f701d901d908582,0xcc55442109e189e4,0x8848111441204810,0x9e488427924111c2,0x1084242202792211,0x441404f260f3e0f,0xb5ffbdb852f6e2db,0xdb80af6e10bdd80e,0xf6c588e190846280,0x2908042108478a42,0x3d32198a79e6111e,0x488ce01280208402,0x20098033ff317,0x5342933f93405840,0x7342130af1832108,0x4628b8804f344001,0x1e8904403a401284,0x2118210940008026,0xcffccfa4c5ccd5,0x44d016101cd084c2,0xb45598c79ec6198c,0x6018c630b8998010,0xc3300d980cb020,0x6100001014fb5547,0x554c755cd4fe5526,0x5508542ac5408421,0x1e691e990ca34886,0x711049108f4c8621,0x88f24ce22084811e,0x99112310c4792671,0x11023c983cf871f6,0xbff7eb0a5fabf97e,0xb11deec077eb085f,0xa8a91e22108423cd,0x211e990ca01a4222,0x46708882108423c,0x5211e990cc53cf01,0xa4223c9119c223c9,0x100210880008020,0x284c619f698b79a1,0x499fc9a02c1ec9a0,0xd98538fc908423cd,0x23d321945b4d223c,0x33388f0c92211e99,0xc43488f0cce2608,0x4811e99112310ce2,0x20ce2220f2c8f260,0xf3e0f3cb5cd97eb0,0xa5fabf97eb015eec,0x77eb2a5fa8a5213]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x479b2,0x826423cd2408f34c,0xf34922108f348651,0xa44338862188f0cc,0x44188623c3311102,0x3c3841f3bf97db25,0x5f3c297cf6cdecbd,0x97cf085f38c11c52,0x108479a62f26910c,0xe220922188623c93,0x3888211e9e88f4c8,0x891b4f9cc4792671,0x1e4e88f274faf4f4,0x5f6bff7eb0a5fabf,0x97eb01e03c077eb0,0x85fa8bf1e0210843,0x1006910467008821,0x840080010804000,0x420098033ed347b3,0x42933f934477b2f6,0x4d084c2f44e8c681,0x2000c420806310,0xcf4c003108201140,0x3108f24467008f25,0x8ffd90a58fe5926d,0xfdc076407646d60b,0xb1562134a23cd811,0xe9921a2fa4868bd8,0x88528bcc0801001,0x808100021010210,0x3ec0439a7dafb63,0xde9f4e9fcea23e9e,0xcea10e85c8ca8240,0x24090000111120,0x4800000081100000,0x2420224000808110,0x407a327c7ad08ce7,0xa6f8f11570fa70fe,0x7111decbd9c1777e,0xa2dc674080200802,0x843d7020140208,0x87a6f8c080000800,0x1000008890000000,0x42a0000010400085,0x2609cfb5d255d0a5,0xcfe5d11fcf65e9c2,0x11aa108427862408,0x4f24448105212042,0x13c9208981084810,0xb42793a13c920898,0x169f5e9f6bff7b70,0xa5edbf97b7085edd,0xb780f01ded8b51a4]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x120024081,0xca80005000,0x28a12ac2,0x7da28f627d227f22,0x80a27b2231f019a2,0x6ae326e739f0b8c8,0xbb063de3bcd7ab04,0xde3c1d876e30ee71,0x77761edbc77b6f1d,0xd03dce7bae7eef1e,0x1bb9f1e1cf1dcf1d,0xcf75eebdd866e7c6,0xf9dfbb9f18ef0012,0x90240001e8824831,0x2011000949f98240,0x38002044786f34,0x38202242221e,0x6bd7000401004040,0xa187ff831b830b88,0xafc5ece210be719,0x63a4004800002800,0x4800018b0408003d,0x1000000000000000,0xa000055800e284fb,0x451ec5124460c501,0x44f645086032458c,0x1241890001204800,0x88804800000081,0x12400001c101127a,0xa223cd0004010040,0x7a327c62808cf371,0x157112706071015e,0xcbd9c1877ce31c6e,0x30617188338f183f,0x181c3c57caf170fc,0xf10671e7e3ec41f7,0x8afd621c1978b066,0x1afb0f170f170f17,0xf6f107dedbdd7b7,0x8826f163ffa11beb,0x877e8463b221084f,0xc48109e4888a20a,0x4240842792279222,0x8981084810a0279,0x227922809e49044c,0xa0f3e0fb5ffbdb8,0x52f6dfcbdb842f6f,0x30bdd80ef6c628e7,0x1084211401484001,0x2441109888044108,0x47a6423d321a1a79,0x66111e488ce111e4,0x900010802600cffc,0xd0a4c5fccfe4d11d,0xfdc07342130c31b3]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x6950629e7a,0xa06b5505298a5104,0x831820284052813,0xb00aa41f6c23de9f,0x4c200c202c1ecc21,0xcc0d589e1a55414f,0x3e0665505415072a,0xd0568bdaa0a829f5,0xc1da4421083cb842,0x108420e822107970,0x79f0e3cb7aafb5ff,0xc3f7d2f7600bdd80,0xaf75ecbdd806f74d,0x48f2108434e6940a,0x668020018c030bcb,0x182347a03ed7dafa,0x4d0bf980af66108d,0x90f35118a508cfa8,0x83d153145c58a2,0x7a202a8cd118c169,0x400080a502560154,0x844583e97f66760f,0xe61016101e148603,0x5c5d98463c56028c,0x631802118478a402,0xa84629e7918c6100,0x2518c063011b14fe,0x54fb54fb60fa5532,0xd4f6550854354580,0x848308f155033645,0x40cc8088d418a302,0x654507860017963,0x40528001014a042,0xc02a907db07db31d,0xf4c1fcc237c1ecc2,0x10c0698cd8112312,0x480003cd001121,0x9e680120480003d,0x1001127c6217a400,0x12101000080200,0x81c93d520846761f,0x4e0cbe1fce202c07,0x80f8326f9c688e60,0x240002527fa00195,0x1111204800900000,0x102200120024202,0x2400080222040e49,0xeac202339e6bd5c4,0x55c3e9c3f9c46f7b,0x2f670645f38cf1b7]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x2109,0xa00a420009221082,0x213f100882108f14,0x847a643414f3cc22,0x3c9119c223c92100,0x1004c019ff9a149,0x8db99fc9a37bfb80,0xe684261d23666058,0xc6300cc200463108,0x31086211e1988c7,0xf2c92ac852c99707,0xb2c7b2c8dac1ce21,0x21084f0c4f24424,0x88a79e470848109,0xe488427924110561,0x842422027922110,0x441404f260f3e0fb,0x5ffbdb852f6dfcbd,0xb80af6e36bdd80ef,0x6c728e7108421002,0x922308223eb10,0x8f448423c5211e9,0x90d053cf3088f244,0x6700882000200980,0x33ff342931b533f9,0x34057f701cd084c3,0x8c6a580a31802118,0x478a402a84629e79,0x18c6100a3198c056,0xc540953ed53ed854,0x154cb53d9542150e,0x11322120c23c5540,0xd9915035a02214c5,0x2880100106304052,0x8001014a052c02a9,0x7db08f7a7d307f3,0x8df07b3084301be,0x2dfa5400aa2a06cd,0x5002aca029440001,0x600000000aa0154,0x62ad07db08f7a7d3,0x7f3080b07b30363,0x1ba28869ccfaa0a,0xa40cdaa0a8495055,0xa062d5a2faa82a0a,0x4434f46108439082,0x390842108421c796,0xf5610e3c3883083c,0xf79af5df6c5587ef,0xa5eebf97bb015eeb,0xd97ba6bdee8db219]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x6320c531efa9e,0x7b15c629e1b25062,0x98f7d4f2d8a63eb5,0x3e765a1c641e5b14,0xc796ac438a52a945,0x2958559e5bff3ba7,0x6deec29796fe5e5c,0x99797085e58f31e8,0x9021084c100422,0x5600084012042100,0x521084f244279222,0x418f2c44c004f444,0x2018c47fe4842485,0x2439e47f248eafee,0x390788cc890f0df,0x18842109e189e488,0x8c26054109e48848,0x409e489427922408,0x4f2444113029084a,0x13c9208981594f7d,0x4f7df6bff7b7085e,0xdc297b6fe5edc757,0xdf01ded8ef203000,0x4210b42078020204,0x2020404018020052,0x109e18840114b108,0x4f244279222434f2,0xc8013d11000023ff,0x21d9242921cd23f9,0x24057f701c908470,0x84812042109e189e,0x488868c8f0e42120,0x4813c313c943d713,0xc943d71234f3f542,0x3cd13d1c3f313c37,0x86213c91104413d1,0x10b4279241490411,0x5a13d17daffded9,0xd77b70a5edbf97b7,0x1603c077b70849d,0xc6319fd8898208c,0x7ce2360c6218a49,0x467198f9cc631d5,0x318e9999a7f67458,0x431cf231e390c734,0xc2119872c8411886,0x3924509fd820390c,0x638e6318e2988e1f,0x631ad6318dc98db9,0x98684ceb31432e66,0x3c73398fd7c6c58c,0x698c5fccc3173618,0xaa96928ec78e6712,0xd24ec7cfe319fd98,0x9299d863e738717c,0xcf4d866198f1cce6,0x3f533d3383075fd9,0x817bfb7defec8bbf,0xb7ba6fe0399e9b1f,0x39bd83ac7eac7ce6,0xee0eb1fabc77c266,0x6404884200842300,0x6408c4208850c044,0x108f3486531ef984,0x47866111e188cfe4,0xd254d0a4c6e4d32d,0xecbd9342130eb171]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x2014030,0xb000005000008c,0x4004600000,0x500001018c787115,0xe1d537938e5e1c6b,0x7878ede1bd979f48,0x45c44e109c270842,0x708422139223a068,0x9c27084270842210,0x8e1204e138ce7cb0,0xc44e239e3bf7121c,0xf8c42139e599cf9d,0xfb888e120422088e,0x1235a23c993e3120,0xcf26440a00000802,0x80028200100400,0x840401004010,0x901e889c2c00000,0x10000084c139ffb9,0xf4ba2bba00ba23bd,0x97b2f16018c30802,0x10940008081081c1,0x2842109800084226,0x42608848d447fe4,0x85243c649ce4aaa4,0x80b08ce491e27442,0x108c00a420101221,0x210442a220110,0x423d32194c7be611,0x1e488ce111e48802,0x800cffccfe4d0a4c,0x754d32dfdc073421,0x30fb1992109a00a4,0x200092208853c402,0x208423d33434f2cc,0x223c9119c223c921,0x30842130067fe,0x685263a667f2680e,0xfee039a10987c8cc,0xb18c540027a22031,0x505180087210614d,0x1021c5298f7e1079,0x6c5418f2c4ac420f,0x2c001034ffdfd9e1,0xd429d1d1d3f9d499,0xd421d0f719f2298a,0x5300201090611e2a,0x88f4c90611e4b20f,0x3c0aa034a6304052,0x94f3c00528405294,0xf2d8a7ce05520ffe,0x77dfdbe983f9840,0x58407842180f51c8]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x160,0x4810858110cf7c94,0x1485843d71305810,0x9e18b02219e39282,0x9084c11099888220,0x98f7c4f15ffbc585,0x2f14f8ce77f2f173,0x2bcf8cef16478de8,0x4200800002000,0x40100400001080,0x80020080481c,0x1385800042509cff,0xdcfa5d005d15dd31,0x5e4bd979b00c5c40,0x8020080200844150,0x20120704e1490040,0x10040100421eb810,0x9038f44f789c296,0x1f98100000420000,0x220000084c139f6,0xb8f6b9f4ba00ba23,0xbd97b2f16018f9a1,0x84220aa25c3d6ec,0x3f343e344b8ec210,0xf450f4df1a24f45d,0xe7d7e3d33660fbe9,0x83f0060fc477b2f6,0x612c0315f1604810,0x858160867be4a0a4,0x2c21eb8982c0bc27,0x862c0b0433cd23c5,0x1484260884c44411,0x4c7ce278affde2c,0x2978a79e73bf978b,0x11e05c6778b23c74,0x80000000b0000000,0x7a2004800,0x7a226001a109ff89,0xf48a008a2b8a2389,0xec89ecbfb87225a0,0x401007a20402c87a,0xe040280b31f58100,0xb0016002c0020020,0x8c00001000,0x26319e7dbe7dbe,0x7d2f2600fa23f9ec,0xc1b8723382121027,0x9c2109c21090478,0xe223a42721f089c2,0x4084e10848210f19,0x1ce1384e33e51388,0xe78f1844873d7108,0x4e786624a2239e3c,0x61120422088e121c,0xf8dfdbfb23c99461,0x120cf4e479452251]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x110cbd342e471,0x10a909223d323db2,0x194623c933c523c9,0x23db73f7249edbfd,0x23db741f23a0f248,0xf6ccf6dfabf72489,0x223db218867b6fc4,0xcf1498248928708f,0x6ccf6dfa935248cf,0x17062188678a4f41,0xf7920f3e0fbccf6c,0xcf15edc152d71630,0x82c581784f0c58f4,0x151608f14cf7c8f1,0x452c3f31610f5c58,0x1204f245843d7120,0x9233c77be84c8f14,0x52c3f31085811044,0xc504213144276220,0x88263df13c57daf1,0x508bc58d281d00bc,0x580af3decbc591e5,0x1784178f3c3f415c,0x3c57be83de2e1f9f,0xb1e82b878b878b05,0x620e3d879ef2de99,0x39c3c5f3c5f3cf94,0xfe41b36612c6940a,0x7fe12c05822f6612,0xc1b1c5163082c481,0x858110cf7c94148,0x5843d71219416042,0xf0b02219e3928290,0x84c5109b88822098,0xf7c4f15ffbc5acaf,0x1504a033faf1602b,0xcf8cef16478e8910,0x3bd340a471101909,0x223d323db2194623,0xc933c523c923db74,0x1f23a0f248f6ccf6,0xdfabd92489223db2,0x18867b6fc4cf1498,0x248928720fbccf6d,0xfa935248c4310cf1,0x49e83ef241e7c1f7,0x99ed99e2bdb83250,0x5240304cffc9fec8,0xfeca510e56a5a4f8,0xf0f4e510dfecb393,0xfde3e394437eb10c,0xfdc7d944395a5688,0x703f12b4ad2c4b90,0xd64f0df7bf5b4431,0xb902008020080211,0x54080481c138524,0x10040100401087a,0xe040240e50fc89c2,0x961f980004000010,0x8000008800002130,0x4e7dae3eee7d2e80,0x2e98af3decbc5806,0x3ee84210882a8970,0xfabb0fcd0843e344,0xb8ec210f450f4df1,0xa24f45de79fe3e73,0x660fbe983f0060fc,0xc5822f6612c03169]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x471f182c0a000003,0xdf00100119e38100,0x40380401e8a1eb81,0xa01e8d20bb1e79,0xb00001e880007a2c,0x30000029e8800010,0x18c7bef3df6bf145,0xafc5f4bf1802fc60,0x2bf17b2f3e0191b1,0x9ef9ac67bf682e66,0x318f7ccc330cf1d4,0xf7f905ccc7be6619,0xefb0cc7ce661998a,0x19866294fad4c631,0x8c7bec7bef3e2abc,0xf80702e34c09802f,0x3e02bcf7b2f3d159,0x100401e88100e,0x21f1810c79e6402c,0xf7c00402823,0x3c70001c00014118,0x15c000020318,0xf7de4bed79e8a5e4,0xbe9793005e4c0579,0x2f65e7c391db33df,0x3594c63df331efd2,0xb994f7f905ccc7b,0xe6619e3bdf072c63,0xcb63e7330cf1d867,0x8ec3314a27a66318,0xc63df63df79f115e,0x7c2981689e73bf97,0x9f015e7c6779f06c,0x83812e001c000140,0x280e004c03d1001,0xe8801c02800b0016,0x38010000501e88,0xa7be0101e4bff7,0xe3085e4c69792fe5,0xe4e197931d5f7d63,0x1b61090e8842c084,0xf0c0240848109e48,0x88a2005210102101,0x2120004084f2440,0x4000c52252005c10,0x8021080213042213,0xb10000508881288f,0xb4888c91a4902488,0x6490160f64923c8a,0x8487442f09e18902,0x7862792222910905,0xc178581205813c91,0x1044c3d110bc2c41,0xe789e491e4bd3272,0x2c0902441e8c1e59,0x1e4bd37c62c10441,0x41e5890fcd97b71a,0x5edc097b685dedc0,0x57bb01dedca926e1,0x90e80421084a000,0x4240808000421084,0x2600021304221371,0x84c50884ac4a23f,0xf2565221b24e7221,0x524058467248f178]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x11,0xe291c4211e290cc8,0x1667864c19e2f218,0x91e2b9f0908f148a,0x23c533c57ca9848f,0x348f4d2fa5d23c57,0x9a96c8f14dc63e7a,0x25933e5262895c84,0x510c524864ab64a6,0x4c1886219e293cf1,0x528aa05914f3e919,0xc9e33c578a93ccf1,0x4b2689368ff5e6a3,0x9e22fa72889f908e,0x912df2c2582a86d0,0x4bfd90b4e1f1a728,0xedf2d01496f35e2,0xf0f196928f449291,0xde2f39ce3e579a91,0x781678f0d21f1f2c,0x25483407842a0000,0x840100421ea8100,0x1e888560000802,0x80000210000011,0x20080480f444e,0x149000080a1391fb,0x9f4ba00ba2bba02b,0xdd7b2f36018dd090,0xf0df18902476213c,0x3c084f2444610541,0x3c943d71604f250f,0x5c4813c943d71215,0x463eb23c979af545,0x810bc279222088f0,0xde888425088f25e9,0x94511044129f589f,0x6c957b68f5edc697,0xb73c5edc057def65,0xedc1b29f1091d884,0x2c0982111ef88401,0x84c200404084211,0x800110a1b0939c92,0x5490a488e497dc90,0x15519c923c518080,0x20080201203df138,0x5240100401004010,0x87ae040240e520b8,0x9c2961f980004000,0x108000008800002,0x1498273ed723773e,0x97401746f79ef65e,0x2c031de421084415,0x43d793df46aec3f3,0x421105512c3b0843,0xcf43d3282893cf77,0x9f1bcff233463095,0xf4c0980309637c11,0x7b3096018c28b024,0x84433df25052161,0xf5c42c090c16042,0x7862c088678e4a0a,0x421304427e223082,0xb31ef89e2bff78b0,0xa5e2a2f9cefe5e2c,0x6f79f19de2c8f1c7]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x1080000800,0xf4689d45414808,0x10000302160080,0x210f540844150201,0x203d1e44113852c3,0xf300000220000080,0xc13939b9f4b938ba,0xba02c0b7b2f160,0x18f811cf153891c4,0x78a4a488423c5219,0x943589833c5e11e2,0xb9f091c478ae7c24,0x729e191e299e2be5,0x4de479a478a478af,0x34f391e29b84a19e,0x2be533c578642288,0x62aa433dbb443260,0xc4310cf149e78b06,0x5502c8a79f47b24f,0x19e2bc5832678a5c,0xc2c21d41621604c1,0x60421604433c77be,0x9b494148427922c0,0x88678e4a0a421304,0x42a622088263df13,0xc5852f1535bc549b,0x39dfcbc580af3e33,0xbc591e3a82108021,0x980000481085813,0x422269108081084,0x21084a2004280844,0x2a22d11ff9273921,0x4912f92739202bfb,0x8ce491e2f02109e4,0x89027862229e591e,0x88ac2479ea884f0c,0x5011133884f0c501,0x3c313c31609079e4,0x78a2e1044141e589,0xe9bffcbefe5e9c29,0x7a6975e9ccb7bb82,0xde9c8f1f11604810,0x8867ce4a0a42c21e,0xb8982c0bc2786433,0xcd23c514842c3044,0x29e2231e3905663e,0x713c57fef1614bc5,0x4b739dfcbc58cf02,0xe33bc591e37e423c,0x723c7248c633c721,0xac47108f1cc633c7,0x219e3918f1f8fcc8,0x678e4329e799e690,0xd6238c4614d218cf,0x7dffbdf4caf7e14b,0xe74b3515fcbdf932,0xf7e478f302409024,0x900009004478e09,0x71f9801201812026,0x30024033df0001c0,0x48022380030040c3,0xffc429c48fc257cd,0x2fe711d5efdbb193]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x9423c7,0x23c7230c678e433c,0x7231e3a2141e4a19,0xe3f0fa928478ef1d,0x3690c633c72188e3,0x10cf148678f63118,0x5848633df53ef7e6,0xbdf53af9698d458,0x2f7e4cbdf91e41a,0x478a87d0691c478a,0xe3e64729e591e299,0xe2be580e478b44d6,0x491244911e2c9f99,0x246e31efd14e9ac4,0xc49eb908478a4310,0xcf15e199e2930f16,0xa908a218af90cf4,0xc98310c433c5279e,0x2c1553cf229e7d1e,0xc93c678af160a99e,0x2963000042008000,0xf4442b000040100,0x4000010800000880,0x10040240a3d1846,0x270ad882600080a1,0x3945b9f4ba00b94d,0xba02bdd7b2f36018,0xd62108449efa9576,0x1f9a10882a8961d8,0x421e7a1e995d449e,0x7c3777a11bcff289,0x50f095f4c0980309,0x5ecc117b3096018b,0x80100e01e88100e2,0x1f1810c79e6c0280,0xf7c00e204678,0xe000380070141180,0x701c57000e0382,0x31efb1efbc9532f,0x3d41bc97d2f2600b,0xc980af25ecbcf872,0x3f5ca729c52f47be,0xf1de8a75a3d1a3d1,0x52bc792f1d46f29c,0x3d74792f1f9c2da5,0x6f8f25e8a93522a1,0x540d317d339600c9,0xf933306018cd4a5c,0x51f2b3f393df94a5,0x6a59f9cb0f1d46da,0x567e72c4ad27bfcc,0x5a0ac034ff56e0ab,0xe9a5f0060ac7594f,0x36c565c9cdcff5ca,0x2dcff5ca2609a877,0x3fdc43379ea1541a,0x8178f08de2a7f7e7,0x56dce71e9761e2bc,0x778af1decba07b9c,0xf2dc5acabb9e3c07,0x740fc39e3b9e3c25,0x740f4fa9ede5bcd7,0x970453cbd9750d7c,0xb0953bd63c42529e]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x11cf155d91,0xe2c9fe91e2d13592,0x449124478b27e649,0x1b8ca1ac4c49eb99,0xe2e08f1511a11238,0x8f15c7dc8e53cb23,0xc533c57caf848423,0xc52188678af0ccf1,0x49878b06484510c5,0x94867b64c1886219,0xe293cf160ca9e791,0x4f3e8f649e33c578,0xb054cf14c1408020,0x80201203df13852,0x401004010040240e,0x515c89c2961f9800,0x400001080000088,0x1210a4c139f6b,0x955b9f4ba00b9ecb,0xcf7b2f16018df81e,0x882807a20a01e882,0x80e3d146a0e09e49,0x1dc0000007006203,0x80e0380b03945720,0xa09e191cf1d56800,0xe00440019c0080f,0x2666bdf56ef2554b,0xc97d2f2600bc9932,0xf7e0191001147c60,0xb028000014002880,0x5846020140700805,0x10f5c0863cf36000,0x3d100280b08c000,0x280a2a8005014101,0x9e63df786fb5e1ab,0x57e2fa5e1c017870,0x15e1bd979f0e4846,0xc0fedc4eb6a5a905,0xecf0de3f2d4b5159,0xd9efbc7e5b87be8f,0xde3d28f3e0bd3dc,0x85f47558aafa62fa,0x617c0185f26653c0,0x318604a4090240b0,0x280959f98242c11e,0x3800090012018009,0x240b0280959f982,0x42c11cf1d5680009,0x40000c010314e7,0x100f0a9f0fa5e4c0,0x1c4757bf36c7684e,0x1384e1384e723313,0x85813cf23c7261c4,0x73c783e2709c2709,0xc27395589c2c09e4,0xbcf552478e4c3c55,0x4e2109c210884238,0x4810842338447090,0x2110447090e54aa2,0x11e7c9ec890678b2,0x82a2912fb939b9fe,0xb91fb9feb91bc134,0x62e7fb8866f3d14b,0xc7846f15ebbf378f,0x7e2cb9ce3daec3c,0x578ef15e3be1740f,0x739e5b8b796373c7,0x7eee7c7873c773c7,0x7c2e7aaa8e1ebcb7,0x9af2e17aa1a1ee7c,0x6f95f0be1c3f3293]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x800,0x802008002c2149,0x100400021010,0x40000011000210f,0x5c08048167a304c4,0xe15bd09c001384a1,0x3a2ab9f4ba00b962,0xbadbbd97b2f36018,0xe7b9cff5ce73e176,0x3d12deabc7847e78,0xef8609b9ce7c2ec7,0x9e3bc578ef85cf5d,0xce786e2eae78efdd,0xcf5f0e78ee78ef85,0xcf55f0c3d796f35e,0x6c2f7e6e7aaf9618,0xe1f9904210ff5eaa,0x1087aa8421ebbd55,0x87c846879af5609a,0x1fea10f551ca03b7,0x9af55fba10841734,0x3db88684239c79af,0xe15f38f35eac258,0xc687cb0d78395295,0x2d684f27bf2b5ad0,0x9e4f7de3839b5a20,0xda09cb0f1e0ada45,0xc698b44b88b12df4,0xc19587026a8c4b93,0x306e908b30000420,0x800002000004010,0x400001080000080,0x20080481c138580,0x42509cffdcfa5d,0x5d15dd11de4bd9,0x79b00c5c44210840,0x1084a00840108428,0x1044700481004023,0xff23e92401245724,0x8323d9d439256911,0x61604810858110cf,0x7c941485843d710b,0x260b0213c316044,0x33c7250521098221,0x2b11044131ef89e2,0xbff78b0a5e2ac19c,0xefe5e2c0579f19de,0x2c8f1cc23c72138f,0x1d5f91e391e3bc74,0xda4318cf1c862388,0xf448f1c8f1c8c319,0xe390cf1c8c78e895,0x992c678f43f24a1,0x88679a433c7b188c,0x2ce4319efd1d7bea,0xf5efcc17cf4c6a2c,0x17bf265efc8f258]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0xa8210,0xa4212d5222421084,0x4211c24084e108d2,0x111c240858213047,0x90a211c25a6e59e,0xf1e2abc77d2f1e00,0xbc77b2f65ecbe580,0x6f1d648d80842108,0x4e128821096a8840,0x84000802101820,0xb847da48f647d24,0x802488e47b2a8724,0x58e24c0e000002d3,0x100b0240e09800,0x1007a20901e8898,0x1e881007a2046,0x9e8800803d10480f,0x444a53eb5794fad5,0xe7db205f8be97e31,0x6df8c9b7e2b45f8b,0xd97df0e481d0f550,0x842167a25c761089,0x3d1761087a287a6f,0x8d127a2ef3ebf4cd,0x8ab07df4c1f80307,0xe23acd597096018a,0x7ba18b9ce72c9761,0x63bc778af5df9bc7,0x84b08dcec3c578ef,0x15e3be1740f739f7,0xb9fa97773c783ee8,0x1f879af1de6bc77c,0x2e856fbde6bef857,0xd631ba07be57c2f,0x8480400001004010,0x400002200040008,0x200010b800000f2,0x482c010040280411,0xe98b0000852d09cf,0xfdd0a5cfe5d15dd1,0x1e03c077b7084680,0x40008401004001,0xc138004010040108,0x7aa0421eb8100901,0xe889c2c010000042,0x20000109827,0x3ff745773e974017,0x4477b2f65e2c031b,0xa000004200802000,0xa080040100000021,0x100421eb81087ae,0x402407a2270b004,0x200001098273,0xff73e97457740174,0x9b7b2f65e2c031b0]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x1084211e9,0x90cc338883388821,0xc43388f24ce2608,0x4510cf4c8833d322,0xc43388f24ce2794,0xfac8f254fad4fadf,0x6c557eb0a5fabf97,0xeb11df7bd97eb06d,0xfaae71f74210842d,0xf44ace42112b39e4,0xa10f450f4d12a39e,0x4beb7d6fb64ac1f7,0xd307dfcc1f88f0ad,0xecae55c627e00010,0x80016b8800001004,0x2100080008002,0x80480b844e1600,0x90852509cffdcfa,0x5d005d15dcf65ecb,0xd979b00c5cc0843d,0x702014020887a6b7,0xc080000840002900,0x40002100080008,0xf3400048429404e8,0x12e92ae7d2e9e2e7,0xb2f65ecbd3806312,0x1c0201602db0,0x2000004010000,0xb400000f47400200,0x80500f4745ef5800,0x5ad69f6bff7e2fa,0x5f8c017e315df8c4,0x77e2f660dc391b16,0x518a8296cb14c532,0xca732ca6298a63e7,0x539885315ad17d66,0x8bde90a5294fad4e,0x5214a7d7453eb53d,0x17d6f8df6c557def,0xa604bf97df11df7b,0xd97df00df7add1f8,0x100500000,0xb5c0000000000,0x2301827da28f627,0xd2280228ae288e27,0xb2a87222e0401005,0xb604316c8100b000,0xb5c00b484b540000,0x1211800b0005e40,0x584c78ec63e7f3,0xedf3edf3e9813007,0xcf67cf660dc39191]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x100b,0x2800500200,0x10040380402887ae,0x431e79b00001e88,0xb08c000280500,0x1018c7bef0e22b,0xc38aefc5f4bc38d6,0xf0e02bc37b2f3e1c,0x8ea09c2708484084,0xe1384212096111d2,0x139cf844e13c3138,0xcf944e239e3bf713,0x9c2708424108f148,0xe708421184475a0f,0x8902110447090e81,0xea211f8ca0389067,0x8b281e2910a0100b,0x58140000200,0x10040380402887ae,0x40280a31f59b00b,0xf440005846000,0x500001018c786f,0xfde1c577e2fa5e1c,0x1787015e1bd9817,0xe47740040008050,0xc7d600580005814,0x10011816003800,0x2c2300000280000,0x80c63e5787115e1c,0x57792fa5e1c6b787,0x15e1bd97d748468,0x80000802008002,0xc214900001004010,0x420200800000,0x22000421eb810090,0x2dc7e6270ade84e0,0x9c0509d155cfa5,0xd005cba5d015e5bd,0x979b00c761ce7c2f,0xf5ce73e173e1c79e,0xabc7846e78ef8609,0xb9fbbb1e856f1de2,0x9e778ef861bb9cf0,0xdc5fdcf1e0fc2796,0x6e7af8786f1de6bc,0x77c2e7aaf861ebef,0x79af3615bf37b2e7,0xaaf9612bf38c787e,0x64ba000000000000,0x1420000005,0x4603051144fa451,0x5c51ac515c511c4f,0x6550e441c0002016,0xb8400a004002,0x8000007a22301e,0x881004010c7d66c0,0x7a20d00007a22,0x6318f7df6c457e2f,0xa5f8c577e31adf8c,0x477e2f6605c391d2]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x4e13c512f9,0x1384f3dd0c44e53c,0xb63c523cf7970444,0xbdc42109e7bcb5ea,0x213f1796465a8479,0xef0c4212c71084f7,0xc8c2784f444210a0,0x63c447862e084411,0x3c2a294f3c9e79f1,0x2c5c57bc49284210,0xff5fea1fea1088c3,0x65e2878eff621a10,0x8458c6c9d09dcf5d,0x8421eaca4fcdd16,0x5cf5d08b49e3b9fb,0xbdd7a6e826ec413c,0xcb281c531401018,0xc53040800c5c00a6,0x298c7caa631f2894,0xe031020280a02910,0x8ab0a6fa80305db0,0x90707b3080705e62,0xdc003d100280e000,0xa08141090000002,0x920c4808200000a0,0x8141090e00040100,0x40109e8b9f1bc95e,0x2f1e00bc95d6f264,0x1bc97b2f2601bc75,0xde38027717788421,0x384e138421108891,0x1d6139c270842210,0x8e12042108cec187,0x111c2409c270b027,0xd6478e478a473c77,0xc2243a078844111c,0x24408478727aa241,0x9d21f9739cf85d8f,0x42b78ebadcf1e09b,0x9ebb9cf85feb9f0b,0xb1e82af1de2c1578,0xf09dcf5dce786e7c,0xe615cf1dfbc27c39,0xe3b9e3b9f7bcd79a,0xe7aaf970fcc7485e,0x73e11384f244e179,0xcf844e52ed1389e7,0x8efdc5673d717bd0,0xac4210bc2179c411,0x3c2b084f4502f084,0x2c1184f484210a06,0xc44787210882278,0x5452a0593cf16258,0xa8a79e2a11591e3b,0xc35d642108f1c842,0x19d833c723884b58,0x8f1c84218c678e47,0x19e3d08421198f18,0x1219e391c678f421,0xc433c7238cf1c8e,0x818cf1c8fc5e3c1f,0x33cb2398f949833c,0x778f07c98c3f3247]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x2400,0x12000009010220,0x900144089e000,0x4808348000024,0x4080a209c678b89,0x387d3880389e6fc,0x586e18abe580630c,0xc4d88bc3792f0de4,0xb0f786f2608bc309,0x2f2de7bd393ef0e5,0x3bf1786fc566bf17,0xe2c35e1c3b7def3d,0xe9c9f7e3065e4bc9,0x793185e4be37bb18,0x5e4bd38c2f25f1bc,0x981ef25f1bd3796f,0x4e0fbc97c6f2e08b,0xcb822f2e08bcb822,0x580c2d84bd57c6f5,0x5f1b077ab1060bb0,0x594f03deac0f5970,0x3e1ac3b6070edf1b,0xe3867175f1c1d7c7,0x4e20c1f7c704608,0x8bb09ce1384e13b8,0xbec541704bdc8f1c,0x88a11cf0c4e109c2,0x109e2908f148e78e,0xf84481384e743113,0x9cb244e1604f25e7,0xca723c7261e2c192,0x39e3be1121d03c42,0x108ce111c2408441,0x11c242884f49eb89,0x6748a178bbddc86,0x34e5218f290c5e1c,0x5f73d5e3980f17fd,0x3945fbca44b7e6f0,0xe11b9eaf29c73e73,0x27478eee739c787c,0xe71e1c4173e37caf,0x85f08d989c2139c2,0x708422111223ac21,0x9c2709c21088423,0x8481084233844759,0xfb8902709c2c09f5,0x91e393cf160a91cf,0x1df0890e7c621104,0x470910211e4c9f18,0x9067487e44e74311,0x384e74311384f2c4,0xe339f3c1d1388e78,0xf0744e109ce13a50,0x4c4211088911d810,0x9c2708422108e120,0x42108ce7caf84447,0x90e7aa211044709,0x10211e1c9ea89067,0x48891cbedce7413c,0x3cf5eaf1de2bd77e,0x6f1e18c15739cb25,0xd878af1de2bc77c2,0xea1ae73cb73e7322,0xe78efddcf8f0f2de,0x3bcd7aaf1df0b9ea,0xbcb79af2e17c4187,0xae7c6f95f0be1222]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x84415,0x200840000000429,0x100401087ae0402,0x40a09c2c00004000,0x150400000440000,0x10a4c13a2aba1fba,0x34ba00ba37bcf7b2,0xf16018d780000000,0xf140002000b00120,0x282000000028000,0x28c0001400169800,0x400140024005046,0x63df000000000003,0x42109f689f48995,0x8a008a79899389ec,0xaa1c8f801e8801c0,0x14e0240471ea88,0x8f1400a01e28000a,0x240a08980000007,0x83700000240408,0xaa10ce279e4be97,0xcaca5e4c6b7933cd,0xe4b25792f65f2c39,0x1e303c500000402c,0x90282600005a600,0x2014048141300007,0x80700887000402,0x8090382529e7abca,0x786af3c990331df4,0xbc98b6f2637bc964,0x6f25ecbcb8723c6c,0x9d92bc3792f0de4b,0x23786f261abc3092,0xf2de7bd383ef0e0b,0xbf1786fc568bf17e,0x3185e1c3b7def3de,0x9be17e3065e4bc97,0x93185e4be37bb185,0xe4bd38c2f25f1bc9,0x81ef25f1bd3796f4,0xdf0bc97aaf2e08bc,0xb822f25f1be37970,0xbde5c252e1021004,0x1004218b8100902,0x8270900400080001,0x410b00401087ae04,0x216781009039482e,0x270a588260000044,0x1018274cd73e,0x9732174017483626,0xc2de2c031f843e34,0x21eaa254896ec44b,0x4218fa18ea2544ea,0xec4274238879af55,0x124390f3fcfddf4b,0x1b632fde00bf7906,0xc4584c318062fe86,0x2e8422547610842c,0xf44a8ec211c43cd7,0xaa8971de79fe7ef1,0x5698be97ef005fbd,0x2561ec1e18c0313d]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x2cbc6d684767a3,0x68474b423a59fec2,0x37a708e15dacf45e,0x3d0cbda96f339786,0xf45e8d2d4b3d3792,0xcdde8bd1a3d16530,0x8d8cbc966af27d05,0x5e4c23f45979308c,0x7d01c00280a00141,0x2821228003d193f,0x305014002d484620,0x5a42121d05400000,0x5201040008081090,0x20084f15cc5de1be,0x9786ccde3c017874,0x95e1bd978700de3a,0xfb1fe10842100021,0x840100401704210,0xa04111c017040100,0x5c245523e9240124,0x57248323d9d43922,0xf913400842108140,0x28021084f7d8200a,0x821096a884600802,0xe00401018200a847,0xda47d24662480249,0x647b2a87245ee2c,0x62a0842929921084,0xb544213df2309e10,0x842140ca888f0c42,0x1115220a8a53cf23,0x84f3de5c8198f54e,0x4c5b7976ade5bd9,0x7970e5e5af51a902,0x80200802110540,0x80481c1385240100,0x40100401087ae040,0x240e520b89c2961f,0x9800040000108000,0x88000020304e7d,0xae65ee7d2e802e80,0xaf3decbc58063ee8,0x4210882a89715fbb,0xfcd0843e344b8ec,0x210f450f4df1a248,0x721e7f95dcd983ef,0xa60fc0183f01608b,0xd984b00c58c08020,0x2000050541480,0x8001000028216000,0x4010000382a0a400,0x4400001018276,0x3773e9732d740174,0x579ef65e2c0318a]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0xa0100b00020,0x401005b60000,0x4a00380072000201,0x60501c8199860001,0x210792ffe1fbe97,0x93005e4c577931bd,0xe4bd98370e46a994,0x6294a62996539965,0x314b658a6298f7d4,0xe62150542066d903,0x3304294a5514e551,0x4a79f453cf571e7b,0xd57971561fbe9812,0xfe5e5d25796f65e5,0xc03796d1c7b00000,0x10a00000a000b5c0,0x504c0024004000,0x5812009e1b00010,0x14a7d6f2622cc7aa,0x6f2635bc98aef26d,0x5bc97b306e908c19,0x1e192d62588f1c8f,0x1de4b3323c323d12,0x331339e199e3f896,0x211e39084e18dc33,0xc723b8cb4cf1fc42,0x108cc10cf1c8e33c,0x7a42323884310cf1,0xc8e33c7239e3c318,0x18cf1c8cade3b213,0x3cbb4112398f96d0,0x949833c778f07c98,0xc3f32d303d1001e8,0x800014804101e880,0x7a2203d11090f4,0x40f46504c0003d11,0x1e8c842439ea800,0x20080200854731f7,0x8f005f8be97e2d0d,0xf8ccb7e36d5f8c03,0x78ec047e81c00014,0x102821228003d194,0x13002d4846205a42,0x121d05400a000290,0x820028205042408,0x213c5731d786fa5,0xe1b4178f005e1bd9,0x786f65e1c0378ebf,0xc78000b0000b0040,0x10acf253a8280058,0x205842b58007a20,0xb52118040958427a,0x2f262080027a2020,0x840103cd17cfa7cc,0xfdedc01f499f4037,0xb6bf47104f244278,0x62109e1904f0c847,0x3c323c37a717c561,0x3f178ed0c4f0de4b,0x4113c313d1179e1b,0x3f2505e786fcc942,0x39e3a71108422604,0x6211e3c99e8a8211,0x44111e18b8f0d9d,0x904423e578ec6c8f,0xecf645c23c3b431,0x170cf1f8fdc5c2d6]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x35b69ef3da5bc,0xb796d1de7bcb79ef,0x2de7c177970c5e7c,0x175e702df7add79e,0xf2de7bef79e8ade5,0xbe181703de5beb79,0x6f75ee9af7d6f760,0x3bdd7c6f2de5bcb7,0x96f2df0bcb7aaf2d,0xe5c11822f2e12c11,0x796f8de5c2f85e55,0x4000014000160004,0x80014000280,0x2000a000b6c0000,0x282829e78000000d,0x2884ffc4fa44d645,0x4515c50144f660,0xdc3918d6314a6028,0x314000954032ca,0x630cc7be20310a82,0x9e7b14b658a331ef,0xa8cc7be2538cc7be,0x69cd280406018062,0x14fb54fa54d5e04b,0xf9548353d9540353,0x5b1ec1384873fd13,0x591385e73e11394d,0x5c4e279e6b551784,0x843d513491205e78,0x70ac5e179e191988,0xa84f384810bc210b,0x87ae46509e70842,0x11a1111e1c9ea8ac,0x211044f0a9e82ea5,0x40b279e2c4b1514d,0x4e8d445428c07000,0xa0000a0816a41713,0x114001e88280002c,0x20584c7be0000023,0x3e08400010040102,0x9412b8f3deabc37d,0x2f0da6c097f2f0e4,0x1bc37b2f0e01bcb6,0x9e3b6843d57fa842,0x1eaa38d350f35eac,0x134461421eaa1087,0xaef5561f2889de6b,0xd57ee842106750f6,0xe21a108e71e6bc38,0x57ce04579af5612c,0x3d43ef86bc1d5529,0x8a0080a629820420,0x5314c5318f944a7,0x19c101405014884,0x5583e9d3f9845784,0x8383d98403834b14,0x4000005000005000,0x518000000a000b5,0xc0030000008cc144,0x513e91349146b145,0x7140513d95521130]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x739,0xfebe173b1e856f1d,0x99b9e3be1826e7fa,0xe73e173e1c79eabc,0x778a8bde3be18b2e,0x73c371b773c77ef0,0x9e42b9ebe1e1bc77,0x3c77c2e7aaf861eb,0xef79af3617bf3a1e,0xe7aaf95b2bf36c78,0x7e64ae000100b000,0xa0040020080000b,0x8400050460700802,0x1663cf360000701,0x20318f7de4c,0x4598efa5e4c57793,0x1ade4c6f792f65f5,0xc391b542108959c8,0x4210b7d12b39e4a1,0x1c43cd44a8e43cf7,0x9efde4ac3f7d2fdd,0xfcbf78df0bdecc1d,0x6c2266e73fd739cf,0x85d8f3c773c77c2e,0x7aee7fae73e1763d,0x55eabc778b0d5e3,0xbe18b2e73c371b57,0x3c77eee7af873c77,0x3c77c2e7aaf861eb,0xef79af3617bf373d,0x57cb0970fcc84c00,0x280402c0e00001,0x200803d1000,0x25001c003900010,0xb0280e40d6c3000,0x81083c97fefc5f4,0xbc9802f262bbc98d,0xef25ecc1b8723730,0x529900080a669420,0x42100438a6299083,0x1f2c20f2c0ce0810,0x84010e6a2abfb7d3,0xa7f3a8afa907a7b3,0xa873a6be2c8ca314,0xa53cf6298a6594e6,0x594c53eb6298a63d,0xf539885415081b36,0x40d6c10a52954539,0x54529e7d14f3d5c7,0x9ef55e5c557defa6,0x4bf9797495e5bd9,0x79700de5b5d20164,0xb63cf835f53cb53,0xcf796d758f3d4f2d,0x9679f05d4f3de5c3,0x163cf6294a79ec53,0xcf79aa6594f3d965,0x314fad8a63df531e,0xfabcc7a2a62a1036,0x2c84078714a5295e,0x5514a79ef3c23a9e,0x7bcfb36ae2bde27c]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x1,0x6000001000040000,0x50c002000a0000a,0xb840000282219,0xe280000304030a22,0x89f489ba8a2b8a35,0x8a0289ecb21c8c5b,0x7379af4de6bd383a,0xf35e5bcf7cf075e6,0xbd57cf0c5e6bd57a,0x6f35edae779af2de,0xdbe783af6e49bf57,0xc2f360cbd37a6f2d,0xe9be783af4df1be7,0x862f4df1bf57a6f9,0xe09bd37c6f9df0bd,0x37aaf2e08bdb822f,0x2e08bcb822f9dfbb,0xf72cb6e2f35e9bcd,0x7a7075e6bcb79ef9,0xe0ebcd7aaf9e0ebc,0xd7aaf4de6bdb5caf,0x35e5bdb7cf075edc,0x937eb045e6c2b7a6,0xf4de5bd37cf075e9,0xbe37cf075e9be37e,0xaf4df3c137a6f8df,0x3bf77a6f8de5c117,0x97045e5c11797044,0xaa9b7bd57c6f55f1,0xb617ab1060bc1d7a,0xaf8deac0f5c6f562,0xc178230adf1be38,0x66f8e0ebe3886f8d,0xfbbe382304458084,0x2118233802350042,0x104223df10898210,0x8f14847a643198f7,0xc467088f24467088,0xf248020040101826,0x30d254d0a4cdb4cf,0xe4d20d4f64d06ccd,0xcc74008401000200,0x584e0010002000,0x58427be0401087a,0xe04216f810090256,0x84e270b8f264e800,0x10000080c63a4a,0xb9f4b9b5b9fcba02,0xf9ecb716de3aa0a3,0xd193a0902927e609,0x2967e60931ef828,0xa000005240a0046,0x1c0028060000b,0x280100006004078,0x74bde1c9579300de,0x1be97873c5e1c757,0x9f36c77c4e73e113,0x84e73e11384f0c4e,0x339b6b6b1388e78e,0xda4424204e709c21,0x90478e2239c2409,0xc27084241088e48e,0x70842118dc888e78,0xef84481088223848,0x73d50ba423c393d9,0x120cf364d9c52256]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x39c,0xf85f0b9ce7c2fddc,0x2e3d0ade3b3773c7,0x7c304dcfddce7c2f,0xddc1e3d0ade3bc54,0x8af1df0c37745973,0xc371c173c77ef09e,0x42b9ebbc37c2e7ca,0xf85cfbde6bcd85ef,0xce87b9eabe584afc,0xe31e1f99344a4fcd,0xf9ca527e72b33595,0x9f9c23c3c584b282,0x7293f395a890f0f8,0x60ae290965237f2b,0x41d7af1de4f5df2c,0xad2b3f393d57e743,0xf127e6f0dc0bd56f,0xb27aafbf83f46363,0x6319f2998a7decb,0x7a0a9a4c7caf258f,0x1de8c59338d8319f,0x299867cacb19e2be,0x5482c7caf158f1cc,0xf15f2ac131a0661b,0xd3498f9fd064cf15,0x86ecce619963498f,0x94cf35f2c2563c73,0x39f2be183ef33cd8,0x3ef786e04cf360fb,0xccf358f96cfccc0d,0xe2bc579af35e6b65,0x78af95a9be584af1,0x5ebbe583ef15ebbc,0xd78af3612bc57caf,0x15f2bf378b06612d,0x17caf85e2c1984a,0xf35e2bef7a6f9e0e,0xbc581ef9e0ebc57c,0x6f95e6be57e6f35e,0xabe57c2f35eac258,0x7afbc2fbcd0a2fbe,0x8bcd8565c3293f3,0x7e72949f9cad486b,0x67e6f8f10de52827,0x293f395a90d70f86,0xae1e2a4194b92b4,0x437af2ce4f5dbfca,0xd2b3f393d57e718f,0x127e7c86af55bec9,0xeabef79a3e8f5deb,0xb776cef55b1bd77e,0x6d4612bd77ab03de,0xac637aefce1dbe18,0x33405eabd786a796,0xec0f7e6f55f0bd5,0x8c6dedbc8bb02c00,0x14902c01180000,0x160481603000002,0xc0902c0100005001,0x60485833c5103cff,0xfd00fcfa5e4c01f6,0x19f47579736c6044,0x24484e709c2109a4,0x92c223b024084e13,0x90ff44e10848211e,0x691ce108423088eb,0x3f71204e13858137,0x523c723c5239e3bf,0x7121cf5c422088e1,0x21cf8e0423c993d9,0x120cf364ddc5223a]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x30e971,0x8c44b7afe787e82b,0x878af962fbc582b0,0xd7184aee8f1e82b8,0x817878ae2df9c63f,0x42fc7a0ae1e2e249,0xbc582b0c7d87d6f2,0x5e9c61827177104d,0xe2f9e2c15f42382b,0x1f5f5ca784736fd0,0x8c9704e70a42709c,0x2109f891e3888e12,0x4873fd1484e1084,0xfc4844aa473c77c2,0x24090e7fa2739ce8,0x9ce742270b02792f,0xc63091e391e4bdb8,0xc22439ea89024090,0x2718e58a42110447,0x90e7aefec84f090,0x638a29143a1febfd,0x43fd421103eccf51,0x8721fea10881f292,0x537459921febfd73,0xe87fa87ae87c703e,0x2eca13c9f1c438ba,0xe7c6e761ea112439,0xff606c9ce73761d,0x343d77ae8421ebbd,0x5a1b2b43b733b421,0xeaa10f5deabd995a,0x1dbb09450f550f8d,0xccb9743d77ab18e4,0xfced04e1dc7d73e1,0xc4138331f50ff514,0x41c9451eba1e2bd7,0x440bf10891e2bc52,0x108f1486640b349e,0x1c31220cee3f7220,0x8f348478a4311e29,0xa44c3c549e67130f,0x163391e691e9bcd7,0x2a478af35c991e29,0x9f2b1f3c0b8be693,0xe57e64c3c57164c3,0xc583242288638e44,0x18e2910621a44419,0xc443c57aea8164f2,0xa0593c5ec87aef5d,0x843d744ad0edd0c,0x5087aa843d744ad0,0xedd849e87aa87c6e,0x45c7a1ebbd571a87,0xaf27e768270ee3ee,0x209b8b8fa84510e2,0x5124390f5e05f874,0xc847609623c723c7,0x2108f6cde219e3e0,0xcf1c8e249d09c962,0x3c72108f6cc64926,0x78ef1ccf1de3c592,0x38922489223c761c,0x32588e93fd210c43,0x3c7239e3bf733c72,0x39e3be17f6633d3b,0x41d238cf348e63e7,0xb44326186ec982b2,0x94a13c27942794a5,0x10e8ce65684ef5fc,0xf1e509e529443b59,0x23e22cc4bc44bb4a,0x569622cc9fec2790,0xb8942781b6c3f77a,0xf1de4ff70f1fd065,0xebcb393d770f41f4]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0x1204800900c004a,0x4000240111e4bc77,0x660b001200812058,0x1ca42304acfcc121,0x609e78f054003004,0xc403c3b1c3e9c3a,0x57e300711d5f3cdb,0x1c30024000000030,0x4c600000005800,0x48000000f4400b0,0xf44007a201418f,0x2c00018827fe2842,0x2852274627f2275e,0x28eafeeb18cc825c,0x51e000000e02c0a0,0x1e8804c001e88252,0x3d10280f4416002,0xc0901e8804000140,0x7a20b024a7bea78a,0x205397fefc610bf1,0x852fc5fcbf175afc,0x63abefac63e42709,0xc212102709c27084,0x2411e3888e909ce7,0xc22709ce7c22709e,0x189c67562711cf1d,0xfb89ce7fa2709c21,0x904225f239c2709,0xc27922718ea89c47,0x3c773a2439ea8844,0x111c2439ccbfb211,0xf8ca03890679b272,0x22914f39ce73fd7f,0xae7eeec3c38c2f1d,0xa1b9e3bf7886e7ee,0xe73f773c973a973c,0x773b09e42b9fbbb0,0xf2630bc77a6975e3,0xbe18b3873c773c77,0xeee7c6fddcbbdd7a,0x6f4e30c13b6ae7aa,0xf9dcac1371f88264,0xc4e73e17c2e763d0,0xade3b4173c77c304,0xdcfddd8f42b78ef1,0x52dbc77c30ddce7c,0x2f0dc74dcf1dd0c2,0x773ee7af878712de,0x3bcd896e7aaf861e,0xbef79af3615bf37b,0x2e7aaf95c9bf371b,0x87e64918c3d7c61e,0xbbd7792f0fd0570f,0x4d9fe1e2c157e78c,0x3d7f3c3f415c40b7,0xcaf160cbf3a1fe85,0xef0fd0570f15f3a5,0x978b12df0fb0745e,0x4bd38c304e2ee1f9,0xbc5f3c582be84705,0x63ebeb8bf08e3efa,0xb93711cf153891c,0x425244211e290cca,0x19e2bc37e64c19e2,0xf08e251e2ac123a7,0x2388f15cf848e53e,0xf23c533c57cb0948,0xf348478a43128678,0xa4c512b99e2bc321,0x14431cf260cf6ed1,0xc98310cf149e33c,0x5279e2c19540b279,0x4f3e8f649e33c578,0xae2ccf15e2c1531f]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x108422,0x8029080024884111,0x3488044108478a42,0x3d321a0a79e6111e,0x488ce111e4900020,0x881004c019ff9a1,0x499d599fc9a41bfb,0x80e6842678238442,0x108c00a420101221,0x210444ce20110,0x423d32194c7be611,0x1e488ce111e48802,0x800cffccfe4d0a4c,0xea4d32dfde0d3421,0x33bf19943d77ae84,0x21eba24d150e7e78,0x43d5421eba2564ca,0xe7c3643d543e37ab,0xf50f5deac6343d7,0x93f3b4138771f710,0x4e0cd05420f0a1ed,0xa248721ebc0ba0ec,0xfbcf25e1bc385fe7,0x86f57d12de5f9e6b,0xe1f417786f0de1c2,0xbf3c37abe896f35e,0x7bcd7c3e82ef0fcf,0xe15bc97c677de4b,0xd38c3e7c6f0deabc,0x37aaf35e1bcd7c2f,0xdeac2f87af2c31b,0xcb86af0deabd5797,0x45e5c2529f318c6,0x6318f7ccc3330691,0x8cc631ef98cf1ecc,0x331f3998678ecc1a,0x4c328cc7ceaa318c,0xc32cf3e22bcf7770,0x2df4c097f2f3e4cb,0xcf806f3dde8dee1e,0xbe225e30f0fde897,0x879f878b12f109f0,0xf5f112fd0afcf57d,0x12deac63c3d779ee,0xedefc3bf7bd0670f,0x15efbc58978887ec,0x1dd786f364fe221b,0xc5f3c5897e82f12e,0x8cbcf93ef3e2f920,0x3d77aef8deabd587,0xaf5e20bd77c312de,0xabd57ab18debbf38,0x76f860cbd57ae76d,0xf1bb97c6fcdeabe1,0x7ab0f5dbc3516b10,0x8400094206042f00,0x24084012631085e,0x90213c9109e488,0x9053cf2004f44400,0xc010029008ffc,0x90a48e9c8fe48ed4,0x9015fdc0724211bc]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c184) (appendSafe (cs c192) (cs c200))) (appendSafe (cs c208) (appendSafe (cs c216) (cs c224)))) (appendSafe (appendSafe (cs c232) (appendSafe (cs c240) (cs c248))) (appendSafe (cs c256) (appendSafe (cs c264) (cs c272))))) (appendSafe (appendSafe (appendSafe (cs c280) (appendSafe (cs c288) (cs c296))) (appendSafe (cs c304) (appendSafe (cs c312) (cs c320)))) (appendSafe (appendSafe (cs c328) (appendSafe (cs c336) (cs c344))) (appendSafe (cs c352) (appendSafe (cs c360) (cs c368)))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk book p11u2d2 p11u2d3 376 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem c0 : R 0 8 (p64 [0xf797,0x8af75e2d67cbc419,0xf982afb6320c57df,0x978f978b03f3475f,0x7e5f7e5e3e63ecf7,0xccf58e81f612037c,0xbc581af16b2bed78,0xafb5e2c7401b6363,0x6ebdc0b1766ee25c,0xbc9702d2583b077,0x2f1498b00bda182,0xdc305c02bc797bf9,0xa3e179b0d052bcf0,0xc7da3b116d78607e,0x68ec0dc8e182fb1e,0x68f85e785e78f617,0xeb1d61202f0bcfcb,0xcfcbf5e0f98db2d6,0xfed25bfb9766ecbd,0xbfb33802c1dbfbc5,0x262108425ee263e2,0x130b1204bc44bdc9,0x4e4109c2131f10,0x90263e25e22f1044,0x1084263ee657ad30,0xb231f138481204bc,0x44bc48220b4be74b,0xe48c7d8482512f1d,0x30b676c6dd7be56e,0xef95c4be5842f95e,0xbbe5046df59abe57,0x8a576ca61af417ce,0xa1a6170d2208d401,0xea1af43da832903,0xf06528831dd4350d,0x2f1d7b4bfd7cb61d,0x23cc474c2d7cb3fd,0x7b5ad2ff616d8748,0xd30b5f3a616c2c04,0xeb48d235ad6b4c2d,0x85b1b75efd5bbb7d,0x66edf602b7d666df,0x5ebb7d66adf5e297,0x3108423012309211,0x85917d9a0074cc2c,0x8bdccbec8bdc9221,0x184908c248c24c43,0x309231f32fb27884,0x230123019341d698,0x5918fc99e9184918,0x9886612463e65f6,0x45e3a616cef4be74,0xbe58dbaf74ed5dd3,0xb8974f085d3bd76f,0xacd5d3bd774e06cb,0xd40caf763ebdc0bb,0x1f02abdd858135ee,0xc2c0880f612bdd8f,0xb3d63ec7c06b1f63,0xec7c05b0b63ec258,0xfb1f63ec7d8fb116,0x7ac2d8580963ec7d,0x84b1f612c7d85b3f,0x616c6e1fbf56eecd,0xdc4b35666f5dcdb3,0x566a01c0294fb395,0xfac2d7caf967ebf5,0x7cafd5f2bf57cafd,0x63ace58e8035fac7,0x57ebc15f2bf57caf,0xd5f2c6585b195f2c,0x2d7cb3f616be57ca,0xf95f2be57cd3387f,0x37d8bd31966d6ec2,0xb5b6ced6d83b5b9b,0xe4a54a717ff1b1d3,0x94e5178afd003ca7,0x1b1d394e5178d394,0x677467745f2c2f9c,0xe7178f25ab8376ad,0x5e5ab2776b405dab,0x4976b60dadd051a5]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x6530d3,0x1982f9d434c2e1a8,0x6a1a7439a67305fb,0xa832909f0d435063,0xba7411a5f3a633a5,0xf3a617a5f3a633ad,0x697ceb4c2f5a616b,0xe59feb5ad69da469,0x85b0b636e0db6b77,0x6facddbeb376facc,0xdbeb356fad3dbeb3,0x529c17bc210bc212,0x17884b1208c646bf,0x41d938212f110bc2,0x12058f02b20bc417,0x84bc44bdd8fb8f17,0x978b59178485e2c0,0xc58f34722fb63155,0xfae348bec56f3691,0x8481214ca480644,0x2409041104a67345,0xf6cb57db175f6135,0x9bb2f5f70857db49,0x822c1d7dbc531c10,0x84bdfc25e2212048,0x2299c9042109788b,0xc25e221205e20882,0x108481235a231f10,0x9788bc242f16222f,0x79a1917da97eb197,0x8245f62f09024104,0x414185f180baf602,0xc5df2b89602e1580,0xb33602d25beb0760,0x2f14a584bdfcd645,0xe12f75e2d645e12f,0x763ecfc48f30582f,0x952f922f7612cfc5,0xe1084bdfc25ee212,0x482281c904212f7,0x12f7109025ee4110,0x421090bdd8189108,0x117bb0102e212048,0x2088282f95fec259,0xbb1b786c258bb098,0x3ec2610b09692c2d,0x83b0978a60bef2f1,0x5eebc424f982afb5,0xfa0dd7df978f978b,0x59f2f1607e68ebef,0xcbefcbc58fb1f623,0xe622be585b0902be,0x5e2c0d78b035f6be,0x5e0afb5e2be59fb6,0x3636ebdc0b1766ee,0x25c0b9d702d25adb,0x7702f149cd012d0,0x842024a25c06acfd,0xde6de842019a10c0,0xd0cf65c779084311,0x43115fe861604d08,0x6068607243912642,0xbfd9fb61716e6beb,0xc5acaf95e2c6dc1b,0x6d62ecdd97b5b842,0xd6c23b5b60ed6d98,0x92bb3ccf4185a97c,0xa97eaf16b2cf2b8b,0xe5b0b2de60aa5fab,0xe59fb3cc5fac5294,0xbf58ae2fb67ecb29,0x7eaf15314c531962,0xa8c61aa5fac61aa6,0x2990e338a5fb0043,0x22c5515452fd52,0xfd5294bf57eaf963,0x6be58db1d62ecddc,0x4af9842be5a4af96,0xebe6b098831561a,0x11421afd082c357e,0x83f67ee2d86afd07,0xacfd86b23076c359,0xc8395fa0dd86afd0,0x6acfd86afd61ace5,0x8ab19062c358cb0d,0x52c6586afd62609,0xd8981d01ec4d7eaf,0xd5fabf5fdbfb7f6e,0xa6a2b17826cbde6b,0xb17defbdf7bc52cb]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x672c64,0x3686b63a1a433b1d,0x632c758cb1d61ec6,0x432b1d672c759cb1,0xd6721758eb0f672c,0x158eb3963a16c2ab,0x3963a14427b3d63a,0xc758eb1d0c6c7587,0xb1d606c7401b6363,0x6dcdb6b1766ec9d8,0x3b7560ec1da4b316,0xec1caa98bf58bf5,0x8bf58a5297eb14c6,0x1aa62bccb298eb17,0xea97eaf967ec5faa,0x5f2c61abf5e0a98a,0x672c53395f6a630d,0x57996531500b3062,0x99cc38a5294af2a8,0xa5fb45f2dcd7cb6d,0x8231059bb995f2cc,0xd7cb075f2cc57cb0,0x72a652a10831d541,0x505418ea97ec17aa,0xbd05418eaa0a52fd,0x5e305eaa5e6bc5ac,0xc150d69505f2a673,0x63ba742108417cc,0x17cc17ac1d063bc8,0x2f982f9e36382f55,0xf2c3e0c4d7cb5f63,0x6dcde9b176fac9de,0x9bb17a6c1de9b317,0xa7525e9b072d861a,0xf5586b230c2c358e,0xb195faf0586afd61,0xabf58685f63af058,0x6afd782c357eb0d7,0x82ce591b390bac8d,0x7eb0d5fad0d86b39,0x646bf58eafd782c7,0x57eafd5fabf633b7,0x3802cc5b6b978bae,0x6600ba380302600c,0x929462fd62fd62f,0xd6294a5fac5314c5,0x398c354c758bf54b,0xf57cb3f62fd52f96,0x2fd52f9630d5faf0,0x54c53396297db14b,0xc58c354ce78c3d4c,0x5420c53398214a52,0x94e5214bf68be5b9,0xaf96db045b6b3773,0x2be599af960ebe59,0x8af960e58eca61a6,0x3305f3a86985c350,0xd434e8734ce60bf7,0x5065216e1a8059d4,0x18ee9d04697ce98c,0xe97ce98ceb5a616b,0xe74c2f5a616be59f,0xe91ad6b5a7691a61,0x6c2d8db736dadddb,0xeb376facddbeb336,0xfacd5beb9b6facd4,0xa5d94c3505f3a617,0xd434c2e1a63b05f,0xba62b00afa63f065,0x21561a86a0c774be,0x594b39d3158309d6,0xb5a617a632bdf4c2,0xf4c0585b4bd6b5ad,0x2f9d2f9d315d301d,0x30b677a5f3a5f2c2,0xd9fe985af967fa62,0xabe5afb1b706db5a,0xbb7d64edf599b7d6,0x6adf5a7b7d0a6df5,0x9a99fb395fac2d7c,0xaf967ebf57cafd5f,0x2bf57cb0f5fad158,0xeb1d63a1457eaf96,0x72c757ebc15f2c3d,0x9cb055f2c657cb0b,0x67ec2d8caf95f2be,0x57caf961ebe581af,0x95f2cfd8db2d6dac,0x5d9bb2f6b6ccdadb,0x76b6cc5adb0729f]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x1a5f2ce59fa97,0xec17caf967ea5fb0,0x5f2a5f305f2be59f,0xa97ec17caf967ea4,0x2f96061dd505f2c6,0x60be5505415072a9,0x5319d06b5415053,0x19839488421082f9,0x8417cc1108421074,0x1105f2bfd85b3763,0x6f0db6b1761707d8,0x5b33616c1d85b316,0x16c1cc0d9cafd0ea,0xbe57cafd5f2bf57c,0xb0f5fad158eb3963,0xa1a59caf95fac757,0xebc15f2c3d7eb055,0xf2c2d7cb0b616c65,0x7cb3f616c457caf9,0x5f2be57cb0f5f2db,0xd7cb3f6c6c6db9b6,0xd62ecdd93b5b73ad,0x6d83b5b662d6d839,0x4fb19cb17ec185a9,0x7ca97eaf967ec5fa,0xa5f2c5fac5fac529,0x4bf58a5fabed4c57,0x9965314c658a630d,0x53186abccb298a84,0x18a5fb0e294a52bc,0xaa297eafd5f2c6d7,0xcb1b63ac5d9bb275,0xf2ccd7cb075f2d9d,0x7cb0728b633962fd,0x830b52f952fd5f2c,0xfd8bf54be58bf54b,0xe58bf58bf58a5297,0xeb14bed8a5e2c52f,0xde30f5314c658a62,0x98c355e630d53150,0x8314bf61c5294a57,0x95452fd5fabe58da,0xf9636c758bb3764e,0xbe599af960ebe598,0xaf960e56f660b660,0xbc0e74607468ac0d,0xb5d982d1b7d9a2af,0xd67f660b66d36e52,0x8d16d46df65fad76,0xd4a5032da96f30d0,0xbf4b53815f94a7a8,0xbf57e8016bac6dae,0xb1b6dac5d9bb276b,0xaccdaeb07692cc49,0x5d4c75508417ca97,0xec18eaa0a82a0e55,0x194b39673063aa82,0xa0a6730729105435,0xa63ea831dd220be5,0x4c660be54ce58cb8,0xd82f95339632e360,0xe5f2c3d48632c461,0x8420e8220c778c6,0xdb9bd36eedf5ccbd,0x30e2f4d99bd360ef,0x4d98bd360e5c2c0d,0xec5fac6294c654ce,0x58a6298a7328a672,0xbe59fb17ea97cb17,0xea98eb17ea99caf9,0x67ec42fd606ca59c,0xb3953396298a6323,0x53988532108320c7,0x6085294a53948533,0x9a31b65b0459bc11,0x62ef4d93c1166704,0x59ac1169f0459a96,0x32950d418ea98cc1,0x8ea97ec150541caa,0x414a672c4e0a8299,0xcc1ca4418ea99cc1,0x7ca99cc194b29541,0x8eb294418ec18ec1,0x8ec18ec1cc7587c1,0xc7581c17cc17cc1,0x7cc18eaf967f072f,0x961f042f9607063b,0xc636dcde9b1766ec,0x9de9cef7a6c1de9b,0x77a6cc5e9b0732f]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x40100,0xe2ff10a0b2182817,0xf8100e2188810c63,0x26c0380070160001,0xc003881181605000,0x2ff000141181405,0x814070000021ce00,0x20318c4d7bb1b5e,0xeea58fb175eed257,0xbb2f5eeec57bb076,0x32d9c9ad08408343,0x54210d1d125feec,0x2182a19ea112676e,0xc2181a19eb3b6c68,0x67a8433b430967ad,0xc64cedde673e636e,0xddcc65772d25dcb,0x2f772dd583b076fe,0xcc47b00004a40900,0x4808100000481,0x2048000024040880,0x90106002409,0x2c05fe095990811,0x26222c1179811210,0x2041388bc70cb70c,0x5f0cbf0e170ccd8f,0xb07c30762acc4870,0xc63198a999199906,0x32332fb658ccc1a4,0x6b18cc8ccc331919,0x984b0cc2598348c6,0xd1991b18a9980b23,0x696695b4c058ab0c,0xcc1b9a3309d2f9d2,0xff631533096121fd,0x9862ac3ccbfd84b3,0xd636cb5feb577fac,0x9dfeb336facd5feb,0x357fad3dfe8812f6,0xf7978af75e2d67cb,0xc59ff982afb5fabe,0xfcbc7cbc5acf978b,0x3f3475f7e5f7e5e,0x3e63ec47cc457cb1,0xf6121ffcbc581af1,0x606bed78afb61ebc,0x57cb6f5e2d657cb3,0xf5e2c6dc1b816aec,0xdd93b81842e05a4b,0x5b60ee05a4954b17,0xeafd507753396298,0xbf54bc58a732cbf5,0xb4a98eb14ce58a62,0xfd53191afd0c2a73,0x10bf582a97cb2961,0x6c759fa99cb1d0d2,0xc5faa5f2c646bf43,0xea98eb191afd782a,0x72f961ec646bf43d,0xa98a652ca58a672c,0xa50a5294a7290a67,0x34636dce08b17822,0x1e59bb27822cce08,0xb07822cc608b0738,0x3530b62fd52fd5f2,0xcfd8bf54be58bf54,0xbe58bf54e5f2c3d8,0x85fac158bf57ea94,0xa5fac5314c539965,0x314c658a6298c354,0xe6214c5420c52fd8,0x214a5294e5214bf6,0x8be58daf9706c75b,0xbb3765ebe599af96,0xebe598af960e55e,0xa5417cb198075541,0x50541cae41505f2a,0x67300daa82a0a63b,0x7291056b5a56985,0xe9105f2a63305f2a,0x633063aa616c65c6,0xc1cbe587a97fb197,0x1b08421074110617,0xc636dcdb6b176fac,0x9dbeb856faccdbeb,0x76facc5beb072b5]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x1ba,0xbed80afb6bec05a5,0xafb61636d8ab415f,0x6c557db096e2bed8,0x48d95f6c2c6bb156,0x123558ab09602c05,0x8ab01622d0591b01,0x62ac058ab01616c2,0xc04b0b67ec2d8dba,0xf7eb1bdbdb896f6c,0xcd9ab356f6e6dbd8,0x912946530d417ce9,0x85c350d30b86985c,0x17ee98ac069e98fc,0x1948d186a1a831dd,0x2f965233f4c5594b,0x9d6b5a617a632bd,0xf5ad6b4be74be74c,0x574c075a617a616c,0x2d9fb1b65adb5abb,0x7d64edf599b7d66a,0xdf5a7b7d16adf59a,0x956b2986a0be74c2,0xe1a61705f7a80cdd,0x30b8697bc39a6170,0x65232e1a6130613a,0x86a0c774bdd94b3b,0xd6b4c074c0585b4b,0xd30bd30bd3195efa,0x613a603ad6b5a5ef,0xa5ffa62ba616c241,0x2e985e985e985b0b,0x67ec6dd7bf56eedf,0x5c4b7d666df464b7,0xd66adf5cdb7d1666,0x5c31f8bff8bfdb0f,0x17fb3fe3035ffc18,0xabe78bff8cec61f1,0x7fb03e3635ffc63a,0xbf57faff5fec457f,0xb115fed857fb0b61,0x6bfd81aff606bfd7,0xfaf75febe5afaf96,0xb2be59faf9636ebd,0xfab777b2e25ecb33,0x7b2305ecb356b6e6,0xcaec5fb15646c55c,0x6b236f6c55be8bd6,0x72ded8ab396f6c55,0xa5b396f6c55a5b23,0x6f6c55d38bb62adf,0x5d3b3974e2e59cb7,0xb74e2ddfeb3562ae,0x591b236fac8dbdb,0x236a6eb59cb7b853,0xd5feb23672c8d9c,0xb7b646edd9cb7b64,0x6eddbeba700edf45,0xab7d166df59ab7d8,0x76ce5bdb7b79e6ca,0x2c457bb76962b5db,0x8ab6962a453b7b14,0xad2dbdb07696cd5d,0xb8a37022844fb811,0x3a26dbd89912e255,0xcfb8177eedddb893,0x76e245bdbb77771e,0xdbdbed86a205dbb7,0xb76ededd2bb77161,0x4c0d80511ec1c46c,0x3b6f6f3de7955010,0x8021022408000080,0x1c150404218281,0x400080001c10b0,0x421828108606040,0x1086060421a38100,0x9017ff1b789c2961,0xb881004028040000,0x111200040609ccb,0x5cc5dc22dcd25ccb,0xdcec5feb075e6cc4,0xa250225084303431,0x144b8ec305430543,0x3421020d12e3b08,0x62286228606860b2,0x642bfc43b9afe1a1,0xa10bfd0c0588a248,0x7218cf9a6b836dac,0x5da6b8569acbda6b,0xb160ec1da9b3122a]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x262,0xc0584b0125ec2496,0x92b25249d9192560,0x2c8da6b01246c25b,0x8b0923ec2591b091,0xe2c8d87b0967ac25,0x848df61236584b3d,0x6e2c8d84b2361248,0x591b0f612cf42ab0,0x901a344288cb186c,0x6d96b6d6aecdd93b,0x356eacd59abd769e,0x2ec4f97098c632f9,0x330b3320c61665f6,0xcb1998348d63188f,0x9994b09646c30ef6,0x60ccecc6d1985b18,0xa9980b0b69669598,0x6632333016199834,0xb46617a5f3a5fec6,0x2a6616c248eb30c5,0x587997fb0967ac6d,0x96bf56aedf5c4b7d,0x666df59ab7d66adf,0x5a7b7d13a6044236,0x45f6423242118091,0x8490ca22e6612433,0x1f2588ced80b4b22,0xfb23096124548bec,0xcc548c7d8480b330,0x962ad2c94612d8c8,0xcec846124652c259,0x1988c7cde233b212,0x101ae4e48c4310de,0x2520463f06730e31,0xb65ae9db6ba7882e,0x9d93ba7666cd59ab,0xa769ee9c4d99d108,0x9b0122245f6421e4,0x21180918490ca330,0x922f732f322f7230,0x9602d2c8bec8c258,0x490d22fb830b2309,0x248846124310cc25,0x8f997993042408c2,0x48c7e4621984918f,0x997993d063a463f0,0x5fb05fac6d96ba77,0xaee9dcbba764ee9d,0x99bd366ae9debba7,0x13262c42c8490720,0xabdc819015eec7d7,0xb8ff63e3f57b8fb1,0xf2c257b8f763e3d5,0x8fb0363e3cd8fb1d,0x63e02d8fb3d63ec7,0xc78b1f1dec7d84b4,0x363ec7d8fb1d63e3,0x5584b1f612c7d8eb,0xc163ac6d96bd769e,0xdb5cbb3764ecd5d1,0xb3566a2e44b96b10,0x76917d9075908460,0x246124368cc24867,0x117b9184b0169645,0xf64612c2474917db,0x296164612662a463,0xec24739184b016e2,0x4230922fb310cc54,0x8c7ccc258ab25211,0x9491849312310c43,0x3888652463eca467,0xb29676c6d96ba76d,0xae9db6ba764ee9d9,0x9b3566ae9da7ba71,0x6e69c81ca860a81c,0x6842188a19ea179a,0xff5e78433d622dad,0xc0d0cf581b91430,0x5676dbd9db635e6d,0x4f0d1d0cf588a10c,0xf50cf59db3b5e6c9,0x708433b676c27124,0x390ce7cc6d96bb96,0xdaee5b6bb964eee5,0x99b3566adfda7951,0x32986a0be74c2e1a,0x8698ac070e985c34,0xbde1cd33b83291bf,0xd434c560c275063,0xba5e2ca59deb5a60,0x2c2f4bfd7feb5a62,0xba603ad6978eb9ad,0x30bd2f9d2ff616d8,0x74c2f4c2d80b8fd2,0xf9616cff4bfd80b1,0x1636cb5b6b776fac,0x9dbeb336facd5beb,0x356fad3dbe893333]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x3016bedc5d,0x5af35f6d7d79af95,0xe6d7d89b5f5e6c84,0xb0af35f6d7d7995d,0x28ec4d90af3626c3,0xd79b0125ebcd7cb0,0x1626c047fb13602c,0x458aafb626bed89a,0xfb5f2c040baf95f2,0xe3593b1b786db5ab,0xb8d7f2c1d83b8d69,0xee345696015f5f6c,0x57db5f6165158a9,0x415f6c5592afb606,0xc05b8afb6124b584,0xb0b612c55848fd62,0xac3d84b3d602c05a,0x5b0b602d2d80b116,0x82c8d85b15602c55,0x87b01622c2d84815,0x616cfd85b61636cb,0x5b6b576f6c9dbdb9,0xd66acd5bdb4f6f62,0xacb84c6318ae9985,0x9a0be58ab2c6660d,0x4358c625266198c2,0xccc25861f6cc1979,0x98da330b63153301,0x616d2cd2b30cc646,0x6602c33306968cc2,0xf4be74bfd8c54cc2,0xd8495b6618ab0f32,0xff612cfd8db2d6da,0xd5dbeb276faccdbe,0xb356facd5beb9b6f,0xa2a4bf345654bee0,0xc2d455d7db5f8155,0x602d2d4bee054d85,0x95152fb814f61653,0x5565f6c0ca594954,0x1451e0515505f2c5,0x604fd505e2ab409c,0xab449d5051178287,0xcc3da5ff0842036e,0x1ce4210843d0a420,0x440e80f82fd8706,0x68c5636c6d8dba97,0xeac5d9bb2760eccd,0x83b07692d3c5e8a7,0x366914394a4c8645,0x65627f85f6c0d92,0xc89bca4496566136,0x933dc30994985c9a,0xe24c45a0da58962,0x58616d85a5b8b616,0xc2f0c55a5b4b716c,0x6dc1b6d62eded93b,0x7b666c1d83b7b27a,0xdec52924a182a182,0xa188a181a181b036,0xd6860b46de8606be,0xd81b4b716860a842,0x188a10c0d14b2fb6,0x6d050842091a256,0x72f71ee84738bed7,0x8c90e42fd5eec958,0xdb25786db5abb256,0x4ec9599b5d60ed2d,0xa7934489dca52643,0x26e32b139b137961,0x7dc9b8cacceed267,0xb8612cf5b8ca5667,0x6d871267ad070c05,0x88b4b6d769625893,0x1f933d63ec2d8db2,0xd7b6ddded9357b6c,0xcd83b077b6d3dbd8,0xa323321084602461,0x24602461245f66d1,0xa443388824884612,0xbd4c43118f99c441,0x184918491809180b,0x2923092224664646,0x1266464612673236,0x1e44309606664646,0x12662a463ec24999,0x9cc5587910c259eb,0x29231f652c7594b3,0xb636cb5d3b5774ec,0x9dd3da374ecd59ab,0x3574ed3dd38a1360]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x4210,0x860686228970bfbb,0x8860a86068420bda,0x25c7610c450c450c,0xd0c164c857fb617,0x325c3434217fa180,0xa2487218cf9a6b2d,0x6dac5da6b8569acb,0xda6b3360ec1da9b3,0x1214020080717fb6,0x10510c0c1c5fed84,0x80710c4408830b0,0x201c003942fe0a00,0xe001c40800b028,0x17f8000a0940a,0x2d05fa0e0000e52,0x36c000081080215,0xeec6d7bb1b63ec5d,0x7bb375ef0157bb33,0x5eec1da4b6729c13,0x842709c2109c2108,0x9c909c2708427084,0x22108e1204e138d2,0x626d7c4e2397ab25,0x121cc44421397c9a,0x4c55a0888e120422,0x88e1235a2384bfd,0xcc457ab835eac5d7,0xab375eb0157ab336,0xfac1d91b315ea5f4,0xa1908417b4311421,0xcf5125fee5ee860,0xa867a84499db98fa,0x181a19eb096a6867,0xa8433b67ad8d848d,0x94499db98f85b03e,0xc6d96bb96eeee59b,0xbb980aee5bab3566,0xaf5dcd9078100403,0x80070140001c0001,0x4100165fed441443,0x30517fb3d0201c4,0x33d0220c054c7416,0xa34505000033b003,0x881281405a0bcc1c,0x1ca36980d7000,0x20402cc17bb735e,0xedb64cc415eecdd7,0xbc055eeccd7bb357,0xaee6cab4485eecf4,0x48117910b025ee21,0x98f888a2097f898,0xfaff67a2c2181898,0xfaff6c224098fa19,0xe89105fea63a2c0b,0x21098f888a22f76,0x762f0b0463ebcda3,0x8b021418fafd231f,0x612354441105063b,0x636cb5f2bd77cae,0x5df2b377cb20df2b,0x337a6cd5f2bd7316,0x22fb5f642161215f,0x218a59493498a943,0x219c44124c049d90,0x84c4862119310819,0xf202671103ac719,0x18090bbafb6a642e,0xac2496917d9985b2,0x92e65c4b7998a90b,0x6b092d66731561e4,0x2d2c24b3908ca483,0x748891886219c443,0x292019652ce5948c,0x7636cb5b6b572ca5,0x8d9bb2766accd9ab,0x357aed3c5f8b13b4,0x24980b4b22fb22fb,0x602d2c8beccc2c8b,0xecd262ad2c8becce,0x62ac94885f6c148b,0xed7d908bcc8bec86,0x51a4433888248846,0x24310c45ee67110,0x42408bec88918862,0x19c44408bde0bf61,0xc62ac6d8ab83646d,0xdd8ab2762accd83b,0x762ad3d8a8af2f4]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0xc158,0x298d622c0dc8b056,0x42d15a9b05606cf5,0x81b9160ac85b4b0f,0x68ec0d9eb6f67a43,0x59eb216dec3dacb3,0xf6b2c6d96b9f62ec,0xdd97b9f7e705d83b,0x496623c98316d0cc,0x4e182e0c3e3cbdfc,0xd1f0bcd8aaf3c321,0x63ed1d9eb91c33d6,0x72d8f0d1fcd670bc,0xf0bcda1b53f619cb,0x1f6123c70bcfcbcf,0xcce42ef98db2d6fe,0xd25bfb6d66ecbdbf,0xb7560ec1dbfb4925,0x924979b3f2488bcc,0x842117990cc32f32,0x60c4c1179aff6de4,0x91179c990924ae11,0x7990845e64663c65,0xe7c2114432f3231f,0x30ef218865e64f18,0x8a5fa432f35e6d0c,0x9e626cb589b49626,0xe5d9bb2f626ccd7c,0xb07626c1d89b492b,0x4a36fa33b5ffc6c7,0x4e53945f6d668ced,0xb1d38d8e9ca33b67,0x7c676c7e8bed8ff3,0x8bc78bed78af1e2f,0x1e579706ed5abb7b,0x64eed6bebb585eed,0x5deb8185e3be0003,0x9402ff0000090394,0x6de200000e038030,0xa000012020500000,0x85ffa00380a03805,0xfebfdb0825c64205,0xfebfdb0897be98c8,0x9010206b5a617,0xa5e2c7d96b6d62ec,0x7d97b1f70ac7d99b,0x1f60ec7d83b7d6ce,0x521660b660bc6c34,0x607468ac0db5d982,0xd1b7d9a2afd67f66,0xb66d36e36fa51a2,0xda8d06cbf6d4a50c,0x1da96f30da5a9c1c,0x3ca53d45fabf5aeb,0x1b6bac6db6b1766e,0xcbdaeb336bac1da4,0xb67241a50c2affe3,0x63a729c6434306c7,0x58cf19df29c64346,0xabc59cf19db3b67,0xad8c6fb3be738c87,0x8c0d78b1d63ac758,0xe85163ad658db2d7,0x6ac5d9bb2f76add5,0xdab0776ac1da4b67,0x2280210040100001,0x382700084305,0x200800100003821,0x1790210c14084303,0x200843030210cf4,0x80480bff8dbc4e1,0x2ff63ed84080208b,0xcc0800008a106e80,0x10194b29732d73,0x1771817337740573,0x33932cd5ebb312a8]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x9,0x7bb1f37224618289,0x7be1a38b025efe68,0xe2c297e897b917bb,0x97822c090bc5888,0x90236e212f7c097b,0x888c20a825ee8606,0x24097ba188890ae0,0x97b884bdc4bdc441,0x1178aff1094222f7,0x6023fc441104a632,0x2612cdd8dbc3612d,0x2584b9761307d84b,0x3363ac1d84b4933b,0xc1b56866cf0c1706,0xc71e5eebcd86af3c,0x32163ed1d88b6bc3,0x3f347606e470c15,0x7eb6fc347f63cd1f,0xbcf0bcda1b63f31,0xf5fac7d848fdc2f3,0x5fabcfcd457ebc1f,0x31b65adfda4b7f72,0xecdd97b7f73b0058,0x3b7f692536492f36,0x7e4a1179908422f3,0x23186f8c4c1179af,0xf6de491179c99092,0x4ae11799979d9909,0x30bcda390845e643,0x10cbcc9832f3e108,0xa21979918f987d90,0xc432f3278c452fd2,0x197993de6d2c4d96,0xb13692c4dcbb3765,0xec4d99af960ec4d8,0x3b136925e865fec3,0x4d79ad860a661b87,0x826c298eb17bb186,0xf9a39b0c61abf4d6,0x9b0661ac34d59ac6,0x61ac34d4998c630d,0x33186f9865eaa61b,0xc68a6a3186d1a29a,0xcca197ab0d052c33,0x18a99865eac61b46,0x198a50f93318c631,0x86b186afd636bf58,0xdafd692ce5cbb376,0x5ebf599afd60ebf5,0xa49b14990b717572,0x93216832e1a79599,0xc986bc194990b21,0x94990cad4b321961,0x7aaff6832b321930,0xd95a566432c4ad26,0x1abff1668739da1b,0x2d68ed3da1b978ba,0xcbda1ba378302488,0x446957b9a3120468,0x442c097b8bc25ee2,0x63e2228825fe2c31,0xf60a263e867a2441,0x7f898f8bc2c0bc2c,0x98f8882231f6762,0xf0b105fa263e463e,0xc247a8b02f0b105f,0xb063a463ec24738b,0x41105063a2636cb,0x5f2bd77cae5df2b3,0x77ca67df2b337a6c,0xd5f2bd731ac19d68,0x666f0c1706671e5e,0xfe68f85e6c3579e1,0xa0f9a3b03723860a,0xbf5b7e1a3fb1e68f,0x85e785e6d1db1fb0,0xbf58eb091eb85e7e,0x5e7e5faf07cc6d96,0xb7f692dfdcb99732,0xadfd99c0160edfda,0x492ee0c9b4332386,0xb831f8f2f7f347c,0x2f361abcf0c858fb,0x4767ae470cf57eb6,0x3c347f63cd1f0bcf,0xbcda1b63f617eb1,0xf6123cf0bcfcbcfc,0xbf5e0f98db2d6fed,0x25bfb9766ecbdbfb,0xf3802c1dbfb49263]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x9c2708,0xfa89c2f398789ca6,0x3a2713cbd5878ace,0x60a2f084217842f6,0x82278561085e108,0x58630da084214044,0xf0b8211044f0a8a5,0x31927854f3455f6c,0x6d7dba95f6c5d9bb,0x2f5f6ec57db0763a,0xd9d7dd4927b1630c,0x4458c1cb1605e12f,0x1163cd0c5822f333,0xd22f314b0c84583,0x4a67448161064c48,0x62fd16058c1f3160,0x5e131f163cd1c582,0x2f332f561a7c48bc,0xc52c371108581104,0x4c5042608842c441,0x104c61a25e6c6d79,0xb495e67bd79b9766,0xecbd79b335fac1d7,0x9bbd32441cf43114,0x1bb431141b56b26c,0xd0c464cfd869ab73,0x53c321686860a867,0xa8622860683dac0d,0xc8a182c990b0d3d6,0x7a4f3b9afe0f2b47,0x7568420c5a258761,0x85fa82264251243,0x90bf7cc6d8d9e33c,0x2db58bb3765ec1d9,0x9b0760ed259896aa,0xf768668ccde188f9,0xa1b3d3238622bf59,0xfe1a1e0e5e3cbc7c,0xd0f0bcd869df5e78,0x643ec79a1e179e17,0x9b436dfec2fd5eec,0x483e179f979f97e,0xbd5f35369277603b,0x5372ecdd97b53666,0xcfd83b536924dc73,0xd889db622d64ecb1,0x167e75ceab536867,0x4d9eb1167a62588b,0x3f686d4da1b3d67a,0xcfd9e91120acf5b8,0xb3d6a6cf59fb593a,0x301db6b1766ecbd8,0x3b3360ec1da4b312,0x5123073c4816302,0x10b0221986928290,0xb0860a240b0860a2,0x43282c0bc2c0b1e3,0xe2c11798b04c2f3,0x1784bdd8fb8f163c,0xd1c5822f3330161a,0xd2c8bcc52c371109,0x8221031104413191,0x8979b2d5e6d2579b,0x6d5e67359bb2f5e6,0xccdfeb075e6ef4bb,0xb072f0c17c6dfc6c,0x70bcd869a95e6d7f,0xc84d0999622daf1,0xe31f85fb8057e392,0x71fc7170bcd869c3,0x5e6d670707d85fa5,0xe487901c2f3f2f3f,0x2fd0c3e636cb649b,0x5737e6f60ab2772a,0xccdcab95692ef49d,0x48f1bb1205e1097,0xbe05e11184158584,0x3111205e4311163c,0xde45e418d1214bfc,0x5e1085e1605e1104,0x4f33b10a02231f10,0xbc2c1179b1899179,0x8ad86e241104a63a,0x25f6cb57db495f6e,0x5df2b2f5f6e157db,0x337a6c1d7dbbd2b2]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x10040380052c0e,0xa080040100a2,0x18182886060e20fb,0x81045f62f0000a02,0x80f001c408400000,0x400280b0280e71d6,0x898f8b000080a12f,0x76e6bddb6afb882b,0xddccaf770abdd99a,0xf760ebed98932029,0x668a045982829668,0xa0b029468a0b0280,0xa128c25a282c0401,0xa0014b0280002c,0x2001004028862204,0x117d897b801602ff,0x288108000008c0,0x4000080a12f166eb,0xc5e1af16dac7e20a,0xf183ebc599af160e,0xc25989505982d982,0xd9a2db94a59aaaf3,0xb5188d181d1a2b03,0x723660abcdafe1a3,0xd2946d36a345607e,0xc5394e309e528d17,0xd45fbe6badcdaeb6,0xd7271059bb996bae,0x75aeb076fecc4846,0x4d55aac47949aab4,0x1952d66ab261b293,0x556ab293556aa7e6,0x54b59aac986cad6b,0x355930d5ea0a6d6b,0x3419617ada445e98,0xb379636de625b798,0xbed1e50c1365ede5,0xe3d9f662443660b6,0x60b668b6e528d16d,0x4b3555e76a33da33,0xd5e6d4f0d1e94a36,0x9b51a2b03f629ca7,0x184f294f797ef9ae,0xb736badb5c9c4166,0xee65aeb756bac1db,0xfb311e560ac14fbb,0x11606e4582b2168a,0xd4d82b0367ac0dc8,0xb05642d1587b4760,0x6cf5b7b3d22acf59,0xb6f61ed659fb596,0x36cb5cfb1766ecbd,0xcfb7582ec1da4b31,0x1e4b305b305b369b,0x797fd1b4da96682b,0xced467aced9eaf36,0xa7868f46c6cee8d4,0x5b1f9ace28cee8ce,0xd84b3ba53de673e6,0x36dcdc9b6d726db5,0x9bb99726dd5c9b07,0x6fecc482842139c2,0x708422088e120421,0x384e13842113ccec,0x42108c2238481384,0xe1604ce48bd48bcc,0x8e5eac3c48731110,0x882238488108e12f,0xf5eacb57ab175eac,0xbd7ab855eaec583b,0x762acc57ac97252]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x528bc5,0x7ff181d182f1b1d3,0x946a2bee9c677c60,0x746d3c68b45e3ee3,0x3d676cf78cef8ced,0x84b3b5f6d4d78b59,0xe3456c6bc578b1d5,0xe2c6db9bb562ecdd,0xccbb560eed5babb5,0x60ee05b391c7bcbc,0x57baf13ffe60abc5,0xacf97db195f7e6aa,0xbc7cbc581f9a3afb,0xf2fb6f3e63ecf7cc,0xf578f98eb1f61248,0x7cc75b1af16b2bed,0x78afb6f2d4d8e863,0x5e2c6dc1b816aecd,0xd93b81692e0672b0,0x760ee05a493c0000,0x9481200000901020,0x902409001c40,0x8800000090106002,0x40902c05fe095990,0x81126222c1179800,0x901020408271178,0xe196e18be197e1c2,0xe199b1f60f860ec5,0x59890e0240900000,0x4812000009010200,0x2526420903809198,0xe824094812002881,0x100000012020c000,0x12020405104e27b,0xcb70cdf0c5f0e27,0xcce4cb35c335822,0xd3c7c65294a4c865,0x6a5990c982e25295,0x1a8b63c2f394b92b,0x321933d23f2b71a2,0xd990c981e17db1d5,0xf7861ebedacb4365,0xad0d8bb3765ed0de,0x4bb560ed0d83b496,0x623e3ef2f15eebc5,0xacf978b3ff3055f6,0xbf57df982af1f2f1,0x6b3e5e2c0fcd1d7d,0xf97db0ff2f1f31f6,0x23e622be58fb0923,0xbe5e2c0d78b035f6,0xbc57daf15f2dbd78,0xb595f2cfd78b1b75,0xee05abb37712e061,0xb81692d6d83b816,0x92568843054210c1,0x512b35568ae6a764,0x3054305430343034,0x305606e450c164c8,0x6cd55a2c47730fc3,0x474210c1512b3b08,0x451046d124390bf7,0xcc3d96b0f3fac3d8,0xbb3765ec3d99b5d6,0xed25989255acc15,0xa2f29468b6a59aab,0x453f2bcdafda8c46,0x9468b65e780574a3,0x61a369b5181d9aaf,0xb0d4e96a708cf294,0xf517ef9aeb736bac,0x5dc99fb66f1fdaeb,0x336bac1da4b6720b]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x182b05436865,0x90a1141ec1581b3d,0x642da587b47606cf,0x5c8b6367a4b5a3b2,0x16c70cd87b598661,0xa5acb1b65ae7d8bb,0x3765ee7d83b0760e,0xd25988e1a182a182,0xa19ea182c990a182,0xb9a9a182a182a108,0x43056072b390844a,0xcec2114412b44a8e,0xf067f30f636c3d8d,0xb0f62ecdd97b0f6e,0xac1d83b4966239d2,0x94a526432a351607,0x8a4a56a5990c982e,0x179ca5c95990c99e,0x92995b9664326078,0x5f6c757de187afb6,0xb2d0d96b4362ecdd,0x97b43792ed583b43,0x60ed25988f35982d,0x982aff42fc62346a,0x2c0dc8d982b1942b,0x660b668b6427ca21,0x1b51a8b0341b6a2f,0xfa59a0f98ad17fd1,0x7f9275ff4a351f31,0x9632c6418b59636c,0x6d8db5962ecdd97b,0x596ead6583b496ce,0x4a4e6bee739c83dd,0x841abcd82b2173b0,0xbcd7aaf35eac3dcc,0xf5ce63ae646495cb,0xd5a6b99ee17daf55,0xf6bd587b9acb1d5f,0x6bd587b1d416d4d0,0x4b1b706e858bb376,0x5ee85bab0760ee85,0x98ba140e4a8860a8,0x60a840a860a860ac,0xdc8a182d1b1a182,0xa10842182a2965e6,0xc1590a112b3b0c85,0x8632bdd80e25477,0x9aab19f30f692c3d,0x96b0f6aecdd93b0f,0x6eac1d83b5369e41,0x88406860a84210c4,0x50cf5125fee433b6,0xc6867abcda9a19ea,0x188b3d933b761086,0x7686128933b7799c,0xf98db2d772cdddcb,0x17772c9ddcb7566a,0xcd5bfb4f1dd42108,0x50c1508622867a8,0x92ff7210c150cf50,0xc0d12676ec33b6c6,0x867abcda9a19ea19,0xeb0367686128933b,0x7799cf98db2d772d,0xdddcb37772cdddcb,0xc966acd5bfb4f208]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x20080210002008,0x1413800421828,0x100a01045e604010,0x80200005042c0100,0x42182810867a0402,0x40e51a289c2961b8,0x8000010000080c13,0x996b99bb98bb916b,0x993b999c9966abcd,0xa792282944560b21,0x8281004038040288,0x60604319c8100a51,0x1482c0a0000b0280,0x51020029468a0b0,0x280a318c8280a580,0xbfc0005846000005,0x1018c62abc58,0xdaf1636bc59bb1f6,0x2ebc593af1666bc5,0x83b396ce514bcd79,0xafb5f6d7d7db535e,0x6c4d8cb136a6bcd8,0x9b4d5e6c1580b715,0xe6beda9af363abcd,0x89af368ec4d87af3,0x67abed79b0b602c5,0x579b1162ad2d79b1,0x1626bed89afb626c,0x3d7db0363abedacb,0x1d67ebedb0b1b65a,0xe85abb7b64ee85d8,0xb3566ae85a7ba192,0xe630000108020080,0x2008000400000802,0x84000210100401,0x40004001086060,0x4218281086060421,0x888240676270bc09,0x102701009017f89,0xc25e3013996b98bb,0x997b9c2ba77b983b,0x760ec059892d7bc,0xbc57baf144fe60ab,0xc5acf97dafd5f7e6,0xaabc7cbc581f9a3a,0xf16b3e5f7e5f6de7,0xcc7d88f988af1f2f,0x963ec2499f978b59,0x606e4578b035f2db,0xd78b595f6bc57db7,0x96a6bc57cb3f5e2c,0x6dc1b816aecdd93b,0x81692e0599b5b60e,0xe05a49702182b054,0x210c150c165668ae,0x6be8430344acda5d,0x830e86068622cf5c,0x5a182b03722860b2,0x6436682da5d5b987,0xe1a0b47756845104,0xc512a3bcce7cc3d9,0x6b0f62ec3d12b376,0x5ec3dbab9360ed25,0x989342108622c150,0x86d12426e4210860,0x6867b2f3bc841854,0x30942181a19ec990,0xa23442e69be68f25,0xe2e5e21b578b1b65,0xadb58bb3765ee15c,0x2b076eac1d83b496,0x623e48622c15c8a1,0x82a188b03722860a,0xbfdb1a188b016228,0x7d0ea182a108622c,0x15086512e3908431,0x192ff72f742188af,0xf430125e892ff72f,0x70d6bdda6b37636f,0xda6b1769b07da6b,0x7560ec1da4b31261]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x1,0x2aa53606c4581b11,0x4a2c0d9f83f6bede,0x59eb0367a8259ea4,0xf68ed4da3b11622d,0x8588b4b716c45b8b,0x1164ad759fb3f7f6,0xe0e2fb1779ecbde7,0xbb149a92df6b311f,0xa49291dafa45486d,0x2d20b5f6b68fdc6b,0x5f6d6eadc6bed892,0x8ddbfb8140ed7dad,0xb7f742dfdd0b9f6f,0xf0eda5b536b65f5b,0xd93d6a6dede7b7f7,0x76d6da5b8d696e35,0xd2b4b716d6dadb5b,0x82ef8e11b4b776e3,0x5d2ba52944210860,0x686228606862285f,0xfc602c4508606843,0x34303420544b8e6,0x3e69d085febfdc7b,0x15eed0d0c0d0c15,0x7fb6f5fec4580b4b,0x5eed0e4872185b1f,0x69acb5b6b5769ac9,0xda6b8569accd9ab3,0x576ed3c9d9084218,0x2b03430344a8d8dc,0x8e508430360a8430,0x5606dad0c0d12a35,0x1779a8a11c430127,0x68422546a2ef3439,0x21c863abc592b2d6,0x4a8f5a6b2f64a8d5,0x92b3376ac1da4b31,0x21a0510c0c0802ff,0x201443030590c0c,0x14430302148ec080,0x528d8c0000280b02,0x8005102002960500,0x584c0000081390,0x280b0280b59908b,0xcc62600080a53395,0xe2c6d78ba95e2ddd,0x7bb2f5e28cd78b33,0x5e2c1da4b312a013,0xb88e442109c2709c,0x210888909ce13842,0x1108470902108469,0x589b888e1204e138,0x58131922f522f323,0x97ab0f121ccf4422,0x88e122042384ced,0xccf57ab835eb1957,0xab2f5ea8c57abb16,0xec1d8ab315ea8dc,0xa1987a3561ed3592,0xb2573ec3da1a3346,0x2c3db2ba561edad9,0x2bb973f0ad92b9f6,0x1ed0dc9b656fed95,0xcfc6b64ac3ddabb9,0x6f64d5dcbad79f1a,0xda1b256cac95b2ba,0x564ae2c38b817030,0x5d92b8b742fb5a1b,0xab27e42181a10c15,0x81a181a254452e6a,0x6843054303431143,0x5606dad0c0d81b6,0xb43059321a22f734,0xdc379430542101a2,0x5476108e217da248,0x72037f992b2d64ae,0x15b6b1764acbd92b,0x3360ec1da4b31260]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x13,0x9c2709c2771368a8,0x2e09349114138427,0x8425e6422f32384,0x872611384e735f13,0x9c83c4e1604bdd7e,0xbd522f526179b472,0x397ab0f121c99442,0x108d2111c2408441,0x11c2428847092eb9,0x2aaf5636bd58baf5,0x4f2bd597af5762c1,0xd83b13662bd52498,0xf11cbb8d7e9ca35,0xf5e346bebc5cc0da,0xff1c9df89d69ca27,0x35e346f2c8578b8e,0x7b534c7ca71cc54a,0x1d17abb9c5e3c5e3,0xc5e3c5e2be52db5f,0x4a6e358ba714decd,0xd97b8d762c1d83b8,0xd662e352393009c2,0x139c270842222421,0x9c2709c21088423,0x8481084234844709,0xe6222709c2c098c,0x917a93cbcda191cb,0xd592890e62221104,0x470910211c25fee6,0x22bd5c1af562ebd5,0x97af570abd5d8b07,0x60ec5598af548a50,0xc2739af89c2739af,0x89c25f22719cc55a,0x589c27084e709d26,0x822108889084e138,0x4211084709021084,0x6931364222397ab0,0xf120422088e12204,0x2385c73035eacdd7,0xad715eac5d7ac1f5,0xeaec583b0762acc5,0x7aa43291726d739c,0xd070bf533af360ac,0x85ce720f76179af5,0x5e6bd587b92fb9cb,0xe5cc54a0b97ab257,0x311c2f95eabed81a,0xf561ee606be57daf,0x561ebe52cb5f4a2e,0x35c1b6d62ecdd97b,0x8d8a6c1d83b8d662,0xe352093a89c25e62,0x4d627097eb9af89c,0xa5f2c5e624d22108,0x4bf57ca671098faf,0x965a821090688426,0x1a4613c25fe21085,0x27e222f11704220,0x89e1514a5fa4f0b8,0xbf41faf9636be5d4,0xbf562ecdd97af976,0x2be583af96cebe51,0xf9522132b114c686,0xa84c2c0d084212f,0xa24bfdd864286228,0x606867ac0dc8a182,0xc990b3b68ee6bf86,0x8e84219ea24cedcc,0x3f08433b430967a8,0x921c85fbe636e0dd,0xcb6d772e5ddcb2f7,0x72ccd83b076fecc4,0x9b52ea5be2ffe2ff,0x4b3c5fecff8d157f,0xb53e03f5f2bf59df,0x19da0b676ced81f1,0xa3b3b6c3c68ec757,0xeaff5febfdb0aff6,0x22bfdb0aff622c2d,0xb0aff5fec0d7fb03,0x5fedc57fb115eebe,0x57cb3f5f2d657cb3,0xf5f2cfd8dbaf7eac,0x5decb897b3085eca,0x577b2c1dadb6732a]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x2cc16cc178a5e,0x8c0d7ea93b305b34,0x5b729468b6a34560,0x6bf6d4a51a8da966,0xabe61b4e53855794,0xa7a8bf57e8416bac,0x6daeb1b6b2c5d9bb,0x2f6bae75aeb07692,0xd9c7f18ce58bf60a,0x554be54bf57ca936,0x2fd6597eb4562fd6,0x294a5fac52fd5f6a,0x6594bf5965314c65,0x8a630d53186abcc5,0xfea62a102a6c814f,0x8714a5295e5514a5,0xfabf41ea97eab8bf,0x41faf9636be5d4b1,0xd62ecdd93af9762b,0xe583af96cebe5489,0x73a8b50ebf541af9,0x5f29f57eaf95fabe,0x57eb455f2d7d7eb4,0x5476ce58ea155fab,0xe57eb1d5fa6b58eb,0xf5facf57cb195f2,0xc2d85951632c2ca6,0xb0b622be57caf95f,0x2be587af9606be57,0xcb3f67ebe59faf96,0xc2cfdc5b1b706db5,0x8bb3764ed6dd8b5b,0x60ed6d98b5b51e65,0xc0402c860a051a04,0x2c860a043145810,0xb59a281408280b5,0x1b482c0b5049a416,0x5000b0000959aa8,0x8cc34140728d1416,0xa2110581404acd54,0x5e32fb61af2c0000,0xa580001018c647e,0x637e637e62fe512c,0xdd97f999f983b496,0xce5896b34560bca5,0x1a2d97ea87b51b1d,0x28d16d4b35568a7e,0x7cc34d4d28d868da,0x6d460766abe61ad2,0xe96a70a4f294f517,0xeafd076d75b9b5d6,0x2ee4d42b37732d75,0x99b5d60ed2627911,0x1004017f8100e21,0x88810a5060401408,0x14b038bfd3d801c,0x5fe200000a028042,0x6000282600000400,0xa02c0a03825e2c6,0x2600080a53395eec,0x6d7bba97eac5d7bb,0x2f5eee157bb335ee,0xc1da4b6725f052cd,0x1408a303052cd141,0x60528d14160528d1,0x4145517eb4505808,0x2014e36f0201443,0x30214be40805000,0xa58140028810000b,0x380002c26000002,0x8a380001014a072b,0xc59baf1636bc58da,0xf762ebc60faf1666,0xbc583b496ce57f66,0xb660bc4ff4606bf,0x53ed982d9b4db89e,0xe9468ad057ea67b5,0x2944236a59aaf986,0xd394e145e529ea2f,0xd5fa0ddaeb1b6bac,0x6dfab1766ecbdaeb,0x9d6bac1da4b671fd]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x10c,0xd82b6b4305e36f4,0x3035f6c0da5a9b43,0x54210c0d88ca8e6,0x82842182a10ca254,0x72f7423885f6d7d1,0x2e390be57bb2566e,0xc95e1b6d62ec960f,0xb2573ac1d83b4b66,0x241a00025204800e,0x2ff1000004812048,0x240408800000,0x901126226002409,0x2c0e2ff6c609599,0x81126222c117980,0x90102040827117,0x8e196e18be197e1c,0x2e199b1f60f860ec,0x5598921025264209,0x25264209038091a,0x4be5b78240002520,0x4800a20400024090,0x480811000000,0x12020c5740000240,0x40810209c45ef866,0xf8787862f883f866,0x6bdd83e183b49662,0x445ef2f15eebc5ac,0xf978b3ff3055f6bf,0x5eaafb6b3e5e3e5e,0x2d67cbc581f9a3af,0xbf2fbf3695e3e63e,0xe3fcc457cb1f6125,0x6fcbc581af1606be,0xd78afb5e2be5b7af,0x16b2be59faf1636e,0xdc0b5766ec9dc0c,0x21702d25adb07702,0xd24afd0860a860a8,0x60a842182a256721,0xc0d0860a8959a0b,0x45761e0a181a181a,0x182b03722860b264,0x36682d1623b987e1,0xa3a11441594490e4,0x339f30f65ac3d8bb,0xf532cdd97b0f666,0xe4d83b496624aa06,0x760e029c6de0e2ff,0x52e0e414a8380e00,0xa0380b03800710,0x200000a02805fe00,0x282500000720005,0x160501c814f8313,0x4084022af7636,0xbddd4b1f62ebdd97,0xaf770abdd99af760,0xed25b393128de2ff,0xe36f5fec478d157f,0xa7fe2ffe26be2ffe,0x2ff607c606ced0bf,0x17ff0fab1d5febfd,0x7faff6c2c2d7faff,0x606bfd82aff6debf,0xdb0b0b29ac2da1af,0xf5febdd7fb0b616c,0x6d96b6d62ef6597b,0xd970af6599bd960e,0xd25b3958029668a0,0xb029468a0b2a8bf5,0xa282c040100a71b7,0x828860604297c810,0xa000005000a2040,0x1c00016130000,0x1455c000080a504,0x35e2cdd78b1b5e2c,0x6d7bb175e301578b,0x335e2c1da4b67253]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x860,0x6860a8606842182a,0x181a2547210c450c,0xd0c0d81b6b43059,0x32143037353c3794,0x3054219ea2547610,0x8e217da2487219cf,0x992b2d64adb5dcd8,0x164acbd92b3360ec,0x1dbfb31229000080,0x701cb017f801c008,0x401000017f8380,0x4460003826017f81,0x4010a616cf0000,0x5fe0d000bfc0bfc1,0xc5fedbc4bdd8c540,0x1014a5fac7db9bf,0x562ec7dc2b1f732c,0x7dc2b1f666c7d83b,0x7d6ce4d6abf8bfd8,0x8f1a2affe2ff53bc,0x5fed8f8c678bfd82,0xf181affe33b443c5,0xffc75ace589aff6c,0x2bfd88aff606bfd8,0x2b1967ec55a1aff5,0xfebfdb0aff616bfd,0x7faff5eebfd8cb19,0x782c6db9bf562ef6,0x5c2bd9732f6599bd,0x960f0a5b39632a75,0xf6c057db01696bed,0x7cafd62ad2d7db03,0x62ad7d7db03602be,0xd84a1f5f6be584b1,0x5696c25e0b1561ec,0x25a3b01602be580b,0x15696c0588b15696,0xc0588b23602c5592,0xb01622c5587b0160,0x6be59fb0967ebe59,0xfaf967ec6dc1b6d6,0xaeded93b7b762d6d,0x83b7b692ded569a2,0x2a5606c4581b1153,0x6c0db7b45696c0d8,0x8b0367a87581b6f6,0x8ad2de0b11622d85,0x88b4b622dc588b25,0x622cfd9fb1b786db,0x58bbcf64ef3d99c1,0x760eaad548f20108,0x60a04010860a0402,0x804110a9d5281004,0x2008401000028270,0x80200800014108,0xdb81004218281084,0x32040240e51a289c,0x2e2f75460000042c,0x20000400ee273377,0x3c3731772a1741f7,0x33360ec1da4b3128,0x7430560a844acda5,0xc9b5086068430543,0x5959a2bb06c50c0,0xd0c4581b6b430560,0x6e450c164c86cd05,0xa2c47730fc34168e,0xead08a20afa25472,0x19cf987b2d61ec5d,0x87a9f66ecbd87b9d,0x726c1da4b3126842,0x10c0d88cb89edc84,0x210c0d0c0d086d12,0xe3bc843115fe8602,0x84303430593215fe,0xa75cc97cd0e4bfdc,0x80eabc5a6b2d6dac,0x5da6b2f69ae15a6b,0x9d60ec1da4b311fc]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0xd55aab416,0xaadbda2b4588ed55,0xeab55682d55b4b45,0x68aeadaaae76a6d4,0x5a2b51756c85a1b4,0xb68ac84b7b6f6f2d,0x461eb2d5cab8e1ab,0x17826cbe1ebc77de,0xcc47bc48c1cf1205,0x8c0842c088661a4c,0x51bc8a4240b183e6,0x25c2240b0860a243,0x19c8b02f08581105,0x826052c1c11784bd,0xd8fb8f163cd1c582,0x2f3330161ad2c985,0xe6d0c4260885b452,0x208981598c8c565e,0x6cb579b495e6d5d7,0x9ad166ec9d79b337,0xfac1d79b4931292d,0xf94990b55b72cd06,0x585f6d2e52382b76,0x5668326472b35195,0x9a0cb126a766a3c6,0xded8e3bd9a0b5175,0x726438686bedaebc,0xb87b693155ff8b34,0x765b39d98b4762ed,0x1d67c5d65ed1dd1b,0x7b8124bf84cad0d3,0x1e182e31e5efe68f,0x85e6c3579b476438,0x643860b868ec7dc7,0xe181f9a3b0372386,0xabf59fe1a3fb1e6,0x8f85e785e6d0f0dc,0x7d85fac7d8496bc3,0x715e7e5e6d0fcd45,0x7ebc1f369636cb5b,0xfb496fed5d9bb276,0xfecce00b076fed24,0xb7cf29d3642d0590,0xab3546d45d5b2168,0x6f2da0b715b6dc5a,0x8bab642f05b8b516,0xe2d45d5b21686dc5,0xa8b417aad85a1b51,0x8cecb673b3186ac5,0xe2eb2f86ae8e7bc0,0x91fa730f61ee7398,0x7bb1e726bd538b97,0xab0f682e95cc95ce,0x61eec79c9af55e66,0xfd7ab0f6cae95cc9,0x5cd356cad7730f64,0xab55cc3f0d0fcd1d,0xc9ad35ead9579b47,0x5a2b3dce5e2e2cae,0x5eab35aaacb7305c,0x397ab97ab0f73036,0x1eb2608afb5f6e4d,0x90b077303626b1d9,0xac5c32135061ec3,0xdd9bb3562a8592a9,0xf61ed0d44a854f29,0xbd87b6573f1a592a,0x3d45ac9512b0f686,0xe4cfdb6539a6f5b2,0xba58d2c9587bb530,0x258c45ac379eb063,0xab0f722d0d92b656,0x4ad95cfb25716afe,0x1187909ae060babd,0x60ec95c5abb572ad,0xd5ab438165ee0420,0x8401000014089c0,0x200040108606040,0xe085e02008430,0x30210c0c08430302,0x1086c080480bff8d,0xbc4e15bcacc00000,0x80020080480abc4e,0x1600010142732d73,0x1772b1732f738573,0x3360ec1d7db31285]) = true := by decide +kernel
theorem c176 : R 176 5 (p64 [0x80,0x2008401004010000,0x2827000843050200,0x84305020140208bb,0xc080210c0c080200,0x50423920421818,0x10867a040240e51a,0x289c2e31f6c60401,0x5fe0410bb81000,0x80ca44e65ae66ee,0x62ee5b2e66ee6672,0x659abd769e56a842,0x182b05431144b8d8,0x5c9dd08622843114,0x2ff42ed42188a24b,0xfdb0b97b9c743116,0x22e2d0c464d057fb,0x6f6a311dcc957bb6,0xf71f1de4872185af,0x769acb6c5b2f69ac,0x5da6ad769afe5ecc,0xe3b12cc49ad0c158,0x2a112b3697275421,0x81a2566d2ec1c543,0x3431167ae2e4c86,0xcd05b4bab730fc34,0x168eead0860b4417,0x544a8d55de6aace7,0xcc3d96b0f62ec3d6,0xab3765ec3d83b936,0xed2598919ca4d56,0x4d55aaaffe59a0c9,0x7ba7394a4d56dcb3,0x4193235f766a3cb3,0x41961809c3b351e3,0x6f68b11ecd05a8ba,0xb9321c343602d75a,0x5c3db48b9affc59a,0x3b2d7b6bada3b176,0x8eb4e09b2f68ef1d,0xf7b3126bb305b345,0xb5b94a345b51a2d9,0xaaafdb5982d9a2d1,0xb7d181d1a2b03723,0x660abf59fb0d68f4,0xa51b4da8d16cd57c,0xc3696a369e36f2e3,0xca345a345f517e87,0xd5fae35aeb736bab,0xa5c9b1766ee65aeb,0x336bac1da4b67294]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk book p11u2d1 p11u2d2 181 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem c0 : R 0 8 (p64 [0x17a2ec5c8,0xb73827945a8b3382,0x2c457a0d15a70455,0x8a93f2704538a514,0x68d54ea554728345,0xa3913e954f2a7b4,0xba95406a0d4aa834,0x4ea55136954fcaaf,0x1328352aa7b10a1a,0x433a553f2834fca0,0xd4f60a50699534e7,0xce19e74226c4d49,0x8135a604c09c3386,0x64698cf48973b676,0xd2e9e93b67a4eda2,0x53d2254ea9b9526a,0x4d498933d276d319,0xdb44a98d4fa2f4f6,0x76ceea4b46a97430,0xa4b3b676ceda253b,0x6815049db3aa754e,0xa8213aaa44ca9a73,0xce644d89a958e6b5,0x6398158e604e19e1,0x2b512262cdb88f31,0x6814db98b36e8d4c,0x5a4b11a22d04a875,0x3e62d1ca87316a1c,0x4498b49621d19885,0x36e814dba0b46299,0xcdba3536e6dd25a3,0x54ba8c42f9b757e6,0xdce39b704a024ca9,0xa73ce7c5739b15ce,0x9fd739ad35e6bd28,0xa152c0106205189c,0x50fe8c43e9c50f61,0xe4fa87738a7d5249,0xc50ea8c4399fb0e2,0x1bcfd86d0d67d434,0x8673ea87c3286346,0x28c430a310be8c51,0xaaf50928c4faa313,0xea87d18a0504601c,0x285d04216c2c995,0x34e79ce89b13426b,0xcd69af35e944e485,0x70aa5ee14cc59b70,0xa262cf29b73166dd,0x5798b54613ce69bd,0x50ea7cc5a3950e62,0xd4384d50ea8d2a9f,0x94aa6dd029b74169,0x2d2e9b746a6dcdba,0x4b36e8c51aaf557e,0x6dce3a87546834ca,0x9fd3ceb7d739c35c,0xe6a573a2b302605e,0x79ab2b533666c259,0xeb376a14cd9cb3d2,0x72d4299b3ca754cd,0x9bb57e6ed4299b39,0x67a4e5a85336a7cd,0xe9f9376afcedabf3,0x968955fa35092afc,0xeda0544a6f4ed9d5,0x3f66f50f9fb08e65,0x4d3b4f3226c4d4b4,0xf35ab1cc0b4f3027,0xcd595a845086104,0x1f9d507a6e4ea83b,0x3aa6e4eaa1f0720d,0xc1a8330620bd3d9d,0x505a0ad3d8293aa8,0x7c13a9f3aaa8cea8,0x25046a8cea82103e,0x8d4ea9d53aa754ea,0xa1f3aa814ea80300,0x2654f69e73226c4d,0x98135a604c09c33,0x56604c096001d3a6,0x6c0ca2f02e74cea,0x8153a6794ea81302,0x2754e9a2f41a8bc0,0x7a0d45e8e50680d3,0xaa834fda0d45e834,0x5a3541a8d4ea809,0xe01506a2f4728b,0xd029fb45e7ed179d,0x5006004caa294de6,0x44d8a03302a6ce19,0xc3302604e1a3f2cb]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x2fea7cb,0xf9e531642cbf9e52,0xfa79502a9d2fe794,0xf4a5d2fe794bf97f,0x3165f4be9e52fe7a,0x4df9d93ca894be97,0xd2fa394bf99b37e6,0x24e08a72fa5fcdca,0x938a6f4cd97d312,0x5f4dc9d343e70d0f,0x9a73ce744d89a143,0xe6b4c09814ce724b,0x58be9092fa6dcc59,0x8b40a5f4f298b472,0x5f4dd90720a5f543,0xa3953e62d1c97d37,0x698ccfa0d3165f54,0x9a874621cd4398b4,0xa5f5059bb44a98d,0x6199f43e835579bb,0x31667cc583545e65,0x4d3ad33e2b9cd4ad,0x3206b4cd69813027,0xcd596597d2025f4,0xf28ff2fa62cbea0b,0x3168e4bea931fa7e,0x4be98b4728154e97,0xd3caa4d2e97d4727,0xe47d97d472a1d1ca,0x9f50e38d438d94aa,0x8cd2a98b316a4cc5,0x9fb316afcc599f50,0xe0cd0699534eb4cd,0x89e7322b4cd0ad33,0x5a6bcd7a513925ac,0x5f4be8f936e62d1c,0x97d41662d1c97d3c,0xa6ecee9fb2fa62d4,0x397d53e8b4dda633,0x3e834c5a392faa7c,0xc5a0550e8d549a87,0xe2a1cdda853168e,0x4cfa193168e4dda8,0x5526974cfa1f45e3,0xdc18a2f32a69d699,0x913626a569b695a6,0x604c09813866acbd,0xc7aa0b1e63c51c8e,0xf1da3ac748e71ca8,0xe4718d71868644ea,0x391c224c4486f09a,0xa146fa191ba0bc07,0x99534e79cc89b135,0x2604f798130270cd,0x58e199b33636ced9,0xbb4ba66ce59e9396,0x974cd9e53aa66cdd,0x8d937635ccda6369,0x6a14de89b37666ce,0xda4b39689525a350,0xdaa8ce59bb396a14,0xdda0537a6ecea9d5,0x37a87cea8d532a69,0xd379913626a5639a,0xd58e605639813866,0xacad4df8d337e795,0x448d137e33c669e9,0x1966fcf49bf1927e,0x4dfa6346a9551c9e,0x918e8e4629bf3ca7,0xe533a5501a98d2aa,0x63186a2531b4b50a,0x8352aa6351298c43,0x86b4aa7a4f4a0d4c,0x60b5069953da79cf,0x39e75766c5099813,0x5a604c09c33565c2,0x624c48c138a67d0c,0x98937a2fd0d9893b,0xe864c49e533e8ccc,0xfa193126f5069f95,0x5e264cf98945e8cc,0xfa9f93be87d19a35,0x37a67cef99f3be87,0xccfa050567ecefa1,0xf45e974ca9a76526,0x44d89a96528acc09,0x813866ad94b112b5]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xbf9e53ca544a2,0x97d2865fccd92924,0xe47c8e97f2fa4247,0xf97d1ea5fccda891,0xa26245a8b32fa814,0xb4967472a74be965,0x4723bcbf9e533697,0x5449632c257cc4a1,0x92ba56cac9572fa5,0xfd3189110614ccd9,0x7d3125f42281d32a,0x69cf39912aa54cd8,0x9a93026b4c098138,0x66acd10c5a352fe7,0x94be9e540aa74bf9,0xe5336974bf9e53b2,0x99cbf9e52fe794f2,0x98b2fa5f4f297f33,0x66fcec97f2fa5f4b,0xea0b2fe66cdf9893,0x825f4bf9e9316204,0xc599b2fa624be843,0x3a687ccaa1f3fa86,0x4f89b135287cd698,0x130270cd59659513,0x1662d02a0b36e504,0xc593d24a46cc59b7,0x3166dd0298b29e3e,0x47998b1b633c608b,0x136e6dc4b9b74626,0xdcdba0536e82cf5a,0x2529a52ce3a494a6,0xabc259b738e6dc20,0x81b32a69cf399136,0x26a4ff9ff3026b4c,0x9813866acad4dba,0x553ea74be9e5316,0x81502a9d2fa794ed,0xa5d2fa814e2a0529,0x251cbe9e528a5f4c,0x5a0541662c9f97d2,0x7648c8c97d3165f5,0x59b71e25f4ed8cd,0x38a2bcc598b3b662,0xce287f3167acc599,0xf3160fc0ca493626,0x551e9e73229254ca,0x4935a604c09c3356,0x61a50cf294127e97,0x4909173ca8e51ca3,0x91dea7d2e8cb4322,0xb502a354ba8d43ea,0xaf50a9750fa0507a,0x5cca9a73ce644d8,0x9a95ee85cc098138,0x66ac70ccd99b27a4,0xecdda5d3367a578a,0x253aa7a4dda93376,0x3accd9cb3d272d2e,0x99b53e6f4559bb33,0x676d259cb44a92d1,0xa87b54672cdd9cb5,0xa6ed029bd376754,0xea9bd43e7549c995,0x34e79cc89b1352b1,0xcd6ac7302b1cc09c,0x335656a78c9b9bf3,0xca4d49993140a7a4,0x97a0553a6fcf292d,0x2566fcf292924e6f,0xc929233d2484df9e,0x95e28948a9bf20e3,0xf4ee8e937e7a4df8,0xc917e2a4f49cb3d2,0x2343c84f3d27a4eb,0x9e907604c0899532,0xa654caa6f3226c4d,0x498135a604c09c33,0xc25d847c8e9d9236,0x464e29173b27548a,0x9d93ca894829f93f,0x639cec9d53f286cf,0xca1b4327e4899c53,0x9a754459f50ee735,0xda494628d4ea9c5,0x40e71503a1f38a81,0x4ea9d540e87cea91,0x14ce43cca9fd3ce6,0x44d89a96568acc09,0x816566ad9590d2e1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk book p11u2d0 p11u2d1 24 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem c0 : R 0 1 (p64 [0xbc2d0ac297ac2758,0xc2508c2107c1d06c,0x1905e8f054130440,0xf7ae910340b02407,0x15eb6f5eb00c011,0x6c6d2b4571dc6f11,0xc7311c47224711b8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [1, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [14, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361582247487183155 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127487__k14

open PEqualNP.Outside.V_meta_127487__k14 in
theorem PEqualNP.Outside.V_meta_127487__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361582247487183155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361582247487183155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  refine ⟨upper14, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h10 : b ≤ 10
  · apply ExactFront.close10u3
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
  ·
    apply ExactFront.close11u2
    exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩
