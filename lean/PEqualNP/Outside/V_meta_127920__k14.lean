import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127920__k14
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
def target : Nat := 18446472511383402755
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
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 9 u).words 62 (rootState 9 u).bin = true := by
      change Matrix.binateCliqueM roots 62 9 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [4, 12, 44]) run (by decide +kernel)
    have two : successiveDrops target 0 [4, 12, 44] = 2 := by decide +kernel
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
  let xs := maskWords roots (Nat.land (Nat.shiftRight code 3) 63) ++ extras dict 5 (Nat.shiftRight code 9)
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
def B : Codebook := ⟨[], (N (N (N (L 0x7) (L 0x2c30200) (L 0x7b) (L 0x182092c) (L 0x2dae200) (L 0x15d2480) Z Z) (N (L 0x33) (L 0x10f) (L 0x15b) (L 0x2e38200) (L 0x921830) (L 0x232c920) Z Z) (N (L 0x83) (L 0x117) (L 0x14c2480) (L 0x922c30) (L 0x16c2280) (L 0x2c31820) Z Z) (N (L 0x103) (L 0x2c3) (L 0x2aa2984) (L 0xf7) (L 0x22c8200) Z Z Z) (N (L 0x8f) (L 0x2dae280) (L 0x432ca0) (L 0x2dae2c0) (L 0x2c31800) Z Z Z) (N (L 0xa7) (L 0x24b) (L 0x2fae9a0) (L 0x230a20) (L 0xbf) Z Z Z) (N (L 0x213) (L 0x483) (L 0x196da38) (L 0x29e1840) (L 0x32ca20) Z Z Z) (N (L 0x147) (L 0x9218c0) (L 0x12c2280) (L 0x14c2280) (L 0x92ca30) Z Z Z)) (N (N (L 0xb) (L 0x203) (L 0x22b) (L 0x24c9240) (L 0x2e3862c) (L 0x1820a2c) Z Z) (N (L 0x27) (L 0x2a3) (L 0xa21840) (L 0x404920) (L 0x921870) (L 0x24c5440) Z Z) (N (L 0x4b) (L 0x1a3) (L 0x2aa2c30) (L 0x29822c8) (L 0x16c8200) (L 0x2d2c900) Z Z) (N (L 0x113) (L 0x14d2480) (L 0x920a38) (L 0x273) (L 0x24c1240) Z Z Z) (N (L 0x37) (L 0x193) (L 0x2c30900) (L 0x2dae9a0) (L 0x2d34304) Z Z Z) (N (L 0x304920) (L 0x1d3) (L 0x12f) (L 0xa20930) (L 0x131) Z Z Z) (N (L 0x143) (L 0x77) (L 0x2c2c200) (L 0xef) (L 0x32d820) Z Z Z) (N (L 0x29a2c30) (L 0x19e69a0) (L 0x6f) (L 0x14d2400) (L 0x92ca38) Z Z Z)) (N (N (L 0xf) (L 0x2fae280) (L 0x323) (L 0x2c30504) (L 0x61) (L 0x1872c30) Z Z) (N (L 0x43) (L 0x253) (L 0x50432c) (L 0x534920) (L 0xa21804) (L 0x25869a0) Z Z) (N (L 0x3b) (L 0x1e3) (L 0xeb) (L 0x29a2e38) (L 0x192ca38) (L 0x2eae9a0) Z Z) (N (L 0x93) (L 0x9f) (L 0x1441820) (L 0x363) (L 0x24d0400) Z Z Z) (N (L 0x123) (L 0x504920) (L 0x2e38a20) (L 0x2e2c200) (L 0x2d34500) Z Z Z) (N (L 0xa20904) (L 0x247) (L 0x313) (L 0xa20934) (L 0x1bb) Z Z Z) (N (L 0xb3) (L 0x2c30920) (L 0x197) (L 0x19b) (L 0x438a20) Z Z Z) (N (L 0x12b) (L 0x2430400) (L 0x393) (L 0x19e2980) (L 0xa22d34) Z Z Z)) (N (N (L 0x1b) (L 0x14b) (L 0x1a6d344) (L 0x14f) (L 0x18f) (L 0x18e2ca0) Z Z) (N (L 0x47) (L 0xd3) (L 0x16b) (L 0x19c6980) (L 0xa2c344) (L 0x26c1240) Z Z) (N (L 0x107) (L 0xbb) (L 0x1b3) (L 0x2aaed34) (L 0x19c2980) (L 0x2f2c2c0) Z Z) (N (L 0x2f) (L 0xcb) (L 0xfb) (L 0x431820) (L 0x25d1440) Z Z Z) (N (L 0x921840) (L 0x19e6980) (L 0x21b) (L 0x2e38a2c) (L 0x2e38a00) Z Z Z) (N (L 0x207) (L 0x1cb) (L 0x29a1800) (L 0x12c2480) (L 0x1eb) Z Z Z) (N (L 0x243) (L 0x2d34504) (L 0x22824d0) (L 0x2b3) (L 0x4412c8) Z Z Z) (N (L 0x163) (L 0x287) (L 0x603) (L 0x2430200) (L 0x1204920) Z Z Z)) (N (N (L 0x13) (L 0x283) (L 0x13b) (L 0x3a3) (L 0x353) (L 0x1a71240) Z Z) (N (L 0x1f) (L 0x22c9240) (L 0xdb) (L 0x2c30404) (L 0x12414c0) (L 0x2982430) Z Z) (N (L 0x63) (L 0xf3) (L 0x227) (L 0x2c30440) (L 0x1a6d944) (L 0x2fae480) Z Z) (N (L 0xa3) (L 0x638a20) (L 0x1a7) (L 0x12c8200) (L 0x29a1840) Z Z Z) (N (L 0xab) (L 0x3f) (L 0x3c3) (L 0x1f3) (L 0x2eae384) Z Z Z) (N (L 0x1c3) (L 0x24d1440) (L 0xcf) (L 0x19e6984) (L 0x333) Z Z Z) (N (L 0x183) (L 0x293) (L 0x23cd344) (L 0x30b) (L 0x4d2480) Z Z Z) (N (L 0x67) (L 0xa30200) (L 0x29aee38) (L 0x26c9240) (L 0x12404d0) Z Z Z)) (N (N (L 0x17) (L 0x6b) (L 0x157) (L 0x1a2c304) (L 0x304430) (L 0x1a71800) Z Z) (N (L 0x53) (L 0x303) (L 0x200430) (L 0x2ca2984) (L 0x13ce400) (L 0x2a30200) Z Z) (N (L 0x8b) (L 0x2d34920) (L 0x241820) (L 0x2d34900) (L 0x1ac2280) (L 0x2fae980) Z Z) (N (L 0x5b) (L 0x1241820) (L 0x307) (L 0x14ca280) (L 0x29e5944) Z Z Z) (N (L 0x223) (L 0x430a20) (L 0x413) (L 0x217) (L 0x2fac900) Z Z Z) (N (L 0x127) (L 0x233) (L 0x28b) (L 0x1a72c30) (L 0x2414d0) Z Z Z) (N (L 0x133) (L 0x503) (L 0x24822c8) (L 0x220904) (L 0x630a20) Z Z Z) (N (L 0xc7) (L 0x14412c8) (L 0x2cae280) (L 0x2c30a00) (L 0x1242400) Z Z Z)) (N (N (L 0x23) (L 0xe3) (L 0x423) (L 0x24c1440) (L 0x305820) (L 0x1aca280) Z Z) (N (L 0x2c30400) (L 0x1820904) (L 0xa30400) (L 0x1e7) (L 0x14c6480) (L 0x2c30220) Z Z) (N (L 0x4f) (L 0x187) (L 0x13ce384) (L 0xd) (L 0x1ae2c30) Z Z Z) (N (L 0x9b) (L 0xe7) (L 0x23869a0) (L 0x2c30304) (L 0x2c2c920) Z Z Z) (N (L 0xc3) (L 0xb7) (L 0x32c920) (L 0x2d3) (L 0x2fae384) Z Z Z) (N (L 0x73) (L 0xaf) (L 0x443) (L 0x23c9240) (L 0x2ca280) Z Z Z) (N (L 0x153) (L 0x403) (L 0x137) (L 0x238a20) (L 0x634920) Z Z Z) (N (L 0x20b) (L 0x2c30a20) (L 0x2fae2c0) (L 0x2c71440) (L 0x14402c8) Z Z Z)) (N (N (L 0x2b) (L 0x5f) (L 0x12414d0) (L 0x2d2c200) (L 0x62c200) (L 0x22c1240) Z Z) (N (L 0x87) (L 0x2f2c200) (L 0x343) (L 0x221840) (L 0x15c6584) (L 0x2c31240) Z Z) (N (L 0x10b) (L 0x263) (L 0x18412c8) (L 0x4d) (L 0x2282430) Z Z Z) (N (L 0x57) (L 0x1c7) (L 0x167) (L 0x2c30a2c) (L 0x2c31440) Z Z Z) (N (L 0x97) (L 0x173) (L 0x920a30) (L 0x2e3) (L 0x31) Z Z Z) (N (L 0x12ca280) (L 0x18b) (L 0xa2c304) (L 0x2471440) (L 0x32ca00) Z Z Z) (N (L 0x11b) (L 0x2eae280) (L 0x1ab) (L 0x40432c) (L 0x922e38) Z Z Z) (N (L 0x383) (L 0x430920) (L 0xd7) (L 0x2dac900) (L 0x15c2480) Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xf0f0f0f0f0f0f0f) (L 0x3030303ffffffff) (L 0x303000003030000) (L 0x30f030f030f030f) (L 0xab03aa00ab03aa00) Z Z Z) (N (L 0xfffff0f000000000) (L 0xfffffcfccccccccc) (L 0xfcfcfcfcfc00fc00) (L 0xaaaa000000000000) (L 0xf3fff3fff3fff3ff) Z Z Z) (N (L 0xfaf0faf0faf0faf0) (L 0xffffaa00ffffaa00) (L 0x3333000033330000) (L 0xfc00cc00fc00cc00) (L 0xff030000ff030000) Z Z Z) (N (L 0xfffffffff0f0f0f0) (L 0xf3f3f3f303030303) (L 0xff03ff03ff03ff03) (L 0xfffcf0f0fffcf0f0) (L 0xffff555555555555) Z Z Z) (N (L 0xff00ff0000000000) (L 0xfcfcf0f0fcfcf0f0) (L 0xf0f0f0f) (L 0xfffffa00fa00fa00) Z Z Z Z) (N (L 0x3ff03ff03ff03ff) (L 0xff00fc00ff00fc00) (L 0xccccffffccccffff) (L 0xf0f03030f0f) Z Z Z Z) (N (L 0x5555555555555555) (L 0xf0f0f000f0f0f) (L 0xfcfcfcfc0c0c0c0c) (L 0x133013301330133) Z Z Z Z) (N (L 0xf0f0f0f0) (L 0xfcfcfcfcf0f0f0f0) (L 0x50f050f050f) (L 0x5ff05ff00000000) Z Z Z Z)) (N (N (L 0xfcfcfcfcfcfcfcfc) (L 0xfffff0f0ffff0000) (L 0x3030f0f03030f0f) (L 0x505050505050505) (L 0xab03ab03ab03ab03) Z Z Z) (N (L 0xff000000ff000000) (L 0xfffffcfcfffffcfc) (L 0xff00ff00ff000000) (L 0xababaaaaababaaaa) (L 0xfa00aa00fa00aa00) Z Z Z) (N (L 0xfc00fc00fc00fc00) (L 0xffffffffcccccccc) (L 0x55ff55ff55ff55ff) (L 0xfcccfcccf000f000) (L 0xff0f0f0fff0f0f0f) Z Z Z) (N (L 0xf0f00000f0f) (L 0xfcccfcccfcccfccc) (L 0xffff0f0f0f0f0f0f) (L 0xffff0000cccc0000) (L 0xffffaaaaababaaaa) Z Z Z) (N (L 0xffffaaaaffffaaaa) (L 0xfcfcfcfccccccccc) (L 0x30300000303) (L 0xffffffff00000f0f) Z Z Z Z) (N (L 0xffffcccccccccccc) (L 0xffffcccc00000000) (L 0xf0f0f0f0fffff0f0) (L 0xf0f33333f3f) Z Z Z Z) (N (L 0xf3f3f3f3f3f3f3f3) (L 0x103010301030103) (L 0xfcfcfcfcfcfc0000) (L 0x200020002000200) Z Z Z Z) (N (L 0xf000f00ff00ff00) (L 0xffff0000f0f00000) (L 0xa0aaaaaaaaa) (L 0x5ff05ff0fff0fff) Z Z Z Z)) (N (N (L 0x303030303030303) (L 0x30303030303) (L 0xa0a0a0afafafafa) (L 0x5050f0f05050f0f) (L 0xcdcfcdcfcdcfcdcf) Z Z Z) (N (L 0xffffffffffff0000) (L 0x707070707070707) (L 0xffffaa00aa00aa00) (L 0xf0f00000f0f00000) (L 0xfaf0aa00faf0aa00) Z Z Z) (N (L 0xff00ff00ff00ff) (L 0xffff) (L 0xf8f0f8f0f8f0f8f0) (L 0xff00f000f000f000) (L 0xffff0000fffff0f0) Z Z Z) (N (L 0xfcfcfcfc00000000) (L 0xfcfc0000fcfc0000) (L 0xfffff000f000f000) (L 0xffffc0c0ffffc0c0) (L 0xffffccccfcfccccc) Z Z Z) (N (L 0xffffffff0f0f0f0f) (L 0xffff0303ffff0303) (L 0xff03ff00ff03ff) (L 0xffffffff0f0f0000) Z Z Z Z) (N (L 0xa0a0a0a0a0a0a0a) (L 0x7ff07ff07ff07ff) (L 0xf0f0f0f0ffffffff) (L 0xfff00000fff) Z Z Z Z) (N (L 0xfff0fff0fff0fff0) (L 0x333033303330333) (L 0xfeccfeccfeccfecc) (L 0x30303030303ffff) Z Z Z Z) (N (L 0xffffaaaaaaaaaaaa) (L 0xffff0f0fffff0f0f) (L 0xf0f000f0f0f) (L 0x5ff05ffffffffff) Z Z Z Z)) (N (N (L 0xffff000000000000) (L 0xf00ff00ff00) (L 0xc0c0c0c0c0c0c0c0) (L 0x5050f0f0f0f0f0f) (L 0xcdffcdffcdffcdff) Z Z Z) (N (L 0xfa00fa00fa00fa00) (L 0x8800880088008800) (L 0xffffff00ffff0000) (L 0xf0f0f0f0f0f00000) (L 0xfafaaaaafafaaaaa) Z Z Z) (N (L 0xf0f0f0f0f0f) (L 0xccffccffccffccff) (L 0xfaf0faf0f0f0f0f0) (L 0xff00fa00fa00fa00) (L 0xffff030300000000) Z Z Z) (N (L 0xffffff00ff00ff00) (L 0xfffffcfc00000000) (L 0xfffff000fffff000) (L 0xffffcc00ffffcc00) (L 0xfffff0f0f3f3f0f0) Z Z Z) (N (L 0xffccffccffccffcc) (L 0xffffff0000000000) (L 0x202020202020202) (L 0xfffffffff000f000) Z Z Z Z) (N (L 0xff00aa00ff00aa00) (L 0xffff000003030000) (L 0xf3f0f3f0f3f0f3f0) (L 0x30f0f00030f0f) Z Z Z Z) (N (L 0xcccccccc00000000) (L 0xc0c0c0cfcfcfcfc) (L 0xff030303ff030303) (L 0x33303330fff0fff) Z Z Z Z) (N (L 0xfffffafafafafafa) (L 0xffffffff03030303) (L 0xf0f00ff0fff) (L 0xa0a0a0aaaaaaaaa) Z Z Z Z)) (N (N (L 0xaa00aa00aa00aa00) (L 0xf800f800f800f800) (L 0xc8c8c8c8c8c8c8c8) (L 0x50f050f0f0f0f0f) (L 0xf0f0fcfcfcfcfcfc) Z Z Z) (N (L 0x3333333333333333) (L 0xaa00aa0000000000) (L 0x30333333333) (L 0xf0f0fafafafafafa) (L 0xff000300ff000300) Z Z Z) (N (L 0xf0fffffffff) (L 0xfffcfffcfffcfffc) (L 0xfafaf0f0f0f0f0f0) (L 0xffcc0000ffcc0000) (L 0xffff0303ffffffff) Z Z Z) (N (L 0xffff0000ffff) (L 0xf0f0f0f00000000) (L 0xfffff0f0ff00f000) (L 0xffffccccff00cc00) (L 0xfffffcfc0c0c0c0c) Z Z Z) (N (L 0x50f050f050f050f) (L 0xffffff00ffffff00) (L 0x303030300000000) (L 0xfffff0f0) Z Z Z Z) (N (L 0xf8f8f8f8f8f8f8f8) (L 0xfffff3f303030303) (L 0xfa00fa0000000000) (L 0xf030f000f030f) Z Z Z Z) (N (L 0xffff0000ffffffff) (L 0xf0f00000f0f0000) (L 0xfff0fff0ff00ff00) (L 0x40c040c040c040c) Z Z Z Z) (N (L 0xfffffff0ff00ff00) (L 0xffffffffff000000) (L 0xfff0fff0fff) (L 0xf0f000000000000) Z Z Z Z)) (N (N (L 0xfafafafafafafafa) (L 0xfefcfefcfefcfefc) (L 0xf300f300f300f300) (L 0x70f070f070f070f) (L 0xf3f3f0f0f3f3f0f0) Z Z Z) (N (L 0xffffccccffffcccc) (L 0xeecceecceecceecc) (L 0x303ffffffff) (L 0xfa00fa00f000f000) (L 0xff00c000ff00c000) Z Z Z) (N (L 0xc0c0c0c0c0c0c0c) (L 0xc0cfcfcfcfc) (L 0xfafafafaf0f0f0f0) (L 0xffccaa88ffccaa88) (L 0xffff050f050f050f) Z Z Z) (N (L 0x8888888888888888) (L 0xa8a8a8a8a8a8a8a8) (L 0xfffff0f0fff0f0f0) (L 0xffffccccffcccccc) (L 0xffffffff03030000) Z Z Z) (N (L 0xf0f0f0fffffffff) (L 0xffff0000) (L 0x30303030f0f0f0f) (L 0x3030000ffff) Z Z Z Z) (N (L 0xfff0fff0fff0fff) (L 0xffffffff0000ffff) (L 0xfaf0faf000000000) (L 0xff05ff05ff05ff) Z Z Z Z) (N (L 0xffff030303030303) (L 0xa800a800a800a800) (L 0xfffc0000fffc0000) (L 0x4cc04cc04cc04cc) Z Z Z Z) (N (L 0xaaaaaaaa00000000) (L 0xa0a0a0a0a0a) (L 0xaaaaaaaaaaaa) (L 0xf0f0c0c0c0c0c0c) Z Z Z Z)) (N (N (L 0xfffff0f0fffff0f0) (L 0xffccccccffcccccc) (L 0xfafaf0f0fafaf0f0) (L 0xc0c0c0ccccccccc) (L 0xf3f3f3f300000000) Z Z Z) (N (L 0xffffffff) (L 0xf0fff0fff0fff0ff) (L 0x333300003333) (L 0xfaaafaaafaaafaaa) (L 0xff00ff00f000f000) Z Z Z) (N (L 0xf000f000f000f000) (L 0xffff00000000) (L 0xfcf0fcf0fcf0fcf0) (L 0xfff0fcf0fff0fcf0) (L 0xffff05ff05ff05ff) Z Z Z) (N (L 0xffffffffff00ff00) (L 0xaaa0aaa0aaa0aaa0) (L 0xfffffaf0faf0faf0) (L 0xfffff0f0ccccc0c0) (L 0xfffffffff0f00000) Z Z Z) (N (L 0xfffffcfcfcfcfcfc) (L 0xffffffffffff) (L 0xa000a000a000a00) (L 0x5ff05ff05ff) Z Z Z Z) (N (L 0xffff0000ff000000) (L 0xa0afafafafa) (L 0xfafafafaaaaaaaaa) (L 0xff0fff0fff0fff) Z Z Z Z) (N (L 0xff0fff00ff0fff) (L 0xaaaa0000aaaa0000) (L 0xffff0f0fffffffff) (L 0x50f050f00000000) Z Z Z Z) (N (L 0xcccc0000cccc0000) (L 0xf0f0000ffff) (L 0xfcfcfcfcfcfc) (L 0xf0f0f0f0f0fffff) Z Z Z Z)) (N (N (L 0xfffff0f0f0f0f0f0) (L 0xffcceeccffcceecc) (L 0xfafafafa00000000) (L 0xf0f0f0f00000f0f) (L 0xf3f3f3f333333333) Z Z Z) (N (L 0xf0f0f0f000000000) (L 0xfff0f0f0fff0f0f0) (L 0x303030333333333) (L 0xfafafafafa00fa00) (L 0xff00ff0fff00ff0f) Z Z Z) (N (L 0xff00f000ff00f000) (L 0x3300330033003300) (L 0xfcfcccccfcfccccc) (L 0xfff0fff0f0f0f0f0) (L 0xffff0f0f00000f0f) Z Z Z) (N (L 0x5ff05ff05ff05ff) (L 0xaaaaaa00aaaaaa00) (L 0xfffffffffcfcfcfc) (L 0xfffff0f0fcfcf0f0) (L 0xfffffffffffff0f0) Z Z Z) (N (L 0xcc00cc00cc00cc00) (L 0xfcfffcfffcfffcff) (L 0xc800c800c800c800) (L 0xc0ccccccccc) Z Z Z Z) (N (L 0x300030003000300) (L 0xc0c0c0c0c0c) (L 0xfcfc000000000000) (L 0xff33ff00ff33ff) Z Z Z Z) (N (L 0xff00cc00ff00cc00) (L 0xc8c0c8c0c8c0c8c0) (L 0xfffffcfcffff0000) (L 0x50f050fffffffff) Z Z Z Z) (N (L 0xf000f000f000f00) (L 0xffffff00ffffff) (L 0x303030303ff03ff) (L 0xab00aa00ab00aa00) Z Z Z Z)))
def p10u3d0 := pageBank E 13 1 9 (L 0x1fb)
def p10u3d1 := pageBank E 12 22 15 (N (L (p [0x3bf62fcc2fd8,0x5eb1be67fe8f7d3b,0xfa76f49fe93dd03f,0xa07b46fe8df563f2])) (L (p [0x4fd97f,0xb43f6cfecafd8ffb])) Z Z Z Z Z Z)
def p10u3d2 := pageBank E 11 155 26 (N (N (L (p [0xd48fa81,0x41be20d2c7a8181b,0xe200197a8341fe90,0xd00fa41063f20b18,0xfc84063f21918fc8,0x2863f20718fc8386,0x3f20218fc80863e2])) (L (p [0xe025ec0,0x71fb0047fe80023,0xf300497c80025fb0,0x202fcc0007fa0401,0x7ac2c05eb020dfac,0x2805eb02097ac080,0xbe30201fa80007ea])) Z Z Z Z Z Z) (N (L (p [0x1006fe82,0x81bfa0e06fa80123,0xfa0506fc800b1fa0,0x206fa8181bf20d07,0xfe43403f90406fa8,0x2c1bea1006fa8641,0xbea0a06fa81c1bea])) (L (p [0x11fb0,0x476c00cffa0029,0xfe8004dfa0050fe8,0x101fa07025ec640,0xfdb000c7ec0035fa])) Z Z Z Z Z Z) (L (p [0x107fe40,0x43bf90109fe41003,0xda0b00f6804bbda2,0x300f682803da0e00,0xf681403d20120768,0x42dca0107f64000,0x3f90406fe82c1bfa])) (L (p [0x4f09ee95,0x27ba0400fe82c03,0xfa1000f686403da0,0x2efe80047fa0a00,0xfe81c03da0500fc8,0x81fa0200f68080,0x3ca0600f48002dea])) (L (p [0xe09fe81,0x427b20209fe80827,0xea0609fc8009ffa0,0x2a7e81027ba0b09,0xee84027ba1909ee8,0x1c27ba0e09ee8082,0x7ba0209ea81827b2])) (L (p [0x70ede83,0x83b7a050efc8083b,0xea0054fe8403b7a1,0x90ede874af7a6e0e,0xde8143b72020ede8,0x83b6a060edcaa43,0xb7a0a09ee81c27fa])) (L (p [0x707be83,0x81efa0f333e8d41e,0xfa0507bc8081efa0,0x207ba8181ef20f1c,0xbeaac1efa040ede8,0x2c3b7a190efe800a,0xffa00377e8283b7a])) (L (p [0x67cc0,0x185f20407be82c1e,0xfa1007be8641efa0,0x707fe8381ffa0033,0x7e8006bfa0207fe8,0x81fea0607fc8007,0x3fa0055fe8281efa])))
def p10u3d3 := pageBank E 10 279 34 (N (N (L (p [0xd01fa,0x4000007e9000818f,0xc8002063d200008c,0xfc83810637232071,0x8f48006063f21c04,0x18dc800e063f2001,0x218fc8200863e216,0x218f88106c63e21,0x40218f88104863e2])) (L (p [0x23023e,0x8000501f90e0400d,0x68008c0fda001800,0xf68004403d200920,0xfc4004803da0405,0xf48000881da080,0x200f28580803ca04,0x1b00f28500803ca0,0x41200f28101403c2])) (L (p [0x40d5e,0x8006435da000e33d,0xe80001e1fa000447,0xde800004bf200001,0x4fe8000925f20005,0x1fc8000061fa000,0x233fa80008a7ea00,0x220fa8000901ea0,0x214fa8000925e2])) Z Z Z Z Z) (N (L (p [0xb197a,0x8002865ea003202f,0x8820341ee90e0d07,0xfa400d41be90c0d0,0x7f8400c81fe9000d,0x1cfa4203403e9160,0xd00fa4008c1be914,0xd00fa46a4403e90,0xa0d00f84696003e9])) (L (p [0x1c0409ce,0x8000c27b9080209e,0xa8580827aa041b09,0xeab400827aa04030,0x9ea4000c27a9044f,0x9e68113c278a006,0x809ee8115027aa0c,0x5409ec8002003da0,0x133fe40004a7f9])) (L (p [0x29fa000,0x80a768000029da00,0x5f7c8001ccf7a0,0x750f6800006ffa])) Z Z Z Z Z) (N (L (p [0x40d00f2,0x4303403d1000001f,0xe400201bea000806,0xf280034a7e9000d1,0x37a4003543e90e04,0x6da8c81c1bca001,0x806fa8003435e900,0x1106f8800301be20,0xc0d2c788001065ea])) (L (p [0x41209ea,0x8101427a20068017,0xa8100c27e9000309,0xfa4003027b200c20,0x9fc400089fda0002,0x27f280000d1fa000,0x22a7a80018a9f200,0x809ee80020279a0,0xe0409ce8c81c279a])) Z Z Z Z Z Z) (N (L (p [0xc06fc,0x80018b1f2080d07b,0xe470341fe9003506,0xfe410341fe90c0d0,0x7fc4003473f9080d,0xfe4583403f9200,0xd00f64008c1bf914,0xd00fe4024403f90,0xa0d00fc4016003f9])) (L (p [0x120ede,0x810143b72041b0ed,0xa81074af6adc020e,0xda810483b6a04050,0xed8800303b720018,0x9ee8004c35f9003,0x809ee8004427b200,0x1209ee8101427b20,0x309fe4500827aa])) Z Z Z Z Z Z) (N (L (p [0xb00fe,0x4004003d9000a00f,0xe4001c03d9000500,0xfc4000803d900020,0xf24001803d1000d,0x29fe400344df91c0,0x406da800e01bea00,0x1106fc800481bea0,0x40506f880008b1ea])) (L (p [0x661cbe,0x800203b7a00080ed,0x68c81c3b5a00072b,0xde800603b7a000e2,0xbde800e03b7a0802,0xeda858083b6a000,0x22bfa801b805ea14,0x20eda810143be20,0x30efa400443b72])) Z Z Z Z Z Z) (N (L (p [0xab00f6,0x5181002da00011cf,0x647010035a003800,0xf68013c03d908010,0xb72858042dca1401,0xb72828042dc2080,0x107b6470041fd900,0x3500f6408581fc90,0x2600f64001003f9])) (L (p [0x1a07be,0x400e01efa008f07b,0xe402a81efa0e3507,0x9e870d41e7a00110,0x7bc800481efa0405,0x7bc850081eea040,0xf333a9a8081eea04,0x1207ba810141ee20,0xc07bc8383c72da])) Z Z Z Z Z Z) (N (L (p [0x1607fa,0x400004df900012bf,0xe401b803f90e010e,0xd6428043bf104010,0xef2402a403f90000,0xd7e4380427d9004,0x9ee4100427d904,0x109f24300427d10,0x5400fe40004a7d9])) (L (p [0x1c04079e,0x8023c1ff90000557,0xe8001c6b7a000e1a,0xde8000c1ff908020,0x7ba858081eea041b,0x7ba80008cdea003,0x5017a8100c1fe900,0x307fa4001072fa0,0x71cf6800601efa])) Z Z Z Z Z Z) (N (L (p [0x22072,0x8100407c9000c00f,0x4800102dea000b0b,0x7a800282dea00050,0xb78820041ef93201,0x7b6401741ef90e0,0x107f640004cdf900,0x3500fe410041fd90,0x40107f2430041fd1])) (L (p [0x1b01fa,0x8004807ea040501f,0x88000861ea000401,0xfa8002c07ea000a0,0x1fa8001407e20003,0x187a8000807e9000,0x107c800201efa00,0x807b6838101e7a3,0x20707b6800681ff9])) Z Z Z Z Z Z))
def p10u3d4 := pageBank E 9 136 40 (N (N (L (p [0xc8a7e9702034,0x1e690038d41b6900,0x20c81ee90000d465,0xe900203472e90038,0x3473c900403403c9,0x118101ae9002834,0x7e100016007e900,0x1007e900002c07,0xe900002807e90000,0x1407e100000c61e9])) (L (p [0x2029d9000001,0x7fea0000006dea00,0xccfe900000ca7,0xe900000d01e90000,0x6c07e900004807e9])) Z Z Z Z Z Z) (L (p [0x3453e9000034,0x41f1e020341e6900,0x70d41b6900203472,0xf90118101af90088,0x3403d100903403c9,0x20283403c1001160,0x3c900603403d100,0x316003d100001407,0xf100003429e90040,0x3429c90000346fe9])) (L (p [0x4008581ec901a804,0x2dc900002003d900,0x3810035900006003,0xd900004403d10000,0x4803d900101403d1,0x200803c9005808,0x3c900106c03c900,0x500803c900104803,0xc900101403c10000,0x3003d10000344bf1])) (L (p [0xd42de9000001,0x91f9003804af5900,0x1004afc903700803,0xc92028043bc10011,0x27990011002789,0x3400803c9001150,0x3c900315003d100,0x200472d90001a003,0xd9000858a7c9e020,0x41e590070d40359])) (L (p [0x100483c9001005,0x1c900100453c900,0x900407c920280407,0xc100110007c90010,0x461c9000058a7e9,0x40041ed9702004,0x1e590002a803d900,0x38d403594010041e,0xc9001004cdc901a8,0x803c90020581ee9])) (L (p [0xd80c27a903400c,0x27a900200c27a900,0x580c27a901480c27,0xa902780c27992278,0xc278902780c2789,0xc027b902a00c,0x27a90000057df100,0x29f9003804cf,0x590000004bf10010,0x4cfc9001004a7c9])) (L (p [0x280c27b1000000,0x53f900900c27a920,0x280c27a10001a007,0xe900000853e90050,0xc27a900280c27a1,0x18c027a90000a4,0x7e900000041f100,0x13c07d900113c07,0xc900013c07c90001,0x5007e90010c027a9])) (L (p [0x101407e1000050,0x1ef90040501ed900,0xc8681ed900000883,0xe900200c1ee90000,0xccde90000d407e9,0x10407e9000068,0x73d90003201ef900,0xd03c72d900000caf,0xe90001b807e90028,0xc3be10000006ff9])))
def p10u3d5 := pageBank E 8 3 24 (L (p [0xd8,0x27a9057fc9006de9]))
def p11u2d0 := pageBank E 13 1 9 (L 0x1fa)
def p11u2d1 := pageBank E 12 30 17 (N (L (p [0xefd,0x3bfe88bf42ffa33f,0xd147e893f40bfa05,0xf9427e80bf405ea0,0x6fd037c87bf403f9])) (L (p [0x13f417fa21f,0xd0ffe843f433fa34,0xfd297e8fbf415fa6,0x5fd65fe81ff47ffa])) Z Z Z Z Z Z)
def p11u2d2 := pageBank E 11 272 27 (N (N (L (p [0x14007f22400f,0xe40a01fc81403f10,0x903f20200fe4040,0x1f480803d9010079,0x20600fc40c01ec81,0x803d10f007f2010b,0x7e40216f480457f1])) (L (p [0x3817e43f02f,0xc81c05f91440bf20,0xb817e42802fc8220,0x5f900023f202933e,0x44e02fc80884fd02,0xd09fa05213f4006d,0xfe90805f901005fa])) (L (p [0xe01374000e6,0xe81004fd02009da0,0x23f40004768540,0x4fd0a809ea000abd,0x43b027c8008afd00,0x199fa05812f40b02,0x3e808217d00119fa])) Z Z Z Z Z) (N (L (p [0x29007f23e00f,0xe4025dfc88c03f90,0x5007f26500fe40e0,0x1fc81c03d91f807f,0x20e00fe4ee01fc88,0x803f9009d7f2003d,0xfe42e01ec8cc03f9])) (L (p [0x5817f41002f,0xe83205fd0f80bf20,0x137f42202fc8001,0x1fd0100bf205817e,0x41f02ec82005f906,0x40bf21a017e40526,0xfc81405f932c0bf2])) Z Z Z Z Z Z) (N (L (p [0x1087bf4100f7,0xe8141efd0883df20,0x287be4020f7a80c1,0xef90005bfa02007f,0x20b00fe44201fc87,0xc03f908007f21000,0xf643201fc8d003f9])) (L (p [0xbbf20719f,0xe81c33fd000bff20,0x20a3f40b147e8202,0x8fd02851fa00373f,0x417147e80097fd00,0x1abfa03893f40e12,0x7e84424fd0100bfa])) Z Z Z Z Z Z) (N (L (p [0x30d3e452037,0xc81406f901c0df20,0x30ffe40e037c80c0,0xcf900019f21981be,0x406147c84806f901,0x90bf20101be40203,0x788081efd02c3dfa])) (L (p [0x702bf4193bf,0xe800c9fd0010ffa1,0x1012f419117e8002,0xcfd0102ffa0585ff,0x400727e82e34fd02,0x82ffa00273f4002d,0x7e8005af50019ff2])) Z Z Z Z Z Z) (N (L (p [0x1017d40202f,0x88045ef500807e90,0xfd2061f7c8000,0xcfd0900dfa03017e,0x404037c81606f908,0x40df20f81be40644,0x7c80c10f90640df2])) (L (p [0x382bf4070d7,0xe4001afc800c3fa0,0x71abf400357e81c0,0x4fd038097a0583bf,0x40e10fe83e0efd03,0x821fa0c83bf45207,0x7a81c38fd00071fa])) Z Z Z Z Z Z) (N (L (p [0x106fd4a0017,0xa80410f506405ea0,0x10fbd40a017a8ca0,0x2f5008b7ea2500bd,0x407017a80477f508,0x805ea0104bd45501,0x7a80417e50cc05ea])) (L (p [0x433e40704f,0xe80009fd01c12fa0,0x25f407027e80e0,0x4bd02c0ffa03887f,0x41f03fe80e10fd06,0x40ffa0c81fb45203,0xfe80e18fd00031fa])) Z Z Z Z Z Z) (N (L (p [0x104bf400097,0xe8aa02fd0082fda1,0x980bf402147a8480,0x2fd09005ea01017f,0x40202fc80403fc80,0x7f90200bd40b01,0x7a84202f507c05ea])) (L (p [0x5867f4003cf,0xe800dafd0012dfa0,0x202af4003efe8320,0xafd14015fa00143f,0x447057e80047fd00,0xc8fa00183e4008f,0xfe80098fd00131ea])) Z Z Z Z Z Z) (N (L (p [0x580bf421017,0xe83e02fd00837fa0,0x6ff400507e8041,0xfd00869ea2900bd,0x40a017e8ca02fd00,0xb7fa0012bf40701,0x7e8043ff503805ea])) (L (p [0x363f40017f,0xe8002fbd01020fa0,0x10bf4b5086e8c41,0xfd18821ea57843e,0x410137e40026fc86,0x4f5fa001ebf5200c,0xfe8010ffd06409fa])) Z Z Z Z Z Z))
def p11u2d3 := pageBank E 10 762 35 (N (N (L (p [0xa0085bd20e0,0x10b724140216f083,0x42dc1020085b92,0x200f2410022bf,0x88580457f110008a,0xfa2002315fc42802,0x2bf88380457d1000,0xa9fe2040115f440,0x8022be08001803d1])) (L (p [0x5009d7e2007,0xb02fc45c0a01e894,0x1403f10008807e2,0x220500f44002201e,0x88293003f14e0280,0x7e20e01207641004,0x1fc8580803f9000,0xd807f2041000f642,0x80401fc8380803d9])) (L (p [0x20b7f4000,0xb16fe800422dfd00,0xb421da00050b7f4,0x2216fc8000045f,0xd000b40bf2000012,0xff2380400ee40038,0x1dc8401003d9000,0x4007f2000800f64a,0x80801fc9501003e9])) (L (p [0x4a01017c40e0,0x202f89440405f101,0x480be2020b81784,0x4053b789180405f,0x10000823e2210117,0xbd404052f7881004,0x3f48580807e9210,0x100fd23e0201fa40,0x83603f48006c07e9])) (L (p [0x4809f40e0,0x4015e8003002fd00,0x835f9003500bd4,0x1c04015a8007002f,0x50000853f9002d04,0xbd40002097a80024,0x29fc8000053f9000,0x10bbb200022ffc80,0x82e28e50009025ba])) (L (p [0xc86bf2005,0x20d7e401c41afc80,0x38834f9000506bf2,0x1100d7e4000082f,0xc80038097a000e03,0xb74380e024e8201c,0x4ad070a8096a0e1,0xd812e41c04109e80,0xddfd000385f7a])) Z Z) (N (L (p [0x50f007e2041,0xe00f24183c01e880,0xb403d9040085bf2,0x16010b7e4400216e,0xc8008c2df90a0085,0xbf20a010b7c41802,0x16e88000803d9040,0x85bd216010b7a44,0x216e48008c2de9])) (L (p [0x3e02807e2004,0xd00fe4880a01f880,0x4403d90402807e2,0x160500fc47c0a01d,0x88801403d1340280,0x7e20a4d00fc4280a,0x1f88381403f1070,0x2807a27e0500fc43,0x80a01f8a881403f1])) (L (p [0x20d81bc4040,0x608708280406f103,0x8080dc2020901bc4,0x206788080c03f,0x8001807e1000f09,0xbf244040f5c80058,0x1ef9000443df2210,0x107bd404050f7880,0x3c03f4800303df2])) (L (p [0x10bb92000,0x22ff88cc0412d502,0x80bea0b01017d4,0x41b02fa8087c05f,0x1000089bea220101,0x7c4080202f882c04,0x5f10f8080ba2020,0xd817c4040526f882,0x80405f10116c0be2])) (L (p [0x43bf4001,0xc016e8005e02bd00,0x113fa0001107f2,0x20dfa8000041f,0xc8200820fa002100,0xbf40002137e400c8,0x27d00008c1f2002,0x5012f4000034fe80,0xa2fc8002405fa])) (L (p [0x1903812b4000,0x6ffe80012187d00,0x1c6ff90002062f4,0x181bfe4000037f,0xc8002435f9000486,0x9f232070d7640030,0x1afc8001035f9000,0x586bf200210d7e40,0x3e1afc8004035f9])) Z Z) (N (L (p [0x2303007a2140,0x600f44187e01e887,0x1803d10606007a2,0xc00f44185001e,0x89201803d1060090,0x3a20c8500f44103c,0x1fc8587803f9210,0xf007f2201e00f642,0x83c01fc9107803f1])) (L (p [0x67807a20e3,0x300f6400be01f882,0xa003f90b14007f2,0x202800f64285001f,0xc8b8a003d9004b80,0x7b200d500fe41c48,0x1ec8709003f9221,0x2007f2080500fe42,0xc0a01fc8801403d9])) (L (p [0x83e2000,0x8fc8001828f912,0x1819b2001203364,0xc42fc8100406f,0x9058080df2000d81,0xbe40406087482804,0x6f9000480df2000,0x1033e4000601fc41,0x406f1058080de2])) (L (p [0x190380b94001,0x8017a800041af480,0x90fca220200ad4,0x2c017a81c0412f,0x50104853e900010a,0x7d200b6015a95404,0x12d5020082fca0b0,0x105f94041b0bf282,0x80417e5010482fca])) (L (p [0x8abbe4001,0x11a7c8000e11f900,0x447ff20007047e4,0x67c8002228f,0x900044f1f2002304,0x7e4001112fc40000,0x25f88004499f2004,0x9817e40011277c80,0x9c4cf10036c097a])) (L (p [0x1c03812740e0,0x8025681c5404b503,0x8ec09720702084f4,0x76c76800009df,0xd0001c5f7a070204,0xf40007137e40000,0x8fd0001cf57a000,0xc823b40007047680,0x8ed0c81cf55a])) Z Z) (N (L (p [0x6007e2660,0x600f44080c01e881,0x1803c1061f007a2,0xc00f64900c01e,0xc8301403d1040300,0x7a2160600f44840c,0x1e88f81803d1064,0x4007a20c3400f454,0x80c01e883004bbd1])) (L (p [0x2202006f2002,0xc00fe4100275bc80,0x5fbf90071807f2,0x700f6400f604f,0xc8002cf7f9003d82,0xbf2081700f642c2e,0x1ec8b8d003d90a0,0xb807b2009c00f640,0xb401ec8016803c9])) (L (p [0x3501be41c0,0x4035c8007006f900,0x22019f20003083e2,0x4067c800160cf,0x90007c19b200062b,0x7e4000c1a7c8000e,0xcf9000307ff2000,0x7033e4000c547c80,0x1660cf90003041f1])) (L (p [0x2100bd4000,0x2137a4101402b500,0x1f405ea0032009d4,0x2307880004b0f,0x505008b76a002e00,0xbd4005c013a92808,0x2b5001a405ea000,0x128bd20009017a80,0x12027503810056a])) (L (p [0x30817e41c0,0x402dc87c1c05d900,0xe00bf25102016e4,0x3e5102ec8282e05d,0x9001680be200028b,0xbe2009702fc87c22,0x5d9000449bf2000,0x2897e2000408fc80,0x1611f90007c23b2])) (L (p [0x3857f2000,0xafe4f40e095d03,0x82012da4903825d4,0xe090abe4000e157,0xc800f412ba000402,0x5f4000804b680092,0x975000242af9000,0x55f2001c03ee80,0xe2af503824087a])) Z Z) (N (L (p [0x4a0100792047,0x700f24880401e481,0x4ebc9020900792,0xaa0200f24080a01e,0x48101403c1020090,0x392045e00f24100c,0x1f88581803f1060,0x8007a2320600f442,0x80c01f88381803d1])) (L (p [0x1f03807b2a40,0x700f641c025dec91,0x81c03d9070c007b2,0x1800f641c1401e,0xc8018403d9003500,0x7f21c0400de47c1c,0x1fc8704003d9520,0x7007d2003800fe40,0x19201fc8021c03d9])) (L (p [0xe01b64000,0x8037c8001006e900,0xa80de2001781ae4,0x687c8100c107,0x9001080df2000309,0xbe20009037c80012,0x679038100d72190,0x381ba40018037c80,0xc1af8801840dd2])) (L (p [0x3b0200bc4008,0xa017a80004b2f505,0x810056a0b02009d4,0x821013a8011802f,0x5000bc05ea001780,0xad4000244fa81004,0x1b751080836ea005,0xc00bd4041b20fa40,0x441f48200820ea])) (L (p [0x15017c4000,0x45fc8000a26f880,0x1e40bf2004a017e4,0x5002fc8008e05f,0x9002600be2000042,0xfe4000902bc81c08,0x5b90f81c0bb2190,0x3817a4001802fc80,0x3005d90001435f1])) (L (p [0x46fd4000,0x537e40000e0fd00,0x19dfa003e865f4,0xa38fe4000850b,0xd00064a1da00001c,0x7f2000423de80000,0xd1fd00261a3ea000,0x42be40007025e80,0x7a07dd001240fea])) Z Z) (N (L (p [0x240100792040,0x500f64080a01e881,0x481d9040100792,0x160200f24840401e,0x48f80803c9020d80,0x793400200f24087c,0x1e481004bbc9230,0x100792140200f259,0x40401e48116c03c9])) (L (p [0x32005f2006,0xfc4001201fc80,0x2402f90702006f2,0xe1000f64640e01e,0xc8006003f9070480,0x7b2000900f641c12,0x16c8002402d9070,0x2007b20e0400d642,0xc0e01ec8388403d9])) (L (p [0x380fd2007,0x701fa4004403f480,0xd03e9003180fd2,0x1701f24006603f,0x48001407e9000280,0xfc20003187a40132,0x3f4800c807e9000,0x1a93d2000c1f7c80,0x20fc8009019ba])) (L (p [0x1980ff2002,0x801fa4004803fc80,0x9007e9000280ff2,0x501fc4000630f,0xc8026407f9000100,0xfd23804016a80038,0x2d50009c09ea000,0x9fd41004017280,0x1002f50002005ca])) (L (p [0x6e012f4000,0x1c7e800502efc80,0x25fa0000307f2,0x6cfe800481af,0xc80001adfa000289,0xbf2009602fc80000,0x94fd110100b72000,0x88fbe4000012fe40,0x1005f9000200bd2])) (L (p [0x6208243d2001,0x487a4016a26dc80,0x4075b9003109bf2,0x62137a4015e26f,0x8800104cf9001317,0x5f200005bfe4004c,0x3adc8000075b9001,0x30e7b2002663fe40,0x4cc7f480099f9f1])) Z Z) (N (L (p [0x1f01007b2041,0xb00f64003601ec81,0xd003c9520100792,0x460200f64280401e,0xcb280803d9002500,0x7b2043f00f243804,0x1e48104803d9000,0x9007b2aa0200f640,0x85001e49200803d9])) (L (p [0x6208007935e1,0xf4400f401fc80,0x1e403d9006d007f2,0x9600f6440025d6,0xc8004003d9230200,0x5f2080a00de400fa,0x1fca802803d9002,0x8007b28e0a00fe40,0x8e01fc8044815f9])) (L (p [0x20280fc2040,0x3187a6640403f480,0x17807e9021900f92,0x401fa4001603f,0x48008407e9000f80,0xfd2001001fa40032,0x3f4800f807e9000,0x1a97d2007c01fa40,0x1403f48019407e9])) (L (p [0x20280fe2000,0x401fe4001603fc80,0x8407f9000f80ff2,0x1001fe4006803f,0x48014807e9003e00,0xff2000a01fe400ca,0x3fc8001c07f9001,0xf80fd2000e01fa40,0x63fc8005c07d9])) (L (p [0x34bf4005,0xbf68008e17fd00,0x270097a0000063f4,0x75fe4000073f,0xc80168e7e900001c,0xfd20004177e40016,0x2efc800d05df9000,0x50bbf2000919be80,0x661afc800a04df9])) (L (p [0x1382394003,0xc04748001014ec80,0x7055aa00040abd4,0x81572800383bd,0x90002077f200040e,0xfa400007ffe40000,0x9efd002785f7a006,0xf0bef40008083e80,0x7ffc8004121f9])) Z Z) (N (L (p [0x9007f2660,0x200f64080a01f882,0x803e90b01007d2,0x41b00fa4082001e,0x48c80803c90a0100,0x7d20e0200f240824,0x1f49980803c9020,0x2807c2080200f642,0xc0401ec9080803d9])) (L (p [0x15007d2760,0x400fc4013404fc80,0x22803f90066007b2,0x160400be41042017,0xc8023003f9001780,0x7f2002f00de41020,0x17c8010803f9040,0x8005b2004200f66d,0x42001ccb104003d9])) (L (p [0x5000fd2041,0x1fa5f00403f485,0x807e9650100fd2,0x5b01fa4009403f,0x48380807e9003180,0xbd2041201fa40024,0x3f4aa80807e9002,0xa80fd2041701f24c,0xc0403f48101407e9])) (L (p [0x240104b543e0,0x202ec8086805f101,0xfc0be20e01017c4,0x1202fc8082e05e,0x9010a00be2002301,0x7e4000208fc8080a,0x4cf1011380be2000,0xd80ff2001201fe40,0xaa03fc9200807e9])) (L (p [0xe02040f4000,0xe137e4000838bd00,0x6471fa000035ff4,0x4afe8000095e,0xd000650fda000030,0xff20004165e80032,0x2cfd0000091fa000,0x405fb400004dfe80,0x16e47d001e42fda])) (L (p [0x3808d,0xd0001029f9270401,0x394001c046682008,0x14ec8009c11ea001,0xe023e400080a7e40,0x14fc80021a7da])) Z Z))
def p11u2d4 := pageBank E 9 850 43 (N (N (L (p [0x18008afa20,0x1100f44200802,0x2be88b0100457d10,0x23010afa2280401,0x15f440048022be88,0x10054fd1080200,0x8af822c040115f04,0x106c022be0801180,0x857c11402008af82,0x8240115f0400080,0x2a7e0800003003d1])) (L (p [0x258007922,0x8045b00d24017004,0x1e4802e00802c99,0x404010069200d202,0xf2510100401a48,0x1600803c9080200,0x9d69201c60200f24,0x2d80401a4d50104,0x8038908020280792,0x2c040500f24106c0,0xa01e4821f01403c1])) (L (p [0x1c0408004b20,0x83800de40001ae,0x1ec800025403d90,0x416006f2000048,0xfe400001001ec8,0x38100359000004,0x1efb200009b00f64,0x1a401ec802385,0xc03d9009c02006b2,0x1800f6400246,0x6016c800036403d9])) (L (p [0x30833a40,0x1c04065c8000018,0xf1f8800f83041b10,0x56883e20000a8,0x107c400016620f88,0x1041f1000005,0x883e200001f106c4,0x6820f8800008,0x1f3f1000003883e2,0x3f107c400001,0xc20f88000081edf1])) (L (p [0x4a0280fc20,0xc60202f8400480a,0x3f0820b81407c10,0x53b00fc2008c05,0x1f8400082203f08,0x900c61a9000256,0xf9200001201fa4,0x84bc03f4800297,0x807e1001b1900f92,0xf8021972400486,0x403e4800121807c9])) (L (p [0x3200df20,0x6001fc4000012,0x3fc800002406f90,0x70200ef2000018,0x1fe40000d403f48,0x7010076900001c,0xfd2000063055e4,0xbe03f8800b8a,0x7c9001f0280f62,0x680501f8400fc0,0xa03f0800701407e1])) (L (p [0x702054f20,0xe040a564000000,0xbcfc80038104c790,0x38eb72000000,0xa7e400000e14ec8,0x2029d9000000,0x3abf20000180abe4,0x12377c800001,0x6f7900001e86b72,0x490d7a400f41,0x21a5c800402434d9])) Z) (N (L (p [0x16020085b920,0x36010b724008c04,0x16e48a010042dc90,0x120085b92080a01,0xb70400100401e48,0x580803c900020d,0x8079200140200f24,0x82401e4800101,0x403c10008008afa2,0x460415bc438100,0x22ba8801181c57d1])) (L (p [0x8a01007920,0x4b200f24208404,0x164804600803c90,0x2f0100792005e02,0xd2400091201e48,0x40106c02c942020d,0x8059201700200f24,0x96201e4a30200,0x802c9080a0100692,0xfa0200f2401900,0x40164800118003c1])) (L (p [0x715007921,0xc120400964e01c08,0x18c871501003490,0xe3b02006a2000e9a,0x2564381042012c8,0x27403d9000717,0x806b20000df00f64,0x8c12016ca30381,0x25900090c005b2,0x81800d640001b,0xa01fc80070bc0379])) (L (p [0x3d04819640,0x100903348012412,0x67100048182af10,0x3055e2000006,0x1bfc400640c1ae88,0x1905d1000044,0x83e200000070fc8,0x100ce900000a,0x819e20000063efe2,0x9063c800003,0xcd9000003035f1])) (L (p [0x90100fd20,0x120201ba4381004,0x3b4800c00807e90,0x630500ad2000e12,0x1fa401542403d48,0x2d80769001b0b,0x80f9200241701f24,0x8be03f0801984,0x807a9001b0280fd2,0x7c040501e84006c0,0xa03f0802d81407e1])) (L (p [0x120a7720,0x480214ea400000a,0x29f880010145dd10,0x29cbe2000002,0x12fc400008c4cf10,0x1204807a900000e,0xf720000001b7e4,0x5e03bc800204,0x6f900002100ff2,0x2cfe40000d,0x803bc800000169f9])) (L (p [0x4851f20,0x4e0804b2800f010,0x969000402428d90,0x4851b2000009,0x46ba400007a155c8,0x202af9000004,0x55b20000490aba4,0x12445c800005,0x488b900000a8e5f2,0x151cb6400002,0xae874800005574f1])) Z) (N (L (p [0x80085b921,0x20010b324010802,0x16e480588042dc90,0x2302059d2001201,0xb72400240216648,0x7020042d49002303,0x85b920030010b724,0x440216e0840300,0x42dc116060085b82,0x280c010b70400300,0x216e084010042dc9])) (L (p [0x3e0202807220,0x8680500f0410fc0a,0x1e08e0101403c10,0x1202807a2085005,0xf0401180a01e88,0x20293003c1044e02,0x8078200240120664,0xe0100401c4800e00,0x8038900270200792,0x2700f25d8100,0x401e0804d01005c9])) (L (p [0x67007b20,0x460800b640010a0,0x1ac800211c03790,0x3d0480572001009,0xb6401241201748,0x702040025900073d,0x6b2007a0700e64,0x1240e01e4bd0382,0x4029992070480592,0x7a0900a6401241,0x20164800e01c0399])) (L (p [0xa1900fd20,0x8601fa400c80a,0x3f0801080d49e90,0x501a93c200003e,0x107c400004820dc8,0x1829f1002704,0x1b840010060a744,0xc14e8800001,0x8fff1000403099e2,0x61d6c400000,0x83f880000182bf1])) (L (p [0x210d80dd20,0xb801fa4200820,0x374802100807e90,0x1167d200d802,0x1da400003603f48,0x2d005e9006401,0xdd200046001f84,0x16003f4800516,0xc076900002e00fd2,0x5c01ba401280,0x803b480001a407e9])) (L (p [0x303f20,0x220fa4000004,0x7ffc80020084cf90,0x10eb72000000,0x3a7e4000000a3fc8,0x82bf9000901,0x55f20000020abe4,0x437fc800004,0x8e7e900002d0a7d2,0x29186e400000,0x429f480010a05dc9])) (L (p [0x3a7f20,0x7d7e4000008,0x71bc800001d1be90,0x391372000e09,0xa364001c128d748,0x1e81c2ab9000704,0x55b20092070aba4,0x1c12b73c800382,0x488b900000ab95f2,0xeb70a9e4001c2,0xa445c800385472d9])) Z) (N (L (p [0x110f007a28,0x4041e00f2410143c,0x1e0800607803d10,0x416807b200162d,0xf6400845a01ec8,0x50b403d9002216,0x807a200004500f64,0xb40a01e8801181,0x2cf900110085ba2,0x18010b74400002,0x401ec800101403d1])) (L (p [0xe0202807820,0x41100f04007004,0x1cc801780803590,0x44807b28c0802,0xb64019004016c8,0x118003d1004a02,0x6b200006900f64,0x1a80401e48e0200,0x8034900380100792,0xb41200f2400902,0x401cca4010480389])) (L (p [0x512ff20,0x2225fc400000a,0x4bf8800e02003990,0x270400792007808,0xf4400705401d48,0x40a803c9001c1d,0x8076200103b00f44,0x109aec800027,0x803d9009e17806b2,0x1bc2f00de400202,0x16c800038003d9])) (L (p [0x501a07c20,0xc60501f84005c0a,0x3e0800004407e10,0x501bcbc2020405,0x1f84001c0630f48,0xb80c61c9000501,0x8c3c20000ac01fa4,0x22203f4804c80,0xc61a900041900fd2,0x163201fa400020,0xe03f4801904007c9])) (L (p [0x901015c40,0x300202e8800080a,0x1af0d1020080b620,0x2028a7c2280417,0x2e0800080a2ee08,0x118ede2000202,0x9cbc200000212f84,0x700403d480000d,0x805e900005900fd2,0x5e0201da400011,0x203f4800206c06e9])) (L (p [0x23097e20,0x412fc4000016,0x25f8800007c4bb10,0x1a097e2000025,0x7bfc400000e25f88,0xfc4bf1000007,0x97e200002812fc4,0x4af5f8800040,0xc4bf1000026097e2,0x5637c400009,0xc25f8800024c9de2])) (L (p [0x13853920,0x78080a744000078,0x14e88004050e1c90,0x80a1fba200002a,0xa7a400205414e48,0xec29f100081d,0x853a20000005dfe4,0x5ebbbc800004,0x28f9000084243d2,0x621d6e40000c,0x43ad4800001074b9])) Z) (N (L (p [0x8806007a20,0x80c00f44002c18,0x1e8800f83003910,0xc56807a2001834,0xf4400307e01e88,0x703003d1000c54,0x7a201660c00f44,0x305001e8a40303,0x39100240600722,0x188500f4510103,0xc01b8801607803f1])) (L (p [0x901007b20,0x120200b64381004,0x1ac800c00803d90,0x22f807a2000411,0xf4400200401e48,0x40104002c9004201,0x79200120200f24,0x24040164870200,0x8034900180100792,0x1c041200f240008b,0xe01e0b3010480389])) (L (p [0x2407bc40,0x1e12fc400843c,0x3f4800287807e10,0xf083e200002d,0x137640088082db90,0xb05bf2000002,0x117f400000b22fe8,0x4445f9000000,0xd7f900000212ff2,0xb25fe400004,0x24bfc800004097d9])) (L (p [0x1701a07920,0x5f01f84000006,0x30f4800201407e90,0xb0280fd2007c05,0x1f8400009a03f48,0x1101407e1000402,0x80fc200160501f84,0x7c0a03d0800293,0x407e1000501a97c2,0x140501f84001c0,0xa03f0802881407e1])) (L (p [0x20b8a7920,0x80217724002c04,0x2ee4800106c5dc90,0xa010bb92000412,0x1772400cc0429d48,0x101483e9440401,0x16c400002702f88,0x200405e1000022,0xc05e2000202907c2,0xb80202b8801a40,0x405d1000101545e1])) (L (p [0x26897e20,0x4ffc8000010,0x11e900000a823e20,0x8be3e2000009,0x8bc800003011d90,0x4435f1000030,0x847a4001c0408dc8,0x20f8800011,0x8f1e20000089cbe2,0x3e1112ec400015,0xc25f880001e04bf1])) (L (p [0x1c13823140,0x4e040a724007010,0x14cc800002087e90,0x13853d200003c,0xa7c4000046147c8,0x50e1e900000a,0x1fbe200000877f64,0x1043e4800002,0x1a9d200271e02384,0x46080a3640001a,0x614ec801382029c9])) Z) (N (L (p [0x80203007822,0xc040600f04106c0c,0x1e08a0101803c10,0x412030078200040c,0xf0400307c01e88,0x120300399001c03,0x72200540600f04,0xbc0c01a8800034,0x3d1460403005a2,0xd40600f4470100,0xc01a8801c01803d1])) (L (p [0x1f08807220,0x22ae00f44004468,0x1e880088fc03d10,0xe08807a2002228,0xf440044f001e88,0x2304403d1001126,0x7a201260500f44,0x449c01e8802713,0x3e1000900901b2,0x30012066420082,0x16c802100803d9])) (L (p [0x1b0300fc20,0x80c1001f0450080c,0x3f0870101807c10,0x120300fc200040c,0x1f8400100c03f08,0x581807e1000608,0xf8200140601f84,0x1c0c03e0800300,0xd03e100000600fc2,0xc031878400186,0x403e080020b03d72])) (L (p [0xc00fd20,0x8701f24008808,0x3b480000b007e90,0x401a06d200011e,0x1fa400020c03f48,0x32807e100008a,0xfd200007c31fa4,0x21a03f4803182,0x8076900040b80f92,0x161701f24005c0,0x6a5e4800505c07c9])) (L (p [0x3d04809540,0x2704ba8002012,0x26500048082ae90,0x1055d2000002,0x1bfa40064041ae48,0x987c9000416,0xad40004120d7a4,0x1c0429f480010a,0x461a90002848a792,0xaa0214ea400013,0x602e5000105c83c9])) (L (p [0x2b17e20,0x538fc400000a,0x157880002740bb20,0x28dfe2000818,0x2cc800600a37d88,0x146fb1001f02,0x86b62000005417c4,0x1402e05c9002385,0xc0bb20000029cfc2,0x1405176c400000,0xac1f8800f8144bb1])) (L (p [0x3,0x814dc800401087c9])) Z) (N (L (p [0x42022f007920,0x80a5e00f0400200c,0x1e8840304002d10,0x4203007a2001206,0xf4400240c01688,0x7020180351001803,0x7a2000e0c00f44,0x20080c01e88b0101,0x803d1001b03007a2,0x28040600f4400480,0xc01e8800103003d1])) (L (p [0x3e0702807220,0x300500f4400600a,0x1c8803081403d11,0xc0402806e27c1c05,0xec688100a01b89,0xf2881403b1141702,0x8072200b40500f04,0x25c0a01e8800384,0x403d13e110280722,0x224d00f4400102,0x201e8800584403d1])) (L (p [0x80101b840,0x40620f8420080c,0x106100210080dc20,0x20309b82001202,0x370800240406610,0x7020080d42001801,0x1b840004060d704,0x38082406e1000101,0x853e100070103384,0x21078420080,0xc03f08b0101807e1])) (L (p [0x40800dd20,0x4201fa40000b2,0x3f48000000b3e90,0x3600fd200006c,0x1da401f00803748,0x2028076900003e,0x80fd20000b401fa4,0xc80374800018,0x7e100000480fd2,0x901ba4001c0,0x803b4800c81c07c9])) (L (p [0x13cfd20,0x2607a4000004,0xe6f4800200882e90,0x2101105d2000115,0x17a40000047ff48,0x20084ce9000001,0xeb520000023a7a4,0x74f4800000,0x91de9005c01239d2,0x2473a400000,0x4a3f480000082be9])) (L (p [0xdff20,0x73187a4000010,0x2eec80001e45dd90,0x280bbb2000047,0x177e4000066157c8,0x53f9000000,0x3b3f200000062fe4,0x7c25f8800001,0x429f100270401784,0x9f0474800200,0xa14e880000154df1])) Z Z) (N (L (p [0x226807928,0x8040500f0420080a,0x1e08b0101403c13,0xe020280702083605,0xf0410149a01e08,0xa0101403c1045b02,0x8078328040500f06,0x88080a01e0820280,0x4ebc104120280782,0x80a7600f0630080,0xa01e082090048189])) (L (p [0x6b007f20,0x12c0500f44000128,0x1eca20201403710,0x111f007a2001005,0xf4400a80a01f08,0x22c03f1007902,0x807a201280500f44,0x1400a01e8802381,0x403f1000902805e2,0x300500ec400240,0xa016887020140351])) (L (p [0x82083e20,0x12fc4000050,0x20f8801201841b10,0x240608362000024,0x106c400010a20f88,0x1883f1000203,0x9ba200000614fc4,0x420f8800201,0x807f1000b0300fe2,0xc1001f4400280,0xc03f8800003007f1])) (L (p [0x4320280f820,0x380401ea4000038,0x3d4800401007c90,0x400fd2000008,0x1f2400ec0803f08,0xd809e900001b,0xfd20000001b7a4,0x11403f4800581,0x6e900041080dd2,0x8c01fa400005,0xe03f480000bc0769])) (L (p [0x170280fa20,0x500501f84000022,0x3f8800293007e10,0x4e0280fc2000405,0x1f8400003827d50,0x1087e9000000,0x10fd200380801628,0x100414e4800000,0x829e9003c0400b84,0x10020a72400000,0x414e4800e0ec05a2])) (L (p [0x4904869d20,0x1c0d6e4000010,0x1aec80000a835e90,0x463f2001c04,0x131e400001c3adc8,0x1dbf9000000,0x313f200009562764,0x848bd000005,0xc29d90000002f7f2,0x175376400000,0xf4fc800005ce3d9])) Z Z))
def p11u2d5 := pageBank E 8 244 52 (N (N (L (p [0xc0300391000,0x38403d1000015,0x3003c1000e02030,0x351000416078037,0x100002407803e100,0x22020b4035100001,0x60b403d100000211,0x403d900000591403,0xd900001111403d10,0x3d048042c890000,0x8e82402c90023020,0x82cc90023020085,0x6d100230200856c1])) (L (p [0x1c6d69000,0x20b00769000002,0x3280761000000400,0x7e10000000006de,0x900000026c07c900,0xd82fc900220,0x2014076100000401,0x407c100000022c07,0xe10000000d80be10,0x481406e10000,0xc01407a10051020,0x1407610000004040,0x7e1000a0b8140781])) Z Z Z Z Z Z) (N (L (p [0x18010140381000,0x2313003c100000e,0x9c0389001c1d808,0x3810004012c402c,0x9000416008034944,0x401014034100001,0x381403c100004580,0x803c1005c0101402,0xc10069010140381a,0x2040101403410000,0x231d803c1003d048,0x1802910049048180,0x2c100000483002d1])) (L (p [0xe0200789000,0x1e02007c100000e,0xec07a1000000070,0x6da90000000206dc,0x90000000ec6de100,0xd842e900000,0x216406e900008e1b,0x74900008d1b007,0x610000000d8d9690,0xd815690000,0x1e82406a90000040,0x2406c90000368240,0x6e90000001b412e9])) Z Z Z Z Z Z) (N (L (p [0xb097f1000,0x4805fcc9000002,0x120037900004e814,0x39100040c014031,0x100470b814039100,0x484402d100000,0xc044039100000027,0xc03d100001504403,0xc1000e0204403510,0x231e003c10000,0x4993803c1003d048,0x802890000138240,0x2c900090101402c1])) (L (p [0x54ace9000,0x105574e1000000,0x97bc9000000014,0x87e100000101429c,0x10000010151ce100,0x101547a100000,0x10142ae100000101,0x46fa1000a010145d,0x810000001d8e5e10,0x2008b2e90000,0x1286d690000368,0x2404e900002e0140,0x6e100003481407a1])) Z Z Z Z Z Z) (N (L (p [0x7020180741000,0xc01807c1000003,0x83007c100070300c,0x61c10000032b007c,0x10000060c807c100,0x321807c100000,0x21203d620000020b,0x5b720000001205b,0xe20000110108b720,0xb08bb20000,0x10d7f90000000,0x2cd7f9000000088d,0x7f10000110109771])) (L (p [0x7087a9000,0xe008298900001e,0x829c1000001050,0xfdc100000200874a,0x9000002008e8e900,0x2486e900000,0x480828c900001e80,0x82aa900000009c2a,0xe90000040082ac90,0x480888a90000,0x4808ace90000000,0x24ace90000010548,0x8a9000001054ace9])) Z Z Z Z Z Z) (N (L (p [0x8020304006c1004,0x20101807c1000001,0x18b3c1000901018,0x7c100090101806c,0x10e0401018074100,0x180101807c100070,0x901807c100070103,0x7c100000401807,0xc10000000d80de10,0x40304006c10000,0x2101807c10000031,0x6407c10000048180,0x7c100000481806c1])) (L (p [0x1e0e5e1000,0x204bd1000000,0xa84be1000000002,0x2df10000000244af,0x10000001844bd100,0x70104b7100000,0x1398de100000200,0x874b900000480888,0xb9000000024acf90,0x105488b90000,0x54acf90000001,0x30e5e10000001b41,0x2f90000000386d69])) Z Z Z Z Z Z) (N (L (p [0x101829c1000,0x1018ffc1000401,0x184cc1000001018,0x7581000001018e9c,0x100000000907c100,0x10182bc100001,0x38240cc200090101,0x82ac10000010182a,0xc10000010186fc10,0x20901835c10007,0x101853c100000c0,0x819820000010303,0x5c100000380841c1])) (L (p [0x38108839000,0x38107439000007,0x107439000004014,0x87c100000002173d,0x100001381429c100,0x27c29d100000,0x1579b100000201,0x46f3100000b814e3,0x910000280145d910,0x238145db10000,0x173f10000000,0x4429d10000000442,0xaf100000004505d1])) Z Z Z Z Z Z) (N (L (p [0x305488b1000,0x54def1000000,0x1cff1000000030,0x29d10000000302af,0x10000000306fb100,0x3105d100000,0x2041d10000000a,0x841e10000000022f,0xf100000002440f10,0x6041b10000,0x18441d10000070,0x1041710000010187,0x59100000000907d1])) (L (p [0x138f029c1000,0x35029d1000011,0x820e0c900001e050,0xe1c1000011820fcd,0x1000013850fdc100,0x402486c900001,0x38f012c200001382,0x428c900001e02428,0xd1000004850e0c90,0x138202ac90000,0x1e0202ad10000004,0x4c2a790000004142,0xae90000003342af1])) Z Z Z Z Z Z) (N (L (p [0x170280c6181000,0x4301407a1000008,0x8c807c1000004018,0x87c100001381829c,0x1000003050e1c100,0x201874b100000,0x1106f100000000,0xdff100000481828,0xd10000048191ae10,0x1e8182ab10000,0x40182ad10000248,0x182ae10000048188,0x8b1000000024def1])) (L (p [0xe020878900000e0,0x9c2989000000021d,0xdd100001e02087c1])) Z Z Z Z Z Z))
def p11u2d6 := pageBank E 7 38 43 (N (L (p [0x8062c80d83b,0x4120601b0401b412,0x660800c03007810,0xc4300f02000848,0x16d8800105845990,0x11010d771000016,0x1af6200082c25dc4,0x904bf0842407,0x80361082c16806a2,0x902d00f0510108,0xa01a880161140391])) (L (p [0x11bf820,0x120621b04009c0c,0x1560890101888811,0x2020315982001206,0x2b3040024046f608,0x203054888104060a,0x95982000c152b304,0x82a6f60800103,0x6f8100180108302,0x1004062cb0768240,0x4066098010300781])) (L (p [0xf012436080138f,0x2ac100026685582,0x1004061d20420080,0xc7460800200906c1])) Z Z Z Z Z)
def p11u2d7 := pageBank E 6 4 39 (L (p [0x4161a,0xe620084825d86120,0x5a01a0c161140311]))
namespace Cp10u3d5
def R := chunk B p10u3d5 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe noNext ok
theorem a0 : R 0 3 (p [0x83a05,0xa2800a0150107,0x40552c83a0014000,0x2005000142028140,0x1402040082451400,0x80040400002c05,0x80055210030224d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d5
namespace Cp10u3d4
def R := chunk B p10u3d4 p10u3d5 3 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem a0 : Q 0 [0x82080,0x48200601001200aa,0xc008048130054ad0,0x400800548564020,0x820a208248248a0c,0x2703010410492491,0x41f49c0fa0a20928,0x830944184e243245,0x416284c1c2b2736,0x4e6c80d939820820,0x8209209228309041,0x410492491415490,0x4144165104906224,0x88c8648a082c5098,0x3856406cbacb24a2,0x4a28c22410080042,0x800802ab010483b,0x1049bb02815535ac,0xa6007100801000aa,0x4240820820144584,0x1200000800000808,0x400800552120400,0x82000202400043d,0x1008010208050aac,0xb002a90912483b90,0x59a4920beef604e2,0x305b4b60b0984ce6,0x7304104104124124,0x1270301041049249,0x49c0aa0a20b2882,0xc4491190c105a20,0x82d109b2cb20365d] := by decide +kernel
theorem a1 : Q 8 [0x16c924920,0x5299249204153249,0x1390394241072808,0x3a826a541352ab24,0x8d05140e47949651,0x648d04105a992591,0x281c9234104d073a,0x9940a05082090002,0x80921020005580,0x24002000801000a,0x90a48592c9234106,0x5051510ab0a5b42a,0xc29ad2ab3aa30550,0x4d1476a649227207,0x2241072041d41350,0x2848208000020208,0x2081502a340a2010,0x2a468000300292,0x556492b92d414502,0xa6852c9674a691a0,0x821b5324b2250392,0x468209b8a056049c,0x22b080aaa0000051,0x50000000000550a8,0x54000a0105410aa9,0xa1592492050394c1,0x3512ab28a2d21055,0x41628ec1d924814,0xe51644a0728ca04,0xd1496a1233177685] := by decide +kernel
theorem a2 : Q 16 [0x5104000a21208020,0x1400288810288051,0x9140747a0554914,0xd1e8f71b41589145,0x288482000,0x14440814402824,0x5000144848a68743,0xa23b415891450005,0x401e881111121500,0x83d028f501e89e9,0x2c7bee4c4652607a,0x3d1e8f4476841b64,0xd64863d0000000e8,0x889000000a15407b,0xee4c08232001e882,0x3f6d1220db2c90d9,0x45248d49450140e5,0x124945e8248390a8,0xd48d501354522c0e,0x24342c64e6c9cd48,0xc80d939a49299648,0x140e5324a2552050,0x394594591281ca28,0x8d83b05504d1546a,0x4c50268bca84a22d,0xd0aa68564924814,0xe5304d44aaca28b,0x4841541058a9b492,0x50394591281ca32,0x8134525a848cc5dd,0xa156492490281ca2,0x51248140e512cb3a,0xa344a070a91a0826,0x839465026a84a285] := by decide +kernel
theorem a3 : Q 24 [0x2082082,0x920920938180820,0x824924824e055041,0x45944124060c2510,0x192232192082c9c0,0xe6596406caa4a28c,0x24a2000a80208051,0x100a800401b02875,0x1202a2d12d098b6d,0xa588cdba882d028b,0x508e564e6c9cd939,0xb27348a4b548d275,0x44145241b48d48d0,0x41ca9ad2baa49144,0x820a292d410703aa,0x6502897505440aaa,0x2502b2103001,0x5005055c000002a8,0x5401802805528480,0x402903ae20928a40,0x9a0821d40b20a408,0x28105028164158a0,0x41c4904105249209,0x490095650382481,0x6112820900894190,0xc820016803d18222,0xd649000107a051ea,0x247a07a20f4467d0,0x3d1e8f47b8fb6b24,0x364d6486ca200020,0x8000810040280020,0x50151092180e880,0x5121268802b41589] := by decide +kernel
theorem a4 : Q 32 [0x1208040002b,0x800802ab21049c8,0x8244d8140aaa6d65,0x30ec010030000c14,0x9150820820744051,0x1048000002800004,0x8010030000c14915,0x804024001950000,0x8200900208200600,0x1828743a0a2b32a,0xa10002080000a120,0x8004801003008201,0x42ab2c0030524540,0x82000a000104,0x121208018330980,0x18331e8f4183325,0x8823b54927327b91,0xd2482fbb48892e7b,0xe8cc965b2196cd92,0x4864f623a432417d,0xdefb0968b4e7be8c,0xcb70365b34001d00,0x4100a220000200d8,0x143a890e816882d1,0x19b4082d028b7195,0xd64e6c9cd939b273] := by decide +kernel
theorem a5 : Q 40 [0x46a4b55aa056a,0xca8542a3452da15,0x1b076955a0ec1541,0xc28ed0a6a35244a0,0x4d40e44a05029505,0x2a05140a05000010,0x28142a050a8151a,0x50280150a841502,0x80010a00429a1592,0x492050394c13512a,0xb28a205c4d82a838,0x5841d92481041ca2,0x44e40e519041058b,0xbb50944525a142a2,0x740002530c00800,0xa0ab80b401401529,0x8260054028042a42,0x81800208000900a8,0x81500004003d7546,0x1550820540a0e50,0x42a428924e64f72,0x3a4905f768639ec4,0x4c73df466632d90c,0xb668000820002400,0x8200020048200466,0x412421d02838400,0x119856a000820820,0x8002801041040121,0x41040600e8f4198,0x7a3d060cc962636a] := by decide +kernel
theorem a6 : Q 48 [0x1,0x400005002080009,0x90410400c01d0e8,0x30664b00183311da,0x8000010400140002,0x802420824100300,0x9211000660e87418,0x33258823b5000001,0xd100448000815010,0x1efb9301d542a232,0x7a20023f6d6486c,0x9a836c8288208203,0x2490192030552418,0x8c208288208ac925,0x126d070391041651,0x49049441c4924d0,0x4905164d04965124,0x5140004100012004,0x1000101201040080,0xe8141980046615a9,0x1a6a492481485352,0x49205214d46a4894,0x9a8507225026a14,0x1352a09a95592468,0x28a05149651648d0,0x4105a992591281c9,0x207540ba81950289,0x4288209000200909,0x2102000558002400,0x2001002004a8468] := by decide +kernel
theorem a7 : Q 56 [0x48208,0x202082080511,0x6104004015415004,0x8005521216492c,0xb240a0729a149449,0x208394492272072,0x891a0826a9190413,0x5425142ad5649248,0x1072452592349d51,0x755925aa2410524,0x9a0828135028125,0x1d56592492241592,0x592d414415324b22,0x7207289138d0728c,0x9a083aa749449444,0x82082081d1014441,0x410080005600001,0x200400c000305245,0x4b2c964922410728,0xb2150ab27506c144,0x115227207289138d,0x728c9a0821b5094,0x50a924b2c912082a,0x24b2c9020829225d,0x581c8a41b41b25d2,0x1d0d605158460b04,0x1589b6ddb60da203,0x451d0ec686d1451c,0x1b0d90e8791e724f,0x172a21b6980e8743] := by decide +kernel
theorem a8 : Q 64 [0x4107a208158,0x3b102b210e8a4ba0,0x31000000e8549040,0xe8168b490400eba,0xa30ea01d75461d41,0x6a4ea8a452592349,0xd510754794906d23,0x52341072a6b4aea9,0x2d5120828a481341,0x5026a0512ea743a,0x12d10001298010,0x2a0000ba061000e8,0x50820540a0bb804,0x2a4280a881554000,0x4a0564206004005,0x55c000002a85400,0xa80500854850b24b,0x25a828820a2a28b4,0x69a8b41da88d83b0,0x45072a6b5324b227,0x2072489c68393268,0x20a2494565964b24,0x8905153249240829,0x2c89c81ca244e341,0xca326820e4e83894,0x4482080000028410,0x4103a15051584004,0x155900200600018,0x2922a592592d415a,0x828a895595a1a8b3,0xaa34ea360ec1741c,0xa9ad4c92c8940e49,0x1a0ec0e4ca050285] := by decide +kernel
theorem a9 : Q 72 [0x164,0xb248589136820ec9,0x249020839449644e,0x40e512271a0e5593,0x410754e928928ac9,0x2492241072892a2a,0x15240820e3525913,0x90385489c6839464,0xd041d5425142a492,0x4912083944924810,0x41ca242e59138864,0xb40e4522710c1c68,0x8c160821b5e83894,0x712d2490a8548904,0x1492152a90208296,0x44e2192d028a8836,0x9d2710cb68550511,0x82c105249642a152,0x241072892157a902,0x8394590a4e40e51,0x6d06c9c432de20b,0x410daf524b2150a,0x91208394490abd48,0x1041ca2d89685590,0x394d0a0dab49c432,0xda14460b0410daf4,0x1c4a389692492448,0x20e5124920410728,0xb215644e4913886a,0xa2305820ea9d5b2,0x4924814a64924814,0xa649644a072891a0,0xec0e51940e501c85] := by decide +kernel
theorem a10 : Q 80 [0x82082082482,0x4aa08a4820820824,0xb24aa08a48208289,0x22349826e241c710,0x76275071771549c6,0x526594104104180c,0x2412412410410603,0x964904904198144,0x911a4c137120cb8b,0xb8c25144198e24e3,0x2928932800080500,0xa22000805000a22,0x450288001442450,0x205620d1a09b8761,0x58f3131049151e40,0xa924a6592050394c,0x92895481041ca2ca,0x244e40e51446c518,0x2a8268a3b5262082,0x68a4b509445e50ab,0x55902d249020e441,0xd4669149648d2754,0x41d46692d5120822,0xa481341055409a81,0x5512ea764907720b,0x349241437b41dcb6,0x221382da5b0584c2,0x67339a5b2c964912,0xa20e4564964b505,0x1041c8a4b2272070,0xa63512271a0e5403,0xd464d041d4541a84,0xa22a8d0ab6492491,0x20a9924920415324,0xb227207289138d07,0x28c9a08393a0e251] := by decide +kernel
theorem a11 : Q 88 [0x4004000a0542,0xd104000010104104,0x2c5960201625804,0x2024820830180824,0x824824820c060209,0x24920920b2e93094,0x5124464304168920,0xa2cb24b289289288,0x9040001108040201,0x421041252c4120ec,0xa055405d65350c0,0x8058960108092208,0x2080511610480000,0x200000200402c4b0,0x840492492496496,0x6131925924925965,0x984c649649644693,0x6713680c2648cc06,0xc923301b4f1b7198,0xe2ce203640688208,0x208381c482482482,0x682083810d92c920,0x92083a0289223499,0x28833175e20b0762,0x51065c7127194944,0x9941041c0e041241,0x25107120e07021b0,0x4124925107120836,0xea5828b2eb24164a,0x28f20a2488c864a2,0x82eda1b27364e64,0xb28928928a24bdb6,0x372391d0ec686d10,0xda38d05e2d11984d,0xd60b44164b4406d3] := by decide +kernel
theorem a12 : Q 96 [0x124924b24b2,0x4b22931924925965,0x92591498c92c88d2,0x648cc0648cc064b6,0x4901e38e2ee319c4,0x6ca2c80d90180c1,0x410410490491418,0x48208208249248a0,0xaa4820a20a2ca209,0x2880c90183091190,0xc9c082d109820b45,0x939b2eb2cc924320,0xb3490c9050ded243,0x6c09a213e45b4b78,0x1613399cd248d494,0x50140a492517a092,0xa4682d1aa326a05,0x43548b0223218394,0x64e6cdaa4659492c,0xa2890281ca24a2f5,0x20410728b625a8b0,0x2c9c81ca68568135,0x8939836822319839,0x5b8b648ac915c924,0x320b3492417ddec0,0x984ed09c46422da5,0xbc0b099ced492494,0x50140a492512a092,0xa46a46eac9a8150,0xd522c088c86858c8,0xd9741d946590410,0x4104124125504524,0x1041041249255045,0x2416490762514412,0x4464304168e2c905,0x1655655259449451] := by decide +kernel
theorem a13 : Q 104 [0x3d16801d1,0x9026803d1e801d0a,0x9207b07a07a15848,0x328f47a3df506c19,0x43a3dc4176928932,0xa492490281ca2492,0x40920e42a46a50d6,0x4d409b2a5811190c,0x1c8565907651901b,0x2882083018082482,0x4824820c06020924,0x920920828c09836b,0x369301d81c892232,0x1820b4490416892d,0x9649651251449006,0x168000f4640e1e8f,0x40007a3d240f47a4,0xa20a207a3df54648,0x288f47ac82ed2512,0x5149251448140a49,0x44aa40820a5b2c89,0xc8153120305d0760,0x4463356e24949249,0x2050394492481041,0xca2532cb13903912,0x41076044633072b7,0x16c915922b100820,0x800000aaca08,0x20820142aa402016,0x2580044049db5bee,0xf723877efbefbefa,0x8fbefb8bf5366347,0x12fdf4161309a203] := by decide +kernel
theorem a14 : Q 112 [0x14014002,0x80b1a8d0600000b0,0x880140142c212005,0x5610135d5a88c80e,0xba00000028741ce8,0x15749743a007,0x4004820008144041,0xd245140100000740,0xa48288000b40b42a,0x48205a05a1584db6,0x8003a1d403a15411,0xa482d1000003b68b,0x45acda2d005a0001,0x92400104480c0410,0xb50b5535b26aab2c,0x924902964964b505,0x14a6592c8940e512,0x341d81ca3281ca03,0x90a241041040e88b,0x5104104020010800,0x20201002001548,0x485964b2490281ca,0x2ca28b288360a285,0x591281ca24683b03,0x946590416a021b42,0xac92492050394485,0x492041072896489c,0xea8d039548d04134,0x1ca320826a84a285] := by decide +kernel
theorem a15 : Q 120 [0x124b28a240a0,0x728928bd481041ca,0x2ca2c81ca1273045,0x60e23356e2d922b2,0x4560081d0005a814,0x9047a2002d03d0a9,0x20882d813105b026,0x1584da03e45a0076,0xda187500edb430aa,0x816482d135881d1,0xe8820560ec40ac1d,0x92e80f90e80000b5,0xa920801d02d1692,0x801d75461d403ae,0xa8c3a82d49d51298,0x760000003a212eda,0x55d2414400e,0x8009040010010448,0xa2ac964941527414,0xe35249204107289,0x2c89c81ca1208385,0x59441352a4ca955,0x92592d4145028a89,0x559525a8b3aa34ea,0x360ec1741ca84ba9,0x964b22503924683b,0x39328140a156596,0x4b2481594c924902,0x964b225039448d07,0x60728ca072741c9d,0x1208200000808208,0x2014458410010055,0x6020100200154848] := by decide +kernel
theorem a16 : Q 128 [0x5342b2492,0x40a0729826a25565,0x1440b89b055070b0,0xa490208394489c81,0xca320820b1776a12,0x88a4b42802000040,0x4004010820100200,0x150aa12304b8a7b1,0x5562807bab3c00e0,0x20010100000b01,0x42001548400c0893,0x704beb1e3de017d4,0xadd1e9a5b2c96490,0x2b0391592592d414,0x50391592c8940e14,0x26a24683b039551a,0x8ca07515e6a1288b,0x4342ad9249240a53,0x249240a532c9644a,0x72891a0ec0e5194,0xe501c8559249240,0xa07289489240a141,0xd964b225038548d0,0x760728ca07550945,0xa20100100594004,0x1000101041008010,0x208050ea900150ae,0x9212494512050292,0x512a90208296589c,0x814545a04d624e60,0xbaa404463356e249] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16))))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk B p10u3d3 p10u3d4 136 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem a0 : Q 0 [0x40280a802200500,0xa0a280140b40a22,0x4280002280224a82,0x49b01e6cff9bd335,0x93e5e99bd3969028,0x4100010005100a,0x9000404502014,0x2a05051580897a09,0x26b2b9ae8e6b5b9a,0xa7ee3599aa7ee3a4,0x4100010004028,0x20401408292281,0xa1510584944194,0x8810d9249acae6b,0xa39a91e6f4c37d33,0x7a68ba4482010054,0x202002002ac84121,0xac41214c0a20bbb5,0x90a6a6c010030029,0x13b333e5bfcb3c99,0xfba66ace5b188208,0x2054446882400001,0x1200400c00a,0x44ecb3cb3cb3c99f,0xba66ace5b1880402,0x4015400004100480,0x104100300282a154,0x6ad5326e907cb7f9,0x33f74f2cf5598cec,0x6200041000101208,0x48010030082014,0xab2341489d995f3,0xa3e4cfcb3d13e6ac,0xc676300000410040,0x410048482080c,0xa1152d8808ad06,0xd08c17995f3a3e48,0xfdd3dd30df4dc763] := by decide +kernel
theorem a1 : Q 8 [0x45145,0x1158cd263301ced1,0x980f946145195f6,0x30180e768b2c07c,0xa2cb15b0d17d81ba,0x20302f44c603a518,0x4e7036180d362b61,0xa6d25c56534da4e7,0x693a5a4f2693a181,0x380f98c266309d2c,0x273b0980b84cc6cb,0x91b2e76cb31a4b98,0xd15c03cc600e634d,0xd2d25d86c6e92f3b,0xa589211000048200,0x80820820145a294d,0x642e840104012104,0x1800a05b776b21,0x4d2d82ce667cb3cb,0x7f923f2cdf7d3969,0x86392482cd249057,0x507b0ee416ddad88,0x84e224329d0facd6,0x6535bf29a43fafa6,0xf3a64924145d2432,0x430590ed20a2e155,0x88c34d4df2ccfcd3,0xcadf92d21d66b385,0xf4c4104020802020,0x55901041007521,0x4000180015214127,0x333e5bfcb3d0ff96,0x603e9cb489026048,0x1012010000200,0x9000240030024e,0x59e59e59e59e4873,0x9f4d1a4400082000,0x2004104000480800,0x3041040281565801,0x521412732be747cd,0x6f9679668be98ce9] := by decide +kernel
theorem a2 : Q 16 [0x6057db687,0x52cdc8ec13a5edb0,0x279baa3aa3ce84a7,0x9bd83653c73c894f,0x42682d0688ad0703,0x5a3c82e86534d74,0x7939bcca79b5b2c9,0x4d0ac90281ca603f,0x592895ce4e96a0a2,0x81c8f2a2cb625a9a,0x15b023a351bae2c1,0x4410d8ce760e4795,0x304d651644a0728a,0x2360ec154134595e,0x281345e542511409,0xd0ab2ca6854d0a35,0x6051581c8f2a6856,0xc928b240a0728928,0x9548140e51651644,0xa0728a2360ec1541,0x34595e281345e542,0x511407d0b0270a6b,0xc8618e430263b742,0x743cdc8466139da6,0xbc8601fc9204e04c,0x59a4923938aae564,0xb4270670574b7816,0x5b49bab249659459,0x20503945b2897690,0x281ca2ca2c8940e5,0x14d0ada668d5a828,0x822b0723ca98c6a2,0x3604c15413459588,0xd0268a4b50944501,0x7428288208208a0a,0x20824824a20e2510,0x702082282e82093a,0x9a4a20e051045051,0x59049441c4a20e0,0x4506514b64ba4caa,0xc8c94553583ad918,0x8c125104168dec99,0x5569839901ab3b04,0xd25147904d3537b6,0xc4bd0e259b91c8f3,0x827b68732cda9a35,0x3479c13c53d09cf2,0x253d09a630da0f46,0xf0e8bcc56834dcaf,0x78315a0d36c0f8c,0x6730374d8079a9b2,0x492492552486c92c,0x92ca24e640648cc9,0x2495495db2aaec92,0xca24eac80c919927,0x3255b59cc92706d9,0x39928b3edadd6bb7,0x8765d2456aa6d945,0xd35922b55376bb5d,0xae076b05dadd7efa,0xc915b20339817b20,0x3640673a59019a9b] := by decide +kernel
theorem a3 : Q 24 [0x20820815,0x2a340a240000100,0x120000600524a,0xe07fcb1f9d3f2fbe,0xa4d95cbd31000208,0x8090001200006,0x104028156468292,0x772c7e74fcbefa9d,0x49b2b19a9fc920ee,0x4545345924145c6c,0x9c564ba9a332594,0xd63e267b29b3b94e,0x941cae26f4fb9db0,0x3b9a6e2d169ea8b4,0xf43947b951ad3e09,0xe8da37b139b4b379,0x1da63a34b4637435,0x2fd0f3b6bce01e47,0x9c69a4b451067441,0x5f24f547226adb95,0xa0ed6c0eeb2cb2cb,0x3ac4e9d501b52ab2,0xc8d46828ad41c8f2,0xa68525b240a07298,0x1bd2591281ca2468,0x209a0e7413d46503,0x9407216430c86432,0x482cd24321863908,0xa6b90ee643219203,0x78a29af72ac8ac31,0x1828a3bd817c06ae,0x25e25e29e25e29e8,0x75bd9b4b9515f16f,0x6d8d351d5125e1de,0x41ed73af224bc3b2,0x1e449782728cde72,0xa0f551a24bd62781,0x9f2c7e8de4de8de2,0xdeb7b36972a8cd2d,0xedb1a6a32a34e05f,0xdb5c4329e44a78c6,0x4319a253c639466f,0x39507aa8e541ebbb] := by decide +kernel
theorem a4 : Q 32 [0x20820104010100,0x2ac00820800a93a,0x801000a90a48c0,0xef8f7a9d0ff9c9dd,0xe980e91204c09000,0x202402000040001,0x404008246727,0xcc4fa0df3ebe5f75,0x7a673a4400082000,0x2004104000400824,0x798040820140ab2c,0xa90a48cb1f9d3f,0x2fbe087ce4f6f4d1,0x74e3dedb68373723,0x91e7437b4d7db430,0xe375475c13876a9c,0xef3ef237bd09a0bb,0xda24389e8614982c,0x678bd4319decd79c,0x921ae45453459241,0x45dec31c54c70570,0x561b34864b41b2fc,0x6cf71b59f8dbd3a0,0xde1e9a6492191514,0xd921920a2ef55908,0xaf27158631586cd0,0xd92d06b1f1b3dc6d,0x9de36f4e83787a69,0x410410412492412,0x4d06020820920920,0x9381541158af260b,0x20830524124560c6,0x410db26b24375ac7,0xa2cf68b95f45dd7b,0xade1d174a2d4dc48,0x2010054202010002,0xa4688241d88241d8,0x1441776b214d3580,0x30029257033e3d,0xea72fbea4d95cbd3] := by decide +kernel
theorem a5 : Q 40 [0x28a28a2c22c36,0xbaac8c5259cc6628,0xa2c22b2d5755918a,0xcb346628638b0aec,0x2fc5542dc5299ce9,0x16da5da135647233,0x9c8d076c8ed91c0d,0x862b36f67391c8dd,0x76d76d76d91ba3bb,0x586e8ec1643b5db5,0xdb426eb2ed2dbacb,0x5babb0af76d91ae,0xca6bb0a77596eb5d,0xdb23b4276c8ed09c,0xe468fe0bbdbad06,0xeb61db2334d34d0d,0x82f5619a134982e5,0xe4d84d3757deb3b3,0x597280e5e4d9986d,0x866eac334c6fb09f,0x365a4d843663319b,0x1315c0d861b4d98d,0x273b49d2f53198d2,0x79349b4c49088000,0x24100404104100a0,0x5161595b87600820,0x8082080100502aa,0x5b590a0bddb23237,0xe097c7bcbef811dd,0xe9bee986392482cd,0x249051477b541c82,0x8b85b427067086a9,0x4d89c23d9bca67b2,0x9afba8fa7eba773c,0xedb63723b43cedb1,0xa6a3ae879db5e700,0xf23ce84d34968a20,0xfe8f3a149ea8f387,0x68f269af73b6d897,0x4b372391e547f6d8,0xd351d51e743b6bce,0x1e4792dbb7e84d0,0x5a0d115a0d1299ad,0x260b97166bcde1d8,0xde66bcd9a6bdb6d,0x92f1b91d82653db,0x6727375475479d0e,0xc1b29e39e44a7a13,0x41683445683d0c30,0x305a3cea1a3c9af3] := by decide +kernel
theorem a6 : Q 48 [0x1041008a0a4,0xa05021ae0800ba9,0x3ae20928a049950,0x208233008a082fb4,0xe0414992ce29304,0x945020b04995020b,0x402810502901410,0x28643a0815098a04,0x94529892c801a041,0x341070208045008a,0x81c81c4820928a07,0x24ca81341040290,0x28140240a0502014,0x8281480a0814321,0xd040a84c5024a294,0xc496400d0209a083,0x80a00100a0014446,0x820b000a05100a00,0x144400a051536051,0xa00a2120882c20,0x51536150edaa302a,0xa6b10531820b198b,0x45a8160e168b57a0,0x9158b502cd9da350,0x6d1a817aa05ea835,0xd87105a4d068d04,0x172ced436141ae92,0x40b40b5140503944,0x9245a89505907275,0x240b53105a0416a2,0x88160e243072b714,0x9e2ee293c6504104,0x29028140820240a,0x502014082814011,0x4105f681c082fb27,0x104945021b049950,0x21b405040a191682,0x54208d024a29411,0x92c821a041341070,0x288208208a0a2082,0x4824a20e25107020,0x82282e8381d49249,0x441c0a208a082ca2,0x9288389441c08a0,0xca2c8c97499552d9,0x28aa6b075b231192,0xcba932ab3b07128,0xb2434626c80d5698,0x26928a3c928a2530,0x4104119822823307,0x389049441c4ca08,0x2c1041141741c0d4,0xc9c4944105932820,0xb045608a08ac1c48,0xac1c48ac1341c2a6,0xc1158a17e4da2375,0xaec33c945579821b,0x14c623c188f064ca,0x737983ae3188f062,0x3c188d27ecec10d9,0x328ac27c99512982,0x820822823304124,0x125107132820b041,0x4505760824aab92,0x8820b265041608ac,0x11410d83ad62b049,0x15826822822b142d,0xc9f6d6eb5d853928,0xaa6b0436298ed76b,0x7626539bcc1d6d7,0x3b590ed6ebf7d60,0x86c994574932a253] := by decide +kernel
theorem a7 : Q 56 [0x10410510,0x4124925506126830,0x144104124124507d,0x2703eb20a248ac18,0x2b2d922b39e4c18c,0x822b2456086c9158,0x21b2552466c9a086,0xdd68de8b3da2d9dd,0x161eeeb0af041041,0x4124924124d0602,0x820920920938154,0x1158af260b2092a8,0x3090491583092466,0xc9ac90c191d6db45,0xf0d16a6e8b71f758,0x53a2e945a9b83282,0x82930703aca1de4,0xb29325121b4c1349,0x2182682e832bb4b0,0x6d05c76c8c1d6d2c,0x145da1936b203768,0x64a36d2c135da182,0x6ca0820ca0ec6504,0x9941c4ca08381449,0x64864a209a486f83,0x8a4f1d49441d8a4f,0x101920928928adaf,0x2b41dad750ef5aa0,0x5a5502d3a9d50174,0x1ca9ad22b2cb55aa,0x349d510754794ae8,0x524922755a83aa57,0x50e7492289041452,0xa96a08381d53aca0,0x754e928ba534ea34,0xd46a35249450140e,0x511a8d41b46a9a8e,0xd43610654683a5e5,0x436146a4806a254d,0xe70490183a5e50a,0x9235464d409aa28b,0x24ca0e42b203655,0x6406ca20a20a20a2,0xaa0e479072b4305,0xc60da4ba0da4a2ea,0x8c1d6d2c1041c0ea,0x824924a20e25107,0x288381441651049,0x441c4a20e652649a,0x4a28928a3c83b424,0x88ce64a2086d1419,0x22b0436c90d92192,0x2b04864a28a0c945,0x1619243248649cc9,0x5493992ab2eb66d6,0x7575464eb696ccbe,0xa2b93952d924924b,0x24b2693ab2893ab2,0x4326525d64e24b24,0x32732eb273243265,0x64864e64864e6486,0x48cd9d5939e32923,0x3c5d648cd921a24b,0x6487ab0d921a24b6,0x4872c4c10df04104,0x1141b41c0e241251,0x7020bb4104105d0,0x703a938928820b26,0x504d15a0c1041158,0x38462b0491583891,0x5826838115922375,0x928821b11c0c460b,0x26547907515cec47,0x31190c994469315,0xcec9951e49945683] := by decide +kernel
theorem a8 : Q 64 [0xcb28,0x20820820e0712092,0x8838136504104107,0x3a92c928826826c,0xa0820ca0ec650499,0x41c4ca09a0e05125,0x921928826932826e,0x293c75265479075c,0x3bc527880c9941d4,0x9951e49951e41941,0x4104119da0e0712,0x928838994360820,0x820e07525925104d,0x26504d0410650763,0x2824ca0e265b6960,0x9a0e04564b243251,0x43648ad5c527882,0xc99406f3075c3bc5,0x27890f149baa3075,0x26595064ca8f2040,0xe80e801283001500,0x5055c05a00a00a94,0xc3b00600a0154a12,0x350efd4f7ad28a5b,0xeb46eef4cda46000,0x820002402a205400,0x1000f402aa107a1,0x502839403d4a1211,0x58fa9ba7d4d2dea7,0x4d4e56bb53f36904,0x104119820b2492a8,0x2292682282082092,0x492283e9381f4115,0x82c8ac124560c245,0x60c2456086c91582,0x1b6552466c9ac90d,0xd68de8b3da2d67d1,0x620eeb0cf4925144,0x8140a4944aa40820,0xa4b139028a8a2c48,0xc1141ca40446330,0x55a4928ac7a27b45,0x2dd10ff15863a2fa,0x66d2925945120503,0x944945ea40820e51,0x651640e50901822b,0x76071198395b8b6,0x48ac915a28de89ed,0x1677440dc5617e8b,0x8bf3694924920503,0x94492481041ca2ca,0x2c89c89041ca4044,0x633072b716c99499,0x516da3c34513d102,0xf1585ba2dc7cd44f] := by decide +kernel
theorem a9 : Q 72 [0x596534,0x2a6851ab028ac0e4,0x795342b649459205,0x3944944aa40820e,0x5165122720728a23,0x609b82a8268a3bc4,0x104d169509445e50,0xb21924828bb9c139,0x24321905173b2190,0xc39b9158623a0ee0,0xecc79b14d628ecb7,0x9bc1325db682d378,0xd4ddab2496594592,0x503945b28976902,0x8394594489c81ca,0x29a15b42d1a9f60a,0x20ca0e4795318d44,0x6c12705504d14262,0x3041345a54251149,0x68556151a6bab0aa,0x2ceabb9d55d575dd,0xb5d8afab0ba63559,0x6ed0d535a2cbe576,0xabaabaaa2cb5596e,0xaedd65aa8e75dd59,0x7b599bbb6c4bd0e2,0x59b91c8f3827b687,0x32cd71a2e3479c13,0xc53d086f2253d09a,0x630da0c51c45d151,0x8ad07e3157c1e0c5,0x6834dd38c67379a6,0xd81cd4dc92486431,0x871476ba2b05c921,0x8cb9238cb15dc0b8,0x29f218c38535d8a3,0xc15d32da5da5b15c,0x8ca76c8ed918ae46,0xc344792381b0c362,0x7e26e5325897a8e4,0x64b7992c49c97236,0x5c8d977b2588f94f,0xd622e5379ac394e4,0x72361a23a4be4d11,0xd063b1d84c76131d,0xc8c76f32584c7613,0x1d96d964b65e8c43,0xc772329bcf472309,0xeed45d69ef692e83] := by decide +kernel
theorem a10 : Q 80 [0x14000502,0x8002005140010028,0x10150a8540a8d5,0x940083577cd73f35,0x83cd95dab3169d2b,0x14514535aa2aa29a,0x28a2abeaa29beaa2,0xa2296c1613165d50,0x6bbf133da0d83d15,0xe3dd37494e57b9db,0xc79a6e2d169ea8b,0x4f438c7b931ad3e3,0x1e8d84ddbcd319bc,0x8ed31d14da31ba1a,0x97e879db5e700f23,0xce059a88bfe474ad,0x3d51c0334d6b6e56,0x83b5b0c7acb28a2d,0x76a280da080d659,0x6a8d051581c8f2a6,0x8525b240a0729861,0xd2591281ca240ea8,0x1ce94d406540e509,0x1a16430c8643248,0x2cda432183b908a6,0xb90a33b90c864830,0xe28a6bdcab22b0c4,0x63a2e17786f2a9a2,0xfe6aef9b333537aa,0x6cd09ea8ae6a0e55,0x19a8334dd75d4d97,0x5965668bb86d066e,0xa680cd95066a6c66,0x5334860b95066d2e,0x541eaa39507abcc5,0x358a28a28aaaa6f3,0x8b3716892c514515,0x554de4584d74515d,0x358a6f21376f1610,0x1a36da694c779b16,0x105a8d1d7163bcd8,0xa3bd5476ad964a68,0x5648140e5376d64a,0x2570b3a52820ca0e,0x4795165b12d4d0ad,0x85bd1a83693c9828,0x826cb8b0723ca982,0x6b2891390394511b,0x4fc15413451de20,0x8268b4a84a22f285] := by decide +kernel
theorem a11 : Q 88 [0x2492430,0xc828bb04e1924321,0x905173b2190c8ac3,0x11d0c72156872146,0x179db682d378d4dd,0xab28b2591392c924,0x41051051512c902c,0x1070394489c814c8,0x208a89152234e8cf,0x7a304e8c13c13daf,0x80eddf76d11a7451,0x4654406880cd68ae,0x8a24ba5a28ca0301,0x80c06892c07ca30b,0xcf362b45d6f34406,0x880de68c303219cd,0x6880f915c8de69a,0xe9341ca03e527437,0x9a6b80cd66b02080,0x802488800156004,0x10400549d0040080,0x12a11a30c7e3de95,0xe958b46eef4e5a44,0x8200024041040,0x40082004082054,0xab0802f420d8cbb,0xf9cff307e958b2bb,0x566e3a76d897a1c4,0xb372391db68732cd,0x71a2e34762994c37,0x8e653c8e87c6698c,0x3633e8a8c56832da,0x8ba3cf3cb158ad37,0x8c6734d9a05140a0,0x54050280150a8,0x415028145358540a,0xa9ac2a20a3b46a99,0x3605000214008345,0xfcd3d9b2b3583dd5,0x98b4e958140a1502,0x8540a8d028145000,0x100000100280010,0xa0041a32e6aef9ae,0x7e6b07bab3169d2b] := by decide +kernel
theorem a12 : Q 96 [0x18f7b6da56,0x6e4723ce8627fbdb,0x430e365465c13876,0x49e45cef2313d09b,0x839da233bde86149,0x8cc8683d3b21b4cd,0x69ac1be5648a512a,0x92408381d564ad4d,0x56a61dacb2d51a4d,0x4d106a68f295a9b2,0xd2aa249135355306,0xa6955154d54e68d4,0x24060aa9026820ea,0x97609a81d53b5365,0x928928a28a28ca88,0xd101d0d12d80d12,0xda28ca8b01a2c074,0x347c60346515eec7,0x3c71c0673dda3cf2,0x341ded1e59cce74,0xb44a60315bae4683,0x44796860375bcc06,0xa351a4b2b5659659,0x22410728a25dacb2,0xcb240820e516cab5,0xb72b7a8aeb679acb,0xb48f5e938e639ebd,0x41b4693910723ca9,0x867d54d54c9c7379,0xac0e45e6a61b7b58,0x6c10725de6183891,0x5e61ed9e7a87b54d,0x101a28bcf12f2af3,0x2f636a68a28bcf42,0xf2af3cea6f361a47,0xe5180de7931c7ca3,0xa9d4ce6f341a2f3c,0x37eeb41ca8bcea79,0x379a23a2f301bcde,0x688fb68743b54f00,0xd14497877a1d0ec6,0xd4d1a9a24bc3bd1b,0x8da47e86a7a3cf30,0x1e4f26ea78e71b41,0xa31bc138da8bb8d0,0x72a37ba98d7a31b0,0x1bcd249440b59648,0x140eaad4944bb594,0xa902aae0eaad41b5,0x106c36836b5ac368,0x10da551b0c683706,0x7d441b836e0fb6b7,0x5aec6bed703b58cc,0x1d456834ee1ddaed,0x60ea2b41a76d6ebf,0x7d6bddcf3b6d8dc8,0xa3a1e76d8d351d74,0x3cedaf380791e742,0xb351197c8f3a195,0xa7aa3ce1da3c9a6b] := by decide +kernel
theorem a13 : Q 104 [0x6207cdbd1bca3,0xd1bd4b36978268d2,0xf14f6d8dd51d51a7,0xffec1b29e01e44a,0x78c6682d062b41bc,0xd129e31a4c16894f,0x52d1299af3dcedb6,0x25d2cdc8e47951fd,0xb634d451479d0eda,0xe01f391e686a5fa1,0x34368344668344a6,0x6b498ce5419af378,0x7603699af3669ac1,0x441441041c0a2082,0x4824a20e051041c0,0xea88f782090c9248,0x64a203698381c882,0x8838105944125107,0x1288381c0cb879c9,0xd4994d25928a3c83,0x918988c926536907,0x1288399019ad304d,0x25104d2514792514,0x4a6b65964ee29a9a,0x141b58921ac0e447,0xdd4d0acb2c94d0ac,0x90281ca6eda4a255,0x20410728b2891390,0x394511b077c15413,0x451de208268b4a84,0xa22f285d7947f637,0xd7905a20bd417a8c,0xd1987198f7eb5373,0xfd6105c3adec1613,0xd71603bdb4c677bc,0x582ea60bbdea0344,0x67530582c677b446,0x60b19c4c1633058c,0xc072391828828820,0xa20e051041241251,0x71288381441141c,0x29ac1d51bd822828,0xb25d25164a203698,0x385841441c0824a2,0xe251070381970eb,0x93a9329b1b25119d,0xec1da11188c994d9,0xd8389158399019b0,0xb04d64e609a4a28c,0xec9451e71ef70f6d,0x817a80d14479f0ef,0xee1e35e457d7b364,0x7aded14af44d7b54,0xc75f00d61f233bc5,0x30582f077bbda37b,0xd2349cee519def48,0xc073b3646b249459,0x65920503944944ea,0x34d46a0d82083945,0x9446ac9139039446,0xdb235a42a2d648c1,0x541d450993887bb5,0x81c8ced4c3b11820,0xea2ced4265171685] := by decide +kernel
theorem a14 : Q 112 [0x3a137477ec2dd,0x9da637427698dd1,0xddb4b45701d2e768,0xa36bb6bb6ba4b01a,0x36fb6bcddf7d01a3,0x6db6d2ed05db6d2e,0xd05da0b019acd68a,0x3edbedbedbed2ed3,0x580d15daefd5dfad,0x3b7d69aed960347d,0xf515fdf515eda5d2,0xc068af43f7df7da5,0xfb4b0dfbed2fda18,0x6fd01a8fb4d6d795,0xa0ed6ba91bad502d,0x22a2754501b41c8c,0x7fa4565965aa349d,0x510754794ae85249,0x22755a83aa575227,0x496a89041452a902,0x6820ea9d04d40ea9,0xd25176e69d051051,0x51041c8f20a2082,0x4824a20e4621c1c8,0x8208381d41049249,0x441c0a20e0416510,0x49441c4a20e07032,0xe21727526534964a,0x28f20e0591788c92,0x6536907128823364,0x66b4c1349459219,0x28a3c928a2535b2c,0xb24a2c90281ca2cb,0x2d8a6a6851ab028a,0xc0e4626a68564a25,0x7113a52820ca0e47,0x95165122720728a2,0x3610782a8268a3bc,0x4104d147fd425117,0x942acb2ca2db95a0,0x4d6f515d6813515a,0x4fa08ad259659648,0x1041ca2cb2cb2c89,0xc81ca205a349c883,0x91e54d0a05a05938,0xe6f3581c8bcd4d23,0x1186c10416ad2456,0x48af10fe6de85e79,0xe4bfc130598f5a18,0xd15d179edb1baa2,0x8a242f883f675bcf,0xde79179e2982c1,0x67379a0d179e91a4,0xd0728cef60bc980d,0xe60379e25e25e29e,0x25e29e841663d4b1,0x9a2ba2f3db637547,0x544978779e781780,0x79125e1d82f10c96,0x8344978263341ca8,0x92c16c301bcc16f3] := by decide +kernel
theorem a15 : Q 120 [0x924864f723a4905f,0x768139e92e7be8cc,0x970865b35e6db587,0xbc7798e392bb6ffa,0xeabd0763db6cdbf8,0xb60bd4e63346f789,0x7b6bde659baa2334,0x6f7997899f26ea64,0xbf8e64af9124fc53,0x5dec174b39ded86,0x92f03618ac677b05,0xc8e492193d88e90c,0x905f77bec25a2d39,0xefa332dc0d96cd79,0xaefc6cf71b48f8dc,0x77857bc3a0e91208,0x400210400401541,0x510483b1049bb028,0x15535aca62980200,0x4002a9091881f1ef,0x539562cadd59ea44,0x104100a22c209000,0x40000040010020,0x154848c48f9b7b8,0x79562cadd59ea440,0x82000202400040,0x100204100a15596,0x55212336f70f2a,0xf522caed59ea6490,0x7720b3492417ddec,0x88c098b696c165b2,0x580c06536dcecf65,0x348f4dcad15e929d,0x20a208381d512370,0x412192490c94406d,0x30712030703e828f,0xaf3072a3b051b48f,0xc1f4171db4b27d26,0x554b64a3ed2c1ca9,0x6c1c882883810594,0x4125107128820e06,0x5c43e4ea4ca692c9,0x440634e0e11924ca,0x69038389059019ad,0x304d241251251479] := by decide +kernel
theorem a16 : Q 128 [0x8,0x2082080028010410,0x40121041040600e8,0xf41987a3d060cc96,0x2636acdbc7bc91fa,0x56285faee0fc3748,0x40041000500008,0x2009082082080006,0x83d1e830664b104,0x76ac8df941f0e7e9,0x58b4aed4fc374890,0x4020001584004015,0x590824e441226c0a,0x55536b298760080,0x1800060a48ab10fe,0x3de28fcabcdbeeac,0xcdb1882082074405,0x1104800000280000,0x48010030000c1491,0x56287cdbdc3cabcd,0xbeeaccdb18804024,0x19500008200900,0x2082006000182874,0x3a0a2b32aac97f8f,0x79579b7f13fdab3d,0x6c62000410000142,0x4100090020060104,0x28556580060a48a,0xb36f70f2af13be6d,0xfb5666d8c0000104,0x14000208024241,0x30661300030663,0xd1e830664b10476a,0xcdbc7bcabc4cf89b,0xd77d30dd8e493993,0xdc8e92417dda4449,0x73df4664b2d90cb6,0x6bcdb63ae7b79a47,0x92fb6ffae0fd0763] := by decide +kernel
theorem a17 : Q 136 [0x82,0x804820060100120,0x6a468100902605a,0x90a0000c000a90ac,0xaddbc7bddbcabd04,0xe1ae07f2acc14410,0x4107028820920928,0x8389441c082a8a0e,0x6a60824924a20e2,0x51341441c082ca20,0x928838945d07032e,0x27727526534964a2,0x37983b422324994,0xda41c48ac1cc80cd,0x69826b24304d2514,0x6264a28f215103a0,0x12986004005055,0xc05a00a00a94c130,0x2a01402152146a4,0x6facf3ea53e8aadd,0x7277567a91209026,0x10030090260480,0x10000480012001,0x8095bb7a3ff4af4c,0x3e55a2dc9d1598c0,0x1040004805440a8,0x2001ebaa300aa,0x84102a0507280215,0x21422bbf5373fa9a,0xaea72b5db93aed67,0xa9924e64f723a490,0x5f768639ec44c73d,0xf466632d90cb66bc,0xdb71b3dc6d23e371,0xde19ef0e83a76d89,0x7a1c4b372391e704,0xf6d0e659ae344668,0xf38278a7a10de399,0x4de6894f42698c36,0x8383f83f45962b41,0xa6dc1f078315a0d3,0x74e319ce169b2973,0x5360002080009002,0x800080120801198,0x104908740a0e1000,0x46615ab2efe3de55,0xe958a18ebbe986e9] := by decide +kernel
theorem a18 : Q 144 [0x9,0x2492356050285492,0x46ac0920a56ea1a6,0x4904d45235d58111,0x90d939b273051468,0x2c9b2ab7cb2af296,0xb8ac73e54b77dcab,0x9b4edb6a6ca6a3a1,0xd8d35115a3b5a5e3,0x98ad1e74a9369a27,0x3c5eed5be39e39cb,0x3cb1f7638ec38e74,0x1d8d242a15248140,0xa42a1524812414cb,0xa48a960446430532,0xc826a05936556f95,0x57295f8ad83e54b7,0x7da439b4a4924954,0x2828149249542824,0x8292ba9ad664904d,0x452772c088c860a3,0x5955954164d955be,0x555ca56e2b55ca89,0xefbb373513c92492,0x5965984c64964924,0x9649661319259259,0xb498c92c9cc939e2,0x2b24365921b38b21,0xb0dc0d5bdf6a6efb,0x48f81aadf6a6efb5,0x3745a9ba9a159249,0x2050394c13512ab2,0x8a205c4d82a83858,0x41d92481041ca244,0xe40e519041058bbb,0x50944525a15123f4,0x65689ed155bec11c,0x6b3d4820a288288,0x20e4790510412412,0x510723db25101828,0x820e07544a7c1048,0x64924325101b4c1c,0x4a20305107020b28,0x824a20e25175460e,0x7032e28f2752653,0x4964a2037983b422,0x324994da41c48ad5,0x618399019ad304d6,0x486a957826928a25,0x4e4a28f20a288208,0x20e0510412412510,0x703910410703a820,0x9249288381c88288,0x3810594412510712,0x88381c0cb8a1c9d4,0x994d25928a3c83b4,0x22324994d2470712,0x88399019ad304d25,0x104d251479251479] := by decide +kernel
theorem a19 : Q 152 [0x5028005010540140,0x150140142a050224,0x2802811201240535,0xa9cd4b73593d595b,0xa96eab279b4baefb,0x6da8aee84ed76da1,0xba6b21db6aeed91b,0xba3b5db686ef8c16,0xbbf4c6637597efa8,0xafea8cc61b1596bd,0xb23b4c76a6cc61b5,0x1f1995bdb4bb6875,0x3f515c86d321aac0,0xa28140740082a00a,0x2a00a82a05028a9,0xb0a8155a5854414c,0x68d5323f800a0154,0xb20a9ad2e6aacd55,0xaa5deeaad54cfd63,0x28143a050a8156a,0x5028a0000200000,0x2000280552c82a6a,0xacd559aab54b9dd5,0x5aa99fac60500514,0x54042d000a05000,0x400050743a1502ad,0x5601d4b20e9aade6,0xaad52ff55576aad5,0x4cfd63490a854920,0x50290a8549204105,0x12a8229208391044,0x633056049c8ab7a2,0xab44c1d12f715aad,0x1699fac6aaaa97fa,0xa13f6d7557596ad0,0xc076aacb5746eaed,0xd55d65abe3d576ec,0x8d53180de6897bfb,0xea2bfa8aecb4970d,0x8acb3dd65bacba9f,0xa8ae03dd80d565de,0x5ce630998c272309,0xbcc2663d1e8f4723,0xd1bcf466331b83a2,0xbbcfb8394ca658f2,0x331bccc6e0ef32df] := by decide +kernel
theorem a20 : Q 160 [0x92486454534592,0x4145c1b8138a96e8,0x62b2dc54b70561b3,0x4864b41b6ec7c341,0xc7398f98ba0d61fd,0x755e000208000800,0x2014001020514002,0x122824060e022118,0xcc924d6d9bc33556,0x6d21b19f36945b8f,0x8000000144400000,0x288810288050055,0x4914015584424102,0xc1108c664ca4ca6b,0x6cde19aab34c3c36,0x36e6bf3a2dc7c104,0x1041049249541848,0x208208248248a0aa,0x48208ac579305904,0x995125106122b061,0x20b26923324919ba,0xdb68be1a2d4dd16e,0x3eeb1af45d28b537,0x28a6b028005140a,0x80140a1516aa9,0xb0a882c28d580a05,0x402a15b696151,0x509a35601240535,0xa5cd559aab5556bb,0x5f75523f522a6c51,0x4554554534514555,0xd51aa28ecdca8aa8,0xa68b68a0b0582d52,0xda0da9d56c1e8355,0xa2bafba8d21ca748,0x140a050280020280,0x2802a028140a00a0,0x44a00a8112012405,0x35a5cd559aab5556,0xec3fab0ffa9028a5,0xb005140002005140,0x1400020000800020,0x2480a6aacd559aa,0xb3557eafbaa90fa9] := by decide +kernel
theorem a21 : Q 168 [0x124,0x93a9548140a490a9,0x548104144820a2a2,0xced0d5a4da0aaa60,0x44633055b8260939,0x156f455689b7a2ab,0x15aad1691fac7b6b,0x75b7d351c6bf7df7,0xdf7d47df7d477beb,0x4d1d71673a1d0f76,0xade99e99e6ce68fb,0xb48f61a67a0ec600,0x208000800208000,0x9090410400c00cab,0x50521182f36f70f2,0xaf58f1af86c6fdc6,0xe3e0820a20da0e07,0x209209288389441,0xc0aa0aec1c0d4c10,0x49249441c4a20e05,0x144dbc1c894c147d,0x4570516515d9b383,0xe92880cc1c1c8a0d,0x97d921b25144a60e,0x44d7c9b59cc10da2,0x832510436898fb28,0xb65164a2ca2d1619,0x28a28325144d5f6c,0x53c13d8dc8e44a78,0x278d3f68f636a68d,0x4d129e65e2998dc1,0xf14c365351f347c6,0x30199fe299a1b418,0xaca65344a78c6533,0x177d86d12986e965,0x349744a603337db6,0xd4d9723a1d8d3510,0xda3ced714ce62bd0,0xc3290da68eb4344e,0x793ddab7c2f870b4,0x8fdda47b3bb3bc6e,0x9db1af1af6372391,0x29e09e35e35ec6b8,0xd145129ee726f14c,0x3723c530194e869a,0xf8a6686d062b2994,0xd129e3180df6894c,0x36e3e894c070b299,0x978000a000051100,0xa22040a2016,0xd028848a00b21048,0x205822118cc91592,0x2b351bcd5073655c,0xd3270dd26d28b53f] := by decide +kernel
theorem a22 : Q 176 [0x500502,0x8000080140a00002,0x500a050a8542a055,0x501502250005022,0x814d6973556aaad5,0x55bed7dd56b7d482,0x88209a09a0828820,0x9209288389441c8f,0x209a09a08a282082,0x4924a20e070a09a0,0xa2082c145944177b,0x4d25196660e3790,0x4194926525107038,0x5c4925105f64ca0e,0x25164868c4d90182,0x6928a3c928a270e1,0x5005028000090140,0xa00002428147a1d0,0xa8740a85140c00a0,0xa0125410aead4faa,0xadd55a2d83dd4b77,0x5adcda76d6eb6fb6,0xa38d7efbefbefa8f,0xbefa8e87df5a68ea,0x530d9cf76adf0b59,0xf85a47eed23d67d6,0x7e374a48542a4902,0x8148542a49024829,0xaad4eaca9ad9749,0x150a6a5811190c15,0x6b2c828a54164d95,0x5be555caab15aae5,0x4b77da479b480151,0x6803d168090a150a,0x803d1e80080e8f41,0x451a3d740f41468f,0x47a8368d66db6556,0xfa9a43aecdfd7691,0xebb6775da439b482,0x8328368208381c4,0x824a20e26504d05d,0x5760820e06a64b2,0x4a209a4ca09a0cbe,0xa2b832832fa8ae0e,0x94a78cabb37f07d2,0x652195f83a5e41d8,0x1449b5bac1371328,0x21b94c9f17de21b0,0x7626544a60eb2987,0xe2ebc4064cb8bee5,0x61932a3c932ca6ee,0x500502800008014,0x2354028142a15,0xa81545400500aa5,0x810a9ad2e6aad555,0xaa69eeaad54cfd63] := by decide +kernel
theorem a23 : Q 184 [0x2080000028,0x804820040820824,0x1d8740ab2c040154,0x80492cace2aac53d,0x8a7b14f6bb747369,0x208200208002841,0x40208080e8f5658,0x4802a90f47ab2352,0xcace2a438a7b14f6,0x29ed76bde6d22012,0x100056004104020,0x40090820142ab2c,0xa925959c5558a7,0xb14f629efd5bfd63,0x410410412410722,0x820a20b28824a20,0x93a8319249071381,0xb49c40648389c0fa,0xc82693a82e80d59c,0x6ab019ec867b75a,0xdfa36344f6b28a2c,0xa2c4bab2c964b540,0xa072292c89c81448,0x20a05944144a46c6,0x89ed155a27b94f64,0x35bfd63000104000,0x509041040080121,0x20ec416855658015,0x24b2b38aab14f629,0xec53daedd1f58e41,0xdc923b11d241dc46,0x7beec2ba6bdb5349,0x6ace5b4cf3d9ecb6,0x7b91af7d8ec720ee,0x491d88e921760ed1,0x90c83bf7dd8554d7,0xb6a692d59cb7c3f1,0xaf796cf67b3dc6e9] := by decide +kernel
theorem a24 : Q 192 [0x2c96,0x4b540a051512ab41,0xda8b3b43516f7260,0xba09aa9ad4c92c89,0xc81c890415016510,0x54250a89ed13da2a,0xb44f729ec86b7fac,0x6b28a2ca2c0bab03,0x9149248140e59259,0x139028904140b288,0x28948f0d18a74556,0x8c17cbc321acf58d,0x6592492052c92c91,0xa0832a9925913903,0x9424107280b28826,0xa541352a8a53a27b,0x455689cfca3ce435,0x9e4a712082082054,0x40651041040200a8,0x4000004801003002,0x913b58f253e3de55,0xe3973477e559a495,0x59248140e492c89c,0x81554516511a0ba0,0xcaa4241072059441,0x44a4629d155a3c34,0x60be5e19cdd1f58d,0x6592c9240a0728b2,0x8a2ca234174115a4,0xb207284820e50165,0x104d50915a1514a7,0x4533d138f9475d17,0x63c7bd05fb6c6e47,0x2273f8e5f417e874,0x3af66e8f5bda2c3d,0x647af7aa671f8079,0x1bde319a0bbde0e2,0x77b44a7a4693058c,0xef7a4633bd9b3b90,0x77248ec4741dc83b,0x8ec467beec2aa6bd,0xb53496ace5b59ff1,0xaf796cf67b3dc6e9] := by decide +kernel
theorem a25 : Q 200 [0x1,0x4105d041249241c,0x8820820b28824824,0xa20820ca4932920d,0xb688c92412414496,0x496512494513580f,0xfc06ab01c43cb7b,0x2fbad668f6d18871,0xade44006545a0000,0xa028820f5da18547,0xa28ec1cb0f45a00f,0x40205a3df7262d1e,0xfb8b05158049244f,0x7533daed56bb3dae,0xcf6bb5bfd4e29db6,0xbb6bb6ba8ef5db7d,0x79dbef28eb6db697,0x6a36db682f02cd79,0x9ecf67b45755a2b9,0xed15d6fca74ab752,0xd2490281cb2d9249,0x281c92481041d92,0x27205320828948dc,0xd1b9a2fae8aadd6f,0xae0359ea565924b2,0x40a59246820a20e5,0x92489c81491a0826,0x8396641050291b9a,0x27b455688f7a4e9d,0xc86b3d73490ab249,0x281c92c9138dc9a,0x554a2ca23415414,0x41ca2468209a0a64,0x105129179745568f,0xd173f7dba79cdd1,0xf528d592492c0a46,0xa48d241441356492,0x24d40a4b020ea0a6,0x4104d4682a5b9ca7,0xb9593c874cf2d243,0xe99b73490ab24902,0x8135249624d40ba9,0x446a88d255051072,0x8960410d82990414,0x4a95e5e555cbc345,0xb9fcae9e8b747369] := by decide +kernel
theorem a26 : Q 208 [0x540a00540a00282a,0x150a80a814194074,0x2a0a2150a8a05a08,0xa85502c2a83aace,0xeab7ba97feb6dd46,0xf75b66d205140a00,0x15800280280401,0x40a150a8540a8d58,0x400a82105629d5,0x69755b6ab2fbadb5,0x595f58c104104104,0x9241c882082882ca,0x209288249a08ac92,0x4a2092682293880c,0x994124d06d24124d,0x65501c5380da5c06,0xcbe436dbad99d1b1,0xa294eb215642ad52,0xa0aa855925923410,0x65072292c89c8144,0x820a05944140a452,0x9d156745a5d165f9,0x5b643667c94e0000,0x5028000280a28140,0xa050080010057686,0x50a8141440a07a0,0x8415567555bd565f,0x55b6bb6daacafac6,0x28a28aaaaa8a8e14,0x575462a3bb155151,0x15d75472da6fa94e,0xacf2356f4bf65f91,0xb6e46db41d8e4324,0x91588e92154551a2,0xd3164855151145f5,0x472fa6fa6b56735a,0xb79adb7e35df46f5,0x8f41d200000740a0,0x743a4ba1d003,0xa0024101040a2820,0xeda74f6dcc0777f6,0xb13dacceef6d18ff] := by decide +kernel
theorem a27 : Q 216 [0x55554763b56d,0x55d5552d8ec068ab,0x3aaadaebb4b55d51,0xaa6b01a2efb4b755,0x4daa6b1d80ce9fdb,0x5575476d2c17ebb4,0x376860b775c580d0,0x6d352f0050281400,0x51a000a814020,0xa050e8542a055a8,0x5401408080104157,0x9755a9d56daabbee,0xac7aacae6d2aaaaa,0xb6a8cc6abaaaa5b0,0x990e5567555b5d76,0x96abaa354d64375d,0x7546eaa9b7686aa6,0xdd7edaadb4b5182d,0x1fed7686ed0c16ee,0xb8b21b4c00e8143a,0x15860a8000b4,0x283a150e8141b51,0x358b40b40b41b6d0,0x2087af2e8b4bfa7,0x5feb6fd58ff599f5,0x2b6e52c923410510,0x722925b248149244,0xe40a48d041341753,0x20828148ab3a3734,0x5a5d1b8749d9f90d,0x99f5cd0b8d691a92,0x34905104d4524923,0x5d40a49224d40a4b,0x20ea0a64105d40a,0x9559e5b9cb7ee43b,0xf96e5c8701e6dce,0x49245623a4324315,0x151dd8aa8a88a2da,0xa396d36d35ab39ad,0x5bcd6dbf1b6d1bd9,0x7d07480150280000,0xa015005542a0100,0x50a8740aa9ac3a05,0x510a80281e82004,0x107559dd56f75b6b,0xb5df7563dd657369] := by decide +kernel
theorem a28 : Q 224 [0x49242ac90,0x2083924b215644e4,0xe448208aa2d55a0,0xaa0aaa0a0e32829d,0x522ace8ab7a297e,0x8a5f8cd2fce720fa,0xc6b2cb2592d50294,0xc9249020a4b22720,0x7284820e50165107,0x2541c4ca8b6d1b1a,0x2ab44f3e521721ac,0xf58c482080000202,0x82081502a340a20,0x2002a4680200600,0x522766deb1e3de55,0xe3c73483e5598288,0x2882882a83914bf0,0x72b4305c60da4ba0,0xda4a2ea8c1c8a0c1,0x41c0ea0824924a2,0xe25107028838144,0x1651049441c4a20e,0x6526482c94512983,0xb44c9119cc10da28,0x32456086d921b243,0x2456090c94514192,0x8a27bf8f5f32fe8d,0xe29e8dea59b4bc13,0x46978a7b6c6ea8ea,0x89e7e3c7c53c1b29,0xe01e44a78c6682d0,0x62b2994d129e31a4,0xc16894f52d1299a7,0x7eb2495c94a08328,0x2a6852c9674a6906,0xc104d53249139039,0x2468209b8820ac09,0x3913da3db455688d,0x386f82b90d67bb62,0x2b080aaa00000515,0x550a80,0x1500a012c82aec7f,0xba76eecc3a2ab741,0x3dd59eed8028140a,0x2b002800556,0x8601005028742a15,0x282885405408080,0x1041579755a5d56d,0xaabbeeac7aacafa9] := by decide +kernel
theorem a29 : Q 232 [0x235246920a20a29,0x23520da556041350,0xa6a49126a04d4960,0x41d419532082ea05,0x4a7b96e72b5390c6,0x3e50ef21c079b483,0x2ca7b06506505d04,0x660da0da0e76864d,0xa0aa4a2ed0c1d2f2,0x820820ec0924826,0xe26504d94f608208,0x2cca093283899413,0x4105124919928826,0x924304dc49076265,0xb790756406c80c99,0x41d49951e49951e4,0x4000904104010004,0x10400242080000c0,0x502acb00aa4a92b,0x36f283e55e1f7c45,0xe43a466b31041200,0x4010124204000a9,0x6004800400001800,0x1521495ad1f1ef53,0xbe55e22701837cab,0x3028805140000880,0x164200a001415800,0xaa840000114011,0x254946d8b9a7b369,0x9cd64f9461cd0e79,0x7a60ca0ca0ca0ba0,0xb8c1b41dea2b839d,0xa1936836928db4b0,0x74bc8208208381d4,0x9649441349941341,0x94106507632824ca,0xe26504d07605124,0x46eb04dc48ac10de,0x293c4160ec4ca894,0xc1d74ef149e20324,0x560a4c9951e49951,0xe5649648d0419414,0x5442ac2e2d0ab0a6,0xb4aacea8c1541345,0x1da9925913903912,0x83902ca209a8148,0x9ed14a745a5d13d7,0x9487c86ccfac6b21,0x5642ad50a0aa8507,0x2292490208396496,0x44e40a2410502ca2,0xa0522db4629d155,0xa2cbf2b6c86b3d63] := by decide +kernel
theorem a30 : Q 240 [0x410410412412,0x4127030104104924,0x9049c0aa0a20b288,0x20c4491190c105a2,0x82d109b2cb20365,0xd01b2f80cf60333f,0x39db3bee27d1b1a2,0x6bfb6d903f04c360,0xb2182d189e2deda2,0x79966bed195189e9,0x9e407c630db0f22c,0xfff2363c9b21cec6,0x74b15c0d861b61c4,0xd11c871321c4e492,0x19059a48648286f6,0x921b604d109f22da,0x5bc0b099cce6536d,0xc2d7bca691e9b8ef,0xf77a78dd215028f,0x42a1d0aaa6b0e854,0x584175102801d0a8,0x285a2d003a014,0x1d0ebaa30e875d51,0x82ea2530e8082169,0xfbda7bf5a5ed23fb,0x51bed667d4aaadae,0xbaa96dd54b6894d5,0xf6d755755473b6ba,0xa3551cebbabbaba7,0xdf40f233da2bb53c,0x8d89e4743e53a564,0x91a08288391e5259,0xab240b041354c92,0x44e40e491a082683,0x9d4c820a05227b46,0xe68b4ba246e93077,0x21b33ea42aaa8c05,0x550000002aba0000,0x2a8540000056002,0xa01402086ac4ee9f,0x3bb734556eb13bab,0x3d4828a27b051051,0x51051051b4f9c1b,0x41b49b4154945da1,0x8391e41041d81041,0x24907625107227b0,0x41041651049441c4,0xa20e041949265076,0x251b4edc1d8924ca,0xe25107320304d25,0x104d251479251479] := by decide +kernel
theorem a31 : Q 248 [0x20100100594,0x41000101041008,0x10208050ea90015,0xae92325fe3de2ff,0x14efc56dfb7a7ac6,0x924a289028149289,0x54810414b2c4e40a,0x2a2d026b127305d5,0x2022319ab7124a2c,0xbe89ed136f44cdc5,0x64ce8be9eb1a4965,0x1448140e512517a9,0x208394594590394,0x24e608ac1c466adc,0x5b245648ad14bf44,0xf689b38ac97d1713,0xe9249240a0728924,0x9020839459459139,0x120a901118cd5b8b,0x64ca4ca8b6d1e1a2,0x60e88038ac93d16e,0x3fac624100800420,0x800802ab010483b1,0x49bb02815535aca,0x642f100801000aa4,0x2463d7c7bc84f8bb,0xc56df77a7ac62082,0x805116104800002,0x20201002001,0x54848c83f997f417,0xe2e715b7dde9eb18,0x8001040004048000,0x87a20100204100a1,0x55960055212332fe,0x82fc69f905c56dfb,0x627f58e4907720b3,0x492417ddec09c460,0xb696c1613099cce6,0x5365f38f3d94cd1d,0x36dbe8aef4e7ff63] := by decide +kernel
theorem a32 : Q 256 [0x1248d4945,0x140e5124945e824,0x8390a8d48d501354,0x522c0e24342c64e6,0xc9cd48c80d939ca9,0x7f29ee537f15cae5,0x377dc5f9b4a4924,0x90281ca249240920,0xe42a49464d496044,0x64342c6595232036,0x5195b72f0e52bf15,0xcae5a5f6e3e6d296,0xcb2592d50281c8ac,0x92c91a0832839149,0x644e40e5536a1208,0x38543750165104d1,0x546a1328a8342a29,0x4e89ed155a284f29,0x4790d67ac6b64924,0x90294c9249020a99,0x2591390394241072,0x80b288392a0e4aa2,0xdb47868aad141f94,0xa1c86b3d63592c92,0x82a4e8281c6a4924,0x820e51259139039,0x4241070a0b28826a,0x549952a8a5fa27b4,0x55689dfca4fe4359,0xeb1ac92492050394,0x4958a2481041d925,0x9139039524107280,0xb28826a84ca8545b,0x68f0d155a282f293,0xb90d67ac69249240,0xa072892490208394,0x4a65962720722482,0xec088c660e56e2d,0x922b24568b6d13da,0x2ab44cdc564de8be,0x9eb1c921ae454534,0x5924145c1b9152dc,0x1596f162b0d9a432,0x5a0db7635ef41a67,0xc4fbd3a0e0ffd763] := by decide +kernel
theorem a33 : Q 264 [0x2c965920502a,0x6852ca2c902c104d,0x5324913903924682,0x9aa4641054250a8,0x9ed13da2ab4679d2,0x67b21adfea568924,0x8140e51649240a07,0x2c924082a4489c81,0x4c820a25232b44f9,0xd17d74556eb83701,0xacf529646a5aa4b0,0x28136546a48d2414,0x4136549224d40aa9,0x2c083a822a64104d,0x76144aaa5b9ca7b9,0x593c872b96921f4c,0xda51a92492050394,0x4854920410721524,0xb126a04d752c0821,0xb072159041ca1289,0x28cadb97872aad17,0x2b96945a9f9b4a35,0x2d5250140a891a90,0x2d458104d429a924,0x49a8135258107505,0xac82a42494653dc,0xa7b952dc867b94f6,0x439ff3699241dc82,0xcd249050ded0772d,0x8884e0b696c16130,0x99cce6536dc2d7bc,0xa691e9b8ef1077a7,0x8dd29249240a0728,0x92490248390a91a9,0x435935026ca96044,0x643072159641d946,0x406ca32b6e53dcaa,0xb15cae50ff7df4cd,0xa40005104000a220,0x805000a22040a2,0x140144245f49398,0x328162c46648ac91,0x59adb357bcd48736,0x2fc3707e6c5fa2e9] := by decide +kernel
theorem a34 : R 272 7 (p [0x12494cb240a,0x72992512a902083,0x94594489c81ca288,0xd8a305504d1476a4,0xc4104d1496a1288b,0xca1513f744f68aad,0x195e0c25c86b3d4a,0x9a1592492050394c,0x13512ab28a205c4d,0x82a8385852481041,0xca244e40e5190410,0x58bbb50944525a15,0x13ef44f68aadf611,0xe0359c92482cda19,0x24145cac8ac3118e,0x8b9070de55e681cd,0x67b35b07c8d9be86,0xb343fa6492416692,0x4828bb4322b11860,0xa2a0f61d80cde5b6,0x6b3d9ad5655f2b9d,0xd3cacd65964b2c90,0x281c8ac923410510,0x7229244e40aa9234,0x104d073aa34c8208,0xa8915237344f68aa,0xd129f49d24359ea4,0x45405400000a6000,0x1544000001542a,0x5402804907589d,0xd95bb734556eb93b,0xab3d4ac924920503,0x9448549204107289,0x6489cea8d039548d,0x41341ca320826a8,0x4a28545b68f0d155,0xa32b7d84390d67a9]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25))))) (A (A (A (s a26) (s a27)) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk B p10u3d2 p10u3d3 279 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem a0 : Q 0 [0x486430772114,0xd721dcc86430c920,0xb34924145da45623,0xc14500fec3b4407,0xcacf959f2b3e51fe,0xb359f4fa6d3a60ee,0x490263b166924907,0x721155c6c9077211,0xde6dd928ee0bea8f,0x1a5b14d6a9ad379b,0xdc9a6b25e6c66932,0x5ab3c96a3725a3fe,0x36b325acfa7d3ddd,0x32190c31c84551c8,0x734e432490263b16,0x6924804f14dc6c96,0xc942705b4b7b52dc,0xa9329acca6b359a8,0xdca690729acd87d3,0xddd321924864320b,0x3490c320a2ed22b1,0x18641dc998a6b161,0x7b9dc8a2803f609a,0x243e559fcaeff947,0xff2b359acd36e9b7,0x79d32141fee4300a,0xf249009e2cd2011e,0x422a8cd99e699bcc,0x90c66314dc6c8039,0x2cce0afb85ed5972,0x80d66adfd9acf66b,0x3597a3ff66b346bf,0x4f6748b08b08a03f,0x145155355142668a,0x280dc5855318b339,0x5a66f228aa9aa96c,0xd669ba8aa8b2ccc5,0x54599cbab2e501b2,0x1d90fb351becd46e,0xb2f47fecd668d74d,0xbece914514516116,0x1f6d5586296c8768,0xa28b08b3355f6ac4,0xc5999b28a02f161f,0x5862aac315368b61,0x8a43698cf77ea8d4,0x61b81b0c871321c4,0xfa6d7fd5bc1d65e8,0xffd5f4eb7d3d5f4f,0x574809c03e9b2d80,0x5cb6a32de4cb600f,0x2ddee66a385c4e66,0x74da8d17e9bc9a,0x2fd3713bda0f268b,0xf59ab3d66a37507a,0x51fa7d3f9acfe763] := by decide +kernel
theorem a1 : Q 8 [0x373b6d8dc,0x8e479d0edb1a6a2c,0xb35edaf380791e74,0x269a4b45189a3ce8,0x9a4f5479d687ca53,0xda6a0769af1da6a6,0xf04bab9d1ee9b746,0xfd24ba618618527e,0x3b099ae1e618611d,0xc2cd7e3e4966385e,0x70a6fc611f2994c1,0xdf3b9dfed40f49ef,0xf6aef047ab9d5fec,0x1fa6945145194660,0x34406880f9461451,0x9516034580d101f2,0x8b2c568bade68a30,0xa8ce68b08780d129,0x80f944a6eb75baf2,0x6eba1ced40f4af1e,0x76a6f043bf9d52ed,0x3789d3134638ec76,0x131d84c76a32db0c,0x76131d84c765b659,0x2d97a308b8ed47a3,0x87a6e261341ded5,0x5e0cf56ba97cf69a,0xf6eba97fa69775ff,0xd34841c1fe630998,0xc26a32deecb60f70,0x9dec26a399c4e666,0x331a8cc71307798f,0x768f741ded55e0c7,0x503d27b463a9bd2c,0xf4fce56967e9f20e,0x7e540fca8ff9fd92,0xd40e53473e2d22fc,0xaf9da6917e521fcf,0x24b06fe2f16d379b,0x4e9e41af1be6f7fb,0xe677cb4ff7ca3be6,0x683067c2e160c785,0x82ff9a5868f769fe,0xc9690f69fef17f30,0x5b82be36538dab9c,0xa6caf4cb94eb6538,0x5d253053827ca71b,0x61ba57d73eb874af,0x825d2be9bf53b94d,0x62f1b4bbc6d1dedb,0xf047c6c10f1b85d3,0x1b477ccd6fe9974b,0xbb0dd7ff0b4b3d6f,0xe691795d6d32e927,0x557a59d5ef1b58bd,0x6c0fe91703bccd22,0xf21864320ee0b349,0xc900ae28a03fdce,0x90c86149fc1dc318,0x1bc0ce29ac531b4d,0x43fb9d0f205f9158,0x8c3051404fb0ed10,0x1f2adfe546fcacf9,0x47facd67d3e9b4e9] := by decide +kernel
theorem a2 : Q 16 [0x943df2a39,0xe5d9cb2319a4dc56,0x8cf1992d19e91797,0x9a5a43c868cf9696,0x4369a33d22f2f34b,0x487cb28cd263325c,0xa1e721a4c86d3950,0x643a650efb8e519c,0x4e5e607139487139,0x7921c4e5998ce372,0x875d16eb0e790e17,0x2ccd161c796b7036,0x1c0d1ee4389b4ff6,0x33bd92fe70361c0f,0x2643898cd864389b,0x4ff64389b4fe61bf,0xdbb8c56e30d78ad,0x86e3ad8aca7cb15a,0x2eb62b29a2eb62b0,0xd3867c56e34fba67,0xd2dee3ada67d2be9,0xc74cfa71c32e2bd9,0xa71d1be2b46bb8eb,0x6e3f1b8eb6e38da7,0x1c31ee345861dc71,0xb45d2e399b8e37e3,0x48bb8eb69f70bfa2,0xd19fcbada7dc2ee8,0xb85a7dfe6e3adf8d,0x22fcbadf2d32e8b8,0x9d6fe6e346fc6d22,0xfcbadf2fd7cb61d6,0xfe6e346fa2d1bf5b,0xb7a2e270b4b3c86,0x190c83b82cd24324,0x9f8a29af72ac864,0x30a4fe0ee18c2ce1,0x5f14d62c26b49fee,0x718c97fb91586230,0x51477b041c06af20,0xe7e4f7cd3ca9bc16,0xeae7a1f4e9a64321,0x83b908a6b90ee643,0x218649059a4920a2,0xe56456188c1451de,0xc0ff01abc855f950,0x3f2bc7e54de0af57,0x3d0fa74d30772481,0x31d8b3492483b908,0xaae76483b908ef36,0xe8ee4b05b547836a,0x314d6a9acb79bdc9,0xa6b29e6d27692d40,0xe4b3d92d4df1b573,0x92c29f4be9d34c86,0x430c721168721d3b,0x90c924098ec59a49,0x204dc5572b25a138,0x3382ba5bc0b2da4d,0xd29851ca68e7a4f6,0x5353794d95f4be9b,0xe990c9243219059,0xa4861905172ee456,0x188c83b8cb14d629,0xaf738a628a13d81e,0xe43579503f2bc7e5,0x4dfcd209f573a8d3,0x6f4d32151a53e430,0x27f249026e2cd204,0xbe422d0d535e9daa,0xcb9218cc62ab9591,0x770b88b82bacbd2c,0xcc06e837d40e95f0,0x93a57d2fe8c7537a,0x57d73e96fe9a35e9] := by decide +kernel
theorem a3 : Q 24 [0x2d52481,0x7aa8a0281ca2492d,0x51aa2741641c9549,0x6a8dd506b5531d50,0x3aa8a20d82c90c1c,0xbd5351da34d29832,0xb20321bcc1d2f295,0x35378a4f1b7149e2,0x3319a4dc667b19a4,0xbdc61af1988de07d,0x346a491a8d494501,0x40e511a6a4a25d82,0x48390a9235464d40,0x9aa2d53ed4d476b1,0xb0b06524060e9794,0x29a9b51604919839,0xac90d955921b28c,0xa8e7952ff2a4be5a,0x433f2b75a6dd5855,0x855117aaee755755,0xd704d7622756174c,0x6ab2dda1aa6b4597,0xcaed57557554596a,0xb2dd5daee16aa39d,0x7597ae9980dd0f3a,0x81d2bf4a57e9463a,0x4bd2bf2b4b7a6dd1,0xaf4ee76db1b91c8f,0x3a1db634266b2d14,0x76d700f9c8f3a134,0xd89a2892d1e744d2,0x729b3365a3c80da7,0xcfeda6db69d2d355,0x865e568dfa726b32,0x5d269a69b8bd417a,0x8ecd865365e4d84d,0x37501ea3b3617280,0xe5e4d2d86cdd5066,0xc32a0cd875319a20,0xf15a2c43f294cd4d,0xa4e76939da4e7693,0x9dc4d1ce8df3dc4d,0x5de18f95a37e934d,0x34dd417a9b29b2f2,0x6c269baa2f536545,0xcbc9a5b0d9bad2cd,0x85d6833753440e2b,0x4587de5e4d4dbadd,0x66c30baf26eb69c4,0xdb74f0e268c70c3c,0xae274aa5d72f7b46,0x3edb687421b0590c,0x168c4f16f6d0e659,0xafb4654627a67842,0xfa10db0f22c41f91,0x103e4d90f26332da,0x283298ae06c34506,0x1b61a0d17e438990,0xe261d7473eacf68c,0x7497eac0ff5b0bfe,0xafa7aba65946728c,0xe52190c871394764,0x361ca3b19ca33948,0x7290cb72b2c864b9,0x596e30ffcaeb7190,0xe26e34da2c3ef2a6,0xc87131984c871319,0x84c86a339b0dd683,0x19dec39e8e7d59ed,0x35ec67d5f4eb6177] := by decide +kernel
theorem a4 : Q 32 [0x90c8,0x60b9e49204c59918,0x2df90bb4354d7af7,0x219204c762ab9591,0xd65c45c75dccb9ac,0xcdd153a95d2bf2b4,0xaff0e572b4b7cad2,0xdeb3d9d30c30c293,0xf1dc26b87925c308,0xed966bf1f2cb31c2,0xf3864723298adca6,0x8353fb2ff6a57959,0xeff6a8795ab9d5fe,0xd6f12fd28a28a343,0x95101a2034407ca2,0x4b4519516034580d,0x101f28b2c568bade,0x68a30a8f967339a8,0xd1299cca6894dd6a,0x395d68351a9fe5a1,0xced4af2b5dbced50,0xf2b573aa5d670ba6,0x162d71678b1d365b,0xa596d465b7996c57,0xe5b91b2e465b79b2,0xd19e2b74da8d36f3,0x4da3dd55e9bddd2c,0x52ea57959ee56a87,0x48bacd22f4a5de57,0xc8abf952bf2a3fe7,0xf64b71bf2b7fc5b8,0xdf95f3b4d4aef36d,0xf3c92c54f8bc5b4d,0xe6d395f229f8df37,0xbfdf33be5a7fbe51,0xde99741c2c52f0b6,0x9fef948beed17e8f,0x769fec9690f9dcaf,0x1628f14389fe3653,0x8d89dca72bad94fd,0x65385d253ed89bca,0x71b523ecc4cf5bd9,0xeaf67ab4ab94d4ef,0x1b4b3c6d1df5b8da,0x8bc4bf1b85d31b47,0x7ccd22f5bf9895c4,0x9f0b487a49d2eea4,0x7123d6d24f5bf9a4,0x5e98da5dfd68bf4b,0x3abde66957469a8d,0x4b54a280a07288d4,0x900d44a9a22f0490,0x183a5e50a8d469b8,0xb5aa0dbefd6a6a3b,0x58d6983292880da6,0xe979429a5b491aa,0x326a04d514581265,0x7215901b2ab2036,0x51943df29ee5a654,0x9786fe5693e9a351,0xab546a9a8ed43610,0x654683a5e5436146,0x9a924a280a072892,0x4a2541241c85491a,0xa326a04d51458126,0x507215901b2ab203,0x6519447f2a39e54b,0xfca92f0dbcad27d3] := by decide +kernel
theorem a5 : Q 40 [0x8,0x8f1d16da29874616,0x8f29876da2f34678,0xefe5583a28cf01ac,0x1d15180da6b071db,0xa25385b6d1451e51,0x1d7ca430190c06d3,0x44a6031d3a239f46,0x168f2e345f70b440,0x70b47901c2d18dcb,0x1b71c4c72e38f01a,0x3dce713418e1c070,0xb9d8bbd18df22ffe,0x59cd1713998dfd18,0xd80e168d6dd79399,0xa2fe59980e172fac,0x70b85dcc070b698,0xddd13da3c3451479,0x46572a2034406d34,0x7b6031b7a2367478,0x689ad1e4d6aff452,0xbfab1afcab0721ea,0xc0696f21eac06d35,0x4bfcd1d99ad48e8e,0xad1e538e8ae3c6ae,0x880e947901ead18d,0xcab874e3a37d70e3,0x4f01a3dce69bf41a,0x97c070b4dffcd14d,0xff2a474e39cd38e8,0xdf5c3d28a6fdd7ab,0x4468eebc9ead2af2,0xe4dd7ab975603d5e,0xac67e0385b4d2ae8,0xa28c2d151a3ca2f3,0x95101a20369a2530,0x1c2d129a2ab4557e,0x8f288cde552780d4,0x9e0369a25301c2d1,0xd9a30b65abfd1e61,0x7fb71ac1d185bee1,0x6a97483a2cb01c2e,0x7632f47965aebe58,0xdb8e2632718f80ef,0x68b89a89c62e0385,0xb4ff68c6e162d75f,0xba2d171399a31d18,0xd80e16e3187bee77,0x3355bcb3301c2df7,0xeb85a59c070b69fe,0xc070b85a59e430c8,0x6482cd85ef21920b,0x9c514d7b95643218,0x527f0770c7434d38,0xa6b16135a4ff738c,0x64bfdc8ac3118e8b,0x859f0de55e455fc9,0xef995f2a8795ab9e,0x86b3143d32190c1d,0xc84535c87732190c,0x32482cda4905172b,0x22b0c463a2e163c3,0x79579183f2a57e57,0x6fcaa1e56ae7a1ac,0xc4ff4edb6c69a892,0xf9db634d475479d0,0xedaf38068a3ce841,0x60b19a8d1479c639,0x5460b479d686d352,0xbb4cf6d3543d6d5c,0xe8f759c2e9e45ff8,0x970a53f438a7a105,0x92cc79bd080c9743,0xcde870bdf6c6e472,0x24be76351451470e,0xc178864bc8e49ca3,0x32de0196cd798bbd,0xe6db95b99de6a879,0x5ab9f26d6f29f6e4,0x32490c864166d218,0x64145cbb91586232,0xee32c5358a6bdce,0x29da2e15fc3496af,0x2a57e576fcaa1f99,0x5cad5cea35989be9] := by decide +kernel
theorem a6 : Q 48 [0x16492cb28b240a0,0x728b6512ed204107,0x28b2891390394534,0x2b685a353ec14419,0x41c8f2a631a88d84,0x1705504d14262304,0x13451eba84a2292d,0xa8b6d1e1a2ab448,0xee19f04f9cd66ac2,0xa34a7ab0aa46f55d,0xceaaeabae233aec8,0xbeac2e98d565bb43,0x54d68b2f95daaeaa,0xeaa8b2d565babb75,0x96aa39d77565ed66,0x6e8ebd4ae95f95a5,0x7c6be33755a5bd73,0xe96f59ece9db625e,0x8712cdc8e479c13d,0xb439966b8d171a3c,0xe09e29e84379129e,0x84d3186d0643f203,0xa2a315a0fc6457c1,0xe0c56834d8f3f18c,0xe6f34da9fcd4dc2d,0xb63573dc2d20e18f,0x47a8bc89fb6c5bd,0x8dc8e479c13db635,0xc68b8d1e704f26f4,0x21bc7329e3436832,0x1b8ffd115a0f430f,0x2c562b41e319cde6,0x9b53f9a9b85b6e9e,0x1c2c65f0b95d34a8,0xbd36f1ba64924321,0x8c38a3b5d1582e49,0xc65c91c658aee05,0xc223c8630e14d764,0x3f82b21bcb697696,0xc572329db23b6462,0xb91b0d17f2470361,0x86c72edb5c39ec64,0xeab5c3cad3ee17f4,0xfbf4eb7490bc84e5,0x325907d472325bcc,0x9641725c8d972365,0xdec9640f29fac80e,0x53798ffca72391b0,0xd17e90fc9a2fd063,0x8f6d8d3cf631f558,0xfdd6aff359fcec63,0xb1d84c76131dc8c7,0x6f32584c76131d96,0xd964b65e8c7de3b9,0x194de7a39184f769,0x8f50fded21e831c3,0xb6d4be7b18bb91d4,0xbeb30bbaffd2ef48,0xf9c7be630998c274,0xb09bcc263d70998d,0x972365bcd966331a,0x33c79e637998d374,0xb487b0d17e8bfc9d,0x2c6fedba4f68c755,0xa45e5691759a59e9] := by decide +kernel
theorem a7 : Q 56 [0x36c6bc5b,0xd8dc8e4704f1af78,0xf635c68b8d1c6d2c,0x364af46462b47b9a,0xd1de686d1ee4bf25,0xba22b47ba25399f2,0xc56886d13994e169,0xe75a7ad3e1632f85,0xaa1d25e92f517a3f,0xe374eba82c160b2d,0xea6b05ea33d467a8,0x2df60b2debe305ea,0x337d8cf505a8f525,0x782f52538adf649f,0x1986e074b8196e07,0x319a3def63381a3,0xdd24e9e7463a31d5,0x72b493a31d24e8c7,0xada3fef68c75b2c9,0x4d0ac90281ca623f,0xac944ae237a52820,0xca0e4795165b12d4,0xd0ad892e8d41b49e,0x4c1441365c58391e,0x54c13594489c81ca,0x288d842f05504d14,0x7788209a28f9d425,0x117942a23c744f68,0x923d15586fc16e43,0x59acb29a153428d5,0x814560723ca9a15b,0x24a2c90281ca24a2,0x5520410728b28913,0x90394511b084e0aa,0x9a28ef10413451e,0xfa84a22f2854490e,0x8b6d1e1a2ab0db82,0xbc86b390c924145d,0xce09c92190c828b9,0xd90c861cdc8ac311,0xd07707663cd8a6b1,0x4765bcde0992edb4,0x169bc6a6ede5b7c9,0xef95439ac51e1af5,0x73a8d671ba743a1c,0x53d09a63d0a343d0,0xa24be76d8dc8e449,0x7897b1a8a28a3876,0xbc4325e4724e519,0x96f00cb66bce56f3,0x1dfcacf6f355b0d9,0x5f935994e9db6c4b,0xc4b3723b6d8d3514,0x51e743b6b807ce47,0x9d09a1b41a23341e,0x992d2633479c634,0x793536d31dbb4cf6,0xd355c2e575ba726b,0x3e6981387f721863,0x90c098eed09a8f37,0x219426d3cdc8611f,0xe490270262cd2490,0x8ce29b8d92d83309,0xc16d2ded4b693d4a,0x7db29b6fb67b29aa,0xca72b0d3829f76b3] := by decide +kernel
theorem a8 : Q 64 [0x52d8a6b,0x568629ad5a18a6b3,0x71629ac5359ac515,0x515514d145155155,0x14d155549cea8b09,0xb9d175d7554d78b5,0x5e2d578b55aad50e,0x92f537d0d1ffcd22,0x96c514b65b545545,0x34514514b629ad51,0x5514d155f696a8a6,0x3372b437686a34d3,0xab4314766bcd9b8b,0xc3be73768a0b0582,0xd52da0d3ce8355b2,0xd50ea355a4bd4dea,0x347f92e914d629ad,0x5a58a6b568629acd,0x698a5b14514b65b5,0x45545345145283aa,0x2aa29a2ab6d0d514,0x266eb450582c36a9,0x6d06ab41aad56ab5,0x1aad19ea6f51a41c,0xa748a6b4da53c535,0x8a50f14514a0ea8a,0xa8a68aad2c5f1ab4,0x314d66b4c5f18a9b,0x4daa2aa29a2aabb6,0x5aa2e8cdce8babef,0x557c6ab587a89d56,0xa2755aafd5696f53,0x7aafd1fe8c7a4535,0x8a6b149fe28a2aaa,0x96d514d5454d8be3,0x568629af5698be31,0x4577c743545d4555,0x5f1aa2e8cd71ba2e,0xbaeaaf8d25eb1f51,0x3a4bd44e92f55fca,0xd2de92f55fa3fd18,0xf4aaaaa6b54d7eda,0xea33d54dbaacb6aa,0x6b57c6eaedd65abe,0x3755d576ed2d535c,0xad33495feb2fc7ef,0xa8cf0d86c97eeb2d,0xd6586d32fa929ea7,0xea33d569e74afaad,0x2de4f7583aad2de9,0x2f4b7a3fd18f493b,0xc9ce4df4dd2e86cb,0xa1eee87e3f1b2d96,0xcbf1eed96cbf1eec,0x9af4ba5a43d1ee8f,0x725beee9690f55a7,0x9d56ab267931d22e,0xab48ba51d41f6386,0x18613184d970f30c,0x308ef466bd1f30b2,0xe185c28ef4da33d2,0x1e5347bccc93eab4,0xf3a8fd56bcf483ae,0xbdc8ec676eba6be9] := by decide +kernel
theorem a9 : Q 72 [0x16,0x591a90a95492c0a0,0x4d42a54d2d7a171a,0xd646920305104d47,0x9429b334aa152469,0xa08209a8542a353a,0x8d24d7596854b020,0xd4c13554d9041352,0xa09a4ca6cce56dca,0x8c79786a4f95ca8c,0x7527acbf9e4964b9,0x1a8e47cb4f949fc8,0xd972365c8d96d365,0xc8cb2e57791c2cb4,0xed329c8e477b47be,0x4d34e9a745fac7d1,0xfe8ff483aa1d5dea,0xeff9a3fff74a48d5,0x6acb248d581409a8,0x54aa5dac8d491ab0,0x24826a151a6967d6,0x37946fa8cf46a37d,0x467ac6a0d9357659,0x75eb2eb25104d479,0x429a53746e06d673,0x4d5e9a5476516ca,0x2c135141a54d2978,0x26b28b35872a79e5,0xe1ca58f718c9e546,0x3ae3d65fb641ea1e,0xda9b29a8a0f16f16,0x1f32f634d45c68a0,0xf42f15ff20f541d2,0xd21f9068b41b0cae,0xf9468b71a283c56f,0x95d6f34507aa8d06,0x53f45068bc9a0d17,0xf136da83f865672a,0xfc4c63ea97507eda,0x1d0eda9b2e449787,0x7a1d0ec69a8d4d12,0x5e1de8dc6caafa1d,0x4c7a368b65e41a2f,0x231bc138da63e539,0xbcd18deaa345068b,0x293c4db6987e1a61,0xca9f1318ba6bd35f,0x2481390c09c82cd2,0x490c99c82d4f54e1,0x8cc70c721f60acc7,0x54dfa537c530da8,0xc9698f17d51951ca,0x7f836a3e586e36db,0xa7871b5a7c6e98d8,0xb5e9a56de9b75555,0x5576d7476ac2eaba,0xaaaaaea2dd1dab33,0x755d517eaaea8e96,0xed2d585d6a355d4d,0xaa53775529786d16,0x52775e4dd78b75ba,0xef6db463f0ef68c7,0x187caef74ded18ea,0x975cb8a6b358a5b1,0x5515514d14d628a5,0xf54527faa29acd1,0x4d6296c54d947ca2,0xead0d54dd0d34ead,0xc584d693f3717a1,0xe543eaaa4ef54584,0xdce8baebaaa6bc5a,0xc7f16abc5aad56a8,0x7497a9be868ffe69] := by decide +kernel
theorem a10 : Q 80 [0x373,0xa1d0ee7509ee4074,0x3dcee7625e372391,0xe5a7b6b807ce471a,0x6977d144968e49cb,0x2e019ad3a5a67b69,0xaacf67b3d9ef26a3,0x7e6986149fc3084e,0x1a1c2d3e6184270b,0x4e11d97dcb9e6bf1,0x981f9e647232592f,0x178b50fa77d34e8f,0xf3d9ecf67b58ba99,0xe9a6483b90c9119f,0x77ec94d85ff90c4,0x67c88cf83b5d97de,0x4b3da5fa9bc99737,0x9813098bea33f1be,0xa33fda5e4cbebeba,0x9ea7b4eff0d56b07,0x3dac1cf6b073dac1,0xde0faba4763b2f78,0xec263ba58ecbce5d,0xf2eb8ec2690f1dc8,0xcb9e3b618ed19ea3,0x4cba49cb74b48792,0xd24f7bf59ed3bfc3,0x559ecf69173da45d,0x46f63b18ec76631d,0x84c768cf1dbcc97a,0x32e38ec263b4678e,0xde63b46798e36532,0xda33d21e4b29a65d,0x67b4eff0d56baf5,0x1baebcf67b3da97e,0x9db6c5bdc9b91c89,0x2f6c6e2f420bc432,0x5e471a3bdc9bafad,0x195068e2192e869a,0x7c4b818cc664b2d9,0xcd79a77de6ab3d9,0xede74d6cf7eb75f9,0x2e914d628a6b14d6,0x28aa8aa8a68a28aa,0xaaa8a6e2f42296c5,0xf1ab435596ad0c53,0x5e84d6aaa5875458,0x4dce8baea8aa6bc5,0xac7f16aba1aad56a,0x87497a9be868ffe6,0x95b72b2c90a854b2,0x40a072885c5bf42e,0x35a351a0a20a20e4,0x79534cd0a855b240,0x820e510ab2756273,0xacb42a468209a0e5,0x19041c9160e265d3,0x345b6896dd14bfa2,0x3375c7a31d49eb2f] := by decide +kernel
theorem a11 : Q 88 [0x6e7768bf,0xdcedb199cdc8e44c,0xbfb195f42684e589,0xa34395a6894f9d92,0x79173bc8e37073b4,0x4677b44a78a69319,0x90f10cdb9dcf5697,0xf4bfaaf5635f46fa,0x5ff56b3d9d26d0cd,0xe4d375975349729b,0x2993cd34c8e6c3ac,0x26c4c874395a72a0,0xc963337535173b36,0x537536264319dec8,0x66a4c672a0f54190,0xf5b9dcf57c3e1a4b,0xf57c346fd3ab51be,0xce9dcee76e763723,0x91e743b9d0e874ec,0xd099b3b46868c2f6,0xd723ce84d34c2e8a,0x31b44a7a149a4e54,0x1e1d80de669ada77,0x369a3fc6af2b46fd,0x28d7a718ff18df6d,0xb5365351317e313e,0x30fe1de467e899a1,0x336768c8e589edac,0xef22cc2f919de4d9,0xc668c4f5ee549ce,0xe541ebd90e266c4d,0x23e91f507aaf5660,0xf46f8d3f56b383b9,0x2490772116692482,0x9acb6296d54de364,0x14d721764a3b82a6,0xe422ab13c696e51d,0xb4d43f07693d496d,0xb259ec96ab1a3cac,0x974a37e9ddace490,0xc322b11c4b924321,0x8527f22b0c464813,0x14509ed0770263b4,0x9f8a6b14266b49fe,0xe773e8bb1a6f29df,0x35aacd67b359ecf6,0x7b65a8dc974c8643,0x272156872145a7b,0x992430c8ac474922,0xb0c46483b1451dee,0x75a2ec69bc9ef93d,0x9ad566b3da33cf6a,0x351bd34a28a28ca8,0x80d147969a288cd1,0x49b4d101b4d101e2,0xd186594bce0301bc,0xc068f203e51493c0,0xc864344960325a34,0xb49cb8b01e2e5a1e,0x4d3bf93559ecf67b,0x3db0d46ed3a5a67b] := by decide +kernel
theorem a12 : Q 96 [0x8a28a2,0x6879486032180ccf,0xe880f168f30bfda2,0x8b8d17dc2d101a20,0x385a26b95c713019,0xce268a33cd7cb398,0xd101e2dc74b85a6,0x9c07280f16eba1c2,0xd34f734efa35d3ce,0x8d76da39d5aea975,0x67c2fb70b6deded2,0xed35fb6fb6fb6a39,0x764bb686bb5dfabb,0xf79b51ded2fd51fb,0x4bf4d7efa8cff7d4,0x67a28cf35fbe86fd,0xdfad34efb4d61eb,0x71dbac1db6b0750,0x3ac1d5bfcd3b9d89,0x78dc8e45a7a1c6bd,0xcc293fd0e2999dcc,0xde684cd29d0d34e8,0xd0d1e4d693fd0f3b,0x6b807ce479c69a63,0xf45125a3a149cb2e,0x1d80cd35b4cf6d33,0xdb4d567b3d9ecf79,0x351bf34ee743a1dc,0x9a13dca343dca3cb,0x4f6d8dc8e479dced,0xae01f391c69a6374,0x5125a39272cb8066,0xb4f86d3607b4d57c,0x35dba5fd78f9359f,0x34adb95b72b2c8d5,0x814560723ca9a159,0x6496c90281ca2ca2,0x8b6333a8a5055065,0x492272072891a082,0x6839125a9882082d,0x426542a37346e68a,0xad195e0e921acf73,0xb9db63723b73b632,0xf9a6993d145a7a1e,0x76d700f9c8f3a134,0xd317a2892d1e75ed,0x272a3ce1da3c9a6b,0x69dcda67b69aac6d,0xf2ba69c9acf9b9c8,0x6190c8618e42aa8e,0x428b4e432190c864,0x1dc166924828bb48,0xac461828a627d876,0x3379a79b9f27be5,0x5636795d34b4d67b,0x635ee76372391e76,0xdae01f391a1e8743,0xa2668ecd9da34345,0xa7a184d34c3e8a25,0x3473ae59700cd69b,0x3da6ab69f0f86bb,0x74bfaf1e76bbfe69] := by decide +kernel
theorem a13 : Q 104 [0x14e0e29adda58a5b,0x568629ad12db4d34,0xe29ac51452da6dd1,0x55151c6df1457555,0x6862a395b686a8a1,0x344d0f6ba2eb6eaa,0xa8cdfea3b9b6d61e,0xa352bd2d40ea356f,0xdce914dee29ac54d,0x8a5b568629ae5698,0xa6b14514574b7435,0x4594d36b8a2baaab,0x4316555554b6a8a1,0x321dae8bae2ddd55,0x519bbd47736dac7d,0x46a57a5a81d46c87,0xb9d28a28a32ca030,0x1a3cb4d144668a4d,0xa6880da6880da68b,0x2e594d5e0301bcc0,0x667f44078b44dcf0,0x32180d101a3dc674,0xb01ca0347ba4e879,0x3607e4d63edb6da3,0x9d1cec356fb4e969,0xdcf738d7a378d66d,0x2f1ad1a1e35ee76c,0x6df34d36ba28b4d1,0xe5a7b6b807ce471a,0x69a9d144968e49ca,0x8e44d69dcda69df6,0x9ac3db6a57473a81,0xf26adfe6e66b3596,0xe874ba1d0cd6d3e7,0xc66ba5b2da68bf65,0xb2cd7e697a19acd9,0xf0be6974b47bd2d1,0xef23b9a77d62eb1f,0x6da95d1cea0758bb,0x6ff74aaaaaa354b6,0xedaea8d52dbaaca6,0xaa6c75597ea33d57,0x519eaccdd35fab2a,0xaed2d535cad35547,0xea8d37efa8cf71fa,0xea8dd5186d32eea8,0xf5f6469df4f3a79e,0x46937583b6e468e7,0x91b5fee749ade869,0xb2da8e86a32d9abc,0xd4e69f99d2d21ecb,0x919a5e871399a8d3,0x7134dd2e9690f89a,0x33d074b48fa77db6,0x9e749bab5d22edb4,0x8bab3d23f6386186,0x11d84d46137992e1,0x347c263854733799,0x2d470bce14da33d2,0x1f13467a0d19e94f,0x4efb6d3ce94f567a,0xebdb68e756ba75e9] := by decide +kernel
theorem a14 : Q 112 [0x373b,0x9dcec4bc6e476879,0xdb634d451db5c03e,0x723ce84d34e6e8a2,0x4b479c76f49ca8f3,0xaced1e406d369b6d,0xa74b4d563a795d34,0xe4d67cd321864321,0x92416692190c31c8,0x4535c87732190c90,0xece28a75fdb99158,0x8c30514e5fb0ec06,0x6f2dbe69e4f7caac,0x73e29f0ef835da6b,0x346a351a9558de56,0x5686aa6ad46fa8cf,0x5952d82eab52591a,0x9235604904d42a35,0x646a46acc9a81350,0xaca4c9441351e50b,0xa146e0446730436b,0xd6486c90c135141a,0x54d89821b44394f7,0x2aae53abb8c72f28,0x75dd7d3c74fc747d,0x33c83c73fc5bd6f6,0x6d2e5519b43db634,0xd46544e6f8e5fb6a,0x83ceb41e45079364,0x319a283d7b9526f3,0x9507aa8e541eb934,0x8f9ee26ab3939c7e,0x2638f61acf12f12f,0x14f12f14f43adecd,0xa5caa3d4bdb634d4,0x754497877907b5c4,0x3c892f0ec879125e,0x9ca7379ca83d546,0x892f561bccf71355,0xbcd67131c3873c19,0xf8e2fb6d0ea59b91,0xd8274bdb63879b2a,0x32a3ce84a79bd837,0x8e653c894f42686d,0x688cd070319a3c8,0x6e7653fda3c90da6,0x53fdc2db7db3dc2d,0x570b177871c17feb,0x5994fb72490763b8,0x3b8131669241dc86,0x4145da0ee4322b11,0x860a9b90e29c845f,0x547816a32182f96d,0xf27be557cd31b17f,0xd6e979acc5359ac5,0x15d155151dc8a2ba,0xaaa6b1515452d8a5,0xb7696ad0d5a18a6b,0xd5a7b955535baa2c,0x28e745d5dd55a1b0,0x3e86b1fa1b6db6a5,0x7473a81e86acfe69] := by decide +kernel
theorem a15 : Q 120 [0x12490c8a8,0xa6c90c905177aac8,0x4570b6ac318ac366,0x8cc9683347c6cb8f,0x1b2abc6cf5e831f7,0x87fc22fcf2630998,0xc273b09b4c264b09,0x98e66d399b4f9319,0x8e766369fecc69b6,0x1a2fd1eebe75f3b4,0xe76b3567a55d46e5,0x4f483a59d67d3e9a,0x97e9dced8f2e69a7,0x7f45169a2d3d0e51,0xee546a1fc5bd1b3d,0x39e7cda59b1ba1a6,0x9d1a5a3c9ad27fa1,0xe76d700f9c8f38d3,0x4e9e8a24b44e2f92,0x72a39135a67b69dc,0xda6b1f1e38abc3de,0xe7c9ab7f9a7738d,0x78978d66d2f1ad1a,0x1e35a3cb4f6d8d35,0x1451e773b6b807ce,0x471a69d1d144968e,0x49ca8e44d69b6da6,0xc0f69aadb6a57473,0xa81f26b3e69db6c5,0xbdc9baa32a24bdb6,0x25e3592d34e0bc43,0x25e471b53bda22bb,0xda26bc3b3687ae2d,0x469a746872e2cd79,0xbc3b467c0c568e44,0xd79a77de69e74c3b,0x6de6db49ba81fd6a,0xcf25d2ed0dd35fb1,0xb76876d2dda1db4b,0x74d68d2e17b5ae9e,0x3ed76d751defb6fb,0x694dd475b6d2edb6,0x968d2eda5db682ed,0x5da997473dccf70,0xb55a33c77e8cf473,0xa33d6653a56dcac2,0x9ad6c79759659659,0xd3c7a753a0ba8559,0x646a341441441c8f,0x2a68525b240820e5,0x31d9d2489c81ca24,0x68209a0e74e1ea32,0x83940721513c3a3,0x73455688ebd260df,0x21acd637958535a3,0x4d3bfa351a955aa7,0x53ab2a6b05d42a35,0x6591a480c1441351,0xe50ba1492469a082,0x9a8534ebe92449a,0x81350a96041d4195,0xac8209ae94d2a09,0xa9594eef2dce5497,0x90c54f2879c86c87] := by decide +kernel
theorem a16 : Q 128 [0x9040200a84040,0x400548d10486b10,0x485302882eed6429,0xa9b00400c00a44ec,0x74fc63fc82fc4efc,0x7df3485f2809c410,0x4102a22344120000,0x800000900200600,0x52276413e3a3e31b,0xe273e3eb9a427940,0x3e20100900550000,0x10401200410400c0,0xa0a8551ab54c9b8,0xe7f8bdf89bf8fff9,0x3fa907c66017100,0x208000809040024,0x801804100a0559,0x1a0a44ec6b7c61fc,0x587c817c7cf3482e,0x3300780000208020,0x2080242410406,0x508a96c4045683,0x68460bc69fc5d7c5,0x7fc7f7c80f0d903d,0xc600792435c8a8a6,0x8b24828b83722a5b,0x82b0d9a4325a0cd2,0xe6172e7a0caee7ef,0x3e3a0c80feb403ed,0xb63ffe0986c16430,0x5a313c5bdb44f32c,0xd7da32a313d33c7f,0x7c630db0f22cfdf9,0x13f3e4d90e7633a5,0x8ae06c30db0e268b,0xf21c4c8713393a4d,0xf567b2b3933eb63f,0x7d5f4cfbe7d73184,0xcc613a584e76133e,0x784cc6cb91b2e76c,0xb31a43cc68cf3e39,0x8cf7e634dd2d21ec,0x3557a43e774b38fa,0xb5cc1e7b2af931d2,0x2eb5748bf4cf6f63] := by decide +kernel
theorem a17 : Q 136 [0x40280a802200,0x5000a0ac00a05a05,0x1121400011401125,0x49469dfcd42f9a86,0xf349ff28b9cd117c,0xa03f028004100010,0x5100a000900040,0x45020142a0505158,0x897a4a34dee6991,0xcd2d79a867718b7c,0xd113b8c06e6a17cd,0x34dd65d4d865365e,0x4d84d3759751d84c,0xd96534b63b199ba9,0xa8b9d9b2c4cd8753,0x6264319dee5e4dbd,0xa4c67a8ec7643699,0xda6777377eaf868,0xc7497eae568dfa75,0x6a37d9d32486b915,0x14d164905177b0c7,0x1531c15c1586cd19,0x92d066cf8d981e36,0x5a78da15d0645710,0xf847e18618527e3b,0x99ae1e618611dc2,0xcd70be4966385470,0xbcf36a1f4da11d00,0xe5329adfe773bfdb,0x6e9533fed1fe44f6,0xb7d2c1f55bd20002,0x800080020140010,0x200a041491408050,0xa882c2480c1c0442,0x3199249a6c734bfe,0x6967cd42786c88e6,0x885d1602f0001441,0x2888002014002,0x8881028805005109,0x1822b02c588cc91,0x5922b34d7e697dcd,0x2cb9a83f0d90fcd1,0x7a2d08e69a69a1b,0x5eac334269305cb,0xc9b09a6eafbd6766,0xb2e501cbc9b330db,0xcdd586698df683f,0x36541b9b086cc663,0x36262b81b0c369b3,0x1a4e7693a5ea6331,0xa4f2693699d5d26e,0x8df3d963c9ef5b95,0xa37c0fe8dfe9eae9] := by decide +kernel
theorem a18 : Q 144 [0x6e79db6c6e47,0x6879db634d451d0f,0x3b6b807ce479d09a,0x6a09d144968f3a14,0x9ca8f38768f269ad,0xa6db69f0da6ab243,0x8c1c47e157c9acf9,0xa773b6d8974b3723,0x91e532fb6c69a8a2,0x8f3a1db5c03e723c,0xd0d34fa134368344,0x668344a66b498ce5,0x419af3787603699a,0xf3669ada6db699ed,0xa6ab858a3c46e14f,0xc9acc974edb68497,0x8dc8ec1329edb223,0xcd951951e743b06f,0x1cca79129e84d0da,0xd119a0f430c0c66,0x8f3a768f26b4e168,0xe7b99ee16ab85cae,0xb6147f5acca74ee7,0x6db1b91c8f3a1d8d,0x70ec69a8a28f3ced,0xae01f391e68669a8,0x1745125a253d0a4e,0x5950787603699a6b,0x69b6da7c369aac8e,0xf2ba69c9acf9a441,0x40208020200054b,0x104100752140001,0x80015214958f2f90,0xff912f8a1f88de03,0x9fca0571204c090,0x2024020000400,0x120004800602564,0x47e3c7e43be333e2,0x839cc26e8813c400,0x820002004104000,0x4808003057981040,0x2815658015214958,0xe0f8caf8b7f910f8,0x8be8b0978cc08f90,0xffb6d90ee6e4723c,0xe8627fbdb430e365,0x465c1387649e45ce,0xf2313d09b839da23,0x3bde861498cc8683,0xd3b21b4cd699e1cd,0xffab4bf96dd57ab9,0x5a37c24fab59ece9] := by decide +kernel
theorem a19 : R 152 3 (p [0x124220000904010,0x104104028b4529ac,0x85d0802080242080,0x300140b6eed6429,0xa5b6563d3e45be33,0xbe28fe24bbec2cf2,0x81be18e4920b3492,0x415d41ec3b905b76,0xb60cc27086694cf3,0xe8af45394ccde532,0x8bfac2bef3033edc,0xf3b9d8978dc8e479,0x69ee76c89734d437,0xa28b4d1e5a7b6b80,0x7ce479a1a69f4269,0xa82f45125a25335a,0x53f4293965419ad1,0x7f87603699ad13e6,0x9ada773699eda6ab,0x247cae9a726b3e69]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk B p10u3d1 p10u3d2 155 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem a0 : Q 0 [0x2afa,0xaf96b967a9baafa9,0x7aaf96395fbe7aaf,0xa9baafb9b95baaff,0xcd57dc7cabca9d4b,0xdf3ca7dfddb5d4de,0xdd65ca5da5fe67b,0x5ffe1aacf67b3d9e,0xe2bd95e9a79e79fd,0xf2b8e4b29e2f969f,0x2d3fdf39be4a3f97,0xef25943e2c9fda6b,0x4ed3fdf2cbf1b7cf,0xe7f77b537e7f73bf,0xdfcc9df956f99937,0x933c2d69c97da7fb,0x8d92bb5bc4da7fbb,0xd927b4ff73b4dffd,0xb8babbb6d39f862d,0xf2b4e74e790f74f2,0x4723f23722f5375c,0x752f5c74df5c7667,0x22753721f7377ef4,0xdf7ef71f21720f52,0xf7ef2077f71ff537,0x8375971f74df52f8,0xff55b9faad56ab6a,0x754f68f8af51f4e7,0xa47bc79e36538d8e,0xf94c75eb653f594e,0x1639e531c71bf29c,0x6d99f6636f5bd9ea,0xf67ab57729b4bc6d,0x61e36a1f5b8db278,0xd7c6e1634f1b50f9,0x9a9bd6fe633e32f0,0xb52f54759766718f,0xadaa3d6fe6a6e30f,0x1b597f5a6fac3b8b,0xccd5dc5fdb62ee7b,0x16f5585b827c2fac,0xc59c57d43f36a6f9,0xb52fcd8ab8a78a3e,0x6d4dc4fdcddfbda5,0xd5dd4dd43dc7c4dd,0x43c4bd43d4de0dd6,0x5c49d61db3dc5dcd,0xc47d9de567b95b53,0xcadc1e2bd6622f48,0x87883ccd061fec3b,0xdfcd079b61a0e27f,0x341e6c3dd069fe9e,0xf7bf9a7b877a7fa7,0xba7f873a0d5deb73,0x3bdfce66a1e9fe1b,0xf338986bccd43ef6,0xa6fab0cf61eac31d,0x3fd61e66b0ec3f9b,0xd4bd87f361a6f85,0xfa83d27b4e754f0b,0x795baff4c2bc29d4,0x3f3613e12ea5f9bf,0x9e6c23f36e6e10ee,0x6efde0feaeea6ea1,0xee3e0eea1e0dea1e,0xa5ecce0ceb2eb0e0,0xbff352f057627a4f,0x69ced1e09ee0f15f,0xd3a6904703f50fcd,0x81b817fcf369bf9b,0x27cdb4b80ffcc05,0xd5dd97d65d43fe6a,0x1e9bee2ea1eb0e01,0xe00eaeed3f38e9bf,0xf359b77acd95dd3d,0x47d66b3e9f4e57e9] := by decide +kernel
theorem a1 : Q 8 [0xb08b08a8f,0xe28a2aa6aa284cd1,0x4547716154c62cce,0x5699bc8a2aa6aa5b,0x359a6ea2aa2b8e16,0x2aa2cce5d59603d4,0xf1cddf668dfb32f7,0x27f21fd989fa7b87,0x7ecc05e18618557c,0x761335c3cc30c23b,0x859ae17cc6cc70a8,0xe14da27a0b94e368,0xcf3b9dfecd7cbbca,0xdff64ee35e26e1be,0xeedae8be28a28a2,0xc22c3edaab0c52d9,0xed1451611666abe,0xd5898b333651515c,0x587d618aab0c54da,0x2d13c521e4c664bf,0x546a30dc0d864389,0x90e2675e6afab2af,0x26f217d5a23d6c67,0xf5619fab00f43f43,0x74d96d0bcb6a32dc,0x4cb684e5bbdccd47,0xb89ccd07d36a34d,0xf4dfad05d3713bda,0xf269be74e69e5ce,0x54e4ce41e81e80ff,0x3197f98038ec7613,0x1d84c76a32dc4c76,0x131d84c765b6592d,0x97a33ff1da8f4713,0x4dc4c268361a6f9c,0xf9a3b3f94f92f903,0xb3f9fbacb8c78638,0x33f27dfc9f3f2cbf,0xcfec967be533d7c5,0xa9bf2a5ed3537e57,0x1f9e49679f8b3c76,0x9b4da677fc9dbc6f,0x9bdf33bfdf2d3fdf,0x2a1f333af3a785bc,0xce7e1672fc9c7b0f,0x76d3fd92fe6d3fde,0x2d37ee67b577558b,0xf88f85f82bfcd667,0xeb8f06e6fea6e6e,0xea5eb8e6de6cef9e,0xfdea6ecbee6e6beb,0x8eaeecbee3e6ae69,0xea5eade68e67e66e,0xa6f06eb2ea6eb2ea,0x5f735ff6db9fb6d9,0xdd41d89e2bdbbee7,0x4f265fc993f3c92c,0xc7f17cb4f96998bf,0x261fc983f2abe4b7,0xcfd997fe2d4df665,0xeed373769abbaeff,0x29ffca7b977f2d35,0x77e543f57ab2e7c9,0xbcd9ff56b0fcb3fa,0x7feef57f32596fe4,0xd5df16aef73b9a73,0xaac5de574d32eeb3] := by decide +kernel
theorem a2 : R 16 6 (p [0x121864320e,0xe0b3490c9127c515,0x1ff6e643218557e0,0xee18d35d33c5358a,0x6369b1fee743caaf,0xc8ac461828a87fb0,0xec066f27dfc997f2,0x98fc9238f78b3887,0x857b4c11e432183b,0x908a6b90ee643218,0x649059a4920a2ed2,0x2b11860a2a1bec3b,0x19bca5ff27cfc99,0x3f247e3ce2be20e1,0x4ed303f83b924098,0xec59a49241dc8455,0x71b241dc84779b76,0x4a3b82faa3c0b518,0xa6b54d69bcdee4d3,0x592f36930592cf7c,0x965ae4b2378d8ef9,0x2d2dc3fc27f7606f,0x2190c31c84551c87,0x34e432490263b166,0x924892e29b8d92d8,0x3309c16d2ded4b69,0x3d4a695e533d731f,0x2cf2991794c75d86,0x12fbb02f90c92432,0x19059a4861905176,0x91588c320ee4cc53,0x58b0bdcee451509f,0x60990cde4e1f9307,0xe4a3f94a71bf1470,0xf708f79813c8507f,0xb90c49f924892e2c,0xd2247c845519b33c,0xd33799218cc629b8,0xd90071c70b82bee1,0x7b56580f53cf37fd,0x9a43eccbfca1c89f,0x6636e9ee10fb301f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk B p10u3d0 p10u3d1 22 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem a0 : R 0 1 (p [0xaf0a70e7cd84f84b,0xfcf3616f9b08fcd9,0x37843fcc1fc53c8d,0xc5bc39fe61ce55e0,0xee1ce2be0de0ce16,0xe4ae0bff32a70570,0x4f04703f03702f02,0x701f01700f537007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d7
def R := chunk B p11u2d7 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe noNext ok
theorem a0 : R 0 4 0x105c0417417 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d7
namespace Cp11u2d6
def R := chunk B p11u2d6 p11u2d7 4 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem a0 : Q 0 [0x3e31c714,0x3fc71c4001701700,0x638e231c401db148,0x7a00700f0003d0c,0x7158cc7143f49003,0x803ac71c50ff1c71] := by decide +kernel
theorem a1 : Q 8 [0x92,0x4824020a40820948,0x4081212492412008,0x21d0002800154850,0x1225d02000040001,0x80258e200002040,0x100196492521b84,0x3d3495b80b807a1b,0xdce9a407c01e901f] := by decide +kernel
theorem a2 : Q 16 [0x148,0x14500414bde08640,0x190000820a81408,0x10a0040002c1028,0x8015048a040c82b2,0x48140a5102082b1c,0x4144a10000200014,0x240258e282241090,0x2024122408000094,0x2a8000020a01,0xa0414090c71c71] := by decide +kernel
theorem a3 : Q 24 [0x1,0x210001280030,0x1280020113a28002,0x20041200000060a,0xa1002e825d00,0x50150e8114800080,0xa2450920840400,0x1059048120904002,0x112b00010144008,0x240800803aa40004,0xb000c04a00046840,0x4bdf0120a5432a8] := by decide +kernel
theorem a4 : R 32 6 (p [0x4008000550b0,0x409000000305002,0xa018e800a25d4000,0x2801002a800114,0x122800500546801d,0x225000512284112,0x13a9020240910019,0x2c0401d4a000c04a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk B p11u2d5 p11u2d6 38 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem a0 : Q 0 [0x7b21965964001000,0x1e84623007023118,0x8c08c46046846050,0x500020001d02256,0x800216a801000002,0x152a05005a04592a,0x80140295a1049,0x2411214481091200,0x1090000400,0x8904402011110019,0x2c0401d4a000c04a] := by decide +kernel
theorem a1 : Q 8 [0x18010001210000,0x200800a0e40022a,0x42a1440008200900,0x2080022812001002,0x3284ea000020090,0x2a021508004019,0x432e800008014200,0x10076d9040139,0x2007c10409c620f6,0xc00508c08ed1188e,0x942302311a023118,0xb82230588d96502,0x480f824905947104,0x10403c1048281245,0x1f2502492108c46,0xe080231188c05c,0x1118cc08c14088ed] := by decide +kernel
theorem a2 : Q 16 [0x142a00280028,0x54004541d0024002,0xe825d74002010005,0x9000c000305,0x2454200200002801,0x90005a0c00030,0x5245400001009000,0x800010007400192,0x4000044818da19b4,0xd6486c874074000a,0x540b528000800,0xba2a150a0000215,0x2a00168112540010,0xb00a245b4001d0,0x1d00169402800040,0xb41450008a90a85] := by decide +kernel
theorem a3 : Q 24 [0xb24a240a0544,0x91a81041c92041b4,0x1c99641445245428,0x3a000c92000022,0x40c6d0cda6b24364,0x4020000050020100,0x3000003050122554,0x15000000282a02a0,0x55000008a80489,0x5554021426410824,0x4a08248049224220,0x1000400000048,0x10000080480100,0x22000080028000,0x60a000903012ea] := by decide +kernel
theorem a4 : Q 32 [0x400,0x100050020001828,0x24003012ea0000,0x1500140000022a00,0x483a017412eba00,0x100080000000000,0xe800324800008900,0x5a31b43369ac90d9,0x24965901b24b24b2,0x8922325925925927,0x6293c59c71971655,0x6486ca26b2890c76,0xcac92272072492d4,0x10750544810414c8,0x20ca2922a1524890,0x41945492d4104d05,0x2a9020828905a041,0x689b53a925920582,0x82c151248104149,0x3932c8288a48a85] := by decide +kernel
theorem a5 : Q 40 [0x6e48049,0x2106551188c08c46,0x2302f04460468240,0x2802a112140010,0x4150284010a0040e,0xd8a4002704116881,0xd000094180000a0a,0x43a021521507,0x440004b00e802802,0xa500005050085485,0x4924921182112050,0x46080124b240b04,0x10582a24902814ad,0x44a072659070a48a,0x8510010001200000,0x140000a00182922a] := by decide +kernel
theorem a6 : Q 48 [0x104f40,0xaf73a45de903701f,0xa415d0c7158e38aa,0x7a1976d88f8623a4,0x4678e2302f1180b8,0x27dcd674aac11c03,0xe904f18e38e2a9f8,0xe3736d88f8623a44,0x607e2300711d2011,0xd32cb2ca650408e0,0x462303f1188c111a,0x1188c462311a0446,0xc86550481b824905,0x9c410410f9e09412] := by decide +kernel
theorem a7 : Q 56 [0x20100,0x1421040020040288,0x92ba9ac400824080,0x100080100802168,0x9019c0200a12d590,0x2409810010040480,0xce00a10820010b41,0x1981188c104660a0,0x920a00c24140114,0x1118cc0248000000,0xa10200004405b69a,0xc0b41208a1518824,0x9540005000a10205,0x11016da0be090,0x1821d18e20000014,0x2040000880b6d05f,0x482285462092654,0xa4c84815c1b9834,0x8348278e04f2b069] := by decide +kernel
theorem a8 : Q 64 [0x481,0x690082410e1400a0,0xa20a0413a8288105,0x81188c46231204c0,0x1421008200288,0x93a2800202004121,0x2496a81409a91a92,0x241050a2ac810414,0xa9a6b64d409a80a0,0x54082a340028028,0x10509a0416050050,0x2921904e07f1204c,0x900002020028405,0xa101440082402,0xfe0820920922824,0xe041049249045241,0x1719412650490632,0x3659cc882082014,0x458402082014449d,0x3400101002091248,0x3b1451de07706f90,0x5170b684e0ce10d5] := by decide +kernel
theorem a9 : Q 72 [0x100155940824,0xa281009281058281,0x82082990c92082,0x12e902d201041400,0xa0950a00504ea090,0x24120a0974928814,0xe4924282482954a,0x63aa0754caac83b3,0x2036524828140520,0x7051241440828254,0x4104812090524b5,0x516a0932839047a4,0xa2141241cad40b53,0x105a0416a3243655,0x6486ca2905002828,0x8041051020a09d41,0x20482414804120a0,0x410a82410e805102,0x827590c82902d008,0x2801400290204600] := by decide +kernel
theorem a10 : Q 80 [0xb2cb2d2146a05,0xc0ef051070b0a490,0x208394489c81ca87,0x3a8c82086f8a1aea,0x1288a19e85924545,0x4748ac3110c78e8a,0x17e16f00615eaac9,0x248140e494510208,0x2a244e3429d03956,0x4107544a29249048,0x9248460a072c52,0x5a4120505102804,0x902908c110000200,0x14240258e39b7b8,0x7829c21c19c6613e,0xb24b240a072cb251,0x20a912c0e584623,0x722654240981001,0x404813e00a1234,0x4005090101984623] := by decide +kernel
theorem a11 : Q 88 [0x924ad,0x408a81ca24902082,0xa244e40e4c820ea2,0xa251152d92490281,0xcb24a20450548913,0x903932083aa2514b,0x24910414414544b2,0x40b041c0eaa244e4,0xe5445d3208221e2,0x9288a20e288b8aa8,0xaa8a68aa8aa8a68a,0xe8b2e019ac5421e9,0x2510281c92485049,0x564a63aa0754caa,0xcb20366083c9059a,0x482ed9d928ee00cd,0x59456a8ad501b50a,0xec9240820a89139,0x39535a641075151,0x288a1fe800014000,0x2a4280912a8d43dc,0x161dfa9ef555cab3] := by decide +kernel
theorem a12 : Q 96 [0x401000,0x540741420012020,0x2ee4c8a000040101,0x90080a10008010,0x111326800402016a,0x5688000120201019,0x8016d09a50924400,0x4000404000090100,0x156400a3309f4852,0x4900080008080002,0x240402033002a449,0x2000001002000000,0x800a80000a815000,0xa81500282410a8,0x159742349440a000,0xa2200000511020,0x1442450c824e251] := by decide +kernel
theorem a13 : Q 104 [0xb04004,0xa8255003ae863a81,0x2a04080000b040c,0xa00015048a005406,0x15e9d113a0ba2064,0x1004100010824000,0x9010080cc001528,0x4920010001282000,0x40080a200045085,0x4200000014040050,0x650040011400a8b0,0x8382542352490281,0x51248140e490a482,0xa8092890c29c150,0x9428004000484000,0x1100202880010854,0x2000080200010075,0x2544002404066659] := by decide +kernel
theorem a14 : Q 112 [0x100004010800002,0x5000018001450ff4,0xa128002d100a00aa,0x400001018000a001,0x545085428000a00a,0x442c00001002800,0x10084aa540a00a00,0x11450000014002,0x2801d16106d49500,0x1d028028a1de0a,0xae800000a0e80011,0x5000aa2c210a0000,0x22a1de0aaa8000,0xa0e80011403682,0x5502002010088514,0x400045002aa8,0x73a4908008049081,0x6a160000091a0000,0xc000a8867a550a4a] := by decide +kernel
theorem a15 : Q 120 [0x1041049049,0x490602092492093,0x812710183aa20ea8,0xc2cb2436597524a2,0x88d050292510a092,0xa5aa8ce2e82a022,0x9233b548cb203041,0x414490491412418,0x8249248309071b4,0x126d05824e059559,0x6732240f70000050,0x84020800a2274500,0x40400824205a492,0x4540eaa24912083,0x28a9020829d67540,0xea8995d400015000,0xa80a000820a81400,0x84ac0080201008b,0x20100890a00228,0x155445d24840040,0x548d02012011214,0x1800145107492] := by decide +kernel
theorem a16 : Q 128 [0x20000802,0x1001000ea4ac0004,0x10492000150a808,0x50a80e8283a00,0x403a01048a280008,0x2008080000580a10,0xaa420449a00100,0x805a95a000020200,0x4002da1342aacb22,0x20100400100084,0x10016a400aaa1556,0x5900000024000201,0x44004000400000,0x48402004002a9092,0x4400400040080442,0x100b56400aa4249] := by decide +kernel
theorem a17 : Q 136 [0x2a000e80054040,0x5081000549042a0,0x954224d44d600000,0x20150000090801,0x800420100800a9,0x4100801000aa4240,0x8008000800000809,0x260110015484920,0x20010100000b01,0x42001548400c0893,0x4400410008400410,0x892b04002020041,0x2000040020200001,0x60284002a9030224,0xd000000240080401] := by decide +kernel
theorem a18 : Q 144 [0x804020010,0x100112560004495d,0x4d6200412000280a,0x8010028005040004,0x4a01402091450001,0x80000b0142001,0x554d69410030224d,0x40000800200202,0x8400c002a9227080,0x402004000401d49d,0x40015d1da15d6,0x40020020a3b4ad14,0x20112b4678b000,0x4040082421020121,0x5909248660a05049,0x490770a5249168,0x36d2411681687,0x40b6dc5a07500040,0x8b413684482e506f] := by decide +kernel
theorem a19 : Q 152 [0x80400401082010,0x8010000aa42c010,0x24080483b0000840,0x400802014242c01,0x240540000080540,0x5405402000150400,0x812aaa2000001000,0x4020060100120280,0x15244e0a80150055,0x43a1001514014409,0xa15000282a12c0a,0xa000001002800040,0xac20012900a12c0,0xba04000002a0a100,0x3a908018004113,0xaa41328134249128,0x2490089641fc2041] := by decide +kernel
theorem a20 : Q 160 [0x340000a,0x250402000100028,0xb55054495100100,0x142002d590100b,0x5640030524540820,0x832b249209208209,0x24920920e2330490,0x596486c9aa923319,0x8006003200001200,0x5000b212e200,0x400202410028001,0x5050801811268028,0x66410000250,0x660800004928908,0xf000800094000010,0x100200150aa92488,0x80009000000882,0x2d05002a155249] := by decide +kernel
theorem a21 : Q 168 [0x16083a0,0x500500583b048015,0x742dd1a223417541,0x880000104b5002a0,0x3a0154080148d093,0xba88f81040200015,0x4000090020062a0,0x60a09150004000,0x420000080801000a,0xa424900082000150,0x480060001828,0x24540000000a000a,0x1440008a0054108,0xc000004a0800001,0x280b415912a80,0x2800a806500,0x2280155610704a8] := by decide +kernel
theorem a22 : Q 176 [0xe8003a,0x3a0175d00000140,0x22801d5610724a8,0x15450000014,0x1d01500da005550e,0xf070568005a03a05,0x5161055c000002,0x800a80554002a8a5,0xb08501501d168028,0x2a15d0000100014,0x2aa873a35254248,0x20aa0a9200082450,0x4906402c86fa0706,0x491008201216c015,0x5aa8000082a20100,0x2001550d7590ac80,0x16a100132fc1d,0x824101d7431d6a16,0xa0a74274000a4080,0xc100820a65f04620,0x2710bf24024e010] := by decide +kernel
theorem a23 : Q 184 [0x800000,0x4208040200400020,0xaa424080082000,0x1504000801800012,0x18282454b24920,0x4d40e512591281c2,0xa40a05465026a270,0xa80002a0082a0280,0x208144002824501,0x1819040540540556,0xa00b401401521400,0x500aaa22e8d49508,0x42a642450481200,0x49000b221e810008,0x40055690c000040,0x402004002aa1ee85,0x559092591a816083,0x9489240820a489c8,0x1c99041445448a85] := by decide +kernel
theorem a24 : Q 192 [0x1400150800000002,0x8001540240002800,0x50002a80,0x4824905420a92000,0x8235209001121540,0xc0c840c0a1208002,0x12d41208003a900,0x8204000148195020,0x1056a08001643a08,0x411462090112280,0x4508020820cac924,0x8248208249248248,0x388cc124165921b2,0x6aa48cc660400000,0x9400025004a08,0x499492400,0x400202402010405,0xa0a10030224d] := by decide +kernel
theorem a25 : Q 200 [0x1041065649241,0x241041249241241c,0x4660923304905964,0x86c9aa9233198800,0x20084004003a92b,0x1200180924000,0x540400000741400,0x901402e82451400,0x80202010002c05,0x2a80801089340,0x20100b52b400004,0x8400030002da1352,0x32c8004000400000,0x8908000600054a12,0x4800000020000000,0x124b2c80d9549649,0x6491192c922b24b2,0x4e2ae2ce38a4f164,0x56486c9aab2890d9] := by decide +kernel
theorem a26 : Q 208 [0xe80004a684,0x740140152801a00,0xa0a0124855925920,0x50292481041491a0,0x826a904623054250,0xab24920502a24902,0x82928082283b08c,0x4608a89152482414,0x1182842424230400,0x80008400001210,0xc000aa4249000,0x8200015000004840,0x30000c14122a00,0x50804000328,0x11400a8b083825,0x4000400005000011,0x210000c00030122a] := by decide +kernel
theorem a27 : Q 216 [0xa00a8d000a00,0xa045300a81120124,0x2800500546800500,0x5022500540890092,0x14002802ad400280,0x2811214054089009,0x2540800020084004,0x3a958000802092,0x4400010042002001,0xd4ac000480060249,0x1000040015000000,0x60a000903012ea10,0x400150010000c,0x1400120018097505,0x4010001298400000,0x8801a00a0a012485] := by decide +kernel
theorem a28 : Q 224 [0x49224,0x10651524b5041352,0xb1204105120b4082,0xd136ab40180008a2,0x8005a04520002000,0x290a850001401441,0x50a684c001041502,0x80010a0040000008,0xa296c00e8020a24e,0x8b8000140500da9,0x5a000e8001145840,0x82893822aa000,0xa0011521424a248,0x1041c92489c81552,0x468209a0ba990411,0x5122a00000005001,0x501d00ba00045003,0xa28ec1c12a000000,0x142d000008a0004,0x5003a288f82e84a8] := by decide +kernel
theorem a29 : Q 232 [0x16a,0x91a920503aa89244,0x820ea2a44ea81d5d,0x502a132a0008000,0x9410000200405100,0x22842a120800100,0x112b000101440,0x824014000002a02,0x8005085808010405,0x10241000200000,0x1d52000258006025,0xb400000aba83a00,0x25848202081943a,0x9740020020a25ea,0xd140020115a33c58,0x20200412000014,0x2e8012450344bc,0xd5982c49cd3da2ab] := by decide +kernel
theorem a30 : R 240 4 (p [0x201,0x10042080402004,0x2a85802048100,0x8008002a00201003,0x30501225542,0x802000100752,0x5440024040666591,0x904bc000210010,0x200805085802048]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (A (s a15) (s a16)) (A (s a17) (s a18))) (A (A (s a19) (s a20)) (A (s a21) (s a22)))) (A (A (A (s a23) (s a24)) (A (s a25) (s a26))) (A (A (s a27) (s a28)) (A (s a29) (s a30))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk B p11u2d4 p11u2d5 244 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem a0 : Q 0 [0x5140a02a00,0x82803a0281400885,0x4205102814535854,0x5a0369854414768d,0x723c8005048a023,0x19040a050a8142a0,0x5468140a28000110,0x102001412280,0x8c6410a80a802aa1,0xd02a000015028089,0x2a050a865502d9,0x89215028a3b46932,0xc1dc8138e8ee5de0,0x3c9059a482ed9d9,0x28ee00cd028000a0,0x50008801450a8010,0x2001412280a83985,0x40a8d05102b98820,0x540a03a80000,0x542202b5816d16db,0x1ce0476816da2311,0x8b6d69814469311c,0xa28a28a6b5455451,0xd9a28a2aa2b54534,0x5768aa96c5b5e613,0x75bae492193d88e9,0xc905f77bec25a2d,0x39efa332dc0d96cd] := by decide +kernel
theorem a1 : Q 8 [0x28000a05000,0x400140a050004800,0xa8045550602a0361,0x502a3506c400a924,0xe64f723a4905f768,0x639ec44c73df4666,0x32d90cb668000140,0x780003400886,0x400e802800301500,0x6007512c80c0000,0x1040443248000a,0xa02a00a0200000,0x41011,0xc921d02d01db43b,0x6b4c4001e0010014,0x440003014444801d,0x1197432c9ac80d94,0x4000000000500000,0xa01cc0540398,0x99001040158c490,0x28140010000a0,0xd00048016d16806d,0x2d16da5b1681419,0x506c5a014000e814,0xa150280ea000141,0xa1502b01322d028b,0x40a2d02db7197175,0x8b6d79857175e2eb] := by decide +kernel
theorem a2 : Q 16 [0x402012000ca,0x8000410048010410,0x30000c143a1d051,0x5995508001040000,0x5090400240080180,0x4100a15596001829,0x22a0000041000500,0x82009090400c19,0x84c000c198f47a0c,0x1992c411daa49399,0x3dc8e92417dda444,0x973df4664b2d90cb,0x668145e40a000001,0x44149680a0502814,0xa151680da605551,0xa0e4610000288814,0x40028848a010e6ec,0x4641104100904020,0x2400d48d0201212,0xc0b5214000180014,0x3c01d0a6b280a05,0x2800082a0281400,0x6815548d00501d02,0xa13485349600008,0xa0400a1209096001,0x90960480001000,0xc960004b000c04a] := by decide +kernel
theorem a3 : Q 24 [0x820114,0x2292082480c0301,0x25100c04100140a0,0x248100820108121,0x14c9205005000544,0x4951400281400100,0x28140a00040543a8,0xd10546a77535a801,0xb58a35102d45a82,0xd9d5d51ac805d24a,0x2050392490a0920a,0x8933aa0754cb2c80,0xd904104005028104,0x228092040208040,0x450413992c82454,0x82d139027340902,0xb589208208208a08,0xa48248248208208a,0xaa4dac904904463,0x3049218309060cc4,0x7a88dd251060a4a2,0xc19c223b411188c,0x1041065045045241,0x24660ea4a20e0410,0x4507d25924507527,0x22b046608a48cc1,0x848cc183325e3ae2,0xebc4076bcc105e2e,0xbc5d624100800056,0x1001005564209391,0x489b0281554daca,0x61d8020060001829,0x22a1041040e880a2,0x2090000005000009,0x2006000182922a] := by decide +kernel
theorem a4 : Q 32 [0x1209136,0x10090b60480001,0x405000405100,0x209005000140a000,0x80028140a0008014,0x5418100202a150a8,0x151a836a0040a28a,0x29ad5155147668a2,0x8aafaa8a6fb696c5,0x54b6290c52d82df7,0xc26eb7581450280a,0x80054050280150a8,0x415028145358540a,0xa9ac2a20a3b46a14,0xd6981400084ac040,0x140a15028540a8d0,0x2814500001000001,0x28001095808028,0xa05000400a280,0x200515360004054,0x2a1502a351a9d808,0x14514535aa2aa29a,0x28a9b155f5514df5,0x5a18a2b14b60b098,0xa2b0d82082011402,0x8101705038100155,0x9048a92051041065,0x8a082032496406,0x91503aa27204060,0x804100840908a649] := by decide +kernel
theorem a5 : Q 40 [0x1455181400,0x288296d0140a0,0x5028142a0554d605,0x551a082c069b0000,0x28882a0500510908,0xd9bb119005000a28,0xe85420e8028028a,0xa30150a8892a0502,0x81400080151054ee,0xa6b500200a2a8c0a,0x514000011002814,0x2a150a8151a15000,0x54150280010a00,0x42d5248542a408cc,0x1d41d52a92152a90,0x281352ab542ad512,0x83aa156a9d07514,0x1b503aa544104024,0x1008009005505408,0x485b0054ad00400,0x80054280bb200a05,0x28142a050a88296,0xd1a05028140a0514,0xd61502aa6b0a882a,0x350a69ac00004150,0x280010a0040a28a2,0x813aaa96d514b669,0xa03e28aaaaa8a6aa,0xa3f5062aa2ca2ea8,0x3165740a05028000,0x82a0281400a81554,0x15005005020a1348,0x535a605000214008] := by decide +kernel
theorem a6 : Q 48 [0x49248,0x2792c92c93992594,0x49b582392caa49cd,0x924e6ca2eb7992c9,0x2cc259259275ac0b,0xed6cdaed62b25955,0x939b289aca2734db,0x207e06e23c44731c,0x23c447888f1b5e22,0x396b54476b11dac0,0xbed7888c470311c0,0xc46238188c46e88e,0x72111ba23818a3b,0x11ea2382311c0c47,0x31188e0623659c7,0x1d718cec59c59c40,0x6cdad9c632ae2ce2,0xc9cf165111c0c473,0x11188e0623c5dc5d,0x70978bb8a4c51de2,0x3d71c526ebc9e20,0x375d2f1c406eb79e,0x292490492012aca0,0x8d4910c225041201,0x2017242643209249,0x2480d92595491592,0x6565127124b2cb2a,0x93eb24b3890d88c3,0x64b24324564864b2,0x432610c978baf175,0xe203b7175e3eb243,0x55248d492a850490,0x436a23524955e828,0x1cbd41b4286cb6ca,0x4c90436a06c96836,0x83623b490436bd64,0x36a8000820002400,0x8200020048200466,0x412421d02838400,0x119856a000820820,0x8002801041040121,0x41040600e8f4198,0x7a3d060cc962636a] := by decide +kernel
theorem a7 : Q 56 [0xb40007a362c8002a,0x147a991e8007a2,0x8fd007aea8c7a23,0xa3bc7dd7175e38ba,0xf144000000000000,0x7a02b8b20058e,0x208005a0003d1b16,0x40000f40a3d4c803,0xd13d11fa0077d51e,0x3eea3d1ebaa3c5d7,0x8e2ebc5100054000,0x7a22c42a00540028,0xf5003d1e89e98c46,0x93007aea8c7a23a3,0xb11ea106c4683623,0x45967118c44b3880,0xcaac92c827e20e22,0x3c5263184b203c49,0x6407892c80f12590,0x181f86690c881910,0x94c924b2a92ca38b,0x23181998b38b24e2,0x365964224024103,0x70cd219103221299,0x2496552594716590,0x89c5901904463111,0x8c626762ce2c9388,0xd91888311095892,0x4e36938db8e2c844,0xb2c80c836b16bb58,0xc60655c5964e78b2,0xc9cf1659218c4418,0x884ac49271f49c65] := by decide +kernel
theorem a8 : Q 64 [0x5a0003d116,0x215002a00147a801,0xe88d2607bea8c47a,0x841b11a0d88cd000,0xb4410001623d0208,0x80827a4b1e8f4,0x470302381883df54,0x623d420d88c00150,0x1e88890a800002,0x8f5013d652600f47,0xa208ed0836ca0db2,0x6800410400048402,0x800080824046607,0xa3d060cc3a010ad5,0x2490c9ee47486482,0xfbbd45a73df46703,0x65b3400150001e88,0xb10a8015000a3d40,0xf47a27a6311a4c0,0x1ebaa31e88e8ec47,0xa841b11a0d88cdc4,0x62e9289259ed82f8,0xcaac93880c11182,0x492492590cd20864,0x2a196413c9651249,0x6516417d902344f6,0xd964004906d78bac,0x5ad5ac165102d7ed,0xaed60af6bb5936b3,0x9822d63d16bb5823,0x936b15924dac576b] := by decide +kernel
theorem a9 : Q 72 [0x8008048,0x245080410001010,0x49081014408241d8,0xf4448ac0022842a1,0x208208004b092100,0x40019d6020939104,0x80ee0516fa0deb29,0x8760405100022842,0xa124220820f44488,0x8240200024200004,0x80a20004508552,0x18609e2b2145a724,0x91588e905176b6d9,0x4d70d359a2002090,0x484000820080101,0x940008a07a3d48ac,0x954000a8027a810a,0x8000028f5003d1e8,0x9e92c9018007a212,0xa84a8283609a0002,0x800014440814001d,0x1500050288292c90,0x18000a212a84a82b,0x38d318c20067000,0xa000ea405f53620f,0x4442b100a000e8a8,0x1e822b0002685ea] := by decide +kernel
theorem a10 : Q 80 [0x10c72492d80bd0,0x272732d88c905b75,0xb6c94266b059acd1,0x4514554554537514,0x555d5453687aaa2a,0xa29a2da0de28ced0,0x196c972409c91d9a,0xe902720aaed0970c,0x13c76231d928ecb7,0xa96cd92491d88e92,0x4155da18e7b112dc,0x764a5b81b2d9ab28,0xb25b5849c96491a0,0xa3414544b2581041,0x60e51644a0532813,0x45245402a1d01d00,0xaaa5840a87440e8,0x81d02aa5b5aac000,0x20300010002a8a8,0x54040e80e800548d,0xe8022d401680281,0x40a90a019c000800,0x154d4aa0e8003a20,0x2402a205400101,0xe8a9b0040407440e,0x8556a2000ba1b5ea] := by decide +kernel
theorem a11 : Q 88 [0x2d9648d40a281,0xcb2c924410510515,0x165b728d40b01b4c,0x1441c8f20a2a61da,0x44e40e4c820a2292,0x88ab2c8d58145607,0x2253596c9240a072,0x492041054489c81c,0x99041445251151a9,0x1a96341409b2eed2,0x492356049050a923,0x5664d409ab124105,0x8a0a24ca09a892d6,0x6406aac925964814,0xe4b646a04105448,0x9c694d0392351cc1,0x441441454c13c410,0x65149945492491ab,0x28105a49246a441,0xb5829d58162305a0,0x41633a5a1188c105,0x8cc470311ca082c6,0x6f3584703b76db93,0x7239125ec53c68ad,0x115a38760bc4b449,0x6d388fd03818ce92,0xd90f765bc0002810,0x408140000144400,0x140a20b092030001,0x4414764aa07a2254,0x1489288000a00005,0x1102050000051100,0x2882924301d00510,0x903d1eab41246605] := by decide +kernel
theorem a12 : Q 96 [0x6,0x7440004805440,0xa8000207be83f800,0x1150f440e8541ca0,0xfa2a150a35a10e,0x20c00c000941efa0,0xfe20f441e8f41f70,0xf400003e8f40f414,0x50008a90a8504104,0x2ea24140820800a,0xac828144940820ca,0x180820324964060,0x928a04064a075040,0x20a05900a6416402,0xa20820805d00c24,0x1049450381245608,0x20840a0400520402,0xa05900a64164020,0xa208740b40002aea,0x5a0040a800201d1,0x6000203a20743ae,0x9ad6ab000ba2a150,0x20821028104100c0,0xa40804115828100,0xc00aa4b20928a04e,0x64a04178805620e2,0x106504104104174,0x1c4824824820820c,0x5526d6482482231,0x982483866490c111,0xc0c4709741058cc9,0x64ea0c1188c462bb,0x4919920820832838,0x1c4824a20e246608,0x22b04180fa4dac94,0x4115920ea08cc183,0x384919838664b246,0x643a582238188fd2,0x4661b11c0c470311,0xc0ed049198ce9251] := by decide +kernel
theorem a13 : Q 104 [0xf405716400b1,0xc50005a0003d1b16,0x40000f40a3d4c803,0xd13d11fa0077d51e,0x3eea3d1ebaa3c5d7,0x8e2ebc4d4ae51ac9,0x248d40a0729826a2,0x556511ab48417410,0x580da60ec9240a07,0x28b2250394650268,0xa4b24862d2851680,0x1d0157407502c01e,0x80a80abaa301540b,0x428340743a002800,0x5d140750b92a950a,0xaaa3102aa8000012,0x81d103a20742ab08,0x740082a3000140,0x2a8a85428542a1d,0x168742a1d0aad54c,0x13102a1d16c09874,0xb210e81552daca6,0x1018000a0015,0x4542a15555db425d,0xd54b6eaa11fae09b,0xaabaabaaeaafa10e,0xabbea39d76551f3a,0xa8cd4d85440e80e8,0x12986004015055c,0x5a1d02802a5304c,0x6000280055150a85] := by decide +kernel
theorem a14 : Q 112 [0x80082000a1009,0x42a00410180006,0xa051eacb32aa120,0x5b88200201000509,0x2bc41e8f4187379,0x8024012001800067,0xa48ad0c200a7005a,0x1a9208f441e8f4,0x939883d000745408,0x4fa07a19f7d2456,0x4ac92c9244820e51,0x242a481c2a448a81,0xca2448aa83946550,0x41cbd00080082000,0xa100020802424060,0xcc2600f418331e8f,0x41833258823b5000,0x5a0003d1b1640000,0xf40a3d4c8023f40f,0x7d09fc7dd7175e38,0xbaf134002d104000,0xc590041e8002647a,0x20f408fd18faeb4d,0x8f7d09fc7d75e2eb,0xc410410410552412,0x4660ba4820820824,0xdac9141d49044623,0x2466432418888c46,0x48cc18a920c45462,0x381db1ce0da23b41] := by decide +kernel
theorem a15 : Q 120 [0x168006241000,0xa3d40803d04fa,0x1e884faab2a824,0xa209a308033c0100,0x52411e883d1e92,0x73100002a102013e,0x81e867df49159224,0x10410000ac200200,0x14eb21049c88240c,0x7028b7d0bf594c3b,0x1800060a48a841,0x4107a2028882402,0x280000480060,0x182922a9cc911e,0x64925b91d20b6ed6,0xdb2f26b019acd100,0x8209000654000208,0x240082425830000,0xc147a2060a2b32aa,0xb401bd2410000,0xa3d40804fa001e,0x884faab2a824a209,0xa200208200002848,0x2003d48400c10410,0xa3d59600182922a] := by decide +kernel
theorem a16 : Q 128 [0x2c9649120a20a992,0xc85592341070a0a9,0x94692c8915039244,0x8aa82a32a820a744,0x8a3104104103a150,0x5158480000005140,0x250010030000c,0x1491549248eaa8e9,0x24155da4f4971125,0xc75d19a8cb6032d9,0xa008000000508008,0x908018330981e,0x83066003008ed400,0x9000019e004,0x5003d007a0403d00,0x503d409328000000,0x251280000f40807a,0x464000000000000,0x1289400000019,0x1e80000000,0x3d006607a03ac92c,0xa65000400057d050,0x83d012007a242,0x583e81e88003e8a3,0xd0efaa305146b2aa] := by decide +kernel
theorem a17 : Q 136 [0x2000005080080215,0x20909620060001,0x828142aea8d642e1,0xdb2aa00000400028,0x24100300120122,0x8c042a0018280932,0xaa10410410481d0a,0x828ac20820820913,0x61d0a828ac000024,0x801800060a48aa,0x49242dbaaa3a4905,0x57693d0b788c73c7,0x5d49a8d4603799a2,0x820104001488800,0x5418039770208200,0x2a4e80200600018a,0x928a10002080000a,0x20820800480827a,0x15e018738e702083,0xd1e830e6f3100067,0xa48ad0104a03a001,0x4905101ae0054901,0x802d005028150380,0x19e098e70150caa,0xa92892035c0168c2,0x624103d107a00,0x542047a07a213e8f,0x47a3d1efa4b0a927,0x3107a2d7efa48ac9] := by decide +kernel
theorem a18 : Q 144 [0x80010,0x90004820060024,0x24a1800ca80060a,0x29955091462090,0x400142082081d,0xa82888008004801,0x30000c1491520d,0xf49275651605020b,0xc924aa5545016414,0xea05a1502d4c4168,0x105ac5dc450417ae,0x2ee32820b19a8d6c,0x4076cbba594592c1,0xbe6b27259248820a,0x20a2a259205820e0,0x7289139039320820,0x2e29288a00e84004,0x8200015809009096,0x20802a9400400c00,0x401559000c149150,0x9096208208207440,0x5110480400000a28,0x800090020060001,0x82922a924e64f723,0xa732417dda4f4971,0x125cf7d1992cb603,0x2d9b249cc9ee4749,0x20beed27a4b8892e,0x7be8cc965b0196cd] := by decide +kernel
theorem a19 : Q 152 [0x9001041,0x140410400048,0x100300820f44051,0x100060a48a840001,0x410005000410401,0x200410400c000305,0xe87414446554200,0x2402012ac8090090,0x9620807a9400400c,0x20001580060a48a,0x8484b10480080000,0xa1041041e880a220,0x80001200400c0003,0x524542082082000,0x50824104028556,0x5841272208050aac,0xb002006000182922,0xa9204e48eaa8e939,0x90557693d25c4497,0x1d74664b2d80cb66,0x802002082000a000,0x1040120208208019,0x684c000c198747a0,0xc19a8c4c6d420020,0x1200eac841009009,0x14602ab214010080,0x1800060a002b32aa] := by decide +kernel
theorem a20 : Q 160 [0x168,0x208062c800083d0,0x1323d03d1047e811,0xd847a3d754631f75,0xc7d75a6c4c5d7882,0x820aa0824824824,0x820820824dac9049,0x4104662311920c5,0x490623088c46490c,0x184832511da088ed,0x4402410000ac200,0x400c00402d59082,0x40ef02876d0e7594,0xd0800c149154e649,0x25aea3a7324f7988,0xf32416ddadb65e4d,0x603359a201208000,0x502c080000c14400,0xab210481de05105,0x31ac9d0592c400c0,0x4daa16e4922a28cf,0x592454501a6e8720,0xa2e05fa18f0671cf,0x6d3058005147a0,0x2a01580140a00045,0x415000a8d4150eba,0x1ce1510531a354d0,0x800da09145020904,0x50808040240601,0xea5841242050e,0xba4b594d0800c04a] := by decide +kernel
theorem a21 : Q 168 [0x2010410406000410,0x4100050820820090,0x745a0cc2d168325e,0x44c5d40010080028,0x410048010484b,0x60001828f47a0a2,0x8d65540010010400,0x1400100480104060,0x1828147ab23595,0x5082080080400142,0x8248441e8f41873,0x79880090009000c0,0x33d24568002082,0x2420104000400,0x901198104908740a,0xe100f4119856a00,0x80082000a000104,0x120203001e8330f,0x47a0c1992c4c6d40,0x1688200062c8020,0x140013205107a047,0xe8c7dd47be87b8c5,0xd631758000b40007,0xa362c80001e8147a,0x990047e803df43df,0x1f75c5d78e2ebc51] := by decide +kernel
theorem a22 : Q 176 [0x104100100491100,0x28330100800a93a,0x80100254234080,0x104000480820800,0x801047546013981,0x40a8141c200bd08,0x3600820104001584,0x1041041226c3a150,0x5158000048010030,0xc149150104020,0x8002911008200a83,0x72ee00820800a9,0x3a00801800062a4a,0x2840008200002808,0x2082001200400c02,0x83d1e830e6f3100,0x67a48ad00000208,0x240002080202410,0x23300023301d028,0x233115a800000004,0x8000080202004660,0x41000401e82330ad,0x4000000002800200,0x2420820060cc260,0xf4183300180476a] := by decide +kernel
theorem a23 : Q 184 [0x2d,0x841d45925920502a,0x2d83fd446a80a20f,0xa0ec923502083964,0x81c9964144524542,0xedb726e47224bdb1,0xa2b44568e1d82f10,0xc979125e75bac674,0x96c87bb2d8800104,0x1040014201041041,0x30082082009074,0xa0cc2d168325e44,0xc5d4008041041000,0x5010410410048410,0x410400c01d028330,0x743a0c1992c4c6d4,0x80410080240082,0x2020804100368,0x104908740a0e1000,0x46615a90493a9249,0x245248b20849244a,0x9249320a0592502,0x2e99001e0010410,0x4100050804104100,0x48410410400c01d0,0x28330f47a0c1992c,0x4c6d400104104100,0x500208208024208,0x208200600e814198,0x7a3d060cc962636a] := by decide +kernel
theorem a24 : Q 192 [0x2d9e6a2d924,0x90281516511aa028,0x82a8394491a81041,0x5922720726410511,0x49150ab2cb2c8d58,0x14560515304d4596,0x5a728d40b89b0510,0x72bc8394c9240820,0xa489c81c99041445,0x24542edb08b9a431,0xf45125a3827b1a8,0xa28a3a078e620f91,0x8e7ceb95d6f35180,0xde66a6d651648d40,0xa054cb24a020aa0e,0xc9646a05820e054c,0x13489c81c9904144,0x524542ac92594481,0x40a89651646a0410,0x72489c687fa072b0,0xa46a80a20fa0eca6,0x20822b149150a940,0xc248208246a10109,0x249249206c681641,0x40a280924e64f723,0xa4905f7693d25c44,0x973df4664b2d90cb,0x6680000040014000,0x9012080183309,0x800c19800c10476a] := by decide +kernel
theorem a25 : Q 200 [0x2490512891a960,0x50215a1242051089,0x4420248550402412,0x49009324a0514024,0x924d444346a2182c,0x90c156a4a2551a91,0x59052f564eb5b17,0x5a0606b177174101,0xeb8baf101820375b,0xcd1b8bad7a8209d4,0x9049011210248275,0x24485684924024c9,0x2814500900120820,0xbd09209249d6840b,0xd422510808480096,0x24a0456800008208,0x2080028010410401,0x2104104100300747,0xa0cc3d1e830664b1,0x31b5020820ca0e07,0x1209288389198208,0x20c07d2592510456,0x483a82330608c660,0x923307123307175e,0x3e923321e2ebc5d7,0x8baed246633a4945,0x6cf3592491a8140e,0x5304d4596511a817,0x1360a20e47907649,0x2041072891390394,0x64104e62eec9445b,0x1a151a9201a58d04,0x901832a48d483696,0x35e60928832a1524,0x6a35935026ac4904,0x6282ca285ccaa95] := by decide +kernel
theorem a26 : Q 208 [0xb4000,0x7a362c8002a00147,0xa991e80047e803df,0x43df1f75c5d78e2e,0xbc51659c7149e319,0xd8b38b3880d9b5b3,0x8c655c59c5939e2c,0xa2238188e622311c,0xc478bb8bae12f17,0x71758a63c407ae38,0xbadd623f880dd74b,0xc7101bade788005a,0x82018b20002080,0x2647a04107a047e8,0x11d847a3d754631f,0x75c7d75a6c4c5d78,0xb2ce38a4f175921e,0x2ce2ce20367b76b6,0x7175957167167101,0xb2888e0623b71118,0x8e062319e2ee2ebf,0x43df177175bac47f,0x101bade789cf101b,0xade78bac10410510,0x41159248cc907138,0x1c0820824924824e,0x55041651041ca88,0xc92550713a83eb2a,0x82c9aa94c1742a00,0x5400004000000102,0xa8a000845503ea30,0x80a08482950caaaa,0xc2013a924807882,0x8249d69320809249,0x20124890b1650203,0x4024eb0904904028,0x44a210108050248,0x249201264940a280] := by decide +kernel
theorem a27 : Q 216 [0x4e64e65b11e64925,0xb91d20b6ed6db2f2,0x6b019acd10010480,0x32a000104012100,0x82431800c0003051,0xe875828accaa8002,0xd006f49040000028,0xf5023d000f44f496,0x4fa001e884faab2a,0x824a209a00028000,0x1442410000e8a810,0x28000a21228000a2,0x122aacaa0ac0e34c,0x630804bc0168006a,0xa1e883d10115880,0x1d1521e8001f40,0xfa693ea000b400,0x7a332480000051e,0xa247a04f59f401e8,0xf44c7db5921b2c90,0xd934002d0001e8d8,0xb2000a80051ea647,0xa001e8823f40f7d1,0x27c7dd7175e38baf,0x134002d104000c59,0x410001322083d0,0x3d023f463ebad363,0xdf449f1f5d78baf1] := by decide +kernel
theorem a28 : Q 224 [0xb24b259205,0x292572408381497,0xb94690ab8208ac14,0x5448d04134585496,0xbb5822a848a85924,0x864545374920a2e5,0x64463ae8ccb70d2d,0x9a00104100001400,0x8200024208040601,0x484b0e8141980f4,0x183384636a5b0a7a,0x8b24b240a0545b0a,0x3a88d501457a0ec9,0x2350281cb2f51281,0xc996410d8a48a850,0x2802880122800410,0x28848220140028,0x8810e8b4914d168b,0x7174124597902800,0xa04009040000028,0x881028009140048a,0xa8f47acaa0928928,0x89041040002b0800,0x80097ac841272209,0x4fc0a2df44dd653,0xec400030000c149,0x150820820f440511,0x480400005000009,0x80006000182922a] := by decide +kernel
theorem a29 : Q 232 [0x67459c4180,0xa13d8441e80004,0xa0820540a0fb8000,0x1f47a02152150c02,0xa3082000243d0a88,0x15000040747a0a2b,0x820540a0e50042a,0x42a5457d57742eaa,0xeabaef5575575545,0x577d77d4da39d775,0x41ed5066a4965144,0x8140a8928954b504,0x10725ea89039288d,0x84b055045076c710,0x4d161448a8549051,0x24176d00a0281342,0x92482080420404b,0xd0c0108849208248,0x2480502848281342,0x80248042042d4300,0x40cc2041008a0a05,0x3db040045041251,0x40820124140a0402,0x812029c211924228,0x107020a04100a481,0xa0504280454082,0x4a29400104140916,0x84208c9033408381] := by decide +kernel
theorem a30 : Q 240 [0x24965164b02,0x81c9251448104151,0x6512072511b0960a,0xa08a0ed8e209a292,0xd1288af349259459,0x2041c0e492885481,0x415165120725140,0x5504d14c60ed8e20,0x80c5a5a251149696,0x4a289648140a8a25,0x52481041c96f546a,0x28a02a82283b240e,0x5ad76b045448a924,0x824824024120a050,0x9b5a04d0a242ae12,0x85084048f6d681c,0x902b0925945920d,0x82086c1ca24a2552,0x410728b2c903944,0xea35d620e0aa09a2,0xb14fc7104062bcd4,0x25114a685592593a,0xb240a072892c9548,0x1041ca2cb240822b,0x7289d46bac3fc17,0x41345628f8e2080c,0x579a848ac579a164,0x92190c628a63d827,0x24828b95911cebba,0xa0f1a53342a20747,0xa00094c15c2be008,0xa0ab80b4014015,0x298260028042a42a] := by decide +kernel
theorem a31 : Q 248 [0x1480,0x2814810010502821,0x4022ab5824e04125,0x14a0201050247a10,0x96b240ad020e0524,0xb28b2408381c9251,0xa902082a2ca240a,0x51405504d14760ed,0x8e208a8915249651,0x64810703924a2152,0x41054594489c81c,0x945015413451d83b,0x6208203154689445,0xe52050045050281e,0xd820022820928a04,0x24a050201409019,0xe108c92114083810,0x14080120800000,0x511020500014414c,0x648a00028828ec91,0x551e8f5954125125,0x15342b249648140e,0x5304d44aaca28817,0x31c1541058a27e0,0xec9240820e512072,0x8cb2082c5dda848c,0xc5dda152492d545a,0x8281c9d492514058,0x63b24838579a8928,0x85049072b502d404,0x16a02ab233b44dd9,0x46d29ab52496ab55,0x16a0a07275246ad5,0x4501627ec920e15e,0x6a205a510a0a072b,0x502d465020b50155,0x919da17eca36d2ad] := by decide +kernel
theorem a32 : Q 256 [0x208208,0x400040482080016,0xa504104b77620311,0x2588200325800602,0x529a1592cb248140,0xaca25565a42a205c,0x982a8385841ca45,0x9240820a489c8155,0x4641045509152492,0x8b258140a4945120,0x41052ca244e40aa9,0x446c841541141ca6,0x20822a2454920924,0x248281424104289,0x2157002101215019,0x400a881d0000961,0x80100141c03a2d00,0x50054a609801500a,0x10a90a060008200,0x2402a2054000100,0xf5d518055420815,0x28394010a90a125,0x164b241b0410582a,0x29a15124810414a2,0xc4e561501c8a44e4,0xe58460822a2454b,0x25342a2490281514,0xd0a552481041cb2f,0x5451405504507648,0x9c81c9904115122a] := by decide +kernel
theorem a33 : Q 264 [0x400401d4,0xb004020100552b4,0x4100100280802abd,0x4404ea5a84828905,0xdb48249041240051,0x28134042041d430,0x452040208000002,0x8410000048410410,0x2a0506600400c000,0x3e82456124945920,0x503944944aa40820,0xe5165122720728a2,0x3628c15413451d83,0xb6208268af350944,0x5e50a08280228281,0x40f6c104022340a0,0x4194028140e00114,0x5bc104125140901a,0xe1080be48a5020e0,0x45bd202327b68100,0x904156b585afdb59,0x381b5dae9054b58b,0x5daed608b58f45ac,0x7b6bb582b936b159,0x24dac564a9a15924,0x92050394c13512ab,0x28a205c4d82a8385,0x841d92481041ca24,0x4e40e519041058bb,0xb50944525a142a20,0x740002530c00800a,0xab80b4014015298,0x260054028042a428] := by decide +kernel
theorem a34 : Q 272 [0x9a1102a03a00,0x128308208150283,0xb018000158018028,0x42a428124220000,0x8004a08208208240,0x98140ab280010040,0x10028042a4285a4,0x29559659d51ac4e5,0x4d69559259205820,0xe076492041072891,0x3903946410486296,0xd42511496855b42b,0x2591392c92441051,0x722964b5041c0a8,0x9139029904115122,0xa1801841800d816a,0x5005440a800023d0,0x7aea8c02aa102a1,0x50a8396010a90a06,0x308000960301800,0x5806a50019d15f00,0xaa80800a0e402152,0x1424904904b24828,0x1448905026851009,0x412010810550c01,0x2b0924124120a05,0x905026851049041,0x2010810550c01088] := by decide +kernel
theorem a35 : Q 280 [0x4142,0x620005000092a208,0x1620540a08b80a0,0x10a80001140a05,0xa4e81800a80a82,0xae0e8f4014015298,0xf40140152989600,0x54028042a4281e81,0xe8800094c30005a0,0x140400506dc05a05,0xa94c3b010a90a00a,0x200150024aea0400,0xb000a08b80010a80,0xb40893ba94c0a014,0x9d0051000a801298,0x80d000a08b82a00,0x42802d0225304c00,0x5215082012080040,0x482001d4b0020060,0x10483b02875129ac,0xa609800c04a18074,0x40200282ee03d015,0x150154a001d00a0,0x4a6010a90a04d0,0x88300e80004a0d21,0xa8f46908820540a,0xe5007400011801a,0xd16700aa8042a428] := by decide +kernel
theorem a36 : Q 288 [0xa88150,0x2530c00800a0,0xab800050054a2a00,0x54028042a4281e81,0x3d8441680004a0c2,0xc00168050820540,0xa0db80001b45a021,0x521401408298c402,0x800049d104028000,0x42a00b102a05045c,0x8a05028052b4,0xc20c001e805081d,0xa8741f70f401e81,0xea500001f47a0215,0x214080502800042a,0x1b102a05045c050,0x7a044ad00004502,0x8140297a24324561,0x88e924098a284f61,0xdc828bbdb6d05813,0xe34a76c922a29a2e,0xe0b924098a298f02,0xe9720a2e15531c15,0x86cd25aa3d027b08,0x82d0000941841800,0x2d00a1040a8141b7,0x368b4042a428] := by decide +kernel
theorem a37 : Q 296 [0x492ca,0x2c9020e0524a2152,0x4105244e40aa945,0x15413451d8394c4,0x1045448a96d0ac92,0x591392c924816083,0x81d92481041ca244,0xe40e519041218a5b,0x50944525a1565164,0x90281532592c902c,0x10702a2c92808228,0x3b244e40e4c8208a,0x891524144905db48,0x244a080501409a10,0x49008404855940e0,0x48442c9659227207,0x28928b240b041058,0x394517a902083945,0x6a352622e0aa09b6,0x84be2082431635d4,0x25114a685512ab2c,0x9d41b2188782a839,0x52d83b2496483608,0x381ca609a4902083,0x94489c81ca320824,0x316950944529a152,0x492aa50d887b2482,0x88b4ab524816a20d,0x824ca0e56a4a2141,0x241cbd41b41b6436,0x810daf4155915aa1,0x1eca3e92d7a3001d,0x1d05dc07a02a02a,0x2a940e87400e805,0xe80ea98042a428] := by decide +kernel
theorem a38 : Q 304 [0x16a9249,0x4468281c955aa5aa,0x5aa8ca075512514d,0x426ca070a4b51456,0x8281c9d05d665743,0x9d995da53aa68564,0x9248140e5304d45a,0x42a2151aa02a820b,0x14c60ec92c8940e1,0x496a240a07284a07,0x5509198afbe85120,0x4c41048130241000,0x809041204c4100a2,0xd7496b29a11204c4,0x10412ddd880c4496,0x20800c960018094a,0x6854592490281516,0x90a557aa28a02a82,0x283b249020839648,0x9c81c9904115122a,0x5342a2c964902815,0x16514501541141d9,0x2c90208396489c81,0xc9904115122a4920,0x9209050284828134,0x2882490412402101,0x2156503812110a24,0x920d8209a0ec9249,0x208392592272054,0x48d041354c136410,0x45448a94d0a89249,0x2815144aaf54510,0x2e26c1541141d924,0xb5041072489c81c9,0x9041058a13448a85] := by decide +kernel
theorem a39 : Q 312 [0x1,0x8e2c841964328636,0xbb58c5964e78b2c9,0xcf165939ac70660c,0x46208c4028138824,0x92461c9649655259,0x259245b58bf92caa,0x49cd924e6ca2eb25,0x92592456496712ca,0xb6b66d76be4fb5b2,0xab27364d559c6b2c,0xb38e3ae2eb38b38b,0x38e665ad9c595716,0x7164e78e6608e062,0x3c446238188e62ee,0x2ebc5dc5d78caee3,0x8a4dd793c5105e33,0x101a4f11564a6856,0x4b240a0729876b28,0xb2489c81ca28ad51,0x6b03bc1541d45098,0x3b240820e519041d,0x45a5426517168541,0xb48161b10f5aa490,0x28105a741767e924,0x48208ac5dda88168,0x16a02330416892c1,0xd7240820eaad2416,0x8105a74919db6356,0xac90b8b6b2490281,0xca61da4b22503852,0x5a88546a80aa082d,0x12583b240a07284a,0x416a1328b4a156a,0x92494468281c9549,0x6a96aa33aa075512,0x514d43bd9241c2bc,0xd4515a0e20e4e82e,0xb32bb4366577169d,0x53509ad524920503,0xaa575a1a8817136a,0x21502d405504d147,0x60eb92489041058b,0xbb4aa40820ea9d27,0x540ea9d26577169d] := by decide +kernel
theorem a40 : Q 320 [0xd7b219659640b99,0xee9558cf81fd2b30,0x1736df0d5632e0,0x6f4acc6bc08c4634,0xe846231181188c90,0x44623b9b6ed6b3b5,0xe3bdad576b18fb58,0x17dae919f19711e2,0x23c447888f111ec6,0x5af111dac476b11d,0xac63ed7b182311c0,0xc46238188e062311,0xc0e062311c0c4623,0x8188f08e51188e06,0x2301c0c470460381,0x88c5659c462ea0cc,0xc432ab24b230eb1c,0x3111e293c4964e78,0x92c80f125901ac71,0x2c80d96745c06432,0x86402812c8c5918,0xbace2ce2cac70663,0x2c84012832ce8b80,0xc86410c805025918,0xb2c8431643286388,0x8c0c5d6716716563,0x8330623104620140,0x9c40740000099800,0xa8002a80743a007,0x408c46150e8143b8,0x80d2603aead715a8] := by decide +kernel
theorem a41 : Q 328 [0x10e3a49207,0x10524902814908d0,0x2c468105a044636f,0x736d8af862ba4574,0x6e0af2b15d249249,0x2ee2cb24b2293192,0x492596592591498c,0x92888ce64b24b273,0x263203271c5d788b,0x8baf195d64e6c80d,0x9cc80ce649248049,0x2482012492316592,0x4322826324e23104,0x1200249249971659,0x2591498c92492cb2,0xc922b6452632488c,0xe64b273260cd9271,0xc5d788b8baf195d6,0x4e6cda0309b20364,0xe6cdb6924924aace,0x2c92c8a4c6492552,0x592592591498c928,0x88c955926d64e64c,0xb426c80f56447036,0x4511c0d911cac9cd,0x901b399019cc9019,0x2492cb3992592590,0x182c925925925925,0x1649444623649640,0x64b24376864b38a4,0xd9265c526eb2c80c,0x6c80c066b659018,0xcb6cb2c8059446f,0xd120924e208208d7,0x820928966e6cacd9,0xa5ebfb7d91876413,0xd9a46fc900924842,0x3118d382c9a84608,0x8c46231b70446847,0x736ddaf876b7e7b5,0xd36b17fb5823dae9] := by decide +kernel
theorem a42 : Q 336 [0x1489,0xc514554534514555,0x554521f355b4b62a,0xa5b14b6431526e90,0xc9642e05000140a0,0x1420051400221e8,0x1454d8028240542a,0x151054da34119e20,0x975d841e5b207907,0xfe482cd20fbc1546,0x2e153720a5b170a9,0xbf47be0f3c39aa8d,0x49248d40a04d42a4,0x9258955546a46a65,0x26a171409a9d354,0x6cebaa54d518a28a,0x29ad51552d8a68a2,0xa6c557d5451ef37d,0x54b6296c87931552,0xdda5b81c0c864b1d,0x724924964964864b,0x24b26922924b36b6,0x491e764964d25511,0x90e0793259219248,0xa431188c469311ba,0xc90c86c90c863bea,0xaaedaeaae96d5d65,0x7557557554deaafa,0x3aeafa39ea90c66e,0xd0dd49a8dd041240,0x20e293208050238e,0x8286fc9b993492f,0xce4d20bf2b269269] := by decide +kernel
theorem a43 : Q 344 [0x500,0x5000140a8d070005,0x28004400a050280,0x28240543a0554b60,0x5070b8825d74127f,0x410411411490494,0x41c08208a0aa4b24,0x824ee4a20ea08cc1,0x1446330491982332,0x4660ec5278bb8a4f,0x1019233199378208,0x20020a041008a102,0x8134100822b04140,0x114104e64b24a04e,0x60928a041788c490,0x419513390c97d225,0x74928a0281ca224f,0x4a02f268505d6483,0x96d4a69280b09a14,0x119920e581653448,0xea5ac8fd0351ea32,0x7365564e6ca20820,0x8208a08a48248cc1,0x24104104505526d6,0x48248e4822319824,0x8cc11992430708e0,0x62374919aa5b0466,0xe14462324663304,0x1041941141149049,0x19824a20e0456082,0x283e936b24123f25,0x1075046608a332d9,0x233046648cc87bb0,0x708e062381923311,0x8cc470311c0c9198,0xce9028a050150055,0x489c20281400a810,0x51ff468028145358,0x540aa9ac2a20a46e,0x8d04172917814014,0x121904aaa8140a15,0x281552d8151a050,0x28a0000508000011,0x28028243209555] := by decide +kernel
theorem a44 : Q 352 [0x80,0x100080100805090,0xc14a5c0142c995,0x9b7b879578abc93c,0x7de559e3ded8dc8e,0x44a79e7b1a3b4513,0x5a38770953e39947,0xe45e79d7280de780,0x6f3340b400000284,0x40011a4db454ea,0xc3d2ad123a29fb5a,0xcc10410410490491,0x9824a20e04104126,0xd648253e4a20ea08,0x228cc46330491982,0x332466431188c944,0xd11c0c4603251246,0x6337989026040040,0x101214b802859080,0xa120208c479b78a,0x3f587e7ef23f1ef1,0x59438a28a29ad515,0x52d8a68a2a6c5545,0x6a8a50e6cb68a5b5,0x4b6296c865bc5c0e,0x6690c97bb041040,0x228241249fc140e0,0x4005565024ae0928,0xa041065008a08203,0x24964064a04e6092,0x8a0750402082990c,0x9208288208045008,0xa482092330412514,0xe04100105008140,0x8041053219241051] := by decide +kernel
theorem a45 : Q 360 [0x9,0x2600000a12a0082,0x28756500012001,0x8095abbf17fe3de5,0x59cc8dd159828820,0xa208208ae9209288,0x2e92882c10410492,0x4907128838105944,0x1251049441d8924a,0x2ab20304d2512514,0x496b249104144153,0x259205820e054c13,0x489c81cb320a27b4,0x6a3d15593f91380d,0x6689778902604800,0x10100142c800285,0x9000c04acdbc5efa,0xc3f2ac9dc87d159e,0x2efdb1b91c892df7,0xf6351451470ec178,0x864bc892e865cf92,0x728ccb7cb6036996,0xcb5c4104100a22c2,0x104100a1d594000,0x480060256aefc59f,0x8f79564ce41e8ace,0x490762ba58fb0ee4,0x15ddad83309c219a,0x57e56e533d94d564,0xbe40ef3598804005,0xb0100090100a1d5,0x940018095abbf1ef,0x547e5592b8ffa2b3] := by decide +kernel
theorem a46 : Q 368 [0x203041041071,0x2092883891982c10,0x41049249441c483a,0x820b233049198389,0x19ba61e0e329248c,0xdd65126564076983,0x923319bcc9449249,0x2592592592593491,0x49259b5b24b24b38,0x95446432592486c9,0x2290d921a4c46231,0x1c0c47192466ce67,0x5671acaa000e8820,0xb40540a80f408036,0xac2a056b116896,0xc22d168b40b696c4,0x7682c467311c0c2b,0x6a118ce06238188e,0x64924b219740409,0x1496412a804aa99c,0x924901b24b20364,0x124e619541240699,0xc093292492090c86,0x4000a00124b24865,0xd2432a82454c9a09,0x8492004000812492,0x90c864000a00074,0x540a89140000,0x542a054010c0743a,0x1d02b248543b8ba0,0x2ae87599486caaa9,0x2492004092400813,0xe9249cc924121965,0x904939865504939a,0x672243788c4000a0,0x12492480d925921,0x92caa48ac9a48a49,0xcc966d6c93eb2a93,0xeb389f5921924364,0x8648a432db24349e,0x4c98c90c464311c0,0xc470311c0c461b65,0x5f4919b21bf59555] := by decide +kernel
theorem a47 : Q 376 [0x24924921b38b3098,0xc92c9249cc964966,0x13ab24b2488c921b,0x27375a8d924e6c9c,0xdd62314470364470,0x364472b27339c920,0xee41669248286f68,0x3b96c442705b4b60,0xb0984ce673000540,0xa220150000050,0x1b4480a896b36ea0,0x5a0516a11cac9cd9,0x65164e6925145120,0x502944a2c9020829,0x6522581c6936822b,0x760446430513292,0x9259451205039459,0x28b240820e512c0e,0x45e6a2c49cc11582,0x23218395a48ac915,0xc924320b3490c905,0xf7692144268316d2,0xde059cce6492492a,0xb38b24b229319249,0x5496496496452632,0x4a223255649b5939,0x932d09b203d5911c,0xd914470364472b2,0x736406ce64067346,0xa46a492141045741,0x34d49248140e42a3,0x5244a04d50940eaa,0x24a209a95272a85] := by decide +kernel
theorem a48 : Q 384 [0x921104100a22,0xc209008000808000,0x1202010198015284,0x93218609e490ab21,0x461e649059a4828b,0xb0ae9af6a3b2190c,0x5004150028000,0x288810050050288,0x284c914d01502888,0x1ccb2b020b496592,0x48199649240820e5,0x12c96245441ca685,0x2341070394659072,0x39890cbc41001008,0x2024327100a036b,0x2d44024012020101,0x980145650e90a492,0x28000144400a0,0xe8a81005005028,0x8284c914d0150288,0x298fa0732cac09a2,0x80c5c0028003a80,0x14366310401b0515,0xa814001d15200503,0xd04dc00ad2f49249,0x2492486ce2c92c92,0xce2612692c92c92c,0x928b38982324d64e,0x649cd901caca24c3,0x984d911c0d911cac,0xe11c0ce74b64e673] := by decide +kernel
theorem a49 : Q 392 [0x1000,0x1010000250080880,0x242920e7cfc7bd3a,0xf8d3cd31f19d2000,0x280004020945f,0xa3daa54d7a31740c,0xe0d2082082330412,0x7124127030115820,0x824824824e0608c1,0x19922b04564e39f2,0xc11822b24567379,0x82086c56488e064e,0x11c0c9158ad6c4b4,0x962560723ca4a289,0x281ca28b240a072,0x8a2c490c11983880,0xc1c9d246648cc400,0x4000594100820002,0x404020330820140a,0xd4802a9424924924,0x921b38b24b229319,0x2495496496496452,0x6324a22325564939,0xb203d5911c0d9144,0x70364472b27364e6,0xc9cce60820823306,0x309c49049041158,0x20c0712092092083,0x8182b0988c119922,0xb045648ace623808,0xac9159cc911c0c91,0x1ea48ac915890410,0x4002104908020062,0xeb210483b104868e,0x5168accfd65319b,0x810080cc00a94249] := by decide +kernel
theorem a50 : Q 400 [0x800804016,0x5040208000908248,0x40804066104028cb,0x2900552849220004,0x1004001040202848,0x400808899d766b,0xe36fc7bcfde0b077,0x15d2200008020001,0x5527440020088c,0xb3a61f1b3e3de7ef,0x59a3bae90000200,0x90002a025a880040,0x11010e82eb1c3748,0x2cf60b7ef0599f8c,0xc1bd64964a0a9028,0x1c6ac9248140e512,0xc4ac0e4794b12083,0x85049441352a48ad,0x2a00028168112058,0x140002000a081401,0x41481c0b099a6be6,0x9ecd7ef0d9979a10,0xe2ba40a008000808,0x1002002a58080,0xa40e1994b9adb378,0x669ab86cc9cd07f1,0x5d28d491a9258140,0x9aa1a6346a494881,0x485891a4a3413543,0x4c691a482082d404,0x944e651ea4043695] := by decide +kernel
theorem a51 : Q 408 [0x280280010000e8,0x112b40010042076a,0x3b355669d39a7b0d,0xaccd09719c6b8000,0x1444add4b1c00201,0x444ad00040400824,0x63b7c73f8f79566a,0xcc8748000092a0b2,0xc7000b40895a0008,0x58051a75e69cb9,0xa7b15aacd598ac23,0xd1a8d46a3453a75a,0xa360ed6ab3a73e0a,0xa09ae9cba49240a0,0x4d42a35244a04d14,0xe3d0a4a07514e1d0,0xa092880cafc135d2,0x9a54995541a56492,0x4564a6c35f922a2c,0xa6fe2ab0666ef05b,0x687432b7979b4d25,0xda8d492490281354,0x4a2490281c85469a,0x6ae92c4a04d14940,0xeaa024a2732af072,0x84ca855a2491a815,0x81ca2c9246a05039,0x649440a522c8940a,0x6503902a4924766b,0xa4905547795869f1,0xd88c764a3b9aa0cd] := by decide +kernel
theorem a52 : Q 416 [0x1680eda58e000,0x10a00001403a1d0b,0x54e80912e805d778,0xacf9c167be0b3d82,0xd563359a571dbac9,0x248d40a0729826a2,0x556511ab48417410,0x59ccf7d248140e51,0x644a0728ca04d149,0x6a124316942c9241,0xdc766ba1924155ca,0xc3678ec463b251df,0x3353d7351a6a4924,0xb028135435251288,0x148588d491281354,0x2503aa8092880cbd,0xc1ca03aa151a92d5,0x23415a832a152352,0x352ce8209a082d0a,0x8d4912813453cf44,0xa07514f1c1251019,0x77826ba4aaa1e7c9,0x2416692482cd1583,0x32dc16da1987973e,0x34dd61e3c9241d8b,0x34924145c6c8ac19,0x84e0b696cc1cb5f6,0xa3b01ea8d46a350a,0xb5516ab3a0aa9d04,0xdc92490281c8546a,0x489409a284d42503,0xa8a77ea024a2032c,0xf04d754265550685] := by decide +kernel
theorem a53 : Q 424 [0x9200241,0x2000412a820900a2,0x40b0a247305940e0,0xadc40243a082924a,0x28ad5a8281492895,0x517a0dac14816a02,0xc460b759fba05405,0xa05c09a80b0988d2,0x6237414540584c1b,0x44643f473d482311,0xa496aa289d5a8281,0x350a928bd512a0b2,0xe4ea0582cfdd440,0xb50105a98baf1758,0x2ee243759f7e32e2,0xeb24924940984928,0x1249231659259253,0x38133105624ba112,0x4924a38b2c92c92c,0xe26124b2cb24b24b,0x389f446732592593,0x99311c7175e32eb8,0xbace6a3659399cd9,0x39b369cc26000280,0x206014000014440,0x8028028144161245,0x340540a22070141a,0xcb2b1228a0820822,0x8209209228309041,0x1410412492450712,0x820a24a20c14947,0x524464324507120b,0x36b2736406c93891,0x52496a93baac0a04,0xd429a924a254140e,0x42a35235465026a9,0x8a07517950174945,0xd65fea4665550695] := by decide +kernel
theorem a54 : Q 432 [0x4104144104904904,0x9c0c041041249241,0x2703e8288ccffc10,0x622488c86082d104,0x16884d964e6c9cd9,0xb52494515ab50502,0x92512aa2f41b5829,0x2d440b50460b40a,0x80b11a4c46e828a8,0xb0983688c87e8ef,0xa904623100820000,0x801000125441041,0xa1559610080100,0xaa4240208208209,0x2092092082082092,0x492092082882ca20,0x922321820b44105a,0x30b2c9cd96524140,0x13a9042a0a0012ac,0xa070496a144b50a2,0x473049640681c13a,0x82090640242a0829,0x502813a12a0a409,0xa10a900120000820,0x824190090a820880,0x24012160020800,0x808208040081048,0x130287564a82cb60,0x2ae96d49880e8000,0x8024280008150101,0x680e88e84c3a0140,0x3a050ebb435682d0] := by decide +kernel
theorem a55 : Q 440 [0x1,0x6496492050394492,0x481f45591281ca24,0x683b29a165907239,0xe40f104000c00094,0x1e8820f45a20f401,0xe800fa28f40280f5,0x3aa924c920ee4166,0x9101e482fbbd44ff,0xe0b696c1613099cc,0xe628a28a6b54554b,0x629a28a2abeaa2a6,0xcdf6d2d8aa96c521,0x8aeb7590c967de49,0x249243c596496496,0x7130925965925925,0x9c4fa233992c938e,0x2ebc65d71759ce96,0xc9cce649249243c5,0x9661319259249259,0x65984c64915b2488,0xce64b36931939938,0x8b8baf1c5d78bace,0x6c9cce6083030410,0x5004124924144e00,0xaa0820a00aa08201,0x26d63ce8140fac80,0x4104104124124127,0x301041049249049,0xc0aaca2eb3ff0418,0x8922321820b44260,0x82d109b2cb27365d] := by decide +kernel
theorem a56 : Q 448 [0x12082,0x8004208008020ba,0xc04120ec41221f81,0x45a2b437594c85e2,0x4002a909244104,0x100a22c209008000,0x80000080801000aa,0x424983b907711924,0x82cd241467b0ae9a,0xf51d8ec864300014,0x105400000028880,0x141200540a2026ba,0xcb2b020b492c9240,0xcc92490281ca2c89,0x40e5304d23413755,0x304d9641cbd10010,0x4100010120007a87,0xa244070088208051,0xeacb002a90924488,0x4e20800804010122,0xf88051eac3d0048,0x21e8801000bea6d,0xaab2c8820417000,0xcc001d407a2083d2,0x4e620f4001d1501e,0x82401eb26aa4922b] := by decide +kernel
theorem a57 : Q 456 [0x164924,0x90281ca249240aa2,0xac8940e512341d94,0xd0b281c9dca39241,0xdc82cd24905f77b0,0x272d09c460b696c1,0x613099cce6082082,0x824824824e06020,0x8209249209381541,0x4416510418892232,0x1820b44105a21365,0x96406cba00000000,0x447002a800e80,0xe60401d00500568,0x1245600000041209,0x2400008040050220,0x20,0x9049200100024400,0x41004040051204,0xc1005100552ae814,0xb684d616b2c8004,0x8800000051100,0x280282400a814404,0xd7590b020b104088,0xe0080002a03d1041,0xe9273100002a101e,0x82401eb26aa4922b] := by decide +kernel
theorem a58 : Q 464 [0x20804002520,0x8208208241d8142a,0xb29917c4004010a0,0x402004002a155240,0x9117c0900002a081,0x2010080055000054,0x102001548400c089,0x3400041000120151,0x2a000081e81e805,0x4107a1d10145603d,0x56da481000000025,0x80003d03d00a03,0xd0011501ea57d240,0x9040200108200200,0xaac04120ec41222b,0x8140aa9ad6532278,0x801000aa42408208,0x2014458412000401,0x10100200154,0x8484924920664924,0x8140e51644a07289,0x1a09a8a9826ca072,0x7440008200020240,0x20087a2440700810,0x4028556580154848] := by decide +kernel
theorem a59 : Q 472 [0x8001,0x402008010410400,0x21e88209107c0204,0x813100a155902c01,0x5d1f742fb8892490,0x59a4920aac395943,0x96a8e230575479d0,0x980dd02074074002,0xa0a8477002a480c0,0x168028140a81c150,0x111c120055935524,0x2a11dc00a8820000,0xa800a8815002a101,0xebaa303d0a920562,0xf47b684c2a49cc1,0x581edac37e923d5,0x92c92056054c964b,0x246820e1415304d6,0x4b22503924683b29,0xa165029dc8de2409,0x8820820805116104,0x8040040160000025,0x402004002a90902,0x4104100400104,0x1040127608208208,0x10050abaa3592a0,0xb098142aea8d2aee,0x22237c9241669248,0x2ab958a39ea33c46,0xaea8dd6835180dd] := by decide +kernel
theorem a60 : Q 480 [0x1204c4104,0x1040288b08240200,0x2008010001010080,0x1000aa42424a2892,0x40a054512a924082,0xe4bd51440b25d51,0x644e40e40b23356e,0x251264907720b348,0x3b920aae5604e5a1,0x388c15d2d82c2613,0x39bb2483b9059a49,0x20aae5604e5a1388,0xc15d2d82c261339b,0xa20820820900a22c,0x208208241d8824dd,0x8140aa9ad656ea4b,0x10100801000a,0xa907a1556449224f,0xc892e2aa5bc91e90,0xf2482ab958a39ea1,0x3c81c15d51a8c81d,0xd68351badd104100,0x8200841000aac008,0x20800a93a0b47f10,0x801000aa8ffa155,0x6409376048040044,0x2090080001082002,0x8420002028801048] := by decide +kernel
theorem a61 : Q 488 [0x20020120,0xeac008048048a30,0x154bd10082080100,0x2ae913a55d0154aa,0x63f3881228c41200,0x8020208208050a,0xac150040020a8804,0x80055487d0aab2,0x1263a494512d4160,0xa04d42a4a2552059,0x4d4ea05a8816b10,0x5a0416855102c161,0x3c5278ba0e243499,0xbab4178a4f1945e,0x451455455452d9a2,0x8a2aaeaa29bad155,0x1512d8aada139753,0x6525882082080001,0x104104028556520,0x820824098140aaa6,0xd65322f880400800,0x5521224863920b34,0x9244bf1554b7d92b,0xe04e5a1388c15d2d,0x82cb72b01ba20820,0x1000200200aaca08,0x20126ec015650402,0x4002a171204004,0x8200108048048130,0x200aa53253880400,0x80200aac80154848] := by decide +kernel
theorem a62 : Q 496 [0x514496490281c,0xa2d02695594511ba,0x8ec90182aac92058,0x20838551644e40e5,0x16654ee95928928,0xc9244cf8eaa0b762,0x57c90556563b4744,0xa782ba8ffb3a89f0,0x5685f35019178900,0x1041000100208200,0x2020100204100a2,0x2c2002a909020100,0x841000020040200,0x2a50402004002a90,0x90200240200eac00,0x9009026040154a64,0xcf10080102001080,0xaa4240902620900,0x1000101041040288,0xb082000040402004,0x2a909020820820,0x404120820142a,0xb0c209076208050a,0xacb0804008005521,0x224813920b349077,0x20aaed0272d09c46,0xae96c16130980dd] := by decide +kernel
theorem a63 : Q 504 [0x2,0x4964eac90281ca24,0xa25520410728b28b,0x2c9681ca2c0b099,0x2e822bc71245648a,0xc402410008410080,0x400802016ac04122,0x7f8143b6a77aca64,0xe7005521220ee492,0xb3483b90771d1dc,0x46482dbad15d35ea,0x3b1d90ed10090400,0x21008200224ec100,0x2ac041227f81441,0x5f7d64e82d37c400,0x8240914620000904,0x1082082080502aa,0x6b595ba8ec010401,0x104100200a05548,0xdd0a73ddb2224bc9,0x241669bb9250e0a2,0xa7be15a0c7720a2e,0x14e687f067086a80,0x5142a02a1014014,0xa00141015000a8d,0x150eba9de151057,0xdf46a9935c0a0104,0x8a281048201e8404,0xec050800752c,0x209139c0a1d7537d,0x65326b880181120b] := by decide +kernel
theorem a64 : Q 512 [0x124965920503944,0x945ea40820e516c4,0xb51644e40e5342b0,0x2c26a13683e88c46,0xe4ae2d922b24569,0x24a2890281492895,0x4810414b2c4e40a2,0xa2d026b127305d52,0x22319ab71249249,0x201249208049248c,0x596490c8a098c938,0x8c41048009249265,0xc596496452632492,0x4b2cb248ad91498c,0x92233992c9cc9833,0x649c7175e22e2ebc,0x6575939b3680c26c,0x80d939b36da1d02d,0x2d00205a8008150,0x403a20c03a0141,0xd100a1d530080929,0x10410482d0283281,0x4402010416840002,0x90020060105053,0x2ca49275648140a4,0x944aa40820a58164,0xb44e40a2a2c0b09a,0x84ba0baa41188c92,0x5249659205039449,0x45ea40820e516c4b,0x509c4325a0729a15,0x81613509b41f4462,0x30725716c915922b] := by decide +kernel
theorem a65 : Q 520 [0x25aa1e20c,0xc000941efaa0e2,0xb47a0fb8000007d,0x1e8f40280f51aa92,0x4882000402008082,0x900a1d045605100,0x82016a400801489d,0x524b28a240a052c9,0x45ea40820a596051,0x51681358939836a9,0x1118cd5b8924569,0x2594512050394592,0x8bd481041ca2ca60,0x98391b1a849cc115,0x822319ab716c9159,0x22b24924921e2cb2,0x4b22931924925965,0x92456c8a4c649119,0xcc9649c7175e22e2,0xebc6575939b27364,0xe673041041198301,0x98b24824820820c0,0x7d25924124106d06,0x8c560922b049159,0xcf1c5d78bac5648a,0xc915820820ca08a0,0x8a48248cc1251070,0x2082283e92c9209c,0xc9441d411982288c,0x66092330491983b1,0x75e2ebc5d78bac91,0x98ce904104104124,0x1241241041041249,0x241241051059241c,0x8839109922321820,0xb44105a24b659659] := by decide +kernel
theorem a66 : Q 528 [0x40,0x200200b280082000,0x2020820040820143,0xaa400542e2424928,0xa240a0524a255204,0x105139028a849cc1,0x7548088c66adc132,0x49492ca2890281ca,0x24a2f520410728b2,0x8b2272072849cc11,0x58388cd5b8b648ac,0x915a492512050292,0x49204105139028a8,0xb44482a404463356,0xe249000000408000,0xb400000281680,0x280e820000104824,0x9592ca2c81ca24a2,0x890281ca28b24082,0xe50921823307195,0x3b8d648cc9198804,0x100802ca00208000,0x8082409880102080,0x510352002a15d249,0x8208000808008,0x215410410020410,0xa056a7a00aa4249] := by decide +kernel
theorem a67 : Q 536 [0x12482,0x81449029026842a4,0x92c144b248160920,0x9a81c13a02082483,0x2016499c24592524,0x926a221a44305921,0x826a5174944aa40b,0x209a91503513ad62,0xeb40c0d0b8baf174,0x1c5d6eb25f4eb75b,0xcf175e2034905024,0x821500950503820a,0x2489415a82483201,0x6495c24592524024,0x124140904aa0924e,0xb4028964b204140e,0xadc4038927842bc,0x4910000010040082,0x4001000801800803,0xa9029126a5034804,0x9050254104140249,0x240842264000dac9,0x1c249649240a052c,0x92481041509c81c8,0xac890548088c66ad,0xc4922b9249059a49,0x20aaed0272d09c46,0xae96c16130980dd] := by decide +kernel
theorem a68 : Q 544 [0x492ca289028,0x1ca2c944aa40820e,0x51651644e40e5093,0x982e8388cd5b8b64,0x8ac915a496514481,0x40e512512a902083,0x9459459139039424,0xe60ba0e23356e2d9,0x22b2456008000101,0x10042810481310,0x80102091e6050ab,0xa5b5322f802a9090,0x2000040090402,0x401204c0802154,0x53d0055212041,0x4104100a15594cd,0x3104104104028556,0x5200000808040080,0x542aa4892490557,0x669c920aae5628e7,0xaa1f1182baa349a0,0xd4603742a2074074,0x94546002a0ab80,0xb401401529947c2a,0x600a01546aa4818,0x208000900a8815,0x47a3d1e8f7d5,0x700a287b0263d16,0x8541ca01ea0dfa48] := by decide +kernel
theorem a69 : Q 552 [0x80,0x4000080120804008,0x243181005940005,0x2002a16d24091462,0x900000094104104,0x285561000004151,0x801000a8554908,0x4ea4b140ea10492,0x4eb650412490c413,0x893f8403242527c5,0x949d692012090502,0x55204140e09d0a04,0x82b504906402c93b,0x848b248527000140,0xa1510076d4000284,0x440e8099168145a2,0xb463680aab8a4f1,0xd42a2db4b78a4f1d,0x5623349937a4b251,0x448140e512516481,0x6082683945945913,0x9039424060ba0e23,0x356ea49949944020,0x200b28008200020,0x20820100204100a1,0xd52002a15d240020,0x8001004041001000,0x90820900a2d06502,0x880400c00a29320b] := by decide +kernel
theorem a70 : Q 560 [0x410411,0x9820e2c920938180,0x820824b24824e043,0x608ac1118ac12456,0xc24567352f0410d,0x8af1c5d78bac5653,0x24562b14514535aa,0x2aa5b14d14515515,0xaa294cd96d1552d8,0xa432d8aeb7590c97,0xbb5924a2890281ca,0x2c9651644e40e514,0x56a40820e5092183,0x6838ca9dc6b24664,0x8cc4100100820080,0x90b620820900a157,0x4760ca8d10082451,0xf02d48410400c00a,0x28d4cea200041000,0x1280082000250410,0x4020040820143aa4,0x542ba484964a28,0x90281ca259459204,0x10728b28b2272072,0x8480c1741c466adc,0x5b2652654964a289,0x281512512a90208,0x296516589c815168,0x135890182ea901c4,0x66adc49220024020,0xeac041009146048,0x6301559410080400,0x81000a400542ba48] := by decide +kernel
theorem a71 : Q 568 [0x2816811020b00001,0x2001432ca270cc2,0x66aa39a7b360bdd6,0x84e68839cec60500,0x4000880015005081,0xa1020b65944e4,0x4d6d9bc3354fdd68,0x3e687f9cec68d491,0xa92581409aa1b67e,0x92894881250b1246,0xa04d50d2de38820b,0x50165139bcd48c90,0xd2a1244849249209,0x20c038329e0d8c1,0x82f0505c90a706c6,0x9259248140e51649,0x240820e512996581,0xc89208ac1d81118c,0xc1cadc5b245648ac,0x4004000404000a90,0xa0400548160a44ec,0xdbdc3d63c80e6a9b,0x8aec7249cc9ee474,0x537920beed212d12,0x5b4fdf4664b2d90c,0xb66a496a93248292,0x48124149620b4cb2,0x438076d8acf62b8f,0xf15a97bac27c5763] := by decide +kernel
theorem a72 : Q 576 [0x411,0x21249209020c0383,0xaae0d8c1d370511c,0x90cf06c620000802,0xa000484089d,0x7563e567c7bd05e0,0xb0c715d8c4000100,0xa100040205527400,0x12009275f7e55fc7,0xbd05e0b43f39d8c0,0xa15001400142a,0x2b50e801200174,0x2f35c3763059ec1,0x705e0b4371985fac,0x9659282a4e8281c6,0xa49240820e512590,0x391c5a84820e1416,0x5104d4a922b4a800,0x4020090000090020,0x52276557c7bd05f,0x943cd0b715d8c400,0x4000400100090020,0x502c1489d9b7b87,0x953f2839a15e2bb1,0xac92c9448140e536,0x83a4a449020a9125,0x90394c5b2415202c,0x9cd1cf3cc915922b] := by decide +kernel
theorem a73 : Q 584 [0x92492,0x40a0728924902083,0x944a627207224820,0xec088c66adc5b245,0x648ac482010000ac,0x2002008ac8412722,0x91a60516fbcaca6,0x1d8020062a003052,0x4542082083d10144,0x412000000a280000,0x4801003150018292,0x2a10080480032a00,0x10401200410400c,0x740060a3d12828ac,0xcaa8400082000028,0x48200164009ea9b8,0x62a208051eacb00,0xc14915000002080,0x280004100484820,0x60cc26003066131,0xe8f418332588ed49,0x249240a054492481,0x41494c4e40e4490,0x41d81118cc1cb124,0x924a00240a252041,0x490494890930490,0x4904900b20b2cb24,0x922b252a49329295] := by decide +kernel
theorem a74 : Q 592 [0x90448,0x49209128a0924810,0x601c1b18305e0d8c,0x14772435c1b2f492,0x4140900024924104,0x8d589281058501b5,0x95380230940d2482,0x49020a0704ea4900,0x92481481b594fa09,0x1649041041041241,0x2412410410412492,0x4124164925101839,0x124464324144105a,0x24b6596594924920,0x50394492481041ca,0x2532c0b259390391,0x5816132410761188,0xc915922b49649240,0xa052c92c90208289,0xc81c8f3f9208ac1d,0x81118cc158924400,0x4100142000820815,0x4a08004800602568,0x7cadf8f79560b45,0x74566b259250548d,0x5038d492481041c,0xa244e40e509041c2,0x82ca209a95245695] := by decide +kernel
theorem a75 : Q 600 [0xa000282450000e8,0x1103a80020590513,0xa51d9aab356fcd3d,0xa4d27cd11739acc0,0x904001d02d409a,0x8116826d08905,0xca58e435cf0dadb8,0x6cf61b5586c43c86,0xb300400516a530ec,0x20145a94000480,0x602565c7cb5f8f7,0x9564349745668d46,0xa351b6adfad506dd,0x5b75aacead783692,0x8aa6b49248124135,0xa9235326a04d756,0x9d0b8920acf8ab2e,0x85059440657e09a8,0x94d2ac80d5b1a555,0x56d55d55d56537df,0x5da1aaeaa3ab2ac7,0xfb6aab0eaff6baed,0xe8656f2f3682d5d,0xdd46a4924b028135,0x4495512881241c85,0x491ab326faa7e813,0x5dc490416a02ca20,0x32af07291901a556,0x89648d40ac0e5164,0x92350281cb24a204,0x152244e40e4c820e,0x44a2a49247554749,0x20aac3b49ebce22f,0x38eba0351c01bccd] := by decide +kernel
theorem a76 : Q 608 [0x1,0x55df55d55d54d6ea,0xbaaaeaaeaaeabaab,0x6aa3335d7687432e,0x7d7166a4e86ea5d7,0x4928a25aba0a04d5,0x12512a902c839228,0x16a205ac4168105a,0x98a4f1741c466932,0xdf04d19e293c6586,0xb924813166924828,0xb9591509c19c15d2,0xde0596c06eacb2c8,0x5594156a9d0554a8,0x38d492481041ca24,0xb227207284820e15,0x4059441352a4ca95,0x596590ab2c29ad6a,0x9d05505549248104,0x1ca24b2272072848,0x20e1726a02ca209a,0x952654a8a28a2aaa,0xaa2a38515da18aaa,0xab8a88aa8a8bef8a,0xebb4396d35d59249,0x240a072892aa2481,0x41ca2596589deaa,0x7a071a4820e50164,0xe60e473cf3245648,0xad1a8d46ab56a9d5,0xaace836a54137549,0x2481241c85491a99,0x35026bb435312410,0x58a6b50165101967,0x826a2a320356c685] := by decide +kernel
theorem a77 : Q 616 [0x2c924a,0x240a0728924aa408,0x20e5125913903942,0x41070a0b288392a4,0xca9549649448140e,0x5124920410728945,0x9627207284820ec0,0xe233072b716c9949,0x15ad9249448140e5,0x324a2481054892c8,0x9c81ca1208394059,0x441c952654aac92c,0x91a0832828a88559,0x2c2a59d518209a09,0xaa24b22720722410,0x70a0b28826a25248,0x549240820e492c89,0xc817544a0a93a0a0,0x4d509041c282ca20,0xa250904000100404,0x1048150283281440,0x400548010030029,0x1391a6a4924b0281,0x354352512881250b,0x1246a64d409aa624,0x820b5016510197b8,0x39464068546a4806,0x91a0920306542a46,0xa41b4b3a0928820b,0x42a48d4c9a8135d5,0xdf58920aeb8a6b05,0x944065de09a8b2aa] := by decide +kernel
theorem a78 : Q 624 [0x492482cd2872482a,0xb9594396ab3c460a,0xed0d278ba180dd10,0x800805080804000,0x3000201525404895,0xa01f2af2fbe3dea9,0xfe33598904020001,0x5840040155908245,0xf710489b0281554d,0xa987600801800060,0xa09152492d523755,0x81409a8535249458,0x1241c85491aa326a,0x4d531241058a4b5,0x145944065fea464,0x6ad8d2a20120ec0,0x2140020040100a,0x164e808123577e59,0xe5efc7b05aac569e,0xeb65c7592491a814,0xe5304d4596511a8,0x171360a20e457bd2,0x481041ca244e40e5,0x19041398bbb50944,0x5b1a164920ee3aaa,0x3a1924155da4f557,0xe231cf1d75d6a341,0xc01af39a15000000,0x282a02a000550000,0xa3404b5d9fd5560,0xb59ea7bd53be50e7] := by decide +kernel
theorem a79 : Q 632 [0x492352514050291a,0x92517a0920a46a86,0x84c1954522c088c8,0x6858c9cd9b548cb2,0x7349235251405029,0x24945e8248291a81,0x5148b03890d0b193,0x9b36a91964e64924,0x920364964864b2a9,0x22b26922924b2cb2,0x49cd9549f59c4fa2,0x32192c90c9648648,0xac90c998baf175e2,0xebc436caa432466c,0x90c86caaa9249249,0xf16592591498c92,0x492cb2c922b64526,0x32488ce64b24e38b,0xaf117175e32bac9c,0xd939b27339924924,0x90f165984c649649,0x2496596613eb24b2,0x488ed259b498c9cc,0x9c63a48af1c5d78c,0xaeb20339b31901b2,0x73492ca2890281ca,0x24a2f520410728b2,0x8b2072849cc11583,0x88cd5b8b648ac915,0x8804000080020100,0x30000a012449bb6b,0xf2af2ffe3dea1de3,0x3598904020010820,0x200aac04122ff88,0x24dd8140aa9ad4c8,0xbe20100200154848] := by decide +kernel
theorem a80 : Q 640 [0xc00104000,0x4805440a800023d1,0xe81e8050907a2d0a,0x839403d521204000,0x1100200050080,0x45003a00a9011,0x2f4949246a4a280a,0x728924a2f41241c,0x8546a46a8c9a8135,0x4522c0e24342c64e,0x6c9cd48c80d939a4,0x924a280a05249289,0x504905326a065514,0x8b022321a1632736,0x5d5232ca35235235,0x404d51249450140e,0x5125160490721548,0xb03880d0b1921b24,0x3523203648600100,0x128000208020201,0x48130408200aa16,0x141cd48cb200100,0x1040100000121440,0x2080810401542c02,0x839a17d659104180,0x18001283d10483d1,0x68f41f708000003e,0x8f47a01407aa4249] := by decide +kernel
theorem a81 : Q 648 [0x49235251405039,0x446a4944a8248390,0xa8d48d51935026a8,0xa4581c486858c9cd,0x97548c80d945248d,0x49450140e5124944,0xa8248390a8d48d51,0x935026a8a4581c48,0x6858c9cd97548c80,0xd94524924140a029,0x38289248d4902c2,0x89604925140e09d0,0x1048240044854064,0x482924934886a2,0x2182c90c1c983d24,0x944a82c8391a9d69,0x3ad4c5d68139a8a3,0xa9d60e2eb7546a57,0x7175e2ea93101e32,0xa492010510095250,0x38248225056a4120,0x2242a0320024149,0x20104920104aa482,0x4eb412350512c092,0x81c10a02247a0620,0x241020804002530,0x4c4104104100a155,0x9480000202010020,0x154848020740740,0x945460205405415,0x7002d0050054a660,0x70a8180280554848] := by decide +kernel
theorem a82 : Q 656 [0x11a9249450140e,0x511a91a91aa326a0,0x4d512515a0920e42,0xa91607101a163243,0x66d5232036511040,0xa0002888016420,0x5028820545028a24,0x24060e02802d0288,0x2b03a040a00a2122,0x802c11332928928a,0x48d4928a0281ca24,0x6a4a2c0920e42a35,0x235464d409aa2916,0x7121a16320365d5,0x23203651492013b8,0xa0704924eb099412,0x4824004c87400990,0xa5c400c8293ad248,0x412482812a09281,0xc13a80415a904800,0x890a80c8009044a0,0x10402d0a8150004,0xe801506a045a200,0x2d029368100a1514,0xb09018382a2d589,0xc994995246a4945,0x140e5124816a2c0,0x9288390a8d48d519,0x35026a8a4581c486,0x858c80d97548c80d,0x9440104000022020,0x140000a102051040,0x2814510944402802,0x82450044086c9449] := by decide +kernel
theorem a83 : Q 664 [0x124,0x9248140a4924b024,0x829235935026ca96,0x446430532c9cc1d,0x932ca49249028149,0x2592041052cb2cb1,0x3903912411583b02,0x231982b124a491a9,0x240a07288d492409,0x20e42a46a50d04d9,0x52c088c860e42b2c,0x9cc1d946406ca200,0x1001040014200041,0x4809041212c183,0x303d0661e8f41833,0x258823b512492490,0xf1659259259c4c24,0x9659649649671384,0x6732593992ca24cc,0x4915e248af195d64,0xe673617659399cd9,0x399cc001d1041680,0xa815000401b00e61,0x502b4c8b44168168,0x144768c4e78bac2b,0x6e23375e2ebc5d69,0x25aa4c920a492049,0x525882d32c90ee6,0xdb159ec571fe2b61,0x77587b8aec692492,0x40a05249240820a8,0xb2c4e40e452c8905,0x48088c66adc4922b] := by decide +kernel
theorem a84 : Q 672 [0x2490b52c83a9,0x750b5074321d492,0x412492418dc320a0,0x58bc28912c80d021,0xb18b2817584ae21d,0x6000a81401685400,0x50547a2d02d1e8b4,0x2c4e03a050587c2,0xa1d740b5da18380b,0x43a8162d40b09249,0x2010882482492487,0xa8320a04d0a244b2,0x734062ca041610b8,0x849251448140a494,0x4aa40820a4b13902,0x8a8a2c480c115480,0x88c660ab49252492,0x48140e5124920410,0x72894c9627207229,0x6241076044633072,0xb499494410410410,0x4904904904104104,0x9649049041051244,0x69324104172e3893,0x2820eb2e38e38a49,0x2490281ca2492408,0x20e512996589c81c,0x892083b022319839,0x5b8b648ac9158000,0x208002800041004,0x8090400c19800cc3,0xd1e830664b10476a] := by decide +kernel
theorem a85 : Q 680 [0x248d49250140e5,0x1249204907215235,0x28c9a813544b0389,0xc1c856590765190,0x1b28ac9649415274,0x140e352492041072,0x892c89c81ca12083,0x85059441352a4ca9,0x5492492090882402,0x49248320a0416144,0x896406862ca04161,0xb88492952480788,0x2124824ca0924920,0xc7ec828101a44b20,0x340e2c828063f005,0x280e8742a020050,0x2801d0a8080740a0,0x8cd60eba05ae987a,0x5a1687502d6aad0,0x8069249551405039,0x4492512a0920e46a,0x4816a320b4082d45,0x102c1c4860e42b20,0x365d04d19c29505c,0x2c80d9451a924920,0x5039448549204107,0x2152352c49aea8d0,0x269a960410d8390a,0xc820e50944945241,0x2c82a9042d41d012,0x49241249242d0c82,0x8105851225901a04,0x62ca041610b88758] := by decide +kernel
theorem a86 : Q 688 [0x208193,0xc003300075001b10,0x401b0515a8000745,0x4840002680056bd5,0x4924001d00002888,0x501b448b40,0x96b36802d028b719,0x5d64e6cb28b27324,0x924921e2cb24b24b,0x3898492cb2c92c92,0x8b3898233992c9cc,0x964064b28930e613,0xc7175e32eb8bace7,0x4b64e67324924921,0xe2cb3098c92c9249,0x2cb2cc2756496491,0x19cc964e64c64964,0xe64e22e2ebc7175e,0x2eb39b2733992492,0x490f16592591498c,0x92492cb2c92c8a4c,0x6494446732592590,0x1938e2ebc45c5d78,0xcaeb27364e6c9cce,0x6cb38e293c5d6716,0x71671cccb5b38b2a,0xe2ce2c9cf1ccc11c,0xc47888c470311cc,0x5dc5d78bb8baf195,0xdc7175bad91f101b,0xaf19880dd788a492,0x49243c5966131925,0x924925965984e649,0x64911ba4b2693193,0x992c9cc9c63a48af,0x1c5d78caeb20339b,0x31901b2732496590,0x1b24b2892c922325,0x925927324e293c71,0x4716716516486ce6,0x48700edb759ee06f,0xdeeb6477588fbae9] := by decide +kernel
theorem a87 : Q 696 [0x4104119830198b24,0x824820820c0712c9,0x2092083818231582,0x48ac124560922b39,0xe38baf1758ac9159,0x22b1208208004208,0x80327ac84120ec,0x41233b8145a2b66f,0x594ccce200018001,0x5484922082080511,0x6104804000400000,0x48400030002a9092,0x60ee41dc76223b92,0x482cd241467b0ae9,0xaf51d8ec86430001,0x4010540000002888,0x1028000a20a13245,0x2a05101c2b2cac,0x82d24b249033249,0x240820e51649122a,0x72982691a0eca60,0x9b2c8391cc48cbe2,0x800804010126878,0x80501b596a009004,0x8162000180014e65,0x342aacb200028000,0x144400003a2a040a,0x28848a00540a2,0xacae0e15965604d] := by decide +kernel
theorem a88 : Q 704 [0x10,0x10000012820100,0x204090a4839b78f7,0xa3ff3439acae33a4,0x100128bf,0x47b54a9af4c9e84b,0xc1a649219059a486,0x48286f6921b604d1,0x9f22da5bc0b099c,0xce6925aa4c920a49,0x20490525882d020b,0x4cb2438bf6d8acf6,0x2b8ff15b3fbac49c,0x576304104119820e,0x2c92093818082082,0x4b24824e06022b04,0x462b04915824e061,0x22b39b3f82086c57,0x8e2ebc5d62b29922,0xb15ac9651644a072,0x8928a240a0728a2c,0x90281ca124304660,0xe2034ee359233246,0x6200201005940041,0x1210481310000,0xc0208050eb5200aa,0x90924924924878b2,0xc92c8a4c64924965,0x964964526324a223,0x3992c92c9cc98c80,0xc9c7175e22e2ebc6,0x575939b27364e673] := by decide +kernel
theorem a89 : Q 712 [0x50,0x40c000000a2204,0xa00245002a05101,0xc28141cd96491451,0x401000400a00,0x40400844eb9f3f3,0x4fe3de8ff0589f8a,0xe910000402840010,0x81549d000404008,0x249cf9f9a5f1ef47,0xf82d9dce7480000a,0x800a0000015a8002,0x41d00ba01758e1ba,0x4167b05c7f82d9bc,0x6626eb24b250549d,0x5038d49248140e5,0x164b2250391c5a84,0x820e14125104d4a9,0x22b4a8000a05a044,0x82c0000400a00a0,0x90cb281c0b099ad1,0xe69ecd8ff0db2f9a,0x29eeba4400400040,0x400012052076,0x6dee1ed3fda1e68a,0x3cba1e8d491a9258,0x1409aa1a634944a4,0x40a42c46a46a6502,0x6a8698f1c4105a80,0x928bade6a4043695] := by decide +kernel
theorem a90 : Q 720 [0x1649240e5342b24,0xb240a0729a152248,0x1054891a0826a919,0x64135425142a4964,0xb240a072892892f4,0x1041ca2c920728a2,0x34104d15a1d498e2,0x9a2a84a28510000,0x40100000120054b0,0x2a4288c479b7b87,0x9adf357d348ae900,0x1408c0848209,0x708d3e7a86754a1,0x574d4ea9b5d32490,0xc82cd24905177b22,0x305b4b7816130180,0xd64964920502a249,0x20e051512d9abd2,0x6a704115828a891b,0x14dc104d141dad76,0xb045448a85492352,0x48140e5124920490,0x72151a92809aa28b,0x3890d0b1964e60e,0xca32036510510414,0x4164125106020820,0x9209228309c0c041,0x241245071381c4e2,0x3245541c0e15921,0xb2436406c90c9145] := by decide +kernel
theorem a91 : Q 728 [0x9259449020c0,0x728924aa40820e51,0x64903944ea341541,0x35498e209aa13854,0x2ac92c9648140e51,0x251240820e516cd6,0xe9207299234104d5,0x25aed609aa128a14,0x514515d155151c28,0xaeaa8b4d556d5475,0x4568f44d76baeea6,0xb77535ba20820020,0x80800012c200120,0x54a124e81fcd8fb,0x1ff0b390e35c871a,0xeb24aac9240a0728,0xb2552481041ca2cb,0x2756076a91a08268,0x39465904d509450a,0x2082001002010075,0x2740012c00a94249,0xd73d4e6bfc2be03a,0x4074ac92ab249028,0x1ca2c95492041072,0x8b2c9d47305d0456,0x91a08381ca32c820,0x350915a1556bf55d,0xb5d55d575d0faaba,0xabaaa2abbea9fbbe,0xe9fa39d775da9a6b] := by decide +kernel
theorem a92 : Q 736 [0x2c924b24,0xa0729a149489204,0x1072916491390394,0x48d041354988209a,0xa128a15248551240,0x8301ca2492a90208,0x39459244e40e513a,0x8d05504d52620826,0xa84e150a00028002,0x600000051102050,0x144142648a0054,0xa2038502805b2ca,0xc48a2a496532c902,0x81ca64944aa40820,0xe5165120728a2362,0xaf82a8268ad2ea4c,0x7104d1496a1288a4,0xb428540b40000a80,0x280102568096b,0x98fab7382db5f53d,0xeb05e2bb18540b40,0xa800200500204,0xad010046b30fab6f,0x82db3f53deb1fe2b,0xa54d0ac925920503,0x94c13512ab28a205,0xc6d705504162b67a,0x490208394481ca32,0xc820b1776a123317,0x7685492ca24a0281,0xca2492a902083945,0x9240e5144682a826,0xa931c41c2a84a285] := by decide +kernel
theorem a93 : Q 744 [0x59249,0x240a072890a92408,0x20e512c9139d51a0,0x72a91a0826839464,0x104d509450a08208,0x20824824824e0602,0x820924920938154,0x1059441061a488c8,0x64820b04168c2cb2,0xc80d955649249028,0x1ca24968902e34c1,0x703b24902083944,0x89c81cab20820b17,0x76a1288a4b42a492,0x4960503924924082,0xa894489c81caa46,0xc2582083b6208268,0xaa344a22f2964924,0x9028151249204107,0x24a2501041d92271,0xad5e81cab20822a2,0x4549248249049050,0x905026850249353a,0x842526503812110,0x514d60500000005,0x747a0554d605051,0xa8145000a014400,0xa8101c0042842849,0x2492050394492481,0x241c8548d4a1ac9a,0x813654b022321839,0xacb20eca3203651] := by decide +kernel
theorem a94 : Q 752 [0x1249459205,0x3944944aa40820e,0x5165122720728a23,0x628c15413451da93,0x104134509a84a22f,0x28549251648140e5,0x12512a9020839459,0x4489c81ca288d8a3,0x5504d147788209a,0x2bcd425117942804,0x9041c52408281052,0x411c726e64d24d2,0x4f478b7cac9a49a7,0xf49251648140a152,0x512a902082922720,0x5551446c84154134,0x51da931041154245,0x496592c92050394c,0xb2492041072894c9,0x1390395512362b78,0x209a0eca6208268a,0x4b509445e50a924a,0x24a02814924aa408,0x20a489c815144682,0xa826a93104115425,0x2492494050394492,0x481041ca25922720,0x72891a08268394c4,0x1070aa128a156492,0x5920502925124082,0xa489c6b5ba05448,0xd04135498820a84a] := by decide +kernel
theorem a95 : Q 760 [0x106,0xd24906c9041cad41,0xb4902d20d820e568,0x2c269281b4082bd0,0xda4486d021b50104,0xd52128af564b24b2,0x40a0729a15924913,0x9039452248105489,0x1a0826a919041354,0x25142acb2c924814,0xe5304d689248160,0x83948924082a6489,0xc81ca320820b5094,0x50a9205a492d4140,0xe50161340b49240b,0x2410728928ea0415,0x6aa9120b4082d404,0x135484a2ad104908,0x8208041004048208,0x208240a880a22002,0x80240000c000a90,0xa4a46a4a52419419,0x5246a41b4b0209a0,0xa15248935026aadd,0xe9201820ea0ca2b2,0x82ea25540514d60,0x5028adde00005010,0x28142a055a81400,0x2aa02002a0448049,0x2a11a92492050394,0x492481041c8546a4,0x8935026a8960410d,0xa163208394251251] := by decide +kernel
theorem a96 : Q 768 [0x2492593a814,0xe51549249504107,0x289244e40e512341,0x4d0728c8209a2a8,0x4a285005028140a0,0x158014002ab43,0xaa00a050e8542a,0x50510a80a810134,0x850850b24b2592,0xd8209a0e5121564,0x902083944b244e75,0x4681caa468209a0e,0x51904135425142ac,0x964902815342964b,0x240b041341512552,0x273ad7e81caa4682,0x9a0a8c820a84a15,0x64b24b240a0729a1,0x5924913903945224,0x81054891a0826a91,0x904135425142a0da,0x40b4925a8281ca02,0xc268169248164820,0xe51251d4082ad552,0x24168105a80826a9,0x9455ab249227207,0x28b24b240b04105a,0x9a1532481054c91a,0x826a91904135425,0x142ad124906c1072,0x916496483608394c,0x1349204153244e40,0xe5190410da84a285] := by decide +kernel
theorem a97 : Q 776 [0xb24a5041941c8f2,0x9642ac902c104d53,0x24913903956ff491,0xa0826839d4c8208a,0x891505440e80004a,0x6180100141570168,0x2802a9826005402,0x8042a428592c92c9,0x281ca6485512408,0x20e522592273ad8e,0x81caa891a0826839,0x464104d509450ab2,0x4a5041941c8f2964,0xb240b04134151248,0x9c81cab7ba48d041,0x341ceb20822a2454,0x514d605028adee0,0x1400100a8142a05,0x468140a280020280,0xa811201242849253,0x2c90281ca64944aa,0x40820e5165122720,0x728a23628c154134,0x51da93104134525a,0x84a22f2851158440,0xa800001298610410,0x2a05055c000002a8,0x5400a80500854850,0xa685649248140e53,0x4d44aaca2881713,0x60aa0e1614920410,0x7289139039464104,0x162eed4251149685] := by decide +kernel
theorem a98 : Q 784 [0x15,0x56d75d55c9dd55c7,0xd1299af675575547,0x3b6ba5355151e75d,0xd536eea9b7451451,0x5d556dd5151359ac,0x515d555151d6daa9,0xac545462aae9cb8a,0xd36e9a9b745358a2,0x8a9b5554daa2c3a1,0xe4515515514d1556,0x375a754538f373a2,0xebb535aaaaaeaaea,0xbae2d5d557589d63,0xdd54dff509abaa36,0xaa0b09aa0b475a1b,0xa0ba1ba08208a0ba,0x824924a20926839,0x171704d07020b288,0x24ea092882283683,0x2ee4974996de41b4,0x5119249a0926836a,0x25b64d0493595512,0xd8a28a2aaaaa29ae,0xf228ae9ac554262a,0x3adb551d8a0bdcba,0x3b175b7914514555,0x534535dc58a2ba6b,0x155098b28aada4b3,0x47629a0b70fd4762,0xcb68a28a2aaa9a29,0xa6e2c515d155a18b,0x29ac55416aee68ec,0x53416e0ee8ec5975] := by decide +kernel
theorem a99 : Q 792 [0x92594c,0xb241b041354c9289,0x5481041ca2cb244e,0x40e513a8d75ae382,0xa826ba76ea4c4104,0x62bcd4251179428,0x28016848535d1,0xc001d48501206d12,0xba786dcfc36e4e1b,0x3d86d572acc01002,0x1214d74700075,0x214040119679cdf3,0x8fe3d86d572d2a25,0x56593a8364373f05,0x5072ae6e925920d8,0x20e5304d2481041c,0xa244e40e51904121,0x8b4a84a2294d0b24,0x90c8631458704e19,0x24145cac8ac311ce,0xbbab97e379764921,0x90c628b0e319ae49,0x5172b22b0c460ae,0x9d7e96901baaf2ad,0xaebaabbcaa8f343d,0x9d55d551cedab7ee,0xaa74e89af3aeea6b,0x77535ba1d028f45a,0x1d0abab6e1d0a8a3,0xb05d4400e8540001,0x42d16801d00aa83a,0x1d756bc3a1d74e7c,0x1751298740428428] := by decide +kernel
theorem a100 : Q 800 [0x30543a,0x150e854155151855,0x500014014155d000,0x15800a80554021,0x42140540a150000a,0x800aa280d8142a15,0x55159ac00aaa002,0x836005402a801505,0x50bd024ed8800352,0x3448040201ea4288,0x482006000006000,0x5485250540a1502a,0x340a0515bfc00280,0x28114c0514001014,0x540890092140208,0x22a2082092492883,0x912510722e2e0820,0x82ca20928eb7ce0a,0xa4a20aa0832924ca,0x4a3682a928da6b06,0xdc4925d36860ba4e,0xa0bacba6d0c1549d,0x59556ce2eb24a504,0x1941c8ac96cb2272,0x492272055491a082,0x682ea641045448a8,0x3a150e8551badf3a,0xd42a15540011a154,0x1501d00550204050,0x2052a12a01a05028,0x743a1d0eda000007,0x43a4ba1d003a0404,0x82007420510e841d] := by decide +kernel
theorem a101 : Q 808 [0x9249,0x648140e5324a2495,0x410728b2489c81c,0xa288d0413451da93,0x1041345509450a92,0x42a49020c0728924,0x902083944b244e40,0xe55234104d072988,0x209aa138542ac965,0x920502a6852c9648,0x16082682a2c92272,0x7248d0413549882,0xa84a14490882000,0x802104100a05582,0xa009004150040080,0x548524014535814,0xa2b7f8005000420,0x540a1502a340a051,0x4001014054089009,0x2140c208150a8541,0x5705401e802802a9,0x800000550a801500,0xa010a90a04100a15,0x582a20020100157a,0x2802401054010020,0x152149030546000,0x30072a1d0a8742a,0xe4790eba0000ac0,0x1a01a0fa80428428] := by decide +kernel
theorem a102 : Q 816 [0x14d,0xac92490281ca609,0xa8b485442a354055,0x416298d2591281c,0x292d448140e50940,0xeaa123315f7d0ab2,0x492c90281ca64948,0x9204107291649139,0x39448d041354988,0x209aa128a1564b24,0xb240a0729a14b291,0x24082a459244e40e,0x51234104d5262082,0x6a84a28549449240,0x820e4964b244e40a,0x4b5041d54896a083,0xaa9a1641045448a9,0x64928a25aba0a072,0x892895481041ca2c,0xa244e40e51440b24,0x608a083a826a84c,0xa4ca150050280e85,0x40a0200502801502,0x8080145a1d02ad56,0xa8b401520a8551a,0x8d4a814d628a2aaa,0x9ad514d545155155,0x14d155b686a8a6e5,0x45a1ea69a6b54515,0xbdd515bbd514d66e,0x2c51454daaaa6d51,0x613742ab1faefaa2,0x9e79b9d175da9ad5] := by decide +kernel
theorem a103 : Q 824 [0x10b7249151467ae,0xdbc922a29cd36839,0x51702fd6d78338e,0x784375705ac90b9c,0xdd6492050394c3b4,0x9644a070a4b510a8,0xd501541058addfd2,0x5039425020b5099,0x45a50b219248ac37,0x43247778ac461e64,0x145c2ab0670d7673,0x40a2b97814000002,0x882bb7a028140a05,0x28540aabb3820b3,0x9a6c0016110540a0,0xa21211b37623200,0xa2f205000000a20a,0xebe80a05028140a1,0x5169cdd5c1c8c200,0xb0881440028848a,0x10e6ec464149249,0x40dad4140e4e82d2,0x49450169b649070a,0x4b512510a0920e56,0xa05a8c82d020b501,0x55919aa5b52328da,0x4b56a9a84d6a9249,0x281d52bad0d440b,0x89b510a816a02a82,0x68a3b49224104162,0xeed2a902083aa749,0xd503aa74995dc5a7,0x5249253558140e42,0x9a923528a1b0b281,0xc2f2a24a214140e4,0x2a3546503aa80aac,0xa2aa6d48ca2af295] := by decide +kernel
theorem a104 : Q 832 [0x514,0xa00144150140028,0x14058440ca050280,0x5109140542aeb5e,0x710504d94760071e,0x62620ac924920503,0x94492d1205c69820,0xe076492041072891,0x39039564104162ee,0xd42511496858e9f2,0x49059a6ee4943828,0xaf0e2b41a6e4145c,0x29cdb9e0ce10d510,0x4010000802a93,0xa050020088cb3a61,0xf3bbe3de7ef05bc7,0xbae90e80a80e8ae8,0xe004000014002e80,0x1d59200baef0dbc3,0x82d660b77f059ec5,0x6ab5b42b249644e4,0xb2c85513a81736dc,0x1541c2c29240820e,0x5122720728c82090,0xc576f50944575f42,0xa4928b240a050a92,0x8954810414913902,0xaa8a2d60ec154134,0x5854988208aa122a,0x41b48161b73f5aa4,0x9028105a741767e9,0x2448208ac5dda881,0x6816a02330416337,0x7f481041d55a482d,0x20b4e9233b6c6ad] := by decide +kernel
theorem a105 : Q 840 [0x28,0x280e80054000280,0x2804500028049144,0x9b00e6aacd79fd5e,0x5cd3d90d66201208,0x502c080000c14,0x4000ab21048f2e05,0x10531a74164b1003,0x136a5929a1592c9,0x281ca61daca2c92,0x2720728a2b545ac7,0x9705507514269020,0x8394641075169509,0x945c5a1448b9e200,0x90401082082080,0x502aa6b569cc7600,0x8200808208010050,0x2aa7ce8539eed908,0x36924902c36b5050,0x20b4e82d24992413,0x98a4b49440b04907,0x2b502d464168105a,0x808cd91990cf7d48,0xc90edb1ab51a9249,0x2baac0a04d429a92,0x353281345e52510a,0xa072151aa3281d5,0x405565139af7a919,0x45529a556492d964,0x4e4928b240820e48,0x5512272052551b21,0x5504d1615262082,0x2a245400005140a0,0x144150140028140,0x58441d028140a00a,0x21202a1574f5c414,0x135d6a35ac798988] := by decide +kernel
theorem a106 : R 848 2 (p [0x2c92ca68564,0x8140e532c9651227,0x20728a2b52041072,0x8a2362fb82a8268a,0x13526208268bca84,0xa22f285100904002,0x1008200227608001,0x5602091e7c0a20af,0xbe9d05a6f8801048]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25)))))) (A (A (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (A (s a33) (s a34))) (A (A (s a35) (s a36)) (A (s a37) (s a38))))) (A (A (A (s a39) (A (s a40) (s a41))) (A (A (s a42) (s a43)) (A (s a44) (s a45)))) (A (A (s a46) (A (s a47) (s a48))) (A (A (s a49) (s a50)) (A (s a51) (s a52))))))) (A (A (A (A (A (s a53) (A (s a54) (s a55))) (A (s a56) (A (s a57) (s a58)))) (A (A (s a59) (A (s a60) (s a61))) (A (A (s a62) (s a63)) (A (s a64) (s a65))))) (A (A (A (s a66) (A (s a67) (s a68))) (A (A (s a69) (s a70)) (A (s a71) (s a72)))) (A (A (s a73) (A (s a74) (s a75))) (A (A (s a76) (s a77)) (A (s a78) (s a79)))))) (A (A (A (A (s a80) (A (s a81) (s a82))) (A (s a83) (A (s a84) (s a85)))) (A (A (s a86) (A (s a87) (s a88))) (A (A (s a89) (s a90)) (A (s a91) (s a92))))) (A (A (A (s a93) (A (s a94) (s a95))) (A (A (s a96) (s a97)) (A (s a98) (s a99)))) (A (A (s a100) (A (s a101) (s a102))) (A (A (s a103) (s a104)) (A (s a105) (s a106))))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk B p11u2d3 p11u2d4 850 11
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem a0 : Q 0 [0xa4b145155155658,0xa1334514515362f2,0xaeaa8a6e15362a6d,0x36dfbfa2aa2a29b1,0x5551faa3bdfec509,0x96f04c979bf4c628,0xcc17027cfee04e18,0xe04e04cc7684f26e,0x43c09c025e490270,0x262cd249008714dc,0x6c96c1984e0b696c,0x5f009f52de2d27a,0x8140005028140a00,0x144400a28140a001,0x44408140a0014424,0x5005153605161615,0xfb02aad310531a3,0x41942a15015c01f0,0x4d1984c22e52208c,0x117941fec5418a04,0x78a28aa8aa8a0439,0xa28a03f8a5b55acf,0x3666accda66b4cd9,0x98a2aa6ab3315366,0x9b33d4554596662c,0xb33165d4514514b6,0x2a6c52daa2aa9b14,0x2668a28a2a6c599a,0xae35616284cd718a,0x9b1537e8aaa6c531,0xaaa3f546023801e2,0xb41b5fe03bfb3b31,0xd2298f078301bc06,0x7f6df497696fd61d,0xa5bf6d017e07680a,0xf6fa4b7dccfd61be,0xe1783b706fbf404f,0xf537eb0fd4dfb4fb,0x83011fdf727bb81e,0xee07bbf726c36a5f,0xd51c0d8703c9807e,0x1ba6cb601796d46,0x5b009f265b007cb6,0xc385cecb73b85802,0xe9b51b7ae9bf5801,0xe9b61b52ee43b0f7,0x63b1d84c76131dc8,0xc76f32584c76131d,0x96d964b65e8c0071,0xdc8ca6f3d1c8c27b,0xb6d9dbf7bdb5ce83] := by decide +kernel
theorem a1 : Q 8 [0x28000a0502814,0x28880145028140,0x28880140a050051,0x900515360515961,0x50e81559188298d1,0xa0bec2a15b411704,0xd039c0b740b94882,0x30282aea3053c551,0x8a0a38a28aa8aa8a,0x9f9a28a09b8a5b5,0x646ab2d565c8cd79,0xaacb14555555962a,0x6cd5596bb998aa8b,0x28baccc595d14514,0x52d8a9b14b6a8aaa,0x6c5099a28a28a9b1,0x666aaed5a45099ab,0xb15362a6d54d8a63,0x398a9b5547ea8daa,0x704bc5683035c0a7,0xdb6de63a4531e0f,0x6093823e9b2dd2c,0xb6a32dc4cb608b96,0xe46cb9196e26cb6a,0x9c10f4da8d37134d,0xb59ee43b90f13a58,0x20e07f8ac662b03d,0xc665b818cce6c319,0x81de73618cc96073,0x8cc577b7db2f06fb,0xc1c8c670b39dedf7,0xb1581be2b4de0c0,0xd7159ce91594ce6c,0x31594e06d67c0e97,0x3c9b0da9715cee0,0x6c381e4c0cf031ca,0x64b02fd472325bcc,0x9605b92e46cb91b2,0xef64b02bca7eb029,0xca6f36f5ca72391b,0xda976b9f26d4ba0,0xc0a2814014525814,0x2882812e80a050,0x5028a0478128155,0x698881940a0514b6,0x51536051409f0a8,0xf5279302aad31050,0x9a341365c58140a0,0x1442450150a80de,0x1f826ca3b003948,0x9882050281454d81,0x45418540a0555a62,0xa13468140a28005,0x28005110000a050,0xa22040a05000a2,0x12280a85406700dc,0x13651d801ca44c41] := by decide +kernel
theorem a2 : Q 16 [0x104140800a05020,0xa40028140a04020a,0x5207020bec02282,0xbec9c412654086c,0x125140bec2141040,0xe74ca05a0608c211,0x908b423241041046,0x6082c11982282292,0x922b04164a20e04,0x10703a82282bb271,0x26504164a20b8c11,0x5838115822922b04,0xd24560e1594c1172,0x6c1158ac0d724162,0x375e0c19f04362b0,0x61c478311e0c10d8,0xa6311a4fd9d821b1,0x1e0c4783d750586c,0x17a82ef7a96c6643,0x19def51d82f505ea,0xbbdeacb19ea3325,0xeacba9832fa82ef7,0x534dbace633bdd4c,0xa60bbd82e970391e,0xec677b0584dd77b5,0x1c92486431871476,0xba2b05c9218cb923,0x8cb15dc0b80c7c86,0x30e14d760c3c15d3,0x2da5da5b15c8ca76,0xc8ed918ae46c36a5,0xe48e06c30d814502,0x8028a0bb81400288,0x282be80a05005028,0xa0a380e8155a4441,0xd0281452d81454d8,0x14505fc2a1576860,0x5567620a1346821b,0x49e4c0a050280288,0x480a855d049c1341,0x7033d6b29131005,0x281454d81455185,0x40a05564620a1346,0x8140a28005028005,0x110000a05000a220,0x502814014424054,0x2ae823e09a07f818,0xeb59489881417714,0x5155155658a13345,0x1451536282deabaa,0x8a6ba2a6c54da6da,0xe7f5362aa28cc555,0x476a8e96d738a132,0xd82d060b3b6fe0b3,0x18a33b604d96d73c,0x9c31c09c0998dd0,0x9d2dae781380afc9,0x204e04c59a492027,0xe2ab9592d09c19c1,0x5d2d82cb6077a4dd] := by decide +kernel
theorem a3 : Q 24 [0x18e,0x223118cc476e2eb1,0x1e223c4468e38469,0x3c7b6dd3e223b717,0x447888f17d88d1c7,0x8d27880ed7cbb5f,0xa23b588f076bc2bb,0x5f2ed67311da23c1,0xaec1ef11da23c1ae,0xc1ff11a369ac4783,0xc1835e2311c0f06c,0x311a4f073b11bec4,0x783119ce065311a4,0xf073b11bec4693c1,0xcec478344a6eba0f,0xbfb6bb6bb6c8dd25,0xc0d276aeed76d759,0x76c8dd6582d26bb5,0xdaec1ef5daed86bb,0x29f2dbd75ddb6c8c,0x270391b59f0361c0,0xe06c381bcdd76d76,0xd76d76d91ba3b05a,0x4ed76d75976bb696,0xdd6582dd5d83ceed,0xabbb646bbd1f2d77,0x6da1391c0e46d678,0x2ef70305dee06f30,0x77c1d7073d270385,0x264b81a4e069381b,0xd260e3bee070bed,0x97037de0df60dfe0,0xd270be5836fcb860,0x7cbc1835eebe5d2e,0xb81d2e06c391b52f,0x3a5c0d865b6d9e0,0x7936b3e070361e4e,0x79361b5cf0381e4,0xd86d4bc0c1041408,0x2c100140834e0a07,0x2903a800bb8824c,0xa8140ca08208cd03,0x8105f60114105264,0xb38a4c12654082c1,0x25140a4c14080414,0xa085041041d32b5,0x40cc421190035892,0x828105a075008a0,0x1149041252681058,0x24a281c082810014,0xa48005028140804,0x140a08504103fd32,0xb540cc4211900358,0x928169242a152045,0x6082c1c9d4965aa1,0x53a90281ca205ac0,0xb29a05a1502d1208,0x20b510b9368160b6,0x1a3502c16d67820b,0x19ab4174b40b5682,0x1b141f5020b56a05,0x9b3b40b41b46a058,0x6d02f541a80b09e2,0xb49e4d1a81a7492,0x5a05a8a0281ca24,0x922d44a82c8391a9,0x205a9882d020b514,0x40b0581de0e24356,0x82f149e2ee293c65] := by decide +kernel
theorem a4 : Q 32 [0x451,0x4512dca880d101a2,0x379a24b45195c60,0x37180d10192d1658,0xade6d7fb52e8bad1,0x47469be58ace6d7f,0xa8ce6d7fa8dc5744,0x76eb51ca8375dee5,0x41baedaedaedaedb,0x2374760b49daedae,0xb2ed76d2dbacb05b,0xabb085ddb5776c8d,0x77a3e5aeed09c8e0,0x7236b3c177b8182e,0xf70341e3888c08ed,0x6414cb38f6c46062,0xee2ce210782b1cc8,0x8d26488ed6238181,0x1dace2fb11b38a4c,0x46ce29304468b38a,0x4d911a4d9c52788c,0x715492310e8c43a0,0x8171c41dfc533880,0xd967101b2ce203c4,0x1c23c408ed18ba23,0xc447882234563991,0x1a4c9c4078e21905,0x32c80c829927118e,0x2a924621d1887410,0x2e3883af8a67101b,0x2ce203659c407883,0x8478e2310533888f,0x10310532488c08c4,0x6ad64811db8e2fb1,0x1e223c4111a2b1cc,0x88d278e2eb02300f,0xb8118b410288c460,0xe788d322321b2c88,0xc86cb2232188c1c2,0xd000000140a8378a,0x4c016874001d0288,0x80b47b6d2c016816,0x896bc45a2db6962d,0x16db4b02da6b16db,0x4bc5269316da8162,0x340b08162305a308,0x8c4788c414ce38e2,0x620a6491186e9c4,0x69ba72408edc717d,0x88f1c5f623c717d8,0x22345639911a4f1c,0x5d60462d02316820,0x51188c1c711a6446,0x436591190d964464,0x3118399659083d9c,0x59c5d64e78b38b26,0xe20367b6dd3840ec,0xe2eb2abed978b2fb,0xc407839db28e2ce2,0xeb2ae2ce32b3880d,0x94717db74ebbc5ba,0x7c5f6dd3b74f4b2e,0x3c5dc5f6eb2f1771,0x7dbec1bfc406fb85,0xe203c406fb85e2fb] := by decide +kernel
theorem a5 : Q 40 [0x6258ed,0xb67c3bc53c3bd496,0xd67e6c864b91b6cf,0x897829fdb1b91c89,0x2c97b1a6a26a3876,0xb25e21e4724f597,0x165b2196cd813924,0x9c1dc96c05e83b0,0x9c82bb9773470b58,0xf2d88c81383b14b6,0xeb2f12f14ed83309,0x92c1608b9a28a28a,0x28b68aa96c51d82d,0x114514576865b35d,0x1424f16d1552d8a5,0x3018b68aa96c5099,0xcb78b05dee53497,0x292d06db3aa14baa,0x3b5428f55d55d55d,0x54b7a9ae850ea8ed,0xd91aa3bd626a8edd,0x55d55da196f55576,0x123aaeaedc6bb75d,0x959733d597ac9243,0x27f86381383b5dc,0x1582e43268e68e04,0xe0ec55de5dcd1c2b,0xb81138adaff8bb08,0x5e68c57a36bfd772,0x35db0c56d7fcd1d4,0xdaa70d84ee13794c,0x9613384be4b095c9,0x6f325e8dac7d1e8f,0x46127848f1b25845,0xe53087de6d4be8c2,0x3f08ddaff715f460,0xcb821e8375db7db5,0xdb5db646e8ec1643,0xb5db5db5db4b6eb2,0xc16eaec22f757653,0x91bad776db6c8ed0,0x9c0e46d6782ef6eb,0x5dedd683920ee0e,0xe4917791d0770772,0x482aef2ee14f46db,0x3c1da2f39a385308,0x9c21f8bb29c8d18b,0xb5d8aca69ba9a6cd] := by decide +kernel
theorem a6 : Q 48 [0x20ec7,0x7027204e3b35c14f,0xc09c90762aa147e2,0x5ab0270c64b0afe0,0x4e423b6b1c52daa9,0xb65856f8979364b6,0xc9e04ef1d88c764a,0x3be75049cd81383b,0x81383b7647077ac4,0xe0ee0ec77248ecd7,0x4920aae5604df1d8,0x8c764a3be75047cd,0x81390761392d80bd,0x2409c1dc82bb9d85,0x396c46409c1ddb23,0x75960b79e29db066,0x134d82d366c1d8ec,0x2af83b83b09854f0,0x76ec8e0ed179c1dc,0x90761391d88e9027,0x20aaed097084cf3d,0x8896e3b251d96c36,0x5b3604e490770db0,0x16d7f9b249027076,0x2bb9d813fc81383b,0xb64b2d8330992ed9,0x1c0982f76692c174,0xbd5d76d76d75d1dc,0x8c168daedaedaeda,0x5b75960b757612bb,0xb6aeed91aeca6035,0xddb6db23b4264391,0xe2c177b94177b950,0x70770770a7077027,0x77abcf12e492474,0x7723d74920aa96f2,0xb0971dc8e764a3b2,0xdea5b375d416882d,0xaffd417aa24b2582,0xf505ea0bd467a8cc,0x97ab2c56f3d41688,0xd119bcd12982c16,0x4369a8c67bbd4763,0x351ca8319dec1723] := by decide +kernel
theorem a7 : Q 56 [0x69a69b8bd4dd,0x506692e5365419a5,0xb36666eb53d74668,0x66f2d4e58d9a5bd5,0x66e8d079b759a83,0x9507bb721cdd1ea8,0x30de8d0603bf2f96,0x2b6dbd36e2b9ba39,0x5e67379860e16bba,0xe951d3aa8e483b83,0xb909722ef23a0ee0,0xee49055ded347a30,0x1de0ed7723853474,0x6f39a3d1e6e2ee23,0xa39a35dc15e8d367,0x34d9a197864e2b19,0x8ac31f1992e06333,0x9b0c664b39b0c661,0x8b8cc56137db2f06,0xfb39b0df70bc18ce,0x162b0c3c5653e586,0xe2b39b0c565339d,0x22b81b0e061339ce,0xef70361c0f770361,0xb0ce73b61d273798,0x5fe17b94c9617792,0xf264b79bafe4b0b9,0xc96c385cee173b25,0xfec2df29fac2d729,0xbcec65361eed874b,0x5cf936a5da971451,0x4514586d141688a2,0x8a2aaeaa5b14766b,0xa2859e2da2aa5b14,0x760316d14865bc5d,0xb2314260ba5ca0bd,0xd80de628a28a6b16,0x11615d8aa859e298,0xce63314d628b08a6,0xb5576af8c5d19abb,0x5d8a163abe317466,0xb39fac55dd2d7723,0x57c6a3cd8ba32db6,0xce73418b0aec1e71,0x747536a9c56736bf,0xd5f1800502802080,0x144408140a00805,0xa2200514b620b,0x81552d8828ec939,0x8140a2858e2016d0,0x288481e85d9229a1,0x76176bd049145653,0x28a28a2c22c22c2,0xbb1552d8a3b398cc,0x5145845f1aabb54b,0x628ecd5d8be31615,0xd8a7315772317c67,0x3f1a0d77235dc8ea,0x6d538ace6d7fabe3] := by decide +kernel
theorem a8 : Q 64 [0x45145,0x1a1ca880d101bcd1,0x2580de6892d14654,0x580d16036f5d1258,0xef6892c561c3a2e,0xb79a2894d47cb399,0xce9519cd86894dd7,0xeb51b7af2a0dd7eb,0x51801f2a0dd7437f,0xf6d76d76d91ba4b8,0x1a4ed5ddaedaeb2e,0xd91bacb05a4d76bb,0x5d86eebb5db0d765,0x3e5b7aebbb647238,0x1c8dacf81b0e0703,0x61c0d068d351a96a,0x93ba86ceb0281350,0xa6be0e8d496aa254,0xd0d1c15a83a525a1,0x51a8d3716b546eb8,0xb53509ac686de0ca,0x48ad2793074a4b42,0x9a5b46a46a8ca04d,0x53140ea2f20ba4a2,0x19785feccaad2954,0x6a356a8d4eea8350,0xd1d832a341365bda,0x868ed1a6a4927560,0x5026a1524944a828,0x1c8546a46a8ca04d,0x53140ea2f20ba4a2,0x19385eeccaad2957,0x436776d36d76d741,0x71334b76bb6bb684,0xdd0d7ed7416e86d0,0x6eda833746836d9e,0xd36536db4678b4dd,0xb23b5e7236c9cd2d,0x92c16a3d54787787,0x78a78766b59f8768,0xc8f12d125bcf6d8d,0x6b3f239125e25ec6,0x9a89a8e1d82c9788,0x791c93d65c596c86,0x5b351a9246a35256,0xac0a04d42a34d494,0x4bb050390a8d3666,0x91aa32813545aad5,0x4d426b1b3306525f,0x60e9496853536234,0x82c525836928862,0xe173b2335694aaa1,0xaba8c34f5476a868,0xeabb9d55d575cf83,0xaec33f5476ec8d51,0xdbb2355968b2c96b,0xb55d91aaeaa8b2d5,0x65aec33755d5da39,0xd76565ccf5659acb] := by decide +kernel
theorem a9 : Q 72 [0x1046,0xf5188cf147045f92,0x489b75501a304578,0xcb7646ab2c06cb9d,0xb8cf2465c8c55723,0x22ec3b788b6f5e3a,0xebed96cb01c2c062,0x8a28a28b6baac8c5,0x2580d11451457686,0x5b3511455dfac556,0x46294c07eb16db55,0x918b23c1c8e46939,0xdca6dee589a0da97,0x55a6aa8d5113d597,0xd7557552980d15d8,0x88eab2dd91aacb01,0xced565babb755768,0x65bd515daed761fb,0xaed16debaedd65ba,0xfb65b2c070b01e10,0xff6db02f501a28de,0xf086fb66a9f1baa3,0xb35ed530e9f00db,0xd7c8def14c160bc1,0xc8e468def32d273b,0x951bd82e47249244,0x1c25aec162b05c92,0x441c858abbc0b853,0x109d761cfc15b7ae,0x1c3b7af176bb15b8,0xce06faed86bbdd8a,0xdbd761b52f0a7cb0,0x5c372429c6da978,0xa39245de4746592c,0x42f8cb9241577b2e,0xca7236a5e32d129b,0xcdc67853109d7653,0x8894e2ed762b29a6,0xce69b3441f105ce7,0xee2c40ff57620390,0xc96bb0ffc864b759,0xd76bb5daed77eb5,0xd87eebb91aee1753,0x21aed76bb29a0dd7,0xeb5daec3775db5fe,0xbb61aee47839db54,0xeebf5bad06ebf5ba,0xd061f787ce532587,0xbe1eb92c3cf25bcc,0x961e392c3bf0edfd,0x61d7874e4b0e7ca6,0xf36f5ca61cb871e0,0x6bb8cf2bf5801e83] := by decide +kernel
theorem a10 : Q 80 [0x4131,0xe412fe42596ed765,0xf59b249047f825b8,0xaee364883853103c,0x3d792b7af2db456e,0x3381ef6c8edddcac,0x334969300bf58cb8,0xa38538a376471468,0xa8de6e33c9242596,0xdd551d2489b155da,0x4f4971125c75d19a,0x8cb6032d9aeba8fb,0x6bae92e460346d5d,0xdaedaedb2375960b,0x4576bb5d880ebb5d,0x87febb2980dbd75d,0xdb6db23b6470391d,0x2d27939407939506,0x8a28a32fad101a28,0x92ca68a3280c0603,0x1a203bda30b15a2,0xeb79a20379a20379,0xa2538190ce6c3518,0xd868a8d26a39506,0x3c9cb23c4b65b52,0xf8978a78960b2589,0x5edbf80c97236a5f,0x12f094fb63723912,0x594f6351451470ec,0x178864bc892f24e5,0x1981de5b01b4cb60,0x139b049f92491c12,0x5e4b5d47425f3047,0x782bbb48bb0f1e22,0xdebc8838cb1646eb,0x2f5ef14edb40e771,0x9e5643007cd84b25,0x891f147249cc8bbc,0x8e8c38cb5d92e762,0x43c65a24b79b7af1,0x97097cc82aef6917,0x64b8892e2ed76332,0x596c065b36492482,0x3fc25daeca6c11de,0x465c8c577354e6c9,0x1070a6bb0efe4ade,0xbcb6d15c8ef62c8e,0xd91ebd9a4b49b0f5] := by decide +kernel
theorem a11 : Q 88 [0x9214e28e49177,0x91d1971972482aef,0x685391b64f0a6bb2,0x9c8da978cb44a6f3,0x719e32e14c5878bb,0x29c44a7176bb1594,0xd36734d9a001e854,0x2a3063d0bb00b0bb,0xe88f1002a1d0bb0,0xbb102ec0a176b10b,0xb0a85d85d88bbb5a,0xec05ddb230bb57c6,0x1776d2c5abb9188d,0x760b0bb5d83de176,0xbbf585daed862d5d,0xc8c46bbc1cec2ec4,0x7831186c47831186,0xe49057f90c860aef,0x96bb058ac172486,0x32e0adf056715778,0x17055f90c155e14c,0x574c5dc8d762a78a,0xd06535d8a8ebb14f,0xc5683035dc67883c,0x1808e1b041041b41,0x4414419414490491,0x5820b2456082c104,0x144145832828b25b,0xa724504164e04160,0x8ac5629b828822b0,0x51b58ac1067b6be5,0xdace648ace648ace,0x65306230daf976b7,0x5922b39d20c95064,0x8ace6c3064a83b5f,0x2fda410ddaf07e80,0x8e086e3a9efafc13,0xbe4131e3aaa384a7,0x824fc9045f155113,0xf087fa48e0a5e4b1,0x49e08ff051f658a2,0xe2c8d5143d97fbd7,0xbc28392ff72083e1,0xf7c45bd78eba083b,0x8cf2b01807e6c13f,0xe28e09ef146ec8e2,0x8d19dc25c753df5f,0x924755474920aaed,0x2082e1f3c45bd78e,0xba07fb8cf2b01806,0xe6c13be43184e097,0xf11c8e9248e09cf2,0xb2ed21cca71129c,0x8838cb443ffc5345,0xe78a61bf8cc56534,0xd90d366c2589be26,0xbc51c133e28fd25c,0x8da9784b4496f36a,0x5e12e486309c9ee4,0x749cc82fbb49e92f,0x161efc4497436c5e,0x7be8cc965b0196cd] := by decide +kernel
theorem a12 : Q 96 [0x9,0xa8db2790c16fe49,0x226dd575460b6f21,0x7686a9ac06cbbdc9,0x2705572b23acb88,0xb8ebbab2e6b33764,0x92492384bb5d94d9,0x24098aee36492385,0x35d8adf2541cb6d1,0x5c8ca62c8ed91ebd,0xea8349b0f582d7c5,0x1c169e49204dd540,0x68c167e32e32e46d,0x93c65bb235596036,0x5cedc678cb9218e4,0x705572322ec56788,0xba63aebed96cb01c,0x2c06000208208208,0x28010410410401,0x21218c4120b0e200,0x60acc602ec2ec182,0xb1230c49230bb0bb,0x60ad06205d85d83,0x56e33896bf54924,0x864322efd1582e49,0xc65c82aef2ee429,0x8b1ebb157e0ac537,0x90c7059791b64ebb,0xa5aecb62b29c8576,0xbb1581bf2a602786,0xc01252c400410410,0x50924620020820,0x802425b2310182ba,0x44863104100300f4,0x2ec1982ec2ec182b,0x29896bf549249107,0x96bb058ac172492,0x472162aef02e4857,0x62abc15d8e2ed762,0xb4194d76c35de4c5,0x68361b52f1070361,0x86c0104004104100,0x508200208208024,0x2491892112d91880,0xc15d2209058f1048,0x200601e85d83305d,0x85d830565312d7ea] := by decide +kernel
theorem a13 : Q 104 [0x482f38,0x824177c490891862,0x451896c8c4060ae4,0x6200241041040014,0x410410401210410,0x413d15fc032d0981,0x68141987a3d060cc,0x962636a100804908,0x8242d800b8d00208,0x2082080242082082,0x820060168b4180b,0x1230c4923168b411,0x5a058b45a0c15b8c,0xe208fd5219219204,0xcc628bb9d2486432,0xa2e764321915862,0x320ee0ecc79b14d6,0x296f738976da0b03,0xde1a4bb6492486d7,0x653649248e32c577,0x1b2441c29e0c5779,0x2a0e5b68ad0653b6,0x476c8e561ea8349b,0xf58cb8a38538a38,0x1391e6e28dd91c51,0xa2a379b8cf147249,0x265b8eaa8e9244d,0x8aaed27a4b8892e3,0xae8cd465b0196cd4,0xb9235106d440b0d,0xd2d02c36c35a28f1,0x5db2340b42eba49,0x6591ab028105e496,0x48a35220b20a7502,0xd640b5b105a0416b,0x149e32820b19e293,0xc406082c66077a37,0x149da02fa1000208,0x2082080028482484,0x4104012104104100,0x3009211232c49231,0x232c0a1d5906c5a0,0x5066168b418073b8,0xce208c057424173c,0x4000820820800284,0x9231242246189196,0x22ec5c710182ba44,0x1208208200908208,0x20801803a050660b,0xb0bb060cc962636a] := by decide +kernel
theorem a14 : Q 112 [0x46a491a8d491ab02,0x81350a8d356a9458,0x1241c85491aa326a,0x4d516a9f6a6b235,0x8d858329203074b1,0x3429a9b11920d22d,0x20a2ca2430b9d921,0xab634ae18dde6317,0xe51e189f6c6e4723,0x9e2fc30fe259ac34,0x5968ced165a30bbd,0xec6b0d145146178a,0x630be458bff91b1e,0x7dcafb85b2c070b3,0x61692492d51a8368,0x160a0436ad4925aa,0x1a8861705ba7072,0xb51a1b41b5036303,0xdac36810d8aec6a5,0xaed6086c574a0dea,0x835036c3b5c0ed64,0x304362b61a86a6c1,0x15dac57cb0b7ed7c,0xbf6c6bd9214e28e4,0x25c8bbc8e8cb84b9,0x241577b461c29aec,0xa7eb183e32d129bc,0xdbd78303c5d94e22,0x538535daec56534d,0x9cd3669a69a6e2f5,0x375419a4b94d9506,0x696cd37545ea8334,0x5ff95172d8cd2d86,0xcdd506694e5419a9,0xbc1e0c574a6e995e,0x6eb79fac5f775fad,0x4763d54624100921,0x104100050bae2010,0x482df8824169c075,0x6420905ef1242246,0x58924624658142ae,0xb2d65e82e7620820,0x8200600e8141983a,0x1d06020ee3389880,0xde84104908921124,0x8c48a316880e0c41,0x2002082080028010,0x4104012104104100,0x300740a0cc1d0e83,0xff719c4c406742,0x120921104100050,0x208208208024208,0x2082006012422484,0x48831232c2ec3a08,0xad06c5a0506600fb,0x82183056531047ea] := by decide +kernel
theorem a15 : Q 120 [0x2492cb20da,0x5a40a0436ad4965,0x2a8976902dd3826a,0xb506d40d98d23437,0x6b0da04362ba50a8,0x378a6a06d8683683,0x61b41dae076b1982,0x1b15a0d0ba141b41,0xb805782bbb59cf96,0x187daed6086c574a,0x56d68bf695e80208,0x410410400142080,0x820820090918624,0x8448c31214c45d8c,0xbe2030574890c620,0x820801820f40a0cc,0x1761760c1594c4b5,0xfa924816b2c83681,0x6b54682810dab525,0x938d44fb5aa45838,0x826ab506d641b510,0x6d1a086d0a23c188,0xf06086c56835a86d,0x608ac4673c18cae,0x23c188f06086c574,0xa5755188f07ed2bd,0x469a8d4b548dd464,0x7581409a8535e2f4,0x6a4806a2c68c4e09,0x203074b6342a351a,0x6e2d6a83693c9a9a,0xc8d63464f0652510,0x1b4c1d2c4d0a696d,0x246a8c9a81354c49,0x691690516510185,0xfec80d5b1a551a8d,0x5aa351baa0d43546,0xca8d04d9676a1a5,0xb469a9248d581409,0xa854925160490721,0x5246a8c9a81354c4,0x9069169051651018,0x5eec80d5b1a556a9,0x6a91baad51baeec1,0x40ea33f5a552496a,0x8d511a0b20e4aa4b,0x546ad54c7540eaa0,0x8d904362d2b5d506,0xb5d5860cac90c1d6,0x561a54d2d832e32a,0x4c2efc526ed8d3a6,0x8c8e69a6ea6ca6cb,0x1334b669ba80f591,0x9a31fca0394d0d9b,0xaa0cd29a0da9775a,0xcd95066c0c862b7,0x19d372bcd26f391b,0x52e696c969351eaa,0x3ccbca3c53ca3358,0x79468c8f12d125bc,0xf6d8ddde47224bc4,0xbd8d451451c3b05e,0x2192f224bc939467,0x932d80da65b897cd] := by decide +kernel
theorem a16 : Q 128 [0x63888c4,0x70311db8bac47b1c,0x23c447888d278f6d,0xba7c4476e2e88f62,0xe311e223c44693c4,0x76be5dafd118aed,0x784783b5daf976b3,0x988f5b2311e0d762,0xa788ed11e0d7629f,0x88ed11e0d7635788,0xd27839d88df78762,0x3c1e0c6a711a4f07,0x3b11bec4693c1cec,0x46fb0514469f0510,0x5104105504124124,0x1c4ea0e055446970,0x510650516480c945,0x92880c94407c82aa,0x3082082092492882,0x892882aa2cb04165,0x1041cab74e492a83,0x89d415db2a82ceaa,0xccc1752496490d1e,0x924176d24a5090cd,0xe9201e2813424816,0x9649261449f696a9,0x24c167149a04d0ad,0x4904921882813528,0x938865f8b281a42,0x171148492c964836,0x144b548d05207061,0xa92492482412482,0x482490c41409a940,0x49c4327c5940d210,0xb88a42c964a2da86,0x91b8140e47951259,0x6513a90208394596,0x594489c81ca29a15,0xb30d1ab50da0c144,0x1198391e54c1356a,0xd6017e0aa09b6863,0xe230410d8b4a84a2,0x292d0a868f4928b2,0xd51a0a05c6ad4944,0xea886875aa018388,0x2906d641b5037234,0x1b4688c36810da11,0xda23b410d82d6a1b,0x91a0dc91822b119c,0xed91ab416238188d,0x26086c56e33ad447,0xeaf5249249209259,0x492092092412c93,0xec2893ed2d527d83,0x8a04d0bd11828135,0x28092230c5c46ca0,0x69085118a4219fdd,0x633ba8866f492756,0x46ac0a0576d0ccea,0x2c1b61a5632d1a1b,0x91a4632c1c1b2e82,0x1bc92c1b91a551a9,0x10590436836976b2,0x7dad8bed034ac5dc,0x5d0407ae2fbc4060,0x80df70b46e2fb403] := by decide +kernel
theorem a17 : Q 136 [0x288208288381,0x441049049441c4a2,0xe041070a6b05104,0x1249070b08288381,0x49441c4a20e0703,0x2e0e9c9d4994d8d8,0x3916588c464caad2,0xe25105c6c80d585,0x826928b28b90c864,0x907720ec59a431c8,0x604c77684d474c84,0x661379b8af219204,0xe18c5a9ea9c96c16,0xd2de0596c0603db6,0x25e8712cdc8e4761,0xcff68732cd71a2e3,0x4706f14d179e84d3,0x186d07231cdd1518,0xad07e3001f430f2f,0x962b4de319cd366a,0x6d24816a205a48d5,0x8140eaad4944ea48,0xd4e307107556a0da,0x8b06c10da55441b8,0x2aba3618d06e0e5e,0xda2375aec6d7118,0x8f060ea2b41a7447,0x83118ac1d456834e,0xe3188d27eced7a69,0xa69b8bd4dd506692,0xe5365419a5b34dd6,0xa7ae8cd1c9e5a9cb,0x1b34b61b419baa0c,0xdd1bacd95066e8f0,0x78315b6de9b715e5,0x799cde632b8beeeb,0xa5474eaa31451451,0xc7c5845857633547,0x17149673198a28b0,0x8be35576af8c5d19,0xa3317c62c2bb14e7,0xe31577235d8a9e73,0xf1a0d7635faec6af,0xc1b54e2b39f8daff,0x715d5f18e1e38394,0xc9637f8dee4b1bbc,0x96f325e8f47a3d18,0xdce36fc6c97a3001,0xf4636b94de6e2be8,0xc6cf1b1daff715dc,0x57067c12f41e3888,0xc470311db8bac478,0x88f111a38e11a4f1,0xedb74f888edc5d11,0xe223c5f623471c23,0x49e203b5f2ed7e88,0xed76be5dace623b4,0x47835d8a8e23b447,0x835d8d7e2346d358,0x8f07831adc4783c1,0x8d4e2349e0e76237,0xd88d27839d88df62,0x349e0e7623c1a253] := by decide +kernel
theorem a18 : Q 144 [0x1,0x248d511ab1a0a04d,0x42a4a275246ac092,0x9a8546a89235634,0xa609a85516b05774,0x6c1dac68f7e0ba4c,0xabb1bbc462307515,0x685051270609a8f,0x285c636406aced2a,0x820828822828820,0x938364a20e041045,0x5d0412492510712,0x8838144114104944,0x1c0da0cabb0f3c97,0x499551c5c9455358,0x3911edc462325107,0x64a4d59d839901a,0xaf304d25147904d3,0x536b24b2cb28b240,0xa0728b6512ed2041,0x7183945b0e7ea240,0xe5342a6856c3d7a3,0x50f4e0a20b8c1c8f,0x2a631a88d81e382a,0x8268ba36e9dba704,0xd1695094458da156,0xc3cfacb24b275648,0x140e516c3cbac8d4,0xe305105c60e47949,0x6d23481041ca631a,0xcb240e513a8d7d8b,0xfe0ba09ae31c9f1c,0x41018b0b509718b0,0xb42ab0a8c78f5615,0x478755dc3bfbaaba,0xaebbb6bb658eee3b,0x7ab0ba635596ea8d,0x5f1a2cbe576abaab,0xaaa2cb5596eaed1c,0xebbaccf6b3335248,0xd511a9235605026a,0x152513a816682482,0x6a151aa248d58135,0xaa2d60ade8d83b5,0x8d1d9c17499551b9,0xc462307515068505,0x1270609a8f285c63,0x6406aced2ab2c875,0xf490eaea239a40b0,0x5026aeda71aca629,0xa8e365927305c609,0xa8ba50ba14944aa0,0x59a08209aaa69c6a,0x240b8d0aa245c159,0xc1741a9aec6dfc71,0x4d5dc2d2a4b8dc7,0xb4e30703811d3c1,0x411d1c114139920,0x92082c9441ed82e3,0x7022ef1822b8fc7,0x886c171928a2e160,0xed082e3041141549,0x4919a24a20d4c17,0x1822e2092e30712e,0xe28b5d875e4aa0d4,0xc5d1e2fbc7101aee,0x160d4c945c71b251] := by decide +kernel
theorem a19 : Q 152 [0x1248d511a9024,0xe341350a9289d491,0xab024826a151aa24,0xa2b1a5304d42ab5,0x6abb101c144535ac,0x68fee0ba4caa8fbe,0xa28562311829316,0x76850516513994c1,0x351e52a6a6d901aa,0xf34a8208209a08a0,0xa208249389441c08,0x208a0ba0824924a2,0xe25107028822820,0xb28824a20e06d065,0x5d87fe4ba4caa96c,0x94553583911fbc46,0x492883032526acec,0x1cc80d569826928a,0x3c8269a9b0703811,0xf9c1041c08a09cc9,0x4904d25107b60b8,0xc1c08bbc608ae3f1,0xe21b05c64a28b858,0x3b4208208a0aa482,0x4ca0928835305c60,0x8b8824b8c1c4bb8a,0x2d761fb92a835317,0x478bef1c406bb858,0x35325171c6c94451,0x4515a62c22c2bb19,0xaa3ef8a63398cc51,0x4584535aabb57c62,0xe8cd198be31615d8,0xaaf8c5d19cfc62ae,0xe96bb91abe351e6c,0x5d196db6739f8d06,0xbb07fc5d1e0daa71,0x59cfc6d7fb8aeaf8,0xd6cb2ca685648140,0xe5376d64a2570f0e,0x90ebe0823a78391e,0x54596c4b5342b61f,0x5d1a836fb1f3c144,0x10de0c7c70723ca9,0x826b2890394511b0,0x3ef05504d1470fc7,0x104d169509445a50,0xab2ca6854d0a3560,0x51581c8f2a6856c9,0x651648140e512512,0xa90208394594481c,0xa288d81f382a8268,0xa383e388268b4a84,0xa22d285c4bd897a1,0x5e4497a1db43b93,0x72391e70ef43877f,0x3475744747479c3b,0x34260bc58afe1efa,0x34319e2c71f1bfe0,0x70319e2cb6de3e09,0x90da65b6f1cd2dc8,0x6490c828bb9c1392,0x4321905173b2190c,0x39b911d07707663c,0xd8a6b14769bcde09,0x92edb4169bc6a6cd] := by decide +kernel
theorem a20 : Q 160 [0x2492432191760,0xb1582e490c65c82a,0xef02e031f2190a6b,0xb1cbe0ae990c7187,0x236a5d774b5d96c5,0x68329aed762b41b0,0xf37206c30dac9659,0x251648140e512ca6,0x852ed2941041ca60,0x9acb29a15b100e8d,0x4fb0510650723ca9,0x8c6b289139039451,0x1b1960aa09a28ef1,0x4134585a84a22f2,0x8513d84418054600,0x128176bb658564,0x217620820540a0ae,0xf05d854000005761,0x76176eb2c2a0a2b0,0x5dba176014021521,0x42492092093ed2c9,0x64140a12dd3a04d0,0xa252a01241294288,0x9952069085412480,0x420242edba740e04,0x871848104100a050,0x208ffe0ac0a08500,0x8a9ba70494528082,0x208281065008a0,0x932820934a070201,0xc41050242ec211ba,0x72438d020e049249,0x40954948144824f6,0xc900974940923f38,0x2093292c80c12492,0x4860954925f6cb38,0xbed3268248cc1651,0x49c192c80c12466,0x484890432041f042,0xa081410a8205c41c,0x716400c124944942,0x924a24a1492412a8,0x2556494c9a89c0b2,0x8a2712c80c125124,0x9409481448202041,0x490490912086408,0x2e08541028215040,0xb8838e2c80182492,0x8928524944942854,0xa8020140a055a9,0x233002a150040281,0x40a80542aaa8c012,0x3248743b6a8c0ae9,0xac0aaa6c0ae9ac0a,0xaa6c91990c5a2d16,0x8b57a4a341a8d64d] := by decide +kernel
theorem a21 : Q 168 [0xec76131d8,0x4c77231dbcc96131,0xd84c765b6592d97a,0x3001c772329bcf47,0x2309eedbf71ddeda,0xe741ad880f516495,0x592c90281516d0b4,0xac856d0a8a280aa0,0x8a0ecb665a552481,0x41cb2756273acb4,0xa8391489c81cb374,0xe0822a2455b6c4bd,0xe259b91c8f3827b,0x68732cd71a2e3479,0xc13c53d086f1cca7,0x9129e84d3186d063,0x2f8c1e8a8c5683f1,0x80ef83c18ad069ba,0x718ce6f34db8ae6a,0x6d24144920bb6804,0xea494b8a07509205,0x85127da4b0691a96,0xc167149a0750ad4,0x124804221108190e,0xa04d1882813428c8,0x18482814492352c,0xa40ea12a9049200,0x2482092402110884,0xc8750268c41409a,0x146400c080000410,0x595a00820020802,0x2090c6241002841,0x218c483b1218c0a1,0xdb546ad058081685,0xa2d40b597a124124,0x8240248168209240,0x2893ed24fb48d49c,0x60e281d42f421108,0x840c8b5026811828,0x13428c8458492510,0x2d246ac0a0524a27,0x5246a9416e9c14b0,0x6ed61b408ad2aa20,0xdc61a3618d06e031,0xe0db6b75db234acb,0x5dac115a76d7cbb5,0x8cc115a7718ed7ea] := by decide +kernel
theorem a22 : Q 176 [0x4,0x1040008201004041,0x4822b4880c44962,0x904100a12000060,0x10402871ac8d0054,0x85252d964a685648,0x140acb2512b881f4,0xa5041941452cb625,0xa9a15b106e8d41b4,0x9e4c1441365c5828,0xa9826913902aa8a2,0x36420aa09a28ed49,0x88208aa122a59653,0x42a6851ab028ac0a,0x2b2d92516d2b4814,0xa4944aa40820a48,0x9c81554511b21055,0x4d1476a4c410455,0x915249288d58d05,0x292513a92356049,0x5248d5993502ea1,0x545ac1da360ed634,0x82f05d265b646858,0x23241150a0a248cc,0x1450b8c6caa96492,0xcb28b240a052d944,0xbbd2348104149138,0xd1cfd02aa8a6852e,0xf102e8d441382883,0x2828a98c6a236420,0xaa09a284d4823041,0x1542454ac2a36c9d,0x5855207d5773aaba,0xaeb97640bab0ba63,0x5596ed0d535a3cab,0xaee46abaabaaa2a,0xb2dd5dbacb551ceb,0xbab2f6b337649243,0x2183b90dae82c172,0x48632e0ee32c5773,0xb018f90c61c29db2,0x382b96d2ed2d8aca,0x721b6476d0c56c39,0x2305dec370c30c23,0xb86866bc592e1847,0x6cb359af9658b2e5,0x3658e6f0bcca7232,0xdb0dae765e2ff683] := by decide +kernel
theorem a23 : Q 184 [0x8381198208a3,0x32d8289209209a4a,0x209b2f6c1217c104,0x504594d788329289,0xda60e0411582282,0x892c9cc944134944,0x13419411710491f9,0xc12690712ee20374,0x44f2550751477884,0x1e0e203769075251,0x9792510485f04106,0x507038114171fc90,0x4904d25107b60832,0x83819411415d9209,0x32824a20d4c1718c,0xe2608add3824b8c1,0xd497183a58d822e2,0xd822b8fc6dd386db,0xa7215c9719cca60c,0xa4a28b8583b424ae,0xdba745aec4472550,0x6a62e8dba7081c16,0xe9d16bba41a9928b,0x8e364a20a208391e,0x41441049049441c8,0xf6c9072208288385,0x358288208ac92652,0x51070b0920e44a60,0xa20e041651049441,0xc4a20838197087e4,0xea4ca692c1c8908e,0x23249955a41c4823,0x36406ab4c1349648,0x60820820e4790510,0x412412510723c820,0x8381d41049249441,0xc0a20e0416510494,0x41c4a20e44a60e06,0x5d7b27526534960e,0x4484f11924caacec,0x1c4a20c0d1ddb203,0x55a609a4a2c90d12,0x9ad8a6b2cb29a15b,0x428d5814560723ca,0x9826b64928b695a4,0xa0723ca8928b240,0x820e516512272072,0x8a236086e0aa09a2,0x8ef1041345a54251,0x17942ab0a8db2756,0x15484755dceaaeab,0xaeedaec81756174c,0x6ab2dda1aa6b4597,0xcaed57557554596a,0xb2dd5dbacb551ceb,0xbab2f6b337441242,0x2410082008082090,0x456910188f220804,0x100352344120ec41,0x2107e051ea2f3590,0xa69ac00018001521,0x4942484490882090,0x2620144584124220,0x9000200808209045,0x6910188f22002080,0x240000c000a90a4a] := by decide +kernel
theorem a24 : Q 192 [0x965929a159205e,0x50394ddb5965965,0x342b69da3506d279,0x30510650723ca982,0x692895481041ca2c,0xa244e40e51446c16,0xbc154135d0a5f104,0x1345a5425117942a,0x590cd283321fd229,0x2c1409a8d97b688,0x774a2928b7e48328,0x2690e942a42b5122,0x8d443041341351aa,0x55122475f40d2855,0x100e0b4e0ba0eae8,0x51f88209aed29526,0x596952a4447a5922,0x21d252851244b8d2,0x5f610a924824824,0x140a120a04d0a201,0x24105121d5d06f1c,0x420415430040ac0,0x921104843f800080,0x2c976208248448cb,0xa87502c0a008209,0x4041232c010028,0x41232c0a15759697,0x68809d4b5081643c,0x9a40b0da492aa02c,0x26ca0416ed2a2058,0x6d205a4945a8281c,0x9d49450169b64907,0xb4a892885049072,0xb502d464168105a8,0xaac8cd52db28da5,0x356a21dd24b2ca29,0x5a40a04d5db4816b,0x29544bb481041355,0x4d38d44b12e340b8,0xd0aa691a8e321bd0,0x6d3ec939832826a2,0xe7685d0a8917059f,0x5760d4ed0a1c460,0x826aee94a92e371d,0x29c608208208a0a2,0x824824a20e04104,0x505d041249449441,0xc0a208a082c9a092,0x8839129928838114,0x19459192e932aa5b,0x25154d60e4486711,0x924a20c0d1dd932a,0xb3b07320355a609a,0x4a28f209a6a6dd76,0xdd6c2ec36bb6ba0b,0xddb5dbb6c2eb2ed7,0x6d75968c8dd5deed,0xd86d5daedaff751d,0x698ed91db43b6465,0xb6d9d191f36da0b9,0x1ebd90e47136c5ed] := by decide +kernel
theorem a25 : Q 200 [0xd88c7115846c45,0xf8543a30ceb2c2a0,0xa2b09a1106017780,0x128305dc844102a,0x507601760000e18,0x19763bf80554021,0x521408a916e22b08,0x555658543a30742a,0xb558455462054001,0x57404a0c2080589b,0xe8141570000a002,0xa85400a805008548,0x50b6bcad56a92492,0x722915965aad56a,0x4ba883aa3ca57585,0x249225d5a83aa575,0x65a4b544820ea976,0x902a820ea9d05540,0xea9d5b42b685a556,0x5967596b139d65a5,0x56c457acb6229d24,0x90281c8acb235220,0xa20a20e452481041,0xca609a44e40e5190,0x41458a09fa84a228,0x10e851bd227c7a30,0x3a30002502abb8,0x42ec2ec2ec2ec15d,0xa202a17615000057,0x6176005dbacb00aa,0x83a1761d0a828ac0,0x2152146225f6da1d,0xaef2efd472ed76c,0xb5dc2bb65aed76bb,0x5da2bb5daed763bb,0xc8c76f5da234be5d,0x98d76cb5dd0d766b,0x479d0aed775304df,0x54c07f5d89ec220c,0xe8c000940bb10,0x4102a05057782abb,0x576176005d80,0x50742ec3a1505158,0x42a428db6d0e84d,0xc8e4776f6d0e659a,0xfb85a32a3cec53d0,0x86f60c767c8d38d3,0x186d87236a5d1a18,0xccb68f3cc0c662b4,0x1b0da97c43619ad3] := by decide +kernel
theorem a26 : Q 208 [0x555842aa,0x91ee150e8c1d0a87,0x42ab55376c61040a,0x8542a0ab82aa908e,0x150e8f7126e1d02a,0xa4978740aaf8d6aa,0x6ed800000aa15002,0xa014021521448643,0x2190c1dc518a6b14,0xd7b9da322bfb7219,0xc86430b62f0770c,0x7436dfc5358b09ad,0xb17dced192e49051,0x72b22b0c473aeea0,0xabe37977d227d585,0xd91aaa37686aa8d1,0x51f2a91eeabb8927,0x755247dd54b7aeed,0xfaabaabaaa2a3554,0x6efaea8d5473aeea,0xa3daa0dd86186124,0x5c76a3243cd66bcd,0xf2457f6e18476cb3,0x59af965c8e1658f1,0xf08d3f0b91c8ef60,0xa7c4f17fb9188ac2,0x205550e80004a687,0x7c6104102a05055c,0x30543a150e854155,0x1298543a3dc48387,0x40aa91fe1d02abe3,0x5aa9a36005402804,0x2a428548f7561748,0xcfceaaeabaeed914,0xf889755d545bf755,0x35a253e5dc477baa,0x91ceeaa46feb88d7,0x29b8aeee74787551,0xcebba828fb5023dd,0x115844561182a1d0,0xa8742a0aa8b2c2a2,0x2b088155400004a0,0xc20820540a0ab800,0x550a801500a01,0xa90a04761103ae9,0x19e02ef000250610,0x3b210ac844102a05,0x5dc00742a0000ba,0x1d003a0141d0a874,0x2ab55376c042a428] := by decide +kernel
theorem a27 : Q 216 [0x36d897a1c4b3,0x72391e704f12f687,0x32cd951951e704f1,0x4f421bc7329e44a7,0xa134c61b418b9e24,0x7a34319a0cb6db3e,0xc662b41a6e9c632,0x1b4d37fb3537b6c4,0xbd0e259b91c8f382,0x7b68732cd951951e,0x704f14f421bc7329,0xe44a7a134c61b418,0xb8e243a34319a0cb,0x6db3e0c662b41a6e,0x9c6321b4d37fb353,0x6b2cb2ca6856d0a3,0x56051581c8f2a6ed,0xacb2cb625a9a15b1,0x9e8d41b49e4c144,0x1365c58391e54c13,0x4944aa40820e5165,0x9227207289d468cf,0xe31b82a826ba1abe,0x208203169509445e,0x50bb6c4afe8712ae,0x6bac94f46541a3ce,0xededa1ca33654654,0x79d33d13c407e0f2,0x2c79fc8d3a666c8f,0x73b19dc62f46863,0x3bdc8c34fc18cf07,0x3b91d3af64369c4f,0xf66c4d659649dc4a,0x3ac90281ca6edac9,0x29410650723ca593,0xba46b240b041341c,0xa631acb244e40e51,0x3a8d19bc62705d04,0xd74347c4104062d2,0xa1328b4a1447610e,0x875d251c00000816,0xa0c2081d0a874177,0x1db6461500005d,0xe87467616007402,0x83a1d76161d0ebac,0xb5376c042a4285b1,0x9eb2b0ad893f4aa,0xcb275605d4a83b55,0xb42b2c9248140e53,0x76d6591a91051051,0x7229240820e5304,0xd22720728c8209cc,0x5a5425116942ac92,0x59659648140e512c,0xb2cb25da40820e51,0x65b429138d1e5d03,0x95a545b14d6d0b46,0xa7d8288328391e54,0xd0a5da34667187c1,0x5d826aec33f11820,0xa2c5a5424662d285] := by decide +kernel
theorem a28 : Q 224 [0x596592da159,0x1392c965b114e94a,0x8328391eda89659,0x6c4bba41b041341c,0x8f2a2cb244e40e51,0x1a8d175c4a705104,0xd9429fc41041a714,0x15f509945025d0ab,0x24b65342b240a072,0x9bb696c96c535164,0x836083a839459448,0x9c81ca28b625bd22,0x59c10650723ca8a2,0x36093e0aa09a284c,0x4608268b4a84a229,0x2d0ab629acb2ca68,0x54d0a356051581c8,0xf2a6856c964a2da5,0x690281c8f2a25945,0x920410728b289139,0x394511b04970550,0x4d147788209a2d2a,0x1288bca1564a2892,0xcb240a054512ed6c,0x902083925da8a280,0xaa08a0ec91390392,0x3522c1441441c892,0xd6c41045448ab12d,0xfb43a1d8dc8e4776,0xf43997b1ae345144,0x97b102fa134c68b6,0x5a34344d6892f97d,0xe458f5f91a73ee57,0xdb2f00e166a49209,0x20924024120a0509,0x502685104900a24,0x8b48160b28134245,0x8420243b8a070244,0xa112ce96592511cd,0x2d41409abb6b2952,0x512ed02d02c826a7,0x1a71aca691a8fb65,0xe24366504dc1ced0,0xba14413a89f69ba7,0x1e9d034a1544fb8c,0xb05dc5f6eb2f17de,0x209afb85a57101be,0xe168062010400410,0x802020824100090,0x8209045691018892,0xc410000c02409880,0x508b591a00a90b8a] := by decide +kernel
theorem a29 : Q 232 [0x41dc924155c4,0xb34b724907721155,0xcec9077211de6dd1,0xdc94db6d05a6cd14,0xd6e9ae879b34b64b,0xd5476c1dc924155c,0x4b34b72490772115,0x5cec1dc83b908ef3,0x6ec94db6dc9b7453,0x5aa6b4de6cd2d92c,0x16a3d52cb2c929a1,0x592050394ddb5928,0xb624fd2941065072,0x3ca8b2ca6856c427,0xa3506d279305104d,0x97160e4795304d65,0x122720728a23632c,0x15413451de208268,0xb0b509445e50bb6d,0xa1c4b34164b44168,0xf3b6d0e659b2a32a,0x3a178a7a10dec18f,0x7f91a71a630db0e4,0x6d4ba3431996d1e7,0x9818cc568361b52f,0x886d361b52e6a596,0x59251648140e5164,0xa25732d20dca0832,0x8391e545965342b6,0x261d1a83693c9828,0x8328391e54c13594,0x489c81ca288d8cb0,0x5504d147788209a2,0xc2d425117942edb6,0x8712cd95194968f3,0xb6d0e359b2a32a3b,0x17897fd0c0f1cc7f,0x7c8e34c6332da343,0x19b59e5b6d9d1e79,0x818ce074bc4369ee,0xdb17376db634d441,0x68f3b6e76d79c034,0x51db12cd34968f3c,0xe879cd86c362b65a,0x28e95961b47590c9,0x24145dce09c92190,0xc828b9d90c861cdc,0x8ac311d07707663c,0xd8a6b14765bcde09,0x92edb4169bc6a6ed] := by decide +kernel
theorem a30 : Q 240 [0x2cb2cb2c9459,0x2050394596ca6856,0xc45fa35110e0a20c,0xa0e4795304d65b12,0xd4d0ad89a746a7d8,0x288328391e54c135,0x94489c81ca288d82,0x6f82a8268a3bc410,0x4d169509445e50bb,0x629ed0e259b91c8f,0x3827b12f43899f34,0x997465479c13c53d,0x86f1cca79129e84,0xd3186d062f389ae8,0xd0c66832d855f031,0x98ad069ba718c86d,0x34db7ee6a6d64a27,0x7128e96c90cc1046,0x60e4496a25945b13,0x1e96d134aa6083a8,0x39125a8b2cb2c913,0x9039456ad468f191,0xc1541d6d0d9d2d41,0x755376c46082931,0x69509945c5a156d1,0x3596c9251648140e,0x516594d0a5732d1a,0xa50510650723ca9a,0x1494d0a552041072,0x98c6b2c913903944,0xea3468718fc15413,0x5d0d7f1041018b4a,0x84a22f28590c9218,0x6421fc514b7b9764,0x8648616c9e4d18a2,0x8ef73b472190c8ac,0x311d20ec51477b46,0xf3bdb682c177c692,0xed90c2d93c86430c,0x924145db472190c1,0xdc658a6b14d7b956,0x1924145ca94e4561,0x88e75dd416fc6f2e,0xc864920a2ee704e4,0x90c864145cec8ac3,0x11d07707663cd8a6,0xb14765bcde0992ed,0xb4169bc6a6ed1000,0x20820802cad00410,0x4104100404104121,0x8c410400a168b502,0xd6120ec0a15b536a,0xd058b45a816b55e8] := by decide +kernel
theorem a31 : Q 248 [0x1b0586c161b0586,0xcc60b698ac162b29,0x82da61b21e0c161b,0x6580fc793145d260,0x349c2e96d4b82e36,0x1b0586cc60b23fc5,0x6731594c36f30de4,0xc36637d8f9e1b15d,0x21b318ad4693c9a8,0xc2b749bcf27486de,0x69234d5aa5351dac,0xa07214deda46a35,0x28a1b0b281c2f2a2,0xd52885348df051a0,0xe97942ad502c164d,0xfa9a8ed6349b7065,0x2456037983a5e50a,0x69ad1aa32810da80,0xaaca2a8a1eca2ad2,0x951049db1208049a,0x3100404908820824,0x115a440623c88201,0x4846b806a468824,0x1d890262426bc0a3,0xd01bcd6429a6b104,0x1800a05f450759,0xa6a6d94b6496596,0x51648140e512cb2c,0xa2c9020839459448,0x9c81ca29a153428d,0x5814560723ca9a15,0x11b04ff05504d142,0x623041345a542511,0x4968590c92432190,0x517609c92190c828,0xbb04e43219158623,0xa0ee0ee46d938a6b,0x14765b6d9f430db6,0x82d378d4ddab2534,0x2a240a0729a15928,0x95481041ca259459,0x20d8209a0e516512,0x2720728a2363ebe0,0xaa09a28ef1041345,0xa5425117942ac92d,0x944ee233d2198208,0xcc1c8f2a25b25b14,0xd4592a9820ea0e51,0x65122720728a6856,0x48140e5376d446c1,0x3bc15413450988c1,0x4d16950944525a1,0x56c53596c92ca2c9,0x281ca2cb29a1534,0x28d5814560723ca9,0xa1592895481041ca,0x2ca244e40e51446c,0x139c15413451de20,0x8268b4a84a22f285] := by decide +kernel
theorem a32 : Q 256 [0xa1f285ca0f49,0xc0ca0749c0d27034,0x9c0f94984c9ff7dc,0xdf6cb81bef06fb2,0x7df07ca4c270361f,0x2e07cbc193deebe5,0xd3cb86074b81b0e0,0x74b81b0e07bba5c0,0xe06c3a5c0da6d67c,0xcc703c9b0e069b5,0x92d94d0ac90281ca,0x6edac96512272072,0x8a2f711de90ac104,0x560e479514d0ad89,0xe746a05bec9cf051,0x4162b26fc1c8f2a,0x61da88d829782a82,0x68a63b58209a2d2a,0x1288a5342e25edb4,0x3b9372391e70ef12,0xf625e84178864bc8,0x92f43a1c4839a2b4,0x4568f3876684c178,0xb17bc527468633c5,0xa6c2bf818ac678b2,0xdd3826436996dbf7,0x34b6a68565b2c920,0x50394ddb51654847,0x5945106e0a3e0aa0,0xe16107659248820a,0x20e44a6a2cb6279d,0x1a8168b271c1441c,0x8936e0e44a6a626b,0xd22720728c82086c,0x5a5425114a6855b4,0x4d64925b131eb240,0xa0729bb6b2cb2c8d,0x41b49e4c1441365c,0x58391e5259648104,0x1ca2cb244e40e511,0xa8d7d8c9e0a209b2,0x86df8820bec5a542,0x6516942e849576c9,0xf12f6d8dc8e44a7b,0xb64bbf6f43997b77,0xa134c68b277d9628,0xba343449d735b58e,0x894f9d8d45145129,0xe20fdf79f63ebe46,0x9c637dcafbf582ff,0x4ef580de604fd26b,0xcd2490512482eda4,0xa5482814c41409a1,0x4402552443650268,0x493ec28922d20d82,0x4b203409a100d049,0x2084420242acb281,0xc10a4844248161b5,0x534a54f468160a07,0x2b437db4886928a0,0x6c51f649070b4a88,0x36944282c8e70493,0x983856535ea0da05,0x82c9cf50366340b0,0x5938e08ac91580de,0x60e1594d7a1b79a0,0xda8c86d021b50155,0x915aa9b651f4a6bd] := by decide +kernel
theorem a33 : Q 264 [0x32ce231809,0xc407880cc0594592,0x59293f111e29318c,0x25901e24b273c496,0x407892c80ca3f0cb,0x24b2212ca80b2996,0x49c6e789ef1a5a9f,0x6b7f1287f1077f1a,0x7159e2c8c6066138,0x80d9c59c59659009,0x124a370cb24b22,0x12ca80b299649c6e,0x78b6f1e1b53eabc4,0xa17c41d7c69c5678,0xb2c804e2c800b223,0x18e23181984e2036,0x71671649c4427150,0x1c563892236d88cf,0x76b6b7c46e9b88ca,0xf11839e23a446b3,0x24064924b2cc6496,0x4924964964945925,0x92511188d9019203,0x64964064b38a4d92,0x6565126564d26565,0x90180d26db499eda,0x9f6c1e06503a4ca5,0x749d29359e38b201,0x2cb2002cdac636b1,0x8c0ccc5964e78b2c,0x9cf165939938884e,0x2a038ac712446db1,0x1f0dba75588e9119,0x3fe23071c47488d6,0x64924949e4b24b24,0x8aca24b24daca472,0x5934939b28927364,0x939b24b309649cc9,0x36b28bed6ca36b66,0xd6ca2c9cd935939d,0xcdb6fb59bedf776a,0x7d56fb27ddf60dfb,0xee928fca3711e223,0x98c11e223c4478da,0xf111cb5c11dac476,0xb11daca2f1188e06,0x2311c0c47031188e,0x8d26230188e062c,0x2230188e07876231,0x1c0c46238188c470,0x3b9b6e93df2d57cb,0x289f960dbf2e9e5a,0xcd9671c5dc633310,0x1b38b38b36b6718c,0xcc5947167164e623,0x8188e08e0623c447,0x880f1758a5bc4078,0xa4f0ef119e2ebc41,0x78baf1c526ebc9dc,0xdb7833df2dadfc19,0x3df8306bf074e0e9] := by decide +kernel
theorem a34 : Q 272 [0x1949b2cb38e293,0xb71671671459d8a4,0xc36cb38b38b38b20,0x3c51676293640623,0xb5e2ce29367149b3,0xb175db4b6407888e,0x78b243c5111c0d2,0x652b88e076e29305,0xe29349e4f149e293,0x49e4f149e29349e4,0xf149a3c820832824,0x80c924124180950e,0x920a248288208cc,0x9246648389073209,0x2092882482692c94,0x9e03b980d6603a5a,0x9f6c1c20f9580e90,0x1d20950e0820a208,0x2488c904906020a2,0x8289209209381b5,0xbac1241245608a48,0x22b2410d8aca7f24,0x5608ac904364daca,0x47b9b6d17c345b5a,0xe8ba420795a2e945,0xd208208233041c59,0x24124d0450410414,0x49649049c08a08ac,0x1118ac124124560c,0x2410dca8324560c9,0x4778e2ebc762ebb9,0xb6d167b45b7de8b2,0x9df060ffa2e945d2,0x820828020a40104,0x100838b248289340,0x22a18ac496d927b2,0x5b1f25d3724a6f11,0x83ee4acc9b182082,0xea0838b248249a0,0x8a0820824b24821b,0x2702282088c56092,0x2b0602c907515a0f,0x1c5d78ec5d648ac9,0x15ca5bb9b6d167b4,0x5b63e8b299f060f7,0xa2ec68bb180c0653,0x79ce06934980d269,0xb0184d260321a2d2,0x6fb4980e16934d80,0xd969301c0d868b7d,0x94ce8b7db0d16637,0xda2e070361c0d370,0x361c0f774b49ced2,0x74349d2e96082082,0x8820938920926830,0x1441041449049049,0xc08a230512411592,0x2b060acc62304564,0x821b950648ac1928,0xec911c0c9c2381dc,0xdb68b3da2dadf459,0x4bfcb079d174a2e9] := by decide +kernel
theorem a35 : Q 280 [0x2352352c68281,0x351a9248d5812414,0x2a48d59935026ac4,0x905126504d44968d,0x95b0f94f72aac565,0x7fca5bba4d67285d,0xf8b6fdb1b91db1a8,0xa28a38b6705e2192,0xf224bc4b49caf36d,0xbafe7b79aacaf72a,0xff26b37996beb249,0x6592050392d91a81,0x41512271a5340e4,0x8d47305105105153,0x14f10516da3c3455,0x68bafe577956e435,0x9a2173c2d5c965a7,0xc85a3c9059a42cfe,0xb93d9e7a414b7b1,0x2f165f05658fc399,0xaeefb6e1659bc2dd,0xff839d56573955f0,0xb59a49248d581408,0x2d249235220dac14,0x597ac0b1182d020b,0x40b1188c470311ca,0x82d125a058adb6e,0xbf9ec56ab1595be2,0xb2c9f97d31585bfb,0x6dc9b91c892f629e,0x345688ad1c58f82f,0x12d125e25c0e0689,0x2c864b79b6dd7f3d,0xbcdadf2b5ca9ff59,0x62ef30b5cb0f2c1c,0x56331595fe332dc0,0xc66732bdc6673618,0xcc965778cc56c37d,0xb2f06fb39becae7c,0x1bafe33858acadf1,0x5a6f9656b8ace6c3,0x159cdd7f1594e06c,0x381d2e06c381e4ce,0x6c361d2567958e9b,0x2dd2cb6a32afcb6c,0x32d956e5b91b2d46,0xcb2abcaa765b54e5,0x4fa6d46d73a6ca97,0x4db0e96c3721ca8f] := by decide +kernel
theorem a36 : Q 288 [0x28028000,0x1525450040280020,0x5100a000405440a,0x8151a9dd4d608409,0xa6b61e69ecd559a5,0xe382d666863e33a4,0x1018208208229209,0x2883810410492490,0x5125107020b23304,0x919823324660ec65,0x2594499494466082,0xce6db499ece6f1f9,0xccb9749f4ce65df9,0xce90410400414082,0x181028100822b04,0x1401881349649409,0xcc1251409cf11882,0x824b6c9e192ab25,0xcff24b8f11acc90c,0x5c973fc104104114,0x1149049049041041,0x80aa4dac90490446,0x3304904664838662,0x38188e12a8233265,0x416332588c46482,0xb39b6e93d9cd567,0x32edf97d339861e7,0x3a41041065045045,0x2412466092883811,0x5820c07d26d64822,0xb251045608cc1833,0x84919823324660e1,0x992c47031186c919,0x88c66238188e064a,0x23339b6e93d9cdad,0xf39970fcb2ebce61,0x839ce92e9cb9f399,0xe064375972e4375,0xb0c865b75c4c865b,0x2e3c87837dbadf6c,0xb75b0df6cbc192c8,0x6cbe5970e7375b0c,0xe6eb619cd36eba4e,0x69b81b0e074b81b0,0xe061375a8e467361,0xbaef72375a8d46b6,0x59235028a07225b7,0xa59248820a20a98b,0x47596dca3502c06d,0x30510723c828a98b,0x7f489c81c9905177,0x7d13da2ebfa2ab2c,0x3cacf01acd10bfd6,0x591ab028ac0e4496,0xb2d9248140e49240,0x820a89139039320a,0x2eefa2db47868aac,0xb072b1c06b3442f7] := by decide +kernel
theorem a37 : Q 296 [0x623987e6309986e,0x6309985e13309c27,0x1b6b1c2663307cc1,0x7303e171b3198f36,0x5f798cbd785feff6,0x9b2ebcb1729b6dee,0xab980e5ffc921ae4,0x545345924145dec3,0x1c54c70570561b34,0x664b41b6e367b8db,0x7df1b2fdd0603bd3,0x4820820a20824924,0x8249a0c051041049,0x49049c0fac82883,0x56c822b2410d922,0xb061248cc934919b,0xadb68b3da2dadf45,0x97deeb08bd174a2e,0x9000820800080804,0x1000121048040456,0x8360032a42321e6d,0xe79bf398f9e57c5f,0x386c22771d32490c,0x8a8a68b21920a2e0,0xdab21560ac3668cc,0x96836afe979bd06e,0x6397be5eba0c21ff,0x5d20820828820938,0x9209268301441041,0x449049049c08a230,0x5124115922b060ac,0xc62304564821b950,0x648ac1928ec911c0,0xc93447036ebdb68b,0x3da2dadf45979fcb,0x85d174a2e904104,0x22824124060a040,0x556502882814410,0x419403010406492c,0x80c9409cc1251408,0xc100820a6432082,0x92dd7927b25cff2,0x5564974f8f4c90cb,0xc973fc1040228061,0x208248cc10494503,0x8104004140205020,0x10414c864104125b,0xaf25b64f0c955925,0xcfe2b32432725cff] := by decide +kernel
theorem a38 : Q 304 [0x100,0x1048020200041004,0x808804050540a8,0xd41b44a39b78f79a,0xdfc62fe327f5097e,0x9a5248d492065a8d,0x49240a0721523494,0x6826a8696d234904,0x1354049441350b2b,0x57f29ee56b7d1661,0x7ca12ba2e9969028,0xa64b8805000a0011,0x28a6478815111a,0x3d028000aaa000a0,0x8140141481c2b2c7,0xcd6d9a6439adab9a,0xd6fd4cc1f3433771,0xd29259248140e516,0x49240fb92c4ac0e5,0x316d2c4820e50125,0x10721718fe8b57e8,0x9ed1731d1305e509,0x3d174a348144063b,0x80300024e8f7d4d8,0x82d102a3d1e80000,0x7dc07a0a0d81e829,0x22b6ebdb753a6a7,0xc3a9b70f53303ea6,0x123b8e9041041198,0x2093892092683014,0x41041449049049c0,0x8a230512411588c1,0x15821b15a0c911c0,0xc93447036ebdb68b,0x3da2dadf4598afcb,0x8fd174a2e949205,0xa8a240e20a41b4a2,0x8902814a281b2d88,0xd02c10da0d88d541,0xb11a0d821b15a0c1,0x11c0dbaf6afdc6da,0xbb8dcc77198dee33,0x13f9611bb8e9db63,0x19f18bf8261b05a2,0xf234e2de8ded1bd1,0xb36a68d4d18ded18,0x6f14d178bdf46370,0xbfd86cc7a368b315,0xdc66278af97eb463,0x61b6a9d174a2df07] := by decide +kernel
theorem a39 : Q 312 [0x5,0x280a80a84851440,0x281440a881502a35,0xa696c0000400a00,0x4021038d6ebcda4,0xd3d9aabd5666852f,0x2d2040e80e80e848,0x51a80200a8168028,0x2ac85063b800140,0x840a3ab75fa9ef5a,0x5b87727f5e9ea147,0xcb48d40005100012,0x15102a000081efa,0x9b0002a0b440a8f4,0x1951a08408ac66db,0xa9f0ea6aba9d3537,0x95ea61438ce91001,0x90015010082000,0x2020921020220824,0x1d8540a8d10080a4,0x9b9b78f79adfd08,0xbe32fcd09fe9a76d,0xa1c65fe0986c168b,0xc892f0ef43b46f46,0xcda9a3534497877a,0x378c7086f46d178b,0xe74497ca2cbcfd1b,0x46365315f2fd68c6,0xc36d53a2e268b618,0x9041040150809210,0x400540c7710486b,0x104865b814414caf,0x595a1b329c080880,0x40520766ebf1ef53,0x9adfc6239a13bd34,0x8921104102a22344,0x1201000101000020,0x40440202903b375,0xf9b7b879adfc61f9,0xa137d34c8616c5e2,0xb214643248a8a6c9,0x5176561ac660b36,0x5e796b7f96c3f93d,0x98ce61be2c267a69] := by decide +kernel
theorem a40 : Q 320 [0x69a3e,0x69a6ea6ea692e972,0x9b2a0db6f34dd75d,0x4d9759496696c368,0x337534866ca834d9,0xa2e68ec860b19b59,0xe9b343e539bccbbf,0x2d7e541bcc871351,0xb5cfa96c0a050281,0x42a050a882a340a2,0x140a058130a8164,0x2151052da350a696,0xc0000400a0004021,0x3912d5cd6ebcd34,0x1cd3d9aabd566686,0xaf2d228a28a67faa,0xa96d514cf734d33b,0xc515555514d57d32,0x5c554594595d35d6,0xf379969e67399bf7,0xb3db70eabbdacef6,0x1a7c4e9028805015,0x151100280220a80,0x28540a15112140a0,0x402103912d1cd6,0xebcd3d9ae7f9aabd,0x5666868f2b9fe242,0xd8120000a1082402,0xa10000a10000,0xa1010020919bafd0,0x33e333f447f9566a,0xcce6e7f814000510,0x10005100a00080,0x145323c010101510,0x2a0546a341081c2b,0x2cfcd6d9bc335566,0x99ae0b599a19fb8e,0x934f669a6ea6ea69,0x99f29b2decd1dded,0xb6734dd747aea130,0x99b2ea696c775332,0x1cdd4d219b2decdd,0x190c1633bd9a1397,0x73b9d966fa84c26,0x33bdeb139249059a,0x4920a2e447722a63,0xfc19c14762e05e4c,0x62e2db78b3db70e,0xab61998f8b59cee9] := by decide +kernel
theorem a41 : Q 328 [0x863,0x9248a8a6c81390d7,0x15833920a2eb4670,0xd97929bc9f8b5594,0xcf65359e2c2bfa69,0x28aa30280005401,0x55110100a05102a0,0x590a3410580da600,0x51100280288486,0x42c0e3996fe6b57e,0x69a8e69ecd55eab3,0x3436f7db9ff0cf79,0x24829ae6924828ec,0x51de159a7f20a2e1,0x6d32be10e10d541c,0xce69b9a5e833db7,0xeab41acfd748a28,0xa2aa2aa29ba8a2aa,0xeaa29a8b4d515514,0xd16d329c519da837,0x6de674a0cf6dc3aa,0xd06b3c9856f2409c,0x91514d9204e4145c,0x6c2dc2d8bc564b25,0x868cc964b6c3c974,0xa0d564b59a0c2afa,0x6992491514d92482,0x8bbd8638ac845715,0x83b961a332592db6,0x4b3dc6dadf25b96e,0x830a9e9a42a00740,0x54015541d0150150,0x554015551a04d0a,0x8002a15241211288,0xcb6f40eba9ef5a7,0x55582d67a86cfa9a,0x3e43a40a2a8c4028,0xa000008801440a88,0x1502a342a0054054,0x2005000201081c89,0x6ce6b6cd349cd6d5,0xcd55eab33435f969] := by decide +kernel
theorem a42 : Q 336 [0x71f9c6e63099c5e,0x63099c4e13387c26,0x70b84cc6707b54e7,0x39bfe6fb98cdef3,0x19b7e634db54e6f3,0x9adf4cacddf375d1,0x4514456337d8cc06,0x880ca6884d146537,0x3c068b01a2039da2,0xcb159b8e8becdbf4,0x51319b4e73e5952e,0x2ba6562b36de572b,0x7dbedf73b7dd2e48,0x6381392416690daf,0x81392415c7b43198,0xdae7863f4c74b6b9,0xe18e18e18fd31c44,0xc66d38bea6c36633,0x1a2d166cf9b2e1b0,0x586cd8f0584c366c,0x382f2703058ad860,0xb2d9afe0bc1c4c16,0xcb0dc8df6cbc1bef,0x71305ccc366bb86,0xcc61b6186cc78335,0xbc362ba4366381b0,0xe074b15d2e06c391,0x951f03ddc0e26030,0x19ace7381a4d2603,0x4980d26d6780c264,0x345a4df69301a4c0,0x6936b3c06cb81b0d,0x16fb357d16fb45a4,0xe768b31c0e06c381,0xeedacf81b0e76d73,0xa4e96d67a4964a24,0xa592490281ca258,0x9581ca6852c4820e,0x530ec12510721413,0x50a8b6d13da2d6fa,0x26abca167f2e9469,0x451451358ac66fb4,0x4066aba21301f28c,0x289ad195c6037180,0xe168c6c07ca3c8ad,0x179bed1353c070b4,0x4c66b01b4f1673e5,0xface69b463603e45,0x6537d94bf2ccdf79,0x37dcec07c94c069b,0x4da4964920503945,0x924902083944b039,0x4c91203041ca0223,0x218394245648ad16,0xafd179bd1731d135,0x3c56163a2e945b8f] := by decide +kernel
theorem a43 : Q 344 [0x10f1f519e2f1470,0xf0f92487838b3487,0x7fc098b235597a76,0xab2e48cb318aae55,0x97197176707c373e,0xaeb2d96557bee66,0xcb7dba28a28a28aa,0x8aacec5099a28a28,0xa2bb432d9ae8b231,0x7d6a9c55696298c0,0x62ab6c8d54d8b239,0x19def8389c8d2769,0xad67db235686aa8d,0x53bbd57557557554,0xdeaaaecee75426e9,0x8d56580e76a84dd5,0x5d55da196f555d65,0xaed76723aa8b71ba,0xeb2df7336580dd65,0xe3b7f6db1b91c8b5,0x9f8ed7db63754597,0x23c73fe7d9bff807,0x919de319a0b2a9f0,0x713bde3b3e76d93a,0x4c168b59e0b91cec,0xec754ebf5426aaae,0xe755755d71d6ebb3,0xabd509ba635596ed,0x2d509aecea755d55,0x96eaa8b2e46eb2d7,0x6bb37dd5473aeb2c,0x17336580dd3a7ce9,0x73184cc613a584ce,0x8f099d0e1331b2e4,0x6cb39fd96d539bde,0x63371cc69ba5b5ce,0xc36a5e56c3a5c90c,0x7027204e41669197,0x272482aef2efd31,0xb54e73bc31a2737c,0x31c3198fd31c4618,0xc5f5361b3198d17e,0x9cce72ffb684fdb7,0xd395ed09fa727da1,0x37ddabbb7d5dfad5,0x3aece47f696bb65b,0xed77eb54fefa6331,0xbefdf537eb54fea6,0xfd6a9f071391becd,0x5ff5aa77dcedf6c3] := by decide +kernel
theorem a44 : Q 352 [0x8133e3cf878,0x1381331b5cf026e8,0x4e96d73c09a33b81,0x39204c2720b34907,0x720aaed027027684,0xc26717c460ae96c1,0x613099cdd87bfc92,0x4cc62cd249218e1,0xeee2bb9d86390c70,0xc6636b9fd31c15c1,0x6d51d2cabf0da8cd,0x8715376a8e96d738,0x6d467b79ecf03b64,0x2e28e18e04c5a5c0,0x9e9dc09c9240998c,0x59a04e490f07155c,0xac09cb427067052d,0xba5b0596f2693745,0x14514515d0984cd7,0x451451557559d8ac,0xb35d16962fa72b8a,0xa9c9e298df62ab6d,0x2d54d8b4b81eee96,0x93b4d6b3eda5edb6,0xc6ea884ca7b6c6ea,0x8ea8b59f9978e8fc,0xfb387f00f2253c63,0x3416c315b0e77987,0x3b6b9d260b45acf0,0x5d2e04cf5f3d5e04,0xe18e04e18e04dda5,0xc09c3d3e431c9026,0xec442653924155d8,0xeb78139684e23057,0x4b60b2dcac06ec3d,0x1e492970f3f9059a,0x4098ee415dcbb3a9,0xe1d0f17670bc4643,0x1c658b4b7597a778,0xf3716d2adcd7fa65,0x643b604c26797c09,0xc920ee4166902663,0x6b9e04dd09c8cf27,0x81346770270263b9,0x5572b0272d09c46,0xae96c161309a2dd] := by decide +kernel
theorem a45 : Q 360 [0x1b6c84be423f04c3,0x60b4582d1b1e2ded,0x9087c83f9afb45c6,0x8d8f20ef906fc630,0xda0cf91b1e4da2d0,0x5f71a0ae2bc1a09e,0x1ba4fffa5176345c,0x4fe0820820a20a20,0x824824a20e251070,0x2082882882092492,0x88389441c0a28a08,0xe0a20a20b28820e4,0x5fdf65f64a2c1c89,0x8c9b59cc10da3482,0x1b4503f6516ca2d9,0x21b2434965925144,0x8140e51659251648,0x1041ca2d90375836,0xc3589c8b61acb298,0xc6b2c4e40e45fdf2,0x5160b8c1b58ad7b9,0x364b8c97180c0681,0x79ce06934980d269,0xb0184d260321a2d2,0x6fb4980e16934d80,0xd969301c0d868b7d,0xa04e8b7db0d16637,0xda2e070361c0d370,0x361c0f774b49ced2,0x74b49d2e97b6d901,0xfcf30d82c860b462,0x79017db48f32cd05,0xa32a313d33c807e3,0x186d007c8b3fff23,0x4e4d86e26c36b9c8,0x74b19c8e070321c4,0xc87138ea79f4f0f9,0xf90f7f82cd0f4f87,0xa3c90f0f1553bbf1,0xdbeaca5c3fdc267f,0x7c31c3f9cfdf3f5c,0x59daa7e7d0db27cd,0x67e3f1cfbf3ede1d,0x3f0e6738fe230574,0xacf367e99580dd87,0xd7c09c31c518b4b8,0xa3d3b8138ea79f4f,0x2482cd24905572b0,0xe97872f9c6f1182b,0xa5639b2f4cac06ec,0x3e7e40984e416686,0x39252e1f2f20aee7,0x618e7a6388c86386,0x314e4f863c538631,0x6d4d86cc663359ed] := by decide +kernel
theorem a46 : Q 368 [0x12c70b724921,0x4ed7653658e16e4c,0xef62a8dd85cb1374,0xb710df92672662a3,0xbc6c96c2e38d077,0x92ea0b01c2d24965,0x9659205039449659,0x65920410728b6433,0xd6589c81c8d8d425,0x160b8d60db0d6251,0x60b8d4c9b06d62b5,0xeea497192e3db6c6,0x3c130d82d160b476,0xd8c79966a1ae8b8d,0x1c1b42df214e8b41,0xbf22823e4d86d0b7,0x31b5cf9868b61b8e,0x979366315f2cadf0,0xdd2807a2d1692db7,0x6b24a2890281ca2d,0xa26b24a2c9020839,0x42710e26b0391b1a,0xd90cf591390394c9,0xb25160b8c1b58ad7,0xb9364b8c971c90c7,0xa36b9e04e49059a4,0x8584d0c781392415,0xc7b7a63a5b5cf0c6,0x898ce6f8639e98e2,0x26386317d4d86cc6,0x6345a2f6db217f82,0x61b05a2c168d8f16,0xf6cc3ccb35f68b8d,0x1b1e85e42df18d16,0x833e46c79368b61b,0x8e962b81b0c36c36,0x1bd3e8b61a2f2692,0xcb25945120503945,0x964944bb481041ca,0x2d986a6319391685,0x7ac0e46c6a64dad9,0xa75160d9390394c,0x9b25160fa0dac56b,0xdc9b25c64b8c9249,0x24164a13e4da23c5,0x945920b6516482d9,0x45924324925164ae,0xd9c5934971b2892e,0x365164b8c94593ed,0xad16493836ca2c97,0x1b28b7da04e4b8fd,0x6a9d945bed8648cd,0x1713118ac4783118,0xac478311e0d173b6,0x5168bb1b28b45fad,0x94590e26ca2d16c3] := by decide +kernel
theorem a47 : Q 376 [0x242,0xe28e18e04dda5c09,0xa2139dc9248ec442,0x70272482abb14e04,0xe5a1388c15d2d82c,0xb6f301ba916f4928,0xa20586c140ea9549,0x44ea48d48b383883,0xaab506d441b4836b,0x6e26230da043695,0x11c0c476822339c0,0xcaf75e86e9045623,0x398cef6bd0da2be2,0x38188d26b6455d65,0x965b229e83681649,0xd02d64b2594c134,0x8160a07228349459,0x20410728b28b2272,0x728480c1741c466,0xadc80b932932ac92,0x59651448140e516c,0xa6449d2ed2041072,0x990df59459139039,0x45318d6d0b46a7d8,0x28832839189a9914,0x724860da088caef5,0x4ea491992335b227,0xeb249651448140e5,0x16cc35304d60dc4d,0x62722d137581c8c4,0xd4c5b5b289548104,0x1ca2ca2c89c81ca1,0x28b05d07119ab716,0xc97192e39248897c,0x9c82cd2224f2461,0x8aee6a9f4ce18e18,0xe30e22d08788c863,0x8c315376d2f4cd96,0x2dac30ddee4643b5,0x5447d4688baaa355,0x10f55dceaaeabae7,0xfbd76883aa137696,0xab2d165ced76abaa,0xbaaa2cb5596eb2d7,0x6bb41fd5473aeb2d,0xf7336580dd487fba,0xd0f75921de925144,0x8e60a04d42a439d6,0x5036c34ae6583836,0x6504d46269105c2d,0x25036c34aa0d86c1,0x64135221b85a435d,0x44fb58bed036342e,0x2fbc5d0717dbecae,0x74fb7dc2f17de203] := by decide +kernel
theorem a48 : Q 384 [0x82082802,0xa40104100838b24,0x828934022a18ac49,0x6d927b25b1f25eff,0x2502f1186fe4acc9,0xb1820820ea0838b2,0x48249a08a0820824,0xb24821b270228208,0x8c560922b0602c90,0x7515a0f1c5d789b8,0xbac915922b94b6d7,0xbb6d167b45b63e8b,0x409f061bba2ec68b,0xb1ad964a6461d448,0xb7a050394cffbac9,0x44ae443d243bc106,0x50723635165b235e,0xa644bd6d0b46a0db,0xefd60a209b2ccc1c,0x8c4d4c8d3aca2c89,0xc81ca120305d0712,0xc3d53a9265265596,0x53233ea651a0dac0,0x90d60723135316d6,0xc928a240a0728928,0x95481041ca2ca2c8,0x9c81ca120305d071,0x2c1d53a926526559,0x2d94c8bfa890281c,0xa64da4b2ca275204,0x10728b28b2272072,0x8a631a98c6836836,0xa2d06c1c8a0d4c9,0xb2502f06d04462b5,0xee4d93632486b646,0x5d65b231ea609ac1,0xb61ac4e21c4d6072,0x3135316d25b28a24,0xa07289651648104,0x1ca2ca2cb1381684,0xba072849cc1741c4,0x66adc5b245648ad6,0x4b25b34d20d8281c,0x8bcd44944eacb240,0x820e51651659644e,0x40e50921836a0da0,0xd822b0466a62d822,0x315af75248cc919c,0x461e445fe499315d,0xd93c5b92225f1177,0x905773b0c70c710b,0xf884fa11f1190c71,0x862a6eda5e2d84c5,0xb4aff0dd280f90ed] := by decide +kernel
theorem a49 : Q 392 [0x4890b,0x8820020100404890,0x78808ad06c012009,0x2005224579b792,0x7dc3cd8fe41fd16,0x1dbb8ec605151ff1,0xa0014002200515,0x1f7102a223410d80,0x150055502001432c,0xa270aca66b6cd47b,0xcd77fcd6c7df6707,0x9a2ffa2ec6855123,0xce9205a44820ad50,0x6d456a0d92aa0da0,0xda481041d724486d,0x21b44922b6bddb6,0xe3b1b8df7771b63e,0xe3381d161d7b8ec6,0x10010401010002,0x8024241040506c4,0x54b62022b41b4230,0x5e6de3de6b7f20df,0x91df0d873ee3b1c9,0x21ae454534588ebc,0x9051706e42d8ac36,0x690c96836dd8cf68,0x36b7d06737bd068e,0x7faec60820823304,0x1c5924124d045041,0x412592410d93811,0x4104462b0410d8ad,0x1c7c7175e26e2eb6,0xbddb68b3da2db1f4,0x5a0bf830e5d17634,0x5d8d24816a28962c,0x82925106d2059052,0xda88368461b4086,0xc568e3e38badaf76,0xdb8cf6e36c7dc68d,0xfb8d057c1871ee3b,0x1edb726e47224bdb,0x1a2b44568e2982f1,0xc979125e75bade6,0xdb75fcf6f36b7d04,0xf379fd68dbbcc5f7] := by decide +kernel
theorem a50 : Q 400 [0x85512,0x47e9289120828541,0xb515a8364aa83692,0x408209a922436810,0xda24915b5eedb71b,0xdcee37d9dc6d8fb8,0xce474587eee3b189,0x410401508080080,0xa923ce2090d6209,0x123702882a45eb2b,0x4369138020052276,0x6bdf1ef58f363f8e,0x3f343efb1d8c4104,0x102a223441201000,0x1000001200400a44,0xecd7be6dee1e6c7f,0x1c6e687cf63b1c35,0xc91535c924545345,0x9051702c660b3407,0xce2db1fc5b61efe7,0x9ed09738bf161efb,0xf9efe78804104802,0xa800008200900209,0xb620050542a8d50,0x34c9b9b0fc7bcd8f,0xe423f243fa87af63,0xb1a491a92408b6a4,0x9240820e42a48d44,0x8209aa02ca209a95,0x95b729ee56c7d167,0x13ca1e7a2ec72d8c,0x4004104000404820,0x120d8804551d702,0x80502ac8360a44e,0xcdbdc3cd8feb1e38,0x5cd0f1dc76300080,0x820080804802a90,0x20820050142ab20,0xda64dcdbc7bcd8fe,0x421f58f50efdc763] := by decide +kernel
theorem a51 : Q 408 [0x1,0x27749bca64b499c9,0x79325bcc9692f92d,0x870b9dc2e764b495,0xca7eb473ca6f36f5,0xdae761eed8710fb5,0xcf936a5d072486b9,0x1514d1649051706e,0x454b70565b82b0d9,0xa4325a0db7633da0,0xdb1f42bce77418c1,0xfebb180000040100,0x48090180142,0x2a0148460bcdbc7b,0xcabc853e493c3630,0x3b8fa60820805901,0x412420523f4814,0x4104115820822b24,0x124e60915021b44e,0x4086c100140a44a2,0x496bdc970fc9b192,0xd8f92733b220f92f,0x7393630410416410,0x4aa0188934030104,0x80490200281489,0x4492d7b92db27864,0xb63e49cbec882e4b,0xdce4d8c104020920,0x2008212408208ac1,0x140a659449a811,0x9a24d40ea994c92d,0x8792e1f92d8f9284,0xf92923e220792f73,0x936300014001022a,0xa00000140a81002a,0x11a20a5b46884828,0xd0aa651469268acb,0x7ab6f53dead8fa2c,0xe57d4407d6c68bb1,0xa492a9240822a492,0x40820e42a48d449a,0x8904135405944135,0x2b2b6e53dcaab459,0xc9f287fe8b59cb63] := by decide +kernel
theorem a52 : Q 416 [0x6db6,0xc1b05a2c168a0f16,0xf6d8d4abd171a363,0xd0bd8c694b86d27f,0xc927a2d1dfc8d8d2,0xa745b8d14194c57c,0xb2c9d14186d8694f,0xb52e8b61a2f27249,0x22a29a2c920a2e36,0x454b70565b92ea68,0xc96836dc4ec6835,0x5c4d0c741885f135,0x9802000001010010,0x120600506c400a,0x42305e6de79bf44c,0xf90cfc94b86c4277,0x1bf3e24100802a10,0x100100152444121a,0xc41234c0a20a947a,0xcad0df2003002913,0xb35ef8f7ac79578e,0x9f3527701acc4104,0x102a223441200000,0x2a00000240030029,0x13b35ef9b7b87957,0x8e973526f01acc40,0x201200aa00002080,0x2400820300282a15,0x46a95326e6c3f1ef,0x2af217f9287d5267,0x49acc40008200020,0x2410002a40031547,0x5c0820140ab20d82,0x913b36f70f2af58f,0x1d0e6a4bee359800,0x20802000020802,0x42406005022b41b4,0x2305e6de3de55e42,0xdf24fe1b495dc7d3] := by decide +kernel
theorem a53 : Q 424 [0x93760480400508,0x4120100005080800,0xa164001424003012,0xb35ef9edfc967e77,0xff2ace6783a2b302,0x8000a20004400144,0x285401420400288,0x48aaa3ee02a20155,0x2d8151a086f10513,0xa52cfcd6d9bc3355,0x66a5ae8739dfe68c,0x3e43599a7b34d375,0x375352cf94d96766,0xbc5f3b78bcd3756a,0x9c07ac8c266ca033,0x4b63b4adcdd6766b,0xed1ef3659d9a9bc1,0x90d273b36f72a4e7,0x73b2cdf5bdc8d273,0xbd62724922a29a2c,0x920a2e36191569c1,0x5bce2a5b92ea680d,0xe6d7bb6e267bf5aa,0xe2677bced2c789ac,0xd28a54b54480c105,0xa92bf491a4a3520,0x5a581070390a9128,0xa0523f409a892519,0x5af795c3f96c6df3,0xb63f29dde03113e5,0x787d257e9205a154,0x4890415920da8836,0x9020826a41b4486c,0x6f34086d456a0d9,0x2aa0d821b1596d1a,0x86d1248adaf76db,0x8f86e36c7dc76371,0x9dce8b111dc6f0f8,0x103000000002a044,0x800000000050c82a,0xd6597a6da4add3bf,0xe95690d74957a185,0xdba759a4924b2c90,0x281ca2492cb24082,0xe516cb2c4e40e46,0xc64820e4506b06d2,0x7f5894582e306d62,0xb072f758c97192e3] := by decide +kernel
theorem a54 : Q 432 [0x104,0x10410481502a341a,0x2082082090a61502,0xa351a00002400801,0x801489d9af7c993e,0x3de55e447cd11be5,0x59c92484b54534d9,0x24145c6c8abce0ad,0x21792ea680de698f,0xa62f133db7ceab89,0xa22f3b119e26b310,0x410082001840400a,0x340820803a90a008,0x18014894735ef8f,0x7ac79c9fc88780c4,0x5f97a62000410001,0x20820800480820,0x80c15a41e0410454,0xb62022b41b052245,0x79b7b87957930fc8,0x83a2c45771acf1ef,0x6db3cd260321ca8c,0x4f3fdf137fdf6d13,0x6a9f1a03465d3391,0xec939de45a40f918,0x9e4d90c67af71349,0xa4e76939dc4e921c,0x4c8713028140a050,0xa8142a20a8d02880,0x5028161ac2a2d853,0xa882eed1a0e3790,0x1020014122864,0x144e44b5735af735,0x30734f66aad0ff3c,0x7cd18dc06b314514,0x54bfd521a5eea8a9,0x779a892c51554551,0x4d46062aaf314e68,0xff8aeb94d01bcde6,0x5a7a5ce96fcecf6d,0xf3aad0f73c5e7631,0x7ced6605100a02a0,0x2a22005004409a00,0xa1516854440e000a,0x914320a27225a39,0xad7b9a7b36c66aad,0xef3c3cd189c06b3] := by decide +kernel
theorem a55 : Q 440 [0x515e62,0x145000004400a20,0x5440a8151a09a005,0x405420400282450c,0x8289c896ce6b6cd4,0xd3cd77fcd55a2ce7,0xbb9a31f80d666a68,0xe69a6ea6ea692e97,0x29b2a0db6f34dd40,0x7a9b280e5899a5b0,0xd9baa0cd75a0cd95,0x74b4cfcd4dc0c86,0x2b4cdd36997ca937,0x9e4cb5f9506f349e,0x4d46d4beaa310012,0x802a100240242d8,0x8201125401003001,0x152341489d9af7,0xd63cabd63c7a39a2,0x4f8cd66242d88208,0x20815111a2090080,0x5400800090020,0x600522766bdf361,0xfb879578f3f34497,0x95672486b91514d1,0x61ae4828b83722a5,0xb82b2dc1586cd019,0x2d06ddfcecf68355,0xa27e797a0c48f9da,0xce490d722a29a2c9,0x20a2e0dc8a96e0ac,0xb70561b34064b41b,0x6e767b41b63e89b9,0xe4e83121e76e0780,0x2000040400401548,0x10485b100300280,0xa055506b257551a6,0x4dcd87e3de55e44b,0xf58f511fc66b3000,0x40020001208018,0x90090b602a9028,0x49326e6de55eb1e,0x449f58f511dc56b3] := by decide +kernel
theorem a56 : Q 448 [0x9204e48a8a68b,0x21ae4145c6c8a96e,0xacb725d4d0192d0,0x6d87d8ec68355a32,0xe7c3a0c4d7c9acc0,0x1001041004000041,0x48082082080c00,0xa1152d880ca836b1,0x5e6c3f1ef2af231,0xf93770d899ee3e98,0x800804802a96a208,0x480488300555369,0x2a0080400c00a0a8,0x49326e3deb1e55e4,0x61f26cfa898e3359,0x8020004002400120,0x801800900913602a,0x8028049326e3de55,0xe6eff22ff935fd44,0xbf75acc488310480,0x20080820820544,0x46a3401000900200,0x600522766de4dbf7,0xf2af22ee6896f2a,0xcd64b25b25a8281c,0x8bcd249659204107,0x2892cb2c89c81ca1,0x20838541ad56a0ca,0x8cc1c650754e923,0x34ee4d9f64d7f6c1,0x32dea6d2e505a313,0x41edb1a6a32a363c,0x9abedaa50f924748,0x7f2283c9b218cd14,0x194e54996ef2a0f5,0x6190e27aa8c2a000,0x180a802aa890180a,0x81e802aa00aabcd1,0x2880150150ab2a8c,0x494ca2032dbd328e,0xa7bd6c7aaad16f3d,0xff5191f54d1d26b3] := by decide +kernel
theorem a57 : Q 456 [0xa28f4054028,0xa005028001582a00,0x152c150eba9c3854,0x414c68d53359e003,0x6835af7356669ecd,0xb186d5669f9e88a1,0xe240041040004008,0x2080009002006010,0x40a888d101489d9b,0x7b879579effc7d79,0xa27f90d662000082,0x802000104100480,0x104100300282a223,0x56a993736f1ef2af,0x233f937fd44f719a,0xcc40040221040000,0x8010080448500400,0xc00a44ec7bcd7be7,0x53f2af3a9e6ba9f2,0xacc40200a8404000,0x901008044850040,0xc00a44ecd7be835,0xf58f2af1f4e6bebf,0x2acc40048040054a,0x50240242d8820112,0xf40100300802a100,0x522763deb1e55e7b,0xff1f3e689de43598,0x90b6209001000101,0x41040a888d10400,0x90020060052276,0x6de7bff3eef9578f,0x97344e701acc4104,0x1040000808241040,0x2815646882435882,0x140ab2340100300,0x2913b35efa26fd63,0xcabc7c79a26fcab3] := by decide +kernel
theorem a58 : Q 464 [0x6d,0xb6453f04c360b218,0x2d189e2deda27996,0x6bed195189e99e40,0xdf18c36c3c8b4f5f,0x2363c9b21cec674b,0x15c0d861b61c4da9,0x721c4c8713100904,0x150808001003001,0x1520588244f3c0,0xa20a9dbac9d05a70,0xe0a44ecd7be55e3d,0xeb1e3fdcd14bc56b,0x386b9248a8a68b0d,0x72454d70566b920a,0x2e058cc16680f9c5,0xbc9f8b55d8cf68d7,0x9fdf8b149f26b310,0x90403d080100050,0x800b52c20913cf02,0x876d41aca6318801,0x81120bcd7be4f1f1,0xef58f2ac3628fa2b,0x384b92496ba0b764,0x911d20b6ed6b4e0a,0xd23780b01b4f26ed,0xbc2d3bf859edbe75,0x5e4c51785acc4024,0x10014200410081d4,0xa0800752c20913b7,0x2875d41aca66b3c,0x602566bdf275f8,0xf7ac79561b3f9d15,0x98145798140002a0,0xaa8880805028815,0x16c29a341c8f2000,0x51102001442450c,0x82b13912dfcd7b7c,0xd4e9cd3d9aab7d9f,0xbe68c9e0359c4bbe,0x4920a9b9a4931705,0x41ba83d939f90577,0x6b61cd22f84335af,0x77b7d3974e3fd67b,0x6f9d57eb3f5fd6b3] := by decide +kernel
theorem a59 : Q 472 [0x248d46a46a4a280,0xa07288d46a492897,0x60920e42a37561a8,0x698d935f6a17a341,0x365a543614686d1a,0xa326a04d50d8548b,0x36b39a16328b67d,0x52327365134d34d0,0xd82f5319a137d82e,0x534d3757dea63359,0x72a2e53436a139af,0xb4fdcd94d8436633,0x19ac315c0d861b4d,0x98df6c37dd2f5319,0x8df6fb491a8d4925,0x1405039446a35249,0x4581241c854686e7,0x68d64d49ced1a09b,0x2d2a1b0a35237564,0xd409aa1b0a91606d,0x67342c6516ca2d48,0xc9cd945c90c70272,0x482cd242e04e4905,0x71ed0c6636b9e18f,0xd31d2dae786344c6,0x737c31c31cf4c711,0x31c318bea6c36633,0x1a2d16cb2cb20b11,0xe38e0d9b717db20b,0xc5f6c82f101b28b2,0xce38e2fb65778eac,0xa2f195945e20365c,0x76b7db38bed9f593,0x4378bed94447edac,0xa2c462b11e0c462b,0x11e0c4643b717dbe,0xca67c5f7eb54f8be,0xdf6c3c526fb9de22,0xbf7149bee77880df,0x70bc52693c9e2fb7,0xdcecd34d3541f0d8,0x2f5505cd09bec172,0xf26c269babef5503,0xcd501e545cbc9b0b,0xda7fe6ea9fb9a63,0x9693610d98cc66a7,0xae2bc1a7de1b4d98,0xdf69f3bed3dfd4c6,0x637dcedf6f4f8208,0x2082083282892093,0x2826932826820820,0x83282892c9328269,0x32826832820ca0a3,0x8ca0826cb087832a,0x20a24dadd6086e50,0x437298f17de2fb07,0x5941d6531e2fbc5f,0x78a4f149a48d46a4,0x928a0281ca2351a9,0x24a2c0920e42a343,0x6c346a37561a8698,0xd935f6c346a351a8,0xd50d31b26a04d961,0xf522c0dace6858c,0xa2d945a91939b28b] := by decide +kernel
theorem a60 : Q 480 [0x8d354,0x8f46a351a8368168,0xdd586a1a13652681,0x68d48d4902d1aa1a,0x1305026cbca4928b,0x248390a8d48d519,0x35026a8a6581c486,0xad35901b2ea91901,0xb28a35248d46a4a2,0x80a07288d352512e,0xc1241c853543746a,0x46a8c9a813545aa7,0xda9a98d636160ca4,0x80c1d2f285354875,0x22c088cb8f42c648,0x6cdaa46486ca28d3,0x547f46a491a928a0,0x281ca234373b46a3,0x7561a8684d935f6a,0x3ba3413659da86c2,0x8d352512a0920e42,0xa35235464d409aa2,0x91607121a16328b6,0x5d5232036514a37b,0xad46746a517d2491,0xcd450140e5128ae8,0xd50373b4a9acb070,0x6c80c1d2f28d0596,0xd241b0da89505907,0x23437334fb49f6a6,0x2fb40a2d451d4fb0,0x717dbacb52bb8bef,0x17549880f1964924,0x93b81316692482bb,0x8d99c31c8638637d,0xa81f2590c71862da,0xc30da6cc62a6eda5,0xeb7b91a4ed5544f5,0x546aa88eabb9d55d,0x575c135da87ea84d,0xd6598d565bb4b559,0x68b2e76a84d76aba,0xabaaa2cb5596eb2d,0x76bb501d5473aeb2,0xdf7336580dd16116,0x1145145b5d54529c,0xa68a9b1615476e96,0xd5999ac586569bb0,0x8aa1b8aa9b335666,0x2cccd36d15515c70,0xb16d16660bd59603,0xd4d34d34360bd4c6,0x684df60b94d34dd5,0xf7a98cd65ca8b94d,0xd542734c6fb4ffcd,0x94d843663319ac31,0x5c0d861b4d98df6c,0x37dd2f53198df6fb] := by decide +kernel
theorem a61 : Q 488 [0x492351,0xa8d491ab0281350a,0x92351a9235604904,0xd42a351a8d48d581,0x350acbec945a3702,0x2339af4d51b28b65,0x16953546ca2d945a,0x34d46a4a53a51405,0x39436146a4945f5,0x12a6a88e09203074,0xbca151a8d354bf5a,0xa0dbefd6a6b3b58d,0x8583292880e160e9,0x79429aa5ba352354,0x64d409aa29160712,0xe9d0b1901b2ea919,0x1b28a351a8368d5,0x359da86a8c149a34,0x1d2f2a1b0a34d492,0x514050394492512a,0x920e42a35235464,0xd409aa29160712e7,0xd0b1901b2ea91901,0xb28a35234d494501,0x40e50d85246a3525,0x13a0920e42a35235,0x464d409aa20da0da,0x9a98d434c60bed06,0xc1d2f2a1b0a91604,0x467342c64a6f66d5,0x23243651469aa57a,0x351a1b61a351bab0,0xd43426c9a939da34,0x13659da86c29234d,0x49450140e5123525,0x16049072151a8d46,0xa8c9a0b507d026a8,0xa4581c486858c9cd,0x97548c90d945294e,0x9240b0da8a0281ca,0x2492d5293ea2741c,0x41cad41b48368d0d,0xced06d41186d021b,0x514b506c111baed2,0xe5d7b6a81b31a0d9,0xb130456237590e26,0xbd0da92e238188ed,0x5208d262319c9248,0x2bb8d864924ee32c,0x5773b0c7218e18f0,0x6a0bc96431c618b6,0xb0c369b318a9bb69,0x7a98cc693b642e28,0xe18e04e04cc7026e,0xd2e04d109cee04e4,0x9247622138139241,0x55d8a70272d09c46,0xae96c16130980dd] := by decide +kernel
theorem a62 : Q 496 [0x208208cc1,0x80cc592412410410,0x60389649049041c0,0xc118ac124560e208,0x6f1043648ac56a67,0x93736da2cf68b6b5,0xd16a6fe0c54f45d2,0x8ba4104106504504,0x5241246609288381,0x4180fa4b2482732,0x51045608cc182319,0x8248cc124660ec5d,0x7886f175e2eb2511,0x99cdb7833d9cdbef,0x39a7df83535ce632,0xb9cdcff041041198,0x20e2c92092682282,0x82092c92086c9c0,0x8a0822315824821b,0x15a99f8e2ebc762e,0xbb9b6d167b45b63e,0x8b4f9f062a3a2ec6,0x8bb18208208cc107,0x1649141848208208,0x24b248a086c90411,0x58223158248ac184,0x8a038410d922b01b,0xcc1c550d821bc717,0x5b5eedb459ed16d6,0xba2d3dfc18a7e8ba,0x5174a35235241b51,0x635a60a074bca152,0x46a352513a0920e4,0x2a351a8d48d51935,0x26a8836836a6ac3,0x58d89822b2486853,0x6152d581119cd7b6,0xb24366d523243646,0x69248d46a48d5814,0x9a85491a8d491ab,0x24826a151a8d46a,0xc6a98ec9a81365a5,0xa8d0db0d1a8dd58,0x6b1b1365f64a2d0a,0x6c28dcb036b39af4,0xd6516ca2d2a6b28b,0x65169234dc9a3524,0x9450140e511a6ced,0x1a924a2c0920e42b,0x26a4e768d04d9694,0x6a46a8c9a8135436,0x1522c0dace6858ca,0x2d945a91939b28b4,0x9659251448140e51,0x6592516481041ca2,0xda26a631ac1b89ac,0x4e21c4d607236353,0x26d6ca63a8b22720,0x7299364a2c171836,0xb15af726c97192e3] := by decide +kernel
theorem a63 : Q 504 [0x10000800090820,0x8203002836200521,0x182f36f3cdf9b07c,0xa63e53dc362c3b8d,0xf9f0280288050051,0x104000a2202014,0x28881240608cc0,0xb1632923324666b5,0xae6b61e69ecd507c,0x162bf9ade39cdbc7,0x1408020000001,0x444080050051052d,0x9208142a99451a48,0xacd6afcd3d9ad8f9,0xaa0bea2bb9b63c1d,0x8c00050000288800,0xa0204002802884,0x82050aa651589159,0xadb34f66b63e6a81,0xfa8ade6d8d176310,0x4100100802020824,0x84410510115a0d80,0x2400240080148915,0xe6dea770f35af940,0x7458acee3a400051,0x4000400a0402800,0x20401408288050a8,0x82c2480c1c044231,0x99248acd6d9a7b35,0xadf354ef0d8abe6d,0x28ba400050000288,0x8014000014440810,0x50288296c9045605,0x822118cc915922b3,0x5abf34f66b98e6a7,0xfe1b539cda517480,0xa0000511000000,0xa2204080504822b,0x2c116233245648a,0xcd6d9a7b35adf353,0xf70d8aae6d8d1763] := by decide +kernel
theorem a64 : Q 512 [0x20,0x8020000208024240,0x2030010141510195,0x642305e6de3de55e,0x549f2a3e1b165dc7,0xd300000410040000,0x410048482080c00a,0x1152d8808ad06d08,0xc179b78f79579037,0xca8786c0af71f4d2,0x491a8d49205026a1,0x5246a35248124135,0xa91a9635935026c,0xb4a0da356ab1aa8f,0xb2fb25169606d673,0x4d5eb2c826a2834,0xab28b651669a69a1,0xb05ea6bec172f26c,0x269baa2f536545cb,0xc9a5b0d9a83d4d31,0xa9fefb53bcd96954,0x5c366aa1e2be5976,0xf2f21b4dbedf72f2,0x53d476fbc9beda72,0x492441c25aec162b,0x5c92441c858abbc,0xb9218a83c29aed4,0xe782ba5aa75daec5,0x68329aed86bbc98a,0xd06c36a5e20e06c3,0xd8000a208001444,0x100a0014440814,0x4028028848a09018,0x22b02c588cc91592,0x2b35b669ecd791cd,0x50bc3632f9b4a2e9,0x288800000,0x511020414914120,0x8160884633245648,0xacd6d9a7b35566a8,0x4e1b541cdb1a2fa6,0x200000011,0x200a48a000a8848,0x204423199248acd6,0xafcd79bcd6c1cd53,0xfc362c79b4a2df9f] := by decide +kernel
theorem a65 : Q 520 [0x4,0x988086010c2a0869,0x92180203400a8453,0x2056207580eb02e2,0xeb1880f1d42a0358,0xbac06f3c5d7880d5,0x3f54df067be5aaf0,0x6a33e0c677c1d383,0xe980008000000050,0x404010000120000,0x1280049459255cd1,0xed41ee956945f433,0x7a83df1e98000000,0x8000000000eb0,0x2002802800502204,0x9400248af12536d7,0xd2ad2a5e9457433,0x3aa446b347b492cb,0x24eb5aa34140e0d0,0xb8389a4b46a9d4aa,0x44b540307156c48b,0x5960d2c1a3447834,0xe0d0a234988c660,0x86c868342e856a93,0x4478349ced0b047,0x8311a4c10da4e769,0x5d62623c1a218104,0x208150808208208,0x24298140a8d46800,0x90020060052276,0xb9eb1e3de55e513c,0xd16be55981040208,0x61010082082028,0xd02082016a428020,0x60052251d73c7bd,0x4e727f288e03169e,0x5e98800104000400,0x82082001200400c0,0x20820a2022b41b05,0x224579b7b87957ac,0x7943f458b3ee359a,0x492351a923560502,0x6a15246a35246ac0,0x9209a8546a34d41a,0x351a8d58d53dd935,0x26cacbec945826c,0xbca37036b39826af,0x4d51b28b651609a8,0xa0d2a6a8d945b28b] := by decide +kernel
theorem a66 : Q 528 [0xeb00,0x800a00028,0x1102040000000094,0x24a2c929b6956f,0x4daba55a527d0d0e,0xa9c5669567492cb2,0x40bb56a8d05021b0,0xda4b29525aa01838,0x826ab506d641b483,0x68d1186d021bf555,0xf4288d262319821b,0x15aaaeb50d822339,0xa4cbbf04362b11c0,0xc469304362b61a57,0x55188e07eb0d2a00,0x288200051100281,0xa0014440814402,0x8028848a09018380,0xb16233245648acd6,0xefcd3d9aab3547f0,0xd8b9e6d28be98000,0xa20800144400100a,0x14440814402802,0x8848a09018380b16,0x233245648acd6d9a,0x7b35ad7354770d8b,0x8e6d28b825c0a201,0x40d4011002805600,0x501d022428000228,0x224a928db99a7b3,0x6935c9f945bf3699,0x7a60500082000200,0xa20140012005020,0x228ade604028540a,0xa2b0112f4946b6c,0xde19aab3554f718b,0x6e6d2e3599a7b34d,0x34672ea6bcc872cb,0xc9b0c4ff669bacba,0xa0cd965366723199,0xba9a8b9d9b2c4cd8,0x4866c4c8633bd8ce,0xf723498cf59dc4c8,0x6d321b4c00008040,0xa802a00000502,0x2802d005022241,0x3400000002500092,0x8b24ab9a551d1ed2,0xad28de867f54e3d3] := by decide +kernel
theorem a67 : Q 536 [0x800104,0x4008208000900,0x300820140ab2c0,0x44852566dee1e55e,0xa74acda466b30280,0x410002888014014,0x4028028848a04028,0x51102480c1c058,0xb194919923335e4f,0x355669ecd52fc162,0xf79b49cfa6001408,0x20005110005100a0,0x144408144028028,0x848a09018380b162,0x3326526535b0f369,0x35566a95e1b179cd,0xa487d3000a041000,0x2200080500040814,0x4005021228100a15,0x1058490183808b11,0x99249ad879a7b355,0x66aafe1b177cda48,0x7d346a46a591aad0,0xd2b51ab2a5b05026,0xea92c8d491ab0248,0x26a151ab23523566,0x4d409a85652648cc,0x1365e51b81119cc1,0xdaf5921b24304d4,0x506953546c90d7a2,0x100900550000104,0x1200410400c00a0,0xa8551ab54c9b9b0f,0xc7bcabc8a7e55df5,0x2fc66b3dcedceda,0x8669a13a1a20b479,0x6b3f6d8d351451e7,0x43b6b807ce479d09,0xa6aaee88ccbc744a,0x7a1498ce5e4d7876,0x3699a6b000d4000,0x1e2000007580c8,0x32802590180,0x4e2ca3daa52ad294,0xe868f4ab3aa447d3] := by decide +kernel
theorem a68 : Q 544 [0x9240b5144b16414,0x928a240b20a51441,0xb4230da0436810d8,0xad627c7175b75edb,0x719edc6df7b8d61f,0x71abff831b1dc74e,0xdb2c2f960fc130d8,0x2d160b469c5bdb46,0xf46cda9a3534637b,0x47a378c61b8de45e,0x4637b468b581dc6a,0xff8af07eb0db54f1,0xb77bd174a2df0757,0xdd5ef3184d5e7318,0x4d5df09abae138d8,0x4cc6ae7ab8eadfc2,0xe366376fcc6adb98,0xe17fb31a6d4d746d,0xdb6f755dd5756bd5,0xa704104119820e2c,0x920926822820820a,0x24b24824e0450456,0x88c56092092086c,0x56a67e38baf1d8ba,0xee6db459ed16df7a,0x2d59fc18d7e8ba51,0x74b2ce38a4f18ccc,0x406ce2ce2cdad9c6,0x3331651c59c59398,0x8e06238238188f11,0x1e203c5d6296f101,0xe2ebc63c4678baf1,0x5e2ebc7175bad58,0x7b9b6f067be5b5bf,0x83565f0635be0e9c,0x1d208208233041c5,0x9245061208208209,0x2c92283090411582,0x23158248a0c24560,0x92280e1043648ac0,0x6f30715436086f1c,0x5d6dd7b6d167b45b,0x5be8b563f06357a2,0xe945d28a32cad301,0x90c06880d115a203,0x4406880d1818cc06,0x33018ad4cf01bad5,0x87b9b6e767bf5c34,0xe353cae774cee902,0x80400202002002a,0x5808208051121400,0x1800890a4ad73c7,0xbd4e55e959b4cab3] := by decide +kernel
theorem a69 : Q 552 [0x400,0x41200aa000020802,0x201048631002014,0x150aa353ad128e6d,0xe3de6fbf2c1f965f,0xd46f7a6949235248,0x115d49248140e42a,0x35235128135434b6,0x48209aa024a209a8,0x595abf94f72b7de8,0xb577e51bbd174cb4,0x8145595c40280050,0x880145593c40a8,0x88d1e80150055500,0x280282432ca071cc,0xa66b6cd591cd6d5c,0xd6fbea6ae79a393b,0xedcff492c9240a07,0x28924903ee592c89,0x40e509041ca024a2,0xe42e58fd16da27b,0x45bef455c7946e74,0x5d28d205102c6e00,0x580025a8f441688,0x151e800000fb87a0,0xa0140a408adbaf6,0xdd4e9a9f0ea6df7d,0x4d5bfa98dbee3a64,0x92191514d921920a,0x2ef55908ae16d586,0x31586cd1992d06db,0x8d9ee36d6fc6d62f,0x41800f4d20820823,0x304164924124d045,0x410412492412703,0xe822b05915820c15,0x92086c9158319246,0x6c9a48cdd6db459e,0xd16df7a2d5b7758d,0xae8ba51748208208,0xcc10716490493411,0x4104105125924127,0x22822b04462b049,0x491583010d8ad62,0x7c7175e26e2eb6eb,0xdb68b3da2dbef45a,0xc0f831b3d174a2e9] := by decide +kernel
theorem a70 : Q 560 [0x36d,0x897b1b91c8f38279,0x697db1ae345c68f3,0x827b42530de29a25,0x3799a1b41a9ce8e7,0xa22b41f8dbf7479e,0x797cb15a0d374e1d,0x9cde69b715cd4d80,0xa2080008002014,0x10205100a00815,0x1052d9203070822c,0x4664922b35b669ec,0xd6b7cd5a3c363979,0xb4a2e9592ca2c894,0x928a240a0728a2c9,0x281ca120304660e,0x203070a48cc919a2,0xd6fa3113a2e1fa2b,0x438cc71f39b78e8b,0x78e9259289029249,0x2050394592c89448,0x209288392a09a48a,0xd16da27b45bef456,0x7f94717c1d28d28a,0x28a2b438ac66fb19,0x80d67f442603e518,0x514657180dc60385,0xa31b01f28c6c570b,0x45f6880e168c273c,0x1face69b51a31b15,0x94d36fb567df6ac7,0xbee76fb78dc069b4,0xd890410401508080,0x800a82c6e2090d6,0x209167702882acde,0xb2b436b338804008,0x520766ebf1ef539,0xbefcafb9a387d348,0x8208205444688240,0x2000200000202010,0x201481d9bafcdbd,0xc3cdf7e57bcd1c1e,0x9a61ae435c54d706,0x72491514d164145c,0xb1982cd979c5b7d,0xf8b6c3dbc73dac2e,0xaf3e2c6ff6f1dbc7] := by decide +kernel
theorem a71 : Q 568 [0x82080401000410,0x4003a90820800028,0x5452dacb0142a90a,0x6ac7f8e39b78f79a,0xd7cb5be1d9c374e0,0xe9020140a1500440,0xa00141580140b40,0xa22580000892c6e4,0x926dccd3d9b49ae4,0xf8ebf2b36901d205,0x100a00004100a000,0x22020141456000a2,0xa40448164926b53e,0x6b61e6b78e6b78e3,0xabc4ae6b78e736f1,0xc0a0082080008002,0x8805000484004100,0xa1502828ac044bd2,0x4935b66f0cd6a7cd,0xa5c72b36971d2945,0x9646a0502a2c92c4,0xacb2c902c1070394,0x48940828f382a128,0x928dcd170fd1a516,0xb5c74f71fc074a34,0xaca2c922528a2c92,0x502a28b12aac902,0x81d8104160a848cc,0x945ad745b0f45bc7,0x45bc71d1e0af39b7,0x8e8b78e200200040,0x100009004a0122d5,0xe048f3016a748360,0x2a2a3ae92b805525,0x7436bb5e6dee1ea7,0xe7f9697a6971d32,0x490c8a8a68b24828,0xbb48ac5616e5d4d2,0x192f96df27be619f,0x89ad3e831cde1763] := by decide +kernel
theorem a72 : Q 576 [0x24,0x921905174924145d,0xec862b1182c31cba,0x9b897cb6f93df2d6,0xbc6e941cae274c92,0x43218c514c7b18e4,0x90517691582bad1f,0xfc1b595c0603e56e,0xfe4f7cb5ae3cf8f1,0xf3ba617488208208,0x20080916d7000a96,0x208200ea4e80000,0x2a42924eb9e3dea7,0x3d9f878701d203a4,0x48b7388200001242,0x2080080200502acb,0x900480152149273,0x5af9b0fcb5fe7dbf,0xefe8b6f1d16de38,0x9026048000101201,0x10040400240009,0x493ae79c77d2bc,0xf13e6b5ce749ce91,0x82082000202082,0x800090820018820,0x80502acb002a4292,0x4e6dee1e6a7f2dbf,0x877745d2e3a62daf,0x248641669248286f,0x6e414578365315d,0x68fbe0dac9e0301d,0xcdb73be1ad9eb638,0xf2e3b7cee99dd38f,0x7b65aff6959b91c8,0xf3a19df6f6d0c38d,0x71a2e3c1387649e4,0x677a19de6cdc1a3d,0xe8b8d647d0c29349,0xa2d07a768b799b0b] := by decide +kernel
theorem a73 : Q 584 [0x124920ec,0x577492416246e8e9,0x5776b602c16b339,0x4ddb785d2533d94d,0xad71f3e570ba6492,0xee0ec5774924307,0x62c59dd1d0270577,0x6b6230160b489ca6,0xfe3c4e9299eca6d6,0xb8f8f2bddd3b9db7,0x3b12f9372391e5a7,0xb6c69a8a28f3a1db,0x5c8f2d36fdf42686,0xd0688ad06894cd69,0x349ca8335e6f0ec0,0x6f335e6cd3580041,0x410002a00082010,0x484104000142a29,0x6d6580a15590b8e3,0x9abfc7bcd6fe5c1f,0xf7e1ba707480041,0x4100090a0082010,0x484104000140ab2,0x5718c0a15592b8e3,0x9b78f79adfcb7fe1,0xedf0748ae9100820,0x1008020208008004,0x848f3100a0559612,0x2d5e00005485b5da,0xf36f70f2def9ad7c,0x3d7d34b8e9028104,0x50008808050000,0x28408144100a4a20,0x8ac2d4e00a008810,0xd922b24d6afcd6d5,0xcda4d6a7c7a7959b,0x4a2e9924864145d2,0x490517691582c2dc,0xba9a6a6f96df27be,0x5ad789d28395c2e9] := by decide +kernel
theorem a74 : Q 592 [0x1203,0x24924d24921dac92,0xc9a4e6512732030d,0x924924b24b26928b,0x28928b203251249c,0x49271ac80edc9928,0xb22375b28922b651,0x2456c9cddc52648a,0xf149e293c526ea8c,0x99590180de6c80cd,0x35b20301bcd9019a,0x6b00082082001214,0x104020090820000,0x140ab2570ec05521,0x71c736f1ef35bfa1,0x27c3fbe0e915d200,0x1041040024280208,0x401210410000c00,0x502ac95c3b028556,0x4ae2b36f1ef2af2e,0x6f87efc1d23359a5,0x16511a8140a8b24b,0x12b259205820e054,0x489408291f82a128,0x928dcd1811d1a518,0x9c7e771fc074a34,0xa4964a240a492481,0x40e5164b2250394c,0x6324107298760928,0x8390a09aad45b689,0xed16fbd15cbe51f7,0xf074a34a28a2896c,0x56337d8cc06b97a2,0x1301f28c28a32b8c,0x6e301c2d18d80f9,0x47915c2d17da2038,0x5a26301b4d184e78,0x3f59cd36a346362b,0x29a6df653bcb337d,0xe4df73b01f25301a,0x6d36248440008241,0x404104100a2d15,0x237595b967700410,0x48410002816d48b,0xd64282d66f659cd5,0xfe5c9f1ef35bf87d,0x77dd2fba618e4920,0xec59a4920aeae3fb,0x55c5e416dc0bb610,0xc865371dd70f9594,0xcf6536b5fd74fae9] := by decide +kernel
theorem a75 : Q 600 [0x100a02a00400a0,0x140141580a0502d,0x28890a00008a008,0x92a4a36e669ecda4,0xd55cb2b36997a605,0x820002000a201,0x40012000808a0402,0x8540a0a2b0112f49,0x46b6cde19aab3697,0x1cacda5c6dc7a492,0x4923560503aab524,0x9246a9416e9c1d55,0xa940dac1bb586d02,0x1b15a41b8a83a350,0x6e30c1b5bac1d75a,0xed60ea2b41a76d7c,0xbb58cc1d456834ee,0x1ddad27ee4d7a000,0x2080008002014001,0x200a04149140805,0xa882c2480c1c044,0x23199249adb34f66,0xaacd5d1c360c79b4,0xa2fa669a69a1b05e,0xa6bec172f26c269b,0xabef536545cbc9b3,0x30db0cdd4d31bed6,0x8f365a4d84363b35,0x862b81b0c369b31b,0xedf72f253d4c6fbc,0x9beda62012422000,0x4010124220024002,0x42080502acb08000,0x600054856566de6d,0x5f2e7f95788077dd,0x32acd64b2c925920,0x50394d0acb24a449,0x20a916589c4389a,0xc0e4626a68525926,0x4e40e51234104d52,0x32c826a84a285592,0x8a24902815145924,0x81041c9651458954,0x115839185648940e,0x40821b05424564a2,0xd5fa2daba34a2d6b,0x8ffee3fa2e945e07] := by decide +kernel
theorem a76 : Q 608 [0x430c3098c,0x274309f30c308ed9,0x66b35f2cb3198d96,0xb4fc2bbb98d374b6,0xb9ca6c3721e77435,0xb2c96490281ca6ed,0xac92c94a08328391,0xe54596c4b596cbb7,0xa3506d279305104d,0x97160e4795304d29,0x92272072a91b1277,0x41341db1041345a,0x5425117942acb2cb,0x2356051581c8f2a6,0x856c92490281c8f2,0xa249240820e51299,0x2272072a91b126f0,0x41341db1041345a5,0x425117942a4924b1,0xa0a04d42a49248d5,0x81241350a9435246,0xacc9a8135d4b5883,0x46ac6aece0932826,0xe11920ea2a0d0a0a,0x248cc1351e50b8c6,0xc80d569a556492cb,0x2490281ca2d92481,0x41c8f2a253244e3,0x569740e5565b2ebe,0x8d4bab8288328391,0xe54c1348d892f820,0x9a0ec23041345a54,0x2511496850041008,0x403d4ad12422000,0x90544062308824,0x18001521446b2e,0x9f8f79a9fcf23e20,0x3f974b8d66b25964,0xb2592050394d0ada,0x26b24a449020a912,0x4d62722e76b03918,0x9a9a15b244e40e53,0x4291a0826a91ba70,0x4135425142ad5249,0x2ed491ab0281d43,0x692492351a0b20ea,0x95496d71d503adb4,0xb4aa41b46a0d82c9,0xc10d8b8e20eb2a0,0xd3b8a4f11983aca8,0x34ee1de29375469d] := by decide +kernel
theorem a77 : Q 616 [0x1040001,0x5000410001210402,0xc0208050a8b0a,0xcb00aa42e2b357f8,0xf7957978fc41786e,0x919acc4000004010,0x1000901001520,0x182ad5e00152159,0x59b7b879787cabcb,0xafd34cab30000000,0x140800a0a00,0xb5381090044482,0x6b29abf4dabaa536,0xe88274babaa7159,0x8820804002020020,0x2a5841041007521,0x400018001521495a,0xe78f7a9cabc40f80,0xe995662000410001,0x20820002404001,0x82bcc0820140ab2c,0xa90a4acdbdc3ca,0xbcbbfe205d1748cd,0x678f7b6d8dc8e479,0xd0c4ff79affda1c6,0xca8cb8270ec93c8b,0x9de4627a137073b4,0x4677b479d0a4c664,0x341e1d90da66b4cd,0x34d34360bd4766c2,0x9305cbc9b09a6ea0,0x3d4766b2e501cbc9,0xa5b0d9bab0cd31a4,0xe766cb49b086c766,0xc4c570361cbc86d3,0x6939da4e87a8ec76,0x93c9a4da7b6da1d0,0x86c164305a3ce876,0xd0e659b2a32a3ce9,0x9e549f18c3788713,0xc8d8f26c3663d132,0x1cec665b15c0d868,0xa0c36c321c4c86d3] := by decide +kernel
theorem a78 : Q 624 [0x6db6d2b372391e,0x743b6871b2a32e2d,0x1e704f649e39b5ff,0x9189e84dc1cee469,0x63a26b19def430a4,0xc664341e6b3c86d3,0x899a9b5964a23502,0x81512c9648160820,0xb0545aa250390a96,0x2415ebc1cb020a57,0xe0a84950e91b9a34,0xa2d6ba3490bee3fd,0x34a2f0fa59246a0a,0x501408512012082,0x49201011a0620408,0xc1b982d5f83c305a,0xd706905c7fb5d20b,0xc3e0af5e08301808,0x2488c904904180e0,0x4124124124107032,0xd70115922b461075,0xac124560922b0490,0x4364821b24562b29,0xfc9b9b57e8b6d5d1,0x74a2dd27215e568b,0xa516eb7880000410,0x40002402d15a690,0xa0082009000c0050,0x2da13590a696d959,0xc77cbd3e3de55e5d,0xbf074cab31242201,0x402001010410490,0x8824098145a284d6,0x42e8440000901200,0xc000b6a51e90aca,0xd73cbcfe3de55e20,0xde9a655989210201,0x8090000008000,0x90100060005485,0x656b9e6dee1e55e9,0x5d34cab300000400,0xa80000100480800,0x3000a8a5b480a055,0x90b8acd5fe3de55e,0x5e5f2ece1ba466b3] := by decide +kernel
theorem a79 : Q 632 [0x5401a80a,0x82b501503d005005,0x495002a150015400,0x349d00549d656a7,0xbd69d5c9f1990ffa,0xafafad233e9ac6f2,0xb234d5f5d24906dd,0x4b028134168d5965,0x2920306504d96268,0x5d0a49234d04104d,0x42a49126a04d557c,0xf42a403041d41945,0x64104d7596952655,0x6669502802054008,0x28028168112340,0x202280050050560,0x225a928db99b49aa,0xb36921de566d243e,0x9802800080401000,0x280573,0x4d5fae1a55aa54ad,0x520acc0a04100000,0x4040280000901440,0xa814145602800114,0x112f4946b6cde19,0xabe39aab7190de6d,0x2e35980008208200,0x8002082080242082,0x800300142a2a0d6,0x4ae1d8142a2a0d64,0xae1de2b36f1ef2af,0x2f7f8867c1d23359,0xc92482cd24905176,0x91588c3051507b0e,0xc066f2dbe4f7caad,0x7b795cee969acc40,0x9210044e800012,0x10000802500001,0x800485656b9e6aff,0x1ef2af4add74cab3] := by decide +kernel
theorem a80 : Q 640 [0x140820140004400,0xa20140000228100a,0xa2b000515202256,0x928d793cd6c1cda4,0xda4572b36915b71e,0x50040a802200500,0x8a00141580740,0xa22568112b4946dc,0xcd727cd3d9b48ae5,0x66d22be98f40107a,0x55001d00075282,0xd00ac03a2d16a500,0x6d04a0ddcd19586,0xcf61ba436e4f86e9,0x47a604020800a101,0x10158002028080,0x5a94001812175cf1,0xef53a9ce4f90e568,0xf4c0800540542500,0x80d000a300050401,0x68116500052429b7,0x334f66f4cda466e4,0xf9b2b46902802002,0x82b00280281e8112,0x5400011405401100,0x224e928d3d9b49ae,0x4f9ae9b8ce566d23,0x3e98820140140004,0x400b21028144100a,0x1502828ac00a0014,0x2400008a00891a4a,0x35b0f36937866aac,0x88f959b480db8f10,0x4028028000880144,0x100a0a2b00280050,0x9000022802246928,0xd6c3cd83bcda4d6c,0x1c887959b480db8f] := by decide +kernel
theorem a81 : Q 648 [0x16c7b596591,0xab028ac0e4795342,0xb2496c90281ca6ed,0xa4b4592041522cb2,0x44e40e511a8d75a5,0x9e0a209b2999ea6c,0x410416a132a156d3,0xb59659658921ac0e,0x4626a68564925963,0x4140e53429291240,0xb041522491390394,0x48d0413548c8209a,0x292d426542ad8f6b,0x2cb2cb68510d6248,0x6b2d9e975965965b,0x4ad1ab028ac0e479,0x496c920415324913,0x9039448d041354cc,0x820caa132a173d2f,0xb6d9e7721e21edb4,0x4daffc6ca8cba671,0x3d9279173bc8c4f4,0x26e0e7688cef7af7,0x13498cc8713d3b21,0xc4cd69ac925964b2,0x40a0729a15b29924,0x82a64922720728b,0x2c8d48b051065531,0x8d234104d5232082,0x6a84a285592cb249,0x648140e5342b2c96,0x5224810548b2c926,0xb1388713592c9138,0xd9da072ad348d041,0x3548c8209aa128a1,0x76db6c99b91c8f3a,0x1db438d7db2d1951,0xe704f30f06f60d6b,0x7c894f4268ec36c3,0x4466c32d998fa186,0x63315a0ef78c643,0x699a9b0201405401,0x1002800505600502,0xd028890a00008a00,0x892a4a36e669ecda,0x4d727e5959b4cbd3] := by decide +kernel
theorem a82 : Q 656 [0x63de,0xd980fd98073406bf,0xfa32a0f76e27fbdb,0x42d7fe365465d338,0x9ec93c8b9de4627a,0x137073b44677bd0c,0x2931990e27a76436,0x99b135b2fdeb2d92,0x490281ca609ada15,0x9649240a0729bb6b,0x2c8d48828828a490,0x20a9826913903946,0x41051509450ab249,0x6592c90281ca6eda,0x596596c920415325,0x92271b3b40e5626a,0x2cb23522c1441954,0xd0a468209aa66410,0x5c6a123342ad964b,0x2c90281ca6856594,0xcb2354a0a20caa65,0x96cbfbacb65fbd1a,0x836035f9c1441365,0x99a997df49227207,0x2891a0826a919041,0x35425142acb29a15,0x91ab028ac0e47953,0x42b6492c90281ca6,0x852532481054c924,0x4e40e51234104d52,0x320826a84a2855b1,0xed2d92c90281ca68,0x5259652248105489,0x244e40e5165b4ad1,0xab028ac0e4795342,0x91a0826a91904135,0x425142ad9e975965,0x924d62710e26b039,0x189a9a1592d92c90,0x281ca6852ca44902,0xa912c9138d5afd0,0x3956f1d448d04135,0x48c8209aa128a156,0xc7b492d92050394d,0xdb49489690ac9020,0xa912596d13489c81,0xca25a820eaa446ad,0x4873b05107519ded,0x4d0e2083aa84ca85] := by decide +kernel
theorem a83 : Q 664 [0x800010100800,0x4000120200aa5000,0x60256b9eb9e3dea7,0x2ad174a2b3124220,0x100a101041041,0x40288284d658000,0x89000030002a429,0x2b36f307f8f79578,0x8b73699566200208,0x20100f5254082082,0x1202000c15e604,0x100a11591a00a90a,0x4acc1be6d5f2af30,0x5f889f45d23359ad,0x982f596492592050,0x394590b8d68d4e30,0x510650723ca42ad9,0x2041072896489ceb,0x2d039548d041341c,0xa3208203509950a2,0x104100080100804,0x2d49502000c156d,0x70040054b002a429,0x2b5cf539579827c4,0x4bd348cd66b24965,0x9248140e512cb2c9,0x240820e512c9138d,0x5b3d039589acb235,0x22c144195234104d,0x728c820a2d42466,0x85cc13edb6372391,0xe743b78f635c68ca,0x8f3827b72fbc8b5b,0x7e46b63e46273335,0x52f4b5d11999ae8f,0x3a17d8cdf683c3b2,0x1b4cd69ad8f6b2cb,0x2cb6851ab028ac0e,0x4795376d6c7b5965,0xb303eb2d97ef46a0,0xd80d81705104d966,0x6a6852532481054c,0x9244e40e51234104,0xd52320826a84a285] := by decide +kernel
theorem a84 : Q 672 [0x4006a96a04020,0x100b525401040018,0x55254055255958,0xf7a9cabc4a3e619d,0x2748cd66b6e565b3,0xce924b3a90281c0,0xb59646a941441941,0xc8f292d920410729,0x8c69244e40e5585f,0x51234104d073bdb6,0x4104062b2d426516,0x6685124220000904,0x10104104028b452,0x9ac85d0802080242,0x800300140b6eed6,0x429a5b6566aff30a,0xf8f7957884f7dd32,0xacc4104000820080,0x800152c008200ea4,0x2800030002a4292b,0x357f8f7a9cabc49f,0x80e9956620820805,0x1161048000020040,0x75280009000c04,0xad73ce3be95e3de5,0x59ce945662431882,0x820000404100a1d,0x596120005a940004,0x8006025671df2fdf,0x984fcf13e5590e94,0x5670c7249059a492,0xaea0f61dc82dbb5,0xb0661384334a6e3b,0xb08f2b299eca6abf,0x5d2f359880001010,0x800010000480015,0x4a000c04ad73ce3b,0xe3dea72ace74a2b3] := by decide +kernel
theorem a85 : Q 680 [0x100820820080800,0x1800152c20802a,0x92a00a90a4ad73ca,0xbc7bd4e23bce748a,0xd662082082001010,0xea58002d4a0100,0x5528003012b5cf1e,0xf30efa9cab21d28a,0xcc3a2002d02d0aa0,0x41684b0005a0a01,0x50e85528002e8485,0x5dcc167b46905d2,0xb5582c8e7456605,0x1000a80a8880102a,0x10140a00141002a1,0x511280021138db99,0xa7b35666d20b559a,0x46fa348804100152,0xc04020100b525400,0x180410040015214,0x958f7a9cabce9be2,0x33c8748cd6624020,0x2010040483b0200,0x1212000048001000,0x180959b7a579b57c,0xe9be5580e9456624,0x8441008008020248,0x44104908820140ab,0x2c04100090100060,0xab7380054852566c,0x3f30df9b57cabc46,0x3d34cab312422080,0x4004010104028156,0x5808200120000600,0x54852566c3f3d2f,0xa9cabc45fd34cab3] := by decide +kernel
theorem a86 : Q 688 [0x104104028f48697b,0xac8534b600104807,0xa90a008200908200,0xc0050290d2ef590,0xa699eecacc7fe631,0xf1ef2af12aeeba65,0x59c920b2b1efb31d,0xf2481316da5ec139,0x5f76f60acc70866,0xb1cec6fc6d8bf8d9,0xee36aba6985ace49,0x3d952f74749204c5,0xf697b18e417ddbdf,0x5131c0d9a677bcd8,0xd78db16f1b3dc6d5,0x64a7921ef359ee77,0x3b9dcf2c67e25e8d,0xb18ec5f9b4b36374,0x362dd1a5a3c9adb1,0x7db634d451479d0e,0xdae01f391e686c57,0xe84d54fd2e744666,0x73a3db35f6f42931,0x9cb3b35d38760369,0x9ae934d66b35a6cb,0x74b2dd0cd6d3e536,0xba7d2f9a1adde6b6,0x9b14fca8d5374b7e,0x869b337d89f625f9,0xa5a6dacf623e96d6,0x7b10f43100921104,0x40101041000003,0x140ab2c2401200,0x5485256793f2af2f,0xef9fe7c4839ce915,0xacc474262001d000,0xaa02082d1102d60,0xe8000b4140075d48,0x5d090a0b76dc16,0xbf3a3482e24f05aa,0xc1647fa2b310006a,0x4688208201ea4281,0x410075214000180,0x15214958f7987fd,0x4e55e23dc074cab3] := by decide +kernel
theorem a87 : Q 696 [0x16dcac29ad6cc3fa,0xcb2cb2ce94d3a9d0,0x5d42838d59646a94,0x1441941c8f292d92,0x4107298c69244e4,0xe5595f51234104d,0x73bdb519041018b,0xb50994585a1773b,0x9dcee712f14f9369,0x7a868d2f1ad1e717,0xb6c69a8a28f3a1db,0x5c03e723cd0db7fd,0x9aaa3a60e88ccd0,0x744a66bd0a4c672a,0xcd6d4be1d80da66,0xba4d358820800001,0x800a036b20d88008,0x5a95a2401200548,0x525655e603f328f9,0xf6fc493a2dbc771a,0xcc4100a32cb09000,0x3d4a0800807a9400,0x480060256601f32,0xaf993fcf13e5590e,0x9456620c3d0001e8,0x287a220dac3d005a,0x7a94005bea4003e,0x84854594fa9afff5,0x364dea705fd4d575,0x3247d159acb2354a,0xa20ca0e47b6b661,0xfd6596cca3acb3ac,0x9fa7554dd64dc174,0x13451da4b6481041,0xca664bd2489c81ca,0xb24ea2468209a0e7,0x7b6a320820315e6a,0x1328af3428ac1b8a,0x6b7696296d5a18a5,0xb44b6c8fb6fe28a2,0x96d36e8aa8a8e645,0xc515d555a18a8b21,0xf95b686a8a134590,0x7b5d175c5dbae2d5,0x90c91588c3249026,0x28a13d82720a2ec2,0xa4d2ffc1b33fc861,0xbe557cb19fc9ec95,0xf245dbc76f1e16b3] := by decide +kernel
theorem a88 : Q 704 [0x332dfb6da5,0x66e4723ce876d0e3,0x5c68ca8f38279787,0xd83c8b5bdf2313d0,0x9b839da233bde861,0xc18cf0683d3b21b4,0xcd698100a02a0088,0x28028168110380,0xa00149070005048a,0x88134944936e66,0xd26d26b60e4b3cac,0xda407d3000104000,0x400100a000810008,0x29228100a1510584,0x9018380881d4924d,0x6d9a7b35566d21b9,0x59b490fa60000082,0x80000820090900,0x60020280a2032ac,0x93b9b78f7957a9d4,0x86e5633e9c924320,0xa2e924828bbd5623,0x58639753712f96d,0xf27be5ad78dd2839,0x5d34882080410040,0x4000a960208200ea,0x42800030002a4292,0xb5cf1ef539578847,0x1d32acc40248441,0x10040410400000,0xc00502acb0900480,0x15214959e4fcabcc,0xfe7dbf126e736f1,0xc56b31e813d31882,0xd0000ea02082d000,0x168285a2205ac007,0x6d48006d090a1b76,0xdd1659c36c0b86e0,0xbf0daac36497a2b3] := by decide +kernel
theorem a89 : Q 712 [0x9249057,0x749241614d1d20ae,0xed6c4427016696ca,0x6edbc2e9299eca6a,0xbc9cade6b3db6d0e,0x34161344168f3827,0xb6ccb365465479d3,0x3cbcbe0dec1ae0f9,0x129e84d3186d868d,0xc66c3d0c303198a,0xf929e3190da66a6c,0x4908800004010104,0x104028b4529acb00,0x2001d48400030014,0xa90a696d959b799,0x7fc7bcabc4c3bee9,0x9566001041000121,0x4010400048080030,0x820140ab2570ec0,0x55257159b78f7957,0x9977c4bfe0e919ac,0xc490810002400202,0x4020010020100480,0x180015215959ab,0xfcd87ee1e55e95d3,0x4cab35924b2c9648,0x140e516ca2481041,0xca2c922720728a68,0x5646a7d828832a98,0xc691a0826a904608,0x26a84a2851041008,0x2008010080402d48,0x510002a584000300,0x2a42b2b5cf53996,0xfcabc4b7d34cab31,0x20120ec080040402,0x4000080100012000,0x480060256b9e6aff,0x70f4af2ace74a2b3] := by decide +kernel
theorem a90 : Q 720 [0x8a21b0586c16,0x1b0580d115b4c175,0x3a986ea61b6982c0,0x74b4457530d86db6,0xf0d86db6f01b54f4,0x305d2cd61b0d8ae8,0x61b1586c57430d8a,0xc372186432490762,0xcd2430e6e432131a,0xb0a8f372146169e6,0xe4324863145da456,0x230c16d2ded4b603,0xd55a1aaaab43a1ba,0xabaabb43a5eaaaaa,0xbaabaabb4354d7aa,0xaefb4b7554dea830,0x9ea8daa82dacf09b,0xb7ea96c168eb8ba1,0xb6feed0c174374d6,0xcc39acb65ba196e8,0x66bc596cb6c2fd0d,0x7cfa19af166b51aa,0xbe99fd0d3668ba0c,0xa74b4db59e4bc9b6,0xff4314d628a28a2a,0xaaaa6ba1a24b358a,0x28a2aaaaa2c26baf,0x314574d62aa13140,0x68db6aa3b14162b7,0x9ba3b175b5e60ca0,0x8208208cc1608a08,0xa4824ca2b2510702,0x82082282e92c932,0x8269288268208328,0x22e32824ca0b6b3c,0x1349941c08a08ac9,0x648648ad52510437,0x8a4f1b41d451de29,0x375460eb8a4f1218,0xa6b14514514b66b5,0x4554d74334514514,0x555554d62c26ba28,0xae9ac554d61376fc,0x584062ab6a8cd298,0xecd15a0f5c58ef36,0x28ed2768a6b14514,0x514b66b54554d743,0x34514514555554d6,0x2c26a228ae8aa9ae,0x86dbf8b080cd62ab,0xea8cd298ecd19a0d,0xd518ef3628ed2633] := by decide +kernel
theorem a91 : Q 728 [0x46a4945102cd0502,0x6a152513a9235604,0x904d42a354491ab1,0xa5364d409a855106,0xd9499368248cc1d5,0x7a0a24a23329a175,0x2c90d921c1dc9204,0xc762cd24920ee422,0xab9d920ee423bcdb,0xa3b92c16d51e0da8,0xc535aa6b2de6cd35,0xb33f9b49dbb9db6c,0x4be4dc8e47969edb,0x1a6a28a3ce876d70,0xf9c8f3436dfcd0d,0xa0d119a0d1299ad2,0x63395066bcde1d80,0xda66bcd9a6b14b62,0x8a5b2daa2aa29a28,0xa28a5b14d6a8aa8a,0x68aafb4b545319b9,0x5a1bb43665d98f56,0x8628ecd79bc3be73,0x768a0bc0b2daa8d4,0x92cb240bb51ab028,0x1343692c8d491ab0,0x24826a151ab248d5,0x9935026baccba156,0x41b652648cc13654,0x1ad506c12466086c,0x56486c90c1351a52,0xa69ad921ab134aee,0x76db1a692e9689a8,0xf2db7edb1a6a28a3,0xce876d4d01f391e6,0x86cc7e8750da0c86,0x3346935e6e519bce,0x5419ac06d335fecd,0x35ee76db1a692e96,0x89a8f2db7edb1a6a,0x3aa3ce8773b53407,0x91e4d79bd09a0b41,0x90c16892cd79b94e,0x6f395066b01bccd7,0x9b34d7b9db30ce69,0xabeba28b4d169e87,0x6e768dc0fe69b1b4,0x51e5169e876d700f,0x9c8f343661f1aab3,0xa68e88ccd1f47b66,0xb498ce535e019acd] := by decide +kernel
theorem a92 : Q 736 [0x218e4920,0xb34907720aaed547,0x25a1383382cd066e,0x94e1ef66fe565359,0x94cf6d67aadaffa7,0x73b6d8966e4723ce,0x876d8a669a8a28f3,0xa1db5c03e723ce84,0xd0da0d119a0d1e4d,0x69319ca8335e6f0e,0xc06d335e6cd35892,0x1104000100404908,0x82080502acb00240,0x242000180015215,0x959abfccdbe6d5f2,0xaf134efba6559892,0x1104020020080820,0x140ab2c041200908,0x600054856566c,0x3f335fa9cabc4cfd,0x34cab31040280280,0x880144100a4a20,0xe005000a2a040028,0x245004409a4a249a,0xd879b49b49ad8393,0x2f2b36901b71e200,0xf5254010000240,0x402000c002a92a02,0xa92a4accd3e3de55,0xe263f40fe43a466b,0x3dcf3b6d8a66e472,0x3ce879db438d3514,0x7430edae01f391e7,0x426aade9a7a23334,0x9d1e7429319ca83c,0x3b01b4cd35ad5248,0x17aa8a0281ca2492,0xd51aa2741641c954,0x96a8dd506b5531d5,0x3aa8a20d82c90c1,0xcbd5351da34d2983,0x2b20321bcd2a6a6f,0x149e36a93149e233] := by decide +kernel
theorem a93 : Q 744 [0xae2d5b58f,0x775d55d5416ebaab,0xaaca6bb6dad35416,0xb687dd575d456b8,0xfbad7bbf6f1368bd,0xa0767fe267b6f9d5,0x71359c1dc8c77c90,0x59a48eb44f25920a,0xae0db43e2cd25749,0x6e3b92d66cfbb3de,0x4b3db70eab89d3a1,0x639d8dfd2bdb6372,0x39129eedb42fdbd0,0xe613f341fa136468,0xb681d96cffa34345,0x9f735b3dfb1a8a28,0xa253c41fbef3ed70,0xfc8d38c6fb95f7eb,0x679e9deb01bcd9df,0xa4d79c1dc924155d,0x2483b8ec44772416,0x279e8e155daebad0,0xc9704f92d570ba49,0x67b273e56d35988e,0x84c3a0000076d0aa,0x20b614c40e8b444,0xb04dc3b0000e876,0xd41920801d0aa043,0xa1d25d0b52759716,0xb81dc16ceba2e90,0x59ec16ab05938e43,0x59aaa355d55d55d5,0x7555d7506eaaeaba,0x9a6b76db55199aea,0xbaea33a1bad67c0e,0xece7cadaffa5acf3,0xdb59eabddace0ee4,0x920aae907720ee3b,0x11920b0268c155d6,0xebaa70e4b823c96a,0xb29acc967b26fe56,0xd3a4416102800000,0x554440402c844028,0x54446820bc63000a,0xa20a3b24000511,0x287490b13866d6,0x79b0fb9ace39ab33,0x4f60b559a4dba2e9] := by decide +kernel
theorem a94 : Q 752 [0x3a07a02ae8b42,0x2a00280b44095a,0x1d096a1d0aaad3fa,0xd53baa8c17402daf,0x705b50e1b69dc167,0xb05d8c16ab19ace0,0xee409c90762cd248,0x3b8ec94772415569,0xff1a5b15dda80f52,0x5dcc96ab69be564b,0x3dd34eed66a68565,0xb2c92050394ddb51,0x6558775945106e34,0xee0aa0e161592488,0x20a20e44a6a2cb66,0x9bd1a8168b673c14,0x41c8b37ea626bd22,0x720728c82086c5a5,0x425114a6851e816f,0xa97b8740005be875,0x241105a2d110,0x2c105a24b003a2d4,0x8b43a4da102c905,0x8ccd3f0dbf6e8b69,0x9c36d2f86cf61b55,0x86c9df39acc0a00a,0x296c0a0000554440,0x282408050a888d,0x416892c00288801,0x43a48589c2b4e7cd,0x6afcd599ad2b9a7b,0xdaacd275d16e7fa,0xd98ff592496cb240,0xa0729bb6b2cb2c8d,0x41b7db4be0a209b2,0xb4ae92cb240820e5,0x1659227207288d46,0xbed39705104d94d3,0x75318f10417d8b4a,0x84ca2d285db6d0b3,0x4fa566e4723ce09b,0x49fb687309e6ca8c,0xa8f382797a7d0e0f,0x60d727c8d3a13647,0x834e9e469c7a3431,0x99a8e5b34bf430e0,0xc678341b48ed4be6,0xb3c86d368fe93536,0x2000010401000480,0x5a2b4d2140104012,0x1800a15b4b6b21,0x704d959c77cd07e3,0xde55e68df074cab3] := by decide +kernel
theorem a95 : R 760 2 (p [0x100921100824098,0x8020208201040018,0x4100a1d153cf593,0xb8262080240502ba,0x9dbac85d686cad73,0xcabcd47e3de279e9,0xa456b35b2c94d0ac,0x90281ca6edac944a,0xe61dd29410650723,0xca8b2d9a8f5342b6,0x611d1a836fb675c1,0x441365671d4c1359,0x4489c81ca288d89d,0x782a8268a3b52620,0x8268b4a84a22f285]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23)))))) (A (A (A (A (s a24) (A (s a25) (s a26))) (A (s a27) (A (s a28) (s a29)))) (A (A (s a30) (A (s a31) (s a32))) (A (s a33) (A (s a34) (s a35))))) (A (A (A (s a36) (A (s a37) (s a38))) (A (s a39) (A (s a40) (s a41)))) (A (A (s a42) (A (s a43) (s a44))) (A (s a45) (A (s a46) (s a47))))))) (A (A (A (A (A (s a48) (A (s a49) (s a50))) (A (s a51) (A (s a52) (s a53)))) (A (A (s a54) (A (s a55) (s a56))) (A (s a57) (A (s a58) (s a59))))) (A (A (A (s a60) (A (s a61) (s a62))) (A (s a63) (A (s a64) (s a65)))) (A (A (s a66) (A (s a67) (s a68))) (A (s a69) (A (s a70) (s a71)))))) (A (A (A (A (s a72) (A (s a73) (s a74))) (A (s a75) (A (s a76) (s a77)))) (A (A (s a78) (A (s a79) (s a80))) (A (s a81) (A (s a82) (s a83))))) (A (A (A (s a84) (A (s a85) (s a86))) (A (s a87) (A (s a88) (s a89)))) (A (A (s a90) (A (s a91) (s a92))) (A (s a93) (A (s a94) (s a95))))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk B p11u2d2 p11u2d3 762 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem a0 : Q 0 [0x2df16b8,0xb3c58e2bf15b8abe,0xfae2a714f8a5c51e,0x28713f89dc4de267,0xc37897c4ae24f123,0xe73c47f917ce788d,0xf0fe05fcd3cafe60,0xff988bc44f3341e,0x2bd077b10fa0c42f,0x5b41c4e941f11c41,0xe83d4fe1def7b4fc,0x3b881eb7877c6be5,0xdd07a2fe6b87fe67,0x7bc47ccc3ef5b99c,0x4e999e85eb78afc1,0xfe23f0ffa0f89e1f,0xeb7f30f7879eb74e,0xbe9bde0bcb65b4d,0x96d37b2f2de19f21,0xe5b51877cb78a7f5,0xeed365b4de57cb7a,0xe751e21d4795f2de,0x9fd07887e2f875cb,0x7807c87873f3ae1c,0x72de9ff28fc5fc87,0xe0bd3795ff5e57f3,0x8f90f077a6f69fa9,0xfc17e0ffd795fc3f,0xe83d4795f0df86dc,0x35e1a70cfe29c32e,0x18f0c385fc2efa7f,0xda7e9fc2de167cbb,0xe63c2be157d3f853,0xc28e13fd7784df69,0xf87fd07e83c15e06,0x7c4784bc24e11f81,0xf2c22f0361f2e07c,0xb81f2e170329f2eb,0x703ed843f16fcbc8,0x7e2df10fcbc5be37,0xf16e107e5c2f16fb,0x3c6fdfde077efe5d,0x6f61fa1fe5ec3f1b,0xe0ffc1f2eb7b0f8d,0xec3e9c1e51f977e7,0xe5d6f21e0f7e5df9,0xf975bc8783bf970b,0xbf3e19f975bad839,0xf975bc57f2d875bf,0x9f2efefcb61d6fe7,0xcbbfbf2d875bf9f2,0xeb70bc3f837c1aee,0x315b8c19e2b61b8e,0xb62b4df2c568bad8,0xac18e8bad8aca60b,0xf15b8f53f8b7c3bb,0x8eb78b7c43e37f16,0xf8dfbfb8aefde8ba,0xde2df66e3adb8e36,0xe3adb8fc78df05bb,0x8d174b8e668badb8,0xe36e3f1c6f05ee3a,0xdd6c0be8bc57f2eb,0x7a9f057b8eb75b05,0x3f2eb7cbbf3b8eb7,0xe3c17f2d875bf9b8,0xefefcbadf2fd609f,0x4bf8d37e3047a6e,0x577e74db2e94d821,0xeb69b03fa6fc782f,0xc4381df21f887c87,0xd29bd17d6f10fe3c,0x17f8e57a1f037f8d,0x974f8f42f5bf1b2f,0x5f7e7c17e0bc0cf,0x5bf9817c0af8afc4,0x7e23e9f1e0beb77e,0x7027811fc69bf180,0xfd372bada6d974a6,0xc06feb4d80bd37e3,0xcbbecc04f5bd9eaf,0xde9bcc7eaf67e3c,0x3ff8f98f5bf1b2e9,0xf1f31f28e01ff1b2,0xf11f5bf9805c01f8,0x3fc47e1fc00f5bf9,0xe23e9f1e23eb783f] := by decide +kernel
theorem a1 : Q 8 [0x5672afd4c37,0x532ab86d87530dd4,0xe661b29f2c36e3ad,0x86fb654f0dd4f21f,0x8b7c43d4f16f5399,0xe2df678dfc5be37e,0xfee1bbf7d4ca8f53,0xd1d4e375bc6f919e,0xa6e3a6a6cba9e8ea,0x75bad8c3ea733d1e,0xbea75bad94fdc77,0xe7e5d6f21e14fe5f,0x2dc77badfcea75be,0x5d6f9783f71deeb7,0xf3a9d6e3788fe5b0,0xeb7f3a9dfdf6d1bc,0x53db438a66e4723c,0xe31e29be29eda1c5,0x2f34a4e8947d1e71,0x8f46e3787fd0c6f0,0xe8b8dfaf0ffa368,0xc6e174e8637807d1,0xbd0d4e375b45c6f2,0x31bd09ba3a9ccc60,0xe2ff4596e399873c,0x28fb0fd87b8e67e3,0xa768d170bf1d26f8,0xca2e50f459cd068b,0x2839cf37f8df39be,0xc9fe7329bec9ee73,0x29bee939f6f2ce73,0x45e75f2cf887c6fe,0x59df7947cb393bdf,0x7ebcb3ecf54f7ef3,0x9e35d1794745b2f1,0xbe8b45c6e66fbca3,0xa2e16fbc87e37f35,0xe2f7127bee1723d0,0xba2f50f9d70e3bee,0x1723c13a2f50f9d7,0x273e37c1fe8bd43e,0x37eb78dfade37efe,0xfa1fa517a877dcef,0x28f9cf7ddfbe67e4,0x77dcef28f9cf7ddf,0xbe6787f26f935e36,0x53267c6c98e53959,0x2fca64b729c2e929,0xf6c95e538dcac94e,0x49f24b923f28e487,0x23fd25323bc6c8df,0x1bc03919e370ba63,0x780799cac7de39f1,0x77891e17a17d4391,0x7c8ae44f22390fc1,0x6f481be98deddf28,0xf9cf00fd333defa2,0x8a28a8d185a2f395,0x101a20385a25301c,0x2d129a28a30b4486,0xf2e59c0796701d28,0x94c07ab44a68c2d9,0x7a174616e345f70b,0x4518db2f58f2c4dc,0x71317388fc073b45,0xc4f28e13f46370bc,0x3ec3d168ba5974a,0x31b45d6d18dbef28,0xecba6599bef28ecb,0xfcb33217909ea6,0x1ba9907c3653a990,0x5c36c3a9d6c3683e,0x586dc75b0df6c81e,0x1ba9d6f16fb3a9e4,0x3f16e407a9d6f16f,0x7efc6fe2df1bfab0,0xddfdea63ffa9c6ea,0x75ba98fdea75ba9c,0xcf1be3efa9b8e9a9,0xe6bf975be5e0fdc7,0x5badfcea77badfcd,0xc75be5d6eb61efe5,0xd6f96c371d6eb74d,0x4f577bf9f2eb75ba,0x6a75b1f38f7e6683,0x1eba0ef63cf418f1,0xd868389d8d07b6f1,0xdfa0eb77efbdfcef,0xde3b7bfbdfbefef6,0x341e1bc75f33bdfc,0xe663a7cd78e7e671,0x3b1ccf39f5bf5d6e,0x9c17d313f9b0fe7f,0x30f3b0fe7f3b1def,0xe63971c78e1c6fe3,0x771b7c8e575b1b3c,0x8c6bf90f61d6c6ae,0x34f1a3e43e578871,0x9fe43c66f887197e,0x43f10fa9fbfb8c9c,0x63e317c03d6c61e3,0x717f8bdc5df9af1,0x73d39afc87e0bf21,0xf95fadfcf11f90f0,0x7be43fe75bf9817f,0x34f90ff9d6c02f5b] := by decide +kernel
theorem a2 : Q 16 [0x34d34d34766b0f5,0x375ad9a5394d9716,0x6f6cd34d1d9b887c,0x5becf57290e5c59b,0x7ef36b668eea66eb,0x3336378df24b9b2d,0x269af5d1d4eb790f,0x19beb3309e29cdad,0xd6cc8f2d2ce75b51,0x85bf967371deeb7f,0x336fef2c2ce783f9,0x7175bf99b5b8de23,0xdd793adfcf5c9ca6,0x3f9627298de51998,0xbc666279656437d9,0x87c87290e997b7a5,0xf30bca5319e21e37,0x87f973afb319f90f,0xd72ecc87b3d5d32e,0x4fca79bd2fca33c4,0x3cb9d7c5becf5643,0x9487b39727e33d9e,0x97e578b7293e59c9,0x1f2e59e99727e43c,0x43e2defdf8871979,0xf10e33c3be21c2c,0xf8b719e2defdf887,0xa46787721ecf6749,0xf668a28a289ad19,0x5ca880d101983d12,0x980da68f6d145135,0xa3887948643ddbcc,0x6d347668ead135e,0x37d17de51d101fad,0x18d80f28e8f32e43,0xf1bf7f7c8789dc07,0x4b39e35d4795f01c,0x2e87867471af90f3,0x3e37ce603859cf1,0xaf8dfbfbe43e9471,0xaeebc9eaf0df2e4c,0x6d3d5e1be5d5ccf,0xff2eee589ca5ff9,0x46728ccb72e6fc87,0x290e59990da72f6f,0x4be5f794a6332dc6,0xf2bf29af67ae7c5b,0xd6e5d990da7abc37,0xcbc94f363394665b,0x973ae439487bb799,0xda72e4fc67b3d2f,0xf17f16e51fcb393b,0xe5cb3d32e93c8788,0x7c5bdfbf10e26f21,0xd0c678772de9ff16,0xe10719e2defdf887,0xa46787721b4f6795,0x721b4d12f7a28a28,0xf28cae54406880da,0x68f6c065e744bbe8,0xa28f26bd0ba37ef9,0x4860321a3b335e57,0xd1d5a3ce37d1d539,0x1fd101d28f203d5a,0x31b9753f8dfbfbea,0x7c4ce03c079cf1ae,0x83cbba3b3bf7975f,0x1be73c6fdfdf21f4,0xa38d701d6ce78d77,0x5e4f5786f972603d,0x5baf5613a4279b2e,0x7971cc6133184e57,0x7ef09eec2663a427,0x9b31e63f31f7efcc,0x7fce909e6f7798fb,0xebe83c279b2df84c,0xc798fc9febbefdf9,0x3fd9e4fcc663bf79,0x8f1ae47731a6efef,0x86f29e03f45f7efc,0x796dcb5f1b29c6f,0xe5395969ca7eb2,0x9c2ca659f29c6f2b,0xfb32cbd6f67abd9e,0xaca65478de51c8df,0x1b85e85e3780799e,0xbeb7f32c7961e17,0x827c1fe23f2be57f,0x8de01f00f5bc1fd6,0xf05f1bc47faf0ff3,0x3db46f14f629e8de,0x299b91c8c6f18f6c,0xf14f6d0e2bb9ba5f,0x474be8f38c753ade,0x8da2e379472b7e8d,0xa31b85d3a371bc3f,0xd4f22e37918de863,0x7807374753998fdc,0x74e8b2dc733e2f87,0xdf61ee371ccfc74e,0xd1a2e17e3e639be3] := by decide +kernel
theorem a3 : Q 24 [0xc75fd13d1bc53c53,0x8de1ff42539590fd,0x78a6894e174e84a7,0xfbdb6c53c4b0d94e,0x6643c894f04f6d0e,0x33b9afb30fa32a3c,0xe09e29e84378e653,0xc894f42698c36839,0x18d7d1a58cd065b0,0xc7c0c662b41a6e9c,0x6321eed377d73536,0x8a28a289ad1c9ca4,0x32194d060369a3bb,0x45144d68e21e5218,0xc8603307a3b301b,0x4d1dda3eb44d7cb4,0x5f64ff44064f7463,0x603a51e65bf3f2d8,0x790f15780e9673c1,0xfa8c3be0385d0f0c,0xe8e0ffd6757e59cc,0x70b39e0ff96c3bf,0x3fcd1c1fbaf27ebb,0xebcb9301b4fd77d7,0x97d733c3fa28a28a,0x3ce27ce9e8bce544,0x68a25385fed1451,0xe51337ca430190c0,0x6d344a6032f3a3b3,0x46168c2dc68bee16,0x880e168c6c070b46,0x372c4dc713ad8a9c,0x780f39c4fd61874,0x4a6f395f2ce68bad,0xb2e9463603ada31b,0x75e4d974cb3301fa,0xe599e29ecf0ff8a7,0xa378a78a71b3a386,0xca75bc3fe2990ca7,0xebc3fe29e39fedb1,0x4f12ca72b3723912,0x9c2ff7b629e3339b,0x2a32a3dbc13c53c5,0x30de3994f2253c63,0x35061b418d5c53e8,0xbcc6683dd85fe063,0x315831d36087c632,0x1eed3603735378e6,0xfb6d83fc72fd0e95,0x9b91c8f3bb78a64b,0xd0e3279ba5f44668,0xf38b7f8b3fa12a7e,0xcb392bf234e87431,0xbcafe393ecce3e6c,0xcce2e70f47d633d9,0xa3ceaf0df8e0f1bd,0x779b2b2078efc69e,0x29745462b107a6c2,0xee10f1582fe903fd,0x3b6ee737980be935,0xe78a65337fe29edb,0x12f438966e4723ce,0x9e29c6f0ffa129e,0x6c375bc532194f56,0x6f7c5344a70ba742,0x53cde2992f43b3ae,0x6ca8ca8f38278a7a,0x10de3994f2253d09,0xa630da0c68e28f46,0x86334196f4ff8b71,0x98ad069ba718c86d,0x34de55cd4de377c4,0xcdcfa278dbfb6c6d,0x7c6cf372391a776f,0x1b1f14cdadcbb347,0x572ecd1d9eaf0dfb,0x6d9c6f0fe6ca8ca8,0xecf64fe37aefdb3c,0x577c5becb3929f23,0x4ec9f9b887c5bdfb,0xc80e3b74710e33c3,0xbe21c40f8b719e2d,0xefdf887a761dc87b,0x3d9d26eccd7e6b73,0x579a9d9786734f9a,0x5cd1e68733fe21cc,0xef8876599bcccfdb,0x32f995f3af9bc43e,0xbf3ae33fc43e8bf,0x3afae7bf7e73f31e,0x64fcebe21f3af887,0xcebdfbf39f9d7ce7,0xe21ca5f88724fe75,0xc86f89fc43e21f0e,0xe077d9e1dc04f887] := by decide +kernel
theorem a4 : Q 32 [0x1b5,0x1e7d7c7cfda13d79,0xe7f4acdc8e479ddb,0x39ff6f1cdf6871a7,0xcdbe69736531ba32,0x97fd1e4bdf4e2e7e,0xc1fe41b94d05fa18,0xde57f209d03e8173,0x6b680f403dfdcffe,0x8983e53fbeef31e8,0xf25e7a71fbca798f,0xc5b7d0959f145c9b,0xf91a7426cac85e3e,0x71cb8b7d1a18cc45,0xe5b0df84bc660dfa,0x413f4edbb90da604,0xfa4d69e3f3e29e86,0x367dfd0c4f0ce6d6,0xf44d1f5e89a3ceae,0x9d094f37b51e7d7d,0xb43a566e4723ceed,0xeda1c68f36546547,0x9c5c7c5afd0957f1,0x43c9af91a7426cac,0x84e3df1c78b5d1a1,0x8cc44e5b0db849c6,0x60d7a412f4edbb90,0xda6047a4d69e3e7e,0xc5329e8714cdc8e4,0x79c63db60ff1f1f4,0x38d0e68cd119a3ce,0x31e8de86a79171bc,0x8c6f43a18de01f46,0xe372b3667a36893d,0xf46d1e617fbda38d,0xf6cdd1d4e6638716,0x7a2a315ccd361af0,0x8f8adc733f1d3b46,0x7379f8e937c78a67,0xbf3dbe29e29c6f0f,0xfa129e6c375bc532,0x194fd787fc5344a7,0xba74253cded8a65,0x3d0e259b91c8f382,0x7b12f438cfe698bd,0x1951e704f14f4253,0xcd86f1cca683267e,0x44a6a3c83e84d318,0x6d0637f163a2a319,0xa0cb61a7818cc568,0x34dd38c64379a6e9,0x35378f5fb6c538de,0x1cdc8e449789fa7,0x18f6d0e36be8de3d,0x39a334466892f18f,0x46f46f46f46e3787,0xfa9e45c6f231bda3,0x366753bd905c79e8,0xa8c577bc1f887cd9,0x9d4ef75bf9a30b15,0xdef07f88fc6329f6,0xf962b71d3e3a768c,0xe7bbf1d26f8e13cf,0xc30c23b299acb7c9,0xd3ca7db861872bf0,0x9e5c766273596f92,0x9c38078700e78fdf,0xb955e1283931e185,0xc6c778a73c39dff0,0x5fbf735e19d36777,0xd97f2fca7db95845,0xf07e0cf047c6d060,0x3f99e3b7e89e8de2,0x99b5bc5347d78a68,0x94e174edb629c6f0,0xe6e472253c1329f,0x6f6c53c6cf365465,0x469c13c53c530de3,0x994f2253c6335061,0xb41b0c78e8bcc668,0x3dd885e063315b0d,0x374e3190f769ba4d,0x4d9a69a69a3b3586,0x1b29cce50dcb8b37,0xb669a68ecdc43ea4,0x3d6b66ece521cb8b,0x36fde6969cd1dd4c,0xdd6666c6f1be4bf3,0x65a4d35eba3a9d6e,0xb6367d66613c539b,0x5bad9d9e5a59ceb7,0x90f0cbf2ce6e3bdd,0x6fe66d6e5859cf07,0xf2e2eb7f336b71bc,0x47baf275bf9eb7f7] := by decide +kernel
theorem a5 : Q 40 [0x2486,0x4920301b38b24b24,0xb3898492490c901b,0x24b24b24cace2608,0xc964964864b24326,0x3293c5f6ca4c901b,0x2932406ce49f24c0,0x1c2c9289f64919b3,0x84686f6486abadb6,0xeb3dbef08eebd3b8,0x47e56eba5d6b375d,0x2ca4d9659c52643c,0x59c59c7331967167,0x149b203c59c5901e,0x399823b5e29364e6,0x93c9e2ce29367149,0xb33111c0f164878e,0x11c0d26867c526c9,0xc87bbc526c90c87,0xbbc724f9648643dd,0xe293b606db819eef,0xbf847e5845e068bf,0x81d30359c0e92486,0x492492432406ce2c,0x92c92ce26120301b,0x24b24b24cace2608,0xc964965164b24326,0x3293c5f6ca4c9940,0x70b65264ca0385b3,0x927c930070b248cd,0x92466ce11a17d921,0xaaeb6dbaf87aa7c2,0x3bae9087cadd74ba,0xd66eba5145145ba3,0x2a2033980d101a30,0xb8d15e880d18580d,0x185ca880d101a203,0xe517db8c06e301c2,0xdc6039666037da15,0xee6dbbf7acefdfe0,0xfbefe11c20f2bbf7,0xd37efa406032190f,0x169375a4c069301a,0x4f901c28b01a4c06,0x9301a4c070b49f20,0x3879673499cd273b,0x39c28349a2d12e93,0x45a29d27ce0d08e9,0x349e4e777d749ced,0x26f3c9e6ee6dbbfb,0x9ef35f81707fcaef,0xef4dfde9bfbd32ca,0x89f158ce581a4c87,0x290d07296c66e319,0xca437d90e59990d0,0x72ccdc6e381b0dc6,0x8b44bb8d16c371a6,0xc8633bd96e070361,0xc0d070361dcdb7ab,0x3de49f0bfab447d6,0xc1efab59eaec72ca,0x339467290d264394,0x868394763394672c,0x2c87290e52192e56,0x5b8d10f2c0dc6437,0x190e26e3d190c661,0x38990e06c32192e0,0x6c3b9b6f567bc63e,0xdff56b3ad83bf574,0xeae943fa1dd0de93,0x81c29309c0d0ce93,0x81a4e069342fbee0,0x70bee67037dc2e06,0xfbc1bed0afcb427f,0x2e181b0f9703e5e0,0xd08eeb81e4e06c38,0x9df5e079381b0c97,0x8a781eee06c381e4,0xe06c381c0d8793b9,0xb6e93ddf7f03f5b4,0x1fd6c1cf5ba6b6b3] := by decide +kernel
theorem a6 : Q 48 [0x1241dc1dc85b,0x91514d160ee0ee49,0x5172ee68f469778,0x3b71c4e26e68f479,0xb8ae8d46e38e3868,0xaca7336de93f87a4,0xfc63e93f25fa4f59,0xccc3ef4d32ca3315,0x8ce52190c87290d0,0x728ec6728ce521ca,0x4394864b9596e34b,0x7caeb71b8d371321,0x8cc87131984c8673,0x6190d067361e3bdb,0x7ab3de31d57abe9d,0x6c29faba7574c907,0x7077248a8a68b077,0x7724828baa7137a,0x3c53c1daaa389b89,0xb4b3a57e2b1c69b8,0x9b8ea668aca7336d,0xd27b99e31e67a67d,0xcbace66147a69965,0x19ca3394869321ca,0x4341ca3b19ca3396,0x16439487290c972b,0x2dc69579606e321b,0x8c871371e8c66138,0x990e06c321a0e06c,0x3c77b6f567bc63ed,0xff56b3ad84df574e,0xae94a7a51c563315,0xa4fc665b818cce69,0x37199cd863325a4b,0xc662b09bed97837d,0x9cdf70b39b0df70b,0x15a49c569be5a47c,0x5673618ace6c3159,0x4e06c38184e06c38,0x1eece6f39de3bdb7,0xa3f3de31d575b48b,0xd6fa75b0f7d6f47e,0x90f48394c968ff25,0xe4c96f347b92d1de,0x4b61c2e770b79c2d,0x1ce8df29fad1ae53,0x79df5ca6c3ddec7d,0xb7abf3df89d568cf,0x463fcd67f30f3920,0x301924325949b2c9,0x2c92ce2612432592,0x406c920364944068,0xb767130070924324,0xe643c9b29364e6fb,0xf5b29325101b4d94,0x992880da6ce49f24,0xa20369e24b24b203,0x2590193192656499,0x59d8a1fd901aa93b,0x9a4cf693a6fbf847,0x97cad274a4d6693,0xa492192036526480,0xd94992036526480d,0x9c93e49803849018,0xc9259659259259c,0x4c24964964964945,0x9c4cc4964964064b,0x20326324cac932b3,0xb143bb2035527734,0x9b6d27c3befe11c2,0x4f2b49d29359a4e9] := by decide +kernel
theorem a7 : Q 56 [0x1a69a6eb,0xaea6ca3ba59a6eba,0xea6cbaca4b3596e3,0x4db9ba9a43365419,0xa9b2182e54182c27,0x29cd872a0cd61e3b,0xefffab3de31d57ab,0x59d6c32faba7574c,0x1dc1dc4dc1dc09c1,0xdaaa314b724922a2,0xca3ba5c920a2e34b,0x70b715165165868c,0xc964bc7792db64b3,0xda0f6fe4be9a0c31,0xec3a604e49027077,0x22a29b20ec2720a2,0xe5dcd1c38078ac19,0xc81383b14b62b2f1,0x2f5998ce1a92f477,0x94db653e1e93d565,0x3a4a6b310785de9a,0x4551ba8d45e28ec5,0x5138a28aa8aa8aa1,0xf3451542e28ed591,0xaa3b3626ab2c5155,0x91aaaa8d466aabb4,0xd78aa8b28b2ba6be,0xe170b473e3bdb787,0x7507e1df12f8c755,0xe1dd67877103ecf4,0x7fb6db6a6cb9125e,0x1dedb1a6cacb25e4,0xd3ed710f224bc9b2,0x1e449782729cd868,0x92cd61e2d40ef36d,0xbccf78c755bcd675,0xb0b7eae979d2aa7f,0xd51daa9f755d35d5,0x5d57534b6bb4f7aa,0x3b7696a8edd51aac,0xb5daaeaaeab2b2c9,0x6bb4cfaaeaee5a9c,0xaeeafb85e3bdb787,0x7a70efc3c63edff0,0xefb97c3b859f674c,0x924313cf0c702707,0x7edae39219347347,0x270762aef2ee68e,0x1f668dc712cee34a,0xbcd1faa39a371c4e,0xa6c30df2fd78ef6d,0xe93f2ffa4fc0fe93,0xf72fa4f4eff35c2b,0xf4d29d74e7a6cb69,0xc74df96d465b4db9,0x6f47807d1e8f47e3,0x4d7a69d33ea3d1e6,0xd2de9b4afa8f4697,0x74cba63d0691f46b,0xe3bdb749ef18f81f,0x4c3a5fc3fe157a69] := by decide +kernel
theorem a8 : Q 64 [0x1b,0x6d0e87421b05a2f2,0x24bc3bdb43a366d4,0xd1a9a24bc3bd1bd0,0x86f22f22e77a362b,0xc1fac564bda345c4,0xd1713b9b6f13f97f,0xc4fe07f13fb97d43,0x871e9a713f4c1d8e,0xe04e409c5549e29b,0x204e483b145513e5,0x53ef0270c65b53fc,0x9c847780714b62a,0x6d4eea6fc4b35373,0x3533c4ebc564b258,0x6a53d21e4bc7792c,0xf64ba718eab25acc,0x45e1bfa6981383b8,0x1383b55470766c4e,0xee0ec77248a8a6c,0x924145cac4e7c564,0xb2586a51d20e4bc7,0x792db64be1e31d56,0x4b59889c36f4d302,0x720ec2722a29b248,0x1383b905173b1371,0x58339027076aa8c5,0x4d9a83153633868a,0xca6536d94cf73355,0x94ff8e5359ccc35f,0x4d30763b52fc1dc1,0xd84d4af076aa8e0e,0xe589c1dc90761391,0x514d9204e4145c6c,0x2dc29c78ac2d8ae4,0xb0d1992c978c725e,0x13c967b41e31c96b,0x341869e9a604e490,0x770baad2f5924902,0x70762ab9d89e7902,0x7076ec19c19c7546,0xed2f541c09eb03c9,0x94db6533de31d565,0x35994fcaf8af0cfd,0x34aaa4f55555d555,0x2da8f555555d75d5,0x5d2daaa47d5df546,0xabaabaa35746a3c5,0x390d521dba9cde69,0x3747bea8319bcef7,0x867bdb6e93dded57,0x8af59dec43f7b51f,0xd348a3b14762a6c5,0x1dab4b14766c4c52,0xd8a28a2ab4b1552d,0xa8cd145155555154,0x3e6ab696c5545218,0xa9374d1992d078ef,0x41dfff47e7b41aaf,0x1eb341885d87a3f] := by decide +kernel
theorem a9 : Q 72 [0xce766f9cc57436,0x6b8add64345b33c8,0x65b45b31c865b71b,0x8dc6e345a2d17eb7,0x1b2fd171371c2dc6,0xe375fadc6e34da8d,0x16c3771e0fd16c37,0x1dedd68375fadd68,0x375faf06edbb1e5f,0xf35f85f5c3ab1f35,0xe24fcd7f09f35f63,0x65bb2bd365b653b2,0x7cb6a32db25cb6c8,0xf2db21d8fea363bf,0xad8dec674da8d8be,0x9b62bb13d07eb623,0xe0ddb7633de49f0b,0xeb7f55f8e7c48f63,0xb1cb2b0fc5633960,0x69321ca4341ca5b1,0x9b8c67290df64396,0x664341cb3371b8e0,0x6c371a2d86ee345b,0xdc69b19dee97038,0x1b0e068381b0f06e,0xdbd59ef24f85fd5a,0xd9eb6237d5acf576,0x3617b09d83ec1760,0x7b01e26bff5fbb0f,0x56c3d5d8d7dfd2f5,0xf3af7f1aebd7d9af,0x3f56bc7d5ecf5763,0xd9aefd76ebaf5d3a,0xe7eb6b975c7ae1d6,0xff9af5bbd8d6dfd1,0xfd5ad9f1af82fadd,0x6d19f5ba56bf4eae,0xc7abf9ad5d69eb47,0x59facdd65eb27c13,0xac7d62eb0f583e0b,0xd5feaf7577ab9d5b,0xf82f56bab3d58eab,0xfd0baadd55f82fc1,0x7a31d54f4cad53f8,0x2fdb6da1d4d976db,0x1a6a3aa24bc3bca9,0x7dae21e449787643,0xd2c0f27292f5a5ca,0x8334b6f36dbccf78,0xc755bcd6783f0efd,0x6e979d3b6dce8742,0x1b05a2f22a97c63d,0xced0ee4da9a35346,0x37b461bc5345e543,0xa31bda3e43663d1b,0x45e4dc7134636f3c,0xded192f14e2be5fa,0xc571bda345a21cdf,0x1dcdb789fcbfe27f,0x3f89f547ea1c3af,0x4d389fc67a4b2c92,0x8a240a0728b2c928,0xb240820e516c4b53,0x42816b039125a987,0x6b6543a89138860e,0x5093982e306d6730,0x70a4b8c971a2db47,0x2fe8df7d1f5ba38c,0xf71873f2cf4a38cf] := by decide +kernel
theorem a10 : Q 80 [0x11b7e836dbc41,0xc6d7c9242980d194,0xd8da785b96266cce,0x4933bd8a8e36401c,0x2e38d8ff25d40603,0x85e0ddb7b36cfecf,0x8792755ecd79f7ef,0x13fecd662b65de6d,0x8f15062b61c51455,0x455456bf9a28ad77,0x14b6ab0d1999b3b4,0x66628aab0d15616a,0x33516a78aac2c545,0xb1dc57dca680e170,0xb473e0ddb77ef6b7,0xdfbf67f92755af1d,0x5ff7ef1dbdfbd67b,0x6db6a6ca6a313c5b,0xdb634d97164bdb59,0xde45faf2313c9b21,0x8cd141ebdca939da,0x283d677136b3e0dd,0xb7ab3de6bd57ab57,0xbdfdc4efab59eaec,0x66b4cd419ad5f365,0xdea680d194d29d4,0xdaae696f5bd9b330,0x1a8cd99eb53d4d95,0x197164ba9d4c070b,0xa9b8d97f539667a8,0xc070bc1bb6f6763,0xd9f29f24f85fd9ab,0xbefde26fd9ed7e49,0x248a385bf6d71db2,0x491472162b53f54e,0x26da5feb41e33bdc,0x6c678e3a9fad0751,0xdf5e30dc6c3a9eec,0x37cb46fe0ddb7633,0xde49d56bb75d7b51,0xda7e3af12fd8fa72,0x44df8efaf0b7248a,0x8a68b2665b69bc2d,0xc920a2ea9b8d3713,0xbebc4dc4db4bd54d,0xc71a6e38ea669cca,0x7336dd8cf733c93c,0xcf4ceba75cfccc4a,0xf6359b49da3e9b2d,0xb45cb6a32de4cb6d,0xf2db0e16a385cee,0x16d074dfad8be9b6,0x1eed0793bebe0ddb,0x7633de49d56b9756,0xbfcd9fff359c9137,0xb7216e454534593,0x385b924145d538c3,0x89b71a6fd6cf789b,0x8cef8aa6d46e34dc,0x71d4cd3994e66dbb,0x1f0e6792799e17d7,0x1eacf998e9f28eb3] := by decide +kernel
theorem a11 : Q 88 [0x2,0x38be4713c85b25ba,0xaeef5b6492373e38,0x7c5576b2451c4dba,0xd178cd764fc1982d,0xd51bac3d5060bdde,0xa9347fe0df09f633,0xde49d56c0f603b85,0xdc1e3d715fd8d672,0x671071370b72c4e1,0x6e49216c96a8b28b,0x24853145c6c8a96e,0xacb725d4d0192d0,0x783741b6e267b41a,0xae26bff418ade27d,0x355c0eaaaabaaaa5,0xb51eaaaaaba03755,0x7546ab7ff501faab,0xaa355d51aa9b51df,0x5dd6a3560643d526,0xf3c9a3df541a4de7,0x7bbebdedb7633dde,0xd56bf759bdec79f7,0xb6fbb0d662ccc541,0x8a9b14b6ab0c52d9,0xb1314b628a28aaee,0xc554b6a334514555,0x15456bf9a8da2aa5,0xb14865b152729a4b,0x192d0783741f07e,0xc67b41aad86b2f41,0x8f1f26b334d34dd6,0x5d4d94b74334dd65,0xd4d96596266ccdc6,0x6eb933516ccf3656,0x639a9b218ce5418c,0xef72a4f272a0f5c9,0xb0db7ab3de49d57a,0xb593b0c55fab59ea,0xec71bdf2497b8de7,0x91514d1616cd71b8,0xf05176b22ad0f8e3,0x647c8a393315462c,0x2f44f5998cc16690,0xd1df8376dd8f8792,0x755d8ec6be75878e,0xfc52f6359c2d96db,0xbf0b72486b91514d,0x1630e16d52da8efa,0xf0b6e32dcedbaf0b,0x70b66b9051754e45,0x4b71c65b8e3a99a0,0x325a0db683c93dfb,0xcf683c0faf7d60e8,0x3147dfbd67249246,0xe7c2dbaaeaac6e3c,0x933bd8aab0f6b245,0x1c4dbac38e3643c1,0x982c551bac3c8305,0xdef549b0f06edbc6,0xb9ef24eabc6baf5f,0x1af63ad8a1f1aeb3] := by decide +kernel
theorem a12 : Q 96 [0x249249,0xb4944944478b3832,0x456ca2c9b5945936,0x92492892e3671651,0x64b8d954971b2692,0xe325164a36b4592c,0xa2c971922faca2d2,0x73b25c68c6d945a4,0xf2648cd171311a2d,0xc6230d88f06230d8,0x8f06ca2d16897651,0x68bf5b28b45b0d92,0x1a2e27736dea9cf7,0xaa7c0bea9ddbf8df,0x17bea9e9d53ed1f5,0x4f48a28a2bfdc584,0x587db557f78a5b45,0xda28a2c22c2d57da,0xafe715fbe6b8c57e,0xb8b0fafcf1557e38,0xa9b45cedc6fbff54,0x6a30de0df6e8b7d7,0xa2df4f736dd27bbe,0xfe05defeed71f78b,0xbe9a69a4d34d34d7,0xcf9b3ba986f5ad9b,0x137586e5d59be5f3,0x4d37566dfbf5c5be,0xbab3767290e5d59b,0xb335f2e6be3ea75b,0x375ad9af87d53bdf,0xcd969377beebbfb9,0xcf5753d5e35dc7cb,0xadd4eb7abf9baf56,0xebd5ebabd5fcdd7a,0xb75eadeeef6f7b3b,0xd7deaec3adbd3e76,0xf47bfbb0efeff379,0xff97de6ef2fbfbbc,0x9efeef1fbf7bc5ef,0xef7efbfbd37ef787,0xd6de0eeffadbbddd,0xdeee776fbb5f35ee,0xcfa5d8f807ade0bf,0x5fab75fd6eb6917,0xade1ff05f7f7447d,0xfdf05f7f7c47e0be,0xfeff3bfbe1be399d,0xcbf1caf238be2ae0,0x714d1637be48daf1,0x456c3e35abf2f71d,0x6e5b757c6e7c753c,0xcdd3e2a8c574bba3,0xdd0fa266b9fe67fb,0x915693c673b2de4b,0xa9a03487e0df06f6,0x33dd8ec792755b0b,0xd6ae3e716fd8d671,0xcef0b71cdf106aa8,0xe20cd89c41c733b9,0x7e491514d1649051,0x71b22ad1f8cdf657,0xc9753406907c1be0,0xdf06edbb1f0f24ea,0xb613ad3c7be2d7b1,0xace395e43184e389,0xe2a29a2c92f71c9f,0x20a2e96455370e69,0xb9147136aa8c54d9,0xacc71536c3f199a4,0x329ccdb7633dccd5,0x733e1fb07d68f331,0x67d8d670b6e4771f,0xc2dc71bc2daa5b51,0xdf5e16c565b89df5,0xe16e486309c8a8a6,0x8b21ae4145c1b915,0x2dc2d8acb743653c,0x1586cd0192d07927,0x41e13ec67b41e49d,0x82eb3f418b1f26b3] := by decide +kernel
theorem a13 : Q 104 [0xa0502814002888,0x5028140a00144,0x4081454d8140a051,0x57ff922825160b8,0xc0beb0c0a0555862,0xb7b25160b8c0b15,0xac564b8c9719adb3,0x4f66aacd7cb9b047,0xa98c9cda72cfd314,0x5145161161f6d545,0x45da28a2c22ccd57,0x1aa29ae3f454daa2,0xa6e00e8b7eb8be98,0xc561aaa31607f13f,0xda2f26e325fa2c0d,0xc37cb493a2d17736,0xdd27bbefaae05f02,0x71ff8c7e9a69e980,0x517760500410002,0x8880145898140100,0xa001444092290e26,0x5028a9b02802884,0x8a093982e302c56b,0x1592e325c66b6cd3,0xd9b7df374ce6be3e,0xa6317369cb3f4c51,0x4514517db55518a5,0xb45da28a28aabed5,0x518b0b35c628b0ab,0xf15368b7e78a8b,0x71faa3518ac30dc0,0xd868b61a2f27fd7b,0xffd27bbefe11eb6f,0x7adc07eb74d6fa6,0x140a00a2080014,0x4400a05004028005,0x110205158620b081,0x5561882a6c915170,0x170281454d8805f4,0xa2122824e60e02c,0x56b1592e325c66b6,0xcd3d9b7df3770e6b,0xbfea63f7369cb3f4,0xc514514517db5551,0x8a5b45da28a28aab,0xed5518b0b35c628b,0xfb00f1516fc7151,0x6e3f546a315861b8,0x1b0d16c345e4ee6d,0xbb19eefbeabadbbd,0xeb630fadd8eb7d30,0xa0500410002888,0x140a00805000a22,0x40a2c4c416102fb,0x130292290e260502,0x8b007100a00aa922,0x824e60b8c0b15ac5,0x64b8c9719b7ff34f,0x66df7cdd339aeefa,0x98c1cda72cfd3922,0x6e16e491514d164c,0xe16e49051754e26e,0xf7fb89b5536a3beb,0xc4db8d3713bebc4d,0xc4dbffe2a9b8e34d,0xc71d4cd3994e66db,0xb19ee6792799e99d,0xf0eee7998bfec6b3] := by decide +kernel
theorem a14 : Q 112 [0x499c,0x41c4dc2dc09def37,0xb6a96d470b72c4e,0x16e49204c9715165,0x16490a628b8d9152,0xdc1596e4ba9a0325,0xa0f06e836dc4cf68,0x355c4de8e831afc4,0xfa605000140a2080,0x144400a2882c205,0xa22040a201401,0x44245020b0814585,0x8543ec0aaa8c4166,0x68d06524860e02c4,0x23497923324666b6,0xcde19aab36935e6e,0x40f1a79b49cd6605,0x1615e05000144100,0x2888014589882c2,0x5f6260502aac310,0x52d922a2e14e0502,0x8a20140028881028,0x8050051091412030,0x70162c4664b8c971,0x9adb36fbe69ecdc0,0xf9af2f0d8d1cda72,0xcfd392490c864166,0x9219244c514c77bd,0xa432191588c320ee,0x30c5358a3b89fef7,0x389628b7bd826433,0x796df27be557cd35,0xb95eae979acc5850,0x7fb1611613e28a2e,0xa6aa294e534584b8,0xb0cad337914554d5,0x4b629a6ea2aa2b8e,0x162ca2cce5d59603,0xd6e6dbd9c23f67c3,0xbefaaf6633fbf7d3,0xb3598843bae0fe05,0x10770008200730a8,0x150106f0289eb0c1,0xa2ccc2bec4c222cc,0xd60d994013d89834,0x7be85422990e3103,0xec07d81717d8c407,0x8ea1501ac5f60385,0xe2fbc407736de2de,0xcf8b7c4bdf7d578,0xb7793e2dc80f8b7a,0x716eb31451451457,0x555626296f554514,0x514b6aaa6ca28aea,0x8c555462a6d16fe7,0x1486335546eb0f54,0x9b0cd4190e278376,0xdeacf792755eade3,0xf5b19beaec7ab59c,0x82fc41c82bc92409,0x80d194d904f85b93,0x3bdfee4cc073351c,0x99cb1336672431de,0xe0a8e36401c2e38d,0xfbf25d4060385dcd,0xb7b3a767c3befaaf,0x66f17bf78cbf66b3] := by decide +kernel
theorem a15 : Q 120 [0x502882c220b08f40,0xa05562620a834430,0x2814500410002888,0x20140028881028,0x8050051091412030,0x70162c528e4ca4ca,0x6dccd6d9bc335566,0xbdbc84e38f36921a,0xcc0a00a2882c2200,0x5110000a05100a0,0x144408144028028,0x848a04161105847a,0x3d02aaa31054da45,0x8f49218380b108c5,0x64a27c9219adb34f,0x66aacdd3b9af67a9,0x8e1cda69e9814587,0x78140a2c39c41610,0x2fac302815561882,0x96c9148713028005,0x1441000288800288,0x5000a22040a2014,0xa0510916d7fb824,0x860e02c588cc9159,0x22b36fbe6e13cd3d,0x9b7df35ebe1b1bf9,0xb4a2fa6050050051,0x6103d0288292d000,0x4028140a00144408,0x144028140a00a212,0x282486082c7a3d02,0xaac3105bda0d8233,0x2c4231592332466,0x6e13cd3d9aab35f3,0xe6c37ea637736939,0xf4e4324324698a28,0x4d37ad9243219051,0x7690c86456230c83,0xb8c314d628ed379b,0xdce258a2c35f02d2,0x7e4305f384fe4f7c,0xaaf9867907c6df33,0xa5e6b390c8643214,0x5a72192491586232,0x49051427b48ac461,0x828a5bda96c066f3,0x73e5b7c9ef95594e,0x573ba5a7d310c700,0x820b7d0e8550004,0x1a801510bf0e801a,0xc47a20f40f40bec4,0xc7a1511fa0469311,0x82c3bea119cd2693,0x70efaa31e8b7b41b,0x119cc677b11c0c46,0x93a9b6e93dd4d575,0x37abd4c82f5385bd,0x4e9e5f4c51451451,0x61755d6d14514555,0x556262cccd94515d,0x518aaa8c54de0dfd,0xe290c66ea8dd61ea,0x9361ea8321c4ee77,0xffb19ef24eabadbd,0x3eb6367add8eb6b3] := by decide +kernel
theorem a16 : Q 128 [0x3019,0xc879349bad26034,0x980d27c80e14580d,0x26034980d260385a,0x4f901c3cb39a4ce6,0x9345bebd268b893a,0x4f9c1c47d273b9dc,0x43ee6dbbfb9ef35f,0x817223caefef4dfd,0xe9bfbd2030190c87,0x9349bad263b01c29,0x301a4c068b01a4c0,0x6931d80e369301a4,0xc07cb39a4d067385,0x273b39a4cc68b7df,0xa4d16fa749a2e22e,0x939dcee21f73bffd,0xfdf12f9afd0390fe,0x577f7a6fef4dfde9,0x28a050050001444,0xa00140540a20b1,0x740ca05028a5b02,0x8145f58540aac2c0,0xaa9ac416168d04d9,0x7160000510914016,0x204d641581c6c26d,0xccd3d9b49aab3657,0xad26d243598140a0,0x5028540a0554d620,0xb0a340a051400000,0x2888000000511020,0x510914016204d,0x641581c6c26dccd6,0xd9bc335566caf5a4,0xda486b3028000a05,0x288801450000,0x28881000028848a0,0xa050a8540aa9ac4,0x16668d06502c409a,0xc82b038d84d6d9bc,0x335566d26caf5a4d,0xa4e6b390c86441e4,0x920b3490ff90c31c,0x998aa31667b93799,0x218e0a9b171b22b1,0xc70b82bee67b5658,0xf5b9b6f674ece9b,0xefaaf672bbf7d3b3,0x598a28a296c51551,0x55358b09a28a28a2,0xaaaaa6b16166b8c5,0x15d1554d8b0faa35,0x19a2b41a4d266f22,0xb29a0f37336ddfdc,0xf733c0fcce577ba6,0x674e51e9028a0502,0xb088218e00a2200,0x502014584f810770,0x2882c15d0328140a,0x2c3dc4161028b0b0,0xa8f5f7eb02ab1310,0x599a341365998144,0x28028848a090183,0x80b16294f2652653,0x6e669ecda4d559af,0x772178e5cda487d3] := by decide +kernel
theorem a17 : Q 136 [0x242f,0x391bc8648be49227,0x9243e2cd242e42f2,0xf908aa3a9c2f3ce,0xa71b9218cc62d4f5,0x4e401c15f6c77d53,0x8b780c07736ddfbe,0x40f7efc4bdf7f02e,0x4a724fdfbe9bf7d2,0x28a28a6b14554554,0xd62c268a28a28aa9,0x6cd66a228ae8aa9a,0xc585555fcea9ac58,0xff9a8c59d2693379,0x96778bbffe2cf78b,0xc0b925e577ba7174,0xdfde9161161163ee,0x28a2c7bd539aa284,0xcd1458f38b0aa631,0x616e379d4e3628aa,0xd4d52d9acda9d4c5,0x5455457efb8ea715,0xf0180ee6dbbf7d37,0xefe1df7efbe48f95,0xdfbe9bf7d3a1d0e8,0xefeda3ae69cd1c8e,0x9e8de84d31e8d80,0xd47a37a378da9a35,0x34497cd4f00f38dc,0x6c6f4768c070b01d,0xcdb789fa713f4e27,0xf02e487cdfdfbe9c,0x4fd324813920ee04,0xc59a48e7c920ee42,0xc5a9ea9c84c7ec31,0x8bea8df9ec5fc1b5,0x1c6f17e2a6fd51c4,0xe38f8a61b51c6e2a,0xfcbe5c6db749ee37,0x81f8d91be371bfa6,0x9d43d2aaaaab4376,0xd75574d6ac3aaaaa,0xae80dd55d35ab0bd,0x407eaaac2a37557e,0x3ba9b5636e1b45c5,0x3d26939da4e76934,0x1dedb77f73ddef03,0xe46795dee9bdd37f,0x7a76da35fa1d086c,0x168b05a31a7c5bdb,0x43a366d4d1a9a31b,0xda3d1bd086e37917,0x9173b71befc5783f,0x58ae37e345c49d17,0x117b9b6f13f97fc4,0xfe07f13f19fd4391,0x5e9a713f4c65e31e,0x9b2dc61e2fe5b519,0x6e2ee5bd1e8f47a3,0xf1c5be2cf15fd1c5,0x5f46a3c5fe8e29e9,0xb8a3c4fd06fb7623,0xe3bdb749ef18f92f,0x89bc4bc8be44fa69] := by decide +kernel
theorem a18 : Q 144 [0x2432183b,0x908a6b90ee643218,0x64864166924828bb,0x48ac145657ed18f0,0x180f9b9f2dbe787c,0xe05c9af2ba69a698,0x70af084e1a1c30c2,0x3b1d9ae1e611dc89,0xcd71efe63ae5b7fb,0xb29c971af8c3e4f2,0x7937c0be4df09f90,0x73d933fbdf907c83,0xe41f20f077241dc0,0x98ec59a49241dc84,0x5571b241dc84779b,0x760bea8f06d4629a,0xd535a6f37b934d65,0x3cda4d264b6d92cf,0x64bc0bc6c98e4b93,0x7d34d34c86430c72,0x1154721cf390c920,0xee04c762cd249243,0xe29cf1ce4b60b696,0xf02cb6eb7594ee65,0x3bffd27b29e07ca7,0x2ba69a6914514535,0x8a2ab09acd545145,0x155555358b09a88a,0x2ba2aa6b16135e6d,0x555fdea9ac59339a,0x8b8bba4d266f32ce,0xf177ffc59ef17817,0x25fcaef74e2e9bfb,0xd3b6dcec69a8c2a3,0xdb634d451479d0ed,0xae3516c974518d3a,0x3ce92fa4d268f3ac,0xeda6db699eda7817,0x25be6fefef4cee96,0x9d32192432190c82,0xcd2430c828bb46e4,0x73e2b20ee495c535,0x8b24fdce8d8a2b23,0xf6d1a2d17cb6f9e1,0xf3817e69257cae9a,0x713f4c920ee483b9,0x8b349218cc62ab8,0xd920ee42ec15551e,0x37c629ad535c4e48,0xfb934d71b91fa4d2,0x64b6d92cf64bc0bc,0x6e564ba6fef4ece9] := by decide +kernel
theorem a19 : Q 152 [0x14414,0x4194144901828922,0x80cd60c4612700f9,0x6230828a2082282,0x9209228309c0c04,0x1041241245071381,0xc082c820c149259b,0xe4e071381cc80c13,0x5901b20301dcc06d,0xb01f0c07817287e6,0xfd27480f68e03a41,0x94104114119ca482,0x48a0c27030104104,0x1941449049141349,0xc09a0820ca0a32bc,0xf104182922375938,0x10d93810d9203640,0x6437993807c826a2,0x532700f904d44a78,0xa4c10de293c52643,0x6d90f2fe43c0ba2c,0xa0e4395fc0e921ed,0x1c874828828822b0,0x5125260a248a0379,0x8311849c03698311,0x8410410450467292,0x9228309c0c04104,0x1399209228273270,0x26820e2083052712,0x1938105938105e2e,0xb04178a4f1499cee,0x673bffe0f2fe73c0,0xf9cf37f83a4e7b47,0x39d228a28a6b1455,0x5535184d628a28aa,0xaaa9ac584d44515d,0x14de4584d79b5516,0xccf3791656e6a329,0xf379750693499bc8,0xf979e6f16dbc59e,0xf1781727fe6fefef,0x4e2e99dd3b6c6bd8,0xd351461db634d451,0x479d0edae01f38d4,0x5b31d144968f3a55,0xe93951e75c9b4db6,0xd33db4d564f7cdfd,0xfde9c9acda74e874,0x3a54fb684d39a391,0xd0e8de84d31e8d80,0xd47a37b1b5346a68,0xf3aa78079c6e365f,0xa3b46038580ee6db,0xc4fed1f13fca7c4f,0xe05c9df9bfbf7d38,0x9fa76db17a1d086c,0x168b05a329fc63db,0x43b936a68d4d18de,0xd1e8de84371bc8bc,0x8c6f68d179371c4d,0x18dbcf37b464bc53,0x8af07eb15c6fc7b4,0x68b4539be3b9b6f1,0x3f97fc4fe07f13f2,0x97d43939e9a713f8,0xcf90c32190c1dc16,0x69219248bc5163ef,0xb477e4321870af07,0x70c728f9438a6b14,0xc70b93fee718e272,0x77915828acb7da32,0xe0301f373e4f7cd3,0xce05c9bf2ba69a69] := by decide +kernel
theorem a20 : Q 160 [0x584584,0x597f8a28aa9aa8a6,0x8a2cbdc5855318b3,0x355462cce5699bc8,0xa5b155355358a69b,0xa8aa8ae3858aa8b0,0xb9756580f5b9b6f6,0x74ece9befaaf672b,0xbf7d3b3c67800001,0xd1680051100000e8,0x180051aac73857d,0x13db5fa00f558078,0x147aab0d5add61d1,0xeaac302ba9b1eab2,0xe741bb5bac8713b5,0xdaed7cbb582ea6db,0xa4f75355d4ca8f53,0x977d4e9a9d3b0fe9,0x8a28a28b08b0fb6a,0xa2a2ed1451611666,0xabed514d718b2e71,0x61f5862aa2a6d171,0xb7155518ac389df5,0xd17937192fd358ac,0x30dc0d868b45dcdb,0x749eefbeabadcb7e,0xb653fadd35be9c86,0x486432482cd24860,0xee0a2ccf690c860e,0xe4b5c5358b0bdcee,0x6456230c14599ec3,0xb019bcdfff9c4bf3,0x4f2ab29bcaefdf4b,0x4d66248441008200,0x40101242c490882,0x140ab2c20800900,0x48410192ccc40040,0x1830002a42924ebf,0xfe967ec4bebefed3,0x3e297e59e9cb3acc,0x4100a00a05000022,0x51616059081458,0x44100a4a20b8c0a2,0xccc0a00005150235,0x2922cb330280055,0x4914011035325c64,0x9b7ff36937866df7,0xcdbef949e566d396,0x7c67a8a2c9659248,0x140a8b6963ad2159,0x451625505c6b2c92,0x40820ecb5581c8f2,0xb244e01839020d4c,0x150971928dffd1a5,0x1f07a3a474702e51,0xfcdfe59e94690514,0x4144114194124124,0x506138180a208208,0xc9040648a0e4654,0xe4e0723c828828a2,0xd30650456fbf5920,0x325101c2c914066b,0x7224b2700f90723,0x13041641060a492c,0xe7270389c0e64060,0x9ac80d90180ee603,0xcbf80e901e05ca2f,0x9bf49d203da380e9] := by decide +kernel
theorem a21 : Q 168 [0x266f32f8d94e36,0x5399394fd65385fe,0xca7db98f94e37b3a,0xdecf57b3d5e1bca7,0x98f8dc6f00f87f97,0x7c6f28f1bf8dc2e9,0xd0bcceb7f380fb3f,0xe1783fc47c2ff7fb,0xade0feb7f3c17d31,0xbcc7faefaf87fd07,0xccf0de2498b88201,0x402010040493312,0x4224844028156584,0x9331001200900188,0xc71c2c412000c00,0xa90b8e759b7a61f,0xb12fafbfb70f8aef,0x4d3a5f5988201401,0x40a00a00110028b0,0xb02c840a20805051,0x580a05000028a905,0x40a08ae3858140ba,0x8008a00892ec946b,0x6cda4de19b7df377,0xfa5f959b4e97f19,0xf0c30c38571d84cd,0x70f30c308ee166b8,0x5f31b31c2a385e79,0xb853701767b94e36,0x9779dceff6dba4f7,0xfbdc395be574d39c,0xfa42aa8540740005,0x1100a8000602a050,0x2ab2ff4480c2a155,0x6861d1ebefd61d02,0xab1302ba6b02ab13,0x5a92880da6008ab2,0xa800502815132b2c,0xb20364dd6e7a9ef5,0xa7555959e57ad3ad,0x293e98542a1d0a87,0x42a0574d622b0ad4,0x2a15540000028880,0x502a2401156,0x55000a0502a26565,0x96406c9badcf56de,0xbc3d55655f95eb4e,0xb4a4d661d000b5d0,0xa2200001d0a800,0x50aa6400e855d518,0x8ee2e803d028f532,0x430e85554d815d35,0x85554dad590190de,0x78e38a4f10582db6,0xb3d82d57532ab82,0xe60e0ba4174c0fa6,0x15000542a0000511,0xaaa0000502aa5b,0x448022acaa03a1f6,0x1d02ab0b02ba6b02,0xab2f75a920300502,0x81512336596486c9,0xbab6f5e1eaabd692,0xa7caf5a75a5d78cf] := by decide +kernel
theorem a22 : Q 176 [0x4,0x10410483b1242051,0x161048000209271e,0x200002080242400,0x180054568fa4a814,0x2a2c2b2570ef15ae,0x79b7b879578b5fa6,0x5f4d23359c86430c,0x721863813154721c,0xd390c938f8639077,0x59a4920a6e36409,0xdb0661382da5bda9,0x6d27a94ee653b9d2,0x7b29aaca72ba69dd,0xacc0000028144150,0x281400288810,0x28a00144245003aa,0xa8c0a20b38740ea1,0x50eaa6b02aa6b105,0x9bfa341d46713118,0x2b020b36ffe69ecd,0x559a5a73664f53a4,0xda4e6b3100020800,0x82008090010497b0,0x1212000c1639e041,0x24ddc483b124d7c0,0xa26deb2d40545687,0xa4a8142a2c2b2570,0x4c46b36f70f2af53,0x8b3fa63f4d22b59c,0x8507fb90c9b3c924,0x166926bf21863933,0x15466ccf34cde65e,0xe431c14dc6c8038e,0x385c15f70bdab2c0,0x7adcdb7b39abecfa,0x4f7df55eccb2f7ef,0xa766b31451451611,0x61f6d54d62c243b4,0x514584599ab2aa6b,0x16666ca2cb9c587d,0x155618a9b21c4c5f,0x4c62c4c87931992f,0xd358b7b0dc0d8643,0x8990da773bffeacf,0x77dfc23eae69f5b2,0xc7eae9d5f4e18618,0x4770a8cb6d32dc30,0x8ee666b99f3cc0fd,0x36a34dc2e38f0a8e,0xf77d78992d0793be,0xbe0ddb786f3de49d,0x5734799ffccb0f86,0xf598ec76131d84c7,0x6a32dc4c76131d84,0xc765b6592d97a38a,0xb8ed47a389a6d461,0x3c53c4c268361df5,0xf1dedbcbb9ef18ea,0xbcbbacf11e57fa69] := by decide +kernel
theorem a23 : Q 184 [0x20805,0x140a001100288,0x20141456028a0015,0x54800011405454c2,0xa0546a340892ec94,0x6b6cda4de19b8473,0x69d2fcacda74bf8c,0xf59659646ac0a2b0,0x391e54d0a492d920,0x50394492c9026e49,0x224540e51234104d,0x729a78f8820e5aa,0x37346ffe89ed155a,0x32bc1d24359a34ed,0xb6c6e476db1a6a28,0xf3b6b8066bc8f3a1,0xe73669b1345125a3,0xce9ebf33cf49ca8f,0x3ae4f9c9bb4db6d3,0x3db4d5660f95dfde,0x9c9acda74c924864,0x324f1c59a4921933,0x83b82ebb5a1cc07c,0x86421c15e2be0a9b,0x5def34c172325e2,0x9c5c1cee26d67d23,0x5c8c860bb9b6f1a,0xe7bd43aaf1af3bfc,0x6b981f574e35d67b,0x438978dc59a8e474,0x3a76f8ddc80f73b1,0x4cd34a68a253479d,0xeb80791953e9656,0xafa38760345b9ad3,0xb9b4f2fed3a748f8,0x172ffe6fe9a5a7b5,0xf5372a6851bb9596,0xab032ac0a285d0a8,0xa235248d34140a15,0x4ebd4511acda8d49,0x2c0a04dc9328139a,0x594414ab27352dc,0xe5bffcb4cb4e91d5,0x72e6fdf74cbb5fd3,0xb7db73a1d09b3af4,0x723a1db9d0ee4da9,0xa353479d53bde45e,0x46378d6698f46d16,0xa371ce9d18dbcf37,0xb971b8daae8ed1a2,0xd15e6dcdb789fe1e,0x27f02f89fa4bef9b,0xfa69c4fed1c48201,0x90762008080082,0x926ce06a96a2090,0x26209273e241d892,0x72e051ea4f26b257,0x5a1890006001515a,0x4e92a050a8b0ac95,0xc3bc56b9e3dea72a,0xf16df4cde9a466b3] := by decide +kernel
theorem a24 : Q 192 [0x82c220b081,0x40a150281552d815,0x1a05105844028a00,0x4400a208050515,0x80000aaa400008a0,0x892a4a36e66b6cd,0xa4de19b84796566d,0x32acc4161100a2d0,0x5c01450008801440,0x2c840b21100a0a2b,0x5028005152000,0x4501506854414c6,0x8d02811274946b6c,0xda4de19b847374ee,0x33959b48cd660516,0x81e20b08145a0381,0x46a050a814115c70,0xb028820140145000,0x880144100a0a2b00,0x2800515200500115,0x58f7802246928dbe,0xf9b84f36937866df,0x7cc5f2b36901e33c,0x45476205559ff800,0x7aa802a0151041a8,0x560ec0aaccc1956a,0x150285454800a,0x815599800aa0001a,0x4e8540a2ccd1a9dd,0x596cad5b7ad3af0f,0x5c238ccc4facfdf5,0xa466b310585882c2,0xd1616051a8142a1,0xd1426a5028820340,0x3d54075013e7104,0x6832a3400307454,0x8000139801149565,0x4b7396fff2d32f0e,0xfbeab9656fba6559,0xc09c6f26f204cc72,0x4b604d1902663902,0x72415dd241614d1d,0x20aeed6c44270166,0x96ca77329ebde174,0x94fede53c23987e5,0x6f3598140a050001,0x40a00110028b0854,0xa0b8d54c0140a05,0xa2a4000282280,0xa8142a0505c68d02,0x24bb251adb369378,0x66e11cda74bf2b36,0x9d2fe33c59f78a28,0xa2c22c2acf9d514d,0x14514b62c22ccd5a,0x9aa29b53a98aa8b0,0xb8e3ce2aa63167be,0xaa8c585b8de753e5,0x51609ee3a9a7bc87,0x53b9b6e9e1df7d57,0x4d261795d34d38cf] := by decide +kernel
theorem a25 : Q 200 [0x24,0x8441000208040101,0x402815658482401,0x200006010402871a,0xc8d0054852566dea,0x2fec4be55ea7193f,0x2cf48cd67a98f13a,0x5fe89edebedb6a5b,0x9b91c8ecf76f67db,0xd4afdb336fef2ecd,0x1d5cbb3db6cf1ae6,0xca8cbb27fb3d77ec,0x93d967bf7e4767b7,0xbe6e2defde88cf0e,0xfb0efb3d77a4c664,0x3d9ebf790f666ece,0x94e7ba4fd25e91f4,0x87a3fcaefef477bf,0xbc4f5786fa37f6e8,0xcfdba2fecf1af95f,0xd63ecefefb3d5ecf,0x6798fcafe35e61f7,0xf7967dfde40fb3d5,0xd3457c03eae0ced6,0xfd5e35d41f8d7cbb,0xe57efef8d7d5fcef,0xefb77d5e1bf5786f,0x92490c864c98b349,0x243267077057dc2f,0x6b0c7218c39ecc1c,0x7fe0aa3f58713beb,0xe2982c9629afd61e,0x5b0f16a078182ee,0x6dba4f77df55d6e8,0x9f5b323d6e9adacc,0xa2c205028140540,0x10531a0051040282,0x8a340a2d11c0a050,0x28541a151058da35,0x1a00005152000045,0x4495251bfdf369,0x3693693708f2cacd,0xa65c67c90c8641dc,0x14509c38590c8643,0x2183b93b14d6298d,0xa7937dcee6490517,0x691588c305160bfb,0x54ff80f5e6e7cd3c,0x9ef95598fe5793a5,0xa6b3104028a05015,0x4400a208050515,0x80a050a8340aaa35,0x1a05028b43f0a8f4,0xdc1f854416368d42,0x9be3000045004495,0x251b733693693693,0x708f2cacda65c678,0xa2c22d05c5567fe6,0xaa284cd1459f78aa,0x8b09f94de451686e,0xa9b42f54d62d09cd,0x3683fa8aa8a038fb,0x8aa8b0579754fb80,0xf5b9dce93dd34df7,0xf3be63795d34d3d3] := by decide +kernel
theorem a26 : Q 208 [0x2484412557c09,0x80202082484490,0x8140ab2c00820900,0x48000180412555c0,0xa22c2002a4292b36,0xf525f625f2af69df,0x1a1c8748cd6624aa,0x7892112551c41040,0x310192ccc412422,0x804804010104908,0x140ab2c041200901,0x60b227000a90a,0x4ad7dfd84fd48fd8,0x97df77c67fa69956,0x6241d8824a9f8004,0x8020208051aacb50,0x482431880240082,0x499800c002a92a05,0xacb0b592bab2d95,0x9b7a90fb12f9578d,0xafaa6e93a466b312,0x54bc490892a4e208,0x2014458412422080,0x120080820141ab2,0x34012009082000c0,0x5029cdafeb214d5,0xfb2b5cf5fff51ff,0x625f2af1b3df74ca,0xb3951fa8bd43e4a8,0x398e482cd218cc72,0x53fe482cd24176d2,0xbb639c39c87e1cc,0xdb9dcee79b7a5bca,0xe9db3df7d574d34a,0xcc494f7124224858,0x82082080ca2091e6,0x2080002082a02080,0x5168a53596004803,0xa9000030002a4292,0xb5cf36f51df625f2,0xaf19dc074cab3125,0x3bc4100020804010,0x124205153596a041,0x4120090100060b0,0xb0208050e3591a00,0xa90a4acdbd4afd89,0x7cabd4e7c65fcb3d,0x23359ca6fc924321,0x9059a481390c99c8,0x2d4f6b2428b8e390,0xbcee41f218e4cc54,0xdb8e179a7af22c1b,0xdaef816a174582ee,0x6dba7877df55d35e,0x99e6c732bd34d2b3] := by decide +kernel
theorem a27 : Q 216 [0x10c30c23b84d65be,0x618611d8ecd6cbe5,0x97a3b0fc2a386270,0x96c278a78984d077,0xbbebdcdb79773ddf,0x7d5797759e23e574,0xd224844958710410,0x41218c0a22c20820,0x141ab23449617104,0x12583c412545c0a3,0xd46c0eb214df1802,0x4012000060005485,0x256b9ea63eaffec4,0xbe55e35f80e99567,0x2190c86430770c70,0x8a6b8f3dcce64321,0x90c861c2bc1dc31d,0x4bea1e29ac531b4f,0x26fb9d0f38579241,0x45da456230c1610e,0xd97daa8dc07af373,0xe6befc9ef9559bbc,0xd6f4d2d359ca77c8,0x459d9a83cd335072,0xb0f24af7c95e7151,0xaefe34b724d1e03c,0x5371b200e0ade705,0x75bcf6aa301eb13a,0x5fd75eb9f13c4bdf,0x7d5713357cee989a,0xce186186b8e3badf,0xd6dcd6f3ad7f3ce6,0xe184768335ccf9e6,0xf73179dc30b91bc3,0x1383fb63da77b517,0xceef75a7acfe1bcf,0x77df559b9cd4f4d3,0x86f5989211048201,0x401010402815658,0x410480506ac8d104,0x95971049517028b5,0x1ac7ac8537c60000,0xc000a90a4ad73d4a,0x7dd27d4e55e34f80,0xe995672b0f21955f,0x92a7f29fe2cd2537,0xe0a6c27f1bcc957f,0x8639577151ab7e36,0xacf200e00e45f058,0x3bb61f6aa2701eb7,0x3b9ef5cf74d3fb75,0x59b7cd2f4d34acc4,0x9089211041218c40,0x288b082484412000,0x4010104028156580,0x12009000030002a4,0x292b5cf36f527f62,0x5f2af1a3c074cab3] := by decide +kernel
theorem a28 : Q 224 [0x2593e48,0x6432496471669219,0x339204e0b53c6c9a,0xfc8454da2e179a66,0xf326ef1f71c72578,0x2bee17b565bef5b9,0xb6f67c3d9d8fefbe,0xabd99c7e9a766b30,0x28104000a0500088,0x805028a00142040,0xa208052510700050,0x48a02a1160554b68,0xd05102207526524d,0xbff9b8973693708e,0x6d2717959b490f19,0xe2d8dc5161161145,0x54e6a8a3b3451611,0x66628aab8d52d8a6,0xa22cbdc5855318b0,0xb01b4d1e66de2ab0,0xb151724f15516660,0x39666038580ee77f,0xfbf7e25efdf4df7f,0x8e70f95dfbe9bf7,0xe33e1861870ae3b0,0x99ae1e61870af08e,0xe666b99f3c98e151,0xc2f3cdc29b857b77,0xca64bc53cef17fbc,0x7fe1bcf7fb559bfe,0x574d386f59c30c30,0xe15c761335c3cc30,0xc23b999ae67cf263,0x85470bcf370a6e14,0xedd72992f14f3bc5,0xfedb786f3dfef02e,0x6f795d34e1bf29f2,0x190c864307702629,0xae43b990c86490c1,0xdc166924813145da,0x456230c1452dec3b,0x19bcdcf9bfff27b,0xe5565395d34b4d66,0x28a28a2c22c2adaa,0x9ac584d145145845,0x99aafb54d62cccd9,0x45b178b0fa2ab131,0x6121c4c554c62c4c,0x87931992d5518b7b,0xd8cef6438990da7,0x736deacf77dfc23e,0xae9adcaf574eafa7,0xc30c23b84d65be6,0x18611dcccd70be79,0xb13c2a3861724785,0x477bbebc4c9683c5,0xe19ee6dbc379eefb,0xeaba69f9caf0deb3] := by decide +kernel
theorem a29 : Q 232 [0x124224844,0x104813100a22c209,0x21104100a22c2090,0x824010000802400,0xc000a90acad73d,0x73d7ffdc3cabd2ba,0x6995672492181383,0xb82da5bd6c921933,0x92162ebb586390c9,0xc3cf660e4cf0551f,0xac389df5f14c164b,0x1547eb0f34c16c38,0x182ee77ffa4f77df,0x55d6ecef5b3b3d6e,0x9adace4864321924,0x1669219242c514c7,0xbdb990c860ee59b,0xc5358a6369e4df73,0xb991588c3051667b,0xec066f2dbe4f7cd,0x3caacebf2bbf7d2d,0x359c9248604e0ee0,0xbaed4b7248673242,0xc5d76b2ccf219207,0x572b782a6c164bc,0xd305d2c978a71607,0x93dc82e970305e0f,0xdb749eefbeabc1ff,0x99f07e757add383f,0x59c86490c3077059,0xa490c32430e6e431,0x8a298f61dc8ac461,0x92593c516c6fb722,0x8adefd82643379b9,0xf34f2abe6939bcae,0x9a5e6b390c39b90c,0x86430772114d721d,0xcc86430c90c92cbe,0x2cd24864145da456,0x230c1456f3ec3b01,0x9bcdcf9c27f3c3e5,0x5672f95d34b4d662,0x4844104124224840,0xa22c20800104965f,0x1200809008024000,0xc02092c8e050735,0x91a00a90b8ad73d7,0xffdc3cabd4e95d34,0x8cd6620104004100,0x8020208241000908,0x20140ab2c2000180,0x481302845ac8d005,0x485c566dee1eb2be,0x55ea71c9e9a466b3] := by decide +kernel
theorem a30 : Q 240 [0x14d628a28,0xa2aa5b359aa8a28a,0x2aaaaa6b16135d14,0xd62baaaa6b16135e,0x6c062ab6a8c876ea,0x73799bca3c94f378,0xb6de2cf78b55a0d6,0x77b3bbe2ed9f4d38,0x97b6c53259b91c89,0x2de74edb625ee4dd,0x5195125e1ded897b,0x925dbbc178864bc8,0x92d476e7c3b36a77,0xb44577b46366bed9,0xb8bd7176dfb6ba2d,0x39716f3b67c0c563,0x3a4b74e0990f765b,0xa4d2df36c7e79e49,0x653ccbfef1653699,0x4da74daff9e49753,0x7c5cfdda6d369e1b,0xf9b5bc6e37307e65,0x7f26fe5a7fbb57da,0x9f9c03cce16edf78,0x5e0fd47f0bedda7d,0x17f83fb4bfced1fb,0xf725e29f277d7b43,0xe83f178671242208,0x511610082080090,0x404004950700d48,0xd104104951f028b4,0x6d3590a69ac0001,0x8001521595ae7aff,0xf8f7a9cabd2b7dd3,0x2ace4864321920ee,0xb3490c90c752714,0x585edcc86430770c,0x752fa878a6b14c70,0xbb3fee743ce01e45,0x6230c14599ec3b01,0x9bcdfff93df34f2a,0xb3b7caefdf4b4d66,0x2080511610490882,0x144584100024010,0x80240000c000a,0x90acad73d73d7ffd,0xc3cabd2b75d32ace,0x49027218139059a4,0x92190c82ebb590c7,0xec1598e431c318a9,0xb90e69c845f53781,0x69be582e36dba4f7,0x1b55c6f4ef1b95d3,0x4d2b310490882014,0x4584120804802020,0x24a7f806a468824,0x1d8824a8f8145a03,0x69ac8534d60000c0,0xa90acad73d73c7,0xbd4e55e95d34cab3] := by decide +kernel
theorem a31 : Q 248 [0x2490c,0x9c81381382cd243,0x21924aab8a6e3618,0xe422a6e439a72183,0xb9ec1598e0bea6f6,0xa9b7deb1b6dd27b8,0xde9de36ab8dcae9a,0x6959c86432190c86,0x482cd24321860ee5,0x51c5358b407dcee6,0x4321870af0772e5e,0x29ac585ee77322b1,0x1860a2b91f61d80c,0xde6e7cf8bf9a7955,0x9efe574d2d359c30,0xc39b84761335c3cc,0x30c38571ddc9cd77,0x1fe7931c2a385e79,0xb85370ef71f94c96,0xa5fc9e2ff784fa69,0xfdaacf6f2ba69beb,0xace0ee4953f9211d,0x8aacfff1b8b90772,0x68ee2f2423bfd8aa,0xf8f1a6b920ee0edd,0x928ee0b0c7703e05,0xa93c554d78d35a4c,0x164b3d92e925aacf,0x5e79f25db1e9a776,0xb390c3fb90c86192,0x486316692190c1dc,0x998a6b1667b9dcc9,0x770517691588c30,0x585fb7ff6aa4701e,0xbcb6f9b87f3897e5,0x567a73cbd34b4d67,0x77248131d8b3492,0x483b908aae364764,0xa3b82faa3c0b518a,0x6b54d69bcdee4d35,0x92f36930592db64b,0x3d92d571b3c792ed,0xdf907c83eed66150,0x820b550a815000,0x40a8015028540a89,0xa8800540aaa6c2a,0x5655020f5949920,0xb0e8f512330aaa6b,0x469288cca6c90d92,0x1eadbd4f7ae11f5b,0x83d4cf0fadb7f5a5,0xd7d314d628a28a2a,0xa5b359aa8a28a2aa,0xaaa6b16135114575,0x554d62c26bcd80cd,0x62bbea8c8633d466,0xf3379979c5e6f16d,0xbc59ef16abb7fdbd,0xef677fc5db5f26b3] := by decide +kernel
theorem a32 : Q 256 [0x18c2,0x6630998c269b6994,0xc26638ddec270b8d,0xba7da7c98c269bac,0x794ca79331c2e4fe,0x6379a0d4cf7d7d7b,0xe1be9a4f77df559f,0xfe577d759c921860,0xee0a6b17492190c1,0x6428c83b828b567c,0x2d07e0ee04c2774f,0x14d6298ee8f73fdc,0xe31f39b56230d35c,0xffcdcf959f27be69,0x8daacfef2ba6990c,0x3248643219059a49,0xc864320a2ed22b1,0x18641dc84535c877,0x32114573bec13219,0xbcb6f9e1f2abe74e,0xe7e795d34bcd6707,0x7249027077211669,0x2486383b908aae36,0x483b90bb251dc17d,0x51e05a8c535aa6b8,0x9fef7269ac978a74,0x982c96db259ec96a,0xb8d9f7c97737a69d,0xdace432484590e90,0xc86482cd24864098,0xa284f686456230c1,0x45733ec3b019bc9e,0xf9b9f3a8fe557a8f,0xd47ea3f51ed359c8,0x641dc166921920a2,0xed243218c514c7b4,0x322b11860a2b97f6,0x1d80cde6e7cf85f9,0xa79559f5fe8f4d2d,0x359c86490c32557c,0x51682fb12e486192,0x18737268c51747b0,0xee456230c83b82cd,0x515cafb04c866f2,0x7be69e557ce9dcf9,0xf2ba6979ace430e6,0xe432186490c82cd2,0x432183b908a6b90e,0xe64321920a2ed22b,0x11860a2b93f61d80,0xcde5b7ce9df9e5bf,0x2ab3e3cae9a5a6b3] := by decide +kernel
theorem a33 : Q 264 [0x2432430c,0x1dc166921922b118,0x64957f145a1bec53,0x83b813be7dedc535,0x8a1385dd9f738265,0x3ba78a2badf6319c,0xcde6e7caaf93df34,0xa0de574d30b59c38,0x5786184763b35c3c,0xc30e15e109c34385,0xa7857847759735d0,0xff92996e1eeeaf25,0x94d4ff9341e4df71,0xf93755d27b417cae,0x9a6faeb312422090,0x4024d1880202092c,0x2e208051e8aea759,0xba1100824abb806,0xa468824be7890c60,0x516a2eebeb214dba,0x3882000c00502fae,0x97590a6a6d95ae7a,0xf8f8f7a9cabc827a,0x699567347204cc73,0x47059a49577905b6,0xf7fb04e18e0bed0b,0xf629c31c0984ef6e,0x2a6fda5e0feeaf8a,0x78c653b9ffb05663,0x873363773bd7cae3,0x67b8dd31b55d34c2,0xd6721adffee04e49,0x218ee2f2a3e2cd24,0x3267301f2115468b,0xbd3c2dd3f9a66de7,0xf9c03c90c72a2e29,0xb8d939f8637dc7dc,0xa3e0beb7dba3fd6e,0x87cf3d54ee83537b,0xef5b9dffef2f78fa,0x4f77df55a07d02f4,0xd34accc75b7a8f98,0xc266309a6c265309,0x98ea2f78709fae27,0x77f7992eeee6309a,0x6f07e5329facc7eb,0x94398fd683b9e6de,0xedf2ba4f77df55d3,0x4d2b3104028a0501,0x5005110100a2d11c,0xa2080524060e028,0x1102882d09d0288,0x140a2c2c2a3d45e0,0xfc0aaa6d1a0e4790,0xa2122802888134,0x944944db99b49a7b,0x3693708e80f959b4,0x80fa7240998e68e0,0xbe3b749284f20b1d,0x4e8e86382db56fd8,0xa70c702613bb38a9,0xbb69775fbabe29e3,0x1f39bf6226381b35,0x371bb9d34c6cf71b,0xa636ab403cae16b3] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))) (A (A (A (s a25) (s a26)) (A (s a27) (s a28))) (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33)))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk B p11u2d1 p11u2d2 272 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem a0 : Q 0 [0x131c97e8,0xb7cd92dc95e4a724,0xfe6c92f9b247e6c9,0xe47f23b91bd4fe4,0x6722fa2dc8ae8b72,0x78cdc4eea7f2279,0x11c87e437b9b6e93,0xda23d18e06795d34,0xd3490bc84fe34df8,0xd37234db2d22e9bc,0xdfad3641f4df8f67,0x23d9b2d22fb320be,0xaf67e3f1c8fc6cb4,0x97f8d16e9f7207f8,0xeb7f3f9ccd1de93f,0x61a3be67fb477a4f,0xd4eeca7b9b6e93da,0x23d56c0795ac1e96,0x3d2c0759901c7fe,0x3f71f78f9c7bf131,0xeb8f3d875b1e3c4c,0x77fab618edc75e98,0x71d3ecc73fab1cbe,0xac71fb31c3eaf663,0x7f1bb8dbd16f5b1b,0x38d7eb63571a78d1,0xc67e33752feafe69,0x87513d6fe7f3add6,0xc33fab0abeafe773,0x6dd27b447aac65e3,0x2702b811e9a69e98,0xc7c62e30f1838bfc,0x5ee2ef1738b7d10e,0x2d71678b1c57ff31,0x5b8abc54e29f14bf,0xcc51e28713f89dd4,0xfe26f497fcfe6197,0x473b6ec67b4ebaac,0x4ce25f02780fec6b,0x32592ca64b29a91c,0x97fb4afa2ff564b7,0x9895c969572992ca,0x6a2725a81d069277,0x9a49de6a2725acbd,0x5fe24f25a2dd2bea,0xffd5891d29e23f25,0xacbf57f329a89d1d,0xf5bf9a3bd44ea0fd,0x5853d06a0fb9b6da,0xfea2f447a33dafe9,0x7f5db80be9a5afe9,0x7f11b88bc44e21f1,0xba55c41e2070ff8,0x7dc3deb2f5ffacbd,0x41e1e70ef875c39e,0x1c7597a37c37e1b7,0xd7869d7fe93f0cf,0x865d33edba4f6977,0x55b11d66037013d3,0x4863c30e17fc985d,0xd86c3c9b0f26c3fd,0xe4f3616f44fa29d1,0x3ec344fa29d13e16,0x761fed13ea07ada7,0xdd869f7453857e76,0xc3f9a7dd16ec3d58,0x55d87ab0a7b0ff75,0xb0a3b0fe68d7b9b6,0xe93da23d1ee01f95,0xac1e9583acd60f48,0x4fc26e12f093847c,0x22e10f95841c1fe0,0xf749783be9073f6c,0x1be0d75dbcac19e0,0xc705f82dc15e0a70,0x4fd2d1704baedc11,0xe0879581fc0ee06f,0x33b81c0bf4b81d9,0x1ec0795815c09e04,0x701fb01d8aebb701,0xb80bc04e01f5db80,0x5e9007d2bb7613b0,0x1da0e007a580eef7] := by decide +kernel
theorem a1 : Q 8 [0x1,0x97ccaf33fd993cc8,0xe63f31b98bcc4e61,0xf44fc2cc2e89f999,0x83cc0e9efcda49d2,0x7e9ef1cfecd10e9e,0xf50397fd3de9274f,0x7a27d23e91fd9a7b,0xd24e56f44f945d13,0xe46f4f7ecf66387d,0x9a49c3ae89f493dc,0xdb74d34f0d11e8f7,0x5bcae9a694bff3c,0xf3c92cbef8be5a7c,0xb4cbdfce6f9e497b,0x3c5ecda69e74f3a6,0x1f9453f33b53ff2d,0x3443f28b7d5eac55,0xf9379a89da7fb4c3,0x979d14fbb69fed30,0xff3b9b6da3e7b65b,0xaac15f2ba6968fac,0xda3f4f29e7e7f7c9,0x77f925f38b2ebb4f,0x969f28b757f973f9,0xcde2d47fca81d13f,0xf3e540e4be7169ef,0x69a7bda69e74f3a4,0x9d5fe89f287a53c9,0xafcecf662a76992d,0x65e89f0b3e2ee6db,0x657d2cafa55ee8c7,0x53a9be9a595f497,0x1cb7fa331e8cc7a3,0x4ab98cb6e5af31a3,0xbcc65a731e8d24fa,0x351fa49cb3f5b493,0xa61d24fa345ba4fc,0xa6fa359b917f47e3,0xadfcc6ce28f8da57,0xd1bfe3497d6fe659,0x72c7c6d10e95f46f,0xa89cb0f5b4afdcdb,0x749ed11eab5db823,0xd76e57fa695dbace,0x186145bc39b861cd,0xe8cc66b879861503,0xc39b8611d95dcd65,0x6fe55fecbf9c28b7,0x85a2dd4fe5678516,0xfa345ba4fd970c2d,0x16f0f8c6be2878da,0xbfc37e9f799a81db,0x74f0d40e88f503b0,0xdc10f2ba697a3acc,0xabe55765a8ca9ec3,0x91a8e4691751e6d8,0x6a32a3a8d14e89f9,0x1a27e4691744f94f,0xd14e89f29bb2d968,0xb7f9a29c8aecb91d,0x6c6af23497d6ca5e,0xc3d586dd86c361fc,0xd86a77b9b6e93da2,0x3d5607f95ac1e958,0x3d2b07e9c30c28b7,0x87370c23b319ae1e,0x6184a4f0e6e18476,0x51f35945f9287e8d,0x27f0a2de168b7443,0xaafe145be8e165a2,0xdfe70b45bc3e31a7,0x8d1e362470d7a7dd,0x3eea07457d294750,0x3a23d40eb1703bca,0xe9a6959941c9ff0b,0x79a5bc9ee4ef453b,0xce764e779e6e764d,0xf79e6d29ef3d9a27,0xd14e89f9da9fd29e,0x4d79da21d29ea075,0x9bc2d14f0b85a2dd,0x22e9f719f89fe76a,0x7f4a788fe768874a,0x7933d14e15f89ae7,0xd14ff3453fcee6db,0xa545ecb746381bd4,0xdf4d2cb75fbb2de9] := by decide +kernel
theorem a2 : Q 16 [0x1acd66b3596d8,0x6a3cda45f16a3359,0xacb689fa1a27e87f,0x335a81f16d32d79a,0xe466ba1a45cd68b7,0x453927cd723ad8f1,0xe86917ad9ddf27ab,0xffb0d878bfdeed4,0xef73457d27b447aa,0xc20f2b583d2b07a5,0x60eb384edf0fee14,0x5bc39b31a4fe11eb,0xb4d10f0e6e186184,0xc61351e6d22ed386,0x1847669735c2cc2f,0xcf26385470bcf370,0xa6e263bf2992c3ef,0x93c5feee7fb6dd27,0xbfda3dc1ff2bf9d2,0x887e9f3cf3c92f77,0x8b69b4f3696fe792,0x5a27f1689f69b4da,0x65efe540e8efe587,0xccec9cfcb4c9bfca,0x2dfd7ab16fe4de62,0x5769fed1de76761e,0xeda7fbdda9dfe6db,0xa4f6af75583dd4de,0xb07a7e6b3f9d309d,0x7e18618548f09d5c,0x7674f35c3cc30e6d,0x20e3b33f9acbffc9,0x2cb4f0951e14a792,0x3e11da8fce8e73f3,0x5a45ce6e72fe510e,0x4b503907c76e2d77,0x994c3de16f41dcdb,0x74f0d11eaba6906f,0xcae9a6959c39bcd9,0xc9e1cdc30c30a41c,0x761335c3cc26349f,0xc39b51fce1cdb4f3,0x691f38fc39b87369,0x71da7bcd69efe79,0x31c2a385e79b8536,0x3af16794c96b2f44,0xfe2ff6dbfda23d95,0xe7bfda33c1af2ba6,0x9657acc763b1d8ec,0x266309a8fc767172,0xd8ec963b1d8ed24e,0xb9f49f96d24e4bc5,0xe8c761351f8ed16e,0x8a71decc90e3bf1e,0xafe71b41a83cb691,0x7d5a47ce1e70725f,0xed06a0f5139bfd14,0xe8bfb9b6da2e7b44,0x7aad76f2b68bd34d,0x2d17599bdcdde6e7,0x36fccff66d73679b,0x1cd7e6b73579a9cd,0x3e89f34ba27e6668,0xf343a7bf3689ff9a,0x7bc73fb348fa7bd4,0xe67f4f7a49d73e9,0x3f44fa7bf669ef49,0x395dd13e51f44f91,0xfd3dfb31cb8adf66,0x9270f3a27d24f736,0xd99dccdf4a51d11e,0xab067831e9a69599,0xacd66b3596d87433,0x5d0fe66bcde2cd66,0xb3596d13e89f48fa,0x47f16d3ad9ae466b,0xa1a45cd68b745391,0xdcd723d58e3e8691,0x7ad999f26f30efb0,0xf778bfdeed4ef734,0x57d27b447aac17f2,0xb583d2b07a560eb3] := by decide +kernel
theorem a3 : R 24 6 (p [0x4281f40b,0xc280f84767e73c39,0xae1e6184ebf08ecd,0xae6cf35993cc8fcf,0x25df8548f0a1ff36,0x8771da8fd0de8674,0x2fa15cd7f3427a11,0xd23e83fe4bdfca0d,0xd3cef272e3c255f8,0x4a0e4c78485e4071,0x8fb4c962370c7e2e,0xe773a4f74d288f55,0x84fe574d34ace141,0x7c39b1da09e1fd9a,0xfe70fef9443c3fb8,0x503e8178611d9dfc,0xd70f30c308ecd8e6,0xb31ff3c96fe12abc,0x24ff25fc24271ff8,0xc5da64b117861f17,0x73b9dcdb74f0d11e,0xab09bcae9a6959c2,0x80f861cde6c76633,0x5c3cc30c30a91e14,0x38ecd7e6b31bf24,0xbd1c2cb86168b784,0x76957d19ffcd6917,0x8516fc937e145bf8,0xc7ee30f8d94c44e1,0x7f41a81db749ed40,0xeab503ac9c25f2ba,0x69a5670e6cfee7ef,0x87366349fc39b51f,0xce1cdb4f3688755f,0xc39b86187379b1d8,0x4cd70f30c30a41c7,0x66b73598bf9e4c70,0xe6d470bcf3696f25,0xbc29b1f78c1ca64b,0x10fe4f17fb447fed,0x1ff49eff688f093c,0xae9a510eb31d9f9c,0x763b1d98d68e9572,0xd98c96631d8ec266,0xaf09a8fc767df2d9,0x89c978bd1e8c2695,0x71da2dcfaeabf2a7,0x8ec9ee4af1df8c79,0xe2ef8da57c41e5b4,0x8b9f3cf8e92f55f9,0x2ff6833dfa91dade,0x1774afdcdb749ed1,0x1eab08f845cf6e7a,0xfa69a5667a73cf9e,0x5ff6633c784f36c3,0xf984c7afbb44384f,0xf67873bf98c26635,0xa3a55d8613dd84ce,0x9e13319a9cd3ec33,0xf97dcbae6331b0c,0xc64ef25398d36c31,0x7394d17e20761a2f,0xee773b9a2be93da2,0x3d5610f95d34d2b3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk B p11u2d0 p11u2d1 30 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem a0 : R 0 1 (p [0x3bc39c37c35c,0x33c31c2fc2dc2bcc,0xbc29c27c25c23c21,0xc1fc1dc1bc19c17c,0x15c13c11c0fde9c0,0xdc0bc09d5dc07c05,0xc03debee6dba4f61,0xfeab00795d34d2b3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [7, 14]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446472511383402755 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127920__k14

open PEqualNP.Outside.V_meta_127920__k14 in
theorem PEqualNP.Outside.V_meta_127920__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446472511383402755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446472511383402755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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
