import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127642__k14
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
def target : Nat := 3712944147733414916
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
    have cert : Matrix.binateCliqueM (rootState 9 u).words 31 (rootState 9 u).bin = true := by
      change Matrix.binateCliqueM roots 31 9 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 2) (xs := [6, 30, 62]) run (by decide +kernel)
    have two : successiveDrops target 2 [6, 30, 62] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0xb) (L 0xc7) (L 0x173) (L 0x15b) (L 0x1678b28) Z Z Z) (N (L 0x33) (L 0xab) (L 0x21b) (L 0x1b698e0) (L 0x24f34c0) Z Z Z) (N (L 0x8b) (L 0x10f) (L 0x2584308) (L 0x75d678) (L 0x3a78608) Z Z Z) (N (L 0x5b) (L 0x313) (L 0x1349678) (L 0x273) (L 0x3fdf3c4) Z Z Z) (N (L 0x213) (L 0x6f) (L 0x1c7) (L 0x35f6da4) (L 0x2b3) Z Z Z) (N (L 0x6b) (L 0x253) (L 0x608384) (L 0xf7) (L 0x1b68e28) Z Z Z) (N (L 0x207) (L 0x5f) (L 0x33c34f0) (L 0x2eaba68) (L 0x2eabac0) Z Z Z) (N (L 0x193) (L 0xeb) (L 0x1df6584) (L 0x3ef6584) (L 0x3ae34c0) Z Z Z)) (N (N (L 0x7) (L 0x20b) (L 0x217) (L 0x16b) (L 0x1868308) Z Z Z) (N (L 0x43) (L 0x14b) (L 0x1b3) (L 0x1b6bae0) (L 0x25f75c4) Z Z Z) (N (L 0x3b) (L 0x7b) (L 0x27df3c4) (L 0x75f4c0) (L 0x3e78308) Z Z Z) (N (L 0x113) (L 0xe7) (L 0x33cbae0) (L 0x77db68) (L 0x3fdf3c8) Z Z Z) (N (L 0x3e78608) (L 0x233) (L 0x2ba2cf0) (L 0x3aaaba4) (L 0xb2bac0) Z Z Z) (N (L 0x9b) (L 0x323) (L 0xb28e78) (L 0x157) (L 0x238ba48) Z Z Z) (N (L 0x3ef2480) (L 0x33cba28) (L 0x34c1048) (L 0x34f2480) (L 0x33cba08) Z Z Z) (N (L 0x11b) (L 0x186388) (L 0x3acb3c4) (L 0x31) (L 0x3b7db68) Z Z Z)) (N (N (L 0x13) (L 0x18b) (L 0x1c78608) (L 0x393) (L 0x1b6baa0) Z Z Z) (N (L 0x1f) (L 0x147) (L 0xb288a0) (L 0x1d7c308) (L 0x268a3e4) Z Z Z) (N (L 0x93) (L 0x1c3) (L 0x2eaa384) (L 0x268bbe4) (L 0x3e78628) Z Z Z) (N (L 0x223) (L 0x303) (L 0x287) (L 0x167aca0) (L 0xef) Z Z Z) (N (L 0x2480008) (L 0x263) (L 0x3e7a480) (L 0x3aca384) (L 0xb2bae0) Z Z Z) (N (L 0x8f) (L 0x238ba68) (L 0x3e5c608) (L 0x22b) (L 0x23aba68) Z Z Z) (N (L 0xd3) (L 0xe79648) (L 0xfb) (L 0x36ca384) (L 0x34e2ca0) Z Z Z) (N (L 0x117) (L 0x197) (L 0x18f) (L 0x1f3) (L 0x3e78e68) Z Z Z)) (N (N (L 0xf) (L 0xe3) (L 0x247) (L 0x679648) (L 0x1c79648) Z Z Z) (N (L 0x27) (L 0x9f) (L 0x3fde388) (L 0x2babae0) (L 0x26df5c4) Z Z Z) (N (L 0x83) (L 0x608080) (L 0x35f2ca0) (L 0x27de480) (L 0x3e78c28) Z Z Z) (N (L 0x87) (L 0x34f2ca0) (L 0x3a3) (L 0x1b69808) (L 0x11f) Z Z Z) (N (L 0x3f) (L 0xf3) (L 0x3f5c308) (L 0x3ae2480) (L 0x134baa0) Z Z Z) (N (L 0x268a384) (L 0x2baba48) (L 0x3e79608) (L 0x363) (L 0x23abae0) Z Z Z) (N (L 0xcb) (L 0xb7) (L 0x503) (L 0x36cba28) (L 0x34f2da4) Z Z Z) (N (L 0xa7) (L 0x75d648) (L 0x2e3) (L 0x3c3) (L 0x3e7b4c0) Z Z Z)) (N (N (L 0x1b) (L 0x133) (L 0xaf) (L 0x155d348) (L 0x1cf2480) Z Z Z) (N (L 0x53) (L 0x183) (L 0x3e7965c) (L 0x3ef2c80) (L 0x2eaba48) Z Z Z) (N (L 0x63) (L 0xbb) (L 0x3ff6584) (L 0x27df5c4) (L 0x3e7aca0) Z Z Z) (N (L 0x107) (L 0x293) (L 0xf7db68) (L 0x1b6ba80) (L 0x12f) Z Z Z) (N (L 0x308080) (L 0x1e3) (L 0x3fde384) (L 0x3e5c308) (L 0x135d678) Z Z Z) (N (L 0x243) (L 0x3a8a384) (L 0x3f5d368) (L 0x603) (L 0x26df3c4) Z Z Z) (N (L 0x143) (L 0xdb) (L 0x155c308) (L 0x3aaa384) (L 0x35f6584) Z Z Z) (N (L 0x127) (L 0x227) (L 0x779648) (L 0x308678) (L 0x3ede480) Z Z Z)) (N (N (L 0x23) (L 0x2a3) (L 0x1a7) (L 0x1678608) (L 0x1cf2ca0) Z Z Z) (N (L 0x4b) (L 0x3f7c308) (L 0x413) (L 0x3ef35c4) (L 0x33cbaa0) Z Z Z) (N (L 0xa3) (L 0xcf) (L 0x13b) (L 0x33cbe78) (L 0x3ef2da4) Z Z Z) (N (L 0x103) (L 0x12b) (L 0x1b6ba88) (L 0x1b7c308) (L 0x1d7) Z Z Z) (N (L 0x67) (L 0x383) (L 0x137) (L 0x3ef2584) (L 0x1678c28) Z Z Z) (N (L 0x57) (L 0x1d3) (L 0x28b) (L 0x23824f0) (L 0x2babac8) Z Z Z) (N (L 0xb3) (L 0x2baba68) (L 0x36cba68) (L 0x3e78408) (L 0x36cbae0) Z Z Z) (N (L 0x203) (L 0x13490c0) (L 0x1c78e28) (L 0x3098e0) (L 0x3ef6da4) Z Z Z)) (N (N (L 0x17) (L 0x3e78e28) (L 0x307) (L 0x186ba88) (L 0x1cf34c0) Z Z Z) (N (L 0x47) (L 0x187) (L 0x19b) (L 0x1e7) (L 0x36df5c4) Z Z Z) (N (L 0x37) (L 0x33cba68) (L 0x343) (L 0x36de584) (L 0x3f7c380) Z Z Z) (N (L 0x123) (L 0x2c3) (L 0x2eaaba4) (L 0x2babac0) (L 0x1eb) Z Z Z) (N (L 0x73) (L 0x77) (L 0x1ab) (L 0x3fde688) (L 0x1678e68) Z Z Z) (N (L 0x153) (L 0x3ef2ca0) (L 0x1b68308) (L 0x248a384) (L 0x2ce34c0) Z Z Z) (N (L 0x163) (L 0x3ef34c0) (L 0x333) (L 0x3e7db68) (L 0x36df3c4) Z Z Z) (N (L 0x1a3) (L 0x7f) (L 0x2df75c4) (L 0x55d348) (L 0x3ef75c4) Z Z Z)) (N (N (L 0x2b) (L 0x1678e28) (L 0x1cb) (L 0x1b68608) (L 0x2480048) Z Z Z) (N (L 0x2f) (L 0x3e79648) (L 0x403) (L 0x75c608) (L 0x3a4935c) Z Z Z) (N (L 0x4f) (L 0x423) (L 0x2ca0828) (L 0x14f) (L 0x3f7d348) Z Z Z) (N (L 0x10b) (L 0x443) (L 0x3e78e08) (L 0x2babe78) (L 0x24b) Z Z Z) (N (L 0xc3) (L 0x2cf34c0) (L 0x30b) (L 0x25) (L 0x1868608) Z Z Z) (N (L 0x97) (L 0x283) (L 0x1d7db68) (L 0x2ca0808) (L 0x2cf35c4) Z Z Z) (N (L 0x75d348) (L 0x167) (L 0x75d368) (L 0x3ef3480) (L 0x3a68308) Z Z Z) (N (L 0x3f7db68) (L 0xd7) (L 0x36de384) (L 0x1578608) (L 0x3f7cb68) Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xf0f0f0f0f0f0f0f) (L 0xfffffff0fffffff) (L 0xffffccccffffcccc) (L 0x3f7f3f7f3f7f3f7f) Z Z Z Z) (N (L 0xff00000000000000) (L 0x8888000088880000) (L 0x33ff33ffffffffff) (L 0xff3fff3fff3fff3f) Z Z Z Z) (N (L 0xffff000000000000) (L 0xf0f0f0f00000000) (L 0xc080c080c080c080) Z Z Z Z Z) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xf0c00000f0c00000) (L 0xcf0f0f0fcf0f0f0f) Z Z Z Z Z) (N (L 0xffffff00ffffff) (L 0x8888080888880808) (L 0xf0f0f000f0f0f000) Z Z Z Z Z) (N (L 0xff00aa00ff00aa00) (L 0xccc0ccc0ccc0ccc0) (L 0xff0fffff00000000) Z Z Z Z Z) (N (L 0xcfcfcfcfcfcfcfcf) (L 0xfff0fff0fff0fff0) (L 0xf00000f0f00000) Z Z Z Z Z) (N (L 0xfffff0f0fffff0f0) (L 0xc0c0ffffc0c0ffff) (L 0xf0f3f3f0f0f3f3f) Z Z Z Z Z)) (N (N (L 0xff000000ff000000) (L 0xc8c8c8c8c8c8c8c8) (L 0xf0f0f0f0f0f0f) (L 0xcf8fcf8fcf8fcf8f) Z Z Z Z) (N (L 0xcccccccc00000000) (L 0xaaaaaaaa00000000) (L 0x3f3f33333f3f3333) (L 0xffff3f3f00000000) Z Z Z Z) (N (L 0xffffffffcccccccc) (L 0x3f3f00003f3f0000) (L 0xc0c0c000c0c0c000) Z Z Z Z Z) (N (L 0xf0f00000f0f0000) (L 0xff00cc00ff00cc00) (L 0xcf0fcf0f0f0f0f0f) Z Z Z Z Z) (N (L 0xffffffffffffff) (L 0xcfcf0f0fcfcf0f0f) (L 0xf888f888f888f888) Z Z Z Z Z) (N (L 0xffffffff) (L 0xf0a0f0a0f0a0f0a0) (L 0xff0fffffff0fffff) Z Z Z Z Z) (N (L 0xff0f0f0f0f0f0f0f) (L 0xff000000ff0000) (L 0x777077707770777) Z Z Z Z Z) (N (L 0xf0f0f0f0f0f0f0) (L 0xc888c888c888c888) (L 0xf0fffffffffffff) Z Z Z Z Z)) (N (N (L 0x8888888888888888) (L 0xcc0c0c0ccc0c0c0c) (L 0x77777777777777) (L 0xcfcfcccccfcfcccc) Z Z Z Z) (N (L 0x3333333333333333) (L 0xafafafafafafafaf) (L 0x3fff3fff3fff3fff) Z Z Z Z Z) (N (L 0x3f3f3f3f3f3f3f3f) (L 0xc000c000c000c000) (L 0xc0c0c0c000000000) Z Z Z Z Z) (N (L 0xff00ff00ff00ff) (L 0xfff00000fff00000) (L 0xcfcfffffcfcfffff) Z Z Z Z Z) (N (L 0x3f3fffff3f3fffff) (L 0xff0a0a0a0a0a0a0a) (L 0xfafa0000fafa0000) Z Z Z Z Z) (N (L 0xff880000ff880000) (L 0xf0c0f0c0f0c0f0c0) (L 0xff88000000000000) Z Z Z Z Z) (N (L 0xffccffccffccffcc) (L 0xc0c00000c0c0000) (L 0xaaa0aaa0aaa0aaa) Z Z Z Z Z) (N (L 0xa0a00000a0a00000) (L 0xcccccc00cccccc00) (L 0xf3f3f3f0f3f3f3f) Z Z Z Z Z)) (N (N (L 0xf0f00000f0f00000) (L 0xff888888ff888888) (L 0xf0000000f000000) (L 0xf030f030f030f030) Z Z Z Z) (N (L 0xaaaa0000aaaa0000) (L 0xff000f00ff000f00) (L 0x8800880088008800) Z Z Z Z Z) (N (L 0xc0c00000c0c00000) (L 0xcc00cc0000000000) (L 0xc0c0f0f0c0c0f0f0) Z Z Z Z Z) (N (L 0xcc000000cc000000) (L 0xffff0f0f00000000) (L 0xf0a0a0a0f0a0a0a0) Z Z Z Z Z) (N (L 0xf0000000f0000000) (L 0xff0f0000ff0f0000) (L 0xfafafafa00000000) Z Z Z Z Z) (N (L 0xffcc0000ffcc0000) (L 0xff008800ff008800) (L 0xff88ff8888888888) Z Z Z Z Z) (N (L 0xffffffffaaaaaaaa) (L 0xf3fffff0f3fffff) (L 0xf0a00000f0a0000) Z Z Z Z Z) (N (L 0xcc0ccc0ccc0ccc0c) (L 0xcf0fcf0fcf0fcf0f) (L 0xf5f5f5f0f5f5f5f) Z Z Z Z Z)) (N (N (L 0xcccc0000cccc0000) (L 0xcccc000000000000) (L 0xf000f000f000f00) (L 0xff0c0c0c0c0c0c0c) Z Z Z Z) (N (L 0xffaa0000ffaa0000) (L 0xff333333ff333333) (L 0x8a8a0a0a8a8a0a0a) Z Z Z Z Z) (N (L 0xffaaffaaffaaffaa) (L 0xcccc8888cccc8888) (L 0xcc0c0c0c0c0c0c0c) Z Z Z Z Z) (N (L 0xc0c0c0c0c0c0c0c) (L 0xffffaaaaaaaaaaaa) (L 0xf0c0c0c0f0c0c0c0) Z Z Z Z Z) (N (L 0xfafafafafafafafa) (L 0xafaf0000afaf0000) (L 0xfcfcf0f0fcfcf0f0) Z Z Z Z Z) (N (L 0xff0f0f0f00000000) (L 0xff0fff0f0f0f0f0f) (L 0xfff0f0f0f0f0f0f0) Z Z Z Z Z) (N (L 0xaa00aa00aa00aa00) (L 0xf5fffff0f5fffff) (L 0xf0c00000f0c0000) Z Z Z Z Z) (N (L 0xff00ffffff00ffff) (L 0xf0f0fffff0f0ffff) (L 0x30f030f0f0f0f0f0) Z Z Z Z Z)) (N (N (L 0xc0c0c0c0c0c0c0c0) (L 0xffccccccffcccccc) (L 0xf3f0f3f0f3f0f3f) (L 0xff0f00000f0f0000) Z Z Z Z) (N (L 0xff0f0f0fff0f0f0f) (L 0xffffff00ffffff00) (L 0xaa00aa0000000000) Z Z Z Z Z) (N (L 0xa0a0a0a0a0a0a0a) (L 0xccccc0c0ccccc0c0) (L 0xcc0ccc0c0c0c0c0c) Z Z Z Z Z) (N (L 0xfff0fff0fff0fff) (L 0xcccccc00cccccc) (L 0xf0f0000000000000) Z Z Z Z Z) (N (L 0xcccc0c0ccccc0c0c) (L 0xafaf0f0fafaf0f0f) (L 0xff0aff0a0a0a0a0a) Z Z Z Z Z) (N (L 0xff0fff0fff0fff0f) (L 0xff88888888888888) (L 0xffff3f3fffff3f3f) Z Z Z Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0x33ff33ff33ff33ff) (L 0xf0f000000000000) Z Z Z Z Z) (N (L 0xff88ff88ff88ff88) (L 0xfaaafaaafaaafaaa) (L 0x3777377737773777) Z Z Z Z Z)) (N (N (L 0xf0fffff0f0fffff) (L 0xf0f0f000f0f0f0) (L 0xf5f0f5f0f5f0f5f) (L 0xff0fff00ff0fff00) Z Z Z Z) (N (L 0xf000f000f000f000) (L 0x3333ffff3333ffff) (L 0xaaaa2a2aaaaa2a2a) Z Z Z Z Z) (N (L 0xffaaaaaaffaaaaaa) (L 0xcfcf0000cfcf0000) (L 0xcc0ccccccc0ccccc) Z Z Z Z Z) (N (L 0xcc888888cc888888) (L 0x3737373737373737) (L 0xf0f03030f0f03030) Z Z Z Z Z) (N (L 0xf0f0f0f000000000) (L 0xcc88888888888888) (L 0xff0cff0c0c0c0c0c) Z Z Z Z Z) (N (L 0xffff0f0fffff0f0f) (L 0xffaa000000000000) (L 0xffff8888ffff8888) Z Z Z Z Z) (N (L 0xff0fff0f00000000) (L 0x8a8a8a8a8a8a8a8a) (L 0xf0f0a0a0f0f0a0a) Z Z Z Z Z) (N (L 0xffffaaaaffffaaaa) (L 0xff00c000ff00c000) (L 0x3f3f3f3fffffffff) Z Z Z Z Z)) (N (N (L 0xff00ff0000000000) (L 0xf0f0f0f0c0c0c0c) (L 0x3377777777777777) (L 0xff3fff3f00000000) Z Z Z Z) (N (L 0xcc00cc00cc00cc00) (L 0xaaaa0a0aaaaa0a0a) (L 0xafafaaaaafafaaaa) Z Z Z Z Z) (N (L 0xffff0000ffff) (L 0xf0a00000f0a00000) (L 0xcf00cf00cf00cf00) Z Z Z Z Z) (N (L 0xcc88cc88cc88cc88) (L 0x7777777777777777) (L 0xf0f0c0c0f0f0c0c0) Z Z Z Z Z) (N (L 0xff00f000ff00f000) (L 0xccc0c0c0ccc0c0c0) (L 0xff0f0f0fcc0c0c0c) Z Z Z Z Z) (N (L 0x5555555555555555) (L 0xffaaaaaaaaaaaaaa) (L 0x77ffffffffffff) Z Z Z Z Z) (N (L 0xfff0f0f0fff0f0f0) (L 0xc0c0ccccc0c0cccc) (L 0xf0f0fff0f0f0fff) Z Z Z Z Z) (N (L 0xf0f0f0fffffffff) (L 0xffffc0c0ffffc0c0) (L 0x3f3f3fff3f3f3fff) Z Z Z Z Z)))
def p10u3d0 := pageBank E 13 1 9 (L 0x1fb)
def p10u3d1 := pageBank E 12 18 15 (N (L (p [0x13f62fecffda,0x1fb1bf61fcea7d31,0xfa62f4dfe9bdd03f,0xa07b45fe8bf561f2])) (L 0x2fd85bb) Z Z Z Z Z Z)
def p10u3d2 := pageBank E 11 92 25 (N (L (p [0x60b,0xf10b00fe45807b20,0x817ea040bd50405f,0xa8782fd42c03e916,0x1e482187c810c36,0x41061f20a30f90f1,0x87c880c3e41861f2])) (L (p [0x401,0xed0200e682807b40,0x435da2001ed0300f,0x480863b20437d900,0x1fc8205fe8102f7,0x41017fa0a0bf50f0,0x5fe8802fd41817ea])) (L (p [0x61b,0xf9040dee8286f740,0xe5ba0c1bdd030de,0xc81007f40803ba08,0x1ed0500fe8006bf,0x43c03da2001fd060,0xf680863f20437f9])) (L (p [0xa18,0xbd001eee83063f40,0xfbfa0618f90f0c5,0xe88062f4f4313a0c,0x18bd7d0c5e81862e,0x40837ba081bfd0f0,0xdee8806f741837fa])) (L (p [0x14,0xfd8009fe8100fe60,0x807b30060f902153,0xe810a9741054fa0a,0x2a7d0f153e880a9f,0x41854fa062a79020,0xc5e810627410317a])) (L (p [0x21fd0210e,0xe800877408097b04,0x49d8003fe810167,0x6100b7b004ffd000,0xf7e801dbf4080dbb])) Z Z)
def p10u3d3 := pageBank E 10 150 34 (N (N (L (p [0x40405da,0x81010172a040b00f,0xa4102c03a9080b00,0xf24782c03c9040b0,0xf24102c03891601,0xd724982c03c9040,0x4185c81010613204,0x5184c8201461720,0x406186c8005061f2])) (L (p [0x410de,0x81010433a000410c,0xe800080f7a000203,0xce80014433a00050,0x3de800089f3a0004,0x27de8001843ba000,0x20a4ec000047fa00,0x209ee80000a5fa0,0x310fc8100c43b2])) Z Z Z Z Z Z) (N (L (p [0x40b00ee,0x4202c03d90a0b00f,0xa4782c03d9200b00,0xfa4302c03c900000,0x9fe4102c03d9040b,0xe64282c03c9160,0x10d764802c03c906,0xb00f04004c03d90,0x4d05faa680817aa])) (L (p [0x23fe80000bdfa00,0x223ee80008bdba0,0x2123ee80084bdba])) Z Z Z Z Z Z) (L (p [0xf00f6,0x4004003f9000600f,0x6400009bfa004d01,0x6e81010177a04040,0x5ce8002c0ff90405,0x5ca82014176a000,0xb0f7e4101817aa00,0x1405fa8100c17e20,0x40305e88102c03f9])) (L (p [0x7600f6,0x4100c03d2040300e,0x481004315904010c,0x46400f4039906010,0xc744001c03d90401,0xde64086837d9060,0x10df44007803d900,0x200fe4000803b90,0x400f64001403f9])) (L (p [0x1a0c5e,0x400f403b90c010c7,0x6400000ff904010d,0xee4200437d920010,0xdee4300437d90000,0xf7e4003803da000,0x110f647008039a04,0x110e641014031a0,0x4f00f6401f403d9])) (L (p [0x77e,0x8000443f9000e016,0xe8100443b9040400,0xd681010031a04050,0xce82014035a004f,0xfe4000435d9007,0x600fe41018039a00,0x1400f68100431790,0x4010c4e428043179])) (L (p [0x3c7e,0x8100c317204030c4,0xc800f407b27a060c,0x4e801e4317a00780,0xc5e9e80c31320404,0xdce8001c37f9001,0x30dfe4100c37b208,0x50dce8005037ba0,0x6396e8000ce5b2])) (L (p [0x310ec,0x80008c1f20002306,0xc81010547a040415,0xe81014543a08051,0x51e8101854ba0014,0x153e8100c54f2040,0x3152c81018313a00,0x140c5e800f40dba0,0x3cfe8004c31f9])))
def p10u3d4 := pageBank E 9 77 43 (N (L (p [0x40505806120,0x8a00f64100c16,0x1e0820182c03810,0x20980732000052,0xf6410101601a48,0x20202c0309004d05,0x80792001c0b00f26,0x68081601c48e0102,0xc0389008a0580792,0x8260b00e2401481,0x601e480010506132])) (L (p [0x203007320,0x1400f64000816,0x7bc800102c0f390,0x8ff2000414,0x5ca810101601ac8,0x20202c0319040505,0x80652100a0b00d24,0x10181601c4800a02,0xc03c900000104f72,0x4d00f6401340,0x401cc8e0102c0399])) (L (p [0x227806320,0x2300f640000f0,0x1ec800180443d10,0x4030088722380401,0xc464100c0218a88,0x2018043111003d01,0x8072200040700d64,0x80e018c820180,0x43791000202006b2,0x40400c6400080,0xa019c80020140359])) (L (p [0xe01007320,0x1c0202468101002,0x218c800113c03390,0x20a00634080c01,0xc46400f40c01cc8,0x1e403d9000001,0x1ef200000203ce4,0xa07bc820200,0x4371900000091fb2,0x12f76400080,0x247cc8001004bd99])) (L (p [0x10108f1a0,0x41091e34000407,0x10ce4000028219d0,0x8473a000030,0x87e200046010ec4,0x8282a1d000104,0xc313900001e84f72,0x520c5e400080,0xe1b9c800003803d9])) Z Z Z)
def p10u3d5 := pageBank E 8 6 38 (L (p [0x40723c6,0x40108c031901c020,0x3c64010500319000,0x211ce60a02c0309]))
def p11u2d0 := pageBank E 13 1 9 (L 0x1fa)
def p11u2d1 := pageBank E 12 30 17 (N (L (p [0xcfd,0x1ffe83ff4e3fa10f,0xd19fe8d7f42bfa06,0xfd1b7e867f44bfa0,0x3fd01fc807f203d9])) (L (p [0x47f411fa27f,0xd057e84bf495fa34,0xfd017e80b749dfa0,0x4fd1cfe817f503fa])) Z Z Z Z Z Z)
def p11u2d2 := pageBank E 11 228 26 (N (N (L (p [0xc00f64f,0xc03d9010d764bc03,0xd91000f64cc03d93,0x500f645403d90142,0xf64b803d90300f64,0xc03d1010ef64c40,0x3d9010b7652c03d9])) (L (p [0x165e8c,0xc05ba33027e800d7,0xfa0a1afe8011dfa1,0x10afe85411ba1505,0x7e8001bfa0006de8,0x5405ba15027e800d,0x5fa00107e8541fba])) Z Z Z Z Z Z) (N (L (p [0x1900f649,0x403d90300fc4c403,0xf91100f642003d90,0xa00f644803d94a00,0xf64d003d90128f64,0x803d90200e65380,0x3d90500f660403d9])) (L (p [0x407fe80,0x49fa7e07fc83c3d,0xf9000f7e400b7fa0,0x2dde9c405ba0034,0xfe82021ba002a7e8,0x821ba04087e8003,0x9fa0f086e80059fa])) Z Z Z Z Z Z) (N (L (p [0x8100fe43,0x3f93f00fe40435,0xf92f00fe43c03f90,0xf00f65c403d91000,0xfe4cc03f93500fe4,0x5403f92e00fe4180,0x3f90600f64d803d9])) (L (p [0x50a7e80,0x14bfa002d7e800b5,0xba00507e89c19fa0,0xa067e808193a0014,0xfe80053ba002afe8,0xfc097a0807ee83c1,0x5fa1207fe8081fba])) Z Z Z Z Z Z) (N (L (p [0x3e01fc81,0x807f21100fe42003,0xf92700f642803f91,0x200fe4d003f90200,0xfe40803b94e00fe4,0x1003f90400f64e40,0x3f93900f641403f9])) (L (p [0x40a7e81,0xff90003fe40051,0xfa00146e800adfa3,0x9025e8440b7a2702,0xfe8008bfa05257e8,0x80bba0202de8080,0xb3a0402fe8100b7a])) Z Z Z Z Z Z) (N (L (p [0x3501fc85,0x407f21101fc82007,0xf22701fc80807f20,0x201ec93807f20401,0xfc8e407f20501fc8,0xc93f2af01fc83c0,0x7f21001fc80d19f2])) (L (p [0x20e6e91,0x805ba17016e80143,0xfa003dfe844097a0,0x8027e8013dfa0405,0x7e84809fa34027e8,0x809fa02026e8080,0x97a02024e81049fa])) Z Z Z Z Z Z) (N (L (p [0x1dfe84,0x33fa1112fe80149,0xfa25057e8084bba0,0x51fe8940bfa2506,0x7c80085fa1101fe8,0x2007fa0201fe8080,0x7ba0c01fc8fc07f2])) (L (p [0x8016e80,0x13fa02057e84805,0xfa38017e80071fa4,0x6017e8002ffa0204,0xee8084fba02056e8,0x4805ba02256e8d00,0x5ba02126e8e005ba])) Z Z Z Z Z Z) (N (L (p [0x10037e81,0x8a7fa0029fe8186b,0xfa15037e81827f90,0x9fe4086dfa021b,0x6e8d80bea110cfe8,0x2033fa0a0cfe8083,0x3fa020cee81433fa])) (L (p [0x2efe8008,0x1f91208be84810fa])) Z Z Z Z Z Z) (L (p [0x11037e82,0xdfa27037680127,0xfa02037e8080dba4,0xe037e8100dfa3903,0x7e8140dfa060a7e8,0x29fa80037e8181,0x9fa3f037e83c0dfa])))
def p11u2d3 := pageBank E 10 596 35 (N (N (L (p [0x1518807b2007,0x700f44440216ec84,0x42dd90a0085bb2,0x4010b764080216c,0xc828042dd90c0085,0xba220010b7645402,0x16e88892c03d90a2,0x5807b2044b00e641,0x49601ec8019403d9])) (L (p [0x123b2241,0x100b644810016c88,0x804a2d9080100732,0x900f64081401e,0xc8900803d9460100,0x7b2001700f643804,0x1ec8003803d9020,0x480732040a00e644,0x80401cc811280399])) (L (p [0x2d007f2005,0xa00ee4014001ec93,0x83003d90a06007f2,0x40c00ce4005201f,0xc800a403b9002a80,0x7f27e0400d641002,0x1aac8017002f9002,0x6007f2004c00ee40,0x801ec8009803f9])) (L (p [0x20506774220,0x50cde8008a19fd01,0x14333a00050eff4,0x21dce8202019d,0xd0015033fa021282,0xb74222502de8084a,0x59d1282819f2021,0x2832640011217e80,0x442dd0010819f2])) (L (p [0x3801016748c0,0x202ca80808059d00,0x140ff90002116f4,0x80503de4000a07b,0xc81014293a000288,0xff200005cfe40018,0x40fc81024193a021,0x383274040a064e80,0x8480c9d0b8081932])) Z Z Z) (N (L (p [0x2e01807a2220,0x10ef6420021dec81,0x43bd9020087732,0xa010ef6414021de,0x480004e7d9100087,0x7b2043100f640862,0x1cc8015c03d9310,0x6007b262010d7640,0x13001ec988d403d9])) (L (p [0x201807e2040,0x300ec4100601e89c,0x80c03d10501807e2,0x1e0300f44400601f,0x88300c03d1021880,0x772083100f6400ae,0x1fc878c403d9004,0xc007f2000600f640,0xba01ec801b403d9])) (L (p [0x14007b2002,0x800e6400ac01ec80,0x435d91102806f2,0x4e0500f64008a01f,0xc8101403b9020280,0x6f2040500ce4100a,0x1ec820140379040,0x2806b20a1400f640,0x14a01ec8018803f9])) (L (p [0x284ff2000,0xc09fe4007e13fc80,0x4ca5f9005704ff2,0xf09fe4002013f,0xc800d427f9000a84,0xff200c909fe4086c,0x5b5010d80b2a080,0x10677400090cfe80,0x81419fd0102433ba])) (L (p [0x901ff2003,0x403fe4000407fc80,0x80fb9000101ef2,0x203ce4000e1ab,0xc802a80ff9004d81,0xff20028025e80050,0x49d00010ad7a001,0xc81ef20005207e40,0x84e059d01014953a])) Z Z Z) (N (L (p [0x3f01807a26a0,0x300f44540601e888,0x80c03d10801807a2,0x40300f44080601c,0x8a700c03d1050180,0x7a2064900f46bc06,0x1e88180435d12f0,0x1807a2200300f440,0xd1801e89f00c03d1])) (L (p [0x20c807b2041,0x900e64143201ec80,0xec03d9100c807b2,0x222500f64014801e,0xc9282803d9021280,0x73200a300f64940a,0x1ec9283003d1002,0x1007b2220300fc42,0x601f89380c03d1])) (L (p [0x1102006b2100,0x400f64013c01ec82,0x2803d91202007b2,0x680400f64080801e,0xc810100399020200,0x6b2040400c641048,0x1ec8205003d9001,0x4007f2002800ee40,0xac01fc9c8100359])) (L (p [0x322ff2000,0x45fe4001a06bd00,0x123fa020304f72,0x1409fe4010013f,0xc8014c27f9000884,0xff2000809fe4004e,0x13ec8000827f9000,0x104f72004e09fe40,0x813fc800e427f9])) (L (p [0x340101274700,0x20246808081c9d23,0x8093a170101274,0x404124e8000841f,0xc81010293a000208,0xff2040403de40808,0x79c800900ff9000,0xa01ff2001103de40,0x1007fc800280ff9])) Z Z Z) (N (L (p [0x150086bb2002,0xf64080285cc80,0x509d9001b805b2,0x6400f64b80401c,0xc9700435d92f1700,0x7b2003c00f64b820,0x1cc8880c03d9080,0x1807b2040300f640,0x80601cc8600c03d1])) (L (p [0x606007b27e0,0x600f6418021aec97,0x81803d91003007b2,0xc5300f6400a601e,0xc830d403d9150300,0x7b25c0600f64086c,0x1ec810d80399360,0x280792221900f642,0x3201ec8506403d9])) (L (p [0x20480772042,0x700e64081401dc89,0x803b9340100772,0x42400ee4084801c,0xc9c0080399020e00,0x7728c0200ee45c04,0x1dc8700803b9005,0x807b2007b00fe40,0x80801bc810100339])) (L (p [0x301ff2002,0x8036e8080a069d00,0x29fa020305274,0x611fe4002214b,0xd0000829ba000105,0x2f400020a4e80028,0x23fc8000047f9003,0xf81b740406064e80,0x5206dd000183df9])) (L (p [0x107f74001,0x7126e80000b8fc80,0x174097a00002ebf2,0x2411021e84810047,0xd04008093a000481,0x2f40404055e84804,0x4bd1c008095a000,0xb812f40409024e80,0x8080a9d09008093a])) Z Z Z) (N (L (p [0x20800732001,0xc00f6440021aec80,0x1f003d90016007b2,0x2c00d64cc0401c,0xc9980435d90a1a80,0x7b2008e00f64442a,0x1ec8a8200399150,0x5007b2000d00f640,0x1a01ac8a8080399])) (L (p [0x20300772080,0x600f64e40c01ec80,0x5003f90f03007b2,0x5300fe4440c01e,0xc8401803d9004980,0x7b2040600f64080c,0x1cca701803d9050,0x3007b20c1400f640,0x2801ecc001803d9])) (L (p [0x1580ee47c0,0x201ec8080c03d900,0x5007f2000184fe2,0x5d00fe44822017,0xc8902002f9080100,0x772000900fe40814,0x1fc8900803f9380,0x1007b2003800f640,0x2e01fc8003803f9])) (L (p [0x8883f4000,0x8106e8000420dd00,0x1041fa000683f74,0xd07ce8002a24d,0xd0003c41ba000a87,0xb720006207640000,0xbffc800e00dda021,0x381b347002036680,0x92fd010100d3a])) (L (p [0x9025f4000,0x347e8002e08dd00,0x5c15fa000007ff4,0xad0166800e002d,0x90000845b9000110,0x372240204ae80004,0x41dc80008d1ba000,0x127774001704ee85,0xc040add0000939ba])) Z Z Z) (N (L (p [0x20086b320a0,0x10d7671c021aece1,0x80435d90048007b2,0x5c00b64009801e,0xc801300399001300,0x7b2002600f2400a0,0x1e89780803592f0,0x1006325e0500d642,0x2001cc8015003d9])) (L (p [0xa1a807f2000,0xd00fe4001a01bc8a,0x80803b91502007b2,0x6a00f64004001f,0xc8a83c0399001b80,0x5f2006400fe4b804,0x1dc9701003d9391,0x7007b2000f00f640,0x7801fc9704003b9])) (L (p [0x20280e64080,0x501dc80806499900,0x1b007f2003600f64,0x100f01ec8081e03d,0x90000145f2000187,0xbe2041001ec81020,0x3f90007007f20f0,0x800f64223e01fc8f,0x81003d9000ac07f2])) (L (p [0x8836f4000,0xd046e8001a0afd00,0x34df7a000682274,0xd055e8001a58b,0xd0005413ba150102,0xb74000d014e8001a,0x4bd0a808093a000,0xa81ff20002356e80,0x58fd000010ff9])) (L (p [0x2b7b40000387c80,0x22fc8902004ba])) Z Z Z) (N (L (p [0x31007b2005,0xa00f6400b401cc85,0x3003d9020600632,0x6600f64005201e,0xc800a40399002a80,0x7b200015bf642002,0x1aec8500435d9120,0x86bb268010d7640,0x2b6ec8100435d9])) (L (p [0x2d806b2e20,0x200e6400d201ec84,0x4003b9002a007f2,0x41000ee4102001e,0xc8007003f90f0800,0x7721e1000e6400f8,0x1fc800b003f9001,0x6006f2660200ee4c,0xc0801ec801ac03d9])) (L (p [0x80100f64000,0x901fc8008803f901,0x2407b2021380f64,0x42401ec8083803d,0x92200807b2110200,0xee4100401fc80808,0x3b9010100732000,0x181fe2002801fc80,0x5003d9010140772])) (L (p [0xf2cfe2005,0xb014e8000469dd00,0x113f9020204274,0x1003fe400081cb,0xd000403db9001616,0x6f4002c014e80058,0x4bd19808093a001,0x981ff2000235ee80,0x59fd000010df9])) Z Z Z Z) (N (L (p [0x340100732040,0x128e64083801cca3,0x80399170100732,0x40142664380401c,0xc801ec03d9110280,0x6b2004500f641494,0x1ec82804a3d9020,0x280732040500d640,0x80a018c82804e7d9])) (L (p [0x13007d2005,0xfc4bc0401bc97,0x80803392f02806f2,0x40f00ee4101e01e,0xc8009003f9080780,0x7321e0a00f64481e,0x1ec8103c0399001,0x2007b21e010d765f,0x81e01e88016c03d9])) (L (p [0x17ff2100,0x201ee8001203fd00,0x5c07f2020480f74,0x2e0201ec80818039,0x9000a407f2001480,0xf64221501fc85410,0x3d90003407f2000,0x680ee42a0201ec80,0x15803f90000c81f1])) (L (p [0x14812f4002,0x9024e8000855bd00,0xfc0f79120403d74,0x1707ee808080f9,0xd0003c0ff9000010,0x7f2000f3d7c800fc,0x1ef8800203db9000,0x507bf200120f7e40,0x41edc800103df9])) Z Z Z Z))
def p11u2d4 := pageBank E 9 535 43 (N (N (L (p [0x22050085ab20,0x8a010b764101402,0x168c8a060042dd10,0x40c0085a22202001,0xb66401500216ec8,0x68042dd1000d00,0x85aa25404010b644,0x800216e8820512,0xc0399220525806b2,0x80a4b00c640028c,0xa01ec80011940319])) (L (p [0x46807a20,0x8120c00c64102818,0x18c8e0103003190,0xa33007b2000466,0xc649020021a6c8,0x2028043519000a48,0x7b2001c4c00e64,0x98c201e0800109,0x8035900021300692,0x42600c6400084,0xc018480011400311])) (L (p [0xd07806320,0x2a2400e64003c40,0x1cc801b80802b90,0x3702005b200c804,0xd65700808018c8,0x170a0039900021e,0x77200083c00f64,0xdc20015c820201,0x8031900280300732,0x41400ce400012,0x401ec82028180319])) (L (p [0x170400f640,0x403116e4005c12,0x3d9020483007320,0x110680ee4001a08,0x1ec80034de03b90,0x68200732001504,0x80f64001a0201cc8,0x6ef9000000,0xc45f100440400f64,0x6e016c800080,0x622d8800100c81b1])) (L (p [0x10eb720,0x21d664000004,0xbbdc800005c45b90,0x12f372000009,0xfee80000481fdd0,0x5c83b9240801,0x1074002409021e8,0x81fbd000101,0x453924020481074,0x4040fce800080,0x8419c80010104739])) Z Z Z) (N (L (p [0x1c00877b20,0x45700c6410c418,0x18c80068c403590,0x23b807a2000477,0xe4400014c01ec8,0x8010042d99000900,0x85bb20814010b764,0x5c0216e8800003,0x82dd904090085b32,0x814010b664b8080,0x216c880070082d99])) (L (p [0x2d01005320,0x1c0900e64700814,0x1cc920700803991,0xc022180732000443,0xe6400383801cc8,0xb8380399220500,0x944b2001c0500d64,0x101494018c820280,0x4a3191c020280632,0x80a0139c640008c,0x401ac80011880319])) (L (p [0x40e006b20,0x585900d6400b004,0x19c801601003596,0x602020063200046b,0xe640000b201ec8,0x69600359000d01,0x672001a0400d64,0xa80808018c80011a,0x8039900002c007b2,0x42000ee400104,0x1ec800683c0399])) (L (p [0xae0104e720,0xd09de4000190,0x137c800031027d90,0x1e04fd2000019,0x117e400083222dc8,0x1024773a000205,0xee7400001944fe4,0x1094140c99000110,0x8193200000897ff2,0x22fee400001,0x85ff8800000c45f9])) (L (p [0x41764,0x67f9000000,0x75f90000000ebb2,0x80fee800000,0x482cc8000008cfb2])) Z Z Z) (N (L (p [0x6401807a2b,0x8040300e4400f006,0x1e0800029c03d91,0x20087732001201,0xef6400001c1dec8,0x2048043b99041c00,0x87732001c020ee64,0x1014021dac820280,0x43b1922050087692,0x80a010ed2410140,0x21d8482080043b99])) (L (p [0xf807b20,0x1c2d00b6400005a,0x16c800702003990,0xe0100732000043,0xf6401c00401c88,0x190080399000019,0xb3200000224664,0x900812014c800126,0x4039900170480732,0x5c040a00e6400083,0xe01cc8e168080299])) (L (p [0x213006f20,0x42600da4000808,0x18c800109803390,0x21300652000450,0xcc401700a013c8,0x20140359040407,0x8063248100f00a64,0x5c1e01cc80079e,0x803d1005b0100632,0x46900e6400000,0x9afc82020400319])) (L (p [0x108ef20,0x211ce4000046,0x52bc800000183f90,0x20a04e7200007f,0x9ee400084e13cc8,0x10102739000014,0x4f7200040509ce4,0x818139c80000a,0x427b900006504df2,0x9f09f6400004,0xc13f4800023c27f1])) Z Z Z Z) (N (L (p [0x5c01805a20,0x980300f44013006,0x1c8801300c03c10,0x30807a2bc0403,0xd4578080601888,0x20800c0391001c01,0x807a24006010d744,0x88f80601e8be0400,0xc0391002b01807a2,0x560300d45f0080,0x601c8801b80c02d1])) (L (p [0x42b806b20,0x40600e64000028,0x1ec800031803d90,0x4b007b2000011,0x24364000010486c8,0x368080399000038,0x7a200003200f64,0x32ec800000,0x891d924080100532,0x240900b64005c1,0x1cc800b82803d9])) (L (p [0x42b006b20,0x84e0500c65c0080a,0x18c820201403190,0x422806b2080a14,0xc640008c4019c8,0x2048300339042706,0x63208140c00ce4,0x109018018c801481,0x35900290200632,0x85500d6400982,0x801e480010100359])) (L (p [0x202082740,0x2003fe400001a,0x249d000005483b90,0x687b7200000d,0xf4e40000401edc8,0x10188199000000,0x303f200040603ce4,0x4149d000000,0x47f900020308e72,0x41411ce400002,0x223bc800000847b9])) Z Z Z Z) (N (L (p [0xac01807a20,0xda0300f44400806,0x1c8800480c03d10,0x4401807a2001c03,0xf4410240601c88,0x20e00c0391880201,0x8072238040300e44,0x10140601a8820280,0xc031104032480622,0xd80300f4401b00,0x601c8880180435d1])) (L (p [0x2801807a20,0x500300e44101406,0x1b8820280c03310,0x80501806a2201e03,0xe44103c0601c88,0x28803d1041001,0x8076210200300f44,0x700601f88f0800,0xc039104060180722,0x280300f4410106,0x2018c800115c0339])) (L (p [0x902006b20,0x8080a00d64900808,0x1ac800b81003590,0x409020063208080a,0xc64900808018cb,0x401010031904040e,0x63318040400c64,0xb80808018c8e0101,0x31904041200632,0x8081400c6400a00,0x801ac80140100319])) (L (p [0x161d2f20,0x2c03de400cc04,0x79c8000008b33a0,0x1d3f2000002,0x436e400001a75bc8,0x5445b9000006,0x82674001a02054e8,0x1a07bc800a80,0x80f3900000116274,0x3afe400000,0x487dc800002441ba])) Z Z Z Z) (N (L (p [0x21e007320,0x78010d76400dc20,0x14c880100c03990,0x901807b2002e03,0xf4410240601cc9,0x70100c0391040c01,0x8062200520300f44,0xa40601c8910a80,0xc03d12a080180722,0x1a0300f4400340,0x601a8950100c0391])) (L (p [0x42502806329,0x4140c00f44109418,0x188800890803d90,0x2210073200840c,0xf4440080601d88,0x480c03f1040901,0x80762084e0300e44,0x10900601c8820e00,0xc03b1220401806a2,0x20080300f4410100,0x601a8820200c0311])) (L (p [0x34007b20,0x1f00fe400005a,0x17c80000c805b92,0x4020480572000468,0xe6400093a01cc8,0x1270039900020f,0x80772002e2400e64,0xb404015c800110,0xc03b9005d02006b2,0x4822040096490200,0x8016c88010100319])) (L (p [0x206102720,0x40c20ce400083e,0xc9900000a40f790,0x1481e72000055,0x3de400001e1fdd0,0x103c0f39000007,0xafbe200007a0f7c4,0x48101e5c800005,0xc3db900020207a72,0x5efe400082,0x79c80000700f79])) Z Z Z Z) (N (L (p [0xd05006b20,0x1a015a564005412,0x1cc950102803990,0xd0100632002a0e,0xe640034021aac8,0x888003d9000810,0x73200042000e64,0x80021aec800030,0x803d900370100532,0x6e010d36400001,0xc01ecaf170080319])) (L (p [0x43602806920,0x86c0500c24400832,0x1cc800486403d90,0x40a0c807b2081219,0xe6410283201cc9,0x102864035900450c,0x807b2080a1900c64,0x287601ec80010e,0xc031910100c80732,0xa81900f6410941,0x401cc91128140359])) (L (p [0x4040800e640,0x200303fc4001038,0x3b9000800c3db10,0x111580ee4005608,0x1ec800ad5603b90,0x158200732003e04,0x80f6400560201cc8,0x8280399000000,0xc47f100020184f62,0x197e490200,0x4015c800902402f9])) (L (p [0x170101e720,0xa903be40000c8,0x7bc80550080f390,0x4b81ff200049b,0x3ce40000ae07bc8,0x2500fd9000014,0x1ef200002803ce4,0xac07bc800101,0x4813900020281e72,0x4503de400080,0xa239c80010304539])) Z Z Z Z) (N (L (p [0x5e0e01006320,0xb8050096401300a,0x18c803684003990,0x4d007b2001c10,0xe6400013201ec8,0x11f00399002c00,0xad6b200580200c64,0xb0021aac800883,0x40359000d0400732,0x1a0a00f640034d,0xe01ac80068200319])) (L (p [0x4060a006320,0x221400d64000828,0x1cc800105003590,0x20a0063200fe06,0xe64101818018c8,0x148180399005c03,0x5b2004c0600f24,0x18a001e8af0101,0x80319000d03006b2,0x9100f6400dc0,0xc016c801e01803c9])) (L (p [0x201907620,0x880901ec8400808,0x399000481007720,0x4090200e6408081c,0x1cc800440607b88,0x400c0ff1000201,0x81ee200040303cc4,0x140607b8820480,0xc933200440112664,0x597c400200,0x61ed8800100c3db1])) (L (p [0x20a01e720,0x5d03de4004822,0x73c80090200ef90,0x80101e72000009,0x3de400081407bc8,0x90080f7900000b,0x81ef200040903ce4,0x814079c800900,0x80f3900340101e72,0x42403ce400083,0x8079c80230080f39])) Z Z Z Z))
def p11u2d5 := pageBank E 8 170 50 (N (N (L (p [0x14c02,0xe640000018c03d,0x900003e010b74400,0x70202d990000c6,0x200e640020f8042,0xd9100001c090b664,0xe010282d990000,0x2e0e0b6444090600,0x42d11102818010b4,0x4400e010302d1100,0x3404010b4440000a,0x8382d91000840010,0xb644002051940319])) (L (p [0x48f,0x9cc4000010ec453,0x90000040c2fcc400,0xb80c45b1000818,0x3114c40000a80c4,0x5b100001a0901cc8,0x107f10000,0x241ec40000100,0xc759100008803116,0xc40020200c453100,0x20040303cc400004,0x80c0f71000812030,0x3cc40020e00c0f31])) Z Z Z Z Z Z) (N (L (p [0x445603,0xd4402b0400c039,0x100ad560300d4402,0xb0400c031100f812,0x300e4402b0100c0,0x31100dc040300a44,0x21e00c03810001,0x4e0200e640001900,0x83b9900018a0200e,0x64000168083a9900,0x1c090ee6400007,0x703b99003804050,0xec6400e010143b09])) (L (p [0x480409,0x38e40000107c0f3,0x900015202038e400,0x125c0f39000004,0x9403c64000010307,0x5190000001f0f6e4,0x8e9390000,0x151d6640000003,0x44539000000023ac,0xe40000008045b900,0x42003ce400000,0x348339000000021,0x1ce40000127c2719])) Z Z Z Z Z Z) (N (L (p [0x341003,0xc440150480c039,0x10034040300c4400,0x1b803d1011010,0x300e440002180c0,0x3c10000dc0200e44,0x1900807910110,0x120300e4402d0100,0xc02910038120300e,0x440022180c038100,0x38380300e45c0202,0x80c0311102406490,0xc44000011840311])) (L (p [0x447c4,0x911b10000,0x43a58c640000005,0xc75990000001f116,0xe40000007c83b900,0x4041d46401204,0x80e39000024090,0x39e40000007c0f79])) Z Z Z Z Z Z) (L (p [0x380426,0xc6400e01098030,0x90038045000c4400,0x54659900001a,0x900c6400d010280,0x31900002a2d00a64,0x683803190000,0x122000e640000708,0x399005c100300e,0x440170480c039110,0x24180300c4401106,0x80c0351003410030,0xe4400d3780c0351])) (L (p [0x15002,0xe6401207024029,0x900b4044300a6400,0x490c039900002e,0x2d00a640000707c0,0x39900b4040500864,0x20290c03090000,0x48d00c440001900,0x8191900b4040c008,0x6400e04830031970,0x8140c00c6400205,0x198031900084c610,0xd04002131840301])) (L (p [0x10103803,0xc444040800c031,0x10010380300d4400,0x20a00c0311000004,0x1400c64000012580,0x3990000006700f44,0x400890990000,0x9243640000407,0xc03990000046700e,0x4400001254039900,0x64024ae6400001,0x249099000000171,0x96640000487c0399])) (L (p [0x84c14,0xc240000787c039,0x90000045900c6400,0x11600319000808,0x2000c64000068900,0x31900dc040400864,0x2020f003190008,0xc5000c44002048e,0xc03190008143b00c,0x6442505030031100,0x8840c00c4500202,0xc0311002408030,0xd444090200c0311])) (L (p [0x80649,0x114c40020800c0f3,0x10000380303dc400,0x1580d617100007c,0x3116c4000158240,0x7320000040311cc4,0x1207c03999020,0x404008640120481,0x2590000081f00d,0x6400019008091990,0x812040086400202,0x7c031900b404040,0x8640020210c0319])))
def p11u2d6 := pageBank E 7 14 49 (L (p [0x68ea3,0x20000680c4531000,0xac0622988001500,0x900a6400000068ca,0x32000068b4021900,0x682406018880ac12,0x300c4405a020287,0x41200000038c7990,0x3180818018880381,0x20c0b4478040a060,0x5a22000068382d11]))
def p11u2d7 := pageBank E 6 1 31 (L 0x718c1911)
namespace Cp10u3d5
def R := chunk B p10u3d5 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe noNext ok
theorem a0 : R 0 6 (p [0x22324160b058,0x8c860a2ba2932024,0xaa0b8282e0b1505a,0xaaaa2822c920b058,0x2c90514598580ab0,0xc161745762a03555,0x5402002008200059,0x1100d12230102f22,0x7205e45000020800,0x34160255944242a,0x3146caaa0000410,0x8124180a45901,0x459449491611400,0x16400602083094,0x43651899ec300a48]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d5
namespace Cp10u3d4
def R := chunk B p10u3d4 p10u3d5 6 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem a0 : Q 0 [0x24b12cac89492412,0xcb2252489511289c,0xcacb2c0d59244928,0x2252262000181646,0x80051061860080,0x2006020039918618,0x574600d801809a20,0x2dc2d88094962595,0x9129248259625944,0x348944c44acb0356,0x49124805b4898800,0x605918020014418,0x61816416c400c040,0x230c2ba3006c05b8,0x9b016e16c404800,0x30ca8b0034000d,0x1953440e8030d041,0x211a7a0382220d55,0xd000000c32a2c340,0x2d8068c6b301b01a,0xc341013211a7a0,0x381595d000006195,0x160068020360c00c,0x341044469e80e084,0x836220d55d092492,0x41244a4961127459,0xed285929ad5cd84e,0x68f7c4e66aeca6eb] := by decide +kernel
theorem a1 : Q 8 [0x36db6749349d9,0x9d89243608383789,0x65944965ba3b658a,0xc86688cd92490582,0x9330b2232031582a,0x330b099051452661,0x62b0c151745760b0,0xaaeaaa8a88a8a489,0x44a2512924122495,0x4a4898894ea21a75,0x120d44a7510d3a89,0x682dada00092492,0x5d25d24d269b192e,0x921384909ba43749,0x34b74db6c329a5b9,0x24905829330a0c90,0xc560705466459162,0x320a28a4c24580ab,0xc1617457665406a,0xbaaab24920b05266,0x164464862b0584c8,0x28a29330b15860a8,0xcc2bb05455755545,0x4454402010080001,0x4400118106896220,0x1888040c0b204b01,0x6e223094405b1b40,0x5b82004104136505,0xca882082c9b2a25b,0x4417cf8bef14717d,0x82cb3ce2fbe71e4d] := by decide +kernel
theorem a2 : Q 16 [0x9048000b20230,0xc010010240602300,0x4100e0905b0438ec,0x979798c44041808c,0xa8c525f30b60862,0xc24a8c1200c00200,0x1640300080208000,0x7320426023120630,0x1062230a4be60149,0x30c00b202002,0x8071816c400c008,0xc30104184a343651,0x899ec300b2920020,0x18600590004100e,0x820186020804a3,0x43651899ec300a48,0x1801040460080,0x6814a6202302c800,0x8124046029c2c808,0x22ca24a48b08a8a4,0xb66565924904b2cb,0x25925165b32b2d91,0x28900a2565920b2c,0xa21524b665659249,0x4b2d995b06d221a,0x8b2d9128900a2565,0x920056b28854a12a,0x41004a1220229704,0x648886164a22422,0x44042b0415c1016c,0x485b10582ba5c901] := by decide +kernel
theorem a3 : Q 24 [0x186820204a01b28,0x1719581880d00604,0xc160255944246540,0x6292365550680001,0x86820069a05c00a8,0x80018682c0aca212,0x15018a48d9556490,0x4120808808bec151,0x1011443641011ec1,0x56280208202d890,0xb620b057ec901924,0x9cc94582f3251649,0xc0616c5f45460ac,0x586c06624b258a8c,0xc4584d25f38bee62,0x2f3cbee022f24b05,0xf2f325f0c962f22f,0x2880f00800002080,0x8c01040780001440,0x51000920230148b2,0x208b2892922c22a,0x292492502592c904,0x900eaa507691eca0,0x95f04738201c9399,0xce78bae49041141,0x110117d82a22022,0xc5091011ec105628,0x1011ec10561405b1,0x4160ae49249cc94,0x582f32516484c061,0x6c5f45460ac59cb8,0xf201e624be192c5,0x4663cbce1a492f9c,0x5f731179808bc92c,0x17cbcc964b179151] := by decide +kernel
theorem a4 : Q 32 [0x1b6db1381dad9d,0xed4e876c48ec1d0e,0x180e231188c9058,0x2c1648622280c501,0x8a0399164501c464,0x3051406280e61407,0x154a70529c162a0,0x3555551479840708,0xd101a30c2030180,0xd16406881f4ddef9,0x5ded105a29bbda6,0xd369b00023000410,0x118020620500c051,0x7d8c0118605b8ece,0x46c28808caab251a,0x209008040200020,0x80023020d00c4643,0x11008181641a2486,0x2230340a03836145,0x620145041041c654,0x6544104164d95185,0x107966817c4177be,0x4165905bcf1e4105,0x82c0186000821a09,0x181a002003058682,0x44a25c1b06ca05c6,0x5606290c97889892,0xf304aa0b10d04828,0xb54a6a94c018000d,0x104030001a20b000,0xe001ccaa282712f,0x11090a8c62209555] := by decide +kernel
theorem a5 : Q 40 [0x2492497,0x4974934924909bae,0xba4b26a23b65926e,0xb682de64bacba606,0x43340609e2324905,0x829330b222882792,0x2b0544062c905145,0x266162b0c1617457,0x62a0355d55500000,0x61a0801a00201a32,0xa20c00c341605651,0x90a80c6808caaa0,0x46000820230046,0xc010301403010402,0x30c0b71d00c04114,0x4046555928c2c209,0x2300041011802,0x16c0a0180a2fb00,0x8c302dc7614c5101,0x195564a30b082602,0x8eb0188c90582c04,0x590b70156514d151,0x8082cc860a280c54,0x5180a2a94e0a5382,0xa31529aa2a2a8a2a,0x2881f00804023000,0x410004020d05b888,0x6223033b008c302,0xdc461236144042aa,0xc04414a608208268,0x2882882082696d12,0x9833b5982c144460,0xa6d36888f144177b] := by decide +kernel
theorem a6 : Q 48 [0x4020100010,0x400100834031190c,0x446059001041a248,0x6223002c808228ac,0x4158161141041071,0x9519510410753654,0x6144164dc417ca3a,0xea0b79e3cbcc105b,0xcc16000003441010,0xd10580800100,0x1ca8b0d049788848,0xca8c62232aac4649,0x20b0582a30190124,0x2721828ae8aec060,0x24c862a9b160208a,0x8a3ac05529c160a8,0xc05555505c345445,0x46488c90582cc283,0x322cc464462b0546,0xa0cd21828ae8a4b,0xb05066255e60bcc1,0x4d99529aaa9aaba2,0x9248001000104046,0x590081800280602,0x30c301003011b004,0xa1510d1a1a09922,0x324160b30a0cc8b3,0x218ac0e0a8c44504,0x7acd21828ae8a4b,0xb2024aa538294e0a,0x6cca94d554d55d14,0x9240008000820230,0x2c8c0b2016c0a018,0xa3a8c30c048531b,0x40a1510d1a1a09] := by decide +kernel
theorem a7 : Q 56 [0x302c8,0xc010041061860590,0x6814a62020104318,0x576120d122301045,0x15882b028ac5592c,0x924824b250259128,0x3512a7226281418,0x3cb04738207f96f9,0xc563de2309924160,0xb054603118092139,0xc245a4574576028,0x8e790c56062c0411,0x5147580aa5382c14,0xa70155554170d151,0x44462a324261320b,0x582a30184c46404,0x5145808a8c064331,0x2596ac0c5218a8ba,0xcb8892f982a2e8bc,0xbafb808bcaaa94d5,0x298a88a8a203c000,0x820000d05809565,0x1090a80c51b2aac2,0x83867ff201e104f0,0x31ee6bae49203011,0x60a8c164901868aa,0x8b0d8690fde60a6c,0x45867a9b54d8082,0x2c28eb21f7d161f4,0x51610000061a0808,0x69a00346544000c,0x3416056510919501,0x8a48d95540000186,0x82006812806caa88,0x30030d05801a32b2,0x8848540634046555] := by decide +kernel
theorem a8 : Q 64 [0x3460008,0x21a09068c4815812,0x814130d344a30946,0x90c261a0802c9882,0x5534b70d0e8a2b0e,0x800d180020868240,0xac0940a0d86c2f31,0x28c251a430900590,0x560954d2dc343a28,0xac3a93a9244a5124,0x4a41275409d40054,0xbd7a506432bf4a0e,0x96ae6bae480c9058,0x2a30116488c828a2,0xa3018090e4c41545,0x151445462bcc1793,0x45462a0b54062a2a,0x8a88a8a203c00060,0x4101180208000a2,0x230004901180a70,0xb20208b2892922c2,0x2a324920b0546616,0x4920a28a8cc2c464,0xc5514526022a315e,0x60a8cc2a30525501,0x8aa8a8a31192482c,0x160a8c06444990c1,0x4574576030126454,0x51514454602a94e0,0xa5382a3015416aaa,0xb868a8a22a200c0,0xb230040104186180,0x200205101001cc8c,0x8630aec241a2446,0x208171131028ac5] := by decide +kernel
theorem a9 : R 72 5 (p [0x20002080103,0x344848d81a0505c,0x830bc880515141a2,0x39d105fcb3994d76,0xf2e490582a30588,0xc862a9b145985995,0x5c1417058accaaa,0x37ae0382e39d87c,0xe13a3cb4473c461,0x32482c160a8c0623,0x11242721848b48ae,0x8aec05109c8a8a2a,0x288a880c17c05529,0xc14a70529c05529a,0xaa82e1a2a28ea2a2,0x9249251259290a59,0x449d40d4102f5c99,0xfe48e7260b90e139,0xaeb0000208000409,0x20c0522c80822ca2,0x4a48b08a8a0d182e,0x8827e4e6535d9aeb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk B p10u3d3 p10u3d4 77 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem a0 : Q 0 [0x114514618,0x537080d101ea8b28,0xa4d1e5101a28b3ac,0x3080d101a203d516,0x417cb4c17c80d27c,0xf8c17080f58407cd,0x34d36d60396d3594,0xd80e1859a680b9b6,0xb36500f35984d84d,0x96d72da6b309b09a,0x6379dad6663e1dec,0xc76b4dbedf6b2cb2,0x492482596596c895,0x802254b64b665128,0x2128112a09616d0,0x2bb052fc15d8265e,0xaecd673319af6db,0x61dd20d3b5bb324d,0x20ca48ef9c490071,0xdf38bef97d8ed56b,0xb5db2faaccbd56bb,0x359ce466b249249a,0x5d74995d24975db5,0xd25935175d65ba00,0xe494c569b45d203a,0x516a358f51c0f997,0xa17bece6a35dc4dd,0x6924b24912824964,0x922508964b122c4b,0x64b12c8b0963b42f,0x28d5d9a97e69979a,0xbb2d9ccd5d8cdd69,0x24b24912b048949d,0x4897401d61512912,0x92256113b859ed28,0x5464a6ac79ab2e6a,0xecd32fc4e669978c,0xdd68949249225609,0x124803a492152492,0x2561127459ed2854,0x64a6aecd5bf352fc,0xd32fc4e66aec66eb] := by decide +kernel
theorem a1 : Q 8 [0x2cb2,0xc924928965965b22,0x55201592d92d994a,0x90886904a94110c2,0x218272e0a4382730,0x413c139b8ce66b35,0xedb6c4d3cd3b5bb3,0x24d2090c763b0476,0x3bb18ec11dd8f11d,0xd8d5672e7331f558,0x23aace7d3399acd6,0x40201008c3002,0x8808c01040208278,0xc311003011816460,0x59181641a2588806,0x28ea302c8c0b201,0x7506896222d7014,0x7518161f16b1a3a2,0xd705ae5ac3b2d609,0x410410590593650,0x5ca8ea0b2088d560,0x8e0b38dcc144111a,0x223059119ec1641d,0x4d951b5a3a82c3f8,0xeaf1f1a28bc757ce,0x3abe7578d0f9d59a,0x730446082082c82c,0x9b282e5441044609,0xe08e0e2088d10446,0x8c2c164164164d95,0x1051071d5e2b3442,0x78eac1659e71d5f3,0x8f26ed99d99ccece,0xe0766766733b1391,0xdb68c925560ea0b3,0xadd686cf6484c96d,0x82cb2eeb98af1a6e,0xd99cce6733b3b81d,0x996706f13994733a,0xdde3242799075cce,0xb778c9099207e0ea,0x81bbbbc663c69ac,0xb2cb36da8bb75643,0x64eec84d93da4d93,0xddbe309817ea04e8,0xb0d9f7b4fc6a3017] := by decide +kernel
theorem a2 : Q 16 [0x924924965936ba,0x4bacb26d3492596d,0x83f92c8efa64ba13,0x259659ec164b2c96,0x4909bae374264847,0x9a10e3b65ecc19c9,0xd82da64b2dd658e,0xd16cb367347719a2,0x30582fe676d99cce,0xce9269399641ff6c,0x484c9651259799cc,0xec4e0760de0d92cb,0x28a4c965ba3b6598,0xdc6688cd14514514,0x162c2a8aa82c5855,0x155345245058a2a2,0x2a24b155018a88a4,0x9a2a22a2afaa80c5,0x45515534524960be,0x5a62f2a82c545505,0x80d262928b2d5059,0x2d360b8992c96a82,0xc96e35416a80d534,0x7aaa0b0183bed99,0xd99ccecee0766766,0x733b1391db121325,0x90496deb72cc9659,0x7525b6ee6d98f1a,0x684c26db09d8c268,0xb09e8c260de0ce13,0xd984d16136984f67,0xd345b6de6dbb1967,0x967bcdf6a3bda28a,0x28f30b0e10184d16,0x406ab45105f46145,0x86880c15d164068c,0x2880c660309a2c80,0xd161bcf905bcde60,0xb79a21b61ded873b,0x61b0d25a965640a4,0x928165910d221a4a,0x10d221e6565964ea,0x2510d250866a4820,0x88689cbdae376b54,0x7b5adbdac0fdc673,0x34d692d4b2b20524,0x940b2c436510d221,0xa8434435964ea251,0xd250866a4104434,0x4e5ed71bb5aa3dad,0x51ed605ee3399a6b] := by decide +kernel
theorem a3 : Q 24 [0x4,0x924261339928b05e,0x64a2c30d9c8ac31e,0x13011585fc049653,0xf054603c88c5e61b,0xca8e132180cb58be,0x8a8c318b0ce5c079,0xaf9892cb259a392,0xdc62a2eb2e63cb4c,0x97ce3ab988bcf3ab,0x9282a31792582f96,0x992cd1c96c3161e5,0x462f2884fce64909,0x84ce64a2c179928b,0x27219e18f2022b0b,0x78092e722a301e44,0x6294e1b0984c0602,0x2fa2a3011640790a,0x79892cb259a392c8,0x62a2e84e63cb4e1a,0x492f9c7573117980,0x8bc92c17cb4c964b,0x1791510080012090,0x804016404600821,0x7e002085b824088c,0x602302a31860080,0x408202300410a700,0x92cb16b0e38ec979,0x698c463010602888,0xc60546292f996b0e,0x3161254609491291,0x28944ac922560912,0x912895964912b0a9,0x625944a50344ac4a,0xac1b0d58965124b2,0xd3aa91da2d12e84d,0x625670d25125bb9a,0xc28ad12894e9323a,0x5a008a88001030c0,0x1008028808c01001,0x180201020808c302,0xc824088c0602303a,0x300e64024b6c5ac6,0x8ec1583463010602,0x8ea303a3140ae5ac,0x522c209041041059,0x59b5c20b8518582,0x85782085382cdac,0x144144105905936d,0x68828836b7ddad67,0xcbedf6088d9663e1,0xbccc76b05bedf668,0x2082082b30719467,0x2a3a82c8213e0820,0x9a08cc144d60b208,0x2682898d1d4164dc,0x6c61b1998d15188c,0x66fbc797dbec66f3,0x19c2d244a2512894,0x4ac9225609124ac4,0xb2b21da44ac4b22a,0x256259589653a9c6,0x897426b12c83512b,0x12ca24909a7538d1,0x2e84d62425c1b056,0x8971837ac298d128,0x94e9333447401151] := by decide +kernel
theorem a4 : Q 32 [0x3,0x6db6a5d84ddb6649,0x7413597835f10c86,0xe2fba51749acb30,0xa6d4623397119cc2,0xfc1fd971bd99cdf6,0xeb492592c9281259,0x2c92092d920325b3,0x29004648763684bc,0x413970521c10b704,0xe64c03b8ce65b75c,0x921924861a2c1618,0x68b0c36432480c07,0xd82a30116186c849,0x301e44701155218a,0x8c061558b09b0185,0xba5aa2a30b62c2ef,0xb096ee72516115dc,0xe4a0da2c3e80e191,0xfa9ba67725161854,0x62c28ea924b25964,0xa0592d835d644341,0x64b2cb24124010ea,0xa53a1da47b28272e,0xaab8273042bc939,0xb8ce78bad64924b2,0xc940b60d74924124,0xb2c904900eaa53a1,0xda47b28272e0aab8,0x290e08539273719c,0xf175a4814ea053a9,0x250275d4434a9511,0xd10d3aa944388a2,0x1a21a75528871144,0x34821492515ffb5c,0x6ed690f6b39dac1b,0xdc67334d6eba0bb4,0xbb4ba8834d8dda6c,0x6ea2ecec86ed2434,0x4874d25ba4061309,0xa4d7ff571b399cf5,0x60cfb339a8cd7248,0x94104124819e8404,0x12e080c10d509509,0x10110117d82a2203,0x584435426484404,0x4b58bec15110c705,0x8442d880844a23a8,0x8910c705ac496b03,0x41618d11d590d901] := by decide +kernel
theorem a5 : Q 40 [0x1b66766733b1,0x381d99d99ccecee4,0x76b7124c2c1d4167,0x5b836484c9b5967b,0x5964a723c2bc537,0x40068186001a0182,0x1a09068068c00340,0x2a886824636d1802,0xc161a0936762518,0x1bad00e59aac315d,0xa596c42d826222f3,0xd47504833b5466a,0x80cd34d371965b4d,0x65872c2ab34d0ff3,0x653650f7359619b0,0x9b29b2da6b308ce1,0x3586fbc79799a1b6,0x1dec66db34361b61,0xb0d258965644a492,0x965912916d22544,0x89ccacb2c89241a0,0x14ea44a2404a084a,0x35fbcd8d9aeb34a9,0xcc612e69ccc68de9,0x2c4b2b22524904b2,0xc4b28b6912eb2d41,0x5a59644920d00a75,0x2251202504251afd,0xe6c6cd759b5b3184,0x79a7331a37800208,0x2190d3d101430,0x1a865e840b6904,0x865e840b6110d080,0xb712de64e1bbc0cf,0x81de88e6b0000062,0x2982622902500d18,0x10e7b0105b180ec9,0x64b8081d8d886b81,0xd92f864b8081de2f,0xb25e23bb181dcc49,0x7ce2fb15a5bd6cc7,0xc5618e2b0e729f35,0xce64924e64a2c179,0x928b0c36721de1cf,0x24279808ace70125,0xce454603c88c5e4a,0x72406022fa2a3011,0x6186c06624b258a8,0xcc4584d25f38eae6,0x22f3ceae4a0da2f2,0x4b05f2d3259a392e,0x62c3ca8c5e510df] := by decide +kernel
theorem a6 : Q 48 [0x4107505904134144,0x147505904460cafb,0x4060ea8ea9338f0,0x5904460b2686cd2b,0x745168b3b82cb36b,0x12705860a3a82cb0,0xe585460da8ea684c,0x5145018ae8a2aa2a,0xa2aa88a0aa031511,0x4062ba28be8a2828,0xaa0315114162baa8,0xed5a55a4501aa8d2,0x8b14101ebeb0c554,0x55406282a80c547d,0xf5501fb2fa9b1615,0x406a80d501a3aaa0,0x334260820aac1641,0x4d0510515583682,0x24e0b20825b05860,0xa37306d05560b26f,0x8cb77346760aaca6,0xa2ab043703818af,0x560f4d1559b53249,0x24264924ba4ba132,0x5934924264924d24,0xba1325901924b2c9,0x75dd19baa8cd51a2,0xcc0ea649aab25929,0x932a8ed34f26d81d,0x200040201008c301,0x40460082010447c,0x60681416202302c8,0xc0b2302c83403119,0xc051d4605918164,0x20ea0d12c464301,0x475181e583461467,0x914c6218c614c62,0xa20820820b20b38c,0xa8ca8ea0b2088d56,0x22e0b26887820ba9,0x82888c164467b059,0x753654614750796,0x687fe21b05c4f999,0x82da78f2d305160b,0x6982f06088c10410,0x59059c6546544104,0x4623e22e09a20e08,0x2c111a30b0590590,0x59341461441343df,0x10d82e27cb6c1659,0x5b4f1e410582c1a,0x186001a01821a0,0x9069a21e01a68838,0xc0105510d049a8b1,0x86001a0182c34122,0x512e0d83650f700e,0xdaac315c64bc44c,0x49698255058c61a8,0x88c120a2d519aa33] := by decide +kernel
theorem a7 : Q 56 [0x1249213249,0x25d25d0992c9a492,0x1324926925d0992c,0x80c924965975d742,0x6133496d90db649b,0xada5326945936b0e,0x93556e84d2596596,0x492096cb254a8b2c,0xb22510c02b2cb225,0x10c0231885141418,0x229e0893822ce483,0x7b8d0bcc66bdb6d8,0x9c0ec1bd4d8f43ad,0xd8921822b8700c06,0x234188c51c57d23d,0x960cfb342f699ac1,0xd41d41d4164104d0,0x510510411183a9aa,0x334add14983aa293,0x59d4d9c11182c9b,0x69a56e8a4d16c705,0x9b6d629e0b0c1475,0x5872a3aca880c4d,0xf5d556235188d27a,0xa4f51188d4656e93,0x157d4d9cfbee628e,0xabf9aad27ebd7e7a,0xb49fadf693bd897b,0x2cb2c86ed09dbab2,0xc9ecd9ed6516ca4d,0x9b5909b6f5676627,0xe1b8986e273b0446,0xb20820826828828,0x88c1b41118a78a38,0x3e305560b38f8c11,0x182fe6088c104db5,0xa20a22307a62313f,0x582888c10da6d36,0x888f1d9a22305c4d,0x149a28a3cc203840,0x61345901a28a4c4d,0xc4bd18535d14da29,0x301a4ef603bda2cc,0x2880c0603d516406,0x8a6e27c82e268b20,0xb4537134dced369b] := by decide +kernel
theorem a8 : Q 64 [0x4107504106535135,0x1d41641d41041341,0x1828ea0b2082cb2,0x6a8c14516da3aea6,0x9a53451d4265391c,0xb0e8c1b40693099a,0x79a1300605918020,0x820c30c01001028,0x80800e6460431857,0x6120d122301040b8,0x898814562a28345b,0x1d119f459dc5606e,0x3342f07960820ea0,0xb20826828828ea0b,0x20ea0b3682230650,0xd820307547511822,0x30593436695ba28b,0x75475d6d62ce0b0,0xc14465c165872c2a,0x306d01a4cd098030,0x2c8c010041061860,0x5906814a62020104,0x318576120d122301,0x4515882b028ac54,0x50688aba231e8b3b,0x8438138cd0bc1e58,0x2083a82c8209a0a2,0xa3a82c8223065d5,0x8203075475499c78,0x2230593436695ba2,0x8b459ded62be0b0c,0x14461c165872c2a3,0x6d01a4cd09edb6c,0x4e076d6ecc92e826,0x8ec37b9bdea517a1,0xc1b8190c468311a4,0x7b6c1fd962ffb342,0xf10f759213249249,0x25d25d0992c9a492,0x13098bf92492cb34,0x92e84c2603259649,0x2ebae84c964d2476,0xcb24dd6d05b4c975,0x974a2d86e3344603,0x177041041059059c,0x6546544104460822,0x3559a082c1441659,0x590593414614413,0x45bc164177b05947,0x5d416d3c7904160b] := by decide +kernel
theorem a9 : Q 72 [0x8a28a22b,0xe407c80d268b2034,0x5146144060b01a4d,0x164068c2e115c0ca,0x68eba80d26a34607,0x531580e16886c068,0x80c27038980e0603,0x85c2c10410416416,0x71951951d4164111,0xb4c11182c9a082c1,0x44460b20b20b2682,0x8c28ea0b268e7e21,0xb05c4f96d82da78f,0x2d305160b6982e17,0x2184c92406022c15,0x182c30d90c23af1c,0x73984c8794d780c3,0xafae3908a0b90c90,0x1808aa8b05861b08,0xe7fbcc14d808b0c3,0x7d4daa6c04116147,0x592c238fefa2c3eb,0xc58458411182082,0x838ca8ca8ea0b20,0x88c6fc6dc1041644,0x668d7820b0446888,0xe160826828c28ea0,0xb26e20be51d7505b,0x4f1e5a60da0b6982,0xe172446130180c82,0xc151808a8c062288,0xd3c06431581c1518,0xa3a8a880ea70180,0xa3ac44909c86122d,0x22ba2a2e84e0289a,0xbc04990c055618a6,0x8a8a3ac04165519c,0x14670115180aa335,0x406a82e1a2a28ea2,0xa28eb1191184c060,0x320b0582a30188a2,0x34f0990c5622280e,0x22a301444701475,0x80921390c245a457,0x4576232180ab0314,0xd80822a28eb01059,0x54670582a3015555,0x4170d15115192030,0x1924309160b0c345,0x8648603248613ec1,0x61868b0c9cc06520,0x86e12084fd347565,0x161455701a58ae0a,0x2b868aec045a5574,0x585d09c35d7dc049,0xf587ea6fd82c22c3,0xa8e490c26480c04,0x582a305861b2184c,0x92180fb0582c30d9,0xcc2603c86e024b6c,0x571aa4315d90fa2b,0x829b0116186fb035,0x4d80822c28eb2506,0xdf7df58725161161] := by decide +kernel
theorem a10 : Q 80 [0x111924,0x261320b0546022a3,0x188a23cf2228993,0xc264041560a8a22a,0x30145470984c828a,0x2a30115180c86624,0xb2d5618ae3151759,0x70144464be60a8ba,0x2f2eeae022f2a82d,0x519aa3315144462a,0x2886fa28a28f3080,0xe101a203d5165149,0xa30a29b451675851,0x180c06880f54594,0xdc4f905a20349a21,0xb4da6c06934dd0e4,0x88c84c264160a8c0,0x4546031191184c8a,0xc151808a8c061288,0x4e1320208a28a8a2,0x2a30147472184aac,0x315d15175b701259,0xa58ae0a8ba28ae02,0xa82e1aa8cd5018a8,0xa223151475000006,0x1a080812806ca3be,0x32b03101a00c0982,0xc04ab28848ca80c5,0x246caab0a0e11d78,0x553f90af8417d866,0x5e6bac1a000061a0,0x801a68ef80151000,0x30d05815944242a0,0x31491b2aac283853,0x5e154fe429e11776,0x19979aeb88c46230,0x980c064160a8c045,0x90147580a3ac8622,0x280c5058a880d270,0x147514070145a701,0x25988a29390c2457,0x45058a880d270124,0xc9e02ec8602ab0c5,0x345451d622a8ce0a,0x33808a8c5466a80c,0x5455151151446fd1,0x451d51d457c80f90,0x1a4d1d4068a3aa29,0x38790182c0693462,0x1d169d0e11d715aa,0xe07f32995b80e169,0x3f5a30b81d4c5653,0xa9a2fb01c2d181d4,0xe071301c2e060349,0x80e170b1b7920301,0x924309160b0c3458,0x64060324863a2aa2,0xc30d16190ce6720a,0xae43ca6bc44155fa,0x68eadac585155c86,0x962b828acda9c345,0x7603ed30562c2038,0x5c3517dc049f587e,0xb0c5f458458611af] := by decide +kernel
theorem a11 : Q 88 [0x496c,0xcacb24b2412cb2c9,0x64b2896ccacb643b,0x5a220159644a00d4,0x4a82b10768141826,0x4e0f2c13570481cb,0x6c3e6332f9223098,0xc064160a8c04546,0x31184bb1144dde0,0x3218ad30546028ea,0x2a32c051d602484e,0x430916915d151742,0x7014751513643015,0x58629a2a20319f80,0x82caa33828ce0228,0xce02a8cd501aa0b8,0x68a8a22315147549,0x6ccacb24b2412cb6,0x656c3ee912a0ad2d,0x914d688805659128,0x3512a0ac42da050,0x60c4383cb049fc11,0xffe5b0f98ccbe488,0xc26030190582a301,0x15180c4511ef80c8,0x62ac382a30147515,0x101d4e028eb11242,0x721848b48ae8a8ba,0x1380a24ff2180aac,0x314d151018c7c041,0x65519c1467011467,0x15466a80d505c34,0x5451118a8a3a8040,0x2010001040011810,0x68062321888040c0,0xb20d124311181a05,0x1c1b0a2b100a2a2,0x834469d1377444dc,0x33c13c6665e09ac1,0x410719519510410,0x593654614411f734,0x77f105def9059641,0x6f3c7904160b85a0,0xc7bcc7e1625e18e0,0x8f5332f559ac0186,0x821a09181a002,0x305868244a25c1,0xb06ca3be32b03148,0x64bc44c497982550,0x5886824145aa5354,0xa70a0e14971585fc,0x23cec332f0060003,0x44100c0006882c00,0x3800732a8a09c4b,0xc44242a318882555,0x6141c26af0a6b8ac,0x2de1327619979aeb] := by decide +kernel
theorem a12 : Q 96 [0x40000104,0x46001c003990689,0x91b002c808c0d02,0x82e4051d46145620,0x230bc825141f44dd,0xd11a74483f2690e3,0x34bf04d71191184c,0x920b0546022a3018,0x8a241f0990146431,0x5888a880c5460288,0x8e230990c245a457,0x4545d09c051d6454,0x51514454602a8ce0,0xa33808a8c05529aa,0x354170d15147515,0x147592230980c905,0x82a30115180c4613,0x248ac151808a8c06,0x230990c245718a43,0x15175b70147590b6,0xaa28a8a22a30154,0x5705159a2a30154a,0x6a80d519c345451d,0x45451d40068c0010,0x4341205604a05058,0x86c2f3048946128d,0x1d82b04e00590d04,0xc343a2c21d8507e1,0x8dc35b19893c290e,0x33c99a6b496492c9,0x2892c96c94496c96,0xcca5165944968b04,0xa0f926ae49ab929,0xe49bbb8d2fcd75a,0xc924965928924929,0x964b2512ca24ea24,0x1ab040a0f826ee4a,0xa79290e4953b8d2f,0xcd75a4b249659289,0x24965925b2512ca2,0x4ea241ab040a0c13,0x1f2553c93992eaee,0x396f35d7b6db3ba1,0xdb6ceed9d261d0e3,0x6511a0c46d2f4348,0xf65afbd0d7de466b] := by decide +kernel
theorem a13 : Q 104 [0x124924,0x912b04894894b244,0xac2a49244ac224ea,0x256160b4a1614e9a,0x8334c1cd2a7345bf,0x155734d6335d8341,0xa0d180020804a0d1,0x28364305721049ba,0x3184a251a1305609,0x2401643443443458,0x4ede18dc31b198a7,0xc31b19f6cd359a6c,0xa6ca6c26c26cb2ca,0x6c22b3746dbc4d05,0xf30a8f185472c2a3,0x5bccede364ff531,0x4779c6ea7db519ac,0x924925d25d24d249,0x9e8e925d26125d2,0x5d24dc6926195468,0x351af3c8d7dda627,0xea33df699ad244a4,0x952894a249244344,0xa4892528110d449d,0x448341a1584eddc6,0x63ee373771aabb8e,0x3dc702e6bac0000,0x68d0400000d1a0b,0x1a04a30055161a0,0x1a32b8886855d00c,0x5613b7849fe15171,0x5aabc242ec359734,0xdfc0000068d04000,0xd1a0b01a04a300,0x55161a15c4419574,0x4b1106c5613b7849,0xfe151715aabc260e,0xc35bf35d64924934,0xbae93092493492e9,0x24325d261c61a4d0,0x5bccede86d2f437a,0xfd9af3d0d79d466b] := by decide +kernel
theorem a14 : Q 112 [0x13ae917a4,0x924a2752493a894a,0x24894824ea813a89,0x68342a4ede941fa,0x50643397a5074aec,0xd75a24944a54a4ea,0x89128954a253a899,0xa25128954a253a8,0x990a25248280074e,0xddd41f7506ea0e95,0xff77f669ac96d934,0xd8c976764c24924d,0x24ba4c24ba4ba49a,0x4c329b2cecedd068,0x39da0ec6bff3bfda,0x8cd60004000d00c1,0x6800d00c14124,0x31282a8b0d0ae221,0xa15058b0c351d41b,0xd5613b7849fe11d,0x715aabc244ec3597,0x35d692492cb250d4,0x924b225286a35275,0x28162a04ea243a68,0x5613b784dde14d71,0x5aabc260ec35bf35,0xd6924b24912b0489,0x2524912b0a924912,0xb089dc2c16942c30,0xd35066c079aeae68,0xe7e2733487c6665e,0x9249248958244a44,0xa4ea44ba2a49244a,0xc224ea2561622561,0x6942c2b1a8336366,0xe6cd1c7c4e669ac6,0x6bb88c26480c9058,0x2a30115180c45122,0x78e388c46430955c,0x7111510190bc051d,0x6490514546022a30,0x14487e4c41545151,0x4454602af305e4d1,0x5180aa0b54062a2a,0x8cc5451d454510df] := by decide +kernel
theorem a15 : Q 120 [0x1b6,0xdb3ba1d9b7b06f3b,0x3bd0dba3d9d24a7a,0x1c6ca234188c9fe8,0x691ecb39d0d5deb6,0x6b49128944a25248,0x244928b693aa2253,0xa894ea241a0d4ea7,0x53a8906835280524,0x866fecded9b93348,0xfcc685e69ccc66b2,0x49249749749349a5,0xf64ba8b2612426eb,0xae9269b4930ca030,0x9ced47fb51f6c8dd,0x5dda685ea339b4cd,0x68944a25124a7512,0x9d44c45129124a44,0x92134ea489889492,0x93a93a8244a8027,0x507dd41ba8375069,0x6e72eeaec135924b,0x2c92426e92e92892,0xe92e92692e91792e,0xcec934975b648acb,0x66ba8360fa1a0e86,0x834b7397a1aed566,0xb75da6965d2e84e9,0x76136921b6e922f7,0x69765218eec63be7,0x1a516ec3296c7763,0x7b741a0fa672f634,0x1d8d63d46eb493a9,0x24ea4a2489489752,0x922494897426904,0x4344350244c06854,0xa0fd283a506e3397,0xa5074aecd75a752a,0x5276922f44aa5449,0x3a92751294489752,0x8769d50275120d0,0x68549dbd283a5064,0x3397a5074ac79aeb] := by decide +kernel
theorem a16 : Q 128 [0x300,0x2080800600490100,0x6164446036164046,0x25e22024c1794506,0x89bba264e89938ae,0x1c66bb35d692c92,0x5964a2592c96c49e,0xb221a98b6b64a429,0x651275120d582050,0x6093f92a9e49cc92,0x7f71aecd75a49249,0x49129258449d160,0xb4a161869179a49e,0x68efe21ae692394c,0x1c0200000820230,0x4124700002880a2,0x12404602916404,0x1165125245845451,0x41a260e8953a22ef,0xc9cc66bb35d60003,0x20808c0100d029,0x4c40460590010248,0x8c0538590104594,0x4949161151450689,0x13a24fe882ff2731,0x99979aeb00000082,0x230040040340a00,0x24808c0522c808c,0x2ca2023404545141,0xa242e8e6d1057e4e,0x6335d9a6fe003460,0x821a09068c4815,0x812815d10d344a30,0x9468ec15c3410059,0x3104c343a2c21d85,0x70c6e1ad8cc59e1,0x398cc8fcd35800d1,0x80020868240ac094,0xa5310d85e625184,0xa34760ac01641582,0x61a1d1610ec28386,0x363315f84e633237] := by decide +kernel
theorem a17 : Q 136 [0x460,0x20808008c0104,0xe068d1d84c041005,0x911181a057643461,0x45620ac0a0945068,0x9bba26ee89bb9bb9,0xcc66bb04d6011800,0x82023004039900,0x807320d1a3b09005,0x9014499c606814a7,0x2028ea30a2b10563,0xbc825141a23de89,0x2bd6ce6335dedb6c,0xee476ce92892fec4,0x9f9d9d928a8f3adb,0xc53c6bbab0784cc7,0xc26c9e63e63f4365,0xfad9ac0201008000,0x820008041a0188c8,0x622302c800820d12,0x4311180164041145,0x620ac0b08a8a0d12,0xf44ddd11370ef39,0x8cd7609ac1041071,0x9519510410753654,0x6144164dc417ca3a,0xea0b79e3cbcc105b,0xcc170b4192bb27c2,0xc4bc39ce7535daac,0xd7b6db0ef43b6b71,0x27e2190e1c3b0dee,0x5978768bd0a8f632,0xaadedd25d23db673,0x6d93ff4e07d46eb0,0x1a2080800006,0x882c04000800e545,0x86824bc442465463,0x1119556141c26af0,0xa6b8ace70993b0d7,0x66bac10410653613,0x5104104d36d45144,0x164d36c65315a2a3,0x536a3961d4270a8,0xc069341a4c9fc79c,0x5fde71b89aed46eb] := by decide +kernel
theorem a18 : R 144 6 (p [0x4018082023,0x2c8040040040a20,0x230c3034484c046c,0xd0294e0b8880874,0x544545141a31b44d,0x5d119f159cc66bb0,0x7960034000410118,0xd641a00ac0c05101,0x184a061a4808d801,0x6404614d02a21d85,0x70983c254e33197,0x8551c66bb34d6000,0x401808202302c804,0x126700d0294c4051,0xd461860689091b03,0x40a53828ac4043a2,0xa22a28a0d18da24f,0xe88c7f2ce6335d83,0xcb001a00020808c6,0xb20560696d0294c4,0x61d461281869013,0x8016404614d02a21,0xd850709bfc35b198,0xc3c2a8e335d9a6b9,0x24264160a8c14b73,0x22cc45125f9218ac,0xe0a880c54406a39,0xa4315818b312a94e,0xa53829b32b1d54d,0x55d01a0c064fe036,0x7727f54761aed1e5,0xa24ff24920b05860,0xa8cd0b30a7213cb2,0xe2b0382c20b15105,0xa8e691514529c14d,0x995864c4ab15363a,0xb60f05d6d8691e0,0xb54761aee175c35b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk B p10u3d2 p10u3d3 150 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem a0 : Q 0 [0x7b3deecf6,0x97ea2e9bea2e96e7,0xb04f0473dc679ed3,0x7cf607e7b8cf7e74,0xdfdda97eed37d2fe,0xb9d5fdf9d75c0df6,0xcce673399d9d2412,0x732ce02fc484f239,0x9d6e64909e641d41,0xd75bad2426484c1d,0x41d49251b5a32b77,0x55dead3fab83eabb,0x577677359cd47cd6,0xcb2cb36b28b09ea1,0x30d813b21301f652,0x6c9eedb42613d750,0xf65e0f56934b745,0xfad77eb69f5daed5,0xdd9dcd67361735e0,0xdedb6d6e64774834,0xe0d817813ecc86c9,0x17dcc8f6dadcc93,0x819491df389200e3,0xb65f30bc757ceac7,0x6ab5daadf7d76e0e,0xab57755aecd6734f,0x7359213249249269,0x75d0992ccae92130,0x980f92480b92eb36,0x80dd24974974264b,0x26a2ebacb7401c90,0xd8ccc69b45d20349,0xd28b51aed4700ea3,0x7075776777d9cd46,0xbb52775edaddb6b7,0x334ba0bbaddb6b73,0x24e8766592597811,0x19a4bb096c909bac,0xb07534262359786e,0x7488d762369f11c8,0xfcaea3c46bb359cd,0x35cd6492484c9249,0xa5d74264b26ba484,0xc924974974264b20,0x32496592eb369a8b,0xaeba132436033180,0xe7749bac2a351aed,0x46d3ea3917577677,0xd59cd46bb5277592,0x492492b324774ba1,0x3259e1d248079249,0x2e92e80392c8cc92,0x4974974264b2698c,0x77630d8ccc7c3b18,0xec670b31beee6fae,0xfbf00f23f22f7357,0x7b99cee6aeea7eeb] := by decide +kernel
theorem a1 : Q 8 [0x6a8b55a2ec68bb1,0xa2d27a88b887d0f6,0x743d9d0d2743e9ce,0xf67d349f4ec76349,0xd8ef6a8ea8ea5f08,0xf45f1b7ffcdb2784,0xfb8b9cd75cd7cf26,0x3e45733e5962b91f,0x2fb4e7e4a723e5f6,0x5369f2a31070ffe4,0x561efcb2c561dfc8,0x8debf929c8f91194,0xcd7ca8cc61cfcccc,0xc61bfccadebd63ca,0x72331caca72331a7,0xf8ae47230d715dcd,0xb6c1e9cea7e9cec8,0xe5391ced83c57739,0x1abfa73c8ee6c9e2,0xbb994e472364f15b,0xee46bae5391a73d4,0xe46afe9cea7e9ced,0x8e5379c8d75ca723,0x91867b2d973365b6,0xd83d96a2fd365ced,0x83d96a2e9fecb0c7,0xbf65b6c2dd967b6,0xe765ced83d967b0a,0xf65ccc29d97bb6e7,0x6479db07ccf77539,0x9f4d83dc5c27db69,0x7f5357f6db07ced8,0x3fa69bec1f2aea7e,0xc8fa35b7a984bed9,0x9cce6733b124a24e,0x659c0ff9d45e0733,0xadcc921326660eb9,0x9d6eb49099333075,0x71847b8c905c76b7,0x667aaefeb1bd5b3f,0x539837827afb9ccd,0x66b659659b590984,0xd26130d83bb28b4d,0xf67564f76da1399e,0xa10fb399a4f67ab4,0x5ad7fad77fd71b39,0xbc7833823ae79ccd,0x66bc1bdb6dadcc93,0x4f34e0d83f83becc,0x86c778360e0dedad,0xcc934838763b0476,0x3bd98edb60ea3bd9,0xe23bd9aad77d5706,0xe736cf5582faace6,0xdce73359af6d6edb,0x5b9925d85dd6edb5,0xb99a703b32c92eb6,0xc1cb321ba090c909,0xba13659ec1d487d3,0x2dd3d311aef88e36,0x237ff9582b88ce6c,0x8e73359ac4623958,0x8d57bb119eee6fba,0x9bee1696e233d837,0x83388d560be233db,0xbf88ea623859cc46,0x7b9582b88f76effa,0xba9cae16b6f2bddd,0xcd93ee6fcf534dfb,0x9b27c8ee6c9f2364,0xfb9b1fc8d93ea673] := by decide +kernel
theorem a2 : Q 16 [0x1188e56235,0x5eec467bb9beea6f,0xb85a5b88cf633e32,0xe23558c788cf630e,0x23c588e166b119ee,0x562fe23dd8bbcaf1,0x6d385adbcaf77731,0x6fb9a5fd4d4de46b,0xcf5357fb9c8d5fee,0x69bf5357fa9b2f80,0xd068341a0034130,0x434120d340ab81a5,0xb46553620231ac89,0x41a34b68c6b32114,0x670187518d644a25,0x1a5b438cdd64228c,0xe030ea093459c60e,0x368f16022d6a9ae3,0x1170ec35544d95c2,0xdff0c6e1c9c35b10,0x70c750f359a69a6c,0xa6caa3342709b0a8,0xcd09e229e6cb6bec,0x4fcd6537f3361d4d,0x65467b96596d3758,0x4670ea68afe224e6,0xecd63c670a8f1d5a,0x6d47b310f95170a8,0xd369351a5bbcdbfd,0xe71bada6387f85fa,0x839ac6200004a0d1,0x88a60988a4622ae2,0x9e01b88c5b137189,0x631808d886c01283,0x461a7b0118603b25,0x92e0207636223e07,0x66ecc96b1e4b29c0,0x61d40ef1d592f11d,0xecc0ee624be71d58,0xadbfc56adf93cd8a,0xc3dc5628ef5e6bd6,0xedb6d6e669761375,0xb689fec26fa97411,0x19acedadcc92e83b,0x8fe0db8dc60e3ab,0xa5174a2cd6598536,0xa311aef88ce6236c,0xf0ef0b7659cd8bce,0x6fb758025000941a,0x250ec1250e894002,0x5068c37a2023034d,0x1b10d8d1529c0469,0x5663021d2d580821,0x8d2da0866f4e42a8,0xc169380c3a874d6,0xdfb290fa62992fb0,0xcb73e5bff98df2b3,0xe630e7e44be5dcd7,0xb6b76dadcc92ec2e,0xeb76dadccd381d83,0x789741119aceb706,0xdc6e825b24274cec,0xd659869d188d77c4,0x71b119cc37c29d96,0x7362f39eadd7b6d9,0x57b5b9971cbccb84,0x9f6d847f32e3c0ed,0xb5b9925c60e71b8c,0x149e36371d8dc73b,0xc6c763b5f0df7235,0xdf39bcf9cdb3e461,0xaf2339a9f9cee6eb] := by decide +kernel
theorem a3 : Q 24 [0xdb339,0x9cce6762703b32ce,0xb73a8bc8e675b992,0x4264ccc1d733add6,0x921326660ea091bb,0x8c7df0cf0cddd507,0xa8f3ea37fa917863,0x827afbb3b8cf9ad9,0x6596437684edd59b,0x485d945a6fb29364,0xf76da1399ea44fb3,0x1ef0dc4c3713a1fa,0xd07eb1df21f6d70b,0xf0475cf67719735e,0xb76db6b7324e076b,0x6d217d99669d0e0d,0xedadcc92e838761b,0xdcc4f528bc1b8527,0x836c37188d062371,0xf11b6bb6c2dd9641,0xec5ecee30eeb4514,0x51e6101c2034407a,0xa2ca29346145368a,0x2ceb0a2030180d10,0x1ea8b29b89f20b44,0x69344369b4d80d2,0x69ba1ded077b75f1,0xb7b370af03f50767,0x7859ae1640fb6b76,0xdadcc9381daddb6b,0x7334e87665925d07,0x2cc86b3c2bc484dd,0x6d83ae59b0e911a0,0xc46ebe2379799853,0xb2c7fd8bd9dc5ddd,0x76dab3b4376d8ed5,0x5da3ee3df686edd9,0xdb13b5676ecfa6f3,0x59bcc377bbdadba0,0xc73dd7c6bdb5d83c,0x27dc5d9dd5fcd7af,0xaf53debaaac46a31,0x1a4f549faf53debe,0xb1e71dfd6bdc46e3,0xfaacbbee33f5f5de,0xdd7f5f588f551cb3,0xa4f549faf55e7f58,0xebbbf8e7aad41d56,0x93f5ea97ea0f61e9,0x3f5bed73d27ebbd8,0xe3ebaea96fa9ee56,0xab51aad27aa4d2df,0x53dea37fa9ec47ae,0xaf51b7d526e8fa9e,0xc46f2faeed4719e9,0xfee8e934dfd52ddd,0x3c6be56d8f2b49a5,0xbea97ed8fab69c0f,0x88d8fd2696ea31a7] := by decide +kernel
theorem a4 : Q 32 [0x111820820b20,0xb38ca8ca882088cb,0x7cb5c134b1c10582,0x2346160b20b20b26,0x828c2882694fe21b,0x5c4f96d82cb20b6,0x9e3c820b05c2d070,0xb56f25759f858e38,0x7b82fe2d5dd566b0,0x6800618006806086,0x8241a69678069a58,0xe3004154434126a2,0xc6180068060b0d04,0x8944b8360d94a7c0,0x3836ab0c57192f11,0x3125a60954163186,0xa22304828b5466a8,0xce141c250f0acf8a,0xc3be12bf50f57704,0x1041041c65465475,0x590446082ab0593,0x4105820826828c28,0xea0b26e20be41659,0x5b4f144460a2d11,0x182f070b41c2c9ff,0x279b8595b9ace78b,0x5daacd7b66766733,0xb1381d99d99ccece,0xe476b7124c2c1d41,0x675b836484c9b596,0x7b05964a723c2bc5,0x377541eaadfaacf8,0x4c69c39c15d57ea3,0xe566b001a0618006,0x8060868241a01a30,0xd00aa21a0918db,0x4600830586824d9d,0x894606eb403966ab,0xc576965b10b6098,0x88bcc351d4120ced,0x519aa0385070ab7c,0x249e630df84abd43,0xd5dcd34d371965b4,0xd65872c2ab34d2a7,0x36536529f359619b,0x9b29b2da6b308ce,0x13586fbc79799a1b,0x61dec66db34361b6,0x1b0e468326f71f24,0x77979186bc8c25d4,0xfd5dee6eb4616884,0xd1451d51d457c80f,0x901a4d1d4070b444,0x68c2ca5ca3d15f74,0x6178356f47585fae,0x128745b70362f461,0x60385c4c9fd1d617,0xeb4754758510182c,0x69347501c2d14d7,0x8593bc24de2b55c0,0xd41ca72ce0385a4f,0xd68aae1640f03c58,0xaca78b45f60385a3,0x7381e2e06a4e0385,0xc0f160385a4fd603,0x85c2c99d1451c1a2,0x13475475318ac062,0xb01a4d1d40783444,0x6892fa2134495d1d,0x614586880f268ea0,0x355f44468eb8359f,0x47509ad7c249e8cc,0xc06c5e33a180d268,0xb5af475c1a5bc248,0xe6395b0db1c669fe,0x3c1a4d2dd155eab,0x6ec355f318cd57d1,0xd580f068dcd86abe,0xc389b0f170d4c070,0xb49a5b80f069323f] := by decide +kernel
theorem a5 : Q 40 [0x69a6e8cdb6536536,0x1361d19a1334c9cd,0xb4c66ca694cd8646,0x684e5919ab395f66,0xdb0d0c57232d9a53,0x15c3a336c70e8e54,0x594da72c8da683ad,0xc6d57c6bda6ffeab,0xf93ccedb3399d9dc,0x8eccb38c7f3b9945,0x9ccece928ec62fad,0x76864b6d149e65d9,0x9e471aeeaccfaadf,0x84d67c26b3f9b6cf,0x5f7707c99af06f6d,0xb60de6477a1d8c7f,0x66591de8437837b5,0xb8c5f32e371c3876,0x1bd0e1da2f06e149,0xe0de32aad99d56db,0xeb3edaedb6cf6da6,0x3b73b83a8dd6cb2c,0xb21bb5176a4d9659,0xdb28b64c3eda1cc,0xd26cd0cc1c36930d,0xa8d47eb41fae37ee,0x7db5e0fe0fd73d76,0xcbe6bdb2cf6d9679,0x921e876db6317ccb,0x8f4261fb2cd92190,0xe1c4359e8710e764,0x36dc293cb3b590e5,0x6cce98eb7f337979,0x9b67ccd3bd91e45d,0x61dd76dab3b4376c,0xeed79db33b4376d0,0xeda9983dab3b676d,0xb79acde61b4ffa9a,0xdbb33a63b7bb1fb6,0xbb07e6d8ff379335,0x8001008040230c04,0x1011802080412df1,0x81a05058808c0b23,0x2c8c0b20d00c464,0x3014751816460590,0x83a8344b1190c05,0x1d4604bfc1a30a33,0x848a6310c630a631,0x514506894ba24be8,0x97b883837a67abb8,0x2082082c82ce32a3,0x2a3a82c82235596b,0x82c9a59e082ea60a,0x223059119ec1641d,0x4d951851d412ef34,0xa9f10d82e27cccc1,0x6d3c7969828b05b4,0xc178385a0e1651e5,0xce98e1fe0cf8b577] := by decide +kernel
theorem a6 : Q 48 [0xdb33b6c1b,0xcc90f43b6db06f32,0xe31dc2e335fcb364,0x864384d21acf4388,0x73b21b2e149ca6af,0x6b61cad7fd6fd6fe,0x66e3f3379f99aa7b,0x23c03ae3bac1041d,0x4164104b78a38a20,0x8223059041341479,0x441559a69e0b2539,0xd83a9a5b298ad1d7,0x529c8cb6882894f0,0x6bff1b4c7c193fe0,0xdd7e371b55f7df55,0x9aedb437686ed9dd,0xaf3b667686eda1cc,0xde73334759db3b6d,0xbce46f30da7fd4d6,0xdd7fe36deec7eebe,0xc1f1b63f5a7ed9ac,0x1041d41641065351,0x351d4164133f04d5,0x18203bd828ea9352,0xf05904460b26a8cd,0xb5145a38305964d3,0x4668a3a82c8ccc9e,0x547506d01a4cd09a,0x4d99d271b49d6c97,0xc6ff26d9ea4ee0fa,0x9ac0200230001008,0x104046008267e300,0x410681403011810d,0x804600822300e641,0xa34761200b202303,0x41a294e230147518,0x1645318808c2f209,0x45068adfa24ae899,0xbe4ce699ebb04104,0x104460b38ca8ca88,0x8c104104460b2682,0xb05111826ca5385,0x10982c9a8b96d451,0x70a8c267b05964a7,0x23c5155820b35970,0xb66785adfe0d67e1,0x6b3eb3effeabf23e,0x23359a69a6e32caa,0x3359865854669a6c,0xa6caa33594d9b0a8,0xcd96595166b2c301,0xc2fb3786fbc79659,0xa1b85160b6d9a1b0,0xda6e579d1fbce364,0x9ef2f2339bcf26a0,0xf22ea375800d1802,0x68060868241a3,0x3402a8868241,0xa3094606ca8b00e5,0x9c718a431282a8b0,0xd04aa5b10d04aa53,0x16186a3a874d09aa,0x330ec283856fe124,0x7319ce132f50f91f] := by decide +kernel
theorem a7 : Q 56 [0x34d3,0x4dc6595466b3ccb0,0xa8cd34d94d954668,0x4e101c2a335472cb,0xa394e7cd55b0c670,0xbecde1bef1e59668,0x6d368bc5f6686c37,0xca6de748ef36df28,0x771f919cde7db507,0x80751bad965966d6,0x51613d426c9ed2dc,0x36c84d949b36b213,0x675559cbb2da6ab6,0x99b3a2fd683f5c17,0xb2fc1f93b8eb9ae0,0xdd85d760d1800080,0x1a01821a09069a7,0x4e1c60d06894606c,0xa73e0137555c60d0,0x68060b0d049a7,0x2e25055161a09571,0x10d04aa0b16186a3,0xa874d38f86aa3385,0x70a63c24de2b39c,0x270ea1efbfb6d99c,0xcec3ba41a706f60d,0xacf2cf324ee76b73,0x3b138194937fccf2,0xf3cc923be71e7563,0xb55a0d571bc9e6d5,0x66b559039ace69ee,0xbb35466da69b29b2,0x9b09b0a8cd099aa3,0x37736f36678c8cd5,0x1cafb36d05d0cd51,0xca6ca6c26385466d,0xcd466cf89a0be615,0x1e3ab85472a2e151,0x82da6f341d6d31f1,0x639ef3a2fc5f6f33,0xb6cce6767723b32c,0xed1e74909a24ccf6,0x749441c1bd692132,0x436133d82ab0446e,0xccf238d05eabfe13,0x5bf09ab784e371b8,0xdafbb4f88cd7837b,0x6db06f323bd0eda3,0xd9964774c34ecf6c,0x1bccb8e984d1d86f,0x438768b1db2e1498,0xef678a6d56bfedb8,0xdab7bafb6e36db8d,0xb73b4fa8dd61309b,0x2c26fb09a2c26930,0x9ccc27b309a2c266,0xbf33a184d26aba19,0xa3b2d27b351ded4b,0xd7fd73e37ed7e7de,0xbe0bd73e97fd66b] := by decide +kernel
theorem a8 : Q 64 [0x1d45a2cf5dd,0x74f3dda426cba5d8,0x69b1baed2ed28b74,0x274bb0bb490db749,0xdfbadba5d94863bb,0x18ef9c6945bacb85,0x272a8cb63bb1d23d,0x8d99d0683e9aefd8,0xd07635da8dd6488c,0x92492446484dd25d,0x2512490984ddd192,0xe933344999ba4ba4,0x9a4baa32666ecec9,0xf184f766a4c999bb,0x33279c4d7616bfeb,0xeeccebee835f741b,0x7faefafbaec466b7,0x516ebaed2ed28b74,0x274bb0baee8dda42,0x6cba5d869d9d2e3a,0x546eb6e9765718ef,0x663be71a516eb2e1,0x49caa3b58eec6bff,0x63a3f41a0db9d77e,0xc683b1aed46eb74f,0x1dd75da5da4efdd0,0x9d2ec2ebaed2ed2a,0x374274bb0ba436dc,0xee976521f4e9e990,0xc565ba676eb2e549,0xcaa395c6835ff41b,0x33b23a0d91d77d91,0xd06c8efaf73759db,0x9d7b2db6cbb1b2e7,0x6cb79b2e66cbd9cc,0xe773379ccfa6db9d,0xb6de6db79bef4753,0x41affa0d99d8fd06,0xe2f08ec7ffb5d735,0x83a83a83a82c820c,0xa6a26a2082230753,0x5460ea8a4d1c1a29,0x3059d52dc10d8223,0x35466da884d1c182,0xc84cd34668a3a823,0x3377951d4147501a,0x4d7fd271b49c6ca5,0xc79e371b52769fd4,0xd7aea23d5f6a349a,0x8d27a88c46a351a4,0xf07aa5bad79d3e8e,0xa78349fad575336f,0x7da4fd62349faef6,0xa5ebff1b4c728f1d,0xf8dc6d4dda7fd66b,0x4104104360b25bc,0x51c515582082086c,0x1099a0a3ca2ab055,0x6696ca62b45260ac,0xcd39f2dda53a18ac,0x260acd56539196d1,0x5582894e47835ff5,0xbf5bfc1ab7e0d5bd,0x5be0dd57df7d566b] := by decide +kernel
theorem a9 : Q 72 [0x44a4924912b0,0x489250bd2490a924,0x912b0893a2c16942,0xc30d34efcd39f34c,0x5cd29fc447cd4271,0x980382082082b307,0x194672a3a82c8283,0xe08209a08cc14505,0xc164104d05131a3a,0x82c9b8d8c363331a,0x2a3118cdf78f2fb7,0xd8cde63385c8d067,0xea9e65e9df23097,0x919cd4fd5dee6eb4,0x9128944a25248244,0x928b693aa4293a89,0x4ea241a0b69d4ea7,0x5120d05b4a034edc,0xd37734c9cd40f318,0xfb9a22e633f72492,0x49749749349a5f64,0xba8b2617992ebae9,0x2696e9261954675e,0xa336f4073ff698f7,0xa8c43da67de1309b,0x6c273b09a2c26f30,0x99fb9f784f561345,0x84da613b9b6e7613,0x91a7fd8d96f37dde,0xd51d37d75ff7db5a,0x7c9e6d5fd9dd75ce,0x6afe6b24261324f9,0xc975164ba8b25124,0x91192137516484dd,0x4592134526484c91,0x192cb75164a2dd45,0x921345264eae92e9,0x2692e9db930ca6ba,0x8b5ff45b33a2d068,0x341b7faefa2d77a9,0xadb67be13459eb84,0xd169be134984c46c,0xb45a2d161349ea78,0xedb9d84d26db9d9d,0x7b2de6fbd1a2d37d,0x7fd068341a0dbfd7,0x7d37d77eb3592db3,0xe73df24909b6dd3c,0xf25d25b6892db249,0x2446484dd25d2512,0x5d25d24d25d3bf25,0xb6ecec9099a9325b,0x6eb6c91596cd7686,0xbfe83667a1a0e868,0x36ff5dfa1aed566b] := by decide +kernel
theorem a10 : Q 80 [0x1b6db0ee,0x9069dadd99269065,0x2477ce24a178ef97,0x9e3cbec76ab3df47,0x746f5596baad17c5,0x3c1de4604e088c10,0x41041c6546547505,0x904468ce8be0820b,0x2233513c10582234,0x4470b04134146147,0x505937105f28eba8,0x2da78f2d306d05b4,0xc170b85a0e16ade6,0x6eb3f0b1c714739e,0x2d76ab35924924d2,0xeba4cae924baedae,0x92c9a8baeb2dd42f,0x24a62b4da2e901a4,0xe9519eba8d15cb3c,0x85df627ea3447898,0xfa492c9244a0925,0x92489422592c48b1,0x2d92c4b22c258ed0,0xa87669e79a63e696,0x39a89e5b137350fc,0x6602e0ea0820820c,0xa6c26a3a82c83aea,0x88e08287e09a6b36,0x80cd475118209a0a,0x28a3a82c9a6ecc66,0x634546086d36a396,0x1d4270a8c069349a,0xd27db49a6395f90,0x7bcce6a4ebb51bac,0x1041d4104194d44d,0x47505907504104d0,0x4060a3a82c820b2c,0x9aa305145b68eba9,0xa694d14750994e47,0x2c3a306d01a4c26b,0x2e684d268349c6d2,0x6b3f831a712f39aa,0xfaec466b04107504,0x1065351351d41641,0xd4104134101828ea,0xb2088c134d66d45,0x1475119a68cd1474,0x60b303d1cb0ea130,0x1a4cd09a4d06938d,0xa4f2655e3fed339a,0x93aed46eb4925924,0x8958244a4ea44ba8,0x5eb0a53491292256,0x113b8582d285861a,0x69e39a74e6a1b9a5,0x4f88939a83e3300f] := by decide +kernel
theorem a11 : R 88 4 (p [0x2083a82c82,0xca6a26a3a82c83a,0x82c84c147f04d518,0x20345828eaa30446,0xb26a8c1b5145a38,0x3475d4d34668a295,0xe0b23340f9614a70,0x6d01a4cd09a4d069,0x38da4eb65ee45f5b,0x39a93aef53582083,0xa82c820ca6a26a3a,0x82c828ee09aa3040,0x713051d526a5e088,0xc164d519b6a28b47,0x669a3345149f059,0x19a03cb0a4b83680,0xd26684d268349c6c,0xb9c87eb6735275db,0x2cb2c86ed45da936,0x5946f64368aeca2d,0x37d9499ed75d0ded,0xa1ccd23d9a19ff86,0xd21c36a351fad07e,0xb4c74c76d74c778f,0x5cf5dd6cd6b2cb24,0x92482596596c8958,0x2254b64b6651280,0x9528112a42216d02,0x7ce099f828fe096f,0x828ce2ae0fe6302f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk B p10u3d1 p10u3d2 92 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem a0 : Q 0 [0xf,0x67b3c73d9779a398,0x79a39af9ec75cf63,0x9e7b3ff56f35f56f,0x1c71bf46746f56f3,0x5f1b746f1af2ef35,0xf2ef64f3675d742f,0x8da939cfac7c6e36,0xd6e99fdb35ebaea5,0xcfa9ec47aeaf4693,0xd1a4cb9f53dea34f,0xa9ec67f551eb13d5,0x2691fa9ec4632fae,0xed4631faa33a4cff,0xf0691e30e65e71f8,0x349973ea5de71e2f,0xfab4997388cc3e26,0x88ea348f44741d6e,0x3620e18f9362f79f,0x5d9ecf7bb3d9779a,0x39879a39af9ec5dc,0xf62de7b3ff3d9b38,0xb39ec57d19d1bd05,0xcd7f768de2ae5de6,0xbe5dec9e6cebae92,0xe5eea4e79ea0f9bc,0xdb5ba9be4cd62311,0xcac46abdd88cf773,0x7dd4df70b2e7119e,0xc53c51c46ab13f11,0x9ec4dc478b11c2c4,0xbc467b9589388f76,0x23f2bc5b4e167cf2,0xbdddcc45ee65df53,0x36791a0bd4cebee7,0x233afb9987d4cebe,0xa691e91e8310f39f,0x1073cf07704751f3,0xa73d9ef767b2ef34,0x730f3472e73d87f8,0x7b9ec3bcf67fe7b0,0xe73d86feecffd05c,0xd7f76a8e1ae5de6c,0xe5de6ce8debae830,0xcf58f0c750706f03,0xf6b74a70bf35a8d4,0x665ea3d5a8df680e,0xa3377f9a8de680ea,0x33770b70af51853a,0x8df613ea33d99ba8,0xde680ea33d84b997,0xeac23d47bb33738f,0x79a03997eeee610f,0xa354736f38f79a03,0xdcd1ffe680ea8e0f,0xefb30f79a03fccd7,0xd01d75cebd4bfb71,0xbc9e6c1dc1be07cd,0x67b3deecf68ce7b3,0xf37735f37706705,0xf3d82b9ecffcf66b,0xe7b04fdd9ffa0b9a,0xfeed51d05cd7d51d,0x1fcc3de1d75d03d9,0x9e36c5f9b04703f6,0xb7399acd67b3deec,0xf68ce7b30f37735f,0x37703702f3d8139e,0xc07cf688e7b017dd,0x807eed23d3bc01d0,0xfd23d1fcd7d75cc3,0xd75d76bb4cf5da9b,0x9d3a539ace702e6b] := by decide +kernel
theorem a1 : Q 8 [0x60dedb,0x6d6e64774834e0d9,0x6395fecc86c92a7d,0xce0dedadcc938194,0x91df38924fe3b65f,0x2d3c557ceac76ab2,0x47559038cf8bbaac,0x4fd5656e14e0ae64,0xe04e484c9249249a,0x5d74264b32ba484c,0x2655e49254e4bacd,0xa0374925d25d0992,0xc9a8baeb2dd27f24,0x363331a6d17480d2,0x74a2d4647ea31ff5,0x18b789b877bec27d,0x4653e6ae03fb6b76,0xdadccd2e82eeb76d,0xadcc93a1d9964965,0xe04d5592e8acd242,0x6eb2c1d4d0988cf6,0x2bb9d223237118eb,0x88c65e5624e23297,0x9704f3070172492,0x4264924d2eba1325,0x935d24264924ba4b,0xa1325901924b2c97,0x59b4d45d75d09921,0xb19a3039dd26eb0e,0x8d4645ea31cf518c,0x788f86feac23d465,0x1e6ae01e4924924a,0xcc91dd2e84c96467,0x49250e4924ba4ba4,0xfe4b23324925d25d,0x992c9a631dd8c36,0x33318cec63b19bcc,0xc7a3b99138f78df8,0xc38afdcc45ee610f,0x7327736f0070984d,0xb6139d84d1613798,0x4c9bc99c27ab09a2,0xc26d309dcdb73b09,0xb4ee76365bcdf680,0xe43e3be35e2fe2ae,0x75e1ae80e0fe75e4,0xbe4ae49e6ee48e6e,0xe47e6ee61e6ee6be,0x6ee46eade45eade6,0x1eade6beade44e82,0xe8deade6be82e8de,0x43e87e75e8feaee7,0xfe8342f41a4ba0d0,0x6a5e81ed6ebb5d73,0x5ebebd4f7aea23d5,0xf6a349a8d27ebd4f,0x7afac85c83f556f5,0x5903ebeb518ffea6,0x8f7b3ffd7d623d54,0x7aa4cd3d27ebd52d,0xfd63ee3dfa3c59a7,0xa4fd6ab1e7c58efb,0xed27eb11987a4fd7,0x7b44735f41d6cbdc,0x43c33fb6ccec3ebb] := by decide +kernel
theorem a2 : R 16 2 (p [0x1b6673399ccece,0x920939967163e242,0x79149ed6e64909e6,0x41d4195eb75a484c,0x90983a832b249318,0x26326f775257d485,0xf51a7d4b7c53c3fc,0x2dc19cd3c0dd9659,0x66d651613d4261b2,0xbf642655eca4cd7d,0x9b6d0984f595943b,0x2da72b69933a2fd6,0x49feb20f2d72cf14,0x70f70af05f44702f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk B p10u3d0 p10u3d1 18 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem a0 : R 0 1 (p [0xf67,0xbdd9ed0b9ec5f927,0x21e49c478873d87f,0x3d8773d9f73d86fd,0xd867dd9f74ce17cf,0x795f4ce57c2b8bf7,0xe13c2383f06e0bc,0x1381f02e03ee3807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d7
def R := chunk B p11u2d7 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0x214bd0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d7
namespace Cp11u2d6
def R := chunk B p11u2d6 p11u2d7 1 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem a0 : Q 0 [0x12,0x921018920a24849,0x62492402c9224048,0x2c28a00420801d0a,0x6e8482294e16140a,0x2022007924810a20,0x22007920a2800102,0x8800868801544045] := by decide +kernel
theorem a1 : R 8 6 (p [0x2492411289490,0xa9128542a2524824,0x82489890b208a011,0x3a2c848028000404,0x20510010d102a,0x2022021244a48589,0x24202a942d285445]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk B p11u2d5 p11u2d6 14 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem a0 : Q 0 [0x102883004100e0,0x67220201005342,0xa20228a28aaab054,0x60a05d0aaaaac151,0x560bcab0503e28a8,0x542e1555455407af,0x7df7d5455455455e,0xaf7486402f007c16,0xb097059892282e0,0xb3144038b3917982,0xf24b145e6488c560,0xb058282e0b3222c4,0x4582cc5100e2c445,0x82a2a8000040a200,0x8201c010d100200,0xa68544045567a2fa,0xb55590970d54556,0x45624924924824bd] := by decide +kernel
theorem a1 : Q 8 [0x9,0x2005082c10aa0,0x202852129005341,0x64516a1e850b0a06,0x1440649158951645,0x640a8aac562b2452,0x412042880a94c894,0x8029858281f8a2d4,0x3d0a16140c288088,0x9e48ac5e8be82d5,0x8ac84b868545562b,0x1592282c140b8810,0xa202202790078a2a] := by decide +kernel
theorem a2 : Q 16 [0x9041002848,0x2154022086082185,0x86084084890410c,0x1a2848215443088,0x24b2d817a40b5164,0x92480a56492202c8,0x514041d086140020,0x2108860821896024,0x168012d0c104120b,0x21800a801602804b,0x5b02f4b2492012c9,0x2c92240212039145] := by decide +kernel
theorem a3 : Q 24 [0x49241259,0x206e924904944944,0x9248240dd2490a92,0x4a2522492094481b,0xa49243b112512a52,0xa52a462903749242,0xc54a44a121150b08,0xa920903749249098,0xc490374924121da5,0x4a167287691284e4,0x542f22a5964a9516,0x4924805924e8110a,0x2a4b2492012ca951,0x64921dc090ee2145] := by decide +kernel
theorem a4 : Q 32 [0x12493a1206e924a,0x2484c625964816a2,0xc9249014ac924409,0x90a284044801400b,0x4021a10892c924a0,0x4b21da8b2490ee04,0x87700a2a18048025,0x80112c4ca804b432,0x1043b482c896000,0x4b004c2804b49241,0x249037152490ed24,0x3b105e45176d89c0,0xed891d83cc380603] := by decide +kernel
theorem a5 : Q 40 [0x492a52a462903f,0x49242a492121150a,0x88a920903f492420,0x31240fd249048769,0x528543b492139150,0xa88a9249241249d4,0xa9513a92ca04ea09,0xd892493a12a52492,0x494494892c924a05,0x9249449243b892a6,0x145492492090ed2,0xa544ea4b2813a803,0x6249529248275275,0x52a72924a04ea031] := by decide +kernel
theorem a6 : Q 48 [0x244a41,0x24ea492b0d485492,0xa951dc02a14580b5,0x451158a8a4ab158a,0xc3524b04a9492492,0x9124b0481fa49248,0x40624904903f4854,0x9243b490ec417949,0x242a492092c903f4,0x9248249289248240,0xfd2490a924948924,0x8249207e92496094] := by decide +kernel
theorem a7 : Q 56 [0x43200208761641,0x64803400a8005040,0x9c802f2012c60591,0x80200820c07630ae,0xc241a24460208bc8,0x9c81791460591802,0x820c07630aec24,0x1a24460208bc89c8,0x1791400002051000,0x4109e0086880014d,0xa88088084922520,0x6a4ea48544a48958,0x435109e81fa150a8,0xa492492492a92095,0x449211d2489490a9,0x243b42a49210143b,0x428ed0a88b242510,0x8f1582c160309828,0x2e0b05467b0545d8,0x2f305460a8a201c5] := by decide +kernel
theorem a8 : Q 64 [0x3,0x6d89c0ed891d820d,0x36e8700c0721922b,0x582c91582f30586,0x8b0c16644586a213,0xc5e60b0c49249224,0xb0aa5259d489742,0x381502d205a54169,0x505aaaaa0b150aac,0x42a889560a8c1511,0x514514502e28a92,0x4955600f49249249,0x152cbd596592490,0x4b2c8943b00a1da4,0x90ec0885176d89c0,0xed891d83cc380603] := by decide +kernel
theorem a9 : Q 72 [0x864005,0x7092180a00582490,0x980800100015c084,0xa00501201010000a,0x4312c0010402182a,0x161014130f5251,0x2052492492c90449,0x211d244a01a44ba8,0x544a4a142c492c20,0x29142a2854454ac3,0x152be8be82d5f5,0x55451158a8a4ab15,0x8ac352492c9004ac,0xb2cb240301653120,0xbd205a8b2aaa0524,0x9250244a44a50258,0x76ca1da83250902a] := by decide +kernel
theorem a10 : Q 80 [0x5,0x92c928b2c92242c9,0x2580a56510a92252,0x4124925121528aa4,0x925920964876a2c9,0x2401b12aaa400042,0x1bd092090aa2192c,0x924b24b2a92492aa,0x592754596491201,0x292580a56510a800,0x205106008213c0,0xc444051000a685,0x4404404244a48249,0xd49249586a42a515] := by decide +kernel
theorem a11 : Q 88 [0x1004b4396000b1,0x2d293d88624b0004,0xf50002f5293d83,0xd00004b002c94f62,0x2580001040001a0b,0x730761501aa3655,0x50580001040001a0,0xb012aca21215018a,0x3655548000843d09,0x2085502492592096,0x4925164920b44aaa,0xb2cb24ea8b2cb249,0xb248900959442a] := by decide +kernel
theorem a12 : Q 96 [0x1868,0x2020018130580956,0x5109195018a48d95,0x5451451555454293,0x5e5aaaab0545582,0xa2ac179145152155,0x5455cbf7d5455455,0x45f524924924bd49,0x892492495492592,0x1d8150ed13e8ec54,0x3b44aa0315543b00,0x80000092042202a,0x5000201000681258,0x8250000408443960,0x340826310c40a94] := by decide +kernel
theorem a13 : Q 104 [0x18682020,0x181305809565109,0x195018a48d955524,0x9249242a4854a000,0x20800c01124181,0xa0501c1b0b288051,0x64324f60b0592122,0xc160b3114170501c,0x960248b0c160b08b,0xec0141097ec17d05,0x8f7d157b05f45964,0x9ea4894924122524,0x2a4912b435144a15,0xa0a000040920030,0x34490c181a0501c1,0xb0bc880514008008,0x3405ea405840b20] := by decide +kernel
theorem a14 : Q 112 [0x4e400844,0x548000090810001,0x484802a27b00157,0xb05f64f62c924b24,0x12592d92812c8940,0x1a89539131400004,0x842110d0e0040548,0x7b000aa82425fbcb,0xf60be82c7be8abd8,0x2fa2cb27b31f4000,0x1024830181a24860,0xc0d0282e0d85e44e,0x40a2f20008008034,0x5bd480b0a02c886] := by decide +kernel
theorem a15 : Q 120 [0x9254514502fa0,0x58285f14414554c5,0x5514584514584500,0xf5003d004d3d,0x883be80002580012,0xc09ec49442c82456,0x8ac824a20145925,0x890b20902fc50450,0x89d164240800a00,0xa128838e3e05f80d,0xc53cf0d600004100,0x68124048148b398,0x683251d8b08a9249,0x22524925554854a0] := by decide +kernel
theorem a16 : Q 128 [0x4,0x92492095293aa225,0x64b2012805252492,0x4960b2c952a02d2c,0x9274088515242898,0xc1205f8ac160b0c5,0x89d16425248000,0x40209ca02890a,0xa29500040000248,0x81a0450010002010,0x4962800000100,0x110001a04131881b,0x10000000968000,0x4a4b004d3d883a4b] := by decide +kernel
theorem a17 : Q 136 [0x180104046,0x1024808c053859,0x104594494916115,0x1490a85028aaa889,0x14415505c14575c1,0x4584514584592454,0x5160b24560b31161,0x22fa48bcc164a2f2,0xae5511d8a2a3ca49,0x2c82419d2490a920,0x9226249514502fb1,0x67028a0582aa60a,0x1554514516114516,0x11524904833a4824,0x8248980002809441,0xc71f033c07e2dcf8,0x6b49249209129648,0x9512c96402500a4a] := by decide +kernel
theorem a18 : Q 144 [0x249,0x249044a2490de912,0x92152250a9128542,0xa25248948948524d,0x44a403490a49a925,0x8525d0de90674ac1,0x49459521927b0582,0xc911160b05808b05,0x928a89a2c305860b,0xc22a48949049201,0xa092489485482bec,0x15820b051eaa3d9,0xe8b0fa2cb3d92cf7,0xd492492149492852,0x42934a4961497522,0x8582928b28000082,0x1024830148b20,0x208b2892922c2280,0x10400602483018,0x5906165125245151] := by decide +kernel
theorem a19 : Q 152 [0x212008800100,0x4f60015560905f6,0xa3d97d547b3d161,0xf45967b259efb13c,0x920c0020d124,0x306005901045e448,0x40b08a0008000200,0x584202c125437,0xaaa4924944925920,0x3246a9542425010a,0xa49249209d4ea4b3,0xa912e86f02aa5275,0x2a954eaa0b492492,0x4924921521550000,0x2080004022483002,0xc80822ca24a05845] := by decide +kernel
theorem a20 : Q 160 [0x924160b11,0x162321828a0b1602,0x2cca82e0b05462aa,0xaa0b5524924b044a,0x2490de93a912ea14,0x169128548942a151,0x2922524824900d25,0xea4922521520aa49,0x2494292f5249242a,0x42aa000481040481,0x81a24260c0d0282e,0x4446179100a28000,0x1090101100040001,0x902000200090054,0x4f60f42a3d82fb24] := by decide +kernel
theorem a21 : R 168 2 (p [0x49,0x2492c12252a5242a,0x44a4844955452414,0x92492c12a52750a8,0x944a484495545241]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk B p11u2d4 p11u2d5 170 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem a0 : Q 0 [0x1,0x147949a29b440688,0xd11580fa2534406,0x8acc068a4ca7080f,0x94980f94980c5603,0x49a6e492231582c1,0x6445101f8294e0b1,0x11622a807c16222c,0x1616d101716222c1,0x5155554969b57d55,0x1f55f55f55a5807a,0xbeabe94d5f55f554,0xd92c96892c97cfa4,0xb4dfa092d37e80fd,0xf537ea6fdf457ea6,0xfd15a49249200749,0x2492492252c90157,0xa924b2f52493a924,0x9201a492152a9249,0x2cb25ea488693ab2,0x21a41544321ded64,0x4344b21aaa921ced,0x64435eaa53f48703,0x4924801d244a4924,0x924894b2412517ae,0xba00eed2ed2ecaed,0x243a5d6dd2eca53a,0x676e90ef6ea6ca74,0xa2e94dd33b4ddee9] := by decide +kernel
theorem a1 : Q 8 [0x7,0xa2abe84a8a28aa80,0xc5095c284aef47a9,0x5162172555095555,0x895ca8a284aef7d4,0xa8aa8a15050b92aa,0xaa4bf7d57d57d57d,0x55defa03f5529fa,0xa94fd54a7e82ae81,0x86c97c32592cb6a9,0x2f864bdec0d377b5,0x7d54a7ec2ae2986f,0xd21c0c557df40bd5,0x157aa8aafbefbeaa,0x2aa2aa2af57b80dc,0x605e034d80d3603,0x4d80e06534d80c07,0xd36530274d94d9bd,0xa6ef60b4d94d377b,0xe1a6d373bbda6d36,0x8bbd9ed5155f4255,0x5562570a28aa80c5,0x1405712592d0a2c2,0x2842e4aaa12aa8aa,0xc4ae155095c4b25a,0x5451615450a8205c,0x52b1188c9118ac16,0xb2222b01f888a53,0x888a03888a0388c4,0x622294e0b3222c44,0x582c445888b05455] := by decide +kernel
theorem a2 : Q 16 [0x145542155,0x145885cac1511421,0x72aaab05455828ac,0x2a0c141dc515217d,0x4a8aa84a8aa92c24,0x14924462b0582cd1,0x145272230582c445,0x46231188aa0df059,0x91160b11141888b0,0x545592432033c25c,0x160b1d920ae0a538,0x28ae0a0c15c15c25,0xc1616c914a70585b,0x4405c5060ac515c1,0x4564b14515509515,0x5037162172b05460,0xa09e10b9555582a2,0xac145615060a0be2,0x8a90a2aa112d517d,0x25817fb17b951550,0x470bddefabdca8aa,0x8a15050b97b24911,0x8ac160b3445101f8,0x294e0b1115188aa0,0xaf05991160b0b688,0x1f8a0c44582a2ac9,0x219013e023c160b1,0xd9056294e0a2b298,0x13c14182ba5c1616,0xc914a70585b440fc,0x5060ac515c14574b] := by decide +kernel
theorem a3 : Q 24 [0x491,0x5148a652053454a,0x690a28a262050542,0x1d2d6db6c4e076cc,0xec492083adcea2f2,0x38363b0dee4478a6,0xea49d4ea49241275,0x3a92592158150ec7,0x7634ea1dd28b4ea1,0xda43b44b1d90d529,0xaaaaa53490ed2251,0x29241215a44a2524,0x8588944a489410ed,0xec776344a1daf47,0x64314562a4b2cb2c,0x92412d964a951659,0x644a21805659644a,0x2180402b2885176d,0xb62703b06f5363c8,0xeb7624860834dba1,0xc03018030c04a062,0x28868008c01fc002,0xc80618e646230a03,0x84c84023102c460c,0x45c44028a28a2aa1,0xa28aa8aa80c5885,0xc28a280d555582a2,0xa8a15040a0feac15,0x182833842e145485] := by decide +kernel
theorem a4 : Q 32 [0x922094269722,0x9a41025c28438a94,0xd214514415814150,0x874b400d08538013,0xe00820740158c11e,0x10e0529880815818,0x58025c488c041028,0xac0a2b1649220942,0x5426482fa2c0282a,0x6524908808508715,0x29c4955345352d49,0x3990c82c14982833,0x426432422fa2c08f,0x14184325f29bbdce,0x6624969b82cdc86c,0x5866e4364b2592f8,0x64b21a49129225db,0xda16428949129244,0x8991492482482c48,0x9a164255544a2512,0x9249128588944a75,0x10d3a8906a252252,0x4b12c88492905891,0x314d909554924925,0x370bb7b24170924b,0xa4374908734a6db2,0x190cd24377b3790d,0xdecf65b21a6d3724,0x41284c9097229a49,0x2422621421c54a69,0xa28aa60282a6a5a] := by decide +kernel
theorem a5 : Q 40 [0x92cb2c924,0x805965921da832da,0xd59659128872118a,0xc9221c054428a92d,0x833d65924900b2d9,0x64a9500ad6c18eb2,0xa510d64910e02221,0x45db06f6c4e065c1,0x8fb61de01ed8763b,0xdf38763bb1f3806,0x3006180020928ac,0x46017e00144030,0xc3118501c2642011,0x88911805c44028b2,0x4429214d24509564,0x5349219051458050,0x440bf82898850989,0xaa4429214d14264,0x53416053482c1511,0x44c40a0898c48540,0xc5b59818802081d,0xac0c0b2051010,0x31006160c4488c04,0x102e205158b24429,0x214ca12ac8a68288,0x13e14264160a88a2,0x5b8141102be242a] := by decide +kernel
theorem a6 : Q 48 [0x24b24b2cb2,0x412c924a2c964886,0x16853489443008c6,0x974b9240a488494b,0x814c2c42fa2c0282,0xa6a5c4924920907f,0xa492592c906fa492,0x4e84944925124b3a,0x90ed21d82da41ef4,0x873a41be92485487,0x68543b43b4894272,0x2a1791507faa5659,0x7ba4920910c861a,0xea944354a1da218a,0x53443443d6a1da21,0xaca944316182b443,0x4894110c5428ac50,0xefa4761cf48ee91d,0xd38d2430d7a48748,0xec8653158eec748e,0xd97482c7763058ec,0x16f305a4b2c837d2,0x4904886430d75910,0xd2a50a886886b0b0,0xa21a21a44a10562a,0x14562ed833f6c3bc,0xbdb6c490c12de59,0xe2699d838578160b] := by decide +kernel
theorem a7 : Q 56 [0x36db627,0x3b5bb33a9d0ed89,0x1d83a1c0301a4b2c,0xb2c92412cb2cb2c9,0x2896591288601196,0x59128860118c428b,0xb6db1381dadd837a,0x9d0ed8921838c380,0x603ccedb62703b5a,0xc9ef6d4e661db124,0x304874dbad8700c0,0x7b6db1381dad9d88,0x3eda9d6c3b624760,0xe8700c06b2596592,0x4904b2d96cca5a99,0xda59644a218040ad,0x64910c0222145d6e,0xdb62703b5a1b3dea,0x6db1883ed8921822,0xb8700c0692c92cb2,0xc904b2596c876a2c,0x96cb2dad48860630,0xa6912886015a974b] := by decide +kernel
theorem a8 : Q 64 [0x92cb2,0x13f4924e84886430,0xd75910d22190e09d,0xa886886b0b0c15a,0x21a4e9220ac5428a,0xc5006844dc6025e0,0x820746185768117,0x294c41581581590,0xc49c616982b023e2,0x415c34182b028ac5,0x5965925924825965,0x96c8944300ac96c9,0x6d6a4430018534a9,0x516a5d2f6dadd89c,0xedaddad2486088b,0xf37bc3bb1ee706f8,0x7c310fa47748ee91,0xdd29ba48748ec870,0x4e3b2186ba6ca69b,0x1da6ef69b4da6ef6,0x92cb2cb24904b2cb,0x2cb254a8b2cb2251,0xc02b2cb22510c02,0x31885176db62703b,0x5bb06f5363d0eb76,0x248608ae1c0301c9,0x20a1491082c0a690,0x5145805044c62162] := by decide +kernel
theorem a9 : Q 72 [0x92cb2492a50488,0x6b221a4927454b21,0xda1dac2c28768769,0x3a821d8a85e45006,0x2dacc600083192ba,0xac602b000a2074,0x6186230a0383b188,0x939928805179492d,0x92c9600a596cb254,0xa8b2cb6b56591288,0x60102b59242be063,0x10a2a4964b258029,0x64b24a2cb24837c2,0xcb2c895490c59c02,0x29c51710a2a4b2c8,0x57d2493a122190ec,0x6b221a44348863b4,0x2a21a21eb50ed10d,0x616182b44349d250,0x443150a2b14018b6,0xb318620082074618,0xac0040a262063ad,0x186243157185a60a,0xc622415c34113102,0x8ac5496c964b0052,0xc9087a8b2c9213f0,0x4bd65912a9218a7,0x804522b147885152,0x5925965920964886,0xa2cb64886008fc29,0xa44a218040ae974b] := by decide +kernel
theorem a10 : Q 80 [0x1,0x9fa47748ee91dd29,0xba48748ec862de3b,0x21b6d36531dd8c76,0xca6c763bb18ed169,0xb21ded377b4da4b2,0xcb2c92412cb2cb24,0x9459659128860159,0x659128860143b885,0x176db62703b5bb6a,0x743add8921824387,0xc0692492090cba,0x492592c90bba4925,0x824a24a249648769,0xec16d218fa45fd2,0x17749242a43b42a1,0xda4909c8a8544543,0x2ea9596431e92482,0x443218b7aa510d52,0x876886294d10d10f,0x5a876886b2a510c5,0x8510d2482218a854,0x45187a4762ff48ee,0x91dd38d24316fa48,0x748ec8653218ee91,0xd8ec163bb182c760,0xb4982d259642ee92,0x482443218b7ac886,0x9528544344358585,0x10d2484158a85445] := by decide +kernel
theorem a11 : Q 88 [0x496492c,0xb2402d994b2d90ed,0x44434b2cb2502c43,0xc75164ea2642b7a,0xa48049221248a2a0,0x3914ca8a2c82a2a6,0x8b6db5ba9d0edb62,0x5d04d1dacf0af12e,0xb2c1c0ba524924b0,0x4924a9493a924a94,0x92c910d2252240a9,0x2435e92245485428,0xa92492c124924924,0x2ee9225249648869,0x12910c4145690a85,0x152596435e924b04,0x88643b1ac8869244,0xa1510d10f5a87688,0x6b0b0a1da4894110,0xc542a22a49249609,0x219f493a92490d3a,0x4891524b24434894,0x88620a2b485428a9,0x2cb21a7492582443,0x218b7ac886912436,0xda1510d10d616144,0x3491284158a85445] := by decide +kernel
theorem a12 : Q 96 [0x124891db2d2c3b48,0x16d21bf4927525ea,0x4894894812d36876,0x89f40690ed13ea1d,0xfa9b4921bf4912b2,0xc90488693a439dac,0x876bd44349d59129,0xa58dba21a27d01a,0x443a6d44fb0a15fa,0x1ebd1640bd56202,0xc145f42f477e8aaf,0xabd56114517d1514,0x28efdf5248769659,0x248242b489592485,0x8b225248548763b6,0x5ac8774da8943b5e,0x8ec8685158bb33ad,0xcea2f2399db62490,0x41d6e249098208ec,0x33f02f02dd922324,0x564c0c920a28b050,0x60321828a03160a0,0xcca82e0b05466555,0x15155d0060591802,0x820c30c0100102,0x880800e646043185,0x76120d122301040b,0x88988145628040c0,0xb230040104180236,0x90db60505d6402,0x18c2bb0906891180,0x820515882b028ac5] := by decide +kernel
theorem a13 : Q 104 [0x1243b489752,0x90eba493a894bd4,0x92751289410ed0ed,0x7a93a8906a1dfa9b,0x428a280c5f455455,0x4554d14914062aa2,0xaa28a49aa8aac22a,0xa280d53452406cb5,0x4a62aa2aa031476a,0x80d55406aba92592,0x25206a44923be93a,0x92151286fd0a8949,0x12b086a23ce85dd0,0xa854524924875d24,0x92492c968924aa48,0x25492491df2475c9,0x74934976764ba8b2,0x4064b6dd21ba1324,0xd158e390c5bc9018,0xac0603eec9019094,0x473e2b0582c06228,0x8e3c84c14a70582a,0x32120b3151b782a2,0x8c25c151760a2b82,0xa305451017145145,0x18be8aa8aa8aa9a,0x292280c554554554,0x524d54062920365a,0xa2ab08aa8a0354d1,0x4901b2d5298aa8aa,0x80c51daa0355501a,0xaea492252582493a,0x92437e9244a592c9,0x2c124924854b2895] := by decide +kernel
theorem a14 : Q 112 [0x492482c160a0cd,0x11922b2606230514,0x5828332b0c160a8c,0xcaaa2a2abbb6db13,0x81dadcea2f2399cc,0xe249041a6dd0e29b,0xb24920b058283344,0x648ac16604546645,0x988c145160a0ccac,0x30582a332aa8a8aa,0xea58944a489481a9,0x12b12ca2491df44a,0x75129d58906a2512,0x93a9215129225044,0xa19742a15148944a,0x59225206a44923be,0x894ea253a8914068,0x944a253a9224544a,0x4894222863d0a854,0x524924921d74924e,0xa44a5ea4b2492c96,0x4a24924904aa2494,0x4a489481a91293a9,0x21512892477d129d,0x44a75625660d44a4,0x894112861d0a8545,0x1248ec965ba49ba3,0x2491df25d25d2406,0x4bb4ba1324de5263,0xb17f24063b01a4dd] := by decide +kernel
theorem a15 : Q 120 [0x103,0x2c8c01004106008,0xff8fb8141298f780,0x4318576120d12230,0x104515882b028ac5,0xdb6d89c0edb62490,0x73ace4527a9d0e29,0x90f6db62703b6d89,0x74104761bc8a4f53,0xa1c0b218031b6800,0x821b48068001a05,0x101206030b05c441,0x586014500018602,0x808008008c00a20,0xc30c049010311850,0x1c245c44c40a2a20,0xc6da00068820246,0xd00d0a88680303,0x4654525e226220b0,0xc0410a94d5000206,0x180820c01030c00a,0x202061809202010c,0x6169848b88988161,0x152592cb24900b2d,0x964876a00565924a,0x59654a256532145] := by decide +kernel
theorem a16 : Q 128 [0x92492492492,0x49244a5920a2f401,0x81646008020830c3,0x40040a202010c6,0x15d84834488c0411,0x71131028ac5d6edb,0x62703b5a41e40fb6,0xa75b0ed892182438,0x700c06b2cb259649,0x2096d6ad99596c89,0x44300a21acb25920,0x167595a14d65a99d,0xa8b7ab3399cced89,0xc0ed6e6490992db0,0x7525b7b12482090c,0x83f14f00dddb06f5,0xbb1381dadd6ed692,0x43047fc761b459ef,0x6f9bde64761bb18,0x83ee706f86436590,0xdda13b7566db426d,0xbd47dec640e1bbd8,0x6ef73b6590dda13b,0x7566db426dbd47be,0xc620e1bbd86ef73b] := by decide +kernel
theorem a17 : Q 136 [0x6db6c4e07,0x6b67647fb6a75a8e,0xd891d83a9b743806,0x34eba93a924254a,0x949675225d1df029,0x13aa552a944badb5,0x4a25d6d8945e4a64,0x6e867d2752a95037,0x4aa7524ed2924124,0xa94ea5921d7043e8,0x7690ed12d2a53aa9,0x4e8950ec9605e896,0x885c5741645e2ba2,0x9138a43e2aa2aa2a,0xa2c34b218aeaa53a,0x5162baad228add6d,0xab0315514101aa28,0xac0638ea82cb6a94,0xc554a62aa5315529,0x94c09d554a6a94d2,0x4922174924924924,0x91296480a964bd75,0xd2177697697536ed,0x243a5d6dd2eca532,0x1dedd21dedd4d94e,0x99da2cf74a6e777b,0xa64920a038a4420b,0x29a01228a492416,0xb05066911911155,0x161a283312f982bb,0x586627d4dc16604,0x5866459f7d161f69] := by decide +kernel
theorem a18 : Q 144 [0x10002002049a98,0x302c800010400102,0x92edec4180140306,0x437efb00c0b2002,0x20830075a0023,0x18580d0251214e0,0x2081411012590a88,0x814a62a4924b609,0x225225244ac22c91,0x2b0a9b4a94895854,0x4fa802a500800002,0x6a40040040920230,0x40a4bb7b1011826,0xc0a01808c086fdf6,0x22918d24f181a00,0x208090090c91c61,0x803995476290c4a0,0x1128060a5386834b,0x1171023c90870a94,0xc43402a94d592490,0x582c1419a4864445,0x545868a0cc4be60a,0x6cf5372607df4587,0xda565964924904b2,0xd9659128560100a5,0x924805b3296a6769,0x6531285176db6270,0x3b66762456083836,0x1b3de1d86ec647f8,0x761bdc86ef78a653] := by decide +kernel
theorem a19 : Q 152 [0xd99c49,0xf9d22fc8e676d892,0x410437adc4924be0,0x820b137c0b0a7c0b,0x580011802778222,0x30c010681489c404,0x2099c0b09068925,0x475808c28978813e,0x504f150c8009218,0x43e024160b2400,0x342a001044302380,0x8009fd0c00200a0,0x810560219004ee02,0x4860280924200040,0x9bd001240860020,0x69600192000345,0x2c0028ac016082b1,0x4b49133a49659281,0x10c8648e965886ca,0x21a8886910d644a5,0x22190c49d4193a8,0x990807d400c6da00,0x68820246068942b,0x310d06819516962,0x3e204b882c301042,0xa5356480c84a24bf,0x1582c04580c4511c,0x7909888a5382a203,0x82a3118482cc5495,0xe0a8a32970545d82,0x8ae0a8c151440fc5] := by decide +kernel
theorem a20 : Q 160 [0x3,0x6c1bdb52e82eed69,0x2cbd091bed8a7f0a,0xcd2426e8269478ac,0x51e9d6ec52fb6270,0x3b06f3a8bd0eb762,0x4904574dba1c0375,0x64b2cb2980652e96,0x49d51659244804ee,0xb24b014aca215000,0x1030c04106186059,0x681416202011802,0x4901008630b4c24,0x515882b02c22a496,0x4894b03522491df4,0x9d489750a89450e8,0x544a48958435128f,0x434e8542a2924924,0x875d2492c924b25a,0x24925524b04aa48a,0x1d244acb25824434,0x9d21ced644321c13,0xaf510d275644a250,0xa592ba21a27d01a4,0x43a6d44fb0fa2bf4,0x15d0c302c8008340,0xa0b10100826f1857,0x6420100490606891,0x180822c224205845] := by decide +kernel
theorem a21 : Q 168 [0x4915ba489596,0x4b04886924eac886,0xbd44349644a25044,0x344344fa0348874d,0xa89f61f457e837a1,0x8600020020510100,0x1cc8c0b630aec840,0x200920c0d1223010,0x40a5b10b605845db,0x33b339dc8edb6249,0x410deb71248e783,0x886b3c2b59e0582c,0x8c06304446180,0x40040a20200230c,0x40b09068911808c2,0xe226205067140181,0x646008020830c302,0xc8340a5310100821,0x8c2bb09068911808,0x228ac415814562a4,0xb1492cb250221a44,0x34b2c944912b2c94,0x4886431575064ea2,0x64201f56db6d4e07,0x659e259791d6ec43,0x2afc8e25d065d51a,0x401816460008202e,0x8c01181641a05298,0x808c0da30041538c,0x280e120d12230118,0x5158816e30a2b161] := by decide +kernel
theorem a22 : Q 176 [0xdb6da,0x9c0edb5b89c8eb76,0x21967e471381d6a3,0x480302c8c0010405,0xd180230040040a20,0x230c30c461407090,0x68911808c2e22623,0xa2b161db06f6d4b,0xa0bbb6b7121bd0ed,0x87785669213c09a3,0xce2b45d2b25b163a,0xcb62bf5924825b2c,0x93aa2cb2c8944805,0x659644a240231594,0x42a592cb2ca60596,0x3a59659275459659,0x64900b2489031594,0x42a592c965300caf,0xd2c9649459649121,0x6592580a56510a92,0x4b244a581a9124b2,0xd2252489750a8944,0xa2515ba151292256,0x111435e8542a2924,0x924876924924b249,0x2c96892492496095] := by decide +kernel
theorem a23 : Q 184 [0x180,0x401040300080248,0x7320038583606,0x8140311185c44240,0xa28000030d040409,0x403652df19581880,0xd00604c160255944,0x2465406292365550,0x68000186820069a5,0xbe00544000c34160,0x5651090a80c5246c,0xaaa00c3000411d00,0x100d028836186068,0xd1184c44606d0689,0x1180515880514000,0x1868202016b8008,0x68de880018684b8,0x3dc441bd01fa4c84,0x3efbadd8379dd0e,0xb715fed89c0ed892,0x41d4dba1c0377163,0xec57fb67700f659e,0x2496d83967b12482,0x5b21acf0af00dd00,0x605918002080ba00,0x23020d0280c4181b,0x461816b8c280e120,0xd122306145620145] := by decide +kernel
theorem a24 : Q 192 [0x90,0x200bdd00012c20,0xea1800009696101d,0x80b0582d4ba5882b,0x53d10d41da5d2c04,0x800017b800bbc089,0xc80a580160b0589,0x69293d8296120004,0x2ef410750c852c,0x20e80b058096974b,0x1056a7a21a80ee97,0x4b496496592412c9,0x25925125b25b5a95,0x2439d8774e5249b0,0x874964b0000061a,0x80818812e25ce32,0xb03104a00c087058,0x5708632a0354863,0x6555298940000c34,0x10094a65ce00544b,0x30d058210c2a0,0x3547636555298000,0x402041001802010,0x2483034d2df00834,0x4a294e0d85041623,0x8b88989228a2b0,0x6180020808c3004,0x4092023034d2df,0x181a25c1b14a7090,0x6814162023028b17,0x1131254630a2b161] := by decide +kernel
theorem a25 : Q 200 [0x24b2cb,0x2c92412cb2cb2494,0x59659128860102b5,0x9644a21804688517,0x6db62703b5bb6a74,0x3add8921822b8700,0xc060048048643000,0x9e892a0ea180004,0xb4b08601600a6a97,0x4b105685083b4ba5,0x8030c04a041250e8,0xc2500102594b928e,0x58c46383631c4b9c,0x625f0c97c398f2f3,0x1492c1626229c516,0x4be192f8600c0094,0x62208060002ef129,0x70018e031d692c96,0x48774e412c633914,0x92c97c3492d92c96,0xa592c924a24b6b,0x5649720114ac9277,0x96413a21454964b2,0xc92412cb659205a8,0xb2cb6b56490ac022,0x959644a7486b304e,0x885176cced9d2412,0x72cf6cee15ed9d9d,0x926e243b49e71e5d] := by decide +kernel
theorem a26 : Q 208 [0x9,0xc0086a00c1d0142,0x4a180810e5a1803,0x408216c43502d842,0xc0a4492492943a09,0x59659205a8b2cb24,0x900b2c89508274c8,0x5152592cb24904b2,0x45351659242b008a,0x5659129d21acc522,0xb8851424000802ff,0x429610750c00a584,0x39602c16025a5d2c,0x415a9e886a05ba5d,0x2c0034a04b04b390,0xc3c01a5b4622096,0x7209000920128160,0x274028b080121808,0x18b8061e00890c8,0x408600d024802152,0x5018b89418780008,0x2002b1a505ee2580,0xb82b9c81581a50d8,0x2ef120ae720b60a6,0x501c04e80514566,0xf2e32e3282e5e65,0x15cb0b2ff94162be,0x457cbc4b9f105def,0x994276f3882c16f3] := by decide +kernel
theorem a27 : Q 216 [0x24b2,0xc92492a9659221a4,0x4a44302a21ac887a,0xd59521c0d10d12c8,0x62a2190de6951456,0xa90d10d248c9d249,0x2492f52422249249,0x32725d24164924b2,0xe90dd256668ac866,0x3e482db77b21bcc9,0x58ac16eb6d2492c,0xaa496492492592c9,0x492492590a92492,0x4b2c92a910d2c43b,0x564432198fa5510d,0x259648860544344f,0xa431510e9b512a80,0xc5caa21a4924924a,0xa4432198fa492caa,0x49248761221a27d2,0x18a8868954062aa8,0x8602430021a80001,0x8ba028409004a860,0xd02410d40b68602,0x407610b02902430,0x21a80061e804094,0x3210204a18034082,0x16c43501d842c0a4] := by decide +kernel
theorem a28 : Q 224 [0x15495552,0xaa8a97aaa5454a92,0x85ca8aaa4955497e,0xfaafaafa4abbd57d,0xf407eaa53f55f495,0x487eaa5325f0c97e,0xc0c978161b2590d5,0xf536afb034dded5d,0xeaa53f607e90fd21,0x90c5552f7d32f545,0xf55152f7d4a8a952,0x50b9517d48cdc066,0x5e034d80d36034d8,0xe06534d80d36036,0xda6ca7cb4ddec169,0xbbd82d36534dded3,0x69b9dced5155495d,0xeaaaaa8514554068,0x51496aa152149155,0x492a92aa8aaa4952,0x5aa95152a48a2c2a,0x8aaa492492c92491,0x93a492492592cbd4,0x9089249255259249,0x1292492592552512] := by decide +kernel
theorem a29 : Q 232 [0xb2cb24,0x9248259659644a84,0x2b2cb2592032ca6,0x2528b0a2edb6c4e0,0x76b75bb1308268ec,0x37b90ddec77a1c1b,0x582c5145485ca8a,0x28aaaa2aa03428a2,0x8a035555454a9305,0x45515515214982f2,0xc5150a92145485ca,0x8aa8a85545485245,0x555560a8a54982a2,0xac145628a85497aa,0x8a92a2a44b485145,0x485caaaa8aa99ba1,0x5515214982f2d555,0x582a295260a8ab05,0x158a2a15242aa912,0xd51497e92ccbd7aa,0x8a972fdf52a2a549,0x42e545f525e8aaa4,0xaef5514515501a42,0xa5eaa85c9542aa92] := by decide +kernel
theorem a30 : Q 240 [0x186820201a01a01,0xa32a21a0018682c1,0x9594424654062923,0x6555068000186820,0x201a6a8c000d18d5,0x44000c0982c00d18,0xd655944246540629,0x2365550000061a08,0x8069a67e00068ca,0x83600061a0b02b28,0x848ca80c5246caaa,0xd000030d0404037,0x151806ca5be32a6c,0xccfc0030260b012,0xaca21232a031491b,0x2aa8a28a9b17d555,0x745255155e4514a6,0x2aa2aa5314954554,0x554555d149571155,0x14a6a94fdf4862e2,0xa82c515921b1711d,0xaa535451454d8bea,0xaae172a2aa28a531,0x55155298b9515515,0x5155c292a8aa8aa9,0x4fdf4862aa031456,0x4b22e23b54a6a800,0xd000346544180006,0xc160204a061a0a,0x380854b621232a0,0xb1491b2aa800d000,0x10404034000d0a88,0x30305800c6b2a,0xfb09195018a36555] := by decide +kernel
theorem a31 : Q 248 [0x941a0412500094,0x1a01b1581df71109,0xefb0354a61d37d8,0x1aa1d3437efa0012,0x818d824201a00031,0xacc1000041605651,0x90a8a3655506834,0x61a0804a0d560,0x60d90834018682c0,0x4ab2884854062923,0x6555068341a00020,0x804a0d128c6c8452,0x9c841a0018d660b0,0x12a94c4242a03146,0xcaaa69b8cb29b039,0x6136596535984a70,0x9bcb81973e3cdecd,0x81deca6686c37038,0x18000030d0404034,0x940365518ca880d,0x604c1602559442,0x4654062923655555,0x525fbed2abbeabea,0xbef0d5f55f6955df,0x5597d54a7eaa53f6,0x64bf6064b2590d5,0xe7d4daa5375b7ec0,0xd377b55d5791dfb0,0x3f7df60600000c34,0x10100d0003465606,0x2034018130581594,0x4246540629236555] := by decide +kernel
theorem a32 : Q 256 [0x400080,0x34740020025840a6,0x200d4060b7a8,0xb08430b04950dea,0xa02000068e00201a,0x4410000350182de,0xa480b08164000346,0x1a0510d048c0d0,0x921a09128c30c2,0x82e3a296c42d8260,0xbcc34122f22f2000,0x34030434006800,0xd00c160244a2506c,0xa5be0156062824d5,0x7110904aa0b17904,0x82aaa00000c34101,0xd0003465440680,0x30260b012aca2123,0x2a031491b2aa800d,0x6800410d048341a,0xc161a0912897,0x1b1ab0314a6ae226,0x24bcc12a82c50482,0x8b54a6a94c000018,0x6820069a00068ca8,0x80018682c0aca212,0x15018a48d9554000,0x186820200340346,0x438ac0e92f11091,0x84b296f8dec0c418,0xd0dfb03548636f7d] := by decide +kernel
theorem a33 : Q 264 [0x2492,0x59648ec974934924,0xd5c97497490192e8,0xedd09921be446cb1,0xdb2c9018ec062375,0x259225249048924d,0x5d225242a43b42a2,0x9244ad0d45128542,0x829244a489592412,0x1da493a92f5248a5,0xca40b2582c769368,0x9f406926d13ec3ef,0xa0a001008269e303,0x40a0b10118164018,0x204901186008344,0x90c046068c282e12,0x2f227230bc8a8804,0x4134f00d028062,0x2300300409201860,0x68921801a30a0b84,0x8d85e44028a01001,0x104001044600c,0xb20d124311180c0,0x834490c440340a0b,0x8361456201450082,0x69e0100800082000,0x8c08347008a0b908,0x181641a248622303,0x40a03830228ac402,0x8a00c0b230c00820,0xc30c300051010082,0x18c2bb0904312130,0x104515882b028ac5] := by decide +kernel
theorem a34 : Q 272 [0x2490c84c27d8,0x2c15180c87936784,0x8a538282e0b0c061,0x55c251357888b053,0x60a8c2dc3cb14a72,0x1140725256628ae0,0xb0c2d8b0c300e2a3,0x192190984fb0582,0xc9082239218482c8,0xa5382c8454603094,0x4d5e122c14d82c84,0x529c1d8a0392921b,0x809228ae0b058458,0xc064324f60b0592,0x1e4d9e03e9afc045,0x46432122c160b0b6,0x294e0a0392c04916,0x182c16116490c9a6,0xf60b05921e4d9e61,0x4a70505c16433424,0x582c1616c529cc28,0xe4a4b301245860b,0x58454643243269b,0xd82c16484566cf05,0x29c1642282e4d091,0x60b058294e614072,0x525980922c30582c,0x22fa9401517d259a,0xfa258a4b29825fa2,0xfa534a8ed5822b4b,0xf797ec508be94c2d,0xefa887ecf45855f4,0x5967b255616fdf60,0x1d5f7d4a01ed2cd7,0xc96292ca63d258a9,0x51da824f7d88762f,0xa530b7bea1d8abd8,0x2fa2cb24f5128959,0x225249048924d5d1,0x29d44a7512280d12,0x8944a752448a8a49,0x12b404944a150a0a] := by decide +kernel
theorem a35 : Q 280 [0x1a00001a208,0x1a00060b01a0000,0xe6551413a965de20,0x82f31104aaa80400,0x30c0410004136f00,0xd028062230c30044,0x9003461417091b0b,0x2880514000618082,0x23004136f181a05,0x58808c0b2300402,0x24808c0d18529c24,0x594494614562a201,0xc301040010446,0x2302c8340a0188,0x8c30c0112400d185,0x5c246c2ca201450,0x804000082000826,0xde011410588c0311,0x8180224830340a,0x3836165100a2800,0xc3010404004136f,0x181a050588011812,0x1124181a30a0384,0x8d85944185140200,0x186020800209b780,0x68140311030c0112,0x400d18501c246c2c,0xa2014590c90c84c2,0x7d82c16484566cf0,0x529c1642282e0309,0x44d5e122c14d82c8,0x4529c1d8a0392921,0xb809228ae0b05845] := by decide +kernel
theorem a36 : Q 288 [0x800020,0x1020800041640201,0x4460d1223111802,0x1041a0505c1b034,0x631192f2a3181145,0x620145592cb2ca61,0x5bcd2c9649251259,0x649014ac92c4da09,0xcb2885492c912924,0xb048925969129244,0xba8544a25128ddd0,0xa8a4912b404944a1,0x50a0a4964b2c9241,0x2c965924a259242b,0x8a512b6b5129d2,0x1acc523b84342cdb,0x6d89241075b9d459,0x2882cece92883a90,0xe17a1c0375249259,0x6480592dad590ed4,0x592cb2c9406aca12,0x93ab4056552492c9,0x65920964965964a2,0x592cb240224944a8,0x143b5a420d83b40,0xd00000d00c100180,0x941a0182c0489403,0x40395818a09c4b2f,0x7104445e62201555] := by decide +kernel
theorem a37 : Q 296 [0x9001,0x2190c01a002009e8,0x92a0534000100685,0x80357a80a0810568,0x602c210deaa01008,0x40c301040461816,0x4120b20d00c46430,0x1475181558c01024,0x808c0d18501c2458,0x44158c2c22a20820,0x838ca8ca882082c9,0xb2a30a20f2cd2dfc,0x4177be4165905bcf,0x1e410582c0186188,0x940824a1d184a0d0,0x812cf64a3960dc5,0x4631c1b06e25be31,0x2f864b2192f10588,0xc6331e5e62906d25,0xe20b798988a41459,0x2f864b8182082c82,0xce32a32a3a82c82c,0x83a9b2a30a3a83cb,0x34dff10d82ef7cb6,0xc16f3c7979828b05,0xbcc170b041059059,0xc654654750590590,0x7536546147507966,0x99fe21b05def96d8,0x2de78f2f305160b7,0x982e1600c3000410,0x1186180024808c0d,0xe644a30a538431,0x41101244630a21a0,0x9145628ac018000d,0x104030001a20b000,0xe001ccaa282712f,0x11090a8c62209555] := by decide +kernel
theorem a38 : Q 304 [0x492,0x492148a8a753a925,0x92240aa943b54a25,0xd6daa53a2a2ea05a,0x40b4a82d2a0b5555,0x41690aafaaaf5514,0x7bef2c9695548a87,0x64b25a3272592ccb,0xd12c964bf5515517,0xd5407e8a2b2592cd,0x7e92fd25be7a7527,0x53a924904a94912e,0xa44ba6ae2517954a,0x1daa512eb2d52897,0x5962f25345349d4a,0xa54a6954e8040201,0x104001008344b,0x1190c44020020d12,0x4311000a03836145,0x620145041041c654,0x6544104136546144,0x137105def9059641,0x6f3c7904160b0000,0x251888200000689e,0xc00620624b258771,0x2f118ce412f118ce,0x4524b258340000c3,0x410100d34dfc00a8,0x8001813058159442,0x4654062923655500,0x8040200020800230,0x20d00c4643110081,0x81641a2486223034,0xa03836145620145] := by decide +kernel
theorem a39 : Q 312 [0xd10400000d105,0x8000400551413897,0x888485463110aaa9,0x249242904acb2592,0xc900b2d836b2c894,0xe8272ca625d6902d,0x4595546180000820,0x2410c03ad06eb465,0x4763434100100182,0xc341beca24a4c2c2,0xa0310d00aa535401,0x86001a0182018602,0x5068060b0122512e,0xb41b296f80732ac0,0xc574138978884854,0x163188824145aaa8,0x18c1000003441,0x600000732a8a09c4,0xbc4410631104aaa8,0x941a30d04004a,0x25068c3456074978,0x8848f60631908c68,0x6fd81aae8dbdf401,0x86000820230c0100,0x1024808c0d34b7c1,0xa25c1b14a705601c,0x4460504162302e22,0x624bcc6145628ac5,0x15215d145540710a,0xe8aa8160b08b05e5,0xa15d14501abeab05,0x85582c22aa03828a,0xd54ac448aa99ba14,0x5160a29ac5145151] := by decide +kernel
theorem a40 : Q 320 [0xd00000,0xd00c100346128305,0x80937962500d00e6,0x55818a09d4b2ff10,0x4445e622090796aa,0xa010080001040250,0x4dbc022ca0b79806,0x22010309419202d8,0x940a53809c2ca201,0x4580c064324f60b0,0xd16487936780fa72,0xf0115190c46122c1,0x6134585b8796294e,0xa0392c049145705,0x82c22804138f0080,0x4000410118020105,0x9070e01141721001,0x7506892180a2230,0x6814a70604515882,0xb185158a2b008000,0x20102080020b20d1,0x22311181a0529c1b,0x34631192f2a3181,0xe58a2b100a2800d0,0x6800d00c100341a0,0x34030580912e33b,0x5606294c126ab888,0x4854162f2090516a,0xaa01008040004100,0x4020d00c4643110,0x800834490c44002,0xc1b0a2b100a28208,0x20e32a32a208209b,0x2a30a209b882f905,0x96416f3c7904160b] := by decide +kernel
theorem a41 : Q 328 [0x800,0x8076f04440040344,0x90c0080083a83449,0x8c2a3888c0d02c1b,0xa61e20145000010,0x340067b021800,0x68f62007a9082000,0x1001001000200a08,0x1056003bf001db80,0x10024810c2440548,0x40648649ec161a2c,0x90822392180fa75f,0x5464460b0584d82,0xc8458280e4b01245,0x15c160b08a010400,0x4039f82220023034,0x490c181e5804020e,0xa0d12c46630a8e22,0x30274e0d0299bc1b,0xa60e2014500012e,0x304006001a019ec1,0xcb188068049665e4,0xb0ee25e220888c62,0x2012592c4a088c02,0x250446251650588c,0x4b25e5e601073e00,0x12e3040060248396,0x250280e0277b2880,0x5140201128223128,0xc44b3900800002ca,0x6c00120486c18894,0xa03809c2ca20145] := by decide +kernel
theorem a42 : Q 336 [0x1e,0xa5000a8be92ce5d1,0x2c52594c7a4bc7d1,0x7d29a54f1d582456,0x97ef2fd8a117d298,0xf65f7d443f67a2c2,0xafa2cb3d92fb0b7e,0xfb00eaa4b244a492,0xc1224935749d4897,0x50a89478e8545248,0x95a1a8a250a85050,0x804138f181a052,0x98808c0b200c0102,0x4808c30041a24860,0x2303461417391791,0x39185e45e4000040,0x1c3a00100024b081,0x4c0000401a00c06f,0x5016108616092a1b,0xd540200000165100,0x40128c44e400048,0x6c000b0138594402,0x8a25025128b2892f,0x2f300edc01862208,0x900092012816027,0x7b28805140010c04,0x8403bf00edc0890c,0x8408008549000100,0x100efe0888008040,0x201041a2588c8622,0x103034490c181a0,0x501c1b0a62e20145] := by decide +kernel
theorem a43 : Q 344 [0x92492cb25,0x221a49659288869,0x2cb25110d10d4242,0x756808caaf528005,0x45f7d259d7a147be,0x8be94d2a6ee848a8,0xbe94fd8a117d298f,0x65f7d443f67a2c2a,0xfa2cb3d92fb0b7ef,0xb00ea80010011802,0x510118018020490,0x1186181a24860230,0x34614173914b6216,0xc6179179496ccac9,0x2cb6b520965b32b6,0x3a75912a0ad2cb2d,0x93ad690805659128,0x3512a982b12c2da,0x430121401cfa0,0x2840943010216ce8,0x1042a014892492,0xcb250221a58876ac,0x886a221a44359129,0x406a21a8484ead01,0x195400030c041010,0x104dbc606814a62,0x46048044906068,0xc280e12361651061,0x459243269bd82c16,0x487936798529c141,0x70590cd09160b058,0x5b14a730a039292c,0xc04916182c161151] := by decide +kernel
theorem a44 : Q 352 [0x210007a,0xe050280284a7ee32,0x3ccdc3df81be29ce,0x1ac007ae00164031,0x282c4840c40a0b1,0xd10403b75a0c575,0xb15d6c561ae53398,0xacd6924924124ea4,0x91222548b3916117,0x14194d81f12e7c4e,0x789e794dd6250000,0x410d048945679e0,0x512c979000921,0xa09029160ae1a0c9,0x4862c228ac000600,0x410d048c40c40a53,0x12504ca1300d0248,0x68340a70b0570d06,0x4a43161145692d99,0x592596d6a412cb2c,0x96596512cb2d90ed,0x6908056591280351,0x2a982b12c1da0004,0x30139400077e80a1,0x240400486020407,0x610a80520010c048,0x5000edd008128642,0x4094000821500a4] := by decide +kernel
theorem a45 : Q 360 [0x49249,0x25ea4bd4925e8f42,0xc48782f707ee0e6,0x3264b7580000803f,0x740007de00800a58,0x41d0052c01056a7a,0x21a83a4b55249225,0xa48969227d0830b1,0xe0bbc1f7839865fa,0x5bac0000344a2092,0x8000128f44940068,0x1b12c9725264234f,0x477011bda4528010,0x40900f5c002c880,0x281428838ccf1e5,0xe64e07f8a7386b01,0x10007ae00144000,0x1401428839db902f,0x189e07b8a7386b00,0x8001403d7000b22,0x3b02851071e5e1f,0x3cc9c0ef14e70d60,0x1a01a2c860941eb8,0x5100940a0390d1,0x414f28381786fe5,0x89f90e705b63f26b] := by decide +kernel
theorem a46 : Q 368 [0x20f89420b8000820,0x2b1283f712c05c1,0x5ce4122bd1802b94,0x1f7890573904802c,0x15c34182b02c22a0,0x7cb8cb8ca0b97994,0x572c2d01e5058af9,0x15e8f1c417cbcf95,0x188f979e20b7982c,0x946220808000,0x7de252e0200c40c,0x712c97c392833918,0x96319c8c4b25c324,0x1648aa821ebc9115,0x45144e4513910541,0x8b5b14ffc510f55b,0x1c5358a6b4924920,0x12753a9259409406,0xa0cdad9b5b9609cd,0xabf15e3792492c92,0xe92e926924aac92d,0x92e92892e8edd9d9,0x26823b279c7909ba,0x6806c06c84120,0xd000028868007784,0xa241dc041200b21a,0x4c340ae874006800,0x821a0902b025028,0x2c43617982403709,0x4482b86820900590,0xd261a1d16177461d] := by decide +kernel
theorem a47 : Q 376 [0x340004,0x10d04815812814a6,0x21b0bcc037094482,0xb868200b20ac9868,0x74585dd187501101,0xd807ae05100a00a1,0x29fb912f205e217c,0x13f14e70d6924924,0x924900920140830c,0x4e197c18b841f073,0x86b4924920924ea4,0x290820c66c487830,0xf082e0e70d692492,0x4920927524ea4101,0xd85020c56c213830,0x7081e0e70d692492,0x4912d24a925a4922,0x4963d08315b05fe1,0x1c1cc56e96eb000,0x940960967209082e,0xd28c4412ce4120,0x124000b21868325,0x28a0000086a0107,0xc041708002010204,0x8004821a863000a4] := by decide +kernel
theorem a48 : Q 384 [0x1000044f0281,0x404a7ee323ccdc45,0x782ee29ce1ac0089,0xe001640250282c48,0x40340a2082075d68,0x315c8f8aeb62b16f,0x299cc566b4924928,0x1243b4a952549250,0x909d51d4142832dc,0x6cb688e5bcd96c59,0xe139800600900d80,0xd869a0d0243c0940,0xa21a6894094487bf,0xd040164c490d826,0x1a1d16175961d404,0x407604a00144000a,0x5094fdc897902f1,0x89e0af8a7386b492,0x492810ed21da90a4,0x928484ea8ea0a141,0x96e365b43f2dd339,0x6c53e13980062402,0x40360361a6842702,0x5029ff886c2eb128,0x128910be1a0802c8,0x2b250dc130d0e8b0,0xbba30e8000189020,0x961ae8c40940a0b1,0xd04800490d04804,0xb21a4c343a2c21d] := by decide +kernel
theorem a49 : Q 392 [0x4021809,0x4000014253f7225e,0x4efc74f835e29ce1,0xad24a8100a68a05f,0x455517c0aa80c0aa,0x82c5f4448cf20a88,0xa0582c1553005551,0x458450e8a2c22c05,0x860113c0a20140,0x4a7ee44bc9df88cf,0x69c539c35c90591,0x51113d49222a8a28,0x868a26304520a831,0x6b62a2f8a33eab63,0x8b2ae29ad0020081,0x2022780059100050,0xa20e333c7978e9f0,0x65c539c358080002,0x2780051000050144,0x1cedc91f8e9f063c,0x539c358004000a02,0x278005910c1441c7,0x97923f1d3e0c38a7,0x386b00034586c128,0x44f000a200681641,0x40ef28391f86fe5,0xd3f917f05d57f26b] := by decide +kernel
theorem a50 : Q 400 [0x20aa8b05160befa,0x2c1612d075b60725,0x99792db1c96e1e4b,0x5d92cd62c02aa28a,0x582c82ab00b0962,0x825a145145845048,0x8a08ac100a2c0aa0,0xd56075585c9664ea,0xc2baae1ead87c922,0xa28b05922b05848b,0x3117d045928bcc17,0x9570bcc35d68329b,0x394cc7e067329a3,0x794ec3e482814152,0x2b029a4915145805,0x542404a01144249,0x2491514582830982,0xb8ac0e0a2b29a37c,0x1419856cc8ac1616,0xc506122fa48a2b82,0x83251456ae551218,0xa68a88ae49245451,0x60b20ac568df2456,0xb348ac1616c582f,0xa48a2b82c94515ab,0x95448628a88ad254,0x805345028be8a05,0x2817d1122bc82a2,0x28160b0554c01554,0x5161143a28b08b01] := by decide +kernel
theorem a51 : Q 408 [0x40030020,0x808c010521c03888,0xc504a68fe0004092,0x23014e164041165,0x12524584546489b9,0x773d54582a30182,0xb920b05828ae0305,0x70582e30546022fb,0x48ec585b145788a2,0xbf7d84862f22b7d8,0xa88001000028808c,0xc0092023000490,0x1180a70b20208a5b,0x10b648b08a8a4b25,0x924904b24924a249,0x24802325b24e8046,0x594c48a280010300,0x2080020000510100,0x124446029c2c808,0x22fb091858454858,0x1122814554502815,0x5522245100aa94e0,0xa2875c1458451458,0x4580a48581122815,0x5545551dc0aa82c5,0x155522245100aa94,0xe0a2875c14584514,0x584580c924905820,0x32444554510d1443,0x4482a0c5ad8a8ee2,0x99b9adb1c55d8a6b] := by decide +kernel
theorem a52 : Q 416 [0x30020808c01,0x1000a202300081,0x24046029c2c80822,0xca24a48b08a88030,0x821a0900d0010,0x182c341204b81a3,0x2a2c34125e22624b,0xcd52988682416552,0x9aa5314514a6292f,0xd54554554062a228,0xa535455459551456,0xa80c5455258ec76a,0x8a2b54a62aa53c55,0x2992d52992c960b2,0x1aa0b29bcd501aa0,0xb540653858000c00,0x8202300400400294,0xc404600092023014,0xe164041165125245,0x8454400060041011,0x8020000510118002,0x4808c05385901045,0x9449491611510080,0x600410004148700,0x28888c00124006,0xc2c808c2ca24a48a,0x2a201000c0082023,0x41118000144051,0xd4600092023014e1,0x6404116512524616,0x1151000180104046,0x828fe000051011,0x80024808c0538590,0x1045944949161151] := by decide +kernel
theorem a53 : Q 424 [0x201008000820,0x8041a0188c15c4,0x46059001024888c0,0x10c590104515882b,0x245845041041c652,0x9ca882083a9b2a22,0xb44164dc6c65315a,0x2a31194cf3f1e5e6,0xfb29bcca69249249,0xa8a492482151493,0xa90451162e50e5d1,0x604159226e49eaa2,0xc1419a0ae482c160,0xa2b9a4160b050602,0x2fb48b0b628af114,0x57efb090c5845629,0x20034000410d0480,0x6800030586824097,0x154586c2ae22624b,0xcd5298a0905954a6,0xa94c000600410118,0x200201a05101181,0x64004092023014e1,0x6404116512524584,0x5452492483a324b2,0x4535164b2490096c,0x90046594c48a2800,0x1000104046001001,0x24808c00ef11640,0x510681d8a5390118,0x1645c44c49179179] := by decide +kernel
theorem a54 : Q 432 [0x104,0x460082000051011,0x80024808c0522c80,0x822ca24a48b08a88,0xd000340304001a,0x34030580912e2a,0x8b0d855c44c490d8,0x54162f30d47500aa,0x5355249248248949,0x2c224e8b05a50b0c,0x35066b039a5bf89c,0xcd48f29aec020000,0x82023004148f000,0x2880a2001240460,0x2916404116512524,0x5845440068001a01,0x82000d001a0182c0,0x4897154586c22357,0x11312436a94c515c,0x351d5529aa000003,0x40304341201a0034,0x305868240955161,0xb088d5c44c4979aa,0x531456a94d529800,0x204b04446008000,0x822230004900148b,0x20208b28929228a0,0x1008000104046008,0x41a0114a60180a2,0x204901180a4590,0x1045944949161151] := by decide +kernel
theorem a55 : Q 440 [0x3d092a284,0x45efa27bcaf7df4,0x7b2904bfdd2f03c9,0x66be4b49f259cc97,0x9325ba3fbec01517,0xda5a4faf496292ca,0x63df496ac122a2fa,0xb828f551ecf4585,0x5f45967b25561bef,0xbc35400002051001,0x2510410682123434,0x2283461bd1357852,0x5d36734576922524,0x9242929124a4ba49,0x4292149a52c93685,0x24069258525d48a1,0x60a4a2ca44a25129,0x249214948944a01a,0x253a8914901a4d12,0x9640349122920349,0x258525d48a160a4a,0x2ca2492491d92e92,0x365924920325d24,0x66b24764ba486c1,0x6cb458ed26482e10,0x1b2d267b75249225,0xed25e8ed249201a,0x4bda3f4912964876,0x4b1de287689f417e,0xa1da27d05fbef0d0,0x606080d2010,0x2502c0c400012418,0x5044246545848c28] := by decide +kernel
theorem a56 : Q 448 [0x8a01804,0xa22220008064848d,0x41a227845068c37,0xa296f08ef9adb1d1,0x5d8a27aac0a8b028,0x20b02a835655d5ad,0xfa3aea9cd570f557,0x701921927b0582a3,0x1908223921208a5,0x382c84585180c460,0xb05360a8c061118b,0x5928a89a28ae0b0,0xc345861518a8c060,0x321927b0582c9cc0,0x7d49f808b0a22390,0xc888b0582c04582c,0x94544d16182c3058,0x61144a0003d10006,0x800c104105339121,0x14c94728315b03f2,0x6cfca579ace7caee,0x4324324f60b05066,0x908ad2be4908a538,0x2c845841720b0582,0x8301160b25151345,0x860b0cc2c308a4c9,0x21927b05828334e6,0xa538282e0b0cd0b,0x32222c160a0c0458,0x2c949151345860b0,0xcc2c308a48a05050,0xbeab15440a04120a,0x50afed56475529f,0xd1bf54e6ae6d5747] := by decide +kernel
theorem a57 : Q 456 [0x1000004101,0x18020a63803020d0,0x2806028800112404,0x6005901045944946,0x1791510080000208,0x8c01044600c0834,0xa0180a230001124,0x460059010459449,0x4617915100804000,0x820008045041623,0xc0511180400402,0x2483002c80822ca2,0x4a05845492492092,0xc965900940895211,0x2940a0c160704dbc,0x14c7c4e62b5d8040,0x104046008298e,0x41a0500c05100,0x224808c00b20208,0xb28928c2c22a2000,0x30020808c0100d02,0x82c4046059001008,0x9202301859010459,0x4494616115190c90,0xc93d82c15180c845,0x695f2426114a7059,0x8b082e2305829b0,0x54603088c582c945,0x44d145705861a2c3,0xa8c54524b244a44,0xa42926a2494b7489,0x4806921493512925,0x3a1493524b0a4ba9,0x7e922ba560a4a2ca] := by decide +kernel
theorem a58 : Q 464 [0x493a924ea25209,0x3a924ea252893aea,0xa5094244c09d4493,0x68340ecb73b55d21,0x800d00010434120d,0x288682401d8e,0xc4a2415c37180116,0x4c498690f50e8a2b,0x75961d0680683453,0x4436109806800014,0x43400e8944901200,0xb21a4aa6886815d0,0xea48949249614948,0x925969129244ba85,0x25259267a14901a4,0x92c292ea450b0525,0x1650040000104046,0x1c003990689098,0x823002c80a20d02,0x82e4051d46145620,0xac617925f6090001,0x8010404600803002,0x8808c30024808c0d,0x2c245c4404122c2,0x2a20d00000d00c10,0x68128340305809,0x1a0154586824b3,0xf71253c4445e6220,0x906d54a6a8340000,0x34410034000c1603,0x40001355161a0d2c,0xfbc4105e62209555] := by decide +kernel
theorem a59 : Q 472 [0xa28,0xa2baefa2aa2aa2aa,0x3a4515515514154,0x5455018a8ab03155,0x17954162aa03a550,0x58aa82c554162c2a,0x80c06935406a80d5,0x18a0314517d1551,0x55155018a88a280d,0xd55362aa282eaa2a,0x2ea4baa039551551,0x5154a62aa53a5529,0x8aa80c554a62c2a8,0xc06935406a80c06,0x9354069249129015,0x24894895454894a9,0xf4555d595753b2a0,0xe5ade304f2c13cb5,0xb81cab8040201000,0x104001008344b119,0xc44020020d12431,0x1000b20208a2b100,0xb08a0820838ca8ca,0x8820826ca8c28826,0xe20be51d7505bcf1,0xe4105bcc1600004a,0x3110400000d13d80,0xc40c712c9725049,0x788c67209788c672,0x964b01214582848,0x828142bfb557bd5,0x377f533d539ab0be,0xabab804000100810,0x40002080402088c1,0xa2446223002c8082,0xd18c464bca8e223,0x2c8a2b105605e45] := by decide +kernel
theorem a60 : Q 480 [0x804020002080,0x201068062321888,0x40041a248622001,0x6404114562014504,0x1041c65465441041,0x36546144137105f2,0x8eba82de78f2082c,0x1600000344100000,0x3441600010015458,0x6824bc44242a3188,0x8555000c3b000821,0xb480002003058682,0x4020d0685458693e,0xca24a4da09541621,0xa0954a61d000001a,0x1821a0900d02506,0x8060b0d048128340,0x395161a092f11312,0x5e60954163186a20,0x905529aa03000031,0x82000006882c0000,0xe54586824bc4410,0x6311195540000068,0x60868240340941a,0x182c341204a0d00,0xe54586824bc44c49,0x79aa5318c35154a6,0xa80c515d74515df4,0x501aa2aa2aa03945,0x58aaa6c554505d5,0x4545d4b754072aa2,0xaa2a2aa3b8aa94e9,0x4d71515517c55406,0x2faeb16154060349,0xaa0354060349aa03] := by decide +kernel
theorem a61 : Q 488 [0x203,0x190c93d82c34593,0x980fa9ef01161444,0x72188c44582c268b,0x184582c94544d14,0x5705860b0c325e28,0x400414ef006041a,0x500c05100002480,0x8c0034490c046005,0x901045e44e461791,0x5100800800082000,0x822300020834490c,0x446001068921888c,0xb20208a2b10560,0x5e4500829de01008,0x8202300416427,0x3804505c84004106,0x892180a200b20288,0xa2b105630b08a880,0x40273a000201a0,0x800080000161086,0x16092a1bd5400002,0x102080004020102,0x483034d4df025164,0x411410588c022e2,0x26248a2b14000020,0x820200008024808,0x1c0022c80820d0,0x28062230b88848c2,0x8a2900000410100d,0x3537c09401a95410,0xe1b88004160c01aa,0xca21232a2c046555] := by decide +kernel
theorem a62 : Q 496 [0x20324324f60b0d16,0x484111c901f541e0,0xb0a32230582c26c1,0x6422c164a2a268a2,0xb82c161854628041,0x1013fe08880080,0x41a24860c0804020,0xea0d12c46630a8e2,0x2302eb0059010454,0xf1253c0b25e2800,0x971820025001a01,0x9ec0e800d0092c97,0x25049788988888c6,0x220125c9792c4a08,0x8c02250446251650,0x588c4b25e5e60109,0xfe0012e304001a04,0x901200b21a0fb289,0x2816114020100894,0x622592f2f3008000,0x2ca6c00220486c0,0x802c86822ca24a0,0x5845008000201020,0x80020834488c4460,0x5901041a3188c97,0x9518c0b228ac4158,0x1456283400003403,0x400d06894182c04,0x9a003402688d5161,0xa0d2d01c494f1111,0x79888241b5529aa0,0x1008000104001008,0xb282de60192a2230,0x806894192024016,0x4341165125028ac5] := by decide +kernel
theorem a63 : Q 504 [0x680608682403,0x40068060b0d04812,0xaa2c36157113125e,0x60954162f2090552,0x9aa5300800000594,0x4001004a31139000,0x121b0002c86822ca,0x2014512812894594,0x49797980a1e00c31,0x10404800490002c8,0x683eca24a0514000,0x1214028b80a1e80,0x201020480800148,0x2002028bc11100,0x100804020d12c464,0x3111817580083449,0xc1801640411507c,0x4840b08a00200202,0x87c11100100d1243,0x20020834498c2a,0x3888c00b20208a82,0xe24a781450000000,0x1a0033d883a0000,0xd1ec400004107a00,0x2002002000401410,0x20ac00a2e0050f00,0x24881200910004] := by decide +kernel
theorem a64 : Q 512 [0x24924924,0x920a20f8e2b1c32f,0x83bf0a2e1cde3fba,0x4924920924907c71,0x30e2f1c1db850f0e,0x6f1fdc04851500bd,0x412f47a097fba5ac,0x792cebc96a0e4b39,0x92e8dc96eae06240,0x2402408ff8202680,0x4020100834484c04,0x10059014547c6068,0x151de4051758c2a1,0x388eb185e497d825,0x2492492482492883,0xe38ad88ff073e13f,0xc39bc7f7f4248554,0x51420045ed3efa27,0xbcaf7df47b2904bf,0xdd2eb64b39725a7b,0x92ce64bad92dd5c0,0x20000082023000e0,0x1cc834484c04100,0x590147960d0294e4,0x51d4515882b185e,0x497d824000020102,0x808c00201008124,0x4600762c80a2a30,0x681de36314a70570,0x1445c44c49179179] := by decide +kernel
theorem a65 : Q 520 [0x30c4b2,0x41011890082a3e3,0x340a5310145d630,0xc01068909808c0d1,0x8529c24515880874,0x5845476db6270399,0xd6e7535f22a7fb5b,0x89254dc1069437c8,0xe29ba00030020808,0xc0100d0294c40460,0x5900100892023018,0x5901045944946161,0x151492c912912961,0x4935124a5ba44a40,0x3489750a480d1292,0x97a1493524b0a4ba,0xa6e9233a560a4a2c,0xa924324f60b05066,0x9cc14a70505c1619,0xa166444582c14180,0x8b0592922a268b0c,0x161985861149140a,0xa157aac5510a814,0x824140a15fdab12,0xeaa97fa50ea9cd58,0x1755d5c0485562b2,0x8aa8480828142bfb,0x55a3d53c7f549d53,0x9ab0beababa48949,0x24961494892525d2,0x25201a44ba852406,0x964a4e8524069258,0x525d48a160a4a2ca] := by decide +kernel
theorem a66 : R 528 7 (p [0x6db6c4e076676cee,0x4733b124839921c2,0xf43806ea49249609,0x1295292152250420,0x4aaa6a0cd8d9b9b9,0x4b3cd3994d53c000,0x6189640820231201,0x11802051011861,0x81a2426023034614,0xa7091711010e8b08,0xa8edb6c4e073399d,0x99cee476b7124a5f,0x83a90de4714dd140,0xa0a150a20002120a,0x50afed55ef5563f,0xd2b754e6ac0baaea,0xfb6db1381dadcece,0xf2399d8924107521,0xc2f43806ea492496,0x95293a8505a44a0,0x8409554d419b1b36,0x99e52af34e653547]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32))))))) (A (A (A (A (A (s a33) (s a34)) (A (s a35) (s a36))) (A (A (s a37) (s a38)) (A (s a39) (s a40)))) (A (A (A (s a41) (s a42)) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49)))))) (A (A (A (A (s a50) (s a51)) (A (s a52) (s a53))) (A (A (s a54) (s a55)) (A (s a56) (s a57)))) (A (A (A (s a58) (s a59)) (A (s a60) (s a61))) (A (A (s a62) (s a63)) (A (s a64) (A (s a65) (s a66))))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk B p11u2d3 p11u2d4 535 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem a0 : Q 0 [0x30,0x194c0606701a6c06,0x9b01a6c063389c4c,0xbe036180d36034d,0x80d989b0ca69b01c,0x8d36534d94e269b8,0x982d36334dc4e32e,0x9b4dd0e269b4da2e,0x267b555540aead2d,0x5f409ea80fd57d57,0xd055cab0d5f55f58,0x6a80fd61abeabec2,0xae61db4b2994fd54,0x67eaac3f415730d6,0x74b877ab4b56970e,0xfa5ef536a8cc16f3,0xf536a82fd0537aab,0x866b3f6961a28a28,0x8ae168c0d101a203,0x451023a4c07e898c,0x6e88cd101a20346,0x1703017a20346163,0x31580c570b01ea2b,0x8580cc60385c0d3a,0xea493ab536ac92a9,0xb49d4803e93ab24a,0xa753a9d54a756a6d,0x59d65529d12a7525,0x912904806b201a54,0x555d01a492769596,0x48969009d24a94ea,0x7ac912d24a94ea,0xc886904886b221a2,0x592d124309aceb28,0x869d1292c664b21f,0xdd75d7404eed36b,0xacd2ea6dd71805dd,0xa687b3003bacd3b3,0x7536ed0e971d36bb,0x33a5d9466e389bac,0xb8e26ea6c669ba1c,0x4d007d2492a53ab2,0xc97a938dc601749d,0x71aa564bd4e34952,0x9d593a9049c6e389,0xac9c6896e35552e3,0xa1aceb29c69df536,0xa8cfd71b0dd75d74,0x1eed36bacd2ecae,0xbb43a1801dda5da5,0xda1a6dda1d2ed36b,0xadba5d95da686eb2,0xe389ba9b19d28ba6,0x869b49d3434dc4e9] := by decide +kernel
theorem a1 : Q 8 [0x496,0x5910d22512924123,0x18ec1ceb231a44a2,0x52485488643e9a27,0x32886b0a8a21a251,0x292a49088688643e,0x9a2510d7a43718a6,0x316db567686edb1d,0xaabb41be0d7b4376,0xeced49dab3b767d3,0x49acec711f0dbcc3,0x77bbd8a03018a2fa,0x280d51554d8aa822,0xe14062aa07f15501,0x8aa8a035511700d9,0x1417e280d503b8a0,0x35536280d54d8a03,0x5414dea2e01daa8a,0xa8a8aa2aa08b806c,0xaa0315515501fb95,0x740628a280c074b1,0x4a6a8aaa6c554117,0xa0c714505f8a035,0x4554a62aa2aa88b8,0xa6caa05715514560,0x385aa294d5045c53,0x655027d2e06aa6c5,0x1580e16aa6c529aa,0xa6f514b653067aa,0x5315515529d2f2ae,0x94fdf697efa03e19,0x2fd25fa4b07dc0b7,0x4bfa4bf496077f4,0x64b033fa4bf497c,0xfbb861ba5fb4b027,0xd2ca64bf6064ba59,0x2c1a5ee186c97c32,0x592c964be192f70c,0x364b4d92c164b4d9,0x2c664b0537a92f70,0xc364b21f0c514506,0x38a031417e280c16,0xe2aa2aa2aa08b850,0x180d5618aa8cd371,0x31551466aa22e19b,0x2ab0c519aa9b14c6,0x301baa9b1466a82,0x9bd45c33655618a3,0x35536298c060af55,0x36298c660a75414d,0xea2e19b2a8cc5545,0x5467297caba33018,0xc13e0304b80d360,0x34d80d37a80ed618,0x1bc069b89fcc0be0,0x34d80e269b4980d9,0x899ed86334d80c11,0xe9b19821d37a8cd9,0x899ed371305a6c66,0x9b89c65c369ba1c4,0xd503faaaaa4bf7d0,0x3baa03f55f55f415,0x72ac36181bd5f406,0xbf586afaab0fd85,0x5cc30dfaafac354a,0x7eaa33f55f415730,0xed25c65c964bb5aa,0x4b8cb92f7ac34dc4,0xd505fa9b5467ec29,0xb49ab8661bf5c6c3] := by decide +kernel
theorem a2 : Q 16 [0x12415c92,0xae422c149828334,0x83c84c80ff90d2e,0xb0586690a22d2c5,0x82b14198576d2c57,0x3a9c98915374b05,0x8a0b9856b314105e,0xb30ad674ba5d2e1d,0xf4ba525965965964,0x92096cb66565921d,0xa8b2d995b32b2c89,0x46300acb6656ccac,0xb22518c020159c60,0xdf596531228bb6d9,0x9ccec4e07665660f,0x7cce59e1d83bf238,0x3799ccec498c1047,0x61bd9835f323b0de,0xe43713198cf33b6c,0xce6762703b32c83d,0xf6ccbb91cce6733b,0x12483b5b836ea2f3,0x28a4f06c761bdcc4,0xf0cdd4924ea75249,0x12b048763b077a4e,0xa7525876aa4ea752,0x4912886121d8ef66,0x9d43ba516b3aca1d,0xa43b58963b71aa33,0x55545519c9244623,0x20b0582833446446,0x2322b26062311905,0x145828332a8a6d27,0x1157982f2e8a8cca,0xaa331515467b6676,0x6733b1381d99d99c,0xcecee476cc924839,0x9d6e0d921325b60e,0xb9664359e15e19ba,0x9248944a49225609,0x129128949244ac2a,0x44a252549212c3bd,0x9a2512e84d625959,0x225614975554030d] := by decide +kernel
theorem a3 : Q 24 [0x3,0x6cb3f1861f5b967b,0x624760e382ffadc1,0x77db10dc63331e59,0xacc2dfad21ecc87d,0x3cb3c4321f4c56b3,0x558af14ca7218649,0x21160a482ef70506,0x686d90c84f211f8a,0xc16422a3342cc0ab,0xc86732114a721141,0x72114105eb3436c8,0x28a2c141995864c4,0xaaaaa0355d92422b,0x90562c14919cce0a,0xcc2b59c0afc8157,0x90c262b0582a3341,0x5c145018b0562833,0xad982b908a9b140,0x6282e0ac50417ac2,0xd8ac2cea8ae4c4aa,0xaaa5355d92057e43,0x2af219058293050,0x669080e1212f08bc,0x5537058331519866,0xcc083c8454d8a031,0x4170662820bd6619,0xb301ff2114a6280c,0x505c318ac29e2820,0xbd6122b99aa33931,0x2aaaa8cd57618428,0xf0f30a6e105c4e10,0x5eb0dbcc4c24e10f,0x8537f384170c4c16,0x93859899ec27f0a6,0xc060b1984dc17a8c,0xe669b89f3c86e269,0xb4da6e269ba1ce64,0x93990ce6422c1498,0x28334e425e127921,0x4497059c8b0cdc86,0xe130980ff908be8b,0x506625f29b89ce6,0x624969b9c8a0b9b9,0xd8b082d273721b2,0x592c9719725b8c90,0x8f924924929b85d8,0x9920b84989845c21,0xe4b8dc6e92933616,0x526492eb8dd24d25,0xc6e33490dc4cde43,0x7133ddadc69b4da2,0x8a28f3080e101a20,0x3d5165149a30c29b,0x84068eb0a2030180,0xd101ea8b29b89f20,0xb45369b01a4d3743] := by decide +kernel
theorem a4 : Q 32 [0x306f6db5b837,0xad2703b06c45e227,0xdad6477837ce0ded,0x837fad25c60ee627,0x877b3c1be6278371,0x978cbd3490e91dd2,0x3ba476dba6d4dd2e,0x3d9ecc43f48ee9a6,0xdd9a6e921d23b218,0xedb643e9a6c869b1,0xda6e269b4dbcd371,0x3d6eb76db62703b5,0xa217107eb706f5b0,0xc4f5badd837a9b76,0x70eb7625c60b8e1c,0x301c30881e1e614,0xdc20b84171386d19,0xc4e1e614dc30db10,0x70dbc29b1982c660,0xb898cd660be41713,0xe4369b4dc4c16f34,0xdc4f5b687ff5badd,0xb6c4e076b43ee1ef,0xd6eb4361e7d6d36e,0xcc3bfadd6875c39f,0xb06f53ad86d883ec,0x4b8c131c380603db,0x2cf6c1bcb3d69381,0xd838fb6c1bfd690f,0x6df659b2490fa60,0xe598aea789d990fa,0x60aaf2ce1df0ef24,0x924924974976264d,0xa6924ecc92491d92,0xeb6c9b536492490e,0x76db34869b25369b,0x34469b8986bc7643,0x598eed21869c7643,0x1d90c765b1db8c33,0xfb30cb8eed71863c,0x76e31d90dc633719,0xfa643b4a6f321f4,0xc87d32190e76db29,0x90fa6532194e4653] := by decide +kernel
theorem a5 : Q 40 [0xd6eb76db,0x62703b5a2b7157eb,0x706f5b0c4f5baddb,0x536e875bb12e305c,0x70e0180f6db6d13d,0x69381db67b6cb3d6,0x8ef26f6c490db6b3,0x4864ecf06d669bc,0x4ecc768bb19ec111,0x90fa69b4d8a9c764,0x3598eed218a7c764,0x31d90c765b1db8c5,0x2fb31478eed718a1,0xc76e31d90dc63371,0x90fa643b4a6f321f,0x4c86432184c86532,0x1f4ca64329c2ca7a,0xdb76dad275a0def6,0xb760dea743adc267,0xd6e0deb496deb418,0x9eb762435e0e8700,0xc07b6b567b2cc9cb,0x30657b09bf6133eb,0x7621e103ecb3c490,0xc34e0e59e59eb498,0x990c4fe0aacb6277,0x15e2994f6c26fd6e,0x133eb762703b5b43,0xc22fce3d9e19e0eb,0xe0e3eb49d9b8c31e,0xc4f05df06ff5a4b,0x6dc625f06266312b,0x8cf0cc676da24fb4,0x376c4ed89da1b113,0xdbb310fdb13b439e,0x247b76623f8988de,0x261b89c4f5baddb6,0xd89c0ec1bd6d3b3d,0x6c2f3d6eb687b53a,0x1db123b074380603] := by decide +kernel
theorem a6 : Q 48 [0x302c8c010302c8c,0x1004106008230f1,0xb32010591802e399,0x8c282eb2090082c8,0xc010460e01a0500c,0x410e318576120d1,0x2230104531886302,0x98c5db2cf6d967ad,0x24760e385ffb33b5,0xb9921b8c5eee3d99,0xd6e64864315e21ac,0xfa616fc2bcc90d16,0x436d8ade79670ef2,0x1edadf18bbf6dadc,0x48ec1375bb6d6e21,0xb8e137664864321a,0xcf0af10c86db875c,0xc321aa69492a5659,0x12b53684da54a43b,0x4a9593ab2aa942df,0x54a1daa561dacd6a,0x6d448ec26b5368b5,0xaa52590a9d128909,0x6caa5406806a80d5,0x1a4a9a5221acb22,0x5621acc5ad2173a4,0x2df54a4886b27565,0x5221a5910c8629f4,0x4a2486db0886886a,0x958771344321f4d1,0x23b09a2486db05b1,0x4a6b6552a5344354,0xa6a94d242e754a16,0xfaa5259644ac12a6,0x94e349c63bd9ac9d,0x1da2d65538d38d52,0xb0ef669c6e3143a2,0x4761344b8e661369,0xc69c6a95876b34e3,0x718b5d123b09a25c,0x73309b1466b6552a,0x334e35466a8ce9a4,0x59f48ee91dc4e9b4,0x7613a6d4dd23be9d,0x23bd9f4c57f4da3b,0x45f4e1cf4b29ba76,0x6e3a477b3718b1c7,0x61371ccd36331d86,0xc369b1da6e26e389,0xa6e269b89d3490e9,0x1dd23b59d368ee94,0xdd2e3d9ecc57f48e,0xe91dd2cecd37490e,0x91dacc87d31d90d3,0x6431decc761b0da6,0xc763bd98ed17633d,0xa6de6e389a6e269b] := by decide +kernel
theorem a7 : Q 56 [0x145151,0x15114062fa2aa2aa,0x2aa68a48a03018d3,0xc5445018aa8aa8a2,0x926fa32f15154062,0x80d50180d2629203,0x6daa2aa038551406,0xa9a292036daa3315,0x5155018a435406aa,0xa0355d1a38ec8633,0xf1d90c76cb21acc7,0x7690c765b1db8c66,0xe3b718edc7431db2,0x43718cbdc6432184,0xc87690db643b190f,0x8643e990fa6436df,0xef64321f4ec711f,0x21b6f86f3218c9f8,0x602f218208208209,0xa0a20a3a82c82230,0x65f9820307547505,0x9d4f608269a8a223,0x49a3a82cea7b4dc4,0xc105828ea086d372,0xa3acb43041041041,0x3414414750590750,0x4106504060ea0826,0x9a8a3aa6e26082c1,0x47504369b951d65a,0x1b2cb231f66d6676,0xc8c5d9659f1f8c26,0xcbd65768bbd909b2,0xe36fab3d30c3f8ea,0x7e3a9cef6cce6733,0xb6249041cce675b9,0xd9d92882ce6593de,0x675b9974264ccd14,0x98230fd6e74999a3,0xae7185ff0cf0cddd,0xb32c8c7f3399db12,0x4820e6732ceb73a8,0xb2510460f85ff997,0x5164ccf5b9d26668,0xea0b8c2ef867866e,0xc9114462f1188c90,0x582c14180c462311,0x922b2020c17bc455,0x4d8a0390c145018a,0x880c54407acca8ce,0xb0546655515155d] := by decide +kernel
theorem a8 : Q 64 [0x924892524,0x4ac1225248944a48,0x95854922512a9242,0x5922561527512897,0x426b12c835124b40,0x1443249249249749,0x34924264924d24ba,0x132590192492eba1,0x33491dc4c9742648,0x6d364a6e93758746,0x8925659129225206,0xa44923a7591293a9,0x21512b12cac4b289,0x246de894ea253ab1,0x3e306a250d1d6151,0x44a489242250a9d0,0xa8545124924b2432,0x5b6e926c41c92473,0xecb1c39248dbc974,0x974901924319f920,0x325b6e90dd099268,0xae164314f9203218,0xe16ea4b2c886912,0xea4121cb8ec6feb2,0x1b3a493a894bd488,0x6b221e59a2733ef2,0x886927512a924221,0xa21af5275120d443,0xf606891d392cb259,0x2592473e48e5c974,0x93492667331af92c,0xb76864ccdd9d9333,0x18d3c999933364f,0x64b6dda192cba8b2,0x6660349933374974,0x2649a4ccdc629724,0x66301811dd1c7b2,0xdb6387658dfd973b,0x65e8d97331afb2e8,0x7339dccc6ef33a1b,0x2e7714f65dedb721,0x7e98a3db77b073de,0xc07f3b2492592592,0x46de48d9c9749349,0x2667331af92cbb43,0x25d4592032666e31,0x9b92c80d264ccdd7,0x1ba1324d318d5dc6,0x2872406630180ddd] := by decide +kernel
theorem a9 : Q 72 [0xdb5bb,0x6d6e649c0ec1bdad,0xccdb4ecf43addad6,0x75b99b4f64ba09a3,0xd771871f041f1213,0x76660eb878ec3a76,0xd6edb5b992703b5b,0xb6a743add9925d07,0x5ae30dfe07fe2426,0xeccc1d4d1e7b0e99,0x2432490c44582c14,0x19a432490c47d930,0x311445545908a0cd,0xdb2970dbc160b0c,0xc280d5058a03888a,0x80f599167df4587,0xda76cb3d99ccec48,0xec1070f1f66733b1,0xc1441cce6762190,0xd159ecb3c1b21ecc,0x86db21acf0ad6781,0x60bcce673399db62,0x703b32c8edf33adc,0xcbb3bd6a23afcce6,0x593de675bad75179,0x9452799cce249075,0x36e870cdd6596590,0xddb3bb75b591dbb3,0x6db3bb477f6db19f,0x6426dbd59b1c47c3,0x6f30dd4e77b66733,0xb6c4e0766591dbe6,0x75b9d45e4732eb28,0xb3de65149e673389,0x241069b743866ec9,0x1188c920b0582833,0x44511d7c46232456,0x4c0aa8a6d2711140,0x71115101a4e64598,0x8a228a2c14199586,0xb0546655515155d] := by decide +kernel
theorem a10 : Q 80 [0xc1,0xbdb60deb706f5a4e,0x760d909c82fb06f,0x33adcc8ef73b5b99,0xd6e6497182e31d86,0xf661e7c1be627991,0xd86f661dfc1be5e7,0x83719771b27b6596,0x437684edd5964f64,0x1f207b21b6516ca4,0xd9b5909ccf599ecc,0x85e1b8986e274365,0x96590dda13b75659,0x3dc6dc80ec86d945,0xb27b49b36b2136de,0xacecc3be1b8986e2,0x743ccecce6733b62,0x703b339967324272,0xfe75945c6df6b73,0x2484c99983a82307,0xd6e2499983a82e30,0xebe19e19bac9ed96,0x590dda13b7564367,0xb20b903d9459ee1c,0xe40766db42733d47,0xffb30e786e261b89,0xd0f321b1fbedb6d6,0xe2703b06ed1f7ec1,0xbcc8ec37b6d6e25c,0x609a3b0dee527877,0x8370eb986e3db659,0xeccda4e0447b5bb6,0xd6ea743b6659d99b,0x4f64ba09a3e721ac,0xf0af12eb6c1cb302,0xbd3b6db2cc9c0ed6,0xedb5b99a743b625d,0x75a4359e15e2426,0xeb6c1d4d1ef813e9] := by decide +kernel
theorem a11 : Q 88 [0x228a28f3080e101,0xa203d51661223a29,0xbf9a28b3ac3080c0,0x60346a0e03d51653,0x713e416880d26886,0xd369b01a4d374390,0xc92490c44582c141,0x9a430911e4479f64,0xd0c921888aa8b050,0x6625f305760b0cc8,0xdbea6e72280e6443,0x62c20349cc8b3efa,0x2c3ed32446231192,0xb0582830188c462,0x32456404190c4450,0x18a0314071190c14,0x5018a0382a203d55,0x19c160a8ccaaa2a2,0xabb2491188c82c16,0xa0cd1191188c462,0xb260623119051458,0x28332a8a6d271114,0x71157982bb05e5d,0xd55545e5571baeba,0xe90fdda6d759a5d9,0x5d7686ed2ed34375,0x9a686ea6dda1d2ed,0x36badba5d95d71c4,0xdd65c7137536334d,0xa4e99da6e274b2cb,0x2c86ed09dbab2c9e,0xd90d8fdd945b2936,0x6d642733d59d987f,0xc37130dc4e87b667,0x3399ccec4e076673,0x399cceb73b91dadd,0x6921326660ea0b3a,0xdcc921325b60ea08,0xc3dc61f7c2bc3375,0x96596437684edd59,0x64f6cda3ef6516ca,0x4d9b6d09ccf521be,0xcc3de1b7986e2743] := by decide +kernel
theorem a12 : Q 96 [0xdb6,0xdadc1bd69381d837,0xb6675b991d86f738,0x37b6b7324b8c1718,0xec37837cc4f0ec37,0x6388fe0df313c1b8,0xcbb8d14514798407,0x80d101ea8b28a4d,0x1e514da4d101a2ca,0x4c0693459499ee18,0x4060301a203d5165,0x3713e416882e2688,0x6d369ba1a6ef69ba,0x1c9114642278b050,0x1c1419a232231191,0x5930321828a03162,0x2283322cc8642280,0xc5018a03888a080f,0x580a2ab5440f0582,0xa332aa8a8aaec924,0x879160b050669cc9,0x2431125c98192431,0x117d160a0cc4be60,0xb05e661407391407,0x1114101eb3221b25,0x92c5e49643f90a29,0x388c85149c455853,0x693908b082e27111,0x6101a4e645990c84,0x4f921e4582c1419a,0x4324564c0c828a2c,0x1419bd860b058665,0x5516155d88c46231,0x19cc84505c445840,0x6939916649245618,0x45829b348648ac98,0x1905145828309561,0x82c161995545e557,0x4104104104d35144,0x1d410419410183a8,0x209a6a20a3a82cda,0xe26082c147504369,0xb951d65a1c91188c,0x462320b058283344,0x5190c55872606431,0x11406280c501c445,0x407acc8b321908a,0x31406280e028d41,0xc50407acc8b2a8ce,0xb0546655515155d] := by decide +kernel
theorem a13 : Q 104 [0x306f6d9,0x9ccec4e0760d923c,0x90fb3399d877910d,0xecce67624c608383,0x61b3de0d8ec37b32,0x3fe64761bdc86e27,0x86633db3399cce67,0x62703b3399cce673,0x39dc8ed6e6490993,0x33075cceb75a484c,0x96d83ae6486b3c2b,0xc337596596437684,0xedd5964f6cdb19f6,0x516ca4d9b6d09ccf,0x559d8e23e1b7986e,0x27434924ed292256,0x90ec7646f492a53,0xab0ec969254a7524,0x4a218487690ed625,0xa54a7513484d6759,0x12a1d92c0ce897ca,0x22f91dd1646f45d8,0xd176345fcd17b3d9,0xd8e8738fb1d0c6bf,0xf3233f4c57f3bb1c,0x39e77f3077fcc0bf,0xb3f9ecc8aeebaeba,0x45f769b5d6697536,0xebb43a1915dd71bb,0x4d0dd66976869ba1,0xbb4b8e9b5d6dd2ec,0xa5371c4dd65c7137,0x53633a6868b3dd33,0xb4dd0e274ed99cce,0x6733b1381d99cce6,0x733b3a8bc8e675ba,0xd24264ccc1d49675,0xb9924264ccc1d496,0xdb8c56f867866eb2,0xcb2c86ed09dbab2c,0x9ed9b5945c39d949,0xb27bb6d09ccf599e,0xcc55e1b8986e2743] := by decide +kernel
theorem a14 : Q 112 [0x1b6c1bd99b,0x49c092ff6b76d6b3,0xb3369ec9c0e0dedb,0x12e838761bdc847f,0x53a1c1b03f807f6d,0xb60d9381daddb53a,0x1d6edadcc92e8387,0x61bdce24278360eb,0x836077a512924912,0x895b04892495e912,0x4a48958544a48944,0xa489582592256153,0x69528944ba135896,0x4501a27d40152804,0x125f800800020102,0x6a4020929c004100,0x500c04606d000201,0x20808c010292ec4,0xc404609b008a0300,0xc051d460437efb01,0x14eb75bb6dadcc93,0x81d99b69d9e0dc24,0x47c1bdadd6e64974,0x134761bdcc4f528b,0xc1b8527836c371eb,0x75baddb6c4e0760d,0xeb706f33692cb768,0x6088f5bb5aceccdb,0x19f25d04d25bb8c4,0x5f825e117d4a2f43,0x891ec371db6acc36,0x1bb495e1b25386c3,0x61ba7b86ed1dbb2e,0x862324ff4c44eb30,0x93843d67b3873acc,0x92eb324381bc02f2,0x1924921888b05828,0x33486124bc90c3ec,0x16432486222aa2c1,0x419897cc14d9ea6e,0x733221bf7d161f69] := by decide +kernel
theorem a15 : Q 120 [0x1ad64f799cc,0xe6706f5b0c4f33b6,0xdb3b6da6ec1bcea2,0xf43add89256608ae,0x9b743806e83a820e,0xa08209a6a2cea092,0x9c197e6080c1d51d,0x416753d8209a6a28,0xa3a82ca6e26082e2,0x60a3a821b4da6d1d,0x65a1edaddb6b7324,0xe0760dea767a1d6e,0xb5925d04d267b8c4,0x8f827f8909bb3307,0x534a4ec3a76cce67,0x6d89c0eccda3b7cc,0xeb4374f7d4ecf43a,0xda6d45c6df330a4f,0x33ad649718263a6d,0xd0e19b8c92496496,0x4928f9251725d256,0x66924cce6635f259,0x76864bb33a1ce3c9,0x1933371943c9640,0x6932666eb8dd0984,0xcd31931dc62c7240,0x66301823dd041041,0x413414414750590,0x4460cbf304060ea0,0x8269a888d269b898,0x20b051d410da6e54,0x7596860820b25072,0x7f82c824f7049de4,0xe74456883682c82c,0x8ffcf66927c11991,0x9c146a0e08ffc9be,0x4d705919a2cc7333,0x499e6344c64c7444,0x6931988dcc63309b,0x82330438cf6db6d6,0xe649c0ed6dbb6675,0xb99a743b6675b992,0x5d070ec37b989ea5,0x178370a4f06d8643] := by decide +kernel
theorem a16 : Q 128 [0x49,0x65965965924825b3,0x2b2d96d6a54a8b2d,0x995b32b3b335a22b,0x2dad59129c601596,0xd6a2538c020b6b28,0x8544924b24b24963,0xc92c392e92b33492,0x6673390b92c93332,0x5d25d99cec901933,0x32666c9ec96db8ca,0xfe4b2034992db749,0x74261324d2666e31,0x6b92033180c15ee8,0x302c8c010080402,0x410618605900820,0xd028cc4040201cc8,0x7321c630aec241a,0x188c31c05111804,0x1a0b71186380a223,0x14c6218c0a631410,0x4164aee56f05904a,0xce096f1471441b41,0x6416412af82692dc,0x119828d41c10486e,0xc9ec164b65570591,0x9a2cc6db347ae0a2,0x631aba2234982331,0x2b96c5614f04660a,0x719ed99676297938,0x1d76b73a477c8e67,0x5b8924a3e0824f7d,0x6eb4909921b99953,0xc1d410d951ca7e2c,0xf127e0a3e04fbbb6,0xdad0d9381d967b5b,0x991d91bf73837b6b,0x7324945c12778ec3,0x7b9c484f06c1d706,0xc12e027d6b27bcce,0xb593de65db5167bd,0x6c36c4ca6f99d6ec,0x52fdad0d9381d837,0x9d45e875bb124824,0xe7a6dd0e01ba4924,0x92492edb69ae924a,0xf269b192e84c9640,0x6484c925d75d0992,0xc9a88ee264ba1324,0x369b253749bad313] := by decide +kernel
theorem a17 : Q 136 [0x5a5d,0x7b5665cfb4376a2e,0xd55da5a729bda1bb,0x5176c4ed59da8b6d,0xbcd676388f86de61,0xbbdcef5b99d6e76d,0xd0db7b2ebed6ec1b,0xcee875b8b2fb06f1,0x381db12483a9b743,0x806ee59ecb3ccbab,0x3c2b59c4cb9fb167,0xf62cbed9dc44fd96,0x78925b60e59e59e2,0x4904b64359e15e29,0xba0ea0824bf06504,0x60ea882cea0ea08,0x209a6a28b3aa20b3,0xa9ec104d35105105,0x377b04177b051043,0x69b4da32edb32cec,0x59f2703aecce659d,0x6e751791cce6732c,0x9ef5bad24264ccc1,0xd412e3eb7124963c,0x104ace2e7137e0af,0xe063bbb6ccec5972,0x703aecced6e77239,0x9d6e2491b78399d6,0xeb4909921b9996fc,0x1d410d96dcb5e2df,0x133e0abe05fba92c,0xb2cb2d92096cb259,0x643b5165965b5ab6,0x651286ce01596596,0xd6ad9944a2c38041,0x6d651225600ac0b7,0x4b66565b32b6656c,0xcad9959d65698665,0xa75964b62cfacb62,0xcbacb64825b2c93a,0xa2cb2c8944805659,0x644a24023159442a] := by decide +kernel
theorem a18 : Q 144 [0x30c0100810,0x4046008260f18020,0x981c020d028cc404,0x6051630040201024,0x808c0d34bee0d12e,0xd8a338631410588,0xc022e22624b4c531,0x8a63008006180201,0x2080020983c0041,0x2ff8041a0500c446,0x186008040920069a,0x5ef00e641a25c1b1,0x467086361410588c,0x22e226248a298c0,0x2001860080408202,0x30041303800825ff,0x180045101181b461,0x80201024808c0d34,0xbde01cc8344b8362,0x8ce120d008a0b00c,0x51118c0a2c5c44c,0x49698c298c585259,0x2cb2cb24904b2596,0x596492896ccacb24,0x8c601196d6ad9959,0x6c1b44aa4768b1b2,0xc5355acb29891450,0x20618020102080,0x8c01001180201005,0x1011860591800648,0x8c0da0dd6807320,0xd18519c241a0188c,0xe6028ea3033b14b6,0x216c614c62c269a6,0x9b8cb2da6b2c3961,0x559a697dcd94d94b,0xde6b2c3361365365,0xb4d66119c26b0df7,0x8f2f33436c3bd8cd,0xb6686c36c361e675,0xbb6db3b6e3766733,0x99cce0deb6189e67,0x5bb676dd0eb76249,0xf1824d36e8700dd0,0x4105995eec164104,0xb78a38a223c18209,0x79c16412e3826825,0x305106d0590592d9,0x77c164a71315b6cd,0x1f38288ae16888c1,0x2989dcb62b04a653] := by decide +kernel
theorem a19 : Q 152 [0xd9,0xe2506c7128c30104,0x3412258418cc668f,0x1819bc0a0b10c609,0x31cddc631993c697,0x60c7e2580b86386,0xf2d30498e62e316d,0x660c72e0c18bc4b0,0x570c70de5a62d65b,0xe58198c28ce18e18,0xc3a298c531cb29af,0xe5c4d6f2db8ca0b9,0x7969ca13c5a72334,0x3cb6e26679417539,0x7969ca1369cddcc6,0x6af97066a7941663,0xe5a663e5e261fc43,0x60b89f2d3e5a78a2,0xc16d305b4e534fca,0x69797159cb6e3282,0xe5e6531b4cd1e687,0x97132fca0b95a7cd,0x4e50998d672f4cc6,0xf282cc7c98f130be,0x21b05c4f9e9ca13b,0x79c4160b69eb75bb,0x6db1381dad33f99d,0xf5b837ada6c7ad86,0xd89eb76d4e86dd6e,0xc4b8c131c3806031,0x8800618094622582,0x4a1d1899bccce062,0x5b32f8c250496319,0x88771458c3000c5e,0x259297928746231c,0x1b18e261718e0d92,0xe32e4b8cbcc79698,0xa4960b18cc79698a,0x714592e32e4b8cbe,0xd8cafb2cf5bb1381,0xd8c9fb2cf5bb14f0,0xcf6313e24572305e,0x65b6de59e0d92db1,0x5dce466472db6d66,0x2bc5329800b60618,0xc416c4b04943a0c,0x7e018dc60018bc4b,0x4b11d61d18b66271,0x816c194b877c943a,0x5b9d82d82de5982d,0xe598c72ce970efa5,0xc3be16c572314c05,0xd2f8725e746292dc,0xee970efa5c3be594,0xb72e32e2b396d61c,0xbcaae519987e5c65,0xc4c2f2dac397994b,0x7296d672acd8633e,0x4b7cbcf10db0ef6c,0x3e9e21b0db0d87f3] := by decide +kernel
theorem a20 : Q 160 [0x1249,0x2492c9369c3c9749,0x5924b3338cf92cb,0x8cdfe4bb33a19bbc,0x905933325925975c,0x6e93e334c6e336f9,0x21b05cce26e36992,0xb3182e66eccf33b,0x6cce6762703b32cc,0x67f6b73a4ccd1859,0x399ccec492093adc,0x1b75164b6d14992c,0xb8da7b9c0b751c1d,0x24b2c92751292a93,0x8dc66ff4b38ed591,0x2e34e34aa71acb24,0x9d44a4e30938d64e,0x3d6a2706d571b0d3,0x8d12dc62a71b8da6,0x895416298d571a71,0x9249249249bdc974,0x905924cce666ef24,0x925971920b24925d,0x25d2566692e336b9,0x20b99c4dc6d32416,0x6305bb333738ec86,0x3b218ec8768eed21,0x8ef863b719b7c76e,0x371b8ed71b2e336b,0xb8d86e32190c8769,0xd92190fa6c32190,0xfa6436df0ef63321,0xf4ec711f21b6d877,0xb1986d8643e98965,0x61a5b40960961b,0xcbcc1225025c4d3e,0x30c40a24a0994260,0xd8e251b1598d2da3,0x112c158961bcb4c1,0x3284c6180921a091,0x28c280e43250e8b0,0x8b080252d8c316d6,0x6016e02dc34c7107,0x48367806c712834,0xb8c00a21ac12316c,0xcae302d890570d04,0x96db6316d660b72e,0x8c16c4b0170570de,0x7460865ba3f82d8c,0x294e0ae16c3a28ac,0x515edb6c48edf60c,0xae509e35becb3d6e,0xc0bdcecb3cb3d892,0x183b2cf06c96d90d,0xe7284ede5678160b] := by decide +kernel
theorem a21 : Q 168 [0x51453b78a0314ec,0xe280cebe2aa2aa48,0xb951450180d5618a,0xaa6c554669b898b9,0x51466ab0c519aa9b,0x1406a929b098a480,0xe66aa6c519aac314,0x66aa6c501aa4a6c2,0x62920399aa9b14c6,0x33e5aa33155198b9,0x515519aaeaaeba03,0x19d5c0674f01a6c,0x69b0980d94d80d8,0x673701a6fe6034dc,0x4fe672701b29b01c,0x4d86334d80d36130,0x1ccd3633e5a6e260,0xb4dc4c161b4d8cd3,0x7134dd0d3743a1aa,0x7475555497efa73f,0x5407eabe92aef555,0x586c339babe80c17,0xeabeb0d5deaac3f5,0x5f586a94fd57d255,0x77d549719725fac3,0x25e0586c96e357d4,0xdaa0bf5869b89ab8,0x16cfa9b5467eb0fd,0x71fae37180c06530,0x19cbc069b01a6c26,0x365360319c4e267,0x2701b0c069b01c4d,0x36036194d36034d8,0x4c06db4d94d37130,0x5a6e260b0da6c669,0xb89a6d3743a1aaaa,0xa71f5696afa71754,0x7eabe92aef55558,0x6afaafac35407eab,0xeb0d5deab4b2994f,0xd57d25521faab0e9,0x70ef57d61d2f52d5,0xf536a82fd2536135,0x4860b6dfa9b5417e,0xb0fda7da69449292,0xcb244a4282d2252c,0x4b2b2383a44a1512,0x8944ac4b2b136a75,0x129d4483512b2c92,0x58246e75852406a1,0x42c14944edb6c492,0xc83a9399d99ccece,0xe4766733b12483b5,0xb836484c96d83a92,0xc90de7b9c0b75249,0x65912ea44b48e1e9,0x65924ea251bdd12d,0x2cb249d44a443091,0xd6443d6a2706c96,0x43e1a21a2592d10d,0x120d2598c9643443] := by decide +kernel
theorem a22 : Q 176 [0x5145345,0x345818beaaaba292,0xa8aa8ac51466333c,0xf8a68a3315515519,0x8a4aa2aa2fbc314d,0x5466c33cb8a49aca,0xb08a3354555d1495,0x4065b54519aa33f7,0xd718a5b54a6298c9,0x598a5b21aa335400,0x69a78f0683400300,0x60808068341a0006,0x825510120d2d9e1c,0x1a0d96d18d655618,0xa33128068c6b3051,0x9c36154b621232a5,0x31491b2aaa4b2cb2,0xcb2c92412d96ccac,0xb63bfa43b5165b32,0xb66565912a100acb,0x6656d6acb2254201,0x5b59d6569866b29,0x96145db6cceb7627,0x3b32b38cfe6706d,0x66777c3ba9ee706f,0x3369ef5bb1308263,0x1d86d167bc1be437,0x131d86f721bc1b05,0x82f06f6db6c4e076,0xd9dfceefb2cf323,0xbd0e675bb6261070,0xec37b90dc4c77a1c,0x1b0582c50180c517,0xd1406a8aa922e01b,0x2aa6c514062aa747,0x155155018b951406,0x29d9c501aa73f140,0x6aa6c501aa4a6c26,0x2e01b2aa6c501aa2,0xaa2aa48a4aa2aa03,0x155018b9515501aa,0xeaaeba28a280c074,0xb14a6a8aa922e01b,0x2aa6c514ede28a76,0x71406a8aa8aa94c5,0xca8aa9c7c554501a,0xa48a480db6a8a535,0x4e2f4b81aa9b1406,0xa929b098a2b01c2d,0x54d8a5354a62aa53,0x172a2aa5355d55d7,0x7df697efa03e192f,0xd2593ee25fa75f3a,0x7fa4bf49673ff406,0x4bf49672ff712fda,0x5fb4b38bd2ca64bf,0x4964fa4325d2c97c,0x32592f864bc4b259,0x2d364b0592c94d84,0xc97816c92d364b19,0x92f864b2192c8643] := by decide +kernel
theorem a23 : Q 184 [0x155555,0x497efb4aaefaafb0,0xaa6fb19755561b0c,0xf9eafaafac355d54,0xd61faafaafb4aaef,0xaafb0aa33f55f586,0x4bf5864bc496e357,0x9f536a8cdd99fac3,0x4dc4d535d99abc8e,0xfd61fbec3eb0c1a0,0xd0000061a0808069,0xa7c7068c41a0d95f,0x631acc841a0d0003,0x4654d61c06803026,0xb02b28848ca80c5,0x246caab249248622,0x2c16182c30d90c92,0x4311f64361924311,0x155160b0c37de60a,0xec345861bea6d505,0xc35186a2cfbe8b0f,0xac3069a7bf068340,0xc3410100d35f6,0xd06e27b70683652,0xf78c6b2a9ac33d78,0x341a69e9c0940346,0x359541b0d8401813,0x580956510919501,0x8a48d95540128004,0xa0d186820204a001,0x28344a37a20069a3,0xc6ace2b04b4b2d8,0x848c34b68d2ace42,0xa8ce4231ab3f586a,0xba36f7d004a00186,0x128360868128004a,0x30941be880006836,0xc560f4b621209f58,0x6aba09d21540633b,0xd874d59fbeedaddb,0x6b7324e076b76dad,0xccd3a1db12e8268e,0xd678578909ba1365,0x9ecd59acd374c924,0x909848b05861a2a3,0x2432490c27d82c30,0xd1649098eaa032d8,0xb3d61c161988aec0,0x7d4daae8b0ba1386,0xbadb8093efa2c325] := by decide +kernel
theorem a24 : Q 192 [0x6db6c4,0xba09baddb6b7334e,0x876dadcc92e83886,0xb3dce2426eb6cd0d,0x86d874800d068341,0xa00c3410100d344a,0x1b29f9c65586203,0x44a0d1a5b4635990,0x8a33908344a251a5,0xb4126cce4228ce42,0x93796a8cc424654,0x662923655534d34d,0xc6596d35961cb09a,0xcd9500e6ca7ef3ff,0x9f7cd65867cf3613,0x4f4f2cb2da6cce11,0x9c26f2d8661fc798,0x99a1b61c4c673334,0x361b61b0c1a0d000,0x61a0808128341b,0x2a03c635955860d9,0x8341a6800d19510,0x30d05815944246,0x5406292365551280,0x1283461a080812,0xca80700d344a34a1,0xbf44128025068c34,0x56025e2212309652,0xf78d286fd618c642,0x31a1bf586ab8c6de,0xfa25000025068941,0xb049409653ff8001,0xb2a8fd1000250689,0x41b1583dc44243be,0xb0d519874df586a8,0xcc3a686fdf4d3fb9,0xa69b8cb2da6b2c39,0x6134d3f79f9cfbe6,0xca6b0cd84d94d96d,0x359846709ac330be,0x3cc4cd61c4c66db3,0x4361b61b0c1a0d00,0x61a0808069a7d,0x7068941aab0c1b21,0x6834094036551aa,0x2034018130581594,0x4246540629236555] := by decide +kernel
theorem a25 : Q 200 [0xd06,0x800d00c10d04834d,0x4138344a01b2a05c,0x2ab0c434126d75c,0x1a0d001a0182c341,0x225c766ab0c519ab,0x889892d304aa0b17,0x904828b5466a8cc1,0xa000683400680608,0x68069a82702500d0,0x9a23541b2104834,0x1a00340305804a25,0xc6860d94bde01344,0x6ab0c519824d5711,0x904aa0b1790482a,0xaa0d068000030d04,0x4034d40f8344a0d,0x55860d86c20d0003,0x46544341a00c0982,0xc04ab28848ca80c5,0x246caaa0d000341a,0x34030434120d35,0x2e01a0d01510d04,0x8341a00340305868,0x244a25c766ab0c51,0x9ab889892d304aa0,0xb17904828b5466a8,0xcc00680683401868,0x20201a01a0d001a3,0x2a2012818026b305,0x19c84122512e3431,0xa5b4026aae422c23,0x3bd824d54b621232,0xa531491b2aa800d0,0x30c0034030434120,0xd00d18006805510d,0x48c0d020b0d0489,0x4655362baa96c42d,0x826222a3c88c120c,0xed505aa03069a001,0x28c31acc10184d60,0x1a04a01b29fdc654,0x4068341a25128d2d,0xa31acc844b210680,0x30d0581594424654,0x629236555001a68,0x5b18635982030ca,0xc0340341a0034654,0x4025034b68d0581c,0x68944a34b6804d5,0x5c84519c841aa96c,0x424654a629236555] := by decide +kernel
theorem a26 : Q 208 [0x104143,0x3820a17c164d04a6,0xa26b05904105905,0x576bb5a3ca3a83e3,0x590593505e0a3cb,0x4d1d4164d3c7dafc,0x653a98adb65391da,0xcc7230686539194e,0x1600040201030040,0x820230040201050a,0xe0106814a6202302,0xc804111804020b20,0x105906806232180a,0x223181e580460590,0x6892180a3a8c0d18,0x519c245318863185,0x318a88001050ce01,0x81802041011802,0x104020a13c020d0,0x282c404607960105,0x9083f008a0b90804,0x20ea0d124301475,0x181a30a33848a631,0xc630a6315100800,0x8285f008040c0102,0x80020a15c020105,0x9e01a0500c44600,0x82c8c0b2106e0114,0x1721008c0b20d124,0x301441a30a53848c,0x8a63100a28c3003,0x2c8c01004106008,0x2c80414238c1c630,0xae82602880460080,0x5101008718c2bb0,0x90689118082298c4,0x31814c62ed99d99c,0xcec4e0766766733b,0x3b91dadc4930b075,0x59d6e0d921326d6,0x59ec165929c8f0af,0x14dd0016c0c31001,0x6c4b04940ec20fc0,0x41b871804034024b,0x11d60660b6300083,0x4032970b61d0696c,0xf0e3034b768c706c,0x970ef2590c965b05,0xc8c42d8a41b4960b,0x25f30b7cbec520ce,0xc970ef25c0c0069a,0x82f030340068821a,0x906806834006854,0x434120d36d001545,0x128c2500e59aac31,0x4874b2d885b04c17,0x986a3a825519aa33] := by decide +kernel
theorem a27 : Q 216 [0x4a4820914904,0x949e88228898892,0x5a88908862080590,0x5444060a888092fd,0x92500872190c0603,0x2190984fb0582a30,0x19098d17f2190f28,0xb784c33314672114,0x1721161059ae030c,0xae42088e4321e513,0xf090591467011417,0x2116144470186570,0x94510f09160a6c15,0x180c32b146721140,0x72527c6298e0b0cb,0x58b0c336f1518611,0x5bce1e5b70b2f870,0x82e105c2e11198d1,0x7f0f28c786663384,0x17082cd70cac5723,0x85a1fe1658cf929e,0x8e105bcc56ab79c6,0xfc6679fe5e60bbdf,0x2fb6dc31ca723e41,0x6f3319ac16f379cd,0xbc170b92030190c8,0x4c27d82c15180c86,0x145fc0643ca2be12,0x28ce0a0b82c30186,0x5721e514f09059f5,0x12f0116144470186,0x5709450ef11160a6,0xc15196b879628ce4,0x2280e4a4f8c531c1,0x6196b161866de2a3,0x2190180c8642613e,0xc160b2430a2de032,0x131a2be0a3382c84,0x505c0643ca27e120,0xb3ea23e022a32184,0xa2877848b0584d16,0x4228ce10c501c949,0x59c04914c70582c2,0x2c308ade70f2cc2c,0xf0e105c20b84c68a,0x787944fc2c8ce105,0xc20b8456cc2db198,0xaca7082c56ab199e,0x5f90d82ef7cbed96,0x7b8556db29bcf905,0x98c16f305c2fdf69,0x7c3f49643f4764bf,0x612596fd9497e92e,0x7e82e52e897f496,0x88ff5c64bf49633f,0x4125fa4b75fa33a5,0xc3be0686ff4874ba,0x5c34b36962ba5f0f,0xd25f0e9653e1d4c9,0x7c325f2437992c67,0xc33cb92f121acc97,0xc325f0c87d325f0c,0x97c92f860b7992e0,0x64be182df64be497,0xc3e5f64b8198e62e,0x4be1f0e6de4b8192,0x492c924b6c98192e,0x926924a21d2687f2,0x4943b92e92e92032,0x60686f24069325d1,0x5ba1325562b55b6c,0xa72324066301aadd] := by decide +kernel
theorem a28 : Q 224 [0x6181a0006882,0x1a09068c0d000342,0xa21a09128c3004d5,0x9aac315d00d04004,0xd11c179049b3ba59,0x6c42d8260b0c351d,0x412a8cd505edaddb,0x6b71381daddb6b75,0x3a1db06d9d99b4f6,0x4bacb3596b387798,0x9f0af12ebcc1d4d0,0x9b0e900020600804,0x204101180200201,0x8040144046008c,0x1008124046069b6,0x834614173905b008,0xa0b9c8a5b10b630b,0xc8bc804020100803,0xc0410118020a3bc,0x201051ce3036834,0x2294c4b0144d630,0x2c804111804020a3,0x3c606d0689450580,0x602888c605918600,0x8920230346146709,0x165125185318a882,0x82082c836e3294e,0x547504360a3bc105,0x1ee0da6ca5395135,0x821305905935560a,0x22b47505935f7886,0xca75315b6ca6fbc7,0x97d828b29c8ca70b,0x2010061808202,0x30041477804020a3,0x7c60681416202302,0xc804146b8c0b2282,0xb1180602888c605,0x9180201124046068,0xc28ce122ca24a30a,0x6315100800804018,0x602080020a39c020,0x1051be01a0512c44,0x600828cf18164504,0x162300c440230c01,0x64801a30a53848d,0x85944028a0820820,0xb20b38ca53951d41,0x51ae0828cf05934,0x129828820b20b26a,0xac14456882c9afbc,0x43653bd8adb60b2c,0x94df78f20a2ca653] := by decide +kernel
theorem a29 : Q 232 [0x1965965661b09b2,0xf5d5948fb3686e77,0x3349eb6b33b6da4d,0x98cff4e26eb379ac,0xef73bdb3399db624,0x9041ccb291fcceb7,0x3a8b251059c917cc,0xba8bcca2cebb3a4a,0x20eae3c1e8700ddd,0xb6db5b99247609b9,0x22fb6d6e6486e385,0xc7b33adcc90c870e,0x5990d67b979e21a2,0xf2ce1d706d864300,0x618db402d8009b04,0x361518241a01a300,0xd0a886824636d06,0x80082002688e0b0d,0x49b47f128c0dd68,0xca9c7c576965b10b,0x60982f30d04833b5,0x4d6a80c00061802d,0xc10d048340346001,0xa01544341231b68c,0x4161a0934262518,0x1bad009a2354e2e2,0xbb4b2d885b04c445,0xe61a8ea090521ea9,0xad501800d030c003,0x4030434120d3520e,0x3094034026aac310,0xd049a1318db41a04,0xa083402688e0b0d0,0x49bcb128c0dd6807,0x8d5618aeca5cc7e,0x23ac131117986a3a,0x824198baa3354060,0xd00d030c00340304,0xd3520e04a01b2a,0x3fc02a836420918d,0xb4600830580d128c,0xdd680732ab0c574,0x13a52e637104445e,0x62201555001a0618,0x68060868241a01,0xa6a3fc601510d049,0xa1318db4600182c3,0x412684c4a30375a0,0x13446ab0c57652e6,0x2f11d609888bcc35,0x1d4120f2d519aa03] := by decide +kernel
theorem a30 : Q 240 [0x36,0xd9967649b9381d76,0x676676cee476ccb2,0x7bd6e2498583a821,0xbd6e249b5967b059,0x64a6657c2bc53752,0x592cb2d920964b2c,0x92cb2512c96d6ac9,0x40c021d5965b5ab6,0x6512a91da2c3b965,0x1225600ad4b4b665,0x65b32b2d995b5ab3,0xacad30ae46b2c96c,0x9374b2cb6482592c,0xb24944b248900825,0x65912b1368272ca2,0x156d99d99ccec4e0,0x766732ceb73b53c8,0xe67339964f7adc49,0x292f0750437adc1b,0x24264dacb3d82cb2,0x33327e19e19bbb66,0x766733b1381d99d9,0x9cee476b7124a1dc,0x1d41d6e0d921326d,0x659ec10d8c3c86b3,0xc2bc3376488c88c4,0x64160b0506688c88,0xc464564c0c860a28,0xc501c0450407ac0,0x6433914062c20b49,0xc05180a2caa3382c,0x151995545455776d,0x6edb5b99a703b5bb,0x6d6e649d0ed9564b,0x2dd04466accc6927,0xc2bc484ddb99ab35,0x98ae9cce673399db,0x6249041ccb291fcc,0xeb732ecec999a293,0x75ccb27bcceb75a,0xea2c9651d4167674,0x94732e3c1e8700dd] := by decide +kernel
theorem a31 : Q 248 [0x88c1041059059,0xc654654750590446,0x9774af82088c164d,0x4160a2230590590,0x6666828c28ea0cac,0xd4c7e21b05c4f999,0x82da78f2d305160b,0x6982f060820820b2,0xb38ca8ca8ea0b20,0x88da69570411182c,0x9a082c111a223059,0x590593414614750,0x5934f5f886c1713e,0x6660b69e3cb4c145,0x82da60bc18040040,0x201030c041011802,0x104020a61c0297f,0x4bb814105b4c0c0b,0x2010590680623218,0xa3a8c0f2c60083a,0x834490c051d46068,0xc28ce12298c4318c,0x298c544111820820,0xb20b38ca8ca8ea0b,0x2088d5696fc44696,0x74af820b11d4d2ae,0x82c83a9b2a30a3a,0x83cb34f4f886c171,0x3e6660b69e3cb4c1,0x4582da60bc1804d4,0xa78006180068821a,0x90682ab00d3528e,0xd00aa68181a0034,0x4161a09128073225,0xe0daac315c64bc,0x44c4911825518c35,0x1d412a8cd5198001,0x30c010081040460,0x8293f180201041a,0x5298808c0da3004,0x164020104460d122,0x301475181a30a338,0x4834631192f2a318,0x1645318863185318,0xb08040040c300402,0x410004149f80080,0x41118340a01888c3,0x41641a24462230,0x7320104460d1852,0x9c246c0d18c464bc,0xa8c6045318805140,0x81860080408202,0x3004004600814404,0x618020b20d122301,0x475181a30a338483,0x4631192f2a3181e5,0x8a5b10b630a63161] := by decide +kernel
theorem a32 : Q 256 [0x186025188960928,0x74620625b4cb8c00,0x20d0092f11310ee2,0x8b1838c0068067b2,0x5033188c706c1b8b,0xec638364b8cb92dc,0x64bc46331e5a6292,0x5e20b7d8c663cb4c,0x520a2c9719725b0c,0x111820820838ca8c,0xa882088d34e99f07,0x14cb828c2c104136,0x546144137105c4f9,0x596416d3c790416,0xb45145115f203e4,0x6880e168a28c288,0xc160344070b4611,0x5c0ca68ebaa22349,0x9ee07531594d101c,0x2d181c0c0703a982,0x82082c82ce32a32,0xa3a82c8223041118,0x2c9a94f04160a223,0x590590593414614,0x7505934f7f886c17,0x13e6660b69e3cb4c,0x14582da60bc18001,0x8040230c041011,0x8020100804023004,0xa20230c0b201075,0x6806232180a3a8c,0xb2302c8041641a0,0x188c86028ea303cb,0x68c28ce12296c42,0xd8c298c544104104,0x1641671951951d41,0x6411182088c164d5,0x5820b0511182c82c,0x83a9a0a30a3a83cb,0x35f7886c1713e666,0xb7de3cbec14582d,0xa60bc18223041041,0x6416719519510411,0x1a61d2de09a94704,0x16088d18582c82c8,0x2c9a0a30a209a5ef,0xc4360b89f2db0596,0x416d3c7904160b18,0x8006186225188960,0x928746297f4b3818,0x8c0d00834024b131,0xe8c1c60d0083403,0x3d9281983713db8c,0x706c1b897bc63836,0x4b8cb92dc64bc416,0xd318cc79698a41b4,0x97882da63198f2fb,0x14828b25c65c96c3] := by decide +kernel
theorem a33 : Q 264 [0x20100804618082,0x230040201008046,0x81440461816460,0x5660d00c46430147,0x5181646059181598,0x344b1190c051d460,0x59068c28ce12296c,0x42d8c298c5441041,0x41641671951951d,0x416411182088c164,0xd55820b0511182c8,0x2c82b33654614750,0x5b66bef10d82e27c,0xccc16fbc797d828b,0x5b4c17830410410,0x59059c6546547504,0x11182088c164d558,0x20b0510590590593,0x4146144135f7886c,0x177be5b60b2c82df,0x78f20a2c160b4924,0x9244a24522a29d75,0x37e93a9d49675549,0xd4ea492251212a50,0xed5289766689a426,0x897591517502d205,0xaca82d2a0b555455,0x5a42ab07aa92c96,0x9b725a54504b25aa,0x92a2cf7d54969554,0x8a8764b25a37b92c,0x9672f0b12592c12f,0xd5458aa20507d540,0x7e8a632592cd7e92,0xe63e92e66e9c7059,0x4d37e0b45a6dc170,0x305c0c1703a982d2,0x6334d782e26c319c,0xc16238182d17f03,0xa98cf96c33e794ea,0x703f994e4743377c,0xea7f339394e8703,0xa994e075329c0ea6,0x3335c0ea75335c0e,0x2703a9c0e275399b,0x8001008040230c04,0x1011802010080402,0xa69c6005058808c,0xb2302c824199834,0x4b1190c051d46059,0x18164120ccc1a018,0x8c86028ea302b306,0x8c28ce12298c4318,0xc298c54410410416,0x41671951951d4164,0x11182088d5699f05,0x934105d4c144460b,0x2233d82c83333654,0x61475065669f1f10,0xd82e27cccc16d3c7,0x969828b05b4c1783] := by decide +kernel
theorem a34 : Q 272 [0x1a0d0,0x68186000821a0918,0xdb4636d128344a01,0x364228ce1b0a8c12,0x684c605906800820,0x26aae0b0d0483cb,0x128971dfc1b29f9c,0x655862b8e52e66f1,0x1d64bac12a82c434,0x120cddd519aa3334,0xd353ee686cb78ca6,0xc3bf184d66a2cdb4,0xd4f7cb888e5351df,0x8ce1519bcb9500e,0x5b91acceef2a05d3,0xae7df3566c339b8c,0xcdff0ef33396c56e,0xba9bacdb1b0ea65b,0x85d66d8d39f37761,0xbad8733706834018,0x6001a01820069a9e,0x706804d558631908,0x24d458c3000d00c1,0x60128975a0d94bde,0x1ccaac315d04e25,0xe221215058c62209,0x516aaa00341a010,0x34410d048341a0,0x1000344161a09128,0x4b6ab12804d55aa,0xc3146600208009a2,0x3545049a8ba596c4,0x2d92ab04aa0b70d4,0x556095466a8ccd34,0xd64d2de32a77cd87,0x7e309a6b26ca6ca8,0xff36119c26ca5b55,0xb329aabb4f6c3199,0xa8b0dc3bccbe5b15,0xc2cd6196e470c2cd,0xb1b0d86250000250,0x68c341009654eb80,0x6cbe8825004a0d18,0x68ac04bc44247ac3,0x18c8463437eb0d57,0x46defbb6d99ccec4,0xe0760deccaccf799,0xd877910de0de66d3,0xde676261041c1bc1,0xb1da2f06d10da4c7,0x61bdc86f02c16010,0xc3004020410118,0x20a73c004600804,0x144046180201008,0x124046069a5ef068,0x9706c519c3180711,0x18045041623008b8,0x89892d3185318a63] := by decide +kernel
theorem a35 : Q 280 [0x1b6673399ccec4,0xe076673399ccecee,0x4733adcc92132666,0xea0a11f5bad2426,0x4ccc1d4165c667fc,0x33c3375965964376,0x84edd5964f6cdaca,0x2d949b27bb6d09cc,0xf5423ecccee1b898,0x6e2743db6db5b992,0x703b06f6cceb7323,0xbd0e0dedadcc92e3,0x5c63b0dee627876,0x8bc1b8527836c371,0xa28a28f3080e101a,0x203d5165149a30a2,0x9b4516758510180c,0x6880f54594dc4f9,0x5a20349a21b4da6,0xc06934dd0c018634,0x360620026c10d84d,0x6090681816460250,0x4004d11c10d04828,0xb18600082c341225,0x12e0d83653fb8ca9,0xd1c538392f113125,0xd60954434120a2d5,0x35ab337592492cb2,0x42904ad93ee96cca,0xcb64a2cb2c92cb24,0x12cb60dadad5b328,0x94e8272ca625d690,0x2d688acaaa00030c,0x630434120d00d35,0x3be300a886824d09,0x8c3000d00c161a09,0x128c0dd680706d53,0x9f8ae92f113104c4,0x4630d47504828b54,0xd6a80c1a0d006180,0x68060868241a6a7,0x9c6343601355618c,0x61b0bac126a2c606,0x8128340305868244,0xa25c1b06ca7ef00e,0xdaac315c64bc44c,0x49698255058c61a8,0x88c120a2d519aa33] := by decide +kernel
theorem a36 : Q 288 [0x2a8704460a9fc,0x104153ba9bd115a2,0x82a1f059119a907,0x51be8d4cc68af46,0x160a13c105911c67,0xcd47f98d131a99d1,0x8583cb34fce6319c,0x4cc60b2c8ccd1e63,0x19823319a97c46ab,0x11a95d49f53523c2,0xc46a1f11a47d47ea,0x37a9a8be16a27e5a,0x85cfbf23a99c9e46,0x233d9eea668791d4,0xcc1f53a98040040c,0x3004020410004150,0xf806814031118020,0xb20d12231100d185,0x19c246c0d18c464b,0xca8c60796298c402,0x8a0d000341a00340,0x30400d3542e04a15,0x6c84120d06800d0,0xc16012e34355862,0x8cc126ab88848541,0x62f2090516aaa000,0x40201008c3010404,0x60080402010082a0,0xf180144046059181,0x64020b20d00c4643,0x147518198b8c0b2,0x107506896232180,0xa3a8c0b20d18519c,0x245318863185318a,0x882082082c82ce32,0xa32a3a82c8223041,0x11aad40e0b26820b,0x511182c88cf60b2,0xea6ca8c28ea0cc5,0xcd40fe21b05c4f99,0x982da78f2d305160,0xb6982f0600030c00,0x34030434120d00d3,0x53fe300083402a88,0x6824d458c1c60034,0x305868244a25c1b,0x6cafb00e0daac31,0x5c64bc44c4969825,0x5058c61a888c120a,0x2d519aa330446082,0x820e32a32a20822,0x3507a81c1353fe08,0x2c111a223858209a,0xa30a209b882f905,0x96416d3c7904160b] := by decide +kernel
theorem a37 : Q 296 [0x82082c88,0xf19552e8ca8c2c10,0x54fe0820b2233d9a,0x9df9519553e8c2c1,0x64104d05185104d3,0xfbe20be41659059a,0x7f1e410582c02002,0x8c302c80a8f8222,0x20aa1c004153f8,0x41a0500c4461816,0x4606892180118164,0x20ea0d12c464311,0x834614a7091b0a,0x697100a2edb6c492,0xea0e676673b91d9,0x9ccec4920ed6e0d9,0x21325b60b2c90d67,0xb9c0b74620018612,0xe30403153ba95c02,0xd80696d3be01258c,0x60ac3a30c0034033,0xd806230375a01cc9,0x2ce5e4b2187712f1,0x1044463110092c96,0x2504460112822300,0x8941118d2da2ca0b,0x118964bcb4c02259,0x552e02a3c0c30971,0x82012a9bd49e0620,0x512ce41230c04900,0x94614070904ef651,0xa2894111804020,0x11282231a5b46225,0x9c8044a00048c00b,0x29b009456a470310,0x2896720918120490,0x94614070904e165,0x100a280402010080,0x40230c0410004111,0x8340228cc0311181,0x646059181641a018,0x8c86220118164605,0x9068962321888c0f,0x2c1a30a33848d853,0x1880514111822304,0x1059059c65465441,0x353ce088c1753044,0x68c2c164467b0590,0x59365461441e59a7,0xefc4360b89f33305,0x96416d3c7904160b] := by decide +kernel
theorem a38 : Q 304 [0x1a0618006,0x8060868241a6a8fc,0x6128558621a09342,0x631b68344a0c161a,0x9379625181bad00,0x9a2355862bb29735,0x388eb04c445e61a8,0xea090796a8cd5018,0x1008030c0410d0,0x480654778044b8a8,0xdc612e223028cc49,0x413284c4a0ab3c60,0x6d16505b4c032544,0x4609059181a25064,0x868b5894614671c6,0x2ca24a1d14c6298e,0x480c064321309f60,0xb0d15180c86145fc,0x643ca8be1228ce0,0xb082c470586030ca,0xe43cab1e120b3eaa,0xfe022c2888e030ca,0xe128aade222c1613,0x45465ae1e58a3390,0x8a039293e314c705,0x865ac58619b78a88,0x10555e01008008,0x408202300402088,0xc020a89c020d028c,0xc40460796010590a,0xa7008a0b90804020,0xea0d12430144460d,0x6314670c6298c43,0x18c298c531820820,0x82c82ce32a32a208,0x2236982088c164d0,0x4160a20b20b20b26,0x828c2882c9a80fc4,0x360b89f2db059641,0x6d3c7904160b0001,0x86001a01821a0906,0x9a01a300083402a8,0x868246180041a018,0x2c34122512e0d836,0x540780706d5618a4,0x325e22624b4c12a8,0x2c630d4446090516,0xa8cd519804020100,0x100800410118020a,0x4fc02088c0201041,0xa0188ce6028aac60,0x662e010082230010,0x4460d12730145563,0x3418c519c318340,0xa0b8302c8a6310c6,0x30a6314c60820aac,0x11182096f1471455,0x6086c150f8223041,0x119b8a3ca2ab0796,0x6a09cb72329d4c57,0x233502e5b29d4c56,0x86c467b29c8cb62,0xb91826b29c8ca723] := by decide +kernel
theorem a39 : Q 312 [0x4118605901,0x5bf04051d460082a,0x5f181a054e38808c,0xb2302c8041a2486,0x2303cb18164020e,0xa0d12c46630a8e02,0x8ea302ae7068c29d,0x5e1229afc4758c29,0xac5476db62490750,0x59cce6727df3a9bf,0xc8e673399d892410,0x75b836484c99982c,0xb20b35bee5d78160,0xb00018612e304943,0xa312da95c605b00d,0x92d36e2621dc51,0x630940068067b251,0xcb188c0dd680706c,0x9674f259c3c97889,0x88a6223192a3a8a4,0x14592cd64b99b894,0x1118044a088c0225,0x44634b68b282c46,0x2592f2d30482c894,0x56f818612e30434,0x1225c549e30c40a0,0xb12504ca13181a04,0x90d1cb128c280e13,0xeca24a1d16115112,0x8223008040225044,0x634b68c44b25e5a6,0x9059000048c00b2,0x9b250489715238c3,0x10282c49413284c6,0x88121b0d05b128c,0x280e122ca24a1d16,0x1151000206180201,0x20808c010543e30,0x340a33101181b402,0xb20d12230147518,0x1a30a33848346311,0x92f2a3181e58a631,0xc630a63161db33b,0x3399d89c0ed6e753,0x5f91cceb7124aadc,0x1d410deb706c9099,0x36b2cf6086cabe33,0x357e19e19ba0820b,0x20b208329a8a2882,0xc82cea91f059353d,0xe080e260a3a83a9a,0xad706d01a2c1651d,0x7534d45147507501,0xe0e58706080f0603] := by decide +kernel
theorem a40 : Q 320 [0x4118605,0x90161f04051d4600,0x80410082a87181a0,0x5058808c0b201008,0x22318164020ea0d1,0x2c464301475181a3,0xf8c0b20106892180,0x8c0f2c1a30a76f84,0x8a6cf11d630a6b15,0x1000046181640583,0xc10147518020020a,0x9fc6068144046059,0x181646068921808c,0xb2302c8041d41a2,0x588cc6151c051d46,0x562e0d1853b3c24,0x536388eb185358a8,0x80024004000a7740,0x25841d43218000d,0x19e892a0ea1809,0x4000d0019e892a04,0x3082c163afa01402,0x28635aa00200040,0x40040040050c050,0x408634300161e005,0x838480080014de80,0xa10250c8602410d4,0x943006812086a03,0xb085402900186008,0x40201020830c0b2,0x3004106814662020,0x100e6403990e3185,0x74680820d00c4623,0x1475008341b1188,0xc051d402298c4318,0x14c6282082c82c82,0xca6a28a20b20b3a,0xc67c1641d4134101,0x828ea0ea0eac9ec1,0x64d57f83680d160b,0x28eba9a0a28a3a83,0xa80f072c38304078,0x301c90180c864261,0x3ec161a2a30190c2,0xf380c864879533c2,0x4582c20b82c30186,0x572104472190f2f3,0x8482cfaaf7808b0a,0x22380c2ab84a292f,0x848b0584d82a3018,0x65628ce42280e4a4,0xf8c531c16196b161,0x866de2a200041577,0x8040200201020808,0xc010080400402010,0x28808c0104460100,0x82c82d804505c840,0x20107506892180a2,0x23181a0b628ce18c,0x52d885b185318a63] := by decide +kernel
theorem a41 : Q 328 [0x5a7,0xcb8ad1e5c6505c3c,0xca5b59bca5b2d94c,0xb7c96f17dca0bbdc,0xbca8e515e3ce3637,0x5a0eb72ff91e4e46,0x197a99ce466b0012,0x90b3f000b2005b2,0xdacdc120b6052989,0x805b048a530482d,0x814a621a208086eb,0xfd98e3ee63c998eb,0x6630c78cce66335a,0x492c924ea24243b4,0x8769523b597a2452,0x9a49d493a9d11538,0x582b16114578a0f1,0x8d8ce19f8987f139,0xe2b1f19bad529249,0x24ea242548ad65e9,0x248554a492751222,0x548b0562c228af14,0x1e315719c3df130b,0xe273c564e3375cb2,0x96e5c5672e328ce5,0xe747284cc6b1f971,0x97194672f26b9426,0x5b94b728ccc7ce8c,0xb6dbc71b186c6663,0xf9f2a311f2fb7d8c,0xde633a98044a0000,0x9180165125048040,0x201008941118d2da,0x3112c97969824164,0x4a04b8aa7c600594,0x49413284c6048121,0xb0d0089461407091,0x651250e8b08a8894,0x2250251a5b45944,0x979798244a04b8aa,0x5c61881449413284,0xc2c1c0c30c4410d0,0x48c3012434122518,0x501c27d944943a2c,0x22a20b6016c020b6,0x316d66296c42d98d,0xa6090b0f0160e02a,0x3c60051265e0918b,0x69371816c490c341,0x25b6d8c0b60b6248,0x682182d8c294e134,0xb2d885b0e8a2b151] := by decide +kernel
theorem a42 : Q 336 [0x1a,0x69ab8f3653653613,0x61d19a133570e698,0xcd94d299b09acd09,0xca5b59ace55b39b0,0x8ae470bed565b34a,0x62b15e8d570e8e54,0x594da72335cb2349,0x3a924894ea2424b7,0xf4a949d44baaa6d2,0xa5244e4ea25d0981,0x4a69129d44d2e960,0xd54a72a0e58dcb5b,0x31f871e539cb9361,0xbad2492492dfd249,0x2dbd2495292a5a4a,0x9692252752249628,0xf420c45dc43dc18d,0xc2ddc1cc64e52eeb,0x493a924894ea2424,0xea4b6f492a95292c,0x529a44a75534ba5,0x835529ca8396372c,0x3dcc5e1bf94e72d6,0xd86eb49254a49d54,0xa09254a4952bd493,0xa9138964b49dc93a,0xe84c2a0329c2c7a0,0xbc5078c6cb6627c5,0x6cf89cf18d3c3bdd,0x602404002d7d002a,0x4a0480b3f000b22,0x43085405014fdc8,0xfbc8e7cc9cc9c0d7,0x8a7386b00024d00d,0x167306216af2ad1c,0x59f8005100c40a0,0xb0310282e4344100,0xec57fbedc6bc579b,0x15c63c561a7299cc,0x566b0b5f12824121,0x6ae0016400b65b59,0xb89416c16c52982d,0xce416c16c9098c41,0x6c3a294c132105b0,0x5b0294c43441010d,0xd68331f6cc75b31e,0x4cc619f199ccc66b] := by decide +kernel
theorem a43 : Q 344 [0x1d76976974274bb2,0xbb4d34bb6d2e84e5,0x298edd658ed65eef,0xf869b79d2fb41d6,0xe5ce667113bece6f,0xb8dfcdd6924b24a9,0x43b4124b2492dbd0,0xa5a43b4876e92c97,0xc34877921dba1325,0x92cd25a1d96d0718,0xf87b96ccbe5b5d79,0x6ce65b8bbc3bdd6b,0xa787985360305c20,0xb84570c0c560b15a,0xe7c162b59b94f905,0xf2fb05bcf975a0eb,0x716fa9887fe722fa,0x99aea66b49128944,0xa25248244a251289,0x45b49d52149d4ea7,0x5120d05b4ea753a8,0x90682da501a83363,0x66e4cdad98c42e69,0xccc66b2492497497,0x4934924264d2fb25,0xd45930bcc975d749,0x34b74930caa341a8,0xe375b867b4c41ea3,0x39b4cd6924ea44ba,0x93a13a9d49275251,0x24e92912e84d5280,0xc52813a801de2cca,0x8396372da1cb6657,0x9571f29cc566b493,0xa924ea2520916d27,0x512eaa54e524e929,0xd44ba1354a00b694,0x9d4483410cb6b39,0x5072c6e586798cc9,0xf2ae1e53998cd7b6,0x676c4d2883967b62,0x1e476c3b1da30b1d,0x8ec765b098ecb63b,0xbffa0e571b95c69e,0x56b97b9991ea7e73] := by decide +kernel
theorem a44 : Q 352 [0x9254a44d29521529,0x7ce92269489a4268,0x7682a52492012825,0x54a83141e350fc9e,0x6f134fe2bcfc4e7c,0x9ad249244a492fbd,0x25f3a492493a9049,0x2752752002500418,0x8bb8cd88c7834b85,0xe3839c35a5f7aa52,0xf9d24924122daa51,0x6d134a5bfaa4720b,0x6916e9489a59696d,0xe802da5016d0ad48,0x43ad0663c998e38e,0x6334798d77e6b399,0x8cd6bdfa47748ee9,0x1dd3cd25ba7465ba,0x746bd7a792d8ec77,0xce2fb1dacbc77cbc,0xf175a0eb716f919a,0x1e46bb7359ce466b,0x9579f2af1e5c65c6,0x505cbce8e50998da,0x6bbf5dbcb8cb6b4f,0x15d7ca0b95a7cb4e,0xa663956ef282cc7c,0xe8cc773c7105f2d3,0xe54623e5a78a2c16,0xd305b4d244a25128,0x949209128944a251,0x6d251275129d4483,0x416d3a9d4ea241a0,0xb69406a0cd8d9b93,0x36b66333f9a73319,0xac924925d25d24d2,0x4909934bec974984,0x975d74934b74930c,0xaa341a8e375b867b,0x4cceea339b4cd69d,0x4ea7524912904a94,0xeaa53aa944ba2514,0xa6b24b6489742605,0x29a44a15aa5d2d58,0x54a839631f2d6ccd,0xe22f94e72c6d86eb] := by decide +kernel
theorem a45 : Q 360 [0x24912,0x4a44a44844a25124,0xa5f7a4ea90a44a24,0x909a753a9d448340,0xad3a93a8060fa501,0xa8336366c63cdad9,0xb3c4de69ccd66b49,0x2252252242251292,0xf9d275449d49d402,0xcfd3aa975569d448,0x344a2b617a501a83,0x36366e6cd6139b1c,0x4ce69ccd66b00120,0x90c1f000b203416c,0xb6fb0482d805b029,0x4c42df2016c9098c,0x416c3a294c120b60,0x529885b3441010dd,0x7fb31c7dcc75b31e,0x4cc625f199ccc66b,0x49124a44a44844a5,0xefa4ea8ba749d49d,0x402fdd3aa975569d,0x448344a2b60ba501,0xa8336366d6cd6079,0xafc49e69ccd66b49,0x244ba9054a1da4ea,0x2552a72924ea2520,0x1650275120d12ca8,0x396372c33f135bca,0xc079645fc9ad24ea,0x493a8948245b4a95,0x5693a4aa5005b4a,0x4ea241a0865b59c,0xa8396372c33cc66a,0xf957ff29ccc66b49,0x3a924894ea2424bd,0x74a94ac0d2a52270,0x14a69129d54d2e96,0xd54a72a0e58dcb5,0xb353891e539cb5b6,0x1bac0048242fdc00,0x2c80d05b2dacdc12,0xb60529885b15ae7,0xc02d87452982416c,0xa5310b66c1010dd,0x7fb31c7dcc75b31d,0x6cc623f199ccc66b] := by decide +kernel
theorem a46 : Q 368 [0x924925d25d,0x24d24909934bec97,0x4984975d74934b74,0x930caa341a8e376c,0x7bdbb4c55ea339b4,0xcd60240400317d00,0x2a04a0480c3f000b,0x221821500a7ee47d,0xe473e64e4ade0a9c,0x539c358001201a2c,0x360c4315e562380c,0x3f000a2012814160,0x1a05904103a2bfdf,0x6e35e2bcd8ae56e2,0xb14f94ce62b35862,0xf89412090c57000b,0x2005b2db0dc4a0b6,0xb6294c16e720b60,0xb6484c6225048a53,0x4c8416c1a051041,0x3aeb4198fb663a4,0x398e56e6314b8cce,0x66335b13e5c588f2,0xe3282e1e652db0de,0x52d96ca65be4b78a,0x8e505cbce22bc79c,0x516eb41d21ef2f23,0x95bc8c51f5339c8c,0xd6002412187e0016,0x400b65b61b8244a0,0x5298908128245298,0x241a05104103aebf,0xd98e3ee63c998eb6,0x631438cce6633580,0x9048000b26200ac,0x1205600144043048,0xc462091417091881,0x7113110403b15fec,0x671af15c63c579b1,0x589fca673159acd3,0x4d36596d65ca6c32,0xbee1d1e8cd6039b8,0x9b29a0b361759a13,0x94d94d84570e8cd6,0xde2ab3417cf2a36d,0xc3a395160b79cb3b] := by decide +kernel
theorem a47 : Q 376 [0x193e2b298acc6,0xb8182c660b81ea2,0xb0998d92e633198d,0x866319b23cc633d4,0xc6c98cc703318ccc,0x72319ea636467c36,0x58cef66319a8cc6f,0xb19d4e061b81c2f4,0x633518ce1753920a,0x90509924560b0a82,0xa2a490c8a8a85744,0x340a0880c5508c7f,0x20304090bfb163e,0xe2c63c5ad8a2e754,0xe629ac535c82a414,0x2645628a2a8461f8,0x1019222a8a857443,0x40a0885b820485fd,0x8b1af17362b21c51,0x6faa7314d629ac00,0x482431fc002c8302,0xd96df60905b00b60,0x510100b6484c6225,0x48a53048340a202,0x2081d75fecc71f73,0x1d51cc72b7318b5c,0x6673319ae482a414,0x262b05633a82a2a2,0xa8463781019222a8,0xa85744340a0885b8,0x20485fd8b1f716b6,0x2b1dc5167aa7314d,0x629ac00482431bc0,0x2c8302d96d86e09,0x5b0294c40456ab0,0x25048a53048340a2,0x22081d75fecc71f,0x731d51cc75b318b1,0xc6673319ad8cf0f3,0xa6c060b841708ae,0x1818ac162b61b82c,0x56ab29f20b79f20b,0xe5f60b79a6ed05bc,0xc169375a0eb716fa,0x98affe722fa9d2fe,0xa66b49128944a252,0x48244a25128945b4,0x9449d4ea75120d05,0xb4ea753a890682da,0x501a8336366e4cdb,0x6398c56e69ccc66b] := by decide +kernel
theorem a48 : Q 384 [0x4844,0x2ba896ac02aacaf4,0xa08aa88908980542,0xc0aa0d58dab0cf56,0x57e4b387aa73564e,0xead33d2828910c80,0x2029055444a1221,0x60a83162ae2e6c59,0x5f8a70754e62c6c5,0xa0bc91d8ec8a8a2c,0x164263b20a2ca2c0,0x4585b56062ba28ad,0xd09c74525e228ae0,0xa2b21aa5354515f2,0xfb8eb418ce5ce339,0x5f8ccdfec3398ce3,0x633a0b8828acaf50,0x411582014581541a,0xb1af56c3eac5fc96,0x6f754e6ac9dd5b47,0x820820e20b2bc144,0x104164d9512da20a,0xcc56ca704578f223,0x797d9aeb41e0e2d,0xf838bfc8cddf6a79,0xdfe0eeff2415284c,0x8aa149524915150a,0x4a848b1201091484,0x815062c6c58e78b9,0xb14dcea9cc564f8b,0x4cf9249151452612,0x2c82b8ac0e0a494c,0x2730a2b29b29e48a,0xc149848b0b62fa08,0xa4c94515c1456ae1,0x457084e1aeb418ce,0x36338678ccdbec33,0x98cd92e33a67c924,0x8a8a2c164158ad94,0xf24560b348ac160b,0xb62fa08b2514570,0x515ab8515c35d683,0x19c55c670f7199b5,0xd867319b23c6768f] := by decide +kernel
theorem a49 : Q 392 [0x41422592c584bf,0x496cbf4a8b00a2c1,0x57bea1601415312d,0x64b8dd6e19e4b3a,0x792ce64b93b92d76,0x4b358bec14214916,0x4905842120b17a2a,0x848a9541ab157573,0x6a9d1c96735635ea,0xaed5358a10a28a85,0x820b22f4542c0282,0xa65506ac6bd5cdaa,0x73f259cd5b73aabb,0x54d628a28a4bf551,0x5515534524514a6a,0xfb0aa28ad5155345,0x15aa4be55298a28a,0xc864be192d52992e,0x9e516a82c554a60b,0x798a4bad06c3973b,0xce6f0ef39b0fb6c,0x35db0dd7050bdf59,0x7e2cf45805160bef,0xa85805054c4b4192,0xe35f4bcd92ce5e4b,0x3992e4ee4b5d92cd,0x6cc78798597f082e,0x105c22b861653158,0x2e105c2ab29f20be,0x4460b79f20b79f2e,0xb41d6e2df533939a,0xe45f535dd4cd628b,0x508524514552482,0xc220b112c550486a,0xa835635eac3dd538,0xfd2ce6ae6d55daa6,0xb14214582a144164,0x44b150b00a0c92aa,0x835635eae6d538bd,0x2ce6ab2dd55daa6b] := by decide +kernel
theorem a50 : Q 400 [0x1240603207210e,0x7aa8b0546030c663,0x67bc0618e482c160,0xa6380c31c07de1c0,0x4531a2fb8098d570,0xc70582c25b151808,0xbed243165ac53196,0xc531fbec2e314566,0x3b98a88001059de0,0x1008180104046008,0x402000051011802,0xb39c025b66f8a33,0x86300092028ea010,0xf0b20208a5b10b64,0x8b08a8a251289492,0x49048944a75129d4,0x48344a8959649120,0x4252754111a8336d,0x6e6d6cdae3ca77f3,0x6c1e63ac7924924b,0xa4ba49a4921326d7,0x5d749365e5964d2f,0xb279c79774683adc,0xb9f475c7919ddf47,0x60f91d63e49029a4,0x905160b0a924320a,0xa8b00a0886c82c02,0x214885418b1b163,0x1e2d6c53b79ace62,0xaec535c9029a4162,0x82c0203244455451,0xd028221a1488541,0x8b1af17362b35c53,0xb39ace62aec535fa,0x2c02aa2c0284838d,0xe4eb675f39c9dd76,0x6b9240a6828b0566,0x3a905804064888aa,0x8a21a05044342910,0xa8316362d6c56678,0xa757359cc55d8a6b] := by decide +kernel
theorem a51 : Q 408 [0xd0,0xc0006806086824,0x1a6b4dc034004154,0x4361358240001a01,0x82c341204b81a01c,0x1b54586824bc44c4,0x969aa3318c351118,0x24165519aa331451,0x451466292fd54555,0x114154062a228cc6,0x6d2f145155145046,0x6a8cc54451551551,0x5544531aa0315154,0x963b1daa298d5198,0xa0aa33c551992d51,0x992f12582dc6a82c,0x66d35406a82d111a,0xa0319e0c02010001,0x801040460082d270,0x804023100c05135,0x8c0b201001000a08,0xce0230004901180a,0x70b20208b2892922,0xc22a324911920b05,0x46022a30188c88c9,0xc564051d6490514,0x546022a301921e55,0x14544062a3015798,0x2f2eeac54602a8cd,0x5198a8aa330082d1,0xf008040030020808,0xc0105f6010082d17,0xe2d0f14119b41c,0x201059fe0000510,0x147500092023014e,0x1640411651252458,0x4544000818004020,0x4101180200008040,0x14404600820d1218,0xe02888c600878590,0x1041a0878f4e2325,0x31dee028ea302c8a,0x5b10b648a2b16100,0x1a06000340304341,0x20d00000d00aa21a,0x906800830586a2a,0xb04812e068072cd5,0x161a0d2cb6216c98,0x88a6386a3a824165,0x519aa0392484c905,0x82a30115180c4649,0x22b0546022a30192,0x41612d8a8c0641d9,0x2a8a2a3011513551,0x9c151988a0b75505,0xaa03151475869adb] := by decide +kernel
theorem a52 : Q 416 [0x410060,0x812c10147518020,0x201a05101181640,0x201008041a258889,0x6028ea302c800490,0x1180a70b20208b28,0x92922c22a2000411,0x802016e080a3a8c0,0x1001008000a20230,0x40344903808c0b2,0x1008344b1186380,0xa3a8c0acc021e164,0x4114b6216c91456,0x2a3b6db123b06560,0xb39a9fb6d86791db,0x6c490c1db06c3649,0xc11182c90d67b95,0x9bec663300020100,0x8046004101180208,0x40340a331011816,0x4020106806230c70,0x147518164020106a,0x6e0d12c4618e028e,0xa302b301c7859010,0x45318863245318a8,0x82082082d4f07194,0x672a3a82c82d4704,0xd69b82336978289a,0xc1659fe7b041a9b9,0xb2a26347506566e3,0xb30d8ccc68a8c463,0x358fe3cb4f563369,0x8cf0601008000c00,0x82023004020d008a,0x3300c0517d8c0b20,0x1040005101180024,0x808c053859010459,0x4494916115100800,0x200201020808c01,0x5a8e00208340a01,0x80a26b1800080409,0x2023003bc4590144,0x1a0778ecc519c31c,0x51d460591711312,0x45e45e4020100018,0x1040460082d3f00,0x8340228cc030144d,0x6010010401440460,0x1024808c0538590,0x1045944949161151] := by decide +kernel
theorem a53 : Q 424 [0x1a0,0x200068060868241,0xa00001a015443412,0xd00e59c161a0,0x894154586c2ab54b,0x6216c991aa331618,0x6a3aaa3375d61d04,0x1075041065351351,0xd41641d410413410,0x1828ea0b20826828,0xa28ea8b34d05a28e,0x8c2633d1cb0e8c26,0x34984e33e684e48,0x9b9319eaa2a30116,0x415c905828ae022c,0x82b82c151808a3b9,0xecb88b0b628afd17,0x985b3597c3418ce3,0x8e3395b8ccf3fc33,0x98cd9ee335dc9137,0x24f5514998590572,0x4160a2b985920b05,0x26022c17d94585b1,0x457e8b0c2d9acf0d,0x6338ab8ce1ee333,0xcbf0ce6336b38cd7,0x60000d0003403043,0x4120d02500d95abe,0x1558621a0935d60,0x1a00340305868244,0xb8aa2c36111ab889,0x892d35466298d519,0xaa33068001a00068,0x60868241a6b57c0,0x2a21b09ac12000,0xd00c161a09025c5,0x5161b0ab889892d3,0x5466298c120b2a8c,0xd519804020003002,0x808c0105aae0100,0x8041a0114660180a,0x26b0080080681440,0x4605900092023014,0xe164041165125245,0x84544006818000d0,0xc10d04834000034,0x2a8868240020b0d,0x451609025ca8b0d0,0x552d885b26222a26,0x379824165519aa03] := by decide +kernel
theorem a54 : Q 432 [0x44a2,0x512924920912894e,0xa253ab120d82b489,0x492c4b2224e8b051,0x5a16186a0cd8c79b,0x1c734fce6b399ad7,0xf19aec924924774b,0xa494e924909bb4ba,0x4b268add1dbeca62,0xb29acbc7653798ad,0xd683adc5bd02e7df,0x359cdb2ed7775aec,0x1a00000068060868,0x241a6b65c0002a21,0xb09ac0001a0182c3,0x41204aa8b0d8446a,0xe22624b4d5198a63,0x5466a8cc16c78208,0x20838ca33951d416,0x416c3b5fdaee0820,0x9a08cc144d6d6f04,0x134144c68ea0b26e,0x3b31998d15188c66,0xb27c7969eac66d31,0x9c2d249649225609,0x1291293a912eb2d6,0x15244a4895844ee1,0x60b4a161869a8336,0x366c33cd3ebe2733,0x5aae335d8a28a531,0x497eaa0315154554,0x514529aa2aa03151,0x545a5514564be795,0x4515aa531552992d,0x52992d5058a2b874,0x6a94c16f316175a0,0xd8716f619f3e1de7,0x361b4bd8717f61ca,0x9d24964922560912,0x9129244ac294d249,0x2256113b8582d285,0x861a6a0cd8d9b0cf,0x34f8f89ccd6938cd,0x760034004000d00c,0x10d0483400003402,0xa886824037094034,0x39670521c341128,0x2a8b0d8552d885b2,0x6460954a62c30d47,0x504836aa3375d61d] := by decide +kernel
theorem a55 : Q 440 [0x68001a,0x68060868241a6,0xb6dc0069a2500d00,0x9a23541b0d840001,0xa0182c341225c551,0x61b0ab889892d304,0xaa0b17986a3a8241,0xb5519aa334925924,0x8958244a44a4912b,0xa9225244ac22770,0xb05a50b0c34d419b,0x1573619e6a07f139,0x9ad3f19aed259249,0x27512124ea44a44a,0x75120554e4eaca8a,0x4b1da4ebadaf4eaa,0x534a94c515ca8396,0x5cf2a01cb6739637,0x2b4dd86bb44a4924,0x912b048925b5e924,0x8549248958449d16,0xb4a161869a83362,0xae6c3dcd2f7e2733,0x5b4e335da49d4927,0x51290493a9275129,0x1205548ed51551da,0x54a628ad5298b2a0,0xe58b7ca7ff2d9ce5,0x6afcad9f61c5fc1a,0x68001a01821a0,0x9069ad9f00000d00,0x9a23544361000068,0x60b0d0489715458,0x6c22357113125a6a,0x8cc531c351d5519a,0xa33492252a52c484,0x8949249625909249,0x211274582d28586a,0xcd8ab9b9b34fef8,0x9ccd6c79ad768944,0xa49248958244a253,0xa8914a6894894912,0xb0893a2c16942c30,0xd35066c73cd8679a,0x7efc4e66b61c66bb] := by decide +kernel
theorem a56 : Q 448 [0x24925b6492490c9,0x74901b6c925bbecb,0x6eb924920325d240,0x66b24925921b73c9,0x1b6ea64325d2566,0x536de8c872324a70,0x80db7238cfba0820,0x8208269ac88d1951,0x55dcc16e38208328,0x2c305104104d0511,0x5a2094d560a29304,0x36c319c2db043653,0x3410410410653519,0x51d5260ea08209a0,0x80c1475059041341,0x45147505934d19a2,0x8a8c2633d1cb0e8c,0x2603499a13496492,0x49609129129244a1,0x5225258549225082,0xba85461a8336f1e6,0xd6cdbd7ca7336a6e,0x335da492496c124b,0x24ea853496492012,0xd92c4b204c8580a0,0xc18d830cf05b8e09,0xccd6a78cd7692c92,0x492c1225275225d0,0x9a14a692c2a49128,0x415d42a30d419b7d,0xf36b66d6e5399b53,0x719aed24924912b0,0x4892524922561524,0x9225611274582d28,0x5861a6a0cd8ab9b0,0xf73501f89ccd6df8,0xcd76922524922560,0x9225225244ac22a4,0x762c4eaa512eb6bd,0x614a7051da179989,0xa83362de6a09cd6d,0xb96ce66b51c6717f] := by decide +kernel
theorem a57 : Q 456 [0x5145140a0,0xa42922faac551428,0xae07155155028295,0x250a4aa852450801,0x14140b090afed58f,0xbab1cf561efe8d1d,0x539ab935655e28aa,0x8a0b545041623545,0x2416a8a2b81c5f45,0x5455511551559555,0x45055141545f4507,0xd4d8be8bcaa0b54d,0x5416a9b03fdf6e35,0xf0387bf0c67f0339,0xc0f37039578a28ae,0x715515514155d14,0x9545f5bfe2ab0315,0x546070b172a9b155,0x4daaa8a6aa48a0aa,0x2fa2cbe8ac527d14,0x56a94d535529c213,0x54d75fed871f761d,0x6d12e337619cd879,0x361cabfdf551425e,0xd2dbfe2fa4b84b15,0xaf455454d8a10022,0xf7d02cb3d15a149f,0x7d179f47b2904bfd,0x92e2ef29787b92d1,0x1e4b6fb92ce64bc9,0x92e55e01008c0000,0x81440010080656f7,0x8064201888040c01,0xc84400c1068212,0x3434228347b68cf1,0xd1443c2ddf359cd1,0x5d820820ca230416,0xa20820cadef0610,0x5104560a2086e1c6,0x165821be5466c2d0,0x737f9ebc2d0fef36,0xeb9ace70b5d80300,0x2051000416f780,0x24a20030a9b1041a,0x848d0d08fed18fb,0xa35b7450ef0b79e0,0x6734655e28a28bec,0xa2aa282ad22aa28a,0x2fa9b15515584554,0x5545055149545e7d,0x541f55c7d1795416,0xa9aa82d53607fb8e,0x7c55e0686f877b73,0xe067381d6de075bf] := by decide +kernel
theorem a58 : Q 464 [0x48510515c6ebd5,0x6057d4aa153a1616,0x50416057f6ac7dd,0x5c9ab5bf46cea9cd,0x5aa7ab2af04105c7,0xe09a0b8dc144195c,0x3e0a30b05149826b,0x7bcd44b68ea08ae5,0x841598ad86e6bad0,0x783953e0eb68bf1a,0xf9ace7835d8c04a0,0x6807d1009706c0,0xe1280733056209,0x40201a0b7bc03042,0x44105305625908a4,0x10dc2d8e507cc71c,0xc793e516fcb8bcd6,0x73e57630c250001e,0x880623097170f8de,0xb7fc600d00182082,0xa60ac48453251cf,0xef9c998eedfca2bf,0x97139ace7ccabe43,0x2030190c93d82c15,0x180c861717c06426,0x3713c90984519c16,0x422c20b9cc07d6fb,0xc04585111c06155c,0x460b0584d15180c2,0xab160b2515134531,0xc161868b0c373151,0x4a00186f440310,0x25c5c3e341589c80,0xd18030410414830,0x5609908a41664a39,0x41f31b31c33f9453,0xf2e0f359cf95d894,0x940030de8804a5b,0x70f802582b104a00,0xc01820820a60ac13,0x211482cc947283e6,0x2ee638d3f289fe5c,0x2e6b39f2bb86115b,0xce1e61e1c20b8417,0xac2c98dc1f0f308c,0xe105c20b35c2c8ae,0x16d8cc56538417a8,0xaf519f20be5f6db0,0x5c2f465379f20b79,0x98d160b79bcc1613] := by decide +kernel
theorem a59 : Q 472 [0x30201,0x228060008c0b2,0x105c7e010680622,0x1888c0804094444,0x40011042441068c5,0xf08a0d18e7a32ff4,0x72708e9cd6734576,0x100818004500c00,0x105c7e0112806220,0x1888040201128888,0x8010089212208346,0x2b845068f6d19bfa,0x318f8473e6b39a2b,0xb14548510515c6e2,0xfa2aa2c5510282a8,0xa2a745f52aa2242c,0xa8a2c0a082c0aa0d,0x5edab5b5656fe8e5,0xd539ab2775576010,0x4020004500c00102,0x511110004171f804,0x1a018880622302b3,0x88212208346278,0x45068cbfd1b6fa39,0x38471e6b39a2bb04,0x13411182c111a208,0x2e3f06505105104d,0x119a8c28b2c14dcb,0x821be588e6c2d07,0x37f9ebc2e31ef31c,0x39ae45f0b5d8a28a,0xb15514505154515,0xc6e2fa2aa2aa88a0,0xaa2aa0b155155445,0x551d8be8aaa22cb,0xe8bcaa0b55545536,0x683adcbfe072b7e,0x18dfe067381c9de0,0x6bb128128001a01f,0x440252db87c00658,0x2b104a0100d05bde,0x182122082982b12,0xc8452086e16c7283,0xe638e63c9f28c7e5,0xc9e6b39f2bb000c0,0x2280600082e3f02,0x5111100940ae0700,0x100c9091a083461f,0x847f68c6bd1cda2e,0x47846de6b39a32af] := by decide +kernel
theorem a60 : Q 480 [0x164924b2c90,0x4b6733a5b2254592,0x59659009408944ce,0x4032940a0c18bb83,0x9b051ee0b9ff1399,0x8d77b6db3a49a4e7,0x33e24264a2932762,0x6d241049245608ac,0x26eea83d637ac33d,0x1de3b7519cf06bb5,0x92492cb2412d8369,0x2d965b3289516496,0x5964025022513390,0xca50283062ee0e6,0xc147382e77c4e663,0x5dacb24924904b2c,0xb6733ad3721b592c,0x9659009408952112,0x940a0c1358316f05,0x1be0b9bf1acb98d7,0x6010010080001040,0x460082e770080417,0x37803020d0289602,0x8804022820b11806,0x2888c605900020c,0x9011801640411651,0x25185158a8a492c9,0x65920964b6733ac8,0x9539496596590091,0x30225132100ca502,0x8306360c33c146b8,0x2e57c4e6635dac92,0x496592096ce67496,0x44a8b24b2cb20128,0x1128990806528141,0x8317707360a33c17,0x2fe27331aec10410,0x41641c6529ca8ea0,0xb20b95c104134129,0x8289ac1641059355,0x60a22b4750593710,0xd94c568eba94df78,0xf2fb06d29bcca70b] := by decide +kernel
theorem a61 : Q 488 [0x24924264,0x924d2eba1325935d,0x24264924ba4ba132,0x5901924921309ba8,0xb25d09a2cd4646eb,0xa6aaed29a34cec9b,0x4a723a76db674904,0x1c1bc484f2293d99,0xc4920824930830e8,0xddd507ad6f5ad88d,0x23e6b39e0d769249,0x248958244a4ea44b,0xa1358529a44a4894,0x4ac2244a256162ae,0xa1514e9a8336366d,0x6cd48bca7336d5e3,0x35d820820820ca6e,0x8d1351d5260ea082,0x9a080c147505904,0x4609a6a28a3aa4cd,0x3596e8a2e9705981,0xe8e587461301a4cd,0x9a2524924895824,0x894894a944ac2248,0x958589d48958914a,0x7096b7f401989a83,0x368ee6a41cd7479a,0xce66e4c66bb06806,0x8000068060868241,0xa6ba3c018d12806c,0xae8700aa0d86c20d,0x1060b0d049a130,0x1a0154586832975,0xbb88eb04c445e61a,0x8ea0906d5466a80d,0x129249244a091291,0x292c224962458925,0x8964594b5b7a1313,0x5066c3dcd47f9ae8,0x7359ccd8e38cd766,0x9a69b8cb2a8cd865,0x854669a6ca6caa33,0x5366c2a336596535,0x959b0c070bed970e,0xf5b3e3cb2cd0dc20,0xb6dc3a9a1b4da2e5] := by decide +kernel
theorem a62 : Q 496 [0x4107,0x5041065351351d41,0x641d410413446080,0xc147565820b26a8c,0x14516f3a3aea69a3,0x3451e584c67a3961,0xd183680d26138cf9,0xa13493a924ea2520,0x93a924ea252893ae,0xaa5005b089801a89,0x26d0681d96d672a0,0xe58dcb1a72da49e5,0x75bca7331bafc104,0x1d4104134101828e,0xa0b20ea0820ca0a2,0xa3a82c820accd35,0x66b345266a3aaacb,0x6098dd6e0a37309c,0x67e12dc2ab098aee,0x6684c104107594d7,0x57a26a2930590750,0x4104d04060a3a820,0x82db64d519a8a2db,0x47505934d29a28ea,0x1329ae3e58746080,0xc26684c0128001b2,0xc1250e8940000340,0x3e8928740d86201b,0x8a8c031521c94100,0x1a01a5ab2527d944,0x94531112c951d452,0xdbea6e99d8a41a0,0xea010683a8041a0e,0xa0d14d01ea0d86c3,0x230482c834034d75,0x78001b2c10d04834,0xa21a09036128,0x909868200b21a4aa,0x6886874545d65874,0x1041d4104194d44d,0x47505905d3e09aa3,0x40753051d5266b0,0x59041d5935466a28,0xba9d1d7505934d19,0xa28ea1319ae1e585,0xd60da034984cd668,0x4c02002000080408,0x2023004174f80082,0xd028060289ac600,0x1c0100e641a24260,0x20802c80a20d068a,0x5388c051d4605914,0xc6218c6179275609] := by decide +kernel
theorem a63 : Q 504 [0x596592492412cb2,0xcb225520112a592c,0x89404a940948442d,0xa05060e4c1acf829,0xa705dce6b3998d77,0xb6db0ee9069db626,0x90652477ce248ef9,0x79e3cbec76ab41e0,0x5e2deab4cfaaddbe,0x6b39c8d769249254,0xa1da09249244a1ea,0x43b4876e92c9690e,0xd21d92c964b1da1d,0x92c768765bfdc63e,0x1ee5b4cb96ddae5b,0x3996ecff0efa9782,0x2304104107195195,0x104111bb9ddbe082,0x88f176b82888e16,0x826ca8c28826e20,0xbe51d7505b4f1e41,0x5b4c169d49d4ea7,0x53b1d49d49275251,0x24ea44aa5009409d,0x40120daabaa5997c,0xb4a796e6e5b49bca,0xeaf9653f0cd7c018,0x1028830041118,0x80088202880300,0x4022bb3c41068212,0x343423fb463ee8cf,0x1d1497c2ea7359cd,0x199fac9249659209,0x2d92d99596c1b44a,0x14a0596c895390,0x8943b008a7145c2d,0xa05060c5bc149f82,0xec705d3e6b3998d7,0x6010010000402041,0x118020bb1c01810,0x8041118340a0180,0xa201041a2446028e,0xa3002c80820d18c4,0x64bca8e028ea302c,0x8a6310c630a2b161] := by decide +kernel
theorem a64 : Q 512 [0x34000000d0,0xc10d04834d78780,0x68009aa886c26b00,0x68060b0d048128,0x3403836a8b0d0497,0x889892d354663186,0xa2235466a80c1041,0x41641c654654750,0x5904460820b26aac,0x10582888c164104d,0x51851d4164dc590,0x5f28eba82df78f2f,0xb06d05bcc170b145,0x14514575df455455,0x51141540748a0301,0xbbfc514554514101,0xaa03151145545545,0x55115154062a2ab0,0xc5545e55058a0aa0,0x3a55058aa82c5955,0x58b0aa0301a4d50,0x1aa034755406684e,0x228c88ab11160b24,0x30501c16644580a2,0xe3f90ce61858a031,0x406280e028aac501,0xc051558b05808acc,0x782b19e0a8c01a0c,0x75b01bc1d38e477,0x35c8bc06bb01ca9e,0x488a3ec160b2490c,0x44582cc2c34529c1,0x6622f30501ce4501,0xc351558a03888bcc,0x17980b4182e2de53,0x4df82ddfe6b91782,0xe2fe0b953aaafaaa,0xa880fd57d57df7d5,0x7d01aa8faabbeaae,0x3725abe80d5e496a,0xb2bc96cbf57d4dfb,0xea6fdf407ec3e80f,0xd878683adc5bd36e,0x46fe1c8bf87277e1,0xaef874bf90c92431,0x1f60b0592144505c,0x16644586a2def160,0xb0d14570501c158a,0x386a22314070d44,0x4628ae0b0c05a0c1,0x716f19a6bc16ef73,0x59cc16bb05ca9f6d,0xb6749041d9975ddf,0xb6749441a4984145,0x56eea83d577ad6c4,0x738f9c7d89f072a7] := by decide +kernel
theorem a65 : Q 520 [0x225129244a49049d,0x59db512e84d12294,0xd3a89252c96113a9,0xd44ba134294e7b4a,0x16146a0cdad9b5b3,0x53df89ccd8d8cd77,0xb6db3a4824ed6c36,0xed9d24d369261961,0x74468311d3df470c,0xf11d3dd471b69aed,0x24912894912b0491,0x28944a54a256112a,0x512b122c4eaa5d09,0xa25d6d7ac4b2294e,0x224b1da17943b350,0x66cb9cd4f39af1f2,0xd9ccded8cd760d06,0x800000d00c10d048,0x34d78f8341a31a01,0x355618c61b080003,0x40305868240941a0,0x1c1b54586824bc44,0xc49698255058c61a,0x888c120daa8cd501,0xa492490ec2492491,0x284492c48b124b12,0xc8b0963b410ecd41,0x9b9b353be6bc5cb6,0x7336f0e6b5d80003,0x41a0034410d04800,0xd06800d105868240,0x4004d54586c2fb1,0x2804b6ab12804d55,0xaac314674b2d885b,0x2556095416e1a8aa,0xc12a8cd5199a69a6,0x96f195e2e6c3bf18,0x44669a6ca6cae873,0x6119c2233652daae,0x53556b3618ce17da,0xae1debaf2d8ae166,0x86d865b91c30b343,0x6c361a49249d44a7,0x512124ea54a75129,0xd448152a51395149,0x63b4a94d0ed5298b,0xca83965cf2a75cb,0x67397b72bc3d86bb] := by decide +kernel
theorem a66 : Q 528 [0x800,0x8040820230041,0x7ab803020105e9e0,0xd028060288001008,0x124046069af47025,0x1640411410588c02,0x2e22624da298c585,0x65964924904b2cb2,0xc895802254b25912,0x809528128216d028,0x307260c71c150782,0xf3f359ccc6bbdb6d,0x8774834edb134832,0x923be712477ce3cb,0xec76ab41dfbee9ea,0xb503aade6e6b39c8,0xd769249248941249,0x2489422592c2c4b2,0x58584b1da150ecd4,0x19b0f7353fe6bcbc,0xb673362ee335d822,0x3041041071951951,0x4111bcfde6e09af,0x2f0416088d111c2f,0xd60826828c28826e,0x20be51d7505b4f1e,0x410582c1a00030ec,0x6806086d20d35e,0x4e01a0020aa21a09,0x6d000068060b0d0,0x48041a0d00aa2c34,0x9f6512526d04aa0b,0x12c351d4120daa8c,0xc3a9224949209244,0xa252c961164ea250,0xb13a9d75969d4483,0x623ed285e51a8336,0x5ce6a7dcd793e273,0x3636335d8000000a,0xed20000806c161a1,0xd00d0530a8b0d03b,0xf6912514aa0310d1,0x4f283e6f8f0ef257,0xf273e6369b75f2eb] := by decide +kernel
theorem a67 : Q 536 [0x25044,0x6011282230089411,0x1894594162312c97,0x9698241644b2bfbc,0x7f38004b8c10d04,0x895f8efa70069462,0x512c979000921a0,0x900590d07d944943,0xa2c22a2250446010,0x8040225188964bc,0xb4c120b225000000,0xb29b250489456f9f,0x694620512c9790,0x921a0100590d04,0x5944943a2c22a201,0x80402010080041,0x11802088c023020,0xd008a3300c051008,0x41a0188c86028ea,0x302c804020ea0d12,0xc464301475181640,0x16404114c6218c61,0x4c62a2088c111820,0x820e32a32a3a82c8,0x2ab059119af1f044,0x60ba9822344470b0,0x41d4d951851d4164,0xdc417ca3aea0b69e,0x3cb4c1b416d305e0,0xc17ef822305fae08,0x20bf3df8e88ad104,0x1763822335d1e0b9,0xbd1a998dc4e8c2c1,0x65ecf0bf041a2b88,0xcd74398d131befd1,0x8582c9a631998d1d,0x7519aefcc633a5b8,0x233698cdf6e23558,0x8df5efa7a9be7e16,0x237cb88e8aef8f7c,0x3d4deff0b7b3c2fd,0xb6f23a9c8e17ebf5,0xd4d76f23a9badeaf,0x53a4bd4d14514457,0xc80f901a20385a28,0xa30a2030580d101c,0x2d18457032980d26,0x9344469381d4c565,0x344070b46070301c,0xea60100105eee01,0x80008202300417,0xb780417b38001041,0xa0500c0510082c87,0xaf804505c840041a,0x2486028ea00b2028,0x8a6310c630a2b151] := by decide +kernel
theorem a68 : Q 544 [0x10000010,0x810404600830070,0x1041a0500c05135,0x8001008124046007,0x62c80a2a30681de3,0xb314670c70147517,0x1131245e45e40201,0x8000201020808c,0x10080417cb80411,0x183403119cc05155,0x8c09ac0041008041,0x1183449cc051558c,0xb2028ea0d06314,0x670c6298c4318c29,0x8c53182082082ab0,0x4465bc51c5155821,0xb0411182f9704466,0xe28f28aac1359a5b,0x298ad155c2fd66bf,0xfcb72329d4c57232,0x9c8cb62b91826b29,0xc8ca723008008000,0x201020808c0105f2,0xe00c08340a0180a2,0x20d12230147518,0x164041068c62325,0xe546302c8a6310c6,0x30a6316106800000,0x1a01821a09069aff,0xf001a68942a0d86c,0x20000d00c161a090,0x2554586c2ae22624,0xb4c12a82c5e4120d,0xaa8cd51982082088,0xf195fde8ca8c2c16,0x417eb82082c88cd7,0x8bca8caff746160b,0x20826828c28826e2,0xbe51d7505af3f1e,0x5d6082c160100104,0x407f3c10147518,0x20bf7c00417eb80,0x40c08340a0180a20,0x100d124301181640,0x20106896232180a3,0xa8c0bac016404115,0x78e23ac614562a23,0x1000025c60928746,0x2fcf7d7803620b60,0x1a5b78b804963198,0x8ac0001a019ec943,0xa0034024b25c9412,0x5e226229888c64a8,0xea2906d259ac9703] := by decide +kernel
theorem a69 : Q 552 [0xb2cb2a553,0x836a943b54a49249,0x4a4948d481480752,0x8152a42252b175e2,0xeb15c5bf1523e2f9,0xfc645fcaef6db6a5,0xd04d2743b625d04d,0x24274c30b961d1d2,0x234188eb75bad88e,0x8af457babb4d7689,0x4924922560912894,0x4a2553844912b121,0xb16275225625914a,0x7296bd7401989a83,0x36b66a8fcd7c79ac,0xe66d6c66bb596492,0x49209659539cceb4,0xa797dac93a912a9c,0x2502a5415894ac5,0x789acc716fc546f,0x8be1f191798d7630,0xc250001e881d188c,0x25c5c3e37b017180,0x20d0080609293041,0x4c158908a616c73f,0xbe6b663adf2a2fe5,0xefe6b39f333f5924,0x92cb2412d96cca25,0xa50225415844a,0x1d804538a2e16d02,0x83062de0a87c17cb,0x8300f359ccc6bb00,0x8008000201020808,0xc010601e00208340,0xa0180a26b0300403,0x99068909808200b2,0x28f2c1a0d146711,0x80a3a8a6310c630b,0xc93ab04a49225129,0x2256092251289491,0x2b089522c548edf6,0x294e0ac51da17998,0x9a83362de6a85cd7,0xff96ce66c01c66bb] := by decide +kernel
theorem a70 : Q 560 [0x2592c964a06e12c9,0x6489404a96c96d6a,0x25003b9516940895,0x45f3a05060e6c1a,0x3b82a7f05fae6b39,0x9ad7692492492491,0x2961ea493a92257a,0x924bd410418c988e,0x3853b87e7839893b,0x9ad76964b2592592,0x592992503f4940dd,0x249249009244a0a2,0x6b14ff19311c70a,0x6f0fc7129f8bb496,0x5924920965928965,0x912b0041a9648044,0xa82b10b68141835b,0x6ebe0d6c1a2bd15,0xce6635d8c04a0003,0xd103a25c1b006128,0xdec0bc0040044125,0x24410530484530b6,0x39fdf359f31e4f95,0x33f2fbf359cf999f,0xad92c964a03e12cb,0x2cb225012acb6b56,0x5b5a89548040ee54,0x5a50225466388bdf,0x40a0c1ad83027054,0xbe0bedcd67335aed,0x2492548ec24a949d,0x4912b0f5244ac4b2,0x5a1da44ac4b65f92,0xc963b40143b2da0e,0xb716f2da95cb6faf,0x2d9ccb727735aed5,0x3836b2a706d52a9c,0x1b54ca790daa5407,0xd2492a476124ea44,0xa402502a54847b4a,0xc4d78d3feb716fc5,0x49f8be9f194ff2bb] := by decide +kernel
theorem a71 : Q 568 [0x28a2c1,0x5c55455450557452,0x55149f602e2ab031,0x5546070b172a5381,0xbbbc55609eaaa29a,0xa92282a9a2fa2cbe,0x8afda7d1456a94d5,0x35529c21354d75fe,0xd871f761d6d57e50,0xf619cd875b61cafc,0x180001028830041,0x6f7800890880a200,0xc2c13c4106821234,0x3423fb463ee8cf1d,0x155bc3047359cd19,0x9f820820820e32a3,0x2a3a82c822369820,0x82c9a082c144460b,0x2082c9a0a30a3a82,0xc9b882f9475d416d,0x3c796983682da60b,0x85ac924924a52964,0x9529528769249201,0xd4a04a094ac7f78d,0xe7cc79bc553f8bfd,0xf139f352f0410410,0x4165ca6a32a3ae8c,0x1d410413446080c1,0x475658209a0a28a3,0xa82c9a682d147509,0x82f472c3a306d01a,0x4cd09aa52a552a95,0x4ca5281ba4894894,0x3b412492402502a5,0x41ed2b1997e3727b,0x5fd3bf154be2fefc,0x653fccd7d2492489,0x4940fd281ba49249,0xd4824928109978a8,0x78cd8b17854787f3,0x894fc9afa592c964,0xa07e12cb2cb2cb64,0x4aa402254b259128,0x9528112a4222fbd,0x2830631e0c71c15,0x4382fdf359ccd6bb] := by decide +kernel
theorem a72 : Q 576 [0x4104,0x1041659729a8ca8e,0xba3055609af27040,0x6eff051d4164104d,0x351451d4164d6e39,0xa0be51d4260b603c,0xb0bac1b406933426,0x8948959128984a50,0x1f49d51149d49d40,0x29529d4064a0149,0x46ccbcda539b5b36,0x8ceadf2979b29f46,0x6be0820ea0820ca6,0xa26a3a82c8300f04,0xd51820377b828ea9,0x335820eac9aa3351,0x4608e8eba9a68cd1,0x47961319affe585d,0x60da034984cd6684,0xd24924912b048949,0xd4897426b0a53489,0x493a8958448944ac,0x2c56942a29d35066,0xc6cdad9aad7c4e66,0xd6c66bb492592cb2,0x412c96ce675912a0,0xad259659640244c0,0x8944c84032940a0c,0x18d830cf0559e0c1,0xbf13998d76001800,0x4500c18020b8fc09,0x4444405102502c15,0xc0040324246820d1,0x8de11fda33ff466f,0xe8c19e128f9ace68,0xccfd2144828ae375,0xeab00aabbea550a9,0xd0b0b00aa082c141,0x2afed58fbab5b56b,0x7e945d539ab54f56,0x57e00940030de880,0x6204b8b87c682b13,0x9001a30060820829,0x60ac13211482cc9,0x47283e63663867f2,0xac7e60be6b39f2bb] := by decide +kernel
theorem a73 : Q 584 [0x4,0x4a44a44a26129129,0x40dd275449d49d40,0x29529d4064a0149,0x46ccbcda539b4ef3,0x68ceb072cb9b29f4,0x66be924924895824,0x4a44a4912b0a9129,0x244ac2244a256162,0xb4a1514e9a83362a,0xe6c3dcd57fe27336,0xb6335d8006001140,0x3060082230010251,0x4051001008940b0,0x97001124246820d1,0x8fe11fda33ff466f,0xe8c63e12c79ace68,0xccfd2144828a0b42,0xfb00aa8a9d17d4aa,0x153a161601541058,0x28255fdab1f756b6,0xacadfd2c3aa7356a,0x9eacafc514584b8a,0xa8aa8a0aae8a4aa2,0x92294c5f605e2aa2,0xaa88b95298aabb3c,0x554554914154d17d,0x165f457ed3e8a2b5,0x4a6a9aa94e109aa6,0xbaff6c38abb0e1ee,0xaf72bfb0ce6c3adb,0xe57fb6db3a482ee,0x6712cbc8c2f66712,0x4a20924820a2ab77,0x541eb1bd611e23bf,0x3da7ce7835dedb6c,0x4e87659e75178111,0xed9dc2b843e26d24,0x121cae88d06238dc,0xad7623ae7a8ca9f5,0x3f39820820b3a820,0xeb29b46744d47549,0x8302704d51820378,0x3828ea9375822304,0xd519a8a3067475d4,0xd3599e8a307f09c1,0xdc1658eec0f96175,0x83680d2613359a13] := by decide +kernel
theorem a74 : R 592 4 (p [0x36db674905dc,0xcecce2723b338925,0x1049c0828aaddd50,0x7ac6f585b88f3769,0xf39e0d77b6db13a1,0xdb6b73a8bc0ed9dc,0x2b857e26dc0e95d1,0x1a0c471b95aec479,0xb5196fea7e730410,0x4164107594da33a2,0x6a3aa4c1d41068ee,0x9aa304060a3aa8c,0x111826a8c1451723,0xa3aea69acd745185,0x384e13e0b2c87613,0xcb0bac1b4069309c,0x67cd09a25225644a,0x261291289503f49d,0x51148944a49d4027,0x5275000a500a4a36,0x65e6d29cd8c79b5b,0x587967cd94fa335f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36))))))) (A (A (A (A (A (s a37) (s a38)) (A (s a39) (s a40))) (A (A (s a41) (s a42)) (A (s a43) (A (s a44) (s a45))))) (A (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))) (A (A (s a51) (s a52)) (A (s a53) (A (s a54) (s a55)))))) (A (A (A (A (s a56) (s a57)) (A (s a58) (s a59))) (A (A (s a60) (s a61)) (A (s a62) (A (s a63) (s a64))))) (A (A (A (s a65) (s a66)) (A (s a67) (A (s a68) (s a69)))) (A (A (s a70) (s a71)) (A (s a72) (A (s a73) (s a74))))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk B p11u2d2 p11u2d3 596 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem a0 : Q 0 [0xd75d,0x7591bcd477b49ea9,0x3953ea7bd43dfa88,0xf597beb7bd5261e7,0xd4f623c1a8e2783d,0xdca9fe732791d4e4,0x693953c8e55ff3f9,0xa4fd7f3a17b2cb3b,0xbc6f877d93db3bb6,0x7c6b309b6f555b21,0xd764f6c873d9b567,0x43a07871c37fe30d,0xbb3bba1cefe673d7,0xf186bd9a1cce7af8,0x3ddca9e86e0fff1c,0xd3fc734fa1869ec6,0x19fb1f4ec7d3993d,0x8e60fd3967d8e60f,0xf3b1865c31f41fa6,0xbd8e9ae187a0f85f,0xe9af3bfa0f9ee5ef,0x41fa1bece9ae177a,0x1b85be9af3bfa1bc,0xf5fe7437e9cabe55,0xff3e9fce64f43799,0x3fce64ff3993859e,0x60e15f983cabe60f,0x327983cc9e60e157,0xa7851c27f30709b,0x84bc24e11f08bd09,0xc21e10799383fe64,0xf2af993cc9c1eef3,0x77bce46f3f9bcea,0x732779d4e54ef398,0x3839c1bf31706b83,0x3de72f798bcbde62,0xf2f7063cc5cf60bf,0x69cbde27539a7d4e,0x54f34fddfce64f23,0x91cabe64ff3f9fce,0x64ff3a1786c37e30,0xdace55e1b3dacc37,0xd30dcac360b70578,0x6d660a70d9ed661b,0x4f86c12e1bf1823,0xc37bbf186c10e07f,0x91f8fa72afa8381d,0xd67387e9cabd6723,0x957cc9e65f32f037,0xdec0cf7b02fdefe7,0x7bf9defe7ebbdcc1,0xc0ae04f98b811e62,0xf2f701fcc5e5ef31,0x7f9cc7e62e7b993d,0xd1c06f34f97bc4c0,0x5ff39a7fcfd734fd,0xdcc9e7eff3993d4f,0xe732ff9cc9e65f2a,0xff9d0be64e0279dd,0xe7601f9dece84f3,0xb3dece77f39dcf9c,0x2f3b007cf9e83e0,0x79d9ee83f3e797b,0xcf9e83f43d9d09e8,0x73d7d9d0fe743a1b,0xcc9e87387a1bcc9e,0x87f3997fce85f327] := by decide +kernel
theorem a1 : Q 8 [0x8b45d0d163,0x6745d8d17639cfa2,0xcf72f745cf9e77f3,0xbf1afa2e83e8b459,0xee77f2f745d07e87,0x63a1d8e73f439ebc,0xbde874d70c3ceec7,0x3bf9dcabe5ee09f9,0x7b80fe83f2f798fd,0x7c6aec9ed93db2c,0xb2c86ed09dbab2c9,0xec69e34764f61b19,0xfb27b498cdd93db2,0x7b6436ca2cf73bf4,0x9b27bb6d09d03f5a,0x7d07c2fe1b98b86,0xe62f3e749a4c65e9,0x31938c7e5ee317bd,0xa4ef630f499ec60e,0x2ff498bdd272f749,0xa4cf76ff137891e5,0xee1ffbd871ef61e7,0x177eee5ee127c5cb,0xdc12f7b0638b9e55,0xf2f797bdee63f2f7,0x16fb27b3d8b5d93d,0xb27b6596437684ed,0xd5964f62cf163b27,0xb0d9ec57e2b764f6,0x8b3dcefc55ec9ed9,0x3d8a9c53ec86c52e,0xca2d93da4cf76ffb,0x6d09d03f50dfd07c,0x23e1b98b86e62f3e,0x7b6db451f6f8d661,0xb143da7b65acc476,0xda27fb437686c4ef,0x69ee83f689bedf1e,0xef76cb9f388fc61a,0xfa1b845fc60bff1b,0x2e77f3e79eb88e54,0xfe313380de83ecb2,0xceed93db2c86eda1,0xdbadac897e70e257,0x64f6c893d9b6da1d,0xa247b687bb967cfd,0xd93de0e63eceefc7,0xbbddd0e678367674,0x270db4c3734fa184,0xc26130988fd168b4,0x5a2c46e133da8c26,0x139df84d9613b184,0xd1739f099ee5ee13,0x65d0e8739f9cfa8e,0x874d70bbd0d173bf,0xa1cabe5ee08797be,0xcd47ebd9d0bc45ed,0xb99eedb67b99889d,0xb621f6dd0db72ef6,0xdd03c42f74f107b6,0xcf740f103b6e7cf4,0xfa1d03c3ff40fa1,0xb87de667b89cc7e6,0x73d79f3cce8739f9,0xcfc4e673d7a1b85b,0xe671303fc4c05f43] := by decide +kernel
theorem a2 : Q 16 [0x13098,0x4c27d345a2e60f42,0x751a2c26407098eb,0xc276309a2e73e133,0xdcbdc26cba1a2e86,0x8b11b84f76a309f4,0xe64f3b45cb3e772a,0xff9f4fe7b351faf6,0x7327b4f769ed67bb,0xb4f61b957db30779,0xcc9ed3ddb6aced0d,0xda8b983d09f476cc,0xc7ff686ed45da317,0xb5676a2db77b6dd8,0xe60e1b7986ef73bd,0x48cfaeb4afd656ab,0x51e8d267bf5ea3f7,0xd474facbdf5bdea9,0x3187ea7b11eaa397,0x7a4f549ca9f5ddfc,0xe64f2ba9cc9e5693,0x953cae55ff3f9a4f,0xd7aba17b2cb245f6,0x4f6c915d93d913c8,0x8e1399eacb27ba97,0xda397667cf3bf646,0xec8a9ed13fb224f,0x9cefe81e207d43d,0xec873ed13b90fe84,0xe139cfd03c86fa87,0x9c85e4270cb855e8,0x1e0e705b815e7ce7,0xb3d907cf64172079,0x1c7fe3f73d8e7c7,0x1e7b9df8d7cf62ff,0x3d8a7c7de3e79df8,0xf7c7ae3cf0c7853e,0xe9e0df057813c02e,0xc9ed93db2cb2c86e,0xd09dbab368f1d93d,0xa2e77ec9ed2731f6,0x4f6c9eea5f6b28b6,0x526cdac84db7ab34,0x1f0a386e62e1b98b,0xceed1dfdb6dab30d,0x86c76f69ec75e1b1,0xd386ed1cf8e5c71f,0x686cf7387a0f86c5,0xee1b14b86ed0d89d,0xed9ebb2e7ce23b69,0xae13f59835c19eb3,0xa0fcefd6774f1c38,0x31d6637f023803d9,0x3db27b6596590dda,0x13b756593d8ddc6d,0xec9ed167b967cfdd,0x93da4e63ec9ed93d,0xb21b3dce1d16ca4d,0x9b6d09d03f559d8e,0x60e1b7986e62f3e7] := by decide +kernel
theorem a3 : Q 24 [0x597bd963ef658,0x7bdfcef7f39cfdec,0xf7f3bd95fcaef317,0x2b7cc5e5ef31797b,0x959e62e7b97bcc5c,0xabf34f97bc4e5ef3,0x9f89cf5fe734ff9c,0xc9ea7f3993d4e55f,0xf3997fce64ff3a17,0xfce85f42f2abb6e6,0x6db99953db73072a,0x3b6e86dba9b6e81e,0x53f6dd03ca6f40f3,0xd94be81f3e7293d0,0x3f1740f99cf5e67b,0xb9f3cce8733aebd4,0xe6743728fcce55f5,0x39ebcc9e86f36f99,0xd4e65f539ebd0e7a,0xe5177d943df77328,0x3bee60f737dd4df7,0x239b7bee66e4ff27,0xbcd1e5ce4ef9a393,0x9c9befbc5cd1f166,0xb9a3d57e58e4d7d5,0xd13c99fabc5cb1e4,0x736f963d3fee64c7,0xb9cabea732791cdb,0xe4736fb9cb3ea736,0xfa9cdbc1041041f1,0x821b06e6088cb78c,0xaff147560a2c125f,0x82092dc10d824af0,0x4466832bf0513582,0x8b0494e0f8c124f8,0x32b341468de8dcc1,0xa19b73b9925cdb99,0x6ee6b3957cafe65f,0x46f997cafee7539d,0x382ab95fdccb62bb,0x9c8e6df2bf997caf,0xe65ec9ecf6cb21bb,0x48ee13b75233b2c9,0xed9b477eca2d949b,0x27b648aec9eed1db,0xdb30709ce7ed247e,0xa30f64f76b213117,0xeac869c2ce1b07b8,0x6c0de02765964f7b,0xbf1acc8de1359eb4,0xaf65922fb2c915d9,0x3ddacd0d9197b368,0xa3d909ccc44fab3b,0xbb450fe3a1384c46,0xf339ebeb2a795921,0xc33e15ff183bfc60,0x67a186c37e30d86e,0x60f2afe986e561b2,0x27905c36b30dacc7,0x6e1b3d8d9c363270,0xdf8c37e3143f8f76,0x23f10fc8fc7d3957,0xace46b3e9cb3d672,0xaf95ca9d672af02f,0x807ed9839ee7ef69,0xed67307ddcfded3d,0xa2e60f2cf9fbdb30,0x779cc1e64e47fb4f,0x7691ded5991bed0d,0xcc1e55e8bb557691,0x1c81f686ed45da31,0xfb5676a2db6f359d,0x8e60e1b7986ef73b] := by decide +kernel
theorem a4 : Q 32 [0x69a69d9cd36d36,0xdb596e53af9a2384,0xb70a8cd099a75734,0xd3a79b6ca6ca7473,0x4472ff361759a133,0x6d39f9cdcdf1dae5,0x72b8657f0a8cda19,0xa1eccf2977ed7e39,0x4cae1b2e79aabf1c,0xe9e5fe55f95fcf9e,0xece4cfb598dd66ec,0xe1c5cafe470a8e17,0x2a7376672fa7fcbf,0xdd72ff98b820832b,0x4460820b20db8ca,0x33951d4159827275,0x59c7c11182717041,0x3878369b28ce544d,0x6084c195cace0e0b,0x2233d8ce57539d38,0x22346570b9d382cc,0xaf760cac166d72b9,0x58ccc68cac164dd5,0xe21b19cd3cc73319,0xeaf1e7560a2c672c,0x719e0d145145109a,0x21337f82c060b01e,0x2d11180d268ea8e2,0xd14716884e146068,0x80f06888c078b475,0x44268d0e1198cda7,0x2ef01a4d1c1c25c7,0x29e2e072f729d0c0,0x78345ce7d155d0e7,0xaf03c58cc078b19d,0xce078b44d703c5c0,0xe260349c2fd70c4e,0x5df44f8618657088,0xcc6d387999c2db9b,0xfc20b84178385570,0x9bdde66ef844746f,0x373c3c9b7e1a07ca,0xfe105c20b35c3447,0xe5a72336bc33311e,0xee6fe6cf84460b69,0xc2e74f0cada74773,0x1cb1f066c786672b,0xf318cda72ef05b4c,0xc72b69d1de57e5bf,0xe5a60b89f3ab99d7,0x5c672c7e416d3a37,0x9ac16d369d55c178,0x3041065744735f82,0x230656082c82abb5,0x96d12da3a82b304d,0x6e088c13578209a9,0xc134f9a08cc1469f,0xe0f2c195cacd2f6b,0x347832b19e2cc6d3,0x6560b223dd9a687,0x5131b4d195c2e54,0xe696ded7e319cd3c,0xc73319cb1ed66396,0x3834319cb1c67833,0x4d34d36e66becb78,0xcb7334472ffc61b9,0x9b6334cfe69a6773,0x4cdf29b2999cd11c,0xbfcd85d66defcd32,0xf9bab94d94cae6ca,0xe195fc37336cce5b,0xb9dcea0f2ff997ca,0xfe65f2ffb996c577,0x391cdbcde9cbfea7,0x2bf919bd3b9cb3e5,0xff32f97fccbcc9ef,0xb323beee6fbb998f,0xdf67b997bee466b7,0xd98dcc5e62730fbe,0xcc2e60f3039ecbfe,0x5f72f7979cbbfab2,0xeb973f57bb2e396f,0xe465b7997931ee72,0x3993dce55f32f993,0xccbe7af73957cabe,0x65f32f0d86fc61b5,0x9ce1c373075986fa,0x61b9586cb5e5a70d,0xace70f4279fb86cf,0x6b32cf86f161bc58,0x6fc7bba13cfdc367,0xbf186f16d391f8fa,0x72af967cfdd672af,0x91cabe64fd3957ac,0xe472af59cabea753] := by decide +kernel
theorem a5 : Q 40 [0x88c111820820,0x82c82ce32a32a3a8,0x2c822343fa1dc111,0x822355a1bc164467,0xb0588ea73a704468,0x88e173a7059119ec,0x11182088c167111a,0xac160a2230590590,0x5666ca8c28ea0b6c,0xd7de21b05cc5f9a0,0x782df78f2fb05160,0xb9a382e61e0b058c,0xc165343382d1685f,0x5c0c1703c182c47,0x3c582d272bfc5e2,0xd0ae0b29e2c168b9,0x7f82c1623c5c0f16,0xb498ce69e0ba1cb,0xfc670305c0f060b9,0x63c0f1633c1cbfcb,0xfe53c5c0e5ee5397,0x3cf9ca4f03c5cbdc,0xace5355cf9e74f03,0xc594e078b29dce07,0x8b95f9ae078bc59a,0xe0731781e2e173a7,0x81cc5f1751f04460,0x88c1041041641671,0x951951d4164111a1,0x3d08e088c111aae7,0x4e0b2233de283f04,0x46888e166b059119,0xec11182088d56837,0x59c410588f16888,0xc164467b0590681e,0x6ca8c28ea0d11cd2,0xfbe21b05cc5f9a07,0x82e68f8f33470516,0xb9a382e61e8a28a,0x28c2d1498af901f2,0x385a22301c2d111,0xa30b45185e0d05e8,0xa4e146068a22385d,0x57d13cba29385101,0x82c070b469fe0385,0xa32b84bde2bc5c0e,0x5ee53c5a223499ee,0x78b1594f1689ac0,0x70b46e703c5c0f16,0x385c0f16088c468,0x270446088c104105,0x9059c65465475059,0x44681f40b822304,0x46ab407e2234039f,0xfc11182c478b3fb8,0x22304467ef3f3820,0x88c164467b34fbe0,0x82c111a22385d57c,0x1641d4d051851d41,0xe59a5e7c4360b98b,0xf340f05cd1f1e668,0xe0a2c1734705cc3c,0x104195820b20b20c,0xac111dacb6896d11,0x1836827d70413e78,0x2c827c7044668233,0x5135836832bd776,0x69cfc144c7834446,0x9395383e334cbf6b,0x9638ce69e639639a,0x657b5dcd1c198f57,0x239e383e395eec67,0x2c7b598e58e09ac6,0x72c719cb1d96593d,0xfb2ceed93d9edcf5,0xe1391eacb27a7659,0x3cfb27bb599a7b27,0x9766d39bcac272c7,0x363eb31f95eeed2e,0x7cb1e55e139cfcb1,0xcf1f3ff9fbcaf77b,0xb9a7935e58f34f25,0x3cd3e69ecb2ceed9,0x3db2cf8d66136deb,0xab27879c39dfd93d,0xb277766d59d0e81e,0x93d7c676f64f7439,0x67b3bb49eee63fe3,0x66873349eed9ddd0,0xde89fe369f8e2743] := by decide +kernel
theorem a6 : Q 48 [0x410547e,0x88c151b82230590,0x59517a89d131a3a8,0x2c82239a38294f4c,0x7a4fc164d45f832b,0xfc58289ac164fdf5,0x5f0593eb9e9c1644,0x677734eae09c5d1c,0x5d1bcdce8eb0b358,0x2c9abe9fe0b27c73,0xcf82a1f11a85cd3a,0x3d1bf568e0e8dea0,0xf475859ac1e5a81f,0x96698de8de5af95f,0x95fe8df40f95f93f,0xe8df2bf75826b95f,0x9ae57f30f1188d3f,0xe2355a7dc467b4f7,0xa79f169df859ac46,0x7b55a51d30e93711,0x9ed18e8b711e2d0a,0xe23859ac467b3f3d,0x57d3ae9cf11a71d3,0x7e9b7c5a6be166b4,0xd3f2ccfe62f97396,0x9f1657797394ff16,0x4f7973e2dd64bf35,0xe2cd78ba8f822304,0x460820820b20b38c,0xa8ca8ea0b2088d56,0x99f059119ecd4cb8,0x22305e2c111a2238,0x5ce9c164467b0447,0x34704460b26820b0,0x511182c82c82c9a0,0xa30a3a82c9a627c4,0x360b98bf2db05cd1,0xf1e668e0a2c17347,0x5c2c155820820aa,0xc11182ab04465bc5,0x1c5155821b055698,0xf4c382088d569073,0x514e094c155a2abc,0x19ac10d827cf0446,0x9f1c1119a0a3ca2,0xab069fe699dcb72e,0x729e2c572e734cce,0x5bb994f162b91821,0xb119eca72e72d8ae,0x5ce09aca72e729cb,0x9c4697f11a5dc46a,0xb4b788cf69674afe,0x2d2af0b11a53d28e,0x93f49b88d15e89f1,0x1e2c4683785a0bc4,0x67b4979e7c473d73,0xa79c3f166df859a9,0xd24e60f973cabf16,0x567973cf5c467b3d,0xe2c9df2e7c592df1,0x78b0446088c10410,0x41641671951951d4,0x164111a47d22e088,0xcd487822305d4c11,0x1a223859ac111820,0x88d5690734105828,0x88c164467b059075,0x341461475069fe69,0x9bf10d82e62fcd03,0xc17347c799a3828b,0x5cd1c1730f64f6c,0x9ed96596437684ed,0xd5964f68ff47bb27,0xb0da3bd93da2e59e,0xc9ed267b473b27b6,0x436ca2d9499ed93d,0xdb684e81fa9a7e83,0xe4e70dcc5c373179,0xf39a8df34d34d46b,0x9a1b2de32a33cd11,0xd67f184d66a2cd46,0x3a2fd16e69a8af45,0x3a27cd0de22355cb,0xff185d66a2cfbf7b,0xf36d36d94d94e8e6,0xcb1e195fc2a33427,0x2987cb72e759967e,0x5333a25cc1e6aad6,0x688f97f95be57e52,0xfacf937cb62b75e2,0xdd66d8e5ff8b2dcb,0x9e175c2cd66d8d10,0xf55f97fbae5ff51f] := by decide +kernel
theorem a7 : Q 56 [0x152f896db7884,0xcb6a8fc4b7894f91,0x5e36b543ead4ff88,0x4ed6a77c6d76b19d,0xac576b2ddccb6db2,0x9d4cb6132ddccb65,0x3a996c5773d198cb,0x62b2df4dd7fbedcf,0x7e58f93963e4e58e,0x1079a79ce58e6ba6,0x921d23b59d23ba47,0x73ba42633a4c6a6f,0xa47748ee91da99e9,0x98ce921d243a487,0x3ba5b633318eec61,0xb1998fe633798cea,0x77341cede67f3779,0x6fdcc98f7339dcd4,0xbf32f75822311820,0x82c82c88cf78caa4,0xf465475859ac1641,0x1182088d5697f059,0x351be082c144460b,0x2233d82a3704460b,0x2ab4b782c88cf66a,0x33e57da383954ae8,0xeb0b3582c88cf60b,0x20b26828c28ea0b2,0x6993f10d82cb2fc9,0x55c16517c7975828,0xb059ac1751f04104,0x472b05905995eeed,0x65b523a25b475987,0xd2bc164151f820a8,0xdc11182977059341,0x198289ac16416656,0x7bf05934ece0a263,0x69a3a82ccaf760b3,0x2bdd832b11ca9cd3,0xafdaf568e2cc6d34,0x7585ca9c1f1caecc,0xe6991ed7e319963c,0xc73319943ed66375,0x8343199ac6783659,0x659f1acc26dbd695,0xe233db29f76594b7,0xb27b46bb28676616,0xcb3bb67776b21399,0xeacda63ff1cabc27,0x39f99cf5c467b3dd,0x4ca0fe391bafc753,0xa9e38daf12df8f10,0xde2fbb9cb5f115ea,0xf145a8bd3df896d2,0xcf886cb7896d19f8,0x88d0bf88acd78a2e,0xd67b7c7c76bc6d67,0x5fb5cacdff37f15d,0xced7432ddccb6b32,0xddcfc663f2daad67,0x2af96b961e5ae547,0x96bdccb62bb996ec,0x72d7a996ee62bd5c,0x2e54e5bb1dce59f2,0xd735cb5ea3f2bec4,0x73a794465b7dcae7,0x4f288f17daae74f2,0xdafb98382df7539d,0x3cafbe5f7239b7ca,0x13119ee5527ca5b5,0x23cb8ace5b717ddc,0xc172f3a39426a274,0xf3cb8a57e5b71941,0x72f26b94265b3d7c,0xab32dca0b8797d96,0xdb78bef10d82ef7c,0xb6f86fbc797de28b,0x5bcc170b9447288,0xcb72b94478bed573,0xa796d7dcc1f1b9ca,0xfbe5f7239b7ca131,0x19ee594b72e2db96,0xdc6505bee5dfcbee,0x50998d3bf2e29579,0x6dc6505cbc9ae509,0x96e465b6d96e505c,0x22b7996d578bef10,0xd82ef7cb6c16fbc7,0x97de28b05bcc170b] := by decide +kernel
theorem a8 : Q 64 [0x14acfe959bd23ba4,0x773ba4263ba79a6d,0x7ab597ac9e9a427a,0xb1dabde9e69d5dae,0x9b5cee9977aabe9e,0x6d63b1df38eac76a,0x671db2f969e3ab75,0xa0e5cf35fc9e6e5c,0xe4ef973ac7cd6739,0x739ac90992132492,0x497497493492426b,0x1758792137516484,0xe179921324264d21,0x3d5ba4c24baeba49,0xb6ba4986551a0d47,0xdb51c6f279b9a393,0x9d46739a39add45b,0xaebb4bb4ba13a516,0xe84e575d45ac1d5f,0xee8ed5eeeba13b53,0x6ea2e9769769553b,0xa1394663b75963b5,0x33bacb9bfcdfd36d,0x3a516fb41bee67f3,0x7796f937c27efb39,0xbefb72f775c308ae,0x1e614d80c17082f4,0x7084cc6d369abbe1,0xe614dc3084da62b8,0x6062b058ac17a315,0xdcc67c82f9d582da,0x7cd8dd683c5ce5e6,0x9f9bc584de5ee73c,0x59af166b2426484c,0x924925d25d24d249,0x9ab9d5be484e9b1,0x92137516484c9099,0x34eac975164c2136,0x9baeba49b6ba4986,0x551fed47db51c6f2,0x79b9a384bd46739a,0x39add75d56bbb4bb,0x4cedd09d2ecaebaa,0xcf76d6ed33b74274,0xba2b7486db6dd2a9,0xf7652ddcc86e8acb,0x74cedd65cba32df4,0xee6ac775a0fb71b9,0x63ce3e58e4d7963a,0xafcd6739639add75,0xd9dbb4bb4bacba67,0x6e84e575d55bbaaa,0xf769769553ba1381,0xbb4aa7dd75b76ca5,0x3a990dd6dd33b75b,0x72d796bcad381d4f,0x56839dbc6f572df2,0x67845f5673d5e4e9,0x6eeb34d34d94d94d,0x84d85a6684cd699b,0xc9b29a0b361d19a1,0x3945729a2bb9e8c6,0x6682f98747cbedd6,0x83c5c6e69f9bc584,0x3e5ee73c59af166b] := by decide +kernel
theorem a9 : Q 72 [0x75,0xd75da5da5da5a6e8,0x4e575d69bbcbb4bb,0x4cedd0982dda4574,0xbb28ad573b19bb4c,0xef97d82f995a74a2,0xe772b4c1693799ed,0xd683c5c6e69f9bc5,0x85de5ee73c5e7bf1,0x66b5dbe25b6de213,0x2daebf12de253e45,0x78dad74fab5cfe21,0x3b5ae5f1b5dac676,0xb15dacb6fb2db6ca,0x7532d84cb7732d94,0xcb62bd4b6632d8ac,0xb73b75fefb73df96,0x3e4e58f49f96385b,0xe69e739639ac9098,0x4c925d2426e92133,0x4909921326959f92,0xea2c9849256ee484,0xdd9d92137516484c,0xdd19213749749355,0x2f4930caa341a8e3,0x6a39dbe4f365170b,0x3a8ce66b35924921,0x36dba4b6dd25b669,0x2db256fe492b7724,0x26b3725d24564baa,0xd725d9d92696d51e,0xecec873b7676484c,0xd6996d71e4324565,0xb977a0fb71b977e6,0xe5df377287857e5d,0xe73359add75d7690,0x9a2e9765a6c6ead7,0xdd1dbb4cedd09d2e,0xf2ed2ed33b75b74b,0xb296c76b3779c699,0xdbacb97478bef568,0x3edc6f579bb9941f,0x56b87d5d05e466b2,0x49256fe484c95bb9,0x2137497493492427,0x2efb5acbc97560e4,0x98da64baacf265de,0xeaadc9099ad3b5a9,0xddd9ddae5deeaa9c,0x9099ba3b5adbcc64,0x98ed6eb41f6e3793,0xc9d6eb64ff0ab9ac,0xe66b3584c26b6709,0xad7c268b09b4c27a,0xb59384d16aff09b4,0xd5de135abcbbd69e,0x1369ad1d4decb69e,0xadd683edc6eb72b7,0x27b853cd673359ac,0x9099213249249749,0x749349a756484dd4,0x5921385a6484c909,0xcbbe925d26125d25,0xd24dc69261954683,0x51e4d47397973e6e,0x68e147519ce68e6b] := by decide +kernel
theorem a10 : Q 80 [0x820820,0x83882c2705104195,0xcad83e0820b38826,0x304104d051051056,0x6636038263c79118,0x3ceacd75a0e61f39,0x7987e01e61f36797,0x3949f11e73987e6d,0xd82e2b298acc60b8,0x182c66130584c660,0xb31b03cc66331b0c,0xc6330998d919b01c,0xc66331c0cc633099,0x8d91998e4633e188,0xc676331bec677b31,0x8cea7030d8cea6f3,0x99b98f46eb41cede,0x67f4b796fccbca3f,0x4b739d2dd7ff4b7b,0x5bc8619248551406,0x2bb0914184c21390,0xc9cc55370586122a,0x3345f7c867321553,0x6280c574173b84c2,0x1314105eb0984272,0x2b05762edc506022,0xc161928b0c95575d,0x5fec1739705cedf,0x279b05869d367305,0x9ac166b92430c90a,0xa294c57612283091,0x5b6e2fde45f7c864,0x560a2b848a8cd057,0x1581c15d85b15aeb,0xc506022b55c15c85,0x5818a0315d05b4e1,0x6c57a314105eb011,0x5aac5828ae16c515,0xc2daaeba33fdf6e7,0x2e33cd8ce6ee330c,0xfb0ce633358ccd72,0x45fbc862fbe4322a,0x28aec24506132186,0x18e2ac38298c16d3,0x848a882d273431c8,0x5561c318ae82da72,0xd6635cb8a082f580,0x98e570c72155870c,0x62ba0b9dcb598d7c,0xe2820bd60263958b,0x531cb58a6396b55,0xd75d7fb95fcf7e57,0xf9395fd6e57e1979,0x7f9ce57f7c795f9a,0xe1857bf0f30a6c06,0xb69c21305eb084f,0x991c29bf9c20b69d,0x4d79f084c1693a9c,0xc7e164c70b0cc60b,0x6998d7ae0bd4c72b,0x19f20b69f3ab05b4,0xf9d5a6d168b75fef,0x17dbadd6bf1618f9,0x7b9cf177c7c59ae1,0x84570f30a6c060b9,0xdc21305c26369b4d,0x79f0f30a6e105c2c,0xb4c570c0c560b9d8,0xaee60b158cf905b4,0xf9b182f9d582da69,0xb45a2c16d305a4de,0x67b75a0f173979a7,0xe6f1618797b9cf17,0x9f7c59ac90992132,0x4924974974934924,0x26bc75df9213a6c6,0x484dd45921324264,0xd3ab25d2610992eb,0xae926dae92619547,0xfb51f6d471bc9e6e,0x68e17f519ce68e6b] := by decide +kernel
theorem a11 : Q 88 [0x10c22b8798,0x58bf082e105eb0b2,0x6369b4d8af0f308c,0xe105c2d315c23315,0x82e105eb0aac67c8,0x2f91182da7c82da7,0xca2dd683c5ce5e69,0xf9bc5959cd673c5a,0xef166b1451589e28,0xa2d2c55588e2c2a8,0xaa9a29228cc51455,0x4554662c2a8aa8cc,0x5245198b4b158ad5,0x15534531ab4b5416,0x2f2298dda5cb5c55,0x4674ba55058bcaa6,0x82f514c7ce8dd683,0x97fccfe5ff2df97f,0x957eece7397fe4e5,0xfebb97fbac020803,0x24004500c001030,0x2c8c311186e20200,0x2011816412084c1a,0x188806220118602,0x83460b826080932,0x508a0d18da33b747,0x368d49f92ab9ace6,0x8d7ff6db665d2410,0x59ccecce6767723b,0x3399d89241075b83,0x6484c96583a82ab1,0xd93c83cbeddd507a,0xc6f5cdeb52755953,0xcd75a7c1d7fc5145,0x145745749628a0a2,0xa8a2b0fc515d15d2,0x58aa8aaa2282ab09,0xc515d15d54554555,0x114154515ab0315d,0x54c7484c505d6592,0xc96aa24bc4960b21,0xaa53555e55358683,0xedc6d879b61d29e5,0xae547619cd8745f6,0x1dadc10410416410,0x9e20b0fc14410599,0x5ce1c1671b982636,0x17828caf06c1f041,0x64164d951b5a20f8,0xcc6c0f059663c791,0x1ccf9d59aeb41cc3,0xe3730f95bcc3ea4f,0x2e729f9ace730faf,0xfe676d99ccece920,0x93996670fb60d921,0x3251043799ccec4e,0x41c1bc1b24264b2,0xd14982ab249e41e7,0x56eea83d66bfae6f,0x5c63aaca6e6b39cc,0x3d77186f248ec764,0x545151808b218cc6,0xc2f9093184e3b0c7,0x507114c72130990,0x582a301165ad5618,0xae8a637427017596,0x292f114c73114c6e,0x35466a8a63e7570d,0x75a0e57f33f95fcb,0x7e57f4a795f94be5,0xfe7395ff6e57f5ff] := by decide +kernel
theorem a12 : Q 96 [0x249,0x2492592426e92e92,0x6924b2db9c392c8e,0xee64bacb9db29c9e,0x646492c84cf64dae,0xd2e926cbcb2d267b,0x25963bd586f9c796,0x5bba341e8e375ba6,0x7e8cd72e72d3e8eb,0x4f2e75d92cb24924,0x925d25d24d24965b,0x2bd94e492db259a5,0x664f24921325d25d,0x24d97965934eac9e,0x71e5dd1a0f4733fc,0x4fe4bf477af97396,0x7f47627973ddde43,0xc9243ec84582833,0x42cc864e60ac7782,0xc1619a325e433990,0x8ac6f908a0b908a0,0x82f59a1664160b05,0x6022c80922c3058,0x63a0b4182e72e0b9,0xdbe4f360b2cb9ace,0x60b5d82cd7248619,0x21a5c158b0506685,0x98c9f9192f219058,0x2c14573415c1589f,0x5908a0c06155c15,0xc845623d2e06282e,0x422820bd616e1d18,0xb20248a2b828ae3a,0x3341f6e72e33cd8c,0xe6ee332c79ace633,0x5d8ccd7efb4bf497,0xefb0f0c97e92e5f5,0xd647b1ffd25fa4bf,0x496c6ff6125fa4b6,0x2ffaed2fda5fb4b6,0x23d2c564bf4972fa,0x532592c963325f24,0xb0590c97c32592f8,0x64ba4960b25f24b9,0x417a92e9e6d96ba0,0xfb7397c9e6e5ae58,0x796b9ce5af45f96b,0xaee5ae6b92327e43,0x192f219191f05828,0x334861863828ce0a,0xb8298c16d39a18e,0x4228ce18c505c845,0x417ac06195c31c3,0x1c38314670c6282e,0x422820bd6030cac5,0x90124531c14c71d7,0x5a0e57f1b95fe4e5,0x7f5b95f95fcd6739,0x5faee57e6b861643,0xc3cc2c7f8417082f,0x5859e64708cd8cf0,0x82ea7082da75362b,0xc2c98e1c18ccc60b,0x8417ac32b19f3c88,0xe660b69f20b69f28,0xb75a0f17dbadcadf,0x16577359cf16bbc5,0x9ac563b8a28a28a4,0xbf556378b0aa2aa6,0x8a48a3319b19c514,0x662fb0f2a8aa8cc5,0x245155155198a2b5,0x4554d1515497caa3,0x317914c6e325cdfc,0x96a8cc974f28b541,0x62f2a8cc16d3149e,0x6d75a0e5ff33f97f,0xcb7e5fe56facf9ce,0x5ffdb97faee5feeb] := by decide +kernel
theorem a13 : Q 104 [0x124ea59249,0xd44a751212752492,0x75129d44aa93a912,0x4a75124acc0aa9c9,0xd44e59aa2d2c8693,0xae84d3aecec1a298,0xd5198b0ca839667f,0x2cb7e52efdace72e,0x4e5667cbfd769275,0x225249d44a751212,0x75249275129d44aa,0x924913966055492a,0x8aa90d2a33161068,0xa898de72a0e599fc,0xb2df94baf6b39cad,0x4795aff2ff5d9249,0x21324926975d0992,0xc9ae921324925d25,0xd0992c80c9249749,0x35175d05a2339dd2,0x6eb0eaa33da8d06a,0x38da8e5be6572e7e,0xace6a36bbded7600,0x10003403043412,0xd00000d00aa21a0,0x9000068045848625,0x55161a09546621a,0x76a82c5861a8ea0,0x907470a0e199fc32,0xdf84b8f59f39c2cc,0x797faee175c90984,0xc81c85b9eaa2a301,0x1643198dadf09863,0x920b0531c04590c7,0x9f7870914c6336b,0x3c0496618e0b0546,0x22c243f652d8b2d,0x6298fd14572d66b6,0xe6fe8395fccfe57f,0x37795fd27e57e5bf,0x9bf9ce57ecbf95fd,0xe9cd34d34db99a5b,0xc65b99afb97fe30d,0xccdb19ad5f34d365,0x3656ab9ad4f97f9b,0x9acd759a6ca6cad,0x4737570cafe1b99a,0xeb2ddcee72ff95fc,0x37391ce9e5ff732d,0x8aee7239b7cbfe65,0xf2bf997cbfe65f2f,0xf997b4fdf6d377dd,0xcda5efbb9bee65ef,0xb919adf67b693b47,0xda2ed0f683b3fdf6,0xcf7677b39cd6cdf3,0xdb35f56ccfd5b31d,0x97f2335b2df7773b,0x9d41e55f32f997c8,0xe78f3a7997a97ee7,0x239b7d0fe65f36f9,0x97d13d244a251289,0x5912924122495896,0x5656b4897595ea72,0x96259589653a894e,0xa241a2558965626d,0x4eaa53a890689612,0x8b2894ee82128d41,0x9b1b37266d6cd35d,0x1bcb5e6d69e8debb] := by decide +kernel
theorem a14 : Q 112 [0x8944,0xa492c9244ac12249,0x6fba253a89146689,0x44a4492922561524,0x4a4895844ee160b4,0xa161869a833676e6,0xccfcd96f9a66fc4e,0x66b41e57ebb4ea49,0x649275129d44849d,0x75bde93a9124a751,0x2ea2d549249d44a7,0x5120554e4ea2706d,0x514963b49d75bce9,0xd7516a8cd0ed5198,0xa6395072ccfe596f,0xca61f2d9ce5edcac,0xff97faed3a924ea4,0x93a894ea2424ebad,0xdf4924897596aa49,0x24ea253a8902aa47,0x6a8aa8ed2a3314c6,0xa8cc531ca839667f,0x2cb7e530b96ce72b,0x55e56ebcbfd764b7,0x3c92492491dd2e84,0xc96467492dc76dfb,0x6dc9249749199249,0x2e92e84c964d31ba,0x3bd58ccc6335338e,0xc66d331e8dd6839d,0xbccfe6ef2df33398,0x3cd6736d7b69dd6b,0xb44a252496492256,0x9124b67d128944a,0x751228cd12894894,0x9d48975962a49244,0xac22770b05a50b0c,0x34d419b3b736366c,0xb7cd303e27335a9f,0x2bf5d8a28a28a331,0x497eaa0315154554,0xd1491466336cb8a2,0x8aa8aa8cc5445246,0x628aa8aa80c54551,0x553453192f9e5514,0xc6a8cc52551992d5,0x1992c76a82c531c3,0x2ef54660b698a4c2,0x1b75a0e5ff33f97f,0xcb7e5fe5ffacf9ce,0x5fecf797faee5fee,0xb44a252496492256,0x9124b63d128944a,0x1da2512ed8d62594,0x4a44a4912b0a48cd,0x24912b089dc2c169,0x42c30d35066cedcd,0x8d9b2df34bef89cc,0xd677cafee2e92252,0xc912894912b04894,0x9225129225615224,0x94ea44ac4da218d5,0x38589d548eec6897,0x426b12b306c94c77,0xb14868515c94d419,0xb1b3671e6997cd6c,0x3dace66b35e57ebb] := by decide +kernel
theorem a15 : Q 120 [0x112,0x4a4b2252a512b12c,0x848948949d48975b,0x9eb0a9128944a253,0xaa944ba13589641a,0xa949244ac22770b0,0x5a50b0c34d419b1b,0x3676e6e6cd327e27,0x335a7e6b5da48925,0x644a44344ac4b212,0x2522512924895854,0x8949d4897426b090,0x344a253aa944ba13,0x5895983618d3b858,0x290d0a2b869a8336,0x366e6cd9bb9a647b,0x59ccd69b9ad77b6d,0xb124b21b069ce1fd,0xb6cee19edb627025,0xb2706c364921bb19,0xec12d8ad67866639,0x5a0fb71b95e6e56e,0x37959cee6d2f35ae,0xc924924926974da4,0x90992492e92e84c9,0x64064924ba4ba132,0x5935175d19a2339d,0xd26eb0e8d468351c,0x6d479bb998ff5673,0x51b8bcd6bb491289,0x44a2564922560912,0x4a25275225d6dfac,0x28cd225129d44a25,0xd09ac4b20d86344a,0x249713a755289742,0x6b132b06c31a770b,0x531a14c70d35066,0xc6cd9bb9b5b34c6e,0x6b399ad2795faec9,0x24924970f923ba5d,0x992c8ce925c0e4b,0xadef25d6e3b77db6,0xe4b2336cb92492e1,0x776974264cacd318,0xef561b1998c66a6f,0x1d8cda663977bad0,0x73b78dd6e56e67f3,0x179ace6d5f68fbad,0x768944a492c9244a,0xc1225129d44a25d7,0x7ac4b228cd12892,0x524912b0a924912b,0x89dc2c16942c30d,0x35066cddcd99f9b2,0xdf34c4f89ccd68bc,0xafd7689492252251,0x29225609124b81d2,0x2494ea44ac486c54,0x4a48944a48958454,0x8ec589d548eec689,0x75bceb121b14670c,0x628ed0bccc4d419b,0x35f3671e699dcd6f,0xf96ce66b43e57ebb] := by decide +kernel
theorem a16 : Q 128 [0x514574,0x5745298aa8a2828a,0xa28aeef05bb5c574,0x575f8be8aa8aaa22,0x82a8bef0c5755818,0xaeaa53a676282eb2,0xa94c554555114154,0x643f45551165f45,0x15aa535554553587,0xfbedcf7d879361d2,0x7e6fe21f619cd877,0x3761d25c177f8223,0x5905905dee09a0b,0xbbc144106572b75b,0x822395d5e0cad1c1,0x832b46160cac195b,0x27b05572ba3c1651,0xc182ca29306566b9,0x7c144147504c72c2,0xf8cc6ba735d6839,0x87f6e61f5b987e4c,0xdee217359ce61ebb,0x77388d56edf11e8c,0x46ed711c2c472b75,0xb88dd9f2bc1cae17,0x2bb9b95c478311c2,0xfd6236b7bede6ab9,0x57c8d73fa375a0eb,0x74e7a27e4cdde20f,0x359ce89ebb041059,0x5905d8e09a0bafc,0x144106572b75b82c,0xcaea7051c1828a4c,0x195d2e0b23373782,0xc9ae4f351b5a3a82,0x6396107c6635cb9a,0xebfdcc3e7bf30fc9,0xcc3eb66e71039ace,0x730fa4b8940c3094,0xd00fa2012caea,0xf184b6b753800cb0,0xc620946230971747,0x80733eb99c600806,0x82e4f00c12526082,0x986312c84520ace5,0xac73fbe66bfce4e8,0xdf93e4dbfcba7cd6,0x73e692f2ca5b7dcb,0x8cb8db2b3c397996,0xd6e97971971747ca,0xc98e5e652dcaab2d,0xdb2aacc65b15ca63,0xc79c6c6ab31b59f1,0x65f2f3c6c6233d8a,0xdf78c8d07db8dcb1,0xe71f2336bc8dd0e6,0xb39c8d76e7f0594d,0xcee0b8182e060b11,0xc0e760b09c0c1633,0x73782dcce336182d,0x878305b30319cb5d,0xc8e538194f58184c,0xa6ab81deca7c329b,0xef86d6729b6f8653,0x91c0ea703d1c0ea6,0xf399bc0f46ebfdce,0xde67f4b796f9b3c3,0xef4b739d2df274b7,0xa4b820836820832a,0xac129828820b97c4,0x6e57041065727830,0x82882082c94dc8e0,0x98c144159c25b85b,0x60acc57733707fbe,0xdcf7f0779fc19b1e,0x58ee3f359cf077a7] := by decide +kernel
theorem a17 : Q 136 [0x32cb,0x2cda1b4584e16136,0x5e6ecbcfc261309c,0x2c276b213983b3aa,0xaec6cb91aae47337,0x45ca9d07db8dca9f,0x3671f12bcf1ce744,0xf5ded99ccedb3a49,0xa4e65979be673c9f,0x121325149939e2f9,0x9459499ef33b1369,0x20824926304c6137,0x7541eb1bd4d7acad,0xce2e24f51ddfe61e,0xbb592cb2492cb241,0x2d9e5eb2d9e4e96c,0x895152b2cb6787ad,0x999b90dac92cb2d8,0x4a044a260ac0329,0x40a0c1b7b826b073,0x609c3c178fe377fa,0x37aef6db33b5b991,0xdd22ba73c5f6d9e1,0xf99270af6cceb732,0x4acf025b2476cb15,0x96c9b18ed962b799,0x6d562bb18ee5683e,0xdc6e579b959c1e56,0xf07b99ce58ebb000,0x1b2c1250e89400,0x3403e892874000,0x1a01540643001a01,0x25ab2503bf691251,0x4c444b2547514836,0xf283e637ce6cdfe2,0x3fe4e7cd17f86bbe,0x4d608208208329a8,0x9a0ea08209a080c1,0x47505904134d4516,0xd9a682d147504360,0xb69ca8eb2a2d2683,0x49c6d279bc588dcd,0x673bdaed266b0082,0x30c0100022806000,0x82eff180204a2222,0x1816460590082ec,0x700834031100c446,0x7c62518573f8c01,0x104049820d176e11,0xfda33df4676e8e4d,0x1c9c222f359cd1a4,0xb820820b2682ab29,0x82ab44105dee2376,0xf820bb1c19414414,0x4195f6094dcee09a,0xab35115a2db06072,0xc20acc56baf3707f,0xbedce5f079bc1cdd,0xda6227359cf07497] := by decide +kernel
theorem a18 : Q 144 [0x24,0x9249249a5d74264b,0x328ec97b792492e9,0x2e84c964664933b2,0x5d75974264b2698d,0xd75b6ed8c90d8ccc,0x7039dd23349d33bd,0x5a0e76f33fd5cb7e,0xe676fd59cf5793a5,0xbaec924924274bb3,0xb74964266ba484c9,0x2497497426480c92,0x5964baeb36ba4b21,0x33d9a8baeba13258,0x9e8c0e7749b0e8d4,0x68351c6d472df3b3,0x8a3f567351e6cd6b,0xb249249249a5d9d9,0xae921324925d25d0,0x992c80c925964bae,0x9a8baeba132436c4,0x746073ba4dd61d1a,0x8d06a38da8f3675f,0x143eace6a37b39ad,0x76492484c9249a5d,0x74264b26ba4bd7c9,0x75164ba132590980,0xe26492cb25d74276,0xba13259099ecd45d,0x75d09921b19a2c35,0x5bd26eb0cbbd4683,0x51c6d475b3ab89fc,0xd67351e4e62ebb44,0xa44a4912894912b0,0x48925ebe9124a752,0x25d7a7ac2a251291,0x24b2d12b611244ac,0x2c4ea7512e84d625,0x9146711a3faabd00,0x6626a0cd9af9b2df,0x34e9e6bd5cd67337,0x272bf5d924921324,0x926975d0992c9ae9,0x2132497a792e9203,0x2496592e9369a8ba,0xeba132436334586a,0xa7a4dd61977a8d06,0xa38da8e5be74713b,0x9ace6a3adcc5d764,0x924924b2c91dd2eb,0x2c936924925964ba,0x4bacb24164bb4ba4,0xb2b319c2ed2dbb5d,0x26d099ecd85472d7,0x54f8ecde747a341e,0x8e3673f39be8de8e,0x6b39e8e71eeb5de6,0x73399ccedb3a49a4,0xe65979be673cbf04,0xc90992ca30b24279,0x964f799cf0fd6921,0x324268a4c967626d,0xc0824926304c6137,0x7541ebdbd7b7ae6c,0xe4e25f519ce61ebb] := by decide +kernel
theorem a19 : Q 152 [0x2c96492cb,0x2cb2412d9f9e96cb,0x2d836895165b2cb6,0x651280052816d6ad,0x836894ec15835128,0x760114e28b96b40a,0xc19af8338f04f9e,0xbf1c17c39ace746,0xf5dedaddb6b7334b,0xa0bbaddb121bd0ed,0x9925978135c9e4ba,0x6334909bacb07534,0x26233d98e77488d0,0x6238d88e71e7c73c,0xf88df7fab399ad76,0x492484c924974974,0x264b203249099249,0x3492e84c964d2492,0x566eacd666a8dd21,0x936b7db93290cdd4,0x87d351a0d471b51c,0xe3ea7ebbd59e3d46,0xfafb939cc1041118,0x2082088c1d719519,0x5111836822304104,0x11183a9a082c1444,0x60da088c466e8c14,0x61963a22385ca9cd,0x94670a32b09ca9cd,0x51cb2c745270a8e5,0x8efaf19cb1f1e658,0xe086c172c7659acd,0x65ebaeafa7d447ab,0xe7df2e9391a4e54f,0xa9ef57c7eaf87d54,0x7acd3f5499af53d8,0x8e57bbdda8de8f2b,0x49cb1dc7e939d3ca,0x9db0f2c79a7cb1f0,0x72a7953cd3d57f2c,0x79a7bac473079a79,0xadefe6b51ccdf339,0x9cce676d9d241073,0x2cbddf3383799242,0x7994617adccb27bc,0xce0deb4909eb5149,0xe673389c08249308,0x30cbbddd507af6f5,0xadeb9b119e1cd673,0x987aed965966db67,0x6cbd446cbddd90dd,0xa13b6176ace70ec8,0x4d985aaec6db79aa,0xde73c79dca9d075b,0xa73ca9f373a73bf9,0xace744f5ded99cce,0xdb3a4820e6597bbe,0x6706f1213c8a4f12,0xf6fcca293cce6712,0x4820924c20c32ef7,0x7541eb1bd712fad6,0xc46777359ce61ebb] := by decide +kernel
theorem a20 : Q 160 [0x6d99cce6,0x733b3a4824e67339,0x9cce7ffe272293da,0xdd6921324260ea0c,0xaf5bad24264b20ea,0xcac924c6098d78e,0xeea83d637ae4f5ad,0xa13c69e6b39cc3d7,0x6cb2cb36b28b09ea,0x1364f6c86dfeec84,0xd949cc7d9b6d0984,0xf595b63d96d395b4,0xd77e8bf5a0fd71ba,0xdcadd08e347359ce,0x80ebb75d75da5da5,0xd09d28b74272baea,0x2dd1dbfbdda5d669,0x9baca6d16ed34d2,0xed21375994663b75,0x963bb1bacb9bf8cd,0x368ba5169b45bce6,0x6f4a2df7fb7dccfe,0x6ef2df41f8cfdf67,0x37df6e5ef797c1bd,0xb6db0ee9069c1b7f,0xfbfdf6c1b1dbfbf6,0xdb134832923be712,0x477cb4f1e7563b55,0xfed57867c9e6d568,0x3755bf9cd673973d,0xc5f6dadd99b6975f,0xbe0bbaddb6b713a1,0xdb5aceccda7b2596,0xe826aac974566921,0x37413426233d8ad5,0xaf488d06238d88f0,0xdf2b3df88df4e6b3,0x99ad7692a524a94e,0xa76909529254a752,0x44adea4eba876912,0x3b65ac1529a4895a,0x96aaa53a89a426b3,0xac89550182d27ed2,0x802a9c5078c6f19c,0x7dacf6f8be7f139e,0x345f35aed3bad593,0xbad593bad4ea775a,0x8974271d86d4ea75,0x275d7efa493a894e,0xd21275249d44a512,0x24954a0014a04ea2,0x41a0906d55d529ae,0x5b73cb1b9671e5b3,0xd7caf979690f0aef,0x6d6edb5b99a5d05d,0xcfcfdadccda4b2f4,0x323db5aceb73369e,0xc965ba09afd725d3,0x19a484dd6583a9a1,0x3119ecc6acfa4468,0x311c6c472b73eb9e,0x9c46f8f359ccd6bb] := by decide +kernel
theorem a21 : Q 168 [0x275249249d44a751,0x21275d823a4ea44b,0xaaa4924ea253a890,0x2a54a2706d514963,0xb4a8cd0ed5198b0c,0xa839667f2cb7e544,0xb96ce72f6e581fcb,0xfd77b6d99ccece92,0x93837b32b33de67,0x6d6789279273369,0xef33b13819494592,0xcbe5264b2c90d93c,0xe3cb2dd55a0d571b,0xc9e6d57db55a23f4,0x673973aef6cce673,0x399d9d241273399c,0xce67626dc8ed6eb4,0x90992c83a832bd6e,0xb490992130750556,0x4926304c6db77541,0xeb1bd727ae4d0fe3,0x779779ce61ebb659,0x659b594584f509b2,0x7b6436c84e60eca4,0xd9b6d0984f595d8d,0x96d395b4e66e8bf5,0xa0fd71bc9e6d0ee3,0x6f9e39ce80ebbdb6,0xcced6e64774834e0,0xded99c1bcc92b3dc,0xedb5b9927032923b,0x679c49b18ed97cbc,0xf155f3631daad06a,0xb8de4f36ab437aae,0x6f7339cb9d77249,0x1147d82c1419a430,0xc07e4921888b2686,0x490c44582c141868,0xa3382cc45e661407,0x3914070d46562820,0x3d6645917982f329,0x5a0c1739705e6ca,0x686705c0bcd74170,0x5aec166b555555f5,0x555101faafb2aaea,0xa9b4dc05d525abea,0xbe80d54557537eab,0xeabe80d547d57d95,0x52992d5f406af24b,0x5584e4b62faa3bf5,0x37efa9bf69f407ec,0x3eca03d7da61b786,0x83e1ce5e6ff9b42f,0x8d9f8673e1d17f86,0xbbe19ae04e9380fa,0x4e02e93bda4ef693,0x807b4e2713bde0e0,0xf7bc1baddb2f23a,0x9e0d83f5362be0ea,0x6bcf79dee63ef375,0xa0eb735742b8d7cd,0x7417993aee64f48f] := by decide +kernel
theorem a22 : Q 176 [0x44a49124a4895824,0x49308f489489c1b4,0x4ad8549225129225,0x61164ea256162753,0xaeb2d12e84d62590,0x6c47da50bcaa4d41,0x9b33f37366a35cd8,0x4be27337b72bf5d9,0x24924924d2ea2cd7,0x4909924c17c975d0,0x192492e92e84c964,0xd45d75d09921b637,0xa29b45d26eb4a2d4,0x68351c6d479b4678,0xeddf67351e33cd6b,0xb128000001a0d15d,0xa44b2c21c096b800,0xcaa8868740001a0d,0x82c341201a066015,0x458681dfb48928a5,0x5018961a8ea2996d,0xe507cccff996fd67,0xc75fc9cf9eda6dd7,0xcbac909921324924,0x9a5d74264b32ba4c,0x1bc945bac84c0713,0x7516492eba137426,0x4b26a2ebacb75b8e,0x486c66634da2e901,0xa4e945a8d06a39db,0xa8e99e8c71cfbece,0x6a3edcc5d76484c9,0x9921324926975d2,0x6574965921375164,0x84dd4592c84cd51a,0x38324364bae84ed7,0x49642738735175d6,0x57badbf24666361a,0xc1e901a4e951a0d4,0x737751d6d17e3973,0x59cd471b98baec26,0x13847a2ec68b4584,0xe10e8b65c1fd168b,0x83ba2c26f3751e0d,0xbdf3b653c11db6f3,0xb633b0bfe6affb1c,0x4e63f6375a0eb74c,0xf45b8e3cd673edc6,0xdd6bb44a25249128,0x94912b0489260de8,0x94492b1228cd0ed2,0x44a25244ac2254a2,0x5624362c4eaa5d09,0xa25d6f3ac4b228ce,0x224b1da17943b350,0x66cedcd96f9a8af3,0x60ce5b399bdb95fa,0xec92492490d92431,0xdbb05f265ae3b249,0x24364ba4baf4f24d,0x31ba4359ba4ace76,0x3331ba4359dae92b,0x3099ec666396babd,0xc863321dcdd6839b,0xbcb7d14e89f82bc1,0x3cd673edcd7dd6bb] := by decide +kernel
theorem a23 : Q 184 [0x44a492,0x44a25244ac122498,0xa3a44929d42a2524,0x4a25244ac22548b1,0x523bd58a33863147,0x685e6626a0cd9af9,0xb38f3524e6c47cb6,0x733627f2bf5d82ab,0x410410415582232,0xde28e28aac10d82a,0xb89bc4bc10446ab3,0x60ae094c155a2abc,0x19ac104189382233,0x41479455609acd2d,0x94c568aae17eb362,0x3e5b97394f162b97,0x394e5ce5b15cb9c1,0x3594e5ce5397388e,0x22e2388788d56238,0x83c3ff170f7859ac,0x467b877c39e1bf0d,0x711aac467b84fc19,0xe09e23c588dfcf0b,0x35c33df8e237abbc,0x7f16e9f859ae18f4,0x776ffcb9f172e785,0xfafd78b58fcb9f16,0xeb85fcb3f166bc5d,0x13f6cce673399d9d,0x241273399cce6742,0xdf1391dadcc9213c,0xc83a832bd6eb4909,0x9213075065649263,0x4c6b1777541eb1b,0xd727ad6d23e8ff35,0x9ce61ebb659659b5,0x94584f509b27b643,0x70af6426ca4d9b6d,0x984f595b7dd96d3,0x95b4d61e8bf5a0fd,0x71badcadd22e8f73,0x59ce80ebb2492492,0x49a5d74264b32ba4,0xa2c92614e4baeb2e,0x84c96466e924ba4b,0xa1325934c6ebacb7,0x6c6486c66634da2e,0x919a4e945bed06fb,0x99fcdde5be90f477,0xbece6fbedcbdd778,0x37b6db61dd20d383,0x70b7857e2614fb9c,0x1bdb627032923be7,0x12477ce3ceac76ab,0x41aae6bf93cdaad2,0xeab84f9ace72e75,0xd924924a2e97516e,0x92c84e5749099248,0x6c975d09dae92c84,0xcf66ba492e92e926,0xa2ebacb75b9e4b1d,0xd86e9b45d203a546,0x8351ccfd479b46f8,0xefdf67351c6cd6bb] := by decide +kernel
theorem a24 : Q 192 [0x876,0x9249529d548ec243,0xb8dbc63d27476886,0x9124382fac4b43b4,0x9529d4912b0f5244,0xac4b25a1da751348,0x4d675925b17c9653,0x258ed0050ecb6832,0xdcd7f279b2da59cb,0x71072d9ccb745f35,0xaed53836b2a706d6,0x54e0daa55383689a,0x42729e436a954d31,0xd74a39e924ea2552,0x3b09531af8c3a44d,0x2876a2a524ea2520,0x1281528990807da5,0x626bc6dcf8cd7f27,0x9bc52bf8c3ff1a43,0xf2bb54e0dacb2cb2,0xa55383689a426876,0xa954a49254a25294,0x92a92dc5fd226943,0xb515292750290094,0xa944c84032958ba,0xf175e335f31e6f14,0xabe30f7c4e7caed6,0x5965965925964825,0xb06d6c895a18d659,0x65b5ab66512b0044,0xab2dad5b5ab66512,0xa900895281128986,0x300cb5a05060f6c1,0xc9835b0529e0c3bc,0xd673a37aef06f06f,0x6db5b991dd20d399,0xd9306fc1be64783,0x7b5badcc93483292,0x3be7125b8e3b65f2,0xd3c657ceac76ab41,0xaafb75b95baad28e,0xab8739ace72e75de,0x8e3e0de8dfedb68d,0xbc6bc12de7e7e0de,0x8abe64364bd7f3c9,0xc191dadd4fb469c3,0x7b321b9c392f4fb5,0x836b8cf936b31dac,0x96dfdacc6d3b598d,0x65f6b75a0f2793ad,0xcebd31e93f89bc37,0xcd67335aee32e1b5,0x986d661b8c7c61e4,0x717f8ab86e2ef157,0xdbdde2df16791c5,0x7dc0f7391dce28ed,0xb7b9c8d8af7391ac,0x9ee6eb41d6e6ae98,0x749bc4be1ae6b399,0xad76b25924b2cb2c,0x904b68aba5b22545,0x92cb665128005281,0x129d86306a250ec0,0x229c5172d6814183,0x35f0671e0a4bc189,0x38314f359ce8debb] := by decide +kernel
theorem a25 : Q 200 [0x24924264924d,0x2eba1325935d262d,0xe4ba8b2407132496,0x592e84ed35175d74,0x26486c668b0d69f4,0x9bac32ef51a0d471,0xb51d6d37e3ef359c,0xd475b98baec92496,0x4964925d25d24d24,0x96426f37259a62ce,0x4ba1345c1dc931c4,0xc9a643e4da6309a4,0xe54e4b2ebae84ed3,0x6d749263b598c26e,0xa8d06a38da8cd75b,0x95ba6dc7cea3a0bc,0xc5d760820b20b20c,0x85c134190782882b,0x306572b75b82ccb1,0x5f051c1828caf070,0x706590382c8ce3f,0xe0b26c7dcd46d68e,0xba98e5841f198d7a,0xe6baff730f9efcc3,0xeb730fada6bc7be6,0xb39cc3ea4fb6db6b,0x7323ba41a706f57b,0x66706f324ee76cce,0xb7324e0652477ce2,0x4b83c76cbe5a78aa,0xf9d58ed568355ce5,0xe58f9b55a67d571e,0xf359ce5cebb24924,0x9249a5d74264b32b,0xa484c264924baeb2,0xe84c96406e924bae,0xb2e84c964d45d759,0x6eb83c90d8ccc69b,0x45d20349d28b51a0,0xd4733f51cb7d32e3,0xc77d9cd479398bae,0xf6d837b321b1dd31,0xd7069d1bfdb321bd,0x990d9ec982fd20d3,0x1e7db627032923be,0x7125b9e3be71e567,0xe3b55a0d576f7c9e,0x6d5697f55c45cd67,0x335aed64b64b2cb6,0x6528e784b68e3a5b,0x46fd65b22545964b,0x6b5644a0255965b5,0xab6b512a90089528,0x1128982b00c59ba0,0x5060cd7c1cd83377,0x52ee0c43cd67335,0xaef6db6b69741a75,0xbb62437a1db6b732,0x4e04d25de4d2426e,0xb2c1d4d55f33ba44,0x68311c6c479b55a5,0xbc471dfd59ccd6bb] := by decide +kernel
theorem a26 : Q 208 [0x1b,0x6659d9974991b824,0xe8cbe242791813ed,0x6e24264820c85f5b,0x8376c95c90992130,0x7504372b927924b2,0x1c15efad9ddd507a,0xc6f5adeb2474ff90,0x7cd67335aef6db33,0x6d2e834e59ed6e64,0x9847e8603fb6d6e6,0x4974134970fbbce2,0x484dd6583a9b2be5,0x6bf488d06238d88e,0x56eab4fb88e47e6b,0xad39ad76ebaebb4b,0xae84d172ba3b8c7b,0xb4d8dda426eb29b8,0xbbb4d34bb484dd6,0x659078edda426e86,0xd8fec3f4da2e9975,0xa516fb41bee375b9,0x5ba7bc82efb39bee,0x8be6b5d921364f64,0xb2484d93d92cd213,0xd9ec909a213499e,0xc909921324991b92,0xe92e84d166934c61,0xc975164a29325d75,0xd24d069261040613,0x75466b51bad471ba,0xdcadd3ce40f51d21,0xd26bb04104104194,0xd44261306460cb08,0x704077b051d41641,0x4d351451d416466,0x682d147504360b69,0xca8eb2a2d268349c,0x6d275afc5901cd67,0x3bd9ad266b2426c9,0xec96496496690d92,0x137516484c924926,0x925d2510984e98bf,0x92ea2c945264ba6b,0xa49a0ace92610610,0x9baa375a8dd6a39e,0xfe0e56e9df1ffa8e,0x82e935dedaddb6b7,0x334ba0bba2af8965,0xe8601fb5ac92cb74,0x1363ee4ba6334909,0xbacb0753426233d9,0x8d6af488d06238d8,0x8e56e9d74e788e45,0xe6b399ad77b66733,0xb6ccd2e826e66d7b,0xbe675a1b8bbe260f,0xfa169e2644fad852,0x799d6b24ba09a4b8,0x5e987072c32efa44,0x68311c6c475badd6,0xc469c7359ce68ebb] := by decide +kernel
theorem a27 : Q 216 [0x6db32ce,0xccba4ca1c1273399,0x67471f1213c8a4f6,0x6732c9ef5bad2426,0x484c1d4195eb7121,0x3241064de492c9f0,0x57eeb7f77541eb1b,0xd66efad6d47e45f3,0x59ccd6bbdb667665,0xd264fe09399da37f,0x8909e476b71213c0,0x82ec7d6e0ddb29f2,0x426484c1d410dcae,0x52e492c97057deb7,0x777541eb1bd737ac,0xa3d46e457359ccd6,0xbb493a9d4ea75244,0xba1275d51b74a948,0x95954da54a75529d,0x44d21359d644a2ba,0xfd52a954a7513484,0xd6759128b2674912,0xb323c555d4014eca,0x8396372e4e5ada8b,0xc89f29ce5a2f9ad7,0x689ccac89cca2732,0x89cca273289cca26,0x128b28944a449328,0x744a24993fa25244,0xba1224951af49d51,0x149d44a75120d00a,0x753a9d4483402940,0x2928d359aeb36366,0xe4cdada89c88e6d2,0x1d15da4b2cb2cb2c,0x964825b32b2d96d1,0xa748950c696ccad9,0x944ad11596d6ac89,0x58020d5b5a894e80,0x41a8950c625ad028,0x306360d6c1c9835b,0x543e6b39d1bd77b,0x66733b6ccd2e826e,0x66d9c3e675bb5a1b,0xc4e876b593de6499,0x3beb6149e675ace2,0x702692e27a61c1cb,0xcbbe911a0c471b1,0x1d6f279b11a85cd6,0x739a3aed259644a2,0x5128949209625959,0x124ab5a44ba1350c,0x69139944e6565a12,0x8cad64ea2512e84d,0x120d16b4ea7512e8,0x4c1a2d69410946a0,0xcd8d9a6b37266d6e,0x8de43f3682f46f5d,0x82082c82c8326f04,0xd064ce0a20acc195,0xcae74e0b20cac196,0x33e0a20a32b85820,0xcad93d82ab95f60b,0x23392f82c9afd705,0x1051d7504c72c20f,0x8cc6be735d7fb987,0xcf7e61f5b987e4d4,0x1e437359ce61f527] := by decide +kernel
theorem a28 : R 224 4 (p [0x4b2484c9,0x24926925d2510992,0x4b24b24b24b3486c,0x909ba8b2426484c9,0xa63ce4ba4a21325d,0x5d24d07c7493083,0x84dd51fed473b75,0x1ce5e61f9b52b923,0xd467349de5f5d75d,0x446233dcfff57a34,0x9bed272a7a9beb23,0xfd557ac25f5817ea,0x9375ea7b11eaa3d5,0x278349ca9f5dddcd,0xc6f2efa9c8e17eb9,0xcfd4d70fab69bac4,0x72cf89cc7d4739f2,0x4264b2484c9a4264,0x84d10992484c9a63,0xae4ba8b25124993f,0x92e92ea2c9349749,0x749341a498410184,0xdd51d45d471b51ce,0xdf14f6d752791dd4,0x748749d51c96d924,0xb6c96486db25b68b,0x6c92650e49327f26,0x39e4ba4a24bafdf2,0x5d9d92682ab7486e,0xcec934121922b04a,0x6db765df517cefda,0x3e5df9b977cddd48,0xe46f977d21f07547]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (A (s a21) (s a22)) (A (s a23) (s a24))) (A (A (s a25) (s a26)) (A (s a27) (s a28))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk B p11u2d1 p11u2d2 228 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem a0 : Q 0 [0xffec67,0xef63e99f7d8fa763,0xe99f3d8cf6f5f633,0xdf3d73cf3c73bf3b,0x7b19d79d39cf9ece,0x5ce3ce1f666ffb33,0x7736fd9eecd9cd7f,0xa717ee5ef5ef5ef5,0xe3efd37af7ef7af9,0xb775a0e0ddefdfdd,0xd7c45c43cd673357,0x34f75aed96cb99b2,0xdb700ecb7b7a1b2e,0x76cb91b2cd1ccfd9,0x6db80781f877659e,0xe7bd973b33765bb3,0xb2e67bb81f877659,0xee6fe674365bb3ea,0xe470fef3f0eedb87,0xfe9c5fb97c8ee723,0x87f9dcdba0fb71bc,0x9e6e6dcd752e20f3,0x6f44f52ebb32f799,0x93bce46f331f79d4,0xde753727799ecc5c,0xc3df1dd9df1cc1df,0x1f16f8f8b2ff7c73,0xdba3b4cbddd1f16d,0x3c5b93b4e3ddebe4,0x723827857a9bf7c8,0xea6fdf2374f75a0f,0xb702f93cdcaf87f9,0xace72bebb95f3597,0x7aae56ab95973aad,0xedee6ab2df55e0d5,0x718e5aeab8c72cf8,0xc73dcf7c63963c63,0xbc795fc63cae3de5,0x7bb9bf95bc7caf07,0x2ba577cf2b795c3f,0xbd7dce4704f0af23,0x8bf76f75a0fb71ba,0x37cdd1bcd3d4b87b,0x9ace746f4fe55ef3,0x2a779c8de7f3bdd4,0xdfbde6f6f5379f79,0xbdb94f94bbe3bb3b,0xe3bbbbe3e2ca3df1,0xca1f1710ef8e7b74,0x769c9bba3e2c9fdd,0x1c9df1710ee8f1ee,0xf5f23a9bf7c8e2fe,0xa6fdf238bff9ba7b,0xa7baff7db817c9e6,0xe57c0bf17ce72bf8,0x8f2be6b26f7b7267,0x7b725f7b774f7b77,0xef7b725724f24723,0xf23722f7b722721f,0x2179b720f81f2071,0xff1f787f7ef8bf75,0xa0fb71bc9e6c3bc0,0x9cd673359ac7be09,0xc79e09e3dc77e09e,0x1dc75c73e57c71e3,0x3cd704f0ee37e36e,0x35e34e33e32e31e3,0xe2fe2ee2de2ce6b,0x15f9df15714fa871,0x4713f13712f1278c,0xf3588fcbf88b887d,0x4b883caf87fd4b87,0xbcaf877d4bcafbac,0x39cd72be6b95f99f,0xdf8770d78770cf0,0xc70bf0b70af8770a,0x709f09708f08707f,0x7706f06705f0570,0x4f04703f03702f02,0x7d6f01f01700f007] := by decide +kernel
theorem a1 : Q 8 [0x24d278349,0xaaba4d53d277b49d,0xedc9d267b78f8878,0x8754749bb3a4de5d,0x26933dc43ba3e0de,0x5f077bc1dedc9f07,0x1ee72eecf8b78f2b,0xfc597fbc7b97e2ca,0x3de77b88779ba7ba,0xd074bf02f7bf9b17,0x707f359ce97d774b,0xe6b64f6c9ed96596,0x6d651613d426c9ed,0x4fd4dd93d86dcbd9,0x3da2d4bd93db27b6,0x436a4eca2d9499ee,0x21edb42613d631ce,0x3d96f8f18ef8e50e,0x8bf5fefd7dbf5c6f,0x279b16f077359ced,0x1f05edb6d51fb437,0x686e29ed3da8ba87,0x88ee76a83da9ff68,0x6d3ded3db2ed747b,0x7c7bbddb2d23fc62,0x39bf4073879bf747,0x9bf659b7cdfc3f88,0xdc9e6fd3be09e1dd,0xd1c85e6fdd683edc,0x6f2701e2ae29e9ce,0x9be6b399ad76cb2c,0xeed93db2cdb6d0db,0x7aaad94d78074cf6,0x4f6ca63b21bb4276,0xe0eda1a5fb27bc1b,0xcfb3bbf1eef77436,0x7072bd9ccda72b69,0xcdbd0e4bd07db8dc,0x97e4e4bf3750e28e,0x6b39d1baec261309,0xa5b84d9613d9ced1,0x695e133da8e76134,0xa709a4f84d161345,0xa4b84cf6f2e1365a,0x47d0e87bb8a751bc,0x79bfd0d166df4372,0xf2f778f93720fd9a,0x8e21df1e6ddd6838,0x378dbfbbaf89f82f,0x9ace793c9bad76cb,0x2ceed93db2cdab34,0x584f06136521e01d,0x1fd93db28eeca378,0x4c2613c184fc68ce,0xc9ef07bb79f87764,0xf7e36687bb8a7c1c,0xaf66cb74795ba3c0,0xfa2e4bd07db8dc97,0x9ae4bf3626e0af51,0xf12f46ebbd75d751,0x1ea8be9349a4d268,0xafa9ef5887d5d9f5,0x51eb7bd526e4fa9e,0xc478351e0f06e4ee,0x4e6ceecf8bc1a4dc,0x9f071ef8b27f69a4,0xe21da6e9eeb41d2f,0xc6ef7f3625e09e6b,0x39d2faee97cd689e,0xab95eed567b95a23,0xaaddbd5687eabc1a,0xae31d0dea1d0bd56,0x7b8c742755a0fc63,0xbc7c63e0e31f5682,0xf2bddbe7a07cacf7,0x37e80f2b78f95e0d,0xc9dc9cd7f56d395d,0x2bba393bbb7baff7,0xdb85fa37c9d1be4c,0x49c11cd673a37917] := by decide +kernel
theorem a2 : Q 16 [0x133d84,0xcf6dbdd84cf76372,0xf09bdba2dd3c26f6,0xe1309b6c276309a2,0xc26937b781f95b4b,0x84d8bc268b09a4c2,0x77355cec269355d8,0xd96f355bcdedd170,0x8eeb84775f6e05e3,0x3f3638e16f08f12e,0xf3ebb65965bfd93d,0xb2deec9eed65bbdb,0x9f595b27b92f6276,0x176426b3ecbc7c43,0xb36a83b298e134a7,0x651df58878c7427b,0x53ddb7db5c2692ed,0x9f03fab93c63b639,0xef9a398bc6394f92,0xbdebbad07db8de4f,0x275bad8df8539ace,0x66b5d9ecf6d7e7b6,0xb73db57b53b4fb4b,0xb0fb079ed69d65cf,0x710ea8e7b68f6876,0x7f67788766f3d733,0xf30f2d729724fa8f,0x75a0fb71badb9b8d,0xb84f9ace66b5db27,0xb64f6cb2cb36b28b,0x9ea130db33b27b0,0x9b2fb27b49c43b27,0xb64f725e1b6426ca,0x4d9b5909b3aaacf3,0xd96f8eab7c724745,0xfad07ebc9fae05f6,0x1f3635e12e6b39da,0x3aec36cae1b64f0d,0xacc36b36470d9ed8,0xfd8ddd9d8bd89d87,0xd85d83c361b3dae7,0xac7ac386dd9c36a4,0xe9fe1b6074f70dc7,0xba4fa37bb3a0f9e3,0xcf7bb3cf7aff9d3c,0xf7c3fbb397fcf7c7,0xbbb391fcf7bad07d,0xb7dfc9e6c69c67d7,0xdd7bcd67335aed93,0xdb27b659659b5945,0x84f509b27b5e75df,0x64f68b5d764f6937,0x9f64f6c9ed90d9ed,0x73d16ca4d9b6d098,0x4f58c73bf65be3c6,0x3be391ba2fd683f5,0xf6fd71bc9e6c65c6,0x3cd673b475d84d71,0xc261309adfa2ec68,0xb45adb84cf6b5e8b,0x9ad3acfacb84d63,0xd61d168b3dbc3bcb,0xa2d96134584d1692,0xe138f751bc79dbce,0xccdd5fce9e76aee6,0xe58eeee45f63797,0x887b1d47bad0706e,0xf7efeeebe30e11e6,0xb39f6fb6eb5db27b,0x64f6cb2cb36b28b0,0x9ea1364f6adeacec,0x9ec36abec9ed267b,0x79f87764f6c9ed90,0xdb28b3dbc3a4d9b6,0xd0984f58c7b1b2df,0x1e31df1dedd17eb4,0x1facd7eb8de4f362,0xfe10f08f44f68ebb] := by decide +kernel
theorem a3 : R 24 6 (p [0x193,0xd9ed966d64f68b09,0xb87ea1364f6c86d9,0x5d909ae3b2936596,0xf764f76b23b27b09,0xadb84dedf572709b,0x8fdac84d9d513cff,0xd9665e5de55e4de8,0xbf5a0fd71bf5c1be,0x4f363de1be6b399a,0xd76cb2c9ef776b3b,0xba1b6dc1f56db2df,0xecb2deec9ed93d90,0x9b38366d51f64269,0x6eceb2b447b629fc,0x714e134af99c0fea,0x8af2b8f73f799993,0xcaca9c99e8725e83,0xedc6e4bf3725efee,0x3ce1ae6b399ad776,0xdb6da1b3dbc3ece7,0x623b1dad6f6aced0,0xdb23da7b5bfb555e,0xd0dda1b8a7b776cb,0xb446edfd33efa1c8,0xee6cb3e7a1c3f88d,0xc9ddbe3de464bfb3,0xa8741f6e3750f9b8,0xf71dfa8771735d13,0x9ad768b45d0d17b3,0x45a2deddd3fe68b6,0xef6af45b1fa2ec68,0xbb1adba2cf6a9e8b,0x517a1ecd17b34afa,0x1eed17d0ffa73bd9,0x9f3cedcbcc7cb7fe,0x6e9f63f9bcfd8dd3,0xe2fd07db8de4f363,0xae19f17e738bf8df,0x35aec26f6e7b8770,0x99edb6f6fbb87709,0x9eec6f6ee5f0ee13,0x7b749bdbbcfc3b84,0xdedc26e1e136db83,0x84e761345bdbba7a,0x4c26dced4e136370,0x9a2c269309a87b6e,0x761349aaec6cb79a,0xaef6f6e8b84735c2,0x3bafb71bc9e6c73c,0x31e11e41de7d77ae,0xbaea2349fcd26937,0xb781fd5a7f5767d5,0x6bf5bdea93727d4f,0x623d5478349e0d26,0x8afaeedebe4753c1,0xa4dc9f0717f537ef,0x79a4de7de6e9ef4e,0x83edc6f279b95f0b,0xf359cde9cd6f4e6b]) = true := by decide +kernel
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
theorem a0 : R 0 1 (p [0x3bc91c39c91c,0x37c91c35c33c31c2,0xfc2dc2bc29c27c25,0xc23c21c1fc1dc1bc,0x19c17c15c13c11c0,0xfc0dc0bc09c07c05,0xdd1dd683edc6f279,0xb00f007359ccd6bb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [10, 16]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (3712944147733414916 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127642__k14

open PEqualNP.Outside.V_meta_127642__k14 in
theorem PEqualNP.Outside.V_meta_127642__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3712944147733414916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3712944147733414916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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
