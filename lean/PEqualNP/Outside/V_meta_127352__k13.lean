import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127352__k13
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
  | w :: ws, m => if m == 0 then [] else if (m &&& 1) == 1 then w :: maskWords ws (m >>> 1) else maskWords ws (m >>> 1)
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
def target : Nat := 6274454373958614954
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
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 7 u).words 37 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 37 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 20) (xs := [22, 30, 31]) run (by decide +kernel)
    have two : successiveDrops target 20 [22, 30, 31] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 8 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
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
def p : List Nat → Nat := List.foldl (fun acc w => (acc <<< 64) ||| w) 0
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => (v &&& 63) :: extractRows k (v >>> 6)
def packedHint (s : State) (code : Nat) : Bool :=
  let tag := code &&& 3
  if tag == 1 then
    Matrix.matrixCliqueM s.words (code >>> 2) s.bin
  else if tag == 3 then
    Matrix.binateCliqueM s.words (code >>> 2) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code >>> 2)
    chainB full s.words (rs.headD 0) rs.tail && Nat.ble (2^s.inv) (successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueM_sound pass
  · split at pass
    · exact Matrix.binateCliqueM_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => a == b && eqListNat as bs
  | _, _ => false
theorem eqListNat_eq {xs ys : List Nat} (h : eqListNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [eqListNat] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [eqListNat] at h
    | cons b bs =>
      simp only [eqListNat, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih h.2]
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => s.bin == t.bin && s.inv == t.inv && eqListNat s.words t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true, beq_iff_eq] at h
    have hw := eqListNat_eq h.2
    cases s; cases t; simp_all
def edgesAux (syms : Array Nat) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Option Nat
  | [], s => some s
  | t :: ts, s =>
    if (s &&& 1) == 0 then
      if packedHint t (syms.getD ((s >>> 1) &&& 3) 0) then edgesAux syms next split ebits emask ts (s >>> 3) else none
    else if (s &&& 2) == 0 then
      if packedHint t (syms.getD (4 + ((s >>> 2) &&& 15)) 0) then edgesAux syms next split ebits emask ts (s >>> 6) else none
    else if (s &&& 4) == 0 then
      if packedHint t (syms.getD (20 + ((s >>> 3) &&& 63)) 0) then edgesAux syms next split ebits emask ts (s >>> 9) else none
    else
      let r := s >>> 3
      let code := r &&& emask
      let tail := r >>> ebits
      if Nat.blt code split then
        if eqOptState (next code) t then edgesAux syms next split ebits emask ts tail else none
      else if packedHint t (syms.getD (84 + (code - split)) 0) then edgesAux syms next split ebits emask ts tail else none
theorem edgesAux_sound {syms next split ebits emask ts s rest} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux syms next split ebits emask ts s = some rest) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edgesAux] at ok
    split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound hcut
        | inr tail => exact ih ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact packedHint_sound hcut
          | inr tail => exact ih ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact packedHint_sound hcut
            | inr tail => exact ih ok _ tail
          · cases ok
        · split at ok
          · split at ok
            · rename_i hfound
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact later _ _ (eqOptState_eq hfound)
              | inr tail => exact ih ok _ tail
            · cases ok
          · split at ok
            · rename_i hcut
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact packedHint_sound hcut
              | inr tail => exact ih ok _ tail
            · cases ok
theorem rowOK_sound {syms next split ebits emask s code rest} (past : ∀ i t, next i = some t → ¬Possible full target t) (hnd : doneAt target s = false) (ok : edgesAux syms next split ebits emask (Fused.children s) code = some rest) : ¬Possible full target s := by
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · rw [terminal] at hnd; cases hnd
  · exact edgesAux_sound past ok t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary.getD ((v &&& 511) - 1) 0 :: extras dictionary k (v >>> 9)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code &&& 7
  let xs := maskWords roots ((code >>> 3) &&& 63) ++ extras dict 5 (code >>> 9)
  ⟨xs.foldr insertWord [],total-u,u⟩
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
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages.getD (i >>> 4) 0
  (word >>> (width * (i &&& 15))) &&& ((1 <<< width) - 1)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if Nat.blt i n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunkAux (syms : Array Nat) (bank next : Nat → Option State) (split ebits emask : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      if doneAt target s then false
      else match edgesAux syms next split ebits emask (Fused.children s) code with
      | none => false
      | some rest => chunkAux syms bank next split ebits emask (start+1) len rest
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) (start len code : Nat) : Bool :=
  chunkAux book.symbols bank next split ebits ((1 <<< ebits) - 1) start len code
theorem chunkAuxSafe {syms bank next split ebits emask len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunkAux syms bank next split ebits emask start len code = true) : SafeN bank start len := by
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
        simp only [hnd, Bool.false_eq_true, ite_false] at pass
        cases he : edgesAux syms next split ebits emask (Fused.children t) code with
        | none => simp [he] at pass
        | some rest =>
          rw [he] at pass
          dsimp only at pass
          intro i lo hi z get
          by_cases eq : i=start
          · subst i
            rw [e] at get
            exact Option.some.inj get ▸ rowOK_sound later hnd he
          · exact ih pass _ (by omega) (by omega) _ get
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len :=
  chunkAuxSafe later pass
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : Nat.blt i n = true
  · have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def B : Codebook := ⟨[], #[0x23,0x7,0x13,0x43,0xb,0x83,0x103,0x2b,0x17,0x123,0x203,0x113,0x87,0x8b,0x27,0x1779650,0x183,0x1f79650,0x53,0x107,0x243,0x93,0x4b,0x223,0x10b,0xf,0x303,0x47,0x12b,0x33eb2c0,0x143,0x258630c,0x33,0x1650004,0x3beb2c0,0x1b,0x1650020,0x117,0x130e384,0x1345050,0x2586328,0x127,0x97,0x403,0x16510c0,0x1304020,0x187,0x20b,0x18b,0x207,0xab,0x213,0x1b69250,0xc3,0x1369250,0xd,0x2386514,0x63,0x230d344,0xa3,0x153,0x1250020,0x355530c,0x283,0x1250004,0x13450c0,0x3555328,0x32c2020,0x1050430,0x32c2004,0x22b,0x451060,0x32c1050,0xb3,0x14b,0x23860c0,0x36d2504,0x10f,0x11b,0x30b,0x69,0x109,0x32c20a0,0x133,0x4510c0,0x111,0x211,0x355571c,0x24b,0x17575d0,0x1b2eba8,0x230d368,0x23865b0,0x2b2db68,0x12510c0,0x130c228,0x193,0x253,0x57,0x130e3a8,0x2f,0x25863a8,0x1050414,0x10c20a0,0x32c0004,0x130e3a0,0x104530c,0x1269304,0x1b692c0,0x23860a0,0x119,0x12c0004,0x32c0020,0x2da6ba8,0x3f79650,0x8f,0x20d344,0x32c2084,0x19,0x13692c0,0x3555738,0x3d75b68,0x20e384,0x1269b24,0x1651004,0xc7,0x354530c,0x3555368,0xa7,0x221,0x313,0x12c0020,0x1650430,0x20c1050,0x2ba6db0,0x29,0x3545328,0x10d,0x1345060,0x1316584,0x1650420,0x1651044,0x1716584,0x9b,0x254530c,0x1650404,0x2386020,0x2da6b28,0x33eb2d0,0x3b69250,0x4f,0xcb,0x12c1050,0x2386530,0x2514450,0x25860c0,0x416584,0x451044,0x13575d0,0x1651020,0x1b2e384,0x2504020,0x55,0x219,0x1361050,0x1650414,0x1b79650,0x1beb2c0,0x2304020,0x2545328,0x2beb2c0,0x36d2450,0x15,0x1d,0x2d,0x4510e0,0x1345020,0x1651060,0x1769650,0x3555304,0x147,0x209,0x136b2c0,0x1b2eba0,0x208630c,0x3555320,0x3b79650,0x37,0x67,0x8d,0x121,0x1304050,0x130c220,0x1b6b2c0,0x230d360,0x25860a0,0x2b2db60,0x2da6328,0x3369304,0x336b2c0,0x1f,0x39,0xb9,0xe9,0x163,0x191,0x61d754,0x1050638,0x10c2084,0x126930c,0x1269344,0x1269b2c,0x1269b64,0x130eba0,0x1345070,0x1369650,0x1379650,0x1386514,0x13eb2c0,0x171c638,0x171e7b8,0x17575c4,0x1b2eba4,0x1f3efb8,0x2086514,0x20c1070,0x22aa304,0x22aa384,0x22aaba4,0x24b2d34,0x258530c,0x25b24d0,0x2da6b2c,0x3269304,0x32c1004,0x35c73e8,0x3779650,0x37f9650,0x3b692c0,0x3b6b2c0,0x3d65b68,0x4d,0x5b,0xc9,0xcd,0x115,0x10c0004,0x13065b0,0x130eba8,0x13165a0,0x13450d0,0x13465b0,0x1356584,0x13610c0,0x1716384,0x1739650,0x1756584,0x1769250,0x1771650,0x1779250,0x177b2c0,0x177b6d0,0x17eb2c0,0x17fb6d0,0x1b2e3a8,0x1b69650,0x1f69250,0x1f69650,0x1feb2c0,0x232db68,0x24b2504,0x24b2d24,0x2505368,0x2586020,0x25d2450,0x2ba6d30,0x2bab2c0,0x2d25b68,0x2da630c,0x32c1044,0x32c1060,0x32c2504,0x32d2504,0x33692c0,0x33e92c0,0x3545368,0x35c530c,0x35c5328,0x89,0xa9,0xd1,0x105,0x1a3,0xc1044,0xc1050,0xc1060,0x10c0020,0x13040c0,0x13063a8,0x130c250,0x130e3c0,0x130e584,0x1379250,0x13860c0,0x1386530,0x13c1050,0x1650024,0x17165a0,0x171e384,0x1738650,0x1778650,0x1b2e3a0,0x1f38650,0x1f39650,0x1f71650,0x1f79250,0x2004020,0x2305368,0x23165b0,0x2386004,0x23aa228,0x23aa2c0,0x23ab2c0,0x23eb2c0,0x25163a8,0x2585328,0x2586304,0x2586320,0x2b25b68,0x2baa20c,0x2baa2c0,0x2d36ba8,0x2d65b68,0x2da6b0c,0x3369250,0x33c75d0,0x33e9250,0x33e9304,0x33e9328,0x37fb6d0,0x3feb2c0,0x3ffb6d0]⟩
def E : Array Nat := #[0xffaaffaaffaaffaa,0x5555555555555555,0xfffffffff0f0f0f0,0xfcfcfcfcfcfcfcfc,0xaaaaaaaa00000000,0x5500550055005500,0x3333333333333333,0xffffffff,0xcccc0000cccc0000,0xffff0000f0f00000,0xfcfcfcfc00000000,0x55005500550055,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xff00ff00ff00ff,0xffff000000000000,0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0f0f0f000000000,0xffffffffff00ff00,0xffff0000fcfc0000,0xffaaffaa00000000,0x5555555500000000,0xffffffff55555555,0xffffffffcccc0000,0xffffffffffff0000,0x5757575757575757,0xa8a8a8a8a8a8a8a8,0xffffffffffaaffaa,0xfffffffffcfcfcfc,0xf5f5f5f5f0f0f0f0,0xcccccccccccc0000,0x5555555544444444,0xffffaaaaaaaaaaaa,0x5555555555005500,0x5555000055550000,0xfcfc0000fcfc0000,0xfffffffffcfc0000,0xa0a0a0a0a0a0a0a0,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0x555555555555ffff,0x555555557777ffff,0xaaaaaaaa88880000,0xaaaaaaaaaaaa0000,0xffffaaaaffff0000,0xffffffff55005500,0x3030303030303030,0x3333333300000000,0x8888888888888888,0xaaffaaffaaffaaff,0xeeeeeeeeeeeeeeee,0xf0f00000f0f00000,0xffffaaaa00000000,0xffffccccffffcccc,0xffffff00ffffff00,0x4444444444444444,0x5454545454545454,0x5555555554545454,0xccccccccffffffff,0xfafafafafafafafa,0xffffffff0000ffff,0xfffffffffcfcf0f0,0xffff0000,0xff00ff00000000,0x55555555ffffffff,0x5555ffff5555ffff,0xaaaaaaaaffffffff,0xaaaaaaaa,0x55005500000000,0xf0f00000f0f0000,0xf0f0f0f00000000,0x5555555550505050,0xddccddccddccddcc,0xeeeeeeee00000000,0xf0f0f0f0ffffffff,0xf0f0fffff0f0ffff,0xf5f0f5f0f5f0f5f0,0xff00ff00ffffffff,0xffff5500ffff5500,0xffffff00ff00ff00,0xffffffff44444444,0xffffffff50505050,0xff000000ff0000,0x3333000033330000,0x3333ffff3333ffff,0xaa00aa00aa00aa00,0xf0f5f0f5f0f0f0f0,0xffaaffaaff00ff00,0xffccffccffccffcc,0xffff0000aaaa0000,0xffff0000cccc0000,0xfffff0f0fffff0f0,0xffffffaaffaaffaa,0xffffffff00550055,0xffffffffaaaa0000,0xff00ff,0xf0f0f0f,0x33333333,0x55555555,0xffffffffffff,0xaa00aa00aa00aa,0x303030303030303,0x5555555577777777,0x7777777777777777,0x88cc88cc88cc88cc,0xaaaaaaaa88888888,0xaaff0000aaff0000,0xbbbb0000bbbb0000,0xbbbbbbbbbbbbbbbb,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc8888cccc8888,0xcccccccc00000000,0xcfcfcfcfcfcfcfcf,0xf000f000f000f000,0xf0a0f0a0f0a0f0a0,0xf0f0a0a0f0f0a0a0,0xf0f0f0f050505050,0xf0f0f0f0f0f00000,0xf5f5f5f5f4f4f4f4,0xf5f5f5f5f5f5f5f5,0xf8f8f8f8f8f8f8f8,0xfafa0000fafa0000,0xfafafafa00000000,0xfcf0fcf0fcf0fcf0,0xfcfcf0f0fcfcf0f0,0xfcfcfcfcf0f0f0f0,0xff000000ff000000,0xff00ff0000000000,0xff55ff55ff55ff55,0xffaa0000ffaa0000,0xfff0fff0fff0fff0,0xffff000050500000,0xffff0000fafa0000,0xffff0000ff000000,0xffff5555ffff5555,0xffffaaaaf0f0a0a0,0xffffcccc00000000,0xffffcccccccccccc,0xffffccccf0f0c0c0,0xffffccccfcfccccc,0xffffccccffff0000,0xfffff0f000000000,0xfffff0f0f0f0f0f0,0xffffff0000000000,0xffffff00ffff0000,0xffffffaa00000000,0xffffffaaffff0000,0xffffffaaffffffaa,0xffffffff88888888,0xffffffffa0a0a0a0,0xffffffffaa00aa00,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffffffffeeeeeeee,0xfffffffff000f000,0xfffffffff0f00000,0xfffffffffafa0000,0xfffffffffafafafa,0xffffffffff000000,0xffffffffffccffcc,0xfffffffffff0fff0,0xffaaffaa,0x1111111111111111,0x5050505050505050,0x5555000000000000,0x5555555544440000,0xaaaaaaaabbbbbbbb,0xcc88cc88cc88cc88,0xdddd0000dddd0000,0xdddddddd00000000,0xddddddddcccccccc,0xdddddddddddddddd,0xf5f5f5f5f5f0f5f0,0xffa0ffa0ffa0ffa0,0xffaaffaa55005500,0xffaaffaaffffffff,0xffeeffeeffeeffee,0xffffaaaafafaaaaa,0x550055,0x33003300330033,0x55000000550000,0x550055ffffffff,0x55ffff0055ffff,0xcc00cc00cc00cc,0xff00ff00cc00cc,0xff00ff00f000f0,0xffffff00ffffff,0x3333000030300000,0x3333333330303030,0x33ff33ff33ff33ff,0x5500ff005500ff00,0x5555550055555500,0x5555555554545050,0x5555555555445544,0x5555555555550000,0x5555555555ff55ff,0x55ff55ff55ff55ff,0x7700770077007700,0xaaaaaaaaaa00aa00,0xaaaaaaaaffffaaaa,0xaaeeaaeeaaeeaaee,0xafafaaaaafafaaaa,0xafafafafaaaaaaaa,0xcccc8888cccc0000,0xcccccc88cccccc88,0xeeaaeeaaeeaaeeaa,0xeeeeaaaaeeeeaaaa,0xeeeeeeeeaaaaaaaa,0xf0f0f0a0f0f0f0a0,0xf4f4f4f4f4f4f4f4,0xf5f5f0f0f0f0f0f0,0xf5f5f0f0f5f5f0f0,0xf5f5f5f500000000,0xfaaafaaafaaafaaa,0xfcf8fcf8fcf8fcf8,0xfcfcfcfc54545454,0xfdfdfdfdf0f0f0f0,0xfdfdfdfdfcfcfcfc,0xff00ff0055005500,0xff00ff00ffaaffaa,0xff33ff33ff33ff33,0xff55ff5500000000,0xff55ff55ff00ff00,0xff88ff88ff88ff88,0xffaaaaaaffaaaaaa,0xffaaff00ffaaff00,0xffaaffaaaaaaaaaa,0xffeeffee00000000,0xfffa0000fffa0000,0xfffafffa00000000,0xfffafffafffafffa,0xffff0000ffaa0000,0xffff0000fffa0000,0xffff4444ffff4444,0xffff555500000000,0xffffffaaf0f0f0a0,0xffffffff55550000,0xffffffffcc88cc88,0xfffffffff0a0f0a0,0xffffffffffaa0000,0xffffffffffeeffee,0xfffffffffffa0000,0xfffffffffffafffa,0x555555555555,0x11001100110011,0x44004400440044,0x55005500440044,0x55005500500050,0x55005555555555,0x55555500555555,0x555055505550555,0x1111111155555555,0x1111555511115555,0x111155553333ffff,0x1155115511551155,0x3377337733773377,0x5550555055505550,0x5555505055555050,0x5555550055005500,0x5555555544004400,0x5555555555000000,0x5555555555505550,0x555555555f5f5f5f,0x555555ff555555ff,0x55555f5f55555f5f,0x555f555f555f555f,0x5757575754545454,0x7722772277227722,0xaaa0aaa0aaa0aaa0,0xaaaaa0a0aaaaa0a0,0xaaaaaa00aaaaaa00,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaaffaaff,0xaaffaaff00550055,0xaaffaaffaaaaaaaa,0xdd00dd00dd00dd00,0xeeeeaaaacccc0000,0xf500f500f500f500,0xfafaaaaafafaaaaa,0xfafafafaaaaaaaaa,0xfafafafafafa0000,0xff005500ff005500,0xffaaffaaffaaff00,0xffbb0000ffbb0000,0xffbbffbbffbbffbb,0xffffaaaaeeeeaaaa,0xffffaaaaffaaaaaa,0xffffeeeeaaaaaaaa,0xfffffafaaaaaaaaa,0xffffffaaaaaaaaaa]
def p8u4d0 := pageBank E 12 1 9 #[0x1fc]
def p8u4d1 := pageBank E 11 9 14 #[p [0x3bc47ed0fb8dedf,0xbb976cfeb17ec5f3]]
def p8u4d2 := pageBank E 10 36 23 #[p [0x384b941016cc,0x408fd0810fa1046f,0x4207ee8412ed080f,0xea1023e42043c841,0x1b9081fb2104ba42,0x3f88002fd0001fa],p [0x846771045ea,0x2083d3c11ba78217,0x4f08ce8212cdc811,0xda9021b5208d6a40,0xfcd040fab3823d47,0x43a8e11b51c1faa],p [0x33761,0x46ec2085d8011fa]]
def p8u4d3 := pageBank E 9 31 30 #[p [0xe1204724,0x80811b2202042c88,0x82332411045e400,0x19ba20209649048,0x11d920203e8901c1,0x1e9407043a400819,0xb2001016c800811f,0x900000ee800005f9],p [0x3011ba00c042e80,0x411ba00c08ce884,0x4113a211040e8048,0x199a212046688481,0x9a21208c6801c19,0xaa207046a881c10a,0xa20708ca881c258a]]
def p8u4d4 := pageBank E 8 7 37 #[p [0x4,0xe12046260208822,0x630104811918080e,0x8d0c04070428401,0x1023620000405b1]]
def p9u3d0 := pageBank E 12 1 9 #[0x1fb]
def p9u3d1 := pageBank E 11 21 14 #[p [0x6fec3fb0,0xeec9db47e90fa8fe,0xa37a7fe9fba97ea5,0xda3fe8fea17e85f2],p [0x21,0xfba7ec7fb77ecbfb]]
def p9u3d2 := pageBank E 10 141 26 #[p [0x2047e40,0x823f90207fe40825,0xf90203fe44005f21,0x4017c80c05f20e01,0x7c8082ff218017c8,0x80db283017c8100,0x5d20203fc40005f9],p [0xe017e81,0x405fa05017c83405,0xfa0d017c8082ffa0,0xbfe86005fa000c,0x7e80405f201016e8,0x405b202036e8000,0xdba0041fe81005da],p [0x187681,0xc11f90709764400f,0xea1403fa80c0fea0,0x503fa8340fea0718,0xfa8040fea0103ea8,0x1c61ca0003fe4400,0x5fa14017e80c05fa],p [0x23fe80,0x425ba10097685025,0xda0e097681425da0,0xd097684891da1223,0xf680425da0109668,0xe7da0e03fa8006,0x3fa0103ee8100fca],p [0x20fe80,0x41fba00337e83c11,0xf91007ee80c1fba0,0xe07ee8141fba0d07,0xee83c83ba0407e68,0x3ccdba0019ee8001,0xff903097680091fa],p [0x308fe81,0x423fa001f7e80423,0xba0026fe850237a0,0x308de838237a0508,0xde834237a3e08de8,0x4237a0108ce8102,0x35a4d08de8501fba],p [0x27fe81,0x11da00267e80079,0xfa0022fe80089fa0,0x8203e80410fa0104,0x2e93c10fa0404369,0x3010fa3c043e8208,0xafa44043e840237a],p [0xe00eec0,0x40bbb0d00eec0419,0xba00066e804099b0,0x33f684010fa1404,0x3e80c10fa0e043e8,0x1410fa0d043e8008,0x1fa01047e80411ba],p [0x45,0xfb0032fe800c3fa0,0x317e800c7fa0021,0x7e800c9fa1400eec,0x19fa1000eec042,0xdbb1d00eec0c03bb]]
def p9u3d3 := pageBank E 9 198 35 #[p [0x20b81b64000,0x2337c4002002fc80,0x5005f9000180bf2,0xe017e4000a02f,0xc8003405f9000105,0xff20018017e40002,0x2f88000405b9000,0x80b620002036e40,0x6dc8001005d9],p [0x301047f2003,0xe017e4040411d880,0x13405f90001107f2,0x20207ec400000cf,0xc8000891f9000111,0xff20202096c40004,0x31fc808080fb1000,0x10c3b2000211fc80,0x421f90007c05d2],p [0x10200b24000,0x233f64000440fc80,0x80811f1010102372,0x202046c4080c08d,0xc8001811b9002780,0xbf20802047640098,0x2fc800f005f9000,0x1117f20044017e40,0x464fc8010805f9],p [0xd0080b64000,0x10bee8003001dd08,0x405b2010b00b64,0x3a01016c80c0202d,0x90700405b2010105,0xf643001016c80404,0xcd8828080db2000,0xb81b740001016c80,0xa06dd0000003ba],p [0xd0081f54020,0x718ea8040e30c500,0x1cc0fc9000081f72,0x22017c8000465f,0xc8000047fa000118,0x7f20002317e40000,0x21fd00008c7f9000,0xf80bb400000ff685,0x202d90081405b2],p [0x383372020,0x403e28000230cd00,0x81c11b9040382392,0x1c0709724040e12c,0xc800880fea002101,0xfd2003c03fa45002,0x7d5080040faa010,0xb01f543a0103ea80,0xc0207d5008140faa],p [0x91f74002,0x209768019a12ed00,0x33025da140084b34,0x200109668042c12c,0xd0e804259a0e0084,0xb340205096683402,0x12cd00848919a010,0x911f34000139e683,0x80207d50000463ba],p [0x300846741c0,0x108ce8040a119d06,0x804233a3e0084674,0x20408c68049a119,0xd0000483ba010782,0x372002207ee80066,0x5dd000041fb9000,0x337f40000667e80,0xc0212cd0000491ba],p [0x10202134024,0xc042e80478085d00,0x8208aba006f02174,0x244042e8004411b,0xd000f80afa100084,0x674060108ee8007c,0x1dd000049bba3e0,0x2844f4280108ce80,0x42c119d0e804233a],p [0x90374000,0x1526e8016401dd00,0x83011b9000093f74,0x2040466800024cd,0xd0000479ba000091,0x77400006f6e80002,0x44dd0032810fa010,0x4101740208522eac,0x802085d0093c10ba],p [0x2f83374000,0x1066e400080ccd00,0x4cf9a0011021f4,0x5203e80000caf,0xd0a00410ba000602,0x3f22001042e8042c,0x85d0e80410ba030,0x821741c01042e80,0x40a085d0680410ba],p [0xae374000,0x15aee8000262dd00,0x4c7ba000090b74,0x1326e8002c0cd,0xd0007419ba000091,0xb74005f00ee80020,0xcdd0000c19ba000,0x7033740005066e80,0x1a0cdd000308dba],p [0xf6fd0000227fa000,0x2a7f4000130ee80,0x280cdd00004cbba]]
def p9u3d4 := pageBank E 8 60 40 #[p [0x43f900007c,0x5d900a00405b100,0x81405b100680405,0xb100800405b10008,0x5805b100e80405b1,0x180405b1007004,0x5b10008082fb100,0xc00405b100005c0d,0xb900000405b10000,0x140db90008100591],p [0x8088bb1000910,0x5b10001100db900,0x808c9b100090805,0xb10001080db93008,0x823b101f00405b1,0x93405b1000808,0x83b100080891b100,0x8088fb100080863,0xb100080861910002,0xa405f100000047f9],p [0x8096bb1000808,0xc5b100000443b200,0x808c7b100087c05,0x920008088db102f8,0x405b1000808cf91,0x80881b1000809,0x49b105900405b100,0x80811b100093c05,0xb110200811910009,0x3005b10008f005b1],p [0x553,0xb2000004b19a0001,0x60199a10201c1189,0xe0081c2589000908,0xfa90008f00fa900,0x9cc0f89000808c3,0xb10000043f9a0008,0x8cbb100080971b1]]
def p9u3d5 := pageBank E 7 3 28 #[p [0x96005,0x9100443b187c0591]]
def p10u2d0 := pageBank E 12 1 9 #[0x1fa]
def p10u2d1 := pageBank E 11 35 17 #[p [0x85fd,0x387e96bf4affa01f,0xd00ee9bff409fa04,0xed13fe8f7f465fa3,0x4fd07fe41ff205f9],p [0x14fd,0x9fe80ff4e5fa0ef,0xd02fe837f503fa38,0xfd1afe977f413fa3,0x7fd147e8a7f4e9fa],0x87e86bf505fa]
def p10u2d2 := pageBank E 10 261 26 #[p [0x2036e40,0xdb983017e5bc05,0xf904017e41005d92,0x7017e4f405f90253,0x7e5e805f932017e4,0xd005f934017c4087,0x3f9001cfe6b805f9],p [0x28017e4a,0x405f902127e40049,0xf989017e5d005f98,0x5017e5c005f95a01,0x7e55c05f901017e4,0x405f101016e4040,0x5b102037e4000df9],p [0x82017e45,0x5f913017e40c05,0xf972017e43805f90,0x5017e43405f9020b,0xfe46005f981017e4,0xe005f935017e5740,0x5f909017e4dc05f9],p [0x1403fe40,0xc0ff90e03fe4140f,0xf90d03fe41c63f90,0x2afe4040ff90103,0xee401bff90403f64,0x1c61d93203fa400d,0xdf910017e46805f9],p [0x52fe44,0x1ff91407fe40c1f,0xf90e07fe4141ff90,0xd07fe43c83f9002a,0x7e4041ff90107ee4,0x101fd9005d7e43cc,0xdf90019fe4400ff9],p [0x507e8f,0x427da0d1efe800f9,0xfa291efe8047bba0,0x5197e8012ffa0119,0x6e801c5ba003df68,0xd3f90025fe8013,0x9fa0d1a7e80469ba],p [0x402f683,0x409da0412f681013,0xca010276804099a0,0x40e768684ffa0313,0xf68344ffa004c7e8,0xa44ffa0113ee8016,0x1ba1a1efe800fbfa],p [0xb300ee80,0x419b9004d7e804df,0xba0005fe8003dfa0,0x302768004bfa0404,0xfa80409ba000e7e8,0x4009da1402768101,0x7da1e027683809da],p [0x300ee80,0x4e5ba0e00ee8040b,0xba0d00ee80509ba9,0x600ee8046bba5d00,0xee80413ba3700ee8,0x451ba2900ee804e,0xbbae900ee80555ba],p [0x102fe83,0x403fa0140ee8e003,0xba013a6ea1403ba0,0x1386e96803ba012b,0xee80419f900067e4,0x4003ba1a00ee8042,0xdba1d00ee80427ba],p [0x607e40,0x145fa005b7e414af,0xfa004cfe8018ff91,0xfe8042dfa000b,0x7e87403fa000efe8,0x505ba1400fe8500,0x3ba0300fe83803fa],p [0x21fe40,0x6dfa001b3e8a427,0xfa0314fe8a40bfa0,0xd14fe800edda0038,0xfa8013bfa006c7e8,0x147fa0087fe8013,0x7fa003f76801a1fa],p [0xd2efe80,0x221fa0304fe80033,0xfa000cbe8240bfa0,0x3ff6801a3fa002b,0x7e40117fa031bfe8,0xdc0bfa03147e8145,0x1fa00307e801c9ba],p [0x2dfe83,0x40bfa0d02fc8340a,0xfa0050fe801c7fa0,0x5efe40125fa031c,0x7e8e00bfa0088fe8,0x406bfa004f7e8346,0xbfa008cfe80121fa],p [0x47de80,0x101da00697e800b9,0xfa0e35fe800d7fa1,0x2be8680bfa1402,0xbe80c0afa0e02be8,0xb80bfa2e02de8005,0xd7a5902ee800b3ba],p [0x3c7680,0x41ea0016fe86821,0x7a0049de801cbfa0,0x447e85193fa0064,0xfe86827fa008d7e8,0xc15fa00057e8022,0x5fa1a01fe80c27da],p [0xa3fa0048fe8011,0x9fa22087e80045fa]]
def p10u2d3 := pageBank E 9 568 35 #[p [0x1a01b72303,0x4017c4d00406d880,0x5c73f9002900bf2,0x52013e401d802b,0xc8080873b1006a00,0xbb200051cfe40002,0x39dc802b005f9005,0x580af20116016e40,0x55c02d8802b80db9],p [0x2980bf2005,0x3013e40404a6d880,0x194db9006b80bf2,0x67a01764023002d,0xc809e805b1004b80,0xbf20232016c401c4,0x2dc801ec05d9002,0x580bf2009c017e43,0x46802f8808d005b1],p [0x40480b92020,0x401744040802cc80,0x8100591040101b32,0x40366400083ae,0xc8189c05d9004c00,0xbf20227016c40160,0x2dc8009c0db9003,0xe80bf200a0017e40,0xf802fc808f405b1],p [0xf00bf2060,0x401764004a02fc82,0x2405e9010200b62,0x1d7e4400802e,0xc8a01005d9040580,0xbb23c04017643808,0x2ec8201405d90d0,0x200bb208020bf646,0x802ec8209405d9],p [0x701b72000,0x5036e4001a06dc80,0xbc0db9001781972,0x28036e400a0069,0xc801380d99002501,0xb520001036e40002,0x6d88038005f9014,0x180b62009a017e40,0x4de02d88002c05f9],p [0xd0101b72041,0x7036e4002e06dc8c,0x80db9000c01b72,0x5e02036e4bc04065,0xc800900db9500101,0xa729c02036652804,0x6d48000405b9010,0x101b620001016c40,0x2006dc8000c0db9],p [0x15500b63660,0x1016c4500406dc80,0x5c0df9001780bf2,0x2f013e400a002b,0xc8013805d9002500,0xbd20001017c40028,0x6dc800140df9100,0x101b720602036e43,0x80406dc828080db9],p [0x10980b62060,0x1016c404e402d887,0x405b1010105f62,0x3001016c4050802d,0x8cb00405b1011a80,0xb62ba01016c40412,0x2d89b80405b1010,0x1093631201016c40,0x4ea02d8f480405b1],p [0xe0080b72020,0x5016e4040a02d886,0x80405b90d0080b62,0x2020bee4600202d,0xc808a005b1290080,0xb620001126e40004,0x6dc800000db9100,0x80b623401016c40,0x42c02d88e80405b1],p [0x140080be2280,0x1016c40c0202f887,0x405f1010105fe2,0x3001017c4050202d,0x89c00405b1013a00,0xb630a01016c404e0,0x2d8ad00405b1100,0x80b720216016e47,0x40202dc8180405b9],p [0x40ff2009,0xb017e400fc02ec80,0x34005f1005100bf2,0x99017e4002c02f,0xc8007405f9140080,0xb720205017c43402,0x2f88095c05b1100,0x80be20216017c47,0x40202f880a0805b1],p [0x3b00bb2007,0x1017a40c0424fc80,0x5c49f9000129ff2,0xef017e401ac02f,0xc800684979000189,0x3f20005127e401da,0x2fc81a2405f9008,0xe00b72009d017e40,0x1b002f88028c05f9],p [0x4f00bf2009,0x17e4000104fc81,0x82405f9000c80bf2,0x19013e400fe02e,0xc8034405f1004580,0xbf20637017e40c50,0x2fc8018005f9007,0x200b720036017e40,0x6c027c818a405f9],p [0x6e80b72307,0x70176400ee02ec80,0x1405f91808009f2,0x2818013e40c30027,0xc8706004f90d0c00,0x9f230020bbe40142,0x2fc8038c05f1004,0x900bf20638017e40,0xc2fc880d405f9],p [0x2e0280af2002,0xe015e5640a02dc80,0x16405b9000c00bf2,0x5b017e4000417f,0xc8681404f9050105,0xdf200e1017e4003e,0x2fc8f8082fd9000,0xf80bb200ad017e40,0x1a02fc8c37405b9],p [0x500bf2000,0x224fe4000049fc8d,0xc05f9030980bb2,0x8f015e4010002e,0xc8034805f1002e00,0xbf2000e10fe40004,0x21fc8000043f9100,0x2809f22805013e40,0xc0a027c8701404f9],p [0x9bb72005,0x1017e4012202fc80,0x23005f9001100bf2,0x7801764004002f,0x4800018bf9004980,0xaf200e5017c40110,0x2fc8005047f9000,0x108ff2000011fe46,0x82602fc8182805f9],p [0xe0081f72020,0x503ee4340207dc80,0x81c63b9000095772,0x2aa03ea4023e01d,0xc80005bfb90e0201,0xf92020403e640062,0x30ec8081c6199051,0x901fd2023203ea40,0xdc05fc80000db79],p [0x83f72003,0x302fe400006cbc80,0x467b900008cf62,0x357a4004407f,0xc800280ff900002f,0xff200032afe4000a,0x55fc8a0040fb9100,0x81f72021603ee47,0x40207dc818040fb9],p [0x2eff2000,0x32a7e4000a54fc8a,0x41fb9100083f72,0x21607ee474020fd,0xc818041fb90e0083,0xf72020507ee43402,0xfdc8083c83b9000,0x95372020407e640,0x2badc8000197f9],p [0x9f374020,0x5196c8012e01dd00,0x3ba00009ef34,0x534fe4000269d,0xc8000191b9000692,0xdf4000125ee80138,0x1dd000354bf9000,0xa9772005107ee40,0x440ffc8000179f9],p [0x10202714020,0x406664003c1ced00,0x9439da040487394,0x2040e64800081be,0xc800804fea030089,0xf34009800ee8001a,0xb0dd0000237fa000,0x21ef400004ffe80,0x27ddd0028003ba],p [0x5897b4002,0x602768101609e50f,0x1013ca040481794,0x28010266800080ce,0xc88004099a010b01,0x3343a01026680408,0xbcd0f004099a0e0,0x81334020402e683,0x40204cd008104b9a],p [0x9bf4000,0xb04fa80c0809e500,0x417ba000f00774,0x60102668000225d,0xd0081013aa000187,0x3b400090e7a80002,0x1cd90000037f9001,0x1013b40015027680,0x2a04ad0007816da],p [0x10b033723a0,0x1066e40c020cdc87,0x419b9010283372,0x1a01066e4041846d,0xcaf80419b90000ad,0xf7200b3066e40002,0xf8dc808cc19b1004,0xd0077400000ade80,0x1404ed0000c16da],p [0x1b00574062,0x900ee8000276cd00,0x4e3aa03009d734,0xf100ee801d001d,0xd003d403ba007380,0x77400f000ee80002,0xd9cd0000605b9007,0x30077400f300ee80,0x2f7dc8800419b9],p [0xb3f54200,0x11aee8013c01dd00,0x24003ba030082774,0x1900ee80032015,0xd00004ff9a000095,0xb72008b00ee80c6e,0x1dd0180451ba010,0x28a364006000ee80,0x243dc800d803ba],p [0x300815741c0,0x102ae8b802059d00,0xb8033a002d80774,0x1d00ee83402165,0xd068040bb20d0081,0x57400f200ee80c02,0x84dd0000573b9004,0xa00774009400ae80,0xd2c01dd00005a79a],p [0xe85b743a0,0x10b2e8680213dd01,0x82803ba000500774,0x340300ee80c02165,0xd01804279a004780,0x67400014066800b8,0x1dd07004d7b2000,0x9af641c010b2e84,0x2055d0e8040aba],p [0x2f833f2005,0xa066e400020cdc80,0x17803ba004880774,0x8c00ee8004401d,0xd00004f19a000088,0x354000116ec86820,0x19d080042cba950,0x85a74009500ce80,0x205dd003a803ba],p [0x4d80774000,0x13f6680002c0dc80,0x28803ba0000adb72,0x9900ee8002c0cf,0xc8007419f9140083,0x3720010067e40028,0xcfc8000c19f9000,0x7033f20005067e40,0x1a0cfc800308df9],p [0x433f2000,0x80fe4000ac7fc80,0xbdfa002880774,0x10b6e80126019,0xd0022003ba140085,0x974280102ae80142,0x1dd000057bb9004,0x900774063800ee80,0x13a01dd0028c03ba],p [0xc815f4000,0x8bfe80000fffc80,0xcadf9000295bf2,0x917e800008df,0xd0181450fa003001,0x5f4000321fe4000a,0x43fc8000183b9001,0x10d9f40000457e80,0x22fd00001fbf9],p [0x2e015f400c,0xe02fa8b99c05b500,0x345d7a000696774,0x5b02be80000fcf,0xc8000249fa000042,0xbf2000091fe80001,0xbfc80028137a000,0xb3f400030cbe80,0x7e197d0006458fa],p [0x98b7f4000,0x477e80000b4fd00,0x213f90001883d4,0x316fe800340ab,0xd0002827da1a0184,0xdb400007f7e40001,0x20fd00038d1f9000,0x1a3f2002202be80,0x4005f5000280afa],p [0x47,0x7740000157e40034,0x22bd00001f7f9000,0x487f40014637e40,0xc6fc8004c41ea]]
def p10u2d4 := pageBank E 8 400 44 #[p [0x4e00405b100001,0x2c0db9000000043f,0x9000014842f90000,0x85c73b1002900405,0xb1002900404b1007,0x600405310000b500,0x591000081473b100,0x36c05d90000004,0x5b10000ab005b10,0xaac053100002b,0xdb900002ac0d39],p [0x189c0d9900002,0x1c0579000027c05f,0x900009f405b10050,0x405b100009f005,0xb1000021805f9002,0x9a1804f900298040,0x5b1002980404b100,0x7c05d90000b5c,0x5b103009e805910,0x4b80405b100009e,0xc0591000092c05b1],p [0x1d00810059101020,0x2c05911e00810059,0x10e0081005910102,0x82f91180081005,0x9101020940591010,0x20240581000205c0,0xd990000810059100,0x20140d99000002c,0x75d9000202475c90,0x8107591030089,0xc0591004c00405b1],p [0xa81005d9000a8,0x100559000001077d,0x9000f02c04d90000,0x1043d9000037005,0xd9000036805d9000,0x589405d900130100,0x5d9040582405c91e,0x202405c91400810,0x591010201405910,0xd008100591100081,0x591010b0100591],p [0xb8005b1004d0,0x405b10000054057,0x9000000077f90005,0x1005d9000182c04,0xd9000009805f9000,0x582405e903020240,0x5c9000082c05b100,0xf00405b10300810,0x591000089405b10,0x10202405a1000000,0x475b1000001047d9],p [0x880db900080,0x140cb900018140cb,0x900070140cb90017,0x140d3900002c40d,0xb900068140cb9000,0x140db900178140,0xcb900018a00db900,0x280140d390027014,0xd9900250140da90,0x580db9000081,0x40db100008580db1],p [0x2505c0da900008,0x1405b1000680405b,0x1000085c0db10017,0x80405b1001780404,0xb100280040531000,0x938059100009280,0x5a1000800405b100,0x85805b1000e804,0x5b1000180405b10,0x700405b1000080,0x82fb1000c00405b1],p [0x1240db900000,0x840db900002c405b,0x9000005c0db9000f,0x8080d99000285c0c,0xb9000f85c0d99000,0x7c0d9900002b40,0xdb9000008c0db900,0x1785c0cb9001788c,0xcb900018900db90,0x29c0db9002805,0xc0d39002705c0d99],p [0xb5805b100768,0x405b1034480405b,0x103009d405910078,0x80405b1007400405,0xb1007a80405b1007,0x380405b100780040,0x5b10000b64059100,0x7300405b10079804,0x5b1000000047f90,0xbc46f9000a00,0x405b1000a0140cb9],p [0x34b00405b10000b,0x4c05910000b3c05a,0x110008d405b1004f,0x405b1004800405,0xb1030082405b1000,0xc80405b1000c8040,0x4b100009fc059100,0x4580405b1031b804,0x5b1030080849b10,0x85c49b1000080,0x94fb1007780405b1],p [0x87c05b1010f8,0x82f91000087c059,0x10000ab405b10000,0xac405b118009dc05,0x9100009dc0591180,0x800404b11d0c0040,0x4b1030c00404b10e,0xc00404b11800808,0x2eb1007900405b10,0x300a1005b1004a00,0x405b1004a00404b1],p [0x1d0085804b11a008,0x4c05b1030500405b,0x1000500405b10000,0x80893b11a0180405,0xb1030085804b1030,0x84c059100478040,0x5310000a00059100,0x2e00405b10007004,0x43b1000080843b10,0x443b10e0085,0x804b1010b0082eb1],p [0x9c405a100018,0x449b9000081449b,0x1002f00405b10048,0x80405b1004600405,0xb100009e00591000,0x88005a100000058,0xbb1100085804b195,0x8580531004a804,0x531007500405b10,0xe80447b1000080,0x847b1000000447b1],p [0x30081404b10e008,0x1404b12e00814053,0x1001700405310d00,0x81404b1002d80405,0xb10d0085804b1010,0x28082eb1000087c0,0x5990d0c00404b103,0x8a005b10030004,0x5b1001b00405b10,0x1b00404b1031480,0x405b100009d80591],p [0x87c05d1140c0,0x404b1005080405b,0x1004900405b1031c,0x405b1004e80405,0xb1005180405b1004,0xd80405b100009f80,0x591005100405b100,0x1100405b10000004,0x47b9000000493b90,0x443b9100081,0x404b11d0081404b1],p [0x22805f900000,0x7c49d9000035405d,0x9000181448f90000,0x211f900000020d,0xf9000000189f9140,0x81404b1004c8040,0x5b1002880405b100,0x4980405310000004,0x47f1004400405b11,0x40085804b1000000,0x443f10000b8405b1],p [0x1e405d900001,0xe443d9001101404f,0x1000001446f90000,0x1442f9000f81404,0xd9000006092f9000,0xc07c04d900000020,0xff9000000d85f900,0x502405790000001,0x51f9000186404f90,0x1f86404f9000006,0x550f9000023405f9],p [0x47803390e008,0x100f8900008c4619,0x901028c80fa10000,0x1b40b7900009b80b,0xb10000004db39000,0x20bf900002bc0,0x5d900002bc47d900,0x988005e90000238,0x5f9000188005e90,0xd0280579000504,0xc05d91a0184c04d9],p [0x1781fb900000,0x579b9000000577b,0x90001804a9b90000,0x597b100001b00b,0x7900008cc0bb1000,0x4d93900008586,0x7b10000014d5e900,0x4d5a900002d0,0xff900000017df90,0x50040fb9000000,0x57fb90001804abb9],p [0x5439da00000,0x54395a000009839d,0xa000f02439ca000f,0x43992000089439,0x9201020243982000,0x7837d900000943,0x7d9000202437c900,0x8103791000021c,0x33a000027c03ba0,0x814d3b1000000,0x21db9000001591b9],p [0x82439a200000,0xc37d9000002437e,0x9000000437b10000,0x5416da000005416,0x5a000009816da000,0xa810134a000f02c1,0x2ca000a804099a00,0xa804091a000f004,0x169a000082c4b9a0,0x13004099a010202,0xc138a1e00810138a],p [0x96019990000c,0x5419b100018056fb,0x900008cc8db10000,0x2816da000501013,0x4a000182c12ca000,0x54033a00050040,0x99a0001804169a00,0x9803ba000082c,0x13aa0300810138a0,0x2839da000182,0x439ca00018043992],p [0x5004133a00000,0x459b2000186402b,0xa001f86402ba000c,0x80458b20001804ad,0xb9000023403ba000,0x180487b900008148,0x7b1000022803ba00,0x3ac033a00003d0,0x3ba000017819b90,0x5f5b9000000,0x5f3b9000000629b9],p [0x1583b900001,0x4419b9000016019d,0x9000000455b10000,0x84c41aa000084c5b,0xb2000023803ba000,0x180441aa00018045,0xbb2000d028033a00,0x5004279a1a01804,0x269a0007004d1b10,0x4d1b1000180,0x573b900003b803ba],p [0x4c55f900000,0xc55f90000028416,0xa00000285b7a0001,0x84c40ca000184c5a,0xda000d028265a000,0x2d0137a00000005,0x7f90000064147a00,0xc58fa0000064,0x2a7a00000fc58fa0,0x6456f9000000,0x201f9000181486f9]]
def p10u2d5 := pageBank E 7 125 50 #[p [0x2dc,0x164400000b68059,0x1000416250164402,0x6008100591081016,0x901607c01020240,0x581000016091d724,0x10202475810001,0xe01014c40004f80,0x405b100010c01016,0xc40534300404b100,0x21f0164400000,0x443b10000a4011,0xac400000b6c0591],p [0x4c01,0x16c40010582405a,0x1180408090160400,0xa82c04d900002a,0xb011640000002c7,0x6d900004c0b01364,0x150202405490000,0x8091df2401e0582,0x404c90000020411e,0x4401500810059100,0x5402040144400000,0x81077910078020b0,0x1244000008104391],p [0xfc3201,0x12c40000c80550b,0x100011a01016c400,0xb5405910001d6,0x1014c40007a0040,0x5b100000001626c4,0xf8140c990000,0x4405032c40000502,0xc04d900280809015,0x240030582404c900,0x2a01014c400000,0x477b1002802040,0x16440030082c0491],p [0x43e05,0x12440004500405b,0x1000002af0164400,0x10988005a100011c,0x1016c4003008800,0x5a100681401014c4,0xa0084c0591d00c,0x21301244000009e,0x405910000027910e,0x440010b07c049100,0x60021f0124400077,0x405b1002802090,0x14c40030c80404b1],p [0x86f640000009837d,0x900003c090df2400,0xf0043791000002,0x250de44001020243,0x7810000026c02cc4,0x814d5a10000,0x15f6e4000009b,0x40b3100001420015,0xa40030988004c900,0x681413011640000c,0x8280479000032150,0x11e40000006586f9],p [0x609,0xdf2400001804379,0x1000002090de8400,0xa82c124a00002a,0x105a680000a8041,0x61a00004c0105a68,0x1500810130a0078,0x20b04a280000a82,0x4394a00002a010e6,0x480000a804391200,0x4c010e64801e00,0x8243982000000150,0xdf64000000543759],p [0xc0213,0x16a4801a05004261,0xa0000000115ec400,0xc828023a000006,0x1162c80000c8540,0x23a00007e01162c8,0xc80456b10000,0x140b049280000500,0x4169a0028020404c,0x280030082c128a00,0x14090e52800005,0x43992000c02090,0xe6080000002837d9],p [0x285579000006,0x13153640000504c4,0x4a0000141316968,0x28587a0000,0x315be40000005,0x4587a0000003f15b,0xe40000084c55b100,0x601156c400005,0x4412a000014011,0x6cc80030084c408a]]
def p10u2d6 := pageBank E 6 42 50 #[p [0xd0280213,0x104401905004043,0x100642a01010c400,0xc80586b1002816,0x90112400a0082c0,0x4915004080901404,0x6010582404810054,0x1609011240000582,0x476c90054020b012,0x440150082c041100,0x98020b01246a0102,0x240501000408091,0xde07c01058240481],p [0x7e01,0x15ac400a0082c120,0xa002802090e40800,0x50243749000014,0x10de44003008243,0x7810054020b04828,0x150082439020000,0x2a090dd240000a80,0x4379100002a010dc,0x4400013004379100,0x7802090de0400a09,0x8800449002802200,0x1484601098800481],p [0x141315164,0x2856790000,0x15159e40000500,0x45531000c0213152,0x4400a0084c400a00,0x2802131684800005,0x45832000006011,0x5ac40000a8045832]]
def p10u2d7 := pageBank E 5 8 50 #[p [0x28,0x213150440000500,0x4563100002a01158,0xc400a00824370100,0x5402090dc0540109,0x8800401500416090,0x1006a01058240401]]
namespace Cp8u4d4
def R := chunk B p8u4d4 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe noNext ok
theorem a0 : R 0 7 (p [0x502082,0x828940a05028105,0xa2820a0502082b0,0x2082810502815902,0x8105020824a05020,0x8280281428a10085,0xc321001011450004,0x92492c9254d29609,0x215a0494b6c82010,0xa860208201450009,0x2417082482c10414,0x51018cd0282c5140]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d4
namespace Cp8u4d3
def R := chunk B p8u4d3 p8u4d4 7 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem a0 : Q 0 [0x12482e1,0x4905820828a0c66,0x3105145860003e02,0xea96d5427c415d55,0x1aa00f92c8982bb3,0x18c0aacc63154826,0x10601f02cac61208,0x92489818f4940c0,0xc7802f649248a455,0x29148549245523b0,0x1754c26fea9481c9,0x148aa52285681655,0x29116562baa9548b,0x2b15515002ec30c0,0x5186186167628a28,0xbb6c96e9329a17e3,0x2329a1394d06a803,0xc920b84124160820,0xa2880c668141628a,0x7a4d599aa1ef8,0xc8d52dab6e4b2256,0x4511838d82ba0e3,0x4106038023007c17,0x918604180924820c,0x76d0dc0c3a1ba4b,0x2482e10490582082,0x8a20141628a012d8,0x6adaaa0f1b5551aa,0xe00048b868423a,0x5088048c35211c68,0x471386a43aa803e3,0x4a6f30ee25526126,0x1265261d4e871ba1] := by decide +kernel
theorem a1 : Q 8 [0x9,0xa08ac11582682530,0x4d042608af14c520,0x8208208381868288,0x2081b820c10d0510,0x41c21a082f1a0c34,0x1a74ef4ec2010a86,0x20820145000c05f,0x92dc9027c03f8969,0x2492592492a51c12,0xa52049481db0ec0f,0xc7693f5263b0171d,0xb0c03c01d2492481,0x9248768e0942902,0x92db602f03ff50bf,0xd1c7f4b7edaa803a,0x502810413d8209e,0xc104d0413da14104,0x102f041341050208,0x20820a0410410508,0xc3da04560030f68,0x1445400bb0c30146,0x1861859d8a28a2ed,0xb6a69f986b94f378,0xe0ca6a32987bab6a,0x492490b924921524,0xa9445152045058a2,0x813a4c4638e2391f,0xa0afedb880382902,0x8104174104f6082a,0x8209ed940820820a,0x410409c104d0414,0x820838142030f68,0x1940061ed020b249] := by decide +kernel
theorem a2 : Q 16 [0x5020,0xa04104940a050050,0x285165b306081b82,0x4e492d24924a249,0x280a495208294049,0x48a6ba20fe2b47f1,0x5a4fd61db6a49249,0x20a4940524a180a,0x501055a9afea53fa,0x38fe8e3fb688ed00,0x5d86180a30c30145,0x165028bb6369d831,0xc2dca60ef8a0b94d,0x9ca683554610085,0xc321040451400327,0xbe0c7240df00fe25,0xa492496492582485,0x681252db21d81f8e,0xc2dfd47f1d80b8ed,0x8618ea3492492042,0x496092850292db64,0xf703ff41dfd1c7f4,0xb7edaaa8d2492485,0xc92490a921454851,0x458501ba3f88c71c,0x4682fe82bfb6e2a3] := by decide +kernel
theorem a3 : R 24 7 (p [0x64855,0x85c2ec30a2ec083b,0x6c2e6c9c18a18e2a,0x5be25a492490a921,0xda49024a49022a15,0x8ac5145161317f41,0xfe10b785263b61fc,0xd061008543010402,0x8a001897be64db83,0x1f007a4924903928,0x52481492428a8562,0xb145145cd98bfa94,0xfe83bfa85feda534,0x1820a0502082b028,0x105028159039b06d,0x53dc102fc4b4924,0xa0290ad248105248,0x1052808208acc5c5,0x69ae2b03f1581f8e,0xd864bb4104104104,0x5d01041041141808,0x20c1677011450456,0x2b145c183fba94e2,0x341711c8f14188ed]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 31 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x9,0xa08ac115826822b0,0x65045609b1d04d04,0x104104180c341441,0x41067221a0a2082,0x6c064a0c30186834,0xc3418791ffe55fdd,0x18fe46bc05ce62b1,0x58ac562b15a22be4,0x562b158ac5688b7d,0x27b34562b17f4456,0x7b11a22b3d84f911,0x8b7aa38b7aa7a2c8,0xbc5bccfd26932073,0x58ac562b158ac568,0x8acf668ac562b15a,0x2b3f4f668ac563ee,0x88acf62b4457c84f,0x9098ffaa3a2d3fd1,0x699e8b34799ea433,0x59a6ca13099a0b37,0x936534266f26f268,0x4e57982e5059bccb,0xc84ca604e1357f54,0xfa1a7f8afac3d0d3,0xdd06cb219ac562b1,0x58ac562b058ac161,0x3158ac562b44560b,0x158ac568acfd3dca,0x8fa7b95660b9463c,0x8bfa699fd3587458,0x8bc8d36e3359ecf6,0x7b3dca13059ecc67,0xb3d9ee53d98cf663,0x3d9b298f56e98cf6,0xb9416b33d82cd1a,0xf33ffd9a3fed3dc5,0x7c45cb65b219ac00,0x9170d08474a1100,0x9186a4238d08e270,0xd4875501fc694de6,0x1dc4aa4c24c24ca4,0xc3a9d0e374202e93,0x1ccc068319c8c06,0x5b45145184774a32,0xa28a30a34a26a34c,0x34a26ba01f4c2b39,0x6136139a4c87a90d,0x96e34d90cb600e6b] := by decide +kernel
theorem a1 : Q 8 [0x8a28a3,0x3b4694677ca28d28,0xd28ced1a7d087a51,0x3417ea33b05ced67,0x483faab90ca1c86a,0x6e22e22e8b4d8af9,0x6e4905c20920b041,0x5144063340a0b14,0x5001dc1bd5067540,0x9f104f540fd500fc,0x9644ac08a23071b0,0x5741c6820c070046,0x7782f230c083012,0x4904180eda1b8187,0x437494505f17e6c8,0x238a06e9249215a1,0x5a450ac54924856a,0x91d837a46116f548,0x3921da15a15a450a,0xc1650ad0ad228560,0x8a2f2288c5e45761,0xff8465dd693840b,0xc05c01d249242b42,0xb48a158392490ad7,0xbe833a47d59af41c,0x97a8568569142b05,0x215a15a450ac5145,0xe45098bc8bc82f87,0xfbaf36eb2877596c,0x600fb1228b85971,0xa282f1a2e270b850,0x9e345e71a2e14929,0x932932920b265270,0xa131651791651451,0x4a6294c264be294c,0xa60ae2f3f3197ade,0x6c6783adacf80c01,0xd249252a15a05a15,0x922a49215a15a450,0xac949215af7d04f4,0x8fab35e824a15af5,0x22bd049549059329,0x20b241608e936d94,0x3b6f06eb11719803,0x800122e941ef02c1,0xef000918d07bc630,0x7bc3138d0eaa07f8,0xc653d58770265265,0x24164ca4fa302f1b,0x8178c606e05e032d,0x80d67c6622e03007] := by decide +kernel
theorem a2 : Q 16 [0x158ac562b1,0x58ae91598c562b15,0x8ac5616e8a27b3d8,0xac568a22fe7b3dd2,0x898dd56943712743,0x728f17f55749917a,0x2d269b4da28a28d2,0x8d289a7b451a7d0a,0xfa5134f74a34a23e,0xe633dd2898cf66d2,0x9b12755a87aaca1c,0xa1d33d17af4d367b,0x3d9ecf73b3dcef93,0x19ecf67b34f73b3d,0x98cf6688cc60b799,0x8cf73b05ba7b1f79,0xd9b8328ffda8790d,0x4df06b0e2becbe9a,0x6e4905c20920b041,0x51441451618004f,0x84baa11ea853e210,0xea81faa01f0c7118,0x8c31c4602c2b0c62,0x571192410406387b,0x90009f1018e1ec40,0x6c00b92880c72506,0x30639599bcac55d5,0x7f0371afe4e68a2,0x8a34a34a32b45146,0x9a425e944d31d28d,0x22fe89aed28cadd9,0x5d287e1fe87e25ea,0xb55702f33f16f498,0xf396d14514694694,0x4d31a28d3e847d28,0x9a63a51a497d1351,0xa5195f32b9599b87,0xfaac51d5650e5b34,0x745ebfb2d98cc60b,0xe676639598e56630,0x598e56639598e566,0x39d82e76f331cecc,0x73be4a7cbce572b1,0x5712f4bf14777f53,0x759f4f7a1b2ff65b] := by decide +kernel
theorem a3 : Q 24 [0x124,0x9248109258250a40,0xa4b6d835c33fd0df,0xf42bfd08ff419d50,0xf045609ec115827,0xb05104f609a09ee5,0x3390410410410d79,0x21ec1158209ec106,0x30f608ac104487b,0x456243d822b1c82,0x89b9b3536699b82f,0x8fff273158ac562b,0x158ac33d144f67b1,0x58ad27c562b4513d,0x9ec562ba5134f74a,0x2633d9a68bf9eb8b,0xf8938bf87f87faa3,0x8b7a4f77ace62311,0x80b88ce42b3913b8,0x8c920820e61b2722,0x8017251041cc098,0xb02639928e4733bc,0xdab839d8abfcd5ff,0x939a28a28d28d28c,0xed145116fa51a513,0x5da51a5134170a26,0x1f3b7677492f9eba,0xaca3c97c4bc65d53,0xc5bd2638ecb45145,0x1a51a5137945159d,0x28d289a8d28d28ce,0xc17ea23ef3b05cee,0x9cd9ebaad43d5628,0xf9b4ff45eb4365a4,0x92490b9249215242,0x8a902282c5142fc2,0xdc4615e230c7f421,0xfd04fc403c13d822,0xb045609ec115827b,0x5504f6158882082,0x8208061ec115820,0x82085fc90f608ac1,0x64361ec115890f6,0xca016016634d98f,0x6683f8238c7ba73] := by decide +kernel
theorem a4 : R 32 4 (p [0x176186028c3,0xc30b3b145145db6,0xd4d21ee1de530dfc,0x431ca614e5302754,0x3c2010a86020805,0x1400306be0f7242f,0xf04fe077492492c9,0x24b04a9481252076,0xc3b0cf1d877fa16e,0x3b0971d837873807,0x826822b045609a08,0xac194115826c7413,0x4104104106030d05,0x10410418039e1a0a,0x20826c064a0c3018,0x6834c341879ddf23,0x8eea6f91e7017207]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 36 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : Q 0 [0x26822b04560,0x9a08ac194115826c,0x7413410410410603,0xd0510410418045e,0x1a0a20826c064a0c,0x30186834c3418790,0xf7e439dd0c7e427c,0x1bc0fc562b158ac5,0x62b4457c8ac562b1,0x58ad1a443cf668ac,0x5634e88acf623445,0x67b09f2231970ef1,0x970df4585f8cb84b,0x83381b8838038ac5,0x62b158ac5688acf6,0x68ac562b15a3e87f,0x9ecd158ac87d1159,0xec5688af909f2130,0xf70ef4586ba2c2dd,0x1611e0be05e43007,0x34d94261334166f2,0x6ca684cde4de4d09,0xcaf305ca0b379979,0x994c2650e1ce1bf,0x430d71870afa1843,0x82b81390c01c562b,0x158ac562b058ac16,0x13158ac562b44560,0xb158ac568fa19e7b,0x951f4f72acc17286,0x385ff4c2dfa615e8,0xb07f04f01f718039,0xecf67b3dca13059e,0xcc67b3d9ee53d98c,0xf6633d9b298dd0a7,0x319ec17282d667b0,0x59a13e12ffb08ffd,0x8438c383f82380b9,0xc01c0009170d084,0x74a11009186a4238,0xd08e270d48755077,0xc694de61dc4aa4c2,0x4c24ca4c3a9d0e37,0x420de0ce0305f018,0x2b8cc13c0608e8a2,0x8a308ee946545146,0x146944d46986944d,0x79bb4c2b39613610,0x3f0372181790c09d,0xc603e4301700f007] := by decide +kernel
theorem a1 : R 8 1 (p [0x924170824,0x82c104145100a0b1,0x450045c43d50ff54,0x47f10cf5429d5077]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d1
namespace Cp8u4d0
def R := chunk B p8u4d0 p8u4d1 9 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem a0 : R 0 1 (p [0x4514,0x5184774a32a28a30,0xa34a26a34c34a26b,0xa08f4c2b39613610,0x3f0372181790c09d,0xc603e4301700f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d5
def R := chunk B p9u3d5 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe noNext ok
theorem a0 : R 0 3 0x490192492480c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 3 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x1eb9,0x30c2c170bb007692,0x4174001f24924060,0x800830800a001c01,0x2488c16170493482,0x305076076c0e374,0xd810409a4905c209,0x20b0410514406334,0xa0b145030b81db0,0x38dd85074d800119,0x2417082484c00b82,0xa2880c668b0b140] := by decide +kernel
theorem a1 : Q 8 [0x640a088,0x2a000f0500504502,0x925a180c08a40a50,0x3838d81205240a,0x914460b8483c7149,0x1800a341002c0c0,0x5140124920b84824,0x901924920c209019,0x241609202e014510,0x4920b8483c72480c] := by decide +kernel
theorem a2 : Q 16 [0x4c28b24028b8,0x1028b05140204104,0x401400012b0a288,0x2e82c145d80a0514,0x6485d00a28b10145,0x828008208051640,0x12492485c92490a9,0x254a228a90a0b858,0xa2ac92492d020456,0x9240823205044150,0x78c1c6a00a088292] := by decide +kernel
theorem a3 : Q 24 [0xa068041001,0x402c0000d0080418,0xa0cb00006145076,0x76141941d368000,0x402082014500014,0xda050c031a30145,0x61703b0bb03283,0xb0a0e9b480013a1a,0x4905c2092492080c] := by decide +kernel
theorem a4 : Q 32 [0x12022030820,0x145000000a340208,0xa0160012492482,0x82e09018e0810085,0x430104100a280045,0x2492246404582406,0x3902009150c00820,0x828a2800122ed851,0x5160b8102814516,0x4020100228a00] := by decide +kernel
theorem a5 : Q 40 [0x10082400514024,0x542e42c174028a28,0xa281451249024c4c,0xc06b8a9b05b04b40,0x2110820805140004,0x2e480c09313301ae,0x2c8c16c5a0010680,0x1400b812490585c,0x1049268203124924,0x85c9285242a49528,0x8a2a4282e1628b0b] := by decide +kernel
theorem a6 : Q 48 [0x924942d242e492,0x4801601b000cb063,0x18a2a0001001a410,0x828a80024905c20,0x9213041051441451,0x6170800811082080,0x8145000104093168,0x418b685180070800,0x842080580000014,0x6182860c30145000] := by decide +kernel
theorem a7 : R 56 4 (p [0x412204b04b1,0xf31536146003e080,0x31c5a1062da14600,0x5f00960c7d9b1707,0x947835c5a10048b8,0x6404105141145000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 60 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x8a23031,0xb81c0e18602fc280,0xf8c3020c071381df,0x381d80440015009,0xc46034200a02088c,0x6a80c50013838d81,0xa08a8022488c463,0xb01bc91441223118,0xec74982084c24c22,0x9908e4d0a9388563,0xa3957571d04ba492,0x122e1819c02f,0xeb412c02461950ee,0x543a4938654a6f3c,0x4aa4e24e24e24e39,0x5cae572a0ae0b04f,0x47c40fd503702f0,0x2775dc5d55d55dc7,0x155d5756f3571007,0xc71555d89145c29a,0xf1a280fe345c5327,0xb8529e34529e345,0xc531492993893293,0x89328a494c5098a5,0x317914a628a53caa,0xa02e69b284c26680,0x79bc9af394d099a5,0x337935e61395e78c,0xbccaf3e4a7c84de6,0xadbab000245c3421,0x1d28440646546a42,0x38d08e270d487550,0x7c694de61d27126,0x1271261d4e871ba1] := by decide +kernel
theorem a1 : Q 8 [0x3360,0x76c0e374da614c5c,0x52e7249dc5297140,0x7c5358a6b000245c,0x30c6844024618634,0x2389c353c80eaa02,0xf89549271a4c3b63,0x743a9a405bd40a08,0xa40a030b82d4c1c3,0x71b03aa0057071b,0x240a48140122e03,0x2a8223043a0880b4,0x2814114814a006f0,0x71b0240a48143ee0,0xb855a1428ec1265,0x41114944c281428e,0xd205214503f04509,0x8a2a147681428ed2,0x50001228d8a088c,0xfe822005a140a08,0xa40a5001b838d812,0x5240ad89c343057,0x46586570386067c3,0x2b8500f19224980e,0x5b60404400091701,0xa51a10822a031400,0xbe0e36042822a008] := by decide +kernel
theorem a2 : Q 16 [0x4820c07,0xa9020c0412490a7,0x8482c9c492092230,0x6024ca1020c0713a,0x1a482d2e4c974549,0x249149c459192292,0x29215e2c2d9649c4,0x5f596596490a715d,0x27127124926160b2,0x7127127d27127127,0x1249255271271271,0x4802288c180e3702,0xc07004609f82f23,0xc08301249041808,0x1a4b81a749743400,0x9172a0b78609f00,0xb0091950ee1950e9,0x24e543ba57ce543b,0x9527156a64924e3e,0x84b8772b95cae552,0x49252a15a05a1592,0x2a49215a15a450ac,0x949215af7d09748f,0xab35e824a15af522,0xbd255c4905932920,0xb24161020a0882b4,0x71a8028220ac62f,0x8b9f46b924ef8a5f,0x43e35a041411056,0x80a00a08a056427c,0x85f8c7c9277c52f8,0x1ff047a492490311,0x492481492409b124,0x4140a34c5cd2e734,0xc7e527734a5c1df5] := by decide +kernel
theorem a3 : Q 24 [0x1a7a04180e1,0x41041060219f0104,0x1408200048b82caa,0x883b54110163af4,0xa088090441c6a50,0x63838d81205240a,0x13313b0190cfc30c,0xa80c70a8559f42b8,0xa615c530ab2ce1a5,0x7ce543b99559672a,0xc85fed95cae572a0,0x5252051200481589,0x449217e093293895,0x9544c20927341125,0x13ea05130a40a581,0x14460c071a08301c,0x1182de0bc81b020,0xc071208301db4370,0x34e86e86800d0692,0x2e1860b700b06834,0x91861950e932932e,0x98974af9ca94f12,0xa9249388776cae57,0x2b9595801517b245,0xc30c68442a152461,0x8634238a64e38a61,0x5d494c2a1d5712a9,0x24932930ed8dd0ea,0x694282c88c180932,0x9208301c09049242,0xbe120b2702410499,0x6120b04514106038,0x9264b81c5e869331] := by decide +kernel
theorem a4 : Q 32 [0xb7a81411012051,0x2305a9411071a822,0xa011f071b0240a48,0x1592cc92b02288c1,0xc6c15d071b810603,0x802308bc17918120,0x920924820c076d0d,0xc0c3a1ba4a48a28a,0x99f5028987025205,0x604a24910f049949,0xc4a271411071cd13,0x929130824ca9205,0xdb042fa815a9c32,0x40ac10c20e08a130,0x49392052d4ad0838,0xd5a14815b13b038d,0xc2f208c088300460,0xff82f230cae04984,0xe272a0e9b6da5c2a,0x17d008d4e1965861,0x83df0a1de312088c,0x240adb2cb6370a23,0x7038d181106008c,0x1cf05e4618126124,0x920e9b6da1d89c86,0x870b05746597a303,0x860dfc294c61435c,0x6489260396d81d8d] := by decide +kernel
theorem a5 : Q 40 [0x2,0x4905c209213002e0,0x828a20319a2c2c50,0x45c8dd599aaf6f8,0x8a3ab53562692492,0x950ad02d0ac91525,0xea42b42b48a15929,0x242b5efa28e91f56,0x6bd04942b5ea457a,0x4ab8920b27124164,0xe29022b7b8301c68,0x5b020e360bc8208c,0x27f05e4618106024,0x9208301db4370264,0xfa1ba2a1020d041a,0x1520223a250c0104,0x10104104410d80a,0x389c069581958047,0xc12480065b2256c2,0xb0c649e1526330f0,0xc30c2f3862492492,0x49db6db60ffd83df,0x625ed68498a430c2,0x4c9f453b7c3b093c,0x930c3009186184fc,0x3a4938695f384dc0,0x97e2445c9249c491,0xfdb2b841f073e0d,0xf152250a2926b82f,0x22929382f285160b,0x5170a4c260a4930,0x5028a28bb0938a39,0x145358a391450d71,0x459cc4623017119c,0x8b6b9c8a6732482c,0x1391cc364e498272,0x17250289c8e604f,0x12e5639143bc7239] := by decide +kernel
theorem a6 : Q 48 [0x400418400502be0,0xc93d33c53e4c8f1,0x6f5b83de491182c2,0xe09269040600ff0c,0x3133053e2c8c16c1,0x2c0053e195c9170c,0x30ab814f0a854918,0x61950e938938e298,0x572a53347c4aa492,0x4e24e3b6572b85c2,0x83b038dd850703b0,0x208088a6b14b9c92,0x7714a5c5358a01e2,0x9ac5076076c0e374,0xd81040985498b332,0x536296c5358a1de2,0xb2e4905c20920b04,0x105144063340a0b1,0x450049d26accd529,0xfc646a96d5b70b81,0xdb038dd85074d800,0x1116d62ccc94d8a5,0xb14d6286b8acb924,0x17082482c1041451,0xa0b1450096c356,0xd55078daaa8d5017] := by decide +kernel
theorem a7 : Q 56 [0x24905c2,0x412480c01ce12626,0x61062c8c16c5a340,0x20800a065c012649,0xeb720c9b728f017e,0xb6491182c2e09049,0xa49012c30c12c20c,0x5d182d8027924906,0x10480c093133031e,0xa7c99182d8b6482,0xc12405c028a20903,0xc4cc14f81872646,0xb62d905c241e392,0x406017f0931330ca,0xe2c8c16c5beb930c,0x2c170bb0076145dc,0x53b70cf998a53e2c,0x8c52d8b6c920ba01,0x6f924920300b3849,0x899829f16460b62d] := by decide +kernel
theorem a8 : Q 64 [0x6,0x408a2306038d0810,0x60380230cfc17903,0x604180924820c076,0xd0dd8d7a1bb2a4a0,0x5911830126515020,0xc049009248bbc241,0x64e2490499418093,0x2924820c0713a1a4,0x8309325d25c81411,0x5402de0a00a08a0,0x525927a679964a6f,0x16f1af1cd6408a23,0x6038d0810603802,0x30b3c17918604180,0x924820c076d0dd82,0x3f4376c568603022,0x9029402be0e36048,0x14902b24f4cf20c9,0x91e2da49249032c4,0x9248149240c19749,0x105028d499ba9acb,0x9536696c1dcd7228,0x8c1709078e292030,0xcf844713306b164,0x60b6350051a08016,0x6028a009330f4cf,0x14f9323c5bc1bfad] := by decide +kernel
theorem a9 : Q 72 [0x12482e1240816c,0x12f821f0a314c1c1,0x6c5a868808221450,0x312fe21fca324c1f,0x16f5b86bd2492485,0xc92490a92145050a,0x293792f88c87c46a,0x3f4b7e92f11a73d9,0xecf67b94260b3d98,0xcf67b3d88cf6633d,0x98cf66ca637469cc,0x67b05ca0b3ff5982,0xcd000245ca851e1a,0xd00b0091950ee195,0xe924e543b950ee5,0x49c55b9924938fa4,0xb0ee572b95caa88a,0x9224a24940608126,0xd62661062c8c16c,0x6b902288c180e370,0x208301c811863e0b,0xc8c3020c04900830,0x1db657034ec73d0d,0x19028220a83c60e3,0x5005044149649e99,0xebd929bc5bc6bc73] := by decide +kernel
theorem a10 : Q 80 [0x23b2405c80b00f,0x60b00b542b249340,0x6334efe1ec49301b,0x70639deae1ec4100,0x2e4a277318e11802,0xc18c104f60820820,0x9a6c74180a27b041,0x4104d04f7018682,0x8209a09ee01af80,0x832832c06220c318,0x32c34c70190187b8,0x2e82080c0828c3c3,0x87af05b147fc16c6,0xb24120c208812f82,0x1f0a30a324c1c16c,0x5b241609202c5144,0x11026f043e14609b,0xc930705b16c82e12,0x40828c12f821f0a3,0x14c1c16c5b0bf261,0x8582e145db0a4de2,0x937a8c87c5518a60,0xe296c5b40160c040,0xb145400c4df887f,0x28c9307c5bc36fad] := by decide +kernel
theorem a11 : Q 88 [0x3,0x624514a79462e150,0x7a762e270a53ca8b,0x8529e545c294c9c4,0xa77324927111963e,0x549245298a5314a6,0x294c5298a5314263,0xb14a6294e4905c20,0x92130400b828a20b,0xb14585c200e392f,0xaa43eadcf1b9ab53,0x56269249242e4924,0x85490a2a4282e162,0x8a4b2588c96232c7,0xf547e84be3a3cb64,0x4e43b1897c5d8525,0xf0a9c30c30c30c4e,0x1c7241258249db65,0x761afdb6d897b2b0,0xc71188c31c7602c2,0xb0c6257119241018,0xe031c3dc800e3880,0xc70f64c00b3402e4,0xa2031c9418c18d22,0x9148a45629148d22,0x7739491494ed2452,0x222492412437e903,0x12102292497a86fd,0x256a8491525eaf52,0x5eaf494bd5eaf57a,0x492bd5e8223255c4,0x69d7abd24927dc62,0x6bd061ec19002083,0x1060322042e0b60,0x8bc11f8a3fe0b635] := by decide +kernel
theorem a12 : Q 96 [0x1249285a1,0x72492809138244e0,0xda0e0d0dfa918b6a,0x4922524a14901450,0x5dfc1b41c1a30752,0x356936a49242e494,0x646091383683834,0x60ea462da49390a0,0xa145428228a2a267,0x7edb49c19260e4c8,0xc9b49b4507242822,0x8a08a28229244ecd,0xa49b39260e4c8c9b,0x49b64905c2092130,0x41051441451089c8,0x9d536f5707892d51,0xa756472482e82172,0x9048828c12f821f,0xa3146fc16c5a829,0x80820145900c4bfa,0xdc8326dca3c13fad] := by decide +kernel
theorem a13 : Q 104 [0x1464,0x85028a2c40502924,0xb66d25064da4a8c9,0xa7249690ad24924,0x9280a50120f06460,0xa6c1c1a1ff523175,0x48569249249280a0,0x483c14d838343fea,0x46991c1d50288208,0x281408a8140c1582,0xa841f1370d9e0ff,0xc91932307549215a,0x49242e4940503c12,0x2705360c8d0ffa91,0x8baa49249240e809,0x138368368383460e,0xa464da9248949429,0x2428b0176f06d070,0x60da8c1d48c9b524,0x85c9280a078244e0,0xda0a07a30752316d] := by decide +kernel
theorem a14 : Q 112 [0x6537337289585d85,0x5ef0a9930c24930b,0x87221b890493b6db,0x695edb12f6541068,0x206041041041c080,0x3157e41ecd8b83c4,0x7f90635c2e156996,0xa72156070a4fe2e6,0xc9c18a47e28078a6,0xb159600341a48b86,0x1ad00b0683491861,0x950e932932e09897,0x2a53c4aa4924e21d,0xdb2b95cae5657ab4,0x8569029241029028,0x14983a8283053609,0x6c139ec5a4856924,0x90a8105028140a4c,0x1d4141829b04b609,0xcc96971ef4b2cb61,0x45176db0b68a44f6,0xda29b38a60e2c8c5,0xb49589144145828b,0xb01450492edb4941,0x9369270e4857924b] := by decide +kernel
theorem a15 : Q 120 [0x12,0x492c9249240da092,0xd66d5a887d4cedb5,0x249285649240a049,0x6092d66d5a887d4c,0xc5a924b24925819a,0x50479d66d5a887d4,0xcd5bad4924b24920,0x496092d66d5a887d,0x4cc5a12596430060,0x312f12f267db6e2,0x1fd3316a49249021,0x24b050ac92da77b4,0x4c79fdcdfb13f487,0xfd99ab1349249249,0x240824b500ead56a,0x21f533649601c208,0x802800031e5efd6,0xe41936e3dfc16e2d] := by decide +kernel
theorem a16 : Q 128 [0x240c49249281024,0xb44b59b56a21f533,0x168f7a1ad25a67da,0xa30cf92417082490,0x4920258258b4267d,0xb685180c79851648,0x5140a051452496c,0x92c980726d26d254,0x6485fa49680c0702,0x8b5887f10ee08bc,0x586f1acd5215a492,0x49029248125824b5,0x3349b4f5ea663549,0x241249206005a047,0x9d66d5aad443ea66,0x2d492c9248125824,0xb4aaead443ea662d] := by decide +kernel
theorem a17 : Q 136 [0x924a949649,0x258285124a40ed87,0x63ce3b27ff4f9c76,0x4be3b23789c4f225,0x24944a049201249,0x64b67e6c92d925b2,0x4beca4c925e5a219,0x13961b0a3ce293fb,0x244e292f8a4be2a4,0xf5b8143120ad4e05,0x6c28f38a4fec9138,0xa4de2a4f12f30d24,0x924a24924a980a54,0xa40829020cc3b1e7,0x1d93ffa6ee3b7071,0xdae39b6e590d9022,0xb0b6d851e717e6c9,0x138a4be2a4c549eb,0x5215a4a249251240,0x139833359b49b445,0xea66350410410410,0x4105028804196b9a,0xc39789b85bc75f35] := by decide +kernel
theorem a18 : Q 144 [0x50040200280,0x5819878979064e8f,0x28f07f825a492490,0x49249031248180b4,0x91045041ac336d35,0x72da69efaa5de06,0xd040201543001987,0xaddf326dca3d6e0f,0x788140e05022b050,0x20c15820a96b9f38,0x41f085e24c54983a,0xed92c08c0920ec0e,0x14962fcc9644e293,0x78a93c4bc4bc0a1b,0x120ad4e056c851e7,0x149fd9227149bc54,0x9e25e61841521018,0xc3cf8a3f147b244,0xf897f24c5a120690,0x22080400c3cf9279,0x7bd9377ce0f9262d] := by decide +kernel
theorem a19 : Q 152 [0x121a20008051,0x400312f12f163db6,0xe51e13f168005020,0x1001402c00330f12,0xf7cc9d1e26fc26e0,0x97248248282e0903,0xc5a2d08326d0a30,0x25f96c83dbe68958,0x5d8528f1987b6181,0x248bb0bf31907892,0x49276db695edb12f,0x6b62904912305824,0x120618b420c5a4da,0xf7c08f840122a18,0x1041451400344f5,0x2c989e1c7c22e48b,0xb624414582814582,0x8a492c964b27e64d,0xa4da49379221f000,0x26100828a00cc3d6,0xe41936eb70d7e107] := by decide +kernel
theorem a20 : Q 160 [0x19643b,0xdbe689585d05e41c,0x6ed01c05245c08b8,0x6c294c641e80924c,0x76041db43743544,0x10a821100312f12f,0x147b244f897f24c5,0xa90a468925940090,0x30f3e41e61b2edf8,0x9bf30c5a12150180,0x312f12f7cc9227c,0x4bf9262d4a748542,0xa145045145145145,0x24964b2593f32489,0xc926f24edc5b4241,0xa1420030000625e,0x25ef99244f897f24,0xc5b92d4e1922725b,0x6d851e7149fd977f,0x149bc5618ac3d684,0x821501800312f12f,0x7cc9227c4bf9262d] := by decide +kernel
theorem a21 : Q 168 [0x5858c30,0x1801825be789ff66,0xc5c1e51e29f04b00,0x20c5ec9170c35a09,0x6150a9230c32a1d2,0x71271c530ae25524,0x9271271db2b95caa,0xbab005d86181234e,0xc6180b0b145176db,0x534d2c9fca79bc70,0x653b994dedd589a4,0x92490b9250a48549,0xa2a4282e1628b0b,0x899f388e2623c1fb,0x73f451f189829040,0xa04441000649e39e,0x2af2483f10be498d,0x648a0af406020820,0x822d6221c48c16c5,0x6f70939a820a0502,0x90282050ad028149,0x83a8258e0a6c12d8,0x3ae32708142b0854,0x20010081897897b,0xe64913e787c88e35] := by decide +kernel
theorem a22 : Q 176 [0x309000281d700,0x31e28fd6e41936e,0x51e15716c9241617,0x41249a480961860,0x961062e8c28c0a78,0x186d861804b147ec,0xde419383ca3c53e2,0xd1ef1b6c28c28bb6,0xc90a6ce2fcd33f36,0x29b38aa314a7c5b4,0x170d0b180030096,0xf9ef9ecd8b83ca3c,0x53e2dc2e185d869d,0xe145db6db52293f8,0xb9b27062a8c529f1,0x507ad005d8603009,0x6f9ef9ecd8b83ca3,0xc83168a361b0b873,0xf6db6a4528f17364,0xe0c5518a53fadc83] := by decide +kernel
theorem a23 : Q 184 [0x2803050c180a2800,0x661eb720c9b7137e,0x1871681a0120028a,0x1e3c4bc4bd7b25,0x3f28f0bf8b49151,0x390b05028a28a281,0x40a492edb4936726,0xd249bc917716d402,0xd1082014500003bf,0x897897be64913e51,0xe167168028806014,0x306340a28000cc3d,0x6e41936e1b7c1bfa,0xd034020805140031,0x2f12f7cc991e2de0,0xe7168140d0013b14,0x5c308001907b3790,0x64e0f28f14f8b401,0x760360025af7be79,0x55c540fca3ccae2d] := by decide +kernel
theorem a24 : R 192 6 (p [0xb0,0x282050060050292c,0x93d33c8326478b78,0xd63500e590281420,0xf18050ad02b24f4c,0xf5ec94de2de087c6,0xb072c8140a8077c0,0x2856814b24f4cf7c,0xc94de2de07fc11e0,0x8d10820205140007,0x8f12f12f5ec940fc,0xa3c33e35005d80c0,0x1c302025af7be7a6,0x62c8f16f1ac6a10c,0x108402c000c4bc4,0xbc8326dca3c31e2d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 198 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x48a452291,0x50a1d808f48a48a4,0x9245105229249029,0x248136248828146b,0x9f9aece6c3f9aedf,0x2b639b2ae0afa820,0x820820820844d041,0x41041c0c3414410,0x410703f886828820,0xcb0186830ca10f81,0x86830baeceffee6e,0xebb7bad8eeb7381f,0xea2335a452291456,0x69148c2efe9154a4,0x522924521da48844,0xd492481892409b12,0x44114106b9f9b42e,0x6b9b9aedf2b639ad,0xce06e7334d942613,0x341fcde4d79ca684,0xcd299bc9af309caf,0x3c65e6579f253e42,0x6f373f767a1b9bb4,0xbb63d0db9c05c03f,0x666b922311909144,0x12231190982084c3,0x2114c841220319a0,0x974924073f4986e6,0x61b0770dbb78ce46,0x1b2d86f545145184,0x774a32a28a3ea34a,0xcd1351a61a5135e6,0xee309b0d8e1dc870,0xfe43c0f71b6390ea,0x600f0334d34d11ca,0x13219b2aee9bc9ac,0xd599a688cd0990cd,0xe9f26f2433516131,0x184c866f4f9a186f,0x9219a8b0990c46e3,0x21d4dd11bae345b6,0xb9a8be7f62371bae,0x309aac1bd50d8338,0xcc17c060ae09e6b0,0x47c581fea06e730d,0x86c661b0186c06ab,0xda2c06430da2c06,0x330186c06ab0d817,0x81380f80c8602e01,0xe1bd4063300719b4,0xc66d319b8c66d301,0xaac06d30190c06d3] := by decide +kernel
theorem a1 : Q 8 [0x19278778,0x77a25d9759300e2c,0x3926288d866bc6a4,0xd262ba9349e3586c,0x3d99c2e14278d179,0xc68a2df8362b22e1,0x427859c57c55c5e4,0x53c51f1cc501e13f,0x1591376446c88d97,0x5911b233644bc509,0x8a231791446280c5,0x1271447f973f1445,0xc466b1443f9398a2,0xeeeba678a7b2ec3,0xfc5c2bffe345d71a,0x280f07be75e01aed,0xd78062d6f00c509d,0x6f678d0190c5e6b7,0x43c680c862aec5c2,0x84f06c061de2f35b,0xa1e0d8a03c1b1576,0x35db6d76db5dbed,0x76db1406bb0e7142,0x62b6c5e456d8a031,0x406280f9218a0309,0xaac501f2431407c9,0xf6c03d7b649170a,0x23c68aee3450dfca,0xe01e01b385c284f1,0xa2f38d14078362d6,0xd9198b5bc0314275,0xbd9e0d80c35c5e6b,0x743c1b01a0c56406,0xc88d911b2eb22364,0x67836284c5118bc8,0xa231406280c50180,0xc1dc50184d56280c,0x619e280f921b2cb,0x24b2332646c92c88,0xc99597499590c727,0x16576c8cc975aed7,0x6bb6daedb6bb7dae,0xdb6c85f921b65d6c,0x8cd965911b233198,0x5bb2e8cda5d919b2,0x36466cbad919b22,0x319b8d9118cdc6cb,0xa3369764463371b2,0x236446cbac88d901,0xb2336466eb8d9198,0x8da6c8cdd71b2337,0x5c7b6cc92280f16c,0x511e345771a2857e,0x576670a03c1b1427,0x8d179c68a03c1b15,0x91407836284f06c0,0x614e2f35ba1e0d8a,0x3c1b1406c8cc075,0x36446c88d975911b,0x2337584fe0d8a130,0x190c51180dc62f20,0x3fd8a2301b8c501b,0xae3140613558a037,0x5c6280f921a45149,0x248148a49240a48a,0x4552876a948826c7,0x5248136248828146,0xbb39ae6e69acd76f,0x11b639adce0dfaa4,0x522a143b54a4404b,0xa45248a29240a452,0x49205249026c4910,0x5028d73f35cfcd73,0x734d72b639adce0c,0xfaa7df48a450ed52,0x8760ca9149243b85,0x2050ed2492052490,0x2131521d828760a9,0x62fe58777ff73795,0xdbe58bf95b9c17f5] := by decide +kernel
theorem a2 : Q 16 [0x48a45228,0xacd229185dfd22a9,0x48846548a4914876,0x9221148a49240c49,0x2060f7a48822820d,0x399ac336666a0e59,0x19a5b03735c91188,0xc761079228824462,0x31d8e93041098498,0x453211c9a152710a,0xc7472aeae3a09749,0x2401674986e661b3,0x586c35c67230d96c,0x37a800122e1881c0,0xffe1f703de01230c,0xa8772a1d249c32a5,0x379e255271271271,0x271cae572b9515f4,0x980e6603418ce460,0x32d8f382c77c75f1,0x1cf5471c6fc6ddd7,0x71755755771c5575,0x5d5bcd5c45ff1c55,0x5455d261df331af6,0xef0b79185396c09e,0xdd89145c28d3e345,0x19fc68b8a64e170a,0x53c68a53c68b8a62,0x9253271265271265,0x149298a1314a62f2,0x294c514a7955465c,0x53d275b998ce475b,0x2dd6d0669b284c26,0x68c79bc9af394d09,0x9a5337935e61395e,0x78cbccaf3e4a7c84,0xde6a8c3eac51d274,0x399b4ba6e865b017,0x35ecd97244623212,0x2882446232130410,0x9864229908e4d048,0x8398e825d24900e6,0x930dccc37a86d063,0x39186cb61b358001,0x22e1a108e9422032,0x32a35211c6847138,0x6a43aa8bfe34a6f3,0xe938930938930ea,0x7438dd089bb4380e,0x6603a58cc5dc0753] := by decide +kernel
theorem a3 : Q 24 [0x48a36,0x28223117a0880168,0x50282290294038e0,0xe3604814902b113e,0x49e99e419323c5bd,0x89c3430574658657,0x386207c32b8518f,0x19224980e5b60404,0x45618b331506cc8c,0x52d8a20ebd494294,0x2942088c2292492a,0x5230acf249254a46,0x159e1a70942a1508,0x2952a1c822888cd6,0xffee6e2376f11b63,0x88db9fd35827ea00,0x48b80d28d084115,0x18a01ff071b0214,0x115004610fc93d33,0xc8326478b69148a4,0x522a143b54a44232,0xa492490452292490,0x3124813624882282,0xdc59a9336666a0e,0x5a973655c11f5045,0x11818dc0e070c30d,0xfe1467c618106038,0x9c43f81c0ec0222a,0x4c5998a836646296,0xc511704104104104,0x18e8441041041070,0x30d051041041c07d,0xe1a0a20832c061a0,0xc3290be061a0c211,0x45d49ebabacb7536,0xe96c0fcd623d4001,0x5009c46034200a02,0x88c6a80c500db83,0x8d810a08a802308f,0xe61e99e419323c5b] := by decide +kernel
theorem a4 : Q 32 [0x122324815,0x90f68c92080c7018,0xe1ee4009dc406387,0xb1053002e4a2005c,0x3656ccf2b67f95b4,0x7aac9e5b6e7e75e4,0xade487b87b8ec2af,0x24510487b87b8ec7,0x4982084ca4ca0170,0xf6152711caa158e9,0x2493ec01c7d99c36,0xcfe1b2d86e0bc66c,0x9e1b2d86f52a7059,0x4f94be251e50e4fe,0x4ee0b75dc5d55d55,0xdc7155dc71c49bdd,0x5556bf6af51b37a8,0xd46eaeeae5b2d92f,0xda8a28a33b469467,0x7ca28d28d28ced1a,0x7d26fa5134162346,0x760b71f66721b3f9,0xda3cb6dce8b39b4,0xb9339a69a688e509,0x90cd2dba6f3a9ab3,0x34d119a13219bd3e,0x4de4866a2c262309,0x90cde9f21b25fe48,0x66a2c264311b8c87,0x537446eb8d167335,0x17cfec46e375c613,0x5580b7a814114814,0x61705a98095c1c6,0xc0ea8079c1c6c090,0x29205649e99e24fc,0x8366478b60122e03,0x2a8223123a0880b4,0x2814114814a020f0,0x71b0240a481588ff,0x44be99ebd9323c5b,0x647005c2ad0a1476,0x932a088a4a26140,0xa147690290a28e78,0x2284c5150a3b40a1,0x476902892372601c,0x3fe664a0c991925b] := by decide +kernel
theorem a5 : Q 40 [0x158ac562b158ac16,0x2b0584c562b158ad,0x11582c562b15a3e9,0x779ee547d956709e,0xb94e693e9ccfa6c,0xb4596c27db5dc69b,0x9cc46233988c7672,0x8b53c31f2cce0373,0x91cced99e1a8b5bc,0x924e618c41cc3473,0xd92730c631738e6,0x1a3986ce63bc96f8,0x81d34e70d0ec1189,0x5c74732bfdc09f25,0x6e1d8131cc118e79,0x398e7921a28a28a2,0x8b44b5d54694da2e,0x5ea82d145145a28b,0xa51a5168f2d54514,0x5a28ba5d659f4a2d,0x1e59aed2ab75b4b9,0xa437486d2e4ceeb6,0x974796abaaa2da5e,0x74a2c13d9ec1041,0x63a0c0410410603,0x104f609ec134109,0xc31c2c786304f608,0x32153c0603110602,0x6366731b3f98cb66,0x368f7593cb6dce6e,0xa09ec13d83282130,0xa827b86304f60820,0x9ecf60830160c041,0x4106030104190ab,0xe030188830131c17,0x98d99cc6cfe6382f,0x5b2796db9cdd417,0xdf04f609ec109c05,0x821380b04f608208,0x2084e580b0602082,0x830180820c14a3e,0x33906720c0416e3,0xe0b71f2db3f82da3,0xc16c9e5b6e79758e,0xc9017202c1ec1615,0x9249a031c3d82e03,0xc493028706387b05,0xc07882005c944ee0,0xc0170d55c7cb6cfe,0xab47aac9e5b6e754,0xafddd413d827b04f,0x609ec194109c3182,0x7b04104104107b05,0xc04104106480820c,0x84ff0182c4410098,0xcb66366731b3f98d,0xa3c16c9e5b957375] := by decide +kernel
theorem a6 : Q 48 [0x92,0x490400b80f702724,0x82415a32024c7c40,0x7b928824a0f72500,0xb80f70d9d565f0de,0xaabdbaac9f238bf7,0x75775490ad0ad7a8,0xd7d2489150ad0ad7,0xabd49225215af490,0x5932af57a877e822,0x327148125d2494db,0x2fb6defdb7236de1,0x7bad93dd72319ea6,0xaf09a79a3fa67e66,0xe65e64f0bf7df7df,0x7d31ff7df71c7df4,0x47898be38dacef6d,0xb0bf832cf75791c8,0xedb514514611dd28,0xca8a28fa8d289a8d,0x30d289ae98bcb09b,0xa6df1c869b21e0d,0xc67321933c8db1c1,0x3d827b04f609ec19,0x41098c413dc3d98c,0x104f60820830160c,0x3d827b04104180c0,0x4106430f80c06220,0xc04c65b31b3398d9,0xfcc6d1e0b2d72dca,0xb9ba8208ac104104,0x115827b8e8208208,0x209a0c061a0a2082,0x830183c34144104,0xd80c94186020a27b,0x92834f2ccfcebcb2,0xdd4df25b0af3584f,0x5000245ca830fc31,0x838058048ca8770c,0xa8749272a1dca877,0x2a4e2a97b924938f,0xa5de1dcae572b952,0xe76af01b3780cbfc,0x6659e030a73d9ecf,0x67b94260b3d98cf6,0x7b3d88cf6633d98e,0x3cf66ca6374bdcc,0x67bc6505c27acc16,0x696fb33fee19ff6d,0x1ed2f53a9d4c8703] := by decide +kernel
theorem a7 : Q 56 [0x20820,0x832820830186823b,0x41045608ac10602,0x820830937f86830,0x820cb1d041445701,0x86830c3413977526,0xfbd5d41bbaba5b0b,0xf3588ce649248a4e,0x229c79229229270e,0x2c2d9649c45f5965,0x964937f15d271271,0x24927127127d2712,0x7127124925527127,0x1271b4976da337b7,0x19bab8cc2dd0ac56,0x9249d5014924a242,0xb42b42b42b48a377,0x4f6084d248d5c10,0x5204146027b7c73d,0xa6cf69b3de0d164f,0x91b6388f542b42b4,0x2b42b5ea15c05821,0x3490ac569205a80a,0x492512491af820a4,0x828c04f69b3da6c,0xf69b3da6d164f91b,0x63cbaa15a15a15a1,0x5ac50ae02c109a42,0xb490ac56816a0292,0x494492467e082902,0xa3013dbe39edf1c,0xf69b3de0d12d791b,0x63cbaa75240b4816,0x8560b0ac49249228,0x560b72f09248cdd2,0x28560b72f0624915,0x283251002e4aadb3,0xa6d36ae0d564f91b,0x63aa9b77542b42b4,0x2b42b42b42b80b04,0x26924921582e0292,0x494492465e082902,0xa22827b919ed97c,0xf69b3de0d164f91d,0x4bcbac9248159026,0x8c920801701ee0ae,0x40499389283dc158,0x824a0f72512500b8,0x6deab2fa6d36ae0d,0x564f91b63bbaba9b] := by decide +kernel
theorem a8 : Q 64 [0x9a09a,0xca084c109826ce4,0x1341041041071a0b,0x80820820c1010413,0x60b019a0381a796f,0xfe5bff9cd82f07cb,0x47a0d066eb249205,0x643519241041cc36,0x4e441073251041cc,0x98b026398139dca,0x7cef36ae0e76d1e8,0x376fe75e59669b28,0x4c26682cde4d119a,0x13799bc9bc9b8ca0,0xb3799790994c26f2,0xf35ed9f43cdb4be0,0xe86d1f4bc0f21c0f,0x6245170b85c2f38d,0x270b85c2e179c68a,0x494c9249c2f24ca2,0x8a28a2f22ca284c7,0x7f36cfade6c6783a,0xdb47d6ddbc07a80d,0x74d308ec7748ee1,0x1e93afa61a47748e,0xdcbe929d23b85e5e,0x572fa718426f31d8,0x4ca6dfed9fb3cdb8,0xf07b368fd9807a0c,0xd669a690cd82711c,0xa1335d379d4d599a,0x4334862334266f26,0xf243351613d988dc,0x613d99a43e6861b3,0xa70988c86e88dd71,0x9a8be447c90c26ab,0x1ea135582e0e08a,0xc11582130456084e,0x7a084e04c1608208,0x20830160c0982130,0x4104180c041060a7,0x1f0180c047702608,0x2f505b2feba82ded,0xc16c9f238bf97504,0x10410456084c1063,0xa082083282083018,0x6828820ca0830938,0x786828820cb01941,0x1d84e030d0619282,0x73eeb2febabacb75,0x36ebc38639ac4673] := by decide +kernel
theorem a9 : Q 72 [0x20822b0,0x4d0410418e820820,0x8208301868288208,0x20c078e0a268209b,0x186830c061a0d30,0xd069e653f9d7965b,0xa9be4b61be6b3750,0x1a0d245c30c78e0,0x160d069230c32a1d,0x265265c1312e54a7,0x89549249c43bb657,0x2b95cacaf5677ec3,0x1cdb80d0633c2f0,0x1c1780c35c37a800,0x122e186342201230,0xc31a11c4e1a90a87,0x55187c4aa4938d26,0x1db1ba139b0c07a8,0xd0633d4065b0183,0xb86f59cc46728b53,0xce796ff88c762339,0x1b9c8e67729f0d4,0x5ade733992410730,0xd1cc3602e3b01739,0x13bc77e399dd0e1b,0xcb2e4e440ec343b0,0x4620e604c7302629,0xce04c7304639e4e6,0x39e48609a6820820,0xc74180820820c060,0x2084c109821304d9,0xc83b79c8268209b0,0x180c060381a796ff,0xe737cb2ddc1f2d1e,0x8376f37505c1c134,0x109821380b042701,0x609a082084e50418,0xb06020820830180,0x82084e720c060301,0x1411d82dedc16dfe,0xfcefce0b7b705b47,0xa0ddbe5d41341341,0x94109ec41367209a,0x8268208269b0160,0xc041041060301041,0x36030180c07034f2,0xd1fcb7ff39b05e0f,0x968f41bb79bac764,0x80b90178d0585649,0x20b0730d05bcc490,0x162005c944160e64,0xa20a29d78e64a137,0x9755b3df9f36ae0d,0x568f41bb7aacb775] := by decide +kernel
theorem a10 : Q 80 [0x12452452,0x450ad10620fa4924,0x7de9142b45cbc189,0x2292450ac1492450,0xac402827b87b09b9,0x79ac6f4e6e94dd2c,0xff33737a75d7542b,0x42b42b42b42b42b9,0xca15a49248568820,0xa49247ce08290ad2,0x52501c09ee667bd,0xda39b45368b3fcce,0x666ea08ac115822b,0x456084c115c2982,0x2b041041041883e0,0xc34f608208301efc,0x5104136030180c0,0x6980d3ceef9ddf2f,0xcfaa6f967f99bff9,0xbaa15a15af520ba4,0x9240842b42b42b42,0xbdc8357abd5eaf54,0x3e82230aa5ea40a4,0xb6db76c6eeb99bae,0x6ddd6f7eeb67f75c,0xcc37aa07a03fa7fe,0x533f73ef3e7299ef,0xfbefbe94d5f7d3d7,0xf7d119e7fbe94ca6,0x532992d8de69f376,0xdacdecdf3399db68,0xac562b158ac5688a,0xcf668ac562b15a3e,0x9eb9ecdf457c8ad1,0x15f21379f21386f6,0x3745e6d170345c33,0xcce1fc8703490ad0,0xad0ad249020a15a1,0x5a492479e0828568,0x56bd42b48569d505,0x67b4a03013ddad17,0xe7475475459fe678,0x9edb398268268328,0x213042609b8a609b,0xde410410410602c,0x186826820820c060,0x20826c06030180e0,0x69e609f96ffe66dc,0x169be60bef66b375] := by decide +kernel
theorem a11 : Q 88 [0x20b83a0,0x45608208301061a8,0x11da041060290290,0x20c050dc140c0502,0x815358738fcf3585,0xb0ff7ff511924064,0x6223a89482c8910,0x61ba030d80c80c06,0x3019a434106916b,0xfce1360b62bff8d,0x5228a4522a143b54,0xa44155229148a492,0x40a23a4914924414,0x8a490310bd244140,0xa34e669ccdd4d7e7,0xd536696c3ddffc21,0xf89d80ca1be18654,0x2178542acfa15c53,0xae298559670ca87,0x732ab2ce559427db,0x2b95cae5496c301c,0x8fdb680d46030ef4,0x9248a1da85240a49,0x428a4522902952a1,0x49204942754a8415,0x542942088d028476,0xb6d9cc46fce23d44,0x7a88cb61cf89e856,0x856856856bd42b04,0xf68568562b49248a,0x414924905c10521,0x5a40a4a03013deec,0xf7bb466dd14da2cf,0xf3373737542b42b4,0x2b42b48a15ce50ad,0x242b15a491408292,0x491ff820a42b48a0,0x52501809ef53deed,0x17e7475459fe66e6,0xfaea856856856856,0xbd42b9ca15a49215,0x8ad22813d8292491,0xfb820a42b4814940,0x6027bdd9ef768e6d,0x14da2cff3387f375] := by decide +kernel
theorem a12 : Q 96 [0x14d3ed23ba4774a,0x4fd3efa3ba525d23,0xc77ea3ffbe88d1dc,0x763b09a37a33a2bb,0xd8ddb7db3c96cee,0xd5ed5e934992ed04,0xd045608208208301,0x80822b04d045609b,0x7609a0820830243,0xc34f60826c060301,0x80c341e777cca7f3,0x29efbe0fe599d26e,0x7e6ea2b158ac562b,0x6b715a22be4562b1,0x58ac568d28fe7b37,0xd15ba2344567b09f,0x2236a76376a76cf4,0x5c43b53b33b43c3b,0xc0e06082084c1158,0x2230410603010456,0x9a082230418ca3b,0xc0411582239e8268,0x2088e0223869ee03,0x182304e7bb7db7f,0xbed97df6cbefb667,0x49b9f88ce6082082,0x84c115821306030,0x144104115826820c,0xc8df010456088c10,0x4270180cf4111c06,0x1bcc09820b86f05c,0xd7bed97c16cce0b6,0x6749bb384f592490,0x61cc07b82b924191,0x9c4341ee53ca2fc9,0xc86441183dc15f2d,0x6e0510260f705628,0x4fd9db1bcedb3c36,0xf8f3b71f49d0bf27,0x3e58608208208339,0x456283010410418,0x88268b915e020822,0x388bb3ae09b0180c,0x441118a0c04509fb,0x6b6377dfcdf6cbef,0xb6677da4d26ece23,0xd5249248a04f60a2,0x8568568568568568,0x5691489e0a26a492,0x487e08290ad28928,0xc04f67344e68e6d,0x14da2cff33737375] := by decide +kernel
theorem a13 : Q 104 [0x49228a45229,0x24088d2452292490,0x29429154a4413522,0x9240c4df49105028,0xd499bbb375359623,0x4d9bbfe27ee7e09a,0x8ac115826822306,0x5045609b1d04d041,0x4104d06030d0510,0x410418135e1a0a24,0x832506180c341a61,0xa0c3cc37f335eec0,0xf92df137b1a49284,0x7687687690223492,0xa522a14902952914,0xa14812533d52a107,0x148a5082a10508ce,0x673dd88dbfc47a88,0xd362371f12f73f49,0x149254d2a9488223,0x4924a948aa502925,0x4a45204263a85429,0x520a04d508282693,0x9c3784e6bc469b0,0x9ea132b712735826,0x820826820ca0826e,0x84134144d0410410,0x41821a0a20820830,0x25fc34144d4b7041,0x36130d0613567343,0x41a7961f3bbe506e,0xe8f982f11f73f34e,0x69249240ca230446,0x1149248135239249,0x26a4704af4a1065,0x95cbd220a04d50e4,0x2349eba88fe6234d,0x88cb623d445cd727,0x3249c89cc15a3248,0x324f880f70d93910,0x407b82310407b813,0x1cc07b894f3bddce,0xdbfce6f8f3b71f49,0xbb3f273e4e685685,0x6a954a49259215a1,0x5a15a15ee41a876b,0xd43b54aa476084c2,0x43a54a40b2903b61,0xdb1b8ed263b61bad,0x97c76cce3b499cf5] := by decide +kernel
theorem a14 : Q 112 [0x13,0x4115822b06504560,0x9b87609b0d3d8208,0x20820c0602082083,0x2a3c34134104d80,0xc0603018683c9cf9,0xddf2dfeea6f96678,0x9773f375063fc115,0x822b06504560cb07,0x60cb253d82082082,0xc06020820830951,0xf80820cb0160c941,0x9603019282e9cce7,0xbb75bfdd65f75c7e,0x1e1de5d41341158,0x22b04d04560cbbd0,0x4d869ec104104106,0x301441041060517,0x808209b0180c061a,0x9b0d07949f3bbe5,0xbfdd7c7e599d26ec,0xe6eb24920b023056,0xeb5b855792482e50,0xf08c15bad6e208e4,0x74408c1588231604,0x60ac4118bec11c11,0x88ed6c6e1b6cf0dd,0xb386dc7d866b0da4,0xddd4134115822b04,0xd04560ca08ac1361,0xbc820820820c1010,0x410418141e020826,0xc260334061b8de52,0x7ceef96ff7597f96,0x6749a4cdd4115822,0xb0410410418aae08,0x288ac104d0410413,0x6026820820c09ff0,0xd051041360325061,0x80c341a61a0aa7f2,0x73e777cc6beb23e4,0xb62dedae6ea1020d,0x41a15202a3a250c,0x104010104104436,0x28e2701865604df,0x492001b7794ff1d,0xfb29bce3f859c29b,0x8a4297852727d154,0x7f0ec28be50f0a0e,0x1230c327f874927,0xc9ee13bf129ae49,0x24e24a67ed95c98f,0x92ff25792c969cff,0x3b6d2e76bf15f157] := by decide +kernel
theorem a15 : Q 120 [0x12482e821724,0x9040bce145c1fb85,0x9f14cfc18781c700,0x51001002c0a28032,0x87e3efcb2e499be2,0x87c40f977e4905c2,0x48205d70a0e0f9c2,0xc78a65e09fc0ff80,0x173c2e3922e1865b,0xf0b6e150a9230c32,0xa1d271271c530ae2,0x55249271271db2b9,0x5caabab4e76df01c,0xd38ce17c06a3018d,0x7ad7cef15a729acf,0xacbac7ac3abfe2a9,0x4d529aa5354a78ab,0x7e38e3894ca65329,0x94de5de5fe6d9f23,0xf9b7b7c197fa8d06,0xddeaef6c920b8412,0x426005c105144161,0x62809ae8fea9ebaa,0xadf8ab3aa5eea8bf,0x8ac562b158ac560b,0x1582c262b158adcb,0xc5688ac162b158ad,0x1f559cf72a3ecab3,0x84f05e303887e9c0,0xfa78345d4c5ddb1d,0xc70304104104180c,0x44144115826822b0,0x65045609b110abe0,0xa22b041041814de0,0x20826c06030180c3,0x41e4e7c9cf96ff7d,0xbe3f2cce93767375] := by decide +kernel
theorem a16 : Q 128 [0x223041,0x650419410658119,0x64ae820820820e06,0x1a8b97828820820e,0xbbf0d05bcc14410,0x6580c94187030d06,0x1c6c2ea4f5d5d65b,0xa9b74afc41cd6eea,0x82082082083a174,0x1051341041041060,0x86828820820c0baf,0xd05104136132506,0x19a1a0d3a187949f,0x333e5bfdd91f25b1,0xfc59bac8a2305c2,0x41141030b8547082,0xe183c535f055e083,0xc00a860f245c30c6,0x8442a15246186342,0x38a64e38a615d494,0xc2a1d5712a924932,0x930ed8dd0ea6953f,0x4980e6603418ce46,0x32d80cd61bd6482,0x4184120537087e18,0x1c2d7926ae0a9c0f,0x3c90592480b14510,0x4814bc20785cf0bf,0xe49a7829f03bf20b,0x849040bee149c203,0x85c714d1c14b81d7,0xf5c986185c28bb61,0x57bc551f4373ff15,0x69c538f14a3c51cf] := by decide +kernel
theorem a17 : R 136 5 (p [0x14454,0x8125124a48157c31,0x7844f076e29bb82c,0x704ae08268ac1041,0x41063a0c34f6082,0x820830186a20820,0x830303c34144104d,0x80c94146030d069c,0xa834f273e4e7cb2d,0xd4df25b24f359ba8,0x208268ac10410418,0xe820a22b04104104,0x180c341441041060,0x61705134104d80c9,0x4186030d06986e62,0x7e4e7ceef9827753,0x7cc1791fb9f9ba82,0x8208328ac10418e,0x8208ec5608208208,0x30192828820820c2,0x57be1a0c20832c05,0x820c32c061a0c30d,0x6174e7aeaebdbbb,0xabae3e46f17f2ea0,0x822b04104104d158,0x31d0414456082082,0x830186828820820,0xc0bcf0d051041360,0x325061808349b0dc,0xc3fca4f9ddf2d1ee,0xbe3f25b22773f375]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 141 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x34d3486694,0x388e5099ae9bc93f,0x9ab33486690c4668,0x4cde4de4866a2c27,0xb311b8c27b33487c,0xd0c364ee131190dd,0x11bae33517c88f92,0x184d560326f09aac,0x99d269af335df4da,0x6b96c1bcd64bef37,0x192becc93c91c8fc,0x8dde6e321ecc8743,0x21d0c87b371917a6,0x7b8d33c874371d0f,0x6644fb321f537507,0x61fcdaf7e0d31d31,0xd06b4e42fa88c462,0x39446e39483c472b,0xb2ba40f2adb88db6,0x2371cbcb6db6df6d,0xb747fe54588f9623,0x7188c46e8cc7ddd2,0x188da623e588dc6e,0xa6788dc6e88dd218,0x8da6eb8c46d3d527,0xaeabbebdebbe90e0,0xcedee3deacfcb1e7,0xe58ef8eb8e78e3b4,0x3f2f97cbe5a2f963,0x7fcbe5f2d1636e35,0xfd371a2dc7d3718d,0x3a67b8d3692e9b4d,0xa6f062de90f234ff,0xd7534d34d11ca132,0x19a33ee9bc8cb9ab,0x334d119a13219bd3,0xe4de4866a2c26230,0x990cde9f21b18fe4,0x866a2c264311b8c8,0x630ee88dd71a2c5f,0xcd45f3fb11b8dd71,0x84d562ee93e9aed3,0xe9ae98ebbe2de0be,0x1e2cec8fd315f71,0x8ab8a78a389fb23f,0x4fa6e3e9fefa7fbe,0x990dc7fb13712ffd,0xf4d33dc699e24fd3,0x4cf21aaba4f96d2d,0xcb698e90e90e5b51,0xf11fd445d50d8878,0xcc41c061fe1ee1de,0x1ce1be1ae19e18e1,0x7e1b0d8cc36030d8,0xd561b4580c861b4,0x580c66030d80d561,0xb0b70af0a70190c2,0x7c25c3611e031984,0x38cda633698cdc63,0x36980d56036980c8,0x6036983fa4c1de66,0xde830679182f96c,0x15d668b04f69823a,0xac0fc0dc0bd168b6,0x9a2d568b21a2d56d,0x355a2c8604e03eab,0x6980bb8da64369ab,0xbacfb1bab79ad69d,0xbdd3fc03d47c01f5] := by decide +kernel
theorem a1 : Q 8 [0x9148a4,0x522a143b54a45249,0x248232a49240c492,0x61f7a48822820d4,0x3734e7cd2b7348fe,0x51cf3451c39c37e4,0x88c463b10bc91441,0x223118ec74982084,0xc24c229908549c42,0xb1d1caa097492403,0x8f3470d95386d09c,0x364ee331b70d89b8,0x6c2dd07c1682e81f,0x8a03aa7fe7ee7dee,0xbb8baabaabb8e2ab,0xaae27af8e2aaa70e,0x67e5ce53e7ce7be3,0xee35e31e25e15e14,0xe8a28a308ee94654,0x5147d46959a26a34,0xc34a26ba7af8c26c,0x26ee65e432972191,0x7b8cf3c8630e10e0,0x2e69e39a9de6a779,0xa77e23e5ca76e136,0x7f34ebdd3a734e7c,0xd3446684cde4de4e,0x5cd4584c46133793,0x8f387e48669bf84c,0x466eee88dd7188cd,0xbf911f243099b3f2,0x6be2335739eec99d,0x4df54d8bbaab83fa,0xbba77a77f2d3bd9f,0xd3bd37d3bcd3d3bd,0x9ff96cfe9de9be68,0xe67f2be66ecffcb3,0x2f45f2fa664e9bfc,0xb95f31f31730fb5a,0x37a4d41d2692e93e,0x93e9359f39ea6983,0x9af334d6d97f84cd,0x2f7379219a5de6f2,0xcd21b6f96690c27b,0x33487cd0cd2184db,0x6133790d973f2433,0x516136d90df6dbe4,0x86db2dfe5b7c90c2,0x6abe48613559ced6,0x9aec3faa6d35cb60,0xeec6fcb2d7e5967e,0xccb1cafcade8655f,0xcbe5f2f968b2a729,0xfe990f97cb29745f,0x2fa651e8be5d0f67,0x43d9eed1be679bd5,0x36d3e96f3356fd75] := by decide +kernel
theorem a2 : R 16 5 (p [0x914524920446,0x924920524522a943,0xb54a44136233a490,0x3107d244140a34f1,0xcd3073517cd25f11,0x8f79a2ce22e0ae91,0x48a850ed52910aa4,0x5248a29240ca9249,0x2052490310bd2441,0x40a3515cd3bf34b5,0xcd2879479cd15f10,0xf04f4c2e9148a1da,0xa50ec1950ed2490e,0xe148195249240a49,0x20454074876084d0,0x2a544f94edcbfcb3,0xe52579483e515710,0x704748a45229150a,0x1d8c522922924914,0x4195249240a49206,0x1ffa48828146a239,0xa75e69639a49f28e,0xf9a33e1fe07e088c,0x1041941065041942,0x32820820820e061a,0xa32acc10410703f,0x786828cab3041960,0x325061c0c34185d3,0xa72f72bf7491dd1d,0x77453c3dc3bdd43f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 21 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x53,0xacd1613ed3097558,0x4784383fa2d16d34,0x5aad164345aada6a,0xb4590c1dc1bd56d3,0x6771b4c86d305f0,0x5704f04703f03702,0xf02701f01700f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d7
def R := chunk B p10u2d7 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 8 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x11b0401,0xc1449e0c6d003803,0xe00ed801e3600f1b] := by decide +kernel
theorem a1 : Q 8 [0x178d820,0x1e0a37700f00f00f] := by decide +kernel
theorem a2 : Q 16 [0x46c07c07,0xf001f808003f1b8d,0x8202e0a137017017] := by decide +kernel
theorem a3 : Q 24 [0x5f6a0dbdde3c03d2,0x769ac1fc09e3604e,0x4e04f13a59238cf,0x80392e276319f01f] := by decide +kernel
theorem a4 : Q 32 [0xbc0fc0fed41aafb,0x1380bda6b57f2270,0x3f25873a37a6b81b,0x81b8af88fda5b02f] := by decide +kernel
theorem a5 : R 40 2 0x3f037 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 42 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x176c01db482e92,0x32492492416480c] := by decide +kernel
theorem a1 : Q 8 [0x82c920,0x3a4d209019a00fcd,0x2601f0078d80b807,0x803a8da8d8a28a2c] := by decide +kernel
theorem a2 : Q 16 [0x3740807a03f4,0x6e81007051afc16,0x49201780bc170a04,0xf805f0076170a84f,0x803f4db017813ec2,0xa13803e00e82c924] := by decide +kernel
theorem a3 : Q 24 [0x1a4c2823c04f80,0x8e07e902a3608178,0x28d7c0fd46c18da1,0x45027045098a851d,0x8a08a29afa40a037,0x451509d0a2a1514,0x92150a8101f051af,0x81fa51b0405c1b1a] := by decide +kernel
theorem a4 : Q 32 [0x48,0xbe946c105705243,0x82fa51b0413c135a,0x5f40a0411c1490e,0x2ed803b0bb69b02b,0x82782bec2823e00e] := by decide +kernel
theorem a5 : Q 40 [0x1be033c9,0x2492480c176c01db,0x49859249b6d80011] := by decide +kernel
theorem a6 : Q 48 [0x304383,0xfc9019a492412488,0xc80c901df027c077] := by decide +kernel
theorem a7 : Q 56 [0x60249245019821f,0x4784384783f83fe] := by decide +kernel
theorem a8 : Q 64 [0x3,0xdba3f82083010410,0x974a36084782904b,0xa050210e0a247097,0x35a8d820fe0a2471,0xf751b041dc1488bd,0x46c106f05240833a] := by decide +kernel
theorem a9 : Q 72 [0xba37b20,0xfa5b05385fc6c27c,0x5b85781907f009f,0x80c0a782c18022ec,0x13e28a28a2804514,0x10418080699349a4] := by decide +kernel
theorem a10 : Q 80 [0x33e2713a59a,0xb957803831b0c749,0xc0e964ff630bf0c7,0x25c4e2763b985bec,0x18f8971389eb1eb9,0xe0af11325c4ec773,0xa70c78992e27632,0xaf09f0bf8d85b8a0,0xe0bf8dec15f92041] := by decide +kernel
theorem a11 : Q 88 [0x1c,0xe086b86f803601af,0x10d714514514022,0x8aa3619e8106060d,0x2c13a7049fc0fec6,0x19f1389d2cd5ee60,0x5e19fb44e262d2c5,0x35716e62813e89c4,0xe966af7301f0cf0c,0x725c4e97132af017] := by decide +kernel
theorem a12 : Q 96 [0x4a361e,0xe81052bc165822fe,0xc7b82f9ac3dedb5,0x6cde5ee0ae1ee1d,0xe3ff6a0ed18f04f0,0xf7b6d419abbcf823,0x831b0ef49a57a0c6,0x7cd61ce1de61f6da,0x6bb986f877da4bb4,0xd655e1ae1cf1b0df] := by decide +kernel
theorem a13 : Q 104 [0x11fb6d3,0x58cb96c4bc49c47e,0xdb506d1e7fe0ff20,0x87c12080c1172592,0xc8de0de37c1dc45c,0x964b1f7b4b621e20,0xe4de4de59f6a8c1b,0xc41c9bc9bc8bed2d,0x87fc81ff2412080c] := by decide +kernel
theorem a14 : Q 112 [0xa388788390,0xb967c8cb645e27e2,0x7e1fe25e26e25e24,0xe4bb5076b9b84788,0xf92ed35da66e26e2,0x4f6da838a78d7087] := by decide +kernel
theorem a15 : R 120 5 (p [0x53c4d,0xd0a7897a51b12740,0x8295e0b2c117f05d,0x7c25cd6847d2bd06,0x2fe66e6b14f1177f,0xf23757f5e71f7147]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15)))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 125 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x4920b841,0x24160820a2880c66,0x814162c2c5000144,0x14ae00400a0004ad,0xc06044240a50003,0x838d81205240a924,0x17082482c1041451,0x18cd0282c514010,0x1020106028007000,0x249001049301002,0xe762080b136d8410,0x59b03b6071bb03a4,0x66c001b618613bc,0x309de184ec5145c6,0x3c2cef0da760160b] := by decide +kernel
theorem a1 : Q 8 [0x4,0x920ba0017920330b,0xa6d81c6e141d81db,0x631c180c81411054,0x2e0a00a08a0525,0x902a000f05005044,0x292100080000080,0x179241709000bc9,0x2417090480c92417,0x8003e482c104145,0x1018cd0282c51409,0x2417082482c10414,0x51018cd0282c5140] := by decide +kernel
theorem a2 : Q 16 [0x17c,0x9b0b0bc30b05145d,0x8585e170bb007602,0x7145c2c2f0b85c49,0x22e249249161628a,0x28b2b098a2c2c516,0x1628ab4301811481,0x4a001f071b0240a4,0x81409c2e16414582,0xe04514501f028145,0x17d7b0a03fa0a2e1,0x76c88074920b8482,0x492480c924170824,0x84c00b820a2880c6,0x6814162c2c500014,0x61002c4185140020] := by decide +kernel
theorem a3 : Q 24 [0x73fd,0xb0b85db6db644544,0xc281428ed46c18da,0x14503f045098a2a1,0x47681428ed2050a0,0x40a2524081b8294,0x82c1249011451041,0xbd607f26c017b0a2,0xed803b0806e49209,0x260a4e045140a2c2,0x491524946c1805e0,0xa4924a360e027052] := by decide +kernel
theorem a4 : Q 32 [0x245076c0ec0e37,0x4d810409a4905c20,0x9213002e0828a203,0x19a2c2c5030b81db,0x6071b85074da7780,0x11245145428ec13,0xc11456bf428a2a15,0x149204f24144c249,0x20a2490470512890,0x52428a2e15aff0b8,0x5d0b249271208e48,0xa48b0b145145318a,0x28a7efb0a2e176db,0x6d2482e10482c80c] := by decide +kernel
theorem a5 : Q 40 [0x482e1200a,0xf905920389170a11,0xe2920de202f8a2cc,0x8a2b5f8140b829c,0x27e4d8509782e142,0x3f02be00ed2482e8,0x21e482c920301d0,0x1300020c20a0500f,0xe00924460a0ef049,0x3482407406f00ce4,0xc849249205c09249,0x201628b249017c15,0xc40589202c982770,0x9244063349047240] := by decide +kernel
theorem a6 : Q 48 [0x14008,0x5419e920419c1b1a,0xb740a0417c1409e,0xa02bee18e105fa0b,0x749020ae0d8d48a2,0x305c24015f141648,0xe0051a01002c0c2,0x8a28001624924170,0x904164901d242649,0x20c2090116482c12,0x405c805140325105] := by decide +kernel
theorem a7 : Q 56 [0xe7483,0x1d205051b0605383,0x6342921be8985028,0x51d863a8d831b428,0xa13e08a1314516c6,0x85428ed2050a486b,0x9281428ec2fc1428,0xa12e0a150a854502,0x921439c37c5150a3,0xb1490d7416e90290,0xa284782284c5428e,0xc5045157dd205139,0x282201500438282,0x8a05244ad0c0604,0x404814a007f071b0,0x542a481400a02088,0xc6a09029400ee0e3,0x601451454010033d,0x28106f0425f7141] := by decide +kernel
theorem a8 : Q 64 [0x12f0902849d2408,0x77826b448b851071,0x499050f7160b8114,0x5141605028a2ef58,0x8fc9b0a22f05db00,0x7610f9361417b0c2,0xc170a20f83bf0076,0x103fc92602498293,0x8114914160516124,0x87b80ef24984c249,0x4e0492450492051,0x45c2c2f0b85d0b24,0x9171248a48b0b145,0x145318a28b0b1458,0x58a282720504402a,0xaf071a82088292] := by decide +kernel
theorem a9 : Q 72 [0x492490102882492,0x417082482c90182a,0x26140a1476a360c6,0xd0a288f82284c515,0xa3b40a147690285,0x2502851d82851445,0xc1428a8142a28149,0x9ba425e928d8304,0x3c135a1371454851,0xd824ca849d205214,0x5107045098a851d8,0xa08a2b8fa40a1400,0x8544a4810ff05212,0x740a043dc108e681] := by decide +kernel
theorem a10 : Q 80 [0x61703b,0x38dd85074d80f18,0x8b9fe0561703b60,0x71b85074d80011c2,0xe076c0e3761419b0,0x2385c0ed81c6ec,0x283a00001d814408,0x41a050411a031c,0x41100480102883c6,0x20318005c0002492,0xb2490c705020924] := by decide +kernel
theorem a11 : Q 88 [0x20d040c27e010,0x4104106000600480,0xec2e184fc1c6edb0,0x22b0e28a28a28a,0x28a28a28a28a2d38,0x5d81c6eda6000470,0xb86db6c283a6c000,0x8800834510041100,0x834141114104680c,0x6014110501dc985d,0x86db6000a70b81db,0x38dd85074d80011] := by decide +kernel
theorem a12 : Q 96 [0x4920b84,0x124160820a28a603,0x19a05058a2831892,0x490610480c920b04,0x901700a28824905c,0x241e3924067ae4c3,0xb05c2ec01da4905,0xd000bc9249018200,0x20c2002801f00492,0x230585c124d2080c] := by decide +kernel
theorem a13 : Q 104 [0xa0ec0,0xed81c6e981040980,0x146820058180a280,0x2492417090492030,0x3008008081818c0,0x3c72288c1709,0x78e48a417090480,0xc922305c20f1c905,0x820828a20319a050,0x58a2812482e10488,0xc160801705144063,0x340a0b145024905c,0x20920b041051d8a2,0x319a05058b0b140] := by decide +kernel
theorem a14 : Q 112 [0xc0e166c0ed81,0xc6ed019b60050703,0x8ddb03b6071ba6c0,0x82078c50703b6071,0xba6c082049850703,0xb6071ba6c082078d,0xcfc1041c2edb038d,0xd360009850760760,0x71ba6c08204c283b,0x3b6071b36041026] := by decide +kernel
theorem a15 : Q 120 [0xa48381,0x14262b9f8228a282,0x28229a2c14504114,0x5828a0e071bb03b6,0x71bb4d810400179,0x80c04148c6c09028,0x400b18d81205240a,0x141d81db038dd360,0x41026c29ac618dd8,0x1c0ec28228381d36,0x7c51451491451,0xc5145db6d8dd8d14,0x51b03b69b0004c08,0x2082083851c404d0,0x41041c0c04d04134,0x506026cd01345a63] := by decide +kernel
theorem a16 : Q 128 [0x92417,0x9078e4924064920,0xb8412426005c1051,0x44063340a0b16162,0x8120b04901720a28,0x824124174029f240,0x60c814110541e307,0x1a8028220a48640a,0x83c60e3500504414,0x948a2305c241e38a,0x480cc2edb6d80011] := by decide +kernel
theorem a17 : Q 136 [0x1669,0x5160b8102814516,0x492483082480cd3d,0x6bd7b0a2e176db49,0x20b84120b2032416,0x92414510480cdeb,0x15f9802f617c62ed,0x803b682ae4938926,0xa28a05161201249] := by decide +kernel
theorem a18 : Q 144 [0x12,0x4848bf805c02ef24,0x593040589dc2491,0x18cd0482c924092,0x417082484c104145,0x1018cd0282c51409,0x20a0c9202e418412,0x4060b7c3f73f79b0,0x100d000000016001,0x8400502ce0492416,0x1704801724d2080c] := by decide +kernel
theorem a19 : Q 152 [0x32f36cb,0xf2482e104905820,0x828a20319a05058a,0x2812482e10490582,0x828a20319a05058,0xa28028b87afd726c,0x282f0c2c145c2c2f,0x6c01da4824920b84,0x124060c781861c3b,0xf4920ba005c83c72,0x490918782092080c] := by decide +kernel
theorem a20 : Q 160 [0x1202e6,0x9018e4a64066d0bf,0x5ed85c2d385c01da,0x405c9a092232480c,0xd004805033e249,0x5c241e392132482,0x33d734924170824,0x901720b84120324e,0x6417082484c10414,0x51018cd0282c5140] := by decide +kernel
theorem a21 : Q 168 [0x9170,0xb85f5c160b851702,0x5145028a2880083,0x8001241a782e104,0x19f93d704105c203,0x19a0507f14500080,0x8048301403f8000,0x5c011494c90162c8,0x129202d24a014512,0x31c924888926904,0x64920ba1620920b,0x4105144063340b0,0xb14502488c9a080c] := by decide +kernel
theorem a22 : Q 176 [0x24905c21ec4905,0x8017041451018cd0,0x282c514092417082,0x482c00b820a2880c,0x668141628a049240,0x5c920b0483082406,0x4920ba4924900804,0xb104184028a050,0x36e001248d782e10,0x400f905820828a20,0x31c028438146bc09,0x58235e405c12400,0xd041002c12069c0] := by decide +kernel
theorem a23 : Q 184 [0x20b206b7904,0x828f38a48dfc1cf9,0x961c71fd7eb831fe,0xb9eb1701df3f79eb,0x887fac9170a30b,0xb3f73f7828a28c2,0x8a28a28a03e28174,0xc3af873c6fd61c51,0x49145145145c28a3,0x8fb0a37e28bb0076] := by decide +kernel
theorem a24 : Q 192 [0x12482e104905,0x820828a2031c0282,0xc514092490162c10,0x4924160924028a20,0x92732417080b1241,0x417002e005c14510,0x18cd0282c5140924,0x9058241841203241,0x7092480c80080c62,0x58820c31b00a28,0x140f7800491ade0b,0x8413c720b0410514,0x40638050af02f8c0] := by decide +kernel
theorem a25 : Q 200 [0x12482e1049058208,0x28a20319a05058a2,0x800fde27fec004ff,0x1a0d002c012480b9,0x24920b8481e5e082,0x4c2edeb930c2cd80,0x3b49249249061240,0x64920b8412416082,0xa2880c668141628,0xa04920f38eb880b1,0x240593040589dc24,0x91018cd0482c9240] := by decide +kernel
theorem a26 : Q 208 [0x30ffc10,0x4578820c68170a28,0x480b934824a640,0x61fb8c7ef2482e12,0x921324904064924,0x170824901720b841,0x240649cc82e10490,0x982005c1451018cd,0x282c51401f79b69,0x2417082482c10414,0x51018cd0282c5140] := by decide +kernel
theorem a27 : Q 216 [0x27f8a2922a7f8a28,0xa28a28a2ec00a332,0xfc00b0308240051a,0x6028a00927324,0x17080b1241417002,0xe005c1451018cd02,0x82c5140005030030,0x1249249058241841,0x2032282c824124db,0x6146270ffec0000b] := by decide +kernel
theorem a28 : Q 224 [0x12482e,0x104905820828a203,0x19a05058b0b14091,0x4460ba014f924064,0x80b92492482e1209,0x400665f82005882,0xc6c028a050dbe00,0x12122938616167ee,0x7ef0518514514516,0xd140bb01997e0801,0x6208201450289570,0x9200051002f418,0x900a0665f006024] := by decide +kernel
theorem a29 : Q 232 [0x288c9225,0x22494040a2406392,0x405c93480c722320,0x324905c241e3920b,0x24064924901720c2,0x9019eb8961e4905,0xc209059019eb8a23,0x86c2f8e0bb600ed2,0x482e120f1c92480c] := by decide +kernel
theorem a30 : Q 240 [0x924170,0x8249019245248a23,0x612079789406492,0xb84124160801705,0x144063340a0b1450,0x2292491014480c72,0x4924920c20901914,0x1640d6f209229248,0xa20289018e48a492,0x48919010289078e4] := by decide +kernel
theorem a31 : Q 248 [0x146c28d82921f705,0x46c1c0a05106200a,0x4140a4968502822,0x9029402ce0e36048,0x14902a27f8285250,0x2851d828517c608a,0x6a14540a15105259,0x28220a83c60a00a,0x88292c814110540,0x29e0e35005045029,0x2080a0665f006024] := by decide +kernel
theorem a32 : Q 256 [0x640a0882a0,0xf1828028220a4814,0x92c382885d217860,0x8c78225e924b5c81,0x4110541e30500504,0x41490217481491e9,0x230e0a441e02207,0x498e9022fe0a4320,0x2a017705005044,0x149249029216f052] := by decide +kernel
theorem a33 : Q 264 [0x5a18,0xc08a40a500db838,0xd80542a4815a0282,0x20a806bc14102924,0x1200800613f024d8,0x665fc28381d2820a,0x11d8665fc0e074a,0x8105008e5b03861f,0xfd8514719280e581,0x1104106022a0604,0xa29200685205280,0x67c1c6c0b022a008] := by decide +kernel
theorem a34 : Q 272 [0x5a180c08a40,0xaca01ef071b00a85,0x49028680a0882b41,0xe3071a802a422740,0xa0479c140a80a6fa,0x42a40a4877c1488b,0xd205113a4811d705,0x222f35a21f4a3608,0xe782910f8a9251b0,0x471c149be29139ad,0x10fa050237e0a4df] := by decide +kernel
theorem a35 : Q 280 [0x12,0x482e10490582082e,0xb805058a280589,0x2417410b90482892,0x3b2892485492492,0x405050a2802c1801,0x508085800490280,0xc23705415c050050,0x2a0ac01468012370,0x8008a0004104104,0x18211b820820ca0e,0x832c0603840583,0xb018141100a08e81,0xe5c1c6a00a0882a4] := by decide +kernel
theorem a36 : Q 288 [0x124160,0x9218d40281048a00,0x28204041ee024780,0x83d8141104920b81,0x23c124160820a289,0x28b0b140a0b00160,0x820820828b71b8d9,0xcc1060281847e0a0,0x5cdc105b9e02a204,0x13f751da2e647f2e,0x64b245c48d70e47f,0x5140a28ae2e28a2,0xc228bb01411fc717] := by decide +kernel
theorem a37 : Q 296 [0x41a08c01041041,0x4600024114918fd,0xe0a08c08a28a2814,0xba5601c20808808,0x28000319fbc1248,0x2e104905820828a0,0x17002e0141628a01,0x624814c0c24f0541,0x5c05028150561014,0x680124f1018c6085,0xc012380082082083,0x424f041041070a4,0x106580c07680ed2b] := by decide +kernel
theorem a38 : Q 304 [0x13b820903,0x21492497c9245245,0x858a9204126f2414,0x49248249a8924925,0x7049352249249050,0x208a28b85c4ce2e1,0x7124924bf8925724,0x9245161628a2cac2,0x62c2e1628a2e176c,0x292cfded15062da2,0xa8c503fd2416d25d,0xa83b54606e00a340,0x4180a8000404104,0x1041c2020820ca0c,0x10194106514180ed,0x2c065c01785c0ed0,0x1c6ec28330020051] := by decide +kernel
theorem a39 : Q 312 [0x4ade3655eb4,0xf0381d2ea76328f1,0x41142656f1bd8a9f,0x242ad3c0e062d2c5,0xa98b6314a1f0253f,0x392f81d2ea76327,0x72b704a5e069381d,0x2d45ec64de0abca9,0xc6c52fa278971389,0xeb1eb9e267853f05,0x930bb44d0fc98993,0x6326264dcc925f29,0x7145145162687e4c,0x4c9b193132551c92,0x57c51e50fb6149fc,0x507137ec4cf92041] := by decide +kernel
theorem a40 : Q 320 [0x122e74922bf4083,0x306060d2c163f05,0x45c2dec65be58f0a,0xbc971389d2e27730,0xa7170a5ae2963ed8,0xa9c525c4e262d2c5,0x898b731427f16f96,0xbed8aff616271389,0x8b4b157bc5b98a11,0xf0b3e21fc4e97138,0x9dcc1bf490b3ca7e,0x264b89d2e2773067,0x2bf43f89d2e27135,0x4705f2c7857e52f1,0x325c4e9713547057] := by decide +kernel
theorem a41 : Q 328 [0x1878a28a28a28a,0x4b61936926b26d25,0x51c92ef307db6045,0x98a0e2ffd8bdf24,0x825fe4824924928,0x92492ef249449289,0x408228a2e1717b8b,0x85c4922c2f125de4,0x9248a2c2c5145958,0x4c516162c2c51454,0x9248b9d02924a365,0xbe0830306060b2b8,0x2c7e0d4c39ec6924,0x8b9d031b4920452d,0x7481098a0a81c0e5,0xa5cac7f2d4c37ec6,0x90ed249248b3d020,0xc0c181834b058fc1,0xa9867d8d22e740a8,0xd96395b829306060,0xd2c18182a2e18f63] := by decide +kernel
theorem a42 : Q 336 [0x19b9979,0x8bc8bdb6a0edb988,0x799bed8c9f616db6,0xd15062af78ab1e28,0x83e920b692ed41da,0xa30ff3278c3b5076,0xdb46e1ee65f0c9cc,0x3ed25da83b551c3b,0xc131f8d98bad3ea9,0xb41d4cd660e63e09,0x87a6e4ff541a8b9a,0xcbfcc5c003630fd6,0xe25db6e35eb9e2f7] := by decide +kernel
theorem a43 : Q 344 [0x418c,0x208b700417600514,0xc601356101442,0x105480d3b405c000,0xc67ef360160441a,0x2008c0c6004919f8,0x2928d99b820ea0a6,0xc16570505c153f13,0x735a467e814a3665,0xe63e0a4c1aa70596,0xea0a1b8979ad233,0xf492464e8105360e,0xa0b2c14170633c49,0xcd62e176c292cfde,0xd15062da2a8c511f] := by decide +kernel
theorem a44 : Q 352 [0x13fc6804030c,0x9212edb5076a8c,0x7dc5c2ed85259fbd,0xa2a0c5b45518a2bf,0xa482da4bb5076a8c,0x55c09d8180005d80,0xc00009c29230b0b3,0xf7828bb0a28a28b6,0x81451656061002c4,0x1000289670003180,0x8522818d90202042,0xa0301542e0000063] := by decide +kernel
theorem a45 : Q 360 [0xd9f197a4b,0xda83b54684e31f21,0xafc92481862d06bb,0x6d05b06df0d9cd7c,0x964b25a67daa3187,0x35790d3d41d41d41,0xd59ed518bfc869f2,0x49205070a0e131d4,0x1d83c16c1a3a1381,0x60aa8f8976da83b5,0x63c5bcfdc0b13fc1] := by decide +kernel
theorem a46 : Q 368 [0x1c79bfda4bb4d769,0x6ce7ce5ce3cdded2,0x5da83b5a5c73cddf,0x24bdb6a0d0bd4638,0xf8e1cdfcddedb6d4,0x1a17a8c6fe4905d0,0xbc92480c924170,0x82482c1041451018,0xcd02c2c51403f716,0x484bb6d41daa3197] := by decide +kernel
theorem a47 : Q 376 [0xc2e07680e3,0x7680c04080144018,0x1006d80c01c0100a,0x4060604400561705,0x8400140a4a73243a,0x739f10162480b260,0x80b13b849220319a,0x9059248070ec3b5,0x76da8ee3ce6fec3,0xb4d76da5b3a7c4bb,0x6d41db731df39738,0x7b4976a0ed4771d7] := by decide +kernel
theorem a48 : Q 384 [0x77e100720003940,0x6de0e35005028105,0x23c74a366ce8104e,0x60d6382cb0605c18,0x7f21748f3c735fb5,0xeed33e465b48f3bf,0x48edd28d9aba0414,0xaf052bc156706460,0x96c83d31cedcd3d2,0xbd2bd59e465b4c73,0xaf00ebc040600038,0xd501a3838d40140a,0x410410410410620,0x4104188028104f60,0xa80a0414b0f13fc5] := by decide +kernel
theorem a49 : Q 392 [0x1ef,0x9d3820c051f3828f,0x7ce7c1491eba0528,0xd9cba0413983a82c,0xb075067dc8bcd679,0xe8e3ce7ab2f55cf3,0x59f3a47ae92491c3,0xa0414d83a82cb050,0x5c1ba7227359e7a3,0x7f4dea834172d9ac,0xf7d23d73cf4a366e,0xe8107505360b2c14,0x170573c87cd71b8d,0xd57eacbd4b686fc3] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))))) (A (A (A (A (s a25) (A (s a26) (s a27))) (A (s a28) (A (s a29) (s a30)))) (A (A (s a31) (A (s a32) (s a33))) (A (s a34) (A (s a35) (s a36))))) (A (A (A (s a37) (A (s a38) (s a39))) (A (s a40) (A (s a41) (s a42)))) (A (A (s a43) (A (s a44) (s a45))) (A (A (s a46) (s a47)) (A (s a48) (s a49)))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 400 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x48b8,0x68423a5088048c35,0x211c68471386a43a,0xa80ff1a537987712,0xa938930938930ea7,0x438dd0ec4e0741a2,0xaf01c6e074a300de,0x38dc0e24180e972,0x9815b1cc0009170c,0x3719504b5657e01,0x230c32a1d5671e49,0x3951950ee2552712,0x72a4e2ac7bf2b95c,0xaaa2217d008d4e19,0x205618600fe1401e,0x313805f92056cb52,0x220e976572c8003,0x6c35229c68a40db0,0xca875500be54a600,0x70ee182ba908e342,0x228a28ef2a284c52,0x9e1d84704c23b122,0x8b85c2c3a9165d49,0x385c2e17dd48a23d,0x48a494c524a64c24,0xc24ca4c228a53147,0x7955404e284ca6f3,0x14a628ec5845098b,0x800122e00f885e1,0x80048caba0170ee5,0x4604939529b79f07,0x72a53271271c4aa4,0x93955762451401f8,0xd170b8c62e299385,0x29aa007c68a53c2e,0x318b8a64e24ca292,0x53249149298b2be4,0x5958a5314529e555] := by decide +kernel
theorem a1 : Q 8 [0xd8914503be345,0xc2e318b8a64e14a7,0x8d170b8c62e29938,0x9328a494c924524a,0x62f3951656531452,0x9e55540254050a18,0xd7900284110328a4,0xc6342880c1b1228a,0x6bc68b85c631714c,0x9c294f1a2e1718c5,0xc532712651492992,0x48a494c595f22f39,0x51656294c514a628,0x3066abc0703a5180,0xbf01c0ec0e3603a5,0xca6d282082a43760,0x37800122e0342822,0x301bd04400091701,0x9abe8223355d0452,0x52800ae0e360481,0x480200009170cd5f,0x8e03384402461a9,0x8e342389c3521d5,0x409f8d29bcc3b895,0x49f4984911930ea7,0x2b8dca800122e1a1,0x8e942201230d484,0x71a11c4e1a90eaa0,0x47c694de61dc4aa4,0xc24c24ca4c3a9cae,0x372a00048b8602f8,0xca802baa04f00918,0x61950eaa047249ca,0x8d2be72a1dc4aa4e,0x24e549c5501fe555] := by decide +kernel
theorem a2 : Q 16 [0x48b80d8a,0x88d2a0880342820,0x8a40a50025c1c6c0,0x9029004000122e19,0x50097d6800919519,0x50ee049383ba5613,0xc4ab952715411e4e,0x24e572b955400091,0x70d08474a1100918,0x6a4238d08e270d48,0x755013e34a6f30ee,0x255261261265261d,0x4e571b95000245c3,0x4211d28440646546,0xa4238d08e270d487,0x55047e34a6f30ee2,0x55271261271261d4,0xe871ba1d89c86c58,0x2288c61954815861,0x810f8503b8249c90,0x2b65a1d95071a023,0x96400048a301bd68,0x502822a0314007f0,0x71b0240a48148209,0xcaa488dea008d8b,0x4028a4c6342880c0,0x48b810e00ff86,0x1232a1dc30249c,0xa8772a32a5327127,0x1c4aa49395572b95] := by decide +kernel
theorem a3 : Q 24 [0x19e00,0xa29388b855a1428e,0xc126541124924514,0x9c4524544c2851d8,0x24ca851da40a428a,0xbf045098a2a1476,0x28228a3b48140c72,0x49149c4524526114,0x764ca28ec9649159,0x659f59f5911b3e92,0x4924930938e20b72,0x65c5d3e4e2493893,0xe2dcf271265271c,0x5b9e4c24c24ca4c2,0x49248a4e22922922,0x92a8a0bfc416ecb2,0x48acb2cb24e2cba4,0xe24924938e24aa4e,0x24938938e24e2492,0xa9389249388a48a4,0x8a48b8925314278b,0xa7c9159659649671,0x27164d249c49c498,0x49271249249c49e4,0x9c49c71265849e49,0xc70a48a99f450452,0x5aee012902802512,0x4829c12652492490,0x57e251308a11074a,0x4938929130824ca9,0x205325c51490578a,0x2a14762932a14944,0xc381c2b5dd46c18d,0x8a851413e08a1314,0x51451da40a000245,0xc34211d284402461,0xbd08e118471253c3,0x521d5404f8d29bcc,0x3b89299389309389,0x30ea7438dd092492,0x2920a7141648a09f,0x24524565965d15d2,0x71159659649c716e,0x7924e24924c2e525,0x5271249c49c71249] := by decide +kernel
theorem a4 : Q 32 [0x122e0b428220e950,0x4495a140a08a40a5,0x41c1c6c0850454,0x81449248a48a10f2,0x452711420e48acb2,0x4e22b2c92ab2eb2c,0x924e24924e38924e,0x24e24e24aa4e24e2,0x4938e200048b8684,0x62f4a0e601230de8,0x4708c2249386543a,0xa809f2a537987712,0xa930938932938ea7,0x438dd092492283fc,0x9149149c45349171,0x27115965964929b2,0x692ce24938932e24,0x93892493c938924e,0x24e38938e2dcf009,0xa0841c2380240a0,0x1400e7071b092705,0xa181d071b0239205,0x240a1592e0f70051,0x72a28a4ca2a26140,0xa1476a360c6d0a28,0x37c1142628a851da,0x50a3b4815803bd9,0x4814ce6532cfa0b2,0x23641299641ae0b2,0x236492712b52c938,0x824cac84594cfa81,0x4cfa902892491490,0x738a0df271149149,0x15965906b8ae922b,0x2cb2c92e93893892,0x4924c2e525527127,0x1c49271271271249] := by decide +kernel
theorem a5 : Q 40 [0x1b7,0xd7e0aeb184740c2,0x202ac8d4845559e3,0x4a6f308e670d4875,0x50a3e34a6f30eb36,0x367d6423ecfba9ca,0xe372b2446231d81a,0x724510488c463b1d,0x66076084c24c2299,0x8e4d0a9388563a3,0x957571d271240000,0x245c3067c065f44c,0x515c0646546543b9,0x50e924e19529bcc9,0xc49c49c49c72b95c,0xae5431e0b0c385fc,0x2ee16f542ce15f0a,0xbbae853dd5428eea,0xaee38aaeabab79e2,0x117c55576245170b,0x63c68a13fc68b8a6,0xce14a78529e34529,0xe345c53271265271,0x265149298a1314a6,0x2f2294c514a79554,0x26e69b284c26684b,0xcde4d7988cd09bcc,0xd299bc9af3c65e65,0x79f253e426f35627,0xab2492452424e292,0x29229268a3bc5b9e,0x4b2c8ac847d96592,0x65651249249249c7,0x108b926930938930,0x924c249a4c24c30b,0x7bc5152147709058,0x289850a4c0457dba,0x5011451421e28a28,0x3fc5150a28228a3b] := by decide +kernel
theorem a6 : Q 48 [0xc922921e725,0x226105911a0e3e01,0xb748144e089242ee,0x932924a26124909,0x3ac4a261243a0e34,0x925d1e902850ff87,0xdc0145caa1476292,0x1ef4111490f3a261,0x40a14761af481485,0x142de08a1314516c,0x685428ed20500012,0x28d8a088c1df4110,0x480b42814110902a,0x2802ce0e360a8549,0x1d820f6b6270d0c,0x15d1b2c32b81c306,0x7f0cae1425e09449,0x248396d95c080880,0x122e034a48d0841,0x10a03140197071b0,0x5145150043208a23,0x31bb0381c30c15f,0xc284fc6048248389,0xc1d7c0e076011000,0x5402439e301a1005,0x1044634280c5005,0x5c1c6c1451454010,0x38f837e90299019,0x65267d05911ac4a6,0x590a782c88d9659b,0x1a6533eb395256a5,0x92710499590ea40a] := by decide +kernel
theorem a7 : Q 56 [0x1592,0xe26f005172a851d8,0xa4899d044544c281,0x428ed20521451178,0x2284c5150a3b40a1,0x47690284be00a292,0xa8a2e156850a3b04,0x9950445244ae8985,0x2851d88fd205214,0x511382284c514535,0xa150a3b48158093d,0x94814c8cca4cfa0b,0x2234094cb221f059,0x11b24b24ab895a96,0x49c41265643aca67,0xd40a67d4814247c2,0x3f6520532190933e,0x82c88d66532c885c,0x16446cb2c9ad3299,0xf49ccad4a67d0591,0x1adea64164924914,0x911b8a22f2711444,0xe48a48acb2c887c5,0x749c4575910bb2cb,0x24e24e24e24e2492,0x4c2e5271c441e4e2,0x4e2a938938924924,0x9229388a48a48a49,0xa28ef16e792c922b,0x2cb2c932b2892492,0x4924e38883c93498,0x4927127126126526,0x1c56649309269309,0x30c2032b7a814110,0x12050185c16a6095,0xb838d81d50063c1c,0x6c251292050048b8,0xcaa088c20741100,0x95a140a0884814a0,0xd3838d82a15240a] := by decide +kernel
theorem a8 : Q 64 [0x1a6ca130,0x99a29f37935e729a,0x1334a66f26bcc272,0xbcf197995e7caaac,0x7df560014b834917,0xc28f063ca825ab0,0x1f0a83491865418f,0x2a1d563be4e24cb8,0x2615c4aa4e24c2f2,0xa4e2abddf4af2b95,0xcaab1f73198c50e6,0x385cae56639598f5,0x6e98e16639598e56,0x63d5e33b95bb2b85,0xeae570bd5cae57ab,0xb7b018110120501,0x89c16a60441d2c0e,0x8804fe31b0240a48,0x1524904ff01648a2,0x924763a4c1048eb,0xab324910726938c7,0x42b1d04ba4920000,0x122e0b428220e950,0x4412168502822902,0x940277071b0240a4,0x81400048b865409d,0xf0009186543b8124,0xe1950ee9584c9c55,0x249db2b956491491,0x2b92913082c88d00,0x4891d205004a2491,0x1b824ca492492ae2,0x5130921d071a4927,0x325226104995240a] := by decide +kernel
theorem a9 : Q 72 [0x268268,0x328213d8826ce413,0x4104d04104d370b9,0xc1809a0820838180,0x9a08268a0c04d9a0,0x268b4c785ef89145,0xde2e173e3459e2e1,0x5f9385c2e14a78d1,0x6fbcc5c2af149097,0x9249389328a48a9c,0x5145e45c451453fa,0xd147e258b5c9609a,0x9a0ca084c109826,0xce41341041041071,0xa2cf809a08208384,0x4d04134516026cc,0x63809a2d31826826,0x8328213042609b85,0x8e09a09a09a0ca08,0x4c109826e15f826c,0x379041041c0c04d0,0x4134506026cd0134,0x12cc669b284c2668,0xafcd94d099a53379,0x35e61395e78cbcca,0xf3e4a7c84de6ac07,0xf57b322b7170b852,0x9e345c53670b8a78,0xde45c5315929b2c8,0xa53665159298a28b,0xc8a5314529e555ca,0xaab334d942613345,0x5e6f26bce5342669,0x4cd09caf3c65e657,0x9f253e426f3563bf,0xab34d9426133454e,0x6f26bce53426694c,0xde4d7984e579e32f,0x253e426f355eefab] := by decide +kernel
theorem a10 : Q 80 [0xd,0x89145c29af1a28e3,0xf1a2e299385c294f,0x1a294f1a29253271,0x265271265149298a,0x1314a62f2294c514,0xa7955469fb1228b8,0x535e3451c3e345c5,0x3270b8529e34529e,0x345c531492993893,0x29389328a1314a62,0xf2294c514a795546,0x8fb1228b8535e345,0x1bfe345c53270b85,0x29e34529e345c531,0x4929938932938932,0x8a494c509e545e45,0x29e55519f800122e,0x186ee06dfad04b00,0x9186543b950e924e,0x19529bcf12a93893,0x8938938e572b95ca,0x800d60d245c30d9c,0x18f2a06bea8d5c2a,0xd246195063ca875,0x51a7938932e09857,0x12a938930bca938a,0xa347d2bcae572aa8,0xcfc66e0b1978c9f1,0x18faa3171878c1dd,0x771755755771c557,0x55d5bcd5c426f8e2,0xaaa09a6820820e17,0xb830134104107030,0x1341098213042609,0xb8a605ff3904d041,0x34906026cd01345a,0x6305aae09a084c10,0x98a5304273904260,0x82084e5041145de0,0xc04260820822b706,0x213041098a0ff06,0x21382c04262db2b] := by decide +kernel
theorem a11 : Q 88 [0x6c48a2ec28f9,0xc5d85c5e071bb0c3,0x6145145c0e9b0036,0xf14935ec2f228b85,0xc2e1452492491491,0x47be28a28a28a28b,0xb1bb0c3c51762451,0x70a3d7c68b875e4e,0x170b851cbe345c38,0xf14909f9248a5326,0x51e78f1c52470e28,0xa2f228efc5146ff8,0xd375a3671791476f,0xb6271c2ec29af0bb,0x38dc2f3b0c36145,0x145c0e9b0030704d,0x4d04d95d3e09a08,0x4c1371a2c704d041,0x4260826e3413602,0x6820820e10134104,0xd145809b318e0268,0x2598f624517614d6,0xe370a3b7071bb12,0x28bb0a6b071b851d,0x7838dc2e0703b0a0,0x8a0e074d801afec4,0x8a2e14d78d1474f8,0xd270b8529e34529e,0x345c531492993893,0x29389328a494c509,0x8a5317914a628a53,0xcaaa357da16c8e7c,0x5c2e1472f8d1714d,0x9c2e385c71a2e298,0xac94d9659c599456,0x4a628a2f2294c514,0xa78d372aa8bc8a53] := by decide +kernel
theorem a12 : Q 96 [0x245c3,0x4211d284402461bd,0x8e11847138a6352,0x1d5467f8d29bcc3b,0x8954984984994987,0x5221c6e86488c463,0xb081e48a2091188c,0x763a4c1042612611,0x4c847268549c42b1,0xd1cabab8e825d249,0x13413419410982,0x1304dc5304d04104,0x1041c407061a09a0,0x8208381809a08268,0xa0c04d9a0268d4c7,0xb6c4072703a0d15f,0xdb038dc0e945245c,0x28c28f82f232b890,0x603a59b03a500047,0x6c29ac1c0e376070,0x385145d85298dc3c,0x28e5c6545d890490,0x703a6c00cddbdf85,0x14514a608a131491,0xff838d1451491496,0x9382282284c53582,0x39f04514514d608a,0x8a13141160a28a2,0x8c7f6245c2e20e37,0xa3f7071a2edb615,0xabe0e071bb0381d8,0x50450703a6c00c5c,0x5245c2e2c5247af8,0x5170b85298b85149,0x2492492451451451,0x451761bbec6ec3ef] := by decide +kernel
theorem a13 : Q 104 [0x9170c,0xa821fe001232a32a,0x1dc09243aae9584f,0x12ae549c5521b924,0xe576572b24217c21,0x3c848a2091d8ec84,0xc1042712710eabab,0x2490eaa1d5412e92,0x480eec48a2ec294c,0x1c6e1476e0e370a6,0xb07038ddb0381d85,0x450703a6c0103f6,0x141831bb60703a51,0x49170a30d9e0bc8c,0x6ec0e3603a59b03a,0x504102437620f800,0x2a091701a1411188,0x3e8220000917018d,0x682231a822902940,0x35f071b0240a4814,0x54122e18d611c4,0x17088048c35211c6,0x8471386a43aa8d5f,0x1a537987712a9309,0x30932930ea77b8dd,0xe800122e1a108e94,0x2215048c32a11ca8,0x471386a43aa8d3f1,0xa537987712a93093,0x932930ea7438dd0,0x800122e1a108e942,0x201230d48471a11c,0x53270d487551a3e3,0x4a6f30ee25527126,0x1271261d4e871ba1] := by decide +kernel
theorem a14 : Q 112 [0x139c924,0x527114954526f922,0x922b2cb2eaacb2cb,0x24e2492a93892493,0xb949271249c4954,0x9c49c4974926135e,0x2e4905c2091d8e8,0x563a158ec8cbaa88,0x20a2880c66815d14,0x5000019267e54654,0x131d525fe002ac80,0xeab8a619672a32a1,0xdd2b09e6442ea851,0xf2ace2a92dd96765,0x72b9584af80b9017,0x2324a71048ec759c,0x63a158ec763303aa,0x88eb2c880c66865d,0x6590009d80c927f0,0xc4971891e090e150,0xc8c5301d559670ca,0x94f2a1dccaacb2ce,0x2c91ff6cae5611de,0x2e4919237882475,0xd59b38c742b1d91d,0x6608e87556591018,0xcd0cbacb20124922,0x922919c9c4522f92,0x2922b2c9388a4aac,0xbacb2cb24e389249,0x38e24938938924aa,0x4e24aa4e24924924,0x915c52279229388a,0x48a48ac911c57596,0x49159659649549c4,0x9c7181f938e24924,0xcee5249c49271249] := by decide +kernel
theorem a15 : Q 120 [0x24bee48,0xa2971f1245245659,0x2711495597596596,0x4927127125d24926,0x172924e24e2492a9,0x3892a93892497bcb,0xcf8162bb889e2ab8,0x45e2977f02c52eb8,0xa5cfc2971f1170b8,0xa6e51727f8b899e4,0xa724f91bc52338a2,0x8a2cac2628a22714,0x504f8a2800122805,0x98f00091951950ea,0xa5bfc09270ca8774,0xac2789572a4e2a96,0xdc9276cae5616be0,0x2e63084e2e3845e0,0xb4e59f2cbc85c80b,0x858f82e00b318852,0xf905820828a20319,0xa050b38a280002c3,0x8245c0405ca4e012,0x30c4971891e1d249,0xc30d9cd7950327c4,0x857c9272a495fcae,0xe56fc05fd95c5678,0xec05c35957cd6295,0x5f12a7c0585642e1,0x51e4853f1714dc42,0x97880b949e416082,0xa2880c668142ae2,0x8a0492476147d928,0xb882475d6608e856,0x32c881d542ace215,0x8e8563a197596408,0x50f05941e02e405c,0x8c93fc411977127b,0xc743aa93be3a1d56,0x6f1d759815823ac,0xb220319a19759640] := by decide +kernel
theorem a16 : Q 128 [0x869f,0x59a5e02e405c8c9,0xa3c4123b1d65dc4d,0xf1d0eaa67f8e875,0x58ec660560763acb,0x220319a197596400,0x276032677c319bc6,0xb412c2a1918a6314,0xc3acb386543b9955,0x9659c59b76cae543,0xaeec48a2e14d78d1,0x47cf8d1714c9c2e1,0x4a78d14a78d1714c,0x524a64e24ca4e24c,0xa292531426294c5e,0x45298a294f2aa809,0xcd3650984cd1639b,0xc9af394d099a5337,0x935e61395e78cbcc,0xaf3e4a7c84de6adb,0xab8f3fe618de1228,0x82151e4273c1048e,0xc333854532f85619,0x5c123e3a49220319,0xa090c7924811d80b,0x24178993e02c02d5,0x323c05805aa63f80,0xb8f3fe642fb975c4,0x589202c98202c4e,0xe124880c66824164,0x920431bc912f2ff9,0x22973c42c782c3c9,0x23b1d317989c9820,0x8492201439ac9c49,0xc42b310ac1838243,0xe4920430fc058b8,0xe227856109c185cc,0x1e6079244bcbfe2e,0x10429fc82c104145,0x1018cd0285fc5140] := by decide +kernel
theorem a17 : Q 136 [0x1,0x228d8c007f18e2f0,0x42c000637bc104af,0xc4106340a28a2800,0x6c4e18dbf85b4618,0x6570c28b1f124924,0x924edb6c012c1c3c,0x70724537fe06f7,0xc6c7101700918654,0x3a6ef373e3378249,0xc30a3cd7890cf938,0x938924e5763806f8,0x405c60e00048b80d,0x6818dbe20258820c,0x6814514500086d78,0xb8ec1938b8e06f8,0x5601fc5a30f921b3,0xe0b8416c35bc82c1,0x41451018cd02865,0xc5140d8536381a28,0xf86186147cf86249,0x249c4e35fedb6c00,0xdbc0007de09c4603,0xddc014080d6e345,0x1c4106340a28a280,0x326afc32a0d4,0xfad002ac8c15c530,0xeb2ce19529e655ca,0xb38b2ce572bb075d] := by decide +kernel
theorem a18 : Q 144 [0x122e541,0xd5f0c00246543b86,0x4930e1a5613c4aa,0x493950ee543bb124,0x9388a74f24527114,0x9149149c45759649,0x15965964985d5993,0x892a938938e303f2,0x5d27184924926772,0x924e249389248001,0x22e1950747c00246,0x1950ee0493843a56,0x13c4ab9527154e7e,0x493b6572b24761cd,0xe42451048ec76426,0x82445d59c742a4e,0x20c6aeae3a4921da,0x60319a0974924074,0x31c3e080962080,0x617019580e5e35b0,0x3a31a09249240000,0x48101b3c6b60015,0x1041852e49380c37,0x781d195809609249,0x240000245c063938,0x31c1e08203e2083,0x1a051451400192e0,0xb85172b8506f8a4,0x9c7f005922922926,0xffc2e14966af3479,0x9ded145142628a28,0x43c514516d145145] := by decide +kernel
theorem a19 : Q 152 [0x48a22a2248a24,0x7a78a22a4894892,0x5010289018e4879f,0x80b88bab38327171,0xc74f0ac39b8f1983,0xcc0f0172444f2f05,0xc208777905820828,0xa20319a050d38a28,0xf8f8a22851d8b1d,0xc29d3c0a4c44c285,0xc2922a429d7c543b,0x496045145170b2b1,0x4516451151191d90,0xe6e48b01e3e45115,0x249129124a020512,0x31c808118020041,0x80820823086c0,0x8e270186ce065603,0xc380483bf8024911,0x91d901709c609228,0x8c90eee2c814910a,0xa4040a2406392492,0x3b0ede48a2092224,0xc104249107268549,0xc42b1d0ac7412e92,0x4810ecf017202e46,0x4ebe2091175671d6,0x718e8563a1d5606f,0x1d88bb19815823ac,0xb220319a19759640] := by decide +kernel
theorem a20 : Q 160 [0x5,0x4122e032b00c9c63,0x93c00b0063e3c104,0x7c4106340a28a28,0x4042003e39234,0x480103a12486c4e0,0x32b03a30a3c02490,0x49248ea88c8ec83,0x272451209215248a,0x488552020512031c,0x800048b86541eff0,0x9186543b8124e1,0xa5613c4ab9527124,0x9cae5760ebb2288a,0x92252288c9c391d9,0xf6e051044928082,0x4480c724921921e5,0xc9812923b2249412,0x3b23a49220809120,0x143c921228901e9e,0x48648a4885520205,0x12031c9248892288,0x2491d8eba7af2608,0x21248839342a4e21,0x58e8563a09749240] := by decide +kernel
theorem a21 : Q 168 [0x9249149c45245245,0x24d14778b73c9649,0x159659649959449c,0x49249249c7181f92,0x6e2f3261249c49c4,0x9849949871599249,0x26930930c200048b,0x80d8a088c7d74110,0x2d0a05045205280,0xe8e0e36048149028,0x9170d08474a11,0x9186a4238d08e2,0x70d4875539fe34a6,0xf30ee25527126127,0x1261d4e871ba1000,0x245d08470c00246a,0x42386189d4875501,0x3e0ae3194f560984,0x98712a924ea7438c,0x66e31e0091465504,0x463e7a08ad0a0504,0x5205280e6e0e3604,0x8149028000917019,0x54111a5411034282,0x8a40a501efc1c6c,0x902920500090a08,0x41c2380055205001,0x5249c16860741c6c,0x888065e30a5e048,0x1490280245c0620f,0x81a1410454062806,0x4e0e36042822a008] := by decide +kernel
theorem a22 : Q 176 [0x410,0x41041c0831aae814,0x410413f382811d83,0x119dc140c05023b0,0x525b63f3e07415d0,0x28aa0ca8c66fc0e5,0x703a030180e04140,0x1cc2d0c060440030,0xb82d4c0883a581d0,0x825011dc1c6c0902,0x92050a192ea360c5,0x1b152048de0a8d80,0x122e1a108e94220,0x2a48c32a11ca8471,0x386a43aa809f1a53,0x7987712a93093093,0x2930ea72b8dca800,0x122e0b428220e950,0x4412b42814114814,0xa03ab838d8120524,0xa92488c44914412,0x488c4498209118eb,0xa02704e22031abab,0x84c24c229908319a,0x95499d920325c61,0x45caa14762927df4,0x1115130a050a3b48,0x148514e9e08a1314,0x5428ed02851da40a] := by decide +kernel
theorem a23 : Q 184 [0x48b868423a5,0x88048c37a11c230,0x8e270d48755343e3,0x4a6f30ee25526127,0x1265271d4e871ba1,0x245c34211d284,0x402461a908e34238,0x9c3521d54cff8d29,0xbcc3b89549849849,0x949875395c6e5702,0xdef05bde1a4e08a0,0x8249f1cf8208ab0a,0xc18d14550634624,0xbe0703a038fef018,0xe041041521bb2b8,0x114460c071a08301,0xc3123f0a39718604,0x180e271fbc10603b,0x1c300004e2301a1,0x4111954110050104,0x4635280c50121c1c,0x6c09029205120548,0x1401299059009449,0x247f049949c4a261,0x4110708d13092913,0x824ca9205020826,0x8209a1379838a608,0x208208209b818682,0x8208384ee028820,0x9b0180c060348451] := by decide +kernel
theorem a24 : Q 192 [0x98,0xb4281411002a0617,0x5a983860e360742,0x40a5012bc1c6c090,0x29205201c240a492,0x5244a70526f7e58,0x56f782d270543578,0xa2b740a000245c06,0x5504469504432063,0x5a082202811071b1,0x406a7071b0240a48,0x1400048b868423a5,0x88048c3521dc687,0x71386543aa809f2a,0x537987712a930930,0x932930ea77b8dde8,0x245c168607e78,0x3a580e600540245c,0x16860e1838d81108,0x2501a7c1c6c09029,0x205013b009170d08,0xe1e941cc06461950,0x8e542389c3521d54,0xd2f8d29bcc3b8954,0x98498499498753a1,0xc6e84ffe146c182a,0x8d8a28291a3c151b] := by decide +kernel
theorem a25 : Q 200 [0xc97005149545c,0x2ad0a14760932a08,0x9229388a89850285,0x1da40a428a4df045,0x98a2a14768142ea,0x90280cb428140e60,0x48b82d0c1c3071,0xb014c240a50135c1,0xc6c0902920502082,0x820820e061a0a20,0x820820830230d051,0x41041c158682882,0x88e130c94187030,0xd06108a282fd8548,0x1481f49024cf0447,0xe2a492141d400091,0x46540c6b4111904e,0x822000ca07c60b35,0x7d0441daa0880904,0x41c6a50131c1c6c0,0x902920500032817c,0xa8cd5f08e4078440,0x559182ba908aab3c,0x694de611cce1a90e,0xaa4bfc694de61dcc,0xaacfacfac88d9f75,0x3bdc6ef40009170d,0x8474a11019186a4,0x238d08e270d48755,0x25be34a6f30ee255,0x27d26124464c3a9d,0xe374200048ba108,0xe180048d48470c63,0x189d48770c6329ea,0xc130930e255249ca,0xd2b3d0e319b8c795] := by decide +kernel
theorem a26 : Q 208 [0x540140c6803,0x42a031406b7071b0,0x2141150046d85118,0x20c07023149e0bc8,0x18126124e42383a6,0xc02200048b80caa0,0x88c83f4110090b42,0x81411090294076f0,0x71b0240a48152446,0x2321228824462323,0xa4c10732231d7404,0xe4c24c229908e4d0,0x488395757012e924,0x80005a140a088015,0x30b82d4c1c3071b,0x3a902940767071b,0x240a4814c970902,0x921520dd2475f052,0x276032837c30c68,0x442a1918a6314c23,0x8d08aab3cce183aa,0xc0df1a537984732a,0xb2cb32b30ed8dde8,0x45124949217325d4,0x6c1149ce0a4a360c] := by decide +kernel
theorem a27 : Q 216 [0x15245c,0x31ac239aee110152,0x461a908e342389c3,0x521d5404f8d29bcc,0x3b89549849849949,0x875395c6e5400311,0x80d08028082231aa,0x3140557071b0214,0x115004000122e386,0x8423a5088048c352,0x11c68471386a4638,0x953f1b8ba7c6389c,0x49849c49949c753a,0x1c6e876270d0c15d,0x196195c0e186ef86,0x570a2c719224980e,0x5b6040440037aa03,0xa141c3071b1405,0x47071b0224125004,0xa814041118d400,0x1a15018a03bb838d,0x810a08a802051716,0x4b8a28a851d8a4a1,0x3d0a2922930a8d83,0x1b428a537045098a,0x2a14d628228ad774,0x282280a802841118,0xd40000685406280a,0x5e0e36042822a008] := by decide +kernel
theorem a28 : Q 224 [0x5045160a2e,0x14d8e28a48f5f614,0x104464542b8a08b0,0x5da1d8dd95002dec,0x60440481589c06a,0x6044620fc0e880f0,0xe31b0240a481448a,0x48a99f450452690e,0xc97048481409c4a2,0x492bf824ca4e2513,0xa14760932a261c4,0xa26144c20932a261,0x481408a23031b81c,0xe1862bbe1479e30,0xc08301c0e0760255,0xe00048b86850ae6b,0x12afd286bba11dae,0xe0325c618d611c7f,0x708e270d483bf9af,0xcadf8d1ef8f1c6b8,0x90eb9308a3b26526,0x1d4e871ba1c3217d,0x8d4e192056030c,0x567c28efc627075f,0x240ada9411d80deb,0x439687695000122e,0x34a342104540628,0x6de0e36042822a0,0x8001388c0635802,0x8082231a14062806,0xe0e36042822a008] := by decide +kernel
theorem a29 : Q 232 [0x1b138686,0xae8db2c0e18ddf8,0x6570a2df19224980,0xe5b604079b89d800,0x91705742317a50f3,0x7009546546542395,0x8e270d48755373e,0x34a6f30ee2552612,0x61265261d4e871ba,0x1d89c34305746586,0x5703861bbe1458e3,0x2449301cb6c0804b,0x245c342317a50,0x4b00918654239508,0x924e1950eaa027ca,0x94de601789549849,0x8499498753a1c6e8,0x40015009c4603420,0xa02088c6a80c500,0xc1c1c6c085045401,0x18d6820882428,0x11071b00c2e0b530,0x70c1c6c08a80dae0,0xe360481490281144,0x606370381c30c30f,0xc28f9c6181060389,0xc0afc0e076011d89,0xd85770d8618dbfb0,0xa2cf19280e581011] := by decide +kernel
theorem a30 : Q 240 [0x150b,0x357d028220909044,0x1c6a030b82d4c1c3,0x71b03aa02d7838d,0x81205240a000245c,0x82200c8141105405,0xa7050050450292c2,0xb57c618dc32b8618,0x618b3f851fb8c312,0x4924e2721ff6db60,0x11000245c3217c23,0xa508819d6601230c,0x31a11c4e181e3ce2,0xe597c6847121df24,0x9c6930a1de46fb43,0x8dd08451c86c0e27,0x2190de32b0574618,0xe1fb0a2f719280e5,0x81011c4ec3438543,0x38cb6070c7c7db0a,0x40719280e5810117,0xf924a44c3197416,0x93a24fce0924926f,0xf249245de4928985,0x124c049949448228,0xa3bd89cb438542f8,0x390cae070c6f7d85,0x1738c94072181011] := by decide +kernel
theorem a31 : Q 248 [0x2,0x25c0a88f4e1f693a,0x5325ce6105e9bdf,0x18f40a64bea192e4,0x8b914eb531b64bf0,0xc16f7b55e361d4f8,0xf64b979c16f7b55d,0xf1e25f4def8c7a05,0x325dc5e902890591,0x18b052509f852716,0xf782def05bde0924,0x92ef9248ffc9c492,0x932930926524924,0x15e482483891451d,0x820820832820831d,0x14772504772b73c1,0x4104105bde0c6ab,0x8288208209249c7e,0x1a0c20832c05930c,0x941865d49061a0c2,0x28ec76281513e6b4,0x2a44ba40a443a481,0x2eb829223c515214,0x760932a443928985,0x2851da40a428a5c,0x7045098a2a147628,0x228ad77481400048,0xb818f4211d284402,0x46546a4238d08e27,0xd487552dfe34a6f,0x30ee255261261265,0x261d4e871ba10002,0x45c34211d2844024,0x6546a4238d08e270,0xd487552dbe34a6f3,0xee2552612612652,0x61d4e871ba100024,0x5d08470c0b001235,0x211c30c4ea43b863,0x194f56098498712a,0x924ea7438c66e31e] := by decide +kernel
theorem a32 : Q 256 [0x245c,0x34211d2844024619,0x508e542389c3521d,0x54f5f8d29bcc3b89,0x5498498499498753,0xa1c6e86488c4648b,0xf922882172231190,0x98209118eba02726,0x126114c847268244,0x1cabab8097492400,0x2dea05044240a03,0xb82d4c1c3071b03,0xaa03cf838d812052,0x40a009170c822064,0xa0882a0f1838d40,0x14110525b0a6b186,0x370cae186186307e,0x1476e30a53189249,0x2713917fb6db0088,0x209e09170c86708,0xe9422417598048c3,0xc6847138607a739,0x3981f1a3b7798471,0x2207249c6930a2de,0x47fb637421144945,0x79ad1299443a0502,0x5f70502a02d77090,0x2924946c1c5ef052] := by decide +kernel
theorem a33 : Q 264 [0x245c35a13b402f2,0x35c0048c32a23467,0x8770249ca8ca8771,0x2a93888c961d2712,0x72aae572a000b428,0x1411030b80cac1c3,0x1918f03a12056501,0xedc1c6c090292050,0x14544c281429cd92,0xe00b855a1428ec12,0x6540762a40a428a6,0x5f045098a2a14768,0x1428ed20500005a1,0x40a088006156a501,0xd838d40761205280,0xcae0e36048149028,0x540190df0407300,0x245c06344104072,0xf185ff00a28a2800,0x122e1a108e942,0x201230d48471a11c,0x4e1a90eaa64fc694,0xde61dc4aa4c24e24,0xca4e3a9d0e374200,0x8af44fe0ae35847,0x6a110156460aea42,0x2aacf1a537984733,0x86a43aa991f1a537,0x987732ab26b67d64,0xe6cfba9cae372a00,0x48b8608e9422012,0x30c11c684713860e,0xaa63fc688712a924,0x932930ed8dd08451] := by decide +kernel
theorem a34 : Q 272 [0x9,0xec13d827b04f60ca,0x84c6209ee1ecc60,0x827b0410650602c1,0x87b04f6082083018,0x7b04106447bc0456,0x2830268c05100024,0x5ca847be1a260160,0x3232a1dc32a1d249,0xca8772a1d271249c,0x7d25e572b95caa42,0xb490ad22954202d2,0x48a4922856124923,0xbd228560c54a42b4,0x61a0b04168562005,0x805a492f528d248e,0xf50922a4bd5ea4bd,0x5e9297abd5eaf492,0x57abd255c6e6088d,0x7a493b1330181628,0x98c7a6191ce2631e,0x98160982605a9803,0x1ed8ed0dd8000917,0x239c65428f000918,0x6543b95049383a4e,0x24e549c55b993e8c,0xae572aaec4e04511,0x85b446f820ad4e04,0x646b82b538192824,0xadb020e158ac562b,0x158ad1a51be2b158,0xac562b4693d88d19,0xe2b15b5fd1159ec5,0x613a4f6e5ff4263b] := by decide +kernel
theorem a35 : Q 280 [0x1228d881a,0xd006a7081d104104,0x2847b8a89700036,0x270ca31b0b68c361,0x95c30c313ae64924,0xa258d91cfb6576c7,0x6c8d7db1d9500024,0x5195814635b002c0,0x8308208208051731,0x512e0002d90ec0a1,0x5386186186189d73,0x2523bc124ec028f6,0xd809d80ca41f2a30,0xd680585432314c3b,0x8a619672a32a1dcc,0xbebd57d7b2cb3887,0x72b83aee572a0004,0x8b950a3c30009195,0xee19504938a61dc,0xa938ab7324927d19,0x5ca875dd95925bcd,0xb0172122882475d4,0x7fc7642608212ee2,0x4b8e87552490ec74,0x12e9248744924b60,0x2c91441248ec7498,0x2091d85b9f1d2490,0xec84977125c743aa,0x87558e825d2490e8] := by decide +kernel
theorem a36 : Q 288 [0x41041065041042,0x71d061a08ec10410,0x41a0b8301891f051,0x4104184a43e1a0c,0x20832caf7f80b064,0xa0b6bf830c058208,0xec27250610410410,0x413418083123e814,0x4104106028106241,0xc14082f7f80a8810,0x5492480c81d06416,0x30dd0186c0647bf,0xc0603a031820c9a4,0x3410690010682451,0x958146301ad80160,0x8130820820805153,0x1512e0000004c208,0x20185195825bf80d,0x6c0e8820245cc944,0xb8000002440a3035,0xb000a8820821248c,0xac18e036303a0917,0x32512e0000048a32,0xb028c6b600580261,0x4104100a2e62a25,0xc00048b8028b95c2,0xa8f0a29290fc0164,0x8a48b891728dc4e9,0x7b4514514514516,0xe628a292c5145145] := by decide +kernel
theorem a37 : Q 296 [0x68349,0x170c35a0160d0692,0x30c32a1d265265c1,0x312e54a789549249,0xc43bb6572b95caca,0xf57b6d7b2702288c,0x2db68957072d48a4,0x8bb0a28c94f04509,0x8cae8816092b649b,0x820e158ac562b158,0xad1a52ae2b158ac5,0x62b3dd2de73d88d2,0x8e2b15b5fcf62b3d,0x8ac263b3dfa131d8,0x19629245c35a13b,0x402f253c18c2a292,0x4619511a51c3b950,0x63271261c3b0ae25,0x5271f4961d271261,0x7955525f95d2bca9,0x8cc693f31c2e572b,0x31cadf8e6374c70b,0x31cacc72b6e798f1,0x9dcadd56d6f3cae1,0x7ab85b79f995eae5,0x67b3d9ecf7284d26,0xe7b319ecf67b94f6,0x633d98cf66ca6375,0x25e633db97f194c7,0x2b97cc6a820d0408,0x30808208041009b0,0x109892c051100820,0x100a2a62a39c0000,0x4104104180a04104,0xb60c0503a8208208,0x209a083538927062,0x47d028820a45c140,0x820d4e030e6a020a] := by decide +kernel
theorem a38 : Q 304 [0x20d041a4,0x8a362064b7c00b00,0x8341030808220208,0x208c0580000c7a6c,0xb270d85b449b0ca,0xe124985c49248db6,0xdb64a7ecaeca8002,0xa083491701b58016,0x4a08c2020404504,0xc0580000c737305,0xa4c30924c2e1c88,0x6e246276db6d2bdb,0x4ac09d80ca59f0c3,0x5a0161506b2314c6,0x298659c32a1d3732,0xab2cb388776cae57,0x2b9595eac0068349,0x170c344c02c1a0d6,0x465461950e932932,0xe098972a53271249,0xc43bb6572b95caca,0xf5600048b8619504,0xb0091861950e924e,0x544b950ecb895492,0x72a4e2acd5f2bb2b,0x95552be00048b868,0x42382201230d4847,0x471382b8d10ab83,0xaaa57f12a9329309,0x24e35572fe871aae] := by decide +kernel
theorem a39 : Q 312 [0x41041341041063,0xa0c3414410410410,0x6030d05104104136,0x4b78289a0826c06,0x1a0c30186834c341,0xa4104104106020c6,0xaba0510410602902,0xc4b3a04180a0502,0xa4920320741520b0,0x186e80c341920301,0x80c06690d041a400,0x41a0834917019503,0x5a08341c20741044,0x41041180b000018,0xc0041a0e10104404,0x1a025ff0b86035b0,0x3a08208230260000,0x3180252401ad8082,0x54404104118927,0xc06560058260000,0x49f8048b80da812e,0x10102022820602c0,0x6364b8041a08a,0x13c2e145252ef802,0xc126504524917020,0xa59f0a084c104114,0x5145145145145d2b] := by decide +kernel
theorem a40 : Q 320 [0x124904082c,0x307505060cdbc149,0x825bd8b00500400b,0x1051400003987adc,0x8326dd6e51e043c9,0x20ba080960962d08,0x316d0a3007f04020,0x1046118224a82220,0x41106200c008aa00,0x9000122e186b412c,0x246186543a49395,0x1950ee2552492712,0x71caabb2aae55504,0xd04d041341041060,0x2c1868209a09a084,0xc109821304dc5309,0x7f86f20820830186,0x820826c060301868,0x381a410682001840,0x41009a025fc10410,0x46d60288004c2e18,0x1600002082084c1,0x9410418e830d0476,0x82082083018d570,0x5104194106129770,0x476130419602c192,0x830c061a0c30d061] := by decide +kernel
theorem a41 : Q 328 [0x899f24904930524,0x5140a0524925b0d9,0xb596b3b36b36b2a3,0x641ae00a20004028,0x85e61eb71ac9b,0x7239f5b932f2482e,0x12085c9241012c12,0xc5a1062da146012f,0x2482e10490582082,0x8a20141628a012d8,0x6adaaa0f1b5551aa,0x2792417082484c0,0xb820a28805058b0,0xb140853b0d5853aa,0x83c614eadcd5047e,0xc4e07415d1a038dc,0x81932f01c6e1530,0xe0e24188160ad363,0x7680cd2805100024,0x5c3265c6b402c024,0x65461950e924e0ee,0x54a698fc4aa4e249,0x38fa4b0eecaab955,0x72aa9a6ca13099a9,0x8737936534266f26,0xf26bcc272bcf1979,0x97929f26b97f956d] := by decide +kernel
theorem a42 : Q 336 [0x191fb,0x6145c2ec2bc1c525,0xdb68a8315462843c,0x591c920b84120a20,0x258258b420c57838,0x518083a492492062,0x4e60a4c1b414182,0x9b04b63169249249,0x248949149015020d,0xac1d416b383a83a8,0x25b65a4e92487692,0x6549249031b4920,0x454d3a43b0426815,0x2a4daafacacb9759,0x4b60f735a43b4924,0x8a49141249428149,0x267d020ea09cc1d4,0x16583a825b0779ae,0x4164924145104018,0x62d0831693685180,0x73ef5a69e4d802f0,0xb85db0b68a4b647d,0xa2a0c5b45518a0df] := by decide +kernel
theorem a43 : Q 344 [0x1248a0f503880b1,0x2405930405924884,0xa73c90226cd75626,0xad2e271355bbea85,0x1c014b17b245c30d,0x1314670a85591951,0x86543a4e24e38a61,0x5271249c49c76cae,0x572aaeaf27fd3efb,0xa08a134f3ec9dfc,0x90b0315c7f03818b,0x4b16a62d8c54e384,0xf78209010149253a,0xe4922922c2d0a8a5,0x366bb2ebf6696cc,0xd9a9b3636537e9e,0x7241449248289449,0x2494e78289451248,0x2a06cd76606cd2d9,0x81b2daf66c6ca6dc,0x5145c2e4ef8b85c4,0x924a75f129cf2492,0x45161628a28b1366,0xbc4e278d8f189e37,0x3c535e49248a48a9,0xc724524526515125,0x96537e2b29b76596,0x5935944927124924,0x9c714d7926e2f325,0x1249871271c49261,0x24d2612659410414,0x820820a05104905,0x288281054b5cddc,0x65c4dc6b7b26b873] := by decide +kernel
theorem a44 : Q 352 [0x490592480b828a,0x192882866b8898a,0x5889931317301879,0x5c248289812c12c,0x44c5ec5898b980bf,0x922e1544e28aa1f1,0x141e28b05140a2c2,0x59af1389934b2626,0x4c4c9b992177ca37,0x517c9b005e170aa2,0x71540fb64ef8b131,0x49713898b4b16262,0xdcc50b7c920ba085,0xc90590407404b04b,0x11314b162611ee02,0xce00a2000400b145,0x140001799afa27a9,0x64c4f5cf067f44e4,0x905c241609812c12,0xc44c52c5898b980c,0xbc50f850b9321249,0x248149253ae48058,0xa0589b35d989b34b,0x6626cc4d9b9b214f] := by decide +kernel
theorem a45 : Q 360 [0x92292527a4,0x9249250fa48a0521,0x4166b830306960c0,0xc18183530e3d8d21,0xda49245248a09249,0x49e8149250ba7bc1,0x81831c706060d2c1,0x8183530dfd8d2494,0x7e9249249283d240,0xc059ae0c0c1a5830,0x306060b6bc36f634,0x948e9209251fa052,0x503a79c181829306,0x60d2c18182daf0d,0x7d8c104105020820,0xa05100a051050281,0x46335e40e52e40e3,0x6bf58e40e451182e,0x1208a0a2604b04b1,0x317b16062a6034e,0x545ec9170c31a1,0x10a8559195186342,0x38a64e38a615d494,0xc2a1d549c4926526,0x1db1ba1d4d324244,0x920c208288d78898,0x898a59313173018f] := by decide +kernel
theorem a46 : Q 368 [0x54bed,0xb038504509aa3f65,0x43e4854d8ae57d75,0x15062d4c5358aa77,0x5479209249289249,0x254fe4928944a24a,0x39b0d9ddb2836746,0xcb6bd935b2a6f145,0x170b950e2e171248,0xb0bc4a9fc9249145,0x858a28a2c2c51616,0x28a4b61db6e26bc6,0xdc6e78a99c924914,0x9154ee48a48a4ca2,0xa24b24e22b2a6f65,0x9659359449271249,0x249c71533926e2f3,0x251249c49261c499,0x7125124984934984,0x9965511505812512,0x4a493071f8398818,0xa58b0315312b7492,0x494be0a4924a4740,0xa49249140c6d46e9,0xff05c7e0c0c18182,0xeef06060d4c3ff63,0x49243b854ae92065,0x4924948e818da490,0x22a8bc54fba054ae,0x3f81c0e5a5cb0396,0xa61f7b1a1da97d4a,0xe921d8a876924947,0xe81492408aa27481,0x98a0a96070381cb,0x4b95daf2d4c3cf63] := by decide +kernel
theorem a47 : Q 376 [0x48769249,0x1492282492850292,0x557a041d413983a8,0x2cb07504b624f35a,0x492b3d24924aa749,0x140a40dac1d41658,0x3a829b062ce24735,0xa4ad749248a49029,0x2567a05254faa3c1,0xd418eb83a82cb075,0x5b5e23f35922e15,0x56e28b20aaa7160a,0x28a282c0a2c14525,0x876da4a0c9b49b49,0x71392237deb563c9,0xb005e170bb616d14,0x96c8fb45418b68aa,0x31445eabf9361417,0xb0c30b8555b8aa9f,0xdb2a1c5b4525db68,0xa8316d16e62889c4,0x557924c049305245,0x245058140a4924b6,0x1b36b28366d66d65,0x46c887d54e153e49,0x30984920924953f8,0xa090492d86cdaca0,0xd9b59b596efb2217] := by decide +kernel
theorem a48 : Q 384 [0x276032aefc,0x30d68258542ac8c5,0x318a6196700eab99,0x559659c59b76cae5,0x72aaeac008317b24,0x5c30c02a15246186,0x4e24e39529e2552,0x49249caecae572aa,0x800122e1865412d5,0x9638048c30ca8755,0x9cb924e542a1d571,0x2a924e549c558ffe,0x5765554af8010629,0x245c304c65738318,0x545248c308c65418,0xc9c49870ec2b9529,0xa0f12a922304e24c,0x2f2bb4af2b2482e1,0x4905820258258b4,0x20c5783851813ba4,0x921da48195249240,0xc6d24811558e90ec,0x109a054a936abeb2,0xb2e5d652d89bcd69,0x2495be0a495ae0a4,0x924818daafd52e0b,0x8fc1d41d4177783a,0x835312f9ad2b7d24,0x3b48760a1da49256,0x7a05249022aadd20,0x426282a54debacac,0xb9595f2b75c4ae6b] := by decide +kernel
theorem a49 : Q 392 [0x5ec9006b6,0x544249c09270,0xc2025824900049f8,0x48b80d6817bc202,0x58020a2e00514000,0xc6c97028570ae47c,0x2e1452562f802c52,0x5acf85249170a4b4,0x1bb7d5df68a2a0c5,0x14514514516d1451,0x45958006205ec914,0x6c40cb0f8216006f,0xf80308258e00828b,0x8014500031edb5ec,0x9c3616d1b6c32b81,0x248bb124924edb6d,0x929fb2c1c001502f,0x648b80d6c00b0106,0x61012c010517002,0x8a00063d907851a2,0x9fb6181248b86bde,0x249c4e57fedb6cae,0x7d95ee0008304e23,0xc0002f62803453c,0x105170028a00063] := by decide +kernel
theorem a50 : Q 400 [0x68b272,0x49c4930514502814,0x924925b0d9b59b59,0x6b3b36b2a36488f2,0x482e12085c920809,0x60962d08316d0a30,0x43f92417082484c0,0xb820a28805058b0,0xb14084fb0d584faa,0x83c613eadcd521b8,0x122e186b402c02,0x465461950e924e0e,0xab9529e255249271,0xf4961dd95caab95c,0xac82c92405c828a2,0x9030c5a2d08326d,0xa3042f905d0404b,0x4b168bd8b685182,0x13800122e186b412,0xc0246186543a4939,0x52980eab89549249,0xc49c72bb2aae555d,0x580020c61012c010,0x54058fe170c06b6,0x749270049200063] := by decide +kernel
theorem a51 : Q 408 [0x24e6417082484c1,0x2e0a28805058a2,0x804b61ab6aa83b6d,0x5546a9a5d66f36d6,0x92edb5076a8cd1f2,0x482e104905820828,0xa20141628a012d86,0xadaaa0f1b5551aa6,0x8792417082482c10,0x4145100a0b145009,0x6c356d55078daa96,0xd533ffaf6c2e145d,0x857838a4bb6d1506,0x2babc5518a467924,0x17082414404b04b1,0x68418af070a3045f,0x9059249051441206,0x18b45a1064da1460,0x8afbd6b2f9802f0b,0x85db0b68a4b647da,0x2b91c5b45518a44f] := by decide +kernel
theorem a52 : Q 416 [0xcad5,0xf2a30d68eed00b01,0x56460eab82b9529b,0x2ce546543b996efa,0xaddf659671f4961d,0xcaecaab95cac9050,0x44901720c2092025,0x8258b420c5b4389c,0x12bd69f2d25db6a0,0xed713929d91e066c,0xbda4bb5076a8cd5e,0xb4701b2e20020000,0x5e61eb71aedb716,0xf5b967f2482e1200,0x5c90990492025825,0x8b420edb428c1a9c,0x195a3e1967e35a,0x1602ac8c15c1d57,0x2a53659c32a5379e,0x6556596710eed95c,0xae55592482e10492,0x2e4170824809609,0x62d08316d0a3069f] := by decide +kernel
theorem a53 : Q 424 [0x492,0xb84124160820a28,0x805058a2804b61ab,0x6aa83c6d5546a93b,0xc5170f5b4bed25a0,0xedb5464e7f5c9b0a,0xbc30c28b8585e17,0x6c2da292edb45418,0xb68aa3149bf24024,0x905c209206978258,0xb420c5b428c135d6,0xfe065b7aa7f5a4bb,0x5076a8d6ae4cf924,0x17400b902dde4921,0x2b6f820924809609,0x62d083b6d0a304c7,0x924256ce01702d7e,0x480b26080b101649,0x22024164920367db,0x3eab67d56ffb67dd,0x4eaa8d525fc920b8,0x4124260820a28805,0x58a2811366bab13,0x56978c4d551aa4b7] := by decide +kernel
theorem a54 : Q 432 [0xa0003,0x42df42df20c9d1e5,0x1e36fe49c920b848,0x172426092404b04,0xb16841db6851828f,0xfae6b4976a0d71f6,0xa8ca2e000cae3f0c,0x35a01602aab23057,0x572a53659c32a53,0xccaacb2ce21ddb2b,0x95cae564920b8412,0x480b905c209012c1,0x2c5a1062da1460a1,0xf27320b841242608,0x20a28805058a2804,0xb61ab6aa83b6d554,0x6a941d70f36d692e,0xdb5dbf6a8c9ff248,0x2e104905820828a2,0x141628a012d86ad,0xaaa0f1b5551aa4f7] := by decide +kernel
theorem a55 : Q 440 [0x7a38a28ad9714,0x51451451498e7c85,0xe42e4b59c9b49519,0x26ff25cae00a0080,0x1604cd9fcd9fcdff,0x25d4f9478def9260,0xa2000014500661e,0xb720c9b73cbf1bbf,0x5b39920b84058920,0xa0b8017002e0a288,0x5058a2813ff61ab,0x6aa83b6d55e5ea9b,0x9e492082c920c209,0x12c5a096106c97b,0x428c1b5e41709208,0x960962d17b16d0a,0x303278a0b241030c,0x5a1061a5e4e8c28c,0x1b3e41209051bc42,0xdc5a1062da28ee2d] := by decide +kernel
theorem a56 : Q 448 [0x92417087b1241600,0x5c1051440282c514,0x9f7b0d5b5541db6,0xaae2754b7f2482e1,0x490580170414510,0xa0b14502d61ab6a,0xa83c6d55c4ea96de,0x49202e4105924184,0x120258b412c20edb,0x428c16be4905d248,0x20258258b41ac5b4,0x28c2e7e4905c2092,0xb0410514402c2c5,0x14025b0edb7135e3,0x6e2a3c572f20b248,0xb8206cf86cf86ff,0x869792ea70a3058f,0x1001441002c0d6e6,0x1e41b36e51e387e4,0x981400067cbe7cbe,0xbd93a3ca3c707c93] := by decide +kernel
theorem a57 : Q 456 [0xa48,0x2f61f2e2d17b16d1,0x3e7112f82c8207cb,0x87cb8bd869793a30,0xa305ff157bebd725,0x74f6b0ed41db6a8c,0xbef2d25db6a0ed51,0x97bd76f3387d75ef,0x47f5c5bfb23e7ac5,0xc179e3d7eb55fb23,0xc96d2f64bdac97b5,0x92e8364bda91751b,0x25cbcfa65e3aefd7,0x6eba7b6d25da83b5,0x465d770f8a28a28a,0x28a28a2931cf903c,0x81c96b39337f26d2,0x5464973d75fb65d3,0x8a28bb616d14976d,0xa2a0c5b45518a5c7] := by decide +kernel
theorem a58 : Q 464 [0x2,0x4917bebc71016248,0xb26080b10164922,0x2416492012d86ad,0xaaa0edb55687aa64,0x79cc917aebbf1016,0x2480b26080b10164,0x92202416492012d8,0x6adaa9aedb552daa,0xbe7921324905a096,0x96106cda1e5e1e7,0xf249202c59041686,0x18418697b3685183,0x1bc905924828a209,0x30c5a1062d26d0f,0x2f062f9cc905c202,0xc490505c00b80170,0x51440282c51409fb,0xb0d5b5541db6aaf2,0xf54c4e00a2002005,0x814500661eb720c9,0xb728f0ddf5b24820,0xb2483082404b1682,0x5841b25ed0a3061f] := by decide +kernel
theorem a59 : Q 472 [0x2a04ec1388c300,0xbd8a00c6800cc2,0xe0b0800228212002,0xa2f648b86180542a,0x48c30c314c9c7525,0x30ae34a615c4aa49,0x249395d8dcaea690,0x20c5ec9170c35a0,0x96150a9230c32a1d,0x271271c530ae2552,0x49271271db2b95ca,0xabab901724824170,0x90404b04b16858f8,0xb68518333cc2e17d,0x726186db615a5e2d,0xac97b45418b68aa3,0x14cbf24920924184,0x9012c12c5a1062da,0x25be0caf202e4904,0x920b849012c12c5a,0x1062da1460e5f248,0x2e104905820828a2,0x141628a012d86ad,0xaaa0f1b5551aa64f] := by decide +kernel
theorem a60 : Q 480 [0x540bd922,0xe0301ad801605ec6,0x1012c0105170028a,0x63000c0a08800,0xa015017ef85c3007,0x1b03b89c16100050,0x29200917019500e3,0x50440c0a08800ac2,0xe0b080028149325c,0xa15c2b91f0b8504,0x9950445c29248285,0x1d8aedf050a28a2a,0x145145145050a3b0,0x524000a817b2451b,0x100e350440006050,0x4400561705840014,0xa4b6daf64e1a0ae,0x8db6195808a48bb0,0xbb0a531951b124c0,0x76d01db6a4001502,0xf648b80c6a088030,0x411001985c161000,0x450425b0a31bb407,0x149176170c35ef4,0x71397df01db6da9] := by decide +kernel
theorem a61 : Q 488 [0x12482e,0x1209241012c12c6a,0x1062bc1c16c1d1e4,0x905c20920b041051,0x440282c5858a03dd,0xd86abddd541e2f77,0x54b6a9cfc0009170,0xc35a01601230c32a,0x1d249c25ca94f12a,0x924938fa4b0eed95,0x572b95914460ba00,0x5c820258258b45ec,0x5b428c1cdc000917,0xc35a01601230c32,0xa1d249ca84c6543a,0x6e2552492710ee57,0x6555cae5657ab924,0x1708241012c12c5a,0x1062da1460f7e001,0x7b240071b000a800,0xa015015249c30811,0xc4e0308002814000,0x48b80c6818208800,0xcc2e0b0800228212] := by decide +kernel
theorem a62 : Q 496 [0x8a0b24820,0x6187f78bd89cf93a,0x305b079700814000,0x19879fdfaf64e8f,0x16f1f1f3b9e4905c,0x2412416080960963,0x508315361460ede0,0x48b861ad00b00d,0x24618657d249c32a,0x53c4aa4924e21ddb,0x2b95cae56482480b,0x90610481260962d0,0x8316d0a30767f5c5,0x692edb5dbf696ceb,0xf2482e1048288096,0x963508315e0e146,0xeafeb8a2386c30b,0x85db0b68a4b647da,0x2b91c5b452d8a74f] := by decide +kernel
theorem a63 : Q 504 [0x122e1869,0x42201230c31a1124,0x9c30755c694de611,0xc4aa4930932928ed,0x8dd0e965000245c3,0xd28440246186342,0x389c15d48571a530,0xee255249265261c8,0xec6e87534ec4e074,0x15d181c6e046831b,0x85163e24180cd81d,0xa634028a88a90249,0x250481260e635097,0xf15360b638724504,0x8a23061208940930,0x4b1a85fb8a9b05b0,0x7b7920b24901628a,0x209030c5a1062d26,0xd0a3032f92417082,0x482c1002e0a28805,0x58a28128761ab6a,0xa83c6d5546a9ebe4,0x9048308240d2f1a8,0x25841929b0a3079f] := by decide +kernel
theorem a64 : Q 512 [0x820820820820820,0x104151871e3f1073,0x470b78d723ce082d,0x5704104107020c95,0x28820b01c140828,0x1062d1c181340c05,0x2815b301f03a0ae,0x8d96832b851967f8,0x1cae157fe0e80c06,0x38180cc6805134d,0x942613357fe6f26c,0xa684cde4de4d7984,0xe57982e5e65e447c,0x84f956d494492904,0x901cc24c6a1062a6,0xc16c70d245248149,0x249149031b40acdd,0x209cc1d41d41658,0x3a825b3ff9ad4454,0x8125124a481260e6,0x3508315360b63860,0x48b8618d088048,0xc30c6847138e1a90,0xae34a61dc4aa4c24,0x932930ed8dd0ea69] := by decide +kernel
theorem a65 : Q 520 [0x20820820820820a0,0x5100a05104140a8d,0x478d478dff8ea785,0xbcd5f8d474924914,0x9249229241249149,0x140020dac1d41658,0x29b0581e096f1ac0,0x9170c34a110091,0x86a46342389c3521,0x5c687712a9249329,0x30ea4c7b1ba15753,0x4820b33c10410413,0x4180832540a20820,0xc064a810410418b5,0x705020b6be03026a,0x335524901903a0c,0x924061b0680c3603,0x236be03102c1d018,0xc1836925041a5445,0x480a4a249481260e,0x63508315360b6386,0x9248149249205240,0xad3d0209cc1d41d4,0x16583a82dd74039a,0xdc3e0b65c1b5eeda,0xcf232db49dcaec07] := by decide +kernel
theorem a66 : Q 528 [0x9170,0xc31a1100918608e3,0x42389c30755c694d,0xe611c4aa4924ca21,0xdb1ba1c69aa22a02,0x92892520498398d4,0x20c54d82d8e18208,0x20820820e064a0a2,0x82088c104181186,0x828820820e0ac35d,0x7983082088e128c9,0x4147030d061c6fa9,0x24c37052490ed88e,0xb7f495ae9020820a,0x4c1dd82cb0646096,0xc1667a0bcd6030bc,0x200a088001411816,0xee0a0880502b30f6,0xb907ae8f16f1af30,0xfd24524c37492481,0x492617a496de8104,0xe609cc1dd82cb064,0x6096d03ed274984e,0x924914124983e925,0xb3a0416a382d4705,0xa8e0b7fc191825b4,0xbb57c060f808000,0x1411816be0a08805,0x2b351f351f37fda,0x8eea7c5bcd5fcc17] := by decide +kernel
theorem a67 : Q 536 [0x4104140820821028,0x80418d478d478dff,0x8ea785bcd5f89304,0x104140820820a051,0xa05104140a96b9,0xac65c4dc8b3e35cd,0x4104106020820805,0x28820a054b5cd63,0x2e26e511f1ae6a92,0x89249280c9240f37,0xf371a8418a9b0e6,0x718b494492501920,0x258258d420c54d85,0x18c5820820820820,0x804020c78fc61c41,0xc91c2de35c498001,0x22e186342202a48c,0x35231a11c4e1a90a,0xe34a61dc4aa4924c,0xa4c3b63743a9a544,0x548125124a409307,0x31a8418a9b05b1c3] := by decide +kernel
theorem a68 : Q 544 [0x4,0x8769317d8ae9313d,0x24925d3a041d414d,0x83a82cb0595e096d,0x10e6b000245c3423,0x4a1100918618d08e,0x270d48571a1dc4aa,0x4924ca4c3a9d8dd0,0xea695115024a2512,0x2a481260e6350cb1,0x5360b638600048b9,0x446037803205044,0x1502e7c1c6a00a40,0xa041000245c30474,0xa1100918618d08e2,0x70c31c572f8dc5e6,0x11c4e24924ca4c3b,0x438dd0e34d040208,0x330f3c7f20c9,0xd1e2de437e498208,0x20a0410410502880,0x5028820a054b5cd6,0x32e26e35bf1ae6a0,0x82e1f0410417a382,0xf47041924ce5ae32,0xe48e16dc3ed27893] := by decide +kernel
theorem a69 : Q 552 [0xc,0x57497ae940530f54,0x1e8f52d9ad8fe924,0xa43b49240a4815e,0x7a0414983a83a82e,0xef07506a68a735a8,0xda2a371b7a3c6d0e,0xd28dc6d22a36914c,0x47c0fae36c8f6cba,0x4db2fab65f56cbb2,0xdb2faa49cb6c97e1,0x820820820820c08c,0x9414410410410703,0xd051041041c1586,0x82de60a20832c251,0x92830e061a0c38d8,0x52637a4920524c5f,0x40a4978e8107504e,0x60ea0b2c1d416b7a,0x27cd6c6705315c14,0xbbf40ea73d597a96,0xcd6c77492637b19d,0x24989e814a36bb74,0x83a827307505960,0xea0b99d12e6b4989,0xe90ed02902928dae,0xbd020a4c1d414d82,0xcb05c2e096d11e6b] := by decide +kernel
theorem a70 : Q 560 [0x49249206249240c4,0x92101690ec140a95,0x86adb2a0e5b652da,0xa6b13b0031fd8ef8,0x2b823a50880ab230,0x570455c694c2399c,0x307555f3e34a6f31,0xe655659665661db,0x1ba1c69aa4889922,0x9049dc3cdc3cdc20,0xd993b8733879f800,0x4bdc9170d08c6844,0x246186342389c35,0x215c694c3b895492,0x49949876c6e87534,0xa88a8125124a4812,0x60e63508315360b6,0x3860122e19044620,0xf819028220a83c60,0xe350050281040009,0x170c11d284402461,0x86342389c30755c6,0x94de611c4aa4924c,0xa4c3b637438d3524,0x98be924924925efa,0x490301b583a82cb0,0x5360ea0b5bd15e6b] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25))))) (A (A (A (s a26) (s a27)) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34))))))) (A (A (A (A (A (s a35) (s a36)) (A (s a37) (s a38))) (A (A (s a39) (s a40)) (A (s a41) (A (s a42) (s a43))))) (A (A (A (s a44) (s a45)) (A (s a46) (s a47))) (A (A (s a48) (s a49)) (A (s a50) (A (s a51) (s a52)))))) (A (A (A (A (s a53) (s a54)) (A (s a55) (s a56))) (A (A (s a57) (s a58)) (A (s a59) (A (s a60) (s a61))))) (A (A (A (s a62) (s a63)) (A (s a64) (s a65))) (A (A (s a66) (s a67)) (A (s a68) (A (s a69) (s a70))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 568 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x1,0x96592591992c92c8,0x8c9c5b2e92736406,0x483fc660f76576c9,0x2bb5daedb6bbb3ba,0xedf6bb39b2335d86,0xd965965919b23319,0x83bd9198cc1cec8c,0xd901b23365919b22,0x319b8d919b23319b,0x8d919b2236466c88,0xd901b23364663369,0xb2cb24b20df25564,0x906bb24b3e938b64,0x464cadd95daec364,0x86d91992bb5daedd,0x6bb983aedb6bbd59,0xd8cc19ec86d9646,0x6cb2cfac8cc660c7,0x64463371b2336406,0xc8cd9198cda6cb23,0x36466cfa3369b233,0x19b8d9f59f5911b3,0xeedb3248b8535ea4,0x501e05f8bae37667,0xa03c28ef52280f0,0x6c5e71a2b22e0d8a,0x3bc1b0182dc501e0,0xd80c15e2f35ba1e0,0xd8ac80d919b3e8a0,0x3646603053b23364,0x46280c06ab17901f,0xec5018a0301b4f6d,0x9924504fe04b8b85,0xf7023c511e39ecce,0x14078362e15d7836,0x2b6f06c564501e0d,0x8b8501e0d80c10e2,0x80eb607fc1b6466c,0x8cc56406cfacfac8,0x8d9f450180c86280,0xc06ab14062fa0369,0xfaafb0fb0fa6b871,0x7ec22303bbadd7ec,0x2eb55bad16eb75b6,0xc37efbeaafd69fbe,0x80c0de1bf5a7eb4f,0xdf5a623f406d3218,0xda7eb4f6d99245c,0x29af1a2819f1a280,0xf017c06057d99c2e,0x14278d179c68a03c,0x1b01813c5645c284,0xf06c06047179add0,0xf06c501e0d8ac80d,0x919b2236466c88c5,0x1b2330180fc5098,0xc86280c50180dc6,0x280c06d334d34d11,0xca133406e6f24334,0xe643b4b9a6b6cd09,0x9bc9bc90cd4590f1,0xce131184cde43602,0xfe4866a2c2623218,0xcc47c90c46d321dd,0xdf9fd80da60369b4,0xf6d99245013ec45c,0x2fbb16288f1cf667,0xa030d807f06c501,0xe15d78362b6f06c5,0x64501d6c02f8362e,0xd8a03c1b01803c5,0x1d6c00f836c8cd9,0x198ac80d9f59f591,0x1b3e8a0301aac501,0x8be80da6280c06e3] := by decide +kernel
theorem a1 : Q 8 [0x63e53198c5eb63,0xf1839ac5ff8b17b,0x8bbc5ce2dfad8b5c,0x59e3301d6c075b35,0x80c875b16380c875,0xb018afeb6330af8c,0xcd633718cc1ce337,0x1d6c662b7adeceb6,0x6fadd0eb6007add,0x6c55e031538a7c52,0xe28f79b8c50fb313,0xf89dc4df43133897,0xdc643d990c4ae43a,0x190c49fb371855c2,0x4ee3a1b8c48f4303,0xfd0f6623f11bda22,0xf00089c2a0324e18,0xd6317b507301b01b,0x191860d87de0d87,0xdb23301bc0301bc1,0xb01aaf33860d87d8,0x6c43f8360321e643,0x6c8cd919b2336467,0x837837837837b6cc,0x922e1407842e2fba,0x91447a9d99c2e140,0x783628ef52284f52,0x2b22e140783628ef,0x6c0620f14275bd9,0xe0db23301b3eb3eb,0x22367d14762fa284,0xc5f451d80d562fa0,0x3698a130190c5f40,0x6d36596496440e48,0x7fd919921f764967,0xd26164464c2caed7,0x61ef2436c8cc90da,0xec3cebb5dbad76eb,0x5db6d76eb6436c8c,0xd901b23365967d64,0x66330efb22319b8d,0x919b233199ad9f46,0x6d36466330ebb3e8,0xcda6c8cc06cfa336,0x9b3e8cda6c88c66e,0x367d19b4d9f59f59,0x11b3e873d50d871c,0x37e1b70186bc34f6,0x30cfe2c32f030c7c,0xf3c361b0c386c061,0x7f0d80d561b4580c,0x861b4580c66030d8,0xd561b0bb85bc2ce,0x321857c2ae1b818,0xcec633698cc29e33,0x6980d56036980c86,0x369b2cb24b24851,0xd9259f49c5b23324,0x27ecba49cd95db23,0x32576bb5dbad7730,0x76406bb0daedf6bb,0x39b2c8cd965919b2,0x331984dd901b21b1,0x984bd9198cc24ec8,0xcd96466c8cc66d36,0x5d19c89d919b2336,0x7d6406c8cd919b22,0x364663369b2cb24b,0x211f2422ec8cc964,0x967d2786c88c939b,0x2bb5d843c90db24a,0xed76bb75aef86bb6,0xdaef56436c8cd965,0x9659f59198cc20ec,0x88c66e36466c80d9,0x19b23319b8d96466,0xc8cc66d36466cfa3,0x369b3eb3eb22367d] := by decide +kernel
theorem a2 : Q 16 [0x360abe0324,0xe1bd08e1184406c0,0x6c06461a908e3423,0x806c8cf5203558f4,0x36d3c680c863d0db,0x4f3383603d487d86,0xc94f8d0190c3ef32,0x1b67d67d6446cfba,0x90da2f7b8dde86da,0x7b6cc922e14d7a91,0x4078aae2eb8dd99c,0x2e1407a914078362,0x80f1a2b22ec1b019,0x49c5e6b743c1b159,0x1b23367d1406c8c,0xd919b2231476280c,0x5018a03179140783,0x61bd40054f054701,0xb053f649c314dc14,0xbf6a0e6036036036,0x36c8c306c3ef06c,0x3ed919b233c0301b,0xc1b0190f00d919e0,0x180de0d80ca4f836,0x311b87d86f5cc86,0xd919b2336466c8cf,0x6f06f06f06ca3ee,0x945cd650fc5beca0,0xe4ff27b8cc9de1b2,0x73937c9aefb45bed,0x16fb267bec98e337,0xd86df61b7d8cda63,0x36986d56fb6986e8,0x6430d92fc664b70d,0x92bdf64a70dd0c53,0xe22f7d887c36330b,0xb8cc661b0d927d52,0x4b923c664870191f,0xc8ee46f233917c8a,0xf6913c961b0d8cc3,0x6030d80c88e1b21f,0x80c86e1bb4663301,0x86c06237217909c0,0x6330b78cc26e3308,0x38cc9633b4060b70,0x1821c0602f01da41,0xf20b903c80e3ff1f,0xb8fbc7ce3df1eb8f,0x3c78e3bf1db8ebc7,0x4e39f1cb8e3c70e3,0x7f1bb8a7c45e6b10,0x7877c2ce0ef06381,0x1c01fb601e1b7b24,0x8b8535e3451b3e34,0x501e1af80c6af807,0x806ce170a03c68a0,0x3c68a03c1b018d3c,0x5adb23316b780628,0x4eb7b3c1b018a7f0,0x6c064315901b2336,0x446c8cd9118a0364,0x66031a38a1314062,0xf2280c5018a03018,0xcff06c3633734d34,0x8668cbc47284cd19,0x39bc90cd3990ed3e,0x690cd2188cd099a0,0x3379219a8b21e3bc,0x27b311b8c27b3348,0x7cd0c374311b88bc,0x2623218cc47c90c4,0x6d321ddff901f243,0x9aac878f70deb43] := by decide +kernel
theorem a3 : Q 24 [0x1b6cbb3178b85,0x35ea4501e3138bae,0x37601aef0b807836,0x3558bcd6e878362,0xaec5c280f06c0644,0x714078360330f8a0,0x3ad895f06c55d80d,0x76eb5dbac501aec6,0x6bb7daedb628ec57,0x58a0314062f22b6f,0x6c368b061754c1e,0x150150176607c34c,0x1c70f6a0e6036036,0xbb0d8ccbfe037836,0x32fb80de0d80c86,0x2ec6018c1b01aaf,0x6c221b45e5de1a9,0xfb0d90ff1a03218,0x7de5d86d773075df,0xd76735deba9c1bc,0x6e0dec53d9765ef1,0x70a6bc68a5e7c68a,0x5dfc5d7d97785ade,0x14275bd9e0de0d80,0xc862aec5c280f06c,0x639f14075b163e0,0xd8a03c1b1576035d,0xb6d76db5dbed76db,0x5d8cd765cf14262b,0x6c5e456d8a031407,0x8361b459a6971cd3,0x5b65bf099a5b7379,0xd4d399a6b6db613d,0x99bcd0c368b6db6c,0x26680c36437e4866,0xa2c26db21bedb6fb,0x71b6f5e5b7c90c26,0xab0da2d160b5e150,0x5d969f0c6b18bd,0xa83980d86cb3e036,0xbb1980de0180de0d,0x80d56006d76300de,0xd844368bc1b0190,0xf2ef0d487d86c72f,0x8d0190c3ef2ec36b,0xb35aee75ebb39aef,0x5d4e0de3706f6d99,0x24501e2cb8b85f75,0x2288f53b338501e0,0xd8b8575ea456dea5,0x9ad8cc5c28ef06c0,0x64bf14275bd9e0d8,0xac80d9f59f5911b3,0xe8a03c1b14760355,0xe0d86cb1e284c064,0x3c1b0dea28ec5f45,0x98beb2cb23324b0,0xec92c8cc964967d2,0x6164464c2c8cc90d,0xb2bb6495daed76eb,0x5dbad76db5dbad90,0x1b23364660335b3e,0x8cda6c8cc6657f67,0xd0db4d9ad8cd9659,0xf59198cc96ec88c6,0x6e36466cb23367d1,0x9b4d9f5911b3e8cd,0xa6cfacfac88d9f76,0xd99245c280f15dc5,0xf752288f53b3385c,0x280f06c51dea4509,0xea456706c0628ef0,0x6c064af14275bd9e,0xd8ac80c501b2330,0x195bd9f59f5911b3,0xe8a3b17d14262fa2,0x8ec06ab1406032b3,0x8a130190c50180f5] := by decide +kernel
theorem a4 : Q 32 [0x6db32,0x48b85119cfcd7b17,0xa56e6b795becce17,0xa6bd30714bcfb51,0x4bbf8362b22e14d7,0x89be4571ef8a3671,0x7b8bbf6a280f1cdc,0x56432ec88d911b2e,0xb2231406c9cbce4e,0x71f14d6288c50338,0xa23140629c5f1c3f,0x178b01b0a838386c,0xdfe1524dee333778,0x5700c638d66e7358,0x36f800dae48a6cfc,0xd8f8d61135fe2f4,0xadcd6f2b7009186a,0x44c1f1a0e789c352,0x9ae44f1ebe345ce,0x2df073c4863c9359,0x33af24e64cadf538,0xef8dc7300001b06,0xaf649c37a11c2308,0x80d86d9186a4238d,0x8e670d487d86c99,0xf8d0190c3ef00d91,0x9e0180dea406ab0f,0xb0d9a9f1a032187d,0x86f5cc86d9f59f59,0x11b3eea73af1b9d6,0xd3e150150176697,0xc31ac23b508aec66,0x378060378360335,0x844368bc1b019a3c,0x221b4580d86d7630,0xc6a406ab08e3422,0x1b45e5de1a90fb0d,0x931f1a032187de5d,0x86d76eb5dbad76db,0x5dbaf539d78dceb3,0x43b2c92c8cc96406,0x499fd9259f49c5b2,0x2324e6caed761b01,0xaed76bb75aedd6bb,0x6daedd6cb2c80d91,0x9b2cb3eb233198ef,0xd9118cdc6c8cd964,0x66cfa3369b2eb644,0x6cbac67ab2036466,0xcfa0355b23319f0d,0x9118cdc6c8cc37ab,0x2eb67d65b6cfa0ce,0xe15000245c342317,0xa507301b01bc0301,0xbceb019ac221b45e,0x6d80ccde110da2c0,0x5d86c07867584736,0xc2389c3521f61b1d,0xbe3406430fbc486c,0x97593092db261d4e,0x871ba1db65d999c5,0x1e14078cbe0332b,0x8a6bd48baea7601a,0xef60d80c51dea406,0xab14275bd9ea455d,0x8b8501e0d8a3bc1b,0x18ebc509d6f6783,0x62aec3ce030bf8a0,0x35d8cc0664f5dbad,0x76eb5db6d76eb147,0x603558aeb14262ba,0xc07a8a3b01aac501,0x80cc8e284c064314,0x603d418fc2a02a0,0x2ecc6f86358476a1,0x101b01b5d8cc06f5,0x20355844368bc680,0xc86110da2c05d8c1,0xb01ea406ab08e342,0x21b45e5de1a90fb0,0xd8e9f1a032187de5,0xd86d76eb5dbad76d,0xb5dbaf539d78dceb] := by decide +kernel
theorem a5 : Q 40 [0xac786d9270,0xde84708c22000d80,0xd86d07ec8c35211c,0x68473386a43ec365,0x7c680c861f7806c,0x8cf00c06f5203558,0x7d86d06f8d0190c3,0xec3673cc86d9f59f,0x5911b3eea77b8dde,0x84178549198a587c,0x3055fc6b019ac22,0x547c5e413a07d02e,0x1157500563c3648b,0x8684f2e6b08e9422,0x6d7b4f8048c35211,0xc68471386a413fca,0x7e4f7c68dbc65e35,0xc4871c9849849949,0x8753a1c6e859407b,0x24927df19b24b3e9,0x30b2232616576c8c,0xc96406bb0daed76b,0xb75aee60ebb6daef,0x565919b2036436cb,0x2cfac8cc663ff644,0x63371b23365919b3,0xeb3e8ce75ec88c66,0xe367d6406c8cd9f4,0x66d364661be1b223,0x190d9198ce56ecf,0xacfac88d9f500e7f,0xf15524362961c901,0x8a1ff261019ac51d,0x845e75e4ca7f73f7,0x8a3b556649f9c914,0x93ef8cc914984f1f,0x26714764ca28ecd9,0xe7324d2e48a66731,0xb98bcd660798397b,0xcb7e5a7d49249249,0x849277921c7ee4ca,0x31714393a92487dc,0x98428e6b26126526,0x106bea4c24c24ca4,0xc3b6cc9395958bee,0xa4511ea76670a03c,0x280f06c067d71477,0xa91427a9159170a0,0x3c1b1477836031f7,0x8a13adecf06c5640,0x6280d91980cf9ecf,0xacfac88d9f451d8b,0xe8a1317d14760355,0x8a03019f1c50980c,0x86280c067307bf0a,0x80d82af9233143ff,0x8d6333584412f8bc,0x7b73d79e9c238cc3,0xc0540245cacaf427,0x8794f8474a11363d,0xa5c02461a908e342,0x389c35209ce47f1f,0x3e3461e27f1ae243,0x5e4c24c24ca4c3a9,0xd0e37438f3fb63cb,0xb249e3c5c787d8b3,0xa3e2c574e7fae39e,0xcce170a6bd307140,0x783677f3bb8a5b7d,0xa8ac8b8535e29b91,0xdc8de280f06cede7,0x671464e30713bed4,0x56434ecfacfac8cd,0x919b2eb22314d62f,0xa280c5198a037144,0x78e675f3983ab854,0x6c151c9198a117c,0x30097da9d3f5000,0x245c362ce8f8bda8,0x44d7e73009186a47,0xf1a35c4e1a9052f,0x233917f1a2ff1378,0xd71219f27164f0c9,0x3993aea7023f1bb5] := by decide +kernel
theorem a6 : Q 48 [0x91f5522,0xe90f19a41c073674,0x7fa8d1ee8ef473da,0xa92c361b1986c06a,0x30dcd9c061b01a37,0xc3768cc660346b86,0xd4603b4368cf01a8,0xc677345bdcc66331,0x992d14e4b0dda034,0x4b80d4603b40687f,0x45147545668a3ec3,0x4a22345145a28b45,0x1f51a51351f516d3,0x39a28ba516ab0dea,0x8a2e9f6945a28b35,0xf68c7a7d4588fd37,0xa7e9a69a688e5099,0xcd45fba6f303356,0x669adb34264337a7,0xc9bc90cd4584c461,0x3219bd3e4368b7e4,0x866a2c662375c68b,0x39f3fb11b8dd7184,0xd568a28a28a2d12d,0xaa8d28af4657ea82,0xd145145a28ba51a5,0x168f2d545145a28b,0xa5d68a7a5168f2cd,0x76955bae44ee90e4,0x4f536dc89d1e5aae,0x98cc66331ba0b44f,0x98e57fb3196e5663,0x3198df6639598e57,0xfb31f4e57fb31f2e,0xcac3689795fecc7d,0x3fdd53e5663e98cd,0xd95fedd71feea6aa,0xacc60355f243e486,0x43a69a69f611dd23,0xbd67afad2b3447d3,0x4d2eba47748ed57c,0xb443d28b09d23bf4,0x7748ed574a2c261b,0x43f8efd55fad3e59,0xce9458cfd0990c86,0x132180da628ff3b0,0x19270de9e7cd611c,0x23089b7ce601a1c6,0x1a908e342203610e,0xf8064a1bf00c219f,0x5203558e1a17f878,0xd2efea0e61b39e67,0xd4828f927c83f8d,0x18f8a3c6b990e7b3,0xeb3eb22367dd4ef7,0x1bbd01b0ab2a8cd0,0xae15ca80d09e15ca,0x80cd61155679501a,0x11c22aacc51fe760,0x203cfcf82b8d611d,0xa8440559182ba908,0xaab3c694cb8e11cc,0xe1a90eaa417c694d,0xe61dccaac9ad99d7,0xb273675d4e571b95] := by decide +kernel
theorem a7 : Q 56 [0x9a09a0,0x88c194134264304f,0x6696f00c1361bcea,0xa26acc104134d04,0x104d04f71d061a0a,0x208208209a09ee03,0xd05104104d04f70,0x249e1a0a209a0ca6,0xd4e032544e60a30c,0x60cb250690528e09,0xa09a0ca0ca132182,0x1394b71d06592ba9,0x3f04766acc104104,0x194460ca084e3a0c,0x9411d820820825b0,0x662f018937075041,0x6506584a41e4a0c,0x20ca0cb2d4e02c19,0x282ce60c30160cb2,0x506104d04d04d04d,0x4460cb86609b0de,0x7504134104104134,0x272478e830d05135,0x1608208209a09ee0,0x30d05104104d04f7,0x23fe1a0a209a0ca,0x6a2fe032544e60a3,0xc60cb250698fb92,0x3b23b1d80b74b78d,0x743a1bd64b2490b7,0x262e2c1cc35d2184,0x97cd648ec745c8f7,0x1cc35d2187608e3b,0x1d76a6207608c3aa,0x9ce08c544fc7472a,0xfee08dd718745447,0x875d71c1184d5609,0xa09a09a09a088c19,0x4134264304f6696e,0x1bcea0a26acc1041,0x410413413de35d8,0x6828820820826827,0xb821a0a208209a09,0xee0477c341441341,0x94da9c264a89cc14,0x618f16f6a0d32232,0x49394646f0c60372,0x1a8c91e492730c62,0xe61a3986c939863,0x191ce39868e61b39,0x8ef353103b4a2be1,0xa1d82312b8ec34c6,0x5b0ec0987604cd35,0xe669adb49b84c866,0xa4bcde75356669ad,0xb3427b337a7cd0cd,0x9b6c266f21b46ff,0x2433516136dd2fc8,0x74bf7db6df6e3351,0x7cfedb66a2fa7c90,0xc26ab001a0d01b09,0x27649c1b05bc36a1,0xd0683406c06d9183,0x61f7860d87db2236,0x447836132187d88d,0xc7836eb8c3ecd45e,0x1b233c1b0196c3e,0xc3754fd3b01e0d80,0xed0fb0da31f06d91,0x986ea6cb2c8cdd67,0x30fbc1bc1bc1bc1b] := by decide +kernel
theorem a8 : Q 64 [0x34d799a6b6d3ee,0x13353de6f3a9ab33,0x796690db6684f666,0xf3433426db099bc8,0x6d33e6a2c86136d9,0xdf6db7db8cd45f2,0xdbe4861355f24309,0xaac00683406c279d,0x9270c36a1d068340,0x6c06d918618361f6,0xc88d911e09811e0d,0x80f5c03646780603,0x7a7603ac3e6436cb,0x2c8cc3ef6c1bc1bc,0x1bc1b9dd0d3beaa7,0x5d969cf9db8cd38e,0x34dfa6dd35e9a7b,0x552586c861b218cc,0x36030d80c36034cf,0x86ed19b8c66e301e,0xcc36e301ea83018c,0xd32e33198cc961bb,0x4060301a63c07680,0xf501a59eb0e95f34,0xd34866debc47284c,0xd74de6066accd219,0xa436d9a13219bc9b,0xc90cd4584f662371,0x84f66690f9a186d3,0x2e3311bae33517c8,0x8f92184d56038184,0xd5669a69a2394266,0xba6f24334e669a23,0x34266f26f2433516,0x131184c86690f90d,0xa63cd4590c262321,0xba23e486236990f1,0xffcfec47c90c0698,0x7db00f5ed9245c2e,0x175ca8bce3700f00,0xd9c2e170a03c1b17,0x9c68b5b64662d6f0,0xc51dd6e98f80783,0x6034bf8ac80d9659,0x19e0d8bcb2231451,0x406280c5e45118a0,0x31daae9a6955d33b,0x7f611dd23bd67afa,0xd2b34bbd34aae955,0xfb48ee91daaf9696,0xfa51603a4774c7f5,0xa63ba63d2ab0990f,0x6613d986e869674a,0xf8efd5588dc7cb39,0xd28b19fa132190d2,0xae3b5584c0609a68,0x20820826827b8fb0,0x61a0a208208209a0,0x9ee030d05104d04d,0x4260ca09a132182,0x7b3702f39094f86f,0x3a8289a8b04104d0,0x4f70247e1a0a209a,0x88cda9c0608d139,0x828c318223823069] := by decide +kernel
theorem a9 : Q 72 [0x235447288e511c,0xaea89ddd6539b6db,0x62395b6db7d86df6,0x436da2c46231188c,0x61b50fba4311b4c,0x462371ba2375c623,0x6980d57fb1188da6,0xe301aad5609a6826,0x826820820c7d830d,0x5104d04d0410418,0xc34144134d21826,0x9aa1704260ca084c,0x13672141f0de7505,0x13516084c1118213,0x4d9c84ef8209b01,0x82305180c341a76a,0xd209a09a088c194,0x109826e01826c379,0xd4104134d2182082,0xc741868289a8b04,0xd04d04104180c341,0x44109832821304d9,0xc84f38209b019282,0x8c061a0d3b506906,0x87e09a0ca690c109,0xcb38704260cb1d06,0x592baa0704766acc,0x10419410983288c1,0x63a0c9411d83283,0x4a704104180c4fb8,0x23b0650650650658,0xb2538e0832c0583,0x2506180c941849d4,0x184134134134d218,0x269b52704460cb86,0x609b0de53fe0a26a,0xcc104d04d04d0410,0x4d363a0c34144134,0x134104106030d051,0x4260ca084c13672,0x137e0826c064a0a3,0x186834ed41a63ee,0x47602ddbdc8ec8ee,0x35d0e86f592c7652,0x9e490583986ba430,0x9ef92c763b1d8e8a,0xcbc9b71cab4386ba,0x4391d103b0461d82,0x3160e608c3b0462e,0xa2a5dc3bc90e08c2,0x6ab04d04d04d3486,0x9a6cedc11183282,0x1304d86f3a8289ab,0x304104d04d041041,0xc6bb0d05104d04d0,0x41041821a0a2084c,0x194109826ce426bc,0x104d84c941466868,0x34ed41a649ca3237,0x9cc9200dc86a3247,0x9cce649041cc3473,0xd80b8ec05ce44ef,0x269e1bccede4e440,0xec347304620e604c,0x730262eb02639813] := by decide +kernel
theorem a10 : Q 80 [0x245c,0x329dc65429bc0246,0x5461950e924e0ee2,0x55271272a4e2aa97,0xf2aa92d8603b4068,0x319e8c068970182d,0xc06a4f4514518477,0x4a32a28a30a34a26,0xa34c34a26baa67a6,0x159cb09aa92d8643,0xb4868371da43aa78,0x2bcd68a28a308ee9,0x46545147d46959a2,0x6a34c34a26baa5fa,0x6159e309b0d15d86,0x43a2b90d06e3a2b9,0xea60a7359a69a68,0x8e5099aa57379d4d,0x599a6b6cd0990cde,0x4de4866a2c262309,0x9bd3e436a4fe4874,0x35239a8b0988c863,0x311bae3459ccd45f,0x2036990f921fec06,0xe355af5250a50a50,0x82147e924a948c2b,0x3481492a522960a3,0x750a8528414a9508,0x32e57211daf5d446,0xcb11a6c47a88cb60,0x9f35a45229148a85,0xed2492481952492,0x40c4920628bd2441,0x40a34e66a4cdd4d6,0x5ca9b34b6097c5a0,0x82432a92237a8651,0xfa00a8a408500838,0xe7927b5c83253794,0x4f8b7811e00048b9,0x46e145f86001232a,0x1dc30249ca8772a0,0x9c49c712a924e555,0x25b0c07680d0633b,0x406a1f01a8c06087] := by decide +kernel
theorem a11 : Q 88 [0x10ee6,0xdea9f48a450ed0ee,0x959a1da4921da481,0x95249240c6d24811,0x550e90ec109a054b,0xaca9394beb2b2e5d,0x652d845e75e92490,0xed2045497a924816,0x528524812714a14a,0x106524142361d15e,0x8ae234188e8ae23a,0x2b88cb6339d7a150,0xb097521d8a4c2928,0x4c285141510a2a14,0x580927325271d7d4,0x94193a93a925b278,0x6a9492452a5d7a92,0x525ea54a5e82cfa,0x9150a4902ca9fd42,0xa154a841359c52f4,0x111a051cd26dbddb,0x6e8cedbd5b7236d9,0x6c21f26744c2292a,0x36ca659271491649,0x8532a14cb3ea6450,0x532ca6590ccb5d26,0xbbd577aaee54ebbd,0x577aaecb6bbe1924,0x92292a8f1550e4e2,0x2922922b2cb2a7f1,0x5d24565965925d27,0x1271249249549c49,0x271271c492496c3b,0x6d19ca9c6768ced1,0x9a8c66107d89c0e8,0x34ba038dc08194ef,0x1c6e074b890603a,0x55a6c6c86ed88ac3,0x1751506ce8c544f8,0xa6b175154ae9148a,0x4522a143b54a4462,0x9149149254a12a49,0x248149240c537a48,0x8281069ccd499ba9,0xa839536696c17e6b] := by decide +kernel
theorem a12 : Q 96 [0xca5c1041098208,0x4e02130410410418,0xb0604c160820820,0xc060208228aabf80,0x84c506023b05a6c1,0x673d7505b2c165b0,0xa39ac17230410410,0x4104260820830140,0x828114140aabc180,0x82a1ce24e4ce20e2,0x6e16c9c5c39a4522,0x9148a850ed529106,0x548a49285240ca92,0x4920524903156e92,0x208a0a34e669ccdd,0x4d65ca9b34b613f3,0x5820ca0820828104,0x1065041065041041,0x80a0590502882190,0x5449c39c99c65c4d,0xc2daee60f0e64924,0x8a48aabf24524527,0x11556ecb24e22b2c,0xb2c92ab2e924e249,0x24938938e24e2492,0xa93892d864b258cd,0x633d18cd463309b,0x8cc968a28a308ee9,0x465557a28c28d288,0x8d1861a5155d533d,0x30ace5c4d84e6932,0x1da4365b8d36432d,0x84bcd6924aa74914,0xa1497a9915249249,0x225225248107506d,0x60ea0ca9c1d41d41,0x2db33af48a4914a1,0x4910642924522924,0xa48a4524818a8f5,0xa8552910658ea54,0x828146dacdd4d659,0xba88d36696c23e6b] := by decide +kernel
theorem a13 : Q 104 [0x111820,0x832820ca08328465,0x41041056be0e061,0xa0a32acc10410705,0x8bc34146559920c9,0x4187030d0619566e,0xc85e07037696ec0d,0xda9869ec6ec0d229,0x148a4542876a948a,0x4928524119524922,0x8189240c5878a282,0xd399b37f36066d2,0xe5819b530cfe2d22,0x924b7f4a94b77481,0x497a91457abd057a,0x92a542902cac1d95,0x73a5ed2b350826b3,0x882a072176dcffdb,0x742f6dc0db7036dd,0x4c30f634514515b7,0xad9e94566b5f4514,0x567ea26a2b3a7da5,0x135d57fab7fd3558,0x1c85c870321d2e07,0x321cbbc2ff63922,0x3118ec5ab9228824,0x46231d8eb303b042,0x6126114c842a4e21,0x58e8e5527124081c,0x85c37030dad3c369,0x9719c0c37530d85d,0xd68e0b59facdd65e,0xb275563eb17587ba,0xeac1dd555feeaaee,0x38aaee2ad7c55562,0x721789c4d5ef4b89,0xc4d16f730b7859c9,0x249149155de48a48,0xa4ca2a24b2cab9c5,0x655becb2cb26b289,0x24e24924938e2ad7,0x24d251c5664c3892,0x4c249a4c30390bc0,0xe0633a58ce0633a9,0x8cec633567820820,0xca0820ab1c164106,0x4a81441041041408,0x20820a0510490502,0x8828105439cb5cdd,0xc65c4dc2db26b873] := by decide +kernel
theorem a14 : Q 112 [0x124,0x92fdd2a52fbd2f41,0x497a922bd4882bd4,0x952bd4816578ecae,0xdd28695e826af416,0x4e6936deedb74676,0xdeadbd5b72ef0f39,0xac92491495f38abd,0xf271157ae48a48ac,0xb2caf3c5749c4575,0x95e3b2cb24e24e24,0xe24e24924e38aebc,0x9c49c55271271249,0x25b0edb4668319da,0x33b4677319877c92,0x491491577e48a48a,0x4ca2a24b24e22b2b,0xb765965935944927,0x1249249c715d7926,0x928e2b3249c49261,0xc4994987159924c2,0x49a4c27361eba8cd,0x633d18cea633358,0xcd74e914525ea481,0x11a4922922814914,0x8aa50ed529104d8b,0x9f492062d1c940a3,0x66fe6c0cd819b4b1,0x1c0cda9873ec6914,0x8a850ed52910aa45,0x248a2a149032a492,0x48a052490316ae2a,0x51a7334e66c0cdb,0xd7cb0336a61c7b1a,0xf5250a1dc2b874a1,0x542925bfa54a452,0xdbd0292855291481,0x2565e4a8552a1065,0x25d0508e42f03818,0x8e96238188e0623a,0x986fec6876b975c7,0xa45228762aa87692,0x48770ae1d2065492,0x496ce81492408ab2,0x7155de8152c0e59b,0xfc0e072d2e581cb5,0x30dbd8d229148a45,0x428763148a48a4a1,0x4914419524924502,0x9248560c58f8a814,0x3b34e66e23cd819b,0x4b96066a2fc35f63] := by decide +kernel
theorem a15 : Q 120 [0x248c9f8c97,0x909144123b1d9098,0x2084e24e24921d54,0x12e92487412d861b,0xb436c8f0db0dc676,0x86d461b1bbb21d56,0x3fa0d8ef7b19b1bc,0x6c6762fb15d89f6,0xb11c961b4186e83e,0x330d80c36030d80d,0x87e1bb4668319ce1,0xc06830db0dc06335,0x7b8cc6633258ced0,0x180c06c2f01da034,0xb3b09d2be9148a45,0x22a143b54a441952,0x29229285245032a4,0x9248149240c60fa4,0x88281469ccd399ba,0x9acb9536696c42e6,0xb000245c32a183f8,0x48c32a1dc09270,0xca8749c55249db2b,0x952592c064b01ca9,0xc67a301a8c064b01,0x883d7a928521dc2c,0x74a10542924522a,0x1497ee8149148a50,0xa4092be750a86159,0xaa5420ca4ba9420a,0x841423b5eba88d96,0x23d4469b11cc5c40,0xe6b43b9b7b05d229,0x143b15543b49243b,0x49032a4924814924,0x8abdf4876084d02,0xa5d6549ca5f59597,0x2eb296c3fe6b4c0f,0x48a450ed0ee159a1,0xda1dd28760ca8769,0x248770b01d240ca9,0x2492fbd029248115,0x7ae2aefd02a5d659,0xcbebacacb97596a6,0x1f735aa524914bff,0x5ea481497a9234a5,0xe82bd48a85248165,0x79ea15ec2b354a84,0x1359c52f4111a051,0xcd26dbddb6e8cedb,0xd5b7236d96c3de6b] := by decide +kernel
theorem a16 : Q 128 [0x2359,0xe02e4905c2091d8e,0x8563a158ec8cbaa8,0x820a288057451402,0x5b0c37686ed0da0e,0xdb436a30d8edc001,0x96afe54654355d56,0xa7e002ac80eab82a,0xcb3951950ee6578e,0xaabff2ace2ab51d9,0x672bb2b9525b0c07,0x680d076da035180d,0xa7e031d7c69bc05c,0x80b9196978824763,0xace31d0ac763b198,0x1d542b196440cbac,0xb2012d861bb43768,0x6d076da1b9b386c7,0x4e000cb49f0cd1f1,0x950d170156460a87,0x55659c332ab2ce55,0x9c76cae5496c301d,0xa0341dba301a8c06,0x44701b43e341c16c,0xff80b9017232cf71,0x48ec759771677c7,0x43aab39e3b1d8cc0,0xac0eaacb22065d65,0x90096c30dda1bb43,0x683b6d0da8c3643f,0x24924524566f9388,0xacd7245245659271,0x149559759659649c,0x71249249c4927125,0x527127125d24925b,0xc964b19a0c67a31,0x992c66a3198e3c92,0x496678acc7245271,0x14914915965f8aeb,0x2c922b2cb2c92a93,0x8938e24924938938,0x924924b61db68ced,0x19ce1c6768cd4633,0x1c3800122e1950cb,0x7c00246546543b81,0x248755c4ab952715,0x595e493b2b95ca92,0xd8603b4068319e8c,0x68d701b29c0637f] := by decide +kernel
theorem a17 : Q 136 [0xe,0x6772fe058aee6638,0xaae5ef8aae5438ae,0x5715c9f85723e22e,0x15bff9b5ed8f1735,0x7da5ed2767b8acdf,0x145145157ae2aafc,0x5145b6d2592edb58,0xde83b6d483a8c90e,0x3f700024500b31e0,0x1232a32a1d55c7f,0x8124e1950ee255ca,0x938aae37249db2b9,0x5b58603b40683b6d,0x1cd9c07680c7df1,0xc5f017318c97171c,0xbdf0e27c5c3f145f,0x202e385e0b802cc6,0x1bef24160820a288,0x558f8a2804b2592,0xc976dac6741db6a3,0xfd4647f1f3870780,0x1c0e48adffc1bee1,0xb8edbf00918668f8,0xca875bdede7249c3,0x12b17249271271ca,0x77d95d8dac3b6d62,0xfa0edb51eea323b9,0x1bedb6377e02e3b1,0xbae2e3950e158a2f,0x92373e0b840dc76d,0xfc82c104145100ab,0xf14500964b2592e,0xdb58ae83b6d477a8,0xc8ce45f9248ec6db,0xb2daf1048ebacc11,0xd11d659102ace215,0x8e8563a197596402,0x5b0c37686d061b6d,0x3dba30da8c363cf8,0xd9f05b65e02e405c,0x8cb63c41197716c3,0xc743aab5fe3b1d75,0x98158158cb22065d,0x6590096c30dda1bb,0x43741fb6d0da8c36,0x3c76bb9248a4e229,0x2a8ad6f245245659,0x65d559659649c492,0x55271249249c49c4,0x9255271255271249,0x2592c964b19ca9c6,0x768ced19a8c663bf] := by decide +kernel
theorem a18 : Q 144 [0x2,0x45c30ca87ab8048c,0x30ca8749270c4aa4,0x9395271db2b9525b,0xc07680d0633b406,0xa301949c076801e9,0xe1e8e0361e7ec938,0x61b507301b01b01b,0x1b6461860d87db2,0x336467806037806c,0x8cf00c06f06c061f,0x61bd7321b6596466,0xc8cf6c1bc1bc1b0d,0xd0de6ea86d06f2fb,0xd8cde4e0378fbc5d,0xe1ef07d5dfe730da,0xc3741f1986c061b,0x186c06430da2c06,0x8319ce1c06830dbb,0xdc06ab4186ddde1b,0xd5060319ad3c6633,0x19b8c66d30180c06,0x4301b4c06ab55c75,0x7f31d4f091440e0f,0x9235de0824763b9c,0x2a2bb7c2b1dae158,0xecf2491012b47249,0x2d937db6da4b643,0xa0edb523ea324f90,0x7e3b016482f1763c,0x5805aaebf80b00b,0x55d6f0171d5fcc8e,0x6f72b880b1240593,0x405880b24910120,0xb249015b496c356d,0x55076daaa8d520bc,0x753c8e7f73b922b9,0x3c470b88dcf923b1,0xd74fba5c98208492,0x2138938856621d1f,0x1d04acfc9240b587,0x6dac7f41db6db6a4,0x5d46497207c743c0,0x58b8e663856325e4,0x8e7f73b8b840e079,0x20b0410514402acd,0xc51402592c964bb6,0xd63bdeedb521ea32,0x47901c97379228ae,0x47c49149159649c4,0x525565d659659249,0xc49c497492492712,0x49c49549c49c4974,0x92496c3b6d19a0c6,0x768ced19a8c663ff] := by decide +kernel
theorem a19 : Q 152 [0x40,0x9400fb7244008200,0x103a08208389c061,0x9581d049200cc3da,0xe78be4dbb3a3c5bc,0x537dac923aa2323b,0x2375c91449215240,0xa4885500a24101cc,0x24c6a1e1e135e4e8,0xc16c14be4923b1f5,0xe48a2092224c1042,0x49102a4e2158e856,0x3a0974924039b0c3,0x7a86d061b7d38cf4,0x61b5186c99f1f3f0,0x17202e465f2e2091,0x175671d6718e8563,0xa1d563b11763302b,0x2b196440cbacb20,0x12d861bb437686e8,0x3f6da1b2d86c98e0,0x48b950f8fc3000,0x91950ee18124c386,0x255249ca8772a1dd,0x896c30192c068319,0xe8c064b01a8c064b,0xf24927115f0e48a4,0xe229229229388aeb,0x2c922b2cb2c930ba,0xb327125527127154,0x9c49c61249249271,0x27124924e693b6d1,0x9da339c38ced1996,0xc664b7000245c32a,0x1eff80048c32a1dc,0x92708712ae549c5,0x57bb924ed95ca9cd,0x8603d4068319e8c0,0x65b01bdbc064af92,0x3b1ecf2122882476,0x3b213041222eace3,0xa15271063563a492,0x1da6025d2490e825,0xb0c37686debe1b77,0xb8ced0dd53c364a7] := by decide +kernel
theorem a20 : Q 160 [0x245248a29429220,0xc852291456692490,0x2922914566a150aa,0x5220cb1d49211fae,0x9220a051b6b37537,0x53596234d9a5b2a7,0x9ae42451248640a4,0x885500a24101cc24,0xc6a1e8e139e4e8c1,0x6c143d229150a1da,0xa522924524909524,0x9240c49206375d24,0x41141069ccd499ba,0x9b3b79536696ca8f,0x8b9244491441248e,0xc75d7e7930410924,0x40a9388563a158e8,0x25d24902d6186ed0,0xda0c3768ced0da8c,0x3650791445444914,0x481d8a22a4094892,0x40512080e60e6350,0xf2f09e725360b609,0xff1f8f0171175671,0xbae2e39f0e158f67,0x1e356375e488befe,0xb840fb7920b0410,0x514402ad5c514025,0x92c964bd7579fdef,0x54da49cb653f27bd,0x33e288a14762c770,0xaf8702815130a170,0xa49290af97150ed2,0x428a28b851452752,0x4e7aea4bc9c94e39,0x3a925b249df2288a,0x88c8ec8f67245831,0x9144549204a44920,0x289040730931a878,0xf84df93a305b04e7] := by decide +kernel
theorem a21 : Q 168 [0x69a69a2394266ba,0x6f3a9ab334d119a1,0x3379379219a8b098,0x8c266f4c87c86ded,0xfc90e86131190dd1,0x1bae3459ccd45f22,0x3e487fb01ea1355a,0x4522a143b0aa4524,0x9248195249240a49,0x2063d9d244140a34,0xe66a4cdd4da93ca9,0xb34b655f359a69a6,0x88e5099ae9bcea6a,0xccd3446684cde4de,0x4866a2c26230990f,0x666f21b7af9a8b21,0x84c46437446eb8cd,0x45f3fb1184d56437,0x5c61355ec4e0741a,0x5c0e37023418dc48,0x3019b0321bb2a2da,0xc5d4565b29b14b62,0x9ac5d457f7a45229,0x148a850ed52910aa,0x45248a49212a4924,0x8149240c7aba4882,0x81469ccd399ba9ac,0xb9536696caae6b34,0xd34d11ca1335fde6,0xf3a9ab334d119a13,0x34066f2433516131,0x184cde43743b7921,0xd0c84e131190c662,0x375c66a2f901f243,0x9aac07aaae45115,0x204a451191fcf23b,0x23f7c0a208924091,0x208126350730f370,0x9df65360b60a3f24,0x8648fbf2644a48ec,0x892523b23a492208,0x91208186350f4f1,0xa84ebb3a305b0517] := by decide +kernel
theorem a22 : Q 176 [0x228a28,0xc23ba51951451851,0xa51351a61a5135d6,0x73d30ace584d54e6,0x9321ea4365b8d364,0x32d97dcd69148a45,0x22a143b54a441952,0x29245285240ca924,0x9205249031f1e922,0xa051a7334e66ea6,0xb2e54d9a5b2cb9ae,0x4922311245104922,0x311260824463aea9,0x9c138880c71d2612,0x6114c8412a933b24,0x39b0c37a86d061b,0x8038cf461b2d86cb,0x1ea6de9154a1d8aa,0xa1da4921da481952,0x49240a4920457c3a,0x43b04268152eb29c,0xe52facb38797594b,0x658735800122e186,0x942201230c31a112,0x49c30755c6845559,0xe255249849949876,0xc6e84e69301ccc06,0xcb19a6c065b019ac,0x6fff48a45229150,0xa1daa5223148a48a,0x45249140ca924920,0x5249031efe9220a0,0x51a7334e66ea6b2e,0x54d9a5b2bb9ad145,0x14611dd28ca8a28c,0x28d289a8d30d289a,0xebdde985678c26c3,0x76f4990eede4365b,0x8d36432d95bcd600,0x48ba108e180048d,0x48470c313a90eaaa,0x67c15c630a930930,0xe255249d4e871ef1,0xcd8603d4068319e8,0xc06ff70196c06567] := by decide +kernel
theorem a23 : Q 184 [0x1a69a6b6e06e1,0x33605e6f3a9ab334,0xd21b6db6133487c8,0x6d1643e487436db6,0xc26680c36d0fe487,0x438139a8b09b6c86,0xfb6dbedc66a2f96d,0xf24309aac064355a,0x45228a4522a143b5,0x4a44196543d22914,0x5669148a850ed529,0x1065900f49248249,0x206341d244140a34,0xe669ccdd4d65ca9b,0x34b661735a28c8dd,0x14611dd28cb01f45,0x1f51a51551a61a51,0x35d67fd30ace584d,0x84e69321ea4365ea,0x9b2196cc1e6b4a14,0x9249285250a48a50,0xa4924520524ca652,0x602930750750596,0xa6c1d412daee60e,0x9405d24524920636,0x90ed24814921da48,0x7692059ee8107504,0xe60ea0ea0b2c1d41,0x2d981e60e0832820,0x820820c008208328,0x20832820ac0a0510,0xa05104140a96b9a,0xcd632e26e16f4c1e,0x6b2403d24644528a,0x36a4950f52052246,0x448c10480e612635,0x1a841cb5d360b638,0x68a28a308ee94654,0x5146146944468d30,0xd289aeb3be985672,0xe26c2734990f521b,0x2dc69b2196cbfe6b] := by decide +kernel
theorem a24 : Q 192 [0x3,0x4d34d6dc19c26433,0x60be6f3ac8df5356,0x669a436d9a1337a6,0x43e4d21f243a184d,0xb6133790db4ff921,0x9a8b09b6e5de4397,0x7bedb6fb71a2ce66,0xa2f9fdb6f921fec0,0x7a84d569228a4a14,0x90ac195245228acd,0x229154a1daa52209,0xb20ae9249140a492,0x634dd244140a367,0x2e69ccdd4d65ca9b,0x3662e63f35a504f4,0x9149248149248149,0x205240b4bd020ea0,0x9cc1d41d416583a8,0x331731b9ac106504,0x104104140820820e,0x4186a051041c0a0,0x5100a05104140a96,0xb9acd632e26e4c5f,0x1ae6a08329704104,0x107020c35023b041,0x82382810502d2705,0x23b060281535873,0x9bb8cb92385b3179,0xae40df6823e0741a,0x7fb2d0654668fe0,0x72b81d2e80c06038,0x190dd9515862ea2a,0xf5d18a5b14d62ea,0x2c0bd229148a4542,0x876a948855229149,0x2f5248881fa49149,0x244188a49031a2e9,0x220a051a7334e66e,0xa6a0f54d9a5b3139,0xad14514611dd28ca,0x8a28c23ba5135d86,0x1a5155d533d30ace,0x584df496c321da43,0x41b8ed2196cc3e6b] := by decide +kernel
theorem a25 : Q 200 [0x4a6de92292492,0x492052481894409c,0xc14983a83a828305,0x36096c62c1041041,0x410703250510410,0x4460820c08c34144,0x1041070561a0c223,0x98782088e128c941,0x87030d06139b0df7,0xbb7da0df7a37d96c,0x66b7dc2bd2853a4,0x92a5254a43b05249,0x250970524926afa4,0xbef490ec1041141d,0x413983bb05960c8c,0x12d830673339ad22,0x9148a454287691a5,0x6691109f48a45229,0x148af5425d234a44,0x183fa45245249105,0x229240c6aba48828,0x1469ccd399ba9acb,0xd536696ccbe6b451,0x451f611f4acd1843,0xa28a2b3f51a51599,0xa8ace9f6944d75a9,0xf4fab311fa6fb287,0x94390e50e4399fca,0x1e7ce432d995e53e,0x8208208208307f4,0x8208208281a4107,0x281a41056be0820,0xca0ac0c356c0c350,0x307796b9ac65c4dc,0x2dc82f8a6b9aa28a,0x28c23ba51951451f,0x51a51351a61a5135,0xd6a3d30acc4709b0,0xc0e42e438190e96e,0x38190cb664fb1800,0x122e842386001235,0x211c318c627521dc,0x318c2a4c24c38954,0x9272b4acf438d371,0xcd2603d406cb19a6,0xc0706f0196c06647] := by decide +kernel
theorem a26 : Q 208 [0x4,0xa6de922924902924,0x9029242a4902f974,0x83a827307507506,0x94e0c8c12d9a5cd6,0x832820820820a04,0x104107020c350288,0x20838140a20140a2,0x828152d7359aca5,0x3c4dc2de35cd4000,0x9170c31a11009186,0x8e342389c30755c,0x6845559e255249c6,0x930ed8dd09cd8603,0xdd80d06339180cb6,0x33580e17e942925,0x8292052490ed2a5,0x29b7a40c6d26bba0,0x5206360a4c199827,0x305960c8c1d412d9,0xa1cd6a6de9148a1d,0xa1dc2b343b54a1d8,0x32a1da85248770cc,0x3d243b0654924902,0x9248115ade90ec10,0x9a054baca73d7595,0x972eb296ccfe6b4a,0x149250a4a9487692,0x49029242a0520450,0x4e60a4c19982cb06,0x460ea096c9c5c6c9,0x24525114764e2292,0x292292cb3eb2892c,0xb2cb33b649449c49,0x2492492712718566,0x4c24d24c24938933,0xbc4924939a4f5d46,0x72a719ea33d4665b,0x19f0d245249154a0,0x6549148a4522a143,0xb54a4419642dd248,0xa48149240c6b3a48,0x828146a4cd399ba9,0xacb9536696ccee6b] := by decide +kernel
theorem a27 : Q 216 [0x49148a45249210,0xd74922a149220c45,0x229154a1daa52209,0xb201e9240c6efa48,0x828146a4cd9fb9a7,0x3350743f919a5b3a,0xb9ac020020e04000,0x107020c060873830,0x371c1821be011411,0x41008c73d45fdae4,0x1929bc5bd8bdaa49,0x249249249249240c,0x85a490321692208a,0x83723e6d17cdd4d,0xc83ca9b372df8e2c,0x186b820832820ca0,0x832820820820e101,0x9410410706dfc065,0x41960301c0c05d6,0x1d17e8beea0ddd1b,0xa5b3a3e2dd49a452,0x29148a850ed52910,0xaa45229229429244,0x195248a490292481,0x8faf49105028d399,0xa7337535972a6cd2,0xd9abcd7244623212,0x28824462323a4c10,0x732231d754ce4c24,0xc2299082441cc741,0x2e92480736186f50,0xdc33c368319e8c36,0x5b0d9a9cd34d3447,0x284cd74de7535666,0x9a432188cd099bc9,0xbc90d16131184cde,0x436fa7e487430988,0xc86e88dd719a8be5,0xb7c90c26ab01ea13,0x55a48a29229240ca,0x9229145669148aa5,0xed529104d90c749,0x248149240c7cfa48,0x828146a4cd399ba9,0xacb9536696cd3e6b] := by decide +kernel
theorem a28 : Q 224 [0x88c1041941065,0xc25041041041c0c0,0x65041041c1f6f0d0,0x65041960301c0c05,0xdb5d4bea5eededd4,0xdba5b3cb9adda138,0x3107041065041960,0x32820820820c11c1,0x80ca082082492dff,0x80ca0832c0583250,0x5824830176d7787b,0xc3bacb77574b678f,0x933bb397061fe082,0xca0832e06504104,0x1041c0c051956608,0x2083837de032820c,0xb0180e061ec17650,0xf287943bb33f767c,0xee96cf0f29f75260,0x8328208223041041,0x80820820ca0820c3,0xdc1c0820820820e0,0x4186805028820a05,0x4b5cd66b1971370b,0x78d73504460820ca,0x832820ca2172820,0x832820c3bc1c0820,0x820e0def86828cab,0x3041960325061c0c,0x34185db5ebabacb7,0x536ece9cefe6b775,0x4646e8a28c23ba51,0x59cb0e745185668d,0x2b345546986944d7,0x5bcf4c2b3961361a,0x3bdac87a90d97aa6,0xc873a73bb9ac1118,0x20832820ca083288,0x5ca0820820838186,0x828cab3041041c1d,0x1e0832c064a0c381,0x86830bb6bd757596,0xea6dd2d9dbcd6eea,0x8a28a308ee946586,0xfa28c28d28aa8c30,0xd28aaea99e985672,0xc26c24bb590f521b,0x2dc69b2196cece6b] := by decide +kernel
theorem a29 : Q 232 [0x114514611d,0xd28d59e545146146,0x959a26a34c34a26b,0xae3fa6159cb09b0e,0x5ded643d486cbd53,0x64398b9f5cd68a28,0xa308ee9465451461,0x46959a26a34c34a2,0x6bae37a6159cb09b,0xeb6b21ea4365b8d,0x364398b9f3cd6000,0x48ba108e18160024,0x6a42386189d48770,0xc630a930930e2552,0x49d4e871b8e6c301,0xea03418cd360389b,0x80cb6033e3a48a29,0x148a2b349248a061,0xfe9245429244148a,0x4522a943b54a4413,0x644bd24818e2f491,0x5028d499b3f734e,0x66d19f5919a5b3df,0x9ac0009150440190,0x3a540a81c4e0a088,0x5205639e49ed720,0xc9d1e2de35e89380,0x122e1823a508804,0x8c30c6847138618e,0x2e1fc6847159e271,0x249265261da1c6e8,0x4e6c3d7519a0c67a,0x31996c666b19c47c,0x1041041070301444,0x60832820ca0832c1,0x8c45e028cab30410,0x41c1c1f011182088,0xe0301c0c075d5f76,0xb7db2df69b7d96cf,0x3e6b7da4c1041065,0x410621e0e041041,0x414010410502880,0x5028820a054d65ae,0x6b1971370b78d735] := by decide +kernel
theorem a30 : Q 240 [0x245c30474a1100,0x918618d08e270c1d,0x571a115567895492,0x49949876c6e84e76,0xb01ea03658cd3603,0x2d80cd6038c7a494,0x2928c3a8bfa4bd49,0x44fd24924924e6f4,0x920603a836b07505,0x960a6c1d412da03c,0xd724911889228827,0x72488c4498209118,0xe824411d26126114,0xc8412a926324039b,0xc37a86d061bce78,0xcf461b2d86f86922,0x9240a49240a40a49,0x240c6dcce8107504,0xe60ccc1d41658323,0x4b680735a514f48,0xa1da4a28e920620e,0x9249150a740ca5d2,0x454dbd42876a9517,0x704d8dc5bd2481a6,0x7b97d26078329740,0xa39a4e87f33a1feb,0x43f65d0fe469472d,0x9ffcd60820820820,0x8302325051041041,0x41c0c3414410410,0x70561a0a32acc106,0x584a325061c0c341,0x85db580f57596ea6,0xdd2d80cd6ec59d21,0xda48a490ed2515f5,0x15749453d2490292,0x4a27e8149395d020,0xea0ea09cc1d41658,0x3a825b3f39ad451d,0x243b48760a1da513,0xf49428195249240a,0x492045723a43b042,0x6282a54dcb8c7d75,0x95972eb296cfbe6b] := by decide +kernel
theorem a31 : Q 248 [0x228,0xa28c23ba51951451,0x851a51351a61a513,0x5d763d30ace5c4d8,0x4e69321ea4365b8d,0x36432da15cd68a28,0xa31878afd28ace21,0xe8a28acfd4694566,0x6a2b3a7da5135d75,0xfd3eacd58fe9aa9c,0xed643d486cbd5364,0x3957a13cd6276008,0xbfc55f0570474a11,0x156460ae08ab8d0,0x8aab3cce183aabad,0xf1a215637f995596,0x59959876c6e84e6c,0x301ea0341eba3019,0x6c066b01c6dd248a,0x48a0925ea4910524,0x8a49220c8d7a4903,0x1d5e9220a051ba9b,0x72737766b2db69b3,0x674f47f35a28a28c,0x23ba51951451851a,0x51551a61a5135d7e,0x7d30ace584d86f8e,0x9321ea4365b8d364,0x32da0fcd72446232,0x5afc914410b91188,0xc84c10488c75d533,0x9309308a64209107,0x31d04ba49201cd86,0x1bd4371a70da0c67,0xa30d96c368374914,0x8a45249204469245,0x248149148aa50ed5,0x29104d919f492063,0xf1d244140a35266c,0xccd399acb11a6cd2,0xda0bcd60122e0822,0x640e9502a0f1828,0x220140ac73c73dae,0xbd929bc5bc6bd197] := by decide +kernel
theorem a32 : R 256 5 (p [0x9148a48a4,0x5249032a48a45528,0x76a9488563f9d229,0x2481492a5031fbe9,0x220a051a9334e66c,0xccd50bca9b34b687,0x735a450ed2490ed2,0x40ca94dbd229143b,0x54a1d832a1da4876,0x9205249022bb7d21,0xd821340a95272eb4,0x3f99cacb97594b68,0x6f35a45229228a49,0x245032a48a452291,0x54a1d826a1da4924,0x502924818ed74910,0x5028d499a73367ee,0x6d0be54d9b817433,0x9ad4454906292892,0x5241848399024c1c,0xc6a0e61064a6c16c,0x70e2301f59c4648d,0x7c82e1042e22f223,0x1188c7f38b0e1d8a,0x60ee48dc1002e014,0x411d9e055cf8a280,0x73499cce7aeaa0f4,0x1ea9b4a796d0bfc3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32)))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 261 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0xe9d6,0x68b1cf8e5c71eab1,0xc38dfc6ee8b458db,0xd16ab1b3a2c868b5,0x5b4d568b218d7c6a,0xe34f6990da70343f,0xc0e06227a5c0e061,0xafa9815ec6231a38,0x8e511ca33f11cae8,0xcddd71ca32f11b6c,0x46e36db6db6fb193,0xba436da2c4623718,0x8c4633198c7dd218,0x8d16e318b88c46e3,0x19b4dc63311ba431,0x1b4ce69339ccd33e,0xcb4cfa6d33e5b027,0x9ad33e73f461fec3,0xe8c1e117ffa2f787,0xd84462eff5d6eb17,0x3c28b75c2eb75b6c,0x5bfea2fd69fbefbe,0x88c662d7f557eb4f,0xdf5a63369b8c47e9,0xcd27aebdb487f6f5,0xedebdb2d811d42e6,0x9a69a23942668b3c,0xde48668b1cd35b66,0x84c866f26f243351,0x6131184cde9f21b1,0x5ff24335164315b8,0x4c46431988f92188,0xda64315780da6433,0x9b0d12ea5f44ba0d,0x33fa344b867c05e6,0xb44b8a9fd57d87d8,0x7d14fc2297f61118,0xa3dd6ebf6175aadd,0x68b75badb61bf7df,0x557eb4fdf4061b14,0x3fad3f5a7efad311,0xfa036990ce693d75,0xedb2fb69bed89ffb,0x65b013807c4ee43c,0x9b2c4dea1fed899d,0x9e25f12b893c48f,0xa90ce79365e4d61f,0xdbc9a13f26897c9a,0x25c47f93d509ecbe,0xda7bd09ecbc9ae3d,0x12ecb11b88bd09fd,0xb113a67fb699f39e,0x4f544bf6d12e21f4,0x27ea217d509e20f1,0x390f261ffed87dd,0x9e97f0f796c3ce1,0xdf0ebea4339e4f27,0xdbc9a13cb7934bfa,0x25f268970e7e4f54,0x27f6d09e5bc9b8fd,0x12e1c70dfa25f5c9,0x86dd09e5bedd4c35,0xf534cff6d33e730d,0x39cf27aa25c33fdb,0x2da67f5427865c31,0xe1870bf85dc2de16,0x70af855c29e6b0a3,0xe2c27fa84dce612f,0x93847c22e10f083,0x83fcd60f74b783bc,0x1ce0dfd41ae0cf06,0x382fc16e6b057829,0xc13e097047821c0f,0xe077037ea06702f8,0x15c09e6b023a85c0,0x7e7301bea02f3580,0x9c03e017007801f5] := by decide +kernel
theorem a1 : Q 8 [0x1efbeb4e,0x12d3fb0fad387d84,0x470fad38517ebafd,0x85d6eb6dbafd55fa,0xd319967fd69fab2f,0x69fbe88c664d7f7d,0x6988dc7e88fd39a4,0xf599f6f5eda7bfb7,0xaf6cb60cf467d34d,0x34fb08ee91daae92,0xcb88e9a69f691dd2,0x3b55d28b09d23bf6,0x945aac261b2678ef,0xd558ed57eb4d5658,0xf11fa13f42643019,0x61ce693427ccd09e,0xcbeda6d09e5b4279,0x5fc18e6b45145168,0x95dd147d86944468,0xa28b45168a3ea34a,0x26a34aafd699a43f,0x5a74fb4a2d566bec,0x98f4fa8b11fa6f4f,0xd39daf26a5fc995b,0xf26b8feda6f26e3f,0x5f9acd34d344728,0x4cd2b39bc90cd2af,0x9a688cd099a03379,0x219a8b0988c26686,0xe864bf0988c86331,0x1f24311b4f901f24,0x309aace69344bccd,0x12ecb4cfa6d12e5b,0x5b9ad12e5572a7b,0xa54729f94dca5efb,0x293947ca2e332878,0x6ca0e4ff27bbed16,0xfb45bec9defb2738,0xcdf61b7d86df6336,0x98cda61b55beda61,0xb26f8cc9ae1b267b,0xec98e1ba192fc363,0x31af8cc661b0d9cd,0x87aea4b725788dc4,0x5fae8c38e5b05782,0x9c94e49f24b923c9,0xe47f23b91bc8ce4,0x5f22b913c88e43f2,0x1b90bc84e41f20b9,0x3c80e3ff1f38edc,0x6ae31f16b8afc50e,0x4b61db68fdd076da,0x1bf51827c12f4d34,0xd3ec23ba476aba47,0xde23a69a7da47748,0xed574a2c2748efd1,0xdd23b55d28b0986c,0x7cfeb4d5623f427e,0x84c87eb4ce693427,0xccd09ecbeda6d09e,0x5b4279cc0ce8cff7,0xdf61f47bf08f5fd6,0x9c23cff6111c3eba,0xdd63c78517eb4e14,0x5bac77eeb6dbafd4,0x5fad3f557eb4fdf4,0x46331db8cc75feb4,0xfd69aac46e3f5a62,0x3f4e76bd75edb2fb,0x7af6f5edd4c0be6b] := by decide +kernel
theorem a2 : Q 16 [0x226c745668,0xa2b3451759afe944,0xd6e8bada68a2e955,0xa28b0d9abd145a28,0xb45bad1a55689a43,0x46975d289afb273d,0x2eb45b6dd66bace6,0x93c9eb93d726b0fd,0x647932d849cd66a7,0xf7d87d69c3eaae13,0x4ffb088cd2febadd,0x68b55badd6db75fb,0xefaabf5a7efa2319,0x911fdf5a62371baf,0xd55fad31190c6668,0xf6dfa73499ce67db,0x65f6e47dbd7b65b0,0x8fa33d1343a2b345,0x145184774a3299fd,0x145a28ba5568a2db,0x667745168a2eb45a,0xae945b68d30d289a,0xfb21fd30a2db709b,0x9cd2793d727ae4d,0x59faa6f265b08b9a,0xe9a69a5d666f1daa,0xe91daae9333aaccb,0xe657a69a556eba69,0x45aac274aac76eb1,0xdd23b55d28b0986c,0x86e3b758efd56367,0x1daadd6d355993db,0x6eb0990dd6132180,0xcc8e7349a13f7684,0xf567eb2342796d09,0xe63f0879ad131ba2,0xb345159a28bacc5f,0x4a262745145a28b7,0x5b4d1459a4345168,0xa2eb46945aacd21a,0x34bae944d7d90be9,0x75a2db6eb35d6734,0x9e4f5c9eb9354bea,0x9bc9a5fc20e6b34d,0x34d6d987c266985c,0xde4866983cd3486d,0xb6d84cd2186d1643,0x6db6c26680c36427,0xe4866a2c8660709b,0x6c86fb6df2436db4,0xf96df24309aace6c,0x344beed12e83d646,0x8972d83fcd68972f,0xfa25f75997bd159a,0x28acd144bce5dfa5,0x12eb973d145a28b7,0x5a2da65c745174a2,0xd565bf45168a2eb4,0x6955a21b4590e975,0xd289afb20fd2eb45,0x8c9c5be686ce693c,0x9eb93d726cbd5379,0x32d83dd2df4d34d3,0xec23b55d25b71dd2,0x23a69a7da476aba5,0x163ba5b74fab2f69,0x8ee90986c9be3bf5,0x5623f476aba51613,0x2186cb5e13f4e693,0x427ccd09ecbeda6d,0x9e7342796c1ae6b] := by decide +kernel
theorem a3 : Q 24 [0x89f3d159,0xc2d31d969e955a25,0x773e39efd1297a28,0xa2d2f45c23ba5194,0xe7e8a28c28d289a8,0xd30d289a51f28bd3,0x8e7e584d84e6733,0x99cf5d44dea1fd53,0x61ff2d85dcd7e9ed,0xfd8613c3b4fd8447,0xfaebf5a70faab75,0xa2dd6eb6d979fdf5,0xa7eaafd45fbe88c6,0x6487f7d6988fd17b,0xfaabf5a623718ccf,0x5e23f4e693d75edb,0x2fb69bedebdb2d85,0xbcd67a73cf8ed670,0xa2c765a785563b1e,0xbca7971d8bfe13c7,0xc23b84f0ed384772,0x9cdc7709afe11d99,0xbcc5e61f2efc30c3,0xca50f23fc308f3e,0x519fc32c3aea7339,0xeba899d97aea1f72,0xd859cd74d34d3ec3,0x4acd6ce23a69a7da,0x476aba476aba516a,0xb3bf84e91dfa3ba4,0x76aba516130d91dc,0x77eaac76abf5a6ab,0x3bb88fd09fa13218,0xcedfadad09faa13,0xd97aa6d09e97f427,0xea15f35a27674566,0x8a2d12bbc2d31d8f,0x5cebe7574452e8a2,0xb345184774acd6cf,0x29cbd1451851a513,0x51a61a5134a0e46f,0xa611c3cb09b09cce,0x67349eba897d97aa,0x6c3de5b0ab9ac467,0x4f3a388e539f88e5,0x39b88e53979bdcdd,0xe6e7119adc472995,0xcc4e6172ebba4339,0x3a2ce3e7171188c4,0x6232b393fc8cee90,0xc468b3879c1c4623,0x1bfba2375c623698,0xb3c46e90c46d3d6d,0x7aea25765ea9b0f3,0x96c29e6bd7544dfe,0x8acd145a252f85a6,0x3b17fd2ab4452e8a,0x28a308ee944dee6e,0xf373a289a5ccff4a,0x26973e986944d27b,0x917e9846ee337177,0x9a28f399cce693d7,0x5127a0f54d877cb6,0x147c5a28a28a28b4,0x4dbfec34a2234514,0x5a2fd46944d469f6,0x944d7d93be955fad,0x3a5568a2cd21becd,0xaf4fa8b11fa6bace,0x693c9ccf26cbc99b,0x3fb69bc996c25e6b] := by decide +kernel
theorem a4 : R 32 3 (p [0x4,0x4fce89f451f61a51,0x119d3d1451353a34,0xa26a28a2d1413d2a,0xb8503f4aad140b9a,0x43407a01e9f6944d,0x2a7929e9f474e23f,0x4df7549ebaea7313,0xbb2f54d881cb618f,0x35a28b4567eacda6,0x7ff45674acd567f7,0x4566a9fbd159a27e,0x744fa289edcf1f4a,0x2b33a3a28a2b3f51,0xa51599a8ace9f694,0x4d7493f4fab31a38,0xc3cd5487a9ced643,0xd486cbd536432d86,0x1cd68a28b4bd17ec,0x34a22345145145a2,0x8b459f7fd46944d4,0x69f6944d7d949e95,0x5fad3a5568a2cd21,0xbecfaf4fa8b11fa6,0xfbaa4f27ae4d9793,0xd7b69bc996c2fe6b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 35 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x11710f1070f,0xf0f70ef0e70df0d7,0xcf0c70bf0b70af0,0xa709f09708f08707,0xf07706f06705f057,0x4f04703f03702f0,0x2701f39a4f5d405d,0x97aa6c03cb600e6b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (6274454373958614954 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127352__k13

open PEqualNP.Outside.V_meta_127352__k13 in
theorem PEqualNP.Outside.V_meta_127352__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6274454373958614954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6274454373958614954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h8 : b ≤ 8
  · apply ExactFront.close8u4
    exact ⟨b,u,by change b ≤ 8; omega,by change u ≤ 4; omega,run⟩
  ·
    by_cases h9 : b ≤ 9
    · apply ExactFront.close9u3
      exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
    ·
      apply ExactFront.close10u2
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
