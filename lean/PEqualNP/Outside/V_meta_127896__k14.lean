import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127896__k14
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
def target : Nat := 17723148886294742050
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
def collapse66 (x : Nat) : Nat :=
  let a := x ||| (x >>> 66)
  let b := a ||| (a >>> 132)
  let c := b ||| (b >>> 264)
  let d := c ||| (c >>> 528)
  let e := d ||| (d >>> 1056)
  e ||| (e >>> 2112)
private theorem collapse66_eq (x : Nat) : collapse66 x = collapse 66 6 x := rfl
private theorem lor_comm (a b : Nat) : a ||| b = b ||| a :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_comm]
private theorem lor_assoc (a b c : Nat) : (a ||| b) ||| c = a ||| (b ||| c) :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_assoc]
private theorem lor_left_comm (a b c : Nat) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← lor_assoc, lor_comm a b, lor_assoc]
private theorem zero_lor' (a : Nat) : 0 ||| a = a :=
  Nat.eq_of_testBit_eq fun i => by simp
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
  | p :: ps => if Nat.blt p.1 w then skipLt w ps else p :: ps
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
      if pw == w then
        let r := mergeSplitMask ps ws (m >>> 1)
        if (m &&& 1) == 1 then (r.1, (w, pd) :: r.2) else (r.1 ||| pd, r.2)
      else
        let d := rows w ^^^ cols w
        let r := mergeSplitMask ((pw, pd) :: ps) ws (m >>> 1)
        if (m &&& 1) == 1 then (r.1, (w, d) :: r.2) else (r.1 ||| d, r.2)
    | [] =>
      let d := rows w ^^^ cols w
      let r := mergeSplitMask [] ws (m >>> 1)
      if (m &&& 1) == 1 then (r.1, (w, d) :: r.2) else (r.1 ||| d, r.2)
private theorem mergeSplitMask_step {pds : List (Nat × Nat)} (hp : DifValid pds) (w : Nat) (ws : List Nat) (m : Nat) :
    ∃ pds', DifValid pds' ∧
      mergeSplitMask pds (w :: ws) m =
        let r := mergeSplitMask pds' ws (m >>> 1)
        let d := rows w ^^^ cols w
        if (m &&& 1) == 1 then (r.1, (w, d) :: r.2) else (r.1 ||| d, r.2) := by
  have hsv := skipLt_valid w hp
  cases hsk : skipLt w pds with
  | nil => exact ⟨[], (fun _ h => nomatch h), by simp [mergeSplitMask, hsk]⟩
  | cons p ps =>
    rcases p with ⟨pw, pd⟩
    by_cases heq : (pw == w) = true
    · have hpw : pw = w := beq_iff_eq.mp heq
      have hpd : pd = rows w ^^^ cols w := by
        rw [← hpw]; exact hsv (pw, pd) (hsk ▸ List.mem_cons_self ..)
      exact ⟨ps, (fun q hq => hsv q (hsk ▸ List.mem_cons_of_mem _ hq)), by simp [mergeSplitMask, hsk, heq, hpd]⟩
    · have hne : (pw == w) = false := Bool.eq_false_iff.mpr heq
      exact ⟨(pw, pd) :: ps, (hsk ▸ hsv), by simp [mergeSplitMask, hsk, hne]⟩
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
    obtain ⟨ih_map, ih_or, ih_ex⟩ := ih hnd_ws hp' (m >>> 1)
    let r' := mergeSplitMask pds' ws (m >>> 1)
    let d := rows w ^^^ cols w
    rw [hstep]
    change
      let r := if ((m &&& 1) == 1) = true then (r'.1, (w, d) :: r'.2) else (r'.1 ||| d, r'.2)
      r.2.map Prod.fst = maskWords (w :: ws) m ∧
      r.1 ||| orAll r.2 = orAll (difTable (w :: ws)) ∧
      ∀ i ∈ maskWords (w :: ws) m, r.1 ||| except i r.2 = except i (difTable (w :: ws))
    by_cases hbit : ((m &&& 1) == 1) = true
    · have hm0 : (m == 0) = false := by
        cases hm : (m == 0) with
        | false => rfl
        | true => have h0 : m = 0 := beq_iff_eq.mp hm; subst h0; simp at hbit
      simp only [hbit, ite_true, maskWords, hm0, Bool.false_eq_true, ite_false, List.map_cons, orAll, difTable]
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
    · have hbitf : ((m &&& 1) == 1) = false := Bool.eq_false_iff.mpr hbit
      simp only [hbitf, Bool.false_eq_true, ite_false, difTable, orAll]
      have hmw : maskWords (w :: ws) m = maskWords ws (m >>> 1) := by
        simp only [maskWords]
        split
        · rename_i hm0
          have h0 : m = 0 := beq_iff_eq.mp hm0
          subst h0
          exact (maskWords_zero ws).symm
        · simp [hbit]
      rw [hmw]
      refine ⟨ih_map, ?_, ?_⟩
      · rw [lor_comm r'.1 d, lor_assoc, ih_or]
      · intro i mi
        have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
        have hbf : (w == i) = false := beq_false_of_ne hne
        simp only [except, hbf, Bool.false_eq_true, ite_false]
        rw [lor_comm r'.1 d, lor_assoc, ih_ex i mi]
def sensFrom (pt out : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (0, [])
  | (w, d) :: rest =>
    let (suf, acc) := sensFrom pt (out ||| d) rest
    let ex := out ||| suf
    (d ||| suf, (w, collapse66 (pt ^^^ (pt &&& ex)) &&& full) :: acc)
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
    rw [ih1, ih2, hex_w, collapse66_eq]
    exact ⟨rfl, rfl⟩
def matrixCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  if isStrictAsc ws then
    let (out, ins) := mergeSplitMask pds ws mask
    Nat.blt (budget+2) (ws.length+ins.length) && allPairs (sensFrom pt out ins).2
  else false
def binateCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  if isStrictAsc ws then
    let (out, ins) := mergeSplitMask pds ws mask
    (!ins.isEmpty) && Nat.blt (budget+1) (ws.length+ins.length) && allBinatePairs (sensFrom pt out ins).2
  else false
private theorem matrixCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) (ws : List Nat) (mask budget : Nat) :
    matrixCliqueF pairTargets pds ws mask budget = matrixCliqueM ws mask budget := by
  cases hnd : isStrictAsc ws with
  | false => simp [matrixCliqueF, matrixCliqueM, hnd]
  | true =>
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
    simp only [matrixCliqueF, matrixCliqueM, hnd, ite_true, Bool.true_and, hlen, hsens, hmap]
private theorem binateCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) (ws : List Nat) (mask budget : Nat) :
    binateCliqueF pairTargets pds ws mask budget = binateCliqueM ws mask budget := by
  cases hnd : isStrictAsc ws with
  | false => simp [binateCliqueF, binateCliqueM, hnd]
  | true =>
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
    have hemp : (mergeSplitMask pds ws mask).2.isEmpty = (maskWords ws mask).isEmpty := by
      rw [← hmap]; cases (mergeSplitMask pds ws mask).2 <;> rfl
    simp only [binateCliqueF, binateCliqueM, hnd, ite_true, Bool.and_true, hlen, hemp, hsens, hmap]
theorem matrixCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (pass : matrixCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  matrixCliqueM_sound (matrixCliqueF_eq hp s.words mask s.bin ▸ pass)
theorem binateCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (pass : binateCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  binateCliqueM_sound (binateCliqueF_eq hp s.words mask s.bin ▸ pass)
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 9 u).words 59 (rootState 9 u).bin = true := by
      change Matrix.binateCliqueM roots 59 9 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 16) (xs := [24, 26, 27]) run (by decide +kernel)
    have two : successiveDrops target 16 [24, 26, 27] = 2 := by decide +kernel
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
def p : List Nat → Nat := List.foldl (fun acc w => (acc <<< 64) ||| w) 0
inductive T8 where
  | z
  | l (v : Nat)
  | n (a0 a1 a2 a3 a4 a5 a6 a7 : T8)
def T8.get : T8 → Nat → Nat
  | T8.z, _ => 0
  | T8.l v, _ => v
  | T8.n a0 a1 a2 a3 a4 a5 a6 a7, i =>
    let j := i >>> 3
    if (i &&& 4) == 0 then
      if (i &&& 2) == 0 then
        if (i &&& 1) == 0 then T8.get a0 j else T8.get a1 j
      else
        if (i &&& 1) == 0 then T8.get a2 j else T8.get a3 j
    else
      if (i &&& 2) == 0 then
        if (i &&& 1) == 0 then T8.get a4 j else T8.get a5 j
      else
        if (i &&& 1) == 0 then T8.get a6 j else T8.get a7 j
abbrev Z := T8.z
abbrev L := T8.l
abbrev N := T8.n
structure Codebook where
  lengths : List Nat
  symbols : T8
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => (v &&& 63) :: extractRows k (v >>> 6)
def packedHint (pt : Nat) (pds : List (Nat × Nat)) (s : State) (code : Nat) : Bool :=
  let tag := code &&& 3
  if tag == 1 then
    Matrix.matrixCliqueF pt pds s.words (code >>> 2) s.bin
  else if tag == 3 then
    Matrix.binateCliqueF pt pds s.words (code >>> 2) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code >>> 2)
    chainB full s.words (rs.headD 0) rs.tail && Nat.ble (2^s.inv) (successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {pds : List (Nat × Nat)} {s : State} {code : Nat} (hv : Matrix.DifValid pds) (pass : packedHint Matrix.pairTargets pds s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueF_sound hv pass
  · split at pass
    · exact Matrix.binateCliqueF_sound hv pass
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
def edgesAux (pt : Nat) (pds : List (Nat × Nat)) (syms : T8) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Option Nat
  | [], s => some s
  | t :: ts, s =>
    if (s &&& 1) == 0 then
      if packedHint pt pds t (T8.get syms ((s >>> 1) &&& 3)) then edgesAux pt pds syms next split ebits emask ts (s >>> 3) else none
    else if (s &&& 2) == 0 then
      if packedHint pt pds t (T8.get syms (4 + ((s >>> 2) &&& 15))) then edgesAux pt pds syms next split ebits emask ts (s >>> 6) else none
    else if (s &&& 4) == 0 then
      if packedHint pt pds t (T8.get syms (20 + ((s >>> 3) &&& 63))) then edgesAux pt pds syms next split ebits emask ts (s >>> 9) else none
    else
      let r := s >>> 3
      let code := r &&& emask
      let tail := r >>> ebits
      if Nat.blt code split then
        if eqOptState (next code) t then edgesAux pt pds syms next split ebits emask ts tail else none
      else if packedHint pt pds t (T8.get syms (84 + (code - split))) then edgesAux pt pds syms next split ebits emask ts tail else none
theorem edgesAux_sound {pds syms next split ebits emask ts s rest} (hv : Matrix.DifValid pds) (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask ts s = some rest) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edgesAux] at ok
    split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound hv hcut
        | inr tail => exact ih ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact packedHint_sound hv hcut
          | inr tail => exact ih ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact packedHint_sound hv hcut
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
              | inl h => subst h; exact packedHint_sound hv hcut
              | inr tail => exact ih ok _ tail
            · cases ok
theorem rowOK_sound {pds syms next split ebits emask s code rest} (hv : Matrix.DifValid pds) (past : ∀ i t, next i = some t → ¬Possible full target t) (hnd : doneAt target s = false) (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask (Fused.children s) code = some rest) : ¬Possible full target s := by
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · rw [terminal] at hnd; cases hnd
  · exact edgesAux_sound hv past ok t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : T8) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else T8.get dictionary ((v &&& 511) - 1) :: extras dictionary k (v >>> 9)
def decodeState (dict : T8) (total code : Nat) : State :=
  let u := code &&& 7
  let xs := maskWords roots ((code >>> 3) &&& 63) ++ extras dict 4 (code >>> 9)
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
def fieldsAt (pages : T8) (width i : Nat) :=
  let word := T8.get pages (i >>> 4)
  (word >>> (width * (i &&& 15))) &&& ((1 <<< width) - 1)
def pageBank (dict : T8) (total n width : Nat) (pages : T8) (i : Nat) : Option State :=
  if Nat.blt i n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunkAux (pt : Nat) (syms : T8) (bank next : Nat → Option State) (split ebits emask : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      if doneAt target s then false
      else match edgesAux pt (Matrix.difTable s.words) syms next split ebits emask (Fused.children s) code with
      | none => false
      | some rest => chunkAux pt syms bank next split ebits emask (start+1) len rest
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) (start len code : Nat) : Bool :=
  chunkAux Matrix.pairTargets book.symbols bank next split ebits ((1 <<< ebits) - 1) start len code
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
        simp only [hnd, Bool.false_eq_true, ite_false] at pass
        cases he : edgesAux Matrix.pairTargets (Matrix.difTable t.words) syms next split ebits emask (Fused.children t) code with
        | none => simp [he] at pass
        | some rest =>
          rw [he] at pass
          dsimp only at pass
          intro i lo hi z get
          by_cases eq : i=start
          · subst i
            rw [e] at get
            exact Option.some.inj get ▸ rowOK_sound (Matrix.difTable_valid t.words) later hnd he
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
def B : Codebook := ⟨[], (N (N (N (L 0x7) (L 0x193) (L 0xe3) (L 0x22a8e0) (L 0xcd) (L 0x1d5e384) Z Z) (N (L 0x87) (L 0x147) (L 0xe7) (L 0x1b7cf28) (L 0x2aa8e0) (L 0x2da6ba8) Z Z) (N (L 0x4b) (L 0x40b) (L 0x12f) (L 0x3348228) (L 0xba4984) Z Z Z) (N (L 0x9b) (L 0x6f) (L 0x1d55148) (L 0x11418e0) (L 0x13ca228) Z Z Z) (N (L 0x213) (L 0x233) (L 0x23860c0) (L 0xb84d14) (L 0x3f) Z Z Z) (N (L 0xba4904) (L 0x75d348) (L 0x1d3) (L 0x1d5c384) (L 0x3a3) Z Z Z) (N (L 0x187) (L 0x22b) (L 0x137) (L 0x304984) (L 0xb29840) Z Z Z) (N (L 0x1d5d348) (L 0x197) (L 0x3bfefb8) (L 0x1b7) (L 0x1349840) Z Z Z)) (N (N (L 0xb) (L 0x3b) (L 0x2384904) (L 0x9a4b28) (L 0x125) (L 0x1dd71c0) Z Z) (N (L 0x17) (L 0x755140) (L 0x157) (L 0x1d55348) (L 0x616584) (L 0x31d6514) Z Z) (N (L 0x113) (L 0x343) (L 0x247) (L 0x39f1c50) (L 0xd14040) Z Z Z) (N (L 0x83) (L 0x103) (L 0x1d551c0) (L 0x1b7dd54) (L 0x18c22a8) Z Z Z) (N (L 0x1f) (L 0x73) (L 0xbb) (L 0x11049a4) (L 0x51) Z Z Z) (N (L 0x57) (L 0x2386514) (L 0x167) (L 0x22aaba4) (L 0x503) Z Z Z) (N (L 0xb3) (L 0x22aa8a4) (L 0x333) (L 0x305140) (L 0xb2a8e0) Z Z Z) (N (L 0x30b) (L 0x217) (L 0x13b) (L 0x1141828) (L 0x1358638) Z Z Z)) (N (N (L 0xf) (L 0x904040) (L 0x416584) (L 0x9a68a8) (L 0x149) (L 0x1ddf3c8) Z Z) (N (L 0x10b) (L 0x1b7cf38) (L 0x2a3) (L 0x2da68a8) (L 0x714040) (L 0x39e1828) Z Z) (N (L 0x4f) (L 0x183) (L 0x384904) (L 0x91) (L 0xd55104) Z Z Z) (N (L 0x8f) (L 0x15b) (L 0x403) (L 0x1df6da4) (L 0x1b69c50) Z Z Z) (N (L 0x135c714) (L 0x1154714) (L 0x1140228) (L 0x13482a8) (L 0xfb) Z Z Z) (N (L 0x123) (L 0x9f) (L 0x227) (L 0x27d71c0) (L 0x204040) Z Z Z) (N (L 0x67) (L 0x28e1840) (L 0x714450) (L 0x1156514) (L 0xd14384) Z Z Z) (N (L 0x716584) (L 0x443) (L 0x29b) (L 0x1be1840) (L 0x1b68904) Z Z Z)) (N (N (L 0x13) (L 0x10f) (L 0x1d7cb28) (L 0x7b) (L 0x189) (L 0x22aada4) Z Z) (N (L 0x47) (L 0xcf) (L 0x253) (L 0xd1) (L 0x804040) (L 0x3bfef28) Z Z) (N (L 0x1d55104) (L 0x313) (L 0x3186514) (L 0xf7) (L 0xd55140) Z Z Z) (N (L 0x1348228) (L 0x283) (L 0x228ba4) (L 0x2385140) (L 0x2384828) Z Z Z) (N (L 0x1840004) (L 0x117) (L 0x39a4904) (L 0x134a228) (L 0x119) Z Z Z) (N (L 0x223) (L 0x203) (L 0x31b) (L 0x77) (L 0x22a8a4) Z Z Z) (N (L 0x243) (L 0x28b) (L 0xba4d14) (L 0x1c55104) (L 0xf38c14) Z Z Z) (N (L 0xab) (L 0x263) (L 0x1841104) (L 0x2228ba4) (L 0x1b69848) Z Z Z)) (N (N (L 0x1b) (L 0xc3) (L 0x39e1840) (L 0x1e3) (L 0x1c1) (L 0x2384d14) Z Z) (N (L 0x43) (L 0xdb) (L 0x293) (L 0x173) (L 0x9a6ba8) (L 0x3bfefa8) Z Z) (N (L 0x20b) (L 0x6b) (L 0x33ca2a8) (L 0x111) (L 0xf38614) Z Z Z) (N (L 0x53) (L 0x163) (L 0xf7db68) (L 0x1db) (L 0x25a4904) Z Z Z) (N (L 0x63) (L 0xaf) (L 0x323) (L 0x134a2a8) (L 0x19f) Z Z Z) (N (L 0xc7) (L 0xd7) (L 0x384d14) (L 0x121) (L 0x284904) Z Z Z) (N (L 0x133) (L 0x423) (L 0xd14450) (L 0x2086514) (L 0xf39c50) Z Z Z) (N (L 0x386514) (L 0x2084904) (L 0x16b) (L 0x31c2228) (L 0x1c55148) Z Z Z)) (N (N (L 0x23) (L 0x12b) (L 0x1c7) (L 0x287) (L 0x221) (L 0x2514450) Z Z) (N (L 0x107) (L 0x19b) (L 0x5f) (L 0x191) (L 0xb28204) Z Z Z) (N (L 0x2f) (L 0x21b) (L 0x383) (L 0x2ab) (L 0xf5d348) Z Z Z) (N (L 0x93) (L 0x153) (L 0x1d54304) (L 0x38b) (L 0x26d1c50) Z Z Z) (N (L 0x18b) (L 0x2ba4904) (L 0x483) (L 0x18e2828) (L 0x1af) Z Z Z) (N (L 0xcb) (L 0x413) (L 0x1b698e0) (L 0x25b) (L 0x348228) Z Z Z) (N (L 0x304040) (L 0x1dd6584) (L 0xf79c50) (L 0x25860c0) (L 0xf69840) Z Z Z) (N (L 0xa7) (L 0x2da4828) (L 0x1a1) (L 0x2d) (L 0x1c551c0) Z Z Z)) (N (N (L 0x8b) (L 0x14b) (L 0x1cb) (L 0xb84904) (L 0x249840) (L 0x2da6828) Z Z) (N (L 0x2b) (L 0x1a3) (L 0xb7) (L 0x363) (L 0xb28804) Z Z Z) (N (L 0x1b69840) (L 0x33ca228) (L 0x3049a4) (L 0x16584) (L 0x1348204) Z Z Z) (N (L 0x207) (L 0x307) (L 0xeb) (L 0x393) (L 0x31d1c50) Z Z Z) (N (L 0x1d55140) (L 0x18f) (L 0xf3) (L 0x18e28a8) (L 0x1cf) Z Z Z) (N (L 0x11b) (L 0x1b3) (L 0x22aa8e0) (L 0x303) (L 0x385140) Z Z Z) (N (L 0x97) (L 0x2da4b28) (L 0x1d57184) (L 0x31c22a8) (L 0x1140014) Z Z Z) (N (L 0x28a4904) (L 0x1c3) (L 0x2b3) (L 0xa1) (L 0x1d16584) Z Z Z)) (N (N (L 0x33) (L 0x127) (L 0x2584904) (L 0x18c2084) (L 0x2aa8a4) (L 0x2da68e0) Z Z) (N (L 0x27) (L 0xd3) (L 0x11f) (L 0x1c50414) (L 0xb69840) Z Z Z) (N (L 0x5b) (L 0x1b698c0) (L 0x3860c0) (L 0x905140) (L 0x1369840) Z Z Z) (N (L 0xa3) (L 0x24b) (L 0xf7dd54) (L 0x828248) (L 0x39a4828) Z Z Z) (N (L 0x143) (L 0x1b79c50) (L 0x1a7) (L 0x1d54714) (L 0x1f3) Z Z Z) (N (L 0x2da4904) (L 0x14f) (L 0xef) (L 0x353) (L 0x840004) Z Z Z) (N (L 0xd16584) (L 0x1ab) (L 0x2cf1c50) (L 0xdf) (L 0x1154d14) Z Z Z) (N (L 0x37) (L 0x20f) (L 0x2c3) (L 0xc9) (L 0x1d54384) Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xffffffffcccccccc) (L 0xffff000000000000) (L 0xfffffffff0f00000) (L 0x5555575755555757) Z Z Z Z) (N (L 0x5555555555555555) (L 0x55005500770077) (L 0x1111131311111313) (L 0xff00ff00ff000000) Z Z Z Z) (N (L 0xffffffffccffccff) (L 0xaaaaa0a0aaaaa0a0) (L 0xaaaaaaaaaa88aa88) (L 0xfffff0f0ffffc0c0) Z Z Z Z) (N (L 0xffffffffffffcccc) (L 0xcccc0000cccc0000) (L 0xccffccffcccccccc) (L 0xffffffffffcccccc) Z Z Z Z) (N (L 0x33333333) (L 0xaaaaaaaaaaaa0000) (L 0xfff0fff0fff0ff00) Z Z Z Z Z) (N (L 0xffffaaaaffffaaaa) (L 0xffccffcccccccccc) (L 0xffffddddffffdddd) Z Z Z Z Z) (N (L 0xff00ff00) (L 0x22222222) (L 0xffffffffff88ff88) Z Z Z Z Z) (N (L 0xfcfcfcfccccccccc) (L 0xeeeeececeeeeecec) (L 0xf000f000f00ff) Z Z Z Z Z)) (N (N (L 0xffffccccffffcccc) (L 0xffff00ffffff00ff) (L 0xfffffffffcfcfcfc) (L 0x88ff88ff88ff88ff) Z Z Z Z) (N (L 0xffffffffffff0000) (L 0xff00ff00000000) (L 0x2222222222222222) (L 0xff33ff33cc33cc33) Z Z Z Z) (N (L 0xccccccccccffccff) (L 0xccddccddccffccff) (L 0xcc00cc00cc33cc33) (L 0xfffffcccfffffccc) Z Z Z Z) (N (L 0xffffffffcc00cc00) (L 0xeeeeeeeecccccccc) (L 0xdddddddddddddddd) (L 0xffffffffffccff00) Z Z Z Z) (N (L 0xaaaaaaaa88888888) (L 0xcc88cc88cc00cc00) (L 0xffff000000ff0000) Z Z Z Z Z) (N (L 0xffffcc88ffffcc88) (L 0xffff0000cccc0000) (L 0xfffff000fffff000) Z Z Z Z Z) (N (L 0x55ff55ff55ff55ff) (L 0x3300330033003300) (L 0xffffffffffffff00) Z Z Z Z Z) (N (L 0xffaaffaacc88cc88) (L 0xf0f0a0a0f0f00000) (L 0xf000f003f003f) Z Z Z Z Z)) (N (N (L 0xff00ff00ff00ff) (L 0xffaacc88ffaacc88) (L 0x3333) (L 0xaaaa8800aaaa8800) Z Z Z Z) (N (L 0xf0f0f0f0f0f00000) (L 0xcc00cc00ccffccff) (L 0x3333333300330033) (L 0xff888888ff888888) Z Z Z Z) (N (L 0xffffff00ffffff00) (L 0xffffffff55555555) (L 0xcccccccc00000000) (L 0xffffffccffccffcc) Z Z Z Z) (N (L 0x330033) (L 0xff00cc00cc00cc00) (L 0xeeaacc00eeaacc00) (L 0xffffffffffffffcc) Z Z Z Z) (N (L 0xfffff0f0fffff0f0) (L 0xcccccccccc00cc00) (L 0xffff00ffccff00ff) Z Z Z Z Z) (N (L 0x333300003333) (L 0xffff0000ccff0000) (L 0xfffffc00fffffc00) Z Z Z Z Z) (N (L 0xaa00aa00aa00aa00) (L 0x3333333300000000) (L 0x3300ff) Z Z Z Z Z) (N (L 0xffccffccffccffcc) (L 0xf0f0f0f0a0a00000) (L 0xff00ff00ffffff) Z Z Z Z Z)) (N (N (L 0xcc00cc00cc00cc00) (L 0xffaaffaaff88ff88) (L 0x770077) (L 0xccccccccffffffff) Z Z Z Z) (N (L 0xff00ff00cc00cc00) (L 0xffccccccffcccccc) (L 0x555555555555ffff) (L 0xffff003300330033) Z Z Z Z) (N (L 0xffaaffaaffaaffaa) (L 0xaaaaaaaa) (L 0xcccccccc00cc00cc) (L 0xffffffff000f00ff) Z Z Z Z) (N (L 0xff00cc00ff00cc00) (L 0xffffffff00330033) (L 0xeeaaeca0eeaaeca0) Z Z Z Z Z) (N (L 0xaaaaaaaa00000000) (L 0xee00ee00cc00cc00) (L 0xffffcc00cc00cc00) Z Z Z Z Z) (N (L 0xf0f0f0f0f0f0c0c0) (L 0xffffaaaaffff0000) (L 0xfffffcfcfffffcfc) Z Z Z Z Z) (N (L 0x33003300330033) (L 0x3333333333003300) (L 0x333333) Z Z Z Z Z) (N (L 0xffffffff88888888) (L 0xf5f5f5f5f5f55555) (L 0xff00ff03ff03ff) Z Z Z Z Z)) (N (N (L 0xffffffff00ff00ff) (L 0xfff0fff0ff00ff00) (L 0xffffff) (L 0xccffccff00ff00ff) Z Z Z Z) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xfffffcfcffffcccc) (L 0x5555555555775577) (L 0xffff00ffffff0000) Z Z Z Z) (N (L 0xffffffff) (L 0xf000f00ff00ff) (L 0xccccccccffccffcc) (L 0xffffffff88ff88ff) Z Z Z Z) (N (L 0xaaaa0000aaaa0000) (L 0xa0a0a0a0a0a0a0a) (L 0xeeffeeffccffccff) Z Z Z Z Z) (N (L 0xeeeecccceeeecccc) (L 0xeeaaeeaacc00cc00) (L 0xffffcccc00ff00cc) Z Z Z Z Z) (N (L 0xf5f5f5f5f5f5f5f5) (L 0xffffccccccffcccc) (L 0xffffff00ffff0000) Z Z Z Z Z) (N (L 0x55005500ff00ff) (L 0x5555555555557777) (L 0x3f003f) Z Z Z Z Z) (N (L 0xffffffffc0c0c0c0) (L 0xfcfcfcfcfcfcfcfc) (L 0xff00ff33ff33ff) Z Z Z Z Z)) (N (N (L 0xffffffffff00ff00) (L 0xffff5555ffff5555) (L 0x3030303) (L 0xf0f0f0f0c0f0c0f0) Z Z Z Z) (N (L 0xcc88cc88cc88cc88) (L 0xffffffffaaaaaaaa) (L 0x5555777755557777) (L 0xffffaaaaffff8888) Z Z Z Z) (N (L 0x3333333333333333) (L 0xff00ff00cc00cc) (L 0xcccceeeecccceeee) (L 0xffffffffc0ffc0ff) Z Z Z Z) (N (L 0xf0f0f0f000000000) (L 0x33ff33ff33ff33ff) (L 0xfc00fc00fc00fc00) Z Z Z Z Z) (N (L 0xff00ff0000000000) (L 0xf000f000f000f000) (L 0xffffccccffff0000) Z Z Z Z Z) (N (L 0xffff8888ffff8888) (L 0xffffeeeeffffeeee) (L 0xffffff00ffffcc00) Z Z Z Z Z) (N (L 0xcccccc00cccccc00) (L 0xa0a0a0a0a0a00000) (L 0x5555ffff) Z Z Z Z Z) (N (L 0xffffffffcccc0000) (L 0xffff00ff00ff00ff) (L 0xa0a0a0a0a0aaaaa) Z Z Z Z Z)) (N (N (L 0xff00ff) (L 0xfffff0f0ffff0000) (L 0x33003300) (L 0xfafafafafafaaaaa) Z Z Z Z) (N (L 0xffff0000ffff) (L 0xffff) (L 0xaaaaa8a8aaaaa8a8) (L 0xffffcc00ccffcc00) Z Z Z Z) (N (L 0xaaaa8888aaaa8888) (L 0xaaffaaff00ff00ff) (L 0xcccfcccfccffccff) (L 0xffffffffccff00ff) Z Z Z Z) (N (L 0xffaaffaaff00ff00) (L 0x5555555555ff55ff) (L 0xff00ff00fc00fc00) Z Z Z Z Z) (N (L 0xffffcccccccccccc) (L 0xfafafafafafafafa) (L 0xffffccccffff00cc) Z Z Z Z Z) (N (L 0xfffffffff0f0f0f0) (L 0xffffff00cccccc00) (L 0xffffffccffffffcc) Z Z Z Z Z) (N (L 0xf0f00000f0f00000) (L 0xaaaaaaaaaaaa8888) (L 0x3300330033) Z Z Z Z Z) (N (L 0xeeeeeeeeeeeeeeee) (L 0xffffffffaaaa0000) (L 0xf0f0f0f0f0fffff) Z Z Z Z Z)) (N (N (L 0xccffccffccffccff) (L 0xff000000ff00) (L 0x33ff000033ff) (L 0xfcccfcccfcccfccc) Z Z Z Z) (N (L 0xffffcc00ffffcc00) (L 0xaaaa0000aaaa) (L 0xaaaaaaaa88aa88aa) (L 0xffffccffffffccff) Z Z Z Z) (N (L 0xffffffffffccffcc) (L 0xc0c0c0c0c0c0c0c0) (L 0xccffccff00000000) (L 0xffffffffffc0ffc0) Z Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xaaaaaaaaaa00aa00) (L 0xfff0fff0ffc0ffc0) Z Z Z Z Z) (N (L 0x8888888888888888) (L 0xff00ff00ff33ff33) (L 0xffffccffccffccff) Z Z Z Z Z) (N (L 0xffffffffcc88cc88) (L 0xffffffffdddddddd) (L 0xffffffffff000000) Z Z Z Z Z) (N (L 0xf0f0f0f0c0c0c0c0) (L 0xaaffaaff88ff88ff) (L 0x222200002222) Z Z Z Z Z) (N (L 0xff000000ff000000) (L 0xffffffffeeeeeeee) (L 0x1155135f1155135f) Z Z Z Z Z)))
def p10u3d0 := pageBank E 13 1 9 (L 0x1fb)
def p10u3d1 := pageBank E 12 17 15 (N (L (p [0x1bf60fec17d8,0x5fb13f6afe957d1f,0xfa3ef41fe83dd41d,0xa5bf4b7a89fd13f2])) (L 0x15fb) Z Z Z Z Z Z)
def p10u3d2 := pageBank E 11 108 26 (N (L (p [0x204fe80,0x8dfa0016f680135,0xfa0901ee42813f20,0x604fc80413f20104,0xbc94c13f20204fc9,0x1813f20404fc8b41,0x3d29a04fc82407f1])) (L (p [0x10b3a80,0xe6fa020b7a8102d,0xea00397e80115fa1,0x601fe4282dea060b,0x7a858e6ea16397a8,0x5915ea0a04fe8041,0x3fa0104be800a7fa])) (L (p [0x501ee80,0x807ba4201ee82007,0xba0307ee40007f90,0xa107681841da0110,0x7680440da0210768,0x1041da002ef68282,0xdfa060b7e8042dea])) (L (p [0xf245e83,0xca17a0a01fe81807,0xba0101fe80406fa0,0x2fe80807fa0021,0x7e81007ba00047e8,0xc2bf90307fe4280,0x7ba0101ee80406ba])) (L (p [0x40abe85,0x462fa00623e854a8,0xfa0a07de8181ffa0,0x107fe8041efa0207,0xde8101ffa00247e8,0xa1fa0607de8041,0xf7a01079e8101f7a])) (L (p [0x1017ac0,0x404eb000bfec0057,0xfa06026ec0809eb0,0x87ec00bdfa0a0a,0xbe8182afa010abe8,0x82bfa040afe8006,0x3fa002a7e8082afa])) (L (p [0x5f6c009ffa0,0x3fe82802fb0600,0xbec0043fa1900bec,0x418fb1800bec044,0x2fa0010be81805fb])) Z)
def p10u3d3 := pageBank E 10 214 34 (N (N (L (p [0x24604bc,0x8301013b2040404f,0x88004013f2022d04,0xb4810b413d200461,0x6f4801c013f200a9,0x4fc8502407f1020,0x901fc4082406f100,0x504fc4102407f10,0x80901ec4002013f1])) (L (p [0x3001079e,0x830101f3a020f241,0xe8083ca17a020f28,0x1e802581f7a000b0,0x1f68000c9ff90c01,0x1ae8000c43f9020,0xc01ae8c00406ba00,0x12b3e8004402fa0,0x20310be400280afa])) Z Z Z Z Z Z) (N (L (p [0x2d01e6,0x4002c13d2000927f,0xc400240ff1140104,0xbc8300412f232010,0x4bc8083012f23001,0x4bcb800412f2025,0x304bc8300813f202,0x204f88080812e2a,0x60204fc8091813f2])) (L (p [0xf03fe,0x450041e7a3201079,0xe830081f7a020207,0xda808081e6a00170,0x7de830101fba0404,0x7da800401f7a000,0x1243e80004a1fa00,0x1283e800012dfa0,0xc01079e808301e7a])) Z Z Z Z Z Z) (N (L (p [0x7000be,0x80004a6fa020204f,0xa8080812ea005301,0x7e8005c13f200012,0x37e800048cfa0001,0x16b6800085bda000,0x387e8000153fa14,0x901ee4082407b90,0x20901ae4102407b9])) (L (p [0x4040afa,0x8002862fa000118b,0xe8000863fa000418,0xee800012bfa00012,0xa3e80008a9fa0017,0xabe810102aea001,0xabe8105462fa08,0x1518ae802542afa0,0x4152a3e8002c1f5a])) Z Z Z Z Z Z) (N (L (p [0x20c0b3a,0x8c0042cea0c020b7,0xa8005c2dea0c040b,0x6a800402dea00023,0x97a8000011f90073,0x1be400142df9081,0x601ea4002c2dca00,0x163a7a800202de90,0xb04f6800249ff9])) (L (p [0x210ba,0x800011dfa000615f,0xe8000457ea000115,0xba8000171fa00040,0x3ee8300809ab0004,0x15fa8000111fa000,0x62f6e80008bdea00,0xb0ab6830082afa0,0x2020aba830102aba])) Z Z Z Z Z Z) (N (L (p [0x20c1036,0x8c00440da0c02107,0x68080841ca020210,0x328005c41da0c041,0x668101041ca0010,0x107680004bada000,0x22ef680000e9fa00,0x1603fe450042cea0,0xc010b3a8c8042cea])) (L (p [0x38fe,0x8000506fa00015eb,0xe8000436fa001910,0xbe8003042fa00181,0xbe800050efa0001,0x343e80004e2fa002,0x143be801a042fa00,0x2138be800080ffa0,0x210fa8080842ea])) Z Z Z Z Z Z) (N (L (p [0x3246e,0x4102007aa0042046,0xe8080c1fb9020307,0xae4280c1fb910030,0x7ee4002807f90001,0x1fe4000406f9000,0x2fe4000807f900,0x401ee4500440da0,0xc0110368c80440da])) (L (p [0x5ff68000025fa00,0x127be800040efa0,0xa10be8001842fa])) Z Z Z Z Z Z) (L (p [0x20307be,0x400141ff9080307e,0xe400201ff9000b01,0xe68500406ba32010,0x1ae8080cacba2201,0x1ae8501406ba020,0x501ae8080807aa02,0x201aa8280807ba0,0x1701ee8090806ba])) (L (p [0x102be,0x8300807ba020201b,0xa8001405fa000315,0xfe4000484fa00050,0x26e8101007aa0010,0x1ee8000811ea020,0x30abe4100c2bf908,0x30aee400202bf90,0x3fe4300c1fb9])))
def p10u3d4 := pageBank E 9 83 39 (N (L (p [0x20481fe200,0x80903ec70080809d,0x11010b412c200123,0xb5a40160901f448,0x3012035880880412,0xf100a02825e20020,0x504bc48081203708,0x280813f10050202,0x7628080901e84040,0x1203d880102013e1])) (L (p [0x22ff200,0xa040b6a40002416f,0x4800000f9da00101,0xb5940160901e648,0x81203d490102406,0xa90011680d320042,0xd01e64000f809e90,0x4813f10010493,0xde20020903bc4004,0x12837880082436f1])) (L (p [0x580fb200,0x20c01ae400022017,0xc8000280af900000,0x815f20020201ba40,0xa02fc80001409,0xb90020200f520001,0x1ee70080820c50,0x808baca0000004,0xbf2000023a7a8010,0x2c07d480000811e9])) (L (p [0x28aff200,0xa02026a8010062bd,0x480000d11b900004,0xafd2808030aea40,0x81015f48000040e,0xf90000101ff20000,0x403ee4014080fdc8,0x9a006b90050580,0xd340008e01ee4004,0x6485c80002091b9])) (L (p [0x20201f5400,0xc0415ea8018045ed,0x56010102aaa00005,0x8c5b40040418ea90,0x102a315500022c2a,0xf90000903ff20080,0xf03ee7008080f950,0x600c42b90000888,0x5f2000010dbe4000,0xa0b6d00001442f9])) (L (p [0x5f768000,0x412f50000ac0ff9])) Z Z)
def p10u3d5 := pageBank E 8 13 39 (L (p [0x4857e900415,0x81f5200a0415ea40,0x80807d480001416,0xd900501013520000,0x2097a4000f803cc9,0x10b406890020902,0x7c28080903e84014,0x160968d0101013a1]))
def p11u2d0 := pageBank E 13 1 9 (L 0x1fa)
def p11u2d1 := pageBank E 12 31 17 (N (L (p [0x59fd,0x17e877f453fa66f,0xd027e8eff467fa14,0xfd2c7e9f7f41bda6,0x7fd147e8fff407f9])) (L (p [0x20fe82bf44dfa06f,0xd0f7e8bff527fa01,0xfd00be893f49dfa4,0xfd09fe8dff447fa])) Z Z Z Z Z Z)
def p11u2d2 := pageBank E 11 202 26 (N (N (L (p [0x1301ee4d,0xc07f92301fe56407,0xf90201fe47407f94,0x201fe41007f90401,0xee45007b95801fe5,0xf407f90d01f64a00,0x7f90801fe40011f9])) (L (p [0x109be80,0x6dfa061bfe8786f,0xda0040fe81847fa0,0x111fe80446fa0028,0xfe818b3fa001f7e8,0x7cfa19017e8003,0x3fa0a017e8084dfa])) Z Z Z Z Z Z) (N (L (p [0x11fbe80,0x87ffa4101fe42807,0xf92601fe41807f91,0xe01fe4bc07f99301,0xfe40407f90101be4,0x9007f903257e4140,0x7f90002fe50007f9])) (L (p [0x1123e80,0xd9fa000ffe8003f,0xba002d7e8289dfa0,0x1277e8049cfa0058,0x7e80481fa01203e8,0x99fa00597e8282,0x7fa0609ee80427fa])) Z Z Z Z Z Z) (N (L (p [0x106b680,0x81bda1d06f68101b,0xda0133be808cffa0,0xa147e81851fa001e,0x7e80078fa40147e8,0x7451fa00177e8105,0x1ea0a1ffe8047ffa])) (L (p [0x120be82,0x803fa0a00be8044c,0xfa0600fe81802fa0,0x10f3e8bc02fa0135,0x3e86402fa01063e8,0x6002fa011c3ea080,0x2fa01113ea0002fa])) Z Z Z Z Z Z) (N (L (p [0xa0a7e81,0x829ba010a7e80428,0xfa020a7e8001dfa0,0x77a818b1fa001e,0xfe8007afa00567e8,0xa4fbfa004f7e8281,0xbda0606f68041bda])) (L (p [0x631fe80,0xc1fa0a037e8180f,0xf90003fe4008ffa0,0x22fe80073fa0053,0x7e86403fa01067e8,0x19fa1800fe8007,0x1fa00117ea0003fa])) Z Z Z Z Z Z) (N (L (p [0x87e81,0x3bfa411dfe82877,0xfa000c7e80477fa0,0x11dbe80877fa001a,0x7e42867fa0119fe8,0x466fa3719fe88c6,0x7fa0219fe80065f9])) (L (p [0x13fe8004fea0064,0xfe82817da0005fe8,0x17da0030fe8284,0xcfa0056fe800d3fa])) Z Z Z Z Z Z) (L (p [0xa027e89,0x809fa06027e81809,0xba1e027e8bc09fa0,0x1027e80408fa1a02,0x7e86808fa04127e9,0x9fa23027e8080,0x9fa02027a84009fa])) (L (p [0x60efe80,0x43bfa010ebe800ff,0xfa0012fe82853fa2,0x90f7e8bc53fa0114,0xfe80452fa0214fe8,0x4ccfa00557e808c,0xdfa00647e90409fa])) (L (p [0x6017e80,0x83dfa2f017e80405,0xfa01017a80404fa0,0x1013a80849fa4e01,0x7e80839fa000e7ea,0xbc05fa020bfe8002,0xffa6e017e84c05fa])))
def p11u2d3 := pageBank E 10 448 35 (N (N (L (p [0x8823f2000,0x8fe4000208fc80,0x410f90004093f2,0x40047e4002608d,0xc8008c11f9006802,0x3f20002047e40004,0x8f4800203bf9000,0x4013720014046e40,0x100dec8002051e9])) (L (p [0x10600d72300,0x101be40470037cc1,0x406f9011100df2,0x2032b3e44402037,0xc8004402f9011200,0xdf2006c01fe4003e,0x3dc8016807f9000,0x15ff20203253e40,0x19a03fc8026407f9])) (L (p [0x20f013d45e0,0x2027a8680404f50d,0x808ea0202093d4,0x40bfa8182004d,0xd0006821fa000d04,0x1f40002027a8000c,0x10dd0000421fa000,0x841f4000061fe81,0x8081ddd000403b7a])) (L (p [0x9b1f4000,0x3d76800021f7d00,0x6bf9000087d74,0x1f316e8003e35d,0xc80000c9fa002702,0xfb4000042fe40160,0x17d0036402fa000,0x933d40001263a80,0x260bed0004c0fb9])) Z Z Z Z) (N (L (p [0x28a3f2002,0xe01fe4105003d480,0x185f9000412bf2,0x5047e4081003f,0x48010811f9000200,0xf720041047e40014,0x8fc8009811f9000,0x3023f2001e047e40,0x5e08fc8002131f9])) (L (p [0x5300ff2000,0x62fe4041803dc80,0x3007b9001c00ff2,0x2201fe4002201f,0xc8090406f90a0080,0xdf2022601be41802,0x37c8087806f92f0,0x80df2026a01be46,0x402037c8083006f9])) (L (p [0x180081174000,0x6026e81834045d00,0x7c09ba0000197f4,0x4c027a8184604d,0xd00010a3fa060101,0x3740202027a80404,0x4750c80809ea0a0,0x1013d40426027a81,0x80404f50300809aa])) (L (p [0xc831f4000,0x1573e80002917d0c,0x418ba000c031f4,0x30010dbe400021b7,0xc8003070fa0000b4,0x5f40001503e80002,0x9f7d000050cf9000,0x6089f40001673e80,0x2447d0000488ba])) Z Z Z Z) (N (L (p [0x20a00f72000,0xe01ee4001c03d480,0xf407f9001e80df2,0x52c7e4015803f,0xc8027807b90a0680,0xfb2020d01f64041a,0x36c800141bd9020,0x680fb2080d01e640,0x7803fc800f006f9])) (L (p [0x1010fdd4003,0xf0bfc8004e03fc80,0x9c07e900001fbf2,0x140b01f64001603f,0xc8002c07d9003080,0xff2142601be4015a,0x3fc801a407f9000,0x17f2004701fe40,0x8a03dc800e407f9])) (L (p [0x1010a7d4020,0x214ba8005217f900,0x554fa0101199d4,0x697e8004e04f,0x50000149fa000581,0x3b4000403fe41808,0x7dc800100fb9002,0x3813f40045026e80,0x7204f50300408ba])) (L (p [0x831f4000,0x10dfe428020b6d00,0x416da0000985f4,0xa063e8000207f,0xc80004c0fa060083,0x1740c0103be40002,0x77c800048efa000,0x915f43201163680,0x22c6d00004eefa])) Z Z Z Z) (N (L (p [0x1a0200d72082,0x401ee410064adc82,0x81007b9000281372,0x460401ee4080803d,0xc8101007a9100200,0xf72001001ee4103a,0x3dca101007b90a0,0xa00f72021401ee40,0x428035c8001429b9])) (L (p [0x12837b40c0,0x406e6808080de500,0x401bda010119dd4,0x2803fe4000c3c7,0xd002c478fa000032,0xff40006177e80000,0x17fd000b83b7a060,0x20a354002e027a80,0x163fed008087fea])) (L (p [0x60980b74021,0x3013a8000010fd00,0x86dea000987374,0x1d03fe404441d7,0xd00000f7da00002d,0xbf2000612fe80002,0x25f5000044aea001,0x482fb400291cfe80,0x4521e7d008a470fa])) (L (p [0x16ff4002,0x72dfa801a627f500,0x177f9005082fb4,0xc705f6800008cf,0xc8009816da000017,0xff2000605f6800c6,0x7fc8001825f9000,0x501ff2001203fe40,0x12fc80000abf9])) Z Z Z Z) (N (L (p [0x1280ff2024,0x201be4980803dc83,0x1007b90002813f2,0x800401ee4080803f,0x48004007f9000002,0x3f2820401ee42808,0x3dc8f01007b92f0,0x200f72020401ee40,0x408035c8d01007b9])) (L (p [0x30f5f400d,0x81ebe800008ffd00,0x157fa00001dbb4,0xd03f6428020d6,0xd030041ada190083,0x5b4020c06b686002,0xd6d030081bda010,0x103794020206b280,0x2e0ded008741ada])) (L (p [0x127009d40c0,0x20e6e804041cf500,0x80838ea0000871f4,0x2af013a8003217f,0xd008082fea010105,0xdd4000a0bfe8000c,0x17fd000042ffa000,0x85df4026e017a80,0x4dc0275001b82ff2])) Z Z Z Z Z) (N (L (p [0x2f0100ff2020,0x201fe4040403f480,0x80806f9010100dd2,0x42401fe408064af,0xc8280807f9000280,0xbf2041c01ee40038,0x3dc8005c07f9130,0x100f72021d01be40,0xfe03fc800143bf9])) (L (p [0x180085174021,0x4113c8180414dd00,0x80828ea000010ff4,0x6076e800020ef,0x5000041cea000103,0xbd40000157e80014,0xef5000181daa001,0x803bd40030073a80,0x540ef5001600ff9])) (L (p [0x101079d4001,0x900be804040c7d0c,0x404fa000089dd4,0x3201013a804040c7,0x50c00404ea01010e,0x1d50401013a80404,0x22754000404ea010,0x1091d400020ffe80,0x41fdd00008b5ea])) Z Z Z Z Z) (N (L (p [0x284f72003,0x601ee4786e03ec80,0x20407f900028dff2,0x22301be4000a23f,0xc8014407f9001f00,0xff2003e01be4000a,0x59fc8c80807f90a0,0x100ff2042601fe41,0x80403fc8107807f9])) (L (p [0x1118cdf4020,0x219fa80404337500,0x2865f900008cbf2,0x1193e4006e32f,0xc8008c65f900010c,0xbf2001405f680028,0x7dc8000075fa000,0xa08be40c010a2e80,0x23a7d0000074fa])) (L (p [0x10b3b4000,0x23bfe800040bed00,0x8d3ea060118fd4,0x2307e8180407f,0xc800080ff9000013,0x7f4000222fe80004,0x39f50000819fa060,0x809f40002067a82,0x80202750300404ea])) Z Z Z Z Z) (N (L (p [0xa0280df2020,0x501be4000aa2fc80,0x1529f90005017f2,0xa02be4000c057,0xc800143cf9000081,0x7f2000102be4000a,0x247c8090006f9002,0x600ff2141301ee40,0x42603dc8084c06b9])) (L (p [0x12813d4000,0x4dfe8004e3bf500,0xec17da000006ff2,0x1800be804760c5,0xd0006005fa01010e,0xdd400411a7e40014,0x34fc8000469f9000,0x8d1f200002e7e40,0x434fc8002c67da])) (L (p [0x1bff400b,0x200be81802135d00,0x4defa006d805f4,0x213351e86002135,0xd000186dba001b81,0xff2000005f680046,0x7fc80004a2fa000,0x1e7f4005903fe40,0xc3e7d003687cfa])) Z Z Z Z Z))
def p11u2d4 := pageBank E 9 406 42 (N (N (L (p [0x5e0204,0x7a400102131e9002,0x202047a400004405,0xe9000408127a4001,0x7011a90000080bf,0xa400980811a90000,0x25047a400004409b,0x9000408026a40000,0x4011b9000414046a,0x40000201da900040,0x806f240000b811e9])) (L (p [0x50b,0xfe410980806a9000,0xa13016e40010d807,0xa900007b01f64000,0x1fc0af900022501b,0xa40000144bf9000c,0x5022e402601007a,0x9084c0401ea46010,0x1007a9000a02027a,0x400000811e9004e0,0x401ea400029007b9])) (L (p [0xe03,0xee40030041caa003,0x1072a80030081d,0xaa000006156e8000,0x454ea00000b077,0x280000380fa9000c,0x30072a80588c01ca,0xa000c2a076a80000,0xc054ea00003d03be,0x40000f56af900000,0x60fe40000481bd9])) (L (p [0x109,0x7a4000004bef9000,0x20c03ae4000004aa,0xf90000013abe4000,0x3058da00000146b,0xe400c00424e90002,0xc0dae400004436f,0x90002680dae40000,0x424f90002120dba,0x400000424e900000,0x15d3e400000578f9])) Z Z Z Z) (N (L (p [0x20c04,0x2e400004402f9000,0x1f046e40000013b,0xf900004c047a4000,0x4427b900000828f,0xe400004405f90002,0x2047a400080810e,0x900001c046e400c8,0x811e9001402047a,0x400109811e9000c0,0x2047a400107811e9])) (L (p [0x41f01,0xee400116807e9000,0x22bfe400126407,0xe900000552fe400c,0x81404f9001405013,0xe400301404f9000a,0x20f3e400081404f,0x9000205013a40028,0x848f904041c01ea,0x410107006a9000a0,0x20e6e400087006b9])) (L (p [0xa2e,0x3e4000004b8f9000,0x2021a3a400017005,0xf900000b19764000,0x88c64f9000202197,0xa400080864e90000,0x14096e40008500eb,0x90000441d2e80008,0x5036b900041403ee,0x400000874ea00000,0x621ee800000486ea])) (L (p [0x275bfa40000,0x2d73d900000b03f6,0x40000012ff900000,0x1463e400003016da])) Z Z Z Z) (N (L (p [0xa0414,0x6a401701007a9000,0x408257a400280811,0xe9000005026e4001,0x1007a900001001e,0xe400000151f90000,0x27047a400002c11d,0x9000069047a40001,0x1c11f9000039047a,0x40001ac117900000,0xa08be400003011b9])) (L (p [0x3e02,0xbe40010b007d9000,0x40b01f6400001405,0xf900004d01fe4001,0x11407b900043901f,0xa400103007b90004,0xc01ea410103006b,0x9002201013e40008,0x9c06e904040c01aa,0x410108806e900220,0x1013a410109006e9])) (L (p [0xc040b,0xea80080100fb9000,0xc1a082e800300809,0xaa00001003ee4003,0x420ba003001082,0xe80020740fb9000c,0x25026a800000025f,0x90000010dbe40000,0x837f90000271a7a,0x400000199f900000,0xb1a76400083068b9])) Z Z Z Z Z) (N (L (p [0x3d02,0xbe400023c07f9000,0xab01ee40001d807,0xd904180d01a64008,0x8041ad900140506b,0x640008141ad90404,0xd01b240028081bd,0x9000a0406e642020,0x34078900200d01e6,0x400035478f900003,0xc02be40000145df9])) (L (p [0x511,0x3e4000014d8f9000,0x52d3e400982c07,0x9900006f01ee4000,0x9bc06b904266a018,0xe400880426b90014,0x509ae400081426b,0x90000051b6e40000,0x2c07d9000a1e1bb6,0x40002040af900007,0x901fe400035c7cf9])) (L (p [0x41a,0xee40118100fb9000,0x4e7e80010100f,0xb9180202022a9800,0x80808aa00042c027,0x2800102c09ca0004,0x403fa46010100fa,0x900040403ea40001,0x3409ea000445026a,0x860d00808aa00041,0xf026a8000008cbea])) Z Z Z Z Z) (N (L (p [0x14050a,0x2e400081428b9040,0x41401aa400280829,0xb900004301ee4000,0x83807a900020e01a,0xa40000141db90004,0xe01ea40000a807b,0x900140e01ea40180,0x3807a900600e01aa,0x40000141da900540,0xe01ea40003587af9])) (L (p [0x21f01,0xae400019007b9000,0x12bbe400282c06,0xd900000536fe4000,0x14dbe900000553f,0xe400001417d90014,0x505b6400001416f,0x900000505b640000,0x14c2f900000523be,0x400001472f900020,0x5062e400001470f9])) (L (p [0xb0b,0xf6800005c0ff9002,0x60203ee40030086d,0xaa0000120efe4000,0x940ff9000225113,0xa800000097f90000,0x625ee400004809b,0x900004b026e40000,0x10abb900020403ae,0x400081036b900000,0x403ee400d0100eb9])) Z Z Z Z Z) (N (L (p [0x341001,0xae400284009b9000,0x21001ee400084006,0xb9000005086e4002,0x8103bb900201d01c,0xe401281007a90000,0x9b01ee400a02c079,0x900003a01ee400a0,0x8807b100023a01ae,0x40000e806b904282,0x201ac400880428b9])) (L (p [0x182201,0xae400091006b9000,0x13c3e400600cac,0xb900026b019e4000,0x83006b90000112b3,0xe4008804d6790022,0x16336400880520f,0x100001908be40088,0x418b900001808be,0x400004470f900001,0x1113e40001e807d9])) (L (p [0x2020d,0xbe400080858ca000,0x2023bba800080922,0xea0002020dba4000,0x8090ce900040c113,0xa800080888aa0000,0x21afe40008083ea,0xa00041f316a80010,0x7c6bb9000002327a,0x80010700fb918020,0x20e2a980080838aa])) Z Z Z Z Z) (N (L (p [0x85101,0xee410101007a9040,0x40401aa400280809,0xb964040401ea4a01,0x1007a9083c0401e,0xa6f0101007a96804,0x401ea5a0101006a,0x908082401ea42020,0xc95a914040401ea,0x400280809a900081,0x701ea400d04007b9])) (L (p [0x4c0b01,0xb640000280af9000,0x3c7e4000004fc,0xf900020b01b64005,0x3006b900000102b,0xe400091406b90000,0x151be40008b006d,0x900320c01ae4000a,0xb806b900300c01ae,0x40060e006b90002a,0x1ae4000a7c06b9])) (L (p [0x13c,0xba800000113f9000,0x3e03be40000f966,0xf90000023afe4000,0x8bff900046303f,0xa400300825e90000,0x2097e40010480fe,0x9000002097a40000,0x8abf900020203be,0x400080816ca00020,0x2303a80008080ee9])) Z Z Z Z Z) (N (L (p [0x7e02,0x6e40058100799008,0xe0401ee401c81007,0xa9002201022e4008,0x86808b900006501e,0xe4000010afb9000a,0xa2026e4002a5009a,0x9001405022e40028,0x7808b9000205022e,0x400d01408b9000a0,0x4122e400288c09b9])) (L (p [0x20d03,0xb6400083436d9000,0x40d03f640008941a,0xca00080d03e64601,0x101b8a000012147,0xa40000f00ef90000,0x3c423e40000b80ff,0x900082803ea40030,0xb809aa00005b01ee,0x401396c07a90000a,0x813fa405082c0799])) (L (p [0x124,0xbe40009101caa000,0x24424ae400000492,0xb90000011abe4000,0xa5f900021f1aa,0xe40001886bb90000,0x1f296e40000050af,0x90000015a3e40000,0x4c25b900021303ae,0x400084c36b900003,0x603ee400008c25f9])) Z Z Z Z Z))
def p11u2d5 := pageBank E 8 136 41 (N (N (L (p [0x2808,0x80dc4800a2e026a,0x4005010135200004,0x416d908081808548,0x42c04724002058,0x239200013411e900,0x81808d480041f04,0x6a400001277d2008,0x80839a900440404d,0x4800011086e40002,0x1823520000a811a9])) (L (p [0x1a80b6c80020e24,0xaa40012214952000,0x94892a9000002897,0x48000024bfa40010,0x117dd200080824e9])) Z Z Z Z Z Z) (L (p [0x14,0x280b4c80043a01aa,0x40012180d5200001,0x487b90044020e548,0x205072a4005010,0x3b520008a806a900,0xa2adc80160e01,0xe240111803952005,0x141ca900c00a0e5,0x480602a01aa40051,0x503b52000014ecd9])) (L (p [0x134,0x803d4c43402022a,0x40023280f5200101,0xafa900154a04d4e,0x40a02022a5405010,0x115250107808a9d0,0x1404045494040412,0x2a40050205f52008,0x86820b900680a105,0xc802201082e40010,0x28417200289409a9])) (L (p [0xa4d7cc402020e2a,0x4005010db5200001,0x4f6d930140404548,0xa6d026a400002b,0x3f72002a9c09a900,0x1416044c800a4702,0x2e40051c81152000,0x27007b9880404045,0x4840a02022a442c0,0x200f122058100789])) (L (p [0xb8,0x807d480180b01a6,0x400c1600d320009a,0xd20710000222c6c8,0xa6d2dea4000029,0xe9b200084d463900,0x14260b4c80000505,0xb6440c1100d52000,0x808f0e9004404227,0x480046401ea40050,0x10b1b200280816d9])) (L (p [0x412f4800001652e,0x40002e02db20000e,0x892b900082812d48,0x4303ee4001070,0x1d5200083836a900,0x81c07d480002a03,0xee40300701d52018,0x3908a900a81c07d,0x480041206f244040,0x681f120000b825e9])) (L (p [0x808,0x807548404040daa,0x40000112fd200300,0x897a900089604d48,0x4042aea7402020,0x1d520010106ba900,0x102e07d480001025,0xee401a0801d72001,0x100fa900002012d,0xc80021003ae40010,0x806d720128100fa9])) (L (p [0x4,0x4757480020246ba,0x4001011255200000,0x8a5e90008c435d48,0x41f296a40020e0,0x4b521010700ea908,0x8381b548000120b,0xfa40130104b52001,0xd80fa900004a12f,0x4800001492e40000,0x303f200104809a9])))
def p11u2d6 := pageBank E 7 5 39 (L (p [0x80924a9a021601,0x1134040b02224014,0x9a045480282c1c89]))
namespace Cp10u3d5
def R := chunk B p10u3d5 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x21400000,0x4140000000003a1,0x50b1a000045800aa,0xa28168161429a201,0x6400180800b5,0x2115c10a00000130,0x41042a0840240,0x980100012003a1,0x6200481428000030] := by decide +kernel
theorem a1 : R 8 5 (p [0x41040,0x9201202e592c92,0xd0a492d80400a828,0x50420120004c0080,0x9001d084012a92]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk B p10u3d4 p10u3d5 13 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem a0 : Q 0 [0x901604104801e0,0x884120120004c00,0x80009001d0b10021,0x10a2405880410410,0x2104104820822a26,0x2d8804000752003a,0x1620041d42ac5225,0x22562965894ea654,0x485d894aa8b14b6d,0x4a454532cd1396ba,0x956e256a05a04000,0xe8a001000007,0x401001b000000740,0x3a1d0a8761003,0xa11003a150ea0e80,0x38110a00083aa,0x141ac614924928cf,0x396400e9422acf1a,0x925161724b259e5a,0x152b3928a24924ce,0x59451444a82a0f2b,0x815102952b637205,0x2c8dcb4394b90000,0xea02510016a2,0xb02ed4094016aa1,0x6004b2a598010d50] := by decide +kernel
theorem a1 : Q 8 [0x2412448490292,0x1455810a24904805,0xf00904100fa09249,0x12a22724e9292402,0xe903a1c924b2272c,0x2bc1e48e258ad224,0xe430402e8f686bd0,0xd7a0df435e28eb85,0x4054000640019002,0xd09220654a3fd2db,0xa547a953d343d546,0xa4640054,0x248818614b68ffaa,0x8f551ea54e5ba1ea,0xdb49404d68149207,0x2c0a80807a881492,0xdb02a289544a0712,0xd2a96c6e054d0e05,0x238148a40a05640e,0x35451029244ed928,0xa2254c4b48a80a59,0x13968724721252c4,0x12091e62685ba588,0x41041021008000e,0xa400742c40083a85] := by decide +kernel
theorem a2 : Q 16 [0x92,0x445d25e324804eac,0xaeb0507223caac97,0x1144964938310400,0x24027012104128,0x5720c3a201200ea4,0x20115c00c966a149,0x292c887814925b6,0x512156050b0e0453,0x45dcd0f73545c869,0x2e5bf4df40088002,0xa222044466800e80,0x1510001f42801144,0x4088889015100411,0x4488a12da9120525,0x960548924953b291,0x24b2c0a89658e054,0x5e7a1c0a741a5e0,0x53a9204149658150,0x1481492276c0a892,0x25625a5225913815,0x34381488233c0a45,0x4890292c94892495,0x3b29124b2c0a8965,0x8e05405e7a14e834,0xbc08a5b49020a4b2,0x501481492276c0a8,0x9225625a5014b227,0x2a6852208cf0291] := by decide +kernel
theorem a3 : Q 24 [0x1225225329284b,0x2f6ab03af2a258a4,0x961702ad49124ac8,0x9c0a84a589581534,0x2a484b6914925163,0xad892d258a2528b,0x1c4b5896924a6172,0xb52d8acb436a9214,0x1a491292514272da,0xa8962928a6172752,0x4492a644e5228a62,0x5659d53020c25b49,0x20525910f02924b6,0xca242ac0a161c0aa,0x29a8d1773457cd02,0xf2184cb7e9be8540,0x54000640019002d0,0x9220642aa8d31ba5,0xb74a8f5027a687aa,0x8c00004440a8542a,0x854180008150a855,0xa008e82c2a150ad,0xa05e808150a84611,0x5aa61261345a03a0,0xa00000020128,0xa818a1400000008,0x112c03a0220010,0x221518c228025128,0x944b08004128544a,0x8512519881512502,0x74112e159c24b0b3] := by decide +kernel
theorem a4 : Q 32 [0x4924928cf396,0x407e9429b171a925,0x161724b32b2d0a95,0x9c94512492672ca2,0x8a225416dc6e0544,0xa54ac6ec814b52b,0x2db29720020df41b,0xe841d35b80df01be,0x875c5a03a0003000,0xc80011c81010350,0x3d909b34366872d0,0xe951801100054444,0x888cd001d002a20,0x6e850022888111,0x10442a2009108911,0x130858202a092492,0xcfbf927b578b7f06,0xf8b53406fb6da625,0x8b85376c497b6c08,0xb08bb1176c292f0b,0x85c28af1c0838925,0x8af0785c28228000,0xea02510016a2,0xb02acf012802d54,0x2c00965425014a10] := by decide +kernel
theorem a5 : Q 40 [0x12,0x50135a052481cb02,0xa0208ea20524b6c0,0xa8a2551281d6a052,0xd4ec0a9b60523814,0x8a40a056d5635451,0x29244ed928a2254,0xcaa054052c4acb43,0x923909296209048f,0x31342dbcc4020820,0x8112008000ea4007,0x421004e842890160,0x4104808e00881024,0x240009801000120,0x3a1080254242405,0x8804104102240820,0x904104544c5b1008,0xea4007421004e,0x842ac52252256296,0x5894ea654485d894,0xaa8b14b6d4a45453,0x2cd13995a956e256,0xa05a040000000e8a,0x10000075010002,0xa000007e00000743,0xa150ec2007422007,0x42a1d44800003f02,0x2140013a1630a869] := by decide +kernel
theorem a6 : Q 48 [0x120922424,0x8149439604289241,0x204f402410406e82,0x49244a889c93a4a4,0x9027a40e872492c4,0xacb12c5792385643,0x4893920924800a24,0x965890104b561207,0x4865b1196044212,0x40829659405440a4,0x913b64a288953228,0x1c09a962565a1c91,0xc90292481152496d,0x944b53b2db02b274,0xd4df3583cd38f258,0xed06c0e082380001,0x28015114200004a1,0x5114200940544400,0x542a20ac569b4cb2,0x8562b342bb6c2e17,0x229ba6db12c5145,0x56dd81576149785c,0x283a0a2b1712292f,0x4170a4ea45555492,0x481489cb24948926,0x7429d89258959658,0x95312c578954e583] := by decide +kernel
theorem a7 : Q 56 [0x249248290a5b1,0xa2490532c084000,0x902ba41448002e00,0x10a104d4cd02ba,0xd5a0df45be2803ed,0xb6d35358b85c0ae2,0xedb4c2c22ed8abb0,0xbae170b8515e675c,0xaa2e15a6c562822,0xedb6da8b85c08a0e,0x995d95c2a0c5172b,0x81576148785c283a,0xa28b9914dd05d0d,0x30a0c53453524924,0xa65924ca4a45854e,0xc4932ce4ce522599,0x59658152159c230d,0x80581140ab4cc562,0xe4b2d92db02b2d81,0x3f0412482489c124,0x818504920924120b,0x121049020a4b2c0a,0x80a40a4913b60544,0x912b205489625605,0x4d0e052208cf0291] := by decide +kernel
theorem a8 : Q 64 [0x249240a0108121,0x10812d5e092492c4,0x8492192c08532c48,0x842586c96596dab5,0xb1a2acb642e14969,0xb85352c2b5b2852,0x5b57b57b579adf6a,0xe11af43afa6576db,0x5145170b81d34cae,0x4599dc09b813761,0x75c2e14dc28ac5cc,0xe64d170a6e14d345,0x40ce544082818334,0xe8a0ca3353026a40,0xa4913b651244ac81,0xca02962560568522,0xe05248105259280,0xa40a4913b6054491,0x2b2054052c4ac0a9,0xa1488233c0a44402,0x4000980100012003,0xa108025524084c18,0x5823b04e3c91e734,0x3d451020a89d522,0x45954c09aa240a4,0x94db289225640e50,0x14b12b02b42a4c0a] := by decide +kernel
theorem a9 : Q 72 [0x1050a0b2a7e0,0x5fdabc1bf8b7e101,0x743ae80400b817f0,0x4f6af083e49c235e,0x875d6c2a4b16fe69,0x7c93dabc1be28d7a,0x1d75a1432a7e09ed,0x5e0dfcd2f09ed0eb,0xa40a496d90292256,0x40a5a9d96d923853,0x6166a6f9a71fa9ef,0xa0cf60823a4960a1,0x48699e09ed5e0dfc,0xaff09ed01f8ad65b,0x25858d8aa3e286f8,0xaafe2b1dfc13d33d,0x897b6c2c22aba0b8,0x9db6bae176a29ba6,0xa2ec76175c2ab911,0x75c28af0208b4e64,0x572e82eb85d4d155] := by decide +kernel
theorem a10 : R 80 3 (p [0xa801d0a81,0x40000105c0054202,0xd0a1a60be915fa47,0x68c13da92e43f400,0x20a0000053340,0xceb568b7d06fa6d8,0xa03e32c0e4b6492c,0xb605fd96050d9649,0x65819e1172d81d81]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10)))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk B p10u3d3 p10u3d4 83 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem a0 : Q 0 [0x34d36d,0xa1c2ed45da690c16,0x6d08a2e170b85d70,0xb858458751457f78,0xdaedb6bb6daece1d,0xf6735db6d76db501,0x35a809ad02082ba0,0x55281c6a0702686d,0x404168105404d681,0x492072c0a8081fa8,0x81492db02a28a225,0x3896954b20702a6,0x870291c0a4502814,0x822340821b40a07,0x6a81c09a23501e50,0x28150119a0417d74,0xa05034ed5038135,0x96a0206ea2052489,0xdb02a28a22503896,0x914b22702a687029,0x1c0a44104104f053,0x5c107504d518208e,0xdec1c9820d20302,0xf35766e4c13d8233,0x466ca2c145ea7de,0xa2e964d67a66b2c,0x161ea9b3516cb8cd,0x45b3d380b80b9cf3,0x3980b45873935d70,0x17201fce67306715,0x806e0ce6405c8a81,0x3820c8880fc24c1e,0x2b019c925b40a052,0x511c3a49120302fc,0xb62809d00c111a80,0x9ad028185062aef0,0xcd11ab41e544034,0x9134e17628a6a288,0x603017403cfb403,0x4b25dec53ba1c034,0x5301803e01a5db24,0xb24b24a2d905926b,0x45a33ea4ea480fb2,0x3640602ec82c060,0x1e637dea4b2cb20b,0x64d7ab27dfab3afc,0xcfbf575b2e3d6c7f,0x389b2e345eacca8c,0xa8ca8cbca3cca8b8,0xd94654747294e5e5,0x1e652980380d772c,0xb2b8dc72b8e519b2,0x7df2caab97996566,0x5e9b28b9796537d3] := by decide +kernel
theorem a1 : Q 8 [0x5,0x6a89249649151456,0x8aeed524b667620a,0x42acb43916f505f1,0x453dc6d76a35da8d,0x769aefba1aedb6bb,0x5180000aa000003a,0x150ea00000de0442,0x80020ea8506b1849,0x7724f67be7be49c,0xc93d927bc1fa0000,0x378002b2aad0020,0x2ed40005a160100,0x10d50a7b40f01d4c,0x7530180b80cc3c0,0x7535db6c41000200,0x4a80820820445b8,0xd408804015090200,0x110010050a0a0783,0x5306a6080782f3e0,0x3a99adbb6d45d76d,0x2d90dd21bb6bb683,0x3e3a82fa36a2896c,0x96eba5b2db2dabd4,0x6a3e9a6bb2e86cbf,0x7a6a3105a000000a,0xda0ceb044021d105,0x376a00740b555990,0x6a05c2d028b8b57,0xe2dbc5b6bba17c4e,0x78b6d76db92492d5,0x692182fc9682d5d5,0x992d55ab4b28cd66,0xb6cedabda664ed33,0x2769ba3cee6bdb6d,0xb104104104100800,0x260400000900020,0x254a141f41f414f,0x704e1c13993e90fd] := by decide +kernel
theorem a2 : Q 16 [0x20820889100,0x12008010001d4800,0xe8588010750a0843,0x827b05460a6b8343,0x24f65b5188208208,0x208040069480000e,0xa4000800910d0a0f,0xa0fa0a8c14d70686,0x4fa5bf4480b10402,0x34a40820820820,0x8e8800003a900020,0x24434283e83e829,0xee0cab827327d2df,0xa040200001684000,0x740800d8000037,0xa081fd1ed54d54d1,0xc3a39aa98adb0aab,0x5b01554044008055,0x50a8542a2d0e8b42,0xaa90e80064000900,0x820ad27ba4f74d4e,0x94f724e1e939fa13,0x56b6aaaab55176d5,0x6976556d57566d76,0xd56966d575469b41,0x9cf681f8ba9e2d46,0x5e9af8ba1a8d460,0x5a0400000001d000,0xe84001b0032f57a,0xaa693dd1c3a39af4,0x5f42b42892496415,0xa14492496c800064,0x90443c7bc7bc64f8,0xc9f3a3e67714f7bd] := by decide +kernel
theorem a3 : Q 24 [0x1a,0xcd66b3582f90bfad,0xaaed61b359ac1616,0xf5b317507b59838c,0xcd74b467757759ad,0xc7133ff3ef9d9ffc,0x939922b1e60c9245,0x6d04191184c55d07,0x10afc4b61b6370dd,0x4c15ce1c367b659e,0xfd09826b3582088c,0x1041a4109f341041,0x66b041041a7134d0,0x4166b041641d4134,0x36082e904d043668,0x6c1e43657e4b4d9a,0x1b07934374aac104,0x13588c1041a41097,0x3410791182086c10,0x6907f34d3436082c,0x10590770753ff041,0x59ae904d0446686,0xc1e754d9a1b6429c,0xd11b2eb1202c4104,0x123cc41151162209,0x80040000055200,0x40042d428213e0b,0x1b835304e1c1677c,0x4f65bf4480b10410,0x4104744448800900,0x8010001d4800e85,0x88010750a084b827,0xb05460beb827324f,0x65b51882091e6262,0xd88241000800000a,0xa400080085a85042,0x3c163705460a6b83,0x43c4f65b51810482,0x42002080008a400,0x1101040888891004,0x11428281e0a8c104,0xf04f60d0d93dacfd] := by decide +kernel
theorem a4 : Q 32 [0x5b6a2ebb696c86e,0x90ddb5db437f121c,0xed1b5144b64b75dc,0x1bcd865b2db2e36a,0x3887e985fb2e86cb,0xf7a6a3105a000000,0xada1beb044021d10,0x559e0400e816aab3,0x200d40b85a21b651,0x45c6378b6f16daec,0x2df139e2db5db6c4,0x104104134c440200,0x98400001200040,0x4ea42821307d042,0x608ec13993e90fdd,0x34db6870bb51769a,0x430582eab3da1145,0xc2e170bae170b0c3,0x2e1457f78daec26b,0xb09aec76fb39aedb,0x6bb6d8b6d0d71687,0x45a23a0b12d35855,0xdad8969ad622d16d,0xa00183102a150aa1,0x50600020542a1542,0x8023a0b102a25a6b,0x4040a85460e115aa,0x61261345a2d168b4,0x5a23a330edaab0ab,0xb130eda3b8706296,0xc4a3062508846512,0x5198751d18565898,0x75167f4c8b830000,0xcf1020c2a0768500,0x4479102a223ca020,0x442a118456898498,0x4d08cb8395194668,0xb0e589a23bf9e0e5,0x29ca530c729deca6,0x5be53317298ec078,0x39659466e3ddca33,0x962728cdc617eccb,0x28ce571cb1395c7f,0x3f9b363f99f7fcec,0x729f78b45a000006,0x794c31c41285433f,0xa845a2d053299c38,0x29da62e0a6ee6c14,0xca63b15e0c220045,0xd1014c2a0a6a1004,0x29dec40a88530b74,0x40530a8298ac56f,0xb46315bec56630fb] := by decide +kernel
theorem a5 : Q 40 [0x82,0x820826988804006,0x8200000ea4000800,0x9d4850507c1f4138,0xf04760d0c9f4b7e8,0x9016208040068208,0x208208208e89a620,0x3a90002002752,0x141f4141f04e3c16,0x7f04e64fa5bf7621,0xed80436db6d0e02d,0xa33a85a46772c824,0x8040254219517d17,0xd15b62a7b8a19f09,0xcf10f625eda1c2db,0x9d169ceed08a2eb9,0x9175cced08a2db99,0x169cc8b85d7222eb,0x9186d6627ad16986,0xdd437fd8daedb6bb,0x51aec31df74302d0,0x20000000403a0001,0xd0000054000907d7,0xa907d20fa67f4735,0xe8be8a28a28ac584,0x559c2a8b21145145,0x70c22c2a8b6c22eb,0x8b0acc585516422,0xc22b15aa2b908ad6,0x70bb0bb0c2b3175d,0x579d03df7537d9c3,0x96bb3bbecf6fb3db,0xedb615a144924b20,0xad0a24924b640003,0x2492037bbdc93c93,0xc3bc68e2fb8f6ad5,0x12492c922a28ad15,0xddae241492d99c4a,0x21a42acb43a54c8a,0x2fb1b5da4d76935d,0x8edf7435db6d76a3] := by decide +kernel
theorem a6 : Q 48 [0x1358223041041a7,0x134d3446088c1ad8,0x26b05a60b4c9d182,0xd341bccd81820d2d,0x3c5060335a608ce9,0x27545d8cd69837b4,0x1926b4c9d1a0dd68,0x381ac562892512b1,0x4492cb509e614dac,0x713a87fa9882d225,0x12894ca51424ebf6,0xab03a88d44b14944,0x82f85c0a75244921,0xeea644e254279514,0xc4ac0a98970db096,0xd23a92f525ea6b25,0x9aec68ceb325acf1,0x64b5992c3df531ea,0x6b31be3aef06bb25,0xe4d664bd4d7a9ad6,0x763d567aacf55982,0xfe6cbd44623d5176,0x3f99f7eab3d56623,0x11ace49cc9158086,0xe4922aa834c96c25,0xc56b6a83896ed0db,0x786dbdd05c761b5,0xbff4f6cb09ed897b,0x6170ab3d050566ab,0xd3621ec28a2ec450,0x74d85c4b17404525,0xe84b058a4bc2e141,0xd212de141d6ace17,0xe4667eb31dacf669,0xb3debeea1dec92c9,0x2c92cf24f3a93a98,0xb92c93936406cf24,0xf2632d98c9d1b2cb,0x28b45eaca2f56466,0x33679679d516ceac,0xeac3679d446234df,0x4d9db1bb61716c55,0x74141d36d8514557,0x228381da1c2a3a0,0xa4e828ac5569ade0,0x4507626873c2eea4,0x5c612da0ce9d0671,0xe830d72db63a6fd1,0x6db45150628a2c22,0xa6e1a45061345045,0x36d1451458618691,0x4d84d14d14db4514,0x562c2c8a0c3a8a0c,0x28314d8458692194,0xf8a0c268a0a0c370,0xa0c525a0dd62b245,0x21c24b15a6e1418a,0x4b8506686e141d2a,0xb8506686e1419a1b] := by decide +kernel
theorem a7 : Q 56 [0x1048201a8d350,0x41000127400312c,0x820218988620542,0x42a0636099f8275e,0x9d78292eb33db3e,0x88208202589a12c6,0x6009000342581000,0x12b40026102a1215,0x275e0b038267e08,0xec1d996cf64a8c28,0x14492c9611740258,0x2100028492492590,0x5f48f48f19fe417d,0xb316a69b628a28a2,0xb16116154590ba28,0xa28ae1845d61545a,0x6116116116154590,0xacc515b228ad515c,0x158b0ace184186d8,0x1760f7db7bbec765,0xafb37d9edf67cefb,0x6da4965896924945,0x8e581492530b95a9,0x6c565a1b5490a0d1,0x2c43c97239199f92,0xf664b2afc19ec9f4,0x4100020002550820,0x820b42b815040200,0xa8c89000daa10202,0x806360c8c18a705f,0x1c1d9db5301b6d24,0x924b2c9d4ca890ab,0x3da9512652db5289,0x4b26732b2c939e66,0x634998f566350f31,0x987aeea603107951,0x9519519794799517,0x1b28ca8e8e529cbc,0xa3cca531070196e5,0x96571b8e571ca336,0x6571caab97996565,0xc72b28b97965169b] := by decide +kernel
theorem a8 : Q 64 [0xa854001502,0x50300a8542225168,0x571a810a8168168c,0x81015010012ca8a4,0xe7499bd2b4f4ecca,0x7b3b5e7c16dcaea2,0xea2e90dd45d46512,0x795da590e9451451,0x251451271edb1fd0,0xe21d174371b1fb8e,0x86cb518742a00000,0x328938180542a250,0xae355200951025ca,0x9128010012a48673,0x184c0734e0363f2,0x9b1f94ce78b6d244,0xa492848cf2c0ebca,0x896292422f85c0a8,0x92254c89c4a8482d,0x2c4ac0a98970a930,0x291d7d49c2f51dea,0x73d6469b3db223fb,0x6575db60703a9d78,0xb85357703c0e275d,0x897b60720b8b08a6,0xe24525ec76daea21,0xf81176a2eb81d447,0xb1570381175c29b8,0x114978915662bc45,0x259a1bccea1de2b4,0xde645d7322ea688c,0x525eacb1202c4104,0x1214f88086268439,0xd8824020000d0100,0x125400300a8485,0x40a4c1727052608e,0xc1d996cf78fa2405,0x882082080962684b,0x1988009000068081,0x12b40026102a1,0x2150275e0b038267,0xe09d783b32d9ec95,0x1882090a7c405b13,0x421cec4820000d08,0x6000024a80060150,0x90a814982e4e099f,0x823b07665b3de2a3] := by decide +kernel
theorem a9 : Q 72 [0x221d444a,0x30440088740240c8,0x440402211088451,0x211012c8867666ac,0xfb34366872a4bcb4,0x307d12874221dc68,0x7400ea206005a062,0x641d003a8009674,0x13b327666acf9343,0x47668d0c15180e80,0xa8004a00c00000c4,0x54019000012f011,0xcd1cd19ba5a74731,0xb30734db16caf301,0xd940240180b65008,0x940229188344b8d0,0x800640019008604,0x1bb334e6699b9ab4,0xe4bd99cce7484e5b,0x5832b0c127135134,0x1965965341965965,0x3419653653449e5d,0x9ece0666f03a1d0e,0x8743a1e2d4600004,0xa00442a2b000004a,0x2d128ae1128005a1,0x540054222542b15c,0xa05668ae981f3980,0xd67c07b329ecca6c,0xee536c72d76d8005,0xa060000e8b43a060,0x9780a819074240,0x2a9674127324e71d,0xeb1e8ecd139a2732,0x7d000004bc00650d,0x81800a8946400940,0x1900800969418798,0x780ccdc06b4e0330,0xf2998794cc3c06db] := by decide +kernel
theorem a10 : Q 80 [0x20502,0x8104468104368140,0xed503813446a03ca,0x502a0233408255e,0x8140a069daa07026,0xb2d40457d440a491,0x3b605451444a0722,0x814b12b02a687029,0x1c0a441041177047,0x6083a826a8c116f0,0x6f60e4c1069018ab,0x9a5b37260fa08cc1,0x19b28b0517a9f782,0x8ba593516c9acb05,0x87aa6cd45b2e3351,0x6cf4e02e02e73cce,0x602d161ce4d75c05,0xc82cf399cc19c560,0xaf82239202e45453,0xc10644451e133956,0x2ab84d28140a4a2,0x2af49224062af96c,0x50a7a01822350135,0xa05030bec53700cd,0x11ab41e544034913,0x4e17628a6a288060,0x313f403cfb4034b0,0xd6c53ba1c034530,0x1883e01a5db24b24,0xb24a2d905926b45a,0x33ea4ea48a3b2036,0x40627ec82c0626e6,0x3c1ea4b2cb20b64d,0x7aa2d9d59d6c7f3d,0x5d6cb8f5adfcfb6c,0xb8d17ab21d75861d,0x88743a8874221dc,0xe9a53e1d0ea20220,0xc00001032000400,0x4b3a0968727666ad,0xb93b347668b3b83e,0x875d61874221d0ea,0x21d088771a1d003a,0x8803002d0310320e,0x801d4004b3a09399,0x3b33563c939a3b34,0x4e60a8c221d08877,0x3a694f8743a88440,0x1800002064000800,0x967412d0e4eccd5b,0x726868ecd1a182a3] := by decide +kernel
theorem a11 : Q 88 [0x3,0x4d34d219a31e8335,0x6686d076b34d669,0xa4331a0d0683adbc,0xcd34375b219a83ed,0x9a8335076b34d6b3,0x2da0f518741bacd1,0x9a0f541cec867fe8,0x3add6d24924b1cb2,0x49424d6a14d8b890,0x524a52b0b94a9665,0x65964b350f4af31a,0x8798d37cc7b331a8,0x7bece1c0620e0000,0x10075000444d602,0xaa841d00454012a1,0x40013a1058c24a57,0x9230e03859338e48,0xec91de0ce1d404d6,0x9506b68140aa5522,0xa0f1b8136d6a026b,0x50135a54156f40a0,0x5020aa500f1b8dc0,0x9a23501bda881510,0x20a6faa53badcaa4,0xa9596054485d81b4,0x36a6d876a0a6a541,0x3582bfe0834b2833,0x4d11823304d60b4c,0x13582d369a6fd38b,0x1e8cdcd9b0b041a,0x71609a09a2306f74,0x80d0663344703e18,0x37b4196b98c760de,0xd0763a4c5f1a0daf,0x2a09af0381c0e361,0xc70229a6daf0209a,0xf2b95355bf1bb634,0x541e14d3453506eb,0xc0e571b95c9be2a0,0xc5b45b702a9af614,0x8785c29b8114514d,0xc292f022e41c283d,0x48a69a1b14dcae57,0x6c0e376318b85c2e,0xb89cae31e055317c,0xaa6bcae3198d37c,0x55d8ad116dc03561,0x781c0ec298f0b85d,0x700c5c7022ea6d8f,0x3209ac55d9638a69,0xa2eabbb1e018b8b5,0xcb1cb5f00c5d4c68,0xb17550135a809ad0,0x208bfa055281c6a0,0x702686d404168105,0x404d681492072c0a,0x808b3a881492db02,0xa28a22503ad40a5a,0x9581536c0a470291] := by decide +kernel
theorem a12 : Q 96 [0x40c19,0xa8819ca82828f2a2,0x40a05625ac09a925,0x8ed944b62b2d0e05,0x64e9a3b34766aff9,0xb43258ef069ae08b,0x7a809ad204119f49,0x38d581052062492,0x454925b6512d4ac,0xb6c0ac9d35c7cd71,0xf355bcdd992c7683,0x3870459d404d6814,0x8140ac4b5813528a,0x28a2062045454492,0xc76ca25b15968702,0xb274d1d9ae1e6c1f,0x9bb3258ef0706e08,0xaf8901604800032c,0x44820820820544a8,0x1588006000090542,0x9023b05ebc11d82,0x9beaecc33ce1c909,0xc05c9cc91544978c,0x92ca4b922b2824ab,0x1380c25acc763b69,0x8eda69be62f430c7,0x4d715751a1108000,0x12c4049029258e49,0x2872c0a48248649f,0xc93f877937f6cf0e,0xe1387429e00004a0,0x544508000128544,0x5080250151100150,0xa882b15a6d0ad022,0xba603d2bc06ade53,0xd994c7653387298c,0xbbedb6815124b2ca,0x28a2a54c8ac52489,0xdb02aa5b15968727,0x7235c1cd18f36166,0xd0c9675f834d707d] := by decide +kernel
theorem a13 : Q 104 [0x32b95c6e37617,0xa6e04537038155a,0x78d54c5f2b8dcaed,0x4c7ab15062ba29b6,0x98be05549e07038c,0x78d14b5f1a29a831,0x8fc0837bd8531e14,0xdc08a6e045158a6e,0x18badb63c08a6e7,0xdc2fbd48a69a8b14,0xd3726810436a026b,0x40828140a25022a0,0xd03813436a020b51,0x405b5d028140a481,0xc6ac09a2351440c3,0x5a881516af1b9549,0xd7ac81c09a1b512,0xd4ac0a9b625414d4,0xae572bb6c63c0e04,0xc76b170b86bc5d71,0x395c63cae3198f57,0x8154d78d31a6f8ab,0xb15a22db95db0381,0x14c785c2eb8062ae,0xcb1c541e018baaee,0xc78062d258e5bc03,0x318baa0dd7806082,0xc5c58e5af8062ea2,0xeaa289248140a403,0xcb32915100e5ed44,0x340cbda061ad440,0x301eaf18e1752403,0x1a01a07201e64c6,0x30ea554a052c0359,0x9453c6340e64d45a,0x941e718c579931a2,0xd14c56fb45392493,0x955504119f924555,0x41915adaa0aaaaa,0x6934936b4afb5c2e,0xb63b898ec35ce1c5,0xfc2624358824e441,0x2081511022090000,0x6408004012002a10,0x3248171f05afc15,0x6f5766a8ef0670e0,0xfa24e4408898d104,0x8001902001004800,0xa8400c9204760b5f,0x82bfead0d51de0d3,0x5c151edb0bb026ed,0xb12c5145c28381d8,0x525e170a0e828ac5,0xc48a6e82e141c4a0,0xdc1d0730e83d9acc,0xebfe69ae6a8cd1a7] := by decide +kernel
theorem a14 : Q 112 [0x28a24924ce594514,0x44a82db8dc0a8814,0xa958dd90296a565b,0x652e46a579a3ce6a,0x6f9bb331be3a0c03,0xc16d80000000ea02,0x510016a20b02acf0,0x12802d542c009654,0x25014a101cf9980c,0x77c07ab01a8780cc,0x3c06db5d803e571b,0x8d36078d35d78dd2,0x8abbd68a6a0e0781,0x344629b4e071bb6d,0xa8a28a6e04537038,0x1c0ed71a2b38d14d,0x41b87e04119ec2eb,0x85370229b8114562,0x9b9914dcc9a8b14d,0xcc8a6e64534d1c71,0x4d359782bb1a32c0,0xecacf80db5146149,0x6b4cf6356076158b,0x85356070a6ac0adb,0x65925b0ebe5b0a93,0xe94d965961cfc2ea,0xb2cb61bfdb1caed7,0x18f4b95dae05535e,0x75b58abbc88abbc,0x4eb33db61d7c0e34,0x5158b85d713b6070,0x22eb85c2eb991566,0x58e2a0f322eb9916,0x92c72de67517536d,0x79904162e175cc8b,0xaea36e2eaa26500d,0x32806a54080c4681,0x6446a26718d3a912,0x92050290e7e87329,0x14932ca650393399,0x52aa50296656654b,0xb540e64d11a941e7,0x6a2bcca9732a5041,0x4d6230410690471,0xcd041e4460821b04,0x1a46fcd34d0d820b,0x41646dc1d411182,0xb35d209b3b04d0d,0x83cea433436c88f9,0xa2365d79506b7950,0x6b781c0e071a2e3a,0x914d34534db5e041,0x35e572bb6c68b853,0x71a29b81cae372bb,0x562a0c5b45b702a9,0xaf6148785c29b811,0x4514dc292f022e41,0xc283d48a69a1b14d] := by decide +kernel
theorem a15 : Q 120 [0x1202c402,0x820811204104820,0x822a262d88040007,0x52003a1080274214,0x120707d061608ec1,0xa19275e5b0374221,0x108804924b149,0x2872c0a4824861de,0x567c55fb578e7905,0xe13874db58a44a44,0xac52cb129d4ca890,0xbb1295516296da94,0x8a8a659a2732b52a,0xdc4ad75417319d7e,0xbabd686bb02f02d0,0x2000000074500080,0x3a80800150000,0x1f70104d4cd0ffad,0x5a1da39a4171409f,0x6c0e2afdb654c675,0xe2e149787fc53703,0x81c63db2aae16114,0x9780789570381c63,0x318f7e318a5af8c6,0x29a688f026311ec2,0x98f0a4bc48a6e045,0x158a63c03318efe0,0x5514c79f62b7d8ad,0x629a4b0d8a698c4,0x6208001004048208,0x1516a043a2080008,0xa400110013a10a0c,0xf783e829304760d0,0xc93af2d9ec0003a1,0xd0a8761003a11003,0xa150ea240000fb81,0x10a0009d0b185434,0x93e93331af859273,0x243dc91de0c07d24,0x924a33ce590fba50,0xa6c5c6a494585c92,0xccacb42a56721d74,0xaf318f798f566330,0xf31a87bec05c06db] := by decide +kernel
theorem a16 : Q 128 [0x2061ad02a28a2,0x881881c8a47020a4,0x9658140a4963b651,0x2d8acb4381593a69,0x579ad9e6c2cd3992,0xcebf06fae0a8f2b8,0xdc09ad3c69ad9f8d,0xd2e555c68abbce8a,0x6a0ec7813481f02a,0xe071bb6da8a28a6e,0x45370381c0ed71a,0x2b38d14d41baf026,0x88f6175c29b8114d,0xc08a2b14dcce0551,0x4dcc8a6e64534d11,0x8a69a2348140adaa,0xc6a8a2052489db25,0x1444a99540a80a58,0x95968724723489cd,0x859a3b3687a9d7a6,0xc13c1f5451453229,0x1c09a92596050292,0x58ed944b62b2d0e0,0x564e9a3b34766aff,0x9b43258ef069ae0a,0x8d240a052c924922,0x76c0a89240e4a029,0x6256054d0e053b81,0x489be9b7334766d0,0xf5f536a3054624a5,0x8824123cc4d0b6f3,0x1008208204480200,0x3a9001d084013a1,0xa0fa090f830b047,0x60d0c93af2d823e5,0x71b8d3489f1a68ef,0x1ba515779d14d41f,0xb813487f038ddb6d,0x45145370229b81c0,0xe076b8d159c68a6a,0xc77813469f6175c,0x29b8114dc08a2b14,0xdcce64d458a6e645,0x373229a690b8a69b,0xe8901604104841e0,0x881024024000980,0x100012003a108025,0x4240ccc10982dae0,0x8ec178f2505cd03f] := by decide +kernel
theorem a17 : Q 136 [0x4102a22,0x441200020008008,0x81000812012a8500,0xa5b8296eaaffaab3,0xea99fbaa30546001,0x40002082008000,0x8120a840a01540a,0x15806160c2d558f5,0x4cfd585a27be93f5,0x20524b2c0a89240a,0x5a2a92056d81512d,0x6ec0a90ac0a74d4b,0x7a6174d13d267e4a,0x8cdf41498a28a2c2,0x2c22a84102c14514,0x5161845845508205,0x88609250810a4e14,0x9c2adf0acf8ad270,0x9c78a93152628a28,0xb08b08b0822c1451,0x58b08b08b0822c84,0xb1e1d45461161045,0x24562b15a6c51582,0x2b4dc2eda934b72d,0x75ff76f5b72d7499,0x6b9c7bed26fb49c3,0x963c22b90c15c29,0xb15c22b845708ae4,0x305708ae115c258f,0x21045658e58ecc25,0x8e58e2b2d8ad515a,0xc5608ac862b15e2,0x2b158ae45e81cb5e,0x16edeb6e5ae67e5a,0xe67e5ae71efb49a4,0xa026b40a49039605,0x40483d440a496d81,0x5144aa2503ad40a5,0xa9d81536c0a47029,0x13559cd859ab7faa,0xba0c15f2aaec09b,0x6bc6edb1a2e14dc0,0x9b33c0ab81c6edb0,0xa28a6e0702ae0703,0xb5c68b8e34534db5,0xe04135ec290f0a6e,0x453702688c51453,0x73229b8114dcc8a6,0xea4534d0d8a69a1b] := by decide +kernel
theorem a18 : Q 144 [0x12,0x488bd24a964a7f2c,0x9289429b17120a59,0x64966565a1cb1856,0xadd3cc7ab31eacc6,0xb4e63d5beea6036d,0xa8a240a4933964a2,0x8a2054588a83cae0,0x41492072c0a4b52b,0x2b6c4a14d46cccd,0x99a9be6ad398e29,0xd075305b69240a59,0x6054514492276522,0x4903925895815343,0x8953129536366a4c,0xd18f3687afa9b3d8,0x3eedb6c2e42e234d,0xb6db0a2e42e234c0,0x2082082145498a93,0x152628ec53378526,0x2993ef76db6170b8,0xe9b6c28ba8aaeb71,0xedda1c2e149d051,0x58ace745073b0c30,0xe30acd271b7da4df,0x63b2d7a1bed26fb5,0x1aed4628a28a2b16,0x182c84559c228a28,0xae1855141845d611,0x61161445908b08a2,0xb545908ac5728b09,0xe1a61a6181799be,0xd26fb1d96b9cdf66,0x4efb49becc9c486b,0x1041048205444088,0x2400008002002204,0x204804aa14029f,0xe099fab0b5563d53,0x3f75460a8c48200a,0x8408000802020820,0x8151102200204804,0xaa140296eac2d5b9,0xaab3ea99fbaa307d] := by decide +kernel
theorem a19 : Q 152 [0xc0e072a6edb,0x6345c29b81c09b81,0xc6836bc0e3703b56,0x2a0c5a4534db5e04,0x135ed88df0b8d14d,0x41baf03815761487,0x85370229b8114517,0x5c08a6e23f8507a9,0x14dc8314d343629a,0x686c49c8820824e4,0x412081d134044000,0x1a08000020008120,0x12a8500a4c14ff55,0x5bd55b75526ed4c1,0xf441049c881d1340,0x440001a080000200,0x812012a8500a4c1,0x4b7557fd55b754cf,0xdd5182a30a05124b,0x1596402496284014,0x212488bd6496d5ed,0x5ed5ed5e5a7c67f0,0xd4d36d4a41691292,0xcb52a952954ac562,0xb154e21ac710d529,0x242ed4aa96596356,0x42a2199f90c26430,0x992d37c86b4e9ee9,0xef484e905d24e38d,0x243c48653f4b34e3,0x4acf52194f86f1a5,0x66492e921baf121e,0x2b3c4cfccfcb9c27,0xab4df2e7a1a8d478,0xb51c30963c22b853,0x62b8456ac305708a,0xe115a6e115c22b56,0x182b845658e58ecc,0x258ea9638258e58e,0x2b1590c56a8ac915,0x8ac569b158ac115d,0xb01ef4e5aeadeede,0xb3e5aedee5af532d,0x7b9bedb602400492,0x10488bc240e090c,0xb6232c08846237c9,0x3d1dfa479262b3df] := by decide +kernel
theorem a20 : Q 160 [0xb42a2,0x28400e8002a20ae1,0x4015105600742a,0x2215a0c561022b35,0x17a7452be539a2c1,0xe8a07a31b5e76d81,0xe848000400240,0x1893d0020c0040a,0x5705636aba7aa95e,0xa987ab337503c26d,0xb1041041040e8550,0x2811008040150900,0x4031a8010600253,0x5666accd54af54e,0x6ac6dd40f05b7b1b,0xb6158a2ac0a1411a,0x6d921b127e436405,0x4850564058d8ae9e,0x2a4f8a7316362b40,0xfc13d33db624fd8d,0x14562e245db6c2eb,0x85d70b85599638b9,0x91733a8a58e5b173,0x2a8b9921dac5d70a,0x58f334ff5d9cd771,0xb5da4fbb7a07ebee,0xb33489494512d0e4,0x8a4a966d6a265959,0x3393aa2452ccacca,0xca8ad5c6a941e70a,0xf02a5cca99bd398d,0x59cc6733192398e3,0x65ae81ec84f6d856,0x2815dc85056c7609,0x6c96c0549002c6c5,0x74f1527c55bf1636,0x2b8de41fdec19c92,0x4e5580c924560324,0x55576820aae820a0,0xdd11a7fc2e17135b,0x789b7b9c7d4c3613] := by decide +kernel
theorem a21 : Q 168 [0x8249133a,0x12a7050a0905895,0xc2416a421827b578,0x75f187e4e784f6a2,0x502092fa481c6ac,0xa0520524b6c0a05,0x244ac814b52b2db2,0x470a6cccd6d735c7,0xcd78fd5cbd067b04,0x59d205028140adaa,0xc0a80a40a4913b60,0x544912b2052c4ac0,0xa9a1c0a44161e045,0x2d9b1b36166b879b,0x43d593d367b0457d,0x240a09244e092052,0x50e5810ad4920912,0xba482d4842e99e09,0xed5e49fc73d2384f,0x6853d22532922544,0x4ed5274949225748,0x1d0e492589596258,0xaf2449c2b21e48d2,0x6bc2bd6669385ea7,0x3d647afbf33d9228,0xe022022250151110,0x222c34c801d002a2,0xd010a00551358811,0x4420885440122113,0xd2a166661385b23,0xb6525d90ff67d4d9,0xed2a9029215d4ae0,0x54552492276c0a89,0x25960544b13b02a6,0x87029104ffcd8d9a,0x71e6b3f9ad0fad17,0xa6fd07d42d412448,0x2494396042b524,0x120904346f20fe41,0xfc3bc73d49f0fabd] := by decide +kernel
theorem a22 : Q 176 [0x4922774928c82f,0x2c924945854ec4b2,0xca259959685490ac,0xe109c6cc7ab318f7,0x98ccdcc6937dd4c0,0x6db492052499cb02,0xa28944a2c6e52249,0x3960544b52b02a6,0xd8150534534d999a,0x133479cd33731c8d,0x75305b692490396,0xc496924963960496,0x6b49244df85ca25b,0x159621c3810614e9,0x2c764b49f49c2c96,0x7325957e0cf64fa9,0x249137a596552a94,0x48559ec482925b6a,0x52596675ccac8549,0xcf3331a4cc7ab31a,0x8798cc3d775301b6,0xc1041069c4d34d04,0x105907504d25f069,0x24d30734d0496433,0x41e4da5d69feace9,0x5eeb5bfb1b079d3b,0x1b86c26844810904,0x22c164814943b249,0x244ce9258699e09e,0xd5e567c73d2384f6,0x9b6a980b4a989329,0x2cb520a490bb5295,0xa6b6925b6a52a965,0x894ae356a55b8956,0x90e36430990c27ab,0xd790ce7e9ee909a4,0x9254e589d524899d,0x2074392496256589,0x62bc95c2b21e48d2,0x6bcb577f49c2f539,0xeb23d527fe67b27d] := by decide +kernel
theorem a23 : Q 184 [0x12496aa0d20,0xb9245550699dc96c,0xd5956b6a90ddd6d5,0x5b03aaccfd05c76a,0xbd9c6d03fd518a28,0xa28ac584559c22c2,0x8b0514570c22c22,0xeb0822db08b0acc5,0x84584116422b15b2,0x28ac115c861a61c6,0x190acd66bcf1b7dd,0xcdf632e5aed8efb3,0xe77d9edf6db4924b,0x1592c085120a2080,0x12277482890005d,0x8a1f04f6af157e33,0x7d2386a69b624020,0xd041041041040,0x431342194f880000,0x2560006015090a28,0x3230426a84d51daa,0x66edba9d21380b92,0x484384329f9248ae,0xb4d6c1722ce10e2a,0xebc41c566b349b03,0x97384cebc765ce66,0xedba9e2d4628a28a,0x2b161156708b0822,0xc14515c308b08a29,0xed84585662c22c2,0x8b21158ad914560,0x8ae430c2b359b33c,0x6df6137d8ecb5ccd,0xdf7237db6d76db49,0x2489511392749492,0x27f481d0e4925895,0x96258af2470ac869,0x1272d5dfc8de17a9,0xcf510fd477f30772,0x7d02844fe899d13b,0xa22f425e89bc506f] := by decide +kernel
theorem a24 : Q 192 [0x904100404,0x1000004521040888,0x8910002200244214,0x18d8296e0a8c11a7,0x565d9f566a356a4,0xa485755aa5a9249,0x13b6054492cb02a2,0x589d8153429104ff,0xcd8d9a71e68ecd68,0x7d4ebd37e83eec6e,0xdb6a28a2e0450743,0x467b6d70b8dc09bb,0xbae14dc28391358,0x628af326e64d198a,0x6e14185d37941a5b,0xa0c7683d9aecebcb,0x5d03cdf4d21f5102,0x924933b648151440,0xed54492072c09a96,0x6565a1528391a96e,0x6fa6b839bb331b03,0xbed03c151edb6da8,0xa28aee141c0edb0b,0x85370a0e07617514,0x5c29ba0a2bcc9b99,0x35870ba8a0d2dd06,0x3b41ecd76e4e5af1,0xb3507cdf52092242,0x4814943960428924,0x1227f402410451e8,0x699e287dabc3bc73,0xc82f083fa6da9152,0xa2a5444ac54c434a,0xa562490bb52a2496,0xda954a5962563565,0x910e36439190ccff,0x51d90f67e9ee909a,0xa602d52a980b54a6,0x512b156e21a55248,0x5da94ad35b492db5,0x295a5569658948e3,0x56a55b895690d264,0x333fd47643d9fa7b] := by decide +kernel
theorem a25 : Q 200 [0x2b52052,0x49022ab54b52492d,0xb02a2496581512c4,0xec0a9a148ba6c6cd,0x99a3b34cdf53e72,0xdfa0faa44814964a,0x44924a9d94892596,0x544b12b02a02f3d,0xa741a5e0452d9b1,0xb352668ecd68725a,0x4d3611e0a8d20520,0x4140adaac09a9249,0x13b6054492072c09,0xa96256054d0e053b,0x81489b1b36e668ec,0xda1ea75e9b3d83ea,0x48105259280a40a4,0x913b60544912b205,0x4052c4ac0a9a1488,0x233c0a44d3a7352d,0xcd1d9bb3d4ebd361,0xe0a8d440a04165a,0x82a6d4c082924953,0xb605029259605258,0x9596853a0e46c6cd,0x4b735afcdd992dc9,0xd36c6e0a8d251449,0x2676ca2490396354,0x513aa20722ad5014,0xb32b02b42a507028,0xd4b73489cd8d9bb3,0x31c6df681e0faa20,0x502a6d54c09a9029,0x244ed92489590381,0x40a58959685220e4,0x69d39a96e68ecdd9,0xeac0e9b3d82a3481,0x40a0502b6a940520,0x52489db02a02f349,0x12b2052c4ac0a80b,0xcf429105878114b6,0xd2cd8d9b0b34766,0xd0f53af4d9ec116f] := by decide +kernel
theorem a26 : R 208 6 (p [0x15,0x55555aa8ba53f6aa,0x6baaaa8d36aa6828,0xab6aa4aa8aa48283,0x297b4c1d6fcc1d6d,0xd6fc77db5bf6c73d,0x86c2600440015111,0x222334007400a88,0x147a14008a22044,0x44110a8802442244,0x44c2cccc8fe16c8e,0xd939b3eb21de9b0a,0x752240a4b2c0a912,0x492a765224965815,0x12c4ac0a80bcf438,0x14e834bc0a74d8d9,0xa9335c7cd68725a4,0xd3613e0fa9204149,0x6581501481492276,0xc0a89225640a912c,0x4ac0a9a1c0a44119,0xe052269d39a9fe69,0x579a73d4ebd3612e,0xa8d440a04165a8a,0x440e25a981054492,0x4a9db0281492cb02,0x92c4acb42a4c8d8d,0x9a9fe6b5f9bb325b,0x93a6d8dc1f5440a0,0x54522076aa604d51,0x2052489db24912b2,0x702814b12b2d0a9,0x3234e9cd33f35b3c,0xdd9eac0e9b3d82a3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk B p10u3d2 p10u3d3 214 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem a0 : Q 0 [0xa586786385fb0de6,0xcb0b7d1e8d879b61,0xe6c25f260fec3a5b,0x8dc7d371b0d86cb6,0x182fb2fa67b82751,0xa8c09e3be11e8708,0xe7b51a8e02e02e0c,0xe733980b4587011e,0x8e419c911815e6f,0x36b9245423c10644,0x61315441c436496c,0x47e88fda9c8788de,0x7c4673f7d75fb682,0xed05db6ba14eedae,0xda13f9b097c423ca,0x633b416ef3682d76,0xeb3181fba5376d75,0xe6abc4c6eda5306f,0x29aeca6ebb8ba0af,0x8aecf704ee1f5370,0xfa980bbcfb87ddbb,0x87d4db6db0416082,0xc1041071a48610e0,0xfe68208cc105e3cd,0x20b5db0cc607e083,0x8d243319a1bb5e20,0xaec134121e26e34b,0x698279abb3dccdc5,0xdcfdc5dcfdc5ed7e,0x1bdd7db6db71773f,0x9519510779519517,0x1caab4416e36d765,0x195194a7294c1be5,0x5594c19c06bb9659,0x4671366596595572,0xf2ccbd36537d3651,0x69b659ee09ea7539,0x5807cace72b3dcac,0xf7ebf4160be79e41,0x6ab7982f86c37c86,0xf905aac15c36d304,0xf1982fa6237588d8,0x7cbafa7c3ac773f9,0xf787b5fe19cfdf5,0xe1fd5996d665bf99,0x6d37c96c11d365be,0x9a6cb6b32dfcdf69,0xbe57607e9b5da6d7,0x69b59a6c66b319a6,0xfa6b34dacd37cfcf,0x94dfcd37f3e9a6e7,0x73bf636db6dfade7,0xe2fe2bfd7efafdf5,0xfad303769bb388de,0x7da623c5817813c0,0xc4703e188c07da71,0x1e236e76bf6bf797,0x1771771781b7388,0xcf6d376769bb3cac,0x3da7cb6f7a3769f,0x2de5da70369bc3c0,0xf86d3ddfefd703e5,0xcac01e07cb6f7787] := by decide +kernel
theorem a1 : Q 8 [0x148629a28,0xa28a2b161145bd76,0x2cf0ba2eb0e228af,0x8a68a68ac97090e1,0x5dbec55c5319a1b8,0x57683758a635d893,0x8a28ae185765b85d,0x14c70e2298e11615,0xd8b0aec529c2bb14,0xa708ac56e80f362b,0xb0e22b757626f0bb,0xaee1c615dfb1b7e,0x76dbf3b6df9c41e4,0xfce6fcedb0416082,0xc1041071a48629e2,0x8e68208cc105e3cd,0x20b5db0cc624e6b4,0xc360838d243319ad,0x30437882bb04d048,0x7890dcbc1bdaee90,0x9ccdc5c26e2e1371,0x71dc37bafb6db6e2,0xee7e0b05f3cf20b5,0x5bcc4fc361be437c,0x82d5626e1b0db9b8,0xcc17d311bac46c3e,0x7b6daeeefd39df0e,0x66e7f8cef0e1ffc3,0x39fbebc3fab32dac,0xcb7f32da6f92d897,0xa6cb7d34d96d665b,0xf9bed37caec49d36,0xbb7d96d36b34d8cd,0x66334df4d669b59a,0x6f9f9f29bf9fcdc6,0xb34df6d969beda6e,0x77ec6c2613f58ee2,0xfe2bfd613f5fbebf,0x73623f9ba5e8c45c,0x43f46e6f4b777d1c,0x43d2ea5f2702f2cf,0x2cf13e20f13f12f2,0xcf4ef13f32f2ce3b,0x70f81789fcde8dcd,0xe0fe63f36ecfa388,0x7cdbb3ca787fe4f3,0x6e0ee8f9b7d7d1be,0xbb838ee01e2ff26f,0xf00f46f00ef0fa3,0xa379cc05c05f21ef,0x16aaae02c10dc05,0xc0582e73245606f8,0x324915b410644613,0x1580c05e25b0d877,0x86e93c375303779f,0xd9ccf67bf427017,0x173980b45873925,0xd7399273cc8ac0d7,0x6480b9150a70419,0x1107784b8fc56033,0x924b6230e7119eea,0x721e2379f119ccf6,0x7b7584e02e02e0ce,0x733980bc597011e5,0x2e06fc61c0d78c38,0xf375e6c3c59702be,0x4915b427c1087911,0x84c55d05d79e25b6,0x59ed967ba9c87817,0xbcfb2ea3d967bf7d] := by decide +kernel
theorem a2 : Q 16 [0x202e02e730176d,0x2e724b19f80b9273,0xcc8ac04472405c8a,0xaa0e325b3925ce55,0xe6030b7688e0bc47,0x44f2375711c1788f,0x674b3dfa1389c4e2,0x6aba5d2e76ab9d86,0xdcbd57a372fc5b97,0xbada7c3a5c2be6e7,0x71375b8f271375e8,0xe46eaf05e3b7cfd9,0xfa7b7d709f2e37a9,0x2f525ea4b5992d67,0x8b25acc364be7525,0xb7fea635d96d764b,0xc9acc364bc9ebaac,0xf5b1ea3311acec7a,0xacf55986f5e537d3,0xd5661bd697caf8ef,0x237579371dc9becf,0xd67bfdfbfb197599,0x6d665bf996d365b4,0xde4cb69b0d96fb6b,0x32dfcdf6fb2dbecb,0x6fb0d96dbfd36b34,0xdacd37d359a6c36b,0x319fcec6b3f9acfe,0x61b59f29ba5b0e99,0xed1e46eafeb1dc5f,0xecfd7efac27ebf71,0xb8dc692c63f1a296,0xf1a2aa8355e8682c,0x505061bd0d05e34d,0xc6ed85c5b155d050,0x74db6145155c08a0,0xe076870a8e8293a0,0xb85569ade8283a1a,0xb85dd48b8c25b41,0x8c3a0defd06f4e83,0x11f2d9cd37ee21e3,0x76b8dc4bc68ae96d,0x87a1bc8b8a0d97a1,0xc4bf2cf16f2cf16,0xf7cf16e12da6c575,0x36c3d0b6dfe2e29b,0x65e85b177db61451,0x6f155c43141c29fb,0x4385474149d05158,0xaa92f3ce8a0e74b6,0xf385d84b70e3096d,0x37ea6fd73f7a74d8,0x8bfcce69bf5765b5,0x996fe65b4db0cb7d,0xb4db2cb62feb32df,0xcdf69b5d8b3bef46,0x5b6ff4de4d7628e9,0xb59a6d669be9acdc,0x69be9acdc69bf9fc,0xd868b85759b0d36c,0xbf9b0fa627e9b61a,0x6fa69b65a6fa7ec6,0xd46f4feb10f8bfa1,0xfafd80b80b8339cc,0xe602d161c12f3790,0xdc11c833922305dc,0xde673248a8af820c,0x88c262a882ab049a,0x44706e23f60dde9c,0x4752e2339fbebafd] := by decide +kernel
theorem a3 : Q 24 [0x13b207,0x1ff1f765b5bf6fb7,0xdb907777c9e4d978,0xb6ff6ff6ff6b7887,0x65cefa68bb1a2fb7,0x28ecbedb2fa6cb7c,0x7a1f49babbe38ee5,0x5f67e9ee11d46331,0x98cf919f313a588c,0x377be6f77bd1dedd,0x6d3e18cc6713777c,0xdbadc713d1b2e15e,0x41dd7a309c2c6fc7,0x7cb39bebc8fd3df2,0xe67482e905d34e23,0xdf8d243d486aba62,0x60319d20bc79a416,0xbb1e731aac873b0d,0xe203c692198c873b,0xa6778d2bb0198c73,0xc064381e243c5778,0xc8e370df2386f757,0x82f1dc37ecdb7537,0xf6db24b248efb24,0xb3c920b45b6bea4e,0xae5e4b24b2036790,0x18eb98cb6632746c,0xb3ab3ad8d919b3cb,0x3cea8b67567555a6,0xe96c8cc669be9b32,0x38dc8dd5ff635ffb,0xd9fee47eb3dcafd6,0x4964964964945ea4,0xea1b279649c9b203,0x640639e632dea1b2,0x746cb2ca2d919eac,0xa2d967545b3a86d9,0xe75b1a6d9198cf50,0xdb2e3f6669385fec,0x77fb39fee47eb3dc,0xac71d665b5996fe6,0x5b4d96fa69b2da6c,0x365bedaccb7f37da,0x6d76fb2dbec365b6,0xff4dacd37d359a6d,0x669b0dacc669bf9f,0xcd16b3f986d67ca6,0xd869ba5a6e774b09,0xc6c2613f58ee2fdd,0x3fd723f5fbebf4c7,0xa98dcbf56c731ea6,0x369eaf8ffb7c75de,0xabb81bcb8dfea8b5,0xdd8f51b731befeb0,0xee6377f31b5fbbfc,0x17bdba6deddc5f57,0xaf5dc3bebe98dcbc,0xc6e5e63fdfec6bcc,0x6d3fdf2d7717e63f,0xdaeff726e3b31b4f,0xf7cb31b5f98da6bb,0xfd98d76e2e6369ae,0xec66345aee4ddbbf,0x26bbfdc0f966395f,0xec65dbbfd66395ae,0xff663f5aeff703e5,0xaeff7fbf67301701,0x7c8d3c05aaab80b0,0x4370170160b9cc91,0x58086e4922aa834c,0x96c25c56b70185bb,0x437230dda386e470,0x5e3b0decfd3dfa13] := by decide +kernel
theorem a4 : Q 32 [0x36b7556888dd5,0x5a3db75566b8fbb6,0xb4676e94ba2cb74a,0x3d16b771a3db7746,0x6f6dd6b745d46926,0x735d341451451251,0x45124121b5ba3dbd,0x9f6ce6e9f36e73d9,0xf6f6673a8f65fb3b,0x28727f277edb0fb6,0xd6f93d1b8f164bed,0xffa36ff6b771b8dc,0x6e3edb8dc6e345b2,0xfb646ee3d9ece873,0x6f43a1cabece8743,0x8475194ed74aaca7,0x4e24de53a499f164,0xbe439487494e2653,0x5594c95ca6ab21b8,0xfd36b2994ca6d6ee,0x32994c87494c91ca,0x6532990ca6532980,0xf12191794ce67386,0xf74f86f9bf39ece1,0xbf6673bb770f6dca,0x8ca8927ca8b8e5a5,0xa36b71d17ca8ea8c,0xa8ca5324795c6532,0x3f29a26326589d2e,0x595996571cacb32b,0x8e589b28b6437ab8,0xe5399cdd7e69e567,0x3707d9b839cdc1ce,0x72bf6276b89aadc6,0xd6e46f4b55b8fdae,0x26ab71917e6d56e6,0xee3f6b71c4e97137,0x1f89b8e268b65ca3,0x9cc278cef9f4af4a,0xf4af29e73e1fa895,0x8ac4965ac5427953,0x105e25ac7024b0da,0x9882d638a2524a29,0x890be5812586d449,0x2515385c0ab5244a,0x996254514c4ac0a9,0x8870db096d3a4b49,0x92defc9693d4764b,0xd9a6cf6b158a2562,0x892596a13ced5138,0x9d489d4c41692249,0x49450920fcb03a88,0xd44b149443df85c0,0xa75244923bea644e,0x254279514c4ac0a9,0x8970db096d23a90f,0xebea4dd5f56c7d76,0x69b3dc05c05c19ce,0x67301643edce486d,0x6e1b93b842f19708,0x3e32e35b90fb71bf,0xc86d6fdb9078d6f2,0x48a90c1a6b7212e1,0x2e2ae3f883896f1e,0xdbe3f6e99d26eaef,0x8e3bedecfd3db2fd] := by decide +kernel
theorem a5 : Q 40 [0x4d,0x609ac135826b2466,0x86d074b04d60826,0x6e088c1a4132f35d,0x609a1bb5820d262e,0x69a6820ba4135adc,0x13412590cd0d9269,0x2e3eeb8b775c5b96,0xbc7bbaf663b1dc0b,0xbcf88cabe1ae1ae4,0x924327bd98fab282,0x62f0d70d65330f29,0xb9798dd73992720b,0x54a6080e455cbe03,0x152998c065ee637d,0x8ee31dafc76d7f1e,0xefbfb37df1d883bc,0xf953b6c135826b04,0x1041a41307341341,0x5826b04d74a2c1e,0x4da5821b041a4066,0x9a686eb74826b5b8,0x26824b219a49779a,0x4bae31dd65fee2f0,0xb75ecc763b81779f,0x1184d92592593592,0x1b64945ea4ea4b20,0x364d64f2c80cbdcc,0x783d492ef6416c9a,0xd967545b3ab3ad2d,0x935eb63f9ea2311e,0xacc038eeb9cb3f93,0xff7b3fd8eff63b8b,0xf79f958e3daf45ed,0x730f6bb586cb9cb7,0xdadf16e3e5aee3f2,0x3f6b767b5c47dae7,0x7c3711ed7f1eed6f,0x3eef2f2bee3f2bee,0x2f0b0ddadade7ded,0x6e3f6b71f9dfb5c4,0x7bcbbcbbf7967b8b,0xf2ed711efdf41f0d,0xe3b0dc4bbf7bc3b5,0xbccbb4cb1da6ece2,0x36c76988f1657e56,0xf0311c0f86232af6,0x9c4788db9dafdafd,0xe5ca9dc5dd7036e7,0x1184da6eced37679,0x594fb4f96def46ed,0x3e5bcbb4e06f9ed3,0x81f0da7bbfdb7fc0,0xf972b1c781f2dbdd,0xe1d589aaab45c6aa,0xaed71f55566dadc7,0xe8bd5b5ab1389aa1,0xb55174a5ed54d755,0x551a6d54d05156d5,0x4955154904db5dae,0x3ee9ee3e7371f9cf,0x39ecf67b3399cc36,0x135626aaad171aaa,0xbb696aaacd71f555,0x6aaaaaad568ba51f,0x6aa6baaab5b449be,0xd54d05124f56d555,0x64aa8aa4826aaed9,0xd9ce767374f9a79d,0x9cf67b3a59cc4613] := by decide +kernel
theorem a6 : Q 48 [0x10170172,0x480b91587ae0c9cf,0x33980b55c73905d7,0x399cce6454a60832,0x232f64c5602ab84d,0x2239988c26d7f0b1,0x18ec4673f5ffdd67,0xb64964964945b20b,0x24d68b87fd49d493,0xcf6406c80cf1d905,0x80cefcc783d49659,0x6416c9af545b3ab3,0xad8fe7abad971eb5,0xbf9f6d971a2f564e,0x7e31cdbe17fb39fe,0xc6bff63b8bf00f95,0xfb2a32a32a32f28f,0x32a2e3651951d1ca,0x5397947994a676e0,0x32dcb2cae371cae3,0x9466ccae395572f3,0x2cacb8e565172f2c,0xa2d3672f3336785c,0xac772b39cafd958c,0xbfac01cdad9b2fe6,0xdadc5e77cd75c0e5,0xfcd7173606437df3,0x4ebd06fde6bcd06e,0xb7ef787344703999,0xb6b35d669a433a74,0x1a0d06eb34468371,0x734466dacdb598ce,0x7cd81aef266c0d07,0x36f78b735a76b76,0x7219a836ff3506eb,0x344683819ad35d96,0xd0703319cba0ff66,0xb4d070331b7ba0e0,0x643c5a0e070338f4,0x1c0dd7c336b66d77,0x9b6b34e1cd348669,0xbfa0cd41bacd3774,0x1c0cd699b6badcef,0x9ae2f5b99735f7cd,0x71721befbbfead06,0xfde8379a0dd6f399,0x735afeb70b36d66d,0xaddfcdbcd717c1d0,0x79ae2e8381bf797f,0x9ad3b5c4790cd41c,0x379a83759a2341b8,0xb9ad7ef6e5b41b8b,0xbbf9b3bdbfecd6bf,0x41b8be0dfbf06fde,0x4379741c0dc5f968,0x381badb9e1acd66b,0xf0d70170d6ad6e1a,0xc1b5c35c359ae490,0xd5d554104cde4915,0x54106456b7018aaa,0x6934936b8b7b5d6b,0xdae61eb7b31d8ec4,0x7de7cb1c270d70d7,0xd70d6ac4dd559ae,0xb04370670d5e0ce7,0x33919ab137746088,0xc132f92432755060,0x8322aab80c551349,0x249118ec4716e5cf,0xb89ece263b11779,0xf2bff46669e33e62,0x6c334733f19dec67,0x7b31f72f6f769983,0x8cc67137771988c6,0x71371d8d17638071,0xdd8f96fd0bbebd0d,0xf5c7621f1de56ea3] := by decide +kernel
theorem a7 : Q 56 [0x41b5820,0x820a37d209a09b6b,0x4d608208303a693,0x4d75b041a43749a6,0x9b6b04d74d269a6d,0xac119e0f136d78bc,0xdc7e45dade16d6f3,0x4eeaeeaecb90f717,0x9dae168341accb6,0x9b46745fc1a0f068,0x3c1dad07cacd06dd,0xe83c1a0f0683c1da,0xd066b4dacd36dfe8,0x389a6d669b11acc4,0x6dde5b6ef59b7788,0xdbbd15f06f3a584d,0xb3e83e61fd739e93,0xb0fa0f7a77ef09bf,0x784d404d6a026b40,0x8289e8154a071a81,0xc09a1b50105a0415,0x135a052481cb02a,0x280ea20524b6c0a,0x8a288940eb50296a,0x56054db0291c0a44,0xd447365fcdaef34e,0x7ac17a0c0dc13582,0x6b04d609ac919821,0xb25d2c1899a1bb58,0x20820d20a1f9a09a,0x1b043608349fb9a6,0x9a082e904d6b704d,0x49643343649a4b8,0xfbac76eb97f38785,0xbace6d8f05f02ef3,0xe2309a0502810446,0x8104368140ed5038,0x13446a03ca0502a0,0x233408287e8140a0,0x69daa07026b2d404,0xffd440a4913b6054,0x51444a0722814b12,0xb02a6870291c0a44,0xd43734ebcd859a73,0xd5f1d3605e0820a1,0x78284e083a826a0f,0x8282e0dec1c9820d,0x2033ef34b66e4c13,0xd7046608cd945828,0xbd601c145d2c9a8b,0x64d6582c3d5366a2,0xd9719a8b67a681f5,0xce6ff0bfdd0ff6f8,0xfeb02780b80b9cf3,0x3980b45873935d70,0x172203ce67306715,0x87fe088e480b9153,0xe70419113cf84ce5,0x580aae13488c2623,0x999bbc2c463b119c,0xc6de0bdd603e8140,0xa4a23f749224067d,0xf96c51f3a0182235,0x135a05030bec537,0xcd11ab41e54403,0x49134e17628a6a28,0x806033c7403cfb40,0x34b00d6c53ba1c03,0x453019dbe01a5d9d,0x3ccddfcf7ddff56e,0xfe7377f82f7e7017] := by decide +kernel
theorem a8 : Q 64 [0x189af13,0x5929ce4e24e29bf9,0x34d725acc97880cd,0x789ac935e21b7da6,0x7aeeb64b6588c9c4,0x697e037d80cc789,0x2492dbfc925924b7,0xd92d964b2df6484e,0x370ee13d5c7bc3bc,0xdfc3bbabb6ea6e1e,0xdb5144931d24806a,0x94080c37966522a2,0x8a201a8806034bf5,0x4c05a040696f8c70,0xba92069cb32a5495,0x281c03599453c631,0x5e64c68b453c68ac,0x879934468a74aac5,0x6fb45349ccddfcdb,0xddfdd7ddfe46efe9,0x393fa982082086c1,0x69052bcd04d0d82,0xb04d609ac106901,0x9a683c9ac105905a,0x7a834826cec13436,0xf3a90cd1182c334,0x474bae073371785c,0xcbfe0673f646dee,0x7b1184cd34d34964,0x32da53a4fa0cd418,0x6cd059a692c865b5,0xda0d566d6cd0dd6c,0x966becd419a83119,0xa332d92cb78b3792,0xd86c97cbec86fb65,0xbed25c27337ef09b,0xf78ee19dd3d27237,0xef73f71773f86b86,0xb83386b55e70d60d,0xae1ae1acd724891e,0xac064911de2b0d60,0xdae48a82e020aaa8,0x20a0edb5c2ed70ba,0xdc2eb734eeaeeaef,0x390f0984e1ae1ae0,0xce1ad589c3582238,0x6b833891f067399c,0x8cd589ccd8223993,0x9245603245557010,0x557410d828cee88d,0xd5c477385c2e2736,0xf137577a790f49fa,0x90e8fe33e6274b11,0xb2c67cdeef7a3bda,0x37dec663389bbb8c,0xc468b89e8c47c345,0xa2fe8e33e33e1742,0xefaf36efaeeaef4e,0xa349a8e4477924bd,0xc05c35dee1fd580c,0x921ac16ac0649017,0xd6adee020355cbd,0x105a60356b68aac1,0xb580e76dde8c2e45,0xdf7e16fbf34efbee,0xaefbf0ba3fa9a4fd] := by decide +kernel
theorem a9 : Q 72 [0x92,0x4914de02e297aae8,0x2cc90d60b4618d47,0xc072405c19ab7b74,0xc65355cbd104079b,0x56268aac1b580dcb,0xe77bb31a3339177d,0xf8c77df39befc6df,0x7e6747f04fefa69a,0xeb34d21a93a0d068,0x3344683b59a1b34d,0x31a8f9abb3606686,0xeb6433506dfe6a0e,0x66a0ed66b8d765b,0x419ad341dacc6a2e,0x838190d06d3c1bce,0x6722efdf16efde73,0x8dd33d07c13c0c27,0x3998ce2633e627c,0xc4d5623758cf972f,0x767e736e5f6372f8,0x98ce263311f0c676,0x319ced1733bbf99c,0x63f2ce7cb09be7c6,0xe6704e69a69a4350,0xf41a0d06f335076b,0x343669a6335766a0,0xe066a0da66b4c866,0x341b7fa0d066a0dd,0x668cd765b4198ec6,0x83b598ec78379d2e,0x6722efdf16efdf3a,0xf1bb47a0f99c0e0d,0xe07ec35c35c0d8cd,0x41e1ae0ce1add75c,0x359a1bb5c11c9244,0xf7761a1b81b92456,0x32455c7ed04155d,0x4141baeb09bae45,0xebbe61dd739e9391,0xbd3d4c361350135a,0x809ad028144a0720,0xd03813436a020b51,0x440829240e581514,0x40c35a88151273e3,0x72a924c759038134,0x36a25a9581536c4a,0x829a95353fcd099a,0x70e6ba7a4e4683a9,0xa80f2a026b40a050,0x281c4b40e04d0da8,0x82d40795014f740,0xa05028140d389681,0xc09acb501cda8a28,0x8151538a6fe375a9,0x25960544b1ab02a6,0x8762ab5ba82a53a5,0x4d499a9334b9cd74,0xf25a4dcfea60f20a,0x7782082092c13596,0xd2c145837b04660,0xe4e919e38bc9a6b9,0xb635de6c104060be,0xc1352bc1cdd249ad,0xfe49acb07464b7d9,0x2d96dff20e0e8df6,0x93f4e8d271b37f2d,0xf877a1c3ba4d46a3] := by decide +kernel
theorem a10 : Q 80 [0x37b0436086,0xc46b3e0f348cc10d,0x9aeb04d6686ed608,0x20834e269a686c10,0xd820b20ea09aaee0,0xd209ae3e09a092c8,0x6683c9b4bae66eb9,0x1797fad7759cdefe,0xd1defe93c361304d,0x6086c111826b6466,0x88f56f704d6688e,0x60821b041a565cd,0x34d0410595870750,0x446688c111d209b3,0xb04d075219a08ccd,0xa6073309c2e072ff,0x339fb44edee7b11,0x84c135821b05a608,0x8c11182c325d8c1a,0xd9acb11820820d38,0xac79a5b37260bcc1,0x5907504d56f0697,0x4926f6c935960b0c,0x969b35964b0d970a,0xe6aa792c3b1c6d27,0x733af8b7b19cec74,0xcfe9ed97ea067281,0xc436a2c512965d12,0x9d51538ac7e25ab5,0x28140a0619ff14d,0xd89a1b56820b4925,0x8d385d8ab524afeb,0x2cacead4b10d6c53,0xba1d890f169dca8e,0x9d2584c96133a71d,0x92ce64b91fa7b513,0x2806896561d00d4a,0xa265530668164378,0xc69d492495fd5281,0xd0e652292069cb33,0xaaafa95254a0732b,0x32a5da8af32a5c68,0xac87993436a5a557,0x9952a4e166339f31,0x9ccc72331fadde7b,0x4157704d6088c16,0x983482ade6c0c107,0x91182086c1069567,0x34d3436082c10595,0x5f07504474826cec,0x134360f3a90cd0db,0x2aae686d06eb81cc,0xc270b81c5bc0ce7e,0xd33b7b9ec4655e0d,0x6c105a60820b20aa,0x7a0d560d6c1e6b60,0x820834aa39a69a1b,0x416082c83a82686,0xc119d2c9b3b34d0d,0x83cea433436cb2e0,0x7338377a7818ee06,0x738377ff6f7f447e,0xc69c35c35ce5d53f,0xb6b6088f10dc924e,0x416ada0e3245378e,0xc527c645557692d1,0x55d04364aad43dd8,0x9c6e271b99c63c4c,0xe7138dc6e09c26db] := by decide +kernel
theorem a11 : Q 88 [0x2aad6c0555011002,0x15542a150a8b43a,0x2d0aaa43a0019000,0x240208114b07d2b1,0xf4af3d29be4993d2,0x4ce2de13ead6d555,0x56aa2edaad2ecaad,0xaaeacdaedaad2cda,0xaea8d223b581d7ff,0x16bbf8b4d73ef31f,0xc592f8b384b8a28a,0x28ac584559c22c20,0x8b0514570c22c22e,0xb0822db08b0acc58,0x4584116422b15ca2,0x8ac115c861a61c61,0x767fd4fdf699efb3,0xf6ef2577d8f3bec,0x55df6bef8e24af79,0x38938af3e4d77c96,0xb32586f105920327,0x127919e24b5de2f3,0xe49c406b7e037d80,0xc9623018cc92496d,0xfe492c364f24b7d9,0x3cf2fb5d77dbac27,0x1b877099ef8ee1dd,0xd3e1de46dba9b87b,0x6c000055000001d0,0xa87500005c702214,0x13a1630a869257,0x3c95874c74772493,0xc91df256bf060ee0,0x2e38002b2aad0,0x2002acf0000b42c,0x2002942155fd4dc,0x6b7e034bf019e38,0xc91c06b4ebb06f1,0x400080012a02082,0x81116e350220100,0x5420500044004a84,0x8152f056dc14b704,0xefc123f018eb9a0c,0xec92c92b5ec92c92,0x8bd49d436e5fbb24,0x16c92c80d901ad39,0x8cb6630d93cb2cb2,0xc8cc47ab3aa2ec6c,0xb3aa2d9d436cf3ad,0x8d37a88c469bedb2,0xe3f6669385fec77f,0xb39fee47eb3dcafd] := by decide +kernel
theorem a12 : Q 96 [0x1202,0xc410410411d11122,0x24002004000752,0x3a108027421416,0x9705a1c148f050fc,0x128f2483cb61ae0f,0x20b47828b05a1c14,0x582c32791982cb25,0xd8c1a582f3e41041,0x69c583cd2d9a1b0,0x416082c83a82688c,0x119d249bdb24d0d8,0x3c92d364f3c9acfe,0x4b0ec71b49baba1b,0x8eec7b3b1be3fa7b,0x65fa2082479898b6,0x20904002000002a9,0x2002742141677,0x597c14ef04d3c12,0x87c481cb619e0412,0x813200104000452,0x8808204445888,0x24421416570521c,0x142f059bc127f647,0xfd6618e208208891,0x12008010001d48,0xe842009d085059,0x9c164f051fc14270,0x49dc91f72d85f83c,0x82cbe0b2b82c9e0a,0x2c16192ec60d2c10,0x41069c581cd2d9b9,0x305e6082c83a826b,0x2382c7f4926f6c93,0x5960b0c969b2586c,0xb857358dc961a4e3,0x3d03c7763d9d8df1,0xfd3d8cc6633e467c,0xaffc4e962365def9,0xbddef477b62f6271,0x98ce26eef9bb1b8e,0x27a345eef76c3fa3,0x8dc67d73d8fbebec,0xdf5e87e3704fea8c,0x80400002d080000,0xe810002a0000b8e,0x26174b2e97bd273,0xa3f744de87bc50a7] := by decide +kernel
theorem a13 : R 104 4 (p [0x4939,0x922b1e60c92456d0,0x4191184c55d06d60,0xe3486d67c36a0e89,0xe6be1b6af658d38c,0x787b826b3582088c,0x1041a4169f341041,0x66b041041a7134d0,0x4166b041641d4134,0x36082e904d71f04d,0xd83c86db5c96433,0x4360f2686e955bae,0x66eb09a23c5bbadd,0x3d27231870ef0d84,0xc10413588c1041a4,0x1697341079118208,0x6c106961734d3436,0x82c10595cf07504,0x46082cd74826cec1,0x34360f3a90cd0db2,0xd4e688d975c0e669,0xff0b818ee067321f,0x82f6f70e71184c48,0xb1041048f310454,0x4588824020010000,0x15480010013a10a,0xb4f82d1e0a7b826,0xae094be242e5b0df]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13)))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk B p10u3d1 p10u3d2 108 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem a0 : Q 0 [0x20b90fa0ba9,0x79f390b907a9ba9b,0xae7f0d05d4bc81d4,0xfd83d4fc7fd4fcfd,0xd05d4ddd7d05f97c,0xb48750fe5f2c7dd8,0x3e16b8f0b85c43b2,0xba03a03a2badf84c,0x26d31ef69a0b88c7,0x9da623c58ef8ebc0,0xc4703e188c73da6a,0x7e2339736f36f447,0x1c73c775c0ce5c46,0x37ed341769a0bcac,0x6dda7cb3a76e769f,0x2d11da70347f69c0,0xf86d3ddfecebe07c,0xb958d7c0f9674e86,0xe34f3319f85b279c,0xc33d37dcdc01d05c,0x65d05d4bcf9c63c6,0x1d4dd09d73c5fd4f,0xd4fd51c5dd91dc9d,0xa3c5bd51d05d4ddd,0x7d05d73d05d21d21,0xd0dc59d0ddb9c76a,0xee2bf0b887d98ec7,0x60be89e2ae135cf1,0x4fe18a3adb89f89b,0xafba13afbb6f9cba,0x87b53897b93a87b9,0x3b47893a43affa43,0xafba43b03a43afb9,0xcbafb88faff9cce6,0x7fecae73d9ecf667,0x339bd384f2622e8b,0x10f45b2d17bb6588,0x3a7b87fd8fa763e1,0xa4387bb2d41d17d1,0x7d1677e8b43f3bf0,0xef52751752739765,0xb07a2f272b0e7959,0xfbfae57fb0df959f,0xba2d0fd17bbb1b03,0xa2ec672e8bddd8d8,0x1fd6bffeb0d745a7,0x7fb1b49a038678ed,0xedf67e9ecf9c31f7,0x617fbb387427427e,0x185badba1fa1fa1f,0xaa3a87a879cbb53e,0xecf9d7fcfdc2bcfd,0xd09dd7f7672fbb0a,0x75ff7176d791a03a,0x6f8ede9f67e9efd0,0x9c0c27e06ebb1f6f,0xa612e11e74e84eeb,0xe19d3f0dd610f037,0x5a93a8fa8b83fa4f,0xa87bace5ce9ce5cf,0x1c1dec703f5c0ce9,0xd0de067ee74e86f0,0x33f7517b1f4d09d1,0xfdd7e07bb3a7e1d8,0xf7686e0dfeb4ef3a,0xf47f3a74f7f5833f,0xb333ef45773705fa,0x739fbe9f382beec,0x13f7670e84e08e07,0xfc303743f43f43f5,0x4750f02f397027dd,0x9f380f9fba1b9fba,0x87eef87bb0174f70,0xf3da6bd4d6fc01d,0x13de9ce67b3dfa13] := by decide +kernel
theorem a1 : Q 8 [0x202e02e7301,0x68b0e724bae7324e,0x79915867e0c90172,0x2a60e0832225bf09,0x9cab0155c269119a,0x788cadc95c87c463,0xce2314710f0bf758,0x27c05c05c19ce673,0x178b2e732970d1e,0x30e19fc61c79baf3,0x61e2cb875f248ada,0x5fe090e446131574,0x13677712db2ccdd9,0x655e49e42e3be31e,0xcb13f6588384b823,0xd2ccbcc9cc7d86f3,0x65f6f47a361e6d87,0x9b2f7c99d7b0e96e,0x371f4dc6c361b2d6,0xdd86cbe998b98792,0x39078eb8c3a7b89b,0xa7b87f84781fda0b,0xb4176dae983bb6bb,0x697fe6cbdf1d4a63,0x3b416ef3682d765d,0xe630dba5376d75e6,0xabc4c6eda532d729,0xaeca6ebb8e2ddc57,0x654e50e77e5ce77e,0x47e38e2ee77e25e7,0x7e1de0fe05f2a32a,0x25bf2a32a2e39556,0x882dc670eca32a32,0x94e52996bcaab299,0x6780cb72cb28ce26,0xccb2cb2aae5e5971,0xcaca2d36c86d373b,0x29f27f237207958d,0xbcac49e561cf2b2c,0x7f580f86d4bc3657,0xe23e588cadc47cb0,0xdf0e767eecb2af75,0xa1b88d4dc4623118,0x6e7654eeb75bace5,0xc3670e230d94fb4c,0xe9da7032970d9f3c,0xec46eb5f711baf86,0x23ddd8cebec69ee2,0x3ddc0ca3e7684e13,0x858d38ed0dce7eb8,0xbfa7b41741741752,0xf3e72875375375cf,0xe1a9fa9793fa9fb0,0x7a9f93b9cb9f39fb,0xa9bbafb23a1bf2d2,0x1d43f97cb26f2676,0xf99ae3ccd5de21c,0xe71b6d799a6b84c2,0x61b52f0d92f88c95,0xc461b9d927923bae,0x6ebe186cf9c47cb,0x36f53f119fb86ce5,0xe767ee77e47eeb43,0x73c76471186c8dcd,0xbd27cdbcf1c8bc36,0xa8f3b11badc9c46e,0xb39711a1fa93a8fa,0x93a7b88d0fd27c89,0xe76a1e13998cf8af,0xb5b9ffa4e467df53] := by decide +kernel
theorem a2 : R 16 1 (p [0x13980b80be4d7e0,0x2d555c05821b80b8,0xb05ce648ac34706,0x4922b6820c88c262,0xb01b5cc690d9ab86,0xcafc364be3de32e1,0xb14f1170c709f057]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk B p10u3d0 p10u3d1 17 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem a0 : R 0 1 (p [0x10f087dd83feec,0x2bc53c1dc1bf87c3,0x16716716726f2370,0x670bf0bfdd88782f,0x88f8af88f91beef8,0x6dffbb21f1a70570,0x4f04703f03702f4c,0xf02701f01700f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d6
def R := chunk B p11u2d6 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe noNext ok
theorem a0 : R 0 5 (p [0x5000,0x140000a0019bc210,0x4c00012012a92]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d6
namespace Cp11u2d5
def R := chunk B p11u2d5 p11u2d6 5 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem a0 : Q 0 [0x100050000000a802,0x2000000004400030,0x2c100000,0x42818000001018,0x8200000055001d,0x2a1600402e0122,0x10000000b5000402,0xe0e80a858e012210] := by decide +kernel
theorem a1 : Q 8 [0x600000202840,0x4281009041a0,0x20003a9001d0840,0x13a90a0000040002,0x8000000740004140,0x7400041400,0x907c0002] := by decide +kernel
theorem a2 : Q 16 [0x16800016a022,0x20924903965010,0xe925b6496a765b6,0x532100834004102c,0x40005a900ad08510,0x900380220408000,0x2600009009509082,0x1040b1000020980,0x5a900ad08554a5,0x8a4b2cad485d92c5,0x621ecb12b2c8002d,0x4000b5002a0020,0x15015540740c0054,0x320e8015415412] := by decide +kernel
theorem a3 : Q 24 [0x1,0x90002600400048,0x4023a01c0095492a,0x5242ec924b6c92cb,0x25752b2c9254a485,0x592a96296d9242ec,0xb12b2d48a0054500,0x15400110100834,0x4102c40005a900,0xad08510402081620,0x4130000b52015,0xa10a000040020050,0x15296292cb2b5217,0x64b15887b2c4acb2] := by decide +kernel
theorem a4 : Q 32 [0x2000a0,0x64a10020a0a2a160,0xf8b08b8014000000,0x80c00410000002,0x1800820000000,0x80c0040200000200,0x180080400002005] := by decide +kernel
theorem a5 : Q 40 [0x20807aaf,0xf960800000850324,0x1441458208080420,0xa00080400007,0xc5000a00000b8080,0x28000003e0f8082] := by decide +kernel
theorem a6 : Q 48 [0x1d000743,0xa150ec200000b811,0xa03a0274558c2a1,0xa4000001d0007840,0x92003a1d005a1d,0x158000787400aa84,0x588ac058842b418,0x820828320320800,0x40503000001,0xa060a0407d43,0x820828101750e082] := by decide +kernel
theorem a7 : Q 56 [0x907,0xc000078400000195,0x21820000021,0x4080480013002000,0x24007421004aa480,0x20050000050000,0x80140c0000500008,0x10010400000410] := by decide +kernel
theorem a8 : Q 64 [0x120,0x8000260007461000,0x12012a9210090002,0x60040004800e8420,0x954924124b52b2c,0x3200000000002d00,0x2486882200ca8415,0x412482080412a105,0x2c10400003a0400,0xa800001f0000000,0xe810002a000005c0] := by decide +kernel
theorem a9 : Q 72 [0x412856412,0x49244ed92494c940,0x52c4ecb439239249,0x244ed92494c94052,0xc4ecb43923901041,0x408900400075200,0x3a10802742144024,0x1068008000ea4007,0x421004ea428000c0,0x10182020120004,0xc00800090103a108,0x255448000056812,0x60000800ad085] := by decide +kernel
theorem a10 : Q 80 [0x1241250ac904,0x12c42481c125904e,0xa4965940524b1db2,0x4b62b2d0e4e820bc,0x924b2501492c76c9,0x2d8acb429d041792,0x49621250ec925904,0xe8000002a0000008,0x2410000805002000] := by decide +kernel
theorem a11 : Q 88 [0x8280000008201,0x22400000ea40083,0x13a10a00800026,0x40004800a84200,0x9549249244ed9248,0x1532522589596872,0x44105e400005a050,0x254849240e08,0x2b524965940524b1,0xdb24b62b2d0e4e83,0x924964a029258ed9,0x25b1596853a082f2] := by decide +kernel
theorem a12 : Q 96 [0x211611528543080,0x500040249049,0xa92592c1050a080,0x200050004124124,0x284964960a241242,0xa4964960a2092842] := by decide +kernel
theorem a13 : Q 104 [0x24128524284904a,0x149214204e000001,0x40000000000a0002,0xbbc200a828720828,0x52142aee140a1082] := by decide +kernel
theorem a14 : Q 112 [0x124121425504,0xae09214502e02c22,0x8160400000000828,0x104142820000000,0x82a00001540,0x13808501d013a,0x75630a09209048,0x6412410000108005] := by decide +kernel
theorem a15 : Q 120 [0x182b86082c1,0x2010486552490412,0x80c804820201000,0x650003080009054,0x2090000004140000,0x828143820800150,0x82800000000500,0x6092090a12a86012] := by decide +kernel
theorem a16 : Q 128 [0x20100004c00,0x480010012a924,0x92cb280a4963b649,0x6c565a14e8390024,0x58004110020002a,0x90023a84013a1049,0x2514cb02a2494db2,0x896c565964e80000,0x6800100092a0018,0x542521840000105,0x24904820120,0x1208000000010000,0x4015170000000010] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk B p11u2d4 p11u2d5 136 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem a0 : Q 0 [0x880128004,0xa15085004a209654,0x1660054294075105,0x885670c2080e80e8,0x85d003a11003a03a,0x89000003e000ba14,0x13a1630a850600,0x3e04a800111,0xa6c5005a00950a0,0xa5082856600000,0x2e04a800110111,0x2c22a0c220220222,0x54c8a000a5082661,0x1680007450259,0x403c001102d38094,0xa8584a04b280a5,0xc859249016ac6183,0x249159401c1c558a,0xc05870984e0c0000,0x31030128544a8aa,0xc0946404a2544019,0x965025425410000,0x1002580b0022,0x559e02508808814,0x9c00965415014b90] := by decide +kernel
theorem a1 : Q 8 [0x200,0x828000000168,0x40210000000000,0x801280250001f812,0x802ca00000b50004,0x28000003e000807,0x555580eaa03a8874,0x67400e80e80e8442,0x240027006405a024,0x20eac4009224049,0x206141248242a080,0xdc2010405e000000,0x13a000940ab3c0,0x4a00542c00942da8,0xa5080a28a2c238b,0x8b08b08a28ab34f,0xf4ff845845d61165,0x84585669b845a611,0x62cf98454ff9454f,0xf4ff861849840000,0xb501288009651,0x44a0045d05815678,0x3a05aa858e014a10] := by decide +kernel
theorem a2 : Q 16 [0x7,0x4000003f0001680e,0xa000000000b40750,0x100a000000020,0x1d0110017c002d0e,0xa025100945a8d2c2,0xa2acf012802d442a,0xb0025950945a2d52,0x84c8b4000001d011,0x4009400a8804a850,0x22204422852d800,0x2442642261025000,0x2b802d02800001d0,0x10500000000000,0x9e00b42000003a00,0x1050000000000100,0x80414000000000,0x3a80000000b50000,0x740020a00016bc00,0x88000008e0484,0x7000000000400456] := by decide +kernel
theorem a3 : Q 24 [0x1112812,0x8899003a000002fa,0x1400888111104400,0x1148841130892962,0x9048f31342dbcc4,0x208208112008000,0xea4007421004e842,0x8025000823a0b011,0x400740104000dd0a,0x4510884110a880,0x244224454c200000,0x82008a003a008200,0x5e8500228844214,0xb62220b100488851,0x2182c454c2000000,0x5a8012812802d81,0x6088800b5105844e,0x228a1280910809,0x49c810680080410,0x1102000e8c20005,0xa900ad0854920924,0x91bd0492482452c1,0x6440a96042753fd0,0x2d020168000b401,0x6d000800003a8074,0x2e000003e00016] := by decide +kernel
theorem a4 : Q 32 [0x74,0x740005a2d568025,0xe8800b51058b513,0x8094016c0aac0075,0xd40862d16a742218,0xb401280041110670,0x114007401040013d,0xa00451088882215,0x10045222a24444c2,0x4020104022a1320,0x804000552104004,0x4416112001154200,0x9108000002000044,0x100800047428000,0x482004a004,0x40545a1140074004,0x708801542b088800,0x451411003a882c22,0x51bc2aa844842d01,0x10001040114e801d,0x40e812a14008a2,0x11110442a2009108,0x90ea2611202c0104,0x80ce008810240241,0x68008000ea40074,0x21004e8428088088,0x9409440114c801d0,0xfd0a0044408,0x8882200091082261] := by decide +kernel
theorem a5 : Q 40 [0x12492c61c56c562,0x962894963896b2c5,0x24a11720774b622e,0x5a121db93b882d24,0x92499cb207749266,0x14d8b8d48949424b,0x1724b322e5a152b3,0x9249529240c28249,0x490490400b40000,0x7450000004001,0x500000de0000074,0x3a150ec200742200,0x742a1d44800006f0,0x22140013a1630a86,0x94924928cf39640d,0xe9429b171a925161,0x724b32b2d0a959c9,0x4512492672ca28a2,0x25416dc6e05440a5,0x4ac6ec814b52b2db,0x297210401d00001d,0x5680ec05881d4441,0x5218804a0012ac0,0x743a83a02742c45] := by decide +kernel
theorem a6 : Q 48 [0x162912912d10d215,0x625ac53295485c4b,0xcca952a99485d995,0x2a6533ad4ce654b9,0x944b025015000006,0x2060005400062300,0xa803200000fe0001,0xd0e8b43a06003a03,0xa2d0e8446258001f,0xc0540c962124154b,0x1492495655690ab2,0x7f4ca17621a4aa4,0x85d965b2959cb24a,0xa552499485592a89,0x4aa75522db8dd4a5,0x5629628541eca9cb,0x6ca5cb21252c4120,0x901620744d0860b1,0x82082002224010,0x12003a10802742,0x14480b1008208200,0x22240820904103a2,0x684310080009001d,0x84013a10a05a040,0x14002000040,0x80002a002001dc0] := by decide +kernel
theorem a7 : Q 56 [0x480b,0x1008208200220408,0x20904820744c4310,0x80009001d084013,0xa10a054ffc85c051,0x7642e013fd3fc0b8,0x2a850615a1a50bb6,0x49fe9fe28a2e0454,0xaa8a249240e59451,0x444a82db8dc0a881,0x496d90296a565b65,0x2e49256905aa5225,0x2156a52b4843a555,0x29242ed4a5512a94,0xeaa75aa9cb6d4a47,0x52add4a452253285,0x41adaa752ab14896,0x90bb244a555a89d6,0xa253b8e5b1b92396,0x41d95461d0ea21d4,0x511c3b9d35861d01,0xd0e8742231a00b40,0xc40c83a007507504,0x810aaaab0150a80a,0x8b4654d087015540,0x55501d030015000c,0x83a00550550483aa,0xaac3a02a1d0a8446,0x340943a1d443a887,0x4221dc68740b40c4,0xc83a00750750481] := by decide +kernel
theorem a8 : Q 64 [0x8140a4925,0x1919e59067a05030,0xa6c5071a81494585,0xc92ccacb4394ace4,0xa28924962c863e59,0x5fa8a26490da90c,0xa29b8151129634ad,0xa8b9259959687295,0x9007c902085ba055,0x281c6a071a814082,0x9240e5940429d24b,0x6c92d4acb6ca6481,0x40a050389681c6a8,0x82d028140a05034,0xe25a071aa0213e92,0x58ed925b15968729,0x902082092c13410a,0xf041a59097350668,0x34926b2c934125e0,0xcd2586693248ec05,0x9b240a79cc5604f8,0x21b922a11e082ac0,0x6b731a502814924b,0x16425f2c823d0281,0x853629b8d40a252c,0x69da8b9259959687,0x2959007c8480b104,0x82405881d1310c40,0x2082080088100400,0x4800e842009d085] := by decide +kernel
theorem a9 : Q 72 [0x8048,0xb0240ff004c0810,0x900026004000484,0x23a14e004aa4841,0x82479810684800,0x48008262d8020003,0xa908047435c009d4,0x8544a44a44d21ee9,0x14852564ea6690ef,0x5121764a2c52db24,0x4c19a98925e67658,0x914900001d140100,0x16801d4007380054,0x6784945124a,0x9643bf2c839d44ca,0x4b1585c945132486,0xd486514dc0a89665,0x65a1ca56403f330a,0x5028140e25a071a,0xa020b40a05028152,0x940e25a071aa021a,0xe9258ed925b15968,0x729902082092c134,0x10df041a590c7350,0x66834926b2c93412,0x5e0cd25866920001,0xd11d058743b0801d,0x881047435c2a1d4,0x48004019e005fa14,0x2a2009d0b1862869] := by decide +kernel
theorem a10 : Q 80 [0x24928a2,0x4ce5952928814b6c,0x94512d4ac912a0b6,0xe21e05122bc7652e,0x15250135a5524811,0x565010ff5102925b,0x648186b4aa0490b7,0x4ae0694b53b2db24,0x7022828140a809ad,0x407940a05034a076,0xa81c6a80bcd440a4,0x913b64a28812436a,0x65503815014b12b2,0xd0e48e4814814aa4,0x9022a072912492db,0x240a40a57028a5b6,0x5a1ca614b60f2814,0xa0503b540e35405,0xe6a2052489db2514,0x4092cb532a81c0a8,0xa58959687247204,0x1041a710f7350668,0x20824b2c1e7504d0,0x5e74926b2d934125,0xe0cd25866b281481,0x48a5948924913b64,0x8148140e0514b6cb,0x43923852d82ab100,0x9041a16d56008247,0x98106848020003a9,0x8047437c009d485] := by decide +kernel
theorem a11 : Q 88 [0x162a225249339,0x6424ea28894cce61,0xb4541e05444a44a6,0x76a2e44a599596d6,0x1c4b52e400000017,0x3a000008fa0000,0xdf08a0001001249,0x6214481496582017,0xa0512492cb0421e,0x2420150496496c1,0x62a2252596422ea2,0x8894cc19c328a83c,0xa8894894ced45c8,0x9499ccacb6b0e25a,0x972100000002f808,0x2010400087a04001,0xd1902200a840a012,0xa12492482492c827,0x52408a0210a0841f,0x20a9db6db5170b85,0xc0edb422d22ed85c,0x70a6e170ac514dc2,0xe645845d4a492494,0x64d796420e924ca8,0xb43924a2ccac8569,0xb15e3565456a5672] := by decide +kernel
theorem a12 : Q 96 [0x924965820,0x1f492492996084fe,0x1c10080a12492596,0x42ee9429b171a925,0x13385c945332b2ca,0xc2b352b392432a92,0xc26e2bc85192cb2c,0x2deb64859f625ac2,0xb172596c965a6493,0x29249258c2924963,0x9685604241201200,0x57c0000003e28005,0x5c014f028e0013f4,0x26e00144bf0002c0,0x207f085861907845,0x70a6c5708ae115c2,0x25e9fe9fe2b84570,0xacc570b22b84569f,0xe9fecc29fe9fe2b8,0x4562b4d8ac56c8ad,0x369b158ac5668ad2,0xc428902924b2c100,0xba50289249658211,0xf012100a824b25b0] := by decide +kernel
theorem a13 : Q 104 [0xc065725b0c8df9,0x2ac29293ff2150,0x1705561a75b24b14,0x924b2c100fa49248,0x2814cb0432ea1c10,0x80a12c522525964,0x33e9330a6c5c6a49,0x44ce172514ccacb2,0xb0acd4ace4000007,0xc0003a000065c040,0x422800008515218f,0x50ac924140855d43,0x820924861d051659,0x2482810a7c382092,0xa0428e9242ff20f,0x924320a617052849,0x249659241410e082] := by decide +kernel
theorem a14 : Q 112 [0x420,0x3a00740010000400,0x75c0039e850900,0x121003a11003a0,0x3a89000038e02140,0x13a0075630a843a,0x3a88df801d0a875,0x60c074001d0e8543,0xb0800014f0221400,0x13a1630a86900008,0x8442a1146f011000,0xdb8028e0442b0004,0x48011446bc045128,0xde8946f48de48743,0xa03a1108900001d0,0xe8743b0800019700,0x43d0a03a02742c61,0x50a0c3a1d01d0880,0x1d4480000e8743a1,0xd8400009f8023e85,0x4e858c2a141a4,0x922512a9448ad249,0x9ba40e87241a496,0x456256258af2470a,0xc879224aac000001,0xd000010002000092] := by decide +kernel
theorem a15 : Q 120 [0xe80e80,0x3a1511d05a74000,0x81d0a8b5d400025,0xa8885002a22742c,0x6140c34a49244a8a,0x126bcb27491bf492,0x1875103a1c922545,0x3130e58962bc6a47,0x2a2b21a449c92480,0x5021b748949217f0,0xa0534392482036c0,0x60924894a9511396,0x4e9235e90bfa2525,0x4e15e49625a37e35,0x22a2c4b59646fc1a,0x449c83a03a217400,0xe8442240000cf802,0x2e8501d013a1630a,0x85061d01d10ba007,0x42200751200005dc,0x127428002742c61,0x50a0d329251424d6,0x913a127274955a4a,0x205216fd0e4a2896,0x256489532a2b21e0,0x5224e218af244568,0x4441113580ea,0x2ce205405080,0x2088244224228915,0xa04228a045643158] := by decide +kernel
theorem a16 : Q 128 [0xeba03a110,0x3a8900001d0e854,0x3b080001df022140,0x13a1630a8694924,0x928482f2c9d49949,0x4585c92c4b171a92,0xc4acb42912724925,0x3609290e48249227,0x2081bd04924964b2,0x58a0877e15810904,0x804801280000000e,0x8a00000ef801d400,0x1400020000000007,0x50128800b5105815,0x678094016aa16004,0xb2a1280a508258a5,0x8a4a29882f62b2b5,0x2652c4b171aad494,0x44e172514d8acb2b,0xa0d3b8e4a2989ad,0x2c524b1d8acad510,0x2a288954c05e5453,0x702adc52499c2e49,0x6c5658870e21a772] := by decide +kernel
theorem a17 : Q 136 [0x28a28a2b1,0x6114585ffc550e20,0x5828a2c238b0a02c,0x17202c225e2a02c0,0x824162a2c52c5259,0x656a6545141566b1,0xd88290bb62962b10,0xf6c5639959640008,0x8005a00020005a80,0x8001ef000a800824,0x92494679cb21ef4a,0x14d8b8d4928b0b92,0x599596872959c925,0x135a052481cb02a,0x23cea20524b6c0a,0x8a2551281d6a052d,0x4ec0a9b605238148,0x89016008208241e7,0x44081201208009,0x8d0040004800e842,0x9509248140a481,0x42ac0a8a2052489d,0xb02a28a265039368,0x14b32b02a430e054,0xb814b30000007408,0x90800000402200,0x1d000838000152] := by decide +kernel
theorem a18 : Q 144 [0x4,0x4080080003ff08e8,0x51c2015405,0xa001000020201000,0x2d01d1400e800,0x5c000065c0002c15,0xe8b407407400807,0x550a8542a1db45a1,0x5c130a8940190168,0x90083ab1085a824,0x9121205250ec1449,0x484dd05684144b1,0x492640404e924828,0x144b2c14a85c0200,0xc024b1489499512,0xcb21f74991567b10,0xd2aa2652db295453,0x2bb54acccacb3280,0x100000138a008000,0x4a8015000006fc1,0x244a896593aa2652,0x499c2e4ea8a22513,0x679514b6ad89138,0x959625c388691c4a] := by decide +kernel
theorem a19 : Q 152 [0x120a2489415a9021,0x44a1cb0214092400,0x4994124904101ba0,0x920a248948288248,0x1c80492002442e80,0xa90410178a000004,0x40015020004a0487,0x2ce1242a,0x10005e284144912,0x8288289206158101,0x24800932824820a5,0x400000002a280040,0x1d40010000075,0x200015f000b40008,0x3c50200000e81000,0x2a00002ae0016802,0x1038080b40000,0xe810002a000029e,0x16802000200001,0xd0200054000077c0] := by decide +kernel
theorem a20 : Q 160 [0x4894894a13ca656d,0x56d53a99490bb251,0x25b649649dc712d6,0x592481496c122428,0x9422e4124024ca10,0x2092585c102f8168,0x100b40005a00b680,0x400008074002e00,0x33e000164b158a,0xa52d4ad8ab522562,0xa94b6d8ab5458a5b,0x6a55aa299d44ec56,0xa55b894eac512894,0x4a65622f5b54ea65,0x4485d928b14b6c94,0x532a894ee3896b2c,0xb2a72d88bf259621,0xfc32c86cb2002149,0xc15589596428256d,0x4a444e1d5626150e,0xab130a87510edaa3,0xae7426130a8b43a,0x1d0e8743a110887c,0x1f7006405a02402,0xeac4654e5b6bb2c,0x4e196436590005c1,0x558959642ada9491] := by decide +kernel
theorem a21 : Q 168 [0x480b1,0x82082002204090,0x4120820744c5b100,0x80016a4007421004,0xe842a41449128220,0xf4810a250e5810a0,0x492002431e824820,0x815d048289225044,0xe902144a1cb0214,0x924004861d04904,0x1027a005a0400000,0xe8a00100000750,0x10002a00000de024,0x1449043fe9021448,0x1520f96042812400,0x485fd059041023a0,0x9051244a4140a250,0xe581402400422012,0x4920828922520954,0xa9095290a8254249,0x209128009048e410,0x490280512489d824,0x48512845c8248049,0x94204124b0b8203f] := by decide +kernel
theorem a22 : Q 176 [0x240581041211f,0x8022040904800026,0x746100012012a,0x1210410410410241,0x8120800104c000e8,0xc20005a900ad0850,0xe8742a1d8400e,0x84400e8543a89000,0x3de04428002742c,0x6150d292809ad029,0x240e581501237510,0x2925b6054512a894,0xeb50296a76054db,0x291c0a444024020,0x1300201200900040,0x884201211b808a05,0x8156a424058020,0x820908dc01102048,0x4824004c0080009,0x1d084013a12092,0x48140249200244a0,0xaa41240a590172c0,0x84ea4101202c4120,0x901620744c5b1008,0x2082002204010002,0xd4800e842009d085] := by decide +kernel
theorem a23 : Q 184 [0xad489,0x25248915156e2512,0x920d2485d9029225,0x6d09ca13ca591d81,0x5a127244480b0240,0x240009801202c484,0x9e0088140400056a,0x20c25004a8483a,0x2288020442a1184,0x3a03a00100885002,0x2204421511001122,0x1130a06150135a88,0x149240e594048fd4,0x5112a0b6a07020a4,0x96d8140a5a9d96d9,0x3b928a026b48140a,0x481c6ac6a8a20545,0x112a655038150149,0x2c76c92d8acb4393,0xb9240a05625ac6a8,0xa20545112a655038,0x1501492c76c92d8a,0xcb4393b92512d8ac,0xa2494156055492c7,0x6ca0248e96c565a1,0xc9dc848246181068,0x41041040906000e,0x8c20005a900ad085] := by decide +kernel
theorem a24 : Q 192 [0x1202c4120cc40,0xa888110480480013,0x20002400742100,0x4aa4840241041001,0x3002082010048410,0x8110840a8881100,0x4502928239067cc8,0x8c067364847f22a4,0xe08322237f0981f,0xeaa20843824d2955,0x52041492045d8149,0x2925b03944960d0,0xb81ca020b4b5ab03,0x6843a87648880402,0x4000980104846e00,0x1ff40a0209000900,0x6dc210040848008,0xa2110880a8b4228d,0xe007401ff0880154,0x2b0888004511af08,0x222044a378542242,0x46f2d88201040890,0x82002098010001,0xd4800e842009d085,0x4820820804c008,0x2002009010081108,0x402204008a05246f] := by decide +kernel
theorem a25 : Q 200 [0x920410da052c,0xb02a020b51029244,0xed8151451024a072,0x281c08296256054d,0xe05238148a4928a,0x126b489cb2752510,0x2910be8725144b12,0xb244a9951590d224,0xe218af24456800a8,0x5400a88808150004,0x42a22c2081108a04,0x144e2d8081112210,0x211508a5b08a0520,0x4135a49022a40a05,0x24b6c0a88140a250,0x3896814b53b02a6d,0x8148e052205a0400,0xb40745000800,0x7501000e80054,0xeb8000582a1,0xd0a8743b68b42b89,0x61501d01d0e87422,0x11203a012b803202,0xd012010753a00b40,0x805a000000a8a001,0x75010000240,0x38e00901620904,0x103a26344104120c,0xc41040a888110080,0x9001d084012a92] := by decide +kernel
theorem a26 : Q 208 [0x48a31049a16de620,0x1041040890040007,0x52003a1080274214,0x484ce209048f3100,0x820820448020003a,0x9001d084013a10a2,0x4a581041212f8c5b,0x240241068008000,0xea4007421004e842,0x88041a0020811200,0x8000ea4007421004,0xe842891e60410224,0x804820d0010001d,0x4800e842009d0851,0x90413400410010,0x452020102210804,0x40801140a48de89b,0x546912ca250a4ab5,0x241a4910f8bb221a,0x4895b427284bcd2c,0x8ec0ad0939229280,0x9ad029240e581501,0x24f5102925b60545,0x1028940eb50296a7,0x381536c0a470291] := by decide +kernel
theorem a27 : Q 216 [0x34db,0x6c45f08a2e2d8bb6,0xd951450711703ab2,0xf124bd8564514dc2,0xe1457a8b9917330c,0xb8537329204165a0,0x52cb02a02f351029,0x244ed8151451024b,0x2d039140e0414b12,0xb02a6870291c0a44,0x88740088880442,0xc00089c2a1d1708,0x1108845620a2742d,0xaac040a2c3112391,0x211508a896de611d,0xb6db5145170b81db,0x6345d8137026f3b0,0xbae170a6e14562e6,0x45cc8b8537240a05,0x296c56054510292,0x44ed81514511281c,0x4b40a58958153438,0x148e0522902815b5,0x58d51440a4913b64,0xa2889532a815014b,0x12b2d0e48e481481,0x5028505240a4913,0xb6510292071a9405,0x2c4ac0ad0e4ee050,0x9048a31342d93388,0x410410224010001,0xd4800e842009d085] := by decide +kernel
theorem a28 : Q 224 [0x20,0x804104015a0494b1,0x48208150ea043a2,0x9091c0011484103,0xa22c44013a10a920,0x4126f40a59605404,0x97d440a4913b6054,0x51028940e4502962,0x76054d0e05238148,0xa04126f42a6d6352,0x892489db24929928,0xa58959687247240,0xa88149659451444a,0x82a281c0a89258ed,0x90296c565a1c9dc9,0x20502b6ab026a492,0x44ed92494c94052c,0x4acb439239248149,0x2933b6490312061,0xad299280a40e3563,0x524ce376354c9ff9,0x4b924a026b40a596,0x502a289244ed945,0x1451039152e0414b,0x12b02b4381592292,0x5440acb28a20524,0x89db251444a99540,0xa912c4aca6872472] := by decide +kernel
theorem a29 : Q 232 [0x1440a4925,0xb605451029940eb5,0x29240e4a0246e96,0xa76054db02a5c0a9,0x4480b02082423700,0x4408120120004c00,0x80009001d084012a,0x120040e800221511,0x88418000544170,0x81108845620a2742,0x5f202051618891c8,0x908a84544860b088,0x8201041005681041,0x20820543a810e882,0x2290820744588,0x80274215240824ee,0x814b2c0a80833a88,0x1492276c0a8a2051,0x281c8a052c4ec0a9,0xa1c0a47029151028,0x1049dd240e356352,0x892489db24929928,0xa58959687247212,0x2c4020820811204,0x104820822a262d88,0x4000752003a1080,0x274215250135a052,0xcb0281514492276c,0xa28a2881c8a97020,0xa5895815a1c0ac91] := by decide +kernel
theorem a30 : Q 240 [0x24a0292481c94,0x520524b6c0a8922,0x5640a912c4ac0a9a,0x1c0a44119e052290,0x48249029250e5810,0xa24b20913fa01208,0x2287436db6258b85,0xc4bd892f6d85708b,0x89fc5db0a4b845c2,0xe14565bc45c492c3,0x789258b85149600a,0x1044fe826826b569,0x2dd53f8ab0e912a2,0x849ad2489d8ac9d5,0x102924ce17251444,0xa2602f2a29a9dc52,0xc4acb12e1c4348e4,0x962962a29882d2d4,0xacad4994b12f621a,0xb5444a5b64a2995c,0x4356d3b159641516,0x8168168002540b55,0x558545ae8b42b886,0x15025168b4058a02,0x5012010a55a00115,0x3585400010320441,0xc840a8b42b9,0x5040168ca8540c92] := by decide +kernel
theorem a31 : Q 248 [0x248965242,0xac4a7494b1489690,0xbb129d44a489c894,0x8ab96c6e25224b0f,0x1291c48a6a489652,0x42a4e92962912d21,0x7625028949139129,0x1272d8d4892c3c4a,0x471229a904912c24,0xa9490b96a4275248,0x2451e90082297416,0xe8030000440c,0x8001003204d8db37,0x36476cb6d9519b43,0x492252a8948549d2,0x5228f4a9485d9625,0xadb2472a7625a449,0xcb0a0228f4134135,0xab4b5e961f25ba48,0x949244e594246696,0x292508b9143a4892,0x5644e509e52c48b9,0x656a4a0292481cb0,0x2a02902925b60544,0x912b205489625605,0x4d0e052208cf0291] := by decide +kernel
theorem a32 : Q 256 [0x104000104400,0x10000b52015a10a,0x95783e83730629f,0x1f506fae00080002,0x16a402b421412,0xa707d06e60b83e3e,0xa0d8dc000002d005,0x4004114fa09a09a0,0x9a39a5df1561c5a0,0x3a00b40400032003,0xa162804122098db2,0x132426484b9343d5,0x469280a492072c0a,0x80a40a496d815124,0x4ac8152258958153,0x438148e05229280a,0x492072501481492d,0xb02a24895902a44b,0x12b02a6870291c0a,0x476db61614d8b850,0x74db10f0b08ba914,0x1d364ff4ff170a0e,0x82bc2a0f4141d086,0x2bd88b88ae0a0820,0x440443a880ea2c3,0x3001d0887402970,0x3208a21508854045,0x45121544a251212] := by decide +kernel
theorem a33 : Q 264 [0x249205,0x24967a889c93a4a,0x481457e915be8725,0x4a052c4acb12c560,0xe35220f385643c91,0x2721040001044000,0x10000b52015a10a0,0x96782cce0dcc18a7,0xc7d41beb80020000,0x80005a900ad08504,0xb1c1f419d705c1f1,0xf50760e000000050,0x115fa09a09a09a39,0xa5df1561c0000b40,0x8800822b74134134,0x134734bbe2ac38b4,0x740168080006400,0x742c5008244131b6,0x426484c90c72687a,0xa8c0104000880000,0x900044004aa4814,0x5f0616085b829be4,0xfa69ec104106904a,0xbcd0410586c10692,0x9f34d341a413511c,0x13412590cd279349] := by decide +kernel
theorem a34 : Q 272 [0x4a00022204479840,0xe800005be850880,0x8a20228f20001222,0xa26144c292041490,0xa0aca029029244ed,0x920520492cf58151,0x2c4ecb439220f381,0x1410000004520041,0x10004110012210a0,0xdcc12e707d05c1d9,0x66759b1ba4810524,0x28294052052489db,0x240a409258eb0281,0x4b13b2d0a441e702,0x2829049121245ae9,0x28764924915fa082,0x2df485a000320000,0x12011010010568c4,0x27884d98de21ef8d,0xc86a3002002a001,0x1045ae826ae6977d,0x1cd2ef8ab0e00b40,0xa81800e80024001,0x9018109118c6f1b9,0xb2dbc43bf1a1eaa3] := by decide +kernel
theorem a35 : Q 280 [0x480b0041,0x2177802234090080,0x260040004800a8,0x4200950909016201,0x410408902082082,0x822a262d8804000,0x752003a108027421,0x56291291292cb529,0xd4cd292176a52b8a,0x58a5b6a52a4aad2c,0x894893995a956e25,0x6a04020000000745,0x80001d404000a,0x8000009265249139,0x6054492485d81512,0x4b680e26d4b5381c,0xa9b6c5414145241,0x24854b0214492012,0x1904104b14920924,0x924b25a909548201,0x20904162912924b2,0xd4a556a92176a52a,0x9242ed4a952d9107,0x6ab3cced4ab45249] := by decide +kernel
theorem a36 : Q 288 [0x15183a09a85,0xa4b74cce96be13d8,0x11000544440888c,0xd001d002a2005fe8,0x5002288811110442,0xa2009108911130a4,0x8105259280a40a49,0x13b60544912b2054,0x52c4ac0a9a14882,0x33c0a45249121240,0xa4a1cb02144920ad,0x49049008bfd04b14,0xb1492d4ad4ab5258,0xd292db52adc52c52,0xdb52954b2253b8ec,0x56a55bb14e882010,0x8ad020820904,0x102a2d75021d0200,0x24008a842009509,0x248149240e581501,0x2ef481492db02a24,0x81a5640a80a5a9d8,0x153648838148a40a,0x56d563544814922,0x76c924092b205404,0xbdd2c4acb4291072] := by decide +kernel
theorem a37 : Q 296 [0x17002884cfe109c3,0xb9974b7869fe13d,0xc2bbe92491978492,0x48c9c570e4924b24,0x961b0466e0000018,0x82465ebd493493,0x4734bbe2ac381423,0x274134135ab496e9,0x6bc5587512492462,0xf9280a48942e3728,0x814a958dd90296a5,0x65b6463f90000000,0x18008048c5d7a926,0x926af1d2ef8ab0e0,0x600201230f5ea,0x49a49a7074bbe2b1,0xbe1b25b6c6c29642,0xbcb183a172c435b6] := by decide +kernel
theorem a38 : Q 304 [0x9248909250,0xa092412c8248046d,0xe824925920877e14,0x1048046ce8249249,0x1a7e481be6694267,0xe2e492585c92c51e,0xb2d0a35f6b7c8000,0x41b84917d04d6ad0,0xbfa4b74d1f06f530,0x14245f4135ab46,0xae92dd5438b50e28,0x191a7a68f4935ab4,0x96e96bc558700054,0x50122fa09ad5a347,0x496e96bc55af0000,0x1501000245f4135a,0xb42de92dd3478a7b] := by decide +kernel
theorem a39 : Q 312 [0x124922545,0x935e593a4a491a3,0xa881d0e4928a6256,0x58962bc91ca8ac86,0x9127249041249659,0x2496c30400000000,0x1020320a66a16869,0xd1cd1c7a91e3da49,0x237f08248570e492,0x496870470f084000,0xa0646fea469269,0x268e696bc5587000,0x28191bbaf55b3a9,0xd74e0e98dc563700,0x54014048be826b5,0x6863d26fa6d8b530,0x54014048be8268,0x26861d26fa6d8b53] := by decide +kernel
theorem a40 : Q 320 [0xe8,0x1101d4507400007,0x42a1d40000d9c088,0x50004e80e858c284,0x1d4405515580,0x8a000001c38063ea,0x1000012210448ad0,0xaf0600002203a880,0xea334e80001af800,0x19ba840000488011,0x448ad042bc1a4924,0x4a889cb274949235,0x7481d0e4928b12b2,0xc4b15e3523856434,0x89392496593a4a49,0x1bfa462fa1c92252,0xc4acb12c579224aa,0xf0af0691272492c9,0x3a4a491bba461fa1,0xc92252c4acb12c56,0x9125578578348927,0x2f9249244a889c93,0xa4a49193a40e8724,0x92c4acb12c579238,0x564348939249244e,0x49d25248d3d232fd,0xe492589596258af,0x2470af06912669f2] := by decide +kernel
theorem a41 : Q 328 [0xa2a19,0x15019048428bf0d,0xce11d8ad37e158f8,0x4f70b6c430e42c30,0x8b9422c22b33f872,0x841142ca115eca18,0x613b786187030e04,0x2492c42481491d3a,0x412872c0a4964904,0x75e001423a741341,0x35ab496e96bc5587,0x4924814124850924,0x9209148202a58109,0x1850473e12490212,0x4920912923074024,0x9210e581091c8239,0xf402480490086810,0x14502b378b731476,0x2d0e16d8a7b17d00,0x221d000442a22280,0xe8001b785444280,0x1110228888220054,0x44880e845130a044] := by decide +kernel
theorem a42 : Q 336 [0x48249128,0x24810a250e5810a0,0x492002468e820120,0x823e7402a02a0220,0x402a00c80012010,0x408a647484e90992,0x3ba629df5df5c000,0x2a050122fa09ad5a,0x3df496e977c55df4,0x8289225056a40851,0x2872c08502490012,0x3df41241047ae800,0x150805334135ab44,0x2e92dd3478a7b482,0x478e1250ec144904,0x8c9c5010479e8000,0x2000c10478ea4682,0x6b5696bd1cf2c380,0x2000c10477ebd41,0x34c6e98dd383e637] := by decide +kernel
theorem a43 : Q 344 [0x2492092252508ab0,0x215a92415a91bba4,0x12490c28480e8054,0x540440080006400,0x9008205531cf484,0xe909923ba546a351,0xe0ae1820b0480402,0x81639c5098a131,0x4770d0c5518a7fe9,0x20824101904a8437,0xb827827877a862a8,0xf1fbac5225225949,0x649d251dfa485da9,0x4ae35b4b14b6d4a5,0x4955a5912912712d,0x6a55b895aaa52a52,0x4a9a56495a52485d,0xa94ad35b492db529,0x5a556965a948e352,0xb69d4ab400004005,0x68592792788bf7ba,0x862a8f46c2a02a02,0x200402a00c800120,0x10408a7da697e9a5,0xf24fbe9707637637] := by decide +kernel
theorem a44 : Q 352 [0x101c0440003a,0x4845002a0000007,0xe00000410a92489,0xa669240c2b02124,0x82464e8248200400,0x3a0001d99a00f3c4,0x5a882c0a76f803,0xaf005aa8580129c3,0x840b7c0452e10482,0x48941240a4a1cb02,0x1449201235740241,0x482e8249241244a,0x4a1156042b524824,0x6fe90092430ab521,0x203a015015011002,0x1900024020815,0x4c73d213a42648ee,0x951a8d4692412080,0x4825421a47827b57,0x8778e62a8f207ac5,0x22522594965a94e9,0x28f1d242ed4a571a,0xda58a5b6a52a9644,0xa56625ad4ab712b5] := by decide +kernel
theorem a45 : Q 360 [0x8,0x30004002a9000201,0x508150c20d9b8373,0x4760a8f141f4da8,0xd24924a6283f9605,0x4496292db02ad492,0xcb62a28b10f6054c,0x4578e520a08aea4a,0x292481cb02a0290,0x29258ed8151244ac,0x8152258958153438,0x148e05229280a492,0x72501481492c76c,0xa89225640a912c4,0xac0a9a1c0a470291,0x145b80b853ff086d,0xa187604514d02c14,0x5c80a10480b68a82,0x4924903c20912928,0x72d8851241048048,0x20824922424a1581,0x9209193a0920117,0xfa000800005a8000,0x740020a00016bc0] := by decide +kernel
theorem a46 : Q 368 [0x12800411105811,0x161a003a0082007a,0xe850022884444110,0xa880244224444c2a,0x240a4b2c0a912052,0x4a9db02a24965815,0x12c4ac0a9a1c0a74,0x1a5e053aa240a4b2,0x52240a4953b60544,0x92cb02a258958153,0x429d069781488740,0x11d023a334000,0xea20222421d002a0,0x3af4280027420b1,0x85020a40a4b2ca02,0x92250a81c0a89258,0xed8140a5b1596872,0x74119e4810520525,0x9280a48942a07028,0x1492c76c0a052d8a,0xcb429d0467924924,0x4a889c93a4a491d3,0xa40e872492c4acb1,0x2c5792385643c912,0x720000008000a810,0x400000000000482] := by decide +kernel
theorem a47 : Q 376 [0x248105,0x296581501510292,0x44ed81514511281c,0xaa054896256054d0,0xe052208cf0291004,0x1004000007520100,0x13a10a0b33837305,0xdc170727d2db1ba,0x48104b9d02965815,0x179a881492276c0,0xa8a2881250dd0391,0x40a5895815343814,0x88285f8148c922ae,0x9a0f32487deaa0c1,0x645557018aa2692,0x84e4929204140a59,0x605405440a4913b6,0x5451444a072a815,0x2258958153438148,0x8233c0a440128004,0x1110222334007401,0x400f9d0a0045110,0x2222088544012211,0x2222614902088d02,0x9658150105a88149,0x2276c0a8a2881279,0x40e450296256054d,0xe05220b0f029149,0x248127951424d796,0x4e929247bea20743,0x924a2989596258af,0x1a91ca8ac8691272] := by decide +kernel
theorem a48 : Q 384 [0x124b25014,0x81492276c9244ac8,0x150161a589596852,0x20f39205204140a1,0x4149029244ed9449,0x12b2054052c4ac0a,0xd0a441c0a49020a5,0x9280a40a4913b649,0x225640a589596852,0x20f3900119400222,0x800e801516854203,0xa14008a220451558,0x8822150e85422910,0x890ea2612da48105,0x248140e4a0290292,0x58ed8151244ac815,0x1e52c4ac0a99605,0x2324e6488bce1324,0x19c8abb5b0599115,0x5c2672aa20b0d125,0x149020a4b2c0a80a,0x40a4913b60545122,0x5640a912c4ac0a9a,0x1c0a470291492050,0x2b2c0a8924913b60,0x544a240e581052c4,0xac0a9a1c0a770291] := by decide +kernel
theorem a49 : Q 392 [0x4104004441611204,0x1041041045444488,0x4000552002a1080,0x27420926525b6c54,0x4924903c5d814ea4,0x96d29c4a2a2589d8,0x14ee87629d141452,0x4b2ca029029244ed,0x924895902a029625,0x65a1c91079c92408,0x292cb02a02902924,0x4ed815144895902a,0x44b12b02a6870291,0xc0a475bb2cf6c2e8,0x2e3a6db0a29ff8b8,0x86283adda1c2e829,0x3a0a2b149c2839d2,0xdbce184b70e30ba2,0x8208000002290004,0x4000220024521418,0x5824de0fa0a8d991,0xacd46926525b4d8a,0x892491fb8bb029d4,0x92da16f128a89627,0x6053ba125ec53a28,0x28882082088bcd12,0x2002400411002000,0x5a9001d084013a10] := by decide +kernel
theorem a50 : R 400 6 (p [0x4b14b1,0x492d4ad4ab5258d2,0x92d95b8a58a5b6a5,0x2a9644a771d8ad4a,0xb7629d490292481c,0xb02a0287e92496d8,0x1512312592912d4e,0x511db0291c0a4525,0x149240e4a0246e9,0x2925b60544912b2,0x54896a76054db02,0x91c0a44012800411,0x1011400740104010,0x5d0a004511022220,0x8854401221122226,0x14aa40a485db1512,0x492a7621e055a924,0x2ec0a896256053b8,0xbce187629d141740,0x114800220001,0x10012290a0c2c127,0x707d0546cc8d66a3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))))) (A (A (A (A (s a25) (A (s a26) (s a27))) (A (s a28) (A (s a29) (s a30)))) (A (A (s a31) (A (s a32) (s a33))) (A (A (s a34) (s a35)) (A (s a36) (s a37))))) (A (A (A (s a38) (A (s a39) (s a40))) (A (s a41) (A (s a42) (s a43)))) (A (A (s a44) (A (s a45) (s a46))) (A (A (s a47) (s a48)) (A (s a49) (s a50)))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk B p11u2d3 p11u2d4 406 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem a0 : Q 0 [0x11088000020740,0x45008ca0af128461,0x4d844029800a6a9a,0xc029a14008a21108,0xa0530a8440488403,0x8a2610884400000,0xe8063829805f94c1,0x6e8029ca0af08894,0x14c3b2e8c5a8f30b,0xec52d8053003b2de,0xc5a0a72a14005329,0x82994c05e0a6814c,0x3a1d053053453080,0x61d4038576530539,0x4c13e097047821c0,0xfe077037819c0bfa,0x94c0ae53e4a65329,0xe6dc6d3729aec09e,0x632994c08e532994,0xe96d2f2980cc6532,0x994db602f5d94c03,0xe532980c01e6301a,0xed249240a05201e5,0x9948a40349028069,0xe15dba920180d0,0xd022b4fbcca9406,0xe354a052c5359945,0x31596d03993436a5,0x1b8c56fb15e6514,0xc0603f9519519510,0x1bca8b8e545c6ca3,0x294e54652980be52,0x9809c07839659659,0x6565c72b32b28bf9,0xb3f3703acd197468,0xca8ca8f32a2e34da,0x2534747294e529ca,0x5300fbecb72b8e59,0x5c6e395c6e300bcb,0x2cb2cacb8d66ca2d,0x36cced372a32a32c,0x4d10dca8b8e54754,0x6547472b8d155ca5,0x300794d1d4072b8d,0xc72b8e589cb2b8d9,0x95c6ca2e589b28b9,0x626ca2e565964964,0x9649649d49d4945b,0x24e4d901b24becb7,0xa80c00ecb2ca2d17,0xab33bd5919a2f76c,0xb3aa2d67ab3ab34b] := by decide +kernel
theorem a1 : Q 8 [0x894c22e1108ca,0x10708cae308c28a6,0xdc61101101112808,0xcbc808a6400e8020,0x740037a14008a203,0x7088882215100488,0x44845130ce416d37,0x80b9c8ce73cb35e0,0x2c97cf6d9af01720,0x43e4e60ce2301ee4,0x88e480d791506381,0x9c1c644406f099ca,0xb010dc24b6250884,0x650838444a110eca,0xc3111e5321112844,0x4a11128443b2b0c4,0x441ee1195321101d,0x416800bf428011,0x4422220885440114,0x8844875130ca8ca0,0xff46546561a20f76,0x51951d1ca5397468,0xbce52982dc065b96,0x595c6e395c72b8d9,0x95c72b0e561cb2b8,0xd971caca2e5e9b28,0xb4da75201a490289,0x64469330a2ea5834,0x90281480bfa1cca2,0xda499653299d0a6f,0x32a5641dea940a5a,0x5599528ae52daad1,0x3993436a5641cfb5,0x15e654a000250880,0x20804a8029ba008a,0x9ac400a685004b28,0x94440a6251285655,0x5888f22512ca0df4,0xc8ab30a880294201,0x889985d74a6ea2ea,0x2e835d1774783751,0x751d1b8d171ba0bc,0x1bba344a688cca68,0x94c08e0341a28a28,0x93a32d9383272783,0x8844000010400a6,0x80942224bc88882c,0x4a0a6819e1100a61,0x174410029a773800,0xa653053110298544,0x100c20188806ee7] := by decide +kernel
theorem a2 : Q 16 [0x1925,0x92592516c82c935a,0x2dcffa93a9215f64,0x6c80c2aec82c061,0x4f31e0f525965905,0xb26bd516ceaceb63,0xf9eaeb65c7ad6fe7,0xdb65c68bd5908ca0,0x20804a9d0014c0,0x1153588014d0a250,0x8a3a312844497908,0xa214712845109fa6,0x452d8025944a220b,0x30a8802942218899,0x844a1108ca137088,0x92f22220b1284526,0xc2211944a0010444,0x21e022800e802080,0x27d0a0045108888,0x2215100488448889,0x84094232829810a6,0x331009500c008894,0x2200820009742802,0x5944a22128944a15,0x9556223c89449425,0xe99128544014a132,0x22661128444a1108,0xcac3128453211002,0x32802088f2022800,0xe802080023d0a004,0x51f4222208854401,0x22112222610014c0,0x45d104946604a800,0x8894094049c41000,0x43a66f8025128965,0x128884a159556200,0x99015955624a3312,0x896508fa65adeb34,0xc88996b789422250,0x8892f22220b12845,0x321100008ba20802,0x2800e80208001fd0,0xa004510888822151,0x48844888984005,0x3000465e40950011,0x4104a11000eea1,0x4b2894222512a1,0x285441289405284c,0x8444a254c895322b] := by decide +kernel
theorem a3 : Q 24 [0x100d12892512894,0x4a26125368b44e24,0x96cb509e52251289,0x4ca489daac0a8486,0x3d2c524a11702830,0xe922490bfac89c0a,0x84f296245c0a90d3,0x6a0502928998e924,0x3cb62830e8a6088,0xd00c10da05029940,0x385f629b806688d1,0x4c1e514d00d32932,0xa1318b8068a6a229,0xa0180c2ee8079f68,0x696018bb1453d0e,0x1a2980c00f80697,0x7a92f525ea4bb1ac,0xc96b325d8d664b0b,0xfea63d4c6cefc1ac,0xcc61775992f5d567,0x634dacf559eab3f9,0xf4d96b3d51763e1e,0xa8bb1acf559bad67,0x6304104d6086c105,0x90517a82686c1e41,0x118393041a406fb2,0x59a1b07904d60c4d,0x945b28bd696ca2cd,0xddae964d45ea686,0xc1e754dea8b65c7a,0xa2d975a480689490,0x28164369339244a4,0x8140a416fd0e6522,0x926594ca07265224,0xaa50296656654bb5,0x40ed4579952e654a,0xa61108ca2508892,0x8cc447908cac308c,0x29b0880884422250,0x24a3310045320074,0x104002ce8500228,0x857c222208854401,0x22112222614924f2,0x751f7492272c16f4,0x1674034030436920,0x1b22350bec5c0334,0x468a680680692269,0x585c034534034034,0x301855f3ed00d2c,0x358068a79601a5d,0x8442200443a00820,0x8a011944a111251,0x9888f21595c61149,0xb0884414d1d18022,0xa6b10029a1422110,0x8a211111bda2414c,0x2a20091080622261] := by decide +kernel
theorem a4 : Q 32 [0x4ad35b4ad,0x35b4caa562a91694,0x1879d53a921ced2b,0x4aad534a569adaa5,0x2252156a52b4873d,0x2aa9492176a52a89,0x54a7553ad54e5b6a,0x523a956ea522806a,0x944b2eb58d2cb74c,0xaa4541aa712439da,0x7490da6512956626,0xb12598e896532891,0x50689c4ebdb4e921,0xc74aac5225a42ec4,0xa75128948a275a89,0xcb6371291c4a4712,0x910192c877c91db2,0x4a0c9d5464875d96,0x97939364061bf019,0x2833754593eb28b6,0x516ca2d945eb4b65,0x17ab3aeb63d516cb,0x8f545b2e3d516cd8,0xd5697aaab5557134,0x5c6e86eda5aaab35,0xa3ee86d55439eaaa,0xd555a2e871eda5aa,0x6badd555ada21b7b,0x553414435eadaaaa,0xc955564aa4928954,0xa4954cc74896030d,0xfa42ac4341b7403a,0x67695a6b6806a915,0x78c7806439da29d,0x2ab4aa01a01b290b,0xb00d14d00c061a74,0x3403403d6a01e5b,0x601a2980c01f8068,0xa78068c6c92c928b,0x65564d6d1716f649,0x5993a921af64061a,0x76556030cf80c959,0x98f5275b1b3aebaf,0x6d971eaf36677abc,0xf5b1b2e345eaceac,0xa0502a026b40821b,0x40a053281daa0702,0x686d407940a05404,0xd6810598e8140a65,0x3b540e04d0da808,0x63d440a496d81514,0x511281d6a052c4ac,0xa9a1c0a47029104,0x104d60cb5c105905,0x17a82686c10cb837,0xb05a6083480cd319,0xad306f609ac135b2,0x8b05a7ab81c169d2,0xc9a8b64d0d83cea9,0xb35a6cb8cd69b3d3] := by decide +kernel
theorem a5 : Q 40 [0x112d0,0x29298f2a54922406,0x26f8564267403018,0x97d404d68140385f,0x629b8d4035100d24,0x4d385c900e5ed440,0x30188fd14f00cc69,0x6018b968722980c0,0x3f807080d9259259,0x119225745893d905,0x93ca2f77a93a9224,0x76406cb4c0623f64,0x160311b98f07a92c,0xe2d911b20b64d7aa,0x2d9d59d6c7f311ea,0xeb65c68b00beb13f,0x9f6f5b5b2e345eac,0x88c45e230dcec44e,0x21f7586dd61b10bb,0x4da78b107c0da3ee,0xb0de2c46eb78388d,0xd623b1f6dd68b00b,0xbadc2e8140a809ad,0x2086d028154a071,0xa81c09a1b501e502,0x8150135a041663a0,0x502a940e35038134,0x36a021ff5102925b,0x605451444a075a81,0x4b12b02a6870291c,0xa4410413582cc70,0x41a41459a09a1b04,0x40e09ac169820d20,0x334c6686c1bd826b,0x466ca2c169eae07,0x5a74b26a2d93436,0xdef54d9ad365c66,0xb4d9e98542a15542,0xaaaac2a110a856d5,0x588af2296c2a02a1,0x50a85400a8544543,0xfea9002a00015116,0x2202a220a88aa4,0x428503a940a05251,0x292403cb02a2041,0x11a809ac50fba070,0x2688d40416a20502,0x92db02a28a201a01,0xeb500d2c63581536,0xc03453c035e82082,0x6b04d60834828b34,0x1341e4135821ef04,0x1a40669a68209ac1,0x35b28b6467ad6cd7,0x5820b35b20eb3b04,0xd079d487ab2e3d59] := by decide +kernel
theorem a6 : Q 48 [0x89,0x44a49240354a1838,0xc5ff9642f74ca01,0xa6500c0615715b3b,0xe1c1ed5129949940,0x340366778c70e4ca,0x4a9403c03596318a,0xf18d14f18c564345,0x301809f204d609ac,0x10410691778b9cd3,0x4d045be09ac13580,0xd1603bda0c766b47,0xcdb583c828b04073,0xb0198c59e69a088e,0x9019a19f34d04c64,0x33180c04e6341edb,0x6c63cae54c75b170,0xbae245c2d7db631e,0x5718cc62cf15bec9,0x176d95ca8a03c2eb,0x8062e66fb3bd9be2,0xeb806631638a83c0,0x366fbacdf2d8badb,0x5bc03318aff00cc6,0x2b37c5d7328944a4,0x9244aa502486f2c9,0xd4ca2502ca2d12a9,0x641681279df344a4,0x900d52816447a1c4,0xaa92a50389596258,0xaf1a91c68ac86912,0x47792809ad404d68,0x10456e814ca04541,0xa071a814082a026b,0x4aa49022aca0227f,0x5102925b648186b5,0x102488bd2b81a52d,0x4ecb6c91c08a0a05,0x2810455e8106268,0x1408a0a6c54e81c6,0xa80f28140a808cd0,0x20b2d028140d22a6,0xd038d50113ba8814,0x92276c9033951024,0x895d0381252c4ecb,0x4392381141041045,0x3f9314b82cb0414d,0x8a3c1341143837b0,0x726083480c4de696,0xcd041458cf7608cd,0x945a2c49e0a2cd45,0xd8e964d45accd075,0x4d9acb8cd45a6d17,0x24e4672233935d72,0x413fce466cd79067,0x11827734472405c8,0xa899c1067311e448,0xe2178aa20aac1269] := by decide +kernel
theorem a7 : Q 56 [0xc92c92,0xc928bd49d491ebb2,0x364063376416031,0x7f98f07a92cb2c82,0xd935ea8b675675b1,0xfcf5b1b2e3d6b7f3,0x703b2e345eace276,0xdb6b95caeb5b1592,0x48b89d471fb6c32f,0xcae345158baec18b,0xb6cae545670bae64,0x5c2acd9be2eb9915,0x679916d66f96c5d6,0xdade6751e7e67566,0xfe175ccb23c7db6d,0xb5c0e375758bb13a,0xedb0c9f038d14562,0xe175c4ed81c08bae,0x170bae64559b37c5,0x41e645d7322d2cdf,0x2de675ccea33170b,0xae6500d129944a25,0x945a2552c82d0248,0x6c57f344a44a6524,0x4aa502486f6ab13a,0xa490c7d5281d0e25,0x3a92a5038958948e,0x258af12686d238d1,0x590d224e25223bf7,0x517511dbba037455,0x6e80df06ea2e8ebd,0x11d3ba8ba39f4556,0xe8e5c91c7ba88e1d,0x11b38c5d117b8b7c,0x5ae834514512435e,0x89217fc1938365ba,0x2512924900d45006,0x6bcb21c3a6500d46,0x416a00cd786fe89d,0xaa25124a40351039,0xdcf924a298c6b2c6,0x3773e3514f2aee73,0x1a2980f244a25249,0xd0ddc0636f5140,0x1def2c86ce994031,0x5b3be1c1ed512920,0x1b2a201e87240340,0x3514c03596318adf,0x78c68a603017e545,0x6fb45301e4031af8,0xc6ae34f1a380c67,0xfc8cdf7632f598c9,0xc63e3170180df630,0xf5d98dd6030180c0,0x7c80cc6bb3180c06,0x331869d76630198,0xdf603017bc9cc6fb] := by decide +kernel
theorem a8 : Q 64 [0x9519519,0x5197947995171b28,0xca8e8e529cbca3cc,0xa5320b80cb72cb2b,0x8dc72b8e519b32b8,0xe555cbccb2b2e395,0x945cbcb28b4da259,0x49265451935e2564,0x8a4900d440e8724c,0xa2532892481ea320,0xb4492407dac383da,0xa4491ffa4a299959,0x6d4578d52e545643,0x52b3922591fba253,0x28951905a849af7c,0xd13b544a25949225,0x450935e593a48ebd,0x2486aea20743924a,0x2989596258af1a91,0xca8ac86912724912,0x4a4ca8a326bcb245,0x91d3a652650fbd21,0xa7a881ccdfc92514,0xdaac93299647cea3,0x20b51935ed5ade9b,0xdaa95971ed5adf8d,0x52e55adfaa959c93,0x2894ca2546416a12,0x6bdaa276a8949124,0xa44a8a126bcb2752,0x4868ea20743924a2,0x989596258af1a91c,0xa8ac96912724ca25,0x3289daa276a9d240,0x6e9944a651289654,0x6466a13ced513b54,0xe9239f4921bba885,0xdfa1c922545312b2,0xc4b15e35239515e0,0xd224e4c92c93a93a,0x923df6406c80c6de,0xc8cc062e731e0f52,0x596516c8cd919ea8,0xb675675b1fcf5b1b,0x2e3d627f3703b2e3,0x45eaca65129944a6,0x513b544ed53a480d,0xd32894ca25328944,0xb20bdaa276a9d247,0x2e92433f510c1f43,0x924a2989596258af,0x1a91ca8af0691272] := by decide +kernel
theorem a9 : Q 72 [0x928998e9205029,0x203227e58944475,0x100d240a01aa5687,0x128a6a289901a2d0,0x20311a0180c58e80,0x799de9f68140aa56,0x1ac4a4456fb1590,0xf00cd11a29b2e315,0x98c578068a60301f,0xe7da7da050292050,0x29658151020ded02,0x8154a271a8940a04,0x1c9a4933b6055c9a,0x5028940e25a052c,0x4ac0a9a1c0a47029,0x14994034932a2059,0x19e31ac6348a6512,0x92442f5103a1c932,0x994ca05919a8c82d,0x2c88f6a99489215,0xf4945332b2da8af1,0xaa5ca8ac86a56724,0xca2532894ca276a8,0x9c4ea924912a9409,0x21bcb129d2487e92,0x442754a0743894ea,0x4a940e2562523896,0x2bc49a1b48e34564,0x3489389488298442,0x32894221195c6110,0xacaab111e614d844,0x44221d4487e2500,0x2215111e5320221d,0x20f8544428442,0x2222890880151122,0x1130a061a524ca25,0x249951464d79648a,0x4900d440b223d0e5,0x522994ca6532c90d,0xd46416816447b585,0x3691252514ccacb6,0xa2bc6a975a2b21a9,0x59c034924885e884,0xe924480d17966da2,0xfa01a0183ca50be,0xc5c0334468a68068,0x6922561700d14d0,0xd00f3ed00d2c035,0x8068a7a145301905,0xf00d2ed028149028,0x149201e581510208,0x8d02086d02814ca0,0x18a83c6e04d0da80,0xf28104468140a54a,0xc6ec0a808cd02814,0x3403c834034b52b,0x2a6d8068a78068d] := by decide +kernel
theorem a10 : Q 80 [0x9bf6e6c,0x4b4162d16829ba1d,0x168743a0c70338a1,0x316882135f90099e,0xa6098e097e00749,0x6e4af44a70091f39,0x10410523fe040237,0x801d55600107c6ce,0x31708099c041b708,0x540a05251449224f,0x80c92f96448f40a0,0x617d8a6e31ab41e5,0x440349134e17229a,0x8a20180c2aea6545,0x5dab625806b2d0e4,0x5301815f00d02082,0x6b04d60834924873,0x49341e41358214f0,0x4164066334d07904,0xd609ad945b37bd6b,0x66bac1e79a593676,0xc9a0ea43d5905798,0xdd6cc30c321f8598,0xf23f84570bec5708,0xacd84115bffe123f,0xc25385f6ee77738a,0xe115c2bb159b080c,0x56fb85762b90fc25,0x315bed9de30f85f6,0x2b677c2fb159a53a,0xdc20bec462b773bb,0x9c070bb9cd773822,0xb7dc2cef158ac862,0xbd4560315bec56fb,0x7d813c56fb15bec5,0x6fb34362b7dd3135,0x1440a052492c4064,0x77cb2237a040614f,0x40c35a8a20180c8c,0xea42fb403cc82814,0xc2fb14dc0334368,0x144a58d38c62e650,0xd2c035968722980,0xc08f96d8dc6ed0e1,0x4dc08a6e072b8ddb,0x6d45d7114dc0e572,0xb8c78d859df8d14d,0xb627813517b0a03c,0x29b8114dc08ac562,0x9b8066913c53700c,0x53617d8a69acbd4d,0x2e340a05404d6950,0x43681048be8154a0,0x71a81c09a1b501e5,0x29404d68140a481,0xc6ac0a80915d440a,0x496d81514511281d,0x6a052d4ac0a9b605,0x238148a0410da050,0x20a050289408a834,0xe04d0da80f29028,0x140a05240e356054,0x48ae90292581552,0x42d742a0702a03ca,0x5ad581521d814447] := by decide +kernel
theorem a11 : Q 88 [0x481481,0x4828144b25b10ad4,0x824922504810a250,0xe5810a0492002434,0x7412410407f41225,0x2052052454748769,0x64b36c2063a40a40,0xa4144998e924ce4b,0x62112dd224289422,0xac08568492002437,0x7489092486156242,0x5fa0b101b2d2249,0x48964a7eb14b2c4a,0x749033ac5944a651,0x2a337b58931f74ca,0x27141d13a9d5469d,0x2495e893ea242ec4,0xa55458a5b6a522a2,0x987689c4b5a956e2,0x57a8940a65229ba1,0xda5966da297a01b2,0x487501c9a0500e17,0xd8a5bc033516ad25,0xe6a201a499670bb1,0x453514403018dbd3,0x2031de7da01a6500,0xf00d6c53b8c70aef,0xf551a2980c16f8,0x69760329392ca2c,0x964a3e48ed924a2e,0x4eaa324a1e0324b9,0x23b6406bb31eaa30,0x184d9bd92477649d,0x4c7ae2d909b23b66,0xf6bb1db226fd437e,0x63d546ce6f509aed,0x4796390caed8a0e9,0x65894fb1a32bb0ac,0x5c29ab0385d56046,0xdb2c80d865f84382,0xab13fd6596589ef9,0x602fc2b6c52277ec,0xb03b6d56c7635607,0x6158b85356070a6a,0xc0adb65925b0c9f2,0xcb331f6596582df9,0x6273e59240348149,0x2892489852481492,0x663a489cb6290290,0x2943960428924824,0x90c7d649041059d0] := by decide +kernel
theorem a12 : Q 96 [0x81,0x40a809ad02086d02,0x8154a071a81c09a1,0xb501e5028150135a,0x41663a0502a940e,0x3503813436a0257f,0x51029258ed815145,0x11281c8a052c4ac0,0xa9a1c0a470291041,0x4d60c4bc1069051,0x6682686c12c3826b,0x5a6083480f26698,0xcd0d837b04d609ad,0x945828bd5c0e0b4e,0x904d4582686c1e75,0x4d9a8b65c66b4d9e,0x98555558542aa854,0x2a110a856d5588af,0x22a6c2a02a150a85,0x400a854454afea90,0x2a007555800880a,0x88af282a00544488,0x50a0752900c28915,0xdd42966d856a40a0,0xa248941135d20428,0x9439604281248009,0xd7d049041029d04,0x814810a05122b7a4,0x89592d8856a40a48,0x289225044cf4810a,0x250e5810a0492002,0x4357412410409f41,0x240a4a2499cb1212,0x428902902943960,0x42812492002442f4,0x1249267208ace904,0x1025d04814814924,0x806b25b149289128,0x2263a40a40a50e58,0x10a2492092442759,0x2410408f4120a249,0x265044bf4810a240,0xa48148abf23fcb02,0x140924920021122a,0xba434f416412454f,0xc2ad8845341021d0] := by decide +kernel
theorem a13 : Q 104 [0x40,0x582e0ce48ec06b9b,0x202e02e42dfce62b,0xb6e086e48e96be1,0xb01722a46f041560,0x35b98d2c92c92c92,0x8b641649ad16d67d,0x49d492d7b2036406,0x4676416030a798f0,0x7a92cb2c82d935ea,0x8b675675b1fcf575,0xb2e3d6b7f3edeb6b,0x65c68bd5949404d6,0x81481052072c0a80,0x967d440a408296d8,0x151440a8814ca075,0xa8148104b4e9338d,0xd81512c6ec702a6d,0x8152e054a8140a80,0x9ad2a086d020969d,0x2a940e350381343,0x6a03ca052809ad02,0x8105240e5815012c,0xba881492db02a28a,0x22503ad40a589581,0x536c0a4702911272,0x209049c8824e449c,0x8444c4b100820824,0x2cf8104859702204,0x104802400824e42,0x2108044080a84502,0xad07949028149028,0x14b2c0a8a028b501,0xe5528078d44e04d4,0x5a80bcd440a04148,0x9db02a28a201a070,0xed0296356054cee7,0xc0a29e0528c480b1,0x202c410482081d13,0x10c4127220104104,0x44081040a88811,0x824012000e1c21,0x4084b6cae376d8,0xd170a6e045370395,0xc6e376c28ba8a6e0,0x45370395d6e1bfe3,0x61771a29b6d6f026,0x88f6150628229a83,0x9de0453702ee7145,0x37163c537033c536,0x15d8a69a1bd4d313] := by decide +kernel
theorem a14 : Q 112 [0x48,0xb127220824e4410,0x444882082410411d,0x79898b6208209186,0x2082088a24402000,0x3a9001d084013a10,0xb1e7cb35e03de4e6,0x183e730c0f092ffc,0x99b8f38c361c61c7,0x9a3a361c07b96e3c,0xf337216de45496e4,0xaf048722239f84c1,0x3baa8821c74492d8,0x35b0411188c10592,0x4468326b60821b04,0x1a494e69a6825f70,0x416471ecea688cd0,0x4662366bd209b4b0,0x4d1183a90cd64bde,0x9205028140a59605,0x4408393492676c0a,0xb93514513281daa0,0x5028154a25945e37,0x2cd407d4b32b02a6,0x8702a5c0a95240a0,0x5444a4962ca2f2d8,0xa4502806a201a489,0x585d8a4532088d32,0x88d0281da8a6e64,0xd11a441e545132c9,0xdd33b54034b32b6,0x29dd0e654ac837f0,0xd4aa026b50135a0,0x412f3a055281c6a0,0x702686d02a026b51,0x20a4903965012df,0xa8a225416d40e041,0x492db02814b52b2d,0xb277240825df5013,0x5a04169a050281d8,0x340e354041aea03c,0xa80c4bd028140a05,0x34ec1a071aa025b,0x751444a82a281c08,0x29258ed8140a5b15,0x9687277204bae08e,0xc12e7820838304d0,0x4b8e08cc1e494583,0x93c1b81c1c99b936,0x9820d20323b9a833,0x7260e4e924dc996c,0xd049783349d19b83] := by decide +kernel
theorem a15 : Q 120 [0x81044690281,0x4368104cce92071,0xab02686d44082902,0x9ad248115205029,0x25b605440a051281,0xc4b40a5a9581536c,0xa47029140822340,0xa40a0502086d02b6,0xab02688d440a0502,0x8cd028140d28115,0x368140a052489db0,0x2a205028940e25a0,0x52c4ac0a9a1c0a47,0x2911202c482081d,0x131a201208c41272,0x2082002204082080,0x2a102841202c4102,0xa1132f995d028100,0xefc21004a8483a1,0xd08ca110e88882e1,0x4d87404422111280,0x223a30a888f29900,0x3a00015064f42801,0x14476e02a8aac441,0x1002a2244285130d,0x224058901624e441,0x2191c40a88811048,0xb10482081d131a2,0x904833104102a22,0x440200024007421,0x4a84a02f969bc8,0x339cc31f98dcc5f1,0x59c8262790460b90,0x67cc88c0879b242d,0xfc8a933c10644475,0xf09827f56021cf84,0xd339e59af2730671,0x19c92eb924e79911,0x9c9b2405c8a931c1,0x644487f099cab01,0x55c269920cc67202,0xe5833d649cc2cfc9,0xc3ea92fc1264906,0x728e9e33066ac044,0x71594c2e088d9659] := by decide +kernel
theorem a16 : Q 128 [0x6a76,0xd4d81e25ec28b48b,0xae24d11e5760f6d8,0xa0e28a29b8b6292f,0x1395caed76a2ca2a,0x6c536d89e07533fe,0xc2b3853732292f12,0x28ac537322eb9985,0x379914966b2f3349,0x9bd02088d0281052,0x809ad029245bdb02,0xa025f750135a0410,0xda041343a055281c,0x6e3702686d407951,0x2925b1d81514516,0xd1badc6a5a95815,0x36c6a2d8a6a34104,0x135b4dcfe086c106,0x904cfe682686c1e4,0x46cd704d6086c106,0x927f9a69a1b07904,0xd609ad9458223d69,0x6088cd0ddae904d9,0xd82686c1e75219a2,0x3641de688d975a01,0xa50077b44a48140b,0x28b54a6742ce2522,0xc97bd45834902814,0x89efa1c4a4545132,0xc99dd02c88d3299d,0x2c29b40a0520732b,0x1291da8ac8799344,0x6a5641cf8862bcca,0x94569b52aaaaa6b5,0x556aab6a266fb556,0xaf34a2a9ad555aaa,0xda4efb556af349aa,0x9ad535ca3c795d74,0x86ed6cbacd75daad,0x21b579a696ab28b9,0x41cec90d06eb95d7,0xb634d81e376170a6,0xe04d0de071bb6da8,0xa28a6e045370381c,0xed71a2b38dc09ac,0xc7d85d70a6e04537,0x228ac5373229b99,0x14dcc8a6e6502814,0xa50135a052481cb,0x2a020b50135a041,0x35a0502a940e3503,0x813436a03ca88104,0x36925b60550da8a2,0x88940eb50296a560,0x54db0291c0a45250,0x77b44a48140b28b,0x54a672c4a45961a8,0x89490281489cfa1c,0x4a4545132ca2d024,0x86d32816447a54ca,0xa5029039958948ed,0x503993446a565c7b,0x515e64d0da9732a5] := by decide +kernel
theorem a17 : Q 136 [0x104e5e09c5c1d4d,0xfe09a6e704d4e08c,0xc1393820d253728f,0x9a5b341046608cd9,0x458233d6260f4c13,0x538ee964d0efb268,0x3aa6cd641fe6b281,0x40a0503b540e04d5,0x1a48104e3e965815,0x134fa05029244ed,0x8151028144a0712d,0x296256054d0e052,0x38148a48104e2e81,0x40839605404d2ea2,0x50290281499db02,0xa288183340c19a04,0x1387a6503a540a4c,0xe35604d65a8a94ce,0x372cf026b2d405c7,0x9adf8152e054a814,0xa041383a80f3b54,0xe04d45a80bcd240,0xa05020e58151440a,0x4913b605451444a0,0x722814b12b02a687,0x291c0a4763b6a63,0x37fe25ec28388bae,0x275347ed760f6d8a,0x2f08a29b8b62a6f1,0x395d2ed76a2ca282,0x9b1478badb13c0ea,0x6f7d8564514dcc8a,0x4bcc8a2b598bae64,0x5d7330a6e571be64,0x5259acbccb26efdb,0x1a69b9f1bb0bb026,0x9b3f1b8ddb6d4514,0x5370229b81c6e376,0xb8d15678dc09a3bd,0x85d70a6e04537022,0x8ac5373229b9914d,0xcc8a6e650209b7d0,0x28104dae81051681,0x1414da2d02902814,0x823b40adaac09a6,0xcf40a052489db02a,0x205028940e25a052,0xc4ac0a9a1c0a4702,0x9186c7cda8e3ce1a,0x9fd86bf61a8e3ccb,0x66b771bb8de52e43,0x57c353c34fc34bc2,0x4d1f242e3c8a94bc,0xa1e090e4447bf098,0x287551043ae8925b] := by decide +kernel
theorem a18 : Q 144 [0x4082,0xd340a80a2d40625e,0x8104ebe8140d281c,0x9b40e04d51a80bcd,0x20a408275740a59,0x60540421ea205248,0x9db02a28a2250389,0x6814b12b02a68702,0x91c0a45205028104,0xd68158c6b026b4d4,0x51028140a4933b60,0x545144ca074a8140,0xa055281c6a05404e,0x9e96656054d0e054,0xb8152a04111a0502,0x8140a0502ca076a8,0x1c09acb4902088d0,0x296581501e502814,0x92276c0a88140a25,0x3896814b12b02a6,0x870291c0a4524082,0xd340a40e58150119,0xa88140a40a052676,0xc0a8a28818334082,0x7474ca074a814b1a,0xb02a2a5338dcb3c0,0x9acb50171e6b7e05,0x4b8152a04169a050,0x28150119a80f281a,0x503b540e04d65a80,0xbcd240a05020acb0,0x2a2881492276c0a8,0xa288940e45029625,0x6054d0e05238148a,0x4140a052d8ac0a8,0xa20412e7a4932ca2,0xf6c0ab9351404668,0x107268140aa51249,0x49f1b8b7813596a0,0x273f5144ca076a81,0x4b00d6054d0e054b,0x8152a04145a808ed,0x209cdd022a6d038,0x13546a02f3408281,0x4e5e814b2c0a809,0xabd440a4913b6054,0x51444a0712d02962,0x56054d0e05238148,0xa40a04138fa05631,0xac09aa351028140a,0x52499db02a20502,0x9940ed5028140a65,0x3b540a8083dd2cc,0xac0a9a1c0a9702a5] := by decide +kernel
theorem a19 : Q 152 [0x40a0,0x5029440a49120e58,0x151404d6a026b40a,0x5528078dc6e04d0,0xda80f2a205254adb,0x2a28a201a01eb50,0xd2c03581536c034,0x53c034bb921ae493,0x99caa8b8c1464d1c,0x9399caa530699155,0x5d6e571cacca3355,0x573956031392b0e5,0x71b22397967140a0,0x50281daa071aa03c,0xa0502a0233501e50,0x28140d3b540e3540,0x4c1ea2052489db25,0x1444a99540a80a58,0x95968724720413ab,0x826b04d62373f82d,0x305904dafac0c136,0x60f209ac10d820d,0x254729f9a4b34104,0xd609ad9458233d62,0x6088c1e4374826ba,0xc1341d5366b21073,0x5949404d68148105,0x28105a690396054,0x4c0ea2050290281,0x4b6c0a8a2061ad03,0xd68104469940eb5,0x29038d5813436a2,0xa5338dc6e04d0da8,0x8cf35bf02a5c0a9,0x763b2a63697e25ed,0xb6a28a0e229b81d5,0xa6292f13a97ff6bb,0x7b6d08a29b8d153,0x789caeb76bb515d1,0x414d8a9c5d6d89e0,0x7511ec2b228a6e04,0x525e64515ea2eb99,0x175ccc25b9427991,0x496686f32c9dbc48,0xd3f1048247989a16,0xde62082093910411,0x12208208208208aa,0x244020003a9001d0,0x84013a10a9028140,0xa5b158151440a493,0x3b605450119a041c,0x9a0502a94492527c,0x6e2de04d65a809d9,0xd4513281d2a052cc,0xac0a9a1c0a9702a5] := by decide +kernel
theorem a20 : Q 160 [0x6a7654,0xdade376d93628a08,0xa6e04537026989f2,0xb8ddb61453453702,0x29b81cae577cf20e,0x1745418a6db5bc09,0xa23d85c70a6e21e7,0xc08a6e045628a6e6,0x4541e4dc28385062,0x9a686f534c4d4408,0x26b408277f49038d,0x5813446a288140a4,0x92db02a28a26503a,0xd40a490392809ddd,0x2d4ac0a9b6054b81,0x52a0502814a20524,0x81cb02a2809ad020,0x86d028154a071a81,0xc09a1b50105a809a,0xd02925b60540466a,0x288940eb50296a56,0x54db0291c0a3520,0x502810516a204119,0xa05205038c6b026e,0x4d440a05440a4933,0xb605440822340822,0x340a076a81c09a23,0x501e545102c8cd03,0xa540a59958153438,0x1528212fc0a9602e,0x2e73cce602d161c,0xe4d75c05c87779cc,0xe60ce2b0e9e088e4,0x80b9152b3820c888,0x57e13395602ab84d,0x28140a052809ad02,0x9240e58150130fa8,0x9ad404d68104b4e,0x8154a2afe371b813,0x436a020b51028105,0x25b605451443ef40,0xeb50296356054db0,0x2824f814d3f04104,0xd6d373f821b041a4,0x13a39a09a1b04460,0x9ac135820d255734,0xd341e4135826b646,0x6088f5a582d2f343,0x76ba41367609a1b0,0x75219a2364d65d69,0x2803bda250281651,0x6952b14ce58948b2,0x617511281455f4ca,0x48a9f99bf8948a05,0x911a05911a8a2659,0x1f3a674a9940a076,0xad6f3732688d4a08,0xcd52b6ab1291cd6f,0x4de654ac847f32a5] := by decide +kernel
theorem a21 : Q 168 [0x310f625eda1c,0x2db9d169db422acc,0x5b5674bcc8a4ba76,0xd08a2dab3cc8b85c,0x2eb9117436b313d6,0xc32ef636bb8f3aee,0x3cebb1dbee86bb51,0xaed4692492595392,0x49240e172492845c,0x902b2cb53090e4be,0x439b390e58e4b95b,0x90e4fefb6d90db68,0x140928b489516292,0x25624949f62b629d,0x40a01a2593cfac41,0xda0503b514dc49a,0x234e921475100d24,0x4a01e17629d51444,0x9240f44923bc8a2d,0xa2513895b14ee25c,0x25bc492c26912427,0xf8b691c71293924b,0x2c9e7165b93892f1,0x7892d96f8bcc9019,0x2797c4764e24b219,0x2c2789e3c9199393,0x249d487acef1a593,0xc93c92d86cf6c96c,0xb2496cb725e7af6c,0x9edc05ce64e67301,0x722b0ece0d6e405c,0xe673cce602d589ba,0x1470446e86e732f7,0x22a530419cce511f,0xfc1d92d1f9cab015,0x5c26950135a809ad,0x5281c6a0702686d4,0x4168105404d6814,0x92072c0a8098fd44,0xa496d815144aa25,0x3ad40a5a9d81536,0xc0a47029149404d6,0x8140a050281481cb,0x2a0263751028140,0xa050296d8151030d,0x68186b40c35a0551,0x1a6503ad40aa5038,0xd40e04d0da80f2a9,0x4ce371b813436a02,0x33db02a5c0a94104,0x1359dfc760b31c10,0x6904ebe682686c13,0x23999cc5e09ac12f,0x3820d256f34d3436,0x84c13582787647e,0xe08ef51d822b7a59,0x343ce69a1b07dd48,0x6684d909b9a1367d] := by decide +kernel
theorem a22 : Q 176 [0x104000,0x114041680e8000b,0x8408c058820745ab,0x1c08011080091c85,0x663603b9b2db6476,0xcbabd96ffacea604,0x200001684000000,0x20000a800803d380,0x8f6e826826b56998,0xe8e69bfe2d4c5145,0x14562c22ace11610,0x45828a2b86116117,0x584116d84585662c,0x22c208b21158ae51,0x45608ae430d30e30,0xbafff8dbeee6fb1d,0xb3bce6fb6ffbecf6,0xfb6da49249339649,0x249422aa92256592,0x5a55b150c381528f,0x8d98ee6639bf98df,0x7e636ffbecf66394,0x7a496595a9249639,0x658a49422e47a74b,0x622e5a121db93b88,0x2c967af25fa93859,0x2ce64bf7067b25fa,0x1e9c00254008,0x128ab3c0044002,0x938040052e4284e6,0x6030980f56030bb8,0xda4e036ffaeea69,0x2a524a29852de492,0x4a20611724945215,0x928082d0308af2aa,0x1a6d21b33c86da72,0x18ec96d4f21fa9b9,0x190fdd887b6840b6,0x842edb6da1c05b46,0x745c28162c80a800,0x95005918a1314262,0x84c51dc27317d17d] := by decide +kernel
theorem a23 : Q 184 [0x22150019,0x4fce06000544a250,0x64150a894008094,0x2b8d58a6426512e3,0x603b980c76036d80,0xdb6033d92ce60016,0x8180003a2d0e8180,0x7d7015032588490,0x552c493ef93ea4e1,0x64c8c9f493d92ce6,0x1f5c00650d81,0x800a894640094019,0x820904e6603098,0xf56030d380db603,0xa998da4e150a8002,0xa04a060150a8444a,0x2d0ae35021502d02,0xd18d402a0208254c,0xce909d213a433e03,0x6dd35335abe2d02d,0xb42a06400b42a,0x6400b42a0252844,0x2a0650db2e31bc42,0x7884cc63bc5478d0,0xcc6a3db2baedb6d4,0x5c29b81d4f8f89d7,0x625edb0ae114dc7b,0x7175c4edb5d4f5f8,0x5da8a6e07511ec55,0xd85d6114dc08a4bc,0xc8ac8788a4bccea7,0xcf175cc8a4b34362,0xea688c480b104104,0x1047444488009000,0x440080009001d08,0x4013a10a09f1c1f4,0x18582cc704e64bb5,0xcb6a310410411d05,0x8889100120004400,0x80009001d084013a,0x10a09efc1f41b983,0x2d706864bb5cb6a3] := by decide +kernel
theorem a24 : Q 192 [0x221d088773a6b2d,0xc3a1d442200c0000,0x1032000410481252,0x64b6fcd49923b27d,0x25466d0c0443a889,0x463400110e804819,0x8808044221108a,0x24228240b31b36e6,0xc877d9f59f593d9b,0x4312874221dc6874,0xea206005a06206,0x41d003a83a824092,0x7f727d36e648ec9f,0x49519b4301d01500,0x9401800001880a8,0x3200007d7011fbd,0x4d04d6ad331d36d,0x54f1cc5b2bcc0765,0x900602d9402250,0x8a4620d12e34020,0x190200190081b23,0x3426684cd0992c77,0xe9ecd39cb6b06561,0x824e26a26832cb2c,0xa682239659653419,0x65365f6370309c0c,0x261bf1da8d4703a1,0x80001280110a8ac0,0x128b44a2b844a,0x16855041544895,0xac5668ad072378d,0x80ee6031d80dbfe0,0x33d80db6cef39800,0x250e8a0002512c,0x171a0001108a0822,0x44b29f9d63453453,0x5071b01dcc063b01,0xb6c06a301a8d0743] := by decide +kernel
theorem a25 : Q 200 [0x480b104104103,0xa222440048000220,0x40004800e842009,0xd0850503e084c185,0x82cc705abe4c17cb,0x67b1041040e88891,0x12000440080009,0x1d084013a10a0a,0x5c109830b0598e0,0xb57c982f96cf7b6d,0xb0b0a6c5c283a6d8,0x8785845d48a0e9b3,0x5bdade2e141d0578,0x541e82828355e82b,0xd88af1ce96e665bb,0x987dc765b39b3be4,0x65b3d96d01e20800,0x1000220208208111,0x6e35022010009000,0x44004a8481998213,0x426087bc16af80e,0x466d4d555555aa8b,0xacb7b5535d555469,0xb55341455b552552,0x5527168fb33da3f0,0xb0f38efb723f4f6d,0x1f09d34d35b9dd2c,0x927ffc6941934aae,0x774d2cb764fdf8d2,0x8334873ba556c9f7,0xe9c699deb4cee989,0xd6f5a75d4873b650,0xe439de34b21ced0,0x6eb0ebac30e8443a,0x1d443a110ee74d65,0xb8743a8808803000,0x40c80010412049,0x4992dbf352648ec9,0xf493d9ad5f0ebac3,0xe8443a1d443a110,0xee343a0075100600,0x5a0620641d003a83,0xa8240927ff27d361,0x64b31c9f49519a73] := by decide +kernel
theorem a26 : Q 208 [0x8200,0x219c00159626808,0x20820ab3d00005a1,0x6004a25400528428,0x4e36030980c26031,0x1f80ce6036daeea6,0x20800085f0007654,0x2ba0208208254791,0x68ab3c0801101d54,0x267002512a002942,0x14271b0184c06130,0x188dc067301b6d77,0x5310412213c40a88,0x8110482080011000,0x12000880095090,0x2130599e084c1117,0x827327d34f7248ec,0x5e324915883f064,0x8aa0bc105580d6e6,0x3486d08e1b0984e1,0x61b39fbeb47cf620,0x8209016208891041,0x41220fc41045512,0x200000ea40011001,0x3a10a0fa0fa0dcc1,0x113827327d2d9ee4,0x9106f21324915950,0x4e090e44630c98aa,0x20b0d124b7ec6d27,0x7345887d174345fb,0xd35188200020bc00,0x1d9504e80820820a,0xb3c0801101d55338,0x128950014a10a13,0x8d80c26030980c41,0xe033980db6bba9a4,0xa52924a954a06940,0xfe495a52a5249528,0x1c2ea52a92652a50,0x395295881a732b52,0x95c2bd4a971a290f,0x52686d5b4c4f52a5] := by decide +kernel
theorem a27 : Q 216 [0x91e600d0b6,0x12003400400075,0x21008ea1bc009d48,0x50514e0a4c1b982e,0xa705eee4a4cb6ea7,0x1008208200000000,0x8a4201040009a080,0x2485067fe0c9bc18,0xd78228f0686cc6bd,0x671af000b4008000,0x740447800540000,0x219c244fa09a09a0,0x9a727a39a7278ae4,0xf08808808da8970e,0x80e8191025b510e1,0x5000c82a1d000482,0x36c4c2a0644152a6,0x6360309b2136546c,0x89bd9a198d460082,0x88f000b65443a0,0x20940003a1610410,0x412a3c8b4559e040,0x128945a400a50850,0x9c6c077301b6c062,0x5f019cc06db5dd4c,0x411d0e8750000,0x104750ee150ea000,0x810ce0217d0a1510,0x4e858c314349287,0xf27d49dcc93992ed,0x727dc19ec4104120,0x8222441041048877,0x1041151112200000,0xea400110013a10a0,0xbb5c1f41b9822570,0x4e64fa5b3dc9221b,0xe4264922b2a15c12,0x1c88c61931544161,0xa2496fd8da4ee68b,0x127a2e868bf7a6a3] := by decide +kernel
theorem a28 : Q 224 [0x11289,0x492492467aed18f9,0x6c55a976cbad1a99,0x44385f629bb141e4,0xd5a482d2492ed984,0x5d8a29a4976b0a53,0xa72edf696018bb14,0xee87629d84060300,0x480b104100026020,0x8000024240588222,0x84f1000268080954,0x902ccf06160fa08a,0xdc16a7b32337d041,0x4d6d30410590516,0xe83041e4460821b0,0x41a513e69a682088,0xc1644687f4238268,0x8c135d2c9b3b34d0,0x75219aca2fcd11a0,0xc462082405891e62,0x9041045444c8820,0x8000022908240588,0x2088f222c4400088,0x9108505dbe0dcc,0x1f41157827365dae,0xb33d880410410002,0x6100000012100820,0x4d040124283287,0x64de0ca1c115383,0x3af667eeb38d7882,0x24798004134a40,0x240068008000ea4,0x2011d43b8013a90a,0xa2dc14983730608,0xe0c45c94996e08e2,0x820904113220820,0x8a42091e6208,0x222c311622000440,0x4884282edf06e60,0xfa08a7c1a1b3eacc,0xf724922aea25c121,0xc88af91161c79b32,0x44602d98aa20b0e5,0x24b693b9fb1b458a,0x5d174345bb5fa6a3] := by decide +kernel
theorem a29 : Q 232 [0x49049215,0x2c08512480590434,0x6f24f24f0ef517f7,0xa2a8f235d2c52482,0x492492c96a425520,0x80410d23c13c13da,0xbc3bc7314f7919eb,0x1489492596a52ab5,0x490bb5295492176a,0x54a96441d2ed4ab7,0xd8daec26bbd5aec7,0x6a3a1aed46bb463a,0x651289651be894ca,0x24541a2703a86d42,0x41689653292489cb,0x2a249242ec0a892,0x5b407136a5a9d815,0x36d8a82828a65129,0x944a6513b544ec75,0x65a8482d32894ca2,0x5328944b3b544ec7,0x565a84bcd2492467,0x8bb029d492da0389,0x452c4ec0a9a1d8a8,0x2828b24b24b24ea4,0xeacb25e6c96d946b,0xb2bb463becb69bc9,0x93a3659659d566e3,0x9debd3703b2cea8b,0x59eacb6587aa6f56,0x5b2c34da2d169249,0x949944a4ce581512,0x44e290bb02a24994,0xca5b407336a4ced7,0x60544ca676b89344,0x781d436a56597b62,0x5414195128949249,0x246be58151328d4c,0xa218a5b44e05061b,0x50905a489c521760,0x54492da038c76a59,0x7b02a6db1505041] := by decide +kernel
theorem a30 : Q 240 [0x1d0110150e8,0x44008056d898544a,0xa80320aa21501d01,0x2168556a11010454,0xa198d80c26c84d94,0x77b23b66866351a0,0x41492481d8ac0a89,0x2925b605440a041,0xda0502a9449291f,0xc6e3702686d40522,0xe920695902a0296a,0x56054d94a0e054a8,0x140a041487a05328,0x1c8340e04d0da808,0x2d020a0524903960,0x54051fe902925b60,0x5449034ac815014b,0x52b02a6c91070291,0x40a0502088d02814,0xed503813436a03c,0xa05028140a050281,0xa76a81c09acb5014,0x7ba40a4913b60544,0x9024ac815014b12b,0x2a685220e052208,0x20a41c1041d41359,0x6083dc1072608348,0xd1de696cdc983e8,0x20b28b4583a828b0,0x5c68ba593516c9ac,0xb0587aa6d971a2cd,0x45b3d380b80b9cc0,0x5ce602d155ce4d75,0xc05c88ff93983388,0xc47b92eb9202e455,0x1ce083222ab84ce5,0x544155a24d28940a,0x492491203477e5b1,0x48e740365a68140a,0x1c2fb14dd89a1b5,0x693ca40349134e17,0x62ad6426920180d6,0x40345301a5806b62,0x9dd0a2980c82f806,0x9769265249139605,0x4492485d815124b4,0x52d6e0702a6d814,0xeeaccf41c2f51dea,0xd4fd646833dea8df] := by decide +kernel
theorem a31 : Q 248 [0x49f800,0x12505a000004a15,0x850008800150a51,0xace140c2139980e,0x160316380da4e037,0x6b80db6fb3d80052,0x82012a00002080,0x2400444025c04100,0x4a8088771aa986d4,0x439980e160315f80,0xdabe036d80db6433,0xd80e80e8545a0009,0x500056dad8b43aa8,0x120a8540740485a,0x155887404114e826,0x664facc2c948f923,0xb24e64b3d8024058,0x8200008808201000,0x121044488008aa10,0x4aa481667830b05,0x21e08ec16a7b3e9a,0x7b04104460820b20,0xa4bf5041e4460821,0xb041a524e69a686c,0x105820b33b075044,0x608cc474b26ced93,0x4360f3a90d949b88,0xcd11b2eb10410444,0x88009004008000ea,0x4007421004e84282,0x92f07d06e608ec1a,0x193e96d460402410,0x2640004000452010,0x44421004884283,0x1b06e60a41c1f417,0x57b3eaccf605a040,0x200100000e810002,0xa000002493a09a09,0xa09a1da39a6d8b53] := by decide +kernel
theorem a32 : Q 256 [0x1d1,0x22004b78004a804,0x4410408896d558a4,0x3c43088088088953,0x3800158800a50991,0x7d9980d26034980c,0x5fe036af80db6bba,0x9800009670005655,0x5a00400559e00016,0x85804005284284e6,0x6030980f56030ab8,0xda4e036daeea620,0x1000044040000025,0x5d0003a320440150,0x8140254240a57c10,0x98213042609cdc9e,0xe4f35bee03a04020,0x40100201000025,0x5c0010000002bb00,0x20004bd5ea49a49,0xa177a6afaf453d87,0x440880129e020111,0x4102225b6262acf,0x10c22022022254ce,0x465400954a132,0x2fb1b01a4c069301,0x8b9c074301b6d775,0x3db6d85cb3170a0e,0x9b6c28a2e045074d,0xa1145c283a0b85b7,0xa0e90ea45061750,0x73341c2d063b2db5,0x7df6dff419ed06db,0x4824904902280842,0x8249fe4153928fbd,0xd0bc73ce4fce1f15,0x9ef387d248149267,0x2c92492172a92408,0xab0292d6ac0a8760,0x51b33361668b3cd9,0xdb98db6833d9b397] := by decide +kernel
theorem a33 : Q 264 [0xb4,0x269e16e000004,0xcfa005ab2667a09a,0xd5a1a7a693a09a77,0xfbbfea6000000800,0x540a028a7a99a0,0x9a09a1a3a8a7a6d8,0xa7b00000259c0400,0x997000b50028,0x593bfd3bfd24d,0x6ad0cfd349d3bfc5,0x3d80000997010020,0x2acf0000b44ab00,0x80b45aa50a917577,0xfccc069301eac063,0x3701b49c06db5dd4,0xc0492a4050a09041,0x263c20824c3e667e,0x9ed5e197e693e77,0xfc27bc131451454b,0xfc2dc584559c22c2,0x28a2b5bdadf08b08,0xbac22cb08b08b08b,0x216b7b5be515aded,0x6f86159c30ca1399,0xbee16fb187c53da4,0xefb6ffbecf6fb6d8,0x96f000096,0x7845000080092497,0x75ea49a49a39a727,0xa70fc2df701d0201,0x2000200402000,0x4b7800200000057,0x60004004bd5ea49a,0x49a183a39a918a7b] := by decide +kernel
theorem a34 : Q 272 [0x9df00084500001,0xa2a4f3af524d24d,0x1cd393d393e16fb8,0xe80000004000000,0x13be001680aa000a,0x165235ea49a49,0xa1bba39af453d874,0x44009d701002012,0x8ab3c0002d12ac02,0x2d16a942a45d7d8,0xd80d26034980c6de,0x3a180db6bba9800,0x273c0a000000a802,0x80826999e826b568,0x6be9a4e9b62d4c00,0x4e3802d0800000,0x150280826999e826,0x82686ae9a4e9b62d,0x4c000016a0008280,0x22805334135a,0xb442f4134d274eff,0x14f6000020000e80,0x500008049bf4134,0x135ab44274d274db,0x16a6000020000000,0x997400152ff80016,0x11f5c21536e9af0,0x984c261309eae29e,0xd2770fb87dc3edf7] := by decide +kernel
theorem a35 : Q 280 [0x8000200009d701,0x29e8501d013a1630,0xa85064a85c9f5277,0x325eee4fa4ba9f06,0xea70000154000007,0x42a1d400012ce044,0x28002742c6150d24,0xa83c9f5270b24e64,0xc8c9f7067b000015,0x4000007500004cb8,0x96f428002742c61,0x50a0c950393ea4e1,0x649cc99193ee0cf6,0x943a0008854444,0x1680000098f0a888,0x5000550002a22442,0x26140c34b2edf49c,0x2d94ffb2736646cf,0xa9b3d8940943a008,0x2220b01142a20002,0x80261d0a0044444,0x1604428820091011,0xeac61a5530b2edf,0x49c2d91e7b27367d,0x66469b3d80000e80,0x2a8d6d002500016,0x8580802270080091,0x8566660385b33ef,0x6486ec9cd96dacea,0x6000000000800024,0x927dd7a9269268e6,0xa469c3ee1f6fba49,0x205049266fa09209,0x60b221ade80b9604,0x24f7e99e85e1bfe3,0x9e91ef5dce7bcd3f] := by decide +kernel
theorem a36 : Q 288 [0x2,0x50e800221511105a,0x271c2a22140,0x115400442a224454,0x4c28186965b7e938,0x5b23f76613ecc8d9,0xf5367b49320344a4,0x932a940b223c922c,0xa65129249bf54a07,0x439948a653281676,0xa9952b292a503995,0x9952ed4579952e34,0x564352b2a47cca95,0x32894ca253289daa,0x252492255289c93a,0x490fd24936e903a1,0xc4a7524b12b1291c,0x4b15e25238564348,0x92a3fc4a45925925,0x92543ec82c9503ea,0x49215f99b29f7653,0xce9af652ee95f4a3,0xe0f52596596753ef,0xb3ab3a9ebfe7ab2a,0x37d7e7db6545e3bd,0x5900000010001100,0x4d380a8110a0000,0x124936fd24d24d,0xfbd1cd48d7bed4c,0x1287400110a8450,0x133e04428004,0x550002a1221130a8,0x6965f8e9385b2a27,0x64e6cc8d9f5367b0,0x4a1d01101516845,0x4d384400aa15,0x812d0100112cdf0a,0x84484cdf2db2fc74,0x9c2d91f3b32364e6,0xcfbe9ec3a1d0000e,0x8750000400013be0,0x255d0a03a02742c6,0x150a0c950f93ea4e,0xe649cc9f49f7067b] := by decide +kernel
theorem a37 : Q 296 [0x254,0x84a8492482542552,0x48559048041502ac,0x691e09e09e09e09,0xe1d8a73cfef54a4a,0xe2ab4aa25242ac92,0xa99485d994a54e8a,0xcdb134aa4296f667,0x5cb216552fb1b318,0x4cc6a33184cc63b5,0xdd0cc6a3c4bdb6d0,0xe176a2eda1d70b81,0xda14d8a2e141c2e1,0x75c2e161861b4516,0x7cf1b5dd4d76135d,0x8edf6735db7fd76d,0xb104100002020820,0x81516a0510c40200,0x15480010010210a0,0xc6c149829304760d,0xf1f546a31681680,0x16855000016854,0x5c0002d0aac15882,0xa42a7338c6f109e2,0x1364778d0f151a8d,0x462080000016a020,0x82082c1bf0200002,0xc00942002a421719,0x9e213c426031de27,0x3c647ed4c0740740,0xb4016855dadab401,0x2816c011380005a1,0x1580405a2d4e8548,0xa4326664c8c070b2,0x481e49cc9f4b67b1,0x4741603a05a000e,0xab40820445b01620,0x81116db5b40e0400,0x95600056200274,0x2c4526664fa03859,0x240724e64c8cb67b] := by decide +kernel
theorem a38 : Q 304 [0x9ac104460822306,0x905966bac104166b,0x41041a7134d3436,0x82c105907504d11,0x820ba4135a3e09a1,0xb0790db35f5219a1,0xb07934374aac0000,0x740803a100000200,0xe80127e000054,0x9295d04d42d331d1,0xcd36d36e13d88040,0x2011d058d8810410,0x4104115116220000,0xaa400080081028a,0xc8c109837304760,0x9cf16dfa7b92491d,0x79c527c92456d898,0x3ac92c59c55d04fc,0xeeacd67ec6f27732,0x278ef2743c9b6d46,0xa350105a89205259,0x10f251440c05a045,0x7502925b606d4855,0x96872aa0a8d6679a,0x133633e68ec86d4f,0x2dc8cd7f7885d02b,0x4a121e1610210ea8,0x41843a0684d42c22,0xc21215a50ad0c228,0xadf8e2bf4570cf66,0xf8ec57e8ace62bf4,0x56fef09d09008408,0x4488621490a82586,0x87058e7e3e51e867,0xe1de7d7e518afdca,0x309d092010810891,0xc42921504943868,0x7058e7e3e51e867e,0x1de7d7e518afdca3] := by decide +kernel
theorem a39 : Q 312 [0x88100000000,0x1681000a67000a80,0x82537a09a09a09a,0x9a39a6d8b530e85,0x43a03a00b40404a1,0x5168576a1d128032,0xeba1d0b14020a50,0x4c6c90980c26484c,0x923b934331a8c410,0x20004a80820820,0x445b8d4088040150,0x81400110012a1206,0x66084c1098214f05,0xabe036d9b5300001,0x4ce000acaab40080,0xab3c0002d0b0025,0x12a0029421427330,0x184c07ab01919c06,0xd2701b6d77530200,0x400075000098d02,0x48001d4804a8,0x4819982130655e0b,0x6c19e792db36a7b6,0x54ddb6c68b853703,0x81376376d8536914,0xdc0ed928fa1c68a6,0xe04d11e055d85c70,0xa6e04537022b1453,0x7295c537297c5361,0x418a69a1b14d3446,0x854b6171170b7616,0xa150a0ec32da1856,0x845527ec08a296e1,0x76fc37384770d0c5,0x7ec27b87d854724e,0x648ac798324915b4,0x1064461315741b58,0x38d21b66786e1645,0xf1d86c26cb91fa7b] := by decide +kernel
theorem a40 : Q 320 [0x6d76d76d0e170b,0x4e576ba117620ed0,0x8a2e645a72a2e170,0xb4e46197434c36fb,0x1b5d84d76135d8ed,0xf7435dd4d76db145,0x1456a7f161161154,0x208160a28a2a1901,0x5008242109c2ccf8,0x5b4f08ec567385bf,0xf09ee16d8a28ac51,0x61598b08aa1040b0,0x5145405c80b0a5fc,0x54058104842a7784,0x270c2e1663c5dce7,0xb7fe13dc2db1451,0x45158b08aa1c40b0,0x5145145628b0c22a,0x84102cd901500824,0x80b21f61f61b9c23,0xb159ce1f613dc2db,0x145145158b08b0e2,0x2c14515c308bac22,0xeb0822db08b0acc5,0x84584116422b15ca,0x28ac115bb0c34d30,0xe30bab3a5fb1b7dd,0xcdf63b677d0df6db,0x7d9edf6db0950952,0x92095095492490ab,0x2415082a324348f0,0x4f04f04f04f0ec53,0x9e7f7a54989a5552,0x9329215649996269,0x5159b62695485dae,0xc41485d96590b2af,0x636635198c266309,0x98c76bba198d4681,0x49249640e4814814,0x925b6490bb2cb2c2,0x9b25f364fe684cd9,0x6390e56ebb6d9adb] := by decide +kernel
theorem a41 : Q 328 [0x543a2d,0x1d00019d01d542a,0x150a8443a1db6261,0x5000c8001201052a,0x26364a8cc6132426,0x48ec9a198d460080,0x4000151e00a8000,0x259f04a974134135,0xab4e4f4734e4f15b,0xee03a00004a00000,0x151e05a02a02000,0xc004024148d04d04,0xd6ad127d36d1cf54,0xc3a022005438942a,0x2015540976a8094,0x5a25012016a05a15,0x54a654a3d8d80c26,0x3d580c92e036d80,0xe8663a98003a1110,0x400744128004ab0,0x2a8a2408204423,0x6c4d038960229108,0x91598d80ee6c921d,0x96db34365b6b3a98,0x542a15015000080b,0x42bb50a855503200,0x480414a298dd213,0xa427484c91dd3433,0x1a8c514515c1bc58,0x45145150c80a8041,0x21084e1667c2da78,0x4762b39c2db84f70,0xb6f6d76c86db6da1,0xc2e42d232b924820,0x101646284c5098a1,0x3147709cc53d8adb] := by decide +kernel
theorem a42 : Q 336 [0x5,0xa05a04a02aaa000b,0x40b42b08a00b40b4,0x2a85015168450548,0x54c2ce340fc42788,0x4d91de2fafc546a3,0x518555ad8542aaaa,0xc2a110aaa42a1501,0x5000555400032000,0x48041022956bd31b,0xa427484c91dd3435,0x9a8d52ab2dd2a554,0x959e92ceaa9242ed,0x4a552485da94aa5b,0x23a948d2ac7c6ed4,0xab487e90d2643499,0x45c7643a1a8d4643,0xf43aac4c2a1d5556,0x15088743b6c4c2a2,0xd01d00019d540032,0x4804122895193,0x1bd426484c91d934,0x3d546a95626952aa,0x4ca4b6492176a52a,0x925b6a52a96da948,0xd2ab7c6ad4ab4872,0x32184c86132838ec,0x8673f4f643098005,0xa000022040201008,0xa8000000094200,0x98f0804ccf4135,0xab4abf44ff4734db,0x16a620800740002b,0x6aadd0104104160d,0xf8100016aab00155,0xe10015210b8b33f1,0x9e2135538ef139e,0x2e4f727b93c48040,0x2000056d89ad6800,0x416ba0b02d380005,0xaa85800a9f0b00a9,0x85c599f884f1099,0x3dc7789cf191fa7b] := by decide +kernel
theorem a43 : Q 344 [0x168168128,0x10005a05a158450,0x5a05a1542802d08,0xa0a90a9859c62af8,0x84f109b23bc5f5f8,0xa8d46a3104123cc4,0xc5b1048200100000,0x15480010013a10a0,0xa4c16df829304760,0xd0f1f4b6a3004000,0x8001102002e0000,0x22001280aa00059,0x46d24d24d14dd7aa,0x86bd14f605a0402d,0x200000074002e0,0x9d70000b257fa,0xf524d24d0ed50d36,0xc5a9aaad6ddb6d56,0x965bdaaab1376db5,0x5a69b5db55a69b55,0xc51a6d76b2de36cb,0x7f717732938ed96f,0x4351a8c22150adaa,0xf70ae5778542aad6,0xc2aa844008000640,0x90082045213a62,0xaf484e909923ba68,0x6a35187422110887,0x511284acf000942a,0x6400b43a0240202,0xd0aaa422890cc6d2,0x6936526c947d9f59,0xa1a8d462d5626150,0xeaaab0a8b42a95ce,0x1d1680e80ea20201,0x50e00c80b4048041,0xd588255be4fa1309,0x921324764d0d46a3] := by decide +kernel
theorem a44 : Q 352 [0x208,0x740005a80820b6,0x2c4860de28200b4,0x8500269c2002a4,0x2871667e213c4265,0x5f1de273c647ed4c,0x2d000088100804,0xa80000005a100,0x267c04ccf4135ab,0x4b2745574734db16,0xa6150005400adb13,0x2201502d76b602b,0x6884534016da02a1,0xa11002002855231,0x667e213c42654f1d,0xe323c4e7ed4c0100,0xb400114000881,0x17000000002501,0x54000b28da49a49a,0x2a3af51cd48c53d8,0x16802d0200001680,0xea00000074002e00,0x9df0000b258faf,0x524d24d331d1cd36,0xc5a980880880ea20,0x2a8aac4a13200128,0x32005a004804004,0x112199984c26cead,0x929fb2eff65a4eef,0xf3d8555ad8542aa8,0x545a150adab170aa,0xa42a1556b602aa80,0x88010000c8001201,0x408a4274d05e909,0xd21324774b57da7f,0x530eaaab0e8b550a,0x8542a2d0aa587874,0x5a03a03a880100a8,0xf006405a024020ea,0xc412b07264613099,0x3ab263ee49cd46a3] := by decide +kernel
theorem a45 : Q 360 [0x20800740002b6ab,0xdd0104105a2c1bf0,0x20002d55600273c2,0x2a72171667e213,0xc4265771de2d4fc5,0xb6dba98a2dc05c2a,0xbbc21b6861d81161,0x598d051720284021,0x481508599f084e10,0x9c23b159ce16dc27,0xb856be2080074000,0x2b6ac5d0104105a2,0xa9ff020002d55600,0x271c2002a7217166,0x7e213c42656f1de2,0xd4fc5b6dba98542a,0x2a02aac4c0545a1,0x5202aad6c0540190,0x5550000904400800,0x8204531ba427484e,0x991b23ba4e7e9ec0,0x1000100000e80280,0x259c04b4f413413,0x5ab4cc74d274db16,0xa6924961e1048949,0x4396042892082415,0xa1043333f04f6af0,0xef1cf36e13de5aba,0x40a40a4924b4f592,0x49244844c7481494,0x3960428924124dba,0x8a690412d1d040a,0x5250949244ac7d6,0xf922b3ccd2a5c11,0x1a050281854ee29b,0xb13446ad079494de,0x92269c2ec55a924d,0xfa79d35eb244fab6,0x258fdeb629dd0ec5,0x2cfd66eb2fc134bb] := by decide +kernel
theorem a46 : Q 368 [0x1250148148140a4,0xe4a0290281052db,0x2a24814082234ca,0xc8152240e3560540,0x7954a671bb134478,0x13436a0233db02a5,0xc0a9649cc9158f30,0x64922b6820c88c26,0x2ae836b071a436cc,0xf0dc2cb4e3b0db53,0xd9723f4f68140a4a,0x292481c94050281,0x54a071a81c09a1b5,0x105a40a0414b6c0,0xa8924fbac8152258,0xd581536c0a5c3e05,0x10d2492156054490,0x292a762702a2490a,0xb02a258dcee04d61,0xa82b15e053a0adfc,0xd8d9b7334766a8c9,0x7eb3bd466a8c0000,0x104023ab7f4000e8,0x105a024004440101,0x1d0588150b15886a,0x915ba899993732c7,0x8ec93992b7726464,0xb3da4a52924a954a,0x695b7e495a52a52,0x44d385d4a5524ca5,0x4a06911e54a5624a,0x940e656a52b857a9,0x52e34521ea4d0dab,0x6989ea54a2405882,0x82081d111220024,0x110020005a900,0x1d084013a10a0adb,0xc1f418582cc704e6,0x4fa5b3d882082074,0x4448800900022004,0xb52003a108027,0x421415b383e830b0,0x625e0b57c9f4b67b] := by decide +kernel
theorem a47 : Q 376 [0x82405,0x8100904004408104,0x10480b1040888b11,0x75200088009,0xd08506660fa0c2c1,0x2ef82d5f27d2d9ec,0x480b1048f3104744,0xc5b1040200100000,0x15480010013a10a0,0xa4c16df82930625e,0xb57f1f4b6a31041,0x23cc090002088090,0x8004000e8c20005,0xa900ad0850573e0f,0xa0a4c14982d5fc7d,0x41a8c08048204481,0x41048f31040888b,0x1100000752000880,0x9d08506360fa0dc,0xc12eb834327d2d9e,0xc48f31316c410080,0x400000552000400,0x4e842829305b7e0a,0x4c11d8343c7d2da8,0xc0804015a0002602,0x8000ea400110013,0xa10a0c6c1957832a,0x704b9e0d0c995396,0xe71e247981200101,0x2010008001d18400,0xb52015a10a0ae5c,0x1f4149829306878f,0xa835180000e8743a,0x800000e8543a8000,0x299c08850004e858,0xc2a1a495c793ea4e,0x1649cc9f49f7067b] := by decide +kernel
theorem a48 : Q 384 [0x10410412,0x2c40e8800800026,0x8080000900020025,0x5240fa084c185823,0xb05a9e4c8cdf4135,0x82088c1041a415db,0x9a0820b3582088c1,0x69c4d34d0d820b0,0x41641d413436082e,0x904d9d82686c1e75,0x219a1b07934474aa,0xc480b10410410410,0x4544588820100080,0x100015480010013a,0x10a0aedc1f41b982,0x3b04e78fa5b3d882,0x820822c44100800,0x4008000aa4000800,0x9d0850575e0fa0dc,0xc11d8343c7d2da8c,0x2a02aad6c0740080,0x542a15542a2d168b,0x42aa91680a80a809,0x240209d14fb48,0x4e9b9d2dbc47749c,0xc967b5555556abb6,0xdaa936aaac4edb6b,0x76ab4e28db6aa493,0x6aa4bb4b0edf6378,0xbb9e2db68b1de2e8,0x7635189016208041,0x22020811131a2,0x900012000880095,0x4902ccf0426084c1,0x2f382d4f264669ec,0x13586c1041041a41,0x5cf9a0820b0d8209,0x2b8f0506086cd0d8,0x26b041a54de69a68,0x6c10dd209acb704d,0x496433495d39a83] := by decide +kernel
theorem a49 : Q 392 [0x2d80b105b00800,0x484105b1e62d0a8b,0x56288600002aad40,0x9009d085c5b7f8,0xa4f14996c778b57f,0x1f4b67b927324563,0xcc19248ada083223,0x98aba0dac1ade34,0x86d99e1b859a1c76,0x1b6a7b2e47e9ec01,0x2722090401010410,0x4000452104111111,0x2208204444088024,0x4214176f830b057b,0xe099fc139b3eacd4,0x608209ada6086c10,0x69057be682686c1e,0x44609ac10d820d2a,0xbf34d34360f209ac,0x135b29ff0447ad6c,0x111820b35d209b3b,0x4d0d83cea433446,0xcaf5cd11b2eb920c,0xe498c92456d55b82,0x4391179c262ae82c,0xb77712db2ddbe93b,0x9af3c76cb88bb2fd,0x823c11c012874002,0x22f30a88882d0000,0x155e15110a0088a,0x54448844c2818,0x6965dbe9385b2bc7,0x64e6cc8d9f5367b0,0x4104d6d36b3821b0,0x41a415e79a09a1b0,0x7911b35c135821b0,0x41a554e69a686c1e,0x4135826b6578e088,0xf5a58223a4136760,0x9a1b079d486688d9,0x5df9a2365d6000e8,0x208882c04500001,0x40153e850008851,0x401220221d58c34,0xaa6166669385b267,0x764e6cfacc8d367b] := by decide +kernel
theorem a50 : Q 400 [0x8208040020208,0x2479881516a0510c,0x120015480010010,0x21420b6fc1498293,0x4760bebf1f546a3,0x480b1048004041,0x80008a42081d11,0x1220802210802442,0x1417e3830b0581e0,0x9c3c17d7b3eacd46,0x10410408002080,0x8a404022020811,0x1162200910850636,0xdcc138382c07068,0x6cfab33d82082082,0xcb65824b04179b2c,0x1041069c55ae696c,0xd6582f3041641d41,0x35960b8e924ded92,0xb0d964b4d92c365,0xb95cd6592c3495a9,0x24959e2ec896924c,0xed328ca4963b4b72,0x8cb0d2d2ec0ad0b3,0x94a93b998cdfe63f,0x4c74331bb5df67b3,0x1c6c5b6bcc416da0,0x12c009044416c798,0xb43a2dc5b4430000,0x15d6a0004804ea42,0xe2dbfc5278a4cb63,0xbc6878fa5b518024,0x6188241004041041,0x1148410445862,0x2244104088881100,0x4884282edf06e60a,0xffc137b834367d59,0xa8e488af92632491,0x5b558e090e4457ef,0x98aba0b2dddc4b6,0xcb76fa4ee6bef5f3,0xb2deeecbf5d4eea7] := by decide +kernel
theorem a51 : Q 408 [0x412315c659800,0x400008a400110000,0x88009108506360ce,0x1c139783e8343664,0x6b35188208008020,0x208208111316c410,0x3a900044004e8,0x42831b05260a4c13,0x93834327d2da8d24,0xca4b69b151249257,0x38bb02886925b42d,0xe25425e696476053,0xba125ec53babb7d2,0x6da7d477ad0f5f53,0x67bd589e00080002,0x4000752003a108,0x274214161f83e83,0x7305d4e0bddc9f4b,0x6ea7020813200000,0x114800220001100,0x12210a0ca5c18582,0x71f07d0686cfab35,0x1a05028140ed5029,0x20414b250134fa40,0xa4913b60544912b2,0x54054696256054d,0xa441623e0522082,0xb0fe52e0820ea08,0x20f761b820ae5c10,0x6957fab7cd2d9b93,0x7d0416542e0ea0a,0x29c151b0be964d3f,0xbb26b2c161ea9b65,0x84ec1f60b9ae3767,0xa60002002012a404,0x2402200480480b0,0x2200440802540a4d,0x6f061609c5c1f417,0xd782a301c17d46a3] := by decide +kernel
theorem a52 : Q 416 [0x4,0x1000041100004008,0xea4007421004e,0x84282c6f07d06e60,0xfa09cc9f4b67b408,0x22340a05028140a0,0x5945a076a8149020,0xa4b2c0a80f290292,0x44ed8151244ac815,0x1d1a58958153438,0x14882c3c0a441041,0x637b4c1041d41359,0x6083dc46082b9f04,0x1a563eb0734b66e4,0xc1f4105950f83a82,0x8b7069633a5934ff,0xec9acb0587aa6cd6,0x5b2c2745b05cd71b,0xb3d3104100800404,0x1048f3102a2d40a2,0x18024002a9000200,0x20428416df829305,0x2608ec17d7e3ea8d,0x4600901620900080,0x820100011484103a,0x2224410044210048,0x84282fc706160b19,0xc13a3827367d59a8,0xc41316c412080040,0x5520004004ea,0x42829305b7e0a4c1,0x1d82a3c7d2da8e48,0xc57926324915b55e,0xe090e44613157416,0x5b92f12db2db7e93,0xb99cdc76cb51b2fd,0x51a8f5bb2cf6c2e8,0x2e3a6db0a2abbc5c,0x43141d6ed0e17417,0x1d05158a8e141459,0x6f9d8612dc38c2ea,0x6db7e93b9a6c77f3,0xa1a6fd4d9ed36c5f] := by decide +kernel
theorem a53 : Q 424 [0x4120813200104,0x4520008808204,0x445888024421418d,0x837304dae0fa0d0d,0x9f5667b40a050208,0x8d028140ed502a03,0xca05028140a05028,0x1a76a8150147ba40,0xa4913b60544912b2,0x54052c4ac0a9a14,0x882c7fc0a44480b1,0x410454458882402,0x10000015480010,0x13a90a0a4c16df8,0x29304760b4ff1f4b,0x67b92321e498c924,0x56d58b824391184c,0x55d0596e4bc4b6cb,0x6dfa4ee675f1db2d,0x46cbf546a34aa40a,0x485db1512492a762,0x1e055a9242ec0a89,0x645605165ba76187,0x29d25b6fc97734d,0x8ec96d5f25fa9b3d,0x92d91e0410412321,0xc011020010000229,0x4400022002442,0x14199829304eae0f,0xa0c69d991accf681,0x40a04111a050281d,0xaa0702686d407940,0xa05405028140a069,0xdaa05404e9e90292,0x44ed8151244ac815,0x2258958153438148,0x82c7fc0a4524ca4b,0x6d8a892492c3c5d8,0x1443492da5389509,0x79a591d814ee8702,0x9dd5dbe936d3ea3b,0xd4e7afa9b3deac77] := by decide +kernel
theorem a54 : Q 432 [0x64d65d64b24b24b,0x1df5379d436482d9,0x35921b2b57419a83,0xd93cb2cb2cea68c,0xed7abae96c82d967,0x59d9ba86d9e7521e,0xacb6794188c46208,0x2081d11122002400,0x880100012003a10,0x80255240b27c1098,0x30b0598e0b53c991,0x9a7b4932ca492059,0x45aa502c88f248b2,0x912924b4f54a0743,0x894ea49940a65950,0x7a072654aca4a940,0xe6562523b515e24d,0xda971a2b21a9594,0x9be654a250889422,0x11958625111e5321,0x1002288015111e40,0x88b0d001d002a200,0xb4742801147d1022,0x2208854401221122,0x226150135a05020b,0x27d02a940e350381,0x3436a020b4082a02,0x92481c9404eee902,0x925b605404169225,0x640a912d4ac0a9b6,0x5238146a4996524,0xa940b22348165179,0x245999a44a4a940a,0x4b37d0e652292659,0x507a053281c9952b,0x2a940a59959952ed,0x503b515e64d11e65,0x4b2a32b8d1951955,0x68f33395163fb09d,0x82eca32a2ba79570,0xf2aad1e6559facbd,0x4be5b96595c6a379,0x4172a8de519b32a2,0xfe555cbccb2b2807,0x959edcbcb27cf4d8,0x20826b6982083482,0xc6734134360f2230,0x410d820d2b2734d3,0x436082c13582ca89,0xc1d4111820b35d20,0x9b3b04d0d83cea43,0x3436cb25cd11b2eb] := by decide +kernel
theorem a55 : Q 440 [0x44074411,0x10580022ad000820,0x4ab0002b101040,0x8846dada07020244,0x224566660385b279,0xf67d64e6cc8d667b,0x1d01d02d16855da,0xd8095004a2d54044,0xa005a11012010168,0x5552b14e826664c8,0xc070b24f2e4fa49c,0xc967b0a8b40b40b4,0x12a02a15168556,0x22d005aa80901680,0x90083aad18ccf165,0x7e3e930bc47789cc,0x867b0410410d820d,0x20a2cd04d0d820b0,0x4111820d389a69a1,0xb0416082c83a8268,0x6eb74826cec13436,0xf3a90cd6983c9a2,0x3a55600901620800,0x2202080000241d1,0x112209004004aa48,0x1667830b0594e09e,0x1c16a7b32334f692,0x528a25912f02925,0x10296d9451448558,0x142ba81c2bc0aa29,0x2d1accf35b4e68ec,0xdf4961359c8cdf41,0xad82088c1041a716,0x479a6cecd0d820b0,0x41041a7134d0d9a1,0xb04160829b350669,0xa2304174826b47c1,0x34360f21b66ba6c8,0x64b6583ca0c36ab9,0x2491574106496332,0x45652c18aa20aac1,0x26911c2cefe3b118,0x4c46d4f45c8dd67b] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (s a49) (A (s a50) (s a51))) (A (A (s a52) (s a53)) (A (s a54) (s a55)))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk B p11u2d2 p11u2d3 448 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem a0 : Q 0 [0x11b88bc44e21f958,0x85c41f2b743881df,0x9e1ff98f87ddeae1,0xef0f3877e561d795,0x873c38f2b74386fc,0x36e1af8affec34f2,0xb95cadd0f2b75bfe,0xc22febfdcaff60ef,0x807feddaf2b00ffe,0xdfaf00f853cac03e,0x3bfdc03e0619f69b,0xaddc6f31f11f0da6,0x2395865c31ee4711,0xc0c46187707bf7c4,0x6e37707b83ddce17,0xf79fbae06e0f69f2,0xdd6f31f69bade57c,0xb0bb85bda7cb81f2,0xddaeee795c0de3f0,0x381b4ff6e4f81cac,0x2f03e5b91f974d3,0x482e970bd34e34ca,0xf1c5d2167773857c,0x87490e774855e905,0xd2ee7a69c7c78bb9,0xe970790de0e439dd,0x2f2fa4174dec072b,0xa5dcf8e2f9743d2d,0x3773f2cc700fa5dc,0xe0369e2c872b0190,0xe774bcbcc6e3f21b,0xb9c06e5721b99de0,0xee4f21cee07c3c61,0x6f8b79390ddce03f,0x5820826b04460b4c,0x111820d2ccacd64d,0x11823304d6088c17,0x78214f06560d3e3,0x37534460be1c169b,0x4c28e0b4cd6eb706,0xf609ac072b01cacc,0x79b01cacc7fb05a6,0x6b4e07cb0466d3dd,0x80da78b31fec135a,0x608ccc66331cac06,0xe5731cac0707fc58,0x4ff16fd79db85e56,0x137097e4e76e4775,0xb93e12f3b093e2e1,0xcf3b8a3cac23ee5f,0x9dbcfdccee4f78fc,0xec272b08be2de3f9,0x37cbe2de3ee477d3,0xe2de3ffbc5feff6e,0x4f78fcac01ee4f78,0xfe4e13ee4f78fb91,0xddae63d4c6e7fd5c,0x2e63d4c7afed77aa,0xee07a843ff61075d,0xd8f507f98c77abf1,0xcc6ecf31bb3e11e9,0xb5db99dd9e0f75df,0xef5f4c6e7f31b95c,0xc7fbfd83bcc7fb5d,0xc03cc7fb5dc0f36f,0xd731b4ff7cb3198d,0x77fb7daedcce6369,0xaeec66395b8fdc9f,0x935dfecc72bfd801,0xd77fb31fad776381,0xf0d77fb81839c06c,0x80c76cb85c06c80d,0xa6c88c06ccacc6c9,0x8c1bec835c063b65,0xdfe03f180dc1ec88,0xc07e3067bb3d3663,0x95b20c701cac072b,0x1cae560bf01cac0,0x6d395f2cc700f01c,0xac078b01b4c06033,0x1cac06639580dcae,0x63fd80da663fdb8f,0xcc72b81f2cc72b01,0xfac16e0af053827c,0x12e08f043eec0fe0,0x7772b81bc0ce05fe,0x9815e31e04f72b81,0x1dcaeedf01f84dca,0xe037017809df6ee5,0x772bb95fd00fb95c,0x3ee5774bfadcae0,0x1772bbb1dcafbb72,0xbb95e5600f843cad,0xf0feb78fcac00feb] := by decide +kernel
theorem a1 : Q 8 [0xdbf3c36e177078e5,0xc461b77f8e3c70ef,0x670dbac3637f11ba,0xdc36fcf77f8ddc36,0xe377b3c61c36e377,0x5b8de25ee0f707bb,0x9c53ee67737badc6,0xee0f71bbb9c46eb8,0xa3badd6237e3f6dd,0x6eff027badece082,0x9ac170b8236f041,0x6982367a41959a09,0xa23046be09ac1707,0x82e0f707d3e335d9,0xe688c17af826b04d,0x60b4cd6eb705a6e0,0xfe580e560b83cc63,0xb05c1f4832b35cce,0x9a2304674bb9c07,0x2b35cceecf72fc0f,0x96688e07c305ebed,0x374b98dd9e6b83c0,0x6e5735c1e0374782,0x23044608209ac170,0xb820d208d5cd04d0,0xd8234f04d6d3e582,0x6b11bf3e9958214f,0x3468e088cd0dc0f9,0x6082c46e2704d60b,0x83c1707b83e9f19a,0xecf34360bd7c1358,0x26bf1875c1707bc1,0xc760b83e904d7338,0x2686c1e5d9eecf35,0xc1fe30239ae0f783,0xba3e9a6905d2e17a,0x69c6995e38ba467e,0xee719b90e921cee9,0x197d20ba5dcf4d3e,0x377fbb9c86f0721c,0xee9797d20ba41603,0x95d32bc717cba1e9,0x69bb9f9663807d2e,0xe7c69c5dcf4b4c87,0x2ba4873ba6266371,0xf90e560372b90dcc,0xef0772790e7703e1,0xd2f2f69ba5c86ee7,0x1fafc62319388fc,0x631f18b8ec61ee17,0x1838bffc62f71778,0xb9c5be2d75d8b3db,0x62c715ff8c56ed31,0x57f8c762371bf8da,0x7e30a7bcdc54ef07,0x75bb3db703e5f8c2,0x62309f8debfe314f,0xf8fc7e377fbb9dd9,0xef07767b97fc613f,0x18efc6f5ff1893c3,0x9e1c7f18ede6e3bf,0x185ffc7e3767847d,0xe0eecf6df8dfdeec,0xf79bbb3db7e301b8,0x33c05eecf09bcddb,0x669a6d6cd70b9a69,0xcd14ba0cd41c0cd,0x147a0dd668a1cdad,0x9ae6734d21bb3d06,0xe67703a0dd66b83c,0xdad9b5b76786bcd7,0x33e0e2be6bcfd070,0x379bf5cd69b99f96,0x433506e5f3506e67,0x35c1e83759a23847,0x96d06e6776789fd0,0x6e67767809d06f3f,0xc1bcfd06eb81f0c8,0x6ee7c5bc9c111822,0x30410446086c1069,0x44ee682688c1e41,0x11b4dfbe0b4c111d,0x32b04466b91c1118,0x22305c1e2371b820,0xd3e334d35c1f5b71,0xb82230446c869c17,0x7eaf6705c1f4826,0xcec1344608cf5219,0xae0f6418e6b83d97,0x580d90189bd91338,0xd901b32b01e2d91,0x1caf966364c7eb22,0x5f01895d977f80fc,0x603f1893c078bf18,0x91dd9e9b31cad9f4,0x72b01cac06d395b,0xa5cc700f01cac060,0x301e2c06d331cac0,0x6639580dcae63fdb,0x8fcc72b81f2c06e5,0x731c0dc7ee4f01b9,0x5e5623f31cac07eb] := by decide +kernel
theorem a2 : Q 16 [0xa69a4174c,0xee9a5977fcac86c9,0xe774c4e905d2eff,0xa69c7c78e2e927f9,0xd66439dd313a417,0x482c072b01caf1c5,0xf2e87a5a78be598f,0x460395e34e38ba5a,0x64395d2439dd3133,0x1aecc72b01b95c87,0x35db93c873b81f0,0xe973fb4c9ee63958,0xfd60b83c111824e,0xf69939c11d88c760,0x937c111ea4d70446,0x6fb0309824cf1181,0xdc1263824bf04664,0xb71d82e17257b85c,0x12538249f65dff2b,0xd487e0bedcd65905,0xd4608efc7ee3b704,0x7608e3c106917b8b,0xbcd2d9ae8f07d046,0x608cd910b823bd47,0x60865e964d09bb26,0xb2c161ea9b37d640,0xde684d9f492e48f2,0x4391fc8ee3b23791,0x9c8bfd322ba8c89e,0x4471d38eddfe3879,0x58d5e562e716f8a5,0xdf6ffb5189dfd958,0xee56e9795883e563,0xbf58ee5618f95caf,0xf612f843fed472b7,0xc7fefd7fb51cac0c,0xffb7c3fad466b81c,0xd36b6e678739aeb3,0x4d21ea43f4188dc0,0xe83759a23818ebcd,0xad9af6734d218b5d,0x68341c0cd21ba0d,0xd6688cdad9b5b318,0x7dcc6e475de8d06e,0x4741c0de6fd735a7,0x321790cd41e4cd4,0x1c0cd69a0dd6688d,0x765b41c0cc64275d,0xb91cc605fc1b91cc,0x6e4741bae07c321e,0x2f1641f34d36d6e6,0x78979aeb34d219a4,0x17419a688e07c336,0xd66bacd34862cf41,0xa0d06eb344683819,0xa40f36d66dacc61e,0xf3606bbc99b03344,0x6eb70b90cd41b93c,0xd41bacd11a0e066b,0x4d765b41c0cc60df,0x41c0cc640741c0cc,0x6e4741c0cc6e4705,0xc1e088c111b4dd6e,0xb4c111b32b04468,0x372382230411ff82,0x2304362370b82d30,0x69047ee6c0c13447,0x3e1822304360834,0x8b1cd34d1183c822,0x30446c879c111eaf,0x6704474826cec134,0x4608cf5219a23641,0xae688d9758fbdfcf,0xcb89c66edfdd8cf7,0x7cb89c7cef8fe40e,0xeeb09f2e87198f7c,0x7ae3376ff23cf198,0xf1f9898efc76e231,0xd7f233e46fe35f1a,0x78cbc57e2870d8cc,0x6625f0ef8cdd6330,0xc3855c66230938cc,0x1ff3b04104d6088c,0x1698223041a411d3,0x9a09a2304660b83c,0x36e37041a7c669a6,0x88eb6e37046609ac,0x13580c4ae0b83cc6,0xe4705c1e0b4c169d,0x38b018e7cd819b03,0x4662309d209b8b0,0x4d1182333190cd70,0x780c0ae6b83c0703] := by decide +kernel
theorem a3 : Q 24 [0xbb2dacc,0xb7f32da6d865beda,0x6fb65b5996fe6fb7,0xde8cb6e4f4daecaf,0xefb2da6d669be9ac,0xdc69b59a6d67f361,0xd8df4eb361a6fe6f,0x57f9b8d669b9dced,0x271b49bbdfd63b80,0x7d0fd6a3f5a4fd6a,0x3171169145145158,0xb0ba2eb08a5875d9,0x5fe1145a45a4564c,0x38c2ebef46298e90,0xdc2bb7d95dc5a451,0x4570c2ebef46298e,0x15da6e11611615d8,0xa5385762c228add3,0x1e6c57615d8ac565,0x316121aec271b79b,0x84de6e1379b8ee11,0xe7379bb6de6edb79,0xbb6c169b4c135822,0x3041a412639ae070,0x4d0d823304d60b83,0xc1069f19a69a1b04,0x6609ada6eb704462,0x371b82d304474e2d,0x94595bcace6c0cd7,0x59a1b81f0c11988c,0xabe09ac13580c46e,0x8ecc79b06074826,0xe2c134360f263219,0xa130182dcd8180e0,0x609ada63b04d6237,0xb825572a7951c11,0x1d32b0446694fc11,0x19a1b81ba3c10588,0xdc4e0b4da609aca6,0xe3b05c2e0834824b,0xf341343608f7c7fe,0x3d704d608e5c1069,0x18f9a69a1b042609,0xac135b222f0477a8,0xec10cfd209a13f04,0xd0d83cea433426c8,0x2bcd09b3e82094dc,0x111b4dd6e0b83c1a,0x4125b9ae6704d11b,0x99f9608cc1358223,0x5a6094bc106918b,0x9a69a23046609ac1,0x3580c4de0b4cc79b,0x5a60b4c169d38b0,0x4a4e6c0c16982331,0x1947e904dc582688,0xc11998c866b4c060,0xa735a6038182d304,0x460b4c111b32b044,0x7ab91c1119a2381f,0xc104111b4dd6e08,0x34824af34134460f,0x2231e78223043608,0x348c3cd34d1183c8,0x2230446c899c111e,0xaf6704474826cec1,0x344608cf5219a236,0x413e688d97582082,0x6b707bf7c1118223,0xdd20929cd04d118,0x233698f1c1358223,0x46de082d304a2f4,0x8c1cdd4d11823304,0xd609ac1699add6e0,0xb4da650f01889c16,0x998f360b4e904d81,0x82688c119d38b019,0x41cd8198e06688e0,0x7c306f6d374b98cc,0x66b4c0609735a603,0xf41707822304d6d3,0x75b826b11bf3e995,0x82233606088cd0dc,0xf86082c46e27041,0x4d6086c11186e90,0x493e682686c1e413,0x5821b041a45fe692,0xcd0d83c826b04d6c,0x887c111eb4b04474,0x826bac134360f3ae,0xa688d90479a2367d] := by decide +kernel
theorem a4 : Q 32 [0x202e0,0x2e73399cc05bac38,0xf3c5973980b80b9c,0xc2e7ce602dd61c79,0xe2cb9db92456d069,0x91184c55d06d6ee2,0x5b0dfa1bf4377308,0x78ec367365c09fd3,0xd82c17c971f905b0,0xde6fa765f6ef77be,0x416c3cd86f17c82d,0xc77be9ded56c30dc,0x1bd86cbe9fb1b71b,0xdcc20e3b71bd0df2,0xf02751a8d2491289,0x492672c0a8cded13,0x8a49422e0514d24c,0xacb02a337b44a651,0x299c4b1567812586,0xd4ac96fd2cc8b815,0x21a6d31c6dd9f733,0x18ecc6db31bffcc6,0xf4f7dd4cc6db8618,0x61717c22b85f62b8,0x4564b849159b082f,0xb0dc30b8bc562b86,0x15de22b3615dbecb,0x4e2b8456fb845708,0xac970b22b2dc20be,0xc362b717b8bc070b,0x8bc96e2f71f8acd7,0x17822b21ba2b258a,0xdf6fbc98acd2586c,0x56fb7d96bfd8dc23,0xee708f1dd2bdd5f0,0x8f7a7c23cf708f6d,0xc23db7682ed05db6,0xba5b776d76dcde3a,0x94c6653e5de6d05b,0xac3b736bb2d798c3,0x65329bac3b5d61da,0xbb2d398dd2994cb2,0xe535d94dd771c598,0xf15d84e36e5f09b9,0x7c260f71db97ce6e,0x5f7a7b6ea6c92c92,0x59f64964945ea4ea,0x4a2d925901b2037d,0x96f501965d967567,0x564674b659d516b3,0xd59d53763a5eacb8,0xd17bbf6669385fec,0x1dffb39fefdf59ef,0xf7eaa552a924b1ea,0x9531e54a4170a6d5,0x3886a954d2a94928,0xa614b79249288184,0x5c925148564a020b,0x52159550d3690c26,0x4370f90ddee431d9,0x2ce643f5372321fa,0x2aec5a45598b48af,0xe62d30ba9b618b29,0xe6121a6d962d22ac,0xc52d8ab314b62bf9,0x8a5b85d4db0c585b,0xedc25b4dc29b14b6,0x28a2b8618290e114,0xb0f08b08b0a22c84,0x584515c25bcc5908,0xaf062b445869a536,0x934da4d27734d8ef,0xe6734dfa9b49a6fd] := by decide +kernel
theorem a5 : Q 40 [0x9d98fcc6e,0x62fedb0fb6e07c9e,0x8dc78b30b981f47d,0xbc5b8dc6e371f6dc,0x68b71a2d97057f63,0x693b984bc770a7f5,0x46a3853d0ca76ba5,0x5653a7131394e930,0xfe2cc2e439487494,0xe26535594cc1e535,0x590dcdf4e2ca6532,0x9b81dc6532990e92,0x997bca6532990ca6,0x32980f109c6df7e,0x137df84c23e3b7df,0xb6db7537df9cedb6,0xdb4a66981ddb5da5,0xdb6b419b6da5329d,0xae7f05a0cd73794e,0xd76d76976c4d0768,0xed01a2ca65ff019,0x2d06e6f41b9bdecf,0x3372fc2dcbe3b6db,0xd3dcbe7b72fba3de,0xceeaf9519512fbca,0x8b8e5a5a36b71c5f,0xe54754654652997b,0xe57194cbce534750,0x1cb13a5cb2b32b28,0xb95965945cb13651,0x6ca2fd99a4e172b0,0x8bcae472bf6567bf,0xd9cdd76545161baf,0x345d5992d125a3a3,0x75e68ba8ba5df249,0x79396c6ed2e57659,0x567aa2c345868a3f,0x361b8d66b345c6d2,0x6ef78438ed16a345,0xd0d1693843a8c40e,0x8000745a0016ba5d,0xf584a010ea3a316c,0x58444157781003a,0x2d003aaac0306316,0x800c605c1d0e802b,0x74a628a4c6c90992,0x137838ec96d92732,0x5b6f076da6512b12,0x596b144ac614da27,0x24b0da9882d638a,0x252496396054c416,0x9249422e055a9225,0x658153105a589170,0x2a434da4b4992de1,0xe4b49ea3b25bffc9,0x7ea6cf64bf532894,0x4a25124b2d13b544,0xe04961b509e52449,0x29244e5815092e7a,0x58a49422e0516dd2,0x449259f591381509,0xe52c48b81521a6dd,0x4bafafa9385eae17,0xd4e7ac09d367bd7d] := by decide +kernel
theorem a6 : Q 48 [0x202e02e73399,0xcc05aaab8f304373,0x980b80b9cc33fce6,0x2d555c79821b8e4,0xf92456d06991184c,0x55d06d6ee25b0d84,0xc36130dc2c2ce3b0,0xdd0dd971aff4f60b,0x5f2677e416ab79b,0xe9c37dbe6f7c82d5,0x79b0de2f9bdb8ef7,0xd3bdaad861b837b0,0xd97d309c6dc6f0b0,0xaf8edc6eeaf7cbc6,0xbfd3dc05c05c9248,0xadb9b06983380b21,0x99be02e480b8ada0,0xd3214ca64329bb31,0xc5cc710dccc36130,0xd84c29e3b0d9cdcb,0xf23f6a6a63ca7524,0x962814b42fbc94a9,0x158a2c340c05ac51,0x61a82b4562920552,0xb15a1d8aa8140a4e,0x2f717e58868115e2,0x43c434e8ad12e664,0xb83f92e43fa8ec97,0x7f259ce11f07f25,0xc4fe49399cc05c8a,0xc7183249cc333c8a,0x94c106435cb28cd9,0x96733995c72b0d90,0xd82239633138cd2d,0x399be1e16d30a3b4,0xe0fed339cae0ff03,0x3dab1355568b8d55,0x5dae6f55566dadcd,0xe65f5556ac4e26a8,0x6d545d327daa9aea,0xaaa34daa9a0a2ada,0xa92a92a938b9bc26,0xe6f70fb9bc2613f1,0xdfb23f4f6e6f39ab,0x1355568b8d555db4,0xb55566b9bd555aaa,0xaaab55a2e991ed54,0xd75556b68989ed54,0xd0512fbab6aaab25,0x55592a924ceccaf3,0xb0984e173b70bfb2,0x39d9edd67306d6ea,0xad111baab47b6eaa,0xcd737baab4676e99,0x3d165ba64745c0ee,0x347b6ee8cdedbae0,0x745d46930f9ae9a0,0xa28a28928928938b,0x81fb7ef6fd49dcc2,0x6e3bedfbe9efb673] := by decide +kernel
theorem a7 : Q 56 [0x1202c480b10,0x4121cdc412898d10,0x4824058820800130,0x1040000121202c41,0x1135788001340404,0xaa4810982e1f0426,0xfa0867c139b3233,0x7d927233713c9119,0xc9bcdae493919c91,0x1871736480b91537,0x7820ce623c9b5cd4,0xf1544155824d2233,0x9788c26138588fd1,0x19cd272375fa2082,0x439389391049c882,0x68b338f8820824a5,0x891862090e2e2082,0x2b9662082000008a,0x42479882226cf100,0x268080914850526,0xa4c1b983e821970,0x4e6ca4d67ec90e1f,0xa3383c61c86ff916,0x66f79337347248a9,0x4cdce092e38d86fa,0x794b95c6e3363c71,0xc92c71acdc73b565,0x5c7ab2b349c6d27,0x7395a8e5618f95d0,0xe5693843a8c12200,0x2d75e62500dde000,0x894cdce28053299b,0x7c5b0160a62080a6,0x2aef022d05300008,0xaab029bb9b168299,0x4cd7e0a600298298,0xa53a40453c8509c6,0xfc613f184fc6dbf1,0x85ffc673f1b6de0f,0x5395195136bca8ca,0x3344d9ee3363caab,0x45e6e37d3b28ca8c,0xa5396f65335fcaab,0x299adc065b96595c,0x728cdc72b8e519b8,0xdc4eccb2b9fe519c,0xaab97965c72b28b4,0xd8cd965a6e77ec6d,0x27739585de56fff9,0x5c09e57efacf6333,0x578cf93538cf9899,0xa7cd2e23e467cdee,0xf6e7f347b4c36331,0x9b8c67bb758cdcfe,0x3311bb1c668b9d84,0xe661385f2c2dfcb3,0x9fbebb5cf6150a85,0x42a110a856d5588a,0xf2990a8015540015,0xa88a99fd0015000,0xa88b00110151105,0x44552214281d4d26,0x87a4274c2e970bd2,0xeaf6635f484d367b] := by decide +kernel
theorem a8 : Q 64 [0xf6e7af6988da6,0x23959e9cf3ee4711,0xc0f86233cbb83c46,0xe37707b83e5678f7,0x33bae06e3770784d,0xa6d395f2de3ed372,0x3b4f96d374bf2ddc,0xf2b81bc7e0703e1b,0x4f77fb727cac47fc,0xb81f2dc8eed74ca2,0x512c9e1d1299448a,0x8344e0750da8482d,0x12ca652491396054,0x492485d815124b40,0x52d6ec0a9b6053ba,0x84f570fa0ddefa8e,0xf539eb23419ef53b,0x3a65129944a6513b,0x544ec7565a84f299,0x44a65129944a259d,0xaa2763ab2d425e69,0x2491ddc5d8144349,0x2d014b23b02a6870,0x29dd7dd7d49c2f51,0xdea73d7d4d9ef53a,0xfb24b24b24ea4eac,0xb25e6c96d93bfb2b,0xb3b7becb7ab2cb6e,0x4f65965959b8e76c,0xb3ab8d67ab2d961e,0xa9bd596cb0fd8da4,0xddefeb1da8e87ebf,0x7d67bf59d5d24932,0x93289499cb02a248,0x9c52176054493299,0x4b4052676bb02a26,0x533b5c49a23c0ea1,0xb52b223db029131c,0xcd670b318ecc6eaf,0x3184cc6f4f599ecc,0x674f44a25249248e,0xff960544ca353288,0x6296d1381d436a1a,0xb49138a42ec0a89,0x25a029641ec0a9b6,0x53a5b9996c265bd,0x5bc1c765b39fb232,0xd9ecb674744a2524,0x9248eeebb3b7e5b1,0x56a5db2eb46a6510,0xe17d8a6ec750dab4,0xde52492ed9845d8a,0x29a49768529d2962,0x98bb14ee87629d09,0xccde6e1379beade6,0xe3b099cde6edb79b,0x9ede6e73f819d9e0,0x6ebb1f6fa675f3ab,0xb91dd6e47e1badc4,0xf03759d3ce8feb39,0xfbcfdd6e4771bbad,0xdbf6381fae06e478,0x1ba5e0dee4776bc6,0x1fd763e9bc7e06e4,0x7e1d8f77eb727b91,0xdf2f63ddb91f97cb] := by decide +kernel
theorem a9 : Q 72 [0x101,0x701724882f915413,0xa07c1060ce733980,0xb29b8ca79b3502e0,0x86e0ce471c29c4ca,0x60340383214ca77b,0x34a6a94c12f38203,0xa427330984c26131,0x2386dc26eaf6db6d,0xb753492407a4900d,0x52810186f2cca452,0x49201aa500c06807,0x8576ea481018ad66,0x54a92a5038a6b328,0xa62b7d8af328a603,0x3ff8acb62b21e64d,0xda2980cfefeccdd,0x9f0b76786bdd9eea,0xf767b6dd9edb8479,0xedd9edb120820000,0x115a041008000909,0x1624e4412722081,0x508a27ef40a04411,0x3220022a84012a12,0x6660c2c109827b7,0x47609cc07e9a7b1,0x202c480b104121f9,0xc412888d10482405,0x8820000880820100,0x121044488008aa1,0x4a84810982e1f0,0x42609ebc11d82fff,0x67d34f7017017398,0xb25d73992732446,0x1f5c99202e454f8e,0x83222ab84ce5544,0x155a24d2233ef88c,0x26138588c762339f,0xbebacf620824a589,0x39120cc41044c882,0x824a5890fae2082,0x822a99104100800,0x8a4208891001114,0x2009108507d07d06,0xe609e9c11d82fff6,0x7d599ee494b87d78,0x7cf9233266e68e4d,0x1c8a94cf7e092e30,0xe52d9e9c71c92b8d,0xc6cc71ab282e3959,0x59fb1b49dce5679f,0x958ee56fff95fb08,0x7518444005a0f8e0,0x22533dfa02d97,0x362d80b05396f620,0x80a62aef022d9736,0x2d00a600455583a2,0xd4bb0530014ca681,0x4c045308509c6fc6,0x13f184fc678ff18e,0xfc6ffff1b6de0f53] := by decide +kernel
theorem a10 : Q 80 [0x12844,0x4a1d451ee2508894,0x22990889422250ea,0x28ef128444a1108c,0xaab4c84400004378,0x54211d0a008aa000,0x54448844c28184b6,0xcfacfa9385b22076,0x4e6cc8d9f5367b95,0x1951477ca8ca8b8d,0x946546529ca53433,0xcaab29a0fc065b96,0x5969713665965955,0x72f2cb8e565169b6,0x4369be9fb3349c2e,0x561ff959ce572395,0xfbeb3da75201a252,0x49954ac590dc28ba,0x9249217d5281d0e6,0x516d24cb3a1cca95,0x9473a4a940e95665,0x4bb515e654b8962b,0x21e64d0da95946f9,0x8e05e938598c3ee6,0x33998e4663f5c7e7,0xb31fa00088942200,0x1285449794022e80,0x14c2a24a3342802,0x4a99025128944b2a,0x35c2b2aac4946699,0x1566005445284cc2,0x8186901ccfc70b01,0x895c06db019cc06d,0xb01b6df753088440,0x119e000530a8853,0x5a0250889414c2b,0x2aac42982d231c22,0x45d00a6151140d,0xc01154000a888061,0xe06e8181b80fd9,0x9f8d27e349f8c3af,0xe339f8e47e3f7da9,0x844220008bf0014c,0x22dca68af0e8b4a7,0x9b404a1112829c2f,0xb14b60000a728741,0x4d0a002994d00530,0x530e87514c201c2b,0xb58c2bbf637e349f,0x8d27e30e7f8ce7e3,0x6df8db6f37a994d1,0x4e5344fa25d11e88,0x743fa1dca686f55a,0x19dd8e85fd4a653e,0x4a6535da15cc6532,0x994ca6537994c066,0x32994d76532994c0,0x65ef3180d7613998,0x4c2613d5893c38f2,0x9f73bb6db6dba984,0x42200084f0002985,0x4211ca683f404a11,0x1282989414ca6837,0x85f6296c4a04a04a,0xa60a72c4d00c500,0x5aaa0005414d14c2,0x1c28070d3eccfc6,0x93f1a4fc61bff1ba,0xbfc6dbf1b6de6f53] := by decide +kernel
theorem a11 : Q 88 [0x942211952,0x7e11128442b2aac4,0x44169361108ca250,0xe800221511105a00,0x227c2a2214011,0x54000a8891089850,0x30d2ca4d9787a4d2,0x6c88bd939b32367d,0x4d9ec09423282980,0x250a8928cd00c002,0x508800225c2a2214,0x125404a2512892d,0x2c2b2aac49466991,0x28015114a1330a06,0x1a4073349c2c0626,0xf01fa033980e4603,0xf5f67b128444a111,0x2845321100232800,0x2215111e50088740,0x111e15110a11088,0x88a2422005444884,0x4c2818696526ecfa,0x9385b226764e6cc8,0xd9f5367b45d45d45,0xd5592ea2ea2ea2ea,0x41d155ba8ef25d45,0x19e8a2fd10e8a13d,0x5e80f41a28a2892,0x5f74492cfe0c9c1b,0x81d25e927f7d49c2,0xdede73f647efbe9e,0xc005308845d0250a,0x892f280025025091,0xf010fe151138bc01,0x2896548b88aa0005,0x444c812896548785,0x6555892f29975fac,0xd32ebf40bafd901c,0x45d270b01889c067,0x301fa039180fdf4f,0x6250889422250885,0x655588882d321100,0x7422e8088544441,0x68000008770a8885,0x4550002a224422,0x6140c24b21366661,0x385b221f65d5ecc8,0xd9f5367b128444a1,0xd45562508a642225,0x88943a8a41c4a11,0x8ca1d9586222f34,0xc844000045b85420,0x9d0a0088a0022151,0x1221130a0612db3e,0xb3ea4ee6c885d939,0xb3eb3ea6cf72a32a,0x28ff95165195194a,0x7294d15f2b0ca681,0xf0196e596571b8d9,0x96595c72b0e561b2,0xe395945a6d965a6f,0xa7ec6d277395883e,0x574395fb2bf7d67b] := by decide +kernel
theorem a12 : Q 96 [0x5690de6,0xa020b54a05128158,0xa0710d02ad21bcd4,0x21d2d12d10d12d10,0xd263d10c52196f16,0xd10d22a221c79ab4,0x57710d24b64bfe26,0xd485596873ab1145,0x2dfa5bf4b7ea4e43,0xe5b1d84ce65bf4b7,0x13f21bcfb6fa721d,0x2cc6432590d30e43,0x2d90c96e321e8df6,0xe4f61be9c86f32db,0xc86e4f2590df6bb,0x2d98d2eebbe9e6cb,0x64b2d92cb64b2dbe,0xdf7a325e4cb65bf6,0x36fb751a4e43efb7,0x1da8e86fb7f5f6ea,0x3d4e075a4ba5eb76,0xda1c2e4bf98d2ee2,0xed698f378c6086f0,0x38187116914c6bb4,0xb7e0714f14e131bb,0x9bd68a6377378c7b,0x42fb14531acc531a,0xec5c298f0b858612,0x9e018a284e36f070,0x9bc1db6f0709bc1c,0x76f3739bc1db6f07,0x6dc92491871e64c9,0x248c3896755d4af8,0x25b80b05cb198aa2,0xb2e555868b0c165,0xacec64a6d171b7c3,0xdce563b45d0d16a3,0x45c1fd46a380b80b,0x9249158967064e67,0x33980b55576a55c1,0xd821b9cc9cc56d0,0x4190a70d8ac06d73,0x1a437330d84c3613,0x7078ec36eaff646e,0x8fa9882000001d16,0x816ba95f40410410,0x3b3916ba9578639e,0x2e20001d16875542,0x8b550530800b101d,0xeac4531a8499992,0x132427e31d927324,0x264b6dd1f5375d45,0x147977945d45d619,0x28a28a3cba95745d,0x45d249728ce519a3,0x2cae3959951e51e4,0x965ea2346b6892cb,0x94959a2e66f87b9c,0xac768b83fa2dffe8,0xb83fc1fcf6119404,0x400250a89282d3a0,0x298544428942,0x28e8c4a111284514,0xa785655584514a3a,0x6452d8022a800151,0x14a1330a061a4073,0x3f1c2c07e80c46e0,0x33980e4603f5f67b] := by decide +kernel
theorem a13 : Q 104 [0x205028140,0xa25022a0d0381343,0x6a03ca481052481c,0xb02a240a49605549,0x203d0a81c0a80f29,0x6b560548760526dc,0xd4eb9a1336166b85,0xcd39b6de9e833d9a,0xe8f40a05028140a0,0x452da0702686d404,0x168140a05028140a,0x69c4b40e04d65a8,0xbcd2492a7136a49,0xab02a258d581521,0x87029d0535e6fa6f,0xa6dccd1d9aeaf25f,0xbe9ecd7478208208,0x20a73c135960bcc1,0x41069c716bbe9e6,0xc104060bec135960,0xb8e924d303926b2c,0x1d1bedf66b2c9d1e,0x4d34fec6df8f7314,0xb8edf8f437e3b6d4,0x6a37e3a8e02e02e7,0x33980be538f016aa,0xae02c10dce602e4e,0x64e62b1e6086e492,0x2b6820c88c262b01,0xb5c2690da6fc3613,0xdc2c51e3b0d9cd9,0x723f4f6eba8a6dd1,0x751e5d05a2ea6bf4,0x69a72566894d1751,0xe5dcda2ab7495da2,0xe94dc6531994cffe,0x537daed1e51e5155,0xa2497fd17d96bdf7,0x3b7de4df6138dbbf,0xee627f1dbbfce6ef,0xf6dbbfdb6db3da80,0x82d404168140a071,0x4cfa0710d0381343,0x68150105a8810502,0x92c887928a20602d,0x415d40a496d81b52,0x156596554151a133,0x5c3e684cd099a3b2,0x19ccb7233627ea63,0xca892252a69c931f,0x928a2c672a2c6728,0x1c4362b456292c52,0xa553a1d8aa92a502,0xe2f59658869dc68a,0xd32f8869d07915a2,0x5b87c961325cbbf5,0x1d92ce64b09fb232,0x5c4fd4a416a020b5,0x4a056281c4340e21,0xa054a416a2492a69,0xc887928a2a602d41,0x5d54a496da955215,0x6596755a2a2184c8,0x7332184c872ef258,0xec86132dc8c8713f] := by decide +kernel
theorem a14 : Q 112 [0x1adb9b12,0xd058b45a0a6251ab,0xb9b168746a1d1000,0x1d31a9fc559da,0x11104148ab3c0800,0x7555801a840052e,0x42aedb6138daec26,0xbb09aec76fb39aed,0xb6bba988200029dc,0x3a2d00053794d4ce,0x80b4a7c8820abbc0,0x80530e8298011556,0x14c14d2ec0745a,0xa65341b8b5638c6,0x22984284e37e309,0xf8f57e315bf8db7e,0x339f8db6f07a9c92,0x733980b915454be0,0xa32277e7313df24a,0x53018324b2ded975,0x94e730172b8e5cdb,0x21b0446aca0c4e56,0x6969ccc270b698ab,0xda6db699cdb6db81,0xd4c5a2d168800000,0xadaa57403a2d157,0x62d1694f9105a2ae,0xf020002d5560014c,0x200229842e31bc42,0x7884f109f8c7789c,0xf16dbc1ea62aec55,0x278a28a28ac58455,0x23aed47f08b0e22d,0xa2aec55d8adc7f0b,0xec531aed40e28a2b,0x8615d96e114c70e2,0x2db08b0aec584587,0x114a708ac5653145,0x788add8615dc38c2,0xe84e36f3709bcdc2,0x6f371dc23ce6f376,0xdbcdea6f376daed4,0x6f1cf517c73d36fb,0x513a87e29eb37d86,0xe37e0b5daedc7efb,0x7daedf6bb4b7bec3,0x6bbcdc73d76fb42b,0xaedf6bb7d86d7633,0x7db8fdc7e60f5db8,0xfc36e3fe5f6fb2bb,0xbed96fbd184e3613,0xb98a9c761339b6de,0x9edb3db6db7add73,0x7add4e076da1c2e5,0xb98d41e2ec6329e,0x6f5b098ddcdeb703,0x8187116914c6bb50,0x3ed08a298c862e17,0xa63c2e16184a785,0x14271b783b6de0e1,0x378384de0e3b79b9,0xcde0edb783b6c5a2,0xd1040004ff8003a5,0x34fba0214d3de25a,0xb0e8b414ca69e71,0x68abb05305389df1,0x41055de044a5308,0x80eaa80780053053,0x40045308509ccfc6,0x13f184fc613f18a7,0xfc6eaff1b6de0f53] := by decide +kernel
theorem a15 : Q 120 [0x4b7912d058b45a1d,0x1685afbb9b07c74b,0x5712882002574001,0xd58fac1d00a779c8,0x82082a8bf02027fc,0xeaab00111e8bf4,0x43840dde02313842,0xad3d68e130984c26,0x13d58c3dc2e1339b,0x6db6dba988200110,0x2db40b5d57fa0208,0x1d9c881d9c8b5d59,0xf8ae39f0e2007407,0x45a1d554200742cd,0xc21fc2002c40743a,0xeacbd622b31a1592,0xe1f2426484c60e3b,0x24e6484c991fb531,0x2d0589682c5a2d0e,0x8b43a2d588b44100,0x5b680adb134041,0x41054dea40005aa,0xac0043b840054842,0xe213c637884f1098,0xbfc77884f16dbecf,0x62db5e625a0b16da,0xb16859383e38745,0xab11a8b6d79896ab,0xdc5a2d0e858f8745,0xa2d7736b10630888,0x20b45513e218000b,0x5d58008b708a02d1,0x6aa42a452c3e3ee3,0xee293c5262f71de2,0x73c7df4f6ad6dcff,0x2bf55555aad54562,0xeedaad2eab5b73fa,0xaad755cfeaac3edc,0xdbab07b55feac4e9,0x54fbaa7f537ab6aa,0xa4750bdaedaad297,0xfb553bba34987edf,0x646130984c261309,0x8bbc761339fa7bb5,0xe76abdeda5daaef5,0x73bb6e3a94d4bf6e,0x8dd61db9b5da87cc,0x6e4f74a6edaee6d8,0x7898ddb4a68af299,0xefd76537736ee6f1,0xc5bb8e2d7657ff63,0x6e5f49b97d262e71,0xdb97e86e5f6db6ea,0x6e7f56fab5dcfeec,0x756bab3d58eabf55,0xbaabd54ea6752be6,0xdcfea3f507e6d3ef,0x9b73fe2d2ee95f73,0xf9dbcdcf8b30b977,0xfd8d84c26a3098b7,0xc76a3a1a8d4681b4,0x36b156a44a492a71,0x54f8ab3b502b140a,0x618a78a6ec4d0da,0xb71e5249634e1762,0xad49217d61762952,0xf8aa3d2c435b14ee,0x87629dc550e4b70f,0x92c264b098b5c764,0xb3992e47e9ec9613] := by decide +kernel
theorem a16 : Q 128 [0x8208,0x2083482ba7341343,0x6082c10410d834e2,0x690e76686c105820,0xa31c12d82686c119,0xd249ae6f25f2686d,0xcdeec707971f92cd,0xd92b9f75ccdd70b,0x1a38edd673f646fb,0x73dbadd1e150a854,0x2a110a856d5588af,0x2990a80155400150,0xa88aae3d0015003a,0xaac0044054457941,0x5002a224428503a9,0xa572f4fb4c2e970b,0xd27367da7d4d9ee0,0x2e02e73399cc05aa,0xab8f304373980b80,0xb9cc5c7ce602d555,0xc79821b98b92456d,0xad834c88c262b01b,0x5cc4b61bf437e86e,0x1633f1d86ce6cbf7,0xd3d82c17cae1f905,0xaade6fa70dcef9bd,0xf20b55e6dfae1bc5,0xf20b71b8fa77b55f,0x21b837f2cbe9fb33,0x71bc2c66e3b71bba,0xbdf2fefa7b053168,0xb5d5bf8b455bb8b4,0x5b682c5a03a00015,0xb55ae8082082d154,0x9f8100016aab0011,0x4e10015210b884f1,0x70fe213c4263271d,0xe273c5b6dba9c19c,0x5c05f2e2780b35d,0x701701720ce48ec5,0x7be324915b410644,0x6131574155bb8d21,0xb0986dc3e1b0988c,0x761b39fb23759ec4,0xb41625a0b0e8b45a,0xeadbc5a2d75e62d5,0x88b44b41620b6d0e,0x800056d587a02082,0x82a8df020002d75,0x600227c2002a4217,0x109e2e1fc427884c,0x63e3bc4e78b6db75,0x3104746603a25742,0x200b5dcda2408207,0x6722d80b1041639f,0x81003a2d003aaac0,0x44b8403a2d0e8b6,0xd5b3ac418c058842,0x931b2426484c62e3,0xb242649cc991fa7b] := by decide +kernel
theorem a17 : Q 136 [0x22f9e2f7,0xe2f5e48bcf90b723,0xe3cd171cd196fa7,0x3471c79b91529a7d,0xc121c88cd196e2a8,0x83a325925bf636ef,0xf49a4d26eff1c3bb,0xfe86efff5f6ea395,0x19515e3ca8ca8b8e,0x555a20b71ba1d946,0x546529ca534f3caa,0xb29a7bc065b96596,0x519b8e571ca3371b,0x89d996596555cbcb,0x2e395945a6d90da6,0xe77eccd270b958dd,0xe56eaf95fb2bf7d6,0x7b10412722093912,0x7211113220024100,0x8201100209004801,0x49c844210088101,0x508a055a0f2902bb,0xf04260c2c170b82e,0xaf0426cbd3dd1e7b,0x920ce480b35ab186,0xc92405f2aba0e32,0x492c6649cf2bb755,0x161821b2554410d9,0x2f324911b87c470b,0x1b78ec461311ba7d,0x1723f4f701701739,0x9cc05f2bb780b555,0x7016086e73017273,0x202c17158f306492,0x2b6834c88c262b01,0xb5cc710d84c36130,0xdc2c6ce3b0d84d97,0x23f4f62405890162,0x82081d1110c4104,0x48001101040a88,0x8110082401200233,0xc21004084815d782,0x1304260eac170b82,0x73f646e8fa989016,0x24058820820822c4,0x4123cc48f3104104,0x1041155888208151,0x6a045a0090055200,0x4004085083e83e8,0x293052608ec139e3,0xefa7b8f38f392493,0x191c71e6ab0edcd8,0x2ba7b5e72479bcd5,0xb5cfe0aee429c3bf,0xc55d0716ee2fbf63,0x6e5f49b97d263571,0xdb97d46e5ff546a3] := by decide +kernel
theorem a18 : Q 144 [0x405c05ce67339,0x80b5557390437398,0xb939922b185e0c9,0x39915b4106446131,0x580aae13486d86e1,0xb0986e16231d86ce,0x7ec8dd67b1041041,0x27224e4411322082,0x820918624617882,0x8aa244120005a90,0x202081516dac1f,0x40a25809108507d0,0x7d06e608ec174782,0x7327d599ee49230e,0x309e466471e6e455,0xdcd824b9258cc8c3,0x94b5586ee6f36c17,0x597ad8d5441c9a2,0xcacfd8dbbfee63a7,0x1dbbfd46effa1bbf,0xdb6a351db6da0bb7,0x975176d76d60fe6d,0x82f8a3682edcdba5,0x371bb6baf3b7125c,0xa339466ef3682d96,0x5ea2376d951af2b2,0x5375dc716eb2b309,0xc6dcbf7372fb6c73,0xe3b72fbffdcbedb6,0xdd4e02f9713c05ba,0xc380b35d701724e6,0x48ac5fb8324915b4,0x106446131580aae1,0x3486c261b70f86c2,0x62370b86ce7ec8dd,0x67b1202c480b120c,0xc412303c40a88811,0x480b10482080011,0x10408898d104800,0x900044004a84810,0x982e1f0426084c11,0xcb82eaf264669ee0,0x2c16e27901633923,0xb0166c80b05c9245,0x62fbc1923abc786c,0x5c8aa7fc105580d,0x6e63486d80e1b098,0x6c26130986ce7ec8,0xdcde7b122ffc480b,0x125ec410480b1044,0x5b1048f3122fdc41,0x4122fbc41045516,0xc410408898b62090,0x1d480022002742,0x141f41f414982930,0x471e0babc9f4b67b] := by decide +kernel
theorem a19 : Q 152 [0x18aaf1,0x65a6493892cb75b2,0x4b64e24e2a9f2596,0xc96cbc58fe4e2cb3,0xaacc96cb658decb6,0x2f92492fb6492d96,0x4b0c969b25b2c961,0xd8e05e93b990fc77,0x6339d8fdf4f763f6,0x2c16e2780b80b05,0xc9cc915b58fe0833,0x99cc05f2c7780b55,0x576f2086c10dc922,0xb6821b0642d82682,0xac06d731a436e1f0,0xd84c361321b8ec36,0x73f647e9ee480bbd,0xb89e7339bdce6456,0x31bc19017399cce6,0x45552e0833980b95,0xc7066cbae0ce7301,0x72a39e0cd90dc19a,0xb0189c66969b87c2,0x70b69b19da642f69,0x9cfd91c0cf60b05f,0x3bbe7905aade6c5f,0xdf3cf3c82d56a8f,0xd86f905b15c66eb,0x19aaf90dc5ff965c,0xef86e1f09c2d89e3,0xbe19cfd91fa7b774,0x6ea2e3451751e5d7,0x9b0df4e8aadd6192,0x5b61a25b45d47977,0x945d543925b45d95,0x88f28ce595959a3c,0xa3ca28f24b2d1259,0x69b9d933b4da2e05,0xe93b9909c768b39a,0x2fd45fbe9ec480b1,0x202c41048c3f1022,0x2686cec41202c410,0x41202c40e8824100,0x8009a1a000024000,0x8009549021307d04,0x26084c11d8273264,0x66fa240589391041,0x4104d086f671041,0x41048f310475e62,0x82082082088e85b,0x1d480010013a,0x90a0a4c1f4149837,0x3047609cc94996fd,0x8f3edba1e76e4924,0x2dbd9e97266e52e3,0x8e30e393d86fa78f,0x345c9ec39db92454,0xc6a7f0487223098a,0xa20e8c96496d271b,0x7dba8d27737db8ee,0x2bf437dba4df6ea3] := by decide +kernel
theorem a20 : Q 160 [0x99bcdc92639,0x3922f5e456d73fd2,0xdd8e098e30e30f46,0xfa78c38f355876aa,0xde6adf059663727c,0x92c662ae833b7715,0xde4e36e5fb9e4d46,0x4971de4e8793f546,0xa38e38bdf8d1761b,0x43e3ccb6d0794b99,0xbcdc67fc9319248a,0xdaad70487223098a,0xba098fddc4b69349,0xfaf0f49a4c91e3b5,0x1d0fdf546a3919ff,0x19cecdf8cc78cb27,0xe4918719ef22aaef,0x567824b92587cf66,0x461ca5cae394b659,0x72c6aca098de5656,0x7ec6d277324391ff,0xdf54743f7df4f733,0x717bf1871e64b3be,0x30e48ce766fc84c9,0x179f22aae7563824,0x391147fc261bfd54,0x41317a2496d9aecc,0xff7d49dcc8ee3b51,0xd0fdf546a392331e,0x479bcc992461c8c3,0x8cbf55d55f829879,0x297187196f2c662a,0x8b0c165a2ab0d161,0x82cbf9d8c9f9a2e2,0x2e93b991bc768b87,0xfa2d468bf546a394,0xb8f38caf8f3c5971,0xe72491e6f3c64922,0xb6aadc121c88c262,0xae82e077712db2d9,0x4ecb8da4ee64671d,0xb2e86cbf5eae7bc7,0x278b2c9f249c4b6f,0x67a5b25b27127155,0x7a73cb64b65e2c97,0x259659d5666f725b,0x2d9647b2d90e4924,0xbedacc96cb25864b,0x4df6c96cb2587638,0x17a4ee645f1dd8e8,0x763f7d3dd8fd99b9,0x4b8e38c39db61be9,0xe3ce49242dbd9e97,0x248aeaaa70487223,0x98aa20b0c96496f,0xa6a349c6d2773e98,0xedeaf43e9a4fa6a3] := by decide +kernel
theorem a21 : Q 168 [0x120,0x2e4931c9c92456d7,0x3f824b8c38c3d1be,0x9e30e3cd561daab7,0x9ab7c16592dc9f24,0xb198aba0ceddc567,0x938db97ee7935193,0x1c7793a1e4fd51a8,0xc480b1202c41048f,0x310475e622c44120,0x2c41041045888241,0x410411da5ac4400,0x15480010013a10,0xa0a4c1f41f414982,0x3b04e78fa5b3dc05,0xbcdd0f15ef1c717e,0xf1adec36b3c79bb4,0xb61c57be2d5f94b9,0x9b05c8d579263249,0x15b561e090e44613,0x15741327bb896d26,0x93f5e1e934992fc7,0x6e8f757fbefa7b90,0x672730670945c923,0xe66e455dcd824b9,0x258cc8c394b45872,0x964b2e58d544165a,0x24acd171b49dcc96,0xe3b45fa8ba1a2fdf,0x4f62405893910410,0x411d798889104104,0x9c88208891041048,0x20822a891008000e,0xa4007421004e8428,0x2d4f07d07d06160b,0x85c13993e96cf739,0x79b89e1f5e66e2fd,0xe30e3cd161b0e1f5,0xc96a3c61c91a7e33,0x9213245f7c8aac7d,0x60e090e44520f098,0x71755104c8e8925b,0x69bb4bfdf5270b25,0x7b85d4673f7d51a8,0xe497b9202c992461,0xc8c38d2755d57f82,0x98f9230e347e58cc,0x55105968aac34586,0xb2fe76327e68b88,0xba4ee64a71da2e1f,0xe8b51a2fd51a8e02,0xde6e878f394b8f38,0xc38f375e6c38f3c5,0x971e72491e7ccc64,0x922b6c4c121c88c2,0x62ae82e077712db2,0xc26cb8d84ee649f1,0xdb2dd5ecbf5eae7b] := by decide +kernel
theorem a22 : Q 176 [0x80b80b80b,0x9248adae7fcd834c,0xe602e73016aaaedc,0xd821ba437248aaae,0xd06990a6532194d5,0x80dae63886e661b0,0x986c264ff1d86ce6,0xe5f7a7b6ea620824,0x79898b6209016208,0x208b110410410410,0x45562200000aa400,0x8009d08505260fa,0xfa0a4c11d8273c7,0xd2d9ec41049c8822,0x6441041048d3f123,0xc48f31041154c88,0x82000229000440,0x4102222c44012210,0xa0fa0fa0dcc12778,0x3e827367d599ee46,0xabc9c8ce73016337,0x13cbdc9635fd969c,0x927339915593ac5c,0x1264960cd993980b,0x95c7296cb2e0cd58,0x88e32b369ccd270,0xb69939da7eb4ce7e,0xc8fd3d8820822244,0x1041272208891041,0x410410455122010,0x1d4800e842009d,0x8505aee0fa0fa0d,0xcc11d827327d2d9e,0xe48339202f99cc05,0xf2e875630c1924e6,0x4e602d5741c6405c,0xe60ce58cc551e410,0xda2aaad161821b24,0x464fcc46e1f11c2c,0x9be3b11d0dc46134,0x5c6bfd3de393c494,0x5924e24e2cb2590d,0xecf4b2586f105b2d,0xd0ec96c9c49c4b64,0x32586f10d92cb2ce,0xab338f92d96c8cd9,0x6e2724925f6c964b,0xd93c92d36cb25b2,0xc961d8e05e93b993,0x5c776339d8e04fe9,0xeec7e882082091e6,0x2082082082685be4,0x41041041045716c4,0x1d480010013a,0x90a0fa0a4c149837,0x3047609cc94996fd] := by decide +kernel
theorem a23 : Q 184 [0x3,0xa1d0887444416990,0x880114400222c30a,0x888f2800e8002d7c,0x2a22140088811451,0xee22088015112211,0x30a061a596d7b3ea,0x4e16cb85d939b323,0x67d4d9ed93597592,0xc92c92d47d4de750,0xd920b64d6486cad5,0xd066ea1b3436cb2c,0xb3a9a33b5eaeb646,0x6eb713b2ceb4b375,0xdb3cea43d436cb0,0xdc8ee1f09c2dc8e3,0xbe99cfd91b91cf6e,0x476df89016240589,0x391048db7102a220,0x441202c41040e888,0xd104824000880100,0x12003a108025424,0x84c16cf82130426,0xb85c139932334f6,0xb4c11182d30446c,0xb6bc111eae470446,0x82088c46083482d,0x37341079118f3c10,0x4360834ad3cd34d1,0x183c820b292f0750,0x44608cc46edfa413,0x67609a230467a90c,0xd11b2da73446cbad,0xa6d9f69badf96236,0x988f16d4f697c0c4,0x62328fccda623603,0xaefd75eb975a3a75,0xdd70371b88c26d36,0x9a4dd24ed3723b4c,0xe5ed3743badcd0ed,0x381995da703e1b4f,0x765d7727c0f86d97,0x6c7c0c26e4776bc0,0x5c05c05c9cc9158d,0x27064e602e02f95d,0xbc05aaabb567e086,0xe90dc9017cc56d06,0x99123f0871580dae,0x63886dc3e1b0986c,0x265171d86ce7ec8d,0xd1f539202ef6e279,0xcce6f72456347c19,0x1701727322ab370,0x419cc05cac383365,0xd70670172548bc66,0xcd580c4e334b4dc,0x3e1385b4db0ed328,0x7b4ce7ec8e067b75,0xd45c68a3cbaf361b,0xe9d175568bcdd619,0x28a28a3cbab3f458,0x6ea2eacbc94cbca3,0x394668bb2a43e566,0x54794792597f311a,0x2ab44965a24fcdec,0xe8b88ba4ee65071d,0xa2fd459cd17efa7b] := by decide +kernel
theorem a24 : Q 192 [0x924e673,0x1722b1c60c90673,0x980b915741064963,0x3273016aaae0cc10,0xdc19ab0189c66911,0xccc470b698ec46de,0x7119ce5723819ee7,0x3016aaae02c10dc0,0x5c0582e73245635b,0xc19248ada0832230,0x98aba0dac1c690d8,0x4c36e1f0d84caae3,0xb0dba7fd91fa7b92,0xce4e602e73016ac,0x6183249cc05ce602,0xd5741c6730173983,0x396331555ce410dc,0xe5555a2c30436488,0xc92446e1f11c2ca9,0xe3b1184c461345d1,0x7dd1e7b0582f96e3,0xb6df905aade6d670,0xdb0ff9607f20b55a,0xdbc3699fe5bbe93f,0x3f39e1ce6eab6186,0xccbedd765963c26e,0x1f09c2ca8e3b09ba,0x7fd91fa7b06b6082,0x23041069c5abe69b,0x3b3436082c104106,0x9c4d3436686c1058,0x20a6cd419a686c11,0x9d209ae6f04d0db9,0xbccbe0f29b219a1b,0x2586eb70fbae1653,0xf1dbace7ec8fd3db,0xadb9f2733919b71e,0x2b066088e4939922,0xae820c92c6648aca,0x583158086e13488e,0x66230994dc762309,0x88e5efec8fd3dc05,0xc05c05c906722b33,0x60c9cce673016aaa,0xe02c10dce6732456,0xd04191186c56036b,0x98d21b9986c261b0,0x994bc761b757b97e,0x47e9ee4a5c05c79d,0x2df4f252e68e3af3,0x94bc727202e02e49,0x15b56ce092e0ce0c,0xe730178b2e0ce496,0x97198aba0ceddc56,0x7938da4ee793f4a4,0xe3bc9bfff27efa7b] := by decide +kernel
theorem a25 : R 200 2 (p [0x1682ed79,0xbcdf4f6daf375d76,0xd75e76d6de6adfc5,0x96eda0bb7368b7fd,0xde5de6d05e2cb218,0x6dd29bb6baf3b5cf,0xf890ddb514a7a27e,0xf2496ebcdd79e2e0,0x777170396fb6cb8d,0xb2fd72fdccade3b6,0x59cd97efa7badd6d,0x5beab55cafde6f37,0x9d6dc0f05779aadc,0xfedf76f7bceb6e07,0x703d2f46f355cee7,0x6f355f6d96e078bf,0xbce0af33f646f1f8,0x5959c7705739fa7b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk B p11u2d1 p11u2d2 202 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem a0 : Q 0 [0x698ffdedb5dcbe,0x4bc67bbbd8cc7def,0x6336a71ef1e7818c,0xdebe0dc66e5ef5e3,0x37af7af77f1df6b7,0x11dedb9f7725f7b6,0xd76a76e71d71cfbd,0xb73deef6d4f7b6e7,0x81b73c5fbbfb53b4,0xdddda72bc584e661,0x385c87fb21e06f21,0xe7349c8e4ffd55aa,0xe2638f1355d2d86f,0xbf4b717558dfbff8,0xdbcefa71377f89aa,0xe9707f4b7ff55c1b,0xcee03e26efed4eef,0xf4b71777f6e7f5bb,0xfb8f76e2f3b99771,0xa2fd73b68781776f,0x9c6e97e1605e3ba,0x5f6ffa9f9ffa5f09,0xfa7be79198cc67bb,0xe59dc67cc4d86fbe,0x23658cc663372fe4,0x6bc66fbfcc4e0fc4,0x634f7b19fe5b5ef7,0xcb53b53d8da9d16f,0xce33ddb8f76e2e8b,0x7e719a2d17cb99be,0xbdcc09c77cb8cfe5,0x9cea7e33e33cf717,0xe32fc318f8a71871,0x7f8e77178e79cf68,0x77ff99717716f7ff,0xa1797f1677778ef7,0x778e77778f7777a1,0x77e709ccc270b01f,0x1dfb23f4f79de73e,0x79198cc67bbe59dc,0x67cc4d862be23118,0xcc463372fe59dc67,0xcc4c55c462372fbd,0xf2f96d7bdf31aed3,0x81b4dc6fbe33ddb8,0xc6763ddbbbc6be2f,0x973309ba3c9f8ef9,0x7ef2ce69391c9ffb,0x9314f458a3a2d968,0xb65bf3d8fa763e1b,0x2c4fdf9c4dc4bdd3,0xd16d5e8b6af12780,0x7b1b43b5788fa2e5,0x72b11795fae5763e,0x1cadb9df9e4bd168,0xbb1c7bc6bd8da1d1,0x7bbf5c7bc77fb1b4,0x9dcc05c7754f09f5,0x4f0efe9eea9fdc58,0x87e2e768b65e4f77,0x3be1d8c41c3fda7e,0x778b9dba7b57b57b,0x97ceda1fd61ef01f,0x3b95e2f26edf8b6e,0x7f5e2da7f168bddf,0x2e4bf17bbf5a2ec6,0xeef8bf5c7bc7784e,0x6613747b2f1dd539,0xcecbfd49c8ecbfd0,0xef0e70df1d86bb33,0x86786385f85b8578,0x53b9384f84c25c23,0xc21c7730e0fe0ee0,0xde0ce0be0af34f27,0xedbe09e1390f1dc8,0x7e6b82381fc878ee,0x89c7721e06e05e04,0xf27e03f27f27e139,0xfce7017b2f93f09,0x807803c9f84e89fd] := by decide +kernel
theorem a1 : Q 8 [0xab55,0xc4d0de26aba5b0df,0x7e96e2eab42f7ff4,0x279db4fc4ddfe26a,0xb83f8ff7ff9dc07c,0x4d56d4ed4f4b7177,0x7f6e77ff92ff5bbf,0xd2e274b7ff89eee7,0x732f1345fae76d0f,0x2eedfecce97e160,0xce3ba5f6ffa9ff69,0x7fdf4f720ecee83e,0x82f20e81e80e7fe7,0xee7df07e7ce7be7a,0xe79e78e77e76e75e,0x74ee5f07fbb9071a,0xf39f39738f68783f,0x38783f90783f8ff7,0xff6af32f31790729,0x728f24720f1df83f,0x83f6af1771576af0,0xf709c6c26130984c,0x17c761339b6db6db,0xa986c362337f1186,0xe766ee6deeb81baf,0x861b36711b2f88c3,0x73b6af6b776f9371,0x186c9dd97de3dadd,0xd7c365f6e79d88dd,0x62de2375b4388dcb,0xc49e03dd6d0ee9e6,0xbe1399cd3c2c15c7,0x734edfedb79f6df3,0xdcd3b6f86d9df872,0x5e1b6d7119ab88c3,0x669e68f00e67e66e,0xeb0d88db9c36e5ed,0x5ed0fbb92f0db3bc,0x3bef86da1c461b6,0xaf73780f32f6b776,0xf93774f11c0388dd,0x62380f1a780f7ff1,0x1b97c03cec27339a,0x70984ecfe69c7613,0x39fb239a798fe791,0x98cc67c8cf77cb3b,0xc4d8664e23198cc6,0x633e467bbe4c7e26,0x62e2374fbdb6bb83,0xb53deec77b89dec4,0x7c3bdc4dc5dc661e,0x23e1a2f968b95f2e,0x661385c878ef9673,0xe584e33f2bdb7cf6,0x60e5fe5ee5de5ce5,0xbe5aed4e59e58ed4,0xee2e57ecee56f25e,0x55fd32a79df6a729,0xf6a729728f6a7717,0x28727f2778076a76,0xa76a76e7777f5b53,0xb53b53b53b8bb53e,0xee562cf1af2b117f,0x5caf87eb76ff6669,0x38582381fc679cfd,0x91fbefa7b26f267b,0xdb6b8cc97ef633bd,0x8cda9c95c93e0633,0x7af83719b97bd78c,0xdcbdebdebda9c91d,0x97c477bdddedb5e0,0x6e4f7b6e7bddeda9,0xdb9ddde077b6e777,0xf6a769bbbb4e578b,0x9ccc270b90f23f9,0xf1dc87c27fbec9f,0x9ee0646f0375d8fb,0x7d322f22769775b4,0xbf0dd6cef037590f,0x90bfac83de3dd6d2,0xfc375b43d8e07eb8,0x1c0db9e2ffd763e9,0xc77c0fa7c381eefd,0x6d3fd3e1b4fbb784,0xe661385d138ec267,0x3f64744e7ba27207] := by decide +kernel
theorem a2 : Q 16 [0x29706eb6e82,0xeb5eb4eb3e4bec35,0x9779b3bb2d63d61f,0x874b57f57756f61a,0xb3aafaabb0d53de6,0xa8ec38ff7df65a7f,0xa67a63a5ba43b0d1,0x3d867ce7be6ee67e,0xc3a596792b9178f7,0xb0d86cb18761b2c4,0x1fdf7df527730b71,0xd84ce7efbe9ed4fd,0x4dd4bd49d47d45d4,0x3d41d2bd1fdf7d11,0xdf7cf5cf3cdbccdc,0xc9e3bcb1c93c89c7,0x9df7df7df9c5fc57,0xdf9c3ffd8da4ee61,0x5e3b51d0fdf546a3,0xdb4386c47cb1188,0xc373b65a7fbae29e,0x9c46eb1186e7678,0xeeb75baf861b4f71,0x186cabe06d2f0375,0xf0da69dfc34e79d8,0x8dd71ce2375f0c47,0xbbb1b4fbaf868b4d,0xf72766f09c2c29c7,0x6e4e73f647e9edc9,0xc26d3837e5b5c66d,0xcfceec67c3ddc97f,0x2cefd37dfe786234,0xd719f233e7b699e9,0x8eeb8a782719f393,0xc5b4f9dfc0c36331,0x9f4c66eb19f4d962,0x371711f4e76e4fe8,0x4e661385b938ee3d,0xce69391b93fbcf23,0x3198cf77ca5f8cf9,0x89a5ba5788c66f5e,0xdcf06e33e62707e2,0x3118cf92a77af81b,0xd78cf77cb6bc4dc5,0xe0fd29c47c369f2e,0x263311b438cc4bf1,0x61399cc3c2c21c77,0x30edbf30e736dbcf,0xb6fd4f9677e527de,0xbd25c67ca478cf99,0xdf48747f75f233dd,0xf2cef3be8efcb97b,0xadc9f972f7af6e78,0x377af7af77f38765,0xf0d8cc673be3372f,0x758cddfc66237ff1,0x1ba7cec273398709,0x84c2730e0ff30edf,0xfec8e69cf7cf2334,0x6f19a33f233ddf28,0xbf1361bef88f2633,0x7afe60ddcbe2707e,0x236af19f233ddbd7,0xb73b53bd790fbd7c,0x4c66fbe2368719c4,0xdffdc6fbe2368774,0xf8ffe5d27a2dd3c2,0x7339878583b8ee61,0xdbfe61c2753ef3ed,0xbe7b05b3b82d9dc1,0x60be515f905aad13,0xd11c378be5b9c16c,0xeeab7df058d786d0,0xfc16cefcbd7f306e,0xe5eab9070db9bf20,0xb29f7af2177af55f,0x21b97fe5abdabc27,0x33b1f09d8f84c1bc,0x7763e73f646dbf53] := by decide +kernel
theorem a3 : R 24 7 (p [0x16daedafc,0x8cf905aae96afe1b,0x68711f2f5fc82d57,0x20e1b11f3bb19eed,0xcbe4bf9dd82d9dd5,0x6e2f4b71764f6470,0xdf0c46d0fc82cc1c,0x9be06d355f21b8bf,0xe7278b68799d8fc2,0xda1c261de3b68739,0xfb23f4f7cb1f82d2,0x7f963762f62705b3,0xbaadf7c1682e1b61,0xf05b6b82db5db5f9,0x6175efe416ab5775,0x6f0da6bf292fc82d,0x5681e1b357e4165f,0xe4ce46e3feabe436,0x32fc8a788784c261,0x366f0984c39c7613,0x39fb23f4f7cf2c2e,0x33ddeec66dcfcc4d,0x86ace23e58cc6633,0x19eef960f19f3134,0x71188c67c97bdee,0x77b19eef96d789b,0x8be8d81c47c3bdf2,0xe263311f0c668bc5,0xf2e66138586f8ef9,0x613e59cfd91fa7b1,0x9c1bf293e33ddf2c,0xeebfefbfc92fbad7,0xdf9dd8cd7bc67bbd,0xd8cf989aafaab88f,0x919f291e8de8ae86,0xe7fe6fe1b198ccbb,0xcb9c66eb198fb8e3,0x8cc4631e331479da,0xf3aef84c26138586,0xbb3384ce7ec8fd3d,0xf3c8cdb9c67cb3bb,0x3bc4d86a9e23198c,0xc6633467e467bbe5,0x75e267ee2334f19f,0x233ddded73cb7ef7,0x63bdc4c6623e18ce,0x26e2ee35c711f0d1,0x7cb45a2f96cde138,0x58678ef9673e584f,0xd91fa7b05c1b82d9,0xdf9dd82d9dd56fbe,0xb6770df0c16cee0,0xb05f3cf2ceeceeab,0x79aa386f9e79e416,0xab3ef0d9a3f20b2d,0x719f6c66abe43739,0xfcb2d97c309f0e66,0x13858638ef8613f6,0x47e9ed56ab89c4e2,0x6ab61c7fbefcefb7,0x139df89aae9707f4,0xb71755adfcee01e2,0x6ab6a76a7a5b8bb6,0x7b73f4da9e9713a5,0xb8bc4f773b8a789a,0x2ec73be1d8ddbddb,0xe66138585f8eddbc,0xe753f2376f09fa7b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk B p11u2d0 p11u2d1 31 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem a0 : R 0 1 (p [0x1ee1de1ce1,0xbe1ae19e18e17e16,0xe15e14e13e12e11e,0x10e0fe0ee0de0ce0,0xbef0e0ae09e08e07,0xe06e05ea7e04e03e,0x2e01e139984e160,0xe3b099cfd91fa7b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [15, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723148886294742050 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127896__k14

open PEqualNP.Outside.V_meta_127896__k14 in
theorem PEqualNP.Outside.V_meta_127896__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723148886294742050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723148886294742050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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
