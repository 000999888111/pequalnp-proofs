import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127861__k14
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
def target : Nat := 11533634859558065476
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
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 9 u).words 61 (rootState 9 u).bin = true := by
      change Matrix.binateCliqueM roots 61 9 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 2) (xs := [3, 35, 43]) run (by decide +kernel)
    have two : successiveDrops target 2 [3, 35, 43] = 2 := by decide +kernel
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
  let xs := maskWords roots ((code >>> 3) &&& 63) ++ extras dict 6 (code >>> 9)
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
def B : Codebook := ⟨[], #[0xb,0x13,0x7,0x23,0x43,0x2b,0x53,0xf,0xa3,0x17,0x27,0x33,0x4b,0x93,0x1b,0x63,0x83,0x47,0xd3,0x113,0x8b,0xc3,0x143,0x87,0x123,0x107,0x6b,0x1a3,0x223,0x103,0x2b8c308,0x213,0x10b,0x207,0x20b,0x308020,0x37,0x920008,0x2ebeb8c,0x1f,0x2ba4920,0x67,0x203,0x97,0x2f,0xcb,0x193,0x35c5140,0x153,0x117,0xb2aa88,0x308040,0x12b,0xa7,0x10f,0x183,0xab,0x147,0x127,0xc7,0x57,0x4f,0x243,0x3b,0x14b,0x719440,0x1c3,0x187,0x18b,0x217,0x8f,0x1141418,0x1349618,0x359c718,0xb2aaa0,0xe3,0x77,0x358c308,0x293,0x133,0x22b,0x253,0x2ebeba4,0x39c5140,0x1d3,0xfbea88,0x379c718,0x28b,0x343,0xeb,0x218c308,0xe7,0x263,0x197,0xb7,0x11b,0x5b,0x24b,0x359c308,0x379c308,0x323,0x1440020,0x2a3,0x718430,0xfbeb8c,0x73,0x307,0x1440008,0x6f,0x137,0x227,0x423,0x9b,0x413,0x3cf75c4,0x40b,0xd30418,0x16b,0x247,0xf3ae98,0x287,0x1df74c0,0x1c7,0x1cb,0x283,0xf3aa88,0x1dbea88,0x1ab,0x30b,0x1140008,0x1c638a0,0x163,0x313,0x21b,0x1408020,0x1a7,0x19638c0,0x2a88308,0x2b9c718,0x3861c30,0x9f,0xcf,0x403,0x157,0x303,0xd7,0x208aa28,0x2b8e1c4,0x3eff79c,0xaf,0x233,0x383,0x2e19440,0x12f,0x167,0x443,0x2bbee98,0x13b,0x483,0x431c60,0x2aa0920,0x34c38a0,0xb3,0x419648,0xfbeaa0,0x1961c30,0x18f,0x1e3,0x3a3,0x419440,0x1141430,0x3cf759c,0x393,0xd31440,0x21a4920,0x2a08040,0x922088,0x14411c4,0x1c638c0,0x2a8a0c0,0x39c759c,0x2e9b4c0,0x11f,0x1c2aa88,0x218cb28,0x34c1140,0x3841418,0x32b,0x2bb4d30,0x2bbeeb0,0x379c708,0x3f,0xdb,0x3c3,0x38a0c0,0x1140028,0x140838c,0x7b,0xbb,0xf7,0x173,0x2c3,0x38b,0x1dbf488,0x2aa38c0,0x34c2088,0x359c708,0x14f,0x1e7,0x1eb,0x20f,0x26b,0x2d3,0x308060,0xfbea08,0x15c5140,0x3cbeb8c,0x19b,0x308030,0x920040,0xb2ae98,0xd30008,0xf3aaa0,0x1140020,0x19638a0,0x1c2aaa0,0x2ebf58c,0x35c4920,0x1d7,0x353,0x920048,0xbbeb8c,0xd31c60,0xf3aeb0,0xfbeba4,0xfbee98,0x1dbd408,0x1dbeb8c,0x21c5140,0x2ba4120,0x2ba79c4,0x38a2a28,0x5f,0xf3,0x15b,0x2ab,0x2cb,0x79b4c0,0xf3ae88,0x158c308,0x179c718,0x1c3ae98,0x1e3ae98,0x2088308,0x2b9c308,0x3488308,0x359c108,0x35c4140,0x39a4920,0x3bcd348,0x3bcf79c,0xbf,0xfb,0x1b3,0x120008,0x319440,0x32aaa0,0x431440,0xb3ae98,0x1149618,0x11c3498,0x1349418,0x1349608,0x13cb698,0x1418430,0x1420008,0x1440028,0x159c718,0x1618430,0x1c30418,0x1dbf498,0x1df5440,0x1df75c4,0x1df78a0,0x1df78c0,0x1df7cb0,0x20a0920,0x20a2a28,0x20a3860,0x259c718,0x2aa3860,0x2b8c388,0x2bbee18,0x2bbf59c,0x34c2aa0,0x35f7cb0,0x379c108,0x3841430,0x38a2088,0x3bff79c,0x3cf758c,0xdf,0xef,0x1b7,0x1cf,0x2e3,0x363,0x120040,0x140008,0x140020,0x349618,0xb29c20,0xd30408,0xf39440,0x1161c30,0x140839c,0x141879c,0x160839c,0x161879c,0x1962aa0,0x2b8c140,0x2ba49a0,0x2ba4d30,0x2eb0d30,0x2ebd58c,0x2ebf9a4,0x2ebf9c4,0x34c20a0,0x358c120,0x359c318,0x35c4120,0x35c4308,0x35c5108,0x35c5120,0x35c618c,0x378c308,0x379c318,0x379d140,0x37cd348,0x38c3498,0x3acb698,0x3eff78c]⟩
def E : Array Nat := #[0xffffccccffffcccc,0xff00ff0000000000,0xffffffff,0xf0f00000f0f00000,0x5555555555555555,0xaaaaaaaa00000000,0xa0a0a0a0a0a0a0a0,0xffffffff55555555,0xffffff00ffffff00,0xaaaaaaaa,0xaa00aa00aa00aa00,0xffffffffaaaaaaaa,0xfff0ff00f0f00000,0xff00ff00ff00ff,0xffff0000ffff,0x55555555ffffffff,0xffffcccc00000000,0x55555555,0xf0f0f0f0f0f0f0f,0xff00cc00ff00cc00,0xfffffffff0f0f0f0,0xf00ff0f0fffff,0xf000f000f000f000,0xf0f0c0c0f0f0c0c0,0xf0f0f000f0f00000,0xf0f0f0f000000000,0xff00cc0000000000,0xf0f0f0f0ffffffff,0xa0a0a0a0aaaaaaaa,0xfffff0f0fffff0f0,0xaa00aa0000000000,0xf0f0f0f0fafafafa,0x333300003333,0xffffff00ffff0000,0xff00ff00aa00aa00,0xf000f00000000000,0xaaaa8888aaaa8888,0xffff0000ffffaaaa,0xf0fffff0f0fffff,0xaaaaaaaaffffffff,0xfff0ff00fff0ff00,0xf0fffff,0xff000000ff000000,0xfffffffff0f00000,0x3333333333333333,0x3333ffffffff,0xff00ffffffffff,0xffff0000f0f00000,0x5555555500000000,0xf0f00000fafaaaaa,0xfcfcccccfcfccccc,0xfff0fff0f0f0f0f0,0xff00ff0055005500,0xff00ff00ffaaffaa,0xfff0fff0fff0fff0,0xf33ff0f0fffff,0xf0f00000f0f0000,0xaaaa0000aaaa0000,0xf0f0f000f0f0f000,0xf0fff0fff0fff0ff,0xfafa0000fafa0000,0xfafafafafafafafa,0xff00ff00ffffffff,0xff55ff5555555555,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xfff0cc00f0f00000,0xffff000055550000,0xffffaa00ffffaa00,0xffffcccc55554444,0xf000f000f000f00,0xf0f0f0f00000000,0xffffaaaaffffaaaa,0x55005555555555,0xf0f00000ffffffff,0xf0f0fffff0f0ffff,0xfff00000f0f00000,0xffff000000000000,0xffffffffff00ff00,0xf000f000ffffffff,0xfcfcfcfcfcfcfcfc,0xffffccccffffeeee,0xffffffffffff0000,0xf0f0f0f0,0xfafafafa,0xffff0000,0x5555777755557777,0xa000a000aaaaaaaa,0xaaa0aaa0aaa0aaa0,0xaaaa888800000000,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00,0xeeeecccceeeecccc,0xeeeeeeeeeeeeeeee,0xf0f0a000f0f0a000,0xf0f0a0a0f0f0a0a0,0xf0f0f0f050505050,0xf0f0f0f0f0f00000,0xfff0ff0000000000,0xfff0fff000000000,0xffffccccddddcccc,0xf0f0f0f,0xff000000ff,0xff000000ff0000,0xff00ffffff00ffff,0x5555ffff,0xffffaaaa,0x2222aaaaaaaa,0x333355557777,0xf000fffffffff,0xf00ff050f55ff,0xf00ffffffffff,0x50f55ff050f55ff,0x5555555555ff55ff,0x555555555f5f5f5f,0x55557777ffffffff,0x555f555f555f555f,0x55ff55ff55ff55ff,0xa0aaa0aaaaaaaaaa,0xaa008800aa008800,0xaa00aa00aaaaaaaa,0xcccccccc44444444,0xcccccccceeeeeeee,0xf0f00000ffff0000,0xf0f0f000ffffffff,0xf0fff0ffffffffff,0xfaf0aa00faf0aa00,0xfaf0faf0faf0faf0,0xfafafafaf0f0f0f0,0xff00ff00f0000000,0xff00ff00ff55ff55,0xff55ff55ff55ff55,0xfff0ff00faf0aa00,0xffffccccaaaa8888,0xffffccccffff4444,0xffffdddd55555555,0xffffff0000000000,0xffffffff0000ffff,0xffffffffaaaa0000,0xfffffffff0f0c0c0,0x55557777,0x5f5f5f5f,0xffffffffff,0x111155555555,0x5f005f5f5f5f5f,0xff000000ffff0000,0xff000000ffffffff,0xffa0ffa0a0a0a0a0,0xffff0000aaaa0000,0xffffccccf0f0c0c0,0xffffeeeeaaaaaaaa,0xfffffcfcf0f0f0f0,0xffffffffa0a0a0a0,0xffffffffaaaa8888]
def p10u3d0 := pageBank E 13 1 9 #[0x1fb]
def p10u3d1 := pageBank E 12 19 15 #[p [0x33f64fec4fd8,0x3eb2ff61fe837d1f,0xfa3ef477e8edd27f,0xa4fb56fa85fd0bf2],0x17ed5fd8dfb]
def p10u3d2 := pageBank E 11 117 26 #[p [0xc02fc80,0x63fa00047e8040b,0xea0b02fc81407f90,0x507fe4141df90202,0xfc8540bf20518fc8,0x200bf20902fc8100,0xbf20102f88000bf9],p [0xc09f684,0xc91da0909f680427,0xca131cf682c27da1,0x323f68085bea1516,0xfa8185bea0c16fa8,0x245bea0416fa82c5,0xbea0202fe8180bf2],p [0xc076e81,0x1dba01076a838d1,0xba3c076e80827fa1,0x509f680091fa0909,0xfe81027da0109fa8,0x73fa0023fe84c0,0x7f90209f681827da],p [0x8a07de82,0xc1f7a6907de9301f,0x7a02076e8181dfa0,0xc077e8241dba0407,0x7e8041dea00347e8,0x2c1dba001e7e8380,0x7f915076e8181dba],p [0x207fe85,0x41ffa0607fe8301f,0xfa00457e8241f7a0,0x407de8041f6a0b07,0xfe800d3fa00267e8,0x3c07f90207de8541,0xf7a0607de8301f7a],p [0x901fe81,0x7fa0101fa800ad,0xfa000e7e80015fa0,0x147e82406fa0401,0xbe80406ea032b3e8,0x2c06fa1c01be80c1,0x4fa2801be80007f9],p [0x9016ec0,0xcffa02027ec004f,0xfa01017ac5403eb0,0x1037ac3003eb0102,0x5ac0043ea0105fac,0xedfa0201be8540,0x6fa0601be83006fa],p [0x5ffa00337e8080,0xcfb00087e80025fa]]
def p10u3d3 := pageBank E 10 153 33 #[p [0x10,0xefc8205077a4014,0x17e240080af2240,0x405d9040402fc810,0x1017c4a8040be204,0xa31f1100102f881,0x2016c400080bf90,0xc05f88000047e4,0x817d2002c0bf1],p [0x404,0x5f5020602f88c00,0x817c4000463ea001,0x1f5000510fa410,0x5817c4101406f904,0xa03f48000097e40,0x43f210141ff91,0x80a0ff8800807fe4,0xb0283fe230141df1],p [0x404,0x13e5020609f28c00,0x84f94084c91ca082,0x639ed00481cf6810,0x584f94084c8fca00,0x7247ed040616ba89,0x10b75410105bea0,0xa2ffc840602bc8,0x4009f4000015f9],p [0x2404,0x13dd040409f68002,0x123b4080827ea540,0x213e50001247a810,0x204e94000873fa00,0x847ed000123fa82,0x980df2484c07f90,0x42603f4803901fe4,0x20304db44808279a],p [0x40c,0xef51801077a8102,0x3ad4082c1daa007,0x804ed00011e7a840,0x700ff2083807e900,0xd003fc800e057e55,0x83b5408181daa3,0x20ed50204074ab,0xc0203b3408f01daa],p [0x40c,0xfb5180107da8105,0x83ed4000899fa081,0xe037c806901fe402,0x600ff200701ff900,0x1e0afc8406079e82,0x2603ef410181cba0,0x200efc800e097e4,0x20203b7408081daa],p [0x3a,0x3790203053a8010,0xdb408a006ea000,0x4037c800901fe400,0x200ff2000407e900,0x1e66fc840607be80,0x803ff2003c25f92,0x4040f9d040407de8,0x10103ed4a8041f6a],p [0x404,0x3752a0101ba8103,0xdd4600406ea040,0x803b5001c0276800,0x873d400003bf200,0x40a7d0001057a80,0x83b4000451ea0,0x4080335020b01ba9,0xc0200db4087006ea],p [0x404,0x6758001087a8000,0x84bd40808096b000,0x227b5000210fa800,0xa887d4001843ea00,0x1821f5000410da80,0x5887d40004edea2,0x404035d006701fe4,0x20200df4009c07f9],p [0x185efa00,0x4107d000917ee80,0x119f7400001bfb0,0x82ffd000213fe8,0x8bfd40004cdea]]
def p10u3d4 := pageBank E 9 82 40 #[p [0x421e9203014,0x1ef10040081ef910,0x30141de10040041d,0xe90000340bf20008,0xa00be10001180be2,0x8008080ae2101010,0xb620010180af100,0x2004f90008080b,0xe90008180be10000,0x2003e900082c0be1],p [0x10e406f9101018,0x26ca0000345bea00,0x814f90008145f,0xe91010180ae20000,0x8dea00400404ea,0x415e9001014,0x43e900301443e100,0x2043e900581443,0xe110101406e90000,0x425e900000820f9],p [0x801fd9000034,0x1dba1010181caa00,0x8401de900083825,0xe91010101d2a0008,0xf0094a1020380769,0x83815e911e010,0x1d0a00003427da10,0x1010274a00081091,0x4a0008108f4a9010,0x4c06b910104c06e9],p [0x80814ea000004,0x41ca10e010064a00,0x207406d200087406,0xe200088006ca0048,0x806b900101006f9,0x80806e9000810,0x7690010401ef900,0x341f7a1010181e,0x6a00113006f90000,0x741ff100103c14f9],p [0x8185eea000808,0x20ea0000041b6b00,0x8105f6a0008084f,0x6a00101842ea0000,0x8425e9001010436a,0x3406fa00109c,0x6f9101010066a00,0x89c07690000704f,0xd9000870094a0000,0x103bd20000043be2],0x2dfa00009c5ff9]
def p10u3d5 := pageBank E 8 20 38 #[p [0x20d019,0xa90109c06690021c,0x13d24000744fd100,0x2040ed0902074064,0x240404019a400834,0x1d2a0020d09d2800,0x80814e980c0510b8,0x40400842e9002020,0x83a4008340b62404,0x602b840400404e9],p [0xb7e4000042d6a002,0x2717da400034436a]]
def p10u3d6 := pageBank E 7 2 28 #[0x42d698744f41]
def p11u2d0 := pageBank E 13 1 9 #[0x1fa]
def p11u2d1 := pageBank E 12 26 16 #[p [0x9fa3dfa03fa03ea,0x75fa93fa2ffa6ffa,0x17fa85faa3fa0ffa,0x7dfabdfa07f90bf9],p [0x9dfaa7fa,0x5fa9ffa35fa2bfa,0xdfa19fa57fa13fa]]
def p11u2d2 := pageBank E 11 174 26 #[p [0xc02fe41,0x463f90802fe40011,0xf92b02fe4240bf90,0x402fe4780bf90102,0xfe4040be93702fe4,0x2c0bf90b02fc6100,0xbf95102fe41c0bf1],p [0x5101fe41,0xc07f93e01fe40ca9,0xf91c01fe57807f90,0x3057e40015f92801,0xfe5380bf95302fe4,0x80bf94f02fe4540,0xbf90602fe4180bf1],p [0x601fe43,0x7f92b01fe42407,0xf90401fe47807f90,0x101fe40407e93a01,0xfe52407f9032b7e4,0x5c07f93701fe42c0,0x7f94201fe4fc07f9],p [0x203fe83,0xff2004cfe8240f,0xfa0403f68040ffa0,0x103fa8087dfa001e,0xfe8047dea022f7e9,0x4c07f90201fe4080,0x6f91a01fe45407f9],p [0x11bfa80,0xb3fa0205fe83017,0xf2000ffe82417fa0,0x405fe87817fa0105,0xfe80417ea4505fe8,0x8bfa00407e9080,0x5ba01217a808a3fa],p [0x21d7e80,0x117fa011d7a800bb,0xea49275e92405fa0,0x307680493ea020b,0xfe8242ffa040bf68,0x42ffa010bfa9386,0xffa00327e8dc09fa],p [0x108fa80,0x49dea01017a93c03,0xea010d7a85403ea0,0x1037a83003ea010a,0x7a80431ea010c728,0x44bea0115fa8240,0x3ea01027a804096a],p [0x167e81,0xdfa0c027e82409,0xfa29027e8cc09ea0,0x19fa87805fa150f,0x7e8780dfa0c0f7e8,0x405fa1500fe8040,0xdfa0c00fe804097a],p [0xc15fe82,0x513fa09277e82405,0xfa09016e82435fa1,0x504fe8240dfa0c04,0xfe82477fa091df68,0x809fa4f027e8680,0x9da15027e8b009fa],p [0x15017e80,0x80dfa02033e80103,0xfa06087e40021f90,0x4afe83047fa0011,0xfe83005fa0c037c8,0x300cfa0c097e4002,0x5f91515fe8ac0dfa],p [0x317694c05,0xfa22017e80849fa3,0x4017e80069fa020f,0xfe90405fa0020fe8,0xb9fa020d7e8546,0x1fa00187e800b7fa]]
def p11u2d3 := pageBank E 10 376 35 #[p [0xf817e2000,0x805fc4241605f882,0x2c0bf11e05817e2,0x20b02fc4041605f,0xa282c0bf1014201,0x7d2000b02fc4080e,0x5f8800200ff1090,0x3817e2080702f440,0x40e05f88081c0be1],p [0x4f00817d22a0,0x102fa4040c05f480,0x8180be10c00817d2,0x20518fa4200205f,0x48002003e9010a01,0x7d2021802f24044a,0x5f0808100b69011,0xb817d2005902fc40,0x41605f48102c0bf1],p [0x40aff2120,0x202fe4240405dc84,0x8180bf10004027f2,0x40402fe4100c05f,0x88002009f91e0101,0x7f23c0602fc40010,0x1efc808080bf9010,0x3017e2000800fe40,0x42205f4808080be9],p [0xc03015e20c0,0x518bc4000c05f884,0x80af900040c5f2,0x8227e4001044b,0xc800206bf900040d,0x772000830f640010,0x7af48002005f9000,0x4009f20008037c40,0x18087c958180bf1],p [0x1002bb2007,0xb057a40850037c80,0x8a007e9001402be2,0x440202fe4083e05f,0x88010005f9000010,0x3f2005c02fc400b6,0x5f8810180af9000,0x23f2040602fc40,0x80c05788008c0bf9],p [0x1000fb2000,0x2057e400040a7c80,0x1815f1001582bf2,0x9057e400080af,0xc8007815f9000082,0xbf20001057a4004c,0xafc800981579000,0x582be20036057e40,0x6c0adc8001c15f1],p [0x11f00fd2000,0x2afe40806547c80,0x80ca9e9020e00df2,0x121c01fe400f803f,0xc8e01007d9010e00,0xfd2003f0e7e4003a,0x3f88117806f9020,0x1829f20203057a40,0x4c03bc800fc15f9],p [0x420100d72024,0x201fa40004037c80,0x24807f9091f80f72,0x7e0401fe4047e03f,0x4801e407f1022880,0xdf2040701be4240e,0x3fc8201c07d9010,0x380ff2020701fa40,0x87c037c800f407f9],p [0x1aff2024,0x901fa40806567c81,0x5c06f9090b80ff2,0x81701f64042e03f,0xc8085c07e9000014,0x3f2006401be4046e,0x3f48102c06f9090,0x580ff2020b01fe40,0x41603f48011407f9],p [0x150080fd2020,0x601fa4300203f480,0x85007e9010c00fd2,0x21801f24044a03f,0x4808ac07e9090080,0xfd2020401fa40408,0x3b4810e806f9011,0xd00fd2005d01fa52,0x404037c8018007d9],p [0x20200ff2040,0x401be4680803ec84,0x81007f9290200ff2,0x660401fa4006603f,0x48012c09f9000012,0xff23c0201be40404,0x37c808100779010,0x880dd2020201fa40,0x40403748086807e9],p [0x410100df2041,0xa01be4006003fc8a,0x80806f9020300df2,0x57e43004037,0xc8601806f1000024,0xff2128901be42404,0x3dc8480806f9090,0x100d72121a01fe42,0x47603fc848ec07d9],p [0x10101ff4180,0x103fc8042207f500,0x8080fea0c0081fc4,0x21403fa8040807a,0x5000087bfa01010f,0xbd400011eda800c4,0x3eca980806f9220,0x100df2042401be4d,0x4037c8107c06f9],p [0x10c02f94022,0x505f88000278f500,0x810176a002f82fb4,0x24505da8000245b,0x50000501ea012100,0xb5400004a7e8000e,0x12f8800011df9090,0x101f74180903fc80,0x80807ed060100fd2],p [0x10105fd4020,0x40bd2800006efc80,0x4c9ea011b812d4,0x12cfa8000075f,0xc8002c25f1090102,0xf74180905fc80000,0x7ffd0600417f2010,0x882fd4020205fa83,0x20bf1000043fea],p [0x1500812d4580,0x1025a8040806b506,0x4096a010a012d4,0x21802528040825b,0x5008a4096a00001a,0xbf202021d7a80116,0x1f500008bbea000,0x1183b412020bee80,0x80817ed008442fea],p [0x8c0086394021,0x803728300218e500,0x8084bea0c00897c4,0x12d7a8013401f,0x500004afe9090080,0xb540202027a80058,0x1f504804096a010,0x8812d40202025a93,0xc0204b500868094a],p [0xa1bd4180,0x111fa8000223f506,0x405ea0c0081bc4,0x1801033a8300212f,0x48000425e9000086,0xfd40214037a83002,0x14f50080831ea150,0x86394008c00fa80,0x204b50080831ca],p [0x10107fd4024,0x1017a8000241f500,0x4b9ea010106bd4,0x14b7a8540230b,0x500004616a000096,0xfd42a01017a80422,0x675008080dea010,0x1019d4000140fa80,0x40c10f48000421e9],p [0x10cfd43c0,0x2033e8003c10fc80,0x7825f90101019f4,0x1087e4000212f,0xc80808097a004c00,0x7d4009700fa80002,0x2ef48084404ea220,0x80ad40202127a80,0x46802f50000469ea],p [0x37f4041,0xa02768010404fd16,0x808fa00020abf2,0x2c013e800002af,0xc810100cfa000204,0x3f20023027e80008,0x12fc8480809ba003,0x1813f45202026e80,0x5829fd010cc09ea],p [0x4a3ff2120,0x2126e8246802dd04,0x8083fba090106b74,0x9185e82404067,0xd048080cba000484,0x3f2000911ee80012,0x12fc8480877ba090,0x10ef340404127680,0x1a02fd0003409fa],p [0x1cff2003,0x17e88804067d20,0x8080cf20203041f2,0x2087e40004107,0xc8008c0cfa001184,0xbf20002097e4000c,0x12f88020c25f9001,0x404be2002b087e40,0x5612fc8002405ba],p [0x118,0xbb400020cfe80004,0x19ed0013405fa001,0x10d3f40002257e40,0x4afc80000e5f9]]
def p11u2d4 := pageBank E 9 371 42 #[p [0x4080b02,0xd8402f82c0bd1048,0xa0b02d8400082c0b,0xe100100203bc4901,0x1c0bb100100903f,0xc420201c0bd10010,0x403f4410101c0bf,0x100100103fc41088,0x1c0be104040702f8,0x40040040fe104280,0x702f8410201c0b41],p [0x4040402,0xda41020180b61001,0x1025a410a0100b,0x6904082502d84000,0x9640be100100205b,0xc490102c0bb10010,0x905fc400400417f,0x104220b02f841010,0x2c0be100021f02f8,0x400400417e104300,0xb02f040009e00be1],p [0x100130,0xf2400400422e9001,0x1017a400400404,0xe900100103784006,0x2002e900021b02f,0xa410a0180be10010,0x10a7a41010600bc,0x904300602f040040,0x431c904042502f8,0x40009680be100100,0x112f841088100b69],p [0x4040602,0xba400002003e9042,0x20602b841010180b,0xe104040602b84000,0x88c0be930020602b,0x8410301462e10000,0x4602fa40008180be,0x120020202ba40040,0x462e9000008237a,0x4004004896900100,0x11afa40040046ba9],p [0x100901,0x2e40000340bf9080,0x80602bc400400808,0xf978040602bc4004,0x7804f904040602b,0xc400400404f90000,0x8800fa41088080ae,0x988020202da41010,0x7c0be1000240017a,0x400000481e900025,0xc02f8400096c0be1],p [0x801,0x3e40000210fe9001,0x44013e400411004,0x79001035012e4004,0x8c2d90010023d3,0xa400408804f90010,0x20fbc40040080cf,0x100000811be49010,0x7c0bb1001240016e,0x49010180af124040,0x602ac400402404f9],p [0x42005,0x36400088015c9000,0x261076400009841,0x5900003610664001,0x1ec14e9000052057,0xa41010a006e90002,0x28057840010640bd,0x988040602bc40200,0x80cf100460602bc,0x40010180af100000,0x832fa40041948969],p [0x4c0205,0x1e40290981569000,0x40b053c400482c15,0xf100020b057c4000,0x82c15e1000002053,0xe40008d815e9006c,0x2052e40008d815a,0x90000261b4e40010,0x1c14f1001207057c,0x400201c15d100020,0x7057c400081c15e1],p [0x120205,0x3e400480814b9000,0x404053e400000065,0xf9003c02053e4000,0x80814f9000211053,0xa400080815e90002,0x2053a400081815e,0x1000214057a40008,0x6015c90002250578,0x40008101569004c0,0x2053e40008981569],p [0x8380401,0xb6410107006e9000,0x27c01da410e01007,0x4900041d01bc4004,0x87407f100081d01f,0x4400087407e10404,0x3053a4013008067,0x900023f057a40010,0x8006d900022001f2,0x401100814f900041,0xf053c400101814f1],p [0x47e0401,0xda40009e407e1240,0x40701ae420201c06,0xd904040701be4108,0x81c06e904040701b,0xa410a01c07e90408,0x701d240010f406f,0x904043e01ba40008,0xf407690000022abe,0x4000004abe904040,0x32a3a490107006b9],p [0x4221701,0xba410105c06e9040,0x81701d24000008a0,0xf900000428764000,0x4a1e90000002c7,0xc400099006e92404,0xb01ae410882c06e,0x904040b01ba40009,0x14076904840201aa,0x400480806b900040,0x401be400080806e9],p [0x24020401,0xda400000497e9042,0x204019a410101007,0x69040404019a410d,0x10074904280401d,0xa410c01007490452,0x401da400092c096,0x904043a01ba40011,0x7406e900046001b6,0x4000008d6f924041,0x701ae420205c06d9],p [0x4041f01,0xba412080806e9040,0x41a01ba40008c007,0x6954020201ba4101,0x1806e9000001057,0xa4c0080806e93002,0x601b8400086c06e,0x904041801ba40008,0x10076904041801b2,0x410109406e924020,0x201aa410101006e9],p [0x24043b01,0xae49010ec0699000,0xd01fe420209006,0xd9001a0201be420d,0x1006d924040401a,0xe403181006f9a404,0x401ae421981006e,0x900043301ba40011,0x2c08f9040404019e,0x6200808066904042,0x401ba411a00806e9],p [0x21b03,0xfa8c008500fe2042,0x20403d281010100f,0x4a30020403d0810a,0x100f4a0002021ed,0xa800118806d90004,0x1901be400106406d,0x9009a0201be40180,0x806f924042401ae,0x491a00806b924041,0xf01ae490106806b9],p [0x38,0xfe400082c25f1000,0x20b177a4000a1817,0xe200020b09784000,0x82cafe10000013fd,0xa800097c174a0000,0x48fe400481c25f,0x100000d03f680020,0x1c25d1000207097c,0x400081c5de904220,0x203ba800081c25e1],p [0x21b02,0x5a810a0100d6a300,0x214025a810106009,0x4a0002042bda4000,0x98c096a045202024,0xa8016004536a0000,0x1357a40000342fd,0xa000217177a41088,0x102f4a0404040bd2,0x8000004dde900000,0x13afa400482c25f1],p [0x24020202,0x4a80008105d69042,0x202021a810101049,0x4a00020d015a8000,0x834096a00000106d,0xa8101068094a0002,0x82025aac00808086,0xa000204155a41088,0x100c6a040404031a,0x8000810216900022,0x3025a80008102569],p [0x22809,0x78400086c0cea000,0x214087a400085025,0xe9000202025a8101,0x600cca000218087,0x2400086025c90002,0x2509784000808b4e,0xa0000013a7a40000,0x51be90002022bfa,0x40000041bea00580,0x1013a800000455e9],p [0x125,0x7a4000004e5e9000,0x139fa40008c005,0x6a880202031a8120,0x8080ce2040406083,0xa400084420e90002,0x2087a400080820e,0x900000136fa40008,0x8c0cea000223097a,0x400080825e900020,0x609784000a0c25e9],p [0x438,0x7e40000001bfa005,0x829012e80000a455,0xf900000d19fa800f,0x820f9000202083,0xe40000041b7a0000,0x1487a4000004d9e,0x9000202173a40008,0x8336a0002020cd2,0x8000934056a00440,0x11a5a800080895e9],p [0x440208,0x3e4004934053a001,0x202083e400480820,0xb900000d12768000,0x82df90000040b7,0xe400003433da0000,0xd0b7e40000002df,0x900000d0d7680010,0x1054f9000002153e,0x40000340cfa00040,0x4083e40000010bfa],p [0x1600832da00041,0x90336800101894f1]]
def p11u2d5 := pageBank E 8 183 51 #[p [0x10010882dc,0x20020020205b8400,0x97c1605a0800804,0x8080eb100000d038,0x17a20020040403b4,0x4004004040778821,0x10101c0ae1001001,0x881dc2002002020,0x3b8400086c0e05f0,0x8008008500fe1042,0x2040381682080808,0x702d04004004080,0x7a082140201c0b41],p [0x21b03015c,0x2000010010dba410,0x10600c0560800800,0x80830c90002022d0,0x15c20020020212b8,0x4108808080534800,0x8340b69042204,0x3014c2080808060,0x2984004004220434,0x8008008080869000,0x21b02016d2085008,0x602d84004004280,0x4b480080480816b1],p [0x2020c8169,0x3100404060298400,0x900040670800111,0x8180ae1000202030,0x15c2000000461afa,0x4000020020274800,0x1186ba9000008,0x23009d2002002440,0x11a40040046a0254,0x800800808c2c9001,0x2200808d2002002,0x20fb84004004040,0x67080000400446e9],p [0x2040382a8,0x2000404200532400,0x44c20a4800029,0x9841490000011b0,0x83120000a402053a,0x40010640c0568800,0x419404e9001065,0x22008d2000010870,0x13a400002004196c,0x8009200080cb1001,0x90107d6200001a,0x602bc4000000100,0xd7c80004400404e9],p [0x2140202ad,0x200000001195a400,0x898040a34805213,0x81469001202058,0x29620004220b0538,0x4000808160a70800,0x80814e9000236,0x102952002404070,0x52c40010100e0a68,0x8000000c80fd1000,0x20203829e2000422,0x7053840008080e0,0xa7080010a01c15e1],p [0x12020e80d6,0x20008081d01b4400,0x8083a0370800102,0x740741000202100,0xd92000004190536,0x40048083e0a58800,0x864f9004401,0x1028d20004041f0,0x53840008080c0a70,0x80000086c14e9000,0x2020c02992000404,0x2505384000844080,0xa348001010101469],p [0x2630200cd,0x208a40404018a400,0x808960434821102,0x5c06490404040b8,0xc92000002042852,0x40000000858e8800,0x4b1e1000202,0x200cd2000436070,0x1ba41088100e0324,0x82020201c0649042,0x8040380e92000404,0x3d019a4000004045,0x57482020e0100649],p [0x3002140201e8,0x40000047d0cb6400,0x493404031c800006,0x89006d900000d0d0,0xdb200040419019a,0x4000808320324800,0x1268080669000230,0x100cd2480404040,0x18a40000041a03b4,0x8202020900649000,0x20d0100cd2080834,0x40192400086c080,0x33482020c0100649],p [0x1021c2d,0x20000000106da800,0x4522ab4800000,0x5c2dd90002040b8,0xba920000020d0bd2,0x8000004166df0800,0x4e369000000,0x385bb2000404071,0x73a40008500e12f0,0x80010201c5d49042,0x2020201c94000002,0xd03d280008100e1,0x2a080010d8100f4a],p [0x10105ad,0x2000002040b5a400,0x41a19a5000000,0x8342d69000000008,0x5ad20000020d0d52,0x8000808082a34800,0x8340c6a000211,0x2040d2000404040,0x81a40000000285b5,0x4876a000,0x21b02018d4000428,0x4085a4000850081,0x2b4800000834314a],p [0x5bf,0x200005202152e400,0x6616f4800000,0x42d79000001011,0xb1d200b002020c92,0x8000808320625000,0x10101894e1004401,0x1040d20000021b0,0x83a4000808301064,0x800000808e8e9000,0x85bd2000002,0x2153a4000808082,0xe34800000834494a],p [0x4191,0x536400000832106c,0x8000000902dd9000,0xc85bb2000000,0x7e0b764000000341,0x6ec800000000dff9]]
def p11u2d6 := pageBank E 7 50 55 #[p [0x4041903014,0x82000008c35012a4,0x4004041924800,0x1068180a6100000,0x800834d20000002,0x4302da4010d8100c,0x530800080086c08,0x6900000080681da2,0x20021b03b8611,0x10100e052080001,0x681c0b410200211,0x201c82040040404,0x3904010d8100e05,0xa0810010a0100f41],p [0x2023e864,0x92000041a2401924,0x834340324800,0x810b14100436,0x40380c920080808,0x1d01904000080832,0xa24800010d81014,0x690000001088c8d2,0x202191a400,0x864076880001,0xd81c14e10042204,0x382882008080807,0x5104010a0100e0a,0xa080000008c80f41],p [0x2020c840,0x920000002240b524,0x43216a4800,0x9f82d4900000,0x10d05a920000000,0x137da4000000002,0x38b4800000090c0c,0x6a000021b02040d2,0x2180b52400,0x216b480000,0x85c2d490040404,0x38b892000000207,0xb52400000048607,0xa5002140201c2541],p [0xee16,0xe880001010645449]]
def p11u2d7 := pageBank E 6 12 49 #[p [0x4ee16a08000020,0x61c1a400001038e2,0x9221b0201c144100,0x844640720800404,0x320390400001028e,0x2d0001218180a610,0x2002433480200,0x20d0390400243038,0x16830010d8100e41]]
def p11u2d8 := pageBank E 5 4 40 #[p [0x10301470,0x6000400470681038,0x14714080090c0e41]]
def p11u2d9 := pageBank E 4 1 40 #[0x80081c7040]
namespace Cp10u3d6
def R := chunk B p10u3d6 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d6 i n := chunkSafe noNext ok
theorem a0 : R 0 2 (p [0x20c4000800,0x1920060a9670430]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d6
namespace Cp10u3d5
def R := chunk B p10u3d5 p10u3d6 2 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe Cp10u3d6.safe ok
theorem a0 : Q 0 [0x31000802637422,0xe8d7d057e2d3e0a6,0x9241244b48446a41,0x12d4914920323326,0x9249249249209269,0x1491249225ad02d1,0x2901924364072e12,0x63e6069c34fe2534,0x9248971688dc0011,0x5020080000c44031] := by decide +kernel
theorem a1 : Q 8 [0x434623,0x145eeb668f698dc9,0x672e0a6944824b60,0xa2b2038434425a48,0x9680000b48390000,0xa01085d400c02100,0x45b401c214504000,0x192000148a00e80,0xa85d40c104132306,0x64924ca4d24d0615,0xe62a2c067b1401ed,0x2cf9245249149000,0x4155e6aecd57982d,0xd3c5087020000504,0x3640059e03212c42,0x58188021a0847b46,0x6e8f682bf11a7053] := by decide +kernel
theorem a2 : R 16 4 (p [0x30800078,0x804c201128310002,0x2d9a45a3da35fc7,0xe60a6a444bc84482,0xa643149042820a4,0x1ea492322480bde,0x22e19bc117893053]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk B p10u3d4 p10u3d5 20 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem a0 : Q 0 [0x22a0,0x4000006212a00493,0x493432ebe6be64b3,0xa7400f2493192490,0x1903724802e0e810,0x9c24c11b8f9835f0,0x932594d2b524b600,0xfcb2481d6e4a9391,0x4903b254941e4518,0xf2cb2cb240301801,0x80030a8018c03080,0x7e80e8002400e801,0x93a8060d03240302,0xa080610492c01e10,0x400e924a28924e92,0xe411446acec072de,0x854ace846325c513,0xa92401e815ad54a4,0xbab3a8dc920416b,0x2a8dc815bd46e40a,0x299c0aa6914aaa30,0x68a555d834526a6c,0x1ba965361554ba29,0x7182a45206a,0x42a401ad08608918,0x90924902b7a8dc89,0x481f56f51bbd4902,0xb59546fb93c8158,0x368d051059c0a34d] := by decide +kernel
theorem a1 : Q 8 [0x27524807d,0x2b2a5dceda902ea,0xcb3a8d48105acb52,0x8d05659d4682b3a0,0xb39d766c0b9a6981,0x2c79240460702234,0x30a0acb20608d25b,0x6ca2092c844ad8a2,0x8b163c9905a50920,0x90d25096d88de02b,0x2cee9b0ca4258194,0x9a06c4564258c0a5,0x953b3bb20630818c,0x214c06a148592a40,0x352446f124152a24,0x8498a1229acc5649,0x5324124802f248ac,0x910901c7829f1f30,0x25e1d7c0afa29a49,0x240acedb952aa40b,0xab3a8dc920416b2a,0x8dc8159146e40a28,0xdc0e75d9248ac910,0x8ac3648ac4248cc0,0x2441b8a0a9315262,0x8cb98fe629d3baa3] := by decide +kernel
theorem a2 : Q 16 [0x13a9240,0x6e8159d4eaa5d481,0x756756151aea6d20,0x416b2c2a35d4d82b,0x22b528d75360a2b5,0x20b2e88bc92017c9,0x2013c924d6492292,0x4664d603249ac8cc,0x9ac8c83a49208249,0xbe4903719066b2,0x40dc9ac664ceb324,0xd633203a6b35904d,0x632c8866a2465985,0xc66334d6e3319d61,0x7198ceb9976b7199,0x2013c923319d1992,0x6b2454ab24666519,0x823223324924d633,0x2320c9206e4d633a,0xc2e4c4b32436320e,0x9acd641358cb2210,0x44626bb4d861b499,0x95980861a9c0da01,0x5268cacee06d5155,0x16630d927b6c03e9,0x24902b3b6a54ba90,0x2eaceac2a3520416,0xb2c2a3415915a946,0x828ac282ce75d4ad,0x492d807f2c92075b,0x913914aa40ec8c64,0xe452b96596596f7d] := by decide +kernel
theorem a3 : Q 24 [0x2900492410b,0x828ac92651510d10,0x202410ab64a4924,0x924924340d38fd81,0x3f0a9f0f5e66d665,0x3924924924664884,0x80e1c29b845841f0,0x34f057c14d2b524b,0x6037cb2f52075bbd,0x54e4afa83481dbd4,0x4a31fb96f565ee58,0x1f7498150f59650f,0xc26c30ca12c04302,0x2358457464604b18,0x20edeeceeceedea,0x49244b8b446e0060,0x2fc58f88df287acc,0xf5f213e29c924564,0x884561b245621246,0x601220dcd053bf15,0x162a8cc66ee29f3b,0xa93115020080000c,0x44031406e809d163,0xa2374a1e4b727493] := by decide +kernel
theorem a4 : Q 32 [0x36c7b1b6,0x59d5b0db24352012,0xf243520600309523,0x524bc0a18c7b6756,0xa56a6486c924521b,0x24526b2400634ece,0x96ff5535d55186fe,0x66351c9808001fc9,0x2481401377a7da3e,0xf427e869f3af8298,0x12c0000000007e,0xe08512045ce869d,0x9fa3ef44ae4b35f,0x53000001c00210a,0x42142042aaa14,0x11494e72517e9ec9,0x5f7059afc222e000,0x390a0004214000,0x840834d42824ae39,0x29dfea6b925305bb,0x3c2a341243441209,0x20200084905b2494,0x4104a44aa45ce105,0x4a090c145545602a,0x2a21a22cc24b2cd2] := by decide +kernel
theorem a5 : Q 40 [0xa8540000c942190,0xa83180d8841a0585,0x93d3295000c118c0,0xac0d08508d5050ea,0x331ae240ac41a400,0x11c43649209823da,0x4af47b427e907f09,0x7829ed9625a50435,0x4cb0278e09ec1d9a,0xcc4fc123704f78a7,0xb63dc5b0396774d8,0x65212d0ca4934644,0xde181db6ca9dbdc,0x30392d86d920012f,0x2400c00612a46a49,0x781436ceecb52b52,0x25a820826b2000,0x8f2498880a3da3c7,0x47b427e8f64b2370,0x539248cc901d2466,0x3206cd90180db00,0x30ece14ef31a8e1e,0x5c2a305fcd448f62,0x2aa2b225992d4542,0x8504820800c04025,0x4846325a0a14118d,0x41624b25a50a5cb] := by decide +kernel
theorem a6 : Q 48 [0x5,0x229068a460a90052,0xd06d29b009e1040,0xc294e8341a0dcca,0x741a6acc2180df08,0x41a013c1a2136960,0xd0688718d820b004,0x2310a10c80580310,0xa102bc4161423584,0x45d62a11ae20bc41,0x73605cd34c0dae49,0x1c08c088d2c08cb,0x20608d6db6d24924,0x9ac9240249020bc7,0xdc4af8fb8a6f0a7c,0x14f6db4c302b0d4a,0xc09a7827b06d6b3f,0xd8258e0daf14c480,0x84001410d10d,0x10d924520028c101,0x82068540000c9421,0x90683188436fb108,0x340b0dad320c6001,0x820181581842a11a,0xc223e82875198d51,0x8c0ac6c0b186181b,0x580b039604468617,0x6c96d960408d6db6] := by decide +kernel
theorem a7 : Q 56 [0x9241244b48446a,0x4112d645eb5e3ded,0x9acf37926801e492,0x4910922b14923300,0x914cac15e62a2c56,0x4f319ec584f75272,0x43648a436492290d,0x582bc900c7155e6,0xaecd54e755e71b53,0xf8445e490d3415e4,0x34492491490d9036,0x4826ca923abb355,0xe6abcd17ef8447e4,0x86c914921a682bc9,0x492452435404155,0xe6a923abb3546fc2,0x6fce288bc90d9229,0x2436482492290d8a,0x6cabcd53975766ab,0x33b2a7e288b81400,0x2e02a24034000528,0x200019054d030410,0x435b84800009e000,0x280a086c10d0073e,0x48a41800294940ca] := by decide +kernel
theorem a8 : Q 64 [0x24001fc410d92442,0xc124175b347b4dd,0xe8e1f1c7829a9024,0x81dd0492c48c1456,0x4932c48868801492,0xe8c325ea0200005,0x4364001fe03212c,0x425a38747b5b345c,0xe81dd6684e0a6894,0xaa0774aa255a1a57,0x18d820bc8a55244a,0xc5624078942a05ac,0x56589463c416b3ae,0xe25424837e2b105e,0x20bc4e2400042281,0x920c8001a00b0837,0xa0a10d8318030401,0xa3436833850c282d,0x4602b9248cab203a,0x48cc0640dc90180b,0x3682fc00c2f38516,0x633dc222f083782d,0x2724924884922ac8,0x2f88cc922923200a,0x242f385f6633dc20,0xcf0a2c92a7924924,0xca48acd248ab20bf,0x4934d1515e62a2c,0x5b598cf62e6d135f] := by decide +kernel
theorem a9 : Q 72 [0x4d34258324c3,0x618145836b0766b3,0x54f0543c1d9e29a4,0x9244b5a05a25917a,0xd78f7b66b3cde427,0xc53931924360201f,0xc0438097008e00ff,0x101712004b020100,0x80622064201c0415,0xb348b47b47de823c,0x97f305300025a000,0x1004000c039401bc,0x4040ee9168f6823d,0x12b92d260a724524,0x80c9233a4869f0f1,0xe22e0d3c02f88bc5,0x30000042030080cc,0x200018033a2a8432,0x84039420562108,0x42a11aa108d61508,0x24c924924526b248,0x10f2212400e1e1e3,0xc45c1a788b893053] := by decide +kernel
theorem a10 : R 80 2 (p [0x61000971,0x9840224b669f68,0xf68fbd22f7cc14e4,0x40ac4842049047a0,0x8291624200149050,0xa0e8430d9209f485]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10)))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk B p10u3d3 p10u3d4 82 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem a0 : Q 0 [0x9249029534a40ba,0xb2cea3520416b2d4,0xa341596751b81ce8,0x2cda66f6a4ed387f,0x9a1384d65ed29da0,0x9e295411c1a29557,0x60d149a9b06ea594,0xd8545200007e3054,0xd206a42a401ad086,0xa90a9cea4dd49ba,0x9374e1fe7f34565d,0xd00f65903767585b,0x3ab20bb456ceb0b6,0x416c8af76c8ac560,0xb1582f58598c1693,0x337b1a4fe7f3b1aa,0x7d8d277329a48925,0x2056f48605e807bd,0x403f409d2b54aad4,0xb601fdea577a9548,0x1d6ef52a4aef7a8f,0x29552a24105eb77a,0x8f28c64c8f7a8f28,0xc64c8f2dea15ef50,0xaf3299c2a64927d0,0x2f26524164a23b24,0x672db2928da02e8c,0x2c941a24ca482ed4,0x7925768928ca8f32,0xced195155caab465,0x2466331467332cf1,0x5060319aef862a0e,0x119cacb9c555da33,0x55f0c5419233e451,0x40604e2c22da2923,0x314670bb08a4ba01,0xe48b08b6ba48cc52,0x6124670930baebae,0x80fba1376d017752,0x7694dd00f2dba13e,0xdbb6f6dd4ddbdb75,0x365b74277376dedb,0xb13b7b6ec4c265b2,0x1803bb13b7b65b89,0x84c764cceded84e6,0x6493e9329213251e,0x4941a248ce52dca4,0xa24300746164bad1,0x26524262311c2c95,0xda32a3ccb3b46545,0x56135588e52576bb] := by decide +kernel
theorem a1 : Q 8 [0x529cf0685528b234,0xa8ac3529ce068060,0xcb0c8d0ba511e949,0x91a14541a4a5f4c7,0xd2a902b4aa5d2a16,0x519a553296c0bf96,0x2542954a83ae674a,0xcd0d2b9695625439,0x36836e271328cf6,0xdb213e656781067d,0xf30547817c121e77,0x10f32b321e0487a9,0x487a904879dc2bc,0xcacd1df0273d4825,0xbd48243ceacc5785,0x6090c5684fa965d6,0x90f599ea4565deb,0x3477c730486b3398,0x2435984c121ba5de,0xda43ed836ba5de0,0x90c87cb249f49949,0x5928f23b44919c2,0xe5b65251b413d199,0x928344994905da8f,0x24a0d1251951e65a,0x1a32a2ab95568ca8,0xf3c80180030a8018,0xc03003a000901fa0,0x64ea0192c300648,0x6284100c21ea4ce,0x1d23fd31ff7e7ea2,0x788e99fd02791592,0x4910762b24551322,0xb2490d1249109141,0x557f17e62bbb8bf,0x349793f1623ed29c,0x9248031249240379,0x2456290572466405,0x7910924868015fc2,0x47831f1f3092e126,0xd3d14e1b24869b2,0x2007f21b0d86c362,0x921b0d869a9b806f,0x4913b20ae2a9d06,0x3529617a52749c3d,0x284f4fcd53d65c07,0xca71586c5555dc36,0x1b0d4ec5649248a9,0xa849158a49198248,0xa282a4c533715262,0x9c398fe62acbba53] := by decide +kernel
theorem a2 : Q 16 [0x35b99dae670,0x4be6710deb41b416,0xb5f9db4cdc1b4166,0x6f9db56bf6c6dc0d,0xba906dd4836e776c,0x63781b7520dba906,0xdcee38109ea41b75,0x20db8b7884f420db,0x8c20db884c1b6d49,0x836da09e0db68478,0x36da0fe493e93292,0xb251e47649233e6,0x5b65251b423d1251,0xb1928394905da8f2,0x4a233f5768ca8f32,0xa36396768ca88cc1,0x6ab479e4927d0872,0x6524164a248cf947,0x91dcb6ca4a3683fa,0x24a30325072920bb,0x51251e495da32a32,0xa3ccb3b46544672a,0xad1e79936c083bac,0xb037e53605e8cec0,0xb9a6052dc4644554,0x644541c30b814460,0x446b6c41c0a2b138,0x1456270223589c30,0xc80401823590b87b,0x90b97b99cce077db,0x638109e241471399,0xc0bc2bc8821b06d0,0x5a5b830eb4bc2b34,0x3075cced8820a385,0x70223c483814700,0xc1c0a3a5061d083b,0x10586f77a5c4920a,0x248cc14619982882,0x8a261b1a545a1a24,0x519a15120319a841,0x26119a17128e2491,0x9a16155a552a81bd,0x240ac4a2712854aa,0xb506d13b5ceda96f,0x994aa40ec4ad2a17,0x2c4ac4a87206dd4c,0xfd4389c4e6733b6d,0x8e051c28389051c4,0xe6710f0af22086c1,0x21d4d2dc1875a5e1,0x518183ae676c4106,0x1c28223c48381470,0xc1c0a3a5061c610,0x762130d8ef4b8514,0x144991828c333051,0x51db08c8663f99d,0xb1c0d4f4a088f122,0x3e733b5d810419c1,0x870a0e051d2e6733,0x886c1d4111eb0bc2,0xb2bb075cc838111e,0x318381474a0c3a10,0x7620bc417a594144,0x99182888f9051051] := by decide +kernel
theorem a3 : Q 24 [0x925835c208,0x31d249451249d25c,0x82288d59d80e5bd0,0xa959d08c64b8a609,0x7c16f92df213e0df,0x59ae3a7524835d02,0xb5aa9481756751b9,0x24082d6551b902b7,0xa8dc8145338154d3,0x6ad7da15f6a5b833,0xa1384d71ed49da53,0xa8342a0d0683732,0x1554ba000060a914,0x81a90a9006b42182,0xa42a73a9374cddd4,0x9ba70ff34274565d,0xd29a49240ad6aa52,0x5d596751a9020b5,0x96a51a0acb3a8d05,0x674165534da66f6a,0x2edb5a8cf613cdda,0x93b4a6295433c1a2,0x955760d149a9b06e,0xa594d85552e8a400,0x31c60a91481a90a,0x9006b42182246243,0xa17eead7ba14eea5,0xb82fa13a322eea4f,0x5d42df50dea1b0af,0xd5261b45ea14e0bd,0x4366b0ddef50dcaf,0x59986e57acced33f,0x5586f50d84feb330,0xdcaf52ef0590c372,0xb0dcac372b0dcac0,0x61b40f0199f86e56,0x3b186d03d249205,0x6f51b912903eadea,0x377a920416b2a8df,0x727902b06d1a0a20,0xb381469a13337218,0x4f90d2dc8684e135,0xc721fcc8653d8179,0x9daec08212e090f0,0xa090f0a0edb10416,0x90f0a8c0c12184c,0x7785042789cce35e,0x21b07504861b95e2,0xda2e30486131de2d,0xeb33c4b20e04878e,0x6090f1cc1c0c3a10,0x49d0838824321a4c,0x1218243048643087] := by decide +kernel
theorem a4 : Q 32 [0x124,0x920765894924ee59,0x1aaa40ac8d272c89,0xd4ac0e241d892586,0x8bdba3fb21b63a2d,0xbe0ba9f95b72a8e4,0xb649249069649359,0x19d4105e92415eb2,0xaf55583a4904104,0x45a879cddfce68b3,0x99cb9acd3cd68ba9,0xb6e4664925b1494c,0x9194e89ac92400d9,0x24424104755ddd5b,0x77516ea2d1672f6c,0x478a539249037249,0x2492494c526b24d6,0x40ef910924101a15,0xdc393860f08b072e,0x1170d3c14f6d9967,0x6c70223a9a03e941,0x11e944680e088e1d,0xb5d810437c111e14,0x111e141474bb620e,0xa088f0acaec111eb,0xbc2828c20e04478,0xc6088f18c1474a0c,0x3a1049d0e20bc416,0xa223e414447c828,0x88f905111f295a92,0x5b06be59240eb725,0x49c8a481d92a4a0f,0x228c796596592018,0xc1dd5bc8663e434,0x721a27d4cd3c86a,0xfe436d80180030a8,0x18c030807e80e80,0x2418e80193a8060,0xd03240302a080610,0xf439c1bd5bfd31ff,0x501fd44f119a7fa9,0x3249f439c9949059,0x28f24f248cf996d9,0x4946d0bf44945964,0xa0f92e794905da8f,0x24a233f577cf0d19,0x51e6544672cef930,0xf46544660b55f3c3] := by decide +kernel
theorem a5 : Q 40 [0x4,0x36490d3607bc5243,0x61b0d911b24361b0,0xd35372286c86a905,0x7154e831a94c33d2,0x72f4fee932fa736b,0x8eb2fab29c664903,0xde4559064924661a,0xb324922b0d06332,0x415c34180c05d8cc,0x275f09cbc3fbcd99,0x7eab8fae6c26538a,0xc362b0d86c373b15,0x924922ace9245665,0x649268ac2669a2a2,0xa6b8ae9e29cb8bfb,0xcdc43b2b2e894d24,0x9207255548159d59,0xd46a596753ba946b,0xa9b05659d46e059c,0xe82cba9bb4ebed39,0x7b7f64332f09aa79,0x2532736902844929,0x12422352072c4a1a,0x908c60446a1326be,0xfde32fcbbf8e5c14,0x97453454e924903b,0x2655492772c8dd52,0x56256596a5644e2,0x412703aec492c345,0xb5d1fd90cf68a2c1,0x692f2c3bca61f249,0x2484c15c34192415,0xc82b86822b924915,0x868af260c15c34d0,0x603017414426f9e7,0x3cd9cff67332f35a,0xe39af361329a4924,0xecb3a8d48159d59,0xd46a596753ba946b,0xa9b052343781ce82,0xcda75f69cbdbfb21,0x99784d53c929939b] := by decide +kernel
theorem a6 : Q 48 [0x192840000,0xb088ba082a01a060,0x429054d410a143a,0x57b795f65b6c794a,0x72b6fa270e035180,0x390a0d000a0,0x10850680058445c2,0xa9068a9b01b0682,0x100d350a0ba4bcc,0x92c726d65b32f273,0x61395785469087a5,0x52a935d529083e58,0x3fd0b922daa52941,0x45bc5b42e11a8516,0xd575a2daaeb4aa54,0x135e4716d975a39a,0xb1350aaa95483534,0x73c5b45bcb12a1cb,0x16c12182430716f1,0x6d29545644843e28,0xa88ac80e51510d4a,0x50a94814b4a10ab4,0xa142920904104104,0x73001094211cd041,0x6d9239a47344a552,0xa95420e9544ab434,0x2aa75f89eb8213c4,0xb275e85558692255,0x38ac4aa712854913,0x2a6baa72c4aa49ad,0xe250a826a9c56255,0x389473c426a1c493,0xdb50939bc4e36e21,0x3c42789275789260,0x6954aa0ff4aa9555,0xda552a95042791c4,0xb2bb50ab4b4918d5,0x2913969542914902,0xb1285d2a39aa5020,0xb485a74a8072c3be,0x58950ca33d2a01e9,0x41441441474b2b2f,0x4a4c8e4d64903de4,0x901926b26b21ba83,0x249057ac86eac307,0x492080c067edf673,0x32f39b9f9ace5cd6,0x89e6bd190db721b2,0x49358a486c86a364,0x36486c8a49221208,0xa52a8f4997d3fba5,0x51d5397d64fca653] := by decide +kernel
theorem a7 : Q 56 [0x13082002010,0x8009268204843d1,0xed7ed497a45e4970,0x2401bc0000093c92,0x340101a00978190,0x508821b248024d74,0xfb465e977d223a39,0x7c92e0a600003206,0x40002c223e820a80,0x60a1004296a1965,0x42850e8656d795f,0x65b3dcafcf2a2d14,0x9701987800459880,0x104000140127820,0x3440200630290704,0x2c02b25c09083a45,0xafda3dad5acd53e2,0xb0d8aaa6ef0d86c3,0x633154abb2492489,0x58ac9225649228ac,0x88282eac53af1516,0x2fefd3db2b2e294c,0x68541c00140,0x210a0d000b088f84,0x1520d153600210a0,0xd043215550a0ba2a,0x6c93af25164dacb6,0x7b27361354f84c1c,0x51449c584505da48,0x8f8a631416293231,0x4c6630598c911731,0xfa0b15369b26460b,0x4d73af719cbaeb99,0x7b8d11ee6a9f6329,0x80308009000040a8,0x63006410b00ae69,0x40a8483fd7ed1ed,0x537a2a748bc930db] := by decide +kernel
theorem a8 : Q 64 [0x2552a894aa5,0x52a954a8213c8e25,0x9a1a14919aa54292,0x4ee58942a490290b,0xe250a902b128078,0xb68e796254248cf1,0x2a1c4828828828e2,0x4919e24991ed8464,0x331fc2ed8e044784,0x6088f1223e74a23c,0x2e87604113f07028,0xe941f70a2381e170,0xb880c184111c323c,0x2824925ef8511c8c,0x1c088f028e941271,0x8c478307620bc416,0x938c22391828828,0x88f9049446609223,0x91c361b0d37270d8,0xcc353b0d924869b2,0x290d92290d920920,0x82527ba4f74a43d2,0x7b54f6cfccc6538c,0xc9248ab20c663324,0x8cc3419037248cc3,0x449206e1a2080071,0x987670a43c27b159,0x97ea84fa9ed46538,0x6c361b0d86c373b0,0xd924922ace915915,0x9a4d64824d60822a,0x2a138a7b1521c53d,0x86e21d94275194cd,0x34dc99a69a1bd7d3,0x4dc99a1b37d34373,0xb3406689b86c3603,0x3180c367bd9977a4,0x3baccbdd67bbdfcd,0x4653921b24924524,0x36434d13790086c8,0xcc90d905224506a7,0x674c83aad8eaa8d5,0x77f67e67351c9243,0x61b248a4361b0d92,0x290d35370d869a26,0xf240206e1b223690,0x4ba7674c77d2a354,0xcbd532f15fcce6a3] := by decide +kernel
theorem a9 : Q 72 [0xdb0,0xb7c5b2cee9b0ca42,0x5a19492681b11525,0x8c0ed953b3a0ecc1,0x2c706d6b3cd820ce,0x8b3800214c06809,0x5201aa2c82892126,0x2848a6b3159254e1,0x5fca2f8b1f5ac979,0xbdf3000ab83418c0,0x4bc518c320c60d0,0x6304b08c6190630d,0xcec1a0360c64b0d8,0xd92e36118c6a631,0x4f44b46302b46325,0x82c51f665b2c72da,0xeb96d468eff39249,0x24d606e1a0c81b90,0x37206e1a0e81b924,0x662a1b5d8d240dc3,0x4400305905964c70,0x8f53487319ec5665,0xe2b427159ec86539,0x249ac92442491591,0x9d453c482b564564,0x523311324d401007,0xb301bece6a301b6c,0x6a301b6fcbf3924,0x92330d901d24661b,0x1980c921bab0e1b1,0x9d453e090566c361,0xa0c051868321d9c2,0x58f0dace6a384a70,0xe6c27f39123d88aa,0x8ac5154847203945,0x42018092428e8208,0xa10152240012a42,0x39a050403411cd24,0xeecb1210ab16c285,0x416d9201a4db4ea,0x552a954eba7b54aa,0x834aa541d9e517ce,0xb28354bb5b4eaa53,0xa8159d54e75528c6,0x85428eb2ceaa73aa,0x946354826342e75d,0xadaa5d2ef59acea8,0x716d1cf3a0da089f,0x82a3cebb5bcebbcb] := by decide +kernel
theorem a10 : Q 80 [0x6,0x170b861f6d8e051c,0x8828e27128e1702f,0x18f22080c1b4176b,0x61c2832926ef854,0x467b620828e04478,0x9049c2a23307028e,0x51d2824e01a22fe,0xec41603dde94127,0x185119828828824a,0x23306546c7249ac8,0xcc86b221d24922ac,0xc86b2c31a49241a4,0x9043841354efd5f7,0xabec36a1faab7eaf,0xb6db6c090680d000,0x501a042018c01920,0x21a241808981d277,0xa7dafda7da50fc91,0xe1b7b6c0822de0e0,0x703a5db1041deb20,0xe15961e259070381,0xc0e0703b1c416082,0x88248289ed3bea7b,0x3a99979ebbbfd4cc,0x7ea67b21b6f6c232,0x19ef33b6381d288c,0x111d4c111e2447ce,0x676bb0208b383812,0x70a0a3a5cce6710d,0x83a83ae64111eb0b,0xc2b2bb07038111e3,0x1828e941c093a1c4,0x17882c11188c1441,0x4414499182888f9d,0xb08f0bb638111d4f,0x223c4e944785d0e,0xc0822be0e051d282,0x5bc2e170b880c184,0x111c323c2824925e,0xf8511c8c1c088f02,0x8e9412de3183b105,0xe20b049c61051051,0x11f2088c4609288c,0xc124472300097292,0xabc115822a00,0xbbc9248300052928,0x15891ed34fa3da32,0xf47b4c1f8c7c14c5,0x200030b7a4e83452,0xd148c103406c1b4,0xa6c0ab84103406c1,0xb83695069a4b082c,0xeba7b756ddd3dba7,0xb3d997a13a13d253] := by decide +kernel
theorem a11 : Q 88 [0x35bb0cf,0xec7676d076d8db81,0xc0dba906d0de381c,0x88f520ec7620bd0,0x836e20820ba08a0b,0x43705a9fdacf71bf,0xd82d2dc176bb4a68,0x554aa5520c285cea,0x15248159db724817,0x56756775056b5640,0xdab3a0ed6acfdab3,0xf6a9fdacf60bfdda,0x70ee94f6db1c0eb4,0x111ea41db6223c08,0x8f0223d482886f1d,0xa9141d8ec4178c20,0x88f104105d0446e9,0xbbc6d61ea6a7f533,0xdc6ff7534b7a9dac,0x86539248a4924924,0x66492466466415c9,0x109158a44065c3ec,0x1ec36c14c153845a,0x49aa5124b2ba5694,0xda549a1a60744aa5,0x3a4bd7e850b8954a,0x49120a27128b8d0b,0x9142a552a954a821,0xbc8e259a1a15561a,0x155481589432f965,0x89b7b6a1cb128860,0x8c38389c48341a05,0x1606053586050683,0x41a0d06e45120514,0xa05000a50428541,0x8c0a05846605c881,0x50a48cc2a2aec003,0x428540c11cc1ad0,0x428671389068340c,0xb8340a6e4c426d2c,0xcdc98341a0dc23,0x5280006630630281,0xa080635108144a0,0xc100c1ac00e1198,0x17220068072b2c06,0xc55d88464420180d,0x80cc3d040301bd2e,0x941a150000c50288,0x40c900c6a0d07310,0x8af060535860062b,0x7d8018344203b5a6,0x42a0e605000c118c,0x1ac4205c034463c0,0xa80648cc06c55d81,0x800d00c06c0661e8,0x20186d96036a506b] := by decide +kernel
theorem a12 : Q 96 [0x15285494aaa48,0x1da550a85554a2da,0x31a9552899567f42,0x85d2ba6ee8594669,0x240adea39e250a90,0x2b4a8068072e5a50,0x1f28078950e451cf,0x4a0a3899467a596c,0x73605cd34c08cfc9,0x20386c088d2c30b9,0x640c11adb604f60e,0xcc1fde28b041dc11,0xafcce670d7edb1c0,0xe25105109828e273,0x38178579104360da,0xbb583ae64127585,0xe15961ed8820e051,0xc28223c48381c0a3,0x8060a3a507024e87,0x10586f77a5051441,0x4414414491982893,0x23c2e176db1c0a21,0x3c0a389c4a385c0b,0xc63c8820306d05ac,0xf830e14194991e14,0x5a1ed8820a38111e,0x241270a0e051c0a3,0xa5065c0307620b01,0xeef4a0938c20a20a,0x20a28824a2330654,0x6c601a0018169002,0x8005c0d42d200192,0x2818208274204b2,0xb9309e4aaffeff64,0xa2c16eee294e4924,0x564921b229037243,0x641a792442412486,0xc9048181e34fc7dc,0x7dc7dc727891e0a6,0x29029a40c33e9002,0x9148a4523054d206,0x14a7403181708d3a,0x9d06d39325854841,0xd7af754fdd3dbb6b,0xfdfed2dce1e92981,0x4522914eb40a8576,0xb60500002d392000,0x146085d40c100421,0x4204acf92b3e4a9f,0xfa7b27f769c38a53] := by decide +kernel
theorem a13 : Q 104 [0x1a69a,0x3ce69a68efaa6d26,0x9a69a68acd94d34d,0x159b9394d54da4d4,0x5143743775ecdd67,0x5eeb798ee79d9661,0xfb636e06dc0db81a,0x71b6a6f6c63781c0,0xe069c6da9bc70213,0xc0db81a71b6a6f10,0x9e071069c4db475c,0x114505bcc16b0fb3,0xd99ebbe782d27685,0xfdab5e69a69a69a3,0xaeab34b269a69ba9,0xb29a69a2bc99b29a,0xa9b49a8a2b0eb0ee,0xb40775c2bbad97e5,0x6e5ecb30fdb1b703,0x6e341c0edb18de05,0x5c68381d8e04278d,0x703b1d71b8e0710,0x451416f305acfecf,0x667af51e0b337059,0x9bda531451cf1586,0x2b0c71c58451bf21,0x8a48a73161146643,0x16064f22a0ce7133,0x9c4e1a58ac321cac,0xb6e31506c3845219,0xccb6732612612187,0x390c0a28cc0a6b0c,0x1a0d028a39e0d068,0x341a0dc0b5681406,0x33028840b9102a14,0x9198545418145000,0xa504285400304285,0x4575818239835a08,0x50ceb75a0d0681c7,0x68019b9306884da,0x588407c8341b846a,0x5000b081080c6dd0,0x4031a8940840a060,0x8060d62119108060,0x360330f108018a5e,0xe8952a01cb6301b8,0x616820180de974b4,0xd6e94dd2c3a53748,0xdfd29b869629efda,0xf374a7e9a61add36,0xd2ed6e94dd34c236,0xf4db4bb5ba53613a,0x4274bb5ba6261384,0x981c260f685fda53] := by decide +kernel
theorem a14 : Q 112 [0x4ad492d,0x87ff2cbd481d6ef5,0x5392bea0d2076f51,0x28c7ee5bd597b960,0x7d1877d90cc7c868,0xe4344fa99a790d2,0x7e813a752487fd02,0xb3a9d54ba902eace,0xac2a35d4da4082d6,0x58546ba9b056456a,0x51aea6c1456a4165,0xd1f7b5e76a2edb58,0x9f9ec279bb526e80,0x7b2c86d9d59d5924,0x5158af5675647dcc,0x6286d9d592437aea,0x4aaf587565a038bf,0xbef0663ecba77659,0xa7f29349248159db,0x75aa9481756751b9,0x24082d6a51b902b2,0x28dc81451a0ab5e7,0x6a2edb5a8cf613cd,0xda53b413cd34da59,0xa1b36534d9d9a69a,0x2b36534373b36934,0x7bd50dd2038dc6d7,0x6f3d9ecd7675ebb7,0x9deccdc6dca72466,0x4664661a0c920ae4,0x91586b29b124869a,0xc926b0d10109822,0x90427abcf5587d61,0x1cd6f9fa99beae8e,0x1329c921b21a68f7,0xc8043649248a4364,0x3511e7921b24a291,0x229b2ab1eaecd56d,0x755e6aca388dcbc0,0x661f24361b0d9229,0x2434da5c361a68f7,0xc90086c364914868,0x4c77e1b21a8da71c,0x5579aa86eaecd53a,0xf54ebcf5ccde1307] := by decide +kernel
theorem a15 : Q 120 [0xa4,0x520d148c15200a41,0xa0da53608bc20801,0x8529d068341b994e,0x834d598430ffe755,0xddd7af74f6eecc41,0xe19c25d85e929c36,0x1b0d35870d86c363,0x30d46d3243648a49,0xd9201248a488d86,0xed4bcd545aab3ea9,0xed53afb4cdc529ed,0x8db81c0db8d06ddb,0x631bc0e055c683b1,0xc0e059c6836ec763,0xae341c41b41b41b6,0xd05bcc1686fb3d99,0xeb9d782d6bc16f3b,0x4a68546a351aa946,0x826a373b6a40bab3,0xab248105acb20564,0x5640a2b039dceda5,0x3f6a2ed59f5173d8,0x4dd3ed33774a6210,0x6822f06884da5834,0x1a21c636082c0108,0xc42843201600c428,0x40af1058508d6121,0x758a846b882f105c,0xa8b1473dca9af291,0x3c6d272493566466,0x4424915919d485c4,0x82b9248a4662d492,0xf926a042200de60,0x37d9ccf6037e7019,0xf80d172a4e49248,0xc9b0d8a83a48cc36,0x330192457585c363,0x3a90bc120ae1b203,0x165120786831985,0xe70a2e1b59ccf709,0x4e1cd84d26cb21b6,0x7567564914362bd4,0x83d9d59207318ac3,0x6ceac921bd752755,0x5c3ab2de631efbc1,0x9ed97a365a2f9497] := by decide +kernel
theorem a16 : Q 128 [0x46633298c,0xcd6339d8cc924919,0xd74926b2454ab246,0x6651982322330927,0xc28bd54fcb1d21f5,0x397d526e94c91f50,0xdcef50dea1bd65d4,0x373bd4362b0deb29,0x8c373b0d80c36cb0,0xd86c073b6580c368,0xb79963a43dece5ef,0x68bbda4ec6539249,0x24666b1906490372,0x49ac67585e259923,0x2683a49acd44d441,0x588411180de61b53,0xf35a4386f361b09f,0xd96390ca6924902,0xb227228d481f56f5,0x6f51a9020b596a44,0x66ee8d05646ab9d0,0xd82814416753484d,0xd1c8658e43b590cf,0x613cd90fe6432981,0x4002e02a24034000,0x528200019054d030,0x410435b893d92cae,0x4a7f887aa392aee0,0xb57f14a6954aa249,0x3da552a954aa5418,0xde05e259a1a14919,0xa1694924ee485a71,0x285492052145c4a1,0x4981a40ac4a01923,0x3c5b473cb12a1c4a,0x87120a2082c105e2,0x4919e24919890000,0x8bc000501410d821,0xa011fc9148300052,0x928194981d1ed6cd,0x26ba2374aef95fc1,0x4d2a95446e9552aa,0xbb4aa552a084f238,0x911b8d42ad2d24a9,0x252265227cb4a63d,0x2a852292056250ba,0x547354a0416b12ee,0x9500e521fcb12033,0x3f50e9500c145220,0xa20a3a5979d29323] := by decide +kernel
theorem a17 : Q 136 [0x4924896a20a2371,0x2be19fc2df89fd66,0x1ef835f13ba75248,0x9dd02b2a5dceda90,0x2eacb3a8d48105ac,0xb528d05659d4682b,0x3a0b39d76d79da8b,0xb6d62ce7b09e6ed4,0x9da5349248159db5,0x2a5d481756756151,0xa9020b596151a0ac,0x8ad4a34145614167,0x3aeda53f6927dab3,0xe2be84e134d7b526,0xe94e49212e492492,0x6e4909bc1d8822f,0x48e055c13381270,0x4be4b03714525f16,0x1918a0bb4914c62c,0x3231416293239d98,0xf76282cc7e98c17b,0xb849add6c1663227,0x79b8d16a33db8d11,0xee693b194e48cb32,0x42578a532533594d,0x35b848f24069b248,0xca744d633358ca74,0x53209488eabbbaa7,0xeeadbba8b459cb85,0xba4e929c65985c66,0x53199ac653b19924,0x8cb322924d648153,0x6491090464485170,0xa2f553ff521f545e,0xa9314a7242579246,0x75066b240dc926b1,0x9ceb3249358c83a4,0x9acd44d4410cd406,0xf30da9f963a4386c,0xe5c3615e1b45da53] := by decide +kernel
theorem a18 : Q 144 [0x256a496c4ef9,0x64903adc89c8a552,0x76463272295cb2c,0xb2cb7be8d7bec867,0xb21ecc87a3a9a2c8,0x6afe436dc86c9249,0x35899a6332436455,0x322c922b22664922,0x1209a429ff09ee15,0x5f92f547d517afcc,0x5298000181690542,0xa00029402a680064,0x15540c1015041958,0x924f64c27927b3d9,0x9792b6e0bf98a539,0x2292426f92456488,0x4408fc0d3828f02e,0xe04bc077a0579000,0x25c0400026710000,0x59001841a8029482,0x31c0a8892d9a7da3,0xda5df450e917be60,0xa600c10b0010004b,0xe200021600630064,0x10b00ae6004a6288,0x8dd3ed1ed143a447,0x48bc930531480003,0x4d0313fa54d201a2,0x9182a41a02a099c2,0xa974ddc1a060aaa,0x692584630cef73ae,0xecdd45bb6b74f7ab,0xcd86ffce92980000,0x5346415340028c1,0xa0d004210428345,0x4d8182a41a080c8a,0x85ce92f325164acf,0x96cf64eaed498a53] := by decide +kernel
theorem a19 : R 152 1 (p [0x6dae,0xc0824fe0e0703b6c,0x41d41cc838d64146,0x1070381c0e0703b1,0xc4111828834828ec,0xdf753d9d4dcfcf5d,0x1753407a9ecc86db]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk B p10u3d2 p10u3d3 153 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem a0 : Q 0 [0x1555541a0c561b6,0x55f4060ceaaa0bea,0xaed54182baacaa09,0xfeaa2b5595507ef2,0xa8aef62b85b2ab55,0x7ef26391b2afa2b,0x15981bdbadfb63c0,0xd55e07f36cf68781,0xac3813b6d999b283,0xdaed941eaab6506,0x4f2caad96436ceaa,0xb5deac92286c57ab,0x3ab208e631436cea,0xc921bd7527587565,0xa4d96adeb7ed8f83,0x55765d27b2d61f92,0x9924fa4ca482c924,0x672396d94946d03f,0x44946464a0e52417,0x6a24a3c92bb46546,0x547996768ca88ce5,0x558ed5bd6fdb1fe6,0xaae3ba4fb9ac38ec,0xa63b06f146733507,0x15060319aef862a0,0xe119cad47c555da3,0x355f0c5418a280c1,0x9c5845b452467238,0x5d84525d03724584,0x5b5d246629309233,0x84987949f2935bf6,0xc7f9aabf2d0fbb58,0x7e405d541aa83555,0x5417d5358ad956d7,0x4d6eb9df0d541b2a,0xb55065be5541ab43,0xa19ad5655899cd53,0x5aacaa5b55954b66,0xb15949ab7f8fe7e3,0x9aff1fcdb3da1fc6,0xb0ea1e53d75057d4,0x372bd4370bd4661b,0xd6584d66bd506ab0,0xdeb33958179ccd66,0xbb1ea6b859ad761b,0xd653586d561b9437,0x2b0daac372ba1b6b,0x9cf901b2c061b49a,0xb7a73b63fcfe69ce,0xd9e9ce934e749f4c,0xa69b4da6d3609e9b,0x9982381f81bc4d37,0x3368f4df6d371389,0xccc0bd37db898ee2,0x7db89f6e669356f7,0x1749b8badffcfe6f,0xef9e01e5371f204,0xfcb4f9b9f23b01fe,0x5263b29f202fd350,0xfe9fad57d43c03c7,0x699fcaeb8ed33f95,0xd769b8ee6c8e3b00,0x771a8b8ed33dc6a2,0xeabed31da67b4d7f,0xc7699ed35ff1da83,0xb4dbfc769eed36ff] := by decide +kernel
theorem a1 : Q 8 [0xb3,0x31506035d8a83865,0x62aaed558a832467,0xc8a280c5845b4524,0x6628ce1761149743,0xbc916116d749198a,0x4c248ce1261e527c,0xab7adfb63fcd55f9,0x687ddac3f253249f,0x49949059288ec919,0xcb6ca4a36873a24a,0x32325072920bb512,0x51e495da32a32a3c,0xcb3b46544672aac9,0x198cc76adedb7da8,0xcf63bd1dcd163b49,0x8eca628ce66a0e2a,0xc06335df0c541c2,0x3395a8f8aabb466a,0xbe18a832467c8a28,0xc43c5845b452466,0x28ce17611497437c,0x916116d749198a4c,0x248ce1261e441f96,0x3f0977a707f557e5,0xa1f76b0fca4dd75d,0x743fdd09bb687bba,0x1df6873ba1be5b74,0x27db76dedba9bb7b,0x6ea6cb6e84ee6edb,0xdb76276f6dd8984c,0xb6430cf76276f6cb,0x713098ec999dbdb0,0x9ccc2fd5bd43c35d,0x43dbbc1dd97d3bdf,0xfc927d26524264a3,0xc928344919ca5b94,0x9448619e8c2c975a,0x24ca484c46238592,0xbb46547996768ca8,0xaac26ab11ca4aed7,0x63b7b708f7a754f5,0x571db43a77ac38ef,0xe63b6da30b467643,0xc746662399a23b8,0xdded19d84c769dec,0x7e8f23b56f098ed3,0xbd5bd1e476c7e230,0x588d10982c2fc263,0xb479098ed1e4263b,0x47911a31b0584c76,0x8c0c263b4606131d,0x90d93c2623098ec4,0x783098ec4783098e,0xc46d309b2c46cb09,0xf2236584c771bb98,0x4c763b4984c763b0,0x6f098ec7616e131d,0x8ec2bd185a30b0a7,0x44468c6d10984fa2,0xb7e136da212e131d,0xa3c88d67d69e1dc4,0x6afe8aaf84ef60b5,0xf8776ef09aafcad,0x99d1f1c2da9c26ab,0xf2b66747c70b6a71,0x1a31b0584c23d1f1,0x84d57d1f1b83aa7a,0x3eb0988c26abe234,0xe709aaf88d39c26a,0xbe23e984d9623658,0x4f911b2e37735ef7,0x6711f4c263bf5a67,0x84c76abe99e131df,0xad33c263b55f4cf2,0x188c86aae238590c,0x46c1e23a984388fe,0x7535188c1fea6a9e,0x23e486b3eb4ebbeb,0x4eb4ee0ee0e0ef53,0x54f11f8ea6a9e23f,0x1b83aaf88fa64399,0x90e66c1f7ba9caea,0x6a9f2b55721c0e66,0xa2f5354f95b3390e,0x73362770721d4d5,0x3c86c5f5354f21b1,0x7d4c764369d4ec64,0x3537a9b8c86a6ec1,0xf7360fb9d4c76e36,0x27a98ed53d33ea63,0xb71b13d4c76a9edb] := by decide +kernel
theorem a2 : Q 16 [0xcc,0xcd95586d6bd955eb,0x3b65564abbb2ab65,0x90db3aaad57ab24b,0x3a98f56756611507,0xab3ab248baeb0eb0,0xeacb45b2d168b747,0x69c23b2d173b5876,0x594f5d45626fa86f,0x5d5573b05ea1bb43,0x7a86f50dcef55580,0xed5770dea1bd4373,0xbd6160bb4361b0dc,0xec373b0186c061b0,0x1b2c373bc1bcd16e,0x8ec6ed7f835cfbda,0xc3ded177329b30b6,0x5561b5af6557aced,0x955daaeecaad9643,0x6ceaceaab9ddacea,0xeeaceacc2ed6f567,0x555b36bbaaaf5875,0x87565ac3b2d61d16,0xe8eb0f59ecbae79d,0xac3eeca74d6c56ab,0x35d348978acd663b,0x5d76935a93cae15c,0xd73335cecd6ab755,0xde9ad9ae572b359a,0xcd66b39d313359ac,0xd66b769359ace74b,0xa6b45bcdb7d3fdb7,0xd3fdb7d3fd3fecdd,0x43d61fc653d75127,0xd4372bd4373bd556,0x1bd65d4366bd6672,0xb0dea03bdc3330dc,0xaf50dcecd6b5e1bd,0x6584372b0d80c36a,0x5e1b9d86e7603658,0xe56a5eb1e030da2,0xde69cf48ec6ed7e9,0xceb9e9ce8b5ef49a,0x7394f5d457a86f50,0xdeaab0dcef55584f,0x50d9ac37a86f50dc,0xef59980d17186f51,0x5c2f26131186c361,0xb9d86e76030d80c5,0x6036584c67838974,0xff74762f6bfc1e8e,0xf6b0f7b6374ef6da,0x489252056f48622e,0x807bd403f443d2b5,0x4aad4b60ffdea577,0xa95481d6ef52a4ae,0xf7a8f29552a24105,0xeb77a8f28c64c8f7,0xa8f28c64c8f2dea1,0x5ef50af3299c2a64,0x8618e14ef4e43557,0x2188f90da1ea6b0e,0x493e88b932920b25,0x11d923396d94946d,0xf746164a0d12652,0x4176a3c92bb44946,0x547996768ca8aae5,0x55a329233198ed8f,0xc27de9c21d55c76d,0xf735871da4c7653] := by decide +kernel
theorem a3 : Q 24 [0xcc2d9,0x6186f26cb0f5a5b2,0xc3b796556cb21b67,0x567555ceed6436ce,0xac8b7eacdaceac86,0xd5dd9b437aeb0eb6,0xeaab65b87b2e61ff,0x6fb757adf9dd73ce,0xda1f929924fa4ca4,0x82ed255743f4b729,0x22ce43b511572515,0xaf25872920bf51f5,0x1e7dc9a32a32a2a5,0xf2d2d105ced1e417,0x3be563c76bcffb7d,0xaa7ab38ed73ee6d9,0xed329b4f466b0cd6,0x19a69a30e69a6eac,0x96d936966b0f59d9,0xb4b2dc4dc6dae6b0,0xcda5d2cd3627a9a5,0xb34d34d6696cd54d,0xa4d2deba35e76577,0x57657fdb2bbabe2e,0xcdd77da1ca6534da,0x6d369b17f4d8bb8b,0x78b3ad7c4d37334d,0xf6da3d371389cce2,0x7db4db478a7c4c51,0xe27db99e6d79dc5d,0x73dc5ff79b5677ff,0x7cf2994c92457c99,0x4905da88ab928ad7,0x92ab2d96e527b643,0x2d92c395ca482cb6,0x889f96d152f2dc4d,0x195152f95152f969,0x6e36d745c60b4596,0xb9db87af3aaffed,0xd5d59d57d73e1ddb,0x3fa653e9a6f8ac36,0x2b0d8ac362b0dabb,0x8aef61b6182c362b,0x358acd629e2b0d8a,0xd766b8982cd62b15,0x8af2793058ac562b,0x15d0c574b319ac16,0x2b05f20bdddce83f,0xf6fb62f56757fd1a,0xbfb43abfe8c76db2,0x49f4994905da8928,0xf24b0fd2dca48a39,0xcb6889f928a9792,0xc3f4905fbee4e168,0xca8ca8a97cb4b441,0x68f20b9d8ed79ff6,0xfb54f5671dae7dcd,0xb3da6db69e8c561b,0xdaae162b0d8ac4d,0xc36e86c5748978ae,0x774d6c49e91586dd,0xa6962b158ac570b7,0x55de915cec570b15,0xcec570b755de9ad8,0xac56e8acc62bedc4,0xba2dd1fb708fdb45,0xa2d73d61d61e06db] := by decide +kernel
theorem a4 : Q 32 [0x8442001ff00e619,0x3247302b07301b2,0xc1b0b0c00c439100,0x347396c615850600,0x603073068073411c,0xc2a0e60d0304730a,0x8341b88635410a19,0x473c5b1a779adba8,0xd6dff6b6ea35b74f,0xf5a76cf8611f7840,0x7938556038512651,0xef84e67301c303b1,0x8e796ce72dee1419,0xcf2673c980e144e7,0x28df9cc074b01d8e,0x96dae5b5dcb3b850,0x6c3940728cc072d8,0xd170f5e7e9bee03d,0x59fa6cffd35cf55f,0x6cf4e7298a28a28f,0x38b0c0c51df09a24,0x8eb8abb398b0c0c5,0x4d84c526062a6ce6,0x738607631cf15365,0xb39930315370368f,0x398ec58984ce648d,0xb9ce26131dc33326,0x613ed8cfbcfd68b,0xf5fed467b4ef7878,0x611c784076384070,0xa24cb23855673398,0xef70b0c070c0cb6,0x7339b8e101c289ce,0x5199cdd603a580d1,0x64701c28361ca039,0x4660355d8d47e565,0xa3c8cbbcfa7fb519,0xefa69bfd345aafa4,0xd39ff70c26384070,0x80e144995970a0cc,0x673018dfc203846d,0xcb67394670a0cc6b,0xb8726638513180c0,0x6880e15de4e501ca,0x3301aae565a3cb4d,0xe6db7db27ab3b4f4,0x6d36371dadfe0d47,0x2aee55d96c6be575,0xfad375a8bcacb75a,0xf3faeb9576134ef4,0x4762369acfaf3cac,0xb5db4b96c69fd70f,0x954bfd9467c26888,0xc65e51988fa72b2c,0xb63b9549fd94265b,0x11b4cb70311b4cb6,0xc5fead7fab5e13b9,0xfb8311b4da699fee,0xda7a311fa23e7d6,0x588da7ee0c46d309,0x8ec263b098ec46d3,0x69a6f88da6d36073,0x4d3586c334d158c7,0x86fd0d9a68c39b93,0x358669a2fe2b3457,0xcd34d618acdc9fa6,0x9b4b35862bbd8ae1,0x7ef263c1aa6d26fa,0x2b527ab7fdbed49d,0x59d49f46eb5cf687,0x6874df6deba8ac63,0xf50debaaae760bd4,0x57a86f51770dea1b,0x5deac305ea1bd457,0xa8aef7ae4c162b0d,0x86c37430dd2c061b,0x586c17c86e77835,0xe7fdbedd5d59ef6b,0x9f7b687bde8c7653] := by decide +kernel
theorem a5 : Q 40 [0x5626ab0d589,0xab4bd696ab0d1e55,0x61aaaaaaeaab3438,0x5a2aaaab2c90fb2a,0x8acb2ab343545559,0x561d456687235579,0x1aab9edc9e175bf3,0xbacf85aaba8ca669,0xa6c4cd37266d0cd3,0x5954b669ac3a59a6,0xc4e2642ecaa29acd,0xa59accccd14d20f3,0x6966c4d86d1ecc2d,0x55d8b0339c8d5369,0x34564f7b3657b2fc,0x5ab3e2cf78b6bf59,0xff9a8ca69b4da6d3,0x71322f22721feda6,0xe26d1e9b99a6fb69,0xb8990ba6e66ebc1b,0xaef713c1903f6e66,0x7bd9b8bb5fb8b9ec,0xf6acecbff35194c5,0x1451651611511499,0x18ac314584e78384,0x5266743845845245,0x26062c4e11519495,0x2f39d2e06dae4c24,0xc8e1859ef67eb727,0x53756755f6bf537f,0x9faca7e33d9a69b9,0x3358669a69acabe9,0xa6b0cd619a41e69a,0x6903b2a8a0336966,0xb0d9859ac334d64d,0xf726b5ea9be9a288,0xd49f66a3b3f75ab3,0xbad59dd736f33557,0x62f5180218418c06,0xc0c4348c603600ff,0x8318840fb83401e7,0x410e385418c1a043,0x818d18c2a0c663c1,0x831c32300310e451,0x28c72b2c0acc77b0,0x683708c0ad042865,0x18f7a5b1affdbecb,0x67b2da6f96d16436,0xcf6606cb0c379365,0x87ad2d961eb3b655,0x64aaf96590db3ab3,0xab24aad95586d9d5,0x91dfd59259d590db,0x2480f5d61d49d596,0x9becb5e7fdbeda67,0xb9da2e7749ecb29c,0x3098e101e4e15580,0xe1449319cc063df0,0x80e11d72d932c8e1,0x4198e101c2898e56,0x598d760301a2039d,0xc2ab55ca03946603,0x55cacb47965f0da6,0xbcffb7db279eda7a,0x369a2c76d9f83547] := by decide +kernel
theorem a6 : Q 48 [0x51e0d0730211281,0x92398d42a0d60584,0x399cc9bd047306b,0x7355d60d10aabb0,0x29ce460d06e642a2,0x1188611cc06ce64b,0xe210731549d12bd4,0x7326460d62aed040,0x301b473d2927ecd6,0xddf6b6f01eb6ea35,0xb76375a7f9d34d34,0xd250f4a6ce66327f,0x2777549e94dd2a4f,0x4a6ce6a4f490e975,0x49e94dd37ba5d673,0x26fa4b74baa4f4c4,0xce77ba549c864cf4,0xbadabce6ea939cc9,0x5dd52721f6c91f66,0xdbe9fedbf6b51e6c,0x1dfe628a28a7331c,0x22a24932315062b0,0xc5999cc58455272d,0x8a7316115114575c,0xce115139932339ca,0xc984919c2ab81a8f,0x932347923f79fae5,0xbfd67b55f757f5a2,0xd57d27e36db2cb2c,0x8ad9d59a1eb0b658,0x613659675a9933ea,0xceb0b65d70a3ab3a,0xb3ac2d9c9c2cea2b,0xd6862ba598e370c8,0xc270b09c2e176363,0xf3db93cad59db9da,0xfe56aaf2b3daa7b6,0xf5d457a86e77aa0c,0x37a86f5961159ac3,0x743d5061b25fd437,0xa92b9ccd62bbdaec,0x56bbd5762bd65158,0x6d561ba1cbc86e86,0x1b0dca1b0186f07b,0x351bed8bd47836de,0xf478363769fcc9f,0x5934325c7eb3d92a,0x5f436b72de2fd75c,0xabb268753d988dd3,0xd171c2da9c919b8d,0x3dc97192e6e49e4c,0xa4923d4c9448fc99,0x1a2a326465b8192a,0x4f2ad792a5f53b19,0x30345c6e7f05e4c0,0xdc6c4f293532da2e,0x32de0c86c9e5b62f,0x46547995968b8e5b,0x1a2e3a98eea646f5,0x351a2e3e53dd171b,0x8db66c4cd619b4b3,0x586cc2cda5cbc9ac,0x334d36974b34d655,0x94d34d34d22f6551,0x5934d64d14d54da4,0xd1595af3dad79ecf,0x71aebb3daee11e16,0xaaf8329b2cb2c86d,0x966870b09b30b659,0xd75227d59d616cb0,0xe1d7567567585b39,0x3859d59d686cd2c0,0x61b8758647ac2ec7,0xb33db93cad59ef6d,0x7f2b557959ed4653] := by decide +kernel
theorem a7 : Q 56 [0x5686c358f5586a,0xaed5a5eb43a5ac7a,0xac36616ad0d55555,0x75559549a1aed557,0x56595451436ab2a8,0xc06caa039dc22b3,0x237c791be3bedc9e,0x16fb9dba3c2db1c6,0x6536596590db3ab3,0x43d616cb0e165964,0x37ab2c361c2886d9,0xd59d616ce4cc623d,0x59d6861ba580ec62,0x3875854bc26e3b1b,0xdfaefb93cadf6bde,0xe8f2b7a795bedb6d,0xb15862b0c514e663,0x84544924539c4c51,0x9c303a5ac78a3346,0x162b0ce62c22a229,0x23399c22a27324e6,0x4c24cae124e6fb66,0xff5cb7fadc9d57df,0x7ebcbf55f6c7f1b6,0xcabc06636180e966,0x3c180cc60311cbe8,0xce74b018cce6d30,0x198c06233996ce66,0x3c1d2d63cc72311c,0x2cc79331b2cc6231,0xd98fd91ad7fa63f6,0xf6632d9cdf6cdefb,0x72764ffdb27fed93,0xe91d53db1d39ff62,0x8a6301c2288ca9e5,0x27915062aec56194,0x78b08a50e2314916,0x86635d98f270d2c5,0x6188e17eaec541b0,0xe114466324c64c24,0xc2ab2447cb8cf67b,0x727719ecf6acee38,0x4755755781b6f6c2,0x321953e676c76944,0x6088f1223e733b5d,0x81049fc1c0938505,0x1d2e6733886c1d41,0xd732088f585e1595,0xd8381c088f18c147,0x4a0e049d0e20bc41,0x60a20a20a24c8c14,0x447cd4f66a37dd4d,0xd5d83d8dea610f53,0x29f47342a94591a5,0x4561a39a01830a17,0x4a4c8d0a2a0d252a,0x5520569447a542a5,0x53296c4ef9625429,0x54a83ae674acd0d2,0xb969562543903683,0x6e271328cc4652e2,0x374f51bec46eae13,0x58711fcd961b2c36,0x5935b3ab3ab24c0d,0x935ccf26b1ecb0f5,0xa5b2c3d616cd0c99,0x9c0cd6ceacbaf564,0x999b333d5935b249,0xcf5d61d49d5cdf66,0xa6ea353796f51bab,0xaefa7faeffcfc653] := by decide +kernel
theorem a8 : Q 64 [0x3,0x3399db6c70389051,0xc2828e2733887857,0x910436090ea65de0,0xeb99049d68785460,0x7b620e1450447890,0x703814700c1474a0,0xe049c61c4261b1de,0x9414414414499182,0x8930309bdfb839ec,0x27fb71f4ff098478,0x4db6aaaaaed541aa,0xa9ac56caa48aaaed,0x76aaed5759ad5655,0x899cd535ded541b2,0xeb55f0d54193caa8,0x335aacaa4aacaa49,0xac564b5de7e36df8,0xca7e33dfadd5fc68,0xbf5a4f5d4b9f50da,0xef55586e57a86f59,0x61359ac372bbd86e,0xf7aa0c37accce66b,0x35c2f5419aec7a86,0xf594d61b95aaf861,0xba1cbc86e761b558,0x6e57186c061b2cf6,0x6f4e7fda8cf69ce5,0x34e74df4e745f4d2,0x64a97aee0bc991d0,0xdadc92df2687ebae,0x55f795764d0c26cd,0xe8afba3cc2dadc91,0x9aede64a979311fe,0xbec9e655af255df9,0xb584ec64c8d1e5c6,0xf8e48cd4bd63c464,0xca484c945c6496ba,0x3c93e394909fa8f3,0xe96788fa7e963a32,0xa3ceee71e565a3cc,0xacb4476131d84caf,0xc26db479e575d1e7,0x94f73586c334d34d,0x64add5a5534d34d6,0x1b26b0e952f14d89,0x9b4b36966b0d985a,0xb43a54bc5819a6b2,0x69255eaab4d6e115,0x952f83fa1b93d0df,0x6fb7dd0dd1de9db1,0xdb6db35866b0cda5,0x9ac366166d2e5e4d,0xa59a69b4b619a6b2,0xad2a9a69a6b26d26,0x334d64d0180d5569,0x52f018acad7bed6b,0xdf6eb8d75dbed76e,0x8f0b6c76d94d92b7,0x6596436cb34385c2,0xcb2c86f5d59d616c,0xb0e14436ceaceb0b,0x67266311eaceb436,0x696036588e1d6152,0xfd6176366f7db93c,0xadf77b74795bd3ca,0xdf6db29aac35586a,0xaed5a5eb4b55862c,0x8d5a1aaaaaaeaab3,0x43858aaaaaeacb34,0x3545275559a1aa03,0x95956119ca2b3237,0xc791be3bedc9e16f,0xb9dba3c2db1db653] := by decide +kernel
theorem a9 : Q 72 [0x1a15,0x28a0018cdd2142a,0xd028a63e0535860,0x514660c5c0a0d148,0xa61e990a8000b80a,0x8526461507310884,0xb9144a149198545,0x75818214173a0857,0x56bc32851e925be4,0x9ec96dfeff64a2c2,0x9d6fc430d8c1a2b0,0xc0a0510817222150,0x92330cc2ab068540,0x108a064a10c83418,0xc06c420d02c260e9,0x90a8006080605606,0xa11aa0a1d466354,0x4815ca67f2afb96c,0xf72fee545a2b7f99,0xcce337db63b12882,0x8e27338178579104,0x360da0b2ff075cc8,0x24eb43c2b343db10,0x41c0a38504478907,0x3814700c1474a0e,0x49d0e20b0deef4a,0xa20a20a248cc146,0x19984d9bd467b09f,0xee368b0984f84ccb,0xd2b0d0d2a2d0d0a8,0x540350830a171248,0xcd0b0c2d2a954920,0x56251c4a152aad41,0xb44ed73b697be652,0xa903b12b4a85cb12,0xb12a1c81b7557750,0xe27128993a2beea3,0x3da3fb05a2d15bf5,0x506835506bbe1aa8,0x3d656caad941aaf8,0x6aa0c9e5985aa835,0x506aabab2caa48aa,0xabaaacaa9b31aa2b,0x559549559549d456,0x4665319bcc66fb51,0x9eec69be3345f293,0x15862b0c531f14e6,0x6384505da48a7381,0xe4d63c519c34b146,0x643858ac32646a5e,0x7316114862932316,0x708a43399273261,0x27b70927388f66ff,0x5b6fd72dffbfdfad,0x3fe1de6bfc653317,0xd8aef61b15d2c37,0x431586c561bf4362,0xbbd9ac574b35b0c5,0x66b1586cb67315de,0xc562bbd8acc78331,0xdec574b15def26d2,0xe2ba18ad7663bde0,0xc562b31decc77b31,0x8adf6cdefbb2f57f,0x7dabfbed5fe91d5f,0xdb1d39ca75bad987,0xd6ec660e5fe5eeae,0xf5b527add8e17eb6,0xc8f5b577857857b9,0xa93977a93f6d49ee,0x76357785fb1f6d91,0xed6cdf0deeef6b3d,0xfeff6ddeb7ee2e53] := by decide +kernel
theorem a10 : Q 80 [0xd34d,0x61d2cd36979339f5,0x4da4d357669b4b35,0x8669ac9be9a6d2cd,0x66166d269c79b4b3,0x726c39bf5686aaee,0x95af31d8d5369344,0x62375b37ecf66eb5,0xe775bcdd6f399ab7,0x9a794d369ba5c13a,0x6d569b5774da6d37,0x4b39f4daad36a5e9,0xb95a6ce5d36aee9b,0x95d2d4bce1cddcd9,0xf86f3e1b37ecf66f,0x35e756f56f34729d,0x34d34d34a978a292,0xc3a1d34d34c34a34,0xbaa5f4b0d6bd63e9,0xa61a5da5d5afa726,0x63a51a5d52fa696b,0x5eb1e1309bab5f0c,0x2e06f8fb3d9c0d79,0xe06f3b1ab7f2535a,0xf79b2cb2ceba9cbe,0xaceb4365870eacb2,0x1bd5961b0c26ceba,0xeaceb0b662709ac3,0x6c86e861ba580c36,0x131d84c06a5e131d,0xbdfbdfaefb1faefd,0x7af7c4baefbdbae,0xfcbf8edb669a6e4c,0xd619a71e69a69c3a,0xb2d20336266b0cd3,0x4d34d66fa69b4b35,0x866b898ecdfcd619,0xa69acd89fb135275,0x4df4d1188d9bdf1f,0x17b3c5af3e2d79f1,0x76fea9eadf835471,0x182c46884c166ee1,0x34426884d6bd1618,0xed63c468c6c16131,0xda2131d90c26a5e4,0x3618edb5c2623098,0xec46131184d4bc47,0x131d9b784c46138d,0x84d4be374b1dac78,0x4ec7637bf7bf63f6,0x3f4efa0f6e78974e,0xf498ec41c76c7e23,0x588d10982cd9c27,0x434586134426888d,0x18d82c263b458613,0x4426430988c270b1,0x1b0c26230988c274,0x311d2c262309c6c2,0x763b1b37be3ecf19,0xd3bf33db9e25d3bd,0x5bd3bd5bc765319a,0xeb8cd63e066be336,0xd7c1bafb2d85d96d,0x2e3358f1dbcf94d7,0x819ab9a78cd96333,0x471df3c94c67c369,0xc0d96331dc0f94f7,0x81a8bb2e463bc1b4,0xd81f06a8fcb2f94f,0x765a838ec41c7653] := by decide +kernel
theorem a11 : Q 88 [0xa28cc0a6b,0xc1a0d028a83e0d0,0x68341a0dc0b56814,0x633028840b9102a,0x1491985454181450,0xa5042854003042,0x854575818239835a,0x850ceb75a4a0b93,0x11e4b9b8d3e8c945,0x82d260d06840f068,0x19b9306884da588,0x407c8341b846a500,0xb081080cf7d0403,0x1a8940840a060806,0xd62119108060360,0x33d7108018aa5e89,0x52a01cb6301b8616,0x820180de974bebec,0x93cf7eb87fa80fea,0x2c4693a6b74a6e96,0x1d29ba4ffe94dc34,0xb14fded3ef74f9e9,0xa61add36d2ed6e94,0xdd34c27bf4db4bb5,0xba53613a4274bb5b,0xa6261384981c279f,0x69dbda74eaee8b57,0x7b59239ec67f3617,0xe9315862b0c51407,0xc22a248a83618a2,0x80c5845ad96c5398,0xb08a88a48cc55d8c,0xf8708a880e5b180e,0x764c248ce1558cf8,0x72b2d1e7979f2f8e,0xa33df4d37f9458ed,0x263329eba8af50dc,0xedd61b75eaab0deb,0x2c22b3586e57aa0c,0x367afa86f53cf39c,0x22bbdeabb15ea1bd,0x651586d561ba1cb3,0xbe4f1c37430d86e5,0xdcec061bc1bccb1,0xdf6c5e7bc194f07a,0x3c1a2da693249f4e,0xfc994905928f24f2,0x48cf996d94946d3b,0x744945964a0f951f,0x94905da8f24a233f,0x577cf0d1951e6544,0x672cef93af465446,0x60b55f3c31db1f95,0xfbec8dd55c76d0f7,0x35871da4f9017249,0xf4994905928f23b4,0x47648ce5b65251b4,0xe9d1819283449949,0x5da8f24a0d12519,0x51e65a1a32a23395,0x568ca3b79b6df6a3,0x3d8ef4773458eca6,0x3b06f35879358f35,0x866d2cd61b30b358,0x64f26b0cd61b0cd3,0x4d3536a9b49a69a6,0x9ac9a49ac334d64d,0xa4d54da4d0582e87,0xb3a1b37d0f66f35e,0x7a1bce76ade6ae53] := by decide +kernel
theorem a12 : Q 96 [0xcb28ceceb0b67,0x5641768ad9d616c8,0x2d915eed9158ac16,0x2b05eef53182cf7c,0xe7ec686e4de42f63,0x1cfb1a2fdcc0be67,0x5b457adcad13d11d,0xfd5deb72b52795a,0x1bcce5733adc13c1,0x3cad49d0be66aeea,0x4f2b95d8ec70beae,0xf2b45bce1bdddd3f,0xdafd16b9e1ae9371,0x729a49240ac89dea,0x35207d5bd5bd46a4,0x82d65a946fb9305,0x23550502882c84ce,0x5c8685e432ef2193,0x384c53c8619e4342,0x7249f49949099289,0x2334792507296e52,0x5121a13a24a30326,0x872921311a3eaed7,0x623e6168ca8ca8f3,0x2ced1f4263395568,0xc8e463b97f6dbed5,0x3cf63bd1a77b1b8e,0xfe63b6d8a2a0f8ac,0x3158681e2c229ff9,0xc5245398b08a332,0x18b0327915067389,0x9ce270d2c56190e5,0x65b718a8361c2290,0xce65b3993093090c,0xefc865bf07feb3df,0xaf6635f56feb8970,0xc77b781b6cda59ac,0x335866b0cda59ac3,0x15cacda5cb935af3,0x4d34d34d3f7549a6,0x134d34d159b29a69,0xa2b365c99b9354d9,0x4d45152779afbbed,0xd67b75af3bad163b,0x56f6594c460b11a2,0x13059f784d109d0d,0x16184d111a31b058,0x4d109cad16184c76,0x430988c262309c2c,0x47130988c262309d,0xc474b09c6c263b0,0x98ec263b1db37b37,0xecf669debcedcef3,0x4ef63f4ef798eca6,0x4d2c961fb0325872,0xe4c9a582e964b0d1,0xe4772db2928da7ce,0x8928932920bb51e4,0x947d465479951951,0x95105a3ca3c8ed35,0xd7ddf1dd3d55c773,0xf735871dab7f253] := by decide +kernel
theorem a13 : Q 104 [0x122b24922b4456,0x48aa8ac564921a24,0x922122820a83e2a5,0x78a63e2a5b8ff8c3,0x8a25f682f8a28a95,0xe29ccc708a0bb491,0x98a8315d6c314e62,0xc22a9396c51686c3,0x398b08a4314575ba,0xe114867324667395,0xc0d47c984919c2ab,0x246643e505f67eb6,0xdfad46a3757f5a7f,0xc3bfcfc653924900,0x6a492488cf248ac9,0x20ae48cc894f2211,0x490d002078317051,0xe127c0fb8497024e,0x815e18525e101d8e,0x101c28932c8e1859,0xcce60385863301c3,0x3b1a2f96ce72d8e,0xf67371c203851399,0x6e46735d80e96034,0x591c0728cd4be501,0xca3395c2b80d568f,0x273e501de7d37da8,0xcf7d367fe9a2d57d,0x269ce5386c921a6c,0x891fc486c361b0d8,0xa486c361a6a6e233,0xc12450d82b8aaf45,0x24b949ffd28af498,0x7d250f4a478f38bf,0x87f827c561b15557,0x70d86c353b159249,0x22a6a12456292466,0x9229a0a90e29fb8,0xa89e298398c8bc51,0xdf7411d3a9248fe8,0x14a975205d596751,0xa9020b596a51a0ac,0xb7a8d05028a66d3e,0xfb511ed2ff27f227,0x98bbda1ef6a3b85,0x41a15068341b990a,0x8000182a5d035215,0x200d68430448c487,0x51bdd3e7750fdd2f,0x727721f445bdd0ef] := by decide +kernel
theorem a14 : R 112 5 (p [0x14514561b0cc,0x60384511a63ca4c8,0xd4bc5152dd27c584,0x548f118a4c0c5419,0x8c58456188c55d92,0x3352f8451198fdc1,0x98e764c248ce1558,0x8f911f2e3d9b6df6,0xe33da6fe8dc68b11,0xff9c0db70c263840,0x6cbc9c2038512615,0x5d2cc67301c20385,0x21cb64cacb850663,0x84070a2639466635,0xd80c06880c073b65,0xca0394660355cacb,0x47969bcccfdf6c9e,0x7b69a6fb4d163b49,0xb2ca695a925b23fe,0x59240eb722725494,0x81d918c9c9525079,0x65965919b95b90ca,0x9c8698e4318fa989,0xb90c45c8697e493e,0xa5f932920b251246,0x7ca3c8ee5b65251b,0x51dd125181928394,0x905da8928f24aed1,0x951951e659da32a2,0x3395568f3c8ede66,0x5efb29f3d8ef4773,0x458ed263b29924fa,0x4ca482c94791d924,0x8cf996d94946d46f,0x44946c64a0e52417,0x6a3c9288cfd5da32,0xa3cca8d8e59da32a,0x23305aad1e791da6,0xb993be394baab8ed,0xc3ee6b0e3b49f253]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk B p10u3d1 p10u3d2 117 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem a0 : Q 0 [0x21f46f63f21,0x757746f20f20770f,0x1ff3f75d757746f1,0xf75d78af1ef57763,0xf54763f3af1e7597,0x3f770f93f4e75075,0x477daa7bed81df6f,0xb82f6276875a76d9,0x4e0703818efc8d1b,0xd43f0763918eb8e7,0xb8d41e47c381a83f,0x8c71c6ffc763f18d,0xba17f8fd635f2358,0x750f3f781a83d8d5,0xde06b6e85e34f033,0xf7b1f8d0bd43dc6a,0xea1e33ee3417719,0xebd8cf9dc6a0e85e,0x75e32fb351bed46c,0x6f06ea2e08ff35b7,0x5b763f18f57746f1,0x8717f3af46f1775d,0x75775d716f547587,0x1674b75775d75476,0x3f50715f59778770,0xf5773af5473deccf,0x6c0e7b44782f59f4,0x374375194ec76315,0x765e0d39d9629f83,0x658ef9698a3b2cf9,0xd43c4fcf1c4dd05d,0x75f0682e25e3be7a,0x624e82e8eea1e75f,0x6363fc1d8c76a1ed,0x311f50f3f7c1abbe,0xde1c76c8f834df6,0x99e3b4cf5f06bbed,0x34e71d9d788bbcff,0x6fb519ed9bd16c9e,0xb5eb6eb6e21e8dea,0xee8de20e1fe1ee7a,0xec7e1deaeebae1ce,0x9bebbe1bebaeaeeb,0x6e1aec7e19ec7eb2,0xef0ee1ef0e75e9bf,0xa34c7fdbed8dd11e,0xbd2bd59d59ca653,0x73f73f0c77374df0,0xbf0b70af8a77377d,0x70a709f5f74df5df,0x74f7379374df7d70,0x975478a773f4df4d,0xf74f70f74f4df45b,0xcd16c4ea2eb3e8b4,0xaf46746779729b8f,0x908fe5a7cdcf91d8,0x43f20fe3b077e41b,0xfa67dfd3f5a1f9f7,0x8338ecebf94b71d9,0xd7f296ed371dcd49,0xc760bee33f71d9d7,0xb8cfdd0fda63b3af,0x69a6f8ecebda69be,0x3b3e769aef8ecf5d,0xa6bbe0ae89e09ed0,0xe08e86ec9eacee2e,0x8ce7fe7fe07fc34d,0xf0373e7e18178139,0xfb80f80ba3b9f3a3,0xb8079d7a5ba739fb,0x9f39ff9d79fb9f3a,0xc39d7a6f9ebaefa4,0xd13d27d69fe686eb,0x5eacef2e8ce00e53] := by decide +kernel
theorem a1 : Q 8 [0x16662a0,0xc06bb15070cac555,0xdaab150628a03161,0x16d14919f30bb08a,0x4ba68e48b08b6ba4,0x8cc526124670930f,0x270fc9839339038e,0x78bff21ffbb0afe4,0x1fd541aa8355554d,0xfd5358ad956d74d6,0xeb9df0d541b2ab55,0x65be55a1ab43a19,0xad5655899cd535aa,0xcaa5b55954b66b15,0x92ff2c7f19bbf8c9,0x5fc638e27e1dfe30,0xa73ef01fd7536fd4,0x372bd4370bd4661b,0xd6584d66bd506ab0,0xdeb339599f9ccd66,0xbb1ea6b859ad761b,0xd653586d561b95c6,0x1b0daac372ba1adb,0x9ce46036580c365e,0xe57e78e49e37e2ee,0x78e26e78e6ce78e1,0x3fd30174da6d369b,0x35f4dcccd5cd3cd1,0xe269b99ab7a6fb69,0xb89c4e6667e9bedc,0x4c771332f898ee66,0x5de56ebee66ebee4,0x8e36e2de25e1ce0c,0xe01e493e93292132,0x5124668f24a0e52d,0xca4a24332f449464,0x64bae5242623f576,0xbb46546547996768,0xfa88cc26ab1d9539,0x1f8fba178d38ec35,0xcf3c25c760be3b32,0x719a5b8cd1be0663,0xe335b7c1b1fb2cc5,0xd96aee3346f1d987,0xf260f032ff2f719b,0x2c665de3be792e71,0x9f0da703658cc770,0x3e4f5e067eecb918,0xef06d34e7c196ff2,0xcbe4f5d967ce3b2d,0x71d967913bec65cf,0x622fa33af4582ba4,0xd75cb1cafd1bd5dd,0x1bcadd51d65cabd1,0xbcfdd75d5dd1bca9,0xd75cebd75d5dd6dd,0x51d8fdf5ca7d65d5,0xddc3d5dca5ca3d53,0xd53f67b379a63c17,0xbcd13d13ca1ca633,0x46f199eb93f8ccf1,0xc9dd963326f267e4,0xf5c664bfe35d7f19,0x2b9e39278cd2dd96,0xaee335f74b724743,0xf547f1ac3f4fc6cb,0x1991ff8fd6a0fe32,0x3765c8d0fcf1f94b,0x73c722fe597c9ebb,0xa7c9fb2d77fd675e,0x87e75e44ea9ea33d,0xfeff6f5e8b04f49f] := by decide +kernel
theorem a2 : R 16 3 (p [0x5555506831586,0xd957d39701aaa9bf,0xaabb55066deab2a9,0xaffaa8ad565541fa,0xaaec577b15c2d955,0xaa83f7931c8d957d,0x158acc0cc7c9fc87,0xe063bf033a715710,0xf8186384781fb333,0x65061b5db283d556,0xca0c9e5955b2c86d,0x9d556bbd592450d8,0xaf567564d5cc6286,0xd9d592437aea4eb0,0xeacb39f6598b93b9,0xbe0c63d9629ecb0,0xbfe40dc927d39726,0x5241649233e65b65,0x251b4d3d12519192,0x8394905da8928f24,0xaed1951951e659da,0x32a23395563b30f2,0x6f20f1d71871d883,0xdcc2dc7610e3b38f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk B p10u3d0 p10u3d1 19 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem a0 : R 0 1 (p [0x3bc3bc25f8639e1,0x1e1afc308707f0e7,0x7706f1670d71670,0x6709f1a71d70e70d,0x70ef05f0e70d7277,0x9f1cf0c72cf0570,0x4f04703f03702f02,0x701f48701700f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d9
def R := chunk B p11u2d9 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d9 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d9 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d9
namespace Cp11u2d8
def R := chunk B p11u2d8 p11u2d9 1 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d8 i n := chunkSafe Cp11u2d9.safe ok
theorem a0 : R 0 4 0x7007007 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d8
namespace Cp11u2d7
def R := chunk B p11u2d7 p11u2d8 4 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe Cp11u2d8.safe ok
theorem a0 : Q 0 [0x12,0x51249249404101f0,0x1700f01f007017db,0x6007db003807a007] := by decide +kernel
theorem a1 : R 8 4 0x202007c03f273a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp11u2d7
namespace Cp11u2d6
def R := chunk B p11u2d6 p11u2d7 12 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem a0 : Q 0 [0x82,0x2f000801f659607,0x202e01e08208322,0x4924a003a4902082,0x81400e0a0602080b,0x820803e00fc801d2] := by decide +kernel
theorem a1 : Q 8 [0x49,0x2516c62370988000,0xc440311091000,0x8000080800813e20,0xe38e38e20820c041,0x41c407c10410410,0x410405c09c07d007,0xc02f0409e601f007] := by decide +kernel
theorem a2 : Q 16 [0xd,0xb69b6db6c07fb69b,0x6da638e3b6037016,0x37830802c08fb0c,0x8fb65b6d80ff604,0x7c71d88c71c549f1,0xc71c76206f8823ed,0x8c407e8103759675,0x62b2773ab039d076] := by decide +kernel
theorem a3 : Q 24 [0x4924924926995,0x205318310008,0x263063245649949a,0x6b26ba6a33a0a0fe,0x808e0400290041f9,0x8c931492092111b8,0xa41639520a93823e] := by decide +kernel
theorem a4 : Q 32 [0x152fd06200204188,0x10241880200440,0x74c7020bbf820828,0x3e8b04f3d80794f6] := by decide +kernel
theorem a5 : Q 40 [0x4924b4,0xc42d044a49880040,0xc1a818880402030,0x250037100064020b,0xf262000081880002,0x57002009e0017,0xa2c15cf7ab02752f] := by decide +kernel
theorem a6 : R 48 2 (p [0x18,0x5f000002924902]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk B p11u2d5 p11u2d6 50 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem a0 : Q 0 [0x924925,0xdd25807d638e38,0xe280df1c5038e202,0xf8cc71c40df600f5,0xa2037400eb602fd9,0x601fdb0201f81d81,0xb702b3ba6900bf6c,0x71071017c01fb1c7,0x1c41071c409f106d,0xc41c71331913a817,0x56753b9d4aa01f40,0x80bac9dcea7401d6,0x756073a0ec01f896,0xf896892c964b04,0x964b06d2583a12e4] := by decide +kernel
theorem a1 : Q 8 [0x1821150,0x20100000c4018a49,0x2b4a8dc9d481954,0xba546e9502a5daa3,0x41b410de06d469a0,0x6102002080fd6,0x3881384905200000,0x31c405e0c20007e0,0x21b10315a6580be2] := by decide +kernel
theorem a2 : Q 16 [0x4180e209e083,0x1671c08208301d8,0x104f25824b060389,0x2c964b06780b3892,0xc964b84bc71d3467,0x6d81db4047db6db6,0x1fc6338cc71d892,0xf023e38e3b198e38,0x82fe3b1c405c13c1,0x1c10415c1c0e00f8,0x9e0820c25c92480,0x8fb6007000102000] := by decide +kernel
theorem a3 : Q 24 [0x49d49027,0xc46e000000405200,0x8e0003749244b5,0x1688dc0011502008,0x62040314a240c,0x5a23400000000062,0x1883096083a020,0x8380be038e24b067,0x7107105f057c719,0x8cc41771c71c71c6,0x6331c409e6331567] := by decide +kernel
theorem a4 : Q 32 [0x22a00077822b020,0xc4403111510,0x40000622018800e,0xe004000062201888,0xa8102000031100c4,0x84880200620de00,0x4040040000000c,0x4620000000622018,0x8000080000c44031] := by decide +kernel
theorem a5 : Q 40 [0x92,0x4b03f841037a4928,0xa2511ab3b01c5694,0x2a5674201e216292,0x2583fa4945b188dc,0x960009248,0x96b2c0249244b8b4,0x46e000001dc40a80,0x4020000831c0224,0x4814c44540802000,0x31100c4520000ee,0x30548a4520d03521,0x5200d68430448c48] := by decide +kernel
theorem a6 : Q 48 [0x8a880,0x2000031100c44544,0x104080000c440310,0x2000201037842000,0x800000004012c9,0x60ce92c164000000,0xb1c417c0000080fc,0x4540800400006002] := by decide +kernel
theorem a7 : Q 56 [0x609f,0xd884be075a0dbadc,0xeda11f81b703ad07,0x106dc41c6d041041,0xb6d087041b6d2074,0x9209225854a112a9,0x44b148005230548,0xa8a40d48548035a,0x10c100c6240a4002,0x9182a401a90a9006,0xb42182018c489248,0xac910922b1492330,0x9106e656249244b,0x48446a4112d2581f,0xd68b2895c2000454,0x802000000c44031] := by decide +kernel
theorem a8 : Q 64 [0x492111a912c44,0x6a09044b112a8141,0x2c924124912c9612,0xe12050493dfa4164,0x1057a4000af00021,0xa00005589b421d0,0x64007214205d4054,0x824b4897b6c3053,0xecb60427f6db60a7,0x2592c97b12592c25,0xc964b04b2592c964,0xb2592c9614f823f4] := by decide +kernel
theorem a9 : Q 72 [0x31c19010440,0x8f84bc17fb10b7c0,0xdb81c0db89781b70,0x2ceb41b7036e0710,0x6dc0b20da0db6843,0x82082924924912d0,0x88d48225e54a4924,0x4b4223520897952b,0x2492092492a92492,0x410292c924904912,0xd289208969235248,0x248969088d48225a] := by decide +kernel
theorem a10 : Q 80 [0x1244,0xb0cf492482422371,0x482c524924896920,0x8969235249244b48,0x248225a492752490,0x63a4920829d24824,0x89692111a9044b49,0x24912d2492089690,0x2082202c86382082,0xe041040208213e0,0x82085f8218e4b258,0x2592c125884b6496,0x4b25b2b92c12592c,0x964b09725824b0b7] := by decide +kernel
theorem a11 : Q 88 [0x5200209000848,0x6b8800520057f2,0x4520502020024068,0x1af029043612e40,0x96050680d706834,0xa082f5a00210a15,0x108501b40a1432,0xda0da0400480d10,0x2924520092c19e96,0x42255241209d4b24,0x824924a8006042dc,0x40a8220002082bf2] := by decide +kernel
theorem a12 : Q 96 [0x80001410,0xd9002e780c84b109,0x60c0df9a00a70410,0x41c706fc80cc0da0,0xcd41d01041008208,0x4f82086fc2592c96,0x92c978e84b25aa7,0xc2582892e6a4bd09,0x60964b2584b92c37,0xe0cfc041049611e4,0xe0400052002c914,0x8004000001229004,0x40000580a006c80,0x173c06404b0d784b] := by decide +kernel
theorem a13 : Q 104 [0x800821,0xb2005cf019042582,0x5a84b00001410d82,0x484b18880c924924,0x919924d096092c00,0x1412010d90190010,0x1008100014802a78,0x86c80c8212e06497,0x246649036683a481,0xb80c903703701923,0x20104376873c9233,0x249109240d86c39c,0x40dc81b9140dc81b,0x51037249159265,0x240dcd037240d86c,0x39e081b9340de81b] := by decide +kernel
theorem a14 : Q 112 [0x20020028,0x8149229020020001,0x2021080800000077,0x825e200805220131,0x10103e3881000148,0x7bc06402984b81,0x9258000000a600a0,0x1ee0964b8096096,0x400001410d1000e,0xf80c809704258108,0x436400b9e03206,0xf8818e040000a086,0xc80173c06425884b] := by decide +kernel
theorem a15 : Q 120 [0x2420e33e,0x8b3db7799fb77c92,0x40ff9249248a2640,0x2093050001ee200,0xa6814003bc04209a,0x404000000504340,0x36005cf019096108,0x4b02914834523054,0x8029c294e8341a0b,0x9f329d069a4b4807,0xfe0cfc0400400b9c,0x401410d93484b04b] := by decide +kernel
theorem a16 : Q 128 [0x56,0xc711171b69b41047,0xc6c20fa411f071c0,0x8201808208041c41,0x82083682082090,0x3ed91623e7be594c,0xbca7b1c08878208,0x20e2a9e5345e222f,0x89ef1027c4a7b638,0x1c0dbb3b6883e06d,0xc0e07106dc41c410,0x4106d06db7087ac1,0xbe8b3df2ca601e53] := by decide +kernel
theorem a17 : Q 136 [0x10004b000804,0xc440ce2140419319,0x2436020b9c22c097,0x83d8d5e293820868,0x8692e4000005000b,0x410310318300049c,0x826824006200020,0x40202200d820c9,0x319249010a9e1160,0x49c1ec72f1607900,0x510000b403900,0xc020308500060,0x1c5006d0a9003041] := by decide +kernel
theorem a18 : Q 144 [0x20838c13f041c0e,0x3010410418082089,0xf92c125820e30964,0xb25b2f92c1c612c9,0x64b84b25cc64921b,0x1033e071c0ab83d,0x8d5e293828f2486c,0x10f05ce116053c1e,0xc6ac15d2608a3e88,0xb3df2f565304f13f,0x13f0410640410441,0x792632436020b9c,0x22c09b83d8d5e293] := by decide +kernel
theorem a19 : Q 152 [0x4b400000400bb8,0xc7180378800004b1,0x8001311032b180,0x1064931924884041,0x73845816f07b053c,0x5260004b10002000,0xb78c71026220e5e,0x3883400057c63b30,0x500009b8c4251802,0x4e31086222e15205,0x9f1c6498c920203b,0xc22c0af83d829e29,0x3000101a1410d824,0x84b100228f8838ec,0x71c4a68b25ecc967,0xb25eac960ce4b65f] := by decide +kernel
theorem a20 : Q 160 [0x1244b17f492,0x5a62153a2493a921,0x3f0a9d1249244b4b,0x40b44928a240ad04,0x8900012c40200020,0x14004c4409000086,0xc02052492210d904,0xa00218208f88,0xc92632490101ee1,0x1605dc1ec72f1607] := by decide +kernel
theorem a21 : Q 168 [0xc2002,0x5e2013080448410d,0x2921b249100440,0x4bc080402610250,0x4b000006202015,0x21250448149446a1,0x94914924880c3845,0x83d86bf053522e92,0x494588511a2645e3,0xded992ca781ff0bf,0xa49249d25ac824a9] := by decide +kernel
theorem a22 : R 176 7 (p [0x800c38014924,0x812585fd65a20b41,0x12930000bb810680,0x3630800b78804d00,0x89006e0059c00a8c,0x31f30800af81a043,0x800ab8804c20102]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk B p11u2d4 p11u2d5 183 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem a0 : Q 0 [0xa00,0xa00a050450850c80,0x15c0028210a0501,0x626d00f419001c85,0x8175015024b04f0,0x4960a50125e981c0,0xcd261b69969b5a01,0x3f2db1d80a321760,0x6dc0e5b6db6c08fa,0x2c07fb698d07602f,0xc0ec0a331a0ac4e0,0x407e4d149011f625,0xcc49606f80bf12c9,0x7303b1b4964b0179,0x97096682092f4a4,0xb05184b34125e954,0x9112912b1256252b,0x894aa03f496206eb,0x2c4a2409d6256256,0x589b403d65962710,0x2fcb3804f9662359,0xace6072cd6600f22,0xce039660a3166683,0x949007ed017b4176,0x82f77682ed00f007,0x1182f762305da0b8,0xd82f771b05a20b05,0xc2c160bdd82e170b] := by decide +kernel
theorem a1 : Q 8 [0x2092c1c,0x4160e20e20b059c4,0x1b566b3c4160e20b,0x59c6360e20b0712,0x582c961b0457882c,0x17bbc75c7105e22b,0xc4560b9dfc710582,0x2b15a49240ac4a57,0x2152489dbd11837e,0x252b924483b3295d,0xbdc4a15e50e64167,0x24aaa924902b7a8d,0xc895ea481f56f51b,0xbd4903e82c1bd640,0xac1b46828822bc0a,0x34d4924815bd46e4,0x4a40fab7a8ddea48,0x105acaa37dc9e40a,0xc1b4682882ce051a,0x6801800300060960,0x30806000670002b8,0x409e06e8004b25a2,0x8060d00064b25a01,0x801a0896940819d0,0x2a25725a44aa5029,0x2480002010084000,0xce00028070428002,0x124820574912c96,0x2f02052c9205fc4,0x15895821744aa124] := by decide +kernel
theorem a2 : Q 16 [0x40040210,0x438000a320000a,0xac25120a2448482,0x49202848540ac904,0x324924b4b0207f49,0x446aca3492052dec,0x46e08906446c9a48,0x92511a103ba49289,0x24bd25c88dd01cb7,0xb11b823192e48a54,0x9240ac89481f56f5,0x1b924082d6551bea,0x6f20560da051059c,0xa3198c122b51804,0x804837121120d00f,0xe0000ee30448240c,0x48448035a10270c4,0xe4924815bd46e44a,0x5bd46ef524082d65,0x51bee4f20560da34,0x144167028d352492,0x56f51b912903eac,0x920416b2a8df5379,0x2b2051059c0a34d] := by decide +kernel
theorem a3 : Q 24 [0x33c104964b25acc,0x2df125e24b0a7042,0x7c12592e12e12c96,0x4b80a24bc4170978,0x82c1c4964b0c725e,0x20b2582892f10592,0xc144964b01784b84,0xb98f84b04b042fc1,0x2585b83882c1c410,0x5e31b06d09707105,0x83882c1671071058,0x3892f105822bc41c,0x4160bdde3ae3882f,0x115e3ae3882c1b6d,0xd6b2a3cce368ae17,0x9906dd6179906dd6,0x17ad06d05e0afd88,0x53e06dc0eb41b75a,0x11f81b7036e06dc0,0xe20db81b6d00f041,0x427c15984ba4ca6,0x11e0acc26b359c59,0xc59acd6716716788,0x2c1c566b3c417011,0x5acf105c0456b359,0x803c59c598ae2cc2,0xcc104960e20b0710,0x710582ce20dab307,0x10583886c1671058,0x3892f105822bc426,0xe20b05eef1d71c4,0x1788af1d71c4160b,0x2ca49240acea372a,0x5205d59d46e75240,0x82d6551b902b7a8d,0xc8d051059041651a,0x680180030a8018c0,0x30806150021c0012,0x77400ca50324030,0x34100c2c9441043,0xad92912895414924] := by decide +kernel
theorem a4 : Q 32 [0x82b820ae086c10d1,0xd10d8100007b800,0xa40000478c02240,0x13a4960ef0820e74,0x928a2493a4b9044a,0x2356760396f42a56,0x7423192e289d4920,0xef40ad6aa52cea37,0x248105acaa372056,0xf51b9028a6702a9a,0x452aa8c1a2955760,0xd149a9b06ea594d8,0x5552e8a400039c60,0xa91480a9006b4218,0x22462424960df810,0x6ba4948924e92e48,0xa2356741cb7b12b8,0x23192e48924837d0,0x2b2a5205d5b54902,0xb59546e40adea37,0x20514ce055348a41,0xa29068a4d4d8d485,0x4834520001ae3054,0x8a40d48035a10c11,0x2312010433c1041c,0x42ff03810af04106,0x2c83882e04f820e,0x20b071041c41781b,0x41c41781b4106030,0x10407e0301660201] := by decide +kernel
theorem a5 : Q 40 [0x2,0x955460d14aabb068,0xa4d4d83552e8a400,0x49c60a91481a90a,0x9006b42182246240,0xa41a29068a4d4d8d,0x4854ba053a90a90a,0x8003dc60a9148182,0xbc218207f180fc08,0xa38214e086c10d81,0x4b010878000,0x14e2064112310,0x27eaa8c0137004bc,0x1a4b1270843ca605,0x203dc12c39c20d70,0x52008f92c29c204,0xb081dc2a4b25a117,0x1492c0dc0a40a40a,0x46a40a400043c600,0x6a42a401ad086089,0x189029a536290001,0x7180a40a40a46a4,0x2a5d035215200d68,0x430448c48583fc20,0x83dd27528a2493a1,0x3f208a280e5bd0a9,0x59d08c605f144920,0xff5824ea512412f2,0x280a5bd88dc96700] := by decide +kernel
theorem a6 : Q 48 [0x92,0x48468159d54e7552,0x9d4ea40bab3aa9ce,0xaa520416b0ad538c,0x6a9056450af3a856,0xa299ce82ca75248,0x57d02b5aa9481756,0x751b924082d6551b,0x902b7a8dc8145338,0x154d2908d249615f,0x49208244b410412a,0xb3a1054ad4825844,0xb148148148148d4d,0xa00a46a42a400016,0x30400d485480520a,0x9a452aa8c5229157,0x1470aea595185552,0xe8a40004fc60a914,0x8a45206a42a401ad,0x860891890295546,0x15148ad7615d4b2b,0xb0aaa5d1480009b8,0xc15229035215200d,0x68430448c480055e,0x82b801a21b02000,0x9780053c00000000,0x6380448c0224622,0x9a451c1a2955760d,0xd4b29b0aaa5d1480,0x978c1522903521,0x5200d68430448c48] := by decide +kernel
theorem a7 : Q 56 [0x36d96cb,0x659e59659d5b036a,0xcb3ab3b81b52cd65,0x9a429e2955460d14,0xaabb068a4d4d8375,0x2ca6c2aa97452000,0x29e30548a40d4854,0x8035a10c11231212,0x74175646bbad4920,0xff40ac8d7537ad54,0xa4085fac8dc815a5,0x5902b02a9a524925,0x9ac1087a4928924e,0x92e4511b81cb7b11,0xb8294970049d41fe,0x9661deb06fac9275,0x21775985bacb259a,0xc8d775a966b3c8d7,0x537ad42deb359668,0x43d26925859c2084,0x1d249451249d25c8,0x2208d59d00e5bd0a,0x959d08d25c513a92,0x42ce8159db5205d5,0x9649020b59640acb,0x205605534ed8db81,0xc0e06ddb631bc0e0,0x703b1c0e07036ec7,0x38838ea69ceba9b] := by decide +kernel
theorem a8 : Q 64 [0x34520,0x61c60a9029554,0x60d14aabb068341b,0xa965361554ba06a4,0x2a45206b42182246,0x2424ea49446aca38,0x924eac1be10430e9,0x27433e411446acec,0x5a508201823c5124,0xb0bb84108fa48962,0xfea28924a28a2356,0x76038ade854ace84,0x63c628920845d249,0x4492f497223703b0,0x46325c0040053c00,0x85be40001200018c,0x9621b24080c82318,0x258018001a290305,0x2802b06818c6118c,0x158340c884018cd,0x4d8370ac2a8c7ee0,0x8c629d284924ea05,0x6751b952902eacea,0x373a920416b2a8dc,0x815bd46e46828a67,0x28d352492056751,0xb952902eacea3724,0x8105acaa372056f5,0x1b9028a6702ca555] := by decide +kernel
theorem a9 : Q 72 [0x1d01d01d19d0,0x9db43a32753a0d00,0x4a9400c90cf8410,0x3384124b0cb8410c,0x7a44b25863c82249,0x1281cb1210ab1210,0xa9451605f8a290f9,0x4492cd6616e9256,0xe3164921978b5c36,0x581c23d16b823180,0x400001808004b25,0x8538003a08800031,0xe020815d652a0925,0x965924968b44ae00,0x4002000402018,0x420036d6ec23d,0x908d6deacb659e07,0x2cecc0e532a0acb6,0xd92519094482c927,0x5295212848061225,0xac82a544124013d2] := by decide +kernel
theorem a10 : Q 80 [0xc0018003180,0x60019f0004845d00,0x32940c904030b001,0x80030006300c00e8,0x2421e80193a806,0xd03240302a08061,0x30006000c0018,0xc030807e80e80024,0x20e80193a8060d03,0x240302a080610410,0xcfad929120a48008,0x3a10d3c00381010,0xe0124810002423,0x40ecb249240ed165,0x12b800ad40eb7227,0x22924b6772c92076,0x4ae434f965965927,0x5d00010008094641,0xc0000c82087000] := by decide +kernel
theorem a11 : Q 88 [0x6000c2a006,0x300c201fa03a0009,0xa7a0064ea018340,0xc900c0a820184052,0xaa8c1a2955760d14,0x9a9b06ea594d8555,0x2e8a40006dc60a91,0x481a90a9006b4218,0x2246240020119080,0xe8002084dd0003a,0x821c741080000,0x30c8018c03d61610,0xfd01d000486fd00,0x327500c1a0648060,0x54100c20006000c6,0x18403f407400121,0x2f400c9d40306819,0x2018150403080018,0x30ae018403f407,0x40012127400c9d40,0x3068192018150403,0x8001b30b0006150,0x30ca01fa03a0009,0xdba0064ea018340,0xc900c0a820184000,0x2001001d006bc641,0xc0000423e84000] := by decide +kernel
theorem a12 : Q 96 [0x4ea493a8159d1,0x552ea40bab3ab275,0x20416b2c9d056f56,0x4e828ac0ba925873,0xc2086bd24b0bfc82,0x2ca255626240e589,0x855890854109044,0x95a90e7a07659249,0x2c2efa2ca2570000,0x69c001216f4018,0xc0182003032f5031,0x8192063410412b52,0x4b6167cb2481d6e4,0x4e45240ec89c8acb,0x2cb2c900c0695a92,0x5b0afe59240eb725,0x49c8a481d92a4a0f,0x228c796596592018,0xc52aa8c1a295576,0xd149a9b06ea594d,0x85552e8a400071c6,0xa9148a45206a42a,0x401ad08608918902,0x9554615148ad7615,0xd4b2bb0aaa5d1480,0xdf8c1522903521,0x5200d68430448c48] := by decide +kernel
theorem a13 : Q 104 [0x12b524b61f7cb2,0x77d82f481d6ef553,0x933ec2d2076f5128,0xc7ee5bd596841f53,0xa9243ee8159d4eaa,0x5d481756756152ae,0xd8fa4082d658554b,0xa3de0ac8ac2a15ba,0x3be0a28320502814,0x3a00c10a00ac0ac4,0x2195aaa59b1f4481,0x4421d1081512a974,0x7bd1205032428410,0xa1014501c178b08b,0x68a48cc585d84525,0xd1e7245845b5d246,0x6293092338498596,0x4370b67567564914,0x562bd59d591df318,0xa1b6756499d86f5d,0x4955eb0ea95a925b,0xebe597a903addea,0xa7257d41a40edea2,0x518fdcb7ab2f724e,0xa490eba056753aa9,0x75205d59d49020b5,0x96151aea6c15915a,0x946ba9b0515a9059,0x76c7f6db0db6d6ac,0xd0c084c605620e05,0x918d056756598d9d] := by decide +kernel
theorem a14 : Q 112 [0x25,0x6a496c47f96852be,0xa0d2075bbd54a40e,0xdea2518fdcb7ab0a,0xb5f6179614167d41,0xa752488fd02b3a9d,0x54ba902eaceac2a3,0x5d4da4082d658546,0xba9b05645028ad48,0x2cba3beaaaaa0d5d,0x59655245555d5565,0x54d92a8ad5655257,0x6ab2a9308aca446e,0x9222f5887c83f2cb,0xd4966b309ef55397,0xa97ab359ef57a8c7,0xee597b967967eede,0xa52a488dd2092256,0x20ac4ac925924a24,0x90ad2445e9227158,0x944a1494b02882c7,0xff2872252c41c4ac,0x89d8db9139424913,0xec7624ec492c6e08,0x20b443e0e041c092,0xc1051281c4838107,0x105838820e041041,0x80820820820b3885,0xf6c4b20fc0e051c8,0xe251207c0a381470,0x3910702882c7ff03,0x81c883814496092d,0x104165104145162f] := by decide +kernel
theorem a15 : Q 120 [0x256a496c4cf924,0xeb77aa9c95f5069,0x3b7a89463f72dea,0xc8c7ec17e581f53a,0x9244ce8159d4eaa5,0xd4817567524082d6,0x40ac8ad4a35d4d82,0x8ad4828ba3ce912f,0xa496c49f965ea40e,0x11e4afa903b7abd4,0x63f72deacbdc0e07,0xdd89f50694a9225f,0x48248940ec924944,0x92495d915b2d96db,0x2256c4e1807b1c0e,0xd94d903b6db65512,0xba49127a05645228,0x945205159158c691,0x48105ac91c910564,0x6a20a20e051dbd47,0x2695a925b123e597,0xa903addeaa7257d4,0x1a40edea2518fdcb,0x7ab2f72c0fa92247,0x4911fa4824924844,0x6a4912c446829645,0x296452d492c442b] := by decide +kernel
theorem a16 : Q 128 [0x24ea2a7,0x4b329f58a5d6150e,0xba4ea457eb328759,0x644deb35893d0b91,0xa47e9b59acf15ba7,0x528e73d6641eb2cc,0x7dd3a92455e814a9,0x75205d59d593a902,0xb5964e82b22b274,0x145605dceba9b492,0x2a7490493a9088d4,0x913f888d4223414b,0x2286a623481c442b,0x4ea4914fa056753a,0xa9752ceac2a35d4d,0xa4082d658546ba9b,0x56456a51aea6c14,0x56a4165d62f4ea49,0x14ba056753aa9752,0x5d591aea4082d65,0x91aea6c15915a94e,0x828ac0bbb3aea6c1,0x28f049650e0e20b0,0x710417882c105836,0x82c9fc1c4160e20b,0x7184164170bc416,0xe24bc4160e3092c,0x560ba97c4160b1ff,0xc71871d416c5f8e3,0x8c3882c164ee92b5,0x24b2c3af924ad492,0xcb137e4b64225520,0x904ea4ea49137a05,0x6753aa9753a9d481,0x756756751aea6d20,0x416b2056456a51ae,0xa6c1456a4145d1ef] := by decide +kernel
theorem a17 : Q 136 [0x24234,0xe5bd59249240e58,0x97d6895482492b50,0x3add6aa72b524b67,0x72cad481d8b3d251,0xdb96237595b9606d,0x492cd6650e924adc,0x508b5492be7482cb,0x117ac0e11e5822c7,0x4002c702101902e2,0x14200005846a1585,0x68144164ee80840,0x642b882a10351ac2,0xab448509244e1338,0xdaab0d12214124b2,0x5bd592492c844aa4,0x124b6d6ec23d908d,0x6dea1a1db2cf03b2,0xcee132b96cb6443f,0xb6d92741756750b9,0x1aea6d2454e8159d,0x4eaa5d48128f5964,0x6ba9b0562575a94e,0x8242eb02ea4924b3,0x4b157a09249088d4,0x92749622352111a0,0xe5914128c962262f] := by decide +kernel
theorem a18 : Q 144 [0x6db6c90,0xd4edb5ab3c90d4ed,0x81b521a9c41c084f,0x2cb2e3acf2cd0c5b,0xfb3a00a0d0680053,0x82140000b80a890a,0x8341a0d06ed51215,0x340c90d50437b924,0x48e92412492111a9,0x225888d052c8a484,0x4692c442b02d0683,0x4000b7d240060010,0xe063528640ac1a0d,0x6e15a24326818c6,0x118c20a11bdc0506,0x8342a0b7c1a2106e,0xb53a001460850a80,0x21092142a0608502,0xb0450850ce773a92,0xb522d740e5bd5924,0x92c57eb2112a9209,0x249167a496c56f96,0x5ea40e11e5ea40e4,0x63f72deacbdc0e07,0xddefa834ad492d8a,0xbf2cbd481d6ef553,0x97a903b7a89463f7,0x2deacbdcb03eef7d] := by decide +kernel
theorem a19 : Q 152 [0x80,0x60f009400a006c,0x8037389148062f70,0x8408080002010802,0x800c1e001301400d,0x10d021b01902ccbb,0xc0016605068141a0,0xd068340a0c6f02c0,0x28042142a000084,0x285442310a11aa08,0x50c820b041621068,0x30706884074b0688,0x718d820b0042310a,0x10c80580310a102b,0xc6105973858a846b,0x882f105805fe0d06,0x82f700177a083200,0x10e063528641a0c6,0x6e4c1a0dc2b5e864,0xd03031a1420a11bd,0xc04221b2005ff049,0x3202100601430320,0x4100ac082240d,0x682f706834420d0,0x6e45120002c25ce8,0x42a10c80060a102b,0x21489508d50508d,0x71389028341a0d05,0xde0d10834109e440,0x28042142a001612,0xe7082142a00210a0,0x5608150a19051051] := by decide +kernel
theorem a20 : Q 160 [0x997,0x83a92cc9c10de21b,0x4178c6c1b416b8f,0x882c373b041663e0,0xe20e20b071058223,0xc497883882c97882,0xc971bc7105e38c38,0x82f105e20b058ffe,0x20bc417882c16c5e,0x240018b8000a0282,0x1a04324914800029,0x49001010000480d0,0xc5c0002821a21b2,0x4520461e0008420d,0x62e0d06884426d2,0xc1b9144802118284,0x3200182840ac4212,0x508d71842846b0b1,0x7e271205a0000187,0xa480004385282a01,0xa0644864d0318c20,0x63410dee02800187,0x8028372742a68005,0x182141a008424850,0x68182a41a08a10a1,0x9158bf3b9d482482,0x15290582010c004,0x6819600c6000a400,0x80090018bfc0002] := by decide +kernel
theorem a21 : Q 168 [0x8019,0xf810d10d902cc960,0x2000b000c41600,0x1424b100ac42592,0xc520d06834520d06,0x83704d2200a460a9,0x68001610a5520d0,0x30a5520d04231815,0xe4723b1d86141981,0x430b960a0086c46e,0xb69166b33270363b,0x6054d9b9e48b13a3,0x3940501854b622fd,0x8ace6c3459822480,0xc0810f8208208069,0xc74866f249814419,0xa8069d01c4cbd0c0,0x8040041217408266,0xf166b30b306425ea,0xb359993a00acc2ce,0x9c7459c11c598223,0x59cd42ce9d0059ac,0xc83d2cccde2e3c00,0x98f820159903862f] := by decide +kernel
theorem a22 : Q 176 [0x6,0x70332110c30aa60,0x86c4beb6b76db0d4,0x82a4d248b23a3235,0x2a6286a501811b12,0xbe54eda6d86d2665,0x6686a4605491611e,0x8c8d4a8b31b127ad,0x94629068a41a2906,0x8341bad4e8a40029,0x1a90a906802986b6,0x30548340c1520d04,0x231815e773a05200,0xa460a90052052026,0x1040054bb5b00655,0x34d042185c05000,0xb80a8900d00014a0,0x80006415340c1041,0xd6e1200019f8000,0xa02821b043406e79,0x22906000a5250328,0xa4520d148c15200,0xa41a0da5360cfc20,0x8018529d068341b9,0x94e834d59843123e] := by decide +kernel
theorem a23 : Q 184 [0x5214904904,0x34436032006ce040,0x21004080002406,0x806be00014821a21,0xa21b019166140cac,0xc1b38341af8341a0,0x160166cec1b8c6c1,0x580016310816056,0x2f10816056042b,0x146300bc416118c0,0xac166af882f105c9,0xac9359248c89240d,0xc564d54d62b198ac,0x564424914916bec2,0xe0924d649056ac88,0x4922b20ac566ae24,0x82b82b922926b20a,0xc08cc42b24d3e092,0x491990d9056683a4,0x82b90570d0649056,0x2b35791586892415,0xc34190571906022b,0x44d1e1a1b0d86e17,0xa86f50dea48a1b15,0x8acd3c561b159a39,0x8c56330d86c361b2,0x4373b0d86c90dcec,0x62b198a41a00a46,0xa900d0680210820,0x29068341bad4e834,0xd03040d0420ce11e] := by decide +kernel
theorem a24 : Q 192 [0x801bf,0x886806ef0436401c,0x3d664b0001008462,0x286015800b03110,0xac96201592c231c,0x2592e6b21b7c9aab,0x43935663319c6360,0xc9359358ce3202e4,0x5c15c98c9acd756,0x2fc4173105cd4620,0xb4a24a44ca0920a9,0xc249945421444324,0xa0d06800528200,0x2e02a242a0d068,0xd41bb544854d0304,0x30428dee00506834,0x29c10005005c05,0x448541a3d068376a,0x890a9a06482086f7,0x28068005382028,0xb85282a2a0c00,0x68c890a9a0648208,0xbbdc000a0000868,0x10d900c141aa1200,0x1af80029006e710,0xd9245200288341aa] := by decide +kernel
theorem a25 : Q 200 [0x2110d1003,0xb7821b200ee20800,0x4231014303200800,0x80560880568231c0,0x418ac86c562b21b2,0x2aae09a922b22b0d,0xd249ac8ab30b8688,0x8c91586e9198c833,0x3b0d021108c442a5,0xc838f06884da583,0x41a21c636082c326,0x836700621423132f,0x842b1435c4a3f10,0x340397002cc960,0x2000286000b000,0x3afc4180564b1031,0x7884b25810838f06,0x83870b3094601af8,0xddd66026a50c83,0xa736760d06839f70,0xf70f59c6d66130c9,0xab332708183a59a0,0x6deb3287598841a0,0xe5c1a0d10e31b041,0x60084621421900b0,0x62142056043882f,0x11ac2c5eb1508d71,0x5e20b10400e3c43,0x443640f35c702102,0x2000b006202860,0x1598f88056213f94,0xc420d070e0d109b4,0xb06834438c6c1058,0x1885086402c01885,0x815e20b0a11ac2c,0x5eb1508d7105e20b] := by decide +kernel
theorem a26 : Q 208 [0x9249,0x2b3b6a40bab3ab2,0x48105acb20564564,0xa2b039d740a69ad,0x8a46080148341b4a,0x6c1c78410030401a,0xdcca741a699b843,0x153e02000480d00e,0x1c0067e000052141,0xd10d10d10d80c8b,0x3082cc20b3108341,0x9f834426d2c1a0d1,0xe31b04160084621,0x421900b006214205,0x7882c2846b0b17ac,0x54235c417882c0a4,0x520dc15200a41a0d,0xa5360e1c208014e1,0x4a741a0d06e653a0,0xd356610c53fb6980,0xda4ccacc21b61a90,0x5491677464615459,0x8d8a5f2170148a46,0x14a740a40a460a90,0xd1483b70852a900,0x640d341086770100,0x1dbc06c0680820,0x1485043608680e,0x1f01916612502ab3] := by decide +kernel
theorem a27 : Q 216 [0x369b0da4cca,0xcd0d4e0548b08d65,0x98d8adf651809249,0x924eacc21480b1,0x2384b00566b08c25,0x9a40400012034039,0x7000068520068868,0x14c0640a2cd40b30,0x28341a05077e0d02,0x9ac306eb53a00146,0x850a8021092142a,0x608502b04214322,0xb17e773a00077e00,0xc020200200288141,0x229005b6d865b6d6,0xacd0cb61a9c0dab1,0x4159dc0b2352b2c,0xc659ec55fb64ea49,0x123a056753aa9752,0x5d59d58546ba9b4,0x8105acb0a8d75360,0xac8ad4a35d4d828a,0xd482cbac5e000103,0x405891d249249274,0x969600e5914112d2] := by decide +kernel
theorem a28 : Q 224 [0x10000ddc00a0,0x868868920c0014a4,0xa065090033f00000,0x52149043608680e1,0xf01900212502a081,0x48341a0520208014,0x818529d068341a0d,0x6e65120d3452304,0x108611e92490dbe,0x4924664935924662,0x912922a001000000,0x210a086c80373886,0x886cc640050b3000,0x8820b3148029149e,0xb9e78c1002914834,0x5230548030a53a0d,0x6870fcca741a692,0xc218aff010000480,0xd00e9c0148500360,0x322cd40cacc00200,0x1e3810070f00608,0xa006c59c8b30b3] := by decide +kernel
theorem a29 : Q 232 [0x5000000048060,0x80182835400b80a8,0x900d00014a080006,0x415340c10d50435b,0x800050210003df00,0x6400075e20000a00,0xc828605409840c6e,0x224240003a700290,0x3e79229001441a0,0xd5000000e7c00280,0x28032502a005003e,0x7006506084800072,0xe0001410d1003df9,0x2290014680251001,0x4000076e00120c00,0x14a4a065480006fe,0x2086c10d01b9e48a,0x40041800294940ca] := by decide +kernel
theorem a30 : Q 240 [0x24000,0xf5c0000a02821a,0x1a21a0373c91480,0x6080192835400a0d,0x68005229e7a0800,0x2802e02a242a0d0d,0xce0d06ed51215340,0xc903f7410c5af803,0xef801a003c7000b0,0x1a03738000a52502,0xa005043609149820,0x2d801a003bf0a000,0x580d02100014a4a0,0x149048a40100140,0xd900ca0d5000,0x401f78800c1000d,0x9260b0381990882d,0x821b167ed68001a0,0x2800000902806502] := by decide +kernel
theorem a31 : Q 248 [0xd901d2d0cdd,0x176b3df2f3605e53,0x47fe90bd71d171ce,0x7bb17cdbb3ec83f8,0x15b6d901f038159d,0xc0dbb680997828b0,0x509d467b0546080f,0x82a341fdb125838e,0x407d8e3b1c41c714,0x17071c4e20db8e30,0x9664e534592cf64b,0xe592ca64b0172594,0xd20564ea40acb3a8,0xffd6756073a0ed6a,0x7dab8eece8b81f3,0xddaecf6bb3a03e3f,0xf25e25a24b2592c1,0x25838960da4b25c3,0x1f79acd16b33dacf,0x96b329acc01d6653,0x9245249249159109,0x18b84583d8e5829,0x8d5a498028341a00,0x14a08002802e02a2,0x42a0d108341bb544,0x854d032415410dee] := by decide +kernel
theorem a32 : Q 256 [0x308d2142a0000,0x5282142a00182142,0xa064a11aa0850ce8,0x7129241244ac4158,0x95924b24a258258e,0x282f044966e7cfbc,0x87f8f64b45e05fc5,0x34924b1589485252,0xc0a20b40fca1c92c,0x41c4acb636e44e50,0xec7638924140e070,0x24b04144a07120e0,0x41c4160e20e04106,0x20820820c910df1,0xc0804020c0403482,0x1c509d007020125,0x800820828820aa41,0x58bf4d907e22d0d,0xed67be5e6c11ca7b,0x6c4bc0e051d89450,0xbf028e051c0e0702,0x882d03f0381c0e05,0x125824b041641451] := by decide +kernel
theorem a33 : Q 264 [0x90064850c80,0xa018cc688f8284,0x2a0c600c90a15035,0xa10a3531a0850ce1,0x70af2cb2db644ad8,0x9c313b1c0eca640e,0xdb6d24c0ad19186d,0xa61a9c3143539019,0x2303b23b2a76464,0x92410083f08b089e,0x2d60f63369d9d249,0x2056452251481456,0x4564524082d648e4,0xac8d05107039145,0x249205646e41b481,0xf564698f7baa4082,0xd646fb93c8158368,0xd041c0ea51b24924,0xb603a48cc81b8086,0xe4903701c606d94d,0xc04106d80b7998d7,0xbcc67b31a2398f56,0xb9df4920564ee95,0x1a9032a974ab4a8d,0x54a8d54140306d0,0x4360b8d711af788c,0xf60b2988c1bc47cb] := by decide +kernel
theorem a34 : Q 272 [0xa01a00035a8,0x2a68005182141a00,0x842485068182a41a,0x842867539d91492,0x22bc9248837387d8,0x46707b0db08b4939,0x2003100000530001,0x17c010010404054c,0x2b04192480c9249,0x2481b80e93036708,0xb08be0f614623fc1,0xf9c92484b9249248,0x8af206e03a620d7c,0x22c1ec72c14c72c9,0x6931480003403704,0xd2a6900523054834,0x10841520d030548,0x3410850ce773a924,0x902b2a73a8d48175,0x6756751a9020b596,0xa51a0ac8dcea3410,0x4d05d059d4d29241,0x244a076492512a92] := by decide +kernel
theorem a35 : Q 280 [0x4893f2,0x3324903724894e0e,0x407071e1160f6396,0x3560a613e9349f04,0x10612de68b3df2f5,0x653097497926d8ff,0xd23d71d167be5eac,0xa69392484b924924,0x81b92448707620e1,0xc22c1ec72c6ac14c,0x96930412583882c1,0xc41c41b710582cac,0xc1c4160e20b3ae20,0xb0de20b07125e20b,0x7109822bc4178e2,0xbc7505c2f1c4178,0x98f1d7186192484b,0x92492332488ee0e9,0x8e20dfc22c23f83d,0x8d582992d2724920,0x6c19249206e40710,0x41bb84583d8e58d5,0x82992d2724477924,0x34192481b90378c9,0x24564770211bc387,0x8458518518d5e293] := by decide +kernel
theorem a36 : Q 288 [0x492425c9249,0x2481b92447707621,0xc3c22c1ec72c6ac1,0x4c96939240649240,0xdc9037203884cf08,0xb07b15ce2f1c14c9,0x693108099e0426d2,0xc084d18c6c10c9a0,0x84621421900b002,0x37e2142057882c28,0x46b0b17ac46b0e20,0xbc4160820c0527c1,0x703016410410419,0x8a2f179a8cf78eaf,0x151e217f8a5f8293,0xe4b0496083012592,0xc9698e4b0602c92c,0x964b85345accf6b3,0xd9acf56b329acc2d,0xd6696e0a5f824b4b,0x707105838820bc41,0xb417882e3692e0e2,0xb0710710582ce20,0xb07125e20e20b045,0x7882f1c4178ea0b6,0x2fc7105e263c75c4,0x160b92425c924924,0x81b9244af0762171,0xc2f783d8e58d5829,0x92d260824b071058,0x3883882e36083682,0xd23c1c4160e20b07,0x18416710583892f1,0x5838c24b15e20b0,0x5a07e38c38ea0b85,0xe38e30e20bc4160b] := by decide +kernel
theorem a37 : Q 296 [0x12490360c,0x924930076e0f6116,0x313c6ac14c14981a,0x9a143c084010e2f3,0x543481088462355,0x80c22f80310a102,0xbc509c2846b0b17a,0xc54235c417882e46,0x6492491990192491,0x90507c22c28783d8,0xe58d5829867a4e49,0x97249249141c1d2,0x1b883a708b07b1cb,0x531cb25a4e49212,0xe492490d92450798,0xe38839f08b09fe0f,0x63963564ba2f9249,0x97249246603a498,0x8c438784584f707b,0x1ab05325a4e33249,0x226bcc531c1894f2,0x4890f319244ef653,0x731c622bcc66282f,0xebdc3ca68b4e74d,0xf519ef57ab0c749c,0x9212e49249240dc9,0x226b83a620e5c22c,0x1ec72c14c14c9693] := by decide +kernel
theorem a38 : Q 304 [0x249,0x240acea54ba902ea,0xc8d48105acb23415,0x915a940a2b039d75,0x28902a2111b917ad,0x78f7b660e6f06fe5,0x274924a4e8159539,0xdb5205d59339dd52,0x416b2d4a3415967,0x51a0ace82ce75d02,0x8000035a82a68005,0x192141a008424850,0x681910a9068210a1,0x9d4e752582895492,0x9144927497044967,0x603b054acec42b50,0x92490972491590d,0x92412490d884c438,0x784586d851f07b1a,0xb25a4e492292481b,0x9248828b84589d70,0x7b15ce2f1d24c0a0,0xa680a2e00a68d6a,0xa9a001460850680,0xe8842085068a060a,0x9068215219173b9d] := by decide +kernel
theorem a39 : Q 312 [0x49248159,0xdb552aa40bab3ab2,0x48105acb20564564,0xa2b0293a9249f0a,0x988dc8bd6bc7bdcb,0xd5e6f07fe5374925,0x37412c93a944924b,0x88a02b259d88d512,0x496092752112491e,0x221014b2286a6235,0xbc44a49212e4924,0x9206e4911dc1d883,0x3f08b07b1cb1ab05,0x325a4d24912d2882,0x88dc8bd6bc7bdb35,0x9e6f077e52f4ea49,0x297a05654bb9db52,0xcb3a8d48105acb52,0x8d05659d4682b3a0,0xb39d75249205676d,0x4a9752ceac2a3520,0x416b2c2a3415915a,0x946828ac282ce75d] := by decide +kernel
theorem a40 : Q 320 [0x4924966,0xb04b24928924e92c,0x44b3b01d82a56762,0x3544927529ba59a9,0x7acb28d24ea4a7eb,0x34b75964b3593bad,0x46acd67940fbbad4,0x6acd659e2474980c,0x80001ad4a90a8028,0x1464ca1610042124,0x28340c89e1520d04,0x21433a9cea49225a,0x4965efd6bc7bda4e,0xb3cde167ccbe9258,0x21074924a2493a4b,0x1121a900e591411a,0x4b112492c10a7a49,0x211249d258890d4c,0x72c8a08c64b1124,0x924814a975205d59,0xd5924082d65902b2,0x2b2051581cebad3e,0x9258249242248962,0x2964524b524b112] := by decide +kernel
theorem a41 : Q 328 [0x49,0x248159db56a552ea,0x40bab3ab0a8d4810,0x5acb0a8d056456a5,0x1a0a2b0a0b39d752,0x493a8159539d46a4,0xbab3ab3a8d48105,0xacb528d05646e751,0xa0ace82cea694924,0x8159539d46a40bab,0x2cea3520416b2d4a,0x341596751a0a373a,0xb38516492292492,0x4564910077e1160a,0x60f6396356926922,0x5aa7a4928b10a988,0xdd6bc8bc7bda2e4b,0xcde177ca7e00000a,0x4960048b56b4a8e8,0xf6b96b3cda81fdb6,0x596cb3cb2d967703,0x6a5b2cee06d4b359,0x67b157a4e82eac9d,0xd6a3524a6e815952,0xeeb51a90297eb2c8,0xd05659d40ac0e75d] := by decide +kernel
theorem a42 : Q 336 [0x24924,0xacedab52a975205,0xd59d58546a4082d6,0x5854682b22b528d0,0x51585059ceba9249,0x57d02b3ab52a9481,0x75675338546b2902,0xb596151aea6c159,0x15a946828ad482cb,0xac5e0526b0c034d1,0x48c2954ba05201b4,0xa6c2878410030a53,0xa0d03329520d4370,0x8655fd249212e492,0x4924903721b24477,0x76301eb84583d8e,0x58d582992d270d90,0xd3645574a9e24361,0xb0d86c5243543606,0xe277a945388a4f3e,0x945d27ba79653298,0xbfd17c92425c9249,0x223bc9240dccb107,0x8e1160a60f639635,0x64b49c9263244779,0x21b2491480870f16,0xb08b1ab07b1abc52,0x6925951c0429e924,0x8449274962243530,0x125ac8a08c64b112] := by decide +kernel
theorem a43 : Q 344 [0x20004b8000047,0xf100020c20d4014a,0x414302a225245248,0x8ef248ac91088373,0x87d857f07b0b9e11,0x69272452481b9248,0x1b482bb87d83d89d,0x715de11692700f40,0xaee21ba400008de,0x2010803008581500,0x9c205708044a49a4,0x911de492486c4244,0x1c3c3ec2b783d845,0x8d5e49a496596492,0x596816896dadd847,0xb211acb6f56cb3c0,0xe59dc0cc960665b6,0xdb49212e49159249,0x24c440dce27dc2b3,0x8a170b9e0a64b6af] := by decide +kernel
theorem a44 : Q 352 [0xc200027388000b3,0xe00c809840db1120,0xb1e00db34850c,0x80000a3eace9be82,0x842a119c0182142a,0x643f0851aacba08,0x50ce2713245244d7,0x90440f7c3ec2c783,0xd829845a49880009,0x9e000aee02821a21,0xa248300008d28194,0x5a0d0000a2e8200,0x10e04a942a0d006,0x15a0c9a06081a821,0xbdc4b25a63a4125b,0x67ded9e3de5cf59a,0x2f0cbebef492cd66,0x96e9256e2b4492be,0xf0b4d960708f0463,0xd16a9491492257c9,0x22b244220b8e1f61,0x61c1ec2e78727493] := by decide +kernel
theorem a45 : Q 360 [0x24,0xad496bd03b2c9249,0x653fcb4413ba2522,0x92440fbc1ec14c51,0xb85cf08b49348468,0x1d96492481d96895,0xb4495a81d6e44e4,0x52496cee59240ec9,0xdc95cb2cb2cb5b6c,0x91492283c9103e70,0xfb0b4e0f61b61169,0x2600c10b000027f8,0x800085802d380328,0x5784022400c2000,0x27b8800106106a00,0x56f4a05444a48a49,0x13be49108837387d,0x859f07b05308b493] := by decide +kernel
theorem a46 : R 368 3 (p [0x48a49155e49105b,0x70fb07b13ae0a611,0x69269654f5944828,0x95133ef1ef6cf14c,0x145e1cfcb5e95a95,0xa96ca8f964903adc,0x89c8a481d6e44a31,0xfb96596581defb23]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (A (s a24) (s a25))) (A (s a26) (A (s a27) (s a28)))) (A (A (s a29) (A (s a30) (s a31))) (A (s a32) (A (s a33) (s a34))))) (A (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40)))) (A (A (s a41) (A (s a42) (s a43))) (A (s a44) (A (s a45) (s a46)))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk B p11u2d3 p11u2d4 371 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem a0 : Q 0 [0x124908d3a902b08,0xd4b846a545b4ea40,0x96d62da3716d1a9d,0x4ea4084d635a371c,0xd1a084d3b8b64303,0x382b16d1aec4f16c,0x56bf704468d78b60,0x9ac927d26524264a,0x3c928344919ca5b9,0x49448606746164ba,0xd126524262311c2c,0x95da32a3ccb3b465,0x4556135588e52576,0xbb49124a4b35bd4a,0xe403f40be9015d4a,0xaa6808eb00dc03f9,0x94ae492cd6613dea,0x57d5de452957a4b8,0x3d671b5984f7a8f2,0x95f5279146326479,0x6f50af32b367242b,0x158a331406331611,0x98aab058cc524662,0xaac5140605f16114,0x162923314670813e,0x101f8a480bc02e48,0xb08a0b4491980c98,0x4905a95129202ba4,0xb158b695c809e8b7,0x2b8d138c6c1a9e2d,0xa3ca54b6ebc8a254,0xb2a2dac090f32952,0xdbaf24b10716d2b9,0x658946bcce2ce48d,0x66b249023932931b,0x251719289203f94b,0x68d4c7773003a24a,0xec6893296e37534,0x5c65b4494636d174,0x6595f2bef47996c6,0x8aae368cb2cae560,0x82c12410406e0e20,0xe353051c6a60ab88,0x202f6b7b5fc1a9e3,0x5395c60938d4d1e4,0x156a683c51049c41,0xc6a71bb983884e37,0x8b20ab8838838d4c,0x121e3536b7ab8838,0x84f109e24e3ae2c8,0x4d078b35341e213c,0x4278eba809d111a2,0x1f4426884c768a6,0xc268805c01e43098,0xed1098ec869b09a2,0x132184c7773003a2,0x137588d36131184c,0x46131db5fe261311,0x84fb6139984e6733] := by decide +kernel
theorem a1 : Q 8 [0x249f499490,0x9928923394872928,0x90c13e8c2c941a24,0xca484c462385928c,0xa8f32ced19515584,0xd562394991c8c519,0x8a03198b4384662a,0x233149198b431450,0x1833c58454452466,0x28ce105fc22920b7,0x4b922c22a329309,0x233849454a894903,0x1d240ac434ae40bf,0x45b9476890427887,0x8468952ca96c5bcc,0xa5724bd076252b96,0x2da35e599059c92a,0xaa49295295124b5a,0x55ae50a489976213,0x8d81ff1ad1af252a,0x52a2dca3b25acf32,0x8d7915a545c68379,0x4b912582c87bbc6b,0x46168d72b23f2280,0x72b2f06c961bc91a,0xcd68944a49240ac4,0xa572154a89c8a271,0x28f29525079144a4,0x899762de35a54975,0xe4903b3295cb12b5,0xcb320b392555c8e2,0x76db1c090f7a090f,0x2a0e05be11e21e24,0x394778904868f395,0x21a0c12188da789d,0xb18de048613059ca,0x90dd60ec70243c5b,0x49ca8243c5bc6a7,0x8ea0e20b2434182c,0x90d06090c121e555,0x57fa23f414fe84d,0x121827d14d84d104,0xb96cb61304796c86,0x872da6c86a32d96,0xcb61303f96c86eb2,0xdc4c0defbf2196c2,0x65b21f6cb713098e,0xc26932184cb71389,0xa25128949240ac4a,0x572154a8b689940e,0xe89c8e21e4512a54,0x913b16c8606fc4a3,0x43c89481d994ae58,0x946bcb320b392555] := by decide +kernel
theorem a2 : Q 16 [0x24924829e9,0xd6b7ac147493c534,0x13f4e96fb6d6f2da,0xc5b46e2da3527516,0xd3ad6f073ac6b46e,0x39a35adeb16d1b8b,0x68d6b784d16f16c8,0x608746bb13c5bb7b,0x68d2dc4dade00f46,0xbc5b6b79add75d74,0x26ee84ddb425eea4,0xed29ba1272dbb6f6,0xdd4ddbdb75365b74,0x277376dedbb13b7b,0x6ec4c265b21823dd,0x89dbdb2dc4c263b2,0x6676f6c273375d75,0xd08fba1376d08bba,0x93b5d08796dd09f6,0xddb5c6ea6cb6e84c,0x1beedbdb75376bb1,0x30996c8608776276,0xf6cb6131d9333b42,0x6ea6d361070583fc,0x171bb982e360b8d8,0x3dc16938d94c160e,0xf073d4e377305c6c,0x1be0b99c6ee60b99,0xc6ee6138db5fe360,0x7f098ee377309a8e,0x3773b9801e372b8d,0xdce372bb9bdbe377,0x38ddce37738ddcd2,0x4908d3a903b08d4b,0x846a545b4ea4096d,0x62da3716d1a9d2df,0x6d3a9021358d68dc,0x7346e2dda0d746ba,0x9bc5bb7b68d7536b,0x32dfb8b68dc5b468,0x22305904460b2493,0xe932920b251e4941,0xa248ce52dca4a368,0x35d18592eb449949,0x5da8f3eaec464ae,0xd1951e659da32ced,0x155faab11ca4a0d0,0x7b6db638109e4412,0x1e74109e476c4878,0x121e2d8243ce8243,0xc5bdb18de04878b6,0xdb9d21f6c121e2d,0xe3b16c575824315c,0xf16f109e2de213c,0x426090f109e2d96e,0x26922494815bd4af,0xabbc807e833d2063,0xa9510d2d814f994a,0xe49038478469552a,0x24109e11ef51e52b,0xeaef08d18c991e5b,0xd42bcb320b392555] := by decide +kernel
theorem a3 : Q 24 [0x2,0x753a9d4e82134ee7,0x6d107a35d4de76de,0xda35d4da49275d05,0x675539d54a40bab3,0xa8dcea3520416b0a,0xd1b8c68d056f51b9,0xd46828a673a0b29d,0x4ea75d1da7516d3b,0x9db440e9575779db,0x7b69575ede924902,0xedb9d54e7552902e,0xacea573a9548105a,0xc2b54e31aa41d914,0x2bcea15828a673a0,0xb3addb60ffec7676,0xd0e783682ca79ddb,0x1b7036e741b73a0d,0xb9ddb18de06dce83,0x6e741b73b8e04279,0xd04879d06dc23c42,0x789c4278906dc427,0x9d743eee87bdd75d,0xf3877dd09bb6871,0xdd0af851dd0984bd,0xdb422eea6ed7426e,0x84c1eeedaeb75376,0xba131184c13eec4e,0xd1184c764a4ed09b,0xa15f49a753a9d4ea,0xeba74109a773b69,0x4d249205676d0e7e,0x7552e855d205d59d,0x54e75529020b59d5,0x4e75520ac8aa73aa,0x505142e741476db6,0xc703682c38f9dced,0xa1a7db1b7036e741,0xb73a0db9ddb18de0,0x6dce836e741b73b8,0xe04279d06dc2306d,0xc5bc4278906dc426,0xdb884f3aea4d3ae,0x86fd3a9d77b69d4e,0x96fb69d05d09f6d3,0xb9db436e9d4920d7,0xa0567552ea4f3b68,0x69d205d59d54e755,0x29020b59d54e7552,0xac8aa73aa505142,0xe7414690cfa8d474,0xa6e90cbbaca74a6c,0x31e18789b57e94da,0x217f99b57e97b7ba,0x15f29d2177a69a42,0xde167a51a5d0afd2,0x15709fd28849e974,0x21f4a34a20efa5da,0x5195104bd28805c5] := by decide +kernel
theorem a4 : Q 32 [0x924b097,0xc2084ae9252a44e4,0xb7b12ab7b12a9249,0x4826512ab1312072,0xc4842ac4842a8a48,0x2225129212fa4815,0x9142a95139144e25,0x1e52a4a0f2289491,0x32ecee35a572481d,0x894ae596256b9665,0x339214502b33302a,0xa8302b3330a81554,0x18540baa0c338565,0x615429205028004,0xae00c10a05108151,0x2054292330280058,0x52a50032428410a1,0xd846b6cb0224f59,0x6123edadd847b5b9,0x8d6dec4aedec4ae,0xdb5ab3c0c82659dd,0x32b81b6620e06d59,0xdc090d677036ac5b,0xc806f349959951a9,0x995d6dbbbc4ed849,0xfb1c0db9d04179dc,0x23d6e36cbbbc4836,0xa3ce54941828e276,0xc63781b4160b3950,0x76381b73a090f2a0,0xe06dc4e353da8388,0x2cda83059b5060da,0xdb9d753aca8d0aa,0xa0d3acccd2a9d550,0x69505dd50699ceb2,0x8354aa9bceda9d75,0x88e8549091d02b3a,0xa9cea754a9d05d85,0x88e85ce923342a40,0x82d676dc8159d54e,0x5bacea141017ace,0xe753aea4ea11ba05,0x676d0f7aa73aa974,0x2ee93a0bab3a8d75,0x379db5468d4ea750,0x53d3a084d3b9db42,0x2ea975279db4a6a9,0x7447e90210759d46,0xe751a0ac0af46e75,0x1a0809d339d05942,0x3749275d59ac1e70,0xff877d24f14d05bc,0x35e16749d414f4ea,0xcc26eb047d1b9468,0xd49d45b4e88bfb6b,0x307fac9346e29a35,0x66b029d1aea4f14e,0xd29a3566135988f0,0x89c8609f49375278,0xa7694d087cb62175,0x9807d24f14d66f6f] := by decide +kernel
theorem a5 : Q 40 [0x109aec61,0x510aabb0a88555d8,0x15541884d6eb02bd,0xb2eb0aa8650018c,0x840a060a1108861,0x124500325081081,0x512806eaffd12054,0x142104925852e104,0x287484681cb7b12a,0xb7b12a924a411207,0x2c0c78955ad89548,0x1cb10c2756b422da,0x8a482244a4902b5a,0xb147a775a9db44f,0xead40eb75a952687,0xad4794aa9525b3ba,0xd4aeb52a903b0a9d,0x3bad429fcb015d13,0xad4eefcca670a995,0x2dbbb44a4ad14b8a,0x3d240ac0b4eab65d,0xda24105eb75a8f29,0x526879144a9654b6,0x773295c9207621a5,0x72cb16d1af2cca67,0x24eba1d3594c0aaa,0xc3a6b298543aaba,0xc2a1d35bac0af3ac,0xbac2a9db442eb11c,0xa007450e27f0060,0x9d0e87616238175a,0x9d4e923302886101,0x2a5003240bf08202,0x78412492f5613784,0x1099d2492cd660ff,0x90449211e2a28569,0x6252a4a5484ee4bc,0x56942856942872c0,0x478a2777e0708e66,0x42318de846390449,0x9bd295295132f24,0xb5846a149132ec42,0x71b07be35ad7252a,0x52a1192f1d2a35e5,0x915a545c683794b9,0x12582d1dde35a30b,0x41b9597914039597,0x8368379286110eb2,0xb1a884d72b1a8843,0x72b1a884372b02c2,0x33c610dcac6aa194,0x26702102102c23,0x3c4284420016140a,0x20b077a02102112e,0x20a84224284901f8,0x44e3692c47448850] := by decide +kernel
theorem a6 : Q 48 [0x1467335eb8a,0x8384672b5f78aabb,0x466ab5f78a832467,0xc8a280c5be2c22da,0x2923314670bb08a4,0xba187245845b5d24,0x6629309233849845,0x19ccd78e2a0c0633,0x75afbc541da3355a,0xfbc5419233e45140,0x62d716116d149198,0xa3385d84525d0bf9,0x22c22dae92331498,0x4919c24c228cd46a,0x315060319bad7de2,0xa0e119cad7de2aac,0x919f228a031678b0,0x8b68a48cc519c2ec,0x2292e8bdc916116d,0x749198a4c248ce12,0x610032994c2a006a,0xaec2a006636d80de,0x1b2bb0aa01fa0c6,0x60501831801e11,0x801a01fa2b700301,0xd108740482de8019,0x3a80605108175a9d,0x4032466054100c20,0x2ef17380cc62df01,0xa0cc62d70188c59e,0x3f456edb318a1c4,0xfe63163899c4ae23,0x123859fd0198cc62,0x3f5c1fe833cc6c33,0x198c47efa2bf31c8,0xc4663f40be63f4c6,0x28cc5018cc584662,0xda3314514062b716,0x116d161761149742,0xbe48b08b6ba48cc5,0x261246709308a331,0x9f0c514062af1611,0x6d145198a03198b0,0x8cc5b46629233e61,0x761149742ae48b08,0xb6ba48cc52612467,0x930a48b694a8948,0x15846a152ca96c13,0xcca572481da54ae4,0xa544e477b6b83f32,0x8c2d2a4a0f2289cb,0x4a85796653392861] := by decide +kernel
theorem a7 : Q 56 [0x124fa,0x31f26524164a3c8e,0xe5b65251b439e892,0x8932920bb5125125,0x1951951951951949,0x198cc460b11a2130,0x5871c26884d109a2,0x2346360b09a21344,0x263b4426230988c2,0x6230988c26230988,0xc2623464723479e7,0x86493e8c5c994905,0x9288ec919cb6ca4a,0x3686dd1859283449,0x94905da8f24aed12,0x51951e659da32a2a,0xb95568ca48cc66bd,0x4bd44af503eade90,0xc62e95a925b06bf7,0xa807bd403481d6ef,0x518c961ef51e518d,0x2076f518c991ef51,0x91a31e5bd463dea3,0x1ef518f7a8c62c8c,0x51646298e462c323,0x151918ec51651611,0x434e88a48a631611,0x51918a4c8c584546,0x524c64c24c248cc6,0x60515560535ccc32,0x5d66619c2eaa30c,0xa149028140a0502e,0xf006085028843a21,0x2a2552e865d1205,0x10874420544aa5d1,0x87a240a064850821,0x4200319ded7ae2aa,0xe119cad78e2aaed1,0x9ced462aac919f22,0x8a031738b08b68a4,0x8cc519c2ec2292e8,0xc1c916116d749198,0xa4c248ce12610033,0x5dec2a0501a0c00c,0xd6eb01bc0365d615,0x403f40003318b7c0,0xa0066317f8140c10,0xc00c421d1087404,0x831e80840bad4ea0,0x19233028840bad4e,0xa01923302a080610] := by decide +kernel
theorem a8 : Q 64 [0x28a2aec,0x51998c5845118a4c,0x8c516062a0e12dc2,0x2925b10b92298e46,0xbbe18abb85962c2c,0x46ab15064c8f9845,0x11fa4c8cc7232612,0x64709263249f5c64,0xca482c9479250689,0x23394b72928da20f,0x46164bad12652417,0x6a3c92bb4495da32,0xa3ccb3b46545572a,0xad194941a0c927d2,0x6524164a3c928344,0x919cb6ca4a36881d,0x185928344994905d,0xa8f24aed1251951e,0x659da32ced155caa,0xb4652556abd817b6,0xc0821ff0487bd070,0x243deed8820b0487,0x8b68b8c1c4a2090c,0x263bc5bdb104121e,0x2da2e30716d1e412,0x184c778b60e04878,0xb60e04878b6090f1,0x6c1c090f16f7be8b,0xfc519ccd7ae2a0c0,0x6335df0c541c2339,0x5afbc555da3355f0,0xc5419233e4514062,0xff16116d149198a3,0x385d84525d0fb922,0xc22dae9233149849,0x19c24c28b6bd44fa,0x8b6bd06a6bdc4340,0x3f456e95aa556a5b,0x79f3295c92075bb,0xd4a92bbc8a52a241,0x5eb77a8f2952507,0x91463264796f50af,0x2cca6724030196c5,0x2e28f2d8cbc4de25,0xfa9893c3be43f487,0xe96cb75321b45c86,0x5b41b8c863b2d96c,0xb7532190cb6eb71f,0xc863b2d8c9ea65b,0x2196c865b2196c86,0x5bf456e93492257a,0x894815bd218c7d00,0xf7a807e8abd2b54a,0x8b696c1d7dea577a,0x95481d6ef518c95d,0xef51e518d4a89041,0x7addea3ca319323d,0xea3ca3192bbcb7a8,0x57bd42bcca670a99] := by decide +kernel
theorem a9 : Q 72 [0x927d1bf932920b25,0x1e49e4919f32db29,0x28da377449459648,0xdbf91b3ca482ed47,0x925165fb7be46be8,0xca8f32a32a2cb05c,0xef991f924fa35726,0x524164a3c93c9233,0xe65b65251b469e89,0x28b2c941f2bef949,0x5da8f24a233f577,0xcf0d1951e6544672,0xcef991fa32ec0bc2,0x3c0bd810468e0938,0x50703b6c41058243,0x98ef0a0e44109e2,0xde11e4718d820b04,0x861395e151618213,0xc5b45c78b6430702,0x43c28381c093a107,0x38824321b45f5ba,0xdd6eb70d1f5b8b37,0xf5a0da0b79820bce,0xdaba7db1b7036ea4,0x1c0db9ddb18de05d,0xd48381b73b8e0427,0xa907036e51e213d4,0xe381b7109836da33,0xf249f5a2e4ca482c,0x9479b19233e65b65,0x251b467e892893cc,0xa482ed479251f794,0x6547995197946544,0x17ca4925865e1042,0xc7495a90cdd0396f,0x62556f625524a558,0x45f209944aad6c48,0x1cb10c2756b422da,0x8a48224899520564,0x3f457e90a9d4a88,0x696c227cca572481,0xc23c234a5448213c,0x23c23463264796f5,0xaf2cc82ce48c663,0x2a0066317f8161,0x304632d8c9c0318,0x54014f88416c0484,0x3e8031aabb0a8318,0x15e642a8c7e8197a,0x8c60c62102e11af5,0x18c991831a08c610] := by decide +kernel
theorem a10 : Q 80 [0x1adb77789d,0xb115f6381b73a0db,0xadcedb847adc6d97,0x778906d479c4830a,0x2cbcada83db18de0,0x6d058381872b6a0f,0x1c0db9d047bf8117,0x2b6a0c1b71388e3f,0x22e3adac1706d06,0xd045b6b60b36a0dd,0x227baeba44721fba,0x1376d21bbafaf74a,0x6faf217ba13213bb,0x6907ddb546ea6c69,0xed5f09ba1320bbb6,0xbb6c0dd4d901dabe,0x131184c7aeedb5b1,0xe3c4c76f077098e1,0xc9b6b6136078ddd8,0x1e8944a2512881e9,0x2056251285254aad,0x52a27239db469f91,0x44a955aa544e473b,0x6901f2289c4a2334,0x81d895854a9283cb,0x12b0aa1246df9614,0x164941924fa3ff26,0x524164a3c93c9233,0xe65b65251b47ee89,0x32920bb51e494467,0xebaf91d7a32a3cca,0x88ce565f23674654,0x4660b55f2bef249f,0x47de4ca484c94792,0x792467cca3e79494,0x47be3d7449449e65,0x24262347d5df28ca,0x8f32a32f2884d109,0xf28a3cf2d87497a5,0xb1e7a257a5b1dfa2,0x52056f57a807ea95,0x5aa556a5b0f1f2c6,0x34afaeb52a24105e,0xb77a8f28952a2410,0x5eb77a8f289dea23,0x3cb7ab0a857edef2,0xc282cfabb249f477,0xe4ca482c94792792,0x467ccb6ca4a368ed,0xd1251659283e475f,0x2920bb51e4946547,0x995119cb3be46be8,0xca88cc16abe78649,0x3e8e9c99498d928f,0x24f248cf99473f28,0xe5c94471e3874494,0x49e65263613479f5,0x1f794654659df28c,0x6d18df28a3cf2c17] := by decide +kernel
theorem a11 : Q 88 [0x10b8e1e4c64a7872,0x603c1c39301e0e1c,0x9a23b27996d01c20,0x38493e8932f308cc,0xc7080e144c72b2cc,0x77b0180d16580e56,0x580e77280e56580e,0x768f28f28b6bd44f,0xa8b6bd06a6bdde90,0xc90ebd403f52b54a,0xad4b6223e58c695f,0x620e903addea270a,0x95f576a544820bd6,0xef51e5128c7ea8f2,0xdeac2a15fac17cb0,0xa0b3eaecb647f23b,0x96c92e46f22fd4c8,0xae43f21fa432078f,0xfcb65ba990da2e43,0x1f796d7fe432da0c,0x77ebef2d96ea6432,0x1923cb6e32da8df5,0xf532d90c74e5b219,0x6c6fe432d90ea635,0x7249f490e4ca482c,0x92467ccb6ca4a369,0xdd125127994905d,0xa8f24a3ef28ca8f3,0x2a32f28ca882f947,0x9e786922da52a252,0x56954aa1954b2a5,0xb04f2c734acaeb48,0x1da55854acaeb52a,0x2723bdb5c1f9144e,0x15119a56575e5a55,0x8546b9582f961416,0x6575a96ddda25256,0x91fc8ee92056b55a,0x9db55b2eed12082f,0x5bad47944e39a2cb,0x4adaeb52ca96cee5,0x8e695b5d6903b0f9,0xd6152b6baf2c39f5,0x8546bb582f961416,0x6d75a488de94a94a,0x8997925ad2a95432,0xa4899762138d905f,0x2c035acb2b52a52a,0x1192f1d2ac0346b9,0x60ef915a54472eb0,0xd06e560be44960b,0x47779152e01a2334,0x3948cf960192c37,0x2cad128949117d24,0xac4a250a4a95139,0x144e251e513a146c,0x695250692265d9dc,0xb42952506903b12b,0xa95250796256156,0xa4b05f2c282c9283] := by decide +kernel
theorem a12 : Q 96 [0x841a0d10827b834,0x4203a5801814d673,0xe2cdf04260084522,0x11885086400280c9,0xde291080c9ce1050,0x86404c520621420d,0x78c2132638a7110a,0x849607e213c42724,0x15eb359ac15ab158,0x1b91086b9ac86b8c,0xc561ae486b120ac5,0x6cb8aeabb82b15de,0xe6b0373542b95973,0x582b15dee2b249aa,0x82b8cc550afdbdc5,0x6450562436387931,0x937e1c980f070e4c,0x783872688ec9e4c,0x64d701933e101c24,0xc744997985566384,0x70a263959663bd8,0xc06880d972b2c07,0x3b94072b2c073b47,0x9479021068340108,0x1401504001081611,0x9810e10a94320d06,0x884374b029ac301b,0x6e0da9432683981,0x40c1050930310e30,0x9cd08716f6c0bc23,0xc0bd810497e0e048,0x7bd04b7852192df6,0xc41058243c882430,0x98ef16c1270a4381,0xe11e4718d820b048,0x6131de4716c878b6,0x435d3838121e0487,0x8b60938e64325383,0x8121e353049c6121,0xc0c12190da2fadd6,0xeb75b897fadc59bf,0xad06d05bcf5b9db5,0x74fb636e06dc0db9,0xd049d4db5bdb18de,0x7036e74127536d6,0xf1c084f036e25782,0xeea6dade213c0db8,0x84c177186d24f836,0xda33f14662b0c525,0xb8ac301e4e1e61a5,0x8ac344764f228a03,0x16116b688a48cc54,0x1ca2c22a22923315,0xd708a8cb2d8c06cb,0x26124670aad1e51e,0x525e96c79e8b6894,0x815bd5ea01faa552,0xa56a5b12bf2c634a,0xfaeb52a24105a277,0xa8f289481d6ef513,0x854afabbcb7ab0a8,0x57edef2c282cfabb] := by decide +kernel
theorem a13 : Q 104 [0x420d,0x685414bc1a2901a,0xffc0a6b0c421b958,0x372289004229108c,0x142190042032938a,0x400c24a10c8a4520,0x60a106b50925171a,0xd2c3c61854235858,0x1f89c4c3098ca3f0,0x80d970e4c070a24f,0x30aae972da038407,0x945d1265b1c2833,0x1c20385131ca3331,0xaec0603459603959,0x6039db2d82f280e5,0x1980d568f28f2902,0xd52a9492287e5962,0x1a1524a50516f08d,0x438942aa54aa9548,0x213c8a8694732dc4,0xd2052169cb2c4a84,0x121838904868954a,0xa5528a1ea944d2bf,0xf44820bd6a149673,0xa48940ac4a1712a9,0x494ab2c4a1712a94,0x81589473ceaa714a,0x12581e0da0db9d06,0xd00a0e0d00310814,0x13fc004f74101583,0x99cda60500001e07,0x35e8d41cce713029,0xac307307336260c6,0xdc6b528d4d10817,0x1cc864df028181cd,0xb4a08e6316f0003,0x10d800283c00d021,0xa264018c01400180,0x30080706a0000080,0x80d600c4d700239,0x889014dc9884420d,0x6834426d2c0b0b0,0xc00c1b846a500084,0x161277a0a10c8a8,0x3004205030508640,0xc00c0c100c06c42,0x5157fe9102a8491,0x98d6185a0a11ae97,0x4a0d00304ff06801,0x98f260d1080f9063,0x6e11a9400050210,0x1939d04031a89400,0x608060d62118068,0x933c00034a540397,0x901b4100c06f4ba5] := by decide +kernel
theorem a14 : Q 112 [0x141a0d028,0x1400294100281400,0x5c05448540a6b0c,0xa6b0c1a0d068376,0xa8b6153710c0a890,0x28169c10410c5bdb,0x15bf338378acf812,0xaf953c1c09385076,0xcd6f6b7b37c1c882,0x43c290e06084f139,0x9c4335b45dade2b6,0xb786c135e2da2e30,0x487ac2f0a435d3e2,0x59076399cc1c0e04,0x96b7c20b5bc12190,0xc74e08248243d847,0xa3326c56f92480ac,0xba7d19185d91c4bc,0x41d8144617028ad2,0xed81430b961962d8,0x1921b1d873fb2176,0x60be6706f159f339,0x9c892c57836084f1,0x28ae9c147585e476,0x7109c6ca7e0e070,0xa03051c4ec4bc41c,0xa3814716c12582c,0x1d280c1c0344660a,0x3a50702492c14497,0x1b0514472e0a20a2,0xa28b05f1c637a06,0xe42afc93181b066a,0x4b07170fe3036311,0x5678e391c0ec4144,0x622e20a20e20bc49,0x71bc4968620e20e2,0x316b7e38818e38e2,0xb174622e3884f1c6,0xa78e238fc7142e38,0xb05c12ab83a83a83,0xaacca9e08af10d82,0x13c59be0a2135d3e,0x2130dcac1a4275b2,0xa383884c1c41c426,0xd3884c121e20e21,0x38d94fc1c41c5d06,0x9c426088f1071071,0x9ace9c426b36bfe,0x30c3884f109e2130,0x98e1f109e21376b7,0x884c26c0f0110683,0x414dc0a00052f490,0x28140000781cd7a,0x35029ad860e66d2c,0x2a0d068371ad4a35,0x3442054732d947c0,0xa06399cd039a0862,0xde0686414dc1a053,0x5862101f20066e4c,0x1a0d06e11a940000,0x604203293a403403,0x1a8140a001820183,0x580180188400c55f,0xfa454a8072d8c06c,0x5a181806100c06c0,0x6c174100c06f4ba5] := by decide +kernel
theorem a15 : Q 120 [0x28b231459458452c,0xfa229229cc584519,0x9303e578e29cce70,0x8a43a1922a0d8708,0xa89ccb6732612614,0x57fe88a41a0d068a,0x69ad8a4d4d8a692c,0xf8341a0dd6a74522,0x9005230548345229,0x4c20a90688452,0xa976b60da53606a4,0x5548369898211cc1,0xaf3b9d1452cb8ac3,0x158658f16114b0e4,0x314914e62c228cc8,0x62c0c9e45419ce26,0x7389c34b15864395,0x96dc62a0d8708a43,0x3996ce64c24c2431,0xe790c0a6aec1a050,0x6814d61814d61834,0x1a0d06e11a940145,0xa504285454181,0x40a28cc003042854,0x4a05108a45ada440,0xa852466151576060,0x8e60d6821433a5d2,0x8140a6b0c1a0d028,0xa597068341a0dc0b,0x568145198028005c,0x54292330a814500,0x14a0850a8006140,0x18239835a0850ceb,0x75b20058f021a21b,0x4340f64c8000005,0x7f10094012802803,0x4a00005002018c20,0x35802948239c0c88,0x90a41a0d068a692c,0x38a4526a6c1a0dcf,0x34ba7148a40a4523,0x548345229029057,0xf082a41a02629d48,0x4caee29030a552ed,0x6d6611cc1af12bf2,0x8c5818ac316062b0,0xcc71301f30d2c561,0xa23b279145945845,0x2bba2293c8b43318,0xb08a88b2326462ae,0xe115131fb8331b2c,0x984991c30b479479] := by decide +kernel
theorem a16 : Q 128 [0x15c,0x22b2f386c56eb0d8,0xaef7331586e58456,0x6b35977cd66b6586,0xd062b35975ce708a,0xc562bbd8ad762b15,0xca2b15dec573b158,0xae5158ad562ba1ca,0xcbe4b9e2ba198cd6,0x2d2c5618a280c584,0x52e3a229228b0315,0x8603c9c31386962b,0xd11d92e31686c33,0x98b08a88a48abb84,0x54407280e564c24c,0x28b8d1148341a0d1,0x4d25c7149a9b1483,0x41a0dd53423148a4,0x148c1520d14d35b,0x148021082a41bad1,0x4aa5dad8369898a6,0x9c1520d042143384,0x7847b16ff33b5d81,0x4b5e0e049c283b6,0xc41a9e1486084f13,0x99c6bc4360ea086f,0x16c86e304861b95e,0x148703c4b20e0702,0x43c7307038127184,0x1c412190c7de0824,0x824321a8f611e8cc,0x9b16fe49202b2e9f,0x4d461764762083b0,0x28ad2ed90cb01962,0xde192181d87cfb21,0x765182084f4d6406,0x480cd74671c0b87c,0x19a8045041072381,0x51c082880450414,0x702892c1c5004507,0x3800703b100e208,0x2817402282090c10,0x4860823df0414282,0xa8f16df338d799c,0x5afcce26bc13059b,0xf9109ae9c109eaf3,0xd484eb7b6213c084,0xf0213d48213c5bdb,0x18de0702eea4265a,0x704278b78ed48a08,0x4f16f1d884f18410,0x9e2130426131eb82,0x130486ed6c10984d,0x4605146605358605,0x56060d028341a0d0,0x68372289028140a0,0x3198144205c88150,0xa48cc2a2a0c0a001,0x40a452d3e742142a,0x2aec0030428540c1,0x1cc1ad0428671389] := by decide +kernel
theorem a17 : Q 136 [0x5a18a,0xc314c2e280e18696,0x2a24f22a0d8628a0,0x316116b688a48cc5,0x418cd7df28b08a88,0xa48cc55d8cf8708a,0x8cb2d8c073b26124,0x670aac67c3479479,0x14834534d6c526a6,0xc52cccc1a2906834,0x3bad4e8a45200a46,0xa42a41a29148a61a,0xd8a552ed6c1b4a6c,0xa404c6a5d548369,0x898182a41a0a4730,0x23cee75225528949,0x277242aa92448289,0xc8a1712852606a95,0x4a9552084f2285a5,0xa4b0d205658868e,0x79625625424c0c12,0x1838b6090c030783,0x41a0c0e0420500be,0xe82005398073c0e6,0x8b635068399b1307,0x336260535860d06e,0x35a946a681820210,0x2e21839a2406ce65,0xe7410c5bc018c436,0x400c1f2410d10d93,0x200c600c0231c01b,0x400406b100c,0x2160358890341a0,0xc0e0d068944a6aec,0x1a0d06e11a940005,0x94009c6cbde82398,0x35802ca060a506b0,0x66319800b491cc,0xc4232211cc1ae5,0x2efa08e60d7a5d28,0x6310d9049043443,0x443443497880018c,0x63005c0231c01b,0x236000200008008,0xa0538808580d68,0x47380d78e20bfe0,0xd0683417dc1a0d06,0x8099b2b149b5bc59,0xbe084c0013002629,0xc4209835800271b2,0xf78028a5047306b1,0x4d38841306bc4239,0x835e21304a39bb5b,0x6b09975f109e213] := by decide +kernel
theorem a18 : Q 144 [0xa69ad,0x8a4d4d8a41a0d149,0xa9b14d268f068341,0xbad4e8a4522986b6,0x29d68a552ed6c1b4,0xa6c5205230548345,0x34833f842954ba53,0x68182a41b4c4c10,0x8e60d79dce8841a2,0x136962136960d0e0,0xd109b4b06814d618,0x161677e2cdf04260,0x84621421911b067,0xf14c2a36026a196c,0x619866602600a29c,0x42841af1098508d6,0x1607a77125424c0c,0x6a299df109e21384,0xcdf0d2ccce65f85e,0x60332be4de70b39c,0x793859df1b7982d,0x74e64f8406647863,0x70caa386671b2f7c,0x31b31fc6c27294ca,0xfea38d94fc072d8c,0x6c0f273b03e371b,0x96c60331bc6c82f1,0xb29a40b4aad5248c,0x5f85172492058291,0xc4a148703c1350a5,0x52a83695043791c4,0xb34347321d8d42aa,0x40ac4a39e40ac4a8,0x486627c8121838b7,0x8956a552a99462f4,0xaa552a082f5b9d65,0x685b59de92b502b,0x5a8e6928dad4bb8b,0x69d48159d54eb51c,0xf159d50e2da39836,0x836e2d9303d6bb35,0x716962b0c53138ac,0x301e4e1e61658ac3,0x44764f228a031611,0x6b688a48cc541ca2,0xc22a22923315d603,0x15101cb6301b2d18,0x4919c2ab47947902,0x8145918158b13068,0xac30296cc3e05108,0x150a4985c0a00a15,0x680053851501400,0x5c05448541a0d06,0x8376a890a9a06482,0x86f70b4b1586298,0x7c56180f270f30d2,0xc561a23b27914501,0x8b08b5b44524662a,0xe5161151149e457,0x5c22a32cb6301b2c,0x984919c2ab479479] := by decide +kernel
theorem a19 : Q 152 [0xa29028a6e7148a4,0x53ad02a149818141,0xa0d02836f8340b0b,0xf5a9d000a304285,0x40108410a1503042,0x8158210a191581f9,0xdceeb75badd6e36b,0xeb7166feb73b69af,0xf6c6dc0e06dd4836,0xe776c63781c0bba9,0x6dcee381c084f52,0xdb9478ec427a106,0xdc4260db690dc1b4,0x1b6d29a15528554a,0xa5520c285ceda6cf,0x4ea753a9d46c74e8,0x2134ee76d35fa40b,0xab3ab3aa948105ac,0xb3aa90564567528c,0x1456741473b9d74a,0x629068341a29068a,0x6935b8a4d4d8341b,0x9e6974e29a6b6291,0x82a41a0522914832,0x7841520d03054834,0x4c538262954bb5b,0x6d3132a3847306b,0xc42fc53108341a0d,0x6af06884da5814d,0x673884da5814d673,0xe2cdf042600a61c4,0x2843200840664714,0x884066a714a0a10c,0x8098a404c5388508,0x35e21310a849818d,0x61607e21310a8498,0x18d61607e213c427,0x4d6e94dd2c3a5374,0x9a7e94dc34b159cf,0x6bcdd5d3d34db4bb,0x5ba5374d30991e9b,0x6976b74a6c27484e,0x976b74c4c2709303,0x8581f6909ed29eb7,0x33b5cce34be6710d,0xeb4105e76d5d3836,0x82de785b574fb636,0xed4c20db9ddb18de,0x7520dba906dcee3,0x8109e0427a906dc5,0xbc76213d0836e213,0x6db483e0da0da4a,0x8c1b6d298a41a0d0,0x68a41a2935362935,0x360d06e66fa09802,0x9182a41a29a446c2,0xa9068182a41a051,0x4a7452a976b60da6,0x278847306bc13c13] := by decide +kernel
theorem a20 : Q 160 [0x19a1b2,0xcccd90daef5d616a,0xbd5995a70b2c86f5,0xd656ca0f564cef2c,0x22b67585b2bbd599,0x590dcec373b0db32,0x86f555b3439790dd,0xc07a8140a0d1626,0xd15862102e21815,0x1205005068340b08,0x14a080000b80a890,0xa8341a0d06ed5121,0x5340c10410c45fc0,0x5028a33028b03068,0xac3029ce06050486,0x542930302802834,0x1a2b0c1c7c016141,0xa2916b608151,0x215068340a6b0c52,0x6a6c1d75a15340a2,0x92af8413a054e814,0x122b820060d071f0,0x68019b930683400c,0xcdc9884da592da,0xff8c6c00031092c2,0x18d446c00006212,0x5840306b00384660,0x64b8d840301b01c,0xe1c00e100344b403,0x1b52801a01cb630,0x1b01cac971b25c6e,0x9a6b70d6e9b69adb,0xac47a5374b0e94dd,0x26b7a5370d2c57f7,0xdaf375c3f4a6d374,0xd3099be9b697694d,0x97fe92dbd2ed6e92,0xabc24c36913ed148,0xa4522914d35b06ef,0x6dfc6d746c70291,0x48a45230548340a4,0x5229a6b60cce1054,0x8340c2954bb5b068,0x981704d3a0da626,0xb308a6181f888f8a,0x74d35ba4d6f4a6cd,0x5e69fa4d2f4baa3a,0x69a4d1f4a6e94d9c,0x5ddee68732fd262f,0xa5da4bef496be92c,0xfbac47a53670f959,0xc1d9ce6ff799bdd7,0x4f4a6d3654f29794,0x3c9ee4bf21f8d1c4,0x20d068341bbc1a05,0x85878b37c1098021,0x2114e2142190042,0x332b8028a505086,0x4001314e21420d78,0x885424c0c6b884f1,0x246b0b03f109e213] := by decide +kernel
theorem a21 : Q 168 [0x1a01d5c0108,0x1e819000000cce20,0xa00403804a008,0x403b7819406b1840,0xc170052905ec0c88,0x90074f068340b080,0x68738f997d040181,0xc0840a73f818003c,0x255e8d41d9cd5d83,0x4426d2c1d7e3becc,0x70683708d4a35344,0x23159c204ff10839,0xb8a72f44a2da2183,0x93c333410c46fc0d,0x683ab8341a2101f,0x20d06e11a9400050,0x181080ccae82018d,0x44a0003040306b00,0x6031988464500d8,0xd82e000d29500e5,0xb180da0806037a5d,0x2800310d10d801d3,0xe086c10d02d93200,0x600c0201c1a8000,0x67f101ac0020358,0xc2035802948239c0,0xc8894801d1c43403,0x9fc10d821a0331e4,0xc80000063f100018,0x30080701ac09408,0x7080d63080d600a5,0x208e70322240d068,0x39b8341a0d003372,0x60d029ac31080f77,0x8c6c105800420335,0x38a454100c6a0005,0x8028a7108060d600,0x6310806037882c20,0x180d80d81e9dc654,0x396c60362cef105,0xe20ba6974a6e9397,0xd29ba7274a6c0793,0x87268dcc9ddd34d3,0x4d6c074a34babffa,0x5874d263a4174bab,0xffa626035ffd28d2,0xeaffe9a582c072b2,0xc073b47768eee332,0x1c9e40db30b9037a,0xcd7555cd645e8926,0xbac0dcd64d436637,0x1200e401c35cd633,0x2290370361b60bc0,0xdc52c81b81b52c0d,0xcd606d99d88400c4] := by decide +kernel
theorem a22 : Q 176 [0x155daaad0,0xd55576831586d956,0x58555686abad5419,0xad565589caaaabb5,0x5762b55956554577,0xb5576caad541cbca,0xa8365594062b2050,0x18cc0a2102e11815,0x121515060d068145,0x2cb8341a0d068370,0x2d5a15340a280052,0x820a8006082a2aec,0xc10410a35b80a05,0x1726050283c38b44,0x205c0b56814002e0,0x2a149198540a0002,0x9410a15000c82a2b,0xac0c15a182e82143,0x3add6814e7030288,0x40b88605448140a2,0x8341a0014a080307,0x8144205c5bf02a24,0x2a2a0c1a0d068376,0xaad0a9a060820862,0x3fe3bf9ddc584519,0x82c59193c8a2b0c5,0x3a78b08a68f058a4,0x8a79f3cbc229e3ed,0x1506c38452b7a20b,0x28393093082c8ee0,0xb000621b20078780,0x1b264000c0003005,0x30080706a000008,0x80d60239c03280,0xd6224000c436400e,0xff04344344344364,0xc80140c0231c1a80,0x4000101ac0c0,0x239c06b03008e701,0xac4480a28cc0a6b0,0xc1a0d028a7770683,0x41a0d06e05ab4420,0x5c88150a4c8c2a2a,0xc0a28005282142a,0x182142a2bac0c1,0x1cc1ad0428675bad] := by decide +kernel
theorem a23 : Q 184 [0x22da15,0x2b54aad4b637be59,0x215122c0d16d1cc1,0x850b8b6431e7a152,0x75b8b689c8a39a9,0x516c105eb716c86e,0x34732de58b6b2cb0,0x38b78b601e1c1a0d,0x75702102806ef41,0x1cc0a03898003,0xc0e6bd1a8341cc07,0x1307336260501c0c,0x1a0dc23528d4d030,0x39a2d8358840b886,0x8b60d673410c5bc0,0xd10c34b029b4b10c,0x3c83d3834426d2c1,0xa0060dc8a240b401,0x40161373a04a865b,0x18640a0500310884,0xa2d6d128950cb63,0xc8a83000c1420d6,0x60a11ac2c174142,0x35c4e241e9c0a050,0x28840b8860c68c65,0xb02d06884000dbe8,0x201b00087031a943,0x20c60d00306e15a2,0x4326818231831a08,0xc637bb605e11e05e,0xc0826d707024e141,0x21ef76c410583910,0x487854606090c263,0xbc5bc23c8e31b041,0x6084f16d17182430,0x9caf0a88cf16c860,0xe070243c7304878b,0x60e049d08243c6a6,0x90c864870486090,0xc86493e8f3c99490,0x5928f24f248cf996,0xd94946d367a24a2c,0xb2507cafbe524176,0xa3c9288cfd5df3c3,0x46547995119cb3be,0x582e8ca88cc16abe,0x7868b68542a245c9,0xa2da31830a177a43,0x1e7a56a955a96c6c,0x7cb2481d6ef51391,0x46352a24105eb77a,0x8f289463f72deacb,0x2c0ef77a493e9329,0x20b251e4772db292,0x8da6bf4494499490,0x5da8f24a3ea32a3c,0xca8ca8ca882d1e79] := by decide +kernel
theorem a24 : Q 192 [0x124,0x90d9149249248cc8,0x7cf924921b22b221,0x202978458b583d8e,0x58d58d5a49b2c9f3,0xd9d59d616c9228ad,0x9d616c92c8ac562b,0x67d15eb0bd4c7082,0xe17a949de76345a8,0xcf76329d8f56e349,0x8b4b158629f1c561,0x80f270f30d2c561a,0x23b279145018b08b,0x5b44524662a0e516,0x1151149198aeb845,0x46596c6036593092,0x3385568f28f20502,0x8b930296cf8e0510,0x81710c0a85240140,0xa0d000a504281400,0x5c05448541a2106,0x8376a890a9a06081,0x8d0437b80a0514b2,0xe053df9edc0a2102,0xe218151205028140,0xa2b0c002914e2e82,0x28000b80a890a83,0x4331c1a0ddaab42a,0x681820821892f803,0xcf8341a0ece04205,0xe1e82000073c0e,0x68b63507339c4c1a,0xdc6b528d4d03040,0x4205c4345b06b399,0x79d04316f03d7814,0x3cb834331c000e0,0xe82005028840b886,0xe68b60507300438,0x1cd4a1907339c4c1,0xcc1b8d68b619340c,0x43081cd04316f6c7,0x8fc6bdaec0826ff0,0x7024e141db620d4c,0x1c4304278b78d78d,0x7886c1d716c86e3c,0x5b218381c090f1cc,0x1c0e049c61071048,0x64324782090c86a3] := by decide +kernel
theorem a25 : Q 200 [0x25824b05,0x28092f4c0ec0c10a,0xbe536d9edb7a3298,0xdca784cb0cb63b0,0x14642ec0db81cb6d,0xb0281f05c3e0b51c,0x1763b7fe3de0e8c1,0x6a382dffdb203c15,0xa6db4c6ec7ffc0e0,0x5627028cc6e04fde,0x26920255705160a0,0x5c1b5a8cf60e6c10,0x1382a3407ecb3c49,0x731fff12c97303b1,0xb4964b3f38989709,0x66824bd2824bd292,0xc14612cd916654f2,0x9a2d676b599ed67c,0xb59e6d6601f5994d,0x24b1592a9258acb1,0x28feeb12b12b2c4d,0xa7df596589c51403,0xa2ba76a3a2d1763b,0x7fcf68e6d16a39ff,0xf1fdd6732cc46b35,0x9cc0e59accfae22c,0xe0381cb30518b336,0x42a3bcdade8b6b7d,0xadade7b6b7f2dadf,0x9b6b7803dade533f,0x7da7e7b417682ed3,0xef82f7769f5c460b,0xb417bb1182e360b4,0x417bb8d82c17bb05,0x82e1653f7994d16a,0x33ddcca773003dcc,0xa72491492487cf92,0x4564915919924424,0x921a0405370fb07b,0xdb0530baf08b493] := by decide +kernel
theorem a26 : Q 208 [0x436490d8,0x6c89d121b2436292,0x1b21b11824922546,0x94967e989fd36ba5,0xa5f4ccfc479b7527,0x24562b24922f4456,0x2b24921a24562b35,0x8cc662a8902c9229,0x22020aba715f62a0,0xfc53dfba31517ea4,0xc927d26526364a3c,0x9248cf99506f2a09,0xc94503e807449449,0x9498d84d1e7d47d4,0x654659da31b46368,0xf3c8a28a280f270c,0x22a23b24541b0c51,0x4062c22d6d114919,0x8a83945845445246,0x62aee1151965b180,0xe764c248ce155a2c,0xb4795828814a2552,0xc225505241315bf1,0xef7ef381f393f145,0xe02be29802000002,0x80704280020120dd,0x2e9d37fd3b1d37fd,0x68c1873a6a3a4b04,0x922592cfcf220524,0x92417e20e0855895,0x8489518acf9f78f7,0x9b78a6b345e023e2,0x9800002820000004,0x21400b1369f7d064,0x7214205d405409,0x28272574e4bedbfe,0x7b25a8e0b4592d47] := by decide +kernel
theorem a27 : Q 216 [0x249240ac,0x89dea352deadea35,0x20416b2d4a37dc98,0x291aa82814416426,0xf321af3c876b219e,0xc279b21823c87cb4,0x92481591391a903e,0xac8d15a4082d6591,0xbee4c1591aa82810,0x7677d4d84de64345,0x90ed6433d84f3643,0x42b90f96924902b2,0x277a8d481f564902,0xb596a51bea6c159,0x2814416426f321a,0x2c876b219ec279b2,0x1821c87cb0412583,0x882c1c41c41b7105,0x82cacd67882c1c41,0x60e20b059c4160e2,0x4b0592c561bc4178,0xe20b05eef1d71c41,0x7898f11582d09f1b,0x7994d79ed7f3dc6f,0x571b29c6c0ff1be5,0xa49240ac85c4a552,0x489dbd11a11f2c4a,0x552241c95576f728,0x7128579614165168,0x7a2fb219ed129d4d,0xa0e881dd16da4924,0xac89dea357a9207,0xd5bd5bd46a40fa0b,0x423ac8148d54140a,0x208ac26eb721af3c,0x876b219ec279b218,0x1bc87cb34d34d34d,0x1586dda4d4d9a69a,0x2bc99aee4cd34d15,0xe4e1708f35d34566,0xfa6a22b2d3bcd7ee,0xbcf5fbdad7ee7b1d,0xe6fb6fbf924921b1,0x58cc07491986c660,0x3248ceb0b86cd609,0xd86c15c0602ec64,0x14642f38579f0dac,0xe67b87570eac2693] := by decide +kernel
theorem a28 : Q 224 [0x58,0x2896490884512aa0,0x98b7f8f79b79c0f9,0xc9e0af3f031f4d9c,0x100000146400012,0x21d2e9d3b1d3b1d2,0x8d68f439d351e492,0x2b1990c910926b15,0x91590562b427a915,0x8ac15c91082bd507,0x358cc55122191130,0x495e6737d9ccf673,0x43f9cd75e73683ca,0xc8f5091104104920,0x2848540ac9043259,0xef9c3f9a8f9d8f8,0xf60e8f351f351d24,0xb05a58924a235248,0x1582256f62341111,0xb2698b6f91790dfa,0xd78f60e6f02bf72d,0x258288d4924a2497,0xa4b111b103b052ad,0xec4692e62d7e5e7e,0xb5e3dee5acf37814,0xfb9610ce0000dc00,0xc11200c484480,0x35a10270c4e450be,0x8ae9da8f0e746d6a,0x33da39b45a8ea549,0x240ac89481f565bd,0x46a4082d65a946fa,0x9b0564a828144164,0x26f321a2c876b219,0xec279b21827c87cb] := by decide +kernel
theorem a29 : Q 232 [0x492486ace,0x492492415c889f92,0x492415c82b90d071,0x2e02fb8458b583d8,0xe58cd829acd268a7,0xda27c362bb457bb,0xd82ed158ac57bb1,0x582c562b15eec162,0xb158ae16630582f7,0x62b2f7bcca68b519,0xeee653b9bb7ee693,0x1451456180e1c9c2,0x2a23b24991affc51,0x4062c22a25d11491,0x98a83318b08a88a4,0x8cc55dc22a203959,0x6039d93092338556,0x8f28f30d92486c8a,0xa11886c36486c521,0xb0d92330486c3633,0x154e8a64534a4b8f,0x4a2e9b5d2897a4f6,0x2e6c469392331992,0x3324074663324660,0x30105c660acd9018,0xa30030bce15e7c2,0xa339a8e1d5c25309,0xa4d249205654e751,0xa902eaceacea3520,0x416b2d4a341591bb,0xd468209a0a20b36b,0xced5e7db6b219ec2,0x79bb41af6a23c927,0xd26524164a248cd1,0xe4941ca5b94946d4,0x47a24a30325d7292,0xbb51f50623e495d,0xa32a32aed1e659da,0x3e88c672aad1198c,0xc927d26524264a3c,0x9248cf99510f2928,0xa1dd0be892893292,0x1311a3eaed1951e6,0x54654426884d1e79] := by decide +kernel
theorem a30 : Q 240 [0x21a5c26384070,0x80e144764c2aba5c,0xb680e101c28bf449,0x96c70a0cc7080e14,0x4c728ccc6bb0180d,0x101cacb01cee501c,0xa3301aad119a3c80,0x308000000e880080,0xd0320a98151118bd,0x22d5ad1ed72d66f2,0x4d14e2b0d8ac361b,0xd8cc553a298ac8a,0xc9244e8922b14923,0x300914d0545f8ace,0xf15162dad467b173,0x6ea4e48aab24662f,0x448ac562b2486892,0x48aa8ac15c663315,0x44816451414c4e2b,0xec53d8bcbf62ce2a,0x2fd49c915564917a,0x24562b1592435491,0x591551582b8038cc,0x55120591010530f8,0xafb14f62b6fd298a,0x8bf591f248aa9249,0x24920ae48ac8a030,0x783d86d87038d182,0x9845a49c92452492,0x444fc9249116f20a,0xe48848ac88181c3e,0xc1ec36c14c36c22d,0x24e4924064921b24,0x924905721a0e9114,0xf249a02ff8458457,0x8b583d8cd85183f3] := by decide +kernel
theorem a31 : Q 248 [0x1198c,0xc15c64105c664923,0x2ac80e9233019037,0x2406036c00c3ab85,0x9cf0a2cc67b87570,0x94c16938cc6624fe,0x3319d617190417ad,0x8cc8937919d61723,0x3a820bd24660325b,0x244638301b600614,0x97c2cef8516a33dc,0x3ab84a60b4982927,0x49691f071058388,0x20b06d05a3dc1c41,0x60e20e20b059c416,0xe24bc41c41608af,0x105e3882c17bbc75,0xc7105e263c758dbc,0xca68b519ee37ab8d,0x94e360f78da45f33,0x99c521f9906dd617,0x99075d6ed8e06dc0,0xe06d05a3bf036e06,0xdc0db81c41b7036d,0xa7df041041690705,0xae9ca68b519ec17a,0xb0594c169392488f,0xf8cc15c911ee8ef8,0xc8ae1705716720ae,0x482b59c82b15eee3,0x3057056b305c15ac,0xcfaf02ccc9ef339a,0x2ce67b39f2ce7ab3,0x994c1ce93659473b,0x3ac2d9d5905da2b6,0x416c8af76c8ac560,0xb1582f77a98c1664,0x779d8d16a33dd8f5,0x76329dcd260824b0,0x7105838838836e20,0xb0595983882c1059,0xd710583892f10583,0x882c115e20bc7105,0x82f778eb8e20bc4c,0x78eb1b79b37d16a3,0x737c6f571b51c6c1,0xbf1b46fc911af198,0x8cf90572446392f1,0x82b8cc15c82b84b9,0x57ac2e324b05c15,0xc158af7720ac564b,0x5c25c6e025c6cc7,0xef339af3ce6a339a,0x8ce7ab3994dafe93] := by decide +kernel
theorem a32 : Q 256 [0x486c36486c,0x89d121b0d8a1b0d9,0xd8a4361b12ff043,0x64434a4d1f49ee94,0x5d32c7a645e53cdb,0xa93924924898f59c,0x924912ff20ae4664,0x12490d920ae48ac8,0x9970712c0068708b,0xdb07b1cb1ab0535,0x9a4e2b0d8aaabb86,0xc361b156537154e8,0xa62b22aac898f915,0x6627449158a494c6,0x609229a0a987159d,0xe2a2c56da8cf62ea,0xdd49c6633244bfc8,0x2b92520e8cc660af,0x585c64105c15c15c,0x82b80c82b91598c0,0x447002299fde6735,0x19cd79e73519cf56,0x7329d4d27196625b,0xe46648c82927d233,0x1980c6623fe3319d,0x617199ac64105eb6,0x229e480c04fdf003,0x99be145c2977519,0xee1d5c2a3083fce2,0x5be465989479224d,0xc9691fc646623fe3,0x311cf0972227e488,0xcf25c46259c57bb8,0xcc15c4afa55d29e4,0xb0592d1259f9e025,0x999ccbe5345a8cf7,0xcbe5eaf56532983f,0xd27198cc67585c66,0x6b190417199232cc,0x66480e9233019037,0x2406036c00c2a385,0xe70a2cc6e6f87570,0x94c16936594a3b3a,0xb30b05da2b67585b,0x20b6457bb64562b0,0x58af5d6160bdd82c,0xc60b32bbcec68b51,0x9eec653b194ee693] := by decide +kernel
theorem a33 : Q 264 [0x8ac,0x362aaaee1b0d86a7,0x62b1592491535091,0x4923304914d05d58,0xace715162dacc67b,0x1756ea4d3a9249d7,0x40a54ba9659d46a4,0x82d65a94682b2de,0xa34140a299b5e76a,0x2edb5a8cf613cdda,0x12fb539e15068541,0xa0d06e642a000060,0xa9740548035a10c1,0x123121d4e3baba77,0x516edad467b4736e,0xa4d2582c9b789252,0x2493a4b8224a2341,0xd82a56f62549731a,0x5f22f5af1ef72d67,0x9bc11fc99f00d00d,0x68c00000c15200d,0x48035a10c1123121,0xd4dfbaba77516eda,0xdbff1ef4662eeb7f,0xd24926dd02b2a520,0x5d59329020b596a5,0x1a0acb7a8d05028a,0x66d79da8bb6d6a33,0xd84f376845ed4d7c,0x561b1586c361b198,0xaa74531592492274,0x4915884919804889,0x9a0a9a71574e2a2c,0x5b5a8cf62e6dd49b,0xaebaea67dd09bb6b,0xadffb4a6ea8cb6e8,0x4fb6edaea6e676f6,0xec65b74268df76d7,0x6276f6dd4d84cb64,0x342bbb6f6cb71309,0x936f6c2733b6b75b] := by decide +kernel
theorem a34 : Q 272 [0x249,0x249127dc4869a9b8,0x6c524361b0d35371,0x1ff0491482b8aaf4,0x527ff949ade945d3,0x6ba4f74f2f579b0a,0x7a4d2493ee8249d4,0xa2491ee2280ac96f,0x62356733cf22f5af,0x1ef72f579bc147c9,0xef92490434436400,0x202900008ef18044,0x83fba4f3a5d3a45a,0xb5a3dae5eaf36927,0x2492459c92492466,0x4473c913bf24921b,0x2415c8ac82b91507,0x12e12e03578458b5,0x83d8e58d58d5acd2,0x71586c5555dc361b,0xd4ec5649248ac42,0x45248cc124534166,0x1e2b39c5458b6b31,0x9ec5d5ba938ac362,0xaaaee1b0d86c5594,0xdc553b158ac9248a,0x9b10922b14923304,0x914d05d58ace7151,0x62dacc67b1756ea4,0xd9653beceb0b6756,0x41768ad9d616c82d,0x915eed9158ac162b,0x5eef53182cd4ef3,0xb1a2d467bb1eaec6,0x53b9a4e1b24869b2,0x24eb890d86c35490,0xd86c34d4dc473c12,0x4354360ae2abd149,0x2e5269fa5174dae9,0x3dd3cbd5e6c26e93] := by decide +kernel
theorem a35 : Q 280 [0x4,0x8ac362b249227448,0xac5620ac561b0d86,0xc662a9d14c919804,0x890cf3415c3e2a2c,0x55178b6b51b9bc5c,0xdbbf312400d90001,0xa71032089,0x18a50fa5d3a5e7ab,0x5a3dae592f369272,0x4921b0d86c8944e2,0x4361b0d86c46c90d,0x86c34dc9c487c124,0x40d82b8aaf4524b9,0x4ae9e95e7d36ba4f,0x74f2f579b0eba4e4,0x92086c8000800000,0x5388190448c5285,0xd1b1d22d5ad1ed72,0xc979b49300003000,0x30035215200d68,0x430448c487541ee9,0xafdd45bb6b6ff9ed,0x1cdbad474ea49289,0xd029205d59649020,0xb59640acb20502ad,0x90bda8bb6d6a33d8,0x4f376873ed61fa75,0x3a9d4ea50fa74109,0xa75249205676d54b,0xa157481756756755,0x29020b59675520ac,0x8acea51828ace828,0xe75d29baebaea85d,0xd09bb6a83e42eeba,0x1f775ba79dd09a71,0xddb537eedaa37536,0x13742690776d76d8,0x1ba9b0988c2685f7,0x6dada81e26134039,0x36c0c2733b4a69ff] := by decide +kernel
theorem a36 : Q 288 [0x4924815953,0x9d46a40bab2cea35,0x20416b2d4a341596,0xf51a0a34145336bc,0xed45db6b219ec279,0xbb440f6a9be4914c,0xf245249245249248,0xac92203560dbe116,0x2d60f63963569269,0x3a0bab277235d492,0x7dd02b2a5dc8d753,0x69029275964682b2,0xd2a0502ad45daf3b,0x6d6a33da8f37687b,0xed523a4924b34124,0x928924e92c44a234,0x1d82a56f62349731,0xb5f22f5af1ef72d6,0x79bc1e7ca3f49d49,0xf74b34ebacb26dd2,0x4ea4a5f59a47d659,0x2cd64ee46bab359e,0x4a5777235d4dacd2,0xcd14d16dbb5a8cf7,0xcbd9eaf361ff0efa,0x93d46f24924362b1,0x988491986c662924,0x67585c366b0486c3,0x64513b1905990bce,0x145c36b399ee1d5c,0x3ab2527addb6527e,0xc7676d06d0594f6c,0x6dc0e06dce836e77,0x6c63781c0db9d06d,0xcee381c084f3a0db,0x8478ec4278906dc4,0x260db690ddd523ba,0xebaa3f51bba1376d,0x75a8ec3fb4a6c3f4,0xf7ba134e7bb6bb6a,0x8dd4d84dd09a45dd,0xb5db57eeea6c2623,0x9bb694c47130993,0x68ec26c0fb4d9e93] := by decide +kernel
theorem a37 : Q 296 [0x24b04925124bd25,0x888d40e0a525cc6f,0xfc8bd6bc7bdcb59e,0x6f089f72c4068002,0x52bc800024000a49,0x7043640312c29496,0x8dee916ad6950e8f,0x6b96b3cda4980003,0x694d8a40c152e80a,0x8340d485480a8340,0xc88401a0dcc85705,0x28d287574eea2ddb,0x5baa7f519ec479b7,0x5269249d40aca9ce,0xa35205d59d59d46a,0x4082d65a94682b23,0x77a8d05028a66d79,0xda8bb6d6433d84f3,0x76883ed53bc92459,0xc9249248cc894792,0x486c922b20ae4341,0xd09601bbc22c5ac1,0xec72c66c14d66939,0x1586c564922b1091,0x58ac354562aaaee1,0xb0d86c5594dc553b,0x15923304914d057f,0x78a8b17562dace67,0xb1756efce2b1582b,0x8aa762b2492454d4,0x248ac5248cc02453,0x417562b39c5458a5,0x3319ec5d5ba93555,0x555533aacaed5769,0x15aacaed5755158a,0xd985aa63a456aa22,0xb459373bce068b81,0x94d467b81eac7693] := by decide +kernel
theorem a38 : Q 304 [0x21b1,0x5924922b108ac362,0xaaaee1b0d86a762b,0x245629246609229a,0xafef17562a2c5b5,0x9ccf62eaddf98369,0x4d8a40000c152e80,0xa8342a0d06837321,0x5035215200d68430,0x448c4875c3eeaafd,0xd45bb6b519ed1cdb,0xa93a69ada6e9a537,0x4aabe9845b5e6ebb,0x5badd34d6e1add36,0xd35b76b6c47a6985,0x2ef4db4bb5ba5368,0xafa50df4bb5ba626,0x81784981c2c0fb55,0x6f694e434d4dc869,0xb0d8a1b24869b21a,0x6a6e449b7121b21a,0x6a6e25be092286c8,0xa5080f94a2e9557d,0x36ba4f74f2f579b1,0x1ba4e486c869b225,0x2f886c90d86aa9d5,0x3f1490d86c361b14,0x914360ae2a3d7a29,0xc652717a6d74a2e9,0x3dd3cbd5e6c45f00,0xf922ce492492415c,0x8967921b24158389,0x601c3c22c5ac1ec7,0x2c66c14d66939249,0x167249248a979248,0xa8f92292482bc4b2,0x583838458b58d583,0xd8e58d5acd272490,0xd8ac915994561b24,0x56691555770d9233,0x486c373b1582b9a,0x6960ace715162dac,0x5d59ccf62eac4693] := by decide +kernel
theorem a39 : Q 312 [0x12434d92442312,0x1b0d86c86c82486c,0x8a1b0d86c0dc657a,0x586c534a4e5f4be,0xe93dd3cba516638b,0xb88d269259659249,0x6510512b9b79b78f,0x7b67b460a2f097f2,0xb5d1289492b5d240,0xac8527128a951391,0x44e4513894794a92,0x8349132ecee58e69,0x5481d96252b96589,0x5ae5854ce24944a2,0x5249205625148525,0x4a89c8a27128f289,0xd0a3634a92834913,0x2ecee5a14aa40ec4,0xac2a572c4ad0ad72,0xc282ce249db5bb08,0xf6423596dead9678,0x1cb3ba6c96995cb6,0xd816d82db04f60ec,0xd75fa304a60893c1,0x567eb6ddde276cac,0xfd8e06dce839db41,0xb417847adc6d9777,0x89051c4836a3ce54,0x941ed8c6f03682c1,0xc08b95c7036e741c,0xdb9506dc4e381b7,0x1d41b41b4116dad8,0x2cda8306db75b89d,0xb6c7036e741b417b,0x3b6e11eb71b65dde,0x241b51e7120c28f3,0x95b507b631bc0da0,0xb07030e571c0db9d,0x50ef81172a0db89,0xc503f81871d41b41,0xb4116dad82cda830,0x6db649248b392492,0x4919920ae49158f2,0x6b23388322b09724,0x101c7c3f5c3fdc36,0xc2ebc7ec14d6732f] := by decide +kernel
theorem a40 : Q 320 [0x492c3d29529,0x5132f24b59432e94,0x4692265d884e3691,0x7cb1cd6aa54a5423,0x25e396951af22b22,0xb4a8372b05f224b0,0x5a3bbc8a01cacbc7,0x347941b96779601a,0xde9659249149249,0x121f2492c920ae48,0xcc8b079108a48680,0x174e1f60f61b6175,0xe0a61a0e926924a5,0x4a54492d69446943,0x2a4899762138da41,0xf2c035aa9529508c,0x978e95601a35e456,0x951413ac0341b965,0x7912582d1dde454b,0x8068d8d00e565e58,0x64b0de96592491d,0x524924912ff248a4,0x86800e9e0f63f61c,0xe1a9e0a61169272,0x49006a492446bc92,0x6b2466457bc88492,0x2921a003a387d857,0xf83d86a7829845a4,0x9c9248aef5249223,0x3e4920ae46628a48,0x6800e7e1f60f61b6,0x1a9e0a6116927248,0xaf7915915922b244,0x24803922bbe415a9,0x2488c7919922920a,0x90573866387d8518,0x5185d78683a49c92,0x4928324913bf2492,0x4364920ae48ac8ad,0xf074c0039b87d83d,0x8e58458d58298293] := by decide +kernel
theorem a41 : Q 328 [0x248ac664,0x8b2f92258b88cc56,0x49244cbab1d29e24,0x562b168faa0e3319,0x8aa240b116f24524,0x482f821dbd98edb7,0xdacfd66ea33d94d7,0x5e534589dd27248a,0x49248947924920ae,0x49165f22122b1400,0xeae1f60f61b60a60,0xa611692724922924,0x9224fe491592415c,0x919915ef2211490d,0x331c3ec1ec36c2,0xebc14c22d24e48a4,0x92449bc922bbe490,0x57206e28a4928016,0x4e1f60f61f6e219e,0xa61169260d0164e,0xcdc9800337262,0x10308d0d4d004308,0x1080d25e82018d44,0xa04a15ce0608060d,0x6006322100c06c06,0xc1700300301eed22,0xa501b01c2d040301,0xbd2e9649195600e4,0x8bd123b037249131,0xe249232a0b057244,0x4891413d58fbeddf,0x7e9efd7dbfb0cf11,0xa2fd49c34b87d58f,0xc203e727080e1447,0x64c30ba5cb680e10,0x1c298744995970a0,0xe584070a24ca33f5,0x760301a203946603,0x9df3280e51980d56,0x8f28f29259acd23e,0x9256e2a249258b85,0x16bb6c0e11e08c7a,0x2d73ef1ef6cf2ebf,0x14dade8bc26fcb0f] := by decide +kernel
theorem a42 : Q 336 [0x14b,0x6eed1292b56deb67,0x4902b276dd682d5b,0x2eed12082f5b9144,0xeb51e52a4a0d4b2a,0x5b3b96152a903b2d,0x6a572cb16d1af2c2,0xa675b6c8ac915924,0x8ad115922aa2b159,0x248689248848a082,0xae9c53d8adb15c0e,0x537278abcfb526a5,0x44a4ad4902b5a0b4,0x9db55b2eed12082f,0x5bad47944eb51e52,0xb2a0d4b2a5b3b963,0x9a552076443ac2a5,0x6d75e5906eb1cd1a,0xf2c282ceb6d92491,0x95249249249248a4,0x8a03bf83d8fd8703,0x86a7829845a49c8a,0xc923322b448aa8ac,0x564921a249221228,0x20a77714f62b99c5,0x70394dc9e2a2ed49,0xc914924912cf2492,0x2d7e442456440ece,0x1f60f61b60a61b61,0x169272401c914924,0x912bf24564564884,0x9245afc91040ebe1,0xf616ae0f61b6175e,0x1169272491492489,0x57924d6488492292,0x2b7c011df0fb0b4f,0x7b0d4f05308b493] := by decide +kernel
theorem a43 : Q 344 [0x2814d6180,0x68141a0034605a42,0xd205018cc0a2102e,0x118150a48cc0a280,0x5282142a0018214,0x2a2bac0c11cc1ad0,0x428675bad8a49249,0x2415c8803cf83d87,0x3387038727829845,0xa49c922924922dde,0x4922920ad2079707,0xb0e670baf10170ba,0xf08b493582c92110,0x8a098f1f8f79ccf9,0xc0f9c9e0a2f0a9f4,0x5e48a4915924924,0x9248803c383d8733,0x87038727829845a4,0x9c8cc91d90572442,0xae2b232a6b35564,0x920ac0924524504b,0x5e6737d9cdebe735,0x19cd75e7368396d2,0x6908d03b2c924903,0xb2d10512b9b79b79,0x47b67b460af3f0a5,0xf2dbd5a81d6e44e4,0x4a496cee59240ec9,0xdc95cb2cb2c8167b,0x5b99e02fb329b93,0xc168b058a3c16b67] := by decide +kernel
theorem a44 : Q 352 [0x1248,0x95ea252056f48690,0xfd157a56a955a96,0xca1fcb7a95481d6e,0xf5138544668c6a54,0x4820bd6ef51e5128,0xc7eaef2deadea15e,0x585059defa9227d4,0x815bd21a403f45fe,0x95aa556a5b285f2d,0xea552075bbd44e15,0x119a554a890417ad,0xdea3ca2518fd69e5,0xbd5bd42bcb0a0b3b,0xdf4927d265241649,0x233e65b65251b541,0xe8928932920bb51e,0x4947d46547995195,0x195105a3cf2bc749,0x7a894894815bd21a,0x403f54aa54ad4b65,0x3e58e69552a2410,0x5a277a8f289481d6,0xef513bd446796f56,0x39a15e585059defa,0x493e932920b251e4,0x7648ce172db2928d,0xa9ff44944994905d,0xa8f24a3ea32a3cca,0x8ca8ca882d245b4a,0x544a40aca1974a23,0x52ca96c13cb0a954,0x81d96952aa544e47,0x7b6b83f2289c2a32,0x34a92bbcb2d2a15e,0x5854ce96549252a2,0x5205694469432a96,0x54b609e58e695481,0xda55854aa951391d,0xedae0fc8a270a88c,0xd2b2baf2d2ac7346,0xbcb0a0b3a5964564,0x9245688ac9155158,0xac92434492442450,0x414b2e29ec57338a,0xe0729b93c545da93] := by decide +kernel
theorem a45 : Q 360 [0x2,0x49f4994905928923,0x347925072db2928d,0xaa6f44946064a0e5,0x24176a24a3c92bb4,0x65465a1a3ccb3b46,0x544672aad165b2e4,0x9200e49148ec9199,0x2299e49159159199,0x2486812492200f4e,0x1f60a60f61b6175e,0x11692692b525c7a0,0x76592492ca5fca24,0x13b12b9b79b78f79,0xfffb460a2f0cbf2d,0xfc001d01d01252ba,0xa060064ea0281,0x93a80a820836df65,0xb5c396cf65b6d96f,0x46434596dbffb02f,0x6d810549e0e0487b,0xd0487bddb104160e,0x44121e2da2e30486,0x131de2ded8820e2d,0xa2090f16d1718243,0x98ef16c1c0e0487,0x8b6090f16c1c090f,0x16c121e2d8243219,0x21d16d7a89f516d7,0xa0d4d7b886807eef,0x48695aa556a5b28f,0xf2c2a552075b913b,0xd4794aa9512082f5,0xb914632647bd4794,0xa92bbcb2dea15e58,0x54cef7d2dadbd6ce,0x5b5bfac3d5af5356,0x7a8dc87e90fd2d96,0xea64368b90cb6e32,0x18ecb6832d96ea64,0x32196dbfee3218ec,0xb683a996c865b219,0x6c865b2196c863cf,0x49a56a496ca27cb2,0x481d6e44e44a40ec,0x89c89cb2cb2c9b6f,0xb219ec86d0f21e8e,0xa6d07218c7c86c3f] := by decide +kernel
theorem a46 : Q 368 [0x248aab200e45e89,0x158ac56490d12456,0x4554560ae33198aa,0x240b22020a7c715f,0x629ec56dfa531517,0xea4e492480352492,0x49154f2491592415,0xc8cc81b915ef2212,0x292200f7e1f60f61,0xb6175e0a61169272,0x45559172f225c789,0x158ac56490d5553e,0x248ac8aa8ac15c5a,0x3c662a8902c88082,0x9edc57d8a7b15b65,0x3298a8b19ba4e480,0x3922916ef246648a,0x97922b22b22bde49,0x21a0492415c91040,0xf5e1f60a60f61b61,0x75e1169272492291,0x5ef22b248cc91491,0x9924547c92291066,0x386d86d85d783d85,0xd7845a49a4899520,0x56f486b87585403f,0x45fe95aa556a5b2a,0x1f2dea552075bbd4,0x4e15119a554abd04,0x17adde88f944a31f,0xb23cb7ab7a857961,0x41677be924fa4ca4,0x82c94791d9288cc9,0x19f32db2928daa7f,0x44946c64bae5f417,0x688f925119fabb47,0xd479951b1cb3b11c,0xa88cc16ab479e492,0x7d71932920b25124,0x668f24a0e52dca4a,0x36a9dd1251819343,0x94905da892834792,0x5768ca8ca8f32ced,0x195119caab446633] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (A (s a24) (s a25))) (A (s a26) (A (s a27) (s a28)))) (A (A (s a29) (A (s a30) (s a31))) (A (s a32) (A (s a33) (s a34))))) (A (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40)))) (A (A (s a41) (A (s a42) (s a43))) (A (s a44) (A (s a45) (s a46)))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk B p11u2d2 p11u2d3 376 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem a0 : Q 0 [0x16eeede6d,0xb424f6b85ed05b01,0xeded82c23f6fcc16,0xa3b422ec9f623dac,0x770bb01fa6e5fb5,0x80e0b6038edcbf6a,0xf964782d80e3b5e,0x3da83e786c9fb5c2,0xeddfb416c07b982d,0x80f6e2c16c07b716,0xe1764f82d80f6b75,0xdbfe057b7160b603,0xb27f160b603a3eb7,0xb803d166b82d80e,0xe1766b82d56c0764,0x782d56c0764782c6,0x6c0770782d56c076,0x47843fb6c47ed841,0xc1febe707b83bc1c,0xe0df49835ca60cf0,0x6382fdbaebe705bb,0x75d80e0af6ebbb5d,0x80ea36ebbb5d7ced,0xd75f3829dbaec074,0x9b75dfcec0729b75,0xe70ebe704f823c09,0xedd749b01ca603f5,0x1af9c00feb49b01c,0xa6be77cb92492e32,0x792d932935325171,0x932345c64c8c9f59,0x3eb9595f2928b27c,0x13e8b8c9c5a2d472,0x71753b992e345c63,0xb04b92eb71b05d17,0x18ed78e4badc6c17,0x2db8fb75321a2e32,0xdbac86d4725d6c9f,0x95171cb2b45c72ca,0xd19996d92e4381ca,0xc9745121a22345a0,0xe884c768f2131da3,0xc84c768f22364f88,0xd109b7fc11e131da,0x3d3098ed1f584d88,0xe8f22345a0f5321b,0x51e06c0fa9b11e56,0xd1f45c6131184c76,0x236984c76236984c,0x76236984c76436a3,0x84c76d07b9d4d88e,0x2369a2e371b03dc7,0xc821f969f2be7e47,0x607fe7863be40eed,0x47037819c0bebe70,0x2b813c76d5f023b2,0xdd88fcb4dc6be762,0x3b11e2bee3607af9,0xda63b5e3b4d263b6,0x98ed7febe75ffb11,0xda6e3607b03c9249,0x7193c96c9949a992,0x8b8c991a2e326464,0xfac9e65657ca4a2c,0x9f01fa2e327168b5,0x1c9c5cad325c753b,0x992e345c63b01bca,0x4d4c868b8cb6eb71,0xb03c86d4799bfbd1,0x95171cac7745c72b,0x1dd19996d92e4381,0xcac979652dcbeb4e,0x5e7d9427288da72b,0x2c46d39597ea3ef4,0xe5603fb288d1f588,0xda72e2c46c579716,0x5b623cae32dcadff,0x4446d32de2c86c57,0x971623698edcbfea,0xeda6daf11b4c76bc,0x7f576d36d7b69da7,0xd311b4fdbd88da7e,0xdec477b09c2c2783,0xf616e3e405fcb4f9,0x6eff23b5e3f2931d,0xf2027e9807fa6017,0xf5b15c01e0071db5,0x7fd6c8f1df2d371b,0x77d7ce3b5e3b51d8,0x1e3b71b15da63b5e,0x3b4d9ee3b5ffb77d,0x7fe3b69b4d9eecf7] := by decide +kernel
theorem a1 : Q 8 [0x4b8c9e7d,0x10393ccad327905d,0xcc9e51e47653249f,0x4994905928f23b0f,0xfa3c9233e431f2db,0x2928da0df4792466,0x8f248ce524176a3c,0x932347926468ca8f,0x32b2d1e6565a3cca,0xcb47995968a24344,0x468c6d1098ed7ce1,0xf74794791d877c46,0xb11a21305835c26,0x3b479098ed1e4263,0xb47911a31b0584c7,0x68b8c263b45c6131,0xda2e30988c263b11,0xb4c263b11b4c263b,0x11b4c263b11b4c26,0x3b11b4c263b11b4d,0x1e794993cfad78e4,0xf3ef2c4772f93ccb,0xcb4d78e4f20be6e6,0xbc72794791d87bc9,0x27d0f3932920b251,0xe4919f2934791d87,0x7e5b65251b419e8f,0x248cd1e4919ca482,0xed47926468f24c8d,0x1951e6565a3ccacb,0x47995968f32b2c3a,0xe1cf2994c66c170e,0x386fd81ef5f19f0d,0x961b767f94c66f17,0xdd86bd7fef5f19f0,0xf90cb94e46330d38,0x67c66cb19eec67c8,0x65c6618f0bf857c2,0x8e12fdd845c18fc8,0xcd9723ddb8df903b,0xc8f76cbe404ecbe5,0x972ca5b97d69cbcf,0xb2d4e511861e5498,0x8ca7285fd95fd3e9,0xfb288d93ebe711f4,0xe5c588fa72e2fd96,0xa64311b51e5c588f,0xa72e2fd69cae3118,0xec86d4769fc57c47,0x331db57e5c5b8da3,0xe23818eda3f2e2dc,0x6d1f11fa23e9fabd,0xf11f4fd5ef88d92f,0xeb25c47e3f592f6e,0xecb7cb2bed0bb85b,0xcb6cafb417682c2c,0xf6a4c1653b42beca,0xf603f4dcbecaff58,0x2ee76b01d93ec071,0xdaf1d95f8be5b3ec,0x9f6038ed78ecafc5,0xf3c3657f4fa6caf6,0x57b27ed6ebb27d80,0xecafc5b27d80ecaf,0xc5b2bd95e0bb593e,0x6f657e2d93ec076,0x57e2d93e8b27c03e,0xcaff5b27d80ecaf7,0x8b82d92ecaf64bb2,0x7fc60b64bcb2855e,0x5f7a72fad39796d3,0xca230a7ca931194e,0x50a3facaf97d7d31,0x1b85d7ceddf05388,0xfa72b0bc47d39585,0xfef4e5f5a6caf623,0xb69dc2e23033cac2,0xf11f4e55188d8afe,0x88fa6c5700bface7,0x11f4fd673f4de2e2,0x362bb69dedec5772,0xf88fa63b6affabdf,0x69b3fc47d31daf1f,0xd5efb4d9fe23673f,0xace711af7fd67393,0xc93c92484fc99490,0x592884dc949a2532,0x425f2f4c9f5a2c57,0x2580e8fac76bc725,0x7cf0d1f58ed78e4,0xa0f9e1cacaf97d7d,0x346d6eba3eb27168,0xfac9c5ca482ed440,0xbe4e2d1f5938b465,0x47d72b35d1f5cacd,0x745572aad119caab] := by decide +kernel
theorem a2 : Q 16 [0x8b1,0x5d11d90c4de88ec4,0x6c4744771b6efa23,0xb098ed7cef309af9,0xd1e476bcf1182c46,0x884c16267098ed11,0x984d1098ed1e4468,0xc6c16131da23309a,0x2131d90d46131184,0xc76239184c46131d,0x88da613e446cb098,0x8c263b8ddcc263b1,0xd897c9e5c65b2652,0x4164a2e326468b8c,0x991cacaf94946d62,0x3a2e327c7cb2dd1f,0x5c2ca64c8e569fbd,0x395a64f288eed71b,0xeedece8ccc76d5f2,0x647cb33d1818eda3,0xe4c8f9667ca482ed,0x45c64f8d1f593034,0x6545c72b35d171ca,0xcd745572aad119ca,0xabf588e4f32f2d35,0xe393c82ee64f28f2,0x3b72f9283e582e8f,0x23b5e39283e582e4,0xf2e3f4994905928f,0x248cd1e4919cb6ca,0x4a36f6d1e4975a3c,0x92eb94905da8f24b,0xad1e4975a32a3cca,0xcb47995968aae555,0xa23395565bf7de5c,0x65bf6a7e90c42e22,0x7107fa9321b6fd0d,0x3879c33e5b0bb85b,0xcb6d312bb01c2ae1,0x3fa9849c20e4349f,0xacb72194fd6d96cb,0x75321b4fc860872d,0xbadc69321b6c7653,0x2dbacb6d32db8ea7,0x7321b4fc8624f1d8,0x1fcb69371a4c86db,0x1d94cb62477188fe,0xa65b2180bcb69321,0xb6cb6f1721cccb69,0x321c0cb65327d64f,0x32b4c9e417732794,0x791d88dc941f3c34,0x791daf1c941f3c32,0x49f7971ca482c947,0x924668f248ce52dc,0xa4a3683fd1e4975a,0x3c92eb94905da8f2,0x4aed1e495da32a3c,0xcb3b47996768c2e5,0x55a32395564fac9e,0x7d62393c82ee64f2,0x8f23b11792abe57f,0xe8f23b5e392abe5e,0x2e493e932f3c82c9,0x47924668f248ce5b,0x65251b41ee8f248c,0xd1e4919ca482ed47,0x926f68f24ded1951,0xe659da3ccb3b4677,0x2b2d165cacb45121,0x889d111a31b451e4,0x761ff098ed7ce534,0x791182c46884c160,0xef098ed1e4263b47,0x9098ed1e4468c6c1,0x6131da2e3098ed17,0x184c768b8c262309,0x8ec46d3098ec46d3,0x98ec46d3098ec46,0xd3098ec46d3098ec,0x46d3479e443ee3e4,0x42e20fe5a7cdcf91,0xd87df90cb861c2ce,0x14f09bdcc23e0e71,0xdb57f96478ef969b,0x8ee6d3f1d81fdc6c,0xf1db8ee6d31daf1,0xda6931db4c76bff6,0x9affc76d3e432e93] := by decide +kernel
theorem a3 : Q 24 [0xb93158628efc56,0x18b2389b95c519b0,0xd90e638980e270c4,0xc56188d88f2b4c51,0x45918a33318b08ac,0x27118a4c8c5a18b0,0x3146673161144629,0x3231716231d8b232,0x647cafbc55dc8db5,0xe6391b29c4663f70,0x663bdfb093238616,0x236988da68c2d11d,0x90c76e8ccc473344,0x76da763ba37b09af,0x9d1e476bcf098ee5,0x6d5f44663b5e788c,0x75e231d3a2131cf8,0xe5c26884dc688cc2,0x63b47911a2da7683,0x84d1098ec8703098,0xec86d470988c4783,0xc184c76236984c46,0x13e5b4ecb098edb4,0xeddf098ec7628709,0x8ec263be599e131d,0x8ed87e03c980e167,0x31c780e266391b49,0xda3e0365e4db1e63,0xc1bad81e038998e2,0x603c988d88f2b4fd,0x44c6387018ccc603,0x3180c6fe2397d5ef,0x80d96738180c6673,0x198c062339fb833,0x9b1dcc6cb31c8fdc,0x1b4c6ee63bdc8db5,0xe633188f0783f706,0x63bde0d87fe98fdc,0x198ef6236988da72,0xb29e565396c6df2b,0x7fd69b07dfdf2b4,0xfd60fcaca709af9d,0x11dcacb69b43cb60,0xbf65f651b384d111,0xf4e56588c7728ccb,0x72fb284cb6236996,0xda4e23e4b703f7d0,0x9fbee0da6c3f11fa,0x2369fb8311f3eb2c,0x263b098ec47c84c7,0x6035ef80da6731af,0x80f0663c1b49dcae,0x6369380d97136879,0x8da4e038988d88f2,0xb4ce6357318d3c06,0x33318d1c0663018c,0xfc472fad301cece6,0xd301c0ce6033180c,0x4673f7067319b98d,0x96639188f063b197,0x98e46633188cc783,0xf706d361ffa63f70,0x663bd88da62369c3,0x93869708c9e1a598,0xe26036980d978367,0xfc233a5b21c06cbb,0xdb3de1a588d88f2b,0x4e184c7080d9708c,0xc0708cc470cacb85,0x57ec203b1c23301c,0x24386565c2c9731e,0xe19198e11198fd5,0xef98f072b2f95f78,0xe76cb5ffc6d9783,0x9596039db2dbee23,0x6988da68b15d11d9,0xc63e88ec46c4744,0x771b6efa23b098ed,0x7cef344768f23b5e,0x788c162344260b18,0xb84d1098ed1e426d,0x344663b18788d18d,0x82c263b44263b218,0xc1c27c90e063b5f7,0x84c46131d88c263b,0x11b4c27c88f063b1,0x7f84c46131dc6ee6,0x13e636cb1dafbc26,0x3b1d897dc7c8bdc5,0xdfcb4f9b9f23b173,0xf2fd7e4a6fd716f8,0xb5c59e2c7b98afc5,0x6e3be476cff157b2,0x3c54f12f69b8ee6d,0x3f1d8a7dc63b5f78,0xa5d81e28f84fdcda,0x63b143b4c76ccf69,0xb0fc4fec3f1db4c7,0x6befb9affc4eef5f] := by decide +kernel
theorem a4 : Q 32 [0x8c2d19d,0x90c94e8ccc473344,0x771bbda33b09af9d,0x11d84dc72b6cfa2c,0xb1db3bc460b11a21,0x305927d1e646131d,0xa3c88d18d82c2688,0x4dc6438184c76436,0xa384c46131184dc6,0x23c184c76236984c,0x4613e636cb1d925c,0x263b8ddcc263b098,0xec263b69b3fc263b,0x71b6c519f2bef146,0x6c36438bcd0de62b,0xc52478ac395764f,0x30d2c561a23b2791,0x6062c8e5e5a64871,0x4670b2c51993cf24,0x7f171633e18a2ca2,0xc2291dd1e6464f22,0xe2f9897ca2c22a22,0x93c8b8b845465479,0x95964c24f8e164ba,0x3ca3c9343653b6bc,0x9e4923793cfac1f9,0x4772b4c965384d7c,0xe88ec919f2c87249,0xf4994963784c9246,0x74364388c9949099,0x28f24a8d1e4981f2,0xbef94909fa23e9fa,0xd3118efdc1a32a3c,0xcacb4799597cafbc,0x263b098ec46d3098,0xece6bb95a6732339,0x8e26737db98e2673,0x69bedd81e6319b4d,0x7de737db98e26236,0x23cad339917fd22b,0xca73b1ca3339913c,0x88e239446d331b6c,0xe703819cce623399,0x6da67363b9cce623,0x3996da4e7363b9cd,0x96739188c7673699,0x6da4fcafbce78369,0x90fcb7e96da4e736,0x3b88da623698af31,0x5862c0fc64371466,0xc36e78be31586037,0xdbc31386962b0d16,0x2b92e3146628cc51,0x4062c2290bd11497,0x18b8b859628cd11d,0x8a332607cafbc575,0xc0d81e7381c0e115,0x1149818aeb845440,0x72d8c072b2612607,0xccd171a2e3458ae,0x88ec864274666236,0x4ba23b683b39d195,0x84d7ce8f23b5e784,0xc76ce779a2331daf,0xbc4641f11a21320b,0x903c26884dc68901,0xc263b47911a2d07a,0x990e0703098ec86d,0x470988c2623098ec,0x4783098ec46d3099,0xc27cb41d96131db,0x41d7ce131d8ec53e,0x131d84c77cafbc26,0x3b1da8c5a18ac314,0x67e36678a3361b21,0xc581f8c7fe2b0ce6,0xfb731c4e1a58ac34,0x58ae4b8c5198b231,0x459458451fba2292,0xe3171673c18a3385,0x9628cc981f2bef15,0xd63360b9cc584521,0xc0e064c0c575c0d8,0x1f08a89ccb6d2739,0xb1dc984981c33345,0xc68b8c5f18ac3160,0x7e31f78be31466c3,0x6e79cdf6e63687c3,0x4b15864379fabcf1,0x47ce28cc5147be3d,0x71611479e4314951,0x8abb39b4c581c2cb,0x146643818ec78e28,0xcce62c228cc862c0,0xc981f2bef845219c,0xcb6d27398cdc9849,0x81c333218c1c86a3] := by decide +kernel
theorem a5 : Q 40 [0x8b15d11d90c,0xbbe88ec46c474477,0x1b6efa23b4791d97,0x1c460b11a2130593,0xdc26884dc688cc26,0x3b47911a31b0584d,0x1098ed18184c7643,0x5184c46131184c76,0x23c184c76236984c,0x4613e446cb098ee3,0x773098ec762e7098,0xec263b1d94c97192,0x33f60648ce56992c,0xb05b2c919a3c8ecb,0xae4b8c9e7d2e793c,0xcad327905dcc9e51,0xe4765c796d94946d,0x277a24a3c9233949,0x5da8f24a3cfaa34,0x65479951e6565a32,0xa3c82f768f28f3c9,0x4c55d8ac317c62b0,0xc581b0dbde28cd86,0xbef39bacc6d0f869,0x62b0c46f39579e2c,0x8e47e8b08a4c7118,0xa4f4c55d9cc58451,0x18a4c0c575c36316,0xc70b2c560f8cdeae,0x4b8c5719303e57de,0x2bae065bf84511fa,0x5be99cd87e4c24c0,0xe19988c5be23298a,0x332dbafbc519b0d9,0xe2bcc5618a5af2d,0x3967c561965de76b,0x43e1a58ac305bced,0x5e7963cb0f835f78,0xa33859628cc163b1,0x646494f95f78b8b1,0x9f0c591c8cace2c2,0x292fc16292531716,0x45f1611483e29253,0x17163df51c228ebd,0x10594c6aec3f2612,0x7c70b25c162d7059,0x4c079301e4cafe57,0x701bccc656f89bcc,0x6d0f31d8e26f9f0,0x1f31ff67798e2603,0xc988de72af3fd2b3,0x80c66cb3180c96e5,0x2725788e5f57be03,0x66bfa45701fb632a,0xfc0cc60311cbe94c,0x7aea331b2cc6231d,0x398fd5ef98d87e34,0x761f98d96632abc8,0xca9e2371fad3f57b,0xe3b5e398ca8f6329,0xffa63f57be636738,0x8c59e23298a33a5a,0xfbc519b0d90e2d2c,0x5618a537158603c9,0xc2d0f86962b0d179,0x92bcf160628ce165,0x8a33447628cc919f,0x2bef150633e18a28,0xc66cb845ada2292,0x33150728b08a88a4,0x8cc5c5c22a203958,0x5e0361f930923385,0x5688b1d1298a3319,0xafbc519b0d90e2d2,0xc5618a52f158603c,0x9c301784674b6438,0xb5b61bc7c17b3b5c,0x8e2c0c51980c6783,0x5f78a33058ec5199,0x233e57de2a0c67c3,0x14501949c58466cb,0x58a48cc541913c5,0x84662d6c82e29233,0x171708cc56138e7c,0x72b0bc06c3f258d,0xf08cc919b1bdc1f0,0xaac66c8f058afc16,0xa3ad947eb6f1fadb,0xceb6f1f28b943eb6,0xf3283bcc9fed0f27,0xbbcc9debcf273d6c,0x9be4d7ad933eb6c6,0xf51d6ddae4c725f9,0x2dc95f5b24f91dd8,0xde53adbb5c88e42f,0x2078fdd8de531e7a,0x8c72e37f1b394c67,0xec3718b8adc4ce53] := by decide +kernel
theorem a6 : Q 48 [0x6,0xba991f50dd0f5198,0x6e57a86f5961359a,0xc37acac37acce566,0x3739c32b35aecd6b,0xb35ea1bd653586e5,0x61b9d86d561b95d0,0xdb9e73e406cb0d86,0xe59586c061b1c3bc,0xd7befb519ed7be53,0x5efb5dd7be8be9a4,0xd965964c7eceac36,0x577a8ed924535b3a,0xccd94deb3364964d,0x66bd6672b31bb29b,0xd656c9cc535c4d94,0xd9ad92d9ac273399,0x8dfde6c2f45b0bed,0x6a33db0bf56c2fd5,0xfad27246599233ac,0xce2b1988b6246633,0x199233159151248c,0xc55941c8ca8cc35c,0xd633ac2e2aca0e6b,0x195e8860ae2b2280,0xb22b8464f0bee162,0x7c2db2de8e129c2b,0xf72da4c5818a3301,0x8cda662f14670b2c,0x519a23b146648cf9,0x298a3319b21c5313,0x8ac301e4e1e61a58,0xac344764f228a031,0x6116b688a48cc541,0x8cd82f28b08a88a4,0x8cc575c22a20396c,0x6036593092338556,0x8f28f22f8c53138a,0x3381afbce65f7319,0x79e16178b0321977,0xfd2e78a296bc5818,0xa332bf8b08a51721,0x8a494c55d9cc5845,0x1990c5819303e57d,0xe2bace6d339d8e16,0x58a33218ecb6e315,0xd703607c2290ce65,0xb6d9cd87e4c24c0e,0x19990c5ee436df8c,0xb4e59ff1b7bcc3ec,0x872bb94dd85e52f2,0x87929c91e46f8191,0x9fc6c2ff1b33c84f,0xe31fffad78fe3647,0x985d81e60f687b0b,0xdb1fe3643981de65,0xff5e7f8d91edef61,0x78efc76e38f1b78d,0x7fd6327f5b0bc63e,0x2ef13780f2603c99,0xccbee038980d9783,0x6c798e2603c988d8,0x8f2b4ce65973195b,0xc0663b180c666301,0x941c472fabdf01ce,0xce60339b4c070331,0x80c4673f7067363b,0x98cc62331e0fdc1b,0x4d9fe63bd98d9663,0x9188c77eb4cc77bc,0x1b0ffd31fb8331de,0xc46d311b4e12f7c2,0x3331c0e11980d970,0x8cd11dc2cb9596d3,0x67fc36387931979e,0x16580d97836c780f,0x70e4d11d93c98ed,0x1c203849fe8932f,0x30aacc7080e144c7,0x2b2cc6a30180d101,0xcacb01ced96c3f94,0x72b2c073b479479] := by decide +kernel
theorem a7 : Q 56 [0x12449292cd6,0x21a01ef52a91a7d4,0xaaa68d1eb19fcccf,0x96152a92cd6613c8,0x9dea57d5da957a4b,0x8dd671b5984f228c,0x64c8f7a8f295f4d6,0xf92158af2c2acd92,0x18eddb6fb219ec86,0xdb21e8ca68b2180b,0xc8653145018b08aa,0xb058a28a03161141,0x62923316134bc268,0x714933b997c91611,0x4168923301930920,0xbe4d5fcaf3dddefb,0x7139ef9d1b5bd17c,0xb5bd541aa835576a,0xa0f595b2ab6556aa,0xc9e4519aaaaaaeb,0x2b659549e45555d5,0x56554d92ac2ab2a9,0x2ab2a9308ac8ccd4,0xe335e78cdf6a33df,0x3a319a2f949a9512,0x9234fa4b1591a5f1,0x6d2a8b72b8d138c6,0xc1a9e45138b68f29,0x52dbad4b2a2dac09,0xf2c2a54b6eb4b10,0x72c5b4ae48d7ae58,0x5c591d7bcd93ea36,0x4ffed93ea364fe8d,0xc2ebf764f807d93e,0x53249347932931b2,0x5124d0e8b8c994b6,0x8d4c7773327a24a2,0x4a0e57296e375344,0x945c65b4636d3f46,0x5b1ced19657cb05d,0x195119c6c74ef362,0xbbed467b62b94dbb,0xe8b62b805d8ae530,0x41609208267f0710,0x71a9828e2099df1a,0x982ab65db4e0d4f1,0xa9cae3049c51049c,0x6a68f20ab5341e20,0xe3538ddcc1c4271b,0xc41c45055c41c6a6,0x90f1071a9b65d5c,0x427884f1d75c4278,0x84f114275bc59a9a,0xc73fb370b94dc2f,0xfb51ba5dc2fa370b,0x94dc2e00f70ba8cc,0xde888d1333a21344,0x268997c263b45366,0x572184c76884d109,0x8ec869b0990c263b,0xb9993d10988c26c1,0xf11a6c26230988c2,0x63b6d3c4c2733998,0xe5de65345af9ff6a,0x33daf9f36be7003a,0xf9ca724d758a9add,0x70370572445b1213,0xd73586478ac9218,0xfc08ac5649355057,0x1515aee0af585c15,0xcd606e6aa510c662,0xb22158ac4398e3db,0x6fb399ece6db39af,0x5ce6bd739a2cb693] := by decide +kernel
theorem a8 : Q 64 [0xc8e276db1,0xc090f7a0e3938243,0xcae11e21e2439477,0x8904868f3a504868,0xf39521a0f6c63781,0x2184c1c08b9521ba,0xf1c090f16f2ac824,0x3c5bc76353c75048,0x6090c114875b0592,0x1a0c82ed376ffb6d,0xbfedb6ff9ed7afa3,0x6ff94dbfe0576ffb,0x6ce3fe88fd38bfa1,0x3442689c3c867074,0x5365b2d84cdfe5b2,0x19bdcb64337796d3,0x65b2d84cdce5b219,0x6c86c1f2dc4cdae6,0xcf0996cb7137584c,0xb6131d84cd8e40f7,0x994d7eedbb5a8cf7,0xabcd823c09fcbe5a,0x25128949240ac85c,0x4a554a8b68994dbe,0x89c8e21e4512a549,0x13b16c866d7c8ac4,0xa2c27481c95672cb,0x128d79614165169b,0xa2db45b6c9f3da3a,0x36ffafdd1023a2db,0x5506aa0d55daaaaa,0x6b15b2a922aabb55,0xd66b75cad82eaa0d,0x955aa8327955d6aa,0xed535aaeb65589ba,0xcd9e4b29d535aaca,0xa4aacaa49ac56480,0xef3f1b6fc6dbf19e,0xfd7a3f1afdfd6cb7,0xd7515ea1b5deaab0,0xdcef50deb2c22b35,0x86e57aa0c37a86f5,0x3639ccd62b5deabb,0x15def50deb28ac36,0xab0dd0e5e4373b0d,0x86e5e436030de0de,0x6db7db49cf7835eb,0xe0d7af83697b4d26,0xaaaabad5418ac36c,0xaa4b8c5555a1aaac,0x2ab2a9afc95456ab,0x2aa0c562b655f576,0x2b2a922b159818ff,0xdb72bf81b13e0737,0x771cbde0716771a4,0xcd34d34d4db0de3e,0x6a6cd35f9a6b15bb,0x49a9b353669a6b89,0x9ae9a6a6cd899a69,0xac7669ccd35cccd4,0xd9acd2dc4dd62335,0x8fdde6d4f45b53ed,0x6d4f51b53dd2ec47,0xcdb75d27245558ac,0x5649116c48ac562b,0x158ac921a24562b2,0x48aa8ac5555dc555,0x41c15cd633155283,0x1af62b153541051d,0xf8afff1603e2b6c5,0x299cf462cb9cb693] := by decide +kernel
theorem a9 : Q 72 [0x1a69a69a767,0x353669acaa2394d8,0x99a9b34d6626696c,0xd3537136c39a9b34,0xd64ebe69ccd2d9d5,0xcd4d9ae26d32d9a2,0x36485ef36a7afdda,0x9f6b6a7a8da9ea32,0x9eac13e93249f499,0x4905928923347925,0x7296e5251b4eae8,0x928c8c975ca482ed,0x47d41a3cfabb4654,0x655da3ccb3b47d44,0x67eaac76d376dbed,0x88e7b1de8ee6d2f1,0xd825c7674f49124a,0x40ac43403dea57d5,0xda473f52a21a5b1c,0x5f2c2a5520708d2b,0xea9512084f08f228,0xc7ec8f7a8f295f57,0x7965bd42bcb0a0b2,0x43213b6df6433d90,0xdb643d1d4da5e430,0x4390db628a031687,0x8a88a28a0316115,0x1149198b09cde114,0x93939c3c91611519,0x4984919c24a3c9d1,0xf95e7bbbdf6a33df,0x3a36b7b4bf96b792,0x4fa4ca484c944919,0xca43949448670744,0x946464a0e5242623,0x47d5da32a32a3ccb,0x3b47d446613558ed,0xe6db7daf9cf63bd1,0xaf9d163b03f8edb6,0xa544a48e7e920564,0x737c434aa2dca3b4,0x48213c43c8a954b2,0xa5b16f2c2a552f41,0xc95672cb16d1af2c,0x282c907da6ec9f6d,0xb27db6c9f51b27f4,0x6dff5fbb27c0dec9,0xf6da49295295124b,0x5943a55aa4899762,0x138d9b9f2c7346b5,0x2a52a2dca3b25acd,0x1ad5c8ac8ad2a2e3,0x41bc892c1643dde4,0x500e565e39a32346,0xb94e5f960192c362,0x37988df6c9f3d88d,0x7ae2329b69da5e23,0x3388db68944a492,0x40ac85c4a554a89c,0x8a272289c4a3ca54,0x941a4899762de58e,0x69525d690392aae5,0x96256b9614165179,0xa2db45b6c9f3da3a,0x36ffafdd102fa2db] := by decide +kernel
theorem a10 : Q 80 [0x920,0x6f5920ae2baaee44,0x5b121e5e0ae1ae1e,0x3e4662b21dfc48a8,0xae415a82b82b82b1,0x5dee0ac577b8a8ad,0x77057056a510c8a4,0x662abd82b10e6467,0x6dbece67b39b6ce7,0xa339b6ce68b2da4e,0x6e06e4879792435,0xc564421ac577b86b,0x82b86b52c0dc358a,0xe1ae4662b21ac48a,0x9ae452452331545b,0x86b108bef365fa8d,0x97edb65fa8d97fa3,0x65f94d97ebf7657a,0x4cd62b3c78acd709,0xaec62b358ae584d6,0x6b359ad0763359ac,0x77733bb9ccd66b35,0xaeec66b35ca6b359,0xae577be19acd6d3f,0x3980cd6ab35cae33,0x59ccd645779f4df6,0xa33df4ca7d3783b7,0x7d17d349c0dc0dc9,0x2490d71586b82bc4,0x182b86b86b15dee1,0xae1ac577b8a9ad07,0x8cb0d724359aee72,0x331586b158915561,0xae1af190d70d78c8,0x6b65070d6ab0f1a9,0xc35839c35913f66c,0xbf29b2fdb6cbf74b,0xb2ff46cbf51b2fca,0x6e17f99e1c566b15,0x9dfc566b159ac762,0xb4d84d1359acd63b,0x359ac766b4d84cd6,0x6b359ac77733bb9a,0xcd6eb35a6ce66b35,0xc4da6133584cd613,0x1d9ae064477994d1,0x6be7b5a8cf6be7cd,0xaf9ca6be749c5558,0xac564924422b1592,0x490d1158aaa838aa,0xa838ac5633198cc3,0x55898140b198aa26,0x2b1556452450415e,0x62bec5298aa31547,0xb93c56979293555,0x555a1eacc2d95497,0x18aaa0d541aaaeaa,0xb2a9d9c95555daab,0xbd676cc2d955aa83,0x27916462b5595495,0x59549d4566064376,0xdbee0676f819eec7,0xa381a2dc693926b3,0x5926b233199109ac,0xd648aeb233a9d7c4,0x81b9aa966b0d6ac1,0x5c56452331132333,0x5562605108803798,0xdf60351b2fd4603,0x2980ca603697ca93] := by decide +kernel
theorem a11 : Q 88 [0x638400,0x310d21406c0b41cc,0x5a0007b74aaa0016,0xe04a142beaec1cc1,0xcc02c1cf22894296,0xe46057ec2c0c10a0,0x57821433e9e9c864,0xa76dbec867b21b6c,0x87a3a9a2c8693219,0x4d999b2830daed94,0x1eb3b6557aaad941,0x93c8a336616c86d9,0xd59d592791617756,0x7564f5e48a1b6756,0x490deba93ac3ab2c,0xf7ecb677b6df6a33,0xdb2f46cb45f29374,0xc67374f6e633998e,0xd74b6c1f74f5e733,0x99cfb673b4e67339,0x9cee6737626c1f39,0x9cc86732db07ce71,0x3099ccb6c1f39ccc,0x93ef3603a2d80f6b,0x519ed7cf9b603a4d,0x80e5341a0cf4e839,0x58cd5683e466eb75,0xcad06ab41b61f975,0xb2dd73341f2eb95d,0xf995f2ab24bbcd9,0x9efb519ed78f18f6,0x67a2d78e9355541a,0xaac22b2a922aaac2,0x3355955556115955,0x84e4d0c585565525,0x5655261159e5e7cb,0xa7dc732751cb3f99,0x6beee58fcb2de2aa,0xaee2b15915564917,0xa22b155687155577,0x1555d715319e7e2b,0x198ac8ac562b2486,0xa555924554561ae1,0xae33154481644041,0x491e2b6c584b8a7b,0x15b7ee8c545facb7,0x41a0cf3ebb958cd5,0x683e466eb75cad06,0xab41b61dc6eb65ba,0xd56ebe5d6aba1f2c,0xb19ccc90ef3667be,0xd467b5e394d99e8b,0x5e3b2dcd34d4d9a9,0xb35a669a69ae9769,0x35366a6cd34d7133,0x5d899a6c4cd899ae,0x27336c39a9b34d89,0x9ac766bb1360f9ac,0xd2d9a23148eef36a,0x7a2da9edb6a7b6da,0x9e7b623e6dbaefe7] := by decide +kernel
theorem a12 : Q 96 [0x69a69a69a6a2f,0xcd4d9ac568b74579,0xa9b89b61cd71334b,0x669a6c4cd899a9b3,0x59f7cd399a6b34b6,0x69ac766c4cb66ef3,0x62665735939de6d4,0xf45b53ed6d4f3db5,0x3f97abcd82fd26cb,0x2cb28a767599b289,0xfd666ca25c2689ad,0x965373309b26b35e,0xb33959f5d94deb33,0x95a23d94d9ccd66b,0x1db313358ed98984,0xcd6131deb33098ef,0x599937de6c2f45b0,0xbff6a33db0bde0ec,0x2f29af9d269b4da6,0xd368874dccd0fe87,0x7437c4d37db4dc4e,0x27333eba6fb7131d,0xc4cdff131dccc9ae,0xf3707a2dc1f6b519,0xeca79b05ba4dd75d,0x750cee84ddb5d42f,0xda8577509e5b7427,0xdb75d4dcccb6e84c,0xf9eedaec4ededba9,0xb0996c866f774866,0xef76261324263b26,0x664cf79b01d16c07,0xb5a8dd2ea3cdb01c,0x15ec074239a69a69,0xa69b1335366b1584,0xd134d35c4cd2d9a6,0xb0d866bb99a7334d,0x6696cd55d66c4e96,0xf9b13099ac98ef3,0x6a7a2da9f6b6a79e,0xda9e535f3e6d7ce9,0x335366a6cd34d372,0x66a0fcd358adda4d,0x4d9a9b35c4e66d87,0x3536ef6cd899b133,0x4d71335d34d61b0c,0xd682734e66c4cd66,0x96cd219ac97ef36a,0x7a8da9ebf76a7b6d,0xa9ea329e6dbae936,0x596666cc2d06eceb,0x3367575b282f09a2,0x6b67599b21364d77,0x335a09d94dccce77,0x3358ecd63b64d6eb,0x35c4c266b098ef53,0x9b07c270325bbcd8,0x5e8b617fed467b61,0x7b5dd85e535f3a4d,0x3f0b40ba03e5680,0x73ffcacfee7ef3f3,0x9f7e672b3ebcccf9,0xf33b99ddcebf733e,0x39b9c7773327caee,0x773257bcca68b519,0xeca7ab2994c14e93] := by decide +kernel
theorem a13 : Q 104 [0xd4da6cd3536,0x6a69cd6557525f49,0xa6a6d94d9ae9a9b3,0x5366a6cd45f9a9b6,0x666aa6fdd42bd29b,0x734d6503e6ba69e1,0xcd38f9a66f66b651,0xfada2eb69afaddad,0x467b51e6c21ff334,0xd35369b34d655769,0x34d65366ba69a6b3,0x3334e66b4cd899b1,0x355d6abae960fd2c,0x1f359a233446cd6d,0xe75b45d6ed75b29a,0x8cf7e3cdb11d266a,0x69cd34d35369b4af,0xa4dd24e91f4739a6,0xa6cd45f9a9b453a2,0x1cd4339a69a83f36,0x266a6d33ed8741ba,0x5cd3db9a77f34e2,0xe69afd32e3b4c7a6,0x1d2fe7074bba5bcc,0xce63f28b943ca68b,0x6ddad467be5f2f57,0x9b083a4cd4d9a9b3,0x5366a6d9999a9b75,0x2ce6a6cd34d34d4d,0xa6d955da4d3594d9,0xae9a69aca03cd319,0xa2b37d35166b6a3a,0xdbceb68baddad83e,0xe9729e6c1fe93659,0x6594afb2caed0613,0x44d6ceb3367599b2,0x9b09b26b35eb3395,0xa01d9d5d6ca6ce66,0xb35b26b1db313099,0xac27a8ec263b09c0,0xca0ef3617a2d85f6,0xb519ed85f9b61794,0xd7ce93552aeaa6d5,0x4a7bad28eaa6c571,0x35536ea4fd55daaa,0xaaaa4dd565768376,0x915aaca27d575515,0x8ad93ffaa63a456a,0xa22b459d5eac9fed,0xf29a2ca76b519ec,0xa7ab07ba4dd497ba,0xeba92748fba1375d,0x46fa35d16ee84d0e,0xeedaeda857753613,0x74267ef76d76d60f,0xba9b0988c26e84ce,0xeec4c26484c764a,0x45c9eef329a2ca76,0xb519eca79b077839,0xd21e907a51ff4a6e,0x975d29b47ba3be94,0xda333a5774d34d28,0xe7a51a5d46fa35d1,0x5f4a286fa5d42fd2,0x8d289f9e97694654,0x4e1f4a265f1519e8,0xc7277af3ca68b29d,0xad467b29e6c1be93] := by decide +kernel
theorem a14 : Q 112 [0x1196,0x5571955071965071,0x58ac56331544c663,0x2ca0e33249195644,0x206e33358ca26332,0x4675915124914914,0x1215ebc2d0f85b70,0xb6ce67b84a70a2c9,0x49a2512924fba481,0x485254a89c8a2722,0x89c4a3ca54941a48,0x9976772c734aa40e,0xcb1295cb2c4ad72c,0x2a65179a2db46d6a,0x33da3a305a2d109b,0xa29ef02b33302aa8,0x30c8542a151a8673,0x215028140000c10a,0x48840a8902a14919,0x814002c295280192,0x14208508129e7257,0x9e4b6c96da8cf64e,0x8ed4592938aaabb8,0xac9155648ac37277,0xd4562aaa0e2aaaee,0x2aaa0e2a2b5dc577,0xb159158ac55541c4,0xe3c8ab22491586aa,0x9bd1586b8cc55941,0xc3554de21a762b0d,0x33fc14c5452978ad,0xb15b629ec56daf5f,0x46294c24e938cb2a,0xb8caa838cb3338ac,0x562b196507155537,0xad8cc66332491956,0x3315ca06e3319d55,0x719c4c6649ac8cea,0x249198ae9198c830,0xb19857af0c05e12,0x9c2db399ee15ebc2,0x53b7e7adb77789db,0x277f6381b73b9db7,0x8f5b8db2eef120a,0x38906d479ca9283d,0xb18de06d05838117,0x2b8e06dce838121e,0x541b7138ec6a7b50,0x6d06d045b6b60b36,0xa0c17b30594c176b,0x519ed47a30594c16,0x11f05a75d3acb1bd,0xaaa0d32954aa541,0xd5339d6506a95536,0x9d42a4902b3aa9ce,0xdaa54e82ec2c6f42,0xe74919a1520416b3,0xb6e40aceaa71c9d6,0x750a099dd6773b6a,0x73ed723da53b5b6a,0x3627a8f47694edf9,0xebaa71f50dcaf50d,0xea1b95eb0b8d82cd,0x7a86e57aaae37a9a,0xee7a9acd61b95eb3,0x38d9ac372b55b05c,0x372b8ddcc361b95a,0xac372b39c6c07630,0xdcaca4f0275efbff,0xe26f01f5efaf5d7b,0xf1375ef94dbbf34f] := by decide +kernel
theorem a15 : Q 120 [0x1999b28301aed941,0xea3395b05d955eaa,0xb65064f228cd985b,0x20352bb3a8ce56ce,0xac93c8b0bbab3ab2,0x82f245859d59245d,0x75275875e549fcb3,0xbdb6fb519ef95ebe,0xed17ca4d24a474a5,0x4a544cbc92d28654,0x9132ec4271b3f7e5,0x8e6b552a52a1192f,0x1cb4a8d7915915a5,0x45c6837912582d1d,0xde4500e565e39a32,0x341b95979601a0d8,0x8de6237da8cf6236,0xbb88ca6da74588c2,0x9e2351f8d46a146e,0x351086e56351086e,0x16058467886c6a00,0x2102102e2143280,0x58502882cfce808,0x40844b882a10890a,0x124d0e1138da4b1b,0xd1221425517cabcf,0x95f6a33dcad7794a,0x71b45ca939acd61a,0xe4513c86b9198ec8,0x843586e573581b9a,0xa961ae1acd71535c,0x86b35a09c486b919,0x8ac8a46622dc8cc3,0x5ab1302839885677,0x9b2fd46cbffdb2fd,0x46cbf6bbb2fca6cb,0xf5fbb2bd272450fc,0xd6285e435c8cc507,0xc884d61ae1ae4559,0x90d66b3e3890d61b,0x95cd606e6aa586b8,0x6b35d8e4359ae172,0x29646622dc8cc35a,0xb13028398855f79b,0x2fdf6cbf51b2fd46,0xcbf6bbb2fca6cbf6,0x97b2bd27aeaa07d4,0x37a86e57a86dd7ab,0x1bc1769acd61bd66,0x72b447eac3a19ccd,0x66bd4d6d3fd4d6eb,0x35c4c166b0dcac36,0xb0d82da7e1b39b0,0x7c17632abbcd7bef,0xb519ed7be8b5efb5,0xdd7be537b7a4d86c,0x34ffb0e96c39daaf,0x76c6f89c4e96c36c,0x3cad86e389c4d877,0xb89eee273b6e7d2d,0xc74bddcaca9ef386,0x3bed467b863a2d9f,0xf19f72fa4e2b1592,0x2aac9224fb88ac56,0x2aaaee2aaa0e3315,0x5ec564562b158ab3,0x21a24922aa2b0d71,0x98cc551205914105,0x29b8adb15b629ec5,0x6d94f462a2c27e93] := by decide +kernel
theorem a16 : Q 128 [0x21758de,0x555060d6150eaaa,0xb70a835815e642a2,0x102801d00609db43,0xb0b1bc0bad4ea749,0x1981443080952801,0x9239b8411a5c216a,0xabed5e7daa3b5b6a,0x35194f476b1fed49,0xcd606e48aa790d70,0x570d70572211535a,0xe06e1ad4b037036,0x1b86b8ac35c56435,0x890d71586b8ac8a4,0x662a8b70d7198aa2,0xdc358858f79b2fd4,0x6cbffdb2fd46cbf6,0xbbb2fca6cbf5fbb2,0xbd26aa0d5a1aaaaa,0xa9f54d62b655b5d6,0x556abacb6e35686a,0xd0e866b559562673,0x54d6ab2a96d56552,0xd9ac564b0ef3f1a8,0xfc6dbf1a8ca6e4ff,0x1afdd80e93926bac,0x53bc8cc01a99d4af,0x2252389144f0d735,0x8ab3220dd38e8171,0x21e3e4662aa175dc,0x9aa90c54b9aec735,0x8c9ae17151ea8753,0xfc0dcd54a218cc46,0x8f9198a07553fe05,0x6310afe5776dbed,0x467b6db6ca6bd729,0x94ca68b0aba4e6b3,0x59a86e57358c86e1,0x715d5070373552cd,0x649aeb359198cc88,0x4915664675407890,0x57233159148cc44c,0x8ccd556181442200,0xd46037980df67374,0xb80daee032980da5,0xf2a4f5d54efa86f5,0x19cac37acb09acd6,0x1bd5072b0deb3395,0xa01ce66b35d8f535,0x9ac37aca6b0d86e5,0x72b60b86d561b95c,0x6030d86e567301b2,0xc061b2b7bcd7befb,0x519ed7be535ef94d,0x7be8be9a4e6b3586,0xb9ac0dcd54b35924,0x9ab3358cc884919d,0x646753ff89057206,0xe06e4526b11326b3,0x5d556006211006bd,0x701b43c06fb399ec,0x6d770194c068b95,0x27359ac537cd66a1,0xb95cd606e6aa510c,0xd64533c9a86e5726,0xa1b9dc8a51246599,0x19d4fee248648628,0x3e4526b11326b35d,0x58de0910880352f8,0xe3fe037da8cf603,0x6bb80ca60345ca93] := by decide +kernel
theorem a17 : Q 136 [0x1ac2a150a8,0x8555d81554183581,0x5e642a0002102818,0x286510c20248a006,0x4a102102a2500dd6,0x13a240a8284212ac,0x3e55e7cafbf589f2,0x94e5d188d8ff2a4e,0x2aaa0e4562b15923,0x315a22baa0e2b198,0xaa962b158ac55558,0x3c561ae1ae331556,0x8762aac921a24922,0x922820a5b715462a,0xbfc57478aa329e8c,0x55fbda938ac562aa,0xc564922115d50715,0x8cc5513158aab0d7,0x24344562aad0e2b1,0x986b8cc355898141,0xce4914914105798a,0xa315d1e294c551b2,0xff462afdd95e938a,0xc5648aab248959e2,0x2a2b5dc5633155ec,0x562aac562b248689,0xf2f158cc551cfe2,0xb0d70d7198aa2187,0x6450414b4e2b6c56,0xd8aa315b6bd7d18a,0xbf70bba4d55506aa,0xaadf75956d563baa,0xa754faacaa83b55a,0x1ab435544eab2aa0,0xfed555eeaef65557,0x3bacaa69f24564b5,0xe59f519edb6e8f81,0xfb8bca6e7729a2c2,0xde939acd648adf90,0x56ac8843586e7735,0x86b0dcee2baa0e06,0xe6aa581b81b0dc35,0xc8cc56435892435c,0x56452450e7198aa2,0xd8398859779b2fd4,0x6cbffdb2fd46cbfd,0x1b2fca6cbf5fbb2b,0xd271935aae32aa0e,0xacd6ad78ac15aae,0xb8ac662aad82b8cc,0x6648ec82b564420a,0xf555c666b1944cd6,0x6bac920ac4924524,0x50439af5ed6879cd,0x46736d9cd46735eb,0x9cd176a4d4b6eed1,0x292b559eac749029,0x3b6ab65dda24105e,0xb72289d6a3ca549a,0x1a9654b6772c2a55,0x2076588695cb2c5b,0x46bcb0a9905bcc16,0xa305ba3d46a329e8,0xc168b05859c16abf] := by decide +kernel
theorem a18 : Q 144 [0x2aaaaaa0d,0x55daa831586d957d,0x5a380d55556eaaed,0x575a8dd5655477fa,0xa8ac56caa83f4c6b,0xb15dec570b6556aa,0xfde4c723655f456,0x2b3035e7b6df7033,0xdc0db6bd7d1c0da5,0xe207498318542a05,0x55060c6037990a80,0x501818201fa03a2,0x10e809239d003275,0xc0a2102eb53a80,0x648cc0a8201843d5,0x9bfa5cf6dbefd627,0xfadbf7462363ffa9,0x3145018b08b68a28,0xa0316116d1617611,0x49751be48b08b6ba,0x48cc526124670930,0xf2b2fe4b8eeef7db,0x89cf7ce8f768be5a,0xde493ead1c994905,0x932db2928da8d744,0x944994905da89289,0x28ca8ca8ca8ca8ca,0x3b69bb6df6a36278,0xedaff7363f8ec3fe,0x3b63392e3279f567,0xe4f32b4c9e417732,0x79249f4994905928,0xf23b2467c863e5b6,0x5251b519e8928f24,0x8ce524176a3c928f,0x3ea8d1951e654799,0x5968ca8f20bdda3c,0xf25371f2b37e5a7c,0xdcf91dacbda6fcf2,0x21f69bac3d55ea2f,0x4f3dcd39e8c71df2,0x3b5e3f2c8f69b8ee,0x6d3f1d9d1dc63b5f,0x7ac9d81f73698ecd,0x5ed31daf1da6cf71,0xdb4c76befb9affc7,0x65358fc35c562b15,0x81b5577195507198,0xaa960ae49206e330,0x36ac884d75924158,0x9248a40dc666b036,0xcd0c00e0b228218d,0x7ae636879cdf6633,0xd98ca6635eb98d17,0x2a4d245b4a544a40,0xa50caa5952d82796,0x152a903b2d2a554a,0x89c8ef6d71be4513,0x854646952507965a,0x542bcb0a9911bcc4,0x6fb219ec465311e8,0xea68b11861c46b17] := by decide +kernel
theorem a19 : Q 152 [0x116ef158ac5633,0x155ec0dc8038cb30,0x362b82b8bd123b03,0x71992449b89248ca,0x81b81b8ccd632890,0x2c8a08635eb98cbc,0xedb7d98cf6636d98,0xd7ae6345fa9345b5,0xea27d45b5e83535e,0xa01fa95aa556a5b2,0x49f2c2a552075b91,0x3bd4a92bb52a2410,0x5eb7228c64c8f7a8,0xf2952507965bd42b,0xcb0a9921977db6fb,0x219ec86db21e8ea6,0x8b21885c86b572da,0xb3d58e5b5b7a91d3,0xef534efa47c87e90,0xfd2d96ea64369f90,0xcb6e32196d06e32d,0x96ea6432196d6cee,0x32196dd6e3e1d4cb,0x6432d90cb6432d90,0xcb6db7da8cf6dbd9,0xaf5f465345889c41,0xeb5f5a7eba8af50d,0xd0f55586e77a86f5,0x961159ac372bd506,0x1bd437aa45ce66b1,0x5aef5418af50deb2,0x8ac36ab0dd0e5e43,0x73b0d86e59d86c06,0x1bc1bcdb6fb6939e,0xf06bd7c1af5f068b,0x69a4d14486b5f444,0x68c6d14791d84c76,0xbe72988c16234426,0xb48784d1098ed1e,0x4263b47911a31b05,0x84d1098ed17184c7,0x68b8c26230988c26,0x3b11b4c263b11b4c,0x2623098ec46d3098,0xec46d3098ec762e7,0x71f2b575a7f2d3e6,0xe7c8ef96b7b19c76,0x53633ac5d57ea3f4,0xf7dcd3ae9071df23,0xb29f3c369b8ee6d3,0xf1db8c765371b03e,0xe6d31db4c76bc769,0xb0fc76d31dafbda6,0xbff1d975d26cb233,0x6506caacc6ceacea,0xc9229acd7ab3ab2e,0xb398aeb35aecd743,0xd616caaf555b2eb4,0x1b61ce7c8a3335b3,0xab249af5d49d61d5,0xc6f3617bed85e535,0x19ed85fa3617a2dc,0x6930630a81406830,0x6301bcc854000500,0x302818201fa03a21,0xe80923dd0032750,0xc0a2102eb53a806,0x48cc0a8201843d59,0xffabcf6dbefd627f,0xadbf7462363ffa93] := by decide +kernel
theorem a20 : Q 160 [0x9226548158,0x8680692b9d4a8869,0x6c97fcb0a95481c2,0x3cbd52a24109e11a,0x31fb23cb2dea15e5,0x8505921981db6fb2,0x19ec86db21e8ea68,0xb21893c86db002a7,0x3758018161030463,0x2dad9c0318540744,0x21d0124bba01502a,0xabb06302bcc8540c,0x9d4630288418f5a9,0xd463f6468231840b,0x65ff6dbecb6b972d,0xb13cb6db2de8c86c,0x7f2da4c514541c0f,0x8628ccc62c22da29,0x323718a2ccc575c2,0xec2292ea5bc914c6,0xbb15770cac585daa,0xb1507098ed77d918,0xa498c991c3ec2e35,0xe7b6df6e35c7a8d8,0x9ee3d1b4fd8fee34,0x9924fae326524164,0xa248cd1e4941ca5b,0x94946d4b3a24a323,0x25d72920bb512506,0x8f24aed1951951e6,0x59da32a23395563b,0x69bb6df6c473d8ef,0x47736978ec46e3b5,0xc3c935d606c57222,0xd8915bf057358a77,0x9198ac895f12482b,0x8aeabb9355057057,0x57ac2e0ac577b8a,0xeabb81b9aa944322,0x82b8cc557a0c621c,0xcbeedb7d9ccf6736,0xd9cf4673299cd165,0xb49c65941c35c666,0xb1944c6646633199,0x232ac88482b91991,0x56529e20b037359a,0xc666b15650600605,0x924524504857af0b,0x43e17dc253399ee1,0x6bbc28b2526cb30b,0x6506c8cd6eeceb33,0x67564914d66b56be,0xaca0f565d7334a39,0xcc5199ad766ba1eb,0x2b6557aaad975a0d,0xb0e73918a3335b3a,0xb249af5d49d61d4b,0xdef3617bed85e535,0x19ed85ed77617a2f,0xd693249f49949059,0x28923347925072db,0x2928da93f4494646,0x4a0e524176a24a3c,0x92bb465465a1a3cc,0xb3b46544672aac76,0xf36dbed7ce7b1de8,0xee68b1d88bc76b7f] := by decide +kernel
theorem a21 : R 168 6 (p [0x106835dfa0e563,0x355a0f919badd72b,0x41aad06d87e5d6cb,0x75aad07cbad5743e,0x596335598bde6ccf,0x7da8cf6bc729b33d,0x16bc749c562aaa0e,0x2a635dfc5633155e,0xc562aac555900722,0xf448ac562b248689,0x248aa8ac15c66331,0x544816450415b629,0x89c584b8a7b15b7e,0xe8c545fa938ac562,0xb22aac9225b788ac,0x555583c5576ebaf8,0xac662abd8ac562b1,0x556872486aa99f12,0x491551586b8b9f8c,0xc5510c3b22820a61,0xf15b62b6c53d8adb,0x5ebe8c545895d272,0x40deb2488b62457b,0xc15c35c54bc8cc56,0x44cb892482b50570,0x562bbdc15c15a944,0x3229198aaf418c43,0x9985db6fb399ece6,0xdb39e8ce6db39a2c,0xb693922b03719660,0xae488b622e9e2b22,0xbbe0ae2e7e49131e,0x24562b198aaf60ae,0xae48ca82b82b15d,0xee0ae3289063917b,0x439983db6fb39af,0x5ce67b39b6ce6bd7,0x39a2cb6936596576,0xcaac56ceb0b67564,0x915999b283159af5,0x6756530e73358ad7,0x6caef555b2832796,0x6162bbdb22b64915,0xeba92e37d61d6c6d,0xf6dbeec6bd76939,0xeec6bd7b1a2dc693]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk B p11u2d1 p11u2d2 174 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem a0 : Q 0 [0x38f926fe5a7cacb,0xf23be499c764bfcf,0xdbdc95c93c91d65,0xc8fc8dc77d31db67,0x917913b4dc6b2ebe,0xedeeb7eb7eb2ed31,0xdb4c76aeed321f1d,0xb7b8ed67d65d6bc4,0x5db9db6fb519ed61,0xf46536df02701f6d,0xb6fc6eb75ae3ba7c,0x87aef86eb2175db1,0x3dee66bb71c8f16c,0x7ebb74fc5e2d77f1,0x733c5907faf16c4e,0xd4eeb5c799ad7bad,0x71d89dd73375b7ba,0xdfadfccf16e36278,0x1b23887bcdb6fb8a,0xf51c57c23cffe8e2,0xbd8be7fd2743a190,0x3d0d76ebf43e1dee,0x770ba1b4d978bc5a,0xedd3e86c7ed2f438,0x5d0de7da78bc5adf,0xd0d71d89f16c8f43,0x69e2da701ebb75fb,0xdbafca7b4ef78385,0x87fcebd3fcd7d73c,0xe7d3f94e49f474fe,0x5300ff9b8f91ffe5,0xa7cbc7f23be47dc7,0x6aefc8f7f4c79fa6,0x3bfeb6071d71cf1d,0xf23b6cff5b1fb4dc,0x6f1eb2e3b718ed5d,0xdbdd6fd81da6d36a,0x76a71db4c76b3ef1,0xeb5e1eef3fdbed46,0x7b817d194d1702e0,0xf02e53687658e3c,0xeef6ebf3b5afbdb5,0x7ceef73b69b2d63f,0xd6d2e37f3be1b4bb,0x43deda1c6dda6cb6,0x275bf95ae3b13cae,0xf72b69b13ded6bef,0x6ebf7bbdb4da9da9,0xf06d2e1def36dbed,0x467b927587927587,0x92745c1ba4d56ab1,0xaf55b4bb2e76b5ea,0xbe1cee03d56d365b,0x23b23b4baae76f4e,0xab63f9daad8ffa6c,0x8f8364768770f55a,0xe3b43aadbdd91da5,0xda9e16ebed2f0b69,0xb4bdcde9da9c35db,0x9ea1df6a35ff8377,0x2fa8729d43ad3c1b,0xa4d9fde634f3ae33,0xe32eb3ef318f798c,0x3b5fb57e2bacfe23,0x8bfbcc5dd5fc5bc5,0x9c57c55dabc53c51,0xc4fc4dc4bca6b3ed,0xb12711f6af67f117,0x10f57729883a8dab,0xc3fc3dc3bc39ca61,0xbebdeaee1aeaef2b,0xed5f2ae19e18e17e,0x530b70af0a709f83,0x70978df80f08f087,0x7f4983b94c1bc19,0xc17c15c13c11e37c,0xfc0de05d272eecc,0xf02e539776dc1b81,0x7c6fe3381380fcff,0xa4e05ca602ea38df,0xf81700783749c0,0xb94e0de31e37e55e,0xdd2702f2bf1be53] := by decide +kernel
theorem a1 : Q 8 [0xd,0xf2b42741f697417,0x40f69770f4073ff6,0x97959fb9f7ac79f3,0xb43b1fbd3b4bb439,0x879c3983f4d77d63,0xcabca1d63dc3cf7d,0x6fda5da1c93d77da,0x5de9da5fa63bed2e,0xd2eb5ed2e7aee9e7,0x9fd36cf58f6af58f,0x69715f79fedf6a33,0xd94dc9ca65329a2c,0x13d2683e1a0f8683,0x419e3a0da1cefd56,0x833b73afc5adfa0d,0x8fd56b5e8363ff5a,0xbba0f878bc5b43b1,0xfbd3aad0710febc5,0xaefe2d5683247c5a,0xae87eb68719aac55,0xde72dedb96f6da8c,0xf653d1cb7a2c11d2,0x683e1a0f8683419d,0x3a0da1ce7d56c7e8,0x373739738fc5adfa,0xd8fda1d8fda9e43,0xd06c7eb6f01e8363,0xfc5e2da1ce1d06ab,0x63f5af5b7c5953e2,0xd56c7e8388723fc5,0xaad8fe86f3e3aed0,0xe337bf55b1f8a7ec,0xe5bca72dedb51c23,0xa8f472de5303ff99,0xbfb9b9bbb9b9b79b,0x39af9ab9a79a399f,0xc4399b997c43993c,0x4398f98b987983c4,0x397796394f93f91b,0x9078e78db8a3bcca,0x68b29dad467b29e6,0xc0dd26e3e4bff969,0xf373e477c8edb3f9,0x2f7e9adbf4fd6c0e,0xb6e5dfeb67f74f69,0xb8ee6b6e3bf58edb,0x3dbdd6fd81da63b6,0x98edb3da6d4e3be9,0x8ed67ee6f4eaee5c,0xe27ef329bed467b8,0x1772f8df45c0ba4e,0x5ca633e1bad71fc,0x65beeb2d775b2c66,0xc8eebe4678b5bfc5,0xba7b2d9fdabcb3f1,0x7c36475afc5b1fe2,0xf16bbf8b647c5963,0xfad9fdd3d978b647,0xc5f4f16c8f8be597,0xe364713779cbbb6d,0xb748ea33dcbbe8f1,0x7d172eeccebbecb2,0xbfbdb13ded89dabd,0x97c3627bdb4d96c4,0xe56eb1e55ebbec4e,0xe1ebbec7ec4e54e5,0x3ed365b13adfb67b,0x13b13b4d89d89d89,0xda6c4ec4eb5ec4ee,0xbed35776276af6d7,0xc1893bcdb6fb519e,0xe0df4706e5329a2e,0xdd2652eeb75947a,0xef86eb5dcae17335,0xdb8e478b63fc5b1f,0xe2f1650f8b99e2c9,0xfdc78b99ad7bad71,0xdc64eeeb5c76275b,0xf6cf99badc6eb99e,0x2dc72b81b2388fbc,0xdb6fb8af51c57a8c,0xa6fff15edbe05e93] := by decide +kernel
theorem a2 : Q 16 [0x3ad59d77c35c75,0x1f4ff99aed3dd3bd,0x2ddd68ce8beeb5bf,0x55f63f4273c7999d,0x39b797f96b95fbae,0x66eb5c726f7590ba,0xabb57aa7aa3ccd6b,0xdd6b8ea7e4bea6ea,0x5f332071ff1c7818,0xd78cf8cbb6df6a33,0xdb6db6b0fa329a2c,0x29d268363f41f0e7,0x6d4e83e1aad6bd07,0xc3e549d07c341a0d,0x77c35c79daad5683,0xe466bb75a0fa0d56,0x83367e5d77b5dc2d,0x7caed5743e67723,0x55acfa8d67de6db7,0xdb67c2394f46b3ed,0xbe13e9395cad47e7,0x73b5af5afbdceda6,0xcb58f45769741768,0x7bdb87b43b1fdeda,0x1cd7da6cb62795b1,0x3b57cad6fef72b69,0xb13deef6d3bdb57d,0xed6bef6ebed3577c,0x1b57e0da5c63de7f,0xb7da8cf724fa3927,0x29c93a2e0dd26a2e,0xa1eabe1ded6fd57c,0x39dad7aaf87ca83a,0xad6be16334ff55ce,0xd6bd6be76abe4669,0x1e89e81e77f3b39f,0x357e4677b85cee17,0xcdee773be676cb65,0xac3ac38c3b5fb6df,0x6a33d94d61ca68b0,0x9749b8f94f74efe5,0xa7cdcf9e52bd29d2,0x1d11cfdcedee672e,0x69e3be476d9fcb1f,0xb4dc7736ef1db8c7,0x64bee35bfb9b4c76,0xd31dabbb4d39c76d,0x31dacfb4d6bc5fde,0x6db7da8cf653d194,0xd1611e10e9be9af2,0x34cf19ae3a63a5f8,0xcf86cb6af19ad7ee,0xd6bc67c3918cd2dc,0x66cb19eec67ca57a,0x53a3fa1f9f79d7ee,0xce3cd1f919b2e47b,0xb7e7e499e47bb65f,0x23eecbe59693e92e,0x2eeafedb7da8d7fc,0xa7a329b1783fa4dd,0x6eb75aedd6b7ebbe,0x1ac7a47ccd7690e8,0xff8b74f74f58fc5b,0x23e2cc7fa78b627c,0x5ccdd6def8b99b87,0xe2dc3e66b5eeb807,0x5c7c3f81b67e2db3,0xd91f17d358ff1b23,0x8b7bcdb6fb8af3dc,0x5794ca7a38af4582,0xfa4d1df86ebe1a37,0xbad19d17dd68ae89,0xec8eeb44743f4374,0x2f6a790fc5b1fb23,0xad7e2d8fd6dd5df1,0x6e9f8b74f74f3e7c,0x5b23e2cc5d6df165,0x6f8b647c592be2d9,0x1f163cfebf1b238b,0x3bcd46a36db6d46a,0x329e8ca6b4e0ae93] := by decide +kernel
theorem a3 : R 24 2 (p [0x41ae3f0dd68,0x395c2d568371c8dd,0x68ded0e8355a0cdd,0xdc7e32df75adfaed,0xd3e66e1f0b7a755a,0xd7a0e99f875ff036,0xcf91b3faef94baad,0x6e3f1aae86e3687,0x19aad9fde6537db3,0xf94d467b29e8d9fd,0x1616e9375adfa0f8,0x72b5c76af56f41f0,0xd56b5e83e1f301e8,0x35c741ae3f0d59d0,0x72b19aad07c8cdd6,0xeb95a0d5683737e5,0xd6cb75aad07cbad5,0x743e5963355b3fb6,0xc69e75d9fe91d467,0xb29e8d9fd1615e93]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk B p11u2d0 p11u2d1 26 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem a0 : R 0 1 (p [0x33c31c2fc,0x2dc2bc29d2dd1bc2,0x7c25c23c21c1fc1d,0xd2dc1bc19c17c15c,0x13c11d2ddebc0fc0,0xdd2dc0bc09c07d2f,0xc05c03de6db7da8c,0xf653d194d1600e93]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [16, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (11533634859558065476 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127861__k14

open PEqualNP.Outside.V_meta_127861__k14 in
theorem PEqualNP.Outside.V_meta_127861__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11533634859558065476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11533634859558065476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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
