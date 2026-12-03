import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127217__k13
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
def target : Nat := 18086221013971315327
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
    have cert : Matrix.binateCliqueM (rootState 8 u).words 53 (rootState 8 u).bin = true := by
      change Matrix.binateCliqueM roots 53 8 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [8, 9, 15]) run (by decide +kernel)
    have two : successiveDrops target 0 [8, 9, 15] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0x23) (L 0x130c714) (L 0x2fac800) (L 0x2cf2880) (L 0x704850) Z Z Z) (N (L 0xa3) (L 0x117) (L 0x67) (L 0x75d348) (L 0x1aedb24) Z Z Z) (N (L 0x2b) (L 0x716400) (L 0x2400804) (L 0x2796404) Z Z Z Z) (N (L 0x2796480) (L 0x45) (L 0x38c1300) (L 0x241) Z Z Z Z) (N (L 0x704800) (L 0x2400824) (L 0xc124c0) (L 0x135c718) Z Z Z Z) (N (L 0x1b) (L 0x2faea88) (L 0xdb) (L 0x27cce18) Z Z Z Z) (N (L 0xe18704) (L 0xf34c50) (L 0x2c71840) (L 0x2f7db24) Z Z Z Z) (N (L 0xe3) (L 0x70d348) (L 0x70ca00) (L 0x8d) Z Z Z Z)) (N (N (L 0x13) (L 0x12b) (L 0x15) (L 0x2f7db64) (L 0x714800) Z Z Z) (N (L 0x53) (L 0x187) (L 0x1365840) (L 0xc51840) (L 0x2618704) Z Z Z) (N (L 0xc3) (L 0x14b) (L 0x241470c) (L 0x27cc70c) Z Z Z Z) (N (L 0x1b65840) (L 0xe18714) (L 0x31) (L 0x716450) Z Z Z Z) (N (L 0x47) (L 0x3acd344) (L 0x1be78c0) (L 0x1386880) Z Z Z Z) (N (L 0x1a3) (L 0x147) (L 0x133) (L 0x27cd344) Z Z Z Z) (N (L 0xab) (L 0x38c2400) (L 0x2fecf24) (L 0x38c5304) Z Z Z Z) (N (L 0x223) (L 0x786880) (L 0x70d340) (L 0xaf) Z Z Z Z)) (N (N (L 0x43) (L 0x303) (L 0x714c00) (L 0x85) (L 0x796400) Z Z Z) (N (L 0x93) (L 0x1b2ca08) (L 0x275d344) (L 0xf24850) (L 0x26cd304) Z Z Z) (N (L 0x2796400) (L 0x716410) (L 0x2fadb2c) (L 0x2a8d304) Z Z Z Z) (N (L 0x4b) (L 0xb3) (L 0x51) (L 0x72ca08) Z Z Z Z) (N (L 0xf2ca08) (L 0xf2db64) (L 0x2482824) (L 0x13c78c0) Z Z Z Z) (N (L 0xf) (L 0xe79a48) (L 0x157) (L 0x27cd348) Z Z Z Z) (N (L 0x243) (L 0x734c10) (L 0x19) (L 0x3acc704) Z Z Z Z) (N (L 0x213) (L 0xe1870c) (L 0xc10704) (L 0xb7) Z Z Z Z)) (N (N (L 0x7) (L 0x2796410) (L 0xa0c714) (L 0xf3) (L 0x796410) Z Z Z) (N (L 0x17) (L 0x1a49304) (L 0x27a6880) (L 0x1344800) (L 0x2cf0800) Z Z Z) (N (L 0x63) (L 0x153) (L 0xeb) (L 0x38c2480) Z Z Z Z) (N (L 0x10b) (L 0x127) (L 0x10f) (L 0x75d340) Z Z Z Z) (N (L 0x33) (L 0xc1470c) (L 0x275d304) (L 0x1b678c0) Z Z Z Z) (N (L 0x1345840) (L 0x29) (L 0x197) (L 0x27cda48) Z Z Z Z) (N (L 0x207) (L 0xf2c800) (L 0xe7) (L 0x1d) Z Z Z Z) (N (L 0x70d344) (L 0x1a49344) (L 0x2784800) (L 0xcf) Z Z Z Z)) (N (N (L 0x103) (L 0x18b) (L 0x323) (L 0x145) (L 0x796480) Z Z Z) (N (L 0x143) (L 0x5b) (L 0xc7) (L 0x1345800) (L 0x2fa4800) Z Z Z) (N (L 0x3acd304) (L 0x1304800) (L 0x121) (L 0x3acd300) Z Z Z Z) (N (L 0x714c10) (L 0x75d344) (L 0x1a7) (L 0xa0d344) Z Z Z Z) (N (L 0x183) (L 0x6b) (L 0x27cd30c) (L 0x2410c70) Z Z Z Z) (N (L 0x20b) (L 0x73) (L 0x22b) (L 0x27d2400) Z Z Z Z) (N (L 0xa7) (L 0x1a78e18) (L 0x11b) (L 0x2d) Z Z Z Z) (N (L 0x278d30c) (L 0x38cd304) (L 0x2786800) (L 0x19b) Z Z Z Z)) (N (N (L 0xb) (L 0x1c3) (L 0x71a688) (L 0x149) (L 0xf70c10) Z Z Z) (N (L 0x123) (L 0x141) (L 0x1ab) (L 0x1345850) (L 0x2fb6c24) Z Z Z) (N (L 0x107) (L 0x27cd304) (L 0xf34800) (L 0x1f) Z Z Z Z) (N (L 0xc71840) (L 0xc12484) (L 0x253) (L 0xf26880) Z Z Z Z) (N (L 0x278d304) (L 0x135c714) (L 0x2faca08) (L 0x275d30c) Z Z Z Z) (N (L 0x57) (L 0x8f) (L 0x70c800) (L 0x2aadb24) Z Z Z Z) (N (L 0x1870c10) (L 0x9b) (L 0x181) (L 0x39) Z Z Z Z) (N (L 0x1b24800) (L 0x37) (L 0x278d300) (L 0x1b3) Z Z Z Z)) (N (N (L 0x203) (L 0x2fadb24) (L 0x130c718) (L 0x163) (L 0x1acd304) Z Z Z) (N (L 0xf34c10) (L 0x2786880) (L 0xf34c70) (L 0x1345870) (L 0x3ac9300) Z Z Z) (N (L 0xc12480) (L 0x2882410) (L 0x1b65850) (L 0x3f) Z Z Z Z) (N (L 0x113) (L 0x130ca08) (L 0x30b) (L 0xf7db64) Z Z Z Z) (N (L 0x403) (L 0x1b2cf34) (L 0x38c2404) (L 0x27cc714) Z Z Z Z) (N (L 0x70ca08) (L 0xcb) (L 0x70da48) (L 0x2acd304) Z Z Z Z) (N (L 0x25) (L 0xd7) (L 0x24b) (L 0x61) Z Z Z Z) (N (L 0x193) (L 0x724800) (L 0x27a4800) (L 0x1d3) Z Z Z Z)) (N (N (L 0x83) (L 0x4f) (L 0x1b64800) (L 0x714c70) (L 0x1acd344) Z Z Z) (N (L 0x27) (L 0x2f) (L 0x1b65870) (L 0x278d324) Z Z Z Z) (N (L 0xf24800) (L 0x2cf38c0) (L 0x2fedb24) (L 0x91) Z Z Z Z) (N (L 0x87) (L 0x283) (L 0x313) (L 0x130ce18) Z Z Z Z) (N (L 0x8b) (L 0x27cc704) (L 0xd) (L 0x27cc718) Z Z Z Z) (N (L 0xd3) (L 0x716480) (L 0x714c50) (L 0x2c24800) Z Z Z Z) (N (L 0x97) (L 0x343) (L 0x281) (L 0x7d) Z Z Z Z) (N (L 0x49) (L 0xe1a688) (L 0x2a8a618) (L 0x2a3) Z Z Z Z)))⟩
def E : T8 := (N (N (N (L 0x8888888888888888) (L 0xcccccccc88888888) (L 0xf7f77777f7f77777) Z Z Z Z Z) (N (L 0xffffffffaaaaaaaa) (L 0xf0f0a0a0f0f0a0a0) (L 0xffff8888ffff8888) Z Z Z Z Z) (N (L 0xfffffffff0f0f0f0) (L 0x8888000088880000) (L 0x5555000055550000) Z Z Z Z Z) (N (L 0xfffff0f0aaaaa0a0) (L 0xf0f0f000f0f0f000) (L 0xf7f7f7f7f7f7f7f7) Z Z Z Z Z) (N (L 0xffffffffff00ff00) (L 0xf0a0f0a0f0a0f0a0) (L 0xffffffaaffffffaa) Z Z Z Z Z) (N (L 0x8888808088888080) (L 0x8080808080808080) (L 0x3030f0f57575f5f) Z Z Z Z Z) (N (L 0x8888888800000000) (L 0x7700770077007700) (L 0xcccccfcfdddddfdf) Z Z Z Z Z) (N (L 0xffffaaaaffffaaaa) (L 0xffffffff00550055) (L 0xffff7070ffff7070) Z Z Z Z Z)) (N (N (L 0x5555555555555555) (L 0xf0f0fffff0f0ffff) (L 0xf8f80000f0f00000) Z Z Z Z Z) (N (L 0xffffffff) (L 0xf8f8f8f8f0f0f0f0) (L 0xfffff0f0ffaaf0a0) Z Z Z Z Z) (N (L 0xffff0000ffff) (L 0xf8f88888f8f88888) (L 0xaaaaaaaaa0a0a0a0) Z Z Z Z Z) (N (L 0xaaaa0000aaaa0000) (L 0xfff0fff0fff0fff0) (L 0xfafaf0f0aaaaa0a0) Z Z Z Z Z) (N (L 0xf0f55555f5f) (L 0xf0f0f0f080808080) (L 0xffffffffaaaaa0a0) Z Z Z Z Z) (N (L 0xff88ff88ff88ff88) (L 0xf5f5f5f5f5f5f5f5) (L 0x5050f0f55555f5f) Z Z Z Z Z) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xccddccddccddccdd) (L 0xccddc0d0ccddc0d0) Z Z Z Z Z) (N (L 0xffffffff88888888) (L 0xffffffff88880000) (L 0xffff888888888888) Z Z Z Z Z)) (N (N (L 0xf0f00000f0f00000) (L 0xfafafafafafafafa) (L 0xf8f8f0f0f8f8f0f0) Z Z Z Z Z) (N (L 0xfffff0f000000000) (L 0xfafafafaaaaaaaaa) (L 0xfffff0f0ffff8080) Z Z Z Z Z) (N (L 0x3333333333333333) (L 0xfafa0000f0f00000) (L 0xaaaaaaaaaaaa0000) Z Z Z Z Z) (N (L 0xffff0000) (L 0xfffaffaafffaffaa) (L 0xfffaf0f0fffaf0f0) Z Z Z Z Z) (N (L 0x33333f3f33333f3f) (L 0xf0f50055f0f50055) (L 0xfffffffff0a0f0a0) Z Z Z Z Z) (N (L 0xffffffff55555555) (L 0xfffafffaffaaffaa) (L 0x33333f3f77777f7f) Z Z Z Z Z) (N (L 0xf0f0f0f0f0a0f0a0) (L 0xf0f5f0f5f0f5f0f5) (L 0xf0f50000f0f50000) Z Z Z Z Z) (N (L 0xf000f00ff00ff) (L 0x55005500000000) (L 0xffffaaaaaaaaaaaa) Z Z Z Z Z)) (N (N (L 0xfffff0f0fffff0f0) (L 0xfffff0f0ffff0000) (L 0xf8f8f8f800000000) Z Z Z Z Z) (N (L 0xfafaaaaafafaaaaa) (L 0xfffff0f0ffffa0a0) (L 0xffffffff80808080) Z Z Z Z Z) (N (L 0xaaaaaaaa00000000) (L 0xfafafafa00000000) (L 0xccccc0c088888080) Z Z Z Z Z) (N (L 0xf0f0f0f0fffff0f0) (L 0xffff5555ffff0000) (L 0xfffafffa00000000) Z Z Z Z Z) (N (L 0xcccc0000cccc0000) (L 0xf5f55555f5f55555) (L 0x555555555555) Z Z Z Z Z) (N (L 0xffff0000f0f00000) (L 0xffffffff77777777) (L 0x5757777757577777) Z Z Z Z Z) (N (L 0xfafaf0f0fafaf0f0) (L 0xffaa0000ffaa0000) (L 0xf0f50005f0f50055) Z Z Z Z Z) (N (L 0xf0f00000f0f0000) (L 0x707777707077777) (L 0xfffff0f0fafaf0f0) Z Z Z Z Z)) (N (N (L 0xffaaffaaffaaffaa) (L 0xffffffffaaaa0000) (L 0xf8f8f8f8f8f8f8f8) Z Z Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xffffffffa0a0a0a0) (L 0xffffffffffaa0000) Z Z Z Z Z) (N (L 0xcccccccc00000000) (L 0xfcfcf0f0fcfcf0f0) (L 0xddddd0d0ddddd0d0) Z Z Z Z Z) (N (L 0xfafafafaf0f0f0f0) (L 0xfffffafaaaaaaaaa) (L 0xfffafffafffafffa) Z Z Z Z Z) (N (L 0xffffffff0000ffff) (L 0xfcfcccccfcfccccc) (L 0x777777777777) Z Z Z Z Z) (N (L 0xcc88cc88cc88cc88) (L 0x50555555555) (L 0x7070707070707070) Z Z Z Z Z) (N (L 0xfff0ff00fff0ff00) (L 0xffff5050ffff5050) (L 0xf7f70000f7f70000) Z Z Z Z Z) (N (L 0xf0fffff0f0fffff) (L 0x7777777700000000) (L 0xffffffff55555f5f) Z Z Z Z Z)) (N (N (L 0xffffffffffff0000) (L 0xffffffffcccc0000) (L 0xffff0055ffff0055) Z Z Z Z Z) (N (L 0xccccc0c0ccccc0c0) (L 0xaaaaaaaa) (L 0xf0f00550f5f) Z Z Z Z Z) (N (L 0xff00ff00ff00ff) (L 0xffaaffaa00000000) (L 0xf0f00000f0a00000) Z Z Z Z Z) (N (L 0xfff0fff0ff00ff00) (L 0xffffff00ffffff00) (L 0xffff0000aaaa0000) Z Z Z Z Z) (N (L 0xf0f00000f0f0) (L 0x55555555) (L 0x50005000500050) Z Z Z Z Z) (N (L 0xf0f00000f0f) (L 0x505050555555555) (L 0x7777000077770000) Z Z Z Z Z) (N (L 0xffff5555ffff5555) (L 0xffff7777ffff7777) (L 0xfcfcf0f0a8a8a0a0) Z Z Z Z Z) (N (L 0x77777f7f77777f7f) (L 0xa8a88888a8a88888) Z Z Z Z Z Z)) (N (N (L 0x55005500550055) (L 0x5550555055005500) (L 0xffff555555555555) Z Z Z Z Z) (N (L 0xfffffffff0f00000) (L 0x77007700770077) (L 0xf0f77777f7f) Z Z Z Z Z) (N (L 0x5500550055005500) (L 0xfffff0f0f0f0f0f0) (L 0xf0f0f0a0f0f0f0a0) Z Z Z Z Z) (N (L 0xffff0f0fffff0f0f) (L 0x5555555555005500) (L 0xffff0055ffff0000) Z Z Z Z Z) (N (L 0xf0f0f0f0a0a0a0a0) (L 0x5000500550055) (L 0x55000000550000) Z Z Z Z Z) (N (L 0x505555505055555) (L 0x3737777737377777) (L 0xaaff0055aaff0055) Z Z Z Z Z) (N (L 0xffff) (L 0xfffff0f088888080) (L 0xffaaffa0ffaaffa0) Z Z Z Z Z) (N (L 0xaaafaaafaaffaaff) (L 0xd5d5d5d5d5d5d5d5) Z Z Z Z Z Z)) (N (N (L 0x7777777777777777) (L 0xdddddddddddddddd) (L 0xffff777777777777) Z Z Z Z Z) (N (L 0xf0f0f0f000000000) (L 0x3377337733773377) (L 0x5550555055505550) Z Z Z Z Z) (N (L 0xffff000000000000) (L 0xffffffffffaaffaa) (L 0xf5f50000f5f50000) Z Z Z Z Z) (N (L 0xf0f0f0f0f0f00000) (L 0x55555f5f55555f5f) (L 0xffff7777ffff0000) Z Z Z Z Z) (N (L 0xaaaaa0a0aaaaa0a0) (L 0x5005500050055) (L 0x55005f0055005f) Z Z Z Z Z) (N (L 0x5555555500000000) (L 0x5050505050505050) (L 0xaaffaaaaaaffaaaa) Z Z Z Z Z) (N (L 0xc0c0c0c0c0c0c0c0) (L 0xfffff0f0fffff0a0) (L 0xffff0050ffff0050) Z Z Z Z Z) (N (L 0xc8c88888c8c88888) (L 0xf0f08080f0f08080) Z Z Z Z Z Z)))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 16 14 (L (p [0x37ed3fb1,0xfec9fb2eec3eb57e,0x94fa97ea57ab6e9b,0xfa6f6a7ea17e85f2]))
def p9u3d2 := pageBank E 10 85 25 (N (L (p [0x1202,0xf90015fe8180bf41,0x5fa0a02d901017,0x88102bf20825f904,0x16dc8206fe4104fd,0x21805f25602f9030,0x17c8200be40005f9])) (L (p [0x1f,0xfd0506ee80837d41,0x81bda120ded0d1e7,0x68f837b4141b9a02,0xde50609fa8484fd,0x40c27ea0813f5050,0x9ea8985b521805fa])) (L (p [0x1212,0xbd25095e8284a744,0x84d7a8412bd01095,0xa8305b74242dba06,0x16dd040b6e8085b5,0x4181bfa120dfd030,0x6f682037b40079fa])) (L (p [0x4e,0xfd03053e82029f42,0x836fa0a0a5d01053,0xa85139f418257a12,0x12fd0012fe8184af,0x410257a0a12dd001,0x37e8010bf40425ea])) (L (p [0x2e,0xfd0602eec280f761,0xbbb0007dd0600f,0xac1807d61003eb00,0x8f506053e84829f,0x40c15fa080afd000,0xdfe8282b740415ea])) (L (p [0x6ffa0066fd060,0x1dec00f7f42409fb])) Z Z)
def p9u3d3 := pageBank E 9 160 34 (N (N (L (p [0xc0206fe,0x4000879f9001f017,0xe408081be10c0209,0xfa4180827e908020,0x9fa4000011e90c2b,0x13c800089df10c0,0x3015c9581005f200,0x6017e4000c05f90,0x4017e4000405e1])) (L (p [0x6047a,0x8000c11ea0004047,0xa8300c147a120405,0x3e8002436fa00030,0xdde8000039fa0c05,0x52e8280c15ba080,0x5056e8001437ba00,0x7056e4300414ea0,0x601057a8200415ea])) Z Z Z Z Z Z) (N (L (p [0x8010178,0x8300814f91202053,0xc4180815f9080205,0x7e4000837f90a020,0x56c4080815e10025,0x17e400084df9004,0x2017e4080825e10c,0x20b6e418082db90,0x8020b6e400000fb9])) (L (p [0x31bde,0x800187b7a00000cf,0xec0010cdfa000917,0x7e800146fba0c050,0x1cec00147bba0005,0x176e800180fba000,0x303ee800100fba00,0x11bfa8300c036b0,0x11efa800045dea])) Z Z Z Z Z Z) (L (p [0xc130b6a,0x4484c2da906130b6,0xa4204c2da900021b,0xfe4001856fa0c030,0x15e800087bf91204,0x17c800ac09fa000,0x2177e4301405b20a,0x3016c8201405b20,0xc0101788180405e2])) (L (p [0x806fa,0x4307c1b5a121f06f,0x6830141b9a0a0d1e,0x668f8141b9a0c010,0x6f28083479ca3e01,0x6f28300c276a120,0x409fa8004c5de90c,0x509ea8280c27aa0,0x80509ea8004c0fa9])) (L (p [0xd337e,0x4300c1b5a120406f,0x6800183f7a00090f,0xfe830141bba0a030,0x6e6820141b9a0005,0x1e6e8007c0bba000,0xd03ee430041bea06,0x106f2820041bca0,0x11e7a8007c03ea])) (L (p [0x8097a,0x44894247a4a05094,0xe848484d7a002513,0x5e828484d3a0a420,0x94e92804256a0212,0x135aa1004256a0c0,0x30b4e848102dba0c,0x10b6a818042daa0,0x8010b6a800202da9])) (L (p [0x1204095e,0x83014253a002502e,0xe8280c253a080509,0x4e8001c25b900061,0x35e800244dfa0005,0x136e8001485ba0c0,0x1095a8009403ea06,0x1095a82004256a0,0x1137a8010803ea])) (L (p [0x10dfa,0x8002015e90006273,0xe800109dfa060a0d,0x9e8007014fa0a030,0x52e8201414ba0a0a,0xdae8001c14b9060,0x1053a8200414ea02,0xa0dba820289cfa0,0x912be80094077a])))
def p9u3d4 := pageBank E 8 118 40 (N (L (p [0x2100405e1000018,0xfb900000c0fb900,0x100fb900307c05,0x796008081be10008,0x879e100f80405e1,0x1811e900000c,0x11e900001011e900,0x30089cf10020089d,0xf100300405e10018,0x405e100200405e1])) (L (p [0x8085de1601808,0x147990200814f100,0x480836f100180837,0x7900007005f96028,0x814b150180815b1,0x40280815b1002808,0x37b160080814e130,0x80815e140080815,0xe100080837e10128,0x405e10008084de1])) (L (p [0x7c11e960f814,0x1b1a60f8041b4a00,0x6427ea00484c5d,0xe960280c272a0028,0x4c5da900304c0fa9,0x184c0fa900204c,0xfa990204c2da900,0x6405f260280c05,0x320008086fe16018,0x405620008087be1])) (L (p [0x642dba601804,0x2d2a0030202da900,0x18202da90020202d,0xa90000641bda0000,0x7ccdf960280c1b1a,0x307c0b3a003034,0xfb90000f00fb900,0x7c0fb96018041b,0x4a00307c036a0030,0x201be900002079e9])) (L (p [0xe00414ea000064,0x257a012814073a00,0x940fb90030144d,0x3a00001c4db90001,0x80fb901280c036a,0x30044d6a000094,0x11e9001820256900,0x204de900010811,0xe90048944c7a0128,0x144d3a0128044d6a])) (L (p [0x201c15b900001c,0x37b9601804146a00,0x1804376a00007003,0xea00302014e90018,0x2015e900202015e9,0x2037e900e00c,0x145a501828363a00,0x287014ba00181c14,0xb900201c14b90038,0x2836b9300828366a])) (L (p [0xf40fb900001c,0x5db90018046f6a00,0x30047b6a0000206f,0xe900300c116a0000,0x207be90000205de9,0x6414fa000024,0x38fa000070075a60,0x280c143a00280c37,0x3a00001439ba0030,0x1c14b900181c15b9])) (L (p [0x45fa00,0xb8cdf900280c6f,0x3a0030147b3a0000,0x1c6fb900300c0f3a])))
def p9u3d5 := pageBank E 7 30 48 (N (L (p [0x1280c11690000,0x5845b90000307c,0xf390000307c1169,0x4c45e90000,0xc84c2da90000c808,0x14f10000487004f1,0xe00c0559c050,0x1808143100501808,0x37310000287005b1,0xc030080814610030,0x80837610000e004,0x5e10060f8040561])) (L (p [0x45f9000018206f69,0x2870071a0060,0x181c14390000181c,0x3739000000700fb9,0xe00c034a0060,0x1820146900001820,0x37690000007011e9,0x50e00c141a0030,0x382836390000e01c,0x14b901c01804144a])) Z Z Z Z Z Z)
def p9u3d6 := pageBank E 6 6 41 (L (p [0x1c0181e3200e,0xc1149e00c0e0a0,0xc802616116a0a1c0,0x180a23c018040541]))
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 23 16 (N (L (p [0x13fabdfa07fa09fa,0x49fa35fa73fab5fa,0xbfa0bba71fa65fa,0x87fa03fa03ea05f9])) (L (p [0x31fa0dfa43fa,0x21fa23fa2bfa29fa])) Z Z Z Z Z Z)
def p10u2d2 := pageBank E 10 175 26 (N (N (L (p [0x1a017e4e,0x405f90248fe4d805,0xf95a017e41405b90,0x20bee4e005f93201,0x7e50c05f902387e5,0xa805f901017c4040,0x5e901017852005e9])) (L (p [0xf01be80,0x1efa030afe80c29,0xfa0901fe8d407ba0,0x1aee99407ea0c01,0xfe83007f200067e8,0x19f20405fe8101,0x6fa0005be81031fa])) Z Z Z Z Z Z) (N (L (p [0x1047a40,0x11e918017e41805,0xf921017e44005f91,0x1017e45405f91401,0x7e42405f902187e4,0xac05f95e017e40c0,0x5f904017e49005f9])) (L (p [0x913fe80,0x4ffa0920fa80083,0xea090c3e81813fa1,0x104be8242afa002c,0xfe86007fa0601fe8,0x18077a2101fe8400,0x7fa1101fe83c07fa])) Z Z Z Z Z Z) (N (L (p [0x118fa8e,0x803ea5e00fa80c03,0xea0400fa86803ea3,0x900fa804a3ea8900,0xfa96803ea0500ea8,0xa803aa3200fa90c0,0x3ea0134faa1403ea])) (L (p [0xaffa005dfe81841,0xfa00107e80127fa0,0x227e8003dba0025,0xfe80059fa00497e8,0x1822fa060abe8182,0x8fa000efe8253dfa])) Z Z Z Z Z Z) (L (p [0x600fe85,0x403ea001d7e80c03,0xfa0400fe89003ea0,0x156e8e003ea0004,0x7e46003ea0600fa8,0x8403ea1000fa8440,0x3ea1400fa82403ea])) (L (p [0x3902ee81,0x4c3ba9d02ee8145b,0xaa0503ee4000fb92,0x41c7a81471ba0619,0x7e8009afa1a197e8,0x1465ba0621fe800a,0x8fa3921fc81487ba])) (L (p [0x3fe46,0xbba0602ee814ad,0xba5802ee81421ba1,0x102ee8142bba050a,0x6e8240bba053a6ea,0x840bba0501ee8100,0xbba05126e81435ba])) (L (p [0x2afe82,0x435fa0022fe80c35,0x7a001a7e84473fa0,0x24fe8e4357a0602,0xfe800b1fa2102ee9,0x780bba0501fe8100,0xbfa0016fa9680bba])) (L (p [0x6027e88,0x409fa04087e84409,0xfa040afe81029fa0,0x9027e8101dea0007,0x7a81051fa00147e8,0x1007da0401de8008,0xdfa09127e80c497a])))
def p10u2d3 := pageBank E 9 452 35 (N (N (L (p [0x890080bc2020,0x248f84d80202f0ad,0x405e12a0080b42,0x2020be8404d202f,0xc280405e101011c,0x3c2d401017841890,0x2f48192005e9042,0x400bd200480bea40,0xd448f48000405e1])) (L (p [0x1823d2000,0x4047a4003408f480,0xe411e900042bbd2,0x76047a400b408f,0x48001411a900041c,0x7520032047a40086,0x8f4800215be9004,0xc823d20057017e40,0x87fc8308005f9])) (L (p [0x3c81f72000,0x303ee4000807dc80,0x900fb9000d01f72,0x3903ee4000ea7d,0xc802180fb90003a9,0xb72007303ee400e4,0x7d48289071aa001,0xc01f72004d0d3e80,0x6832ed001340aba])) (L (p [0x902061f4220,0x9023e82408157d00,0x2c1dea0005839d4,0x1204077a8000823f,0x4800401dea000483,0xbd4000011fa40016,0x28fd0002c50fa005,0x1013f400045bee80,0x860fc8004051fa])) Z Z Z Z) (N (L (p [0x50080b42640,0x1017850c0202f08c,0x405e1060080bc2,0x420101784400202f,0x8880405e1011880,0xbc27401017840404,0x30f09580405e15e0,0x80bc20601017841,0x202f08094405e1])) (L (p [0x400823d2005,0x1047a4011208f480,0xa811a90034823d2,0x85047a4003008f,0x48001811e9001082,0x3d20010047a40022,0x8f48005011e9000,0x4823d200083efa40,0xd808f48017811e9])) (L (p [0x2c01f72007,0x403ee4014207dc82,0x80c0fb9040281f72,0x6103ee4013a07d,0xc800b40fa9000c01,0xf72000603ee40020,0x7dc800440fb9000,0xa81f72001403ee40,0x1207dc8001cf7b9])) (L (p [0x2d83364000,0xc2078800182ff880,0x17409fa5d0202df4,0x41076800081ed,0xd0001097fa00020b,0x2f400040ef680012,0x19fd0001033fa000,0x67f4120420fa80,0x841f50481016fa])) Z Z Z Z) (N (L (p [0xb9c372009,0x8017e4006c6afc83,0x405f1150080bc2,0x601017c4100202f,0x89200405e1380080,0xbc20c01017a45002,0x2f08480405e1030,0x80bd20801017a46,0x80202f09c80405e1])) (L (p [0x50180754080,0x500ea8000207d483,0xa803aa2a0180754,0x82a00ea800024fd,0x48013402ea002a00,0x5d4008c00ba800a2,0x69f50021002ea060,0x823d20031047a40,0x7408f48180411e9])) (L (p [0x50189274000,0x52aee8008a05dd02,0x80c353a00028d374,0x524ee8180a61d,0xd0028c0aba040298,0x734009c02ae8180a,0x2dd50280c5baa040,0x28b7540005286a41,0x80a07dc801580fb9])) (L (p [0x60780cf4002,0x701f68000641f503,0xd4073a063280ed4,0x33f7a8181803b,0xd0003c18fa000190,0x3d4000317fe41818,0x3b90003c18f25b0,0x600f641803207883,0x62ff8800005ff9])) Z Z Z Z) (N (L (p [0x50a00b620a0,0x3016e4100a02dc82,0x86805b1060105f72,0x300bee40c0417d,0xc820082fb9001b05,0xf724838017a40000,0x7ffc8013404f91a1,0x900be20054013e41,0x48602d8801d405f9])) (L (p [0x902007d4080,0x118fa8e80801f500,0x1053ea00000a7d4,0x80300f28100601b,0x50011403ea030d00,0x6d4003400fa80092,0x1f5001e803ea030,0x946d4008300fa80,0x10001f50301403aa])) (L (p [0x40581574000,0xb02ae8103005dd03,0x100bba040295b74,0xb00402ee8100a10d,0xd088100bba040285,0x77408050a6e82408,0x5dd020141daa000,0x283b54080501e681,0xa039d001180bba])) (L (p [0x3075f4000,0x29fe80012bcfd00,0x2784ffa0004933f4,0x267e8004e41f,0x500024aefa000310,0x7d40009163e80006,0x93bd00110077a000,0xf00f74004b01fe81,0x822033d00018077a])) Z Z Z Z) (N (L (p [0x700bd2082,0x8017c4005002f880,0x11805f9031200af2,0x55017e4243402f,0x88011405f9030d00,0xaf20034017e40092,0x2fc9c8680571001,0x58dbf26c03015e40,0x90fc8301405b9])) (L (p [0x3a01807d46a0,0x300ea8006a01d506,0xc03e20006007c4,0x5201fa8000052f,0x50202c03ea040580,0x5d4000b00ba81030,0x1f50301003ea210,0x2007d4081000fa84,0x40801f50205003ea])) (L (p [0x580280f740a1,0x1ee8440a03dd07,0x81407ba0f0280d74,0xf02ae8140615d,0xd0280c29ba090280,0xf740a7401ce800b6,0x3dd00000b7ba053,0x280f540a0c01ec80,0xa0cd90202c0bba])) (L (p [0x293f200001dee40,0x6efc8001924fa])) Z Z Z Z) (N (L (p [0x3200ff2000,0x327e4101602fc82,0x2c04f90005809f2,0x818017e4180802f,0xc9081005f9040800,0xbf22204017e4102a,0x2fc8205005f9090,0x200bf20802187e4a,0xc0802fc8203805e9])) (L (p [0x6008c5d4004,0xa00fa800c401f500,0x16403ea1801807d4,0xc0300fa8180601b,0x51080c03ea100180,0x7d4220300fa83c06,0x1f50780c02ea000,0x7805d4061400fa82,0x40601f50180463ea])) (L (p [0x28cf34004,0x402ee800006bdd00,0xb00bba060881574,0xc050aae8180a145,0xd000143bba000289,0xf74008d02ee80136,0x5dd000152fba180,0x280f740c0501ee81,0x80a039d0295807ba])) Z Z Z Z Z) (N (L (p [0x210180bf2200,0x3017e4440602fc87,0x80c05f90f01809f2,0xf013e40c2a02f,0xc8185005f9090180,0xbf20602187e4ac06,0x2fc9a80c05b9001,0xa80b72ca03017a43,0x602f88003005f1])) (L (p [0xa823d2000,0x3047e4000808fc80,0x9011e9001c023d2,0x5700fa80000baf,0x50308003ea001000,0x7d4004400fa8003c,0x1d5000b003ea060,0x8805d40c1400ba80,0x3a01f50009c03ea])) (L (p [0x210201774000,0x616fa800062df500,0x105bea0000143d2,0x603fe4004207d,0xc801780fb9000181,0xff2000403fe400b4,0x7dc8015c0bba060,0x2883740005106e81,0x80a565d0001467ba])) Z Z Z Z Z) (N (L (p [0x1000bf2000,0x2ffe4008802fc80,0x7805b9002580be2,0x2c017e41822027,0xc8305404f9060a00,0x9f2001d017e4004e,0x2fc8017005f9061,0x5809f20059017e46,0x602fc8300c05f9])) (L (p [0x1901f72000,0x52a2e8008607dc83,0x5402ea0601806f4,0x61500fa8102a01f,0x5000e809fa002300,0x7d4062400da800aa,0x1f50001855ba001,0x500f740004156e80,0x4fdc8001811f9])) (L (p [0x28bf4000,0x307e4103003ad02,0x40075a000183ad4,0x3145e8008c03b,0xd00024abfa001386,0xbf4004501de80012,0x34fd00124357a000,0x2967740c0501de88,0x40a03dd0016009fa])) Z Z Z Z Z))
def p10u2d4 := pageBank E 8 469 42 (N (N (L (p [0x6c010b,0xe8404600404e100a,0x269017840001fc03,0xe10108010138403a,0x80405e1000217386,0x8404c00405e1006c,0x6a00f8400025405e,0x9000c480bea40019,0x202fa90008480bea,0x400300405e100060,0x10178400200405e1])) (L (p [0x23,0xee400307404f9000,0x53017e400013005,0xf900008701fe4000,0xcbff9003c03016,0xe402580c05f1004e,0x30176402e00c057,0x900067e017840078,0x3004f10006400178,0x4000030c9f100000,0x443fe400208005d9])) (L (p [0x62404,0x5a400015411e9000,0x52fa400000477,0xa9000c1d00ba8000,0x14c03ea00004c00f,0xa800312802ea0000,0x8200fa800022c03e,0xa00880300da800f0,0xc03aa182203009a,0x800300c036a181e0,0x3009a801380c03ca])) (L (p [0x4c02,0xee80028cc079a008,0x80501ce80001ac07,0xba182205018e8003,0x14073a181e05018,0xe800289c079a011a,0x501ce800316c073,0xa000003346e40000,0xd1b9180a6501ca,0x86028300732001e0,0x5062c8002014419a])) Z Z Z Z) (N (L (p [0xac080101,0x7840020a405e1000,0x290178403d00405,0xe10c025101584041,0x80405e1010001017,0x8760180405610000,0x14878461500405a,0x1a80601016844150,0x405a11802020be8,0x40008c02fa10c020,0x20be844008082fa1])) (L (p [0x61a04,0x5a40000d011e9000,0x49047a40001b0ed,0xe900ec03045a4003,0x1411a9000a03046,0xa400201411a9000c,0x838ea4001820e3a,0x900080838ea40001,0x3410e9000054043a,0x40002e411e90000b,0x5047a40001d933e9])) (L (p [0x8639,0xee40031c80fa9000,0x67203ea40021c80f,0xa900483803ea4000,0x1340eb900005403a,0xe4000000effa008c,0x300da80000189fb,0x900000327ee40000,0x109fb9000c15043a,0x400185411e900081,0x5047a400011811e9])) (L (p [0x200314,0x5680000016dfa000,0x4d7e800000115,0xfa000006287a4000,0xca1e9000004287,0xa40001640fb90042,0x303ee40108100fb,0x900007802ee80028,0xcd2d9a00f00519e6,0x8000000cfb9000c0,0x50eae8000014a7ba])) Z Z Z Z) (N (L (p [0x6a0101,0x68402900c05e1000,0x520178403200c03,0xe100006400f84405,0x80405e1101601013,0x8400580404e11030,0x10178460200405e,0x1840801017844080,0x405e14408010178,0x44008c405e1e8080,0x10178440080861e1])) (L (p [0xc04,0x78400020407e9000,0x40fa400202c11,0xe900080b043a4000,0x2c10e9000818047,0xa400301011e90042,0x4047a400204011e,0x9002204047a40020,0x5011e9001204047a,0x4002020fbe900d80,0x4047a400011411e9])) (L (p [0xe03,0xea400200c0f99000,0x4603ee40018900f,0x3900005503ee4000,0x1140fb900061a03c,0xe40000d00fb90000,0x57ee40001240fb,0x90000b003ec40430,0xc0f390000b803ee,0x40031cc0fb90000b,0x303ee40021cc0f99])) (L (p [0xb11,0xfa400002c46e9001,0x20411fa40000781d,0xaa00004b077a8000,0x4047e900000911f,0xa402e82c50f20000,0x1905be800000033f,0xa000004546e40000,0x2cc1f900000b303e,0x400007851ba00001,0x307e400800c1d4a])) Z Z Z Z) (N (L (p [0xb80101,0x78461580404e100b,0x2010178580180405,0xe118060101786101,0x80405e1400601017,0x8510180405e13c06,0x101784f0180404e,0x1001e01013843008,0xc405e1e806010178,0x430080861e1ac060,0x10178750180405a1])) (L (p [0x5904,0x7a400c00c11e9000,0xc03047a401080c11,0xe9002003047a4008,0x80c11e9001e03047,0xa400780c10e90000,0xf043a400185011e,0x9001203047a40018,0x20fbe900d803047a,0x401a80c11a900003,0x5046a400600c11e1])) (L (p [0xc03,0xec400018c07b9000,0x31ee400202c0f,0xb900080b03ae4000,0x2c0eb900081803e,0xe40030100fb90008,0x1003ee40088100fb,0x900081503ee40020,0x500fb900120403ee,0x400201cf7b900f20,0x403ee40020380fa9])) (L (p [0x80b36,0xbe400001077b9000,0x4377e400002445,0xf9000004117e4000,0x6529ea000019117,0xe400000045f90000,0x1920fa800006430f,0xa0000110cbe80000,0x642afa00005d077a,0x802e82c1cea00001,0x9077a800482c1cea])) Z Z Z Z) (N (L (p [0x180a0101,0x68450180405a1100,0xa010168402680404,0xe100a8010138402b,0x80405e1184001017,0x8401000405e10000,0x12ff8402200405e,0x1003c01016840160,0x405e11822010138,0x46008c404e100940,0x10178403100405e1])) (L (p [0x82a04,0x6a400023010e9000,0x84043a400015c11,0xe9000000447a4003,0x8011e9000020047,0xa400011011e90000,0x1e046a40000b011e,0x9000c11043a40030,0x5010e900001d047a,0x400009c11e90000a,0x47a40031b010e9])) (L (p [0x9f03,0xee40031e40eb9003,0x303ee400300c0f,0xb900200303ee4008,0x80c0fb9001e0303e,0xe400780c0eb90000,0xf03ae40018540fb,0x900061403ee40048,0xc0fb90006073dee,0x403c80c0fb900ca0,0x303ea400600c0fb1])) (L (p [0x356,0x7a400300c816a000,0x337fa400003c5e,0xf918b60c01cc8007,0x96c18b2001803346,0xc460600c8162001e,0xc2038800600cdfe,0x1001e0c17bc40019,0x5fe100000c346c,0x4000030dfe100004,0x17f84000010dbf9])) Z Z Z Z) (N (L (p [0xc2a0101,0x78440a80405e1008,0xc010178431200405,0x6100aa010178460a,0x404e1003a01017,0x8401380405e10c28,0x10178490180405e,0x1102801017849020,0x405e1008a010178,0x430d004056100680,0x10178402480405e1])) (L (p [0xc0127,0xea40018049fa9000,0x80127ea40030c410,0xe900004a047a4000,0x18811e9000631047,0xa401d00c11e90008,0x31047a401d01011e,0x900007a047a40019,0x441169000083047a,0x400020011e9000c2,0xa046a401500c11a9])) (L (p [0xa303,0xae40021840f99000,0x9c03ae40030b40f,0xa900062d03ea4002,0xb40fa900005703e,0xe40030800fb90000,0x2003ee40001100fb,0x900002c03ee40030,0x440eb9000c1503ae,0x40030500eb900001,0xd03ee400009c0fb9])) (L (p [0x7fb900004c20fa,0x800000c77b900000,0x3377e400300cfd6a])) Z Z Z Z) (N (L (p [0x180a1401,0x2c400287405b1140,0x614016c440285005,0xb114061a014c4002,0x8d005b100005c0be,0xe40018c02fb90008,0x300bee401b00c2f3,0x900007f127a40268,0x6804f10068320174,0x400295004b100007,0x50bee460a80404e1])) (L (p [0x7700,0xfa800002c53ea000,0xb14ba80000107d,0xe900001014fa8000,0x7de910300300d,0x2840800c034a0000,0x314da802280c036,0xa00f40300da86028,0xc032a000c0103ea,0x40018040fa900080,0x103ea461500c032a])) (L (p [0x180a0316,0xca8003014a1a9000,0xa03286a4002014a1,0xa9000c5603ae4000,0xcc0fb900003303e,0x640002340fb90000,0x9b03ee400025c0fb,0x900ac0303ee402c0,0xc0fb900e80303ce,0x40021580fb900b00,0x403ee40031840fb9])) Z Z Z Z Z) (N (L (p [0x42f,0xfe400207805b9000,0x84b017c40020b005,0x7900081d01764000,0x6405f900160e017,0xa400583804e90020,0xe017a40058a005f,0x1001628013c40080,0xa005f1004e1a017c,0x40048d005f100921,0xa015c40158d80779])) (L (p [0xc40300,0xf2861a80c032a181,0x80300d8800783002,0xe200060117f84000,0x45fe1000c5201d,0xa800003ca4ea0000,0x33e7a4000000f9e,0x900082000f280020,0x7803aa00082c00da,0x800207403ca00001,0x900fa800212803ca])) (L (p [0x8a02,0xee8002014679a000,0x435ee80020b00b,0x3a0008050ee68000,0x640bba001605076,0xa80058141caa0008,0x511ea40028401da,0xa00000511ea440c0,0x14071a100a1001c6,0x800280c1d2a008c0,0x501ce8022814073a])) Z Z Z Z Z))
def p10u2d5 := pageBank E 7 140 43 (N (N (L (p [0x29193c21,0x400101704001002,0x5ff0840f00405a10,0x82c0080ac2109401,0x170401dc0202f08,0x58a405e1000b14,0x809c200202901784,0x1700217d083008c,0x2fa108011805f42,0xd806010bc8401d40,0x217d080002542fa9])) (L (p [0x18ff72001e0c,0x342c4003c186f708,0x79005ee1000002,0xff7200001955fa4,0x12822f480002f,0x444f900005888bd2,0x41117a400003,0x227c800004444f9])) Z Z Z Z Z Z) (L (p [0x5c0185e721,0x83a0101384014c02,0x2f0802600405e14,0xe030080b82103a01,0x170400640202f08,0x48fa10c4a00,0x809c201040101784,0x22c0202f0800180,0x4bfe13c030080b43,0x88060101706e00c0,0x202b0800794804e1])) (L (p [0x6207c20,0x4447a4001040,0x8e4800207811a90,0x416022d200081d,0x472400003208f48,0xc8fb9000002,0x11f72003c0e016a4,0x12c1c02f0800f0a,0x5b100004d00be2,0x180a1d012c40014a,0x602d884028740591])) (L (p [0x10018a6940,0x31f5a4001894,0x874800020811e90,0x45823d200c403,0x472400109408e48,0x1dc11e900060e,0x821d2000053047a4,0x9808f4800022,0x7e9001e0182352,0x4e030472402800,0x608b4800783010e1])) (L (p [0x100701f521,0x300303c64000008,0x63cc80002c80fa90,0x23ff200003f,0xe84000c023bd48,0x78045ee1000007,0x9f1d20008011dea4,0x222f4800000,0x51fe90000058fbd2,0xb1f3a400003,0xc29d500000407de9])) (L (p [0x41981f320,0xc1d03ae40000a6,0x7dc80001300fb90,0x270181f32013e03,0x3ce4003c1807588,0x30c7b100000c,0x18f7200000631ee4,0x104007cc80020b,0xf3900040e81f32,0x1903ee4002c1,0xc07d480058380ea9])) (L (p [0x2abf20,0x477e4000006,0x67dc80000151db90,0x219f72000005,0x116e4002c0a23d48,0x581446a9000035,0x83b54000a1011ea4,0x2840060e8500001e,0xfb900334b01f32,0xf03303e6400cc0,0x607cc80002280fb9])) (L (p [0x71b7d20,0x160e36ba400001c,0x22f4800017447e90,0x5d0588dd2000019,0x11fa400241623748,0x3877a9000007,0x1bbd200001e11ea4,0x9623f4800002,0xc44f900000008bf2,0x281dee400003,0xc60dc800000153f9])))
def p10u2d6 := pageBank E 6 15 32 (L (p [0x387fa9,0xfc51b1000169b9,0x38cfa901ac47a9,0x18fc03a120fc03a1,0xa477a900787da9,0x800c7d4900388fa9,0xa08fb118048fa1,0x20048fa1f0a405a1]))
def p10u2d7 := pageBank E 5 4 24 (L (p [0x8ccfa8fc,0x53a1f877a8a48fa1]))
def p10u2d8 := pageBank E 4 1 24 (L 0xfc7da0)
namespace Cp9u3d6
def R := chunk B p9u3d6 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe noNext ok
theorem a0 : R 0 6 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d6
namespace Cp9u3d5
def R := chunk B p9u3d5 p9u3d6 6 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem a0 : Q 0 [0x11314078a01f20,0x1e900f4803a401d2] := by decide +kernel
theorem a1 : Q 8 [0xa05c,0x2405d202f8cfa89a] := by decide +kernel
theorem a2 : Q 16 [0x4f9a43601,0xc13a04e9027407c8,0x61331e133181f900,0xfcc23a4261fc261b] := by decide +kernel
theorem a3 : R 24 6 (p [0x60982f21,0x98da603c02f00178]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 30 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x246a082490543405,0x1686102a82082084,0xaa0820143300a19,0x8a2a355490408550,0x208208a280721456,0xc510603600605235,0x41248245a1b22c2,0x550410410815410,0x40286601433d91aa,0xa4810ca081041076] := by decide +kernel
theorem a1 : Q 8 [0x9020820,0x84082105b1a20820,0x4811606c8b801f,0x4104104180856021,0x5809ba820ec0df40,0x31110400820820ec,0x36d7b9ce2807c6e0,0x5616300e10208208,0x408228a000900748,0x1042081041041076] := by decide +kernel
theorem a2 : Q 16 [0x6016024,0x40178082009c0006,0xec26100f802214,0x5000fe005c2400c0,0x2c0411002e204007,0x8a28002491a82092,0x4109da1b36f08104,0x1041041042145000] := by decide +kernel
theorem a3 : Q 24 [0x8,0x1641041041042041,0x145001540d81ba00,0x7c5ad8a13f6030a0,0x501016b702381b56,0xd02f40fc01714514,0x238a01f827140c30,0xfd803b698406e00,0x8200037c0178480] := by decide +kernel
theorem a4 : Q 32 [0x50e007d041041,0x6021580856026ea,0x8b8106fa20067a2,0x41041170215d20,0x3209e47c9b9572fe,0xb7c373b06e8b4de8,0xb2de63c04084ed61,0x2008a28004ec0fe,0x4ec68ba186d1635a,0x810410410410403e,0xa04114500aa002a8] := by decide +kernel
theorem a5 : Q 40 [0x2419d20410820,0x41041041145c4321,0x90ec67dd3790f534,0xd261ec70ba4514cb,0x85f34e15cfbadf0d,0xa49278ed3a1d4f69,0x96f31840b2082082,0x821020820000b26,0x8820800100a18170] := by decide +kernel
theorem a6 : Q 48 [0x25d90,0xc7b86f219479ce68,0xa081658c37c00820,0x820c80c82e80801b,0xc106082004104104,0x1041da9a4c3d3632,0xe1b42ba6977ba40,0x38673702b020e19c,0x2041041081052000] := by decide +kernel
theorem a7 : Q 56 [0xa,0x461dd63acf0ae55,0xc3659c4661f27935,0xce1b344104000817,0x3a402e7801f41041,0x602158085602154,0x81041be88019e880,0x1052041da165fceb,0xacf3ee5fc3605db1,0xc876321d4f4de63] := by decide +kernel
theorem a8 : Q 64 [0x15c57,0xbaf4b6faff4a491a,0x820924100fe80a2e,0xc0da1ff606d04104,0x1c0e77039d041481,0x6bf840820820820,0x8212400090208208,0x408210428a2c57d5,0xf5de8f9a79dfcc7b,0xaee772fcd3d375dd,0x2c5659d83cec962b] := by decide +kernel
theorem a9 : Q 72 [0x438c43,0xc474d24fc261bc09,0x64dd639d734e4dc3,0x66309cec86bb78f3,0xb00d1041001049d8,0x1b2ee2bb6f219479,0xce436df002082082,0x820820c828b2480,0x20820c104041076,0xd84cb3d22b9d87f] := by decide +kernel
theorem a10 : Q 80 [0xc0411015e2,0x4053a4000289fc2,0x8a2cc21f211aa504,0xd27f0993f143627c,0x972184d2784cc61,0x3027c621e23c8643,0x49e1331edb612fb6,0xb76d6ed8b62c37dd,0xb6d8d7b6db1a6bdb,0x6db612f31a288f34,0xd372469b8d14d10e,0x47484c9f84c3613] := by decide +kernel
theorem a11 : Q 88 [0x1,0x34834361a20cf831,0xe49051649108c474,0x88c0f8b70d8bf413,0xe690d81715e2b42f,0xd04c97cd3480f14f,0x803b098416e00892,0x5be02bc2400c02] := by decide +kernel
theorem a12 : Q 96 [0x19af92c47,0xb32e13c3697d44d,0x1cf25f8fe7f33984,0x7db44f0dfd80bf14,0x262f22d2286c5398,0x3f71a098d72198da,0x60dcc637d04c6790,0xcc6d305ebb437d04,0xc9631c8643698270,0x76da1ba1a35e4124,0x145906be833c0364] := by decide +kernel
theorem a13 : Q 104 [0x8b828cc,0x20820820820820c,0x7d80c07d82e067a,0x6c00a20820820820,0x820c80fa28b24823,0x2cf48ae7639c3785,0x623c9d28ba186f01,0x2039d610200a400,0x39c5bae720f43a1,0x86e8635a81041041,0x410403ea0414802,0xa800aa0205904104,0x1041081052000059] := by decide +kernel
theorem a14 : R 112 6 (p [0x19a,0xf9370ee5fc2f91f0,0xd8028a3bc273b21a,0xede3cecc79766345,0x90da68b31e90d360,0x93b1a0324828b249,0x3b1af6345d0d1663]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 118 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x193a8d42a,0xcb089840ffc01389,0x4f12ae7be7be139c,0x720013808c84412d,0x54055102b603f041,0x310ec104d44c4328,0xb6e082620b722311,0x96cb6ddb6db44f0b,0x8616762b8c587f14,0xf7c5718a9ce8b0da,0xd9201f3ff3df3f74,0x1743f4e7e400441a,0x5b83a2cc70740134,0xb50a8728bd85d900,0x18b315b0b80017c3,0x75170128e898b13,0x24927120bc2e2417,0x128e249018a48ec,0x9d85d090ce969219,0x1662486492403f13,0x8905805118062f20,0x132504c97074988e,0xe924ec2ec492031,0x491d93b0b892401f,0x138905b202ecaa8a,0xa8aa8aacaa01e00f,0x2aa894d165165b68,0xc8d94594594596cb] := by decide +kernel
theorem a1 : Q 8 [0xe145,0x429230b7b96305f0,0x1adb6057145c28a2,0xa37a46f809245150,0xa292480d12532601,0x45429249248278a4,0x8a48ee48b18282e2,0xc621d800bf8062de,0xc024983405e0e8b0,0x7783a4924e241785,0xc482f12480c52476,0x4ec2e249047c4e24,0x16082b826825b34d,0x609a09a0a26aa09a,0x4d8c943f24d04924,0x13c904704b6096c1,0x5060a0c10510590,0x4b6096c12d825b05,0x369b051051051051,0x102cc450a350f6,0x2851c0001662920c,0x7e28628a8515042f,0x50f685150a128c20,0xfe8701288a8de9,0x1bc924524762a149,0x1d9301288a49285e,0x89299228a8516624,0x86543d9219848649,0x43b2512481b80510,0x2acfa63f009928a1,0x464c4450a3262209,0x245150a2924a17a2,0x4a648a2a14943b25,0x124817b207ecaa8a,0xa8aa8aacaa06e05f,0x2aa894d165165b68,0xc8d94594594787c3] := by decide +kernel
theorem a2 : Q 16 [0x44,0x1a5b83a2cc707401,0x32083e2cc54ef617,0x64107c598ad85c00,0x47e183ac5e280d73,0x124922923b150a4,0x8ec924524901a24a,0x64c028a852490871,0x491491dc91630505,0xc58c43b0328f8aa3,0xe492493b0ba0c492,0x83e2923b260d0178,0x3a2c1de0eec2e249,0x7fc4e24162d0ace,0x4104111011e2d16,0x933b24fde422d86b,0x12c104b211110cc1,0x1210e483fcc7192,0xc462325061b05346,0x62cc51aa8b313649,0xd14d19842739314,0x5428a2a164417160,0xb31905b640775933,0x613a8b5b55b24924,0x524762a1491d8a2a,0x14d262229a332622,0x8d549889a4c44925,0x5c5245247649228,0x2c9241bd407582b1,0x3ae49361849b08b3,0x124dd45989b09245,0x150a28a852494171,0x491491d9248a0b24,0x90674883bebeebee,0xbeebe837833c3ec3,0xeeb2ea8ea8ea83d6,0x47aebac8f5557557] := by decide +kernel
theorem a3 : Q 24 [0x8d,0x5524086504082083,0xb04f9ff921fe49fb,0x9282e4a1f9285e48,0x6f4276c2e358b314,0x6aa2e59c343dc515,0xb20a2067a355028,0xa85120578b0598c9,0x9c59162166310b,0x308823b0b3889ae0,0x61671156230815b0,0xef82081ce20826a2,0x82081991188c92d,0xb43df416b6ab628a,0x1bf031d014212053,0x8b5bd5b166143bd0,0x4e4160b005fa09f1,0x407f08c5d21a2881,0xce8d54081be28a85,0x1440b746aa201454,0x2c0d79025c582cc6,0x48b182db16316225,0x19e2508c8423211,0x6c8422006385fc10,0x40b70a8222227aac,0x4433041110cc88c4,0x62311888940578b4,0x232108c842321088,0x14e13f041025c2b,0x408cd4444330411,0x10ccc7188c462311] := by decide +kernel
theorem a4 : Q 32 [0x12,0x7c0a4e30ef41f3f7,0x62743f59f0dad92e,0x4277b3f7e50fd8fd,0xc62a0fabdc04ca49,0x228a852491492507,0xd125326014542924,0x92487f8a48a48ee4,0x2518b184a3163099,0x52350412490423e9,0xa820f80cf083e16,0x5c06a5e10bc18c47,0xc205504104104d40,0xaa0c140286601433,0x431c264cec95972,0x54bc9019285e498d,0x1aaa4810ca081041,0x40a085f84c941f2,0x4fdc9597250fc942,0xf24c691a82092410,0x87a1b0117015e159,0xc20b82bd8c21780d,0x887840aa08208210,0x2a8208050cc02867,0xb0539ff933b2505c,0x9b19220e4a17921b] := by decide +kernel
theorem a5 : Q 40 [0x1328,0xf63d47b1ea3d8f51,0xed1ecf691ec7a023,0xd84969d041041041,0x3dc8b1001ec1ecd,0x641ee7bea3b8f66a,0xf611107b3df60f6,0x5e712f820820820,0x9ec93d9125a7492a,0x8f6534770bce1048,0xa65312a08a610410,0x43d261451dc7a876,0x7be18f50ecf7c305,0x324943b011ed9477,0x47b492025e1044c2,0x8f60a7ea3ba3d8f5,0x1ed14ca610410410,0x40a64928760690d1,0x4d1984204c49d8a2,0xa14614441f46aa20,0x14542c264117160b,0x31922c60b6c58c58,0xe4ea35259608589a,0x4026390d2e39bdde,0xc31f871eda2623e2,0x887e9d87be4ec68b,0xa1a2c546f48df31a,0xc124922923b150a4,0x8ec924524901a24a,0x64c275028a852492,0x491071491491dc25,0x1909460b6c2518b1] := by decide +kernel
theorem a6 : Q 48 [0x1b0b7edb6c0820,0x820834d24d24d24d,0xec9b1930b269150a,0x28a2a14515718549,0xae8e6969d2a3a39d,0xd39c50d8b38a2a4,0x8ae8ae2be8ce25e9,0x6eb3e1b492480af8,0x40f6946534bf4914,0xca682090eca69024,0x53c207b4a308243b,0x29829920f64a20f6,0xf6534bf48d41049,0x2410aba41a61a61a,0x6051d01d2dc21783,0x18ab840aa0820820,0x9a8154100a198050,0xcc169a8792d0e489,0xf92e1e4b4c942f24,0xc68d552410215408,0x20820b4d43c914f2,0x519c9137252dc942,0xf24c688a3ebeebee,0xbeebe89f89bc3eeb,0x2eb2ea8ea8ea83d6,0x47aea86eaafaeb23] := by decide +kernel
theorem a7 : Q 56 [0x231e09,0xa096cd3582682682,0x89aa8269278e4c2c,0x9341249187245fc1,0x2d825b0414182830,0x414416412d825b04,0xb6096c1659051051,0x51051c2acc542ac,0x28a90bb8b7aa552a,0x9488e951ec67be2d,0x22e141d63a69a6f6,0x96f63a76db6076db,0x6145df61486290c5,0x218b63c96f94bc86,0x6317020820e045c2,0xe2190c968f26c64b,0x8792a5e498c921ec,0x2efb6db020820820,0x82090c86490c9219,0x363252dc952f2487,0xb6db03b6d8516fd8,0x5a45a45a45447d63,0xd0ba4362e0410411,0x70b85d4d24a4b937,0xb26c649e3921b269] := by decide +kernel
theorem a8 : Q 64 [0x810410502082000,0x630992bb246bc921,0x92d324064aed21bf,0x4810420810410410,0x4104864324edc95d,0x9234e490c9407240,0x608db829b346609a,0x9a0ea6fa09a4d8c,0x978724d24d246bc9,0x1a704905360a6c14,0xd829b05905060a0c,0x10750750414183a8,0x3a829b2d83a82833,0x702b019f197a69a6,0xf60ae31e33fb026b,0x41041d8135820e0,0x71af038d60834d24,0xd24a23934936324f,0x1c90de34d7b6d81c,0x5bc0820820834d24,0xd24a4b92b1e4a1f9,0x30b2436102082084,0x820002309922b27,0x92692413c9187245,0x690cba4082104082,0x820834d24d2c915,0x937b2692411c917f] := by decide +kernel
theorem a9 : Q 72 [0x914505364e10,0x9841a0b53a1faf38,0xe7a145141810228a,0x28a928c505360c80,0x8a0a6e417298a053,0x62a5851521471c51,0x8519f54aa5223aa5,0x2a3d8cf7c50d8ebe,0x7643f85c2d25d63,0xd2dd0fc37b3bb617,0x6d85d86fc65c5158,0xb48b4b16f62d22ec,0xc17cf7f6c0a1cfa6,0x962bbdd3b3019b81,0x580e38df90c86431,0xb7407018e3ec09ac,0x104104137026b070,0x38d781c6b0410486,0x4324864d8c92192e,0x1e4a979263c69af6,0xc0e2ded810410410,0x412190c92192d1e4,0xbc39296e4a1f9263] := by decide +kernel
theorem a10 : Q 80 [0x2,0x7170208b8104117,0x22e15b0f9284e4a,0xe3933b24964d2c91,0x5e1b020cd30208ad,0x87c9427245648ac9,0x9d924b245628a851,0x45150b30fbe484e8,0x46911d64d2d3e4e1,0xfc50d8ff8a080231,0x1ded61d63c4bd89c,0x3668820800120fb8,0x10470471c7ef688f,0x105e0f780d8fbc00,0xfa082083010ac042,0xb010a82088c464a1,0x39288e4f24a0b923,0xce486c1be8801888,0x80104104462326f6,0x4ac392b1e4a0b923,0xbe486d11efd7dd7d,0xd7dd7d1e71df87dd,0x65d7dd51d51d51d5,0x1dd1df5d647ac8f5] := by decide +kernel
theorem a11 : Q 88 [0x5a,0x1a5c0820822208dc,0x5a2d248bc925c845,0xb0d6258209642222,0x198202489c921f87,0xb3dc962311928171,0x280840810b8879f,0xf3e41b8adf7e233,0xc3f71e31b09a6100,0x8083c45dc5dc3f75,0xdbbfc46787ee1760,0xa1710be9d92d09d7,0x1d19e774b158a2a1,0x4521715107903aa5,0xa15a4274b8e935e7,0x69de28ac83c5c082,0x8b81041045c08b9,0x7704e4cec977f251,0x9c97f724edc95de0,0xe0669810415dc13,0x933b25764aec9467,0x2507c95ded84d308,0x80103c15c15c80,0x715ae3c3f784b02b] := by decide +kernel
theorem a12 : Q 96 [0x12f84082082,0x8208208408001db,0x84c95d924ae490c9,0x4072406490d20410,0x4105021040aec264,0xaec924f24c6490c9,0x699283fb6134c051,0x200011fc15c3cf8e,0x3f4d3159e34b80da,0x491a820924122474,0x806c04c0ac734d20,0x23c11bec0da48fb0,0x36820820e073b81c,0xe8208208ad85c942,0x726924564cec922f,0x24378db46d30311c,0x820820824b3cf24,0x964ac39292e49fb9,0x24b243647e102082,0x820820840014b09,0x922b2792692421c9,0x2272694810410420,0x410821584c91593c,0x921b269241fc921f] := by decide +kernel
theorem a13 : Q 104 [0x13be0703f7,0x2592d61d25d19cfd,0xc3636134c0502400,0x12f88bb879f159c8,0x6438d3883e0c6924,0x6a08249044de9031,0x80985d82672190c3,0x4c20fec0da4dfb03,0x6820820e073b81ce,0x82082082bb617267,0x6490c95d92d0e4ce,0xc931e36d030311d3,0x20820820824b3cf,0x24964ba792d1e4a3,0x3927ee498e1ae2b3,0x9b0d86c361bac267,0x26764ba79a8386b3,0x5070d6696e426c36,0x1a4924ae49279b09,0xa69b09b09ba9a331,0x99b09ba9ba9b08a2,0x8a85145150a292f9,0x1fa15a717512ea95,0xb362fdd8b48a08b9,0x8c464be69d980e9] := by decide +kernel
theorem a14 : Q 112 [0x1578d0,0x4d052a793498d3cf,0x34a3c86433543cd0,0x9c31c0994f94b96c,0xd65b3596cd651fa8,0x2cd60b0582c16838,0x4b6aee5b2d96d5dd,0x65b2de6f368341a,0xd07b6c50fb6b76d,0xb3bb674510f7985f,0x8f538278fff04c4,0x61bdb6dadda5bb6d,0xb538f3f08f538fff,0x4c461b2871a402e,0x8293fc9a4c69e79a,0x23a6934ffcd09c0d,0xc09c936a4f3c470b,0x50f3ffe426b3ab2c,0x92410b13482478f1,0x8258f1fcfe60e610,0x7f6db0bb6d13c4df,0x81238a1b14262a13,0x8b48a2b1535e773b] := by decide +kernel
theorem a15 : Q 120 [0x301,0x40b9c00816f800,0x409c15ce69a604bc,0x2bf02b1282d71684,0x6421190846421100,0xb3cb1e08215f8560,0x8119a88886608222,0x1987b3dc46231188,0x80701456c5006020,0x4e34bce6f77b8738,0x4e3900604277b25,0xf30b3980ff28abc5,0x42a2b7468b855894,0x3a150118a404c29f,0x84cffd06d04c5171,0xc28a56fb62a7c28b,0x8e9854b314544ff9,0x1e7a11aa55294fc2,0x67fe286f6db157ed,0xaddb6776ce8a21ef,0x6617c53f88782794,0x3f04cc663db6b76d,0xa5bb6db621e3cfc5,0x2f887943f04cc663] := by decide +kernel
theorem a16 : Q 128 [0x3007,0x6d80864e00080102,0x70f3e18790c871a7,0x33c18cc9f031f09,0xbb3072198da618,0xe3008864b2ff21b4,0xc2ff0102063e0206,0x2e000204e2ee17b9,0xc871a702dc2ee43,0xc3cd41cd4d41c35,0x9a839a9a839a9839,0x7f9b0d86c34bde7a,0x6c361a09bac44dd4,0xd34dd4dd4dd4d198,0xccdd4dd4dd4dd700,0x7618085de0008082,0x3879f0474d302be1,0x6b80d977e05ce120,0x5623a44614e59e3,0xa92588e909f2c7] := by decide +kernel
theorem a17 : Q 136 [0x123504124823574,0x5141af82d70d2e0,0x7bc63e1610bc06cd,0x5c20550410410815,0x4104028660143314,0x52cf099245e48f39,0x278e49a79285e486,0xd1aaa482042a8104,0x104514b1c2649a39,0x24b2477c9859285e,0x486f6c2a14c9f0b3,0xae9778b5b423423,0x54a11a3987bb8c50,0xd99fec008e92588e,0x168ae1de1bc28140,0x16b60cdc002247c3,0xcf9e3f9fce1ce073,0x8f18a2e16b78514c,0x7f0a65e2cc2ba5ce,0x28a826b954a0da39,0x86fb8c515edb6d8c,0xdf6776c65fb18bec,0xee18b7c5098a4b17,0x916916914e61aee3] := by decide +kernel
theorem a18 : Q 144 [0x40b208,0x2082082102082002,0xa804321924b24ddc,0x9219229e4a0f9263,0x344104000901c381,0xb438f861f159c6de,0xc7051e2cb8319c3c,0xfa0820820c042b,0x10ac04dd4107630,0x729f26764d8c937f,0x244fc959724c60df,0x4031110400820820,0xec5fe52e49bb92e9,0xe4bc39226e4acb92,0x63c04881b7ac0040,0x100082382b823a69,0x822f0d7c06cdbcbb,0xc7dc67cd9c43cd5c,0xd9c6b50208208208,0x20807d4082015400,0x5502309922b27926,0x92441c934f243610,0x2c82082082084082,0xab4d2492c9bd,0x934921fe49a3921b] := by decide +kernel
theorem a19 : Q 152 [0x2e145585,0x14e7f0b30a6de28a,0x846909d52856935e,0x773b143628a85428,0xa854b339742a3675,0x90ad08d64d528e68,0xb718a1bc8cfcebc9,0xdc7fc75c59c49c01,0xb08ce9cfdc4687e8,0xaee30d822a48e9e9,0x25dee162be83e1bc,0x91039f58040100,0x10271770e3c8643,0x8d3883e0c673e64e,0x70e38e72e2ae23e7,0x2e35a81041041041,0x4d0754082080550,0x15418c264aec937,0xf24864b4c9019263] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 160 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x4213e83d507,0xaa0d75f577741b6f,0x5e507a84b847aafe,0xaabfebd6d683fdbc,0xed683d5070a0f070,0xe0d0753870683850,0x78bc5ab3a0d75d07,0x8b41aebe2dbfd068,0x341e2d078b5d77ff,0x41e2f1610e836d92,0xfe482482c12d920,0x923b0406494c1bd9,0x30828920a4ec6935,0x8f4982936182c326,0x669361a4c1dd260d,0xe482c905924923b2,0x6e773019253b9d4c,0x9b9930932920b241,0x648ec178324760bc,0x1925305d4c91d82f,0x64dcee60ce48ec9,0xb9923bb9e0c98498,0x4984a7832611deac,0x984a78326129e0e5,0x5f95185185d68b7,0x7c2a6e8bc7c28ca8,0x82b827bced68c03c,0x2f5f2b80786570cb,0xbae5a9aad5fe153,0x7c5c3fcb53865870,0x72e0e1a9cb838658,0x556a6ef4f0aae153,0x78556ab047cee771,0x6f3badce8b8e773a,0xeedb3badc2a03fdb,0x17ed85db6c2e2b6,0x170cee2c7f8b8f16,0x3fc559d4bd4bf163,0x701f0da753a95759,0x69505b4e8453a901,0xfa4a8450415c5289,0x8138410410f50410,0xaa206e8aa7b1fce,0xd156752fb1a2c6e8,0xf3b017edb6b73a0b,0x65ec2c4f6c0b05e0,0x5e1702f6d6e7416c,0xbd851d93b0bb5b81,0x6ee6c5c49959e193,0x816e354f61ced86a,0xcec352f61b8d86c6,0xe02e1bce96d979dd,0xb6db61409f3b9dc0,0xbb6379d251ceed81,0x60bd85db6c28ec9d,0x85c4e05b8d53d86a,0x5ec354761ab3b0d4,0xbd86c6e01e1b9407,0xe546146146181a20,0x385d68f32a202e01,0xef345e6a7e8e8e1b,0x5caf470cb0cb0c0e,0x5a9aac070baf16df,0xf2d4e1961d5cbab8,0x7072eae155aac01e,0x181c2ab8606ab617] := by decide +kernel
theorem a1 : Q 8 [0x9,0xd4ea752a696d3a15,0x45b69d0ae2994904,0xa8450552a944c4fc,0x2082087a82080551,0x71a21deadf3b45dd,0xc076345bbd10da75,0x3a9575969505b4e8,0x453a15c521574950,0x8a082a954a2626e1,0x410412a1041508f,0x2884f99da3cdeec6,0x8bc7a2e314f80947,0x44c589924938905e,0x17120b8094712488,0xf8a48ec9d85d090c,0xe969219166248649,0x2441f13890587384,0xd273b4984ba4ec69,0x31474982b8051184,0xfc5137009928264b,0x83a4c47074927617,0x62491171491d93b0,0xb89243ff13890586,0xf84d2625e9354749,0x847a4d63d2609ec8,0x93b2aa2aa2aa2a94,0xd511f11795544a68,0x36516db28ae3ac3a,0x2ca2ca28b6c33c26,0xadf3b55b7380d9fd,0x56afeab31b221eca,0xa8aa8aa8aacaa20e,0x1ff2aa894d165165,0xb68c8d9459459459,0x6cb0c754f0a79daa,0xd59c19ec6ab57f55,0x86e3ce07bc35c84d,0x55f909aabf0d668c,0xd57fd711843bcd55,0x57ff711842720738,0x6f9b0d19cc4d5662,0x686bc44d86c34672,0x58433cd5506db929,0xb0c94d868ee0ecd2,0x9c1d9b0c94d8610c,0x734666c268ce1759,0xb09b09b0c206e6c2,0x33819b0c22336155,0xd70d71ade4361b0d,0x19c56f3559c9b0c0,0xbf86b86b49ced26a,0x8e6aafc359a3355f,0xf5cc4d76b3552dfe,0xe62f3b59b0d868ce,0x4ade6ade6aaabffb,0x92b361929b0d61c6,0x19b338c34985ba4c,0x2bcd79bcc29cd199,0xaf33466f3b59af33,0x6135e6adacd8466a,0x7e6c2adacd79ab6b] := by decide +kernel
theorem a2 : Q 16 [0x16c7,0x3cb66b2d9acb66b4,0xd9acb66b059ac166,0xb1c71bf2d96db1cb,0x65b6c74d96d365b4,0xd96e9a695e7c1acb,0xeaec7ab85d21b154,0x62a8c54d8aa347b1,0x5468f62a8c551a8c,0x514515468f690aa3,0x145146dc542a1451,0x5219f42a150a9460,0xf6733d9ccf6733d8,0xbfecda5c17d8df10,0xda51a51a51a54d4d,0xa51854f7c34aa652,0x412a153d84aa4b7e,0x35e104104a841041,0x508ad3a2b4e735b7,0x445df66c0e8b77a2,0x1b1451b714514517,0x115463be1a5bf428,0xa28a3b1da298a851,0xd8a28b88aa31df0d,0x1232e8542a151ec9,0x959e1a3d8a0b51e6,0xd0ec939b47ccd89e,0x662df33697999cc1,0x5d8dd861b15469be,0x18aa314514514543,0x5e8515462a8c9945,0x51a1d9ef862a8c51,0x451d8ed0a8514544,0x8c7a150a8543b24e,0x6d1f331a799c53cc,0xc59e672ce09ec6ec,0x30db233ecaa8aa8a,0xa8aa535465c63e55,0x5129a0d945b6ca2c,0xa2ca2db45a6cbed3,0x5b7558c3aabb03aa,0xd5fd566353717f6d,0xae3c8c5de46b8f23,0x5c716f1678977af9,0x1bd7c8d71d575391,0xa9bc8d4de470ff8b,0xc5b6dbfe47230011,0x696e0e8b31c1d00,0x4d2d42a02ae29fb0,0xbb2024e2cc56c2e0,0x43f0c1d82bf03de,0x35bc09f07fb1c05f] := by decide +kernel
theorem a3 : Q 24 [0x33b9dd89,0x9f6db61497f3b9dc,0xb05eb73a28ef3bb,0x605e05e05e1477b6,0xd85248df6171240f,0xa9a5874b618ad877,0xb61d2c3d9837a978,0x24ae09a096cd3582,0x68268289aa926924,0x9e49239269269247,0xe491b828304b60a0,0xc105060b2096c12d,0x825b04b60a0c1051,0x510510512190c86,0xbbb9917dcd55ee60,0x30489c13412d9a6b,0x4d04d05135504d2,0x487c921724d24d24,0x83c920704b6096c1,0x506082830510590,0x4b6096c12d825b05,0x1051051051a69a45,0x773bddcc19ee63ff,0x9679679679679dcb,0x3453cb3cb359ed96,0x7b3b8551edb6d90a,0x3efb6c3ce2ec39f8,0x5c2e51d2a3a5474a,0x8d65dd697b1a97d2,0x1bcb3cb3cb3c6bc6,0xb2db63e599ace59e,0x2dedb16f635ba2a6,0xf6db6cfee3dfb6c6,0xb17635e170b93763,0x4dc2e95e74dacb96,0xd81cb763a4369249,0x7f70828d2cd2482,0x43b29a4091df0828,0xd2cc91c741051a59,0x841468b74d32b5e7,0x95dee570bea2ea5f,0x330dcce915662acc,0x5147dc5145150f7a,0x145598ab315662ac,0xd16c5598a28a3b15,0x14c543b298a2a247,0x5d0a48df8a8542d3,0x4cce999d333bdccd,0xa5ec6a5ec3a4b63c,0xe5b3596cd65b35a6,0xcd60b3582cd60b35,0x8ef8eb96db1cb683,0x2d96db1cb69b2da6,0xcb6432190df7f076,0x3d5b03ead9fc8663] := by decide +kernel
theorem a4 : Q 32 [0x51,0x4abc5145198b88ed,0x61c51556d0a28ec7,0x628ec5453150a28a,0x85428a3314778f0d,0x2a4c28ae3a54505e,0x2cb24a5c54292282,0xc462399abbccd65e,0x67cccc5bc25d59d8,0x61b1714dac38b88a,0x28a28a2a2a7428a3,0xb19bac5c49845c52,0xa2e228ec7628a854,0x28a2a150a49478a8,0x52450588c4733bdc,0xcdb5e66dbf331670,0x8f5676186d129fd7,0xdd7dd7dd7d29728f,0x87d87dd7dd51d51d,0x51d7591ebac8c462,0x3e55def6b2f8b567,0xc5943aac3628a28a,0x9bc2acc5150a2a1d,0xe15d145d85598a85,0x58e145277145c293,0x3ec4ae2edb622717,0xb952a954abdad98,0x3fa978a28a69a2a6,0xf0ab3341418a6a4d,0xa15d07634d609a80,0x28a79f26f5bf25fd,0x8d0b6d8d000049fc,0x1a6915837b076608,0xc5149dc5145598a,0xb31de6c5153cfa14,0x51451d8a8a62a298,0xa0b15662acc779b1,0x4544927a145598a3,0xb59e6d3a4ca5b658,0xa0b1d9243e2a150b,0x4d333a666b2f33a6,0x66d2f6352f6186c5,0x59a6f362acc51451,0x4515137a145598ab,0x31476b35cf156648,0x2c559a1d94c51451,0x50a87628ec515124,0x8e852485c542a169,0xa6674ccd79e66dbf,0x3396758f52f6186c,0x5145145145152dfa,0xc457451451d8a3b1,0x45428a28a2a248fd,0x622ba28a8514163b,0x2483c5588b6ac450,0x588c273315ccf999,0xd3333983bb8d862b] := by decide +kernel
theorem a5 : Q 40 [0x32cf5b967,0x967ad35c0f2ce2b9,0x67b6d6e35ed6ba28,0x2f7db6dad176db17,0x3adfeb74d30ce763,0x3259ad5dc56bce6b,0x5b735cec561b1566,0x2acc5598b88a3315,0x6695156628b88a33,0x1451502f758aa28a,0x28a8177a145150a8,0xb7c5858e2a150aa8,0xad515ab2ae2b7175,0x629d51d8ff115db6,0x9aed35da6bb4665d,0xe0bb4d703b61b4d7,0x69aed2d72cf35c0c,0xd709ae13592d47d6,0xbe76bb7df5af5b75,0xaf9daecc6924902e,0x708b7c28d2cd2481,0x25ae1051a59a4121,0xd94c92bf40a6828d,0x2cc14d051a358add,0xbe56aef2b71795b1,0x3ced8fe674b998ac,0x5145598b88a28a2a,0x5bf428ab3156628a,0x28a892cf428a3315,0x668a62acc5150a87,0x65324adc542a1456,0xedf33577998ae662,0xb99b13ced8fd862b,0xb6d35da6bb4d768c,0xcb1cd769aed819ae,0xd818ced35da6bb4a,0xfcade135c26b25a8,0xfad7abb8ad79d6be,0x76b5e4b1586c54d8,0xb88a331714a8b8a5,0x45c45c71145c4519,0x8a9508514abc5145,0x42a145150a85853e,0x2a160b6aa235446a,0xc37ded65d517f09f,0x567c43631189a9b1,0x8cf75918c66a3108,0x883d9a89eab056ca,0x9e0820820827b249,0x3dd447a88f9577bd,0xacbea2efabbba21b] := by decide +kernel
theorem a6 : Q 48 [0x2e3,0x85598a051449450b,0x142bb85a04082071,0xfb56cdfe6980468e,0xcde000208e08e734,0xd30e715bf3aee773,0xb8b79dd6e745c73b,0x9dceeceeb76c2a38,0xfdb1c3ed85db6c2a,0x36fd85c0c9f621bc,0x42788af1e69a7139,0x85fb1f8a28a28ab3,0x15663bed8a2aada1,0x4e1c5145598ab31d,0xf6c515126ce85145,0x42a298a0b156628e,0xd6721e9d261b593c,0x5058ec931f150ec5,0x43b1456ecf335779,0x9d33315ccd89e773,0xb6186c559a6fb62e,0x228a28a28a8dfd0a,0x2acc5598a3b19bac,0x5599308ab343b298,0xa28a2a24d7d0a28a,0x8543b1476498b8a8,0x54292d47e664b99b,0x6bccd79e6714ea8e,0xa8ec30d8b41bb810,0x4104441b78945a49,0xb3926bf2116c845a,0x4892892866080933,0xf24cde4b24b1192c,0x457613799ab90c86,0xf369bcd5bc514d3c,0x5145145151a3ac45,0x7451451d8a3b1476,0x2a298a282c7628a2,0x8a8933f588ae8a2a,0x14930f15622dab11,0x4174b09ccc5733e6,0x674ccf6616fbb61d,0x3b6d9dceedb0acdf,0xb60582f02f02f617,0x6b73bb6c29266fad,0xce8a3bceec2e24c1,0xf0ac26c315b0f961,0x86d874b0ce615ec7,0xe2d065e041041110,0x64e2d169263e498b,0xc845b2116c104b04,0xb110cc101261e498,0x3c962325888ac26f,0x3e69a5e614ef32ff] := by decide +kernel
theorem a7 : Q 56 [0xfbc04,0x64220968442a8815,0xb3e7820988760820,0x46621945b7041310,0x5b88c88cb61098ac,0x970f37b85c273840,0xdd1e76cb359e59ec,0xee47be2ed967966b,0x3ededb1e78a2edb2,0x172cf2cd6721f9dc,0x6bb593c5518b68cd,0x93f1d7e5a47c575d,0x9dd11bb4ba1375a3,0xc26a9e230de59e59,0xe59acfb79678d796,0x6966af6f2cf6cb35,0x9edb2176db63c714,0x5db642e3a7cb1cb8,0xaed2ea8fba237697,0x5a3c26a9e230da48,0xf7d2412c5d49210e,0xfc2c428d2cd2082a,0x828d1eb9a73e820a,0xa599a8661546b454,0x7d111d34a2d1e135,0x4f5436a84edb4f3c,0xf1cd769aed3bf441,0x60b35c0ed86505da,0xb05c329ae066b84,0xd70c21351f5af3b7,0x2190d6bd97d6bc26,0x6331db69d79d39ae,0xd35da73e89ac166b,0xb6066bb606339416,0xb0582e196186184,0x26a3eb5e23a695af,0x54f5af0988c37248,0xf9cb9b0d86c44d56,0x2ccd86c36426c94d,0x51cb61819b0d86c3,0xd51c1d9b09a69a6,0xc26accd199ac26a3,0xeabe23a616abecbe,0xabea9f0f3084c559,0x8ab315662e228cc5,0x59a54559ac54628a,0x28b88a33152a1622,0xe228a28a81bba145,0x150a8d3c5865e2a1,0x50aa8ad551f561be,0x9a5539b5bb1fe21b] := by decide +kernel
theorem a8 : Q 64 [0x328feca,0xa8aa8aa8aacaa8ee,0x8df2aa894d165165,0xb68c8d9459459478,0x7c33f70997f92d56,0x50e3ff0b55abfaac,0x362acc5c451d8ab3,0x15662acd1ac5c562,0xa8a28a8ce28a2a15,0x622e228a28a821fa,0x145150a857620b8a,0xb1161f78aa88d551,0xf54474d2a9cc3ddc,0x7886c2cc62166110,0x4761671135c0c2ce,0x230815b45f82088a,0xe208204608208198,0x8c88c88c4611188c,0x97088e985c2b4f08,0x77a21b1451519f0a,0x28a2e598a2e22e55,0xb145150a913f0a28,0xb8a1b8b85c28a2a8,0xd407b156385b503c,0x5d5bc856846a9423,0x4730e7718a2e22e5,0x98a2e145145c917c,0x5145171160a2ac70,0xae8a28b90bc5c2e4,0x7171f3e54a25a11,0xaa51cc37dc62acc5,0xc45171146628a2a0,0x8ae2bb88a28a89e2,0x8a2a145145150427,0x588ae8a2a15622a2,0x3c3ff15622dab116,0xd5426a8ad5e69a55,0x3986bb8f11589421,0xf894232108c845b2,0x1088086e85f04110,0x9c2a088888886608,0x2221988c88c46231,0x15d92e141f2190e1,0x69c219e25082e2d0,0x8c84232108c84220,0x207a03c1043ff0ac,0x1023023110cc1044,0x4331188c46222b25,0xc223a698431e13f7] := by decide +kernel
theorem a9 : Q 72 [0xa28a28a28a2a,0x4df588ae8ee3628a,0x28ec7628a2a14505,0x8ec5145151297eb1,0x15d145428a0b1d92,0x90e2ac45b476cb58,0x928d34ccc9733bdc,0xce9998d3897a97b0,0xc3691a820924804c,0xf4826b843f06ee12,0xdc95c79c0cf81274,0xcf08154104104135,0x2a820143300a198,0x286e79e49b39295e,0x49279298e48cb922,0x3e8d552408650408,0x20820a179e39297e,0x49af9294e4923923,0x1e488ba296fafbaf,0xbafbafa95e94f0fb,0xfbacbaa3aa3aa0f,0x591ebaeb23d5a9da,0x9d07cedcd5e7645f,0x63c58c3e2db9d566,0x348d4104920125d2,0x93e105c197829f2,0x271cf021e11fd25c,0x2055041041081541,0x4028660143340f3,0xaf24c7c92972487c,0x948f2441c947746a,0xa920810ca0410414,0x73a72521c931724,0xa3c9217243fc946f] := by decide +kernel
theorem a10 : R 80 5 (p [0xab3,0xc45145145c45198a,0x9502bb88a28a9fe2,0x8a2a145756628a28,0xa826bac45745150a,0xb11417127c5588b6,0xac45b5511aa2b544,0x74d2a9cc57d8ff10,0xd894010232112d54,0x55102b69cf04131,0xec10408cc433041,0x3104b71191196a2c,0xb96db088c473b844,0x64ff638569e171a2,0x1bd85db617267e09,0x2e2a7f8a8ce29578,0xa4ee2a7b8a36e29e,0x5e28a9ee28a28a2,0x8a96fd62ef6c5745,0x14514763b14762a2,0x98a8765314514544,0xa63ac4a6b0e2ba28,0xa8543b299291e2ac,0x4a7c316d25105b2c,0x5b44613998ae67cc,0xce9999cc51dc6c30,0xda77e0524e745f4d,0xf37f2a726f1af13f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 85 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x31ede238,0xf8e233c4678aa37e,0xabaf11b7c7b78f6d,0x8635ec31a719faf1,0xedabfbc6d633c467,0x8ab2b19f55d78c6c,0x678ccd8733197618,0xc7bcc61c66adac67,0x356d6332e71584d,0x3df9a694f7398239,0xf3f6fb79bede6fb6,0xcb17fe18bbe6fb79,0xbedb2cb9c5bf87db,0xcdf6f469ce2ce2be,0x6ae2af9bfde6ff7e,0xb25963aaf98f8ace,0x3d57cf3e773b1586,0xdd629e6fe65e6fe6,0x5edb1476d99789f8,0x9bfaccbff76b6d99,0x79bfbaea7836dbaf,0x1625e6fedb37fc59,0xbfad388c47c98fde,0xccfdffc23c0fcc3d,0x1dc363b1271da6c7,0x66ee9bcd8ed36531,0x1f29bad36cb1da6d,0x8622ec310f61a6e6,0x6c399883b0c3fc76,0x6ee3b3771d8eca77,0x30f729bac771b1d9,0xbb8ecddca7531de0,0xee61de3b29bac770,0x329e0c77aba69a45,0x6a0f7b507d981b96,0xb9bb8739bbe6cddf,0x371b0df3b7cd9bbe,0x6d39f37a34e70d70,0xcf3773778deac31c,0xedcddf5617e6ee76,0xe6ef53c1d34d271e,0xfde67eace87f632d,0x7a43676e16e76fc3,0x75f0cb7c2bcb7f86,0x76fc30a709f5575a,0xf2df5af759db96fd,0x4c25cb7cedea7832,0xdf3b72df54f559cd,0xdce679efee11fb3,0x43f02f3df4770dca,0x10f2a30a30a30c0d,0x107f85d6883bca88,0x37833bcd179973a3,0xa386d72bd1c32c32,0xc30396a6ab05f85d,0x78b4a796a70cb0ea,0xe5d5c38397570aad,0x560af0c0e155c303,0x559df82784c11e76,0x78e07e06f633c702,0xf8d813c6d970365c,0xd96eb01f8db2c05,0xc03cb9d976bd1c0e,0x37038dbad29ea703,0x8de0f56ab819dfb8,0xcbdcf9e768ee61e5,0xae5ae8ee7be00e1b] := by decide +kernel
theorem a1 : Q 8 [0x19dcee2de77,0x5b9d171cee75ddb6,0x775b85c56d8a5f6c,0x2edb61513bec2e04,0xafb12a7c48df11c7,0xc453c49c39f10b70,0x870274ea753a9534,0xb69d0aa2db4ea652,0x412a11415c528994,0x384104104a841054,0x2253e89178df8bfa,0x228e23e1be8857a2,0xffb14bedb6b73a0,0xb65ec2c4f6c0b05e,0x5e1477b6d6e7416,0xcbd85249bf6176b7,0x2ddcd8b8932b3c3,0x2493f1138fbb0c6b,0xd8627ec311761947,0xb0c29c1bc05f3a5b,0x65e776db6d85287c,0xee7702ed8de74997,0x3bb60582f6176db0,0xa4933ec2e2491f10,0xf8f7b0c9fd8634ec,0x313761887b0c27c1,0x9c03d92776554554,0x5545529aa4de4cf2,0xab2aa836516db28b,0x28b28b6d120f1df1,0x9f16f5592f87b863,0xaac25d560bec92bb,0x2aa2aa2aa2ab2a92,0x7923caacaaa2ca2c,0xb6d165b68b28b240,0xe3ae30e2aeab12f0,0xef0bf5582baac8ff,0x1b5e246f8f6f1758,0xcfd78bac67ebc7b6,0xafed122fc7122721,0xf19e2ae2a90be2cb,0x19e233c559483d57,0x5e31b19e2531daae,0xbc63709038cd5758,0xce0708ff8ce062b2,0x5fec474d3fb39827,0xb8fb7db1f71efcdf,0x6d97db1e775e6d39,0xf37db659738eff0e,0xd69cfdbd1a73feed,0x66ae3af9bfde6c73,0xfd6132c755f11d34,0xaafa1b84cbdc461b] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 16 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x2361fe36cb81b,0x2e06cb758778db2c,0x3786717ecbb5e8e0,0x71b81c6dd7530bf0,0x38de0f56ab0af030,0x9e11c1f83749e0bc,0x1381f49e05c07807]) = true := by decide +kernel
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
theorem a0 : R 0 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 1 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : R 0 4 0x3807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 4 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x1701e03,0xc03807428a803807] := by decide +kernel
theorem a1 : R 8 7 (p [0x5,0xc0b81f03e8515017]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 15 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x1a6,0x9a6ec45c03a47b49,0x512ada4856d24a7,0xc00a7e1a69a6a519,0xa69a91ed448d4925,0x3e69a69a69a0d34d] := by decide +kernel
theorem a1 : Q 8 [0xa6ac29,0xa6ec92401c07a492] := by decide +kernel
theorem a2 : Q 16 [0x2485c924851520,0x2e28aab62a15482e] := by decide +kernel
theorem a3 : Q 24 [0x156c2485492c9,0x2495411ec7a823d8,0x1701e1051080f67b] := by decide +kernel
theorem a4 : Q 32 [0x4e07c07,0xe79e0304e01f601a,0x5901f00f92092152] := by decide +kernel
theorem a5 : Q 40 [0xa19a69a69a,0x6a428a9242849017] := by decide +kernel
theorem a6 : Q 48 [0x12428a90a28a2,0xe485150a2a364885] := by decide +kernel
theorem a7 : Q 56 [0x46d9c370b,0xc8b82f05e69a69a6,0x9a28a12428a92152] := by decide +kernel
theorem a8 : Q 64 [0x6da414500fc2,0x38a69a69a28a8dc9,0x60fe900e0dc17837] := by decide +kernel
theorem a9 : Q 72 [0x45d2af8abcd345,0x351a69a01a6a5504,0x7b1ea1ea09e11c20,0xa288248279a2c936] := by decide +kernel
theorem a10 : Q 80 [0xabc,0x6800034d34d376] := by decide +kernel
theorem a11 : Q 88 [0x802500022068b22d,0x1b79a69a69a2a34d] := by decide +kernel
theorem a12 : Q 96 [0x74c9617c86,0x15c0747c2b9a722e,0x63bbf47c8b800f78,0x4a007bc04a0001ef] := by decide +kernel
theorem a13 : Q 104 [0x5d82,0x419d00be8d34d34d] := by decide +kernel
theorem a14 : Q 112 [0xb85150a28a15c514,0x2b8ab640fc37e42e] := by decide +kernel
theorem a15 : Q 120 [0xdb0a28a28,0xa28a28a85141f877] := by decide +kernel
theorem a16 : Q 128 [0xee1b,0xc239a2ecc5df7b17] := by decide +kernel
theorem a17 : R 136 4 (p [0x4904f068b2,0x2d11b24429a2c936]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 140 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x5,0x145146629a28a282,0x28a2a6c5c2acb4e2,0xd1382083b0b81041,0x5a7041007041c08a,0x8219c0e0e9a2082,0x4883d7c4024f5,0xf003ea6870410410,0x410410410ac042b0,0x10a820820837d09a,0x1c104100700c4440,0x4104104104105235,0x41248245a1b22c2,0x550410410815410,0x40286601433d91aa,0xa4810ca081041076] := by decide +kernel
theorem a1 : Q 8 [0x23daaa4e92,0x82099075411ec10,0x170423d84100432c,0xa491a82092041082,0x3504a8f5034d41d7,0x50052004045c0322,0xe01248d41058a408,0x210469a3d412a68c,0xd0354603a9250041,0x24c8413211401082,0x8840eba92a923410,0x820504800783b012,0x4107b3d008304100,0x79a6b10d35cf7d9,0xefb27a924aa02a49,0x4d02a598150cf6] := by decide +kernel
theorem a2 : Q 16 [0x2491ec,0x208248f60821043d,0x412a3d46a06875d4,0x8d4104924122c248,0xb081541041041350,0x2a820143300a1982,0xa35549021941020,0x8208209a2013d100,0x20011680004af84,0x441ecd441e81380f,0xc10017c104f44367,0xbeb43cf7d93d45c0,0xfa04e0820820820,0x2e0820c042b010ac,0x42a0820832ce0df,0x400f820c44033d10,0x1041041041041987] := by decide +kernel
theorem a3 : Q 24 [0x1,0x2052047340fd2041,0x4082083b24901ba0,0x8248146f04208021,0x321140105075d492,0x8209209162a0b60,0x5160820820820822,0x820f6811702096d0,0x652409ec10410520,0x41043282040d9046,0xab01050229a82355,0x34d350cc0350cc1a,0x867b1a6820820820,0x82080b820a518076] := by decide +kernel
theorem a4 : Q 32 [0x937b8290,0x3ba49037a400dd3f,0xc19e205f48008105,0x7c09e9200201f5a7] := by decide +kernel
theorem a5 : Q 40 [0x12482082,0x48104208d412a3d4,0x1041d7516a0210e0,0x820820a1411982b2,0x4107f1451451455,0x10a28a2a8c504142,0xa8c51466854a8a68,0xa8559acd1a8b4282,0x3304104104d14119,0x82b204107f145145,0x14542a1451451410,0x50a28cc5345428cc,0xd150ab359a35023a,0x468207e81a69a69b,0xb249081049026841,0x412a3d46a06875d] := by decide +kernel
theorem a6 : Q 48 [0x8b,0x458505458208209a,0x81541040268439a0,0xa19ec9246a082481,0x4208d412a3d40d3,0x5075de58040281ab,0x212e12428a023c0,0x13a412d39a084cce,0x90a2a2c205504104,0x104100a198050cf6] := by decide +kernel
theorem a7 : Q 56 [0x495492092350410,0x47a09002fd92551a,0x904920cce82411aa,0x820a40235534d082,0xd937bc081428a90a,0x28414e90a284ff46,0xf09f00d48d45a505] := by decide +kernel
theorem a8 : Q 64 [0x13292a,0x825422825520a706,0xf0820950951ea082,0xaaa92a924124682,0x1048de86c994904a,0x84504aa413e0ce10,0x4104a857d0c746a0,0x6875d4924aa0802f,0x8490300ab1090d92,0x55235048245a1b00,0x44e580205f8b8059,0x85f9a8165004d042,0xdd02ba469a10406c,0xa34235504d09701,0x5e0235534d4020b6] := by decide +kernel
theorem a9 : Q 72 [0x48d,0x4104924122d04916,0x102a820820826a05,0x504100a198050cc1,0x51aaa4810ca0810,0x4104104149235041,0x240821046a0951ea,0x69a83aea4940104,0x932104c84500420a,0x2103aea8aa921b0d,0x40a410524926c924,0x5a051a11aa82683b,0x828235534d0820b6] := by decide +kernel
theorem a10 : Q 80 [0x3960100f20d4810,0xdf0921450100790d,0x70cf492490410490,0x48b4360516082082,0x82083d829d00820,0x83b20ca4813d8208,0x20a408208650406c,0x82355041429a8235,0x534d37940d081ab6] := by decide +kernel
theorem a11 : Q 88 [0x72c0202481c0,0x200e492082092091,0x790db028b0410410,0x7020f60a0083b025,0xbd9065204f60820e,0x4810410ca0b6c011,0x39600125bc3dc25b,0x7b9a8165004d043,0xbd06ba469a10406c,0xa34235504d0df01,0xce0235534d4020b6] := by decide +kernel
theorem a12 : Q 96 [0x1248280f826,0x8a0d6c1145350041,0x41ec10410170410,0x520661458800f274,0x1486750a05c815b2,0xacc087461b6d9dd,0xb4db6d924a008249,0x98ca0ca0ae201082,0x88401903d1503451,0x4042a00808000f09,0x44e58110182cf6] := by decide +kernel
theorem a13 : Q 104 [0x19cb004117012117,0x3502ca008221e841,0xcd469b0508200de5,0x804206a002107051,0x608268a0820820f6,0x8104104141949027,0xb041041481060a08,0x650400207a280244,0xd145085403fc000,0x5e1281fe020009c1] := by decide +kernel
theorem a14 : Q 112 [0xdca7f,0x89b80c5c25e2a037,0xd9601a42823e01c2,0x3820edb20551414d,0xed81040ff03b64ff,0x12702e11f406e324,0x3837611f11fd81c9,0x2db6cb2c2edb6d85] := by decide +kernel
theorem a15 : Q 120 [0xc00ba19c506f,0xc33db89b893e1806,0x27e0cf9611fc25e8,0x60a487140c03170,0xa0bfb0a00c20e286,0xbe1b9010b807c867,0xaafe018bce018a80,0x62823ec03179041d,0x85d8104062829b07,0x61702081fe07025b] := by decide +kernel
theorem a16 : Q 128 [0xd13487c03142143,0x7f6db49b87fa1423,0xf22c205504104108,0x1541040286601433,0xdb2130b7022846b3,0x91aa8351376342b8,0xa01a0d5516102a8,0x20820840aa082014,0x3300a19ec8b14516,0x204f628141518208,0x285046628388a004,0xa198a00208ab359,0x64b6c80d2ae283be] := by decide +kernel
theorem a17 : Q 136 [0x2220f66a26a0f,0x707a28e27f04101a,0xd10d9efa18f24f4,0x2aacc288b8bb6c1e,0xf86176021e28590a,0x83bf0dc8030b8062,0x873ecb6cb6428a36,0x12ee2a42a0a7c33d,0xbec00628fb2c8541,0x3fb2c006b6408a28] := by decide +kernel
theorem a18 : Q 144 [0x6882080010,0xa180a87003e8208,0x2082083010ac042b,0x10a820820df4030,0x33d101041041052,0x48d410490208411a,0x82547a81a6a0a351,0xa4940104932104c8,0x4500420a21028d46,0x92a8548d04241540,0xa415405145492550,0x1524802684054330,0x45145145145198a6,0x8a8514d145145145] := by decide +kernel
theorem a19 : Q 152 [0xd0c10410,0x410411546083da05,0xa0a0ca4813d8208,0x312041081033400a,0x2a08d541050a6a08,0xd54d34d35006a198,0x428a28b88a28a28a,0x85145150a2c15414,0x534d06020820acc1,0x41341433008a2a4,0x6a0824920a8682cd,0x2a1840aa08208209,0xa815410566014330,0xa19820a35549040,0x85502082082b3041] := by decide +kernel
theorem a20 : Q 160 [0x240a404278,0xb3c42be9008022ae,0x29e8548009207249,0x24104124150d0145] := by decide +kernel
theorem a21 : Q 168 [0x5145,0x145154428a28aa31,0x41050a3314519a15,0x2a29a2a51a8d1b43,0x42823304104104d1,0x4119820540822fe2,0x8a28a28a85428a28,0xa2820a145198a68a,0x85199a2a51a8d1a9,0x240a342a69a69a68,0xa2a4908104902684,0x10412a3d46a06851,0xa8d254f177485bd2] := by decide +kernel
theorem a22 : Q 176 [0x9246a08248,0x104208d412a3d40d,0x35051a8f960100a0,0x6a0465c215214503,0x1e1208d042cccea2,0x145a1840aa082082,0x820143300a198a2,0xa490410490208411,0xa82547a820828d47,0x4350118704104105,0xa08cc102a04117f] := by decide +kernel
theorem a23 : Q 184 [0x11aa820a402355,0x34d0821454a9f021,0xa7428a90a2840a42,0x8a213db9c67c0352,0x3686941687430a0b,0x430410413502a820,0x804d187341433145] := by decide +kernel
theorem a24 : Q 192 [0x4ca48254,0x228255219f167082,0x82a951ea3503428,0xd469249541015f09,0x206040558a028a92,0xa91a824150d01450,0x89cb000837e8543,0x7e6a0594013411b7,0x42ae91a68410028a,0xa34235504d19703,0x5e0235534d402085,0x152552480a923504,0x10c7a080a2a4aa35,0x2092483acce2a092] := by decide +kernel
theorem a25 : Q 200 [0x8d5,0x5241021540820820,0x820829246a082481,0x4208d412a3d40d3,0x5051a8d24a008249,0x9082642280210510,0x8146a3515524361a,0x814820a492414517,0x1145171145c52a2a,0x171145171150ab15,0x18a28d38bba150a8,0x5c50a92a1a051a11,0xaa8268b782823553,0x4d08208515255248,0x248d04209b9d0145] := by decide +kernel
theorem a26 : Q 208 [0x2008e78e,0x3a492482082482a1,0x8a82145068608208,0x20820822a8c107b4,0xa141050652409ec,0x1041052041081080,0x20515046ab01050a,0x69a8235534d40d06,0xa198350a2a46a082,0x4920a86904a86102,0xa820820826a05504,0x1040286601433041] := by decide +kernel
theorem a27 : Q 216 [0xd104100024107e0,0x83f801f41041041,0x808560215809ba82,0x820df4400c44400,0x8208208201139600,0x83de85487bcd40b2,0x8026823ce873d234,0xd08200514146846a,0xa09a3ae077c046aa,0x69a80410a2f2c020,0x140d408eb84a2145] := by decide +kernel
theorem a28 : Q 224 [0x3fe69a,0x69a69b4b0982cfe0,0xd20d2c146f047de7,0x623c9d21b45d0c46,0x23c9d21b45d0d766,0x34590cc68ba19a20,0x8200048116000b34,0x5c00fa0820820c04,0x2b010ac04dd41041,0x5660df4400c4440,0x820820820acd83d,0x6de0fd55d6dd1743] := by decide +kernel
theorem a29 : Q 232 [0x484644e4be,0x61609e38e230d92f,0x9a411c87cd34d343,0x61b04960f20d2081,0xf8242e43e690ba40,0x8041055041041145,0x1ff20f1192f9a436,0x6e40e92440e8209,0x2047dc10820084c8,0x4500414146a309d2,0x1be436deea9e3fe2,0x3a5d3c361b4ff84f] := by decide +kernel
theorem a30 : Q 240 [0x286,0x20247e082082102a,0x820820a198208cc5,0x152484082481042c,0xd04e8412a3d46a06,0x851a8c211d22be43,0x60ee2de883d87e92,0x591bd20ce2ce8262,0xba5f3482f8afa413,0xa497cd21ae2ae908,0xc8bc97cc2c33c53d,0x209d24be690571cf] := by decide +kernel
theorem a31 : Q 248 [0x10a2315f34b0,0xd84b8eb8ac4793a4,0x368ba18ac479345d,0x21ba1a3748684c11,0x59bc9a48e6d268c3,0xa2c40491c1041042,0x550410414330411,0x9ec9242041240823,0x1412a104a8f51a81,0xa1d745623c9d0e90,0xda2d0ba450d09822,0xb379348fcda4d087] := by decide +kernel
theorem a32 : Q 256 [0x12428a1315f21ba,0x42dc79d2423158af,0x9a42bc77c462b67f,0xa4368dedce90a2b0,0xf8ac93e90d84f8cf,0x8ae9c9d34b45d0c5,0x623c9d21b45d0c56,0x23c9d21b45d0d0b8,0x462be6c61b0df197] := by decide +kernel
theorem a33 : Q 264 [0xd0c1,0x4104114107b0528,0xc020ec08a2a0ca40,0x9ec1041c90208408,0x428a2a4904104902,0x8410412a1041051,0x808883d9a89a8809,0x3c8de0820341a209,0x3df495e4f404c57c,0xd3487b8dfa485142,0x62be43748778dba4,0x8462b15f348738d7,0x8098af9a690bf1ef] := by decide +kernel
theorem a34 : Q 272 [0x2c,0x388f27486d174334,0x41040009056c0d5b,0x801f410410418085,0x60215809ba820e06,0xfa01888820041041,0x70044e58110c90a,0x2f2c020248041248,0x2082482a1e405145] := by decide +kernel
theorem a35 : Q 280 [0x34d340,0x26ea0dc09a683320,0x4d10410002408b00,0x22e007d408208208,0x3010ac042b013750,0x41041be840824ce2,0x801041041040200,0x529119249b00688,0x20801060820821b0,0xd9ec93d86b35806c,0x8208203041032683,0x4435188c91196db9,0x8c97c97cc2ce603] := by decide +kernel
theorem a36 : Q 288 [0x1b6db619e14659,0xedb68167b0b8502e,0x88e92d101be82084,0x29a68904342b0d34,0xd669a69a04104100,0x20c10416c104367b,0x24f64b4d36020820,0x9a08215141041041,0x3d00d060820040a,0x8000341a687d745,0xa2c007d041041041,0x4137d8085602158,0x9ba820ec0df7904,0xdf4100c041041076] := by decide +kernel
theorem a37 : Q 296 [0x13f882080146f,0x6082080c0410623,0x24465b69a4ee0820,0x820824de083b0104,0x1040048116801b02,0x8b04104140cf4158,0x82082083b088800f,0xa0820820c4441003,0x1041d8082082002,0x408b036051608208,0x22833d0410411702,0xacc444000fa0820,0xc062220822041076] := by decide +kernel
theorem a38 : Q 304 [0x2,0x13fa7f8301538124,0x124053fc94b80409,0x20041c001c9479a5,0xe20208041041076] := by decide +kernel
theorem a39 : Q 312 [0x12,0x48408247b4082314,0x12a6a0aa0946e9a8,0x1a02a8b0603a8208,0x208208c6826ea682,0x9638257e56e6c36,0x1b0d80820824de0c,0x4134d34dd4d3557,0x4d34d34dd4d051e6,0x8250e0110d34d34d,0x3760248208013608,0x20341a21becf649e,0xcb6d009dc100abc0] := by decide +kernel
theorem a40 : Q 320 [0xd,0x10410020c1041043,0x61b3d927b2db5dbe,0x22006bb7c040869,0xa90e096fc0084a42,0xd700d86838d83961,0x288b081541041041,0x4100a19804dd764,0x5880967820820820,0x8c0828660104b1c1] := by decide +kernel
theorem a41 : Q 328 [0x1e800,0x480d1041016b8140,0xf4d020024e5be,0xb80002779002915f,0x848ade27fa37c341,0xd35161488b45c5,0x222c104104180856,0x26967c04dd41076] := by decide +kernel
theorem a42 : Q 336 [0x41,0xb01be8209a55e089,0xd820869ba9a6ec0,0x7a00120341820811,0xbc01b0000f60854f,0x2006440f704006c0,0x7a0d1009022c0d81,0x50d76f824936061a,0xedf0bde49249c97b,0x80511013412ef053,0xf0410d90d34dd810,0x6c06fa082696fc2e,0x714d82086874d376] := by decide +kernel
theorem a43 : Q 344 [0x1,0xbe88208010608208,0x21b0dd67b24f61ac,0xd60df41044041041,0x410403641041041,0x40a9a0d10d46232,0x4465b69a20820004,0x8116000117003e82,0x82083010ac042b0,0x1375041041041be8,0x622208010410410,0x41044f4486c34030,0x4104924d8008b5cf] := by decide +kernel
theorem a44 : Q 352 [0x444007d04104,0x1062220801041d84,0x6fa0820d10d8208,0x69a69a69bcb00c09,0x1a0987820109445c,0x410403e82082082,0x85602083b000183,0x804bfc10175cd340] := by decide +kernel
theorem a45 : Q 360 [0x5d,0x98d164331d0d1691,0xa82092482a1a0a86,0x102a820820826a05,0x504100a198050cc1,0x46aa920810aa0410,0x410410441cb12200,0xc06fb01be8209,0xa61e5fe0993c1043,0x4d5d7820869a69bb,0x4441ecd44d441e9,0x8f98bc10410410d5,0xd79ec93d96da07a0,0xd10410002408b036] := by decide +kernel
theorem a46 : Q 368 [0x69e69a3a4080410,0x5504104104cbccfd,0x63c964fe433199b8,0xd248cdd041240c8,0xf821040821940105,0x6404c866327731b,0x4d53ccbd63c869fe,0x6331b4d3fccbcd34,0xd34d3519c260a378,0x2430519c191f051b,0xcc6634590cc6d345,0x98cc68b2198da68b] := by decide +kernel
theorem a47 : Q 376 [0x24974c,0xd9c9660e436980d2,0xe990c965fe8ced30,0x1a33fe990c966be4,0x36980d04d768ce54,0xe434b701a4132192,0xca7c86d31074ba66,0xae4b29785b4c06b1,0xe632594790cd3c06,0x69a69a698cc6092c,0x1287048609a38203] := by decide +kernel
theorem a48 : Q 384 [0xc6634590cc6d345,0xaecc68b2198da68b,0x45c00fa0820820c0,0x42b010a820ea083b,0x104104008304105,0xb0410d9ec93d96da,0xbb31a2da64331a2d,0x766345a2c8663698,0x46e92434260aecd2,0xcf3406690cd69a58,0xf21aecabcc6d3957] := by decide +kernel
theorem a49 : Q 392 [0x92,0xe9aed765ce436980,0xd2145e9aecc3d19c,0xc6d301ac7aed1bc8,0x66369a37a428bd35,0xd9b790cc6d301aec,0x868b21a33a5ba2d7,0x6634590cc6d345ae,0xcc68b2198da68b5d,0x35d96fa3398da603] := by decide +kernel
theorem a50 : Q 400 [0x802500032,0x4ba6bb2599390da6,0x348517a6bb31f46,0x731b4c06974d764b,0x3174676980c2220f,0x66a26a20f4dbcd7e,0x820f4d06886fb3d,0x927b3df404d765ee,0x4321b4c45d2428a1,0x35d97798c86d310f] := by decide +kernel
theorem a51 : Q 408 [0x7fc46e,0x9e1b81739a7fc7be,0x42325f270f0b3980,0xf242325f26ff0b39,0x88fed908cddc97cd,0x27301a46a0824904,0xa3e80aa3e102a820,0x820840aa08201433,0xa198a8d5524102,0x1540820822c06fa0,0x820dd0410d34d376] := by decide +kernel
theorem a52 : Q 416 [0x1a74e1b25f30,0xb3980f2119cf92f9,0x859cc060df403111,0x400820820ec2f28,0x542e93f179041c2e,0xc08a0e2b0b810702,0xe8a28a883d87c967,0x2f0b398939c7f31e,0xe71e2a156d85d8cb,0xf603fe288c574f14,0x362c0b8b1fe9fee3] := by decide +kernel
theorem a53 : Q 424 [0x1451,0x45145479e8514514,0x514547ce8514534f,0x145145145151efa1,0x451454da6c542a14,0x5150268e8542a152,0x6c13d71453cf5b61,0x7633f20f1587c525,0x8a78e2d229db89bb,0x8f19fa1192f93bf8,0x59d78978a28a8514,0x58ff14514514edcc,0xdd1d7a145145150a,0x2a4a34924947d284,0x70d92e8be167393f] := by decide +kernel
theorem a54 : Q 432 [0x484,0x682e4be616a0e034,0x8740f25f8fc7f339,0x80f243a9fa0392fc,0x7f3d980e37c97e3f,0x99cfc603c8467fe4,0xbe6167ce0334fdc3,0x64be6167be03c846,0x7de4be6167ae0336,0x2bc364be61679e03] := by decide +kernel
theorem a55 : Q 440 [0xfde11,0xc6c28b88a28a2a14,0x53c714e5c5428a29,0x1ba1f83bf030b905,0xc548e9cfbc634468,0x5e4be61686e033a7,0xe50bc3681e80f1be,0x85484edff5b171ab,0x8a85c45e320fba2e] := by decide +kernel
theorem a56 : Q 448 [0x8dd21a1,0x304566f26a239b49,0xa89f4350144f0410,0x41050a08cc102a04,0x117fd04c0b781142,0x359c69a0306a26ec,0x69a88f80341aaa2c,0x40511c1041042055,0x4104143304119ec,0x924204123da04118,0xa09535055251ba6a,0x680a8a28a28a2a8,0x8514515462820a14,0x6628a3342a545345,0x4a351a3524840824,0x810462825420951e,0xa350343ae83ff036] := by decide +kernel
theorem a57 : Q 456 [0x14308154,0x104104205504100a,0x198050cc5145623c,0x9d21ba1a2e86102a,0x820820840aa08201,0x43300a198a2e82a0,0x56170b8dc69a0314,0xd19ad85c69a48f86,0x35dd9766345a2c86,0x6369846e90d0982b,0xb3515cd019a4335a,0x68b1014570410410,0x41181050cc104b1c,0x11588f268ba43743] := by decide +kernel
theorem a58 : R 464 5 (p [0x2220f66a26a26a0,0xf68be87f04101a0d,0x689ec9efa4af124,0x23158af9a541c062,0x8a28a28b88a85145,0x42a1451546a03dac,0x2ba49e8be3015215,0x61588f27486d1743]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (A (s a21) (s a22)) (A (s a23) (s a24))) (A (A (s a25) (s a26)) (A (s a27) (s a28)))))) (A (A (A (A (s a29) (A (s a30) (s a31))) (A (A (s a32) (s a33)) (A (s a34) (s a35)))) (A (A (A (s a36) (s a37)) (A (s a38) (s a39))) (A (A (s a40) (s a41)) (A (s a42) (s a43))))) (A (A (A (s a44) (A (s a45) (s a46))) (A (A (s a47) (s a48)) (A (s a49) (s a50)))) (A (A (A (s a51) (s a52)) (A (s a53) (s a54))) (A (A (s a55) (s a56)) (A (s a57) (s a58)))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 469 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x21b041110,0xa804930411100578,0x204623a813c44432,0x96c02832dc4da6e,0x228c77d249329505,0x4124808e8a64921,0x403f4cb2db4c820,0x84c8450453201641,0x4196c32c8008834b,0x7074598e0e802696,0xa150807a2e6c2e81,0x7f78802f4b21500,0x1745c04a2b3fbc5,0x80792493898efe17,0x120b80944924925f,0xde492027249c48a4,0x9248674b490c8b31,0x243249200f00a216,0x7f78b00f0092406e,0x992e0e9311c1d24,0x927617124924bfbc,0x92403e4938914924,0x9003a202fd7dd5b7,0xeebec33f5f646027,0xfc2dbf61f75950,0x6db47547541eb239,0x1a2db6da492753a0,0xa03b410cd24ea749,0x24628229a6596da7,0x410422824db2fef0,0x8a74329b05368320,0xb21965900bb2aa2a,0xa2aa2ab2a803c00f,0x2aa894d165165b68,0xc8d94594594596cb] := by decide +kernel
theorem a1 : Q 8 [0x12a95492,0x82c424ca54d067a,0x5422954892414f10,0x95082547a8219841,0xd740020820888551,0x6d804931500a68c1,0x23351110cc10444,0x141cc7188a31b4ab,0x2db4ca49041048a6,0xcb6d2a4a0d14c4a9,0x54890639212a0a68,0x84114c14e503fa08,0x201f875d49329549,0x50820914d2a92a49,0x2104114c865105fa,0x64165109908a0500,0x43aeb20b76554554,0x5545529aa0af053c,0xaaa25341b28c8d94,0x5945945b6db4413f,0xafbafba825fdd7d9,0x1823c10f0fbaca07,0xfd65d51d409e8ea8,0x3d64723d647239e3,0x8000220562215440,0xef00049300de2220,0xa70020c08c44328b,0x6e6a0141a6c12d88,0x9b2dc451033a4926,0x4a605f4a83420924,0x533dbb7d2a49210c,0xc24ca64209908a08,0xa64141a6c02c8659] := by decide +kernel
theorem a2 : Q 16 [0x10b808c8405,0x519080034e117822,0x20a7041023110ca2,0xdb9a882220883e09,0x8db1145968a6954c,0xa54d103a5422954c,0xa482542a884aa419,0xf08785884104a8f5,0x550415544a00811,0x9080aa20065c20f0,0x411101ff8204623a,0x825c44433041110c,0xcc7188a2fef4ca65,0x2acb6d2a114a8452,0xa907dd2542282542,0xa8a418f07f841041,0x2a3d410415552a95,0x49208208d0f7a542,0x29508a552a7b2490,0x820950951ea0820e,0xba1e70efa2c90eb8,0x73c38e4a21bf5436,0xe1af0d3867c32e18,0xf2492627eeb7241b,0xe4924831c9249449,0x6430e17f24905792,0x8f2492492494490,0xbbb216f251242cec,0x857c90582c2aea85,0x3c28e0b213f09b92,0x12f093847c22e10f,0x8383fc964954907,0xbca0ef25525124a6,0x4924c4fdd6e49249,0x24924920a72410e4,0x924924920b058004,0x10444039e000906f,0x920a78c544104b11,0xccadb908806f111,0x241af04c6d92cb1b] := by decide +kernel
theorem a3 : Q 24 [0x644feca,0xa8aa8aa8aa53544e,0xe26f95544a683651,0x6dc8d16516516db6,0xc00011110aa22678,0x2000926220a70400,0x83110ca2db81188e,0xbc880b2096c33118,0x8865985b2da49264,0xa625f4a834209245,0x33dbb7d2a4921050,0x474ca64209908a0c,0xa20a6d06416432ca,0x65949912a09912a4,0x83ce13f0824ca542,0x26895c22866ace5c,0x2295082642282083,0xaea652a24f123a64,0x4a9508a6532ca410,0x87c085d041f7483b,0xe8b09b84104102dc,0x27d041075d4ca54,0x229508a542a888fd,0x2a99495642542282,0x5520eb84bc208254,0x2547a82083ae8940,0x6aa8c84408801cf,0x93c4408de082088,0x8651117c08cd4022,0x3110cc44332db50,0x89d32994a8452a11,0x4aa421f495355442,0x5422920e3847c208,0xd412a3d40d35075d] := by decide +kernel
theorem a4 : Q 32 [0x444,0x42b02b0004931105,0x3968801062219811,0x9a88096d904b6223,0x2d45971188a20678,0x5b2d800812541580,0x4450640020b5d408,0x728b0820809fc09c,0xa08201d005ae0232,0x11023210a802bf15,0x7c4414e082088865,0x16dc08c475e44441,0x167c104462215565,0xb6a29a5532953458,0xe950aa2994904a84,0x50552a90adc54e10,0x4104a8f504105554,0x5c04a22bf15b86f9,0x24924914b9249249,0x304780944924913b,0x92493c924924924c,0x4490cc24324c4490,0xc92482c02881578a,0x9c37c804c9490a93,0x2504c44905324924,0x9249249244de4924,0xf2492492492482c0,0x2088814fc100048,0xa5c980f73d053822,0x21995b704b211112,0x451f041258882994,0xe5b6a552a9241041,0x2652a68a1d2a1545,0x224918a0aa542095,0xafbca08285b875d] := by decide +kernel
theorem a5 : Q 40 [0x4869a6c3,0x67a6cd4dd6624926,0xc34170d86ab061e0,0x96e025b85b341d4d,0xd750279a69ba9aa9,0xbaeb2388a31365b3,0x553750004721509a,0x5a8540160640062c,0xc5120c419d2d41d1,0x66283231380023e1,0x83b916d648558b69,0x26767502ce090a90,0x2f128545348a690a,0x806321502906900f,0xd0008125415d2dc1,0xd800020c1d696a08,0xb0b60b2003816c30,0x7760060e02321102,0xa8c84002ff17bc44,0x14e0820888660466,0xa2221982088c4516,0xdc465a8b2e5b6a2e,0x25117f83a264924,0x922e727120bc4c04,0xa24938924064924e,0xc4c4490ce9692198,0x48649c482f600a20,0x5ee0e01804c9490a,0x9325c1d809249276,0x249c492032492762,0x7120bd8002088817,0x7c100048b9c981d3,0xdcf441110cc12c84,0x444916fcb4412596,0xa2cb88cb658dcb6d] := by decide +kernel
theorem a6 : Q 48 [0x1ea3,0x231881041051fe09,0x49418c60cc7b1154,0x919b9304447b0410,0x20e1325940ff2494,0x14ca630141206c1d,0x160ef6100629a3b0,0x4ad92cc5c3bd24ba,0x5b85d017a5b05906,0x5e00008968760560,0x540249968760cbc4,0x3b04196eb04f0ec,0x1032880c12db2cb0,0x5b8198c82ccb6236,0xb2e1ef188a206780,0x88216c2b13615,0x9260832700b9e3,0xb04410b6194407,0x137abdfc33042d82,0x8305361988a22679,0x6c465a8b2f0c20c9,0xc9c24a05c2238494,0x5347789831fda69a,0x6d6c928bb6000364,0x12d0ecc43a04b041,0x2d0539462f3185d6,0xa709825a0a7310c,0x9a0d058b60ecd35c,0x96512fcb64b2d963,0x692499298c5d2a0d,0x824914cf6edf4a9,0x24841499d3299059,0x4194194d86516da6,0x4328829b41905901,0x9662ee0223215000,0x930096e0e888e0e9,0x230744470400620c,0x3d642920015f0c1d] := by decide +kernel
theorem a7 : Q 56 [0x1bf808,0xc8441210a8036f1b,0x3c11105380111111,0x1d60888237782231,0x19110aaa8b809446,0xde0331c79c924924,0x9246be4924932670,0x4128924923b24924,0x9848649889219262,0x248649244ee49249,0x317700a206ce0331,0xc79c0264a0992921,0x5262248299249249,0x249249248ec92492,0x49244de492493177,0x82088801c0012,0x35f2608a8299224a,0x27a33822248d5e09,0x2c4649414ca60c36,0x436116630dd45989,0xb2486c35c6209cc4,0x58a1082c16404fc9,0x200be000390c366a,0x6a0e1a839e9b351a,0x38cfcd86c355834f,0x361b0d86eb136682,0x6eba825cd355375d,0x64669bacf7d88a26,0xaa6ea8b3613ab8c0,0x6347e49249245247,0x64a24919b9248a48,0xa49a4c44534664c4,0x51aa931134988924,0x823c92492404e492,0x480e03ac7180c67f,0xc9249b0c24d84598,0x926ea2cc4d249245,0x251248a48a492087,0x24924900f9249203] := by decide +kernel
theorem a8 : Q 64 [0x9,0xcecf45aad9389246,0xbe4a24a649389249,0x149c48b8933d4866,0x49248a5f1248a4be,0x9c9241624a061cb8,0xbc827d2492712292,0x62491ab8a48ec92,0x64a0992e05b2626f,0x7613063f89d0164,0x9228fc4e25f4e200,0x51c68a69248448a3,0x8fc0e04162005104,0x10406083c83810c8,0xb1360c1a16c10c8b,0x310416c10450f81c,0x96f6db6db6176d8,0x71fb5b95a33db6da,0xd4aedb642eb72d68,0x75d49559d49dcb3a,0xb2190a93a920924a,0xa350480e1d248540,0x824ea2f8a3872492,0x49241649249337f2,0x4919b93891492712,0x1916624924831f13,0x89058007b04102b3,0x10e81e924c12d131,0xecd4410328cabe6,0x3abcbc3a080416e2,0x6c12dc45105fc98c,0xb5165875d0011009,0x2a0a888a0c800410,0x6fe8211e74584101,0x31082004fe001177] := by decide +kernel
theorem a9 : Q 72 [0x3bf104b400e6,0x23900975b9304058,0x760ec3b09825a0a7,0x280e630bac14e130,0x16482c91d805c965,0x77cb64b2d96363b,0x70475e300c124c94,0x1383a493b6c49203,0x1491ded89241ef89,0xd800074e2096801c,0x12eb7260968760,0x761304b4332b6e63,0xbac410b6482c900,0xb92ca0ef96c92875,0xd000820d2dc1d166,0x383a04d2d42a1ca2,0xd6c2ec800c598a1b,0xb80177e183a4a2f,0x3b3c576793892406,0x2923b249249d85c4,0xa267b89588a14649,0x248b9f138905e241,0x785c482c4946018b,0xc827d249249d85c0,0x6249018a48ec9264,0xa0992e0e9311c1d2,0x66c2e24916fe2712,0xbc301cfe125c050,0x2096a01d9e904158,0x72e00480020834b,0x5054598a0e8134b5,0xa8728bc85590018,0xb31430c00a7f0c1d] := by decide +kernel
theorem a10 : Q 80 [0x26e477e3a7,0xd33d1c7ee03170fb,0xc52424f8d03e7d85,0xc00628186018b850,0x8fe803164134c031,0x45efb122c03e6526,0x820a3672791ef8ab,0xc5e47ae09146e404,0x100f9153be9e0a2c,0x82c160018cfc20e2,0x9203009c00628082,0x1f20ff8078f3c11,0xe38c03179049325c,0x482c9243783a493b,0xbb12480c524764e,0xc2e24907be27120b] := by decide +kernel
theorem a11 : Q 88 [0x117a26112cc86,0xbec482c924984c23,0x120b24144b309240,0x7b124e05c16004a4,0xdc07b24920b92485,0x9e2492752a1040f6,0x86692753a492103d,0xa29a75965a641410,0x3da4db20304b68b6,0x1149b77360f78841,0x904a619642be0f63,0xc5e479e3b7c360,0x18bc80c50abe0012,0x478e012475f83a0c,0x47025bc03179041d,0x85d8104062829b07,0x617020853f03812d,0x8004360968566215,0x906096876621d8,0x2096865101cc7579,0x786410096c16e26c,0x12dc4510a3cb6232,0xd4596006281867cb,0x93891481e031427f,0x80203ec2e1b9030c,0x31426f8024063ff,0x46e40c300c5097e] := by decide +kernel
theorem a12 : Q 96 [0x921fc048a344d,0xd9f047003e50410a,0xddf4f051451486f0,0x63470284200cb8a,0x4c4c1260d2cf1131,0x5d9e387003e50410,0x63e01e8b8094744c,0x589924938905e171,0x20bc492031491d93,0xb0ba1219d2d24322,0xcc490c924861f138,0x9058004104b42b31,0xa8049304b402e62,0x1608825a1944073,0x1d5e5e198216c02e,0x26c02e22885fe5b1,0x196a2cb45844b3a0,0x2e2c05c9249c482f,0xb8905844b389240,0x62923b2492485f89,0xc482f61760e92936,0x2851929368bd1306,0x9242790d7c482f12,0x4930132e24901844,0xb309849d892483fa,0xb2124a4dc07b249,0x20b9309952493a95,0x6840f68669274f6,0xff74e9248c503da1,0xdb2fb74ea6590184,0x103da2f6f49b04b6,0x8b61945b69d07bc4,0x14190650c83db3c3] := by decide +kernel
theorem a13 : Q 104 [0x1013132,0x2b82344f60031564,0x2a0ebe9b97a3badf,0x6227c018bb407111,0xc52460280e7e0761,0x722c44c5d800c558,0xd15071f22f44c589,0xa2e6898b13d800c5,0x58d1506ff22f44c5,0x89924938905e1712,0xb04128e249018a4,0x8ec9d85d090ce969,0x20909c5053648649,0x2436f89c482c0001,0x104b42b310a80493,0x4b402e620160882,0x5a19440731d5e5e1,0x98216c105829b00b,0x88a21af96c465a8b,0x2e38f1d9e293b401,0x8a20c0502ffd8916,0x1f1c7996245836f,0x27918405015f8b13] := by decide +kernel
theorem a14 : Q 112 [0x84ed2d46aa2c71,0xf6885820dfe43791,0xb11dd0b20b5f482c,0xc40e48ee08265109,0xc6825b1491d9a46f,0x3dfd85c060411bb,0x8a0a6c18342de05b,0x1626f076696e1742,0xd8208b3f03812d92,0x1801449c482cd14,0xd07921fc2338e7f0,0x3a400a3810406282,0x9b07020b62c4d830,0x685b04322cc4105b,0x41163e07025b011,0x9a5a8541d0011,0x696e0e8b31c1d21,0xbec1d16638200310,0x69eb617001ffc307,0x40440210544c5000,0x412d96784104287e,0x272820800fb80040,0x3e0051c68a69248d,0x85c2400a38104062,0x823b0761741a5a08,0x6459882190410f7e,0x7025b11315f2fb1,0xb01389148be0062a,0xc8541e7db0b8689e,0xc2e00315642a0efe] := by decide +kernel
theorem a15 : Q 120 [0x1201,0x801449c482cd14d0,0x79203923617400a3,0x8104062829b06685,0xbc2e0cc1a5a08645,0x988219041123e070,0x25b1280888119089,0x856621d45960115,0xc7ff041310ec08c1,0x328cabe63abcbc3,0xb0413105b88a223f,0x93196a2cb0aaa022,0x134b50a8720024,0xc1a5b83a2cc7075d,0x6fb0bb20031662b6,0x1700237c30744a00,0x81190896c3030acc,0x42a8c7fc02278fde,0x96876621d820888,0x65101c47523f8641,0x96c16e26c12dc4,0x51117cb6232d4596,0x8a6924e94e369506,0xb22540f699493a9d,0x2238fbc209469d4c,0xb20308208a04b68b,0x61945b69d07bc414,0x190403db3c300008,0x8990018b3143e79a,0x5b85c208e0126c41,0x5d2d415166282b90,0x18b315b0b80113e,0x183a022003b07458,0x8e0269bbc2e0ea2f,0x617640062ce56c2e,0x43f860ec256d2d,0x14d19e8e3cd85d84,0x18a68cc0d85d20c,0x1f4d2dd2d82c900f] := by decide +kernel
theorem a16 : Q 128 [0x112,0x5febeebeebeebec8,0xc96e4af87dd65d65,0xd51d51d507ac8e47,0xaa2db0000441110a,0xa24a780024982220,0xa70020c4423110ca,0x2db9a805069b04b6,0x2329b88865249325,0x324fa541a1049229,0x9eddbe9524908661,0x26532104c8450651,0x7bf82834d80590cb,0x20010d8205622150,0x926088888824bc1,0x23351110c825b00,0xa0cb719662219492,0x4ca541410492247a,0x29924841121d32cb,0x6d32082132114194,0x60de016414196c32,0xc8351069a683a1a0,0x31414dc04810685b,0xc1d1626f074dd85c,0x6e34d018a68ccdd8,0xd358a68cf1a6895f,0x1b8d35a75565a552,0x5525422820aa553a,0x9d4abacb4a82da74,0x22b177b615c5222f,0x903c20ca0820aa54,0x20866150361701b9,0x458018bb642a127e] := by decide +kernel
theorem a17 : Q 136 [0x2fb97be,0x864979cbbe5d7251,0x2e7aa5c72df96dcb,0x5e5a72cf92492f97,0x897924ff249249be,0x4924a24b25972c79,0x24933c925b924924,0x924a24961d92bf92,0x89257764ade48ec7,0x656754abe5570592,0xa7951c929f94dca5,0xe52728f945ca1e4b,0x24aa4ca4aa486d10,0xd925324925f2f12f,0x2492492492492639,0x24af2492492491d8,0xec002082220a0f00,0x493fc9053c62a20,0x8258886656dc8441,0x11249ef043de3110,0x534aa5524820824c,0xa54d277a542a8be9,0xd2249053c425420a,0xa547a821984146a3,0x82082221545b6,0x124c54029a30408,0xcd44443304444441,0x41c3d9ee22154ab2,0xdb4ca49041044e74,0x5365b69525068a60,0xa72c6d2249be484a,0x829a21045312a082,0x243851a8d24ca552,0x5420824534aa4a92,0x484106516da64229,0x9059442642281401,0xa351b24d7655455,0x45545529aa4cf263,0xcaaa25341b28b6e4,0x72bf45945945b6db] := by decide +kernel
theorem a18 : Q 144 [0x1329508,0xa542a8b6d2a114aa,0x65255909508a0954,0x8bce53f082095095,0x1ea0820a35189400,0x6aa8c84408805df2,0x9bc44191e0820888,0x65131fc08cd40220,0x3110cc443331c518,0xdd32994a8452a114,0xaa462f4953554425,0x422922eb94bc208d,0x412a3d40d35051a8,0xc0313808c8405519,0x800b6e52782220a,0x70411108c44328b6,0xe6a20888261f821e,0xf18885514d2a994a,0x9a6174a8551e1a65,0x2412a154425522d7,0x947c20820951ea08,0x20aaa2500408c840,0x55100b4e51782088,0x8307c1023351110c,0xc10444330f67b888,0x5532994ab2db4a84,0x52a1545969181d25,0x42282542a8a459f2,0x87841139c20951ea,0x82a82aaa552a924,0x10411a5ff4a8452a,0x114aa54f64921041,0x2a12a3d4104146a3] := by decide +kernel
theorem a19 : Q 152 [0x5106bf35b86f9020,0x264a4854988920a6,0x4924924924924926,0x7f249e4924924924,0x91d8004104441abe,0x9353930631505,0x382096221995b721,0x10444934fc0d887b,0xc414ca6954aa4904,0x1058a652a69a5d2a,0x114a855148924628,0x2a95082547a82083,0x6146a364d1ecaa8a,0xa8aa8aa5354d0e67,0xf95544a68365165b,0x68b6e468b28b28b6,0xdb60000882221544,0xcef02a0124c11105,0x394b0083023110ca,0x2db9a880a6c12d86,0x6329b0cb29249929,0x99bd2a0d0824914c,0xf6edf4a92484152d,0x3299082642282299,0xca20a6d06416432,0xca65949912a09912,0xa48bee54f0824ca5,0x4226999c229508a1,0x9aa65f0826422820,0x828d46994a995cc9,0xe9912a5422994cb2,0x90462f062741181d,0x22f7d0ca8e104104,0x4d704bf4104146a3] := by decide +kernel
theorem a20 : Q 160 [0x92500,0x4124c84132132010,0x828a21592e5e650d,0xc34ca25f9493e924,0x6a08248104208d41,0x2a12a0d06a342f15,0x92d1a0fa0e84e881,0xdd133ba008a85006,0x700cc09c25ce49a,0x601be06e52d24a00,0x8249908264264021,0x51442b25cbcca1b,0x869940bf299bc004,0x4024a82a22283200,0x821b9d0439a18410,0x81a3c4e504100a3,0xdce02321102321,0xa806cf35fc11105,0x38208118886516dc,0xd4411104dbf043de,0x2155514d2a994a9a,0x6d74a8452a154532,0x9209508a0aa55236,0x39adc20a96104a8f,0x5041541556870128,0x9b3cd8e1be492492,0x49353924924d2e02,0x51249249343924f2,0x4924924c24324c44,0x90c931124324923b] := by decide +kernel
theorem a21 : Q 168 [0x1c9c2,0x5504104104d40aa,0x143300a1998c264,0xaec938b924324c64,0x89dc9267a3554904,0x865020826309924,0x3249649c3c921922,0x6f2498e89c7f5f75,0xf75f75f4e2e70f87,0xd87dd65d51d51d50,0x7ac8e47ac8e472bf,0x48d410492401c1d0,0x82b87ff882b837fb,0xe7df3e016e0d1e70,0x7081541041041350,0x2a820143300a19bf,0xfc264c15c937b92f,0x9f25ffe482bc9343,0xa355490408650208,0x20bffc264be7c925,0x926ef25f3e4829c9,0x33fa26ffd7dd7dd7,0xdd7d37b9bbe1f61f,0x7597547547541eba,0xc8f591c8d248d410,0x490208411a825425,0x41a0d45f0e2b25a3,0xe341fcd1133a24a7] := by decide +kernel
theorem a22 : Q 176 [0x139b820,0x820820822a8c107b,0x457411184c9e49a,0x490d922972676493,0xfd0652409ec10418,0x9020840865002309,0x924b279269269245,0x1e493dd046aa0828,0x5c8235534d34d481,0xa8661021324560f2,0xbafc1a582287049,0xde92410412401cbc,0x5490118118258e69,0xa4039c1abc139782,0x820820820e741c0,0x83d88c264f24d248,0x6c906f926a724368,0x329204f608208290,0x2084086500408c26,0x492c9e49a49a4906,0xb9269f411aac0414,0x2839046aa69a8d43,0x306a198350cc1099,0x22b07905d7e0d2c1,0x678269748d41049,0x2401c9c2ec18c2ec,0x1c7c8643027f04d7] := by decide +kernel
theorem a23 : Q 184 [0x78f49,0x8c47492f9858a9c,0xa3e00409e1c27492,0xf9a422e6bf0d9dfd,0x242311d24be61610,0xf35b9ddcd3b7a408,0x410410446132692,0x4964f24d2483dc93,0xb3a491d7d0412409,0xcfc10820084c84c8,0x4022309ca4b979a,0x69941df29d5cd3a7,0x8208208208223099,0x34922b27924364c4,0xfc97cb9a69d1c104,0x104e7e0820820d2c,0x2648ac9863934934,0xb25d6e4c4bd24820,0x8248039ba4046046,0x9639a69029f0507] := by decide +kernel
theorem a24 : Q 192 [0x4814,0x68276f469a69a0d2,0x1b0d824b07906904,0x29e0957d24840824,0x8134208209509535,0x1a910d8ac968f283,0xa510a3a255748e9e,0x84e92586f9a427e,0x54f48f5e90ac4748,0xaf9a426e54748148,0x4623a65cfcd212f2,0x9f83af9d1cf4e23a,0x497cd21b09394de2,0x3cfa5484c562be69,0x8f94bc04013cb84,0xe925f348abc36527] := by decide +kernel
theorem a25 : Q 200 [0x13ff8,0x490a288c462be690,0xd867cd8e7f708154,0x1041041040286601,0x4331184c91593c93,0x4921b2430e4965d2,0x48208248104208d4,0x12a12a104884e592,0xba3cd34a217f44b1,0xe7ef5013f3820820,0x8285046608208a6b,0x1184c91593c927df,0x26924364961c5145,0x145154428a28aa31,0x41053a28a28cd0a8,0x5199a29a2b213298,0xad9e593ebd34b257,0xf3e7a809f1c10410,0x4142823304104104,0x53588c2648ac9e49,0x3df934921b242ee2,0x8a28a28aa2145145,0x518a0829d1451466,0x85428ccd152a29ac,0xd1590994c56cf2c9,0xede9a590b7a3bb88,0xe90d92f9a42ae567] := by decide +kernel
theorem a26 : Q 208 [0xe8e82f413806a,0x42315f3486c361cf,0x2ef9a81f4a4a4262,0xbe69a5871cbae817,0x40785208c462be69,0xd86fcb9e80f0410,0x413502a820804d3f,0x3804d3e388c2648a,0xc9e49a490d921b72,0x4b8e9246a0824810,0x4208d412a12a0d06,0xa213158ad1e5074a,0x21af44b7fcb00805,0x3504c57cd21b15f,0x86cb6e0a01c24851,0x4462315f3486c56e,0x5afe580402903426,0x2be690d869cd9e1b] := by decide +kernel
theorem a27 : Q 216 [0x40e58,0x211e04e0ae734d,0x3042f0dcf0368473,0x502ca009a6a0fd1e,0x1d234d082001098a,0xc560f20d20d20883,0xc136f828d08d5410,0x4ffe106e0235534d,0x482081118ac960f2,0xc2c1a58220704da,0xe11aa820a4023553,0x4d082044648ac1e4,0x1bd834b043de097f,0xd1d3e040a145098a,0xc37cd21b0f397dd2,0x1451588c57cd21b0,0xef97bcd04140f840,0x7f2f967f73939c1c,0xfde7cf158ac36238,0xfbe4e9a4361b45a2,0xe874308148514462,0x38ebf3486c3ae5e7] := by decide +kernel
theorem a28 : Q 224 [0x51a11aa8209ebc,0x1411aa9a68010408,0x8c562b0790690436,0x891c1327a4aa490,0x91a084120bd2023,0x2b02b1cd34811b8,0x323a652412a11411,0x49209cf4e1041055,0x2a12a6a352306715,0x92d1433d34a222f4,0x4c7e924954123cf8,0x9030202ac520130,0x2b01b1cd34811383,0x1ba4aa46a490081f,0x4804c5205639a690,0x21f062f0081cb000,0x85f102705739a69,0x82d781b862742f9a,0x8165004d350ae8f2,0xe91a684100084c56,0x2b0790690690459e,0x987c146846aa082,0x807084f011aa9a6a,0x4104088c564b0790,0x6160d2c116382617] := by decide +kernel
theorem a29 : Q 232 [0x44f808c84408c,0x842a0225d11f1105,0x38208222198119a8,0x88866082232d4622,0x1556638d0e025144,0xb822c4c9249250fe,0x4922e24170128924,0x922923b249245c4c,0x4490cc24322cc490,0xc938924914500a21,0x11e08bc804c9490a,0xc04c470749249245,0xc49248a48ec92491,0x7138924914500082,0x22110f04001287f2,0x603dcf43b0444330,0x4b21111250ef041d,0x892cb5188874a731,0xc400011110ac102a,0x124c4414e098804,0x1888660466a202c8,0x25b0ec46228c443a,0xcc4da6d455490d91,0x2904149248684cd,0xa4562b379369344a,0xe6999c5145145150,0xa8514514542a5451,0x4504142a150b8a15,0x509aa86f2992d5e6,0x9a559cba4902e856,0x1b15f3486c49e657] := by decide +kernel
theorem a30 : Q 240 [0x249041049,0x8bfc90a0460460,0x9639a6902ef08870,0x517e08208208a083,0xd829460a07038461,0x327926924364bf3c,0x91739287f4194813,0xd82083920410810c,0xa14461324964f24d,0x24d248b7c943ba46,0xa082492022692105,0x70fff105708b77cf,0xbe7c34c00e26102a,0x820820826a055041,0xa198050cc1ad84,0xc982b928af25f3e4,0xbffc969920346aa9,0x2043282041041041,0x7ff84c97cf924b25,0x14e4be7c96992034,0x516fafbafbafbafa,0x8af453c3ec3eeb2e,0xa8ea8ea83d647aeb,0xac8f5d609e002049,0x50560166383a0011,0x13ea0a87343085c1,0x166282170c00145] := by decide +kernel
theorem a31 : Q 248 [0x480c361b0dd67b,0xaa35cd84926c361b,0xac94d86c0514d820,0x9ba9a6ea6ea69ba9,0xbaea6ebabcbd24a0,0x824998ca0ca0084,0x14510642ec972a33,0xe531c24395a728c5,0xc008ca8cf1ec3608,0x2012fb231e924c10,0x2b04475918466a11,0x5900a29b80a3118,0x8c88c2d96c02072c,0x860204e0ae734d,0x3037060f113e08bc,0xb16262b11e4e90d9,0xcd1743e580404902,0x1315f3486c362ff4,0x4b8080213a497cd2,0x1b17ba23d18f8148,0x4623a497cc2ce603] := by decide +kernel
theorem a32 : Q 256 [0x90d86c361b,0xdd67a4926c361b0,0xdd6247c180c0507a,0x9ba9a69ba9ba9bae,0xb23375d4dd758278,0x291705137d075341,0x3413413792521e4c,0xa49290724d24d049,0x47f83a82883a8288,0x20820a20a0f50506,0x820a0c12d96d147,0xbebeeadbf75f75f5,0x1de8e787d87dd654,0x1a3aa3aa0f591eba,0xc8e4681490008a28,0xc80204e12e237c9,0x21c31c757c01c80c,0x367a6eb3d361b092,0x4d46fc375929b0d8,0xa2c9a0b20826ea6,0x9a6ea6ea6ebac8cd,0xd4dd4d2d96c540ec,0x54151410e81a3e1,0xe12e78c9f9c39c19,0x3cf18b8574514514,0x5c0541344b5ca85a,0x39c18fa79ba491a8,0x2092041082350550,0x40d0a84426bb25a2,0x8d741c2d177fa203] := by decide +kernel
theorem a33 : Q 264 [0x4423351ecd,0x47b351e80a779a88,0x20f67baa85d31f04,0x1041043799ec93d9,0xefaa6f533a2d4bea,0x57275527faa4751f,0xa8dc1517a89d43ea,0x17252eeeb7252ce4,0x9294f2492524e492,0x4924924ea4a83d16,0xd93a92a07453fe4e,0xa4a7dd069ef24e2e,0x4924a3bc90582d3c,0xfea77d3ae0a29cf4,0xe3a6fd36e9af0534,0xe99f4cba63c94c3c,0x297f27d26127d275,0x265252eeeb724924,0x9249249249249483,0x9270f249251ce482,0xc1721b0d86eb12de,0x6c3612967264aa9b,0x15361a8df86ea4a5,0x7cd86926c269a6c2,0x6c26ea6ea6c269ac,0xd721b0d86c375895,0x7361294f24d93d19,0x9b0d86c3752528e6,0x926c269b09ba9a6c,0x268ccd66c30a4fc7,0xa3d02082080d49b8,0xf67bac8c7b351e92,0x4c544f46707b040a,0xc367b24f67bec86c,0x361b0d86eb3dd646,0x4926c364f4666c36,0x1a09ba8283d6466e,0xa69a6ea6ea6ebac8,0xcd198ccdd754978f,0x5191844222082080,0x941896423d908f49,0x49393041ecf46704,0x10947fc96492c965] := by decide +kernel
theorem a34 : Q 272 [0x45190882046,0x4214de9cf8208119,0xa9aacf9a857d76fc,0xd47b351ec1040623,0x24465b6ab1d57e11,0x908f6423d9a84422,0x8c0aa78a9f1152e2,0x53ba99d169c7820,0x82082245e1c7e488,0xf796db2186fba9a8,0x386a0e1b3552fa6f,0xcdd62adcd86c3603,0x18683a9bac44dd6,0x226eb1145b66ea69,0xa6ea69acd6155e11,0x9a8f66a3d9a8f405,0x539beeb041ecd429,0x5d36f0410410d86c,0xf649ec359ae454f9,0xa8393d54d9a9a838,0xa374d79b0dd64a6c,0x361b0dd6226c3413,0x7534d37537537537,0x537534d66b9152e6,0xa0e1b27ba9a838a2,0xf4d39b0d86eb2536,0x1b0d86ea0aa3cd04,0xdd4d37537534dd4d,0xd75375d79128f4d5,0x438f67bac8c7b351,0xe84441ecd44f7583,0xd513a67e08208208,0x6cf649ecf7d90c36,0x6a6a0e1a8393dd54,0x3e997361b0d86eb1,0x4fe6c361a09ba828,0x337534d375375375,0xd6466eba9baeb04f] := by decide +kernel
theorem a35 : Q 280 [0xf65918,0xf4df56aeb4f1ecf7,0x5918f67ba84441ec,0xd44d44f47ab27587,0xc10410410d80fcf6,0x49ecf7d1e80885a3,0xc1041012b1f26083,0xd9a82992832567f2,0x108c84220a72c104,0x264b24965b68f47a,0x4104101ab371ecf,0x75918f67ba924c10,0x4f47b0410d80fcf6,0x49ecf7d45acbd64f,0x12898e3de492b1f,0x2492492492499379,0x24824a0c128924ab,0x7c92498486612192,0x622482832492498e,0x7924c201442c5d61,0xe638f79225247a4c,0x94404c4490532492,0x4924924957b92492,0xad724924980f9249,0x24c73c92650560e0,0xa2683a9bea0d5fe0,0x9a09a09a492af705,0x64ca49a49a09208,0x2082883a82830750,0x5107505105068305,0x60820a0c141a0c0,0x8caaef1ec104102,0xa25f6463d2498208,0x24df11d6461188ea,0x804444146232446,0x16cb68ab9f5f75f7,0x5f75f55bead787d8,0x7dd65d51d51d507a,0xc8f5d64723d64723] := by decide +kernel
theorem a36 : Q 288 [0x46aa0a0502083,0x2a795392ebf24964,0xabdc97cb92d325f2,0xe9246c0824990820,0x8d650651a8d4190b,0xb25ca63955de8321,0xcad3940691a82092,0x4805bfa0bb0630bb,0xae72190c2ddc00d,0x6fe102a820820826,0xa05500a198050cc1,0x3184c95d92adf248,0x6498c95b7920346a,0xa920432820410413,0x184c921924b255ae,0x490c95b39203656e,0xecaa8aa8aa8aa535,0x56deb6795544a683,0x6516dc8d16516516,0xda204a07a0882011,0x14190005af812042,0x3de022c25838115c,0xe0407c00239e01ec,0x5afc8441023210a,0x8444ab2f58bc1041,0x3508cd4233508857,0xd82080c46488c451] := by decide +kernel
theorem a37 : Q 296 [0x2b8f,0x41041041045041e,0xc115d0413184c94b,0x3924324c64b4c931,0x92034194813d8208,0x20a4082086504080,0x4c61324964a57c92,0x1924325a6480d248,0x20824900b874818c,0x18c12c255c86430d,0x30030570e0820820,0x838107b0413184c9,0x4a7924324c64b4c9,0x1af926341949027b,0x410624082086504,0x504c61324964a51,0xc921924325a648d5,0xd046ab01050b91a8,0xd54d35040d433341,0x992bb0526e0bafc,0x175782eff040669a,0x92ecc6bb58390dd5,0xed301a491aaa0824,0x8104208d4a855040,0xd0a845faebb5da2a,0xff41bafd177fa203] := by decide +kernel
theorem a38 : Q 304 [0x4132192,0xd35e436998c06004,0xbdf0990c969a721b,0x4c6ce635eba052e9,0xf4c864b4cfc2da60,0x35e79abc74810082,0x820826309924324,0x964a61c92192bbf2,0x406924bb74104902,0xb970420810432802,0x10c83184e525ca9,0x7f2190e55d7ca033,0x574e082082082083,0x2a709924325764a5,0xdc93192d325f2e69,0xab9f0410415cb820,0x820820babc264aec,0x975b924325d5e4bb,0xfc975ba490410492,0x171e2a4818c18c1,0x2c25bc86430d3003] := by decide +kernel
theorem a39 : Q 312 [0xa341,0x5e3a051a69a69a09,0xcc66304960a77c1,0x2182d30406924204,0x12409a1046aa82a8,0xd46a0a844c6bb25a,0x29d74190d169a203,0x4974e084c864b31a,0x73c86d301a4c0749,0x766321aed38e4369,0x80d248264325ac5c,0xc6436980d7fe815f,0xb82974fa64325ac3,0xc86d30185dbae7d7,0xdefd72192d37e433,0x1b4c0712f9d22184,0xd76bb4db90ddfe03] := by decide +kernel
theorem a40 : Q 320 [0xb11c205,0x2145e9f4d76a2721,0x98da60361f805020,0x820a055041041588,0x2630992b1f24c649,0xc93192d32406c37,0x815410410410402,0x8660143304c61325,0x764b0bc921926325,0xa6480d248208247b,0x40821046a0aa0820,0xa844272c95d16139,0xc868b4d101b07d0,0xa08cc104104104d1,0x4119828114d66309,0x92bb2541e4b4c921,0x92632406c1750160,0x78208208208208a0,0x8cc10410453598c2,0x64aec95039203248,0x6498c9698a28a28a,0x2a885171145518a0,0x829d145198a33345,0x43314d150cc53456,0x426535db29ff6406,0x4321b2d34bcf7eb9,0xcc64b4f390da603] := by decide +kernel
theorem a41 : Q 328 [0x58ee0,0xa052145e9f4d76b2,0x72198da6030b9f63,0x7b19c03527ebaed4,0xbe433198da603358,0xbe90b086135da95c,0x86eaf77f80d8aec4,0xf08586331aed49e4,0x331b4c06c4f04104,0x104d40aa08050cc0,0x26b03c13184c95d9,0x2a472486498c9699,0x2034923504124082,0x1046a0aa081a1508,0x84d76bb4547e8321,0xa2d34407cb008412,0x9aed46e4331b4cc,0x603e5804240d09ae,0xd45e4331b4c6de63] := by decide +kernel
theorem a42 : Q 336 [0x828d08d5410588,0xe18fe6846aa6e082,0x34198baec960aa1c,0x18582eaf05dfe080,0xd255246a08249201,0x87e903183185d85a,0x390c861a6006a329,0x2a820820a408650,0x4082098c26492c92,0x192b3f24864b4c90,0x1a08d56020a469a8,0xd54d410468213257,0x60acdc175f82eaf0,0x5dfe080d2e9e040a,0x14509aecc6a6f219,0x8da6034851576635,0xda99c86636980c13,0x410615ec5f0c4fe5,0xf2d86eb7f60fb05c,0xe4ebb5d98cc68b45,0x90c866331b4da68b,0x45c2bd028214509a,0xed65e632198da603] := by decide +kernel
theorem a43 : Q 344 [0x26526504a84504,0x524ca764f8411a95,0xaa0820a847a6bb2,0x5a2b4f757babd169,0xa203495492402468,0x2104c6f4907eb85d,0x85d855b90c861a60,0x699499412a11411,0x48f698cebef08235,0x541546a3505423d3,0x5d92d164b90c868b,0x4d101a492550497c,0xe0240c02ac424804,0xc2ec18c2abc86430,0xd300349548d49201,0x8be900982185d855,0x390c861a60060114,0x72c00808138bb8a9,0xf2190e34e18e00c0,0x23960323c08138bb,0x8a972190e34e0dfe,0x18d91e6a05940135,0x90e97be6a34d0820,0xd0426bb5d82a8f0,0x486090c177f82377] := by decide +kernel
theorem a44 : Q 352 [0x22c965fc0,0x4a22c4c924924924,0x5c482c92613a8251,0x249c4924922e8486,0x6121916624828324,0x9c482f600a20965b,0x8bc9211247a4c944,0x4c470749249245c,0x49249389249245c4,0x82c927120bd80088,0xf60820815128f492,0x60820766a1188ea1,0x198ea1104022620a,0x31192230b65b5155,0x2436205208292486,0x84cd21aed766ab3c,0xd219aeff34069262,0xba5d98d76ac72198,0xda60304146846aa0,0x82c07051a6a35534,0x823417ebaed760,0xaafc121826305a60,0x80d02942bd201009,0x85d85af83190c861,0xa600608211aa846a,0xa082c775fb82caf3,0x51a6a35534208208,0xd0662ebb5d82b570,0x4860babc177f8203] := by decide +kernel
theorem a45 : Q 360 [0x12,0xc974fa7492d96f49,0xcc0691a820924044,0xd2405604605639a6,0x90cdf00389840aa0,0x82082102a8208050,0xcc028660d6c2648a,0xc9e49a490d92cd72,0x4068d55240865040,0x82082088c264d249,0x2c9e49a496679203,0x659becaa8aa8aa8a,0xacaacd7667caaa25,0x34594596da323651,0x651651e1a202207a,0x8820166383a0002,0x4150e40458ba0834,0x80b80c1dd8223d9,0xa8f66a3d9eea3d98,0xea3d08883d9a89a8,0x988f597ecb782082,0x821a6b9ec93d96d,0xa3d1e810410406b3,0x1c7b351ecb751ecc,0x751e924c104c47b0,0x410d35cf649ecb6d] := by decide +kernel
theorem a46 : Q 368 [0x5,0xad8370acef1192f9,0x85d2ce639f0ded85,0xdb0b970f81cdc59d,0x8a2317262d2286c5,0x39a2dc6cefd81c92,0x1188c97cd349cc72,0xfb6db6170a2e1426,0x2cdbc575f8b4b176,0x628e3d4ec2355808,0x2b1a8d54d0823410,0x992bb0598e0bafc1,0x3182d30407b44c56,0x2345e4e90d9cd178,0x248517a7d315b2fe,0x90d9cc06ce7db029,0x8c47492f9a4e603] := by decide +kernel
theorem a47 : Q 376 [0x36cb6419c,0x1240589a40460460,0x9639a6160e600600,0xd0f1041311c804c,0xd5c982076621d84c,0x12d12cc617978660,0x8482c94d8764b24b,0x2d959731c76cecfd,0xb65d3e474f14262d,0x2286c5e450d8a737,0xcbb8f6d85d9a0ecf,0xfd973fb03a38a231,0x691632e286c50d8a,0x737a3b8f6cd07db1,0x6f61627b6c5bd850,0x572fb0bb62d8a0a2,0x9cff52c263b8638,0xee91dd2c7735f75b,0xeed9fe0c4c114107,0x604104104139fd2c,0x264c31c975f934b2,0x7664badc99abed85,0xdb0b971fb045f8af,0xcf14462e4c5a450d,0x8a7345b8d9ef8149,0x8c464be69a4e603] := by decide +kernel
theorem a48 : Q 384 [0xdb2d906724,0x10b134808c08c12c,0x734c2c353c00d46a,0x351a8daaea33db53,0xcf6a351a8c7735f1,0xd94d467b51e23b3d,0x94d75e7b5194c765,0x3519edf6f28a90ad,0x3747771186c97cc2,0xce63b7693b51c569,0xf820e170a08a8157,0xb810413b7e0d86c,0x92593c930b24e648,0xebc968fb4df02908,0xc47492f9859cc068,0xd552408650408208,0x20820bffc26490c9,0x2592d2f24864cb7c,0x901b49c168f81790,0x493251312e924a24,0x9385d891491d9385,0xc49389058a28acff,0x68b842b3bcebe232,0x5f30b0d9cc74ed0f] := by decide +kernel
theorem a49 : Q 392 [0x36d,0xd3b3df0ff325f8fc,0x7f33980f4767b6bd,0x3e1df0ff325f8fe7,0xb301b69c07c3fcc9,0x7e3f99cfc603db6d,0xb615b0fb6db6c2b6,0x7f65e79ddc5118a1,0xb14962f22d22b5fc,0x79ee3db6db615b2f,0xb62d96f6c2edb614,0x15e3ec2e04edf836,0x1b1d92c77c8ee91d,0xb5dc78ee36c7e05b,0xe2311d24be616d6,0xf018ad7f4db5dc55,0x18a28a28a2a6b7a1,0x45518a3b26514768,0x7653e18a28a3b1da,0x150a28a895dfa150,0xa8543b276d85d9a0,0xfb6d9acebb7d856a,0xf9d7c5118a4b1791,0x6914362b55c77ee3] := by decide +kernel
theorem a50 : Q 400 [0x36db67,0x67ece8db65f3e3cf,0x8a1314562d2c5e45,0xa45d98f9f77b6db6,0xceece8d97be79714,0x262d2292c5e45a45,0x398f7dc6dbf48462,0x36f392f9859cc06d,0x3fcd8f04474b77c9,0x7cc2ce603cd3f753,0x6ddb5eda7176cb66,0xeb86704ecf89af5c,0xf1e2311b73db8e2b,0x25f3cd30b399cc7a,0xe036dfa484623a49,0x7cc2de9e0346aa92,0x432820410411184,0xc9a492593c93492f,0x4f2406d3fc6b61e5,0xef486c97cc2ce603] := by decide +kernel
theorem a51 : Q 408 [0x28a28a28aa2145c4,0x515462820a745345,0x43314d150cc53456,0x426535db2e1f6406,0x4321b2d314514514,0x5510a28a2a8c5041,0x4e8a28a3342a1466,0x68a68ac84ca62b67,0x965c1f4d2cb85d24,0x93a9506840f68669,0x274f71b40b24918a,0x7b43b65f6e9d4cb,0x20308207b45ede93,0x6096d02c328b83d3,0xa0a0c8328641ed9e,0x1e4d37c0b67d08dc,0xf492f9859cc06d3,0xfc6b65da8edffa43,0x64be6167301edb6c,0x2ece8db301cf5e28,0x8c5a45158bc8a1b1,0x4e640771eceedb0b,0xb6cd67cd17db2fbc,0xf4e2c19c5a45258a,0xdf716914e63f771a,0xccefcd5f4bef0447,0x492f96f7c2ce63ef] := by decide +kernel
theorem a52 : Q 416 [0x1cee102a820,0x820840aa08201433,0xa1982088c2648a,0xc9e49a490d92e6f2,0x483e8b8692e67d13,0x16264924e241785c,0x482e0251c4920314,0x91d93b0b89243389,0xb490c924b24927df,0xc4e2417b41204239,0x7c391c282b823993,0x45b8e530370e6924,0x204124114126c5a8,0x1ae5708208d71fa0,0x9109ca2b479717b8,0xd1a5139b97d405ca,0xe08208208208208a,0x6b3184c95d92e4f2,0x406490c93192d372,0x3a80b8fc10410414,0x282330410453588c,0x2648ac9e49713934,0x921b25c6e8bd1306,0x92e2f90d7c482f12,0x4930132e24901844,0xb309849d8925c4fa,0x424949b24920b930,0x9940021b04b42b31,0xa804931512d1980,0x5cc43a8c104b4328,0x80e63abcbc320804,0xb60173104b71144f,0xaf2d88cb5165cb6d] := by decide +kernel
theorem a53 : Q 424 [0x361761731,0x3f04078a2b14462e,0x4c5a450d8a7345b8,0xf6db6176d5bdb311,0xf67704807144628a,0xc5e45b18a1b14e64,0x3fddc4c205504104,0x108154100a198050,0xcc1ad84c91593c93,0x4921b25e9e480f61,0x76d8561be07f7145,0x6288c5c98b48a1b1,0x4e68b71ec2edb0b9,0x83ee87428ac5118b,0x9314e62d2286d16e,0x3743840aa0820821,0x2a8208050cc0286,0x62309922b2792692,0x436490bc973fe9a3,0xdd82ee773f78ac4,0x79345d21b39a2f21,0x30b70228cb235506,0x9ac0fd8d0ae08d34,0xfce0109922b07905,0xcce0bafc13982427] := by decide +kernel
theorem a54 : Q 432 [0x91a8209240589,0xa405604605639a69,0xf4f0035924b2767,0x8100a2a41f0e0563,0xc63c7f3f98398018,0xbb0a08b859811504,0xd64d528368e64b8d,0x4ef6db61761731bf,0x4178a2314562c31,0xc5a450d8a7375bb8,0xf6db6770bb6176ce,0xb19f0bb6598a128d,0x4e2c19c5158ae97,0x169143629cc89ee3,0xcb319d6c81145118,0xaf9747d21b39911f,0x6c2e62fe081f1456,0x2d22e4c5a45a58bb,0x345eef6176d85cc5,0x7c102e28ac5118b9,0x3169143629cd16e3] := by decide +kernel
theorem a55 : Q 440 [0x1b6b,0x76db6cc8fc2e150b,0xe284c5158bc8b48b,0x48a7323bb8f6db67,0x76db0bb67590fb67,0x76cb314251a15c50,0x98a2b17914362d22,0x9cc8dee369bec0a4,0x84623a497cd27301,0xe4a27b669ba1192c,0x37cc2e967301b4df,0x674fa484623158af,0x9859cc07b3bb6c2e,0xdb3bb6770db31fd0,0x9e288c5158a2b179,0x16914e6467dd828d,0x8d54116261d3e02,0x355352082341118a,0xc960f20c2c1a582f,0x4f040731af49a202,0xc92435f0e6fcc564,0xb37c66fccdd99a03] := by decide +kernel
theorem a56 : R 448 4 (p [0x4104b44c42a012,0x4c12d1310ec104b4,0x23310cc1016e620b,0x71191196a2cb96db,0x8baf119e2f2f19bd,0xff155b7eab8ba5db,0xee33c55c55c5378b,0x29b571d50ce33546,0x7aeaea7128021a8c,0x844b611310aa203a,0x3dbdf040ecc43b04,0x102331d5e5e19040,0x36898825b88cb623,0x2d45972db45c28a2,0x8a28a05d80a82685,0x6b94ebf4739bb54b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (A (s a49) (s a50)) (A (s a51) (s a52))) (A (A (s a53) (s a54)) (A (s a55) (s a56)))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 452 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x12484c36,0x1a0b889b0c4610d3,0x9a5388c893499b0d,0xcfc7d9b0c959b4b,0x8c3249361b0c9610,0x19b0c961559b0a0f,0x9929b09b98ef5649,0x4c1753929b0c20f7,0x34166c26c26c268e,0xe1c1c965d5800096,0x5619708c06080b0c,0xc1d864012bf636e1,0x149a4e08fb0cc618,0x7df8944b0410160a,0x72863e0ee1c1829c,0x961558964b0e0c92,0x9826e63bd5c94905,0xcbab92ca0ef92c96,0x4b2bc7e490d04d86,0x8ee22694e226c311,0x912693361ae38c33,0x618c33618187361b,0xd864b080cd85061,0x7f929b0c94905c24,0x760bc1c949b982e0,0x5e6c3080fcd1d9b0,0x9a3b87066c26c30a,0xae4b2eac0004a112,0x4410161983b0c800,0x2ee2569349c11f63,0x7718602de2595562,0x52498202c14e501c,0x1dc383053908964b,0xeae092920b97564,0xdcc1702f92ca0379,0x2c964b2803e50b3c,0xa8c28c215f45b70c,0xd101c28ca8855c2,0x9ef30a3a3fb79b97,0xd1d1c32b86585572,0xd4e181cb535580e1,0xc5cb084fe5a9c303,0x97570cb0aae181aa,0xde6f0c0e07284de5,0x461461097a212785,0x184368f32a211f08,0xbbcc21e8841de68c,0x21b95befe196155c,0xb535583fe195570a,0xaf17ccb53841ef28,0x3be19610dcb02f85,0x56ab79b839c1bf53,0x6b833c18e0bf05b,0x82bc14f5304f825c,0x11e08703f81dc0de,0xab033aaea605f558,0x15ea604f02380fc0,0x6eab79bbcde5017c,0xa8c28c3fb46181a2,0xf6785d68be1e5440,0x4e01f79fed179c55,0xd1d1c2f1f95e8e19,0x61c5cb0aae5a9aad,0xecf0aaf1601796a7,0x73a9cb0eae58abc3,0x839401f0aad56007] := by decide +kernel
theorem a1 : Q 8 [0x492,0x1b0d869ae093cd86,0x91cd5673224c47e,0x93364958cc44e6aa,0xcfee4acd86c34d72,0x56f30f39b0c95e6a,0xb35573ffee4acd86,0x867e3ecd85262373,0x4371866bcde610f3,0x4d66bccd84d799a3,0x379bc7e4ae57a308,0x8440020825a15988,0x544a110445e1188c,0x2ab08c461b580934,0x9c544958cc44f110,0xea3a382088865101,0xc475e433047d8663,0xc40be228841e5b1,0x196a3a3924361b0d,0x19c44d56226c3118,0x557224d266a30d19,0xb3eb88c95c36b361,0xb0d19c961019aaa0,0xff725361929b0ddd,0xc619b0c619b09373,0x361840ee68ccd84d,0x19c2f1f361361855,0x7114746119556250,0x82096801cc4087,0xc4ae555845277312,0xb8f308c95bcdcbe0,0x24c42e93824ac3a8,0xe8e4ae1b5c104958,0x99cac07256f30df8,0x99c11f61c718602d,0xf2572b037cb64ae5,0xb2bd1802508808c1,0x4b433310c895844,0x452693823ec3ee3,0xc3ee422592c2ab0,0xecb1b92c220f0ecb,0x1b26586080b05394,0x70770e0c14c9048,0x2c02e0ec905c9650,0x33cb64b2d9637288,0x1e54614614610ffa,0x20384c68c57e5688,0x7dc3def345e61e74,0x407098e571dfb9cb,0xaae585578b80fc3,0x2c2039431f098e59,0xc7c2ab5583fe155c,0x2ab8556ab877c21d,0xf41ea83d506e3d40,0x6830ebebca0f5c58,0x73c38ee7fd5cffeb,0xd77683fdbcc37e83,0x79a0e141eee1c1a0,0xc2ff0e0d077341e2,0xf1605741e2d078b4,0x1e2f1601741a0f17,0xaad5603924261b1,0x1361889a0b889a3b,0x88c893499a1b786c,0x32566bee3ecd61c7,0xd9249b0d864a682e,0x4b080cd1da0f0725,0x265299a0b241653d,0x5923b05e0e02cd86,0x109f9a0b36134170,0xeacd35c303361855,0x668ce1759b0c21af] := by decide +kernel
theorem a2 : Q 16 [0x241dfc909,0xae7f86c88c303355,0x73ffee2320d1c54e,0x6c34d72d36192b35,0x5989b0d86c325843,0xfe6c32585566c283,0xe64a6c34170166c2,0x48edcd29c1d9b0c2,0x12f34d66c26c26c2,0x68ce175c451e44ac,0x222508823af08c46,0x155846230bac4a00,0x81190888c3038885,0x51e4019f8a7e0824,0xf0ac443efe082221,0x9440711d790cc111,0xcc4433114424f11,0x88c45178fc79c90d,0x909ae7f868cdcffe,0xb88c46175c833714,0xb9b0d19cc4d56626,0xc3074e6c361b0c96,0x1019b0a0c3af2536,0x1929b0d1dc1d9a53,0x83b361929b0c20af,0x34666c268ce1759b,0x9b0c2ab88a20312,0x894232aac232108c,0x842311860600e7c0,0x46422088855101c4,0x61758032f147c11c,0x61588810fc104443,0x2880e23af2198222,0x1988866228829e23,0x1188a2f870884400,0x20825a159885411c,0xb846421196c2e5f0,0xea2cb98c36b0ea2c,0xb08fa9349c12d0ec,0xc43b02304b432880,0xe63adac33047d87d,0xc6187dc45104fcb6,0x232d474638f1c3a2,0xd2637f1bb8dbd270,0x8d9d11af8d5c69e4,0x8d1dc633f018cdc3,0x632fe5269349bc3d,0xc5e9312fa4d26fb1,0x1fb8d26fb49b0d26,0xfb10bbefd269349c,0x2939464e31f49a4d,0x26fb4980c3ee0349,0xb0c39fca4c369349,0xa4df6937da4d8693,0x7da4e1498c5e5a9a,0x4df70c0d2630f946,0xe9361c2eb498bfe,0x517ba4c2ae11f04b,0xa4df6930da4df602,0x778f8bbd11738b7c,0x9945ae2cf498b1c5,0x7e2b7157922a7718,0xa7c062970d8a3f94,0x9ca9345262877989,0xfd268a4c4eef3137,0xa4df68b2d261b843,0x6937dcaf469349a4,0xde1ee2f49a4d26fb,0x49bed26c349bed26,0x9349a4d26fb4980c,0x3de0349b0c38fca4,0xc369349a4df6937d,0xa4d86937da4c29e1,0x17047a4df6930da4,0xdf601f78fc921b0d,0x86c304ce69ae00cd,0x19ce6449897d2725,0x6a9a6b96aae5f346,0x68fae5a6c361b0c9,0x4d35c95bcc0668cd,0xcffeb92b3436f0d8,0x52625735f71f66b0,0xe3ecd79bcc28e69a,0xcd799a6b79b97cd3,0x5bcdcbe69ae172f9,0xa3385d669ade6e5f] := by decide +kernel
theorem a3 : Q 24 [0x4a51f9,0x5185185184a2e894,0x3e10da3cca8941c9,0xfef345e64f7449df,0x86e574b86586555,0xc2ab96a6ab273c2a,0xbc5f32d4e196126f,0xca4d78437286e155,0xaae18e4cf263d4c9,0x7e4b7257929c93e4,0x97247d4c90e47f23,0xb91bc8ce45f22baa,0xc89eaba9911d5643,0xfa990dc85e42720f,0xaae18f0c712ca04b,0x1e62096866501cc5,0xe76b0c8038f16bc1,0x2d0ecc43a2508c84,0x120bc84328fee5b0,0xc0c32880e630bac3,0x28903e0825a0a728,0xe630bac14e080b0,0xb83b00b92ca0e79,0x6c965b2c6c4a1120,0x38ffc4b1e61196bc,0xdc61d45973184361,0xd9636259408079f0,0x78e25a3bf71801cc,0x47239fe401c3a2c5,0x9f04b43b310ec104,0xb400c40e0398877f,0x901b826ec38e06c4,0xbe059c26e0df96c,0xdcb405ef1f12846,0x421190846230aac2,0xa880e2308fdc2a8b,0x6c4a0232c08c844b,0x6181856621547900,0x6fe2c7825a1d9887,0x6046096865101cc7,0x5753866085b05b89,0xb05b88a20d796c46,0x5a8b2e3ce480a309,0xae7f869adcfeecf8,0x89a3388c3cc83771,0x5f9b0c1f79b0d35c,0xb4d19cb4d86c3258,0x47ce6c34d7258406,0x68cd06ef79293090,0x5c059a3b24166c32,0x534d70c0e4b28f7c,0xd19c2eb92cb53361,0x8419e69acd84d35c,0x30303d7128942321,0x8c2dc3bb0ea2cb8,0x9b85561d459600f3,0xc04414618216c2a8,0x80e26e1a585401b7,0x8ade0968ddcc43ef,0xc11042d865101c4d,0xebc866085b04b60a,0x6c16e228831e5b11,0x96a2cb9078f2426b,0x9fe445534d711840,0x668cdcffeb88c834,0xf1579b0d864acd35,0xcb4d19cb4d86c361,0x929a6b92c2033466,0x8377bc94d86c3253,0x41701668ee02cd86,0x10af9a6b36134d70,0xc0cd35c303361855,0x668ce1759b0c2f87] := by decide +kernel
theorem a4 : Q 32 [0x4aa552482082c532,0x9534b1e9508a5522,0x4918a053b4209509,0x508219a21344572b,0x15a3cd2e37440fe8,0x93bd24ca55254208,0x24534aa4a9248410,0x6516da6422990594,0x4264264140a94262,0xb25cb4cbcdce9940,0xcf2913d92c3b2aa2,0xaa2aa2a94d52bf95,0xde55655506ca2ca2,0xc98c26bb25aacade,0x4321aac1feab223b,0x2567655455455455,0x29aa55f2abcaacaa,0xa0d94596da2ca2cb,0xddc26fcf25aaca9e,0xf1778baac0beab27,0x380002208885512a,0x3c00124c11105380,0x10622118886516dc,0x882834dc0537118,0x8c2131592e1e6e70,0xb841ef0d2e121ba4,0x9264a653f4a83420,0x924533db95d2a492,0x10cc24ca64209909,0x905069b04b6a5098,0xac972f32d373a650,0x77ca42f000044102,0xb110aa2537009260,0x852f111053041811,0x8118886516dc04b6,0xa0cb7084c564b87,0x9b9c2e1027c24df8,0x6969249929949d2a,0xd0824914cf6e574,0xa9248410cd329908,0x2642642299053681,0x4196e5098ac972f3,0x2d373a65023ca4d7] := by decide +kernel
theorem a5 : Q 40 [0x6ff0119088110a,0xa201a1cbef041110,0x5382046046221945,0xb70411104def084c,0x564b879a698417f0,0x945e10da29a55329,0x534dde9508a55329,0x209508a0aa2919fc,0xbde10588412a12a1,0x55222344462b25a,0x3cd30b4416e8943d,0x2a9549208208d373,0xa54229508a552a7b,0x2490820950950950,0x82444688ae564b47,0x9bdded104fa24873,0x6f9b5cd9e49b1cd7,0xe6b7251357aa6a73,0x4f9a5cd1e68733f9,0x24925d72e7925bf2,0x492cf924924a24b2,0x67733792495fc924,0xabe4924924a24999,0xd932f9289265764c,0x9e23098ac57cf34d,0x21b0d847c12e5072,0x3f991d531f98dc16,0x4c5e62724c3e6173,0x7981cbfe5f72f79,0x2c92a93292a925e7,0x94bbe4aa4924975c,0xb9e4924924924925,0x772492ab92492488,0xc274d22b25f3cd34,0x845c11e4ff23b800,0x410444171e00092d,0xf920a78c18c104b1,0x10ccadb825822249,0x6de092c444613799,0x2de7cd34bcc21ef3,0xdbcc8de954aa490,0x4104994a9a5af4aa,0x44920a788b504154,0xa84a843309109a22,0xb958ad1e6971ba21,0x7448ce001041044,0x4169c024b3e4c168,0x29db0412c12c4433,0x2b6e0852f11124b2,0xe2309bcc96f3e69a,0x5e60877993dde61b] := by decide +kernel
theorem a6 : Q 48 [0x4a7879518518,0x4efe8b6e146175a3,0xcca89ddcedef33b3,0xa3fb79a30dae57a3,0x86585572d4e19557,0xbaf1701f96a709d,0x7e5a9c32c3839637,0xaae181aae155aae,0x175bad32ca4c8950,0x4c84ca46df317841,0x2652a1134eae114a,0x8450cd53a7841321,0x32105284c564b943,0x72f34d32839e5267,0xa652a74739fa644a,0x9512a5532ca411c7,0xc1c5d037fa48dae6,0xcf313841041161c2,0x2b384106c561b118,0x6c57cf34d213706f,0x947c98e994a8452a,0x1545b69508a55329,0x2ac84a845045246c,0x730f84104a84a84a,0x841222344462b8a7,0xa3cd34a20d74497e,0x25001aaa32112100,0x1afcc2f110737820,0x82221944e5f02302,0x2080444433110cc2,0x231592e1e69a610d,0xc20cf8496e8e4e99,0x4ca54229508a5523,0x8fa4a9aaa212a12a,0x91adcc1e1046a095,0x95068351a51098a,0xc568f34d28831d12,0x57807170119080aa,0x302201a5cc0f0444,0x14e0822211888651,0x6dc08c11104e1f04,0x4623084c564b879a,0x698425f086e1253a,0x29a55329534e0e95,0x4ca482542a884524,0x68f2ff8410412a12,0xa104888d1118ac96,0x8f34c2d1093a249f] := by decide +kernel
theorem a7 : Q 56 [0x1024a82b00,0xb31c1d00087e7505,0x98a3ef842e080a81,0xe9c2176105704705,0x739a698738167878,0x700fce0232110230,0x2a8807d73e7c4414,0xe082088866046046,0x221982088cb5188c,0x4516dc2131592e1e,0x69a610dc215f84ef,0xe9d4ea752a696d3a,0x1545b69d08a55329,0x20950aa286292899,0xf1c2c420820950aa,0x82a1111a2231592,0xd1e6985a27344067,0xdf80944fae08b132,0x492493db9248a48e,0xf404a249248a4927,0x9f24917131124330,0x90c8b31243389118,0x4d262b49f29371ba,0x4c369339a4c2ae93,0x3bb805107cf0453e,0x3804c9490ac04c97,0x749249245c49248,0xa492797249176244,0x61349d29325a4f94,0x9c2d267349853d26,0x76f00082220f7f04,0x127b72603dc0e9,0xee08886609609622,0x49ebe098892cb519,0x2cb516588c26f325,0xbcf9a697986de614,0x7799d9d93d3b2aa2,0xaa2aa2a94d53cf9e,0x5e55655506ca2db6,0x5165b68b28b28b6d,0x17bb84df9e4b559e,0x3de2ef1755b4d560,0x3000044442b040a8,0x493110538262010,0x6221981181180b30,0x12db31188a31196a,0x2cb84262b25c3cdc,0xe170d2e109fc275f] := by decide +kernel
theorem a8 : Q 64 [0x514515362,0x8a2c14558e15d145,0x14542e15d145c05c,0x2bbb017215a11a15,0xae5528e7376a96eb,0xaeba5b76d7536aba,0xe82c176ba8170596,0xddb5d4db2807b5d4,0xda0d12a3daeb77f8,0xac96ebf1e0fe6ebd,0x9869f76821102e48,0xa2a125d1088a125d,0x913101f20b054b19,0x253426692cde5270,0xb34e66867cd0d9b4,0xb000044104442a8a,0x1c0249820888298,0x20c44400b25b88c8,0x8c46109aec9709ff,0xee70b85cef080e17,0x13edb3bb3bb6c2ad,0xb6776c2eceec2ecb,0x6776d90a2b144628,0xac5e45a45a453987,0x1baebae9aedb5dc5,0xd75d8ddaedaee253,0x3fbda0bb5dc4a66b,0x74776ca53fb4564b,0xb5f36b0dfae9b59c,0xc32ee31451451451,0x5362a48514514669,0xbe18a0663b150cc5,0x1451536a31424e8a,0x28a8542a198a0d62,0xb21364572b15b3cb,0x34cae964e6924992,0x99fdd2a0d0824914,0xcf6e574a9248410c,0xd329905941941945,0xb69905368164b619,0xcca135d92e53f7c,0xa43b990e569ca18f] := by decide +kernel
theorem a9 : Q 72 [0x4aa5524820,0x824ca54d4aba542a,0x8b6d2a8f68924628,0x2b69a82a82086615,0x884d15dcad768a1,0x5c86e3745a6880c1,0x4a782682c9a0a26a,0xa834a38268269269,0x24a4fc141925324d,0x24d0594182830410,0x4105905105905105,0x905060b89c26bb5d,0xdcd1af7371bdcdc4,0xf7373bdcc069264a,0x69374aa4a841048a,0x6ab6d2a92a492104,0x1945b69905941865,0x2814191284d764b,0x94872a33ee64395a,0x7280d9497b2aa2aa,0x2aa2a94d5493a47e,0x55655506ca2ca2ca,0x2db44c6135d92d56,0x8c72190d56917558,0xe5487ca907451ff,0xa30a30a3098d18b,0x3cad1ee8a3bd1ce8,0xdf79a2f346131cae,0x3cf7346bca8cf855,0x78b463caab865865,0x84c7737cbc2ab861,0x55c2ab55c51e155a,0xae33e8bf45ba2bd1,0x4e89f91a25d11e88,0x743fa1dd0de8678d,0xba17d0ae84f423a0,0x7d567ff3f7a0fd06,0xf8b2b7e2f178b417,0xe2e23f11fdb6db67,0x76146d817b675d17,0x3bb6db0a104fb02d,0x662e59ed6db1b171,0xc2e3066131992c67,0xcb0e91986c674b0d,0xbb8c0001102b110a,0xc00124c413888829,0xc0083111110c82ca,0x6e029b88c88c4516,0xdc2135d92e140fdc,0xe170b9de1713c203] := by decide +kernel
theorem a10 : Q 80 [0xacf011908,0x802a880a474dbc10,0x44414c1111104111,0x558f1191188c213,0x5d92e144b90c870b,0x4e10ffc2634534aa,0x652a6aafd2a1545b,0x6954ca4ca09508a0,0xaa2928fd35e1046a,0xaa0820a847a68f4,0xd764b4511e4385a2,0xd344068f6924ca55,0xb841048a67b2546e,0x48411ec940a68941,0x92aaf12a644a9908,0x205306309cad772b,0x47bcacc64321cada,0x72b01a552a924104,0x11aaa74a85516da5,0x514cf64921046a54,0x2a82082a1109a2bb,0x9592d147790c868b,0x4d101aa7d52ea8f5,0x43a9fd4eea6f2515,0x33aaa5f52ba93c15,0x23a8fc951b924a65,0xd31e4a5fc9252ce4,0x9249283259517a89,0xc9493924924924a2,0x4a87d977b92892a1,0x76541e495fc93184,0xd76bb473a1dc8643,0x3198da6d30fb80d4,0xeaa7fd3ee0b29ef,0x4f3a77d3ae9cf4e3,0xa6fc14dba6bc9299,0x2a929a79533e4aa4,0xca4aa4924a65d31e,0x4924924a4fc92523,0xe49249249257724c,0x6132190d764b46fa,0x1bc864369b4c3de0,0x30008208884c3c00,0x1297f2414f183124,0x49449433104e2224,0xa5de092c92c44c61,0x37992de68672190d,0xe6d37998de603000,0x820822212de01296,0x72600ada48928820,0x889295f92c92c44c,0x6137992de685f219,0xde6d379879de663] := by decide +kernel
theorem a11 : Q 88 [0x956af,0x2aad15a7c28c28c2,0x8c2eb47995568ad1,0xd67eb3779a2f3461,0x75caf470e2e5597c,0x38b95570c0f172aa,0xe5a9aae196196175,0xdcf570aae185570c,0xd56f378607034cb,0x2932254104ca3da5,0x4fa7bc2093295089,0xab2708a19aaeb08a,0x5414194104191284,0xd764b94c72a2fc86,0x4395a7280d14d2ab,0x1f58ba644a9512a5,0x532ca587a095be15,0xae82b3d24a97547a,0x79c20929e824bd04,0x102c3831aecc6633,0x1aed21e8b72190da,0x6d310380d2587a55,0x912a0826524ca29a,0xa1d3be1040a0ca08,0xa64229908a642083,0x22509aec972a41e5,0x3190c872b4e501a5,0x4a6db4a9aaac1d5f,0xe950aa2db4aa6525,0x5909508a08a494fe,0x9d7082352a154104,0x1508f4d1e9aec968,0xa3fc864345a6880c,0x4a04a0d551908908,0x14ee9cf88857bc1,0x2c8888651577c4,0x402011110cc44331,0x190bd3d764b8515e,0x4321c26385a7080d,0x2b9d32994a8452a1,0x14aa4adf49535544,0x2095494de9c70823,0x5055040d0a844868,0x84d76bb4514e4321,0xa2e77440602b5c04,0x64202b8c0880a4f4,0xdfc1110538011111,0x110cc1110cc11191,0x188c2135d92e144f,0x90c870b4e131c203] := by decide +kernel
theorem a12 : Q 96 [0x3277275265,0x25414104964ea490,0x1b24b97d905bbe08,0x24101581181585ab,0x8e69a41cc00d2aeb,0x2d3a6aa5b65a742a,0x8b6d3a99495412a1,0x14314944d70e1041,0x2a104a8410542223,0x44462b25a3cd34a2,0x734406994aa75965,0xa54229508a542a8a,0x553293aca09508a0,0x8a4971eb7f082353,0xa1541041508f4d1e,0x98ac968ad3e9a513,0x9a2034aa55248208,0x24eb2cb4a9ab9f4a,0x8452a0f68a553a7b,0x44921046a742a820,0x82a1109a2bb9592d,0x15a3d34a2734406b,0x97d132571e112ce2,0x4178924924927607,0x16d12c924adbf124,0x825144b249269209,0x49b04a4d922309a4,0xc569359fa4f949d2,0x930da4ce69301a05,0x95970e4adfc9453c,0x9d25324a54905341,0x6c4924924e05e249,0x5b3e249249849223,0x9a4e94992d26b37,0x49f293a526734980,0xd95bbb2aa2aa2aa2,0xab2aadbd6cf2ab2a,0xa8b28b2db4596da2,0xca2ca2db44461315,0x92d57cd34aad6bea,0xb01a4994aa4a8410,0x48a69549d2490824,0xeb2cb4c845321945,0x320b25b41940a050,0x644a131592e521ca,0xb2fb990e592bca03] := by decide +kernel
theorem a13 : Q 104 [0x1b6d9db637,0x9ddb61578fb67416,0xf6fc0bc0b05ed816,0x2ecee776d85252ef,0x8176c6f3a4cb9dc0,0xbb70b893d7e1184d,0x864b61f2c3a5874b,0xce6257718a050bb,0xf1449450208262ab,0x6b0082a175e00823,0x82384b9cd30b8738,0x24f81bcee773b9dd,0x6e775b9d1714ae77,0x6db3badc2e2b6cbb,0x7db0ab6d85496fd8,0x605c7d888f111e24,0xbc79a69c4e624771,0x8a28a28a28ec5155,0x6d0abb71451451d8,0xa2a252ce851d8a29,0x22a14163b1451da2,0x61b50a0bc5ede496,0xfc543b14461399f3,0x33a6661b999cc47e,0xe399cef6db3b6c6f,0x3bb3bb0abafdb3a0,0xb7b7e05e0582f6c2,0x9253cee776d85252,0xbf8176c6f3a4cb8b,0x781789407e24b6f8,0x46136192d87cb0e9,0x61d2c33988ddc7b1,0xaf6776db6156d9dd,0xb65b6db3bb6c9216,0x9142628ac5158bc8,0xae371766377b6d9d,0xdadce96d97b0a6ed,0xb02f02f3b967895d,0x3ed9dd6e74b6cbd8,0x1052afb0a08ed9d6,0xe7454d828b3c304b,0x5f87613618ac77c8,0xedc6e3ba58ef6622,0xfddedb6db6c28bb6,0x5d3ed6edb6175a2e,0xb76172145c72b70c,0xc2633258ce5cf3af,0x858cce633113ab3b] := by decide +kernel
theorem a14 : Q 112 [0xebaebac4,0x776d77161fbae82d,0x7be0bb5d1dbb682e,0xd77129a67ed058ec,0x172977ed1184ed64,0xbb5f34d36b61b89f,0xdc6c2f0584e0560f,0x8249928c4ba49385,0xc2922924b05f0b89,0x2492f3e1184d274a,0x4c9693e5270b499c,0xd2627749b03c0018,0xe20826217fe012b,0xd726081d98876130,0x4c44b310ccadb821,0x20b89b2417259259,0x4bbf2d1184de64b7,0x9f34c2de6737989b,0xde6bf7c5bd97dfb6,0xd817b0ae47db02f1,0x3b6d85db02f61494,0xcbec0b14929925d7,0xc2309b0e9618ad87,0xcb0c36c339bc3dc7,0x8b78b7b65f3ed817,0xb0b13db02c16bdfc,0x4af5f6db02f61494,0xc7ec2ed816293292,0x5cfd4b09b0c56c38,0x1fb0e961d2d87b37,0x17eef3b9dcee775b,0x9dd6e745c73b9ddb,0x6ceeb70b8adb2f3f,0x6cb3176db0a930f9,0xdc2e07bfd888f111,0xe24bc79a69c4e626,0x771ed86c24b86b56,0x740822280ae47428,0xa100178e00823823,0x84b9cd30b87381b8,0x3db6d817b6cbcf1,0x5c8fb6c0bdb61494,0xbfe05ed8160b176c,0xb59ec0bb5ede293,0xe2f6f24f6f851de,0x1184d87cb0e96186,0xd867361bd1c4bee3] := by decide +kernel
theorem a15 : Q 120 [0x6ceeceedb335,0xf6c2ed9ddb6c2edb,0x3b86d93ce6271456,0x288c5a45158bc8b4,0x8a73167b8f677677,0x6db62570fb3bb6db,0xbb6cee1b6cb7f30,0xf8a2314462d22c97,0xc5e45a45398b1dc7,0xb5bb6d85db6623e6,0x3ed97cfb6d999e9,0xcfd85663985c5118,0xb48a4b1791691436,0x29cc57ee3d8d7b3b,0xb32ff6db0bb6776d,0xb31df6d9dc36d938,0xf8c1e2d2284c5158,0xa2b17916917662b7,0xdded6edb6cc6fdb6,0xb76d6ececdb6db26,0xff63e78a48a13169,0x14962f22d229cc50,0xd8abdc628b88a28a,0x28228a28a2e22c14,0x558e15d1451726dc,0x5c282c5c2b2dcc0e,0x2e41354a25ae5528,0xe62a771a0db2bd94,0xec9f59ddb2e1f664,0xb92c8fc990eaa63f,0xb1dd8de08a9315c3,0xfd04e4789a6bcbf,0xe231188c474d22b2,0x5f3cd30b399cc53e,0x3cc672db17f3bb6,0xdb6c2b15f3b8164c,0xb817b60582f6176d,0xb0a4a69f617125e7,0xc2309b0e96192d87,0xcb0e961b13c50ee3] := by decide +kernel
theorem a16 : Q 128 [0x6a7e8983496a3c,0x827e24178924984c,0x23124a8bc2259849,0x2a17d8925a7fa024,0x949b849ec924ccf0,0x4613498ad27ca4da,0x6e9371ba4c369339,0xa4c61e034bc0904f,0x821ec2b2b49e0024,0x2014e590884b47e0,0x87b0a397870404b4,0x5c412505351e6c46,0x13798ade7cb43dc6,0xf3a5e61b799cd249,0x3a9506840f686692,0x74f6f6f4e9248c50,0x3dda8669d4cb2a27,0x8207b49b6541e09,0x6d16c328b6d3a0a0,0x4a69361964cbe0f7,0x284e562b97995a0f,0x4b8de539ca30751a,0x8d46a3c4667b54f6,0xa351a8f1758ce529,0x9ededea3c536cff3,0xda6cf6a34536cb3d,0xd468a8dcae138678,0xadcafcb3bdc74d2e,0x5739eceedb6db0ac,0x87db6633e617edb6,0xdb6159cfb281cc8e,0x288c5a450d8a4b17,0x916914e62ef71e77,0x3b8b60b62fe74161,0x3e776db6d8566fed,0x8b65bd85db6c2829,0xffd85c098ff0ee90,0xd86c764b1df23ba4,0x7673173b8dd75d76,0xd35daee2abae82cb,0x76bb8bb6bb6bb8b2,0x9f72dba9b2da2637,0xb5d61b1592dd7ce0,0xe9759cc5bee3d9dd,0xb6cc7fdb6770db2f,0xbf6db6c0b1494f79,0x8bc5098b48a4b143,0x62f22d229cc5aee3] := by decide +kernel
theorem a17 : Q 136 [0x366bfedb6,0xc2c4f6c0b05e05e1,0x477b6c5bce82d97b,0xa4a97f6176b702d,0xdcd8b8932b51da4e,0x49a9f08c26c315b0,0xf961d2c30db0ce63,0x5f71baebae96ddb5,0xdc5575d0582ed771,0x596ddb5dc5952bd,0xaea6c1689a7ed758,0x4c562b75f383a5d6,0x731abb8f68d3edb6,0xb76723edb6c0b176,0xd6eca4fdb6ceed6e,0xce8b01ecfae29228,0x4c5158bc8b48a1b1,0x4e6286c69ee31458,0xd78a28a28b88228a,0x28a85c282c5145c5,0x48e2e14162e14515,0x46a03d8ab1c296cd,0x2e2e41342b5caa50,0x6d1cc68ee341b89e,0x5ed1389e6bbe1ad,0x51356264b5bf44e2,0x7130a26ab91c115c,0x8f13723d6c289aaa,0x3f0f8f433104f433,0x347d6c475b11d6c5,0x75be69a6b61bad9c,0xc67e03d9acfb6dad,0xce82d97b0b13db02,0xc17817851dedb614,0x9517ec2ed6e05bb9,0xb1712656786499df,0x8c26c315b0f961d,0x2c30db0ce632771b,0xaebaedaedaee2aba,0xe82c176bb882cb6e,0xdaee2ca89ed75360,0xb44cdf6bac276b8e,0x7baf9a69759cc63e,0xe3d9abfb6db6772c,0xc179b15f1fb605ec,0xb058a3bdb6d9dcb,0x305e6c52543fb12d,0x57c2e1546494d379,0xb1184d862b61f2c3,0x39b0e96186c62ee3] := by decide +kernel
theorem a18 : Q 144 [0xdb6db5b9d2db2f61,0x4ddb605e05e77617,0x6cedbadce96d97b0,0xa0ae7f6176b73a2e,0x20b209b9f0ec46c3,0x158ef91ddec774b1,0xdecc72fbbdb6db3b,0x13d97df85db6c6bd,0xadd9ddb02c5276ce,0xaa7f6cb3142519b7,0xc5098a2b14362f22,0xd2286c5398e3dc7b,0x6db0bb6db6770bb6,0xdb0bb6ceaa5f6cb3,0x142519b5c5158a23,0x14562f22d2286c53,0x98e1dc7b6c5bc0bc,0x2b6bf6db363f5b9a,0xffa34f858d7c4f6d,0x9acfb0ab97547ec2,0xed9abe2b53da5e7d,0xf367e158ac36238b,0x7e4e9a4361b399cd,0x16e3db6dadd9dd89,0x89edb6db3b85db0b,0xb6ceae3f6cb31425,0x19b1c5118a231629,0xe2f22d2286c5398d,0xfdc7b6db6b70bb2f,0x9f6cda7c2ed9b3fb,0x6b54ef85dadd8b7b,0xad97db3a2c07b35,0xf8a2314562f22d22,0x86c50d8a731bbb8f,0x6c5bdb6176cd8fdb,0x6d9d89ed85db3aa6,0xfdb2cc506aa6b716,0x9142628ac5e45a45,0xa58bb31b7eef6cd8,0x7db6d8589ed9affb,0x6db5bb0b13db0bb6,0x754cfb6598a0d54d,0x5e288c5118a2b179,0x169143629cc6cee3] := by decide +kernel
theorem a19 : Q 152 [0xde7d8d46ba6,0x82dcfc0a35508d54,0x13458986ef808d54,0xd41046822304462b,0x2583c830b06960ec,0xc101e05edb674b7a,0xdce96d97817851d9,0xbb66bbed6e6ebecb,0xbfdaddadce96d97b,0xa0aaff61412deb7,0x3a2a6c1641383e1d,0x88c564b1df23b858,0xee963bd98ebf768a,0x6954ca54d6e7a553,0x29209508a0ae2944,0xd92e10410412a104,0x150888d1118ac968,0xf34c2d1763a20365,0xb7ecaa8aa8aa8aac,0xaad6f647caacaaa2,0xca2ca2cb6d165165,0x16da223098ac96ab,0xe69a556ec75580d2,0x75264105a0ca4a26,0xc7f082481adc708a,0x198c504104c84106,0x44aefff192e5f1cb,0xe3f9fce539ca03c9,0xdc9d48d4120ca59d,0xd96c836ff2482162,0x690158118118158e,0x69a41cc00d3aab2d,0x26dba482282a9b49,0x3a92a6aa5b415494,0x4d8ee1046a082542,0x685423f345dfe2b,0x25a3e3f9fcd1d9a2,0x302d01104162221,0x660391d8df044441,0x410408c10330446,0x4c642efff192e1f1,0xfcfe709ce1f1c203] := by decide +kernel
theorem a20 : Q 160 [0x229a493a538da541,0xac89503dca924ea7,0x5b2ecc708251a753,0x2cabbc20826412da,0x2d86516da741409e,0xd0641ee5118ac972,0xf32b83e985ca7394,0x7bfb3aee773aeb2f,0x6775bb61536df6d9,0x97fadc2e3b3b9dc0,0xbc6bd6e59bbdb171,0x4aedb0a95cfb0b81,0xc9f6213c457886f1,0xe69a71398f5dc628,0xae071454d8a3b145,0x1505536b115d4db2,0xc5145145160ab115,0xd145145811588aea,0x6d9628a812da4d8a,0x5b888ab116d2984c,0x564b29f2538594f6,0x70eeca74bcebacbd,0xb3b9d2ded85cee75,0xddb6b70ae07db66c,0x7ed85db6c2a56fec,0x2e071fd884f1a711,0x5e3cd34e2731e7b8,0xf6b702f6cb3175bb,0x68d3edb5b85db6db,0xa15afb6ce8ba1f9,0xf0b8c1984c662b19,0xf34d233398cc363c,0x7718a2e228ec5145,0x42e228a2c6bc5145,0x42ac451451458159,0xe85c45150a856ffc,0x38b8ab115509aa2b,0x579a6954e63bf71a,0xa1bd9bffb16f3a0b,0x8de775a0bdb0a696,0xf6cdf7ceeccb7d85,0xd9dceedb0a0ab1f5,0xb9d15378b7adc2e3,0x81387e1d84c562b1,0xdf23ba47748ef663,0xb7dda4ee4de7c814,0xf249329042a89a48,0x37bc209202302304,0xb01b1cd30b073003] := by decide +kernel
theorem a21 : R 168 7 (p [0x674d6cbceec6bd,0x8d78d65bdb0b1b8f,0x9dc0bcee775b9d15,0x379ddb1af6c2ec6b,0xdb0a6ac9f6171acd,0x3abe4d84d3748ac5,0x69be5374a6f66417,0xdda752a924104154,0x9d4ea752a0b69d0a,0xa2db4ea449210550,0x410552a104330a84,0x4268b87e564b479a,0x61689cd101edb3bb,0xbb6d9ddb3b85db6,0x6c3edb3ab1fc2ec2,0xa3a38a2b143628ac,0x5e45a450d8a73203,0xb8f02f6db3a5bd6e,0x74b6cbc0bc28ecdd,0xb666be05e776176d,0xadce96d97b0a0ac5,0xf5b854ded6e745c4,0x164139fe1d88c562,0xb1df23ba4761b1d9,0xcc7fee3145145145,0x145419588ae8a28a,0xdaf14515075622ba,0x28a28b04ab115dc5,0x9628b05588a0b928,0xab116d5426a92d5e,0x69a5539bcdc6a86f,0x3aeb2f3b9d776db3,0xbadc2e2b3b9dc5bc,0xbd6e745c73bb66d,0x3ed85db6c2a57bec,0x2e0737d888f115e2,0x2bc79a69c4e63ef7,0x1bb1b75d76d75976,0xc0ddc5d6abaeb67d,0x99f6bb8bb6bb6ba8,0xb2aef2dba9b2da27,0x2fb5d6fdf1592dd6,0xe17a69759cc7cee3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 175 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x5333f29c6d,0x933729d4d932f959,0x95995999e8d96594,0xea6c99398f98bcad,0x995b373d594e372d,0x4d5661e538dcaab2,0x9983caab29d4e56d,0xaae529ca5396a728,0x8c262b25b7f97fb7,0xff34d2dfe736ff01,0x97b97797396f96b9,0x67963b6cafcadcab,0xca9ca7ca5ca3ff65,0xe4fe4ee4deab267,0xa9923d4c89c81d56,0x25eab3184d764b25,0xf2572190da6d3057,0x1db6db682ed35da,0xcb35c0ed658ed1b6,0xd7dbecd649f69ae0,0x76e8d86fb0582cd7,0x69ae076c6c772923,0x82e36c8e3b05eae1,0x1c7058cdd70aafd6,0x131592fd7cbe7c2f,0xd7b3f5d2c11f763b,0x23f1da6c769b1da6,0xca6894dd69b65e0c,0x8dd86c361b0d869b,0x22f6194dd6c3d18e,0xc763b1dc3291394d,0xd63b8de0da3c763b,0xb9eaf07088f8eca6,0xeb1dc0e96131592d,0xf5f97d785bebecc0,0xff76faf4b0590f82,0xcb60b8dadb90b96d,0x960b2d82cb63b641,0x6fb7de8d6deabcb6,0xcb7dbedf6fb61b24,0x1e0b8d82e360b058,0x2c163b2990382f57,0x368f05c6c17ab05,0xdcf57839445e5118,0x4c564b7cfe5f3e97,0xcfa5f3ce606ee394,0x7fe54614611f745b,0x70a30bad11ef9511,0xe71df798eba3fb79,0xa2f3b5a3a3865855,0x72d4e195570bae5a,0x9aac73e11c796a70,0xcb0bae5d5c303558,0x8c262b25b4bf34c2,0xda5ce6d2e03ed2e3,0x7e36e35f531a719f,0x19718f18717f177a,0x98b78b38af8ab8a7,0x8a389faac4dd5753,0x12f55d4c49c47c45,0xc43c41c46131592f,0x9e69a405c03c3fc3,0xdc3bc39dbfc37c35,0xc33c31d5617ee30b,0x70185786c29f96ff,0x9f09708f087ad70,0x7f7183beec1bc360,0xcee2ed2e0bed2edf,0xed2ef7edfe030570,0x1b4bba3827f2dfe1,0xb0476ff03fdd81bb,0x8c0bc3604ef0ed2e,0x3e02e01ed2ef7ed,0x2e1b6977bf007677] := by decide +kernel
theorem a1 : Q 8 [0x283e8d565b31b54c,0xdd3fd3dd565a29de,0xab4e75596ca6fa6b,0xb2aa2aa67a298eaa,0x2db75b2aa2f9e79c,0x7aa6eeaa2ca2ca2c,0x95ba2ca2ca230e88,0x8c4623118ac97cf3,0x4c2ce6730b701bac,0xb7596ebaebb6bb6b,0xb8aa5b4bf75976c0,0xdd65e36b7596eb2d,0xb1df6fbb5dc5db5d,0x65daee2c993daeb0,0xdf688b7daeb11bac,0x5707e4b75f37bbdb,0xace613f64e96e95e,0x94efb49f49748f7d,0xc0d21d968fe8ee8d,0xe0b46745f7dbedf6,0x74e73efb3877db0c,0xd9df6fb7dbee06fb,0x8da2ba27bedf6c33,0x1f29f7dbed86fb7d,0xc0df688f1bab761b,0xad0fd0dd0bd09c79,0xc59df623098ac57c,0xf34d21b0d9cce612,0xee341f65a0ba0782,0xe3680e7fefb3f73e,0xf3e73df059eb9e7b,0xee36fb65becf1d6d,0xcefdf6cb3b73af7d,0xb2df6fb7d9d39cfb,0xedf6c37dbedf6fb7,0xdb0cc5ca5df6fb61,0xbec77c57df62309d,0x348ac97cf34d2733,0x9847b8edb6db4d76,0x9aed35c0ed397199,0xc7db6bece1df76e8,0xfb633b56dcd769ae,0xd35c0ed8d8ce5651,0xe6b24fb4d7037d9b,0xfb0df6f31d7358ce,0xd66b5b71184e23c9,0x711fcd34c479ce23,0xc3610ee3c71c7119,0xe233c5537755d789,0xb7e38b0cd9d8633c,0x657a334719b0c678,0xab2b28755d78c6ed,0x6d1ec3c48bd86aba,0xd866bef315719ab6,0xb19c0c46137c725b,0xe3f34d2f8e7307f7,0x1be386dd65bacb75,0xd75db4d5ed77155d,0x8dbacb7d9a7bacbb,0x7470368f7596ebaf,0xb7ddab6eecaf4668,0xefb7ddaea2c93fbe,0xdd61b241e88a7da2,0x309c1f8ae0fc5707,0xfcd2b1f07e73077d,0xdbaebb1b7596ebac,0xbb5db5dc597746eb,0x2dd7596fb7ddaeb0,0xdf76c0dd8dcaab76,0x360b8dc0ed747653,0x30705ba3b05ca26f,0x6dac262b25dae9b5,0xf2f9f4dace60bee3] := by decide +kernel
theorem a2 : R 16 7 (p [0x1d,0x8dc6dd76376adbbb,0x6bb8b29beeba96e8,0xf6bb8baec6dd65d,0xb032dabbdb037736,0xcbaa7c5d6cab7dae,0xdaee2532f7b5d1d8,0x2e51b7b6d6131592,0xed61bb5f34d36b39,0x877b8dd8dbacb567,0x55f76376adbbacbc,0x555dd65bb1b8dbae,0xdaea93daa3eee2a2,0xe9aeeba95e94e7ff,0x6bb8bb6bb6bb899f,0x977dae91f90f8ff8,0xd7da1b1586c461b1,0x5f3cd349cce61cee,0x37636eb2ed81bacb,0xb606eb2d155aa66e,0xec6dd75971bb5d65,0xdb0377175aaeba93,0xe7ef6bb8bb6bacbb,0x5dc5932fb5d4d96d,0x11a7b5d6237588c5,0x714eebe69a5d6730,0xdf71dab6f6db696d,0x970335b13da33f5a,0x36da92e7de6b81da,0xa9e6bb46769aed35,0xc0ed8dc0d51cd768,0xce52d705da3b059a,0xe076c6c66eb954fe,0x119f35fac462b25f,0xaf9a69f586fd6730,0xd771baa6eec6dd8d,0xbacbb606eb2d36a5,0xeeb2dd7549dd7596,0x5b65c0ed7536aa67,0xbaea479f3daee26a,0xe5b76d7536c967da,0xea6cb688cbdaeba5,0xd613158add7cd34b,0xaf6619fbbb6d51fb,0x6d819ad89edb597d,0xb19a298f6da8de7b,0xe6bb4d703b74633b,0x4d769aed35c0ed8d,0x8ce52c735da6b81d,0xb1b1d82e11f7358c,0xdd70aafd6131592f,0xd7cd34face7eb0d8,0x63b8f1c545f1c5d6,0x33f5a6c678a2db75,0xe38a339eb8cf1571,0x55d78e8c6788cf18,0x652bf55d78c6dd6d,0x1e3bc4a63b55d63b,0x50f8463c66abac67,0x3fd84c564bfdf34,0xd3fb3985fb8ff61b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 23 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x5b8af6ee29c4f897,0x11e73c4387f6ee1d,0xc378670bedbc2b84,0xf5fe11d7fb7750e0,0xfc1b82f6ee09c0f8,0x1701ebfc46131592,0xf9e69a4e67300ee3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 14]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086221013971315327 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127217__k13

open PEqualNP.Outside.V_meta_127217__k13 in
theorem PEqualNP.Outside.V_meta_127217__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086221013971315327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086221013971315327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
