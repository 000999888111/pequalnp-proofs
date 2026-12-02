import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127658__k14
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
def target : Nat := 8646637572590303146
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
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+2) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    allPairs (sensList (difTable ws) vs)
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at pass
  obtain ⟨⟨⟨⟨ndb,nvb⟩,highb⟩,included⟩,hp⟩ := pass
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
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
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  (!vs.isEmpty) && isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+1) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    allBinatePairs (sensList (difTable ws) vs)
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at pass
  obtain ⟨⟨⟨⟨⟨neB,ndb⟩,nvb⟩,highb⟩,included⟩,hp⟩ := pass
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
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
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootClique : List Nat := [12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 9 u).words rootClique (rootState 9 u).bin = true := by
      change Matrix.binateClique roots rootClique 9 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 1) (xs := [21, 23, 31]) run (by decide +kernel)
    have two : successiveDrops target 1 [21, 23, 31] = 2 := by decide +kernel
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
def edgesAux (syms : Array Nat) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    if (s &&& 1) == 0 then
      packedHint t (syms.getD ((s >>> 1) &&& 15) 0) && edgesAux syms next split ebits emask ts (s >>> 5)
    else
      let r := s >>> 1
      let code := r &&& emask
      let tail := r >>> ebits
      if Nat.blt code split then
        eqOptState (next code) t && edgesAux syms next split ebits emask ts tail
      else packedHint t (syms.getD (16 + (code - split)) 0) && edgesAux syms next split ebits emask ts tail
def edges (book : Codebook) (next : Nat → Option State) (split ebits : Nat) (ts : List State) (s : Nat) : Bool :=
  edgesAux book.symbols next split ebits ((1 <<< ebits) - 1) ts s
theorem edgesAux_sound {syms next split ebits emask ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux syms next split ebits emask ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edgesAux] at ok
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
theorem edges_sound {book next split ebits ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next split ebits ts s = true) : ∀ t ∈ ts, ¬Possible full target t :=
  edgesAux_sound later ok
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
  | k+1, v => if v == 0 then [] else dictionary.getD ((v &&& 511) - 1) 0 :: extras dictionary k (v >>> 9)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code &&& 7
  let xs := maskWords roots ((code >>> 3) &&& 63) ++ extras dict 5 (code >>> 9)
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
  let word := pages.getD (i >>> 4) 0
  (word >>> (width * (i &&& 15))) &&& ((1 <<< width) - 1)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if Nat.blt i n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code &&& 4095
      let bits := code >>> 12
      rowOK book next split ebits s (bits &&& ((1 <<< n) - 1)) && chunk book bank next split ebits (start+1) len (bits >>> n)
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
  by_cases h : Nat.blt i n = true
  · have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0x7,0xb,0x13,0x23,0x17,0x27,0x4b,0x47,0x8b,0x2b,0x43,0xf,0x93,0x87,0x53,0x33,0x1b,0x83,0x1f5d504,0x1f5d514,0x63,0x107,0x2480004,0x113,0x10b,0x103,0x1f5d544,0x2d24b0c,0x37,0x14d2480,0xa3,0x123,0x6b,0x2480020,0x207,0x20b,0x67,0x203,0x57,0x3ff2c20,0xa7,0xc3,0x147,0x143,0xab,0xc7,0x3fd2480,0x97,0x303,0x14b,0x2f,0x183,0xb04080,0x18b,0xcb,0xd3,0x4f,0x187,0x3fda688,0x213,0x243,0xf1c658,0x223,0x1b4d258,0x5b,0x127,0x73,0xf32480,0x1504020,0x25d5544,0x403,0x2d24b28,0x3b,0x8f,0x193,0x278cb20,0x28b,0x12b,0xe3,0x283,0x1a3,0x117,0xb3,0x1fda688,0x9b,0x1504080,0x1f72c20,0x343,0x2ba2c30,0x153,0x163,0x1fd2480,0x268820c,0x3ff2c30,0x2515544,0x10f,0x3ff6d24,0x1f75504,0x293,0x24b,0x1b45514,0x271c658,0x15450c0,0x287,0x1514430,0x20cb24,0x1545060,0x2688228,0x2420004,0x323,0x1f75514,0xb0c288,0xe7,0x30b,0x24d1458,0xd7,0xeb,0x1c7,0x22b,0x1c3,0x247,0xb0c258,0x270cb20,0x77,0x432ca0,0x133,0x416584,0x1cb,0x313,0x1f75544,0x2b86514,0x1a7,0x197,0x2b8e71c,0x11b,0x1ab,0x40b,0x1045514,0x2e38658,0x307,0xf32ca0,0x1545020,0x3fde70c,0xb7,0x227,0x413,0x12594d0,0x15d6584,0x1f7ae28,0x2688258,0x121,0x16b,0x1472420,0x217,0x253,0x1f72c30,0x2c30414,0x3fde71c,0x18f,0x157,0x1f76d24,0x2d34f1c,0x3fda480,0x105,0x137,0x1516584,0x1f7a628,0x3ff2480,0x383,0x603,0x14da688,0x3ff2ca0,0x167,0x2c3,0x415544,0x1f59480,0x1f,0xaf,0x1d3,0xb20080,0xf3a688,0x14f2ca0,0x1f7ae38,0x6f,0x2a3,0xf36584,0x278cb28,0x2e28b24,0x503,0x1f72430,0x3ffae28,0x7b,0x12f,0xb0c280,0x145820c,0x1472c20,0x15d2480,0x1f59404,0x2575544,0x270cb24,0x278eba0,0x2da4b0c,0x2da6b88,0x85,0xcf,0x241,0x38b,0x483,0x1480004,0xa1,0x443,0x659470,0xf15544,0x14f,0x34b,0x6594d0,0xf1e480,0x1404020,0x1404080,0x1b5d504,0x1f594d0,0x25d1458,0x2c71458,0x3fda628,0x1e3,0x263,0x26b,0x423,0x1480020,0x1b62c30,0x1fde70c,0x2524b28,0x271cf30,0x278cb24,0x141,0x21b,0x6590c0,0xb28288,0x1b5d544,0x1f5d580,0x1f71514,0x2514430,0x275d504,0x2b824d0,0x2baae38,0x2d65b4c,0x3fd6584,0xdb,0xf3,0x32b,0x1458228,0x145a480,0x1514420,0x1516480,0x1b45080,0x1f59414,0x1f5a688,0x1f71544,0x1ff2c20,0x2688220,0x3fda420,0xbb,0x5514,0x228b24,0xb25504,0x1f5d584,0x2ba6d34,0x2d34b0c,0x2d34f38,0x2eaab84,0x3fd2420,0x91,0x15b,0x19b,0x3c3,0x659060,0xf38658,0x1b5d514,0x1f5e70c,0x1f71504,0x2415544,0x271cb20,0x2e28b04,0x2e28b0c,0x2ea8b0c,0x2ea8b24,0x3ff6d34,0x3ffae38,0x13b,0x1d7,0x205,0x2cb,0x2594d0,0xb824d0,0xf35504,0xf35514,0xf3a480,0x1458288,0x145920c,0x1459228,0x15040a0,0x1514480,0x1fda658,0x2481044,0x24d1444,0x2515504,0x25d2480,0x270cb28,0x2e28b84,0x1b3,0x1eb,0x415504,0xb22c30,0xf32460,0xf324c0,0x1258430,0x14c2480,0x1571458,0x1b62430,0x1f59444,0x1f594c0,0x1f5d530,0x1f7a60c,0x2480044,0x251c658,0x255d544,0x27cdb60,0x2b82430,0x2c20b0c,0x2c30404,0x2c31458,0x2d24b88,0x2d34b28,0x2e38f34,0x3fda404,0x3fda680,0xf7,0x111,0x173,0x233,0x259470,0x60cb24,0x659044,0x65d544,0xb050c0,0xb05514,0xb0d258,0xb210c0,0xb28280,0xb29258,0xf16584,0xf32c60,0xf36480,0xf36da4,0x120cb24,0x1228b24,0x1258414,0x1259430,0x1259470,0x14d2484,0x1505060,0x1524b0c,0x1545080,0x1b4d280,0x1b4d288,0x1b62c20,0x1b69258,0x1b69280,0x1b6ae38,0x1b824d0,0x1f5a480,0x1f5d560,0x1f5d5c0,0x1f7a638,0x2404020,0x2471444,0x2481060,0x2481458,0x24c1044,0x24d14c0,0x2515444,0x2515560,0x2515570,0x2628258,0x2638658,0x275d514,0x275d544,0x2c28b0c,0x2c38658,0x2da4b28,0x3be2c20,0x3fd651c,0x3fda60c,0x3fda638,0x3ff2404,0x3ff2c60,0x3ff6480,0x3ff6504,0x45,0x51,0xef,0x1e7,0x221,0x2d3,0x353,0x393,0x628b24,0x658080,0xb20280,0xb2ae38,0xf16480,0xf32c20,0xf35544,0x145a420,0x1505020,0x1b59480,0x1b61258,0x1b86514,0x1bc9258,0x1bca688,0x1bda688,0x1f59460,0x1f5d570,0x1f72420,0x1f72c80,0x1f78b0c,0x1f7ac20,0x1fca688,0x1fd2430,0x1fd5504,0x1fda620,0x1fda680,0x1ff6d24,0x1ffae28,0x2480060,0x2480220,0x2481004,0x2481020,0x24c1060,0x2515520,0x2585504,0x25d5504,0x260c258,0x261c658,0x2724b28,0x2b8651c,0x2ba2c38,0x2c24b0c,0x2d24b1c,0x2d24b4c,0x2e79f5c,0x3ba2c30,0x3ff2c38,0x3ff2c80,0x3ff6d04,0x3ff6d20]⟩
def extraWords : Array Nat := #[0xf0f00000f0f00000,0xffffffffff00ff00,0xf0fffff0f0fffff,0xf0f0f0f0f0f00000,0xf0f0f0f000000000,0xaa00aa00aa00aa00,0xf0f0f0f0f0fffff,0xffffffffffff0000,0x8888888888888888,0xfffffffff0f00000,0xcc00cc00cc00cc00,0xff00ff00ff00ff,0x5555555555555555,0xf0f0f0f0f0f0f0f,0xffff0000ffff,0xffaaffaaffaaffaa,0xfafaaaaafafaaaaa,0x3333333333333333,0xffffff00ffffff00,0x8800880088008800,0xfff0ff00fff0ff00,0xffffaaaaffffaaaa,0x77ff77ff77ff77ff,0xc0c0c0c0c0c0c0c0,0xffffffff,0xa0a0a0a0a0a0a0a0,0xfff00000fff00000,0xffff0000f0f00000,0xff00ff,0xf0f0f0f0f000f000,0xffffffffc0c00000,0xffffffffaaaaaaaa,0xc0c00000c0c00000,0xfafafafafafaaaaa,0xfffff000fffff,0xffff0f0fffff,0xaaaa0000aaaa0000,0xfafa0000fafa0000,0xf0f00000f0f0,0xf0f0f0fffffffff,0xffffffffcccccccc,0xcccc0000cccc0000,0xf0f0f000f0f0f000,0xfff0fff0ff00ff00,0xfffffffff0f0f0f0,0x3f3fffff3f3fffff,0xfff0fff0fff0fff0,0xa0aaaaa0a0aaaaa,0xf0f0a0a0f0f0a0a0,0xf0f0f0f0c0c0c0c0,0xffffffffc0c0c0c0,0xfffffffffff0ff00,0xc8c88888c8c88888,0xcccc8888cccc8888,0xf000f000f000f000,0xfafafafafafafafa,0xc8c8c8c8c8c8c8c8,0xccc0ccc0ccc0ccc0,0xffaaff00ffaaff00,0x3333ffff3333ffff,0x55ff55ff55ff55ff,0xffff0000fff00000,0xffff0f0fffff0f0f,0xaa00aa00aa00aa,0xc0c0c0c0c0c00000,0xf0f0f0f0c0c00000,0xfcfc0000fcfc0000,0xff0affaaff0affaa,0xfffffffffff00000,0x303ffff0303ffff,0xffff,0xf0fffff0a0aaaaa,0xccc0cc00ccc0cc00,0xcccccc00cccccc00,0xf0f0f0f0f0f0f000,0xff55ff55ff55ff55,0xf0fffff,0xffff00000000,0xffff000fffff,0xf0f0f000f0f0f0,0x5f5fffff5f5fffff,0xa0a00000a0a00000,0xfcfcccccfcfccccc,0xfcfcfcfcfcfcfcfc,0xffffccccffffcccc,0xfffff0f0ffff0000,0xffffffff0f0f0f0f,0xf000f000f000f0,0xffffff00ffffff,0xf0f0f0f3f3fffff,0xff000000ff000000,0xffccffccffccffcc,0xffff000000000000,0xffff0000ff000000,0xffffffffaaaa0000,0xffffffffcccc0000,0xffffffffffffff00,0xf0fffff00000000,0x3030f0f03030f0f0,0x3f3f3f3f3f3fffff,0xaaaaaaaa00000000,0xf0f0f0f0a0a0a0a0,0xf5f55555f5f55555,0xff00ff0000000000,0xff0fff0fff0fff0f,0xffaaffaaff00ff00,0xfff0fff0fff0ff00,0xfffffffff000f000,0xfffffffffafaaaaa,0xfffffffffff0fff0,0xff000000ff0000,0xf0f0f0f5f5fffff,0x5500550055005500,0x88cc88cc88cc88cc,0xaaffaaffaaffaaff,0xc8c8c8c8c8c88888,0xccc0ccc0ccc0cc00,0xccccccccccc0ccc0,0xf0f0f0f0a0a00000,0xf0f0f0f0f0f0a0a0,0xffc0ffc0ffc0ff00,0xfff0f0f0fff00000,0xffff5555ffff5555,0xffffa0a0ffffa0a0,0xfffff0f0f0f00000,0xfffff0f0fffff0f0,0xffffffffcc00cc00,0xfffffffffafa0000,0xffffffffff000000,0xffffffffffaaffaa,0xffffffffffc0ff00,0xf000f0,0xf0f0f0f0,0xaaaa0000aaaa,0x55005500550055,0x5f5f5f5f5f5fffff,0xa0a0a0a0a0a00000,0xaaaaaa00aaaaaa00,0xeaeaaaaaeaeaaaaa,0xeeeeaaaaeeeeaaaa,0xf0f0c0c0f0f0c0c0,0xfaf00000faf00000,0xfaf0aa00faf0aa00,0xfafaaaaaf0f00000,0xff00ffaaff00ffaa,0xff00ffffff00ffff,0xff0fffffff00ff00,0xfff0ff00f0f00000,0xfffaaaaafffaaaaa,0xfffaffaafffaffaa,0xfffcff00fffcff00,0xffff0000ffffffff,0xffffaa00ffffaa00,0xffffaaaafafaaaaa,0xffffaaaaffff0000,0xfffff000fffff000,0xffffff00fff0ff00,0xffffff00ffff0000,0xffffffaaffffffaa,0xffffffffa0a00000,0xffffffffaa00aa00,0xfffffffffcfc0000,0xffffffffff0fff0f,0xffffffffffffaaaa,0xff000000ff,0xf0f0f0fffff,0x555500005555,0xf0f000000000,0xf0f000f0f0f0,0xffff00ffffff,0xf00ff000f00ff,0xf0f0f000fffff,0xf0000000f00000,0xf0f0f000000000,0xff00ff00ff0000,0x505555505055555,0x50fffff050fffff,0xf00ff000f00ff00,0xf0f0f0f0fff0fff,0xfffffff0fffffff,0x5050505050505050,0x5555000055550000,0x5555ffff5555ffff,0x5f5f5f5f5f5f5f5f,0x88c888c888c888c8,0xa8a88888a8a88888,0xaa00aaaaaa00aaaa,0xaaa0aa00aaa0aa00,0xaaaa8888aaaa8888,0xaaaaaaaaa0a00000,0xaaaaaaaaaaaa0000,0xaaaaffffaaaaffff,0xaafaaafaaafaaafa,0xafafafafafafafaf,0xccccccccccc0cc00,0xeeaaeeaaeeaaeeaa,0xeeeecccceeeecccc,0xeeeeeeeeeeeeeeee,0xf0000000f0000000,0xf050f050f050f050,0xf0a0f0a0f0a0f0a0,0xf0f0000000000000,0xf0f05050f0f05050,0xf0f0f0f000f00000,0xfaaafaaafaaafaaa,0xfafafafafafa0000,0xfcfcfcfcfcfc0000,0xfcfcfcfcfcfccccc,0xfefeaaaafefeaaaa,0xff00ff00ff000000,0xff50ff50ff50ff50,0xffa0ff00ffa0ff00,0xffa0ffa0ffa0ffa0,0xffafffafffafffaf,0xfff0fff0fff00000,0xfffaff00fffaff00,0xffff0f0fffffffff,0xfffff0f000000000,0xfffff0f0fff00000,0xffffffff00f000f0,0xffffffff00ff0000,0xffffffffffccffcc,0xf0f000fffff,0x33ffff0033ffff,0x50005000500050,0x5500ff005500ff,0xf0f0f000f00000,0xf5005500f50055,0xff005500ff0055,0xffffff00ff0000,0xf0f0f0fff0fffff,0xf0f0fff0f0f0fff,0xf0f0fff0f0fffff,0xf0f5f5f0f0f5f5f,0xf0f5f5f0f0fffff,0xf0fafaf0f0fafaf,0xfff0fff0fffffff,0xa8a8a8a8a8a8a8a8,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00,0xc8c0c8c0c8c0c8c0,0xccc8ccc8ccc8ccc8,0xe0e0a0a0e0e0a0a0,0xececa0a0ececa0a0,0xeeee0000eeee0000,0xf000f000f0000000,0xf0a0f000f0a0f000,0xf0f0a000f0f0a000,0xf0f0a0a0f0f00000,0xf0f0f000f0f00000,0xf0f0f0a0f0f0f0a0,0xf0f0f0f0f0a0f0a0,0xfaf0faf0faf0faf0,0xfafafa00fafafa00,0xfafafaaafafafaaa,0xfcfca8a8fcfca8a8,0xfcfcfc00fcfcfc00,0xff00ff00ff00ffff,0xffaa0000ffaa0000,0xffcc0000ffcc0000,0xfff0aaa0fff0aaa0,0xfff0ffa0fff0ffa0,0xfffa0000fffa0000,0xfffafffafffafffa,0xffff0000aaaa0000,0xffffaaaaf0f0a0a0,0xfffff0f0ff00f000,0xffffff00f0f0f000,0xffffff00ffaaff00,0xffffffffa0a0a0a0,0xfffffffff0000000,0xfffffffff0f0a0a0,0xfffffffff0f0f000]
def p10u3d0 := pageBank extraWords 13 1 9 #[0x1fb]
def p10u3d1 := pageBank extraWords 12 22 15 #[p64 [0x97f6b7ec6fda,0x1fb6bf6cfe997d1f,0xfa3ef467e8cdd1df,0xa3bb497a8dfd1bf2],p64 [0x8fd85f,0xb17f69fec1fd837b]]
def p10u3d2 := pageBank extraWords 11 159 26 #[p64 [0x1006fc80,0xe3fa00267e8681b,0xf2005afe8201bf20,0x206fc8141bf21306,0xfc8041bf20106dc8,0x356df27b06fc834e,0x3f24c06fc8356bf2],p64 [0x5097a84,0xc25ea01097a80425,0x6a25097a85825ea0,0x6097a84025ea1a09,0x7a8041bfa0106de8,0x941bf21606fc8016,0xdfa003dfe8181bf2],p64 [0x1a077680,0x185fa0e07fe4201d,0xda02077695c1dda1,0x307768941dda1607,0x768fc1d5a0607768,0x401dda690776b081,0xdda08097a80825ea],p64 [0x1a066e83,0xb1ba0c206e9cc19,0xba08077e8081dfa0,0x50776800affa1307,0x7e8041dda0107568,0x581dfa001fde8181,0xdfa10077e800d3fa],p64 [0x1065e89,0x419fa0037fe81819,0xba10066e800b1fa0,0x207e800e7fa0c07,0xfe42019ba05066e8,0x419ba01064e8941,0x9ba16066e830dfba],p64 [0x607e80,0x81f7a0507de83c9d,0x7a0607de8401f7a9,0x207de8681f7a0013,0xde83d0d7ac007de8,0x2019fa02066e8141,0x9fa13066e80419fa],p64 [0x980cbe81,0x832fa100cbe86832,0xfa1942be8201f7a0,0x207fe8009dfa1307,0xde8041f7a2507de8,0x581f7a0607fe8012,0x5fa1a07fe8010dfa],p64 [0x1efe84,0x37b0043fe80171,0xfa080cbe80832fa0,0x50cbe80433fa010c,0xde80131fa0042fe8,0x4c32fa010cbe8043,0x27a250cbe85832fa],p64 [0x8fec0,0x7fa0200dec1403,0x5b0a00dec54037b1,0x100dec04077a0001,0xde80077fb005bfe8,0x63fb1600dec014,0xffa01037ec040d7b],p64 [0x9fb000276c008f,0xfa000f7ec2004fb0,0xefe8080afb0014,0x7e80057fb0052fe8,0x20037b0200fec001,0x5fb1300dec002bfb]]
def p10u3d3 := pageBank extraWords 10 279 34 #[p64 [0xa06fc,0x898041b72001506f,0xc8019c1bf2040106,0xdc828041b5214010,0x6dc8a8041b72ce01,0x6dc8032c1bf2f60,0x106dc80834e37298,0x106fca60041b720,0xc806fc8034c1bf2],p64 [0x20606fc,0x808181b72200106d,0xc80004e37a004c00,0xfe80130037a00006,0x47e80001a7fa0004,0x6fc800101bd2001,0xe06fc840081af204,0x506bc800ac1bf21,0x106dc810041bf2],p64 [0x2c01095a,0x8081825ea0206095,0xa800f425e9200109,0x5a800441bf200003,0x3fe8003407f92201,0x6dc8019c037a020,0xd01de400ec1bf200,0x3106fc8b0041b720,0x65fe801ec037a],p64 [0x405093a,0x8004851e9002b097,0xa84004256a040109,0x7a8002825ea26010,0x95a8005425ea0011,0x97a81004256a0a0,0x1095285004256a2a,0x1095a88804256a0,0x3b097a800c425ea],p64 [0x6907fe,0x4000007f91002073,0x68115c1cda003b07,0x76810fc1d5a00571,0xfd69f8181d5a7e10,0x7568028c1dda003,0xf34d6803581dda00,0x4097a8001025ca0,0x1e097a8400824ea],p64 [0x2c010756,0x800087f7a0206077,0x6808181d5a003f03,0x5e880041d5a003f0,0x85e8000147fa0069,0x2f680001adfa100,0xe07de410381ff900,0x5707fe498381f792,0xc0e07de430381ff9],p64 [0x1e0776,0x840081cfa0405073,0x680008aefa002b07,0x76840041d5a04010,0x776800281dda2601,0x756800541dda001,0x10776810041d5a14,0x107568a8041d5a2,0x2010756800c41dda],p64 [0x11066e,0x82804191a1401064,0xe88804193a003106,0x6e8b004193a00dd0,0x66e82830b19a00dc,0x66e8030419ba020,0xc206e80830813a02,0x73064e801c819aa0,0x40776800388ff9],p64 [0x6e7e,0x8000183fa0001207,0xe80004817a000139,0xde80000e5ea000c2,0x77e408301f79006f,0x7de401601ff9004,0x7fe4001019ba00,0x40666800315fba1,0x1064e8002819ba],p64 [0xa067e,0x89804193a0015066,0xe8000c19f9040106,0x4e82804195a14010,0x65e8a804193a0203,0x65e400ec19ba00b,0x7067e40001bbfa02,0x6066e80818193a2,0x1064e80014b1da],p64 [0x92275e,0x802ec1f7a000213d,0xe800184f7a001013,0xde802441f7a00040,0x67e8001019da0000,0x57fe8007819ba100,0x2062e8101418ba00,0x28067e400ac19ba1,0x1065e8100419ba],p64 [0x40107de,0x800281f7a001507d,0xe800441f7a003b07,0xde800c41f7a02060,0x7de800f41ff90000,0x5dfe802e01ff9000,0x1435e8000123fa00,0x1e07de8003c3b790,0x405079e8103c9c7a],p64 [0x150cbe,0x8004432fa2a010c9,0xe88804327a003b0c,0xbe800c432fa2c010,0xc9e8081832fa0206,0xc9e88004327a000,0x407de800101f5a10,0x2079e8003c3bf90,0x2273e800ac1f7a],p64 [0x70fe,0x8001032fa00040cb,0x68007832fa10010c,0x9e8100432fa000a0,0xcbe8000c33f90401,0xc9e82804325a140,0x10c9e8080c337900,0x24c3e800090afa0,0x2b0cbe89804327a],p64 [0x1185e,0x80008077a000501d,0x68000c617a000101,0xde40001c5fa00007,0x57e80058077a0001,0x53de8001807fa020,0x601de80018077a00,0x11efe800047b7a0,0x1001de800050f7a],p64 [0x1301de,0x8000061fa00010ed,0xe81014025b000114,0x5680010035b040a0,0x9ec5014025b0001,0x26de80005577a000,0x1585e81004077a0a,0x101d680028077a0,0x1501de80044077a],p64 [0x223be,0x800203afa0000427,0xe800143afa000214,0x3e80001d1fa00012,0x3de84008027b0001,0xefe8000814fb000,0x26fe800054b7a00,0x55fe8000161fa0,0x801de8000807fa],p64 [0xffa000,0x403f6800000fda00,0x827e8000167fa0,0x2023ec000808db]]
def p10u3d4 := pageBank extraWords 9 136 40 #[p64 [0x13007f9026004,0x7790000340ff100,0x20340fd10000340f,0xd10010101af20010,0x101ad28010041a72,0x10281af2000034,0x61f12028041a5200,0x20041b522050041a,0x72a028041a520008,0x346171000035d9f1],p64 [0x20480fc9001010,0x24ea00101024ca00,0x104850e980100424,0x6a00102824ea2028,0x4244a0008485149,0x2004254a205004,0x246aa02804244a00,0x8f425e90008f425,0x69008834077100b0,0x3407710338040d72],p64 [0x10388ef9000838,0x8f598010041c5a00,0x10281cda2050041c,0x5a0008389b590020,0x381f598010381e79,0x115c1ef9000020,0x77900000807f900,0x4c077900005807,0x7900001807f90002,0x8c7f5a0000480fe9],p64 [0x173ea00000c,0x81f900080c817900,0x4e56a00a8301f,0x390001bc9d790009,0x1f7900001c19b9,0x201c1999002004,0x191aa02804181a00,0x330199a0002e419,0xaa0009c8192a0000,0xff90010101cda],p64 [0x101018ba001010,0x189a0010a018b980,0x1004183a00102818,0xba00400c19790098,0xc1939202804181a,0x8a01959002004,0x195a205004183a50,0x80c195900500c19,0x7900a80c19390000,0x199da0000a0b1d9],p64 [0xd0f79002004,0x325a00201c1f5900,0x10101e7a0010101e,0x5a00083c3b790010,0x281e7a0008f41f79,0x244037a0002cc,0x1f7900003d097900,0x9c3b790003941f,0x7900001c19f90020,0x1c19d900001c19d9],p64 [0x1028067a005014,0x65a000110037a00,0xc3b7900101406,0x5a000110077a0010,0x407790028040759,0x280779000054,0x779000044077900,0x818617200300c61,0x7200081807790000,0xf407f90008f40779],p64 [0x283afa000008,0x9afa004008067a00,0xc3bf90028043a,0x5a001004505a0000,0x40f5a001010025b,0x50043a7a005004,0x505a0010049a7a00,0x28049a5a00080c3b,0x79202804065a0008,0xc5159000010075a],p64 [0x100fd9000008,0xefa0010100eda00,0x80eda0000103a,0xfa0000103ada0010,0x48e7a0040043a7a]]
def p10u3d5 := pageBank extraWords 8 48 40 #[p64 [0x2008389a59000004,0xf592020381e5900,0x10075900400806,0x790010480ee92020,0x480ec92008485049,0x8480f49202004,0x244aa00848504900,0x10340ef12020340e,0xd10010340ed10008,0x340f512020041a52],p64 [0x2201807320008f4,0x617120201c1e5900,0x503c3a7900009d09,0x5900101c18b92020,0x1c189900101c1899,0x2008a0181900081c,0x1959202004181a00,0x200c195900081c19,0x1900039c19990000,0x80ef92008388e59],p64 [0x10100ed900001c,0x3af900201c3ad900,0x400c3a790010040e,0x5a0020043a5a5008,0xc3a5920080c5059,0x1010065a00500c,0x3a7900280c3a5900,0xdc97920280406,0x5900102806790050,0x1406590220040d32]]
def p10u3d6 := pageBank extraWords 7 7 38 #[p64 [0x81c3a59008030e96,0x60081c1819004010,0x3964010100659802,0x1203926008340e51]]
def p11u2d0 := pageBank extraWords 13 1 9 #[0x1fa]
def p11u2d1 := pageBank extraWords 12 30 17 #[p64 [0x2afd,0x2afe897f42dfa37f,0xd17fe82ff4b9fa06,0xfd087e863f4a9fa1,0xafd1c7e827f58dfa],p64 [0x177f411fa68f,0xd017e817f45bfa29,0xfd32fe883f4b7fa1,0x3fd00fe806f4fdfa]]
def p11u2d2 := pageBank extraWords 11 231 27 #[p64 [0xe7d40804f,0xe80409fd01413fa1,0x4827d42004fc8260,0x9fd00413fa00826f,0x42a04fa8b809f504,0x13f200053f41804,0xfa804c6fd001effa],p64 [0x2a86bf4250d7,0xe82c1afd068a5fa0,0x14bf47c0d7e8007,0xcfd001abfa040e3f,0x4021c7e82638fd00,0x4dfa0009af4161c,0x7e87006fd04071fa],p64 [0x8063f4082a7,0xe80454fd04ca9fa0,0x10ff40021de82c5,0x4fd001ddfa0406bf,0x4020d7e8521afd00,0x221fa0986bf4010d,0x7e8021abd0a835fa],p64 [0x8006f47e087,0xe800c9fd42821fa1,0x7843f410037c8200,0x6dd02031fa01063f,0x40019fe84018fd04,0xc31fa00087f4160c,0x7e81618f50600dfa],p64 [0x81bf401035,0xe8fc06fd1540dfa1,0x281bf499037e85e0,0x6fd3fc0dfa0020bf,0x41002fe85a10fd0a,0x421fa00417f4004f,0xfe82610fd04003fa],p64 [0x1502fd40b12f,0xe800c4fd020b9fa0,0x37bf400837e800e,0xffd1740dfa0401bf,0x402036e80a06fd0b,0x40dfa1481bf42003,0x7c800a1fd04c0dfa],p64 [0x40bff40217f,0xe85e05ed00037fa0,0x6ef41317fe82c2,0xffd00075ea003c3f,0x40805fe8040bdd01,0x417fa1482fd4003f,0xfe8020bfd004177a],p64 [0x105bf42d0b7,0xe82c31fd00063fa0,0xb0dbd4001b7a82c0,0x1fd058037a040dff,0x4051bfe8006cfd00,0x46ffa008def4004e,0x7e86e25fd0019bfa],p64 [0x10abf400307,0xe8022abd00119fa0,0xf3f2022afe8008,0xdfd0017bfa2a806f,0x40212fe8005ffd00,0x44b7a1d897f4001d,0xfe800c5fd00149fa],p64 [0x2806f40500d,0x6802cabd028037a1,0x4806f40132de8400,0x1bd0058f7a0a806f,0x40110de8a601bd00,0x4a57a08806f40101,0xde400dafd008fdfa],p64 [0x5007f400057,0xe80265fd08003fa2,0xd806f41300fe8260,0x1bd05403fa00057f,0x40029fe82201fd00,0x23fa0080ff20001,0xfe4d001bd008037a],p64 [0x187f4132ed,0xe80413fd0b427fa0,0x98aff40015fe8264,0xaf500095ea0022bf,0x45d00de81001fd02,0x37a34007f40200,0xfe80a01fd01403da],p64 [0x72f40078f,0xe8102dfd0085bfa1,0x6817b400197e8009,0xbfd000d5fa0042ff,0x400337e840057d02,0xb7fa00207f40040,0xbe8b605fd000b3f9],p64 [0x117bf4002f7,0xe8c202fd0083dfa0,0x7bf46e017e800f,0x2fd008bbfa0400bf,0x408013e80405fd00,0x80afa0015bf42c02,0xfe8002cfd00039fa],p64 [0x8697e81004fd02,0x9da00013f40002,0x76800bffd0013dfa]]
def p11u2d3 := pageBank extraWords 10 504 35 #[p64 [0x1000826e4000,0x80a7e8000414dd00,0x1429fa0014853d4,0x10a7e8000214b,0xd000002ff9080c02,0x7d4041804fa80066,0x9f51006013e2130,0xc027d4002104fa84,0x3009f10006029ea],p64 [0x500826b4140,0x104de8a40209b510,0x413721500826f4,0x22104da8440209b,0x9008240779003002,0x7d4022a04da80012,0x3cf48417013ea006,0xf027d4200504fc8a,0x42009f10800413f2],p64 [0x2027b4001,0xe04fe82004097d01,0x1412fa0019027d4,0x400504bc8005609f,0xd04004137a020082,0x7f4000a04fe88002,0x9f909804137a000,0xa827f4001104fc80,0x1203fc81004137a],p64 [0x4009af400d,0x8135e8002226bd00,0x23fa001c0dbd4,0x16135e8004c06f,0xd000980d7a000809,0xaf400081cfa80004,0x39f50004c73ea000,0xb0e7d40039037a80,0x2039f50001013fa],p64 [0x283f4000,0x6a7e8000051fc80,0x63fa003e006f4,0xd500de80000cef,0xd000e009da08010e,0x1f40000807e80010,0x26bd000084dfa000,0x203f40013135e80,0xd8fd000084d7a],p64 [0x2191af2000,0x817e8002c43bd00,0x1035da0000227f4,0x10020d3e800641ae,0xd0012835ea000d00,0xff222010d5c80062,0x1bd008680779000,0x3dbf4001a1e7e40,0x6c1af500068a3f9],p64 [0x80c01bf4041,0x8036e8006606fd00,0xcc21fa000033ff4,0x54027682004547,0xd0000207fa000410,0xef40000517e80026,0x43bd000012ffa000,0x11bf200a221de80,0x12e43bd00344877a],p64 [0x100081be4200,0x1035c84002069d00,0x1031da0801061f4,0x819be800cc18e,0xd0000843fa000007,0xff400000fbe80000,0x8bfd000005df9080,0x5863d4040b0c6a80,0x660bf50002c43ea],p64 [0x3f7f4000,0x1dfe800208af900,0x27c037a000025bf4,0x1001fe4010401b,0xd08014035a290800,0x6f4009600de84002,0x3bc80005937a008,0x4842f400107a7a80,0x3610bd0004075ea],p64 [0x4681bf4aa0,0x1035e8044a06bd00,0xec0dba007d01bf5,0x3201035e8003606f,0xd0006c0d7a001d01,0xbd4008e037e8011c,0x6bd003cc0dea000,0x3fbf4008202be80,0x3810bd0004065fa],p64 [0x110081be4001,0x1037c8011e06fd00,0x81807f9000300ff2,0x401034e8140206a,0xd050040d7a290081,0xaf44001035c85402,0x6bd298040d7a010,0x314af42201035ca3,0xc0206bd008180779],p64 [0x201bf4000,0x4037682004065d01,0x140cba000e01bf4,0x1c035e8006406f,0xd100140cf2000428,0x5f4002b037e82002,0x6bd010040dba000,0x501bf44001037c84,0xc0206bd000540dfa],p64 [0x580ff2040,0x105ce814020bad05,0x4177a290082ed4,0x7f00de8041621b,0x50082c0779021502,0xf54022a05da80016,0x3cf48102c4bba002,0xf82ff40001625e80,0xb804ed00001c1f9],p64 [0x986ef4000,0x83fe8002c1bbd00,0x2075ea00010ebd4,0x131d7a8002c3af,0x50001017fa000202,0xfb4100205ae8080a,0xb5d000c817ea003,0xf815f4100105de80,0x8020bdd0002817fa],p64 [0x8010bdf4042,0xf02b6800ac2fed00,0x20377a0000117f4,0x20dfe8003605e,0xd000012bfa000008,0xff200450dde80004,0x1bbd0006c0b5a000,0xa86ef400950dde80,0x3623bc800002bfa],p64 [0x20dfb4000,0xf7e800106c7d00,0x1b00afa000a8df74,0x3701fe4140237a,0xd001b0037a15008d,0xe74002b00de8046e,0x3bc8000057fa004,0xe006f400cd00de80,0xd7fd000bc09da],p64 [0x433f4001,0x60e5e8002c01bd00,0x863fa000044bf4,0x847e8006236f,0x5000086dea00168d,0xbd4001601fe40148,0x1bd01058037a160,0x8dad400011b5a85,0x80203bc800580779],p64 [0x3d7f4000,0x21e7e400023cbc80,0xc7f90001237f4,0x45500de80002bdb,0xd00000effa000117,0xdf4040112de800be,0x1bd000ec037a000,0x3e7f4000262fe80,0x78fd00000f1da],p64 [0x10198af22a0,0x101de4002a03bc80,0x80d6579010189eb2,0x2101de4440203b,0xc80044077901018c,0x2f2000086fe80004,0xda7d0000085fa020,0x8aaf4006000de80,0x5403bc80005197a],p64 [0x50006f400d,0x400de8000251bc81,0x44037a0036806f4,0x220500d68440235b,0x5000046b6a680080,0xef2040101de41402,0x3bc8280407590a0,0x80ef2000a01de40,0x4ca03bc900040779],p64 [0x1502806b4001,0x5655e8540249b500,0x4936a0000af2f4,0x40110de8140221a,0xd0007c037a000f80,0x4f4000145de80002,0x2ebc8114c037a530,0x2806b400015d5e80,0x80252bd02804a55a],p64 [0x2006b4000,0x15f5e8081401bd01,0x28027a0a02806b4,0x1405009e8280a012,0xd000c8035a003500,0x6f4009000de800cc,0x1ad10014025a050,0xb1eb400015a5e40,0x6801bd01054037a],p64 [0x80ef2000,0x3597e4000630fc80,0x250037a020f006b4,0x1e00de8003c01a,0xd1a008037a020280,0x4f4002c00de8080a,0x1ad01014025a2c0,0x2806b4080500d682,0x80801ad00010037a],p64 [0x20080ff20a0,0x101f64001403fc89,0x8040779000a80ff2,0x1101fe4001003f,0xc800200779003400,0xff2000201fe4000a,0x3fc8019407f9001,0xff20003317e40,0x2603fc8004c0779],p64 [0x2e856f4000,0x1a7e8000415fd00,0x540bda000a806f4,0x1524fa8000049f,0x50000179fa000114,0xff400005d7e80004,0x11fd00000dbfa000,0x8806f400111afa80,0x35f5040040779],p64 [0x102bf4000,0x2053e80014057d00,0x28037a004d806f4,0x6a00fe8000090f,0xd0019803da5b0280,0x6b400012cde400c2,0x1bd0104c037a130,0x92ad40001255a80,0x28abd0004c037a],p64 [0x801006f4100,0x200be82004013d01,0x1402fa002b006f4,0x2c00fe8080a016,0xd00020037a000200,0x7b4040a00be8280a,0x16d00028397a000,0x5013b40000027e80,0x4ed000017dfa],p64 [0x143b2000,0x25fe800004bed00,0x21dfa0009872f4,0x215fe8000113f,0xd0000203fa001592,0xbd4100400d680002,0xbfbd00278037a000,0x253f4c20200de80,0x3c01ed000d005fa],p64 [0x2bf4002,0xd0276800101cbd00,0xb43dda0001073f4,0x20e5e820042d7,0xd000700b5a021681,0x5b400007dfe80001,0xffd0016c09da000,0x4205f400082cfe40,0xa59fc80000a1f9],p64 [0x417af4100,0x2023e82004046d00,0x808fa0001011b4,0x10022f1e820dc027,0xd370080ada000115,0x9f4000202be80000,0x9dfd0000135fa000,0x93f2009d0e5e80,0x1341cbd000704979],p64 [0x35813b4000,0x420f6801a004ed00,0x1113da0011013b4,0x403f640000fcf,0xd0000955f900002a,0xbf2000225fe80004,0x4bed000087dfa000,0x10faf400023b7a80,0x404fd0000809da],p64 [0x401,0xff200d2027682008,0x7ec80000d7fa000,0x8bf4000403fe40,0x7fc80011f1da]]
def p11u2d4 := pageBank extraWords 9 425 42 #[p64 [0x20b,0xee40000142ff9000,0x290bfa40000042f,0xf90000010bde4002,0x6013ca20041804b,0xa80040cc12ea0000,0x1f04fa800007c12e,0xa000009177a40198,0x4013e20010180a7a,0x800106029aa00003,0x30a7a80000602fe9],p64 [0x40020901,0xdc400001029fa000,0x40a76800400828,0xba0004050a2e8000,0xc829ea0010010a5,0xe800100429ba0000,0xa0a7e800005007f,0x90004010a4e80028,0x4295a0014010a5e,0x8014804296a00021,0x401de40000202ff9],p64 [0x14020901,0xd640050240779800,0x20901dc400a82407,0x7900420901da4008,0x824077100004204f,0xa8030004136a0054,0x901da4000824796,0x900000931fa402e0,0x1013ca00203204f8,0x800802407f1400a0,0x104d4a9080041362],p64 [0x40a04,0xbe80040240779000,0x40901fe401002407,0xf100260901de4202,0x804125a00080104d,0x68205004127a0064,0x104d2a002804125,0x214022104d2800f8,0x4136a003e01049a,0x80008245d69440a0,0x104d482008240779],p64 [0x3803,0xf640000099cfa000,0x438023680040084c,0x7a000002403e8000,0x98095a000480131,0xe800001073ca0010,0x21cba80000240ff,0x900084104f280110,0x1013d200080903f6,0x400101012fa00040,0x404b68801004127a],p64 [0x40b10,0xea800002c5de9200,0x418032e80040cc0c,0xfa00000267be8000,0x208d79000013235,0xe400010c095a0000,0xa2235e400025c8d7,0x90000d1235e40000,0x588d79000000447e,0x4008868077100003,0x101de40001f00779],p64 [0x611,0xfe400d8184779000,0x658fe404701963,0x7900009f01de4041,0x14025a00203200d,0x6800025807790020,0x601fc5000818077,0x100001803f640010,0x1030da000002177e,0x400202c31ca20040,0xb0c2a80040cc16ea],p64 [0x640103,0x56a0028040c52000,0x20628de42088040d,0x32440a0103548200,0x818073914020601d,0x6400501807798002,0x601dc400a818077,0x9040c0313d651008,0x18077100220601dc,0x40478180779040c0,0x3185c404c8180779],p64 [0x612,0x7e400e0184979000,0xa1023688010040c,0x3a00040a032e8001,0x440db200220601f,0xc400401807790004,0x601ee401001807f,0x100260601de40008,0x180779000c03187c,0x42028040c1a00080,0x1035682050040c3a],p64 [0x20b17,0x5a420082c0739140,0x20b01d6400502c07,0x7900162101da4200,0x8a8172a00540b01d,0xa400102c79a90002,0xb1e5a400002cc7e,0x900045f05ae80000,0x180ff90044040374,0x80020180fd900040,0x4032e80010100c9a],p64 [0x80b20,0xf2801101017da000,0x80b03f6400101016,0xba00040405a68801,0x4163a00040a05a,0xe800402c07790004,0xb01ee4202804161,0xa00080105d682050,0x4163a00640105d2,0x803f814025a08020,0xb10ca850082c434a],p64 [0x511,0xf6400006c095a008,0xa020d9e802286c0a,0x5a00041b02968000,0x1e8375a00004511d,0xe400106c47790036,0x511d64000054477,0x900009511de40000,0x4c477900001611de,0x400001075ca00100,0x21d3a800002c0ff9],p64 [0x4011b,0x5a80002900779000,0x41601de400b0d807,0x6900003601da4000,0x1b008da002a3701c,0xe40000ac07790000,0x9c01de40000bc0fd,0x90000026bbe80010,0xbc08da0010020d9e,0x800011404fa00000,0x811de400000847f9],p64 [0x23013,0xd640000440779000,0x2d7e400010803,0x5a00042a01de4000,0x180077900008c01d,0xe400100479790000,0x231fe4000000e1f,0x90000023bbe80001,0xdc035a00045f009e,0x8000058497900001,0x601de40001e0035a],p64 [0x8020313,0xd6400500c4f59000,0x2035456400a80c4f,0x5900042101de4002,0x884075900001f01d,0xe400007c06790000,0x8b01de4001044077,0x900006d01de40088,0x14075900223501da,0x40000d4076900220,0x313d640220040779],p64 [0x140501,0x9640350040779000,0x9001de403300407,0x59000001245e6002,0x8040659080203311,0xe450080cc4590126,0x101de4000028077,0x900003401de40010,0x540779002a0501d6,0x400a924076900004,0x901da40000540779],p64 [0x80a0101,0x9e40160040779080,0xa0101d6420280406,0x59b00a0101d64002,0x14075900080101d,0x642050040679280a,0x101964005010075,0x900000401de40000,0x10075900040a01de,0x4001028067900140,0x501d640050140679],p64 [0x40117,0x5e40028045d5908a,0x60500968202804a4,0x5a0004a0009e8001,0x4a379000a0128d,0x64008878035a0822,0x500968036814025,0xa0004011ada80028,0x46b4a00009401de,0x420f0040759003c0,0x101d6401a0080779],p64 [0x8140400,0x968001010027a000,0x4040096820501402,0x5a00142c009e8a16,0x14025a000a015a5,0x64000004a1590000,0x4b00d6800a878035,0xa0068050096820a8,0x14025a000a0124d2,0x8202804425a003e0,0x50096800f908025a],p64 [0x4401,0xfe400112c035a006,0x81e00d6b40101402,0x5a00040500968202,0x14025a00580400d,0x680028040f590014,0x5009680050040f5,0x900000103de40020,0x40f5900000103d6,0x4001010035a08141,0xe00968005078025a],p64 [0x40501,0xbe40001580779000,0x2c01fe400026c07,0x7900006a01fe4000,0x91f9000403313,0xe400002007790000,0x9301fe4000184077,0x900041301de40099,0x28076900004a01da,0x40010040779000a0,0x101d6400004c0779],p64 [0xa16,0x3e8000010035a000,0x40a009e8002804b3,0x590000021afa8801,0x40679080a0101b,0x6400102806f90014,0x501b6400001007d,0x900100401d640002,0x78077900c20201de,0x4004008077900100,0x201be40040080679],p64 [0x1312,0x5e40040040f59200,0x4040096800115802,0x7a00000103f64004,0x8027a00040400b,0x6800002849790000,0x1c025680000280fd,0x900000003fe40000,0x100fd900040a0e1e,0x800102808da00000,0x2023e800000808da],p64 [0x212,0x7e40010704979000,0x2053e80010b408,0xda0010020e1e8000,0x1f4395a003805125,0x640010700a5a0000,0x75fe400020408d,0xa0000042cf640000,0x1cdf90000052876,0x4000020a1d900005,0x577640001415b59],p64 [0x680202,0x3680011ac08da000,0x40420b6800134008,0xda00040444b68001,0x8808da00040403b,0x64001178085a00dc,0x2023680040087c7,0xa0010023b3a80010,0xf80a5a00009d125e,0x4000268497900002,0xd03f640000204979],p64 [0x6b03,0xf640001040fd9000,0x2203f64000001d3,0xf900000254f64000,0x153d900000227f,0xe40228087c7a0004,0x3e27de40000080ff,0x900040403f640001,0x78095a00100203be,0x48010100ed900040,0x403be40000080ef9],p64 [0x44408da0000,0x476f64000010ebc,0xa00001f023680001,0xe409da0000043276,0x400001111d900000,0x43a72806c8100f59]]
def p11u2d5 := pageBank extraWords 8 224 51 #[p64 [0x80105d7,0x2000004050bae400,0x6417f4800004,0x42f79000002008,0x5f720000000a0bfe,0x400000802179c800,0x28042f5900000a,0x85ef2000052010,0xbda40000601207e4,0x80080106028aa000,0x819851d4000010,0x180bfa4000008301,0x7d48000000cc2fe9],p64 [0x2202053a,0x40000081403f6400,0x808145d000001,0x10289a001002008,0x50740000040a0a2e,0x80000202803bc800,0x105007b9000405,0x85034000008010,0xa56800102802141d,0x2008500739000,0xa010a00eb2000014,0x1401de4000000081,0x7fc8000000102fd9],p64 [0x3e05008249,0x4007c84010492800,0x2804122ea4840500,0x8240659000004048,0xeb200081409019e,0x40000041248b8c00,0x5008240651000a21,0x480e9200003e090,0x1da400007c120334,0x8011028240751000,0x496bd2000084,0x104d28000180120,0x3b48000000500ff9],p64 [0x21c01db,0x20000002603d6400,0x84c042d000000,0xe40fc9000002020,0xe59400003e0404b2,0x80000101264e4800,0x208240fc9000022,0x481fa2000004090,0x3be4001088080969,0x2020240ed9001,0x20480cf2000000,0x9247c4000004120,0x7ac800202004125a],p64 [0x82205008182,0x4101402060186400,0x100c03ac800205,0x180639000001031,0x22e3001402060194,0x40010440c0398801,0x1028180751002206,0x189ea2011002060,0x1cc40008186027a8,0x8000010600ed9000,0xb0c01f92000808,0xb0c228000008162,0xed48000000108d59],p64 [0x80a010580c3,0x20000080b01d6400,0x102816031c800205,0x8840729000a0b108,0xe920008540b01ca,0x4001004163c94800,0x102cc7a9000022,0x301fa2000004060,0x3ae4001088080649,0x2020180e99001,0x20300c72000088,0x601ec40000040c0,0x7ac8002020040c1a],p64 [0x2020e99,0x400003e0405b2800,0x1e4080bc5000002,0x2cc9c900000b208,0x1f920000440b03f6,0x400000816075c800,0x20202c828a000422,0x202d340008080b0,0x3a6400400816031c,0x80000082c0f59000,0x4040082c34101402,0xb10828001004162,0xe9480050082c5d49],p64 [0x9c2b,0x2000004770096800,0xf003ac800001,0xd80769000002178,0x1db200001002119e,0x40000003607ac800,0x106c085a000002,0x3d06cb40000001b5,0x65640000000823ac,0x8000228084679000,0x450288cb2000836,0x511964000000f42,0x3ac8000000e80fc9],p64 [0x52480e9,0x2000814031396400,0x100406a82c800000,0x100759000405108,0xcb200003e050196,0x400007c84032c800,0x88780759000411,0x280cb20000da050,0x19640000086a03b4,0x8000028d40749000,0x440089eb2000000,0x12d564000000840,0x3ac800000008e0f9],p64 [0x40a0f00cb,0x20000141e0196400,0x102808032c800001,0x100679000002020,0xcb2000814050196,0x400002858033c800,0xa160140659000005,0x920b2024c0a010,0x196400000814033c,0x8000050140659000,0x2580eb200002a,0x1e01d640000d00a0,0x32c80020a8140659],p64 [0x40a0081cb,0x200000401039e400,0x101002072c800001,0x40e5900001f009,0x68b200080a011716,0x400101402512c800,0x2028046a4a000002,0x2580eb20000681e0,0x1d6401a0080a032c,0x8002028040659000,0x4040280cb2000058,0x401d64001010020,0x32c8000010100759],p64 [0x2092b,0x20000001c03d6400,0x814243c800001,0x70085a000002050,0x1db20000000203be,0x400000808076c800,0x40f59000002,0x200db2002004040,0x1964000008ac033c,0x8000040080679000,0x202004b400080a,0x1039640000b0020,0x7ac8000010040f59],p64 [0x6e0101db,0x20000043e0216800,0x20044f3c800001,0x10ecca0000026d8,0xf8b400087c052796,0x40000085a076c800,0x40084879000000,0xe29ab20000007d1,0x2564000008fa1c2d,0x20e0144859000,0x38fb2000000,0xae56d64004008020,0x72c8000010040ed9],p64 [0x3a81f9,0x20000001f03b6400,0xf207ec800000,0x1d00fc9000045011,0x3cf20000040461b2,0x8000008087565000,0x20c08da000002,0x2191b2000004044,0x4364000008087465,0x1a0080ed9000,0x4d90201cb2000004,0x6b03b64000008820,0x76c8000010880ed9]]
def p11u2d6 := pageBank extraWords 7 73 47 #[p64 [0x4040085035,0x140214018640001,0x2803ac802050500,0x639000000b81ff00,0x44040bf4400010,0x2e07ec000010102e,0xb9000020205d3202,0x4010b8e4000081,0x4175c802028042e1,0x9000040085eb2008,0x14010b8e40400830,0x1754800040cc2ee9],p64 [0x1f0481d92,0x8440903b440100,0x412072c81f00824b,0x449004040480cb20,0x140209241440f814,0x12032481f2102406,0x49000010496a9200,0x840901d24000882,0x807e8800010500eb,0x9004220205124008,0x81403a640400828,0x31c800008500f59],p64 [0x4040599112,0x8164103a240108,0x816074c8020082c0,0xe1980a01058b8120,0x8080b018660282c,0x420304802110180e,0x91004010301c3200,0x8080601864028040,0xc4828c1102818061,0x1088010309e22008,0x161803a24000084c,0x72c800010e40ec9],p64 [0x20e298b2,0x47d121640000,0x808242c800010700,0xe59000020081cb20,0x4040196401014,0x6a032480001004e0,0x59000020d81cb200,0x41b56164000080,0x8232c800011e8465,0x9000021d01d92000,0x3e0b03b24001e416,0x7c480041810168a],p64 [0x130c0e,0xc9000023a81d9200,0x8303b6400008e,0x80764800010f80e5,0x9000020213cb2000,0x47603b24000087c,0xdf2c8000136c9e59]]
def p11u2d7 := pageBank extraWords 6 10 38 #[p64 [0x1060b03a2611050,0xe91802140386602,0x5006190441703f4,0x105c0eb8844040,0xba460205c0e98002,0x1703d62020042e19]]
def p11u2d8 := pageBank extraWords 5 2 38 #[p64 [0x844,0x1703a420085c0e18]]
namespace Cp10u3d6
def R := chunk book p10u3d6 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d6 i n := chunkSafe noNext ok
theorem c0 : R 0 7 (p64 [0x2,0x5040108440282504,0x210000281108210,0x8860280084600007,0x8021184201e00844,0x78021100001e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u3d6
namespace Cp10u3d5
def R := chunk book p10u3d5 p10u3d6 7 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe Cp10u3d6.safe ok
theorem c0 : R 0 8 (p64 [0x840,0x18ac210884248421,0x846210421184245,0x8c2208860af00002,0x1286245c40188d30,0x14e22941b8005000,0xa0008ac000000002,0x1000001040008060,0x4d8002108400800,0x8441080400840,0xdc20084010801008,0x240042208020100,0x201001180b000000,0x420000000080b02,0xc000102100040180,0x140210022b084221,0x921084211884108,0x4420916308823082,0xbc0000848a892f10,0x2206c45390a506e]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x40,0x1004a10822584021,0x70641080715842,0x1108490842108c42,0x84221048b022220,0x8c20b40104401284,0x1084411044110840,0x141b842014561084,0x4212421084231082,0x108842480f044441,0x1841722058401080,0x5108021184205500,0x421080300000108,0x82008021081b8401,0x802100601004800,0x8441000200840110,0x230425084a310926,0x842608c4f104211,0x844120c2208c20aa]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x108a,0x2128651b98372442,0x18c6248c40448621,0xb84a1280bd0c60c3,0x108048884360400,0x1014000021104411,0x8c42048884210884,0x5d48049085222e64,0xbc45283c00842144,0x421b0200080a0000,0x21082208c6210244,0x1600000001001488,0xb584000000,0x30000a00400aa020,0x80f1000,0x81000000080,0x823002a800108,0x4201c00000423084,0x84206e0108025,0x841084021007050]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x4210c08999d3,0x32a61a4211a4cbe9,0x4b07d210442088b,0xe800010021200168,0x4420882212841104,0x2310807908230884,0x200a12200109c210,0x802504021b042088,0x4069000000000015,0xac00000002056b00,0x1040010421202,0xa842210822100910,0x8441088421844300,0x1e08221044110804,0x888224882118c220,0x88611884096101e2,0x1084221080781e21,0x846101e41084611,0xf11084908c20c8]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x2118422,0x16421491c90d330,0x3622941e0002100b,0x210802504021b042,0x88406e108407884,0xc11082b58421089e,0x20ad61088420a822,0x9466082f8c22042,0x6a32a0200d420021,0x1088030800fa0109,0x4411240008461000,0x2100a22480011002,0x100140015842508,0x4210042014421184,0x46037000a0000051,0x1407800000002100,0x1040008420050,0x84089029203643c,0xc83484212917d073]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x40108021,0xe0100480084610,0x400104020023084,0x344210844250020,0x1042210861101e08,0x4034441124411094,0x2084020846308823,0x8840960008402c8,0x4200941008400016,0x80211800201a4024,0x91c9003300222941,0xe0460000222ea403,0x48059143322a2294,0x1e04425082100442,0x164370420088611,0x842b104611884c10,0x2d04405804070441,0x884a10422184610,0xac411844200e40aa]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40))))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk book p10u3d4 p10u3d5 48 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem c0 : R 0 8 (p64 [0x40000,0x400001,0x9671366232c4c08,0x97911f243dc32084,0x21084318c4348830,0x9084c12843386b21,0x98440d64250c6f10,0xd220c23190ce21a4,0x471b943328e339c2,0x8a00300027840000,0x50082184000040,0x108001088095532,0x1b64328da36c9c5f,0xca2080000204000,0xa000021000000004,0x1000210002110105,0x9c6d44e001c06d81,0xf381943fc004000e,0x80425,0x9c4d9898112f221b,0x447c90f70be00180,0xa0200000000820,0x108001088084,0xa634a270786036c0,0xf9c33e1d64213042,0x10c3198869118421,0x8458c66c10d224e,0xa3990da21a0440e6,0x43686b2120359b03,0x99a439e8dad0a508,0x4210ac2108842484,0xa108501584220d62,0x230481ac42108c42,0x484a108841ac9218,0x4c22304e3304e13b]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x1044200821006b11,0x18021000010c0208,0x421088621b821288,0x42088222c862103e,0x8442100420842008,0x6b21382110c43604,0x2700842104437804,0x3008b2116420758a,0xc210809158521088,0x42484a1084c80062,0xb084411182458561,0x4842310921284c13,0x9c13092184c2230,0x4e3704e163130421,0xe2b0a421108490,0x9421099000c56108,0x822304860f22b0bc,0x2118849094260984,0xe13861118271b827,0xacd8a5b5ac02dac,0x840c32b5ad655b96,0x296d652061929dc6,0xd2c0c3000000000,0x1000000000200040,0x12ce232c4c089791,0x1223e487b866810,0x2080000020,0x400000a010430,0x80021101259e465c,0x98101c0591f3e3dc,0x4240040000000200,0x42a7c4b3898112,0xf221b447c90f70aa]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x3408,0x14000042000000,0x82000800008020,0x208f99e8bc00f824,0xba3e603287f80080,0x180010000000d00,0x84ca89a912d226b4,0x49280f911ee17c00,0x3800710000000001,0x400000210004010,0x1047c6945e005c33,0x3d1f3067c3ac0000,0x0,0x1a00104580000000,0x14e003800,0x450021108b0fa001,0x4050000001005010,0x23000000008b0148,0xa180002808a00001,0xbc1a0208b00a52a0,0x29ea0fe24e0002c0,0xd030000000310160,0xd60000001ac0220,0x6b0580358d65682,0xc01ac6b30d63e800,0x1ac061ac7d00d60,0x10e6232102f80b03,0x40002c0000002081,0x600d601ac1600d63,0x595a0b006b1ac835,0xe000000001080000,0x8358c2000842120,0x53c4210842108421,0xcc89e906d213a45e,0x48369167c906d0aa]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x4c1084098ac2908,0x4421242508426400,0xf158423088c12183,0xc8ac290846212429,0x98261869130c223,0x4e230dc15e00000,0xd00000000020,0x80132a24944b48,0x9ad102a03e447b86,0x6810000000208000,0x1a0000800000a01,0x430800401012656,0x492c96904cbf51f3,0x23dc424421098810,0xb462124388842948,0x1110846110481098,0x2608c4f1242108c2,0x2410611046108980,0x800000034000084,0xd4899512d22c8449,0x280f911ee1540020,0x80000000200,0x84ca89a9124a2,0x5a44d680f911ee19,0x3800410400000,0x500821840003400,0x1080020080952726,0xd64088eeb5a9c590,0xca20929022c6016c,0x9103cf70812058c6,0x4869f725080fb0c4,0x8791a61c60d2c0e1]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x4290042110,0x4000852108421124,0x8420580220046,0x1004480040100370,0x561304c80322b0ac,0x261302d118308840,0xb8ac210884248421,0x846210421104490,0xc23188823084b002,0xb084c00ac2108c41,0x124012802102e210,0x561124000840000,0x4400842308021080,0x400898ac260842b0,0x8422109210a02b09,0x9634c4c30fa21ac8,0xc18442108c424842,0x1104490c23188823,0x84c416068000580,0x4102c01ac03,0x582c01ac6b2b4162,0xd78000000004200,0x20d6308002118,0x6b009d80c6010823,0x1006300003500402,0x466184411884118,0x44588d431bc63124,0x61383d4080000400,0x210100000,0x4000082302478c8a,0x99266c3c6499f24d,0xe615842102a2b0a,0x4211084909421099,0x3c56108c223048,0xb0ac290846212429,0x982618691309218,0x4c22304e230dc168]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x442,0x880210211104490,0x8022128411084108,0x8420c24208822108,0x1187090810910421,0xc63708462084212,0x86310dc230843189,0x21849240e64310dc,0x240c436090370d8c,0x3a26c2148421080,0x2118002042482c90,0x59323264265e447b,0x8550056108421080,0x2008001384622ee4,0x2fc9139177235a65,0xe447b86408521084,0x210842108c01388b,0xb901f22ee489c8d6,0x997911ee17c4203e,0x442084220c636098,0x231042109431886e,0x1184218c4670a524,0x903990c437090312,0x83e9206e1b180745,0x3c8406c882708431,0x8dc230dc212c41a4,0x84a18dc230c42208,0x38987130d6490c26,0xe48881cc86c12062,0x1b0481886e1b1806,0x45f0804100420362,0x2089220844208841,0x1094208821108418,0x48411044210170e6]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x2000b01,0x402c29100,0x8404e0b000000100,0xb20a5100080200a0,0x2852028000201630,0xa05a8014808154,0x5800b0000000430,0x8800000400000010,0x200c0185ab404,0xe820d08ba91323c6,0x5104000004086100,0x210000008,0x100600c2e8a20,0x94106845d4898d2c,0xf87a82c000000000,0x4308816000000080,0x210004018c3,0xb5630a2a809508b,0x8d289c89d1130000,0x2c000840b0000,0x4000000100002,0xc2018c631853918,0x51542228bac6b20e,0x3288e82c000000b,0x2100000080005,0x8001000020c20a50,0x614e5088a1e74226,0x3590721944245610,0x84118ac290844212,0x42508426401d1584,0x22088c122c2b0a42,0x118849094260984e,0x98490c231888c13,0x8dc1385a04010040,0x10048008c2000020,0x8045dc80d917721,0x7e46b4cbc88f70d2]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x408c0001000028,0x40c6318014,0x500c1ed83ac0836,0xcec1b4971dc4384,0x6308c42104630842,0x35046212981086b3,0xc4200c42088b35,0x82318c6f10cc0fa,0x3184631084118c03,0x10803506920846a0,0x894c10435916622c,0x82318c6c10d00f00,0x8000000584400,0x2c620006000,0xe300c090f7220e4,0x33c0bb90da3f8ee1,0xfe2b0a4290842108,0x8424842184561490,0x4f88611304359a5e,0x24a42b084211a422,0x4b857884231082a0,0x8822194a15910861,0x108421088a248421,0x8422486120c2210,0x84230c2220c22108,0xc4208d4208dc1844,0x38c6018843100630,0x8823108235069200,0xd4012982006b2008,0xb208c4598c6240c4,0x807f82c005808000,0x2016148804202,0x7058000000805ac2,0x10040140408611,0x8452020000201630,0xa05a8014808163]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x441,0x39c0bc8461086330,0xdcf1b83e95e49110,0x45130445093328c3,0xe9104218c6248d82,0x486321886e119425,0x69a0d26e1b82f80,0x1082b10844800000,0x40300401004021,0x83d902d2052433c,0xc368690816102c20,0x421082b1084423,0x8e45648bb90d722d,0x2660447b86400843,0x5c44230c43704430,0xde2010404100a202,0x8020142058442052,0x43704410886110d8,0x10ac411046118c42,0x608490b400480114,0x420522110c221086,0xc085601086b908c2,0x1084360400101400,0x430de411046310,0x82440b0140500000,0xa00880402c052,0x9f0200e0280a719,0x5200000149857994,0x31000a0046,0x5284ec0800008000,0x10800038000080,0x41000211812,0x1ee465c883617f21,0xdfc3687f80000200,0x1404284490c20,0x16320000,0x428049200000,0xc4000d432008113]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x8421,0x842105621084220,0x8821088471c86591,0x77206a45a4cc088f,0x70d7148421084621,0x2430882b10844110,0x421108415044908d,0xe371c7e19619863c,0x5a46960647b88e90,0x84272c4250ca3706,0xf37244e702f21086,0x2189231084310d85,0x194418c8621b84a1,0x2834d0c640960056,0x1082b10842108442,0x5fe471c90590d722,0xd2660447b85a0816,0x1004000842108521,0x8421108e3915921,0x9645dc8b4998111e,0xe1a4012004410814,0x88443088421b0215,0x80421ae2210d8100,0x405000010841104,0x631082080b0100b0,0x800880402,0xc04209f0200e0200,0x8519120000010c23,0x880000006000140,0x808131109021188,0x8248611082b10884,0x2084221082a08921,0x1bc6e193c0bcd75a,0xf8da8d236c865118]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x104001043d888f1,0x26a251445d8bc325,0x8e15e00000800000,0x201611000400000,0x100b08800000218,0x5464010000100b08,0x80502c601b804091,0x842408421088415,0xac21084211082b58,0x42108c30a8371084,0x421061158c22484a,0x3704811315ac210c,0x22184421089e20ad,0x61086110c2213044,0x22056b0842110615,0x6e2b08442106115,0x8c22484a37048154,0x21084210c6320923,0x10842609424cc490,0xc2661084318d8258,0xdc20c643208c3129,0x8a28d4330c812c10,0x840d44420886c08,0x2102d110422084,0x410082028020142,0x58821108421b821,0x5882208c231884e1,0x92154200840cc44,0x20886c08002102d1,0x1044910420208051,0x140100a102c4108,0xc437042b10441184,0x63109c212429e218,0x442b086118431108,0x42210830f8c11584,0x815842108c218483,0x8ac218448130562,0x3888108c220c22b1,0x84909461a448181]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x1085210842110c,0x4184481084214982,0x21848908421515c2,0x485610e2220e6418,0x456a084a91071a60,0x4d84210842310827,0x844210561088420,0x983988823087b6ac,0x6f2a46f2a46f47c7,0xf59e0328899081d9,0x6127084318dc230,0xd82106120d24250c,0x6e118621304c187d,0x30fa6c78c1260732,0x1b04818941f49031,0xdc36300c8be0840,0x1084011842208449,0x842221a432c80d9,0xbb224a632c47b86,0x4084211884908421,0x30461a4841084421,0x242a088220b886f0,0xcb0ecbfe24a34997,0x23dc424002138221,0x3921b8210044250,0x8210086e08822484,0x43084221b0215882,0x2088231884810921,0x2200ac2108421004,0x2908423088c20724,0x2ec8659227224a63,0x2c47b86698c03108,0x231006208c431082,0x35069200d42006b2,0x53020588022c4622,0xcc6318c481892113]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0xa,0xc2e0990064561584,0xc2609a2306110845,0x1320218842610846,0x982108462104211,0x446709918c44118,0x42942b0b8210b821,0x8842404280ac21c,0x6c6989861f483592,0x308a02108c42405,0x1088220e23795a3,0x1888230853c00058,0x1a0600000006202c,0x1ac000000358044,0xd60b006b1acad0,0x58c358fa00006b01,0x86b1f40358043998,0x6b00d62da4208441,0x400008039908e30,0xf6620cc7d990b22c,0xb5307a41b430cc62,0x10c1f80d41cc0031,0x9947be8f3d10b22d,0x25a2166274c36861,0x98c0310823100620,0x8c4208d41a406a10,0x35900811a04588c,0x4598c4e98c49185a,0xff018c021046200,0xc600006a0094c081,0x630882310c4208c2,0x22c46a18c6378c62,0x30c4908498c03108,0x231006208c431082,0x3506901a8400d64a,0x6040b11623116631,0x8c1e98c481892113]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x2b084a1084,0x200842788423088c,0x209a42ec86b92272,0x24a61b447b86b800,0xa000005114308000,0x210000010400,0x842030a9610787e,0x5d99b86d833e1f40,0x1080000800111c21,0xe62208239907b21,0x1e44d48a290bb22c,0x7724ea1b82b58421,0x846112c4210844f1,0x56b084218442608,0x8415ac210846187c,0x418456184b110884,0x20c22b5044909461,0xf44816d000004086,0x110000b000a00840,0x218440008460,0xc2258c2b58c345a,0x16b50da238ca2260,0x2104000886600c21,0xcc860fc4430e667b,0xcc249935317645a4,0xa69d484e87308501,0x5610b821188224,0x80270842108e0108,0x4511240008461004,0x4900440080400820,0x84238ac264043108,0x84c1243793227084,0x2b0b8211884909c2,0xb0a100644221092c,0x102270a0281304c0,0xe622405a3605a177]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x421544011800,0x108420107b238e45,0xdc826919532ce23d,0xc2f800500000288a,0xc000000002100000,0x104000842030a964,0x1387e5c05b9e1833,0xe1ea203800008023,0x842100041ec8ac9,0x1f217646a4cd988,0xf70b910842108c42,0x9c21084420b5010,0x884122d411046168,0x937446f2a46f2a46,0xf47c7f94e0cf88e8,0x420a622104d21b,0x8210044250821008,0x6e104480886110d8,0x10ac411046118c42,0x6084908c00425104,0x4900021184000842,0x7889200044008040,0x105321ae414483b9,0x86d0eb2105120c24,0xe61f9210c61f4dc1,0xfcaf230d89106120,0xd24250c6e1186213,0x4c187d30fa61f48,0xc184a51cc86c1206,0x2507d2428436300e,0x9b83662109e2b084,0x2210921084211884,0x108442124308c622,0x8c2c1521490784c,0xf0928fa36c06511d]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x21000,0x2148401084211800,0x108041ec81c91c72,0x2ee4654cb388f70c,0xd000000080200002,0x308420107b217645,0x6485f91a9336623d,0xc2f840b0802109e2,0x10042308442ec82c,0x90d726464494c368,0x8f70be11082c8002,0x20c2437042008841,0x8443088421b0215,0x8942084021082158,0x82208c231884e109,0x212c10842130461a,0x4824584215442210,0x485084421048a088,0x231bdc3278758a62,0x5f2931a6a990ca24,0xe212842311449304,0x2130461a48410844,0x21048a088230b875,0xf02f1468be022348,0xcb219444c4215c56,0x1084421242108423,0x108210884122c318,0x88230b05485a13e1,0x33c01e3e80701944,0x600001042a882b10,0xae213c406900106e]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x4c10842f8ac29084,0x421242508426401d,0x158422088c12183c,0x8ac2f08462124250,0x98261384e0c62230,0x4e3704e15e000421,0x85700000108c210,0x210882e90bb206,0xa42fc80a980911ee,0x1ae2008401085700,0x8024004230802000,0x820100416c81d903,0x32026601c35c1600,0x84000000010,0x1605800500420008,0x10861594612fc61,0xc505fa80517cf71,0xe10855108421080,0x2300021104410088,0x691c722ee41748ca,0x996711ee1ae21085,0x510844110521084c,0x1186920916108842,0xa82208c6e21bc71,0xc5b5978ca8d2b3c8,0xf711d10040118421,0x80020f64bfc8109,0xbb23526a7c47b85,0x2800210aa2008c00,0x441ec8e3920b20,0xb24654cb388f70af]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk book p10u3d3 p10u3d4 136 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem c0 : R 0 8 (p64 [0x4,0x21204c1404211089,0x90424098210844ec,0x89920216848246a1,0x6891889011231108,0x89112409191f3da4,0x74e191f00647c8b9,0x1f23a544d491f22a,0x38a0000004000a02,0x800108000680803b,0x44f4080004444000,0x140500041000213,0x80e0384c11112020,0x7b604948e9c38117,0x800181a9c1151a50,0x200e000080000000,0x840401c0d0100501,0xc000000010400084,0x888888081ed83,0x7723a70e045e0476,0x6a7045458884278,0x84218c6211134888,0x21084a18844488d0,0x8621a4445086240d,0x2268d437a8af13d2,0x327b48c9c323245c,0x9791d2d26a48c915,0x2324746b04200842,0x108027004e108423,0x882000407084444,0x10842246220844,0x3da424a44ce45fe4,0x452423a5f4d4908a,0x8af8902222211111,0x1111084421042d09,0x2d0986509021084,0x6210889113088230,0x882211f3791df933,0xf97ff88b91d23a5b,0x4d4f88a8c8000000,0x5014000840003,0x4003808000400014,0x50200010400084e,0x380813044448082,0x3b81ad23e70e080e,0xe2e06a704546140,0x200a0018000002,0x1014040000222000,0x400380a06808270,0x44440e0000422220,0x422008fa3b24a6,0xb48fa6723f0748fa,0x32a26a48f9151ba]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x528,0x9c81004024053894,0x8140701426088881,0x4a000003c0a70000,0x50840001c0400020,0x10400080403,0x185b10bb09291d38,0x6c22ec353c22a388,0x401c00010002800,0x840d0100728a78,0x1c4c01c000140000,0x8200040000422020,0x7b604949bbb78117,0x811d81a9c1151710,0x380040240001c000,0x420288d9390200e,0xd00046c0a0004003,0x80a011b71410289c,0x1111038000104000,0x804070f693724a4d,0xc8e93723a4dc8b93,0x7353c22a3c621084,0x2408888844210421,0x9c4449c8902808c,0x2211122221204444,0x42310844442709c6,0x709c44c442222230,0xde3dbe24be387e01,0xb822e5b4d4f88a8e,0x7010827a04014060,0x140413c222204200,0x8400b000001c0010,0x8000000a01044440,0x100001088092679,0x263911d911723a47,0x649d7c4546750801,0x6a7005522452488a,0x90a6291e222ad009,0x52244475a8430a29,0x2c0c8e9c32924548,0xe91d2929d4ca9151,0x4e0200c03b402408,0x280e1404c000038,0x1da00a003b400384,0x2000000008200040,0x422020c2e085c,0x8e9c38117811d81a,0x9c11518c0200c000,0xc00340000420680,0x8011b514f0389813,0x1a0035a00082000,0x400004220307b49b,0x91d26e4749b91726,0xe4749b9a9c115194]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x800000,0x540a0280a0280010,0x80003b40240803b4,0x4f408000400280a0,0x2812000820380e13,0xe0380e1304c202,0x85e04948e9c3811,0x7801b81a9c1151d2,0x4129421004d4a522,0x44450870094290c4,0x2a4a47888b9cc679,0xc4c50b93124a474e,0x181902e4c4d49752,0x2a28e0000000280a,0x20001080002104f,0x4005010000800028,0xa02000208001000,0xa020521111201898,0xd8935870e080d8e2,0xd89d7845463c0841,0x3d00108001005409,0x8000100084000000,0x820000044000080,0x1402088880020,0x10124c7242f22f72,0x4628a501c8d4f8d3,0x8c98000039000138,0x200008400b000080,0x40001c05000e01,0x520004000042201,0x8d658935847490a0,0x361156275e115167,0x2000001000280a0,0x4202000d010076,0x89e8100008000280,0xa011b00082000400,0x380e1304c20207b6,0x4949b9c38117811,0xd81a9c1151a40200,0xe03b4024080280e1,0x400e000088100028,0x840000000104,0x80000844041a7,0xc10b91d387022f02,0x3b0353822a2ee002,0x700080000a002,0x4001040000088000,0x2000000f0000000,0x400000200042126,0x712631125111d122,0x9111d11a92115181]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x108,0x4210800088421284,0x1940238c4210820,0x9190065008e308,0x84449d804231ed33,0xe5311d3229311d2f,0xa6a4c474c4545e48,0x4f13c4210c632888,0x310889084250c6f1,0x88d086511062508,0x6513462021a12fa2,0x8d42111222464f69,0x1923a4651491d23a,0x5a4d491923a4648a,0x8e38902222210888,0x8842210821684816,0x84c328482111f084,0x2118842222222611,0x461104461bc4afc,0x457c9ffc45f0c94b,0x6927f1151932109e,0x210863188444d222,0x842128634884468,0x4310d22228431206,0x9135421bd45789e9,0x889112324ac8ca7,0xf23245c9796b2d24,0x9c8c91d232454718,0x4200842108027004,0xe108423088200040,0x7084444001104210,0x891888227644ae42,0x4a429a4266422e40,0x3e5f493908e8b789,0x222221111111110,0x84421042d0902d09,0x8650904223e10842,0x31084444444c2208,0xc2208c47c5e257e2,0x9be267e22e0758c9,0x6d24fe23a3540000,0x140500021000,0xd000e0200010000,0x5014080004100026,0x80e020521388982,0x56606b48f97981b,0x981ab8127c11d185,0x802800600000,0x840501000008880,0x1000e0281a0209,0xe1280e0000414800,0x10891808f92b24a6,0xb48f93f23e4fc8f9,0x172a249c8f91d1b4]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x1084813050,0x1084421042409821,0x846212021684834,0x3452c48242061120,0x23089014090311f4,0x765b49991f22a47c,0x8b91f04a5b49391f,0x22a36621090260a0,0x2108844c821204c1,0x84227644c808442,0xd09048d42d121024,0x62240448c4480a04,0x8cab888f92b27e4c,0xc8f94d23e45c8fa0,0x52a249c8f91d1d93,0x18c4bcc651896d09,0x1d0909b1423e6c50,0x8c9b063194625a5f,0x491d08e9b1425e60,0x3b4232631e4ecd42,0x426243423e624342,0x5e51cc693b26a625,0xf424251cad988f93,0x504b423e4d4c2988,0xf92f40a4eca89890,0xd09793b243425e4e,0xca8d09792f007425,0xe484b1d09792f22b,0x425e47cad9b48000,0x4008880000000210,0x140401c0011b0000,0x2101c050140513c2,0x4000001044440010,0x80f1ed26e4949b9,0x2526e4749bbb926e,0x6a7c4546a4000000,0x8001405000210000,0xd01007689e810000,0x80e0000a04800208,0x13040701c2609c,0x40411dc092951387,0x22f022f0353822a,0x3320401c00010000,0x108080381a020,0xed14b0208e80000,0x410002100021,0x11120208ee0454b6,0xbb5811780238345c,0x1151810000002000,0x5014000840003404,0x1da27a040002038,0x280a000820004,0xc101c07098271130,0x40acc09293f26702,0x2f0357024f823a33,0xe0401c0001000000,0x108080381a0200a,0x388e80000000041,0x2100021308982,0x4ae04949f933811,0x782058127c11d171]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x80380002000,0x210100703404,0x11de27a070000000,0x410004001002008,0x82cb81272da71e0,0xb660aaf4d1604545,0xb000000000000000,0xa001c4ec0,0x2ae00,0x280075004276239e,0x25b6238e23f6224e,0x35200525f48a8b7,0x800a028000000802,0x8081180000008b50,0xc00014045000011f,0x281a2760a029ea1,0x2f61cf61c761fb24,0xe755c6a5c09cb491,0x51835294a272ed39,0x44f5c4e544f584b5,0x4a05209d4e538f5a,0x8949695388db9453,0xcaab89c93d28e4bc,0x8d91b23668d44f4a,0x391b614929251dc5,0x1cca9473223ae040,0x1000010000000110,0xa0201a038de0380,0x8b188001800,0x1130180e91cf912,0x7935791fb81d5512,0x72da45459c421084,0x814842250821084e,0x8139120501113111,0x8260902908448e84,0x6084e13889b1c504,0x4e231844c446088c,0x2278477824a54499,0xe08ae08b98f24f82,0x2a3c221084240888,0x884421042109c444,0x9c8902808c221111,0x1111204444423108,0x44442709c6709c42,0x22c22622304623e2,0xf12bf125f133f14d,0xc1172da49fc47478,0xcca312d318ca3508,0x9d206e5306e508c9,0xb86518969897994a,0x2464d4c4b69028e5,0x6ccc26a08e9826a6,0x14cc25a81684b586,0x317d227423a6e509,0x6980fd08c98b4923,0x35206853068508cb,0x9198f34284b491c,0x284b491969a11925,0xa03684b6051684b4,0x96915a119c153332]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x200a000,0x1500003b44e408,0x6800720044c0040,0x140000ab80899230,0x380e226ee1290380,0x80113011303a0b2e,0xaaca89c7812782d,0x9d12731e45477808,0x41710200a0380a02,0x9e1111021004201,0x9800005a00084000,0x5008222200100,0x1004048bfc92cc,0x932c8fd9272d6a4e,0xb222a33a84033538,0x15a904f644454853,0x948f11156817a912,0x223ad635ed14939e,0x5fd7294906249cf1,0x9414ea5248a8a701,0x701da05e040340,0x7130070000b40ed0,0x2b001da000501000,0x41000400004,0x101050b048a5fce,0x3c0fdc0eae8d4c08,0xa8c6010070000700,0xe00002103404034,0x711d82ba0701000,0x3900010400100001,0x4040e7c0bf9672,0xff03f7055ba3524d,0xc8a8be0000401c0d,0x440200e00,0x11f01880d010,0x6d789e8340d00c00,0x21048c0606890acb,0x2da71c90927242b6,0x490aab23649cb691,0x51ab000080200000,0x1080802008001,0xc0000800380a0280,0x8270080001601040,0x1004048e7c8eac8,0xbfc8bfb0b7a8d493,0x722a2fe000000400,0xa02800108000680,0x803b44f408020040,0x501400104005,0x8800380e2700e202,0x73e0aaca89c782d,0x98233d1a98115199]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x39c0028820000,0x8403300008000800,0x1c05000e0105200,0x80000422018d0d8,0x5ad89949096f6039,0x7275611516794a52,0x72c613127ac9131,0xe7b84c4a4ca50262,0x52418c9922332e13,0x19129630a4b24467,0xdc29322530812d86,0xae93d25b0e13161,0x392325d584e47080,0x8000004000a02800,0x1080800340401da2,0x7a0400040000a028,0xa00082000800380,0xe2700e202073e0ab,0x4b39c781fb8309d1,0xa9811519e0200e03,0xb40bc080680e2600,0xe0001b8100028000,0x840000000104001,0x10040416dc1e,0x497f38f03f703aba,0x353022a2ee002000,0x700080000a001400,0x10400001b8000020,0x350000000080,0x200080117f12,0x5912db126511fb11,0x2701a91115181029,0x44e4080200a029c4,0xa40a0280a2700a02,0x9400001a814e0000,0x2608000380800080,0x20800200806,0x285624561d52fe71,0xd87edc6a584546f8,0x803800020005000,0x1081a0201a0388e,0xc15d038000280001,0x400100001004040,0xe7c0bf96768f03f7,0x55ba353022a2e20,0x5000802800028000,0x8405289c8100538,0x70100010007014,0x50144570a481404,0x208002008061,0xcf62ad617f2ce5fd,0x87edc6a49b9151b9]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0xb01000000000884,0x4408058000000001,0x1b028dc248000214,0x2248046c06a18d26,0x7323c7222f25824d,0x4f1a88bf08a8bc0a,0x42b0982719429084,0x2108442124210842,0x2088244821884621,0x5411044170d0f0a,0xcf0b5e0d0f0b792d,0x406c22e2c4842101,0xd4a52252414f438,0x9ca1482428523087,0x239228ea746ce4a9,0x9e32b6684a99a12a,0x678dd1afd13d1085,0x6148421088420852,0x158421088220a426,0xac2118841504411,0x85c42bc2d7c22e4b,0xd60f0b7919406c22,0xa2a604000007a050,0x1405014000840001,0xda05e0401da27a04,0x4001405014050,0x4101c071380701,0xc0713807101039f0,0x3aa5fce3c119c020,0xe8d4c08a8e92094a,0x108076a529122228,0x43817a148f214a52,0x3c445cee3b8a2627,0x3c989d52fe71c1f9,0x6f2726a498915147,0x1c0501000,0x840001082e20028,0x800080001405010,0x10400100050102,0x90888900c39ec2d6,0xc5ca484b7b184b93,0xab08a8ca810827a0,0x21000201e83b000,0x400108000000104,0x1b8000200000,0x2804111100080202,0x4966491647564865,0x2ea5d51a991a7193]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x1,0x584c1484c1084c10,0x844211825099635e,0x2930988ac260a029,0x58d7889a8984c089,0xa898c1404c311913,0x8ce13112985cc4c,0x130423108c128422,0x88ce15313889888,0xc1388c1388998585,0x8136012e05859066,0x398262c283035ec0,0x9302b6c2aa586056,0xd854f0615811f057,0x4ccc184dd8117859,0xca4b0b9c21886098,0x97131f0c15381452,0x5a53605147d016b1,0x61002d600000012c,0xb02d60000000840,0x1016058005,0x42000801088896,0xf2228548896f2228,0x9d0975480c8b9a71,0x8e15a45544210846,0x2788c222210ac265,0x8421104210844110,0x5a61391304623242,0x889888220b0d870,0x45db096bc361c423,0x25a80e045c678000,0x5808000000004202,0x160200000004020,0x160200a020501480,0x28021000400852,0x42b2377234323424,0xd4b7a9dc93722a30,0xa0b02c0b02c05010,0x2222254821801605,0xac00000212984e41,0x600000002c002802,0x12800208822226ac,0x8891722278c889ab,0x41e352fd81151ad4,0x129429010d489210,0x4f50a51395224444,0xc0a90a4490e47088,0x919513122a4c48b9,0x8b3c6684e09313c6,0x5d57e8ac80000280,0x100402c237000,0x2016000085,0x8dc000046c16a12,0x3a5044469e618363,0x3961bb61c126a78d,0xcbf5ccb497915193]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x80280070,0x21300a00000020,0x1000a028002000,0xa028002080010a80,0x6159616f613f813f,0x61b9616fc2031600,0x8028000000010,0x80a0200003800008,0x5380e020000008,0x200042a018565849,0x584548f979611761,0x27e11515c2209826,0x8f8532111425122,0x98312f211b36145,0x3c92c13136244205,0x1211127084318dc2,0x30d826084449c212,0x863708c31098260c,0x4b498363c5c49824,0x6436090310d8240c,0x4370d8c04d244011,0x426044222427084,0xa1886e088c21b022,0x3004205121044222,0x4208813c8623e201,0x843ea2020043008,0x408921109420882,0x2084421088889020,0x8822088221244204,0xb21015985844c913,0x11484c1318280984,0xc098467098894c28,0x22b0982104f1304c,0x10884e118250ac26,0xa02958aa8a02613,0x260842118846094,0x211044670c589c44,0xc44609c4609c43e4,0x4130421088938421,0x8c6e1186c109823e,0x7d48445094498419,0x3262851c84d4d851,0x4f24b04c4d891088,0x90b3909431b8461b,0x4c130426e626e42,0xce6c78b893048c86,0xc1206218b3920621,0xb86c602493301002,0x36000088808d8000,0x9a81862010026,0xa026a4d4d082c84a,0x2026a4d4c2810026,0xaa29e051352e6626,0xa4bc160135000000,0x3804d44401350135,0x13501353135f171,0x13500004d404d44,0x4013501353135013,0x511373137c0472c7,0x5282a18c4a1a860,0x52943ea203814226,0x30144a628071a84,0x645431286a18be88,0x5430a44a628461a8,0x4bcbe92844e85f69,0x4a5286e5090a1b14,0x362942334a0451f4]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x1484c1084210884,0x2484290982640ae8,0xa44e098210846210,0x4211104122d41104,0x61612be08b969383,0x874b85b24b48bc08,0xa8c0810040140528,0x948140413c222200,0x2008401405000210,0x1000210000800028,0xa013c2000403024,0x6ae4456445646ae0,0x45e48cfc454664c6,0x300c4208c6311335,0xc4a704665086f00,0xc41123000862ae40,0x204661004ec44150,0xacd0fad169d0b797,0xd3f74453460a622a,0x3126311931a94a1b,0xd4e1a54232631889,0xd0de950c44cd4312,0xfa70d0379444cc44,0xca391365089d294e,0x51850cac9433827d,0x4dd98f3f650d1494,0x360a4648a8ed1084,0x27884e18c6211134,0x8882109ef508621a,0x444109ca18844504,0x8c8621a4477894d0,0x9425f45119336465,0xa99192f24bc8b969,0x4664651491965a38,0xc4913c4210863188,0x6f10902728c248dc,0x23084a18de918942,0x18842228a12f21a8,0x631192b24648b919,0x5824b4b59693f646,0x48bf88a8cd084240,0x8888842111121082,0x1284810844448898,0x44109c2519c25084,0x444c421114504411,0x88f8bc66fc457c45,0x7cb07845cb6a33f1,0x1519f02808029407,0x144f01400000050,0x1080002008000,0x4000000208001028,0x614d6159616b813,0x361176127c11d160]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0xa426,0x842b08422109210,0x98c2922618968984,0xe0982b0842310821,0x884122c44c44110,0x582b3834259cd0e1,0xd5e0fd92d22f022a,0x3242608561784210,0x8842304291212622,0xb0990108441104a2,0x4250444858524483,0x289e211115842310,0x82650441104464ac,0x9673ea59cd096734,0x259cfd91922e4dc8,0xa8fd1084212c4f1a,0x8621884211982624,0xb11321b848486270,0x9627891d0c55c862,0x113e30a49106812c,0x44ca390c44cc6e12,0xd4ae4b4d09513824,0xb48b98f5b24b48be,0x8a8fe0982e09829,0x188c93c4970988a4,0x2948420ae2110849,0xa42109823119210,0x421108245a822088,0x2e1a1e117e1a13ea,0x5af87ec8c9179115,0x1a71485c1304c260,0x9c23384c44c1082b,0x8990109842118260,0x8421188410844209,0x5229e44c44110580,0xab8552684e0e16be,0xfd92d22f022a34e,0x290b8210a0210884,0x212110890b0a4898,0x625a4e138260a101,0x8c420a021108223,0x6484a09131104411,0x2d2b259cd0967342,0x59cfa9673f64b48b,0x93722a3b0421244e,0x108631886c109227,0x84a18c4bc862531,0x2ba491b8465086f,0x1212339425e4350c,0x6c12f4ae5a4e092f,0x22e4bcd09695b24b,0xc8b91f22a3802108,0x42b0a42110849084,0x213204c456108848,0x44412184a4561784,0x2310821305a2689c,0x122c44c441184ec1,0x59c1a12a2707045f,0xb649691781151c5]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0xb02c000002128,0x5816000002581,0x6058160000010940,0xb02c040102548002,0x8822225648896f2,0x226ad06ad05bd480,0xe045467c42608421,0x610080240840108,0x2105b0080240042,0x3080200042008040,0xbe444e40a2444e44,0xba64522720000000,0x2044444e00000b00,0x12c0b02c00580,0x5004270000009cc,0x82208889ab222,0x5ac889ab4117416f,0x520324245460c085,0x1290000070140010,0x5200100720007280,0x100000200a00040,0xe01382000402,0x260814d817709e5a,0xe061e045e049f047,0x46405210842b0a42,0x1108490852109902,0x622b084411048612,0x9158448442310825,0x98223642364e091,0x6226220882c159c1,0xf52ce6af06af07ec,0x9691781151d61484,0xc1304c2604c23384,0xc44c1082d8ac2108,0x8424842108462104,0x2110824588988822,0xb01770bb4d09c1c,0x16fc1fb25a45e045,0x4648429084c00ac2,0x1784231044908421,0x5b1080210591084,0x2108822004800846,0x100040008684845c,0x87d4868485bc87ec,0xc8a4445464052913,0x1158561784c1208a,0x278922222b0a5210,0x84164429108490a4,0x21084411048914f1,0x8c420a8220882e1,0x6fe2a9e2d7342707,0x87ec8c91761151ca]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x5ac5841605a,0xc4c4160581602016,0x11111480005ac000,0x16840b02c0000,0x200000008400100,0x631115024452d911,0x38a8382838e4b4e1,0xc0a68e0800000000,0xb02c002046028000,0x2c0b00161000002,0x16020020008dd83,0x382c001230530055,0x24061e961c571c12,0xa271dc9fdce6c979,0x151ab318c6310403,0x18899a86a1854222,0x358402466a1a861,0x508880c827640005,0x43d348bb45a74266,0x5f4e3d17f98a6989,0x98b8988c98c6a528,0x6a1bd42226411335,0xd4350889ac44cd4,0x350d42226411328e,0x622644e9c2276a2a,0x450cf49433824cd4,0xb98f38e50d7f9192,0x9a464998e6014000,0x581600102300,0x402c0050000010,0xb0008a00046ec19,0x41600089913a2a4c,0x3d2e382e52e63ce3,0xb93fb8e191922a31,0xd6b5ad6b25142888,0xcac196d6b3ac486d,0x6b11bb62ceb70c0d,0x8a19432e27a4b89c,0x53827049e9c328a4,0xcca4915159148421,0x611585210884248,0x4a1084c813115842,0x2088c12184a45617,0x842310921284c111,0xb211b27048b11311,0x18271182760ace02,0x99ab38382df84664,0xb48bc08a8fc91082,0x10817c84449c210c,0x63708c2310421304,0x7c2e9088908621b0,0x4960989188211127,0x84a18dc230d8230,0x98260c4b498363c5,0xc490c15d24643609,0x360903609036090,0x36384c4d8c063247]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x2c04000000002202,0xc82c20b010000008,0x4004005816022c60,0xc163157058000200,0x20008d809180c044,0x8f4c8e2a899a8e09,0x3538ea2665448a8e,0x35ac1aed64209491,0x12e32b5836dac841,0x1195ac8411143adc,0xb11951716924f4bc,0x9337324f57293938,0x64fc8a8aa02d60da,0xb02c0b010040888,0x8100b58358016b00,0x1600044444000002,0x800010060,0x1115024452da0e0a,0x99a0e3a8e193f22,0xa33c0b0100400000,0x1101605808b1,0x83058c51c1600008,0x80000108100046,0xc140180891e95133,0x51c1513326a71d44,0xccb691518d000160,0x2c0b000000840b0,0x2c0b58aa82c00010,0x10000002c2002c0,0xb01004088882c001,0x601113d2444e2a,0xe0a099a0e3a8e19,0x5122a3560b02c0b0,0x10816058,0x16b183058851c160,0x100000200200,0x40180444f49117,0x8283828266838ea7,0x6a5b48a8bf02d62c,0x20b02d60d20b02c0,0xb0100b08888a40b5,0x8000000000888881,0x6000000084000002,0x4018c4454091,0x14b6444e2a0e0a0e,0x3919387229a38400,0x280a0085622,0x2002000000002200,0x20590215888,0x931000402084020a,0x491e471545e54b95,0xc70d04fc8893f17d]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x739,0x8c6384b48c92d27b,0xc2f64b43af318c70,0xa1919e1312e24b4b,0x8973e11f23e4bc8f,0x92f30bc3064b4d19,0x1f31e47c9693dc15,0x325b825e614a1945,0x25a47c9693d27a40,0x4441304210889084,0x318dc230d8230882,0x60847c8445064c84,0xd498312f21353609,0x798524906bc84448,0x44484a188c2226c1,0x18421886c78fe920,0x48c86c1206c1206c,0x50969b0481b1c262,0x6c60a992b1946232,0x6311931a94a1a9c3,0x7a8464de328c464c,0x1ccca227a3119a14,0x333a98286614d271,0x7331889d28464d23,0x7a542326f17d350d,0x4c1a14232623e44c,0xb49a9c2270a11922,0x65a6846684668467,0x84c68467054ca241,0x6002c0b02c0b0000,0x8888816b06d058,0x16b1550580000040,0x581602016111105,0x8160580802044440,0x80008030088a5b22,0x2715070501c5071d,0x470c9f9151eab155,0xb5ad6b210444b8ca,0xc1b6d6b22c446d6b,0x2104450eb72c4654,0x5c52d97138a1bdde,0x93d38e4e4e193f22,0xa2a6240842108422,0x12442222b0888884,0x210884b10888ac21,0x844110888ac2118,0x442222b528422225,0x78f4f8e2c8e0c8e3,0x943387c27e4449f8,0xd702d60da0b02c0b,0x100b088882c0b00,0x1600000008888800,0x4000000100002,0xc0222f8488a5b4,0x1c1413341c751c32,0x7e45462416b16105,0x816b155058160580,0x802044440805ac00,0x5ac0002c00088888,0x1605800000400000,0x10000200c0222a0,0x488a5b2227150705,0x71d470c9f9151d6]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0xa5139020080280a7,0x13d0280e0284c028,0x1c0538000084,0x1004000200000,0x1040008140308bb,0x95b0d6c099b0fab,0x93e08e8d1908421,0x86a194451892210,0x9e2113219c44188a,0x21091d0de228c491,0x1321984719842265,0x1dc1fc8e226425a4,0xac9692525e4cc969,0x172a25fc9691525a,0x4547848421084108,0x8421284310468008,0xe210801004024643,0x10466088c2762019,0x2b9839989998d098,0x3e97d2fe64ce422a,0x2d242789e2108631,0x886910889084250c,0x6f11042228a10c43,0x4088a10c434090a1,0x2f21a54511925646,0x4999193421ed8c96,0x92fe46533f88a8d5,0x1084f1084318ca22,0xc422242109431bc,0xa328844684348883,0x1284340883121425,0xea0f245508464959,0x192664648b92f2d6,0x5a4bf91922a4648e,0x8e021084294a4251,0x9790870794290465,0xa529094496e1ce2,0x8ee232a2624ac989,0x252924cc8b917262,0x474d29271532209c,0x2111273861c84210,0xc63709695f248844,0x4844785c49c21086,0x21b920ea49125c21,0x1121112608446850,0xcd2373c5c492e149,0x210c436092370848,0x48990dc230dc2328,0x4668464dca119373,0x84c4dce14927c211,0x1237d27084410bd9,0x863188f90909b84,0x2424222422244111,0x29e42cf20ee42ce4,0x223438a691b9e346,0x426e444d79086218,0x8f909098b392d346,0x49109a90b398b698,0x9a988f96d30a426e,0x82aa4920be90c59c,0x8484c59c84de81ce,0x84bcc4fc84dcc59c,0x8f9253708f98b340]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x441,0xc39044908444821,0xc84318dc2121311f,0x2121220882111419,0x3216750852167222,0x84ccca371c68c84d,0xd06bc84310c59cb6,0x9a3311f212121372,0x167316d3137311f2,0xda61484dc889af2f,0xa431672137316721,0x21a13f2137a07ba1,0x2f31672ce4fcc47f,0x862cc6c000580800,0x4205816020,0x4400160581,0x60580a0208822200,0x4000041190091,0x2b91bb913351a12c,0xe5fd44749b91519a,0x2108821192108431,0x8dc2121360848488,0x228859c84218d261,0x8b3e0d8213722088,0x2167222850cca371,0xc57c84dd06bc8431,0xc59c8484d824089,0x90dc213731672429,0xc26b4233423262ce,0x59c929b1c2924de0,0x4209e81004010043,0x8418100501026010,0x420000200000042,0xe00002000000,0x10400080604892c8,0x95c8bdc899b0fac8,0x93f88e8cf18c6318,0x80010c62266a1814,0x400d6a18002466a1,0xc55c14400d6a189,0xd80c000287a68716,0x8b4e84ccbe9c7a11,0xda133311517f3119,0x318d4a50dea20d6a,0x1bc44cd435106b50,0xc44cd4312fa20d6a,0x1889988994722762,0x2644e84668aa2945,0xcf49433824cd4b9,0x8f38e50c8e943266,0x4648a8f282c04010,0x4405816,0x5808058163208c8,0x180000006000,0x97829432008912b9,0x13352c153ed2d2d5,0xd49ffc4546040000,0x2c00000810952000,0xb0000012c00581,0x60000012ac000002,0x12984f4002088622,0x2564889ad4179408,0x14127511d61b9186]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x2,0x1404015802408521,0x8442088c0090210,0x4212e2108446000,0x108400004030040,0x100842247212b217,0xb21a1217f311d179,0x581605800b00000,0x420581605ac60c,0x1602816258888000,0x80000002020002,0xc022282488a0b4,0x1a14093434753b72,0x6e45464808002c04,0x100000001081641,0x6105808020000008,0x80201605808b1830,0x580a020882220000,0x440000208c09209,0x9077913351a12ce5,0xfd44749b9151ce21,0x112095220861c844,0x484218c6e10909b0,0x4242441113264416,0x712642ce42224448,0x4dc859cc5b484dcc,0x47fc6c16d30a4611,0x135e4411042ce445,0x999946e38af909b,0xa0d7908621b9e360,0x902fa43167213731,0x67242846484de81f,0x684b4c59cb393f36,0x38524c6852b15515,0x85612056158ca220,0x9222229484888421,0x1621108490a42110,0x4410844210541124,0x2378dc2f3c413c34,0x261cddf13291923b,0x222a3622b0a52122,0x2111910884f125c2,0x92240ac290ac2409,0x82b188c9102108d1,0x884248481088424,0x48a0892128de37b,0x866f823c44a1be17,0xf2324746fc02b004,0x8108468842210448,0x48008422c42232,0x2108448000000040,0x3004010040210891,0xc84ac8684821c85f,0xcc4745b016020080,0x100000001081605,0x808b1830580a0208,0x8222000004400000,0x8802000208c092,0x9913351a150852c,0xe5fd44749b915196]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x2b0842908,0x4211084909021585,0x108441124240842,0x11882458422088c1,0x22822484a230dee1,0x2be17be133c1a1e1,0x27232476449464c0,0x2c0b02c000002,0x102d62aa00581600,0x1000000048102,0xc0b0100408888ac0,0x10063111412444e,0x2a0d5a0bca17292d,0x386c22a3422b48b0,0x885213e274421104,0x490a429584210846,0x2124444426442110,0x4410844110541124,0x2378dc413c4efc2f,0x689d13f10c919463,0x234e35021084cb08,0x462208c222294848,0x8842908441104211,0x444084221082911,0x311182370d82f383,0x5a47cd5e04de1329,0x2d23ac22a3104211,0x4e704d909822242,0x18c484dcf1b84b4a,0xf924441104e70479,0x84310dc248dc248,0x88261053c9822285,0xcca3709695f2490,0x55484310c47d46c2,0x84092444c86e1186,0xe119423246508cd0,0x8c9b9c2926e70989,0x4702c005800b02c0,0x2102c0b02d62,0xaa0b000000816000,0x1111002c0b0100,0x4088882c00100601,0x11502444e2a0d5a0,0x99a0e3a8e193722a,0x36c015802b084234,0x4211042240024004,0x2132210890000000,0x806008020080421,0x203909590d0904a9,0xbf988e8a9081610,0x2c20580205840400,0x8421084c8852,0x108425c421084220,0x8821088420844218,0x72209237d21a1218,0x72265311d111518b]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x852b085,0x2108422105210846,0x1084211884908422,0x89215044110dc37,0xbc0ebc26782d7c2d,0x646526c94c8a418c,0x63529437a8834a86,0x31889d286f514695,0xc48cd43429c35a8,0x464c44cc44dc44d9,0x42274a429ca70a19,0xbd286714a3a0531e,0x754a1b9f2868148c,0x9251d705816b1550,0x5816028081111148,0x16b02c0b00000088,0x88800b02c0028021,0x4800000001088022,0x22a488915435341e,0x3416b535f911519c,0x14002800001004,0x2c23000a0000850,0x8c000000402ca2c2,0x8d82c2227400,0x888d38c336e2f2e3,0x764d4eab9afb9a99,0x1922a3260b010000,0x80000011008058,0x16058dc058004000,0x4284400000011b0,0xa8604a0fa88aaa2,0xfa8f19353aaa22be,0x22a2d82b0a421084,0x21108410982b0ac2,0x9188c9104e0a4210,0x9823119212421088,0x42485411044370de,0xf053f0bd96b2d7c3,0xaa465cfc8928cb08,0x2109f1084211200,0x4211a210a4210,0x40b0816102c2020,0x4030042208446004,0x8108841118012040,0x21084ac85ec86ac8,0x29485fcc4746c452,0x10ac29484e884211,0x84970988902b0ac,0x211a210882248481,0x5848130563119220,0x422108c122822484,0xa378dee12be17b14,0x628785fc8c91d1be]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x421084218,0xc621113488821098,0x25086710d222084a,0x18c42226f11044c8,0x6238d223a84a119a,0x288c92b2324948c9,0x3325a5bcb497f232,0x4948cc0b1c522898,0x21084210c63708c3,0x608c22898211f228,0x84d498312f213536,0x9a98524b04c4842,0x12863708c3608c21,0xc6878d826e6c120,0x44c86e1206c1214c,0x40d8240d8e131363,0x54c888421484210,0x8442124270842108,0x462124215e211084,0x80902110846c5a23,0x648c4490b447c959,0x3f26647e3b91f40a,0x47cb292f6ef022a3,0x4200010040000000,0x2101004000800af,0x400140501404,0x13c2222000140278,0x400084604895c892,0xc89fc8f29ab2df22,0x4fe24a3200000160,0x58160000010800b0,0x2c0b000000840000,0x4b02c0b02c04010,0x2222290002110044,0x4dea0e2a0b7a056a,0xb5a926b08a8c511,0x14a29448891137a4,0x448891194bc6f784,0x44aaa51222444889,0x99222c2bb2f70889,0x554a244488b08892,0xd152447c2ac88983,0x8111c63c5c488961,0x25b0e131613925a5,0x7e468c87400b5800,0x1021001605800b,0xa0084000004b0,0x2c00000222220004,0x2200889bd41ad416,0xb4125416b524d611,0x5162108421088492,0x421111109822124,0x4222210842320442,0x222108c4208c420b,0xc6f646b645ae45ad,0x8937845488925164]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x10a,0x4200ac2170423104,0x49004e1084290042,0x166224800108c200,0x8920004400002008,0x416a46ca46fa43e,0xa42d645b6624a222,0xa31e2b0b82640988,0xac2b0984c1344611,0x1158421662640421,0x30842304c1084231,0x821088223385244,0x44c44110582d786e,0x25ece2e16be0ea92,0xd24ac22a3a02b0b8,0x210a021088424042,0x80ac224363062618,0x8c908d9204445614,0x421188480a02110,0x4424382ba2226220,0x88225a6f4b39bb2c,0xe1dcb39f52ceab49,0x692526e4547ec000,0x581a00000000c405,0x8046c00000046c02,0x2008d82c023646ca,0xe82c6237c0580001,0x1b0188d80046c022,0x46623602364bcde9,0x3538a4d492935342,0x4d55593524b822a4,0x122b0bc210842110,0x8410a02b0ac26188,0xc91042222b084211,0xa4420a0211044242,0x2a08823088cac92c,0xe494b39bb2ce6ecb,0x39d52324949b9151,0xb500012002c0d000,0x1040002c023600,0x210000011b211,0xbe1310008d82c050,0x8d908df01600042,0x211b011f37a4d4e2,0x9353424d50293555,0x64d492c08a8f098c,0x3108231006208c4,0x208d4232401a8401,0x1b20102340802762,0x313b318c491890a1,0xbda1c5a1f5a1bb2f,0xab6e8f9682c4c454,0x624ca31193188c98,0xd4a50dea70d2a119,0x378ca311930b1328,0x89e8c466850ccea7,0xa19a33494554c62,0x274a1bd2a119e508,0xc9bc5f4d43530695,0x8c988f91331132d,0x244d9423244cb4d0,0x8c919a119a119a11,0x9e131a119e1492aa]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0xa70a06000000201,0x6a01c00000a02016,0x11800038161004c0,0x888d39a3d3a2b25,0x654fe8e7e8f6e895,0x91922a2ee0702c0b,0x140b02c62320b00,0x538440000,0x301400000220140,0x10040712b712b715,0x925ea7dc73dc4afc,0x45459c4217226098,0x2b0982110849084c,0x1305617042310821,0x40502605024384c4,0x5015850260846c92,0x2222b12311044111,0xf37a5ece291f0a64,0x7cb591f3aa4bc92c,0x8a8fbca42dd8c64,0xb9ee1319338c9119,0xf72508631c263028,0x70e33902be6f4bd9,0xc51765bcaf9d531a,0x4949891514714ac5,0x54429584290b916e,0x2108822488888421,0x188490a421098231,0x19210421104490a8,0x220882e17be1bde1,0x7b0a25bf87548c97,0xb91a71a821112738,0x6f48841098210863,0x1b84b4de92449208,0x4449c20b52111240,0x9c3143230dc25a68,0xc922224c48426094,0x2866370922490421,0x886e10909b049113,0x21b8461b8461b842,0x33423342326e7098,0x9b9c3164f62b0a42,0x1084620852148421,0x1042448421304623,0x24248421104490a8,0x220886e1bde125e1,0x8723e45f849c8c91,0xd917716d1085210a,0xc260844212421098,0x2b08908846212421,0x88224384c442b0a,0x4c108d924444562,0x4622088223e6f4b3,0x9c523e7d48f9bb23,0xeab49792581151d4]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x2d62c,0x20b02d6002c0b000,0x8500581605ac5,0x8416038046c44440,0xa058000000210000,0x10160004010106f,0x5082508250565073,0xc969ede1151bf000,0x1671610280a00000,0x75802202c0236000,0x23601101a0581,0xab16105850028000,0x2806003401004023,0x66f49a9e92368ec8,0xda57236b2c8da3bc,0x1151d80581605ac5,0x5416011b02844440,0xa05800b580000042,0x202c0000021,0x1210004010108250,0x82505650565073c9,0x79edc1151880580a,0xa008805,0x2c0558c182c2242,0x50000500c050000,0x55844028020080e3,0xd2e476e4ae4d52bb,0x965b91d91f22a30e,0xb02c0b001600000,0x840b02c0b02c07,0x142222050000001,0x10800000800004,0x1010b2504ad04ad,0x855073dc7b7c454,0x5fc000280a059455,0x40a0001600840002,0xc023600000210000,0x5880d02c0b01c0d,0xa00236000802011,0xb37a4d4f491b2b24,0x6cac91b39e46d1dc,0x8a8e182c050140b,0x1563060b089082c,0x210000,0x100a00016008400,0x802039d0b8f4b92,0xb91b4aee596e4770,0x22a2e40000000000,0x2000b08c000002,0x236002,0xb08c00084401b,0xd01e90159015901c,0xf01ed03b3311515d]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x5291491585,0x616056158ce22892,0x222210842608c464,0x8490a421104490a4,0x21108412282208c2,0xe12be209e1172ee5,0xaf89648ca6391151,0xa6649986488cfb92,0x27ac2422f592e7a4,0x4a4aa92124247c8f,0x91f914f28ece308c,0xb0a099b69268ccd9,0x592b268ce79a5606,0x5248a8c68ac2c0a0,0x4845e8ac2b0ac423,0x6451204444210842,0x3108270844112028,0x844212028123110,0x5a3088f92b25696c,0x8faa923eaa48fa45,0x25e85e0454714882,0x177211f2ce564882,0x11141932608faa92,0x20883135312f370b,0x69a3241060c84211,0x1212d21286370903,0x16724084310c47c9,0x795f311f212123e5,0x6c847c847cc4bcc4,0xbcc47c9798521212,0x2260c9d90c47c848,0x4c47c848684bc848,0x684bc8484c47c8f9,0x4d311fe149336021,0x40100000041010,0x68000100002008,0x2000005009e1,0x201812257222b,0x224b2413022f24b3,0xe4c62b6210ac2b08,0x4626892158421485,0x6108822090210a02,0x312d212428084411,0x2311044111f2565d,0xc9291f84e47c8b91,0xf4b24bc8ec08b8cd,0x2c00581605ac554,0x160000010a400581,0x6058000004200000,0x202c0b02c04008d8,0x888834000802020d,0xea140a0aca0aca0e,0x792f3db022a3540b,0x2c0b58aa82c0236,0x508888140002c00,0x1080000080b0,0x84c00040101,0xe9d082505650565,0x73c979ed811517d]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x8421084211084909,0x4210a02108822304,0x8108423105060844,0x21131118251b8cc1,0x59c12525e5e7045f,0x49c969156115177,0x108502422f452158,0x9095514842208829,0x98260ac2e084621,0x4e1405026050260,0x5215856238846c84,0x44562462208c223e,0x6f495a5b23e5648f,0x95923e73c97a1781,0x1520894a02f64c96,0x25c913167192233e,0xe4894c218c62450e,0x1c6119615f37a4ad,0x2d95942a57ce798d,0x42e4c48a8a680009,0x48a4801602800000,0x4200180b01400000,0x4100000110205816,0x380a21111580010,0x42c1bdc20923e56,0x70567073c96a6361,0x1519b15850140908,0xbd15856158846c4a,0x2408888421084621,0x4e1088220ac2110,0x841309188823088f,0x92b25696c8faed23,0xebb48fbc925e85e0,0x4546d840b0810102,0x40102c2070000004,0x2108421088220048,0x1084610842108842,0x4a217723652209,0x2117217722593263,0x111517a132c58452,0x1585c13204c45615,0x8562389a23088884,0x280a421104460982,0x108462104a108822,0x304c2262209c6160,0x95e1b892b4b78553,0x848a4b50bb08a8ec,0x9088a0a793185da4,0x410bb908891f3324,0x411044188d98969b,0x84bcaf91882c2422,0x24c108f908891121,0x1f260c4bc98363c6,0xc12f30a461112c24,0x2109431b84618b39,0x18421886e78d8240,0x8896124643609036,0x90a11924284b490,0x3630534d8e1312f3]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x210a4,0x2108422109213842,0x1084231092111f10,0x8842404810884848,0x2d42822404a813d3,0x6b447dd096978247,0xc8b91f40a47c9392,0xf22b022a36803180,0x4208c4018c0000d4,0x100811986110462,0x1046113b11a86378,0xc6248c2750acd0dd,0xd099d0b797d24f42,0x3b4186622a2f8630,0xc4208c401882310,0x823508c80d42008d,0x900811a04ec46276,0x630c93189230b542,0xb3426743ea5f493d,0x8ed0608b5000a02,0x8000000802016118,0x8508c00000,0x402d453000011b0,0x5844ee831c022234,0x8314fb14bb0dd935,0x3aae23ae3763148a,0x8cc1084210821008,0x4212843104680088,0x2104020840246430,0x8855c46600882760,0x210ceccc2c4c4ccc,0xc14c30cbe829311d,0x3115183213c4f108,0x4318c42226911042,0x1094318844506f4a,0x84310d2222843108,0xf9a044509425f451,0xbde2324ac8c93323,0x2c14609bb2d209c8,0xc91d232454728160,0x2000020000000220,0x100b02c0b189682c,0x4284400000,0x3224023601113302,0x4a7e42fe4fb645ac,0x9a9d55325c115182,0x2109e21086318869,0x10889084250c6f48,0x84223ea10c434088,0xa10c434890a12f21,0xa5451bde2324ac8c,0x93323245c978bf2d,0x249c8c915f1151b4]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x421304210c,0x44cc43488c210842,0x7644cc324869106d,0x92321b4434088246,0x4368846c9023648c,0xab90d2247a25e4ac,0x9f93325e6ac97a05,0x2a25949780323e45,0x47ac16b161058160,0x580a02044444c05a,0xc0b586b800000044,0x4440002c00280210,0x12c44400108c,0x2223648896b2226,0xec8896b416b511d1,0xa6454712d61af6b2,0x104f48899965ad6b,0x29044596b210444b,0x8b356c4096c0cc95,0x9436e64cc9e329e7,0x8ca091d1a2454550,0xc6312d35089d0d43,0x50889b86313b2274,0x18e6a1a8444c3549,0x19a9a35096943a60,0xd624655cd4247422,0x248e14237a28ea7c,0xdda9728e814a89d5,0x28f1d49794d25e81,0x4810908d32423460,0x484c1c067921811f,0xc11f293029648604,0x84d793719a4de031,0x7059cc5c0a292124,0x247c9091f2b6614e,0xc9212b6484ad91f3,0xa47c6595124247c,0xad9212c64bca6921,0x2c647a2108421084,0x421242d0ac211211,0x844211824084211,0xa4412ac211044609,0xd41124271a46f119,0x25659c9296726659,0xcd09672fe4649293,0x722a370210842b08,0x4221092128421405,0x61088484446090c1,0x842310921284221,0x8892444489888c1,0x38cc13b05670814a,0x8933c117c23325a4,0x5e04546ec1606800,0x580000004102c02,0x3602360b008d91b2,0xba0b108de0000000,0x10800000846c888,0x21188d83095c9b,0xa0526e4cc9bba526,0xaaac9a82381151d2]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x421d6281211d2215,0xac210ac4209d6108,0x42108c42484e1088,0x224048813d108841,0x22c48c4490b46c0b,0x447c95a4750247c2,0xa91f2d647d4292f6,0x17022a3b2210b021,0x58421108490b42b0,0x856b08423104eb08,0x4411202408442091,0x624622485a24252c,0xd836097a092ce4cc,0xb39a12ce6ecb397f,0x25e4749b9151c921,0x982108631886911,0x84210943189790d2,0x211fa10da21a0445,0x86d12121218a12f,0x21a145609e9b5a25,0xe8ecb493325e45c9,0x7a052d249c979152,0x3e4547684280802b,0x85c108c41124013,0x8421087280421be2,0x24800108c2008920,0x8801008020e7217,0x7218721f52127311,0xd166108728ac2640,0x6e88442609223e52,0x44e1085617042310,0x9213856142038442,0x21092c1311385014,0x98260918890168d,0x81688f9591124cc8,0xf8e323e49c9791d1,0xec1585c132038456,0x1584c2609a230888,0x8437c4c80dd1084c,0x2108c13042108c42,0x8422088ce149226,0x2208c2c16bc2a910,0xe4cf0b5f07549691,0xd81151cc1585c108,0x5c10844212021405,0x61121b183130c4b4,0x846c902222808423,0x1090140422088484,0x8f95d2262208c225,0xa564b39bb2ce214b,0x39f52ceab49691d2,0x6e4547c8000581a0,0x600000006202c023,0x6000000236011004,0x6c16011b23657416,0x311b25a00008d80c,0x46c96808d80448cc,0x46c046c97a5726e4,0xcc9ba0526e6849aa,0xab26a0948f915216]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0xac260842,0xb08422109210a02b,0x996306261896888,0xd91844442108c424,0x8421104491112262,0x208c2c159c1bb2ce,0x24f0eaf0ab49691d,0x81151b321084210c,0x6310d22111210982,0x50867108d9984411,0xb212863788691088,0x913219c43488ea12,0xf219947119256465,0x29192664b4d5969,0x2ca46406f88a8ea8,0xad610a521ee21087,0x7884420916108421,0x30462324122c2110,0x449091227a211084,0x809141124251bc6f,0x7095f0bcf0d08e71,0xb3c2fe46533c88a8,0xe0000c0008222200,0x5009e10003c4,0x10800108c090f7,0x909190f51ca35e40,0xcfc02c436521eac6,0xed64b9e2ebc2625,0xc59c6488cfb92843,0x18c4894943671846,0x5857ccd88f2f238c,0xf195f0626348a949,0x22a2d2000f102000,0x5000010800000002,0x800108001088982,0x2f44686d80f380e,0x1802fc00910d0010,0x38000000000f10,0x1043bc43ac422c41,0x5c437c40b4801c31,0x8006000213000000,0x20800000420004,0x230203a48c86b80e,0xd80dd802bc0050f2]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x42110100042,0x908421fe00084210,0x8441089000902108,0xc000802408442088,0xc00942010842ee41,0x6a430e434241f242,0xfe64ce222a32a002,0x20,0x1043fc43f442c,0xc425c416440d4803,0xc33c56b08421fa2b,0x40421588412ac210,0xa02b084411182458,0x42108c42484a1088,0x224848b113111827,0x1bc276095e0b5a47,0x50382df850a4b585,0xb08a8e1884290856,0x108442124270842b,0x8423104eb084411,0x2024084420916246,0x22485a814b240d82,0x3ee9cb3a0b23e684,0x8f9bb23e5fc97925,0x81151b31584210ac,0x2108842485a15ac2,0x1121158422088c12,0x2c2b08423104ab08,0x4411242411311182,0x71212826f1b84b50,0x496737659c999673,0x4259cbf92d23a4dc,0x8a8f6908421086a1,0x8869124421304226,0x43389090cc223842,0x123a18ab90d22157,0x226432886911c44c,0xa390cc226ee13933,0x9c4b51d92d24a544,0x9992d22e63c9392d,0x22b822a40c2b0982,0x640708ac2b0984c0,0xb4461111087d8ac2,0x1088424842108462,0x1042110449111226,0x2208c2c16bc2ed12,0xa4cf05bf07549691,0xd81151ad00ac2130,0x2b0842310449004,0xa00843ec4200ac22,0x4800108000088010,0x846100421008020f,0x92177216b2187216,0xf2127311d1115194]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x2b58421,0x84621242b084220,0x6210882122c21098,0x2311921242908441,0x1242950441105c25,0x7c2f7c41217cb7f1,0x2c9194c7234e3182,0xb5842910720a2108,0x8224856108440442,0x1104490a42109823,0x119209161088220a,0x82208c6e12be1bde,0x27744e85789148ca,0x1791a719d1084215,0x8421108256842148,0x5610882230481084,0x23104ab084411131,0x118271186e60ace0,0x5591f2678343824e,0x4bc8eb08b8c08842,0x9487b88429084411,0x421405610a02312,0xd209561088222048,0x108841388d913110,0x4637306f705e4b39,0xabc19bc34325ad65,0x8454674421099610,0x8c4d1244844214a4,0x3d44211044120426,0x982311921242108,0x822411411046170c,0xdf092f04d91f22fc,0x724648ab08a8cb8,0xac21085610844212,0x4250ac2140561088,0x223048b0852108c4,0x2484a10882248889,0x131118271b82760a,0xce0dd96726783578,0x6124b48ec08a8da0,0x8440c5210ac21088,0x413ac21084211884,0x909c211044809102,0x7a21108245891889,0x2168901688f92b80,0xef848f85d23e5ac8,0xfadb25ed3e04546e,0x4004000000f10000,0x4110311011099105,0xb10fb103720110b2]) = true := by decide +kernel
theorem c272 : R 272 7 (p64 [0x1,0x5842110d15852108,0x842484a1084c80f3,0x158422088c122c2b,0xa42118849094260,0x984e098491112262,0x2304e3704ec159c1,0x6b14a1c705bf0104,0x9681b81151e81304,0x2110b15852108842,0x484a1084c80f3158,0x422088c12184a456,0x17842310921284c1,0x309c27089888c138,0xdc13b056702ec518,0x6fc03f25a0646fac,0x556d6b109b590822,0x32b5ad655b962ab6,0xb2904464e4718465,0x85c50a9712de285d,0xe93d2de4e40b90f2,0x2a29a04000802000,0x4000000840401000,0x200e000020014050,0x140413c050000010,0x400080604895c8bd,0xc89fc89fb0b7c893,0xf8928bf084210852,0x1088424848108529,0x1311084411242408,0x52108c4248481088,0x2231141124251bc2,0x570acf056f0bce0d,0x5f184919716c22a3,0x3c00000000f10000,0x40004011071,0xb9109f1061110d1,0x3d20150d5020000,0x4100001e20000,0x400000a013c20004,0x2302441642de4274,0x85909903bf01310c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160))) (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (appendSafe (cs c192) (cs c200))))) (appendSafe (appendSafe (appendSafe (cs c208) (cs c216)) (appendSafe (cs c224) (cs c232))) (appendSafe (appendSafe (cs c240) (cs c248)) (appendSafe (cs c256) (appendSafe (cs c264) (cs c272)))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk book p10u3d2 p10u3d3 279 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem c0 : R 0 8 (p64 [0x848e848e848,0xe84214a52248bdc0,0x95091d491d2bb2d4,0x247f293424742474,0xb6e03a85212aa149,0x4d48f22f739894fc,0xe49ec2d27a4349e9,0xd7da3b46ac8527a,0xc75268cc82dc96dc,0x8f4087496dda4ae,0xe03fa7419a562e03,0xae48e96f4a05c98e,0x9e5c02f4ed25f4a,0x606d29bb001f5a86,0xb498f498e09c6006,0x71a852c2d53a4347,0x6b8553b4754e8ed5,0x3ac74668cc8f1368,0x174da0552da5f026,0x97d2da6751ea452d,0xa91022a452d80900,0xa97d36ab34daa054,0xa7901eabd2fa336,0x168ed70b1d46a8ed,0x1db1d58e8cd198e1,0xb190f4190663d849,0xec53f04ab04f2c83,0x3c91d4fc1895588d,0xfd849e95540c2188,0x6138c134a3786127,0xc134aab616b4db5a,0xbd5c2b4d1aad358e,0xaad19aa74763d484,0x8e848e84210a5291,0x245e84da848ee01a,0x848ea4ae848e8438,0x5a148f24753ea92,0x91e45ee7319e724f,0x61693d21a4f4868e,0xd70a3564293d63a9,0x34663b1ef7bdce23,0x746e8dfca7d1ba4f,0xf247f7b0027c987c,0x8dfc8dd27f923f38,0x99526f94fa9f4df8,0x497846e93f09a51b,0xa6146ea4d30a5752,0x6c1555b0b556dad6,0x1ae146ac855eac75,0x568cd55a3b24d45e,0x8bd17a4745ea3d17,0xa2f51f287b1e45e8,0xbd48a2f48e8bd178,0x700a8bd26a2ff22,0xf47e00d17a5f49a9,0x7d17a5f923f49a8f,0x7ca7d4fa6f47e8f5,0x1ff951a4d612d652,0x1acb612e1584c1d4,0x6ac8574ac76128cc,0xa298c8620c8331cc,0x24f624f8320acd90,0x661984e2c48f0e26,0xf624b47b849e8f40,0xc2184d2a0525c30,0x9c6095d57b594869,0xd1dae155ec85afa,0xc755e8cd57a331ea]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x45e,0x8bd17a4745ea7d17,0xa2f94bdef22f45ea,0x4517a4745e8bd80e,0xd17a3745fe45ec55,0xf24be8dd2ba2f4bf,0xe53ea4e5249a8f7c,0xa7d17a9f4dece33c,0xa7d1ba93492a4d21,0xa93466c25cea3546,0xaba522a934664f7e,0xf7bdce23746e8dfc,0xa7d1ba4ff247f7b0,0xe7c987c8dfc8dd2,0x7f923f3899526a37,0x49fe53e9bf092f08,0xdd27e134a61e2375,0x269852ba9360be53,0xea7d55a4955690d6,0x1b9d46a8d55ea455,0x568ed55a3326d45e,0x8bd17a4745ea3d17,0xa2f51f287b1e45e8,0xbd48a2f48e8bd178,0x3706a8bd26a2ff22,0xf47e0cd17a5f49a9,0x7d17a5ff2b756724,0x7e9351ef95ba2f53,0xe9bd1fa3d47e9355,0x1c984a49486b2d84,0xa6b6129451aa355d,0x291584a3b2b073b5,0x8d3b4ed257728f87,0x34ed2b3769da4c6e,0x48f076b8995da4bf,0xc56e92d1eeb50503,0x84d3a4afa4d292f5,0x84d29a557cdd4772,0xed5eae155e8d55ea,0xc755e8d557a33204,0x632188320cc73093,0xd893e0c82b364198,0x66138b123c389bd8,0x9379849e8f418c21,0x850384d29d6184e3,0x4af84d29a557a77,0x48690ecea9755e8d,0x5afa4555e8cd57a3,0x3204426d42477247,0x5e0b5091d495d09,0x1d8a4d091d091d23,0xa100a54a52248bd0,0x870234290c4294a4,0x7917b9cc779c93d2,0x1a4f66a93d21a3b5,0xc28d590a4f58ea4d,0x198fca158a123a81,0x5b92ba92ba12df94,0x9a2f51e84029425b,0x4b6a04ee52248bd0,0x804205d0a4790ad2,0x92ba3c8bd47eb58d,0x7b499dc2a6770290,0xdb5a674768d590a6,0x7726acd19908294a,0x502772574b6e5313,0xdc94ad25b4da0554,0xe4aea48ee5414e72,0x5f7257526d72b92d,0x6a1a7257525b624f,0x928fc693dc214f6d,0xad1dae14f2c853da,0x334f6e4d3ea33203]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xe76b5a769da4a,0xee4b70e2397692fb,0xb4ed2c17247496e4,0x72e472ed25f726d4,0x96937496d2da4bd2,0x4bd413ee927a795d,0xa91579abd5ca9e54,0x6a8158ea05a8abd4,0x663f84f1304213c4,0x2709c32313688c34,0x8c2789827bc9054,0x39306d24d5024760,0x229a09353c91d808,0x2421384e29b46260,0x7e461b0406e90486,0xd134681349055693,0x6d2374c648602a9,0xa092d38921e0a690,0x5569346c241d24d9,0x9693521acf4a2935,0x1aa4d0a2e1d22991,0x7bde567ee611ba4b,0x46e97fca3d1ba67f,0x28fe7b9850e92d1b,0x83df03b46e0e7c0d,0x532f91bab3f26d46,0xeacfc9b543a3d49a,0xa051e84f49a9e51e,0x84d4caabd1ea5f49,0xaabd32a5f5869256,0x7a515868d425b235,0x7a914a45ced7b4ed,0x3b495dca7e1ed253,0xd281769d04f3e48f,0xa72537692fa53092,0x8dfdad6931e934c3,0x5a4afa4c68df5e48,0xe91d55b0b54e90d1,0xdae154ed1d53ac75,0xba90d55a3320a424,0x7424742108529489,0x22f426d424770474,0x24752474aecb5091,0xfc91d38a10e08a85,0x23c91d091d52523c,0x8bdce633ce49ed65,0x27a3349e90dbfa51,0x46ac8527c635268c,0xc8398c87a0c8331e,0xc24f629f82558279,0x641984e3e48f0625,0x56237f6127a55503,0x862184e304d2986,0x1849f04d3e48e91d,0x55a775a690d5ea51,0x5a68d569a455568e,0xd53a3320a4247424,0x74210852948922f4,0x26d4247704342475,0x2574247f2474e284,0x3820a148f2474247,0x54948f22f7398c46,0xee49e92527a4349e,0x90d2ea5146a8d527,0xa455268ec7fbdef7,0x949f308dd25a374a,0xfe4b68dfca3fde07,0xe0f7c997c8dd2ff9,0x23a37f711ea6549a,0x8dd49f95ba6f47a8,0xdd2fa3d4d29351ea,0x6555e9952fa374cb,0xe56eadd61b0b476d,0xad61a3b68ec855ea,0xc75868ed61a33286]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x14a5283f,0xb92ba697292bb24a,0x5692da6d0d6a7257,0x524772b8a7392fb9,0x2ba936b95c96b58d,0x392ba92db127c947,0xe349ed76a7b512a7,0x601a7951a9ec3ea6,0x97269ed19901a123,0xa123a123a1085294,0x8922f707b4247525,0x74247f2475270650,0x91d091d2db839a14,0x8f214a523c8bdcee,0x3b8a49ebb527a9d4,0x9ef2e5ac656a2a35,0x2bac749e8cc7e5c9,0x6dc1e741df496dda,0x4aee0eba74190636,0xe0e6e48e96f4a8dc,0x17f0a8dc9c60e825,0xf70710baec255d6b,0x1ad2c1d06fc2c1d2,0x71c69d1aed5a6fe5,0x4eae55a6c6569a45,0x48ab1d53a332364d,0xa1b53686b4b697c3,0x4a5f4b699d47aa94,0xb6aa43385b0aeacd,0x8da5f4daacd36aa3,0xcaa8d3cab355ee8,0xd76a9d5cb1e58ca4,0x551291563b1d4663,0x86a5294e7394e4ae,0xa48ece295a546a52,0x4748e92d4e7394e4,0xbea0c692d42eb4e5,0x83a4d292f492dcc4,0x9fa49e9ed76a7b51,0x2a7572b7f6329a56,0x3a6948ab4d198f52,0x123a123a1084294a,0x44917a136a123b83,0xa123f923a9360a8,0x48e84382fa1491d2,0x3f90a5291e45ee77,0x1dc524f7d293d22a,0x4f792dfd72c2751a,0x95e31a4f4663dca5,0x29495dda7292db92,0xba92db125a941742,0xda9ca725f524750e,0xa7239526d4e69952,0x6a39472e4be8e534,0xa65472995c99559a,0x6555e9c576a455e6,0x9c572b5151a98d63,0xa630b2af51991b21,0x848e848e84294a4,0x4bc848e848e84382,0xba14846e872af525,0xf46e9f5091d4a526,0xd4e69351eb9c935c,0x8dd491d27aed49eb,0xcd27a455531d5a8a,0x8d4ae91574a331fb]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x164e,0x764e76b5ad6b2108,0xbe5654364e764e69,0xfdb8d939f13ed939,0xdad6b2939acde593,0x9daca422f9391c4a,0x69558a3d99a8f46a,0xa3d46aa75be96d46,0xa576428d5198fd27,0x34e69fc4aa7f4e69,0x6d23a8f49e24d66a,0x734fe9cd2ba7359a,0xb344888f6369e445,0xa634c69f53da7d55,0x68d62bc2f602b256,0xfb4d6028d60db0d4,0x6639ca529495dda7,0x292db92da93fb125,0xa948e54e53936a93,0x9a6550914728e549,0xb539b126a3952395,0x28e550a654728fd,0x32b147a654e29c59,0x9a8d5b29c56fb255,0x1a98d90a638468d5,0x1991b21084e6848e,0x84294a44bc848e84,0xe684390a4237408f,0x727f424747e9e7c2,0x251ca39526d4e724,0x7ae502846e8e51fa,0x3749eccd27a8949e,0x8d554bdf64aa352b,0xa3546a8cc8365292,0x73908d64192e6389,0xe65255324e6c9325,0xc9724a453c88b627,0x1928149a97e42251,0xfc926a3d47aaa58d,0xa6f67188f588d599,0xa8d5b2c3d5fb0f57,0xec3d46a35642bc51,0xa90bb19049706413,0xfb149e11be190641,0x904e2c4e786618aa,0xd37b132aa160894c,0xa8dd30b30b0609fd,0x3ac3104c29c538af,0xd666a3591abf5bed,0x7d46afd46abf590a,0xaf46640484da848e,0xe48e21c42a123a92,0xba123f949a123a12,0x3a4742040a94a449,0x17a10e0f28523c85,0x2948f22f73b8ee29,0x27ba349ed8d27af3,0x53ab95a8a8d4aeb1,0xd27a331f9431b424,0x750837257525f424,0x7f2b345ea7d08102,0x84b696d41fdca449,0x17a101dc36a148f2,0x15a525747917a8fd,0x6b1ac2933a9d4ced,0xdd22a894cee0da8a,0x8d4bee4d33a33210]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x129,0xf11ce91ce91ce91c,0xa5bd25b497c47294,0xd29a534a694d29ac,0x14a69cd25f155a39,0x4728e51ca394da8e,0x536a3fe2394728e5,0x2da3950292d1ca3f,0x4f385478546aad7e,0xb3351aa3578c8564,0xaa3592a3564a8d55,0x7a3329a73b58d3b4,0xed257724f8734ed2,0xb3769da4c6e48f07,0x6b89bdc9352fb856,0xa4de6b504faa8e0a,0x8f09a609c7495d3a,0xe957a7748690d64a,0x9755e8d5afa4555e,0x8cd57a33204c26dc,0xab47a2a51eab7c2,0xc147b849a92d26a7,0xdc0a749aa8f09c51,0xeb41c0a547ab4d87,0xb13c28f4dad351eb,0xfc2d349aba7028d,0x26ad3522c5f093d6,0x9b3d47af970d0d98,0xe050a4b49ad0f027,0xd26b0fc2d547ab4d,0x1ead349aa351ead3,0x49ab4d59c2f47a9e,0x569b0d70e8f526ad,0x347aa9d26ad347aa,0x9d26ad347a90d26a,0xc947aa9d26aa34fa,0xcf526ad35a627512,0xaca86c9cec9fec9c,0xd495ec9cf89cd3eb,0x7db273b2734e76b0,0x9bb590845f2b5ad6,0x55b964e76b2908be,0x4e4719c628f51aa3,0xd99a8f51aafd6fa5,0xb51a95d90a354663,0xf3659b64e764ff64,0xfea4be848e8bd3eb,0x46dac26ec9fd3fd,0xac8422f6099b5ad6,0x55b1612b64ff6525,0x7422f86918d4125a,0xb757eadd1aa8d512,0xadd5fa6d51a97d90,0xa3546642124cf24e,0x6c543211ac4f7249,0xfc4bf25272931826,0x592e7949f127a8f6,0x4992e4b9256293c4,0x9c2492fdc9261671,0x9c627d46a9f51aa8,0xd512afd6fa7d51aa,0xad1aa7b46a40964e,0x764e764e76b5ad64,0x2117cac9cd3fb71b,0x2735257b273e27db,0x273b2734ff6b2adc,0xb273b594845f2723,0x894d2ab147b3351e,0xa3547a8d7cb3652d,0xa8d4aec851aa3320,0x55294a739ca725b5,0x2476714ad2949cd6,0x6a4b52574a694dca,0x726d50976734a725,0xbd26349694d2ae18,0x99f09c53db334f6a,0x255fbf15bac6534b,0x474d2c4d69a331f0]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x982609821,0x856148422109212,0x84c80d715989cc4c,0x8271130c92c4c233,0x9ec486247132026,0x40678ac211044609,0xc48e2b092a88462,0x1242509824a644a6,0x24aa8c444609c44a,0xa27613be164e052b,0x3159386a292d1a95,0x3127b06ac069c13,0xfb068c198e6127b2,0xaa5833e09e589c7,0xa8d82ff09f5891d,0x38b2d82a14aa3352,0xab05df30c8271827,0x1c2c1c0cb62474e6,0xab61886208d53bad,0x3626afdf8ad351ab,0x4d8ca3568ea9d199,0x3c2671929ec63a7b,0x49e9f549a7d5ee93,0xd388c54e293c5c8b,0x54faaa53ca795463,0xd38b2d6e2bf53da,0x7d4f69f555a354ee,0xafd6fb13512dcd8c,0xa3546ac75198f209,0x826084210ac29084,0x4212425091f89826,0x40608acc4e626413,0x889846613d890c48,0xe21099017e2b0846,0x6255230486247158,0x5e108c42484a1304,0x94c894c9c4622230,0x4e3704ec375c235c,0xa370eb7f109d25a,0x3528f48e91d2d8bd,0x4ae95d82a5748e93,0xd4fab148e98d96af,0x54ae91d38a475229,0x7d7aa915622dc59a,0x694d29f534ac34d2,0x8cd5cb3d466b254b,0xb0d46acf5a8a3346,0x63de6318c92cca32,0x4ba241a1b14c1994,0x46e6c18c61768dc5,0xc994964d43530665,0x1269bc9345b99464,0x9a9652c991eca88d,0xcc8f52ca6f3239a2,0x39324da61c9b4d04,0x9a9ed2c992ca6f4b,0x30a24d4b29968936,0x893688df093e8936,0x98d43a77142b654,0x3adf6c2d4543b475,0xf12cd0c842309c2,0x1088278d4310de24,0x88c23084273c2d48,0x84624310dc222fe0,0xb322398281279899,0xd18c08c37309ec92,0x60ad2209e4b2964c,0x8f646f111fa314de,0x447264724e2314de,0x437118a4d370dc49,0x69dd25a894968d54,0x5bdf6c2d4525a352,0xde529491d42c5da7,0xaf5394c82948a92,0x3b94e562a522e531,0x4e4d297dc98d497d,0x1eab350ad7269472,0x97d1ca91ea3f7398,0x8e537b91aa7713eb,0x6578a5d5e297578a,0x355e29151aa3522c]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x42108,0x4214a525b425b924,0xb42574210a42958a,0x139c90842950a479,0x291ca1496d0a853a,0xa132ba4aadc9f538,0xb074a30d531c8564,0xab9531ae14c69455,0xea331e445e8bd178,0xf145e8bd17c925fb,0x1e51e8bc77a2f582,0x8bd58a2f45f245fe,0x45fe6368bd39a2f4,0x5f247a8f550a6d4d,0xe8bd26a2ff31b45e,0xa8532a65f2ab4ca3,0xb5b2b075c6b8d74a,0xdf5d2b9528ae161e,0x97587a5d28446e8d,0xd25a4b4c298530a3,0x74c28dd49a6151e8,0xdd2d8eb1d28dd3aa,0x374c28dd30a374c2,0xc6d1ba734de93532,0xa4d4ca8dd30aab49,0xaa853aafd4969d53,0xaa614fa9d550a614,0xae93d7eb074a30d5,0x6fc856beb957ec1d,0x5869ad61a512c052,0x94a739c9fd49cdca,0x48ec46ea1cead29c,0x9fd49cdca4c2a4de,0xa72a3527372932ab,0x498d3f8e5527fd29,0x3aa754c295d27a7b,0x60e9ed71adf5bed7,0xd72a6973a9a570ac,0x346642e280982640,0x718acc4e6280984c,0x9846613d890c48e,0x2630421ba2b0a421,0x108490942109901a,0xa2b0844111824312,0x38ac290846212425,0x982613826231111,0x827118276070e205,0xe055ac95bf86a292,0xd1a939098260ad01,0xbe2631278a026192,0x593849613d89cc16,0x2210dd14202b23f1,0xb626084421242740,0x6c88421a721922b0,0x844112024405e8ac,0x280a02324b21242d,0xa02d13428241112,0x2d1202c23d5928f,0x51a8a95128f564a3,0xd6a29351a9665ad6,0xb0dbb59084b68bd5,0xbb12bdad64ff64e7,0x6b2ad84ff64ff64f,0xf65436b2908bd82b,0xec9fec9fd096d096,0xd895d27eb588620a,0xdd3bab7512b256fa,0x6d46a9b546a5f642,0x9e519912292fa923,0xb936a858b92ba577,0x2695257627b524f5,0x29ce1b2e4aea4aee,0x532493dca725b524,0x77298a72b4ac49ce,0x63930b93da334f69,0xdc53a894bab7d3da,0x354f69153ea35213]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0xe3,0x43e299e28fe2a5c2,0x85c7125a374969f7,0x8aa525913e2a9e3e,0x54b6d378a3da1ae3,0x6624478d070b778d,0xdeaad9e2ff496d0,0xdbf90fe24f4b6e3f,0xb4d98be5c2d3e3e,0x54c2b8d1ba4f496b,0x559b73e2fb7ca94,0x598b3175acc5ea90,0xde2fb496d0d98af1,0x75acc525b43c2d54,0x96d0f0b553090b4c,0x2aad25a5d662af52,0x5b434fa90d25ac16,0x86c7506ac9cc8490,0x7b273b27fb273425,0x7b27345e416c9cec,0x9cd39dad6b2108bd,0x47cac40ed6b22c8b,0xed6b22c8beceb72c,0x8dd4a3d71a8f6f2a,0x3d71adf5be96d72a,0x575c297519905dad,0x64fe9ced64212da2,0xf56ecb2734e63f6d,0x64ff64e76b22c8be,0xd6b22c8bc78dac9f,0xec9cd096d091d17a,0x8f6267d5b16496a5,0x6f19d5bae3562b7d,0x36a974db00d2fae1,0x4ba8cc886c9cec40,0xec9ced64ff62036b,0x2108bd1fd939a73b,0x2cdb2cd42b1b0f54,0x5ec6ecaa6d645917,0xdacb36cb350ac503,0xfd17b1b42674a765,0xb61d6a73ec1df2a,0xe3682fc5a0a51682,0xb9528ae14ba8cc95,0x1398fd4e69fc7da7,0xf4e696d23a8f4ce9,0xfd39a574e6b0539a,0xcd59aac47cb1b552,0x98d3fac14fe3a473,0xa9760ed356fa5176,0xad3572a515c29751,0x98e1a1084210a529,0x2da123c91ea158a1,0x8527348f25210a4,0x2958a150c91a4292,0xda166a8b42617498,0xdb93da7b60ebee1a,0xb2f7e2cbd72a695c,0x2cbd28a5d4663bd6,0x4e764e76b5ad6b21,0x8be561ef64e764e,0x69fdb8d939f17ed9,0x39d87adad6527348,0xe956d6b2108bd0eb,0x72c8dd4a3d83a8f5,0xc6a3d71adf5be96d,0x72a574a2dfd198fd,0x22f6368bd17a2f45,0xe8be48dfdcf28f45,0xe3cd17b1b45e8bd1,0x7c92af139a5b45e8,0xbe48bfc8bfcc6d17,0xaa14aa8bd25a2ff2,0x8f45eb3530a61f31,0xb4aa95dcfb0796ab,0x8d7dbf15f6b9528a,0xe1686d75f2a51273]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x249ce44de44d,0x64c266c973dc4cf2,0x4dac4e324e6c59a9,0x5498b138c939a372,0x4be246c923797154,0xc936a554aaa1545a,0x854f32562a1d9c55,0x2c4be8dc8ca3722e,0xd9524b4357e4bd6c,0xb4353ab3d1d92d90,0x844111b9084218c6,0xe13c6c111f910451,0x142908434986c112,0xa91044114291144c,0x2651b8a56244aaa2,0x5a42188650a447e6,0xc1208c486e112a99,0x42921446f446e6c2,0x854e244aac4be985,0x24bd55b2f555fbd5,0x53a9851dbd525657,0xd255329498c64b9e,0xe24f912992739273,0x8279932589318c92,0x37f4923a7384310c,0x27192b150f0e24f6,0x291c27146ea4daea,0x7768643da1a515a6,0xc4da1a45a528ed7d,0xa4320946e8dd25a4,0xb4c298530a375269,0x852da374fe9851ba,0x9324e4951ba7546e,0x9851ba615628dd39,0xa6146e9bd26a6549,0xa98558a4d5429951,0xba754969d57ea755,0x429d53aa61556985,0x2ba614ae95d7eb07,0x5c6b8d6fadf6beb9,0x57ea3b5fa94561a3,0x32ec42109cd091d0,0x8529489790b3509c,0xd048d0e42908dd08,0x5fa8542e4fe85428,0xdd23aab4de852126,0xa1cabd099532a374,0x8ea48e93d24a4fa1,0x293d28bdf7beaf63,0xaa5773ac2519910b,0x19084090b20cc630,0x93d847e0c82a962c,0xd8330cc271624782,0xa147ea851fb126a3,0xd47e97d50c21847e,0x9be184e304d38566,0x9348ed994ee43565,0xb0f4a2c3d5fb0f48,0xb66d1daf146a465e,0xf7bca4f9846e92d1,0xbf91ba4ff28ff788,0xd919f265f237f237,0x4e3e48fc47a99526,0xa37567e48fe53e91,0xd37a3d49a8f51bab,0x347a9a532aafe237,0x4ce99534ac349242,0xe1bac34a2b2675ab,0xd53ab0dc2b094665,0x1ef7bdce23746e8,0xdd2bf923a37f29ff,0x7b045fc987c8dd2b,0xf923a37f73899526,0xa3756695d1ba57f2,0x9f4df84969e7c96d,0x25e130ac34ae4578,0x95d30f155a495569,0xd61a5146a8d55ea,0x9d5568cd55a3b26d]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x54256d50a7f6f,0xaa853fa6d4b6add2,0x7acd4fedc566a7f2,0xb255d8daa9542a85,0x2faa1502a853ea7b,0x4fa9e519ab98e2a5,0xd8bb0162ea2519c7,0xd67a8cc73b9cc631,0xc4968dd25f125a8f,0xe24fc24bc7130a37,0x497c496a3f85551e,0xa3d49a93525a7d47,0xa92d3ea3d5429d51,0xea4bc24b51f84f69,0x8531a8155eb6d4ca,0xe3646a3557af35fa,0x90d3ea434fa90c94,0x1ce47e8e74ed27f7,0x2a1d391ec3494f4e,0xd25b72cdd3a104a6,0x94d29aa34a6a8529,0xa5347a9e529e931e,0x950eb5047e98531a,0x815fab6d6eae361e,0xa256ea895ba90d6e,0xb6b54e8cc8805692,0x6715a49cc522a654,0x4521305222371489,0x2e14f122491c5290,0xac2948a588421108,0x4971278902b0ac22,0x8621088224848158,0x5613056323722042,0x2088c122822484a3,0x78dee365e249e299,0x592aff8a751ba3b2,0x8e92cd9273614d62,0x7f627f927f46e97f,0xc91f893d47ca452d,0x85258c973dc49f24,0x9e5049bc99246f2e,0x4a104970c4930c38,0x93d88dd49a374faa,0x5d3eb2754ab2d64a,0xbf4fae0d55a3b4ce,0x8cc908421584c614,0x9142421109c23309,0xec4a1585614a44d4,0x4260a42110446094,0x2b0a1654226593f8,0xa4c4ce280ac64964,0x4084411208242250,0x98291384f119c49e,0x254936a311118271,0xb86e615ce165a855,0x93828f853a92d1d9,0x53d939d939d939da,0xd6b590845f2b145b,0x273b2734fedc6c9c,0xd495ec9cf89cd8dd,0x89edad655b89cec9,0xced642117a1d6e59,0x1ba947b2751eca54,0x7ae35933652dc654,0xae8ed7da3321f148,0x450c561141148426,0x89f884421202472,0x2b49668ac9549e8a,0x5212551255228512,0x8b24142a7913a4ac,0x4561584cb2cd1255,0x413b1255158c49c8,0x8108822405a12551,0x2552285226f24142,0xa711253926d53622,0x255168c46cd86cac,0x9d98911662afd989,0x39662a7567a3b340]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x73b5ed3,0xb4ed257725f87b49,0x4f4a05da74138a63,0x8263f247d3929b92,0xaa67729146fed6a0,0x9c749a61a824fd26,0x94c3a5569dd53a43,0x57a94553a3554e91,0x553a335568ec82ac,0x59ec9fec9fec9cd4,0x95d091d17a7d9267,0xb2734e762c76b590,0x845e58656b593fd9,0x495d08be56b2adc2,0xb767598ce3947965,0x51e90d2dacb512a2,0x52da894aedad21a3,0x320ab58b1d93fa73,0xb59084da8bd96b27,0xfb27fb273b594845,0xecb5956c2a1b2a1b,0x27fb273425b42474,0x5eadd899d1cdb10c,0x23f636b6d65ae356,0x2a2558a43562a254,0x8b6b4f68cc85917a,0x2f2c28bd17a2f45f,0x297127a5b45e8bd1,0x7a2f64bdc2bfe51e,0x8bd39a2f45ec45e9,0x2d36a2ff2b745ea8,0x51fa3f4978f28f45,0xe9fd25a3df28f625,0x7612b6d65ae3552a,0x2554a894e2dad3ea,0x3356e90c9b14a4ae,0xa539ce5247725b52,0x73623752b4e52474,0xaec46e94d4e5392d,0xa950a612b2ad6b49,0x8f49fe0ab530e98a,0x3d30ac14f6b6d34a,0xe35b2b656eaf34d2,0xdad34acb4868cc83,0x109cd091d084214a,0x5225e4263427f727,0xf527f46e9f54b350,0x8729491d2bcbc94d,0xa42372ae8729173,0x130a37724f7ce95d,0x21a57a12a2544aff,0x5e695d21a934663e,0xb24e724cf29318c9,0x73dc2bf26271627f,0x627f92a946e5758b,0x358c6491bfb893d5,0x8c21887154c143c3,0x8ce4121adb68643d,0xa1d735a6a25a1a89,0x486dad7da431e952,0x94a739ca725b5247,0x6614ad39ca725b52,0x476611ca94a8523a,0x4d4bead6b49a74a8,0x52aa3d49a94d26a7,0xd4a6a8d38be75bb0,0xd531a8d5babcd31c,0xbb4c6c8d21a331fc]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x9273924f9498c64b,0x9ee24f940c0c939b,0x127a7f6e3249e8dd,0x55c948f127a8f625,0x56491bfb893e493e,0x10c255e24f826187,0x19c4aa9f56da7d48,0x6d0d718a551a9f5e,0x5aab48693d19918a,0x3f2fe8fd33c11faa,0x1817d47f047b847a,0x99e09a51fc11fa7f,0x4aa5ed2ac0b9e11e,0xaa9826347e8fd1ea,0x3f47a9e53eaf747e,0x9b51fa7947e9e51e,0xaa347a5e51fa6d54,0x29bd1fa3d4f28fd4,0xa3d2d68fd40a435,0xb644571b0f626c3d,0x44b0f7f290d21aa7,0x46661c8f51ba3dc2,0x3dc24d46e9352de1,0x49a4dc23dc285c26,0x146e9352da852eea,0x2f08f51ea4d47a93,0x551a3d54293551a3,0xd4ea8f526a5b47a9,0xe526a3d4c2a051ea,0x6347a98d31afd7ce,0xb661aae9512ba544,0xafd486ba521ad346,0x6558a4e6a4bea531,0x1cb94e5724a4e6a5,0x2294cbaa939b948a,0x635eea4e7c5229f5,0xc94dca729924a694,0xd29a53e24f4a6e73,0x19c522e5229f56da,0xd5486bfd718a351a,0xbfde4aff48693d19,0x919194646e632373,0x1a94a1bd4e1a5446,0xe6f194646e62e665,0x231d191bd13099d4,0xe392d9a48dd2798c,0x8c686f4a88dcde53,0x66a1a9c34288dcc8,0xf5189918a87462ca,0x237462a1e88de88d,0xe88df893e88df8aa,0x530adb4c2b8c50a8,0xd75a91530a3b4c25,0xc4be50ac50848e84,0xda84294a44917a13,0x6a6d426d42477263,0x4290c42948a92fa9,0x2ba158f8b7a948a9,0x4a47917b9cc728b7,0x2435b6bed21afb6b,0xabed28ad551abed2,0x2a43476412451304,0x21084218c6e1186c,0x11845130447a4511,0x29930649a44a66c2,0x4d5464925349e421,0x9431b84f1b04610,0x86878d82411890dc,0x240d8240d8240d8e,0x24f36309c526a777,0x5a94526a8d49a915,0x32a3b49a5b4a0e52,0x9498c64b9ee24f92,0x4794a05ae4c92374,0xc72523248ea459c6,0x491bfb893e45a610,0xc63893e09a530c38,0x93d895d3ea494fa9,0xd2ea51592a353ea,0x8355690d27a331fe]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x4939c92bc13cc,0x939b13fc939a374d,0x324e72924f826793,0x25897127a6d63192,0x46fee4923c218862,0x49861c6237627d5b,0x69f56da4960ea8d9,0x9a7d5daaad85a4f4,0x663f4e719131eed3,0xb4ed25b72738237d,0x253d39ca4531c13c,0xa374a6ed253d25b4,0xa6a8543a53d6b498,0xf49fe1a8271d4147,0xa614fab6d6dadd60,0xe9dd99add5dab758,0x5add492b0d1990f2,0x93fa92fa95831aa7,0x29ca679c98d29a7f,0x727f527f46eaad49,0xcdc94dca72914c6c,0xf25353929a4b4a6e,0x522e6398e556f9d7,0xfa495fe9253bb335,0xfebb57fa495268cc,0x805ce47298f5a769,0xda4dae4af0c6b5a7,0x69da4b6e5230c239,0x72395429b526a39d,0x6b496f4a861a8253,0x82714a69f53bbe75,0xbac1d92b335babb5,0x6ecdd5ba92557a33,0x1f647b847ab07096,0xd1ee126e126e126a,0xb7c24f47b850b850,0xe92d45e138a4d51f,0x84e28f51ea4d47a8,0xf550a6d4de8f526a,0x3d49aadd1eaa14ca,0x8f53ca4d4e28f53c,0xa775b692583ae94e,0xeba576abd616a8d1,0x9aa34ee51f24e724,0x9f049e62cc4c939b,0x13fc927e155c92ff,0x127ab7948c3b18c9,0x73dc49f249ec6324,0x8dfdc9421887127c,0x130c38ce413ea434,0xfab6d4cae3156a35,0x3eaf355690d27a33,0x21915a4aa452924f,0x1304c13052323727,0x892e24f12249b456,0x14a461c529098210,0x88424b860c481585,0x2117f1584e14888d,0xc4a1084c1191b909,0x2120422089216a82,0x2484a2485ee185e2,0x95e2a5152a378915,0x1ba432889273924f,0x948c1b18c973d292,0x4f82679325894923,0xa4f6319246fee24f,0x926d84310e24f826,0x94c30e24f6257e24,0xf46ea4d3eadb4fa9,0xc89a975468d53ea,0x455568cd27a33214]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x4939c8d7c93,0x3aa935b24e6c59b0,0x356c4ff2543c4c7e,0x566c9330c9237f71,0x54c92db248f65c4c,0xf24da99d7aa3f47e,0x8f51ea3d4f324da9,0x959c4cec4be8dd59,0xb12fb6552eb051a9,0xa9512b05d1ac3466,0x4d4848e91d091d09,0x1d0834ea5291245e,0x84da848ee4d2848e,0xa4ae848fe526848e,0x84247725b4290c42,0x94a47917b9cc7237,0x724f49293d19a4f4,0x86d954ba7b46a93d,0xd1a93466428c6420,0x69609fd89fe0cc71,0x3eb12ba7f832099d,0x89ce0cc3309c5891,0xe0c47ec49bcc2676,0x25f843104eb0c27b,0x8269c2b382695469,0xdd21a434ba94551a,0x3554691557a3b4f6,0x8d487ec68ec9cec9,0xcd3fb7db27372695,0x25f45ea3d495ec9c,0xd39d8d0dad642917,0xc927dad6b3948be5,0x6b3ad8b3ac8becc7,0x25b5b696d6da5b64,0xe9dd99a5b5daaad8,0x5a4f46640b64e763,0x4364e69cecb36ca8,0x50ac7464d17b1b82,0x67b5ac9fec67ed63,0x23845f0b591cd91e,0xd950d950d950a136,0xa3933a8bd5ba3f4f,0x68e6c8bec8fd1fab,0x15b6c9d83ab14eea,0xc53bab15db32d85a,0x334664d89fd39a7f,0x3369fd3998f31aa3,0xd33a7f4e698d39ac,0x14e6dc566acd5626,0x658daa94c69fd47a,0xcd4e29c524b0769a,0x9dd3bbbd69abb524,0xb0b4668cc70d0842,0xb14210e4ae9fe584,0x2108d39496d065e5,0x842348526d42a149,0xa8d21496d0a86488,0x6a4add26a7d522f9,0xd24b07522ccd48ae,0xd502c2d48a495568,0xcc76149cd497f465,0x549cdc95d3fb7d52,0x73627b527352b464,0xd4e5392ba7f649ce,0x729ca64b4a76b1a7,0x398e63934b594d2b,0x6d31b076eaccd34b,0xe94d2d6527a331e2]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0xf7,0xbde527cc2374968d,0xfca3d1ba4ff25bf7,0x8e39c5f265f237f2,0x37553e48fc47a995,0x26a37f2b748e8dd4,0x9a4f4de8f526a3d4,0x9a9c7c96d32f132a,0xaf4ca97d1bab3566,0xb0d24971596b0d28,0xc4b846af42cac347,0x6b0d19950890245e,0x2109178842210821,0x68481684c3284810,0x84231088bd061104,0x61104647a2f18df1,0xc1f123f0b5c1c351,0x615fc0ec5e7def7b,0x9c46e8dd1bf91ba4,0xff29ff7b0707c987,0xc8dfc8dd38f923f3,0x899526a3756693fd,0xe56ea4d37e125e12,0x59bfc2694c2abf88,0xdd27a614d28dd49a,0x9355692555a43586,0x9451aa3557a91555,0xa335268cc9e18c86,0x20c8331cc24f628f,0x8320acd90661984e,0x2c48f0e265624de2,0x4b4cec56f086309a,0x547e13ea814cb0c2,0x4f82694969ed3daa,0xf4925b591abd4a2a,0xbd1aabd6a2abd1aa,0xaf46644b24e7249f,0x49e6f4ddc939b13,0xfc939e134c92ff12,0x7a8f94a06de4c962,0x5c49f249ec63248d,0xfdc924784310c493,0xc38c46ec4fa9253,0xeadb492de605b334,0xfad8d55b3549e8cc,0x87e49ce493d86e60,0x9fd89fe49cd1ba63,0xf25fe26751f291b5,0x35f26491bcb9234e,0xc47ec4f7246eaafd,0xc4cf24ce8fd1fa4d,0x47e8f4d2c932a3fe,0x311bb160a4952a90,0xd60b2746a8d560b7,0x7586e0533a332666,0x311fa675526b5904,0xfec49f0623d66190,0x8271827f62a98312,0x5f30c4ae8fd1fa3d,0x47e8f536b136c13f,0xb139e134f148b136,0xaa14ea8ff1049704,0xd2a8d6dab98cec3d,0x3baa34eea8d76aaf,0x8429ed199328a565,0x422840db8ac236a2,0x923f4ce2b09964fe,0x2640d98ac2b111c9,0x30290a0294848fc5,0x223d1409047a9e4,0x4e925b1084c17042,0x31089544e1088224,0x5a925b140502609,0x824309c45a625748,0x222405a3605a47a9,0xdb2b9f47a8d51e9,0xb147ae8d26c29307]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x1509dd54276d3fa,0xa14fe9b52dab74f6,0xb353facd4fe724e1,0xb1b4e2a8550a5f54,0x2a8dd3bfd502a855,0x1a793b29e544bbd5,0xb2ed618a8962ea25,0x91a3b3ae8cc79000,0x2008bc000000010,0x80a0200e0011c800,0x1080e0280a0289e,0x122f000002204000,0x806078cba552ee95,0x4eaa5525a9544ba5,0x50c7e092352c643d,0x64198f6127b12fc,0x12ac13cb20cc7923,0xa91c2714e3062556,0x237f2854cec52308,0x62184e304d298618,0x49f04c68dd27a635,0x5692569a43256945,0x69b135a691555a43,0x5a68cc8ac0000008,0x1405000210000d,0x1007692d8100009,0x1c80000281200082,0x42b01c0709826,0x231040cac0baa6f1,0xef018303a700c380,0x8e34a0401c000100,0x108080381a0,0x200ed26902000000,0x20800108001239,0x11810327039ea2c7,0xac05fc0e8c02fe02,0x28b94a529318c973,0xdc49f248f2940e7c,0x99246e98d38ca491,0xd27b38c9237f7127,0xc951c218c7127c13,0x4a6187127b12ba4f,0x60a8dd31a634fad6,0x53ea4357ab8d1aa3,0x54fa91555a3349e8,0xcc8d484210841080,0x4210942188234804,0x7108200809048611,0x13a88d2011c96406,0x32262e6624e61766,0x39aa6c2e981f98e3,0x8b7909e27884218c,0x6222f3488821084a,0x1888bd1421886911,0x1421888f4d226a84,0xa24da291b98f46e4,0x951b8b9396725438,0x5b46e0f51b9c51a7]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x2108,0x4240a42112841084,0x27412b8902809188,0x88c4722120521092,0xd089d442709c8c5,0x8e4be27231111178,0x918a65160cee0bca,0x6f1ff840b8196ab4,0x37e02a8f5313fb10,0x1c100c13fb20cc73,0x93d897e0b3587fe,0x9e589cd3fc13cb1,0x38e151b0e8e13dab,0x78312ab0e6f142a6,0x7629184310c24f51,0xeab6184e304c692c,0xfec1319b14eeb4d4,0x49394a2b4d46ad34,0x8a1451daa746651c,0x4212d8100501805,0x104f09178108021,0x7e40001f3000420,0x2804f080010,0x108c091fb91af,0x913790c93d277641,0xb7c05c65d083f2a7,0x1f152248bd47a90a,0x6291e45ead1f5522,0x48bf5a84125a9339,0xad26a3f5339f73ce,0x76d3386b56605455,0x80300ed1f50200,0xa03850130003e607,0x68f8800ed000e108,0x208001000,0x109188207be06ac,0x998fb80c781e5806,0x9c0131920200c000,0xc00340000420680,0x80239526d0389813,0x1a0035a00082000,0x40000424620c19b4,0xaa7b52a9314aa315,0x2a9e34aa19f00446,0x68421204c1404211,0x841090260842118,0x8447a21684834349,0xa448308901184445,0xe8e4c8f448f4cca8,0xb1f28f4f5a3d1868,0xf4f0a8b0ca8f4278,0xdba3f3d28fcf3c11,0xfaa181e547f047b8,0x47a99e09a51fc11f,0xacd4aa78d2ac0e5e,0x142aa9826347e8fd,0x1ea3f47a9e551af7,0x47e9e51fa7947aa8,0xd1e9e14de8fd1ea7,0x947ea05269df47ea,0x4d4a7725e94587b,0x1361e91425a3b2ab]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x2529490bb1893d,0x3fb25cf293e24f56,0xf294127a673ef264,0xb12e24f924763133,0xb248dfdc4cf248f0,0x862184f696d30c38,0x93d895d1ba936257,0x4fa9dd3ea4328ea5,0xd51a354fa1f555a3,0x34f68cc940080000,0x4000a0280010808,0x340401da4b6040,0x20000a02808e40,0x208001000e0384c,0x1311882068e06052,0xa94580d78215807b,0xc0251aa924f94a4c,0x6325cf7127c923c9,0x66a7394104c99250,0xb292474e6c4aac92,0x37f4958acd843095,0x7893e09a530c3893,0xd895d27b2de24f46,0xea4d3eadb4fa90da,0x1b29592a353ea9d5,0x5690d27a3324c020,0xe03b47d4080280e,0x1400e00108810002,0x8000084000000010,0x400080000848c410,0x427036e50c81c06a,0xc101c03ce0118be8,0x8001c002000028,0x90004100004220,0x800008340000,0x1000001000108,0x483c46d445fc4504,0x434c480441dc8084,0x6040a52570200804,0x80a72470280e0284,0xc1480a5000041a05,0x3800028420000e02,0x1000000082000,0x40a01882d86cd85f,0x49f90160d16075e0,0x1f1be0200e000080,0x140000420680803,0x949b40e2600e0000,0xa000041000200002,0x1231040d0c104a55,0x27b019f03ff00e78,0x3a2ee0700080480,0x38000084052394,0xae0401da0011c814,0x80070140472e4,0xbe0513c2901c0000,0x8200040a03867d2a,0x97b4aa81d2a93b4a,0xa3352a871e01b1dd]) = true := by decide +kernel
theorem c152 : R 152 7 (p64 [0x40000446050,0x1405014000840001,0xda3ea0401da4b604,0x2001405014090,0x4101c070980701,0xc0709826231040de,0xc0c595321301c704,0x5b010f805e3b0848,0xe842110a94a44917,0xa10e3ea852188549,0x48f22f7398c46ee4,0x9e6ed279892a241d,0x15a2949e2154982d,0x14d927f4e729490f,0xb18c973d248e9ce5,0x282139325894923a,0x7f6319246fee24f9,0x22784310e24f8269,0x49ec1530c3893d89,0x5f893e0a4d3ea494,0xfa90db2ae31c2a35,0x3eba355690d27a33,0x2340000000140501,0x840001084b60,0x280800040001405,0x100010400080050,0x10290917d00c372c,0x2cec29b01bec44ac,0x107c05631e04212d,0x8008400084468840,0x8004200000004,0x1000042200004000,0xa013c200040302,0x487e4876461e452c,0x6e89b9081f02918d,0x9490ec939a739310,0xcc192e7a496d39ca,0x483cfdc99246f2e2,0xa99247623f627b92,0x37557e92474e68fd,0x1fa4d47e8f50dc93,0x4a6547fc49ec4be8,0xdd59a37526b05249,0x852cab054bac957e,0xb054eac370a99d19,0x9408000039000105,0x20000841f9000080,0x40001c05000e01,0x3820004000042a01,0x8865858d85251f8d,0xb6217607fe027167]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))))) (appendSafe (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (appendSafe (cs c104) (cs c112)))) (appendSafe (appendSafe (cs c120) (cs c128)) (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk book p10u3d1 p10u3d2 159 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem c0 : R 0 8 (p64 [0xa045e8bb5,0x6eadd46a0542a2e5,0x3ac9592b254f8b7,0x16acfc59a5b4b62c,0x52da8315e96d04a5,0xb506874568ab2a67,0xaced9f3332665b09,0x992a69eca99431d9,0x4162a4dca812ee29,0xc529893025dce89c,0x33a281cbba053728,0xb5058a314227d059,0xe541627547a53136,0x5dd2e98143a8052d,0x98143a6e52d9d313,0x28644ba014027350,0xa1f12a6e5139cd4,0x27451698144a74c,0x499d31229d4ac88f,0x3b6764e7c4735a77,0xca5986a9f11a22d5,0xbab751a8150ab0d4,0xe22443a9f592a7c,0x428831029352da5b,0xfe96c3ea5b41296,0xd41a5b0f61e4d3a1,0x73e67ccf79ef6c27,0xd4b09f12da50c764,0xc08773121d4c4873,0x31681cc498b36663,0x4d9a1d3161c4db86,0xf36e1b51686b316a,0x7cdb9e53c61a4d9a,0x1d3ca99d0e867402,0x96cc0a2d40260432,0x8633668b50086131,0x2874c4a1d37e17cc,0x4a1d4de624d9a1d3,0x12824d9a1d37e174,0xa29870b6664ec9ef,0x892984a294532e53,0xe1655b85756ea350,0x2a155061552d8535,0x92a7c2884f506a7c,0x26a5b4b612c24b41,0x8e82504a8343aa0,0xc22945486674cc9c,0xf3ded84ce9454625,0x14a18ecb5f086814,0x2083f40e7fd0aa07,0x53ad041e83b072d7,0xc1b835786d7d16a2,0xd0660c5c4b4105e8,0x7541a1d506b7d599,0xfd2aa664d69f54c2,0x674aa9d771650c76,0x4d19a338670cc698,0xd3766ecdd9ff346a,0x74dda07346a750c9,0xa305a0acd1a79346,0x6ec149a304e6ec12,0x9a3046744e89cd3f,0x274c109a303e6ec0,0xea190369bcd99bf0,0x326cd049bf02e6cd,0x4a0d5be635049bb,0x5be83504adf2b254,0xca99df2c2514a2b4,0x32aa61a99c0aa050,0x26044ff9ff42a81d,0x4ea2701e03405a67,0x4ee99c0480744a89,0x512a2700a00d04a0,0x90028256fa092868,0x6ca9a7b2967c4a2a,0x3171675ca19431d9]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x3190f4190663d,0x82bec35f02cb0312,0xc833c55cd0c18595,0x851fd82ee59486c2,0x18860c0c0bc97186,0xafc0b99bb1c678c,0x6589d10a78c289e3,0x6e6ec149e32163d,0x482ae82ae84210a5,0x291227e82fa82aee,0x21282aea2ae59d1e,0xa0aba10e20e8523c,0x55cd0aa4a4789fb9,0xcc6147715f1c257c,0x8295f192a3c41869,0x9e57c1a9a304e3e,0x9ef7bc68f9828e56,0xca3f8cf9472bfe2d,0x7ef103203e2ebe28,0xfe28e5dfc55f8534,0xba95df1c72ae5fca,0x695d29a51cbb94d2,0xf25d785d4df9752d,0xe74c6e8c716e74c4,0xc865096734199d30,0x4274c7f92d13f27e,0x4fcab93f35e4fc9f,0xca5ef789f93f3424,0xfcab93f27ec1fa4f,0xca393ff13f61bf91,0x6f28e59c9f96f948,0xae94df1c72ae5fd9,0xc6147367234636cd,0x18b53463ed0c8970,0xc6124fc83134607c,0x9558c8620c8331cc,0x15f619f832070d90,0x66198302c2af0e17,0x5615de60bbf0e3c2,0x182f267cbac3057e,0x5e4df8d91862c4e,0x687f37e17ce682f3,0x7e064df8f91de2be,0xa34af8f72eea7cbb,0x8f53163ccc5ab731,0x6adcafa8d31a824d,0x1b0f37257c788ef2,0xbe62caf9bb2be635,0x2695f1da604c0981,0x37274cd19d145a57,0xd1e9893126fcc49b,0x31d65dd04a0d3126,0x350398b3fe6ed879,0x8b3fe54ca9a7534e,0x514a2a83566b7ca1,0x986a9f1d239c72a8,0xd56ea34718e161a3,0x7d64ac9592a7c6e8,0xdb67e9352da5b1b2,0x96c6ba5b41296d86,0xab743a874f59eb2b,0x285cc3a436c27f4a,0xca1b28650c764afa,0x4d2be354bb8d3316,0x604c595f31a68cc6,0x8d12be8f505a9f2b,0xe33cdb8cd2beb24c,0x5a1d2be934f18cb2,0xbe324f29e53ca82c,0x639a331a8b5058c5,0x36e6dc619b731a93,0x4dba094f26dcc6a4,0xd3169dcc68c136e2,0xfca99eb11e7cc2d9,0x9d88a554a9953302]) = true := by decide +kernel
theorem c16 : R 16 6 (p64 [0x417d4157715727a,0x4ed055d459d055d8,0x68d055d055caba10,0x4d54a52244fd0871,0x294290c4294a4789,0xfb9cc7147715f272,0x57c7b95f1aa2a446,0x8770b257c219a302,0xa3fe838282aea26e,0xe2cea2ce82d7e386,0x4fcd7a104d505acb,0x5a898b948913f420,0x9391b4291e42b4a2,0xce8f1a327fad6345,0x6f45dc999771ea34,0xc5e97714e1d42b97,0x708270c0990b294a,0x513171672d6e5324,0x57d4ad16b2fa4654,0xe2cea2aee5414e71,0x6f7167517d72b92d,0x6a1a7167516b615f,0x919f2e3a3163ccc5,0x8bb14a22cc487331,0x64bcc583f31a0448,0x25055d055d055d08,0x4294a4489fb896a0,0xaba8ab96747a82af,0xe34682ae82ae5adc,0x48d0a4165428b1a9,0x1e27ee730b194771,0x5f1d257c9595f19e,0x82c5186f0a657c1e,0x9a301e422e2d6e25,0x3a24fa2d6ed16771,0x25d3a0cd1c171237,0x1572d7a322e2e703,0x12e20fa768b79632,0x4258dc40d9ad435a,0x2e7a2e70303023e6,0xf743c4739b719a28,0x4449b70da6dc8e9b,0x70760b40692117d2,0x365f48c96b2de45c,0xb796b2ee67cd096b,0x342454d096b2023f,0x4b797d3865f4c899,0x131244cdf96f1de3,0x944f88745a1ac889,0xf45a0e41580b1c3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk book p10u3d0 p10u3d1 22 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem c0 : R 0 1 (p64 [0x1550acf30a4273b,0x4ed40cf562d15094,0x23085555955507c1,0xd44d1344d1506c19,0x3dcf705cf7734f70,0x54130440f0340b02,0x4079e40500c011ae]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d8
def R := chunk book p11u2d8 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d8 i n := chunkSafe noNext ok
theorem c0 : R 0 2 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp11u2d8
namespace Cp11u2d7
def R := chunk book p11u2d7 p11u2d8 2 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe Cp11u2d8.safe ok
theorem c0 : R 0 8 (p64 [0x40280000300a005,0x7b01400c028015ec,0x301e0040280100a]) = true := by decide +kernel
theorem c8 : R 8 2 0x42c040500300a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp11u2d7
namespace Cp11u2d6
def R := chunk book p11u2d6 p11u2d7 10 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem c0 : R 0 8 (p64 [0xc421a8009a8,0xcb80e0318c601419,0x10007980014421,0xa800909431006318,0xc0a000884200c08c,0x10007b2e0154005]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x24a0781aa099a,0x81e01b4001fd84,0x40b40d108403206d,0x3c0900d3b01e01,0xc4002c0780500d3b,0x2c0a00165c0901e]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x8008,0x80dc0000100a,0x301b822002c0,0x640f62c0901e69ee,0x35fc119e40703c03,0xccc58226300a06e0,0x680501e210803023]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x198b218c462c,0xc06408805080f00f,0x30080418c2218863,0x20880d00f01a860,0x2f4a01402029405,0x14a0168,0x4028000294037]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x10c42000f301,0x68086218406980b4,0x8011309008001028,0x4046000003180046,0x421080b904405c0d,0xc021080262c005a0,0x1180028010046019]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x440084010,0x997001b884204c42,0x1316000010442002,0x20320108400080f0,0x2d20044008403000,0xc80210842101a05a,0x5800b100000040,0x784210842081102d]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x10002300f0040,0x8c03c0108c2100,0xf0042108c03c0108,0x230808c42102621,0x31605a2108131098,0xb02d00313165e20a,0x4409891d65ccd064]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x20004601e0084211,0x8078021184201e00,0x8001180780211800,0x1e0084610807800,0x2000401e108c0014]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x842108c,0x2023108421026c5b,0x1606e21084601900,0x8001180780211842,0x1e0004601400800,0x118078021084601e]) = true := by decide +kernel
theorem c72 : R 72 1 0x210846019 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72)))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk book p11u2d5 p11u2d6 73 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem c0 : R 0 8 (p64 [0x73,0x104000a614a21081,0x24842785290c420a,0x510816110c610084,0x7a01b9350d4a00c,0x6372210a92202843,0x3aa151f268cffb0,0x16ba52c0182c5111,0xa695fa2d49d89f00,0x20a467c4a8030020,0x5863504a80312a63,0x9535014a5280d02,0x9682544a80130953,0x9520294a5294079]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x6301101,0xe6152c6210d401a6,0xa003018c6304350c,0x6a095318049a8012,0xa031a94a5280ed42,0x5280313c2940412a,0x2544a895309512a2,0x544a84d007308003,0x442101a00d300b01,0xa9402f12a612b410,0x58a5108409e621,0xd43180480521054,0xb1a86200c63181fc,0xc60126210de15240,0x31086a0072105490,0xc4102c0318c60b6]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x8403,0xe4218c4a507dd04b,0x81d6e34463429740,0x1213207c0000ad16,0xa0840d8e713e01c1,0x9c0f9a31f27b40c9,0xbf2960141600e819,0xa50004f6a3c1000e,0x8282a01b15000008,0xdb8cf1081a00d800,0x101900a51085288,0x15008880398467c4,0x12a2544002e0ca6,0x318079082a48001c,0xc2a480421a867c0a,0x8816018c630130b9]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x13a275a68,0x94fe82b706054160,0x12881088c6e41580,0x46308404c1900fa1,0x53467fcf682937e5,0x2c08831988403e63,0x21504e6a1a3a1ff0,0x4a3c686fe852e803,0xc2940fae5346bbc1,0x19bf296034160c68,0xc7c9ff3da6fca580,0xb052036000811884,0x20340460a00c6024]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0xc,0xc005004a80000001,0x6800254000018612,0xa254420b000000b4,0x5000000198000,0x680012b400014a0,0x4c80000620001c00,0x95a00000681a00a,0x80000025743144a8,0xc50084a86a000050,0x140000000002540,0x2544a901c4000180,0xe008c0302fa00c25,0x4c00185400021084,0x208824c822084623,0xa61f6605f405a613,0xe615213a00001680,0xa00000034012a0,0x5407505220422,0x3720118c21017054]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x4,0x1008225042311d30,0xfb313512a0ccc27c,0xc2a424c841104990,0x44a084623a61f660,0x7225418984f994f8,0x5198c4378d4210c4,0x12a4050840084a80,0xc0100224141500e8,0x37a000011b719e21,0x318370528410956,0x5294036212a25482,0xa084212a254840a7,0x28206e20322540,0xe84ad01a82940505,0x28a512a2544a8340,0x20002544a84fd280,0xa285412a0d48031a,0x863004a895352805,0x18063528c3cd40c3]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x280f4c6a095a12,0x86302ba00c2a101b,0x40ec149b9008406,0xa09d13ad323e7f41,0xe91947e0b0207660,0x4a6e41e804630840,0xa8006e2102302501,0x884009530340010c,0x4a00c60600760a50,0x8212aca528084425,0x44a904600842544a,0x90814e003e2b48f8,0x3b06e4644fa3f05d]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x108410c0000a,0xc21184208201081c,0x420862b08422108,0x2108423108210884,0x20ac254441184162,0x100215a223e21f,0xa20862232413e0e8,0x2b08420822148842,0x8421088220ac211,0x8841504411841600,0x410ad10fd111,0xf104111df209f079,0x329121a845226a26,0x9a0fd33e2d680fe8,0x27e8a7c26a867cd4,0x12a612b4319f3500,0x30a801001f286e4,0xd407e6a5286e4c6e,0x6821524405086086]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x6310c6,0x218d414a294c6126,0x605d210842088420,0x88608e2948620a52,0xa5210218c6218c4,0x304714a2310c430a,0x5319820760080210,0x800108228046e4dc,0x90021001d8021045,0x1084200842148dc9,0x35800000000,0x42a234623fe208a2,0x48223be91ca584a1,0x21100210802250,0x8c217842108842,0x4842108462104211,0x8490a82208820a5]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x10842,0x2111290a590fe902,0x49854912283c80c4,0x118803182690d413,0x6401a8400490180e,0x993d98ca3cc63062,0x18c13404208cc310,0x44208c2036231040,0xf40310c6304d210c,0x23504d8193031108,0x409601004470e600,0x4014a4067110802,0x2886096220084100,0x8410080250942102,0x48000000124c0018,0x600238001240050,0xc0000003180405b]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x421028,0x9084210842081590,0x15c00310c6304f01,0x6e400300c61029,0x303d884210813911,0x291b090fe9028af7,0x5ee4366114601886,0x218c13c0621bc6e4,0x2182880c094d43,0x19e098c60b9018c1,0x3486100863081198,0x1488421082210842,0xa5218843104430a,0x52188408e3182780,0x8411986208841100,0x84462081e884108,0x407cc68cc13cc134,0xdf9bf314b31b308a]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x210800108,0x2a8844600400a620,0x88010049ec0e880,0xa3c0172210550084,0x2130421084210840,0x6c84103d00421084,0x20aa210842111820,0x320cc0002c000530,0x2c40100000040c0,0x5300016010000,0x5800058800580200,0x4110000000b0016,0x200001000200017c,0x4400852110022484,0x201800aa20084220,0x429084010a80055]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x273467fc4b85b,0x23266c4b83388021,0x802105900840128,0x420ba0008016c401,0x3cf04a2050017c01,0x82a884210042108,0x420460b821059008,0x4213042108420004,0x8484103d0000000,0xf88d1882c882a88,0x8c88cd8972961140,0x2000020003087d8,0x84b88298920882bd,0xa584908801082b8,0x88011242100c005b,0x1082b88462004400,0x8040004201840074]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x1042b443f4447,0xc419c466c827c20c,0x610014889348,0x97e885a883288cd9,0x9f13e12a00003080,0xa4442b4429c42d4,0x418c4faccf89f095,0x108417c440084400,0x2119f100198421,0x5d1084194421083,0x1885237240000102,0x16c8210080ac4068,0x8421082c80400,0x841140010042108,0x1484500000c20000,0x854468c47fc4174,0x4904417d2394b09f]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x410,0xad106d1069134d13,0xbb209f0741584210,0x6d10884248421084,0x420916108c420a82,0x208c20b0108358ac,0x2108842484210846,0x2104211084909310,0x9511046106088161,0x420d621084a108,0x423089006f001400,0xa228498000000,0x210000010400084,0x2005080425104480,0x200841a4022004,0x6100446004020028,0x45610841a4422109,0x2108421108490931,0x8c420a82208c20b,0x615842106710a442,0x1042108441105610,0x8c420a82208c20b0]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x1083888,0x421108490842108c,0x4208422108240951,0x1046105880040088,0xe893b883888ce888,0xc904f83a0000b000,0x820000000042,0x26849800211,0x8014c00580000004,0x1000005804000020,0x6900042108378040,0x8419c001084230,0x840fe20584010835,0x8840108c2102b0ac,0x2108378844212421,0x842210824584231,0x82a08823082d400,0x410ad106b111,0xf106f1119209f07e]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x50006002c,0x12400000398,0x63000009300140,0x500ca15e00000050,0x44000003100a00a,0x820050800c000000,0x104000001cc04000,0x406f00039800c00,0x144c080000000108,0x9c100021180,0x1562210822104221,0x98420884f0a52182,0x38a5208829427c42,0x9084a10886512424,0xc4210942a1882108,0x862091405e220a82,0xca002c0b02c0000,0xa26040002c00004,0x2000002093100168,0x4212a00d0108420,0xe20108c21084404c]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x16002c002,0x8981000000002100,0x1382000423002,0x9444126420892210,0x82210841264a1044,0x208c208e11082110,0x9420884218c22075,0x208861101f8420ea,0x2b08422109210842,0x1188410844212424,0xc4a88823082f0000,0x2c0200014c00000,0x5880100000082,0x2000b0000028824c,0x40002c0000420000,0x2704006601084a8,0x2f000b000002898,0x10000b0000108000,0x9c10018804212a,0xb6000000000000,0xc000c030000064]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x21084,0x5095a182590c4382,0x4260c294c4311825,0x5c4311446284a835,0x2184a98de0f81004,0x2510449004010982,0x3089200042000440,0x804005280561094,0x2108401083a88423,0x88c06f001400000,0xa228498000000021,0x10400084200,0x508842b084221092,0x1084211884108442,0x12424c4a88823082,0xc402008405004205,0x8460084000042111,0x80fa050000511424,0xc000000010800000,0x820004210025c021,0x288222802102c230,0x42108c21088c082]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x56000,0x400088a108020584,0x211844603c000050,0x8a70000000,0x210000010400084,0x20050084c1084a10,0x8421084221044908,0xc22301f442008420,0x8c2110422484205,0xa158421188490842,0x1055118269082108,0x8424849837110461,0x5e8056101401000,0x2228420080220042,0x1184460460842100,0x250842008461088,0xb40001400000200,0x2080000044069]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0xac2108c411242,0x10802b0892118420,0x78102c2300420004,0x5088a0004480348,0x8161180210040008,0x8a108c22401a4021,0x288224800108c200,0x420ea2248001100,0x2010014201094411,0x1801084230044008,0x4211082248411821,0x83a884011044500,0x5610846208921004,0x2308420a11084200,0x8423080224842210,0x402001b802b08423,0x10449084200ac210,0x8841124211842096]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x426084,0x2108421084221044,0x1180270398840108,0x4230842208440001,0x544210802108c200,0x844200481008006e,0x1584211884908421,0x591182790821088,0x4122c0ec44118416,0xe214842508443289,0x2126210a42a18821,0x88620954072220a,0x820c5108c2248021,0x57a080210892000,0x4201842200248441,0x1240118401084490,0x40108402001e000,0x10080111d1109109,0x7107310a9209f07e]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x4,0x2008021080210882,0x1104610042100800,0x8210982108421104,0x2248021184206400,0x401083a88423084,0x8e2058401083a88,0x40108c2102b00002,0x856888f883b883a,0x888c904f83a00441,0x1240108461000210,0x8442004000804004,0x608420ee21004411,0x2b084231044108,0x461080009700ac21,0x8c4112421080210,0x844208821180008c]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x2107b1584211084,0x90842108c4208422,0x1092126212a2208c,0x20c1158421079108,0x8424842108442104,0x8b08462105411046,0x105a805610842108,0x2107b1084611180,0xd400000020856883,0xd888f883c888c904,0xf83f005610842108,0x420f201004200082,0x1004e11823400108,0x420ee00000211842,0x4210378802100,0x420ee01004800846,0x1004001040200234,0x420ee2b084221092,0x1084211884108442,0x91612a2208c20b6]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0xac,0x21083f8844212421,0x84221048b084621,0x541104610580ac2,0x1083e88442124210,0x8422109212621188,0x415044118416c000,0x825d620fe20fa22,0x3e2792413e0e8010,0x800100420fa01100,0x2308022300201001,0x100b0000b0000008,0x40058000009c0000,0x8560008011a41,0x68002000002c2258,0x404118a0004,0x40882020c0e08dc,0xb91098210842110,0x422004230000be21,0x42108422088012,0x2118400100007d]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x210890,0x842140010840100,0x230330000000821,0x5a210e223e211222,0x32413e0fc2058401,0x8438840108c2102,0xb000020856887e88,0x8f8842888c904f83,0xa000020975884188,0x4089a689dc904f83,0xa004200040108408,0x44008c20088c008,0x400440056100421,0x790080210002108,0x1181e440b08021,0x7b1080211842056]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x42112401080,0x2105f48e20000211,0x9f1088008a108021,0x46100421004020,0x168000008215a21,0xfa223e2116247e41,0x3e0f221089008424,0x400208421084200b,0x42303d0840108021,0x83b8840108c2008,0x4420804004408021,0x841bc0200942108,0xf00082108c210420,0x8401084688021082,0xe8046e4dc9000200,0x10c401082204301,0x80258816c860a24,0x108b01040f4840a5]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x2908421,0x1e21488420842108,0x8220a42118841508,0x4118416029084211,0xa2110c4108421104,0x4148419446e4c415,0x1f8882a0831c401,0x846884010842900,0x4100420c66e446e,0x424052108422c429,0x1084108421184414,0x84231082a1082318,0x2c040b0802108710,0x842108423089006a,0x20856887e88,0x8f8848888c904f83,0xc80000000410ad10,0xfd111f108f119b20,0x9f08300000006142,0xaa4442b443f4447c,0x423449cccf89f0a0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))) (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160)))) (appendSafe (appendSafe (cs c168) (appendSafe (cs c176) (cs c184))) (appendSafe (appendSafe (cs c192) (cs c200)) (appendSafe (cs c208) (cs c216))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk book p11u2d4 p11u2d5 224 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem c0 : R 0 8 (p64 [0x35284,0x18c6a5286a10c77,0x686212943fb43fb4,0x69270d14d134d0e6,0xd0eb87298d4a50d4,0x31c9a1a86a60d435,0xd431c331f33867c,0xce1d294a48572e7d,0xd2ea073c67dd349f,0x739a7dde68a45287,0xce19c3a1c3a1f33,0x874387aa1dd38743,0x8677e870e870e8c3,0x867dce59c3a1d3a2,0x73a681ce99d3a1d,0xf38670ce19c33867,0xdcfb9c33ee70dc70,0xd870dc3cc4002862,0x108430a863fa66a2,0x6746639a70d4a993,0x49a188592cd38602,0x40380ea9db45678d,0x34adb39a014224c6,0x1270cc6a1a94a50,0xe1a2938689cea9d5,0x3869a4e1cb33869e,0x4e18030e23a74387,0x400e63866a1294a1,0xc33fa70da89d53aa,0x70d149c34d270ce6,0x9c30021e674c029d,0x338600ce99c33a67,0xc009d33867cce99,0xcb38674cf59eb3be,0x70ce9a073d67ace1,0x9eb39670ce99d33a,0x674d039d33a681ce,0x9a0740e74ce99d34,0xe74dc74ce99d340,0xe74dc74d03a07251]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x63529437a86f,0x50e49f33180fd00e,0xd286f50dea48f9a0,0x530170266a1c9350,0xd4718e1803350e19,0xc371a94a1c939343,0x9272460e9403a70c,0xc631b02386c018c0,0x4686a081601c3a1a,0x8774c6a1c33a6205,0x81431b1431b02a48,0x645294a0a190e79,0x84e1c30364310dc,0x3ba42109e350c491,0x8e0a98090843a603,0x4862194431c33118,0x6e1c931c3386e21b,0x9c15b301902e6a01,0x53a674c40b00c7ac,0xc63d743be7acf598,0x47ae0032287acf59,0xeb3d67acf588f5b0,0x7ace9a07350f59d,0x340e23d6c01907ac,0xf59eb3d639663013,0x301135007d0c0368,0x6c524e40a6450d43,0xd7431cfa18e7d0ef,0x9f7a1df350d491f7,0x3c26450ef9eb3d66,0x39e7ae072d089914,0xa50ef9dfa1df3be3,0xa0659a6a1a870e86,0x32cda528000000a2,0x8e19db3868ad9d9e,0x338602ce1bdf3867,0x34e19d7115a2cd30,0x902273b68ad26aa,0x561a734eb83e98c7,0x74d4318c0350801e,0x8fc68e5e88ae7a9e,0x3a269a1cda3cd0c3]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x1c331c3a,0x800d4e980003fa7,0x6d159e338e854e68,0x150a7003306203a6,0x74c823d6ca1d301e,0xb3d6001eb01cb3d6,0x7ac0402047ad874c,0x47acf5d0f59eb208,0xf5b2823a743d677e,0x87acef9d3a1247ac,0x8c1b431086302f05,0x64208c631894a229,0xa227a1c70532868d,0x7e89e6804c348c60,0x5e6210de100c8310,0x80b484100c831040,0xa2a892e88a687141,0x3acba215a1cda011,0x10e05a620800acc7,0x4c0001fd3b678ce3,0x82542a7340785090,0x84f1d3210e988441,0x104631fd33233229,0x31c73a70a4c734c0,0x343341482700253a,0x674c823d70a1d301,0xeb3d67ae87acf590,0x47ae07acf59f73d6,0x3967acf59eb01cb,0x201023d70a1eb3d6,0xb94f59eb3fb4a124,0x7ac901c2318c08c1,0x98d43ba6a185490,0xc8318c603e420a9,0x2001930a9201086a,0x5102c0318c6114]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x386,0x70c14a1a870c070c,0xe588470ce99fd202,0x87acf598f59c3386,0x70cef9c301cb3860,0x386638670d7298e1,0x8a683b002d301668,0x8070ce188076d159,0xe338e1050a9cd046,0x16463181c9082019,0xb4c20190422cd0,0x7e2019143b744574,0x3c60f50fd10ad0e6,0xd01088318c0ec1c9,0x84631080dcc60126,0xa227a2d1a32d636c,0x6e8bb689e6807c36,0x686318c0bcd4a1c3,0xa18c63868a4e19d5,0x3a671ce19c5386d7,0xce1a793860743b28,0x4a50e1989e3a670c,0x870ce198e19c33a6,0x824f59d53a68a4e9,0xa693a72bce99cd3a,0x606c45016984006e,0xea9db3c671c1,0x9a1539a0642301b9,0x81a9a9445289cea9,0xc7062d7d3c817082]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x34000021801,0xa000e99c30000039,0x6001cb01cb008e18,0xe58340000074ce5,0xc00039672c003967,0x2d0688e99df40e74,0xd03804744e99d11b,0x1318c774c74ce1d0,0xd8a1a86c50d43874,0x31cfa1df350c73e8,0x6a1a877cf9a3d31d,0x331cfa1d3d40e9a0,0x73966a629aa429a1,0x78a50e19c338743b,0xa70e87cce1d0e1d0,0xee9c3a1c33ee77d1,0xed0e1d0e1d1870ce,0xf9cba1c3a1df3a74,0x40e74d039d338743,0x9e70ce19f738670c,0xfb9c3386a38670dc,0x3ee4210442528000,0x88631db322b32153,0x3a7a4e131cd31d70,0xb13088411c131000,0x11c3386035104d1d,0x1d0e69d352b44d34,0x5b748621a60a5006,0x31a80050e1801401,0xcba0294108463867,0x7cc7acf598f5d0c2,0xa1a873cd40fd213c,0x4208842000225044,0x324b31cd329533cf,0x386b2cc854cf5c31,0x8001084706821184,0x221fd232321cd229,0x52381a21b24a70b2]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x164070ce1b8e19,0xc3386144823a70a1,0xd33ee70c070ce19c,0x304e2a1c301d33a6,0x15ce99d320a874cf,0x99c33a6009e74ce9,0x9d30049201023a70,0x10a874ce9ae53a67,0x4cfed28491d32408,0xcc070ce19d30ae03,0x86039670ce9d01a2,0x102386c38620aa7,0xce9ba870cfbd082,0x386c38670e9404a2,0x386411c33867dc42,0x38670c8419a38670,0xce180e1e84238674,0xc2990e1d02882942,0x1a80a50e99a870ce,0x19c339270c1a3860,0x386638670e1e98e1,0x8aa80e19c3a50823,0x8674c070c072ce19,0xd3a00e59c3068470,0xce89c3150f5d0f58,0x8e19c3386411c338,0x681c4238670c870c,0x874460400004f000,0x134e584b0034001,0xd33860000072c003,0x960396011c300000,0x3a672d0380072ce5,0x80072ce5a0d3a677,0xd039d340e011d13a,0x67446d0000034009,0x20000f980074ce18,0x72c00000e580e5,0x80470c0001cb058e,0x99cb40e0396001cb,0x1d339681c474d03,0x88e9e05f08421a87,0x74c4610c408b421c,0x331c330280a1c341,0x270da49d345270d3,0x49c308e70ce69c33,0xae24a4210229c300,0x842128224082208,0xc7f4d1fcc8a4c9f4,0xe184331cd31d70e1]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x2108431,0xbc621c1310c4318c,0x43826f10e19c3312,0xc62508704c639292,0xce4a293bb474fbca,0x9392734e49d714c2,0x13d4278c45188631,0x88704de218e1988c,0x310de318c725319c,0x9452775318515967,0x250a9c97b2256631,0xc17c86f188431c3,0x218229004000c001,0x9d4497445344c674,0xc27d02dd0e6d0eb8,0x85108408a70c4021,0x84205f21a861120,0x62088231fd31fd32,0x29327d386134c734,0xc75c41484205d21c,0x3a188c310c4350c4,0x81b04310c4386481,0x8e1c8572e77cf19d,0xf4fa81c259df39a7,0x7de689b98c60b663,0xa670e86c50d471b1,0x4350e1d0c73e877c,0xd431cfa1a86a1df3,0xee8f4e998e7d0e9e,0xa074d039cba1dfa6,0xa90a685e48427882,0x21044210070c4411,0x9aa99a998e699959,0xd3092642a657a1a2,0x74c070ce19c33a62,0xa1c30b2154540534,0x25ca7f4420b5]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0xc6,0x1800d4eda274569,0x356ba4739adb41f0,0x70ce19d30ae0386,0x39670ce98080408,0xe1b0e18833829420,0x8e1b294a03311c32,0xa82108e19c32104,0xf0070c14a1c31528,0x19c02a0002062630,0x84103405282118e1,0x86530280338c4318,0x1438600501aa0294,0x118e998d430a86a4,0x3d3503fc070c14a1,0x543a60386039670,0xce980e18342386c3,0x862a50f58a870c82,0xa084238670c870c8,0xc12631086f180645,0x9421a80bc018484,0x100c410000a24ba2,0x37a1c50b2b2e8856,0x87368af4438309a9,0x4a08070dd4a02d01,0xc3386201c3386200,0x74ced9ef3c674c,0x319d30ae74d0a9d3,0x39a74d5e89b98d40,0x61002b3b689d26a,0xd70aa91ce6b6d087]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x500000077000,0x10489c476c48a,0xc4934471c4c34873,0x42f001b414a50823,0x86ca50e19d30c603,0x86411c330014a502,0x8a9438670c05800,0x70c80408e1b28210,0x8e1d0e19dfa1c33b,0xe70e8461c3230692,0x8b34d40ea6a1c3a4,0x4332cda00140028a,0x38676ce1a2b67678,0xce18713861cce19c,0xd38675c47281acc6,0xa1c33874118c0fe8,0xa08e1b55387004f,0x7b53386cace186f3,0x86854e1abd102386,0x1a414a5082386ca5,0xe19d30c60386411,0xc331c33920a5280f,0x454a1c33861c4003,0x8670c37900811c36,0x8470e870e1fd0e1,0x9fd3874230e19183,0x8e00c20ed6688003,0xb68ad26ad70da91c,0xe6b6d08d31086019,0x184c20509421a80,0xe40b34358800050e,0xdd115d1268699cb4,0x48f439b46da21660,0xc20003744e76d26b,0x6b0ce91ce6b6d07d]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x2b08420fe2b0a421,0x1084108426403e8a,0xc211084158561484,0x23108213181e4482,0x33870c4411b82135,0x200081,0x8ed891589268989,0x88e3892390e68588,0x3d80000200,0x20001dc023b6245,0x6249a238a20fe248,0xe48661ac00280000,0x3d80040091388ed,0x8926891588e38923,0x90e6859000800000,0x100010476,0xc489c48ac4934471,0xc491c8734314000f,0x6040000000420000,0x820380000840,0x8470c103b67bcf,0x1c0eac03ec0ebe0e,0x688b800a00000000,0xf60200476c489,0xc493448ac471c491,0xc87343040800001d,0xc000014210000700,0x10000000820004,0x2a01876d8754f79e,0x3607961d7e1cd116]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x561304c80811,0x5856130981688c38,0x2217842108842304,0xc108423108210882,0x2305411044108f8a,0xc260842108442118,0x214056132c8cc4c3,0x1c911cb230e08842,0x1188460982110446,0xa822088212b0001,0x6068000000020816,0x1cb000000004201,0xcb058072ce5a0d05,0x8872f00000043960,0x1cb008443960396,0x29e0b03400000000,0x4102c039603960,0xb00e59cb41a0b10e,0x5e00000000108000,0x872c0000844396,0x139108421084221,0x921284214042110,0x4460902108462124,0x25084411c1230e5d,0x44909c6e3846800,0x800000018800,0xe58044001,0x1601cb018e5e8003,0x1cb900e580470cc7,0x2c072c4800004000,0xb03400000410000b,0xe5800000840000,0x72c872f0784072c,0x16028072c872f000,0x846396013e0581a,0x160000001040b,0xe580e582c03960,0xb014039643978000,0x420000021cb,0x3820008463960148]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x50,0x280005048a44,0x89c4d2449a44dbc4,0x20ce1a790b210842,0x1062108443864409,0xc2108e888423a241,0x10e89cb108e99d32,0x1cf168422088744e,0x79d340e74c8c168e,0x988579ba80944eb4,0x515c2f3af22d3cae,0x106e386000076a27,0x6d159e34d2e84e6d,0x107800000000002,0x8008ed8915892,0x6898488e3892390e,0x68588ac260990102,0x2b0ac261302d1187,0x442f08421108490,0x842108c420842208,0x921504411042342b,0x982108421108490,0x8501584cb233130c,0x724472c8c3822108,0x4621242108822485,0x4110441093000704,0x800000008400000,0x10407000010000,0x108c081dbf1e3808,0x1821f81d7f1cd10b]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x108,0x4010440100821000,0x100420886f0887a,0xc8222ef208f590c4,0x206a908401082200,0x872c863fa2200882,0x1eb2088bbc86f008,0x21eb21eb2103745,0x6108422442158526,0x12841084210982b1,0x44158421c42b0a4,0xf968411c30162270,0x4e2204c21c113987,0xc42a20000000000,0x85001ba800059,0xa2008ed891589268,0x84488eb8986b3b39,0xa1d8210842130470,0xe822480250842108,0x9200842008420ce1,0x880221c3108800e5,0x214000000000,0xa59a23b62,0x45623c6210e245e2,0x5b6cece687080001,0xa00000000000244,0x89c4b444cb450bc4,0xdbc4c34e2a790c30,0x1c000000000001c,0x4d444e5c50ac478c,0x49a44b24e29cd0b8]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0xc60108231006,0x3000035004020466,0x184411884118443d,0x62350c6f18c49188,0xc0fb018c62104620,0xc63014035080396,0x4020466104621046,0xa1dd21eb118f598c,0x7f4c6230c4608e80,0xc601082310063000,0x350040204661844,0x11884118443d6235,0xc6f18c49184e0fb,0x300c621046200c41,0x1886301403508039,0x640204681046a1c9,0x21eb118f598c7f4c,0x6230c2d08e82c0d0,0xb00000008201c,0xb058072ec8cc1621,0xcbc0000000021000,0x10e59c10004230,0x464426184210846,0x210e0a0421108411,0x84411bc2f37ff295,0xf37fc2cb3930dfc7,0x143e004110000108,0x400840088438264,0x9664c6652a655670,0xd0d98eb993186d82,0xc0d0000e0000000c,0x401cb058072ec8cc,0x1631cb3ba0000003,0x96011000000c72ce,0x480e580470cc013b]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x2,0x210802688612e221,0x825404210402104,0x437804010e990e99,0x81980318c4208c6,0x18072cd4200e598,0x463d64118c411a87,0x74f588c410695054,0x3189435054312863,0xd743866a08f30a44,0xa60d451eb250f5d2,0x822e9437284818c2,0x1442108420880210,0x44218fe908665602,0x100821eb21eb2109,0xbd00049801a009,0x1000000188001cb0,0x1100001cb018,0xe5a6b000072c0639,0x623c072c023d6236,0x4c8c03188411806,0x208c6018072cd420,0xe5984611a8724f5,0x88f598c72cc46183,0xb0c6318c4218c621,0xc23406a08b3d660,0x5346218e59eb31eb,0x3181a31a01ba0318,0x4208c03180601cb,0x3500611046208c23,0xd62a18ca312420c5]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x1886208064188020,0x804100c637814497,0x445345567ad35d0e,0xbd0e6d1308720856,0x3822178c2108e088,0x4620844210461104,0x6f1bc717c8a7c714,0x4ad1539275fcf6c4,0x24c6210462104704,0xc491082350e49004,0x218e89847ac46218,0xc7f4c69104e0e610,0x842109f108846a64,0x44e44f2473e41266,0x3ae46e61462109f1,0xbc2108421084423,0x55235321cd232b20,0x9131d722610c1300,0xc411886309d018c2,0x6484350e490d4392,0x350801260302933,0xa9319de98c60f831,0x84e80c6710c25482,0x340d43924300c411,0x8803184d9082350e,0x49006a1002448040,0x8d004e232e5318fe,0x98c49185a16c018c,0x6136001a84068804,0x8cc308c61326338,0xf59082330c620882,0x350ef82511882104]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0xc0208c,0x4018c29c0651086a,0x1c92180001a80018,0xc2308189a86378c6,0x3072100221086f08,0x420088210402100,0x100420882208e9,0x90c4206200c60108,0x23180601cb350061,0x1046208c23d62310,0x41446300c4208c40,0x188231082350e480,0xd4200e5900811a07,0xac463d6631fd3189,0x230b42086318c621,0xc6318c7acc0a68c,0x6a50c6210c29406a,0x1eb350c6038c6606,0xd109431887050420,0xa1318c4382625086,0x209f31284a02fa1c,0x9452724e289d93ed,0x7ceb9c94f2725b98,0x9c10828484108047,0x80210042002d018,0xed98f19851984da1,0x53ae639a64c21cc4,0x2104420a110840ac,0xcb44c89ccc6cc265,0x76aed327932e10b9]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x6300841188031,0x800500d401008119,0x861104621046110f,0x588d431bc6312462,0x3040006318841188,0x318c0500d4200e5,0x9008119841188411,0xa877487ac463d663,0x1fd3188c311823a0,0x4000040000010400,0x1c0000400000020,0x800108c091db922b,0x91e3621f9247f1cd,0x1052108284442084,0xdcd04ccb44d074c,0x29d76aed327932e1,0xb42108221084f08,0x44203532d1322732,0x2b331b5dabb4c9e4,0xcb84308421084215,0x8d4c889c907c89e,0x48e7ce19d7237309,0xe210842104021004,0x2000420104208841,0x1086f10863d643d6,0x4211819e0318c26c,0x35004020466184,0x630a701082330c41,0x10461033118820d5]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x108598a421,0x842218824084215,0xc4f0902110443a3,0xc3f2210b47448621,0xd13962a1dfa12024,0x104266210842c442,0x8084438641384211,0xd13a27e44211d120,0x88744e588423a274,0xce9905a108e89047,0x44e9a073a6416882,0x1690000000000018,0x48a4489c4cb453e4,0x491c540e89e42880,0x630ad01884119862,0x18c28c0411880018,0x82311f2800620102,0x330c20822350c63b,0xe6312461384b0421,0xab108421084207e,0x46aa480246a64656,0x415f2c4eb9130861,0x98c6152031082330,0xc4318518082310de,0x1882311f2800430,0xaf201023301e88d4,0x318fe98c49184e13,0x7210841108284842,0x375218862081d996,0x89915998d9856aed,0x5da64f265c21ce4f,0x1084a18c43824142,0x4a10c4311ba90c41,0x566250940734392b,0x44e4a2b15287d76a,0xed3929e4e4ae113d]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x8430c43,0x442108443110240,0x842150c439e24084,0x4110e89cf3f22168,0xe890c43a272e877e,0x848091410a008021,0x8401085f8042176,0x21088c0084460802,0xe44011002009d482,0x9101de803c44217e,0x109c21085038622,0x3002008421000210,0xbd108422300200b7,0x1081610a04008025,0xca09c8224802d1fd,0xad804210bd0081,0x6108161098400842,0x10bb109c211d1108,0x4c108421084221d1,0x1025210421c000b9,0xb700000058e5a3,0x30008200000b1cb4,0x6600084000004396,0x73c00b1cb4660396,0x11d111cb000472c,0xe89eb00b70000001,0x4000100000000184,0x8a4489c471c42d44,0x2cc4dbe89e431400,0x16a0b0000b000001,0x400001639600084,0x3960b0000010e59,0xc1000e5d91980021,0x1cb3a20396011d11,0x1cb3d6016610842a,0x189e120429098210,0x8862704810b31085,0x2208927084411058,0x8a8726841208210c]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x10,0x421000210cb00ac,0x21088c008001005a,0x8802200421084200,0x9d4831102800f900,0x450c000c70010,0x8c018a000046a,0x280be8c452c38a2,0xfd65b10ab18a9c54,0xf221e000c7000000,0x1c00000000000b4,0x423b623c62192217,0xa242a263a714e687,0x300000000018e000,0xac4b44489c4c6,0xc42ec491c4b24e2a,0x790c3001000001a0,0x44002c00188000,0x20000221bc6924,0xb9229951b3a30a64,0x8bce49cd10c00100,0x3800208e0800000,0x41000e00042000,0x42302492e48a6471,0x60b2e4ccfc734418,0x200018a000100,0x1848a4489c471c4,0x2e44dbc430e89e42,0xf00018a000008300,0x40000020000010,0x6124b122911c510b,0x7122f10c1a1cd0ee]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0xd100,0x374000006d8000,0x296688ed891588f,0x1886b8917886cb3b,0x39a1da33c4000042,0x7e76d159e338a35,0x50ab1d38a1182108,0x6680421084c10042,0x1920108420094010,0x842008435c020584,0x26006a880287e0f4,0x8224802750027800,0x638000000,0x214000080007625,0xa2265a263621a624,0x8e25927153c87b01,0x4000000450c018e0,0x2800008001a2000,0x433e80a039a3168,0xb1968cd43ec48ec5,0x927153c892000018,0xe0000000001b8a09,0x89688a0e88658923,0x89649c54f217c000,0x50000000,0xd44b44489c4cb4,0x4c6c491c4b24e2a7,0x90d10084217a0102,0xc2102c2130801084,0x2196010842608421,0x8421081990820e4]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0xa,0xc263073884394422,0x1384661068942b0b,0x82b0a4c1c6280984,0xc138210846212025,0x8442119c3c2271c,0x31118271b8270bc0,0xac2e0842e0842210,0x9010a02b08e8d919,0x89863ba4396481c1,0x140421188480a021,0x10443a273d0688e1,0x8882308574160680,0x700000006202c0,0x39603960b00e59cb,0x41a0b18e59dd0000,0x1cb00880000063,0x9672400396011c33,0x1cb01cb1761584c1,0x856108442124214,0x56132c8cc4c31dd,0x11cb230e08842118,0x8490842208923822,0x3862208c213c0581,0xa000160000001040,0xb00e580e582c0396,0x72d0682c43978000,0x420000021cb,0x38200004231cb00a,0x481000006f800002,0x8420000e00002000,0x104000854030e,0xdb0ea9ef3c6c1c2c,0xa43c39a22c002800,0x6f80000000020,0x91388ed891589268,0x8e3896490e686300,0x421a601084213040,0x1086480421080000,0x8421004210e0102c,0x2130021084011cb0,0x8241124013a8013b]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x1605800b0000020,0x47044a0581605816,0xb02c0b0140b12c70,0x4000000010940000,0x238225000411842,0x720400001e205000,0x108000380800042,0x2080010a806,0x1db60eb3de78d83c,0xd875f873446c0050,0xf1000005000,0x10489c476c43a4,0x4934471c491c8734,0x3400090002148000,0x108000008200,0x423018825839cee,0xb6964df61d7e3410,0xf200240010520000,0x1de000840001c02,0x7040008470c10496,0x39565c11bc1abc0e,0xbe0e688681000200,0xef00042000001,0x800000420008230,0x2476e43b6438e569,0xe391d7f1cd107158,0x5c13203ac561584c,0x2609a230e08843a4,0x4c80e71084c2108c,0x13042108c4208422,0x88ce1f911c31104,0x610aa805610b8213,0x421188224002500,0x421d221084394448,0x2108160088011,0x840111801008011f]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x2b,0x98210ac21088424,0x842b098280ac2b09,0x84c08e5918704421,0x8c4248421104491,0xc13862208c213515,0x842b0a4210f71088,0x424842948798ac21,0x84411048b0a4c1c,0x2241942912470442,0x3108c15044118427,0xe000000000000200,0x208ed8915895c89,0x2688e3892390e685,0xb000000003c40000,0x1be0200000104,0x76c48ac471c49344,0x3dc491c873439400,0x5000000f10000001,0x489c476c43d4493,0x4471c491c87342f0,0x40000000080000,0x2091388ed8,0x915892688e389239,0xe68678ac2609901,0xd62b0ac261302d11,0x8704421ea2b08422,0x1092108421188410,0x8441124704470c44,0x118426c015842600,0x5610846208920094,0x1087a8840158449,0x2100001100210,0x8c20084010080119]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x4000000082000004,0x208fe8913891,0xb88e3887c88eb90e,0x686782c0d03472c7,0xd82c0d591982c4d6,0x580000004100,0x2100000134,0x70400108c0117002,0xc006800b00000008,0x200000002c4002c0,0x1f200100000,0x801a6060340002c0,0x208072c072c,0x72c072c872f0000,0x84000004396,0x70400108c72c0240,0x72c7cc108e8e5b0e,0x5eb0c39672ce59cb,0x39672ce8b0e59cb3,0x9672f0785109cb39,0x67460774e5895010,0x1000000210000,0x7000010000000820,0x42302476e48ae4,0x78d887e491fc7344,0x1442158421084421,0x20210ad611d11188,0x4820422089090844,0x212028504411841e,0x2210a021584c1088,0x4248421305611d11,0x8c4248421104486,0xf08ac2813043964,0x91c13a62208c2131]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x8421,0xa42130470e82248,0x250842108449004,0x2908400084216270,0xc401384238620080,0x2242108440442908,0x4421242508426407,0xf88422088c120429,0x846212425098220,0x8e0919c38622484e,0x3704a149000001fa,0x4000492c48a,0xc4e94487c4404491,0xc87342c8001fa040,0x4200000000,0x82001c0008400084,0x70c104127bcf1c07,0xfc149c0ebe0e688b,0x8008001000080000,0x7e8004132912271,0x3a514e3121b12472,0x1cd0cb0581a00016,0x1040b00e58,0xe582c039672d068,0x2c43978000000004,0x20000021cb382000,0x4231cb00a482c0d,0xb00000008205,0x8072c072c1601cb3,0x968341621cbc0000,0x210000010e59,0xc10004231cb00a20,0x4000000042000,0x82000420004,0x2302076cef9e381c,0x780fb81d7c1cd0f7]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x18c,0x631c9a1c3a1a9c37,0x28774c631c93d670,0xe822cd4e1883d0c7,0x4d039a9031dd360e,0xe9b0774e9a073530,0x74e143a74a429ca6,0x634000581a06000,0x6202c0396000,0x3960110072c16,0x1cb3968341631cb,0x3ba0000e580c72ce,0xe80e580474cc72c0,0x72c5f04210a0214a,0xc21129a248e08942,0x1099220a21088223,0x4810a42808e9d09,0x2128426138223387,0xc23888c128e1f04,0xe16e001004010003,0x800113c000000400,0xc4001c0008800088,0x608a0924b9229910,0x5810391d74c67344,0xa800b00003960002,0xc00580020800002c,0x2c40005a80000,0x100400004010,0x7b82c0b02d62060b,0x2c0b0100d10e089,0x8005816058160000,0x72c9810000b00001,0x800000963820086,0x108e18055400068,0xb0340000041000,0xb00e58000008403,0x960b0000010e5c00,0x72ce5a0d05898058,0x72ce58042300520,0x429084210a02a184,0x4900481084290844,0x9004216741004490,0x210006108400f6]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x18002,0xc0d000001880002c,0x3960000e5804401,0xcb0580001cb018e5,0x9dd01cb396834163,0x1dd058072ce58047,0x4cc03962f6005800,0xd00044400000072c,0x620000000043cc0,0x580000049800001,0xb000c0018000087,0x2c0d03472c7d82c,0xd591982c6d1dd00,0x1c510d000000188,0xd004400000,0x368e4834011c3300,0x4f40021e0b038a21,0xa00000a31df202c0,0xe000000048804405,0x818062042416360e,0xe8000018ee900124,0x23a66c0302ba000,0x200d030000000310,0x72c072c00000072,0xc02200e580e598e5,0x9dd000072c063967,0x74072c023a663960,0x3962b072c85c084e,0x8e5b0e5eb0c39672,0xce59cb39672ce89d,0x139672ce59cbc20d,0x41e72ce59d181dd3,0x962606318e098e4d,0xe1d0d43728774c6,0x38263927ace1d047,0x9a863ef431d33bb8,0x41e6950ee9f3a78d,0x83a681cd43a681e8,0x74e87768776943ba,0x3582210842084220,0xac421cb108868108,0x6c084e2109c3d643,0x8d21bc2218839eb,0x21887ac87ac84129]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x221c1210e4909431,0xdc1118436084208,0x8423a437044311b1,0x109420884218c225,0x88230845c8704872,0x498270c774c724dc,0xf1b9e4424e108474,0x84e18c6e125c3f26,0xe1384250c639e491,0x8870c86e1186250e,0x4918620bb90846c8,0x7049c210c63708c2,0x1c121c9212863708,0xc31304c13063ba63,0xba48608c9d321b04,0x81898a1dd240d4c0,0xac10e090e4908421,0x8c6c1206392421cf,0xc20f27287ccc724d,0x8f1bc4e109431b04,0x3a3841a6260e190c,0x73c8744c4a1c921d,0x1310614008000039,0x60002c0058002080,0x8b8000b10001,0x7200000400800000,0x41d2001170001605,0xa045400710e78800,0xb7002c0b000210,0x100581681030009,0x8100278058168080,0x605a81d300ab02c0,0xb02d62060b02c0b0,0x100d10e08980b02c,0xb588a82c0b02c04,0xe5930260000b00,0x1080000096e002,0x680423860173b5ac,0x44ed6b1cbd6196b5,0x919d8e59cb3a2cb5,0x8e5db08cd079cb09,0x672ce8c1039cb104]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x1,0x842112d0084010a,0x200ac2170423104,0x49004e10042e08c2,0x2480224802200402,0x428561704c8119,0x15856130982688c3,0x822112b13204a442,0x130842304c108423,0x10821088223387e4,0xe188823085405c81,0x271585cb233130c7,0x749a21d1382210b9,0x824621088421d110,0x8421188410844113,0x8725d89c31104610,0xa7805610b8211251,0x846208901005610,0x8421121112020081,0x6118021084610844,0x607e0ac2e7091884,0x484422138481dd76,0x221585c172c47c4c,0x31dd270903822108,0x4621202808442120,0x725d888e18882308,0x5b45617042170421,0x1084e0850158c774,0x872c8744e888e888,0x4231087444744422,0x88744e7bb138642,0x8c2146b5ac47ed6,0xb1cbd6196b5ac72c,0xe59d13a36b1cbb61,0x19a0f39672ce8c0e,0xe9cb0f41585c1085,0xc108442120214056,0x11d1b233130c7748,0x72c9038228084231,0x90140422088744e,0x7a0d3862208c2158]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0xa,0x5123729ca21b841a,0x925c4c5ca7298c74,0x1cac31ce6418e0b9,0x108420084010802b,0x85c108c41124013,0x8021184011240110,0x201001ae210ac26,0xa021088423042b0,0xb82108462104280a,0xc239628130439646,0x1c1108822430784e,0x988823604280210a,0x21204c108842404,0xe10848170423109e,0x1385011cb80fb108,0x8424307844e11cb1,0x409821cb3a622405,0xa3605a1692109839,0xe4bc84270c70cc43,0x488c21084e1eb386,0x612e43488bbce990,0xc4340ee9e1220e99,0xcb218872c8cd1d30,0xa64340e9e8d83786,0x5884c1304560869c,0x321b077c97918421,0x104e1c3a184a90de,0x22ef2209831d3310,0xde230e1b89831dd2,0x28e185121b070d72,0x9b06c0c7901a1010,0x401040b0884a1044,0x21b84311b210c611,0x959046106010843,0x8243ba4250c6e120,0x6212d21c121cf210,0xc6370903120439e4,0x39e63be63be48609,0x49d3218e790e8989,0x43be43a26a1df187]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x42c0,0x8442609039e7e442,0x1385c108c42604e1,0x4050108842404e13,0x8502388a38622405,0xa3605a12a1405c14,0x4c2609c23307844,0x2276264094884c21,0x8c13042108c4208,0x422108ce1f938622,0x8c212c1089c8a02,0x60ac260844212421,0x404c1585c108c420,0x8501409814090c1e,0x115850260872c923,0x8274c44118429f02,0x824de08459066398,0x3c2c8705eb04df0e,0xeb210c6307851085,0x7862077601d80158,0x42e084c108462088,0x7444205842114100,0x440084210844d44,0x2110822404230890,0x11115988444227f0,0x27a2109862120260,0xa161089d93926e21,0x884240e08842176,0x230992104211044a,0x2647688855110461,0xba8ac2e0ac26130,0x4e1187044a113513,0x84c2388a23308344,0xc108423108210884,0x23387e4470c44118,0x426c21605012ac21,0x108a240e089c2608,0x44cc423108213850,0x2384a24302140842,0x404c3a62208c2125]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x84,0x2008582089200842,0x84610042208449,0x42272224800110,0x201001c42108401,0x899881200850100,0x5610b82118822480,0x2708401584230802,0xd089200880100801,0x1900ac2170423104,0x49004e10802b0844,0xd4422104490047f4,0x211840008450444,0x90002200402004a8,0x56114bc123108c4c,0x12477ce288fe8842,0xb0890885f88c2748,0x4909778ac228e50c,0x9b8844212446ce28,0x8fe888b896591659,0x87859110e289729,0x8fe88e28ef884229,0x2210042262411240,0xac217042310449,0x4e10802b084610,0x5a0084514449000,0x2200402004e44228,0xe26409488442608c,0x39e83442b0b82808,0xa2884621042b0a04,0xc130461c11405026,0x9823307844c3a62,0x208c2166108a18a0,0x21404c108842404e,0x1085017042310981,0x384221090c1e1140,0x50260983a622405a,0x3605a13410a02140,0x4280842009c21084,0x50c4490842308022,0x1c510884100800d4]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x1098210802408,0xc2209f008402a201,0x804224b223721c5,0x21c5210f343721c5,0xf91098660842108,0xc427842110841184,0x411bc2c2ff392da7,0xbff0434e4a2fc1c,0x50f8001c00000020,0x800000a88000208f,0xe8913891b88e3888,0x588eb90e686a8005,0x44007000e1098000,0x104003800108,0x208c2824b3de8a,0x607160426075f071,0x4444561304260982,0x1088423042b08e88,0xa02b0ac261304396,0x461c110842310901,0x8441119c3c270c4,0x4118428a01584229,0xa211882248027084,0x2114900844fc4490,0x211840008453c4,0x4900022004020045,0xc4214042b099027a,0x211084968e289c21,0xac224a211884909,0xc2b0a1024e211084,0x960f089c280a04c1,0x889d311202d18fe,0x8b43122114f00816,0x1180210845344211,0x88221d110842114b,0x110e888c221d10dd]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x214042,0x10850150c2248024,0x842115510892008,0x430e820089200840,0x3084400790845544,0x28084431c9248e79,0xf912042108430454,0x312424085010a043,0x12583c224085a810,0xc4862816c4484298,0x1685940000800400,0x400080000024962,0x46e242a238a25962,0x42a439a18a220802,0x408c2008420087e8,0x80201125911b90e2,0x916590eb98e690a9,0x86d0008001000080,0x7e8004132912,0x2713a511c7121b12,0x4721cd0cb10a0210,0x842310449004e108,0x422a621124011840,0x112420084201001a,0x62115310a0211098,0x248e79f913842108,0x4231092138428084,0x424092c1e1138422,0x10e09c1243074c44,0x90b46c6856c02108,0x210042038021080,0x4224b21e321c5225,0x12111322f21c50ca]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x200050,0x1080000000208,0x10800108e18207,0x6cf79e3825181278,0x1d7c1cd102000000,0x1002080000,0x800092588f788f7,0x8928889288eb90e6,0x86c8180209800000,0x10400000210002,0x118185fe7251be17,0xfe0919c93af86821,0xdc00018000800001,0x20800000800092,0x588f788f788e2889,0x88eb90e686f0008,0x1c002042600000,0x41000e0004200,0x4230a492e48a647,0x16047e48bf071441,0x4000000830003140,0xa00000010001842,0x124b123711c51117,0x11d71155a1cd0ee0,0x100038001118000,0x400c4001c0008,0x80008860be0924b9,0x2299263811591d74,0xc6734458004000e0,0x44f00000010031,0x7000220002218,0x2e82492e48a6455e,0x44e4e85319cd116]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0xe000,0xe00000000001080,0x411db1257124d115,0xf113b124721cd0cf,0x200020,0x8ed892688e388ae,0x889c892390e68588,0x1000280001040000,0x18e020a1100021,0x2106102573b69,0x352695b2b250c9ba,0x4748e714e6896000,0x8001800000020800,0x210080008fe8,0x8fe891b88e2889a8,0x8eb90e6874000000,0x1c00000000082412,0x249a249a238e2266,0x248e468216c00018,0x8000008200000,0x200482447bc47bc4,0xbfc44c4475c8d043,0x3c429085010884f1,0x25c3f224085210a0,0x8108c42490214042,0x21092e1e11204221,0x904504490946f09,0x427b29318c973dc3,0xc3261d141a8cd923,0x93ee4a10c1dfc1ff,0x91ed3ef0e330c0e5]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0xc0,0x42600000000410,0x84000846041,0x49c96d305ff0253,0x3af86821e4280b8,0x280984c1384660f0,0x88457c4c8084c210,0x8c13042108c42084,0x22104a91ff386220,0x8c2121108ae8a026,0xac2108842484e14,0x4c1084231092138,0x501409814090c084,0x4209163a622485a3,0x605a138108ad8a02,0x60a02108842404e1,0x405c108423109813,0x8501409826042210,0x4e61d93a622405a3,0x605a13481612b304,0x22c8331cc1e16438,0x325828f877590863,0xc3b281431c3103b,0xb00ec00100001400,0x82000004000000,0x2100823fa23fa2,0x46e22c2228223ae4,0x39a1ee0020000000,0x208000010020002,0x4ae244e249a25ae2,0x27e248e439a1a800,0x1c0000420000000,0x820000010800108,0xc08209392da60b5e,0x4f6091ce4b410fd]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x4,0x2088420844b08872,0xc8421087ac86210c,0x2108443308437842,0x51eb2185290de110,0xc7ac8621049c0040,0x5000020800001,0x823fa244e24,0x6e24a2229e23ae43,0x9a1b200200410000,0x30000100011fd12,0x2712371251114d11,0xd721cd0c50010020,0x800000820100011f,0xd11fd123711c5114,0xb11d721cd0c00018,0x104704000000a0,0x13c2000b38002100,0x211812497246f23,0x8a52565c8ebf8e68,0x8680006000200000,0x100010800000421,0x24b1237116511c51,0x14711d721cd0e300,0x59c00000001000,0x80000a0000410000,0x10492c47bc47bc4,0x58c4514475c87344,0x8422ca2b0a02110,0x98248e79e1138501,0x1631084231092138,0x5682111405014098,0x2604e60844209163,0xa622485a3605a16e]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x4210802b080,0x2058426004200002,0x2004200ac2108c41,0x1240128423089200,0x842010021c264093,0x8ac26591989863ba,0x2d11870442158421,0x108490842108c420,0x8422089238270c44,0x1184250015842600,0x5610846208921005,0x6108401584490802,0x584600842308420,0xe11584c108561084,0x4212421405631dd1,0x1cb230e888421188,0x4908422089238270,0xc4411842276b5908,0xdad6397ac32d6b58,0xe59cb3a2cb58e5db,0x8cd109cb3967460,0x774e587708501005,0x610b821188224802,0x70842114900844ac,0x4490002118401124,0x11002010020c211,0x491584c812910884,0xc12473cfc89c210a,0xc2e08462124270ac,0x28408c8844212583,0xc2270a0281304c1d,0x311202d1b02d0bf0,0xac260842b0842210,0x9210a02b09964662,0x618ee88e59187044,0x2108c42484211044,0x91c13862208c2137]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x8021,0x104460002108a480,0x1600845ac0220042,0x84230802110421,0x8920080400808ac,0x260845ac56108442,0x12421584c1320464,0x561584c260472c8c,0x3822108462104211,0x4491c13862208c2,0x14b0084210040500,0x40b084c102c21000,0x110021005610846,0x2089200940108c20,0x9c210804008e8ac,0x260842b084221092,0x10ac260a02b08e58,0x984c08e591870442,0x108c420842208923,0x8270c4411bc213b0,0x84210040102c213,0x21000011002108,0x421188224802508c,0x20084201001d6427,0x8842608631886910,0xe0909e2609439643,0x10e5998446884a18,0xde21a4438270c862,0x1a445503290d2a38,0xde37857c40410407,0x82058442084421,0x884210442d24a104,0x421084382411841b,0x22b09826408c8ac2,0xb0984c0b4461c110,0x8b48ac2108842484,0x2108462104211044,0x91c13862208c2131]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x4c12842e084,0x42708c3822509428,0x942709447094463,0x42108c420942110,0x8412a82209c61091,0x898260845bc56108,0x442124250a0260a0,0x2b3050130981308c,0xc084211884909421,0x108491c138622304,0xe3784e1571404c14,0x4c2604c23307844,0x22da2b0842210921,0x842118841084421,0x24704e1888230844,0x8561304260ac2108,0x8424842b098280ac,0x2b0984c08e591870,0x442108c424842110,0x4491c13862208c21,0x3a108a78040b08c0,0x10802b0842310449,0x84200ac22484610,0x82e840b084c102c2,0x108a080022004200,0xac2108c411242108,0x2b0842210449084,0x6108400426084211,0x6f11202108020084,0x2008422084411840,0x108402003104cb21,0x110a16108b693926,0xe21088221d13822b,0x842310921084219,0x6230a72104211044,0x91c10ce2208c214a]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x82412292e249a249,0xa238e248e4682162,0x16702000500001,0x800000002080010,0x800108e182076cf7,0x9e38171811981d7c,0x1cd10d0010003800,0x167010476c,0x489c4934471c44ac,0x491c873431842908,0x5010884f125c3f22,0x4085210a08108c42,0x49021404221092e1,0xe112042210904091,0x41124251bc250a38,0x410000000,0x208fe891388ea8,0x91b88e388eb90e68,0x6008501084228622,0x484210802108c200,0x89210884100800ab,0x1080217082248021,0x842108821124010,0x8c2000422de22480,0x21108201001ce213,0x426084260840128,0x421169108422de22,0x4842108421104220,0x8c20089010080101]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x100000bc8,0x140000420000e020,0x10800000820004,0x2a01876d85fcf79e,0x3617d61d7e1cd11b,0x14a45f4561585e13,0x482289e248e08a5,0x210845dc42910849,0xa42108441104891,0xff108c420a82208c,0x2144158421175158,0x52108842484a1084,0xc8171158422088c1,0x22c2b0a421188490,0x94260984e098491c,0x138622304e3704e1,0x6c13042117315852,0x108842484a1084c8,0x171158422088c121,0x8764561784231092,0x1284c1309c270e18,0x88c138dc13858800,0x5000000000000bc8,0x208ed891388bd,0x892688e3892390e6,0x8658008000000000,0x2f2000000008400,0x823b624ae24562,0x49a22ee248e439a1,0xdc00000001670000,0x40004011db1,0x22b124d11c711751,0x24721cd0d5020000,0x4100002ce0000,0x400000a013c20004,0x2302476e48ae4934,0xb9a1f9247f1cd10c]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0x1584c10856,0x1084421242140561,0x32c8cc4c31dd11cb,0x230e088421188490,0x8422089238223862,0x208c213c1404c140,0x4c2604c233078442,0x3062b08422109210,0x8421188410844209,0x163862208c210c00,0x1c00000000800000,0x824ae23b6249a230,0x622da248e439a176,0x167010476,0xc505449344dac45a,0xc491c873428c4c13,0x423022b0a421108,0x4908501305013098,0x1309812187645617,0x842310821304c228,0x9c122c70c4411842,0x9a002000000b3800,0x2091388ed892689,0xb588b4892390e685,0x9000000000000001,0x1000108476c,0x475448dc460445bc,0x475c873436456170,0x4c817f1585613098,0x2688c3822117b132,0x210984211826084,0x211884108441119c,0x3f223862208c214a]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x2b0842,0x1584211084909421,0xa02b0844c088c12,0x2c21084621242508,0x4411c1248e09c311,0x18271b82709f0100,0x10000002100007,0x100000008200,0x42302476e48ae47,0x8d887e491fc73441,0x4521085210842210,0x92e1e112042b4850,0x108441125c109021,0x1884920422108c41,0x87122822484a3784,0xa14215ac210a4210,0x8442125c40a24085,0x690a021088224b82,0x4084211884909021,0x1044620c38914112,0x425118250a880000,0x58000010212a4005,0x8160580000096400,0x1605ac8140000042,0x502c0b0100408e08,0x94c3da00104410a4,0x2c0b02c0b0140b1,0x2dc30e0b02d6002c,0x21001600000,0x2700000002100040,0x842142108470442,0x10b4492042382210,0x846428c288870456,0x10842212443822b1,0xc140a2118843822b,0x1c14226210e08947,0x5088bd21084294a,0x30a89710872a4839,0xe835079cb397241d,0x1c310774e5a0f0d7]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0xac21300,0x2b0842310449004a,0x846444200ac224,0x80010800b0044008,0x4230802100402004,0x7802b085c1098210,0x8c41120012802117,0xb108423122240001,0x840b0044008c200,0x88c00804008f8008,0x80,0x411db1227122b,0x124d11c7124721cd,0xcf00100000002f2,0x80000082,0x3b624ae2456249a2,0x326248e439a1be00,0x2800000bc8000000,0x8244e23b62322249,0xa26d6248e439a178,0x40008000062c001,0x800000420000010,0x800208c09419918f,0x918d95a78e475fc7,0x3441c56130423122,0x1108460942b0b82b,0xa4c31a280984c13,0x8210846212025084,0x42119c3c2271c311,0x18271b8270a98000,0x1040000062c0010,0x80003804e0800108,0xe182092cc4acb823,0x781c581d7c1cd103]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x19d,0x664040000000,0x824ae23b6245624,0x9a233e248e439a19,0x8002800000ce8000,0x8244e23b62336,0x249a238e248e439a,0x178002800000cc80,0x8244e23b624,0x56249a238e248e43,0x9a17800000410000,0x197000420000e01,0x382000423860824b,0x32ab2e08de0d5e07,0x5f073440c5617042,0x1704211084808501,0x584746c8cc4c31dd,0x21cb240e08842118,0x8480a02110443a27,0x3d0688e188823085,0x6016068000700000,0x6202c039603960,0xb00e59cb41a0b18e,0x59dd0000001cb008,0x8000006396724003,0x96011c331cb01cb1,0x7614a45f45615852,0x1304822852248e08,0xac2108c988442124,0x2108422088245842,0x31082a08823084a8,0x561304c817f15856,0x130981688c382211,0x9115842110849084,0x2108c42084220892,0x38223862208c2136]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0x6740001b50,0x1040000000000412,0x5711db122b124d11,0xa9124721cd0db000,0x78800000006,0xcc0410000208ed89,0x158926892688d289,0x2390e68728000000,0xd8800000068800dd,0x40059a2108ed8915,0x892688d188eb88d7,0xb3b39a1e40000003,0x8200000040004200,0x11db122b124d12,0x47121f124721cd0d,0x5108021004610042,0x100876c88ac89348,0x87c891cc73486b42,0xd840108020f60108,0x2408678882ac403,0x5601083590ed9115,0x912690e290d0a474,0x8e438a22227fa215,0x846a442310921257,0x1084604ad9591584,0x2208895c4834e714,0x5611a510cd118549,0x9214f111a3121f2,0x21f21a10d2222571,0x4ff325711c51c900,0x208000280e000,0x420000a013c20004,0x2302492e4e164935,0xfea9393fdf1cd0fc]) = true := by decide +kernel
theorem c400 : R 400 8 (p64 [0xac21704260842310,0x448004a00846dc42,0x108ca88900004210,0x2c01100230802230,0x2010023e0158401,0x5842908462089200,0x9401084200ac2119,0x31088411002108b0,0x8040000423080200,0x421080400a1084c,0x1005610bc2118822,0x48025084210802b0,0x845dc42210449004,0x7f4422c201004800,0x8461004001040200,0x5340802000400000,0x840001404000210,0x104000846049,0x25c9c2c914b149c8,0xebf8e6887884c108,0x42108b9805610882,0x1104200840108c18,0x401200211840100,0x210840200404426,0x842108441088714,0x4200840108c18040,0x1200211840100041,0x800de108421080,0x2115b10845744200,0x9021084230802110,0x4224842210402003,0x785610ac233e2118,0x849084211812ba56,0x4561088220916158,0x43dc434c4615a424,0x8421122411420fe4,0x91c10da2208c216e]) = true := by decide +kernel
theorem c408 : R 408 8 (p64 [0x17842b0bc211a,0x5108842304297879,0x8ac2608422088257,0x9d88bcc37e241944,0xf118704423108c13,0x282208c215413042,0x11a31085614986f4,0x94208421084c1588,0x2209821ae215846e,0xdf2d0823861c444e,0x9c441c3e09cc386,0x21582708421a1258,0x9e350c4310842330,0x1f49638643708627,0x962786ad0c2bc86,0x21c3e30dc9106e1c,0x93861bc863866e1b,0x82e62b084260ac21,0x8842484a1584280,0xac2110446091610a,0x4211884909421104,0x491c138622304e37,0x4e13d05816b2050,0x58160280811c1148,0xb59c282d600000,0x11c1100160000022,0xb000a0084c000,0x801084ead670b6b5,0xac841c195ac816d6,0x55b883ed6b290706,0x472d1c39674581aa,0x158426005610846,0x2089200940108cd8,0x8401584490002100,0x1600880108461004,0x200804008f000a00,0x33a0000000000,0x4122711db11b7124,0xd11c7124721cd0cb]) = true := by decide +kernel
theorem c416 : R 416 8 (p64 [0xa4,0x210a42108442125c,0x3c22408428084220,0x8921204292042310,0x924084421188a089,0x2128de1284b40a00,0x6cc00001421000,0x700001000000082,0x42a09876d8754,0xf79e361bf622fe1c,0xd1160280001b1000,0x11800038000080,0x6e8166980015,0x281d40c3b6c456e9,0x4f1b0deb1d0a6339,0xa266000006c40000,0xa01040000,0x6dacd88623b62456,0x23de23de237623af,0x314e68830982108d,0x7884211284960f08,0x94210a0210882230,0x4810843644cee849,0x942138e090e1919,0xc3861cc44630e1f8,0x4e1671304211ad10,0x8422109212842140,0x4211044609021084,0x6212425084421c13,0x824672822484e371,0xc25e050000356000,0xa1080003800010,0x4100041504,0xc3b6c3aa7bcf1b0d,0xcb0ebf0e688b098c,0x108d38ac29084421,0x2425098213205c44,0xc119821585e108c4,0x2484a1304c2709c3,0x8622304e3704e143]) = true := by decide +kernel
theorem c424 : R 424 1 (p64 [0x400,0x4000000840001c,0x400000020800,0x108c091db922b91e,0x3621f9247f1cd105]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96))))) (appendSafe (appendSafe (appendSafe (cs c104) (appendSafe (cs c112) (cs c120))) (appendSafe (appendSafe (cs c128) (cs c136)) (appendSafe (cs c144) (cs c152)))) (appendSafe (appendSafe (cs c160) (appendSafe (cs c168) (cs c176))) (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (cs c208)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c216) (appendSafe (cs c224) (cs c232))) (appendSafe (cs c240) (appendSafe (cs c248) (cs c256)))) (appendSafe (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))) (appendSafe (appendSafe (cs c288) (cs c296)) (appendSafe (cs c304) (cs c312))))) (appendSafe (appendSafe (appendSafe (cs c320) (appendSafe (cs c328) (cs c336))) (appendSafe (appendSafe (cs c344) (cs c352)) (appendSafe (cs c360) (cs c368)))) (appendSafe (appendSafe (cs c376) (appendSafe (cs c384) (cs c392))) (appendSafe (appendSafe (cs c400) (cs c408)) (appendSafe (cs c416) (cs c424)))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk book p11u2d3 p11u2d4 425 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem c0 : R 0 8 (p64 [0x1aad28d540ad2,0x8d55c4d1aad1aad2,0x940266a011351aad,0xc600e000000a29a,0xac356aadb5aabbd7,0x2dd5aabfb6ab5c5,0xaab5f6aada467294,0x6ab46ab4a35b6ab4,0xa3856aad55c2b550,0x26d55aab65a51aa9,0x9aab556aad55aab5,0x500a0000006aae6c,0xae3db2bb96cefbdb,0x2bc96cafedb2d716,0xcad7db2b691f2337,0x1350cd6e8e14d432,0x154335b31808d294,0x70a6a1bd4350d4e1,0xa86a1a866aa6012d,0x5401b55a529470ae,0x3dc2d8386b0d5c0b,0xbb70afedc2b5f70a,0xda4758c66aa670b4,0x6b66a190a31a94a6,0xd437a86a1a9c351,0xc29a86a1a86e3557,0xad56945528d6dc2,0xbf570b4b61ad6373,0x2eedc2bfb70b1b5c,0x2eb11baa52863355,0xa51aab89a355a51a,0xab85a51aab55a51b,0xe99be80000028a6a,0xadb5aac356ab0d5d,0xfc4d6aafedaad716,0xaad7daab6918ca51,0xaab556ab46ab401e,0xe2406b55a3856ab4,0x6ab46aadc68d568d,0x568e6ab46aad95cc,0xb65a3996cae65b2b,0x556aad55aab556aa,0xe25cd55aab9c4b83,0x7eadb5e8bef726dd,0x5e8bfb7a202de8b5,0xf7a2da4998c6319c,0x2d1aad0d43009a18,0xc66ca6a361351cc9,0xa86a1a86429b29a8,0xd95ccb65732d9694,0x5528e66b0b6da6af,0xbdc9b5f72709dc9b,0xfb7271b5c9dc31ce,0x6ca01db2b5500ad9,0x5aab656aa00db2b5,0x570ad95aab996cad,0xf5beb716aad95ccb,0x7d6fad55b2b7d732,0xd95b2b656cae65b2,0xb65732d95b2b656c,0xae732d95b2b656ca,0xe732dedabb6d6cef,0xbdc9b75726fedc9c,0x6d726d7dc98012b4]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x84c10840864350c,0x408262188d548d84,0xc4520c4350c46c66,0x6c243361218866c2,0xd54cd56b0b6d75ed,0x7dd7c2775f44c1fb,0xad75ee9dd7d691b2,0x318c0f41d98d46de,0x6a1854900c8318c6,0x724208064033308,0x6410801c403228d,0x9e8db68ef68dd5ac,0xb59a3a7a35fa0211,0x7c31a94a1bd4378c,0x6073406f4a1bd437,0xa92335b0620acd46,0xb66a1a866b6d5402,0x9a8d568d55add28e,0x15ddb85772d9db3b,0x596b2e1678b85816,0xe140f8e6d280ddaa,0x98c636040a28c605,0x3435040a29aad0d4,0x6de633651028aa18,0xd8a18d815240321a,0xabdd6aad9daabbb6,0xfad65aab576aae9d,0xaab5f6aa0747248d,0x8484271aa8352188,0x42109e350c4919a9,0x9384236504a4310c,0x4e19aa988c335533,0x55e36f71edbe5ab7,0x16cedbdddb596b2d,0xbdafb6f036362606,0x60c4d405ed95b288,0xdf5c66fa6337da3,0x716fadf4c2a480df,0x5d46fadf5beb7d10,0x1beb9beb657326a3,0x7d6cae6454901beb,0x9abb6d77ed9ddfb7,0x577ed65df82d77ee,0x9ddfb5f77e0648fc,0xc605660526a027a1,0x812d0d8a48c86e2d,0xfe86a37da19b0d0c,0xd868dc4d43524643,0x716ff46e2df5be99,0xb0d24df74e25bdd2,0x8d5db6bab6eaeada,0xc8237faeadd3bab6,0xbeeac0b90fbaf042,0xdc5b781f03ae65c4,0xb6f036e25b7ba171,0x2dcdc3ca16dedadb,0x8baf03205dd7b897,0xa6ebdd5b6f756dcd,0xc3ca16dedadc4b93,0x712dc5e3b896e2f1,0xdc4bd3842e4c00b7,0x1712e4dc9b9f74b2,0x85b8b7f712e25c4b,0xd37a6e25e9bd32cb]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x27884272814c8,0x6221062789e2109c,0x319b7988d4fce2cc,0x4f10940a24310c43,0x18c46a66e10d4351,0xadb8f6b7845adcdb,0x6deeee07c0f6b6d7,0xdadb691cc318cdbc,0xcd95aad0c14686c5,0xd4351aad0cd8686,0x6c346e26a371336f,0xa1a86a3716cadc5b,0x299b0d1b2eb54a6b,0x54a69b8b8d7eadb5,0xd5b7575703dc984f,0x756135d5b5f756da,0x4879adb5b6dedbdc,0x2b8970ad6dd0b856,0xb6e15adbd76e2d6d,0xe884d6b6e15adb85,0x6b6dadb9b857cee1,0xdc4bab712d6de3b8,0x97a6dc5c4b5b85ae,0xade8b857a2f4425b,0xd170af9dc2b7b70a,0xdcdc2b7b25221304,0x210940924310c421,0x8411094a0002219,0xb399b699de99d39a,0x9cd1ac99af99b488,0x691b0928e1486221,0x421086318923108,0x4a7086218863188c,0x37086a1a8dbdc7b6,0xfcc6dc5b3b6fd32e,0x15acb6f6bedbdb48,0xbc18983188431081,0xcc431886f000631,0x86a18c4248c4a3d,0xda535a35fa4276ab,0x44e95868e9e95a44,0xc44d4c42122c2130,0xc11c421084d4c422,0x1082108423041110,0x442108460886f38f,0xf4b5f535f35fc427,0xa2744fd8e458094a,0x10c635084a109433,0x61a1a86351cc8006,0x337d6fb4a51cc90d,0x46aadb5aad356aad,0x7ddfc276ab44daa8,0x456aae9daad69182]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x3183ad1,0xaab5ba1b94371ad8,0x6da48c86dedfe86a,0x355a1b943043a029,0x3228d9439d0d8a1b,0x14919140d6d95b29,0x831d24d9754569c4,0xbdd702eedc4bf50b,0xf175c4ba7712d7dc,0x4c4f22c33556aad9,0x43999aad1b8b556c,0xb436054901aab838,0xb556cad6daab65a3,0x557134101aaba940,0x4e06aa203556aa20,0xd95c7b656dae0,0x5bab6581ed942eb6,0x574ed95afb6589e4,0x3e42709cc06f2355,0x7334312ce2109c21,0xa8e24c4919a990c4,0x350c4082604a4310,0xc46aa470a66aadbd,0xc7b6fbd6e05ddb6f,0x81ee671db6f6bedb,0xe628e310982708d5,0x498311482109cf06,0xd21a86248cd4c862,0x1a86248d821b8431,0xd86aa66aadbdfab,0x6fa5adc5ddb6f81e,0x16eadb6f74edbeb5,0x8d419aab556ab4a0,0x80d94cd568dc5aab,0x65a19b0b55a36f03,0x556ba66aa66fb46f,0xa06aa203556aa203,0x556ba003656dad95,0xc0bbf702d9607b65,0xb2d95d3b656bed9,0x62790018c60d666c,0xad56860d2dc433d0,0xd8a1a86a355a19b0,0xd0cd868dc4d4350c,0xd94cd868d975aa51,0xb8ea94d37171afd5,0xb6bab6eaeae07b93,0xaeeac32bab6beea,0xdb48fa1084260818,0xc8d95aa988e14c42,0x11b098866aa62363,0x3361210866c24419,0xb090d0219b0b6533,0x536cb2f673baf6ea,0xebdafbafa62e4c2a,0xbaf74eebe278ea37,0xd0c2df42fb656fad,0x75b285d6fad95ccb,0x7d6ca16dbeb616cb,0x6fae25b2b996fad,0x95beb776ca165dfb,0x657a2efdb283f77e,0x8ddfb796faeadb2,0xbd16fae4dbeb7d6f,0xadf5b0b7d6c6df5c,0x9b93842df5c9b770,0xaedf5c9b7d726df5,0xc9b770aadf5b0b5d,0x722df5b1b9373adf,0x5b1b636faeadbeb9,0x37271ddbeb93726e,0x3dbebab6fae25b0b,0x8b6fae4db0b9d43b]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0xcd54d4a,0x528d540204c1fc06,0x10018b556aa2038f,0x772d9de4b590f6e9,0xdafc4f0f6a51c298,0xd4a3556b74a35571,0x26a1a8e14549028a,0xa503fd1aa9a8dc4c,0x20514d54d4100c60,0x5e0a0800035571ed,0x55b6b5577ae05bab,0x5581ed55d3b556be,0xd56278f8d094a18d,0x470a001284370c63,0x89421286c50d431,0x8cd9694a38521a8d,0x55fab55a5ad561ab,0x7dc3ed5607b550f2,0xd55d3b55ad631466,0xaa6a528203653355,0xa3716aad94cd568d,0xbc0d55d4a51be81a,0xa880d55aa880d55c,0x3656dad961abbf,0x89ad9607b650eed9,0x5d3b656bed96278e,0x150d4a18c20528e1,0x4d46aad54d41028d,0x75aad28d55c49a86,0xa399a51ad828d74c,0xdf4cdf414100006a,0xadb5aac356aae05d,0xfb816ab03daaba76,0xaad7daac4f1e3a51,0xaab556ab470ad568,0xd568dbdaad1aad1a,0xab71a3556c346aae,0x268d55946cb4732d,0x568d968dc5b2b996,0xcad55aab55712d55,0xcd55c4b556aad4da,0xacbd9cef4715b936,0xeaf45afbd1a62f45,0xd3bd189e4d6d574d,0x543eb650f6d974d5,0x5b2b55712d95aa87,0x96cb86aac6cae15a,0xab896cadddaa8776,0xcae4daabb4d95e8b,0x7709ed55e8b65726,0xd55bbb65c35d722d,0x558f45cab65732d8,0xdb2b5577ed55d5bb,0xf6aa115df82d77ed,0xe5b2b896aaeadb2b,0xd16cad95b2b65c36,0x5836570b06cb0836,0x57a2d95d5bd18eed,0x95d5bd171ed95e8b,0x6570b873ed95e8e1,0xcaa0f18cdbcd46ab,0x421b9421b06a36f0,0x1906318c1d438908,0x20191425086a02b0,0x1840310400028e3e,0x8ee68f268d6430c4,0x7a3a7a35fa44f19f]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0xcd6cc63,0x83a5286f50dea48,0xc86b6dacc66aa1cc,0xd46b66a1a9232294,0xa1824d0dea03b321,0xaa88b351aa889a49,0xaaba8e53856dae15,0xdeb816ea21f07b85,0x74ee15afb8589e42,0xb4a18c61028e319b,0x7d0d410294318d40,0x3551028ea18d8a18,0xdc15240338006aaf,0x75aabef6aaeedb2b,0xfb6aafb5aaba76aa,0xd7daac4f19d319b7,0x98c610a20cc20190,0x6310860190204c20,0x509421a80e4004c4,0x28ee68db68ef6,0x8f7e34c69a3d9a35,0xfa4ff1686aa6318d,0x8a029a3183a9a820,0x355a3553355351aa,0x83703651029a3184,0x368006aaf75aabe,0xf6aaf25beb596aad,0x5daaba76aad7daac,0x4f1a8a51aab556ab,0x4e355a35b6ab46b6,0xd568d568d55b8e03,0x7d1aab89a355a355,0xa355a61aad1b7b65,0xa0476ca0d5b2b556,0xded55aab5573556a,0xae73556aae15ccb9,0xb7a30d5c0bbb732f,0xedccebb732d7dccb,0x6927421084c10862,0x2884373c1b49431b,0x4310c4c18c6240d,0x821b0431306370c6,0x6e2fd5c2d636e2ee,0xdb8c0f70afd5b8ba,0x76e35ac618c6a529,0x4100cd94cd55b2b6,0xf3355101aaba94a5,0x28df40d54406aad5,0x5c49a8d55aab9915,0x2406aae001b2b6d6,0xcb0d5dfb756cb03d,0xb2bed6cae9db2b5f,0x6cb13c7c0cd55aab,0x650e666ab46e2d55,0xb29854901aab8409,0xa94a080d55d4a033,0x355101aab551000,0x6cb0d5b2b6d702d,0xd5b2c0f6ca1f5b2b,0xa76cad7db2c4f1d2]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x9429,0x8421084431042d0,0x982d095470942108,0x5431248135315044,0x15044151b88b8db7,0x8d5f909f0d9f8d65,0xd5b69e3571770380,0xa029c2440a0380a1,0x300a02940008f000,0x50840001c00004,0x2080020280,0x6367636d6367702d,0xd58d658da78d7c61,0x80a0280e0280e028,0x9c1480011e07381a,0x210000400001,0x3804e080020,0x1aa820e3e0ee5b3b,0x6783c983598369c3,0x5f1860280a028000,0x8407014053,0x9c18144e01405380,0xe000020000001040,0x1014031b6b1b3b1,0xb3b7989ac6b2c6d3,0xc6be2f6050140000,0x210340501c,0x5014e7060500007,0x229ae8000010,0x4001054131b6b1ab,0xb1b3bd16eac6b2c6,0xd3c6ae2f842109c2,0x10cd54c461984510,0x84f11b290c43308a,0x211b2b652410d948,0x621b847365236573,0x2d95cdc5b6b677de,0xdc5bab716b2e4db4,0xb716bedc5f98e508,0x4250a42108443104,0x250942109a98a822,0x84e12a8e128426c,0xad9490450446a62a,0x399171b6f1b3f1ab,0xb6184fc6b2e4db4f,0x1ab8ca1842d294a5,0x282035573556ca1c,0xccd55b2b6f335510,0x294a529407a06aad,0x540a9a8d5454901a,0xab9aab557126a355,0x6aae6454901aab80,0x6cadb5b2bbd702d,0xd5b2c0f6ca235b2b,0xa76cad7db2c4f25b]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x501,0x807684a8140701c2,0x80980009303b40d0,0x7084000000010,0x407000010800101a,0xa820d9e0db5c0b75,0x836783598369c35f,0x1910280c0001a000,0x840d01406bae,0x7060713026035a00,0x2080d74000084,0x80d54186dade5,0xb3b79702de5b3b79,0x6b2de5b4e1af8d28,0x8425098210844310,0x427098210854311b,0x8885a12a90d38d12,0x85015044935da088,0xd4c546e226c2db5d,0x5b756c2d5db0b676,0xc2d65d5bc16c2d5c,0x7044210848148422,0x50821084e837b120,0x5013551118d74424,0xa421365a11cc884,0xe139aab1ce0c4e6a,0xa2235313557122c3,0x6dc367726dd70d5f,0xd65e8bc1c3571ea,0x200a000001,0x80003b4e3408068,0x1040401400000,0x4101ce7060700047,0x3536aa2836d83677,0x26dd60d5e0d660da,0x70d5c6480a038000,0x420280e06,0x80a03b4e340a0000,0x820380000942,0x42a020db60d5d,0xd5b758367835983c,0x1c35717621084208,0x40210846aa430882,0x33004710820108d9,0x486111cc88d2011c,0x2037d019b699b399,0xba99b399acbbf6d2,0x66be67e62fe42708,0x4210d43124661144,0x2108d56849209e23,0x552188dc4cc269aa,0x90c43308e6aa46aa,0xe25aab9b7b6d6ded,0xd5b3bef6ded65e8b,0x696ded7db7bf31c9]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x38000,0x4e800013600000,0x9900000400040,0x47800213b9136d,0x13bd13df13571359,0x13d925c513d02800,0x10050000008405,0xed37b0201a000,0x2101006ba000004,0x101c0701ce706071,0x3c2600040355041b,0x6c1b3b796eb06cf0,0x6b306d386be37e05,0x1c07684a8140701,0xc2809c0009902000,0x210000000041,0x1c000042000406a,0xa08367836d702dd6,0xd9e0d660da70d7c,0x61c005000e001000,0x4800000820000264,0x25c0000000,0x80000080000021,0x9c789dc89b389e4,0x89b389ac89b491af,0x8bb814a6f6040100,0x9014e6d60501c050,0x9829014a000025c0,0xe0000a1080003800,0x84000004100020,0x500c6cec6dac6cee,0x5bab1acb1b4f1af,0x8da0140700004000,0x420680a039ce,0xc0e2604e0200000,0x4101c000042000,0x406aa0836d83676f,0x31360d9e0d660da7,0xd7c6040e0010090,0x21014d75b,0xd8100768006ba000,0x420380a035d7383,0x289e14800000820,0x40a038db5bcb67,0x6f2d9dbcb816f2d6,0x5bcb69e35f1ce038,0xc0380a0380a2705,0x2029400093038000,0x840000007009c10,0x1000004200040a01,0x8e3d8ee58f25b3b6,0x763596369e35f180]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x50100401a98,0x1c050140509826a6,0x500006a60700005,0x9a9880003800008,0x4100020180,0xc71ec976c75be6ea,0xc762c6d3e6be3400,0x1006a600000000,0x840501007000d740,0x8007014050144,0xf09a981400008810,0x20181e6dade5b3,0xb79702de5c0b796b,0x2de5b4f9af8d7319,0xf4190663d86e6c7,0x70641ceb20cc31e,0x1e1cabc7831bcb1a,0xdf9d4b8b63b58431,0xc3957caeae186e7,0x70ed6dc7b8717b0,0x20005014000,0x84000340401da6fe,0x400026ba00000a0,0x48002080010ac070,0x1c26098d54107370,0x6cee4dbac1acc1ac,0xc1b4e1af8d281007,0x400000004202,0xe0680806808140,0xe00000000820004,0x20004d7446041cdc,0x1b3baf6eb06b3014,0x306d386be2ec0401,0xa980004000000042,0x68080680c028082,0x784d4c1a00000011,0x20004200042303c,0xdb7cd67d597cd670,0xeb5d7b69f35f1810,0x2800009d0200a000,0x1080003b4dec08,0x680000840402400,0x4101ce6d60701,0xc070982600026a60,0x6aa0839b8367702d,0xd60d9e0d660da70d,0x7c72808000026c08,0x2800000420000ed,0x950201a00002101,0x50000010407384,0x881c0009a989aa82,0xdb60d9dc0b75835,0x7809f83c1c3571a2]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x1144c1084c108,0x4318d8230d82308a,0x2608d849c511bb93,0x66e246ee6c37178,0xe463771426c30842,0x12863609c336f230,0x84343c6c36f6ca43,0x609036090a36fd38,0xf240d8c3732420e1,0xc8d4421084d4c421,0x1084108421084621,0x202109a9a0d01184,0x6111a9b5d112026c,0x2e6dd7b756c2d7db,0xb596c2295d7e856,0xc2d6461000068004,0x1c0000021000050,0x1800000410002158,0x1a0205014000135d,0x1180d8dcdbaf6ead,0x8dacb636b2d8c51b,0x636d2d85af8c5908,0x46c2422898210c63,0x361240cd84902108,0xa236f21286336126,0xcd6c90210cd8fc6,0x6c2dc5ab91bb91b0,0x99b899b0b7714a66,0xc2dc5e391b1b7714,0x6df4866c246c666c,0x246c746e2d75c791,0xb199b0b616ae46c6,0xd8dd295000000000,0x501400084000340,0x3808000400000a0,0x28002080e0380010,0xac0501c2601d4702,0xdb60d9dd5b75835,0x983598369c35f193,0x2108421084350dc2,0x30d8230842361210,0x8ec1886c1246c377,0x2108eac8d5686e11,0xd79b046108d96183,0x60906aaeac86e120,0x6c40d8240d8c3d32,0x418dec7584210842,0x108842484a108501,0x846111824084211,0x884909a988447353,0xa089213b0db70d9d,0xd5b75c3b1c3696de,0xd7f0d645e0842108,0x4210c63608c3608c,0x2108d84842188ddc,0xd8231bbbc3361bc9,0x84250c6c13c66de,0x461086878d86eed5,0xdaa90d8240d82428,0xdbf4e3cd8c3731ce]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x6c7e6c,0x6f1602bdb1c1b1c1,0xb0f9b0b9f838d6c6,0xfc602b5b1c1bcc1a,0xdf9b0b9583876c6e,0x75b1bc56c6e75b1b,0x9d6c2f1db18ab6c6,0xd8db0b636c2e75b1,0xb8d756d8db0b9d6c,0x6e95b0b8f6c6e949,0x4800000080280000,0x420000ed37b0201,0xa000046ba00200a0,0x2080e0380e53,0x6b0389c0380e0084,0x6041b6c1b3baf6eb,0x6b306b30b9786be,0x3720501c00000000,0x21014070340501,0xda71a05000000004,0x101c00008d740000,0x846041b6c1abf9ba,0xc054c1acc1e0f9ab,0x8bb098210bc21084,0x4212425084280842,0x2088c12042108c42,0x484d4c42211a9b53,0x2304e636ba089213,0xb0db70d9dc0b75c3,0xb1c3696ded7f0d64,0x6c44210842108842,0x484a108501084411,0x1824084211884909,0xa988441353a08921,0x3b0db70eb5d5b75c,0x3b1c3696ded7f029,0xc5e0426084217840,0x1084010802308001,0x80477246da477a4,0x7be47c647b266be4,0x6b21fa2108421084,0x43104a1084210882,0x23042109b78a8620,0xb02111aab9a9904e,0x636ba36f1104ec39,0xbc435712dd70ec70,0xda5c4b5fc3fb1991,0x842108422109212,0x8421404211044609,0x210846212426a62,0x111cd4e822484ec3,0x6dc367756dd70ec7,0xf05b7b5fc359178]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0xa0380ed0b10280,0xe03850038006a604,0x420000000,0x820380000800008,0x6041b3c1b6f9bac,0x5ac1acc1b4f9af8,0xbd814a6f60401005,0x14e6d6050140509,0x805014a0000d4c00,0x420000e000020,0x10400080603,0x1c7b1b6b1b3f9bab,0x1acb1b4f9af8d201,0x4070000400000004,0x20680a039ce0c0e2,0x780e020000000410,0x1c00004000040302,0xdb60d9dbcc4d80b,0x383598369f35f17b,0x280040140000000,0x840529bd8100538,0x700001000e0280,0xa536b0289e028000,0x82000403018db5,0x8d9d8e05bcb81635,0x96369f35f1a463a3,0x60b587a0c8331ec3,0x73638383f160b383,0x9d63a3839d6395c3,0xc760a9c39f7b7063,0x79635bf61b9b1dac,0x218861b9c1c6bab8,0x61b9c1c3e1c7c1bd,0x8e88140701da1620,0x501c070a007000d4,0xc0ed000000840000,0x1040700001000,0x100c0838f836df3,0x7580af83598369f3,0x5f17b0280e0000e0,0x840d014073,0x9c181c4f01c07280,0x820380000800,0x806041b6c1c0b7,0x9703015b06b306d3,0xe6be2f6000140700,0x2101407000,0x4103405035a,0x71a0503400009a6b,0xa000846d01b1b6df,0x3756c6d5db18ab6c,0x6d65b1bc1f357199]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x1335b290401762e4,0x1c406cedb5deb7,0x57f6da636b5f7e61,0x70d54d4a005db653,0x5282a3552108d55a,0xab5500a6219aab65,0x776d95dcb677ded9,0x5fdb656d2d9722b6,0x5816d96828af37d2,0x11aab65236531882,0x3480d5542e68d94d,0x4101aaa8c203556a,0xa0101aab556aa00c,0xd95c7b659c6d9df,0x7b65776d95fdb656,0xd2d95afb657e6384,0x610048009426ab41,0x50841180651a8400,0x800180a03556aa0,0x31804d1c7d271d21,0xad1fab6584f47f74,0x6d347ea2b8050000,0x16e0401400000210,0x769bd8100d000,0x100080280000082,0x39cdac0e0280e13,0xe0200201810737,0x6cee05bac1d3c1a,0xcc1b4e1af8df0100,0x1a981005000000,0x840001da16204034,0x400200a00000,0x2089c03808008460,0x41b6c1b3b816eb06,0xb307630a9386be30,0xc0038000005b8000,0x6a60000000353000,0x400042000013b9,0x136d13bd13df1359,0x135913d9235f12d0,0x2800001005000000,0x8405000ed37b0201,0xa000020010050000,0x1040701c0729b58,0x1c4e01c040040302,0xdb60d9dbcb7583e,0xd83598549c35f1b8]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x50100401c0701407,0x10291a405014070,0x1c07014070142619,0xc480004000010000,0x380d54c00081401,0xe0638f638f64db83,0xbb63fb63697ead7c,0x70d4a739ca7298e1,0x5ca73915394c5395,0xa71aa732e65ce639,0xc480d73e96dae55f,0x7b9d6eae55fdb95a,0x66fd5af8a9884210,0x84250a44a104210a,0x2138486aa223042,0x109429365a11cc88,0x4e139aa888c13556,0x39c189cd55c4b858,0x6db86cee4dbae1ac,0xe1abbd178386ae39,0xcc64063c190661cc,0xe1b9b91942c70706,0x41ceb20c72b8661c,0xabc7831bc8bd6393,0x726ea5c5b1dac218,0x861cabe57a202e18,0x72af95e8bb783871,0xb90000018a000000,0xd004000000186000,0x608000000000280,0x389b389b689de89b,0xa89fd89e08a36b57,0x6be2860000000290,0xd568000c30680000,0xa1500a0000017e,0x1000040800039aa,0x8056aa2041ddc1dc,0xb676cf07f70a0308,0xdad5e058c301ae80,0xb381a0000e1000,0x18200281a00002a,0x40000100006a,0xad5400101aa8036a,0xb071f09c6d9db3c1,0xddc1fdc1e0b576be,0x32c000002fc00000,0x735d71a26aa000,0x1ae80006ba200000,0x69aeb8d6cad9400,0x10000d39c1b65732,0xd944d95abb6d6f2f,0xbdbcb756f2fedbcb,0xc16f22f5c9b5f1e9]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x2,0x1084210842109a98,0x842308821084e644,0x21484df5b288826f,0xa46da46ce46be470,0x246b2419eefdb492,0x548a7084d4c426a6,0x26a6210884208421,0x9b0984290852118,0x8d84c2208c2208cd,0x84de6dbe6bfe703e,0x6b2335febaf6d3e9,0x522e400200800000,0x1611000000000,0x4d4c06000026a6,0x30040b52926db26,0xeb2b6b2cfeeaed6c,0x9abb5b9822a00500,0x1920000005014e,0x1500006800001c04,0x80000062800a02a,0x66d0004200e039cd,0xac4d55aa81500a40,0x741b6c1deb816eb0,0x19706d308dafd5af,0x8e9000e000001920,0xa000000,0xc30005d80004c40,0x13b9136d13bd13df,0x14371369149fd1ad,0x7c4e40a538300000,0x5380040040029400,0x140000020000070,0x1000000c100b9,0x300020500881938d,0x8db58ef69bb7563f,0xb65337ead7c66000,0x50a800,0x1c01000003,0x990000a6cb4002c8,0x1ce6d626aad55c,0x2804d55d073707de,0xe4dbac1fdc1b4c1d,0x8b996be34a000000,0x3800028007355a0,0x7000000b,0xf001aab551084e3c,0x4ee44fbc4f244fec,0x4da4431db2b5f14d]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x240,0x48110841a626aa2,0x211a988042508200,0x42010021004204,0x1338f34b533f5342,0x7340f6aaeb4d314c,0xfd45704813042130,0x421108410b424198,0xa722240842118846,0xc223088230882336,0x1161b6e1abbaf84f,0x86b381a2ebdb4e1a,0xb8b79204c1084c10,0x88270cd54c43788c,0x2363240986c6e748,0xddf0345b2b63240d,0x86e2e3c8c83d5210,0x88271dfbbf30cd91,0xbc4902d948621b0d,0xbdabb656ee4c19b7,0x91bbb6507e4361b2,0xc77360d824f0000a,0x501c0008400,0x38000280d4c00208,0x10940d03400084,0x50102809a9d00d8,0xdb6f1bab636b2d8d,0xd6b636b2d8db4f1a,0xf8cc884250a42108,0x443104250a42109a,0x98a822084e12a8e1,0x28426cad94904504,0x4151cc8b8db78d9f,0x8d5db0c27e359726,0xda78d5c624421285,0x210842218821284a,0x1084d4c541104270,0x9547094213656ca4,0x8228220a8e645c6d,0xbc6cfc6aed8613f1,0xacb936d3c6ae3122,0x1094290842908862,0x84a148421353135,0x3a08821384aa384a,0x109b2b6524114110,0x547322e36de3ade3,0x576c309f8d65c9b6,0x9e3571991084a148,0x42108862084a1284,0x2135315044109c25,0x51c2509a989b2b65,0x24114110547322e3,0x6de367e3576c3597,0x8d65c9bc1e357194]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x1000280a000420,0x1a0200ed37f020,0x10000501409000,0x4100021380e0384c,0x131aa820e6e0d9dc,0x9b75835983598369,0xc35f19f000080353,0x42028080,0x38006ba000042038,0xa0280a2784d4c00,0x88100020181e6,0xdade5b3b796cede5,0xc0b796b2de5b4f9a,0xf8d4884213531084,0x221082109026a621,0x3046110421184211,0x8846a681504411b0,0x2f36df367f35ff38,0x1e35975eda7cd9c5,0xa408038000200000,0x210340401ca722,0x400000000410002,0x10002118106db06a,0xeebf37c1acc06bc1,0xb4e1ab8a9884240a,0x421084431042549b,0xd890210982a08821,0x384aa49ce0c4a109,0xb2b6523991504415,0x1cc8b8db78d9f8d5,0xdc9c27e359726da7,0x8d5c6a4882708c27,0x8422086a1886f12,0x44671ca918ddc6b9,0x104e1304421aab77,0x270cdbc8ddcdc912,0x4635581186f36f7,0x1e4931da908efddf,0x9867c8de24816aa4,0x310de935508a4371,0xaabaf378dc24e135,0x3d37f1205a130ca1,0x204213536a635442,0x1108410842118846,0xa68118441184411b,0x2f357f4bbf427f3,0x59c3ad6e2da7cd5c,0x6284813536a63544,0x26a6213084209a98,0x9426a62d09865090,0x210846211a9a0426,0x108411844118218b,0xcf77cd5fd09fcd5f,0x1175d3b69f3571aa]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x10842,0x7084335531186611,0x44213c46ca4310cc,0x228846cad9490436,0x521886811cd948d9,0x5ccb6573716dad9d,0xf7b716eadc5acb93,0x782dc5afb717e639,0x4421084208402108,0x4235521882330047,0x108201084f365218,0x447322348047080d,0xf4066da66ce66ea6,0x1b666b2efdb499af,0x99f98c7109c2109c,0x21a86248cc228842,0x11aad092413c4f35,0x52188dc4cc269aa9,0xc43308a6aa46aae,0x25aab9b7b6d6dedd,0x46cbfd6ded65e8b6,0x96ded7db7bf31d32,0x1084e10866aa6230,0xcc228842788d9486,0x219845108d95b292,0x86ca4c1886c11cd,0x948d95ccb6573716,0xdad9df7b716eadc5,0xacb938eadc5afb71,0x7e639e0000000280,0xa028001080003b4d,0xfc00701000080002,0x80a0353000820380,0x21580a0384c13536,0xaa0839b83676c2dd,0x60ec60d660da70d7,0xc6ac421090610842,0x6a6d4c6a88423088,0x210a421188492046,0x1104431046c0b944,0x7986f909f0d67944,0x5b8dc9e35715a108,0x4a14842148443104,0x250a42109a989a9d,0x44109c2551c2508,0x4d95b29208a0882a,0x399171b6f1d6f1ab,0xb6184fc6b2e4db4f,0x1ab8cc828611800a,0x1069d04603802028,0x405500e0184d95b2,0xb65008d421054a04,0x76aae6daac356aaf,0xd5bec276aafedaac,0x6d6aada5aabf519b]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x21,0x84108042109e218,0x4023884100820365,0x2188234804737d01,0x9b699b399ba99ac9,0xa36bbf6d266be67e,0x6296421082100842,0x10c421bc02384010,0xc21008e6fa0336d,0x33673375335933fd,0x77ee9ccd7ccfcc49,0xcc62188411008310,0x8310c41104621b8,0x4219b1988df44434,0x8c6c51b6d1bad1ac,0xd1febbf6d346bf46,0xcf47e62aa0000080,0x2c21000040,0x8800000000,0x8000402004020a4,0xdb658664dd64d65d,0x4dad935f752fcc54,0xc842108210084210,0x9e210c2348042080,0x2012cd9486111cc8,0x8d2011cdf4066da6,0x6ce66ea66b26adee,0xfdb499af99f98b79,0x842104201084212,0x8dc4862104010086,0x108d2037d019b699,0xb399ba99ac9870bb,0xf6d266be67e62644,0x2108420840210842,0x3652188233004510,0x842138d9486111cc,0x88d2011420080df4,0x66da66ce61be66e,0xa66b2efdb499af99,0xf98c710842709821,0x9aa988c3308a2109,0xe271b290c4712661,0x14423656ca4821b2,0x90c43308e6ca46ca,0xe65b2b9b8b6d1baf,0xf5b8b756e2d65c9b,0x696e2d7db8bf31df]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x863187f91b,0xe90c431bc0320c66,0xfa621040320c4008,0x4100c63025051c7,0xd25ad1ddd1acb7d7,0xfb498b46bf47e62c,0x22159a989a98842c,0x1842135313536a63,0xf442110846a62108,0x42310c2208c2208d,0x8379abfa96f9ddf9,0xac8efd52dc5b4fab,0x68c1108421042010,0x84a371218446c242,0x11be8802008406fa,0x336d33813381335,0x930ed77eda4cd7cc,0xfcc4e48421042010,0x8201086210de0134,0x41008610804d37d0,0x19b699ba99d399ac,0x99febbf74e66be67,0xe626263108231082,0x6a66209041100421,0x9b1b7d11886248c6,0xc51b6d1bad1acd1f,0xebbf6d346bf47e74,0x1f6270210f910b02,0x1ee210884208426c,0x2210846208466c22,0x30890118446a6233,0x6134bd9ceebdbaba,0xf6beebe988e91cee,0xbdb4baf7e6320421,0x841080421040210,0x946e243088d84802,0x1844331be80cdb4c,0xdd4cfcccd64c395d,0xfb69335f33f313d3,0x187a987998ca30f1,0xa37da1877d1b09a1,0x46b6671e6319461d,0xaefddf9866ca8d6c,0xd205df9a86a36133,0x63a3571d6d5ddfb7,0x733fda3fd30e96ee,0x39e8d85cf54cd8c7,0x2b9d77e677e08ddf,0xb63a3ab77f1de8e3,0xc71b8fa3aba35b6c,0x2e2e992db1ba52f8]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x210842108421,0x842308446a62108,0x4213651088d4c4df,0x48e6c96c48dd48d7,0xc94c4844ddfb6923,0xf31391084222a213,0x851088d54821084d,0xc4426c226ca22304,0x21399109b2b65109,0xb2b991365111a989,0xb2b996cb2f673db1,0xc56e4dbab936bee4,0xe98b936d2e4df98f,0x290842104201084e,0x1084218866008410,0x84236573243088e,0x64806fa0336d3367,0x337533f3335977ed,0xa4cd7ccfcc584c63,0x18c621046218c633,0xbf350c4a36111a06,0xa35b318823108235,0x1adbbf350862264a,0x604683bf119df98c,0xe3cc6240c2d0bd99,0x462226310f328d46,0xfb4310da60cca35b,0x338f328c42cc424c,0xa53bf6ee67fb47fa,0x66ef4c39ea998385,0xcad1b8b0c677eefc,0xc33e546b66902efc,0xd435306851adb1df,0x99df82d77f0a3937,0x7eeae8d6c83b8fa3,0x93a35bc373a64b83,0x872cf27884250c62,0x353413de20a42108,0x98c623533489421,0x8862508620f93128,0x4a02ba35b776d6dd,0xcb5b6b23d719cf16,0xd2d6e05b5ba0a33e,0x427bc414846b6631,0x88d4fc3f4d2223cd,0xfc84f1094311a9a0,0x8420663188d4cd22,0x22843107b9a44d50,0x940534535b7bad6d,0xddb5b6ae3ce2eba7,0x6d2d6dafb5b7e63f,0x4210840c9421844,0xc08d2011c4210121,0x1ad908df442011c2,0x8021001380ce3c,0xcdb4cdd4cd64c3c5,0xd3b69335f33f3171]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x1086fe00,0x20004388d8000411,0xa980084000040000,0x1040001c0000400,0x20800100c095,0xf3936d93bd937563,0x5993d9f35f18b210,0x8420840210842788,0x20108410040239b2,0x90c2239911a40239,0xbe80cdb4cd9ccdd4,0xcd64cfb5dfb69335,0xf33f316021084206,0x4a10c411a4023884,0x2324208402384010,0x420033019b399b6,0x99ba99ac9888ba76,0xd266be67e628e421,0x84100842119213c,0x42108b8844250862,0x188d54861108a988,0xc4ceeccee4cd9cc,0xd64c43e78b69340b,0x350515d213042108,0x4f11b290c2238511,0xa40228842108b908,0xdf44201144208020,0x800bc0671e66da6,0x77a66ea66b2e9db4,0x99af99f98c288401,0x842138510842135,0x3108421084611042,0x13551104d948d5c9,0x4b48d9c987c8d648,0x435beb69256d1432,0x108420840210946e,0x243108200802101b,0xe80cdb4cd9cd134c,0xd64c42ddfb69335f,0x33f3114210842084,0x213042108410084,0x236573243088e648,0xdf440101be80cdb4,0xcd9cce04ce04cd65,0xdfb69335f33f3158]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x84,0x2123210841080471,0x840c84278820108,0x4208133486208d20,0x11cd9486111cc88d,0x2011c0f4066da677,0xa66ea66b26252e9d,0xb499af99f98d993c,0x4213de2424218c62,0x35334888f11b2108,0x40c9421886911042,0x50c46a6899a43109,0x39a4475094077453,0x5b6dad6ddeb5b6ea,0x495d8ba76d2d6daf,0xb5b7e63c44f109e2,0x4648494218869109,0xe210943188d4c846,0x4942188620bb2188,0x62509407346b6ee5,0xadc636b6ef656cad,0x8ff1fdadc0b6b71c,0xc67c842138d56862,0x4904f78829084f35,0x5218862365218862,0x70d4312462355235,0x506ed55b7bbb6ded,0x9db8b596ded5e78b,0x696df02db7d051a6,0x2108421042010842,0x138d9486208cc011,0x4421084e36521844,0x7122348045080203,0x7d019b699b3988f9,0x9ba99acbbf6d266b,0xe67e632642109c26,0x866aa6230cc2288,0x42789c6ca4311c49,0x9845108d95b29208,0x6ca4310cc239b291,0xb2b996cae6e2db48,0xebfd6e2dd5b8b597,0x26da5b8b5f6e2fcc,0x77daab5523556aa2,0x365737d30ff6fa4,0x101b291b2b656ca0,0x250406cae6ca6310,0x46901b2b9b2b656c,0xa0d40df5eebbf7de,0xdf5ddb7d7f6df636,0xb7d6d2df5afb7d7e,0x63f2210856908461,0x8426a6d4c7e8842,0x3088210982148c43,0x882910c411b06e3,0x57e563e3bb6c2d67,0x8d5db8b69e56d165]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x8b50c00280e000,0x8536b0004601350,0xa10002fc00008,0x2840a35ba31dd,0xb1dcb26db596b2c2,0x62ca02e16058c200,0x4d40a0000002000,0x118000000045a860,0x35d028001000d740,0xd7400d35d11800d2,0x9c888146e346aedb,0x5bcb756f2d65bc93,0x36f24bdbcbc1756d,0x7c7365294898b1b1,0xb25c6dfc937f949b,0xc92f9324dade6ba9,0x971e6b876379712d,0xc78f964e458de5d5,0xb797524b5bcb897a,0x6e278dce4e45c4b0,0x6b04210042108401,0x12b1080010802050,0x4023bb23b923ad23,0x5923a724a76ab02c,0x8d9c410000000000,0x5000a11800012,0xb0001a0000a10000,0xc2136714,0xbb13bd1375135913,0xa714afa35f14e108,0x5210842509a990c4,0x10842109426a7431,0x24216848a0882168,0x50a0882a284aa371,0x171b6f1baf1acb61,0x75bc6aeeadb4f1ab,0x8c68100020080010,0x22010040000,0x700001000e028de0,0x2800022c620002a1,0x824824db64ef64e9,0xe54e58ec64da5abb,0x5f17b94a5263192e,0x36fe373937f949b9,0xc1cec99279b8971e,0x6b876318f364e25b,0x8f1b9c9b5c218861,0xcac1c6b897a70e37,0x36383c3d3637b1a0]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x2b08a888453c5610,0x84d8c501308df48c,0x135d1584de44de45,0x6b09bcb7726626f2,0x2859e2898de5ca91,0xd489bb91b1b53108,0x4de5a9bbf77e4609,0xbb89bc8850140822,0x31a9bbf111bc89bb,0xb798eeefc16bbfc1,0x19871626ef070eef,0xdd589bb96f014000,0x45a8602945340,0x14900100500460,0x2800008002860000,0x46a0280ae8c776c7,0x72c6b24f5d6b1d3b,0x253b578162f40029,0x4534006b600200a0,0x214514466b600280,0x22d4300052c004,0x140408c02820028,0x1a11a80a029a498f,0x758eed8d5c9dc5d6,0x3a764af6aed7c70c,0xa5800050000,0x5000e11800292003,0x5b000006ba0001c0,0x9c4271,0xe26da26ea26b2227,0x2274e295ed5daf8b,0xd80164010828e003,0x5d01800020080000,0xd740800880000062,0x200002218129a,0x4e3e52d64eee4d65,0xb1dbb963d6aed7c5,0xd40802008437f020,0xa0380a0209e1353,0x2000420a2800070,0x100109a980000000,0x4100020000211812,0x71f2b07277726b30,0x75b298be6be34a00,0x1430141000000000,0x86bae44460000000,0x10d75c8d0c000800,0x69ae88c002b4e46,0x8dc682a3576dade5,0xbab796b2de49bb79,0x782de49fbab6be38,0x2113d113b10ac22,0x722136313631408d,0xf48c135d10856137,0x913796a6efddf918,0x26ee26f221363136,0x32088de5d4b95137,0x96ee4dc4de44d8ec,0xf144d8dbcb9d23a9,0x77eddddf888de44d,0xddbcc7777e08ddfb,0x61231b0bcd13776c,0x6e95dfb8f13772f1]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0xa0,0xa515700000401,0x40429b588c0000a5,0x800a001404080000,0x116a18057c00501c,0x22bb40501dd24c6d,0xac77ac6ea56dd8b1,0xd3b257b576be37a0,0x5000a2b255c00500,0xa00800500000011,0x4300aa800a000020,0x61800010280a03,0x9a31dcb231b25fca,0xd95ac7b2c8b6d5e0,0x58c5000003800535,0x5a014a29a0001407,0x1001a0000e10,0x50002a3550355,0x6ed560eee0d9db1,0xb59835783a784a76,0xaf02c60400001c00,0x3800700026aa0001,0xaea0a3800d740000,0x80006800d59b2b65,0x3426de00034203,0x6506ad95b1b9b6f2,0xd9db1bbb6c6fedb1,0xe416c6f05abb5f1d,0xa000005000a40004,0x1480002105140002,0x1000050140000,0x8200040020021353,0xa018f758d9d8eee0,0xd658d5d93178d7c5,0xd800000a58000500,0x5000e100002aa0,0x3800000000,0x19884d9c4db44d,0xd44d6445444e9c52,0xbdabb5f156000000,0xaa800a000,0x54c000000026a00,0x4000002fc00009,0xaa83113bb13b9136,0x71359114f13a714a,0x76af02c5c800d000,0x1400034000140,0x284d5400000a980,0x35d0000a00000,0x17884e3c,0x4db44ef44dd44d64,0x4e9c52bdabb5f18e]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0xa0280800000,0x500001080e0280a7,0x3830289c02808001,0xc040002100000104,0x814031b6b1b3b,0xb4b7989ac6b2c6d,0x3c6be30a00010050,0x500001080a537,0xb02000038080008d,0x7400402407014053,0x9c18144f0a400000,0x4100021500c6dac6,0xcec6b2e4dbab1acb,0x1b4f1af8df014050,0x14000042068,0xa0380a029ce0c0a,0xe02000235d10,0x104000854031,0xb6b1abb0b3bd16ea,0xc6b2c783c6ae30c0,0x70140538b2814070,0x14260140528002c6,0xa1080003800,0x80000004100020,0x500c6cec6dac6cee,0x5bab1acb1e0f1af,0x8c30140501c0501c,0x51382900058c0e7,0x340000420380040,0x1000a001c0270,0x400080d541071f07,0x72d9db3c1c0c1acc,0x1e0e1af8c8014050,0x1400000000042038,0xa029ce0c0a2700a,0x29c070000100000,0x8200040a018db5,0x8d9d8d9dbcc4d635,0x963c1e35f17b0280,0xa00000000001081a,0x280e0280a738302,0x800038000114d740,0x8200042a098d,0xb58d5d8d9de8b756,0x35963c1e35717c00,0x5640000000001c,0x14b0000a000000,0x18a0001,0x4003840003400014,0x384d941e884db4,0x4ef44dd44d644584,0x4e9c52bdabb5f1bc]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x31d1b0c1c0c0c0b,0xfb20cc730dcd8e0e,0xfc5bc969839d63f,0x1747073ac72b878f,0xc2cf873ef6e0c6f2,0xc1bfc752dcd8ed61,0xc430dce1fc1bfbd,0x1861cac1c3b6f71f,0x70e414070240538,0xbe81407014260a40,0x528002f60538bc80,0x50840001c04000,0x2100000104000814,0x31c7b1b6b0b9b81,0x6eac6b2c6d3c6be3,0x40050240739bd814,0x70144e0a40017b0,0x39c0768bb8000108,0x200a000420000,0xe01382000406aa08,0x38f83b92e2eb60f2,0x60d660da70d7c6ad,0x4a2f2e7177729926,0xe6e93945d5ca649c,0xed2b127398c70ae7,0x3ef74b7c25702eed,0xcfce973eda5d0ce9,0x1420281206800002,0x40000420380a035d,0x73830289c1481ad0,0x1ae81ae800210340,0x8200040a038db,0x5bcb816f25b5bcb8,0x16f2d65bcb69e35f,0x1b41285210842148,0x4431042d0a427095,0x4939c18942109826,0xa741124d74426aa6,0x238915044151b88b,0x8db78d5f85ade8b7,0x5e359756f078d5c6,0xb98e8d85ce05c605,0xbd906639873ec707,0x7e2de4b6c1ceb1e,0x6ba392b073ac72b8,0x78fc2d70637960dd,0xe3a973ac76b08621,0x872af960dc1c6bd1,0x861cac1c3b6f71f0,0x70e40a0700080480,0x380000840535d6,0xf60401da001ae814,0x800701406bae7,0x60513c2901c0000,0x8200040a038db5bc,0xb676f2e05bcb816f,0x2d65bcb69e35f1dd]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0xa000c580000,0xc480000000030e,0x163010000,0x8277226da277a2,0x6b227be26b227b24,0x6be28400000e4000,0x41480e7177001c00,0x14000800d008002,0x94003804e0800109,0xaa820f76143db1d5,0xd838184e98369c35,0xf16d020004000040,0xa000420210dac0,0x500001000840000,0x4002004000041,0x18126db2a1f2a1f2,0xabaca5726d3e6be2,0xd6070140538be814,0x701426014040000,0x30e0500001080003,0x8080004200000208,0x102806367636d6,0x183702dd58d658da,0x78d7c62c0a537b02,0x80480a736b0280,0xe0284c1480a50000,0x30a0538000284200,0xe0200010000000,0x8200040a018e3d8d,0xb58d9dc0b7563596,0x369e35f1be001400,0x2800400120014000,0x82000061c000185,0x70000000001,0xa0004201,0x4e3c4ee44d9c460,0x44f244d644da48d7,0xc6680a0280052800,0x700021480e0280e0,0x2140701426014003,0x800429b580021000,0x104000854031cd,0xb287b0bfc1bab274,0xb1b4f1af8c988424,0xa42108443104254,0x9bd890210982a089,0x26ba2120521384aa,0x49ce0c4a109b2988,0xe6454110546e22e3,0x6de367e357726dd7,0x8d65d5bc1e3571c7]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0xa003400000010,0x8004200d74041000,0x20035a0000210002,0x1180d8dcdb796ead,0x8dacb63326d8df6b,0x63c0be6be2ce0003,0x400200e028000084,0x380a035d028000,0x1040008005034280,0xa000084d940d8dcd,0xb796ead8dacb637d,0xad8cc8b636d2d85a,0xf8cb08426c621585,0x1363140422108c1,0x685090ac26f2d8cc,0x988462118872a2d0,0x844111b1b6172a26,0xc767e226c6d8cc88,0x9bb89b191b091bb8,0x9b189b191b091b09,0x18d85e68b5070edf,0x4446c626ba671e26,0xba4ec04000002000,0x50140008404001a0,0x200ed37f02000100,0x501406ba001040,0x800701c26098d5,0x41073706cede5bac,0x1acc1f6c1b4e1af8,0xd50100700004000a,0x210100703404,0x14070a007000050,0x2080010000109,0xaa820e6e0d9dbcb7,0x58359818f8369c35,0xf17b108481353135,0x31084421042409a9,0x8842118846a62168,0x4816850328483088,0xd4c46110466c22f3,0x6df375f357f3596c,0x2eb5d7bc1f3571a4,0x280040140018b02,0x80000840529bd810,0x1c04000200100,0x9014e6d60501c050,0x9829014000082000,0x40a018e6d8d9d922,0x5c0b7563596369e3,0x5f1c802000401400,0x1890280000840528,0xbe8100001c040002,0x14e2ca0513c050,0x1400008200042a01,0x8db58d9d8d65c0d2,0xb618d6369e35f1a0]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x1400014000140428,0xca800210000d000a,0x200010000528002,0x80a0394dac00108,0xa020521353a018d,0xb58ef58dd60ec58f,0xb58da78d7c6a4000,0x501404000210,0x421bf800a0200,0x100005014040004,0x100020014040a426,0xa74031cdb1b3b1dd,0xc1fdb1f6b1b4f1af,0x8c781086fe002000,0x438ca80001000840,0x4000000840001,0xc000040000002080,0x100c093b9936d93,0xbd937563fb93d9f3,0x5f17b000005000a4,0x2148000210dfc,0x2000100005014,0x820004000042,0xa018e6d8d9d8eee0,0xfed8d5d8da78d7c5,0x980e000000000000,0x840d001a0015a000,0x200008035d01040,0x80000846041cdc,0x33eb796eb0abb07d,0xb0c0be6be2ba2b0a,0x210ac21404c1088,0x42304e1585013631,0x5ac2859f8899031e,0x26ee2811b089bb92,0xd4c4c9084621188,0x73e2708441118d4c,0x50140982608cc373,0x1398ed5b28890168,0xceac5a2290014006,0x80a0214dfc0010a4,0x29400280020800,0xd0140429bf800210,0x140d00021014040a,0x426a74031eeb1ddb,0x1abb6384ac7dac6d,0x3c6be35e04010042,0x1bf8100501c05010,0x2909a981000210df,0xc000380010800000,0x2080010000108c,0x938f93b993bb935,0x983ad9369f35f195]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x29,0x4e0c080200a0380a,0x1300a00000029c00,0x840001c04000400,0x104000814031,0xacb1b6b1b3b996ea,0xc6b2c6d3c6be2f62,0x609826098210ac21,0x8842484a1379130,0x501304c83951308c,0xc38f137713050159,0xbb89bb89866608c6,0xf221084621242508,0x442124d4daa888c1,0x38de13877c080380,0xed1a10200e539102,0x200000002100,0x4100021000,0x2118106af06dadc5,0xbac1acc0cec1e0e3,0x4d8b18008001c002,0x410000000,0x80000800000019f,0x80138f13b9135,0x713c91359119b136,0x9235713f0380e000,0x800000008406ba0,0x7034070000000041,0x2100026ba2302,0xdb60d5dd7b75835,0x981998369c357154,0xd19fd37f769da741,0x9a769aeb5d737166,0xb50d6b508371d357,0x6dae05bab9d6b2e7,0x4cbb9d6d2d5daf89,0xc8a0280842808501,0x3042210901384de4,0x501363140506c6e7,0x450241b0b8f1084d,0xdc5c108c42604e10,0x8842430dcc4ddc50,0x2608dddb28890168,0xd81687358e8dae99,0xd6ee66e0e8daeb77,0x661aee18dddf8b77,0x1aeddc51b77746dd,0xcccb9d32edddd1e2,0xcbc476eedddbbb77,0x6eedddbcb1bbb776,0xeeddf0dcdd9b776e,0xede60dbecbb77216]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x401,0x4000000500001080,0xa537b020080480e0,0x280e0284c1480003,0x8080004d74000000,0x4100021500c736c6,0xb2c6cef45bab1acb,0x1b4f1af8d7014050,0x14000042068,0xa0380a029ce0c0a,0xe02000135d10,0x104000854031,0xb6b1abb0d2bd16ea,0xc6b2c783c6ae30c0,0x401c000100000001,0x8080381a0200ed3,0x8d02000000002080,0x10800135d118106,0xdb06aeebdbac1acc,0xd1c1e0e1ab8b900,0x2000028009000,0x4100000010000000,0x200000004000021,0x9c789dc89b389e4,0x89ac89ac89b491af,0x8a4014a6f6040100,0x9014e6d60501c050,0x982900000014e000,0x210000701000080,0x4100021500c,0x6b2c6dac6cee65ba,0xb1acb1b4f1af8d20,0x40240001c0000,0x4202a4dec080000c,0x28001000e028127,0x3830289e1480e000,0x4100021501c6dbc,0x6cfc6b2e4eb2f1ac,0xb936d3c6be354000,0x4000a02800108,0x680803b4e3408,0x8d74000014090,0x41000e10ac0701,0xc26098d541073706,0xcee4dbac1acc1acc,0x1b4e1af8d5010040,0x14050140413c26a6,0x20084014000102,0x1000033e00008000,0xa013c200040302,0x4e3e4ee64d9e4f25,0xacb599369f35f18b]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x214dfc0,0x5000e0000a23631,0x80690001ab000,0x21000034e000042,0x4ac04f080010,0xc0f4bbf3b9f3bdf,0x5376b2d65ecbd9f3,0x5f1a810a02108423,0x10449004c10842f0,0x84011a7118401004,0x2008025080471e47,0x72479246b2475a46,0xd266be46ce2a6040,0x180768d48100d01c,0x501c2809a980069,0xc08d37f00340001c,0x26a6200000000820,0x40000426aa0836,0x784bb702dd60d660,0xeb60da70d7c6dc08,0x300002000000021,0x340403406ba0501,0xc4c09a9800000004,0x4080010000109aa8,0x30db5bcb676f2e05,0xbcb596f2ff5bcb69,0xc35f19a000000000,0xa028001080006800,0x70100008000280a0,0x35d0008200040028,0xe1304d4e80836d8,0x3676f2dd60ec60fb,0x60da70d7c6180000,0x5000a00082000,0x5000,0x400080009c789dc8,0x9b389e489ac89b38,0x9d391af897800000,0x1405014050002100,0x768d08100769bf,0x8100008005014050,0x24001040701c2609,0xc0701c26098d5410,0x73706cee4dbac1ac,0xc1acc1b4e1af8e42,0x1084294a449a9a10,0xe34285218854948f,0x3537398c6b6e6e6d,0xb5b9b677a6dd5acb,0x596e6da5dbb5f137]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x200050,0x1400084000340401,0xc040002000005024,0x1040008560380e,0x1304c6aae041b6c1,0xb3b936eb06b306b3,0x6d386be31e290a4,0x260982931b98a547,0x1266b64971c58912,0x6d62148529098210,0x88624b8e2c481084,0x6c442122441124e1,0x8526131151c2989,0x21204220886bc5aa,0x36f112522784a209,0x6c66c5b1b8b83638,0x36383616e2d85c5c,0x1c8b6383636f2de4,0x97c1d5baf6c2f360,0xf55b1b636c2d8db0,0xb9d74306db1b916c,0x6d8dceb9d6c2ebdb,0xb9d78ed8dc8bab0,0x9ad8db0b9d78ed85,0xe9b6374a4bec640d,0x7c18e2e0cc399c37,0x363838320e55cec1,0xb6418e570cc39578,0xec6d7063cd6f24b5,0x8e4dc9e1c5b1dac1,0xcac31072af4425c3,0xdce0e370f4e0e1c,0x74c0000100001400,0x2800208000000800,0x10000000200,0x1004e3c4ee44d9,0xc4f244d6451b44da,0x48d7c520004000e0,0x100000002080000,0x4000040000200,0x4009c789dc89b38,0x9e489ac89d689d39,0x1af8979084f10843,0x35531186911c4210,0x8df5aa988c3788d7,0x5b290c4340886ca4,0x312068134d94966c,0xadbc9a6e2db5c0b7,0x56e2d65b8c47726e,0x9db8b5f6e2d9c764,0xd5800a0280a,0x420000ed1a900,0x1c0400020000a028,0xd4c002080e00816,0x280e1304d4daa82,0xe6e0eb5c0b7583b,0x181ad8369c35f1b6]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x18c66e263,0x371336fa365a1a8d,0xc4d8a361360c6339,0x3336f77ed96838cd,0x46e267a346c26382,0xdf4d46ba6a371712,0x6fe8d84cd8dbeb93,0x3371a35d712e94cd,0xc4cd85b89bd6fae4,0xcd46e2df5c9d1b0b,0x7d6c746e2d75d294,0xe010040008000004,0x2101004010040,0x140429b5814040a4,0x26a6000108000020,0x8000820004030,0x24e6e4fb64d9e4ee,0xd8d664da7cd7c6b4,0x4000a500041353,0x1004000a028001,0x800021000004000,0x1405009e10002018,0x127bb26af26cf279,0x306b326d3e6be2ea,0x1a001480280a,0x738300054c000072,0xdc800e020001000,0x50140d03406cb40,0x1c26000e020526a,0xac6aa14c1073709b,0x6d8dddc1fdc0ddc1,0xb4bf56be3c000280,0x1a0000a00114,0x3000002800001000,0x1350028000000000,0xa3080271e277227,0x9226b2236e26d223,0x6346be2d80401004,0x20dc8100d01c0501,0x2901c0020080200,0x70140111b080000,0x100310001000011,0xc1441271f2c1327,0x77281f036b26d2fd,0x5af8d537736ed8de,0x2b5d6ef06eef1606,0xd5bbb5d6c306eedd,0xdbb9336eeddde2b7,0x77e2dddbbb798377,0x6eedddceb7778af1,0x5bbb776c2e7dedb7,0x709edddbcbc76c6e,0x95bbb916ee6cdbcb,0xdb6c6e95ceb936ee,0x4cc0003400000a03,0x800108000000a038,0x2081a020001081,0xa068001081ad38d0,0x2a9ad01b1b6d756d,0xd5b1b596c66cdb1b,0x576c6f05b0b571a9]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x421f323617527c,0x4846a687aa4c1088,0x3189043c52108d4c,0x8dbc84a18dc240cd,0x8487bc84310cd85b,0x8ba133616e276c90,0x2361236133713371,0x24307b5be90cd848,0xd8ccd848d8e8dc48,0xd8ccd868dc498c50,0x16042160426f22e0,0x844213026ba26c62,0x809bcb6373a2819b,0x893046f2ea5e689b,0x1884de5b1b9d108c,0x4237913776c6e944,0x22088de5d4b57137,0x9137923a9261b288,0x8de44ddcd8137724,0x26f2e8f87adbc9e9,0xc1e76c6de5b1b6fe,0x36fafed8dbc9916f,0x2e8dbc9e57e278db,0xcb956deff78345d4,0xb9d87ede4c9b796f,0x2de476f1d4b9d6f2,0xe75bcb796dede5d4,0xb573b350c2cb7975,0x2de5b7b792602108,0xdc4846a646de4218,0xc6e11b199b093044,0x108d4d0f548ea484,0xa188de50fc484310,0xcea5d7be53361240,0x8de48ea4cebccde4,0x8de5d49e16fa433a,0x9237933612363a37,0x123793361a371244,0x6c277db0bdbc1dd6,0xc386e2dbdb8ba1c3,0x9f6e276f0d861fba,0x93b2ea703adb7baf,0x7cb872adc70d85e3,0xb6178edc5e9b7138,0x6d85cebc7996e4db,0xb7178ed85ceb716,0xc2e24dfb6173adc5,0xb0924b773aed8cea,0xb5d6ef06eef16074,0xdce9d16eed75b0c1,0xbbb776ee4ddbbb77,0x78adddf8b776eede,0x60dddbbb776eed85,0xcebc76ee15dbbb79,0x78ed8dd2b77722dd,0xce7b6374ae75c9b7,0x722f2108d8c98236,0x1211b093066ca621,0x9b092046f24c1084,0x6ee4c3bf6ca61d24,0x336123d123632363,0x6fad85b1b9d23633,0x3616e2e3dbe90cd8,0x4866c2dc5abb7d6e,0xe46c266c2dc5c8b7,0xd726433616fae4cc,0xd84cd85b0c212a06,0xee735b0bc56ba72d,0xb09c96badddccb71,0x6badc70dddf8b771,0xa2dddbbb776eeddc,0x73b776f2f45bb8a3,0x6eef15bb9c773a71,0x5bbbc56e365e23b7,0x76eeddc52b776e2d,0x5ce1b770aadddbcb,0x936e365dbbc21278]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x13636c62,0x6c62158501088424,0x85a108561379108c,0x42485a1363140566,0xc6f1450822713631,0x408d8498249b0b8b,0x16a0e1c422088d8d,0xb0b8b13771363236,0x123776fa22363135,0xd3361135d2441225,0x6c688c50159b1b9d,0x1221c1eb1363140c,0xdc498249b8b57138,0xf838d13636c62436,0x87d0c88561207422,0x81442210923e6d5c,0x4e3c4215847a444f,0x4461ea4248520442,0x2088d5cefb5711d7,0x13ad23ad21cd0c22,0x23571477338f1357,0x2d01090f8a0c1585,0x6c680442211b092,0x4ea5e68b426c6280,0x9b1890e8ac2c0846,0x21242d09b189b191,0xb089b191b1b61716,0x2b36378a26c6d8d0,0x589b189b191b091b,0x924d85c58b5071a,0x26c626c646c246c2,0xdf4446c626ba66c2,0x26ba586d8d0da196,0xc6f16080d079ff6c,0x706c383ead85c59f,0x16af071ed8d0bb63,0x84b83ce4ee03cf0d,0xc5abc240b6378ad8,0xd0aa13412d8db1b6,0x16c2d85c59db6af0,0x71ed8ceab6384ad8,0x612b6139217db1b6,0x16aed8e3bb7171ed,0x8dab95b09b18b028,0x3634262809b18a04,0x6c24c120d85c5884,0x844506c683c42836,0x373a2140842404e8,0x3871085017042310,0x981384220890c357,0x14050260986ca224,0x5a3605a20383f1e,0x1eb820d4168258e8,0xe0fc58e7f0eb7872,0xf0e55edc103a0582,0x34027fd906395c7,0x30e558e560c272c1,0xe3c6dec84310c357,0x3bad5c2ec3106df0,0x1d42108d84844130,0x421b1e3709021088,0x236f21286336121f,0xd37090210c433612,0x36333616e2e848dd,0xc8d84cdc4cdc4cd8,0x54e448d8db09fb6f,0xa433612363336123,0x63a3712363371b0b,0x8b23636c6e949888,0xde498261b19f9240,0x986c6e749ac1cb6c,0xad8c90361b89f723,0x20e4484261b09f52,0x1104e19aa9b1e378,0x8c21088271beb553,0xef21bc4902d9486,0x21b0dbddbb656ba4,0xc19b791aeb650b64,0x361b2c77360d827a]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x80300ed1a90201,0xa0380a0385013530,0x11b81da6fe00680,0x384d4c40000000,0x1040008000084d54,0x1071f0976e05bac1,0xacc1d6c1b4e1af8d,0xb810060000600000,0x42068080680d74,0xa03898135306800,0x5000022040008000,0x84d54186dade5c0,0xb79702de5acb797f,0xade5b4e1af8d2363,0x46ad8d19c1b1c1b1,0xc1b0e1b0b8b838d6,0xc706c6de5bcc07de,0x1d4bcd83876c6d8d,0xb0b636c2e75e3c1b,0x6c6d8db0b617b6f6,0xdb0b9d78ee4db1b6,0x1716d8dd2b7171ee,0x94844024084c1091,0x8884231044808420,0x84245e200902308,0x83e4001011580420,0x108e3c8ee48f248d,0x5c8d648734cda48d,0x5c5d0481304cd1a1,0x120cc53911204213,0x208b442110841084,0x211884c08c2208c2,0x208d8161abe1b6b7,0x16eb86b38396dc5e,0xe1ab8c18848bc48,0x13208b4428108414,0x4813042108c420f,0x71090281a1a45224,0x850210823088d4d,0xa9983189b0bdd702,0xdd5b0b576c2d5db0,0x9c974ef05b0b571d,0x71085a1305010844,0x210426ba26084211,0x8846c221685a3089,0x118446a6d74cd84,0x4d85b6baf6ead85a,0xbb616b2d84e3baf6,0xd2d85ab8cce915e9,0x14bb4ed3a0c6bae6,0xbad75aeb5d6e2cd6,0xb1ad6b106e306aed,0xb5c0b7573ad65ce9,0xc573ada5abb5f14b]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x21084828d394886,0x148d35d539143716,0xc2a4411ad41b0b71,0xcfa7d2db5e6b757,0x9b03dce9d179b4cd,0xfab5f14f10850108,0x4250984310421084,0x250994311b8885a1,0x228224042d0a1411,0x202a434e344aa371,0xd09b0b6d756dd5b0,0xb596c273db0b5775,0x6f05b0b571c46c68,0xfdb1a3d836383638,0x3616e2d85c5bd592,0xb0722d8e0d8dbcb7,0x927f0756ebdd4bcd,0x83d56c6d8db0b636,0xc2e75e3c1b6c6d8d,0xceb9d6c2ebdb0b9d,0x78eeac32b636c2e7,0x5e3bab7a6d8dd292,0x48008001c0068000,0x41000000008ec,0x2000200040000,0x138f13b913c913a,0x7135913ad13a7235,0xf13f0011d8100700,0x1a00042801007000,0x410100d1300,0x4001a0004206b421,0x36503637bae05bab,0x6374ed8dabb6384a,0xd8dd3b616be33642,0x1304210cd54c461a,0x4471084237d6aa62,0x30de235d6cb82188,0x68110d9704312068,0x134d94966cadbc9a,0x6e2db5c0b756e2d6,0x5b8c47726e9db8b5,0xf6e313c78c428084,0x2108c41124013042,0x1091c88401237118,0x4010040238f23b92,0x3c9235923ad23693,0x35f22351361091c8,0x85010884c1242741,0xbf88421084621242,0x608501088481242d,0x40d488446a6d4db2,0x8892169b0b9b702d,0xd5b0b576c3095b0b,0x696e2d7db0a331cc]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x4018c496002490,0x680c000426010060,0x18a48e0713026000,0xd68002081a03000,0x10800109aa830f77,0xe05c0b81c357c1e,0x774eda70d7c69c00,0x6ba0003400004202,0x8006ba02081a0034,0x820004000042,0x6aa06c6f75bcbfd6,0xc6e05b1d816c75fd,0xb1dc7c35f16e0200,0xc0000c001ae80001,0x81a020981300d74,0x6bad7400208001,0x109aa8b0db5b,0xcb816f2e05bcb596,0xf2795bcbc1c35f18,0x8421091d1a729106,0x290d75aea90dc58a,0x4611ad3638371835,0x76daf35babcd6b2e,0x74f1bcd782d5daf8,0x9c9084c108433553,0x1186911c42108df5,0xaa988c3788d75b29,0xc4340886ca43120,0x68134d948d95b793,0x4dc5b6b816eadc5a,0xcb717fae4db4b716,0xbedc5f98ea001a00,0x680002800450,0xc000009140000100,0x143002800184213,0x8f13b913c9135911,0xd71369123fa35f14,0xf00122801a0000a0,0x23490c466b600000,0x282002808a1800d,0x1a02808d1b9118,0x1ad08d40d6014a90,0x6c6f75c0bbb6c6fd,0x5b19d56c6da5b1a3,0xd7ead7c758080200,0x841b90201a0380a0,0x2052230080200842,0x430200a0380a0205,0x2236100000020062,0x2000022183482,0x4e3e4e3e4eee503e,0x74e4da5fab5f1ce]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x8020080010,0x1080a0200a,0x300a0209e135300,0x2804f0800100,0x108c0936d951f9,0x3c993593faeb64da,0x7cd7c600000200e0,0x6800700001080803,0x2081a020,0x1a06850140001000,0x1404d940d8dcdb8,0x16ead8e8fb636b2d,0x8cfdb636d2d85af8,0xcfa1086fe8d39488,0x3535234c523cd4f5,0xa342a441a9eb5083,0x6f538b736e05bab8,0xb6b27e612b8b6d2f,0x5daf8a43536a6356,0xc45ad6d926a7263,0x5bf787eb53943d8f,0x3536b70c41ad86d8,0x3d7a22e05babd7a2,0x27d62eba7782f5da,0xb8b4000a00340501,0xa6fe00085200140,0xd680020800d01404,0x29bf800210002101,0x4040a426a74031ee,0xb1ddb1abb6384ac4,0xa6c6d3c6be32d294,0x929c99064b9ee38b,0x6ff2564dfd926379,0x73ae75926b7ee3cd,0x7aac9361971e6be5,0x4a2d8db1b6175ed8,0x5cebd5756d8f8e2d,0x8e0dadb8f63831c1,0x33493c080314e44,0xe2604c0000c824b,0x1ae80001080000,0x2080010000109,0xaa830e3f0db5c0bc,0x9c359c1eb74eda70,0xd7c628004000c001,0x268000d000020800,0x4000000124800000,0x80104000004138,0xf13b913811381135,0x911e91369235f15e]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x6932a5bd37f769bd,0xbb4e8334cd30a5b8,0x81b35a8435a84039,0xe9abb6d702dd534a,0x67426825d3b696ae,0xd7c5244214042108,0x4423092138421084,0x2310921304220890,0x12042211a99202d3,0x6511242d3616dae0,0x5bab616b2d85d6b6,0x16d2dc5afb61a3e3,0x4a0020006000e000,0xe00004100080000,0x9940000840000096,0x400000021008271e,0x271e271e279226b2,0x240e26d246be2d00,0x439bf80098f49840,0xd68000388206900,0x25f4ba96c000084,0x2920210110,0x200002107103e9,0x6dafa5dcbdf7bed6,0x5aca1140af65ecb5,0x76be3a8040180501,0xc280980d012c81da,0x680e1404c000000,0x820380e0004200,0x426aa0838f84917,0x2eee0d5e080e0da,0x70d5c5dc00803407,0x200010a00d01c002,0x57000002081a0685,0x681ad0000d0840,0x84d940d8dcdb81,0x9f6d8dacb63922d8,0xd00b636d2d86698c,0xde9892f4e83116e9,0x2ae98d6dcd6d9ad6,0xb5086b50835bd491,0x736e067dc9192283,0xcffba76d2d5e6989,0xa21086fe8539c6a9,0x12e290a6baa28e81,0xfe34f5a71aa4411a,0xd41ccb6f0dea716f,0x75c0bbb7170f5ceb,0xad716da5fab5f16f]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x200840,0x10000826a605010,0x5000002804f080a,0x205e020004ba000,0x84000846049eec9e,0x4c9acc9aba1f75b2,0x6d3e6be2ee040100,0x40008000095c0010,0x808437f0200a0300,0xa0209e1353029400,0x28005009e1000200,0x2118127bb27032,0x70326b2875d6c9b4,0xf9af8d5014060140,0x413c26a604200a02,0x59028081484d4c00,0xa013c2001328,0x2100021181271f,0x26af279326ae86e1,0x2c9b4f9ab8c4293c,0xa4b523cd4c6aa90a,0x492a29a8f1056a6a,0x4ea96d48935348a8,0xed1ca2f0eaa71ef7,0x5c0bc96aed5d0cc5,0xd74eda5abb5f17f0,0x2008427702008001,0x2a800213530280c0,0x28082784d4c0a501,0x4002804f08004e60,0x84000846049eec,0x9c0c9c0c9aba1784,0xb26d3e6ae34e0027,0x503b49bc0e068001,0xa0050180d013980,0x10405034280a0,0x769bd8340d0a028,0x213650363736e,0x5ddb634e2d8dabb,0x6342ad8db4b616ae,0x3a00d0180d01c280,0x980025f03b49bc0e,0xd000e10800000002,0x80010800109aa82,0xe3e0db5c0b75826,0xd820d8369c35f169,0x12e83407010070,0x140000420680e028,0xc000002081a0685,0x680a0685014000,0x109b281b1b9b702d,0xd5b1b596c69adb1a,0xb6c6da5b0b5f1b4]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0xd8d42b6350706,0xc6f1607b5b1c1b0e,0x1b0b8b838d6c706c,0x6fc5bc9e16f30213,0x8752f360e1db1b63,0x6c2d8db0b9d78f06,0xdb1b9d6c6e75b0bc,0x76c26f5c9b636c2e,0x75b1ba56e2e3db1b,0xa523d2353236f210,0x8d4c84218c6e11b1,0x9b04e110d4dea91d,0x491d491a9b532379,0x23a933af23793361,0xf1b1e7b6463a9502,0x441084a188de50fc,0x484310dcf1b04636,0x5219d491bc9b0485,0x1ad91bc9b146de4c,0x666de66de6319b79,0xa8d5686a35b37298,0x370ce4ccdbccdc4c,0xd6db7b6572666df4,0xd38974a66df46dee,0x2698712f6ccc6de6,0x8cc677ed56841cd4,0x6b667574c193fb65,0x35346a36f70b4c1a,0xd95e89a8dbdb2ba,0xba61b2c28dbf4e1c,0xaec0803800701c00,0x380000840401ae83,0x404014070a026000,0x700002080010000,0x109aa820e6e1225b,0xcb75835982278369,0xc35f18602809ec0a,0x209e13530210042,0x13b80004c6000840,0x5009e10009f,0x40010800108c0938,0xf93b993c993e344b,0x964da7cd7c63800,0x200802008003400,0x840501005010000,0x41014040a00401,0x40d014040a426a60,0x846049cdc9ddc9,0xacc9f6b6375b26d3,0xe6be3328421bfa14,0xe4c2a449a9a90a49,0xaa479a9ab493d489,0x353d6a08c5b7a9c5,0xbdd702eedc5be344,0x7095c5b696aed7c5,0x7c004fa000100208,0x4f60001ae80041,0x27900004138,0xf138f13b913c9135,0x912211369235f12e]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x2b0a026c7015842,0x11084909c2b0a028,0x59e2899055226c62,0xb584ddc502361137,0x7241a98842118849,0x9c28098280984c1,0x384961b989cc76a2,0x1104493536ca2240,0x5a3785a2191598e5,0x44a9d8a345683b11,0x3050130cdbc9c249,0xb7bb7138f6383158,0x4a9551aa1136380a,0xca7dd88842210925,0x26d5c4e3c56128b1,0x28515ac236e275a4,0x75a2336483531084,0x53c4621e42485204,0x42208926a61ec446,0xae28ee6f09ab9648,0xac28084a7c4c9084,0x42608c6c2e7c4e15,0x850141b1a8315ace,0x8c50b3c51320a744,0xd8c502361140906a,0x62b09828094d8846,0x2118270a02813028,0x118d4c5014098260,0x8cc3731398e0db28,0x890168d81689b488,0x260842208421b9e3,0x708c220982361221,0x46ee4c19b89306c,0x29c891985326c488,0x4212863608a5cdc2,0x3084310d8240dc93,0x6521b0481b04851a,0xd9206e61b9921070,0xe41a4e31ca934c33,0xa46f24e139076246,0x35581186f36f52a4,0x931c19104e108446,0x1bf90d4373c6f124,0x441384c11086aad7,0x49c336f235d37244,0x237da188690de248,0x16aa4310de93550f,0x24371aac77378dc2,0x6d23534391260845,0x2646a6d85ed90844,0x18c4621d191a9930,0x46c246a6d4c8d849,0x83371260d8f1b1e7,0xb64661489084250c,0x6e1186c114790862,0x1b9e363cecc8c6ca,0x43609036090a35b2,0x40d8a36f2581304c,0x1304c10856108442,0x124250a026099072,0xa2619b78984661ce,0x89901405660a0261,0x1d4898466042108c,0x42484a10882249a9,0xb551118271bc270e,0x6b1d1b146c145c1d,0x1b20cc730dcd9032,0x2c7470512fc543b1,0xcab6f7fac1af873b,0xfe0de5bcb085f1d,0x4b8b642186f386e6,0xecc3bc3106df01af]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0x10a0,0x214042808428085c,0x108c411300138421,0x2b51084256621095,0x8888d5c021084211,0x422484211840112,0x421108201002f628,0xa0212b31584c82a,0xf10884c124d85c58,0x9c26c62809b18990,0x13631408d8450241,0xb0b8b10856170423,0x1092138561420ab4,0x4221092c37313850,0x14098261b2889016,0x8d816887c4c63951,0x318a44501704c82a,0xd13050130982708c,0xc3731318e544c109,0x58899055e2109842,0x1182531da8a0260a,0x293050130981308,0xcc084211884e0942,0x11044671e6b55111,0x8271b82711f8a028,0x842808501304221,0x901384d8c50141b,0x1b9d140cdc450241,0xb0bcd10850137910,0x8c42379138422089,0xc37314050260986,0xca22405a3605a1c7,0x13791704c1704217,0x4211084e09ae898,0xde5ca898de5408a0,0xde5ce89bc89bc89b,0xcb791379137923a9,0x1708de5d48a02609,0xbcc1ca89866de4e1,0x1bcba97162808423,0x108de44dde0e1c42,0x2088de5d4b956aa2,0x237913773704ddca,0xe898260842409c26,0x866aa621b04611b,0xb9304836173a4637,0x734646c24e3776ca,0xddc98361b8b91237,0x7361bc91bc938423,0xbf6aa622643608ea,0xc90241b2e20e5490,0x361b7b8f6ca43608,0x6c36f6caf4486c36,0x57a26c1b187ce55a,0x2809826415689828,0x984c0984661cf89,0x8c109518ac210884,0x2484a1404c140566,0xa02613026119810,0x8423109212842208,0x926a6d5444609c6f,0x9c39907e2c51b05,0x5682d04b1d1c1f8b,0x1cfe1d6b0cee1cab,0xdb82a55430746c83,0x31cc373641854584,0x478dbd90862186e6,0xecc3ec3106df019d]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x8001400000,0x4100000000002800,0x40004000800,0x9c789dc89b389e4,0x89d389ac89d391af,0x89f1084210863189,0x23488a2109825384,0x310cc22084a18c49,0x1bc46bad5784310c,0xc23a84b51ad91cdb,0xdb6b6f6ceeadbab6,0xf6b2eadd3b6f6bed,0xbe278e2084012042,0x9084d56822304210,0x8021004a00840009,0x26aa22115000405,0x6e01355238f23b92,0x36723c9235723596,0xcada48d5c6145253,0x7b1204814852736b,0x12a9273831284210,0x84c110c41084260a,0x82208426aa623851,0x5044151c28b8d5f8,0xdb78d9dccb75e359,0x732f078d5c6e0421,0x204c140421108410,0x90260842118846c2,0x2168483434e34483,0x890118446a6d74c,0xd844d85b6baf6ead,0x85abb616b2d84deb,0xaf782d85ab8db884,0x2109c290844a1042,0x109d071a250a026a,0xa2231ae884d74521,0x9b2b652399109c2,0x7355111a989aab89,0x161b6e1b3b936eb8,0x6af86b2f45b4e1ab,0x8e6294e56ee5394c,0x935d539c6a9cae29,0xaea9aeb5d733273b,0x8e712c6aedb5cab6,0x7702dd5cab5972ad,0xa5abb5f14f136314,0x506c684c5013631,0x408d8450241b0b8b,0x1095a8a021404c10,0x8842404e10850170,0x4231098138422089,0xc37314050260986,0xca22405a3605a1cc]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0x1ae80007,0x1081a0681a00,0x3405000210100035,0xd010407000020800,0x1028083dd857f6f2,0xff60e061606171f8,0xd7c5c812537b0201,0x2736b02812738302,0x89e1480d7400001a,0xeb00000840001806,0xba00080000004100,0x20501c71fc6dbc6,0xcee05e4f1acba76d,0x3c6be37a00380002,0x9000e00004100,0x20000000e001c,0x70082,0x8271e277226ce,0x2702270226b226d2,0x46be2e00700006bb,0x2001c00085202a4d,0xec0076800d014000,0x8000381201040000,0x410002150107bb0,0xa1fc703070309d30,0x6d3c6be300040180,0x1800680000840d,0x1006baa72207130,0x26034006b4001040,0x8000084d54186d,0xade5c0b79702de5a,0xcb793c2de5b4e1af,0x8cd01ae800a04800,0x480000840535d70,0x60501aeb5d001ae8,0x1ae8002001c05138,0x2901ae8000208001,0x282e36d6f2d9dbc,0xb816f2e05bcb596f,0x2f078d7c7454a739,0xca729926baa73915,0x394d8d5a56b4e664,0xe771ce258d5db6b9,0x56cee75bab956b2e,0x55e0b576be27a421,0x84218c623533488,0xa210982508621984,0x410943188d4cde23,0x5d6aa4310cc23a84,0xa35b239adb6d6b6d,0x9dadb756ded65d5b,0x696b6d7dadbf31c1]) = true := by decide +kernel
theorem c400 : R 400 8 (p64 [0x100401086fe00,0x6800109a98008003,0x5a00082028084014,0x739bd814040a426,0xa600680010800108,0xc093dd93bb92b993,0x576c70964da7cd7c,0x6ea5292b99320c97,0x3dc716dfe4ac9bfb,0x24c6f2e75ceb24d6,0xfdc79af55926c32e,0x3cd7ca9464e45b1b,0x636c2ebdb0b9d7ab,0x2722eadb1f1c5b1c,0x1b5b71ec7063c207,0x69278100729c881c,0x4c01c00010002800,0x84000000010400,0x8000084d54106cf,0x6dae074ec1acc14,0x6c1b4e1af8b70008,0x1c002000028000,0x1040020000000800,0x10020000209,0xc789dc89b389c089,0xac894589b491af8a,0x40100700004000a0,0x2103404130070,0x5000020800100,0x109aa820db60d9,0xdbcc4d8359828983,0xc1c35f1534210dfd,0x1a729106291a6baa,0x43716291046b5083,0x71d3576daf35babc,0xd6b2e7543bcd782d,0x5daf8969084f1084,0x335531186911c421,0x8df5aa988c3788d,0x75b290c4340886ca,0x4312068134d948d9,0x5b7934dc5b6b816e,0xadc5acb717fae4db,0x4b716bedc5b38ea0,0x100700004000a000,0x210340401ca7220,0x7130070000500002,0x80010000109aa82,0xdb60d9dbcc4d835,0x982818369c35f177]) = true := by decide +kernel
theorem c408 : R 408 8 (p64 [0x20009,0xa0000a0000410,0xe0000800008000,0x21000000000d000,0x108000104e3c4e3,0xc4e3c4d9c4f244d6,0x44da48d7c5fc0853,0x7f0034a0034e0000,0xa2080b1c08069000,0x2c5586b040000840,0x15d83400080000,0xa980845c4000801,0xfc0fa5b6be9772d9,0xddebdf7bed65acbd,0x97b2d5daf8fb81c0,0x180701000084c0,0xed26f001da000,0x20000a0015f8004,0x1000e100007084d5,0x4107370c52e067dc,0x1acc248c1b4e2698,0xc60100601da57a04,0x14070a026000aec,0xed26f001da001c2,0x1000000004100020,0x21355041c7c1b,0x6b816eb06b303db0,0x6d386be3240401c0,0x10002800008404,0x1c0d0100d01c280,0x1c00000001040008,0xa426aa0839b8,0x367702dd60d660a6,0x60da70d7c5ec0000,0x4000e000,0x40000005001,0x2000820000400042,0x136d1367151f13c9,0x135912971369235f,0x1520280000100501,0x40000420000ed37b,0x201a02000140004,0x24000004101c070,0x1c07098260002035,0x5041cdc1b3b816eb,0xa3f06b306d386be,0x3660701c00010000,0x14000840d01c0d01,0x80680e1400e0000,0x900041000e736b0,0x4203802159aa82,0xe6e0d9dc0b75835,0x983b18369c35f1a9]) = true := by decide +kernel
theorem c416 : R 416 8 (p64 [0x1c07000b,0x4c08001405000210,0x3407010e0680e140,0xe0000a048002080,0x1080e0384c131aa,0x820e6e0d9dc0b758,0x2d782ad8369c35f1,0x9f001c0038000380,0x700000016a80000,0x2d30000000040000,0x400042136d13b91,0x36713c9143712b11,0x369235f1540380e0,0x1800084c0680e06,0x80e0680e1400e000,0x900041000e0004,0x2001c2150107370b,0x66e05bac248c157c,0x1b4e1af8ba81c090,0x14e59e0501c05098,0x29014a00163814e0,0xa108000380800,0x420000020800102,0x80638f636d62d170,0x2dd58d658da78d7c,0x6540a52cf0200804,0x80e0284c1480a500,0x58a05380050840,0x1c040002000000,0x104000854031c7b1,0xb6b1b3b816eac59a,0xc6d3c6be32a04000,0x586050140501400,0x840001da57a0401,0xda6fe04000200140,0x5014090004101c07,0x980701c07098263,0x55041cdc1b3b816e,0xb06b3059706d386b,0xe3b086d6842160a9,0x4a449a9a10e57a85,0x218854948f353739,0x8c6b6e6e6db5b9b6,0x7702dd564bb16e6d,0xa5dbb5f14d108421,0x842211a99242508,0x42808422088c1204,0x2108c42484d4c422,0x88c13a822484ec3,0x6dc3ad6b6dd70ec7,0xda5adb5fc51f18c]) = true := by decide +kernel
theorem c424 : R 424 8 (p64 [0x8001c00200,0x26500002000080,0xa000041000002,0x10804136,0x7138f138f13c9135,0x912a51369235f167,0x1c00000b4c0000,0x40000,0x40004213b9136d1,0x36713c9143712a31,0x369235f11c0390df,0xc00d20005b69752d,0x8000100080014000,0x820000001550108,0xc880010000108408,0x1f4bb97d2db5efbd,0xf6b33f55aaa17b2f,0x65abb5f1b4000000,0x608000010000,0x16c8002000000000,0x4000400000b0c001,0x84f744d9c4f244d,0x644d5c4a7c4da48d,0x7c57808038005b20,0x4000a00002101007,0x1da57a04014070a,0x70000000041000,0x2000021355041cdc,0x1b3b816eb06b3053,0xb06d386be3220000,0x57e002000,0x7000800000008000,0x2000028009000410,0x280020002109,0xcd89b389c089c089,0xac894d89b491af8c,0x501004000d758001,0x4d4c080200a0210,0x50102f01000000e,0x2804f080052d358,0x200084000846049e,0xec9b3c9e4c9abab3,0x76326d3e6be34c04,0x1c07695e8100501,0xc2801c002d502000,0x5000010800000002,0x80010000109aa82,0xd9e0db5c0b75835,0x982918369c35f17d]) = true := by decide +kernel
theorem c432 : R 432 8 (p64 [0x7,0x20005014000,0x840d001a0200ed39,0x1020001000050140,0x6ba0010400384003,0x80e1304c6aa0839b,0x83676f2dd60d660f,0xb60f070d7c6bc1a0,0x381a03850038005b,0x604000a000021000,0x41000210002,0x1355041b3c1b6b81,0x6eb05bb055706d38,0x6be2b2210a021084,0x221184909c210842,0x1188490982110448,0x9021108d4c90169,0xb28892169b0b6d70,0x2dd5b0b596c2eb5b,0xb696e2d7db0b671,0xa50200e001c04000,0xa000021010070340,0x4014070a00700005,0x208001000010,0x9aa820e6e0d9dbcb,0x75835982a98369c3,0x5f18002800401400,0x280a000021014a6f,0x60401c0038080004,0x200d740e0280e0,0x284c148000008200,0x40a018e6d8d9d92,0x25bcb7563596369e,0x35f1b80013e80004,0x80001000014000,0x820000040000209,0xb389c789dc89e489,0xac895389b491af89,0x810040000400005,0x3800108080200a02,0x1005010280100000,0xe000820014e6d60,0x84000846049cdc,0x9b3c9bac9f1c1d8c,0x9b4f9af8cc000e00,0x80000e01040035,0xd0000d7400010400,0x35d00004138,0xf138f13b9136713c,0x913591369235f14b]) = true := by decide +kernel
theorem c440 : R 440 8 (p64 [0x3f15caf15d1,0xbc5746e45bfae371,0x6f15f8c957e2fc5f,0x2b877cab85f8bc57,0x8ae0dc8bdb79ae95,0xd2be574ae75ca8b0,0x1000000a0280a02,0x8001080003b493c0,0x803b4dfc08000400,0x280a028120008203,0x80e1300e0380e130,0x4c6aa0839b836770,0x2dd60d660fb60da7,0xd7c7350dad08429,0x4a449a9a10e49e85,0x218854948f353739,0x8c6b6e6e6db5b9b6,0x7702dd5f6bb16e6d,0xa5dbb5f1420200a0,0x2800001400004202,0x94dec080200d740e,0x280e0284c1480e0,0x1c0400020000001,0x4000814031cdb1f,0x6b1b3b796eac6b2c,0x6d3c6be366050140,0x4000002800008407,0x140539c18144e01,0x404000e020001080,0x8200040a018d,0xb58d9d8b7dbcc4d6,0x3596369e35f18500,0x1000010000140048,0x20800000004000,0xa000000010000000,0x20002109c789dc89,0xb389e489ac89f689,0xb491af8b0814a6f6,0x401009014e6d605,0x1c0509829014000,0xa7000010800038,0x800040000002080,0x10280638f636d63,0x67702dd58d658da7,0x8d7c6a4421084814,0x842250821084e837,0xb120501355110424,0xa421365a11cc884,0xe139aab1ce0c4e6a,0xa2235313557322c3,0x6dc367726dd70d5f,0xd65c9bc1c3571da]) = true := by decide +kernel
theorem c448 : R 448 8 (p64 [0x14070000010,0x4073978800e03800,0x1000000340008000,0x1c0270400084d54,0x10b1b06b2d8db3c1,0xe4c1abc1b4e1af8b,0x4010000008001405,0x210000d010076,0x9bf810000a000000,0xa0480020800102c0,0x701c26098d541073,0x706cee05bac1acc1,0x77c1b4e1af8d2010,0x6a6000000000021,0x140401c05014051,0x3c26a607000d7400,0x84000004408001,0xc0f39b6f2d9dbc,0xb676f2e05bcb596f,0x2da7cd7c6a408000,0x80200842ed00000,0x1080840340000400,0x1c0010405014a6d,0x6050102909a98002,0x118126db277b26eb,0x25d7076326d3e6be,0x32a0401004397681,0x50102601004200,0x4000000840001c0,0x4000000208001,0xc093e9936d93bd,0x9375635993d9f35f,0x1751485214a0bac5,0x2130522605224b8b,0xa452908521084221,0x92e37312042b485,0x108441125c10842,0x3109240844111885,0xca24504490946f09,0x436e21084c132421,0x109c2330e7c4a10a,0xcc14a4ae44260a42,0x1104462042609829,0x31c5884621188108,0x822410b9c4a13052,0x2709e2338dcc4a93,0x916aa22304e3704e,0x1f16321082e7638b,0x83318c373637b831,0xcac1cabcd4a2c7e3,0x6619872af558dae,0xf158f35b1b1b8b6,0x1c3736383839583a,0x5c3a583957a30c39,0xf838dc3d3838d1e8]) = true := by decide +kernel
theorem c456 : R 456 8 (p64 [0xa537b020080480a,0x736b0280e0284c14,0x80a500005f605380,0x28420000e02000,0x100000008200040a,0x18e3d8db58d9dc0,0xb7563596369e35f1,0xbe0294b3c080200a,0x380a1300a020000,0x2f90280000840001,0xc040002000000104,0x854031acb1b6b,0x1b3b816eac606c6d,0x3c6be31607014053,0x9678140701426014,0x400005ee0500001,0x800038080004200,0x2080010280636,0x7636d6301702dd58,0xd658da78d7c62c0a,0x537b0000a0004000,0x280000840000,0x800040000002080,0x10a8063fb658d63,0x6783bb63e36369c3,0x5f15200140028004,0x12001400008200,0xbdc0002fb00000,0x7000000140008000,0x500021008271,0xe277226ce25fe279,0x226b226d246be33e,0x50240739bd81407,0x144e0a4002c7039,0xc076978800010800,0x200a000420000e0,0x1382000406aa0838,0xf83b95faeb60f260,0xd660da70d7c6ac00,0x5000bec000000be4,0x400000000002f7,0x40000041,0x3b9136d13e913bd1,0x3df135913d9235f1,0x46529ce5e2e5324e,0x9394bd5ca649dad2,0xb127398c70ae73ef,0x7579c25702eedcfb,0x5773eda5d0b5712c]) = true := by decide +kernel
theorem c464 : R 464 8 (p64 [0x1000200,0x35d00082020004,0x2c35820000400000,0x85b2000040001405,0x9e10002018126d,0xb26cf277b27bed65,0xacc9ecf9af8c4000,0x39000105200008,0x4277000080004000,0x1c05000e01382000,0x4000042a018f758d,0x9d8f25b1b5963576,0x369e35f167020120,0x6800003400004203,0x5d537b0200e0280d,0x75ce0c0a2785206b,0x40035d0680010000,0x8200040a038db,0x5bcb816f2d9dbcb8,0x16f2d65bcb69e35f,0x1d81205210842108,0x8620852537b12048,0x1484e12a92738312,0x842130541124d744,0x21355311c48a8220,0xa8dc45c6dbc6afc6,0xcef45baf1acbab78,0x3c6ae38ec746c603,0x5ff0746c8331cc3,0x73638383f162df83,0x9d63977472560e75,0x8e570f1d86970e7d,0xedc18de5847f8ea5,0xc5b1dac218861b9b,0xb3837f7a30c39583,0x876dee3e0e1c83c0,0xa0481a0000090000,0x1080e0280d75ce0c,0xa2705206b406ba0,0x6ba0008400000410,0x20501c6dade5c0,0xb7960ede5c0b796b,0x2de5b4f1af8d7894,0x29084210a4221882,0x168521384aa49ce0,0xc4a1084c1353a089,0x26ba21355311c48a,0x8220a8dc45c6dbc6,0xafc60af45baf1acb,0xab783c6ae35cc746,0xc5a305fb05e6c833,0x1cc39f638383f16f,0x2c1e0e758f35d1c9,0x5839d6395c3c7e30,0x5831bcb08ef1d4b9,0xd63b584310c3957c,0xb06e0e35e8c30e56,0xe1db7b8f8387205]) = true := by decide +kernel
theorem c472 : R 472 8 (p64 [0x80210ca4000,0x800401000200000,0x420000a02000108,0x82000403025,0x8de581e545e4eed9,0x8d64da7cd7c58400,0x7000000008000400,0x5b60001,0x6a80000000400040,0x4213e9136d13b,0xd13df1359132713d,0x9235f15e0210bb40,0x8021004014040bc0,0x4010800000010400,0x16d800010000028,0x4f0800108c093e9,0x936d93bd93df64ae,0xc64f67cd7c618080,0x14061e050000208,0x2d34ba96c0802,0x5d020001000a0189,0x28002b202123100,0x6481a98bc0136000,0x842140fa5b6b6777,0xaf7defb596b2c8d9,0xbd97b2d5daf8ffa,0x188a14c7d48f3534,0x2169a5b4291e4298,0xea8aba3c485a9b1b,0x632c5d8a88393e96,0xdad9ddebdf7bec4d,0xd8bd97b2d5daf8bc,0x100020004218880,0x10000000820000,0xa038001080002804,0xf0800100c0963796,0x7951793df6f38d6,0x563fcd7c5740030a,0x1400000c3c006,0x1a00018580800000,0x209dc89f48,0x9b689de89ef89ac8,0x9ec91af89981ce61,0x2003804000000104,0xd7400100000,0x3804e0800109aa82,0x15761635bcd0f83c,0x984e98369c35f14b]) = true := by decide +kernel
theorem c480 : R 480 8 (p64 [0x12951779b,0x29318c973dc6e6df,0xe4dfe526e7073b26,0x4b12e3cd7cac6324,0xd6fdc6e726d70862,0x1872af559ac9bfba,0xb871b9b1c1b5b7ae,0xc6f6360002000028,0x5000a002400104,0x280002800,0x27d000080000000,0x80008000084271e,0x277226ce279226b2,0x27da26d246be3280,0x421b581005024050,0x104f09a981004010,0x802800008400013e,0x80001000002804f0,0x800108c0938f93b9,0x936793c97daec64d,0xa7cd7c66c005000a,0x10004800500002,0x800030d00006140,0x1c00000050002,0x140008402,0x9c789dc89b38999,0x89e489ac89b491af,0x8cf8140901ce6f60,0x501c0513829000cc,0x40e701da61200004,0x2000080280010800,0x3804e0800101aa8,0x20e3e0ee597bad83,0xc983598369c35f1a,0xb0280a0380a0380a,0x270520018581ce06,0x8000084000100000,0x400000e013820004,0x6aa0838f83b96ce,0xd9e0f260d660f070,0xd7c6180040000500,0xa00140048002080,0x28005f200,0x28005f6000840026,0x5000080000000080,0x8000084271e271,0xe26ce279226b2265,0xa26d246be39a0421,0x9481005024050104,0xf09a981080200840,0x14058a050102909a,0x980004ca00004000,0xa013c200042302,0x4e3e4e3e4d9e4f25,0x95bb19369f35f1c5]) = true := by decide +kernel
theorem c488 : R 488 8 (p64 [0x4800402,0x40031d0380000840,0x548be81007000c02,0x80010012734d0289,0xe1480a5000410002,0x1501c6dbc6cfc702,0xe05c0f19fba76d3c,0x6be3560700006360,0x5014e6962a0,0xd000003808100,0x15f0014069333,0x6804204d55aa88b0,0xa4d55906db077ae,0x5bac19ec1b4c1a3,0xbf56be3800700006,0x3204014000002100,0x768588100d000e,0x80040140000041,0x138070108108c083,0x6d8367702dd60e9e,0xec60e9f0d7c62c4,0xc1084c5c42108842,0x484a108501084411,0x1824084211884909,0xa988446a6d4e8224,0x84ec36dc367702dd,0x70ec70da5b7b5fc3,0x4518e13042131512,0x52108942084213a,0x254481404d54446,0x848148422bb4212,0x71355639a189cd54,0x446a6d4daa889161,0xb6e1b3b816eb86af,0x8676e9de0e1ab8f0,0xb1f2b20cad89c1d1,0xb166c198e61b9b1c,0x7c1905ae9a533b1c,0xbc198661abb1b5b4,0x16af0763c67e56d8,0x4978dbdabb1c0c19,0xec1d8e1d8e19d887,0x861abc2e8b6f71f0,0x6ae4140400007010,0x280a0004202000,0xd0100769bf810000,0x8000280a035d0008,0x2000400380e1304c,0x6aa0839b83676f2d,0xd60d660ce60da70d,0x7c6bc5214a4dcc4c,0x1304c148cd6c9e24,0xb8dcc4294a8b8a52,0x1304211084971ab8,0x9021485210844112,0x481084c119ad9092,0x1204220890433712,0x2822484a3784a1e2]) = true := by decide +kernel
theorem c496 : R 496 8 (p64 [0x1404,0xc1320b2456639714,0x4c2604c2330e7c4,0xc6084c9c56148422,0x1092128421320b74,0x561088223048636b,0x15852108c42484a1,0x304c2704c249a9b5,0x51118271b8271008,0x100001080200842e,0xd000001080040100,0x4034000040001c00,0x1040501405010290,0x9a98002118126db2,0x77b26eb291307632,0x6d3e6be33c280982,0x80984c0984661ab8,0x98c109928ac29084,0x421242508426416e,0x8ac2110446090c6d,0x62b0bc2118849094,0x260984e138d54446,0x9c6e09c37007000,0x8048000380000840,0x549bd81007000c02,0x80010012736b0281,0x273830289e1480a5,0x2080010280e3,0x6de367e381702e07,0x8d65d3b69e35f1c9,0x1084212052108942,0x84213a0dec48140,0x4d54446084814842,0x6cb423991098e6d6,0x27355639c189cd54,0x446a6d4c4d55cc8b,0xdb70d9dc9b75c35,0x7c359726f070d5c7,0xe8501084c8c50130,0x5013042210901384,0x2141b1a69130506c,0x69ac4c108822404e,0x837f1404c1405c10,0x8c42604e14050260,0x502430dcc5014098,0x261b28890168d816,0x87f18e8d9065ac86,0xe8d8c0e0cc730dc,0xd8e0e0c82d74d699,0xd8e5e0cc330e7d8d,0xadd1c1d8b0c69616,0x129e36f716c70301,0x9707638763013f86,0xe6ecc46c30e560e1,0xdb7b8f835721a028,0x2800028085351,0x420001a001404,0x20014a0008200,0x42028081484d4e8,0x636d63bd637583b,0x1634f6369e35f180]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c120) (cs c128)) (appendSafe (cs c136) (cs c144))) (appendSafe (appendSafe (cs c152) (cs c160)) (appendSafe (cs c168) (cs c176)))) (appendSafe (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (cs c208))) (appendSafe (appendSafe (cs c216) (cs c224)) (appendSafe (cs c232) (cs c240)))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c248) (cs c256)) (appendSafe (cs c264) (cs c272))) (appendSafe (appendSafe (cs c280) (cs c288)) (appendSafe (cs c296) (cs c304)))) (appendSafe (appendSafe (appendSafe (cs c312) (cs c320)) (appendSafe (cs c328) (cs c336))) (appendSafe (appendSafe (cs c344) (cs c352)) (appendSafe (cs c360) (cs c368))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c376) (cs c384)) (appendSafe (cs c392) (cs c400))) (appendSafe (appendSafe (cs c408) (cs c416)) (appendSafe (cs c424) (cs c432)))) (appendSafe (appendSafe (appendSafe (cs c440) (cs c448)) (appendSafe (cs c456) (cs c464))) (appendSafe (appendSafe (cs c472) (cs c480)) (appendSafe (cs c488) (cs c496)))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk book p11u2d2 p11u2d3 504 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem c0 : R 0 8 (p64 [0x1,0x3c20c0f07f03613,0x83d84f0341dc2781,0xa0e613c2981b0762,0x4c0d8920de24c0d9,0x71262681f89204e,0x26c7384f1c607c27,0x81f09e1dc0f85f12,0x41ac3186313419c2,0x78530c621c278430,0xa649c0b83f04e3fc,0xad0633963fc458fe,0xff63fced2e17f2fe,0x606c0d84709e11bf,0x905f08dfcc3f846f,0xe607bf98de0b5fcc,0x237f308dfcc09833,0x9e24c2381f19613,0xbf98cb09e38c0f8d,0xe01637c498df08e3,0x7c238470460cc238,0x4706642cef92702e,0x95c8d8ff04e56cad,0xa560ae95bfda5701,0xcb5a238297ff804e,0xfff109e06c0fc43d,0x81f87ff19623bff8,0x8f12641c4789b881,0xf11e13cbf7ff03df,0xfc2f81303e07c0f7,0xff0ee07c657ff03e,0x13c0f84efd605c05,0x91b2ae22cabbaf1f,0xdfbcab7fb2ae0393,0x5fbdef43f7ff804b,0xddfcf811bf9f7bc,0xffe2382103f11dfc,0xc65f3f9f40f862fe,0x7d4c610c0f86303d,0xffc3b81f195ffc31,0x6ffe07c31bff02,0xee9c8d956ff655cc,0x5b636c655c459578,0x1c9062681d81f034,0xd81986f09e06817,0x84f0361fc2782303,0x604c7198f03e2681,0x502713613c7189b1,0x2606c2782313604c,0x7198f09e18c2781f,0x19613c0f8cb0c400,0xc0f84f0c613c1186,0x30ae38cc784f09df,0xac0b80b2363fc137,0xeefde3fc458feff6,0x3f81130284e03e1b,0x80d86f08e1bc2301,0x70de1180986f08e3,0x78078df1c611c6f0,0xb12637c4986f126,0x18c278df09e38c31,0x86200e188018630d,0xe1bc3786f0ae15c3,0x786f0ae1ec3786f0,0xae5fcb192702e69c,0x8d83f04e90c99a43,0x83e90bfda4301cb5,0x80e0381a0380a7f7,0x840e741903fb038,0x9c148009035a03fb,0x14070002100005,0x12020001000002,0xb50641a06804e081,0xa068001029a54018,0x5b0062bf202c018c,0xf005fbc017eb0060,0x3f1fa929ba0ebb52,0xd3b5065d1874e84b,0x4ed443769d0960e8,0x33a76a10ba30c157,0x725a84ba857ad435,0xa833a84b0867a823,0x8e0cea1fc0b8d30,0x160fc138d2fde34c,0x58d301e1fbfd213]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x21,0x86d8561ae15c198,0x570661ec1184a1a6,0x12cb783309629c33,0xcf10e10c4384219,0x431c2b8570fe15cb,0xf856fd605c0580b0,0x7e09ccf7ef33e03b,0xf57fa3b2681e67f2,0xfcdfc8610be67f34,0x7f308e4299fcd211,0x99fcd1908e1e990f,0xe60499fcbf93182d,0xd29437a86f524643,0xf9812633f30a26a3,0xf9350d491914a50c,0xa686f500e990fcc,0x79a8fce927e6ea3,0x9508e69c2381708e,0x2dc1f8272b656c23,0x88b08dfec239da63,0x689a67f340bafce,0x11d2119b903413d2,0x139b8fe61fd206c2,0x38da6440d83a6305,0xb340d81b40b2fce8,0x6e50dca48c881b07,0x4c609e104d481a6a,0x1a92322900e908cd,0x8a42336290361181,0xb3220180d35201d2,0x500f54d2a13c2d84,0xf15e02c8d84f19df,0xbbf784f11613bfd8,0x4f3b4d3e94a502cb,0xf3847035f9d1fcbf,0x3a3f981e155f9b28,0xe8470ae948070360,0x783fa3f384747f2f,0xce11d1f9d1f9c28a,0x7e6fce13bf384748,0x1efce909df9d012b,0xf303347f700e1bc0,0x380700df9b201ea1,0x1c2b7e708e903606,0xc3f7e708e903606c,0x3f7e6c8470469a81,0xb0adf9eb50de3dc3,0x79a707e2cc3195b0,0xde49c3788b0ddfec,0x379da7ebe997ec70,0x13c230afc7f3e813,0x27dee71fcbf97f3,0xe8c2fe630fb1e84e,0xefcfe7cfe7d0360,0x6c0df02381a05f10,0x3611bf98471b616c,0x6dd1321669c1f8b3,0x2b656c6d7fb1b6b1,0x9117bd8f43f846fe,0x5fcfa98c19f7b9c7,0xf2155fcbf9f4617f,0x3187d8f04b073e7f,0x30ffcfe7d03606c0,0xdc43d81b0ff108c0,0x4e1fcc238db24e36,0xdcb9a780638c5995,0xb2b636c458db8248,0xb4cfe4cfe4cfe4c6,0x3529437a86f52464,0x3f30a667f347f308,0xe4299fcd21199fcd,0x1fcc238da643f981,0x267f3035f9849351,0xfc9a86a48c87f302,0x694a1a23d0d11e91,0x34c87e601cd47e74,0x93f3751ca84702e1,0x1cd384734ebaceb9,0x5b2b611c45846ff6,0x11ced30e7e7035f9,0x85180613e01c0d7e,0x700e11bf309b00df,0x9c27806fcc25c038,0x3f3740389afcc24b,0xf37f303601c6f892,0xb5f9c6f8070c5f9,0xc4d807084f0a5f9b,0xa37c25806fce01c2,0x77e611e2ebf38931,0x75f98218ba0562ec,0x158071be01c03807,0xe100f500e37c6f,0xb00e26c0389300,0xe37c6f08b00e108e,0x8c03d46f84b00f5,0xa92702ea4cd383f0,0x4ea4cada9210ea4c,0x45a92ff6a4ced494]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xd01807,0x6849810e81207684,0x881c0d01c2809807,0x380011e040140000,0x210000768458100,0xd000010808028000,0x82039c1b40e000,0x8e7e2fcc1080b081,0x7080b07e09c1fac1,0xfbc22fe1fa92301c,0x6010fee1781ce83,0x207f607034071302,0x600023c1ad010fee,0x1781c07f60000420,0x2254204080200,0x84046a0e83400,0x34026040d683583,0x400134fc6018200c,0x2d80315e02c05803,0x19e00bf5802fde00,0xc077fefd4ab40e03,0xfec00001007f60,0x21020ac1511a,0x43a04820a81c082,0xba84a071302601fd,0xbfb041582a214080,0x415000021010082a,0x41020ab8348,0x1c00120abf17e60c,0x40b9c301670c059c,0x33ae70bf59c2fde7,0xc07c3f52b274197,0x8bd089d41d7087d,0x3b4e833514e0a885,0xd4437419d4437425,0x843b6075d42f82a2,0xf4e82ae0e6cd425,0xd42bd425d4258433,0x8079d6a1a8dfa7eb,0xe634c0583f04e34,0xc058d2fde34c077e,0xaff498a108818561,0xfe15c198570661ec,0x1184a1f612c1984b,0x643886f8872de10,0xc438870ec3dc2b84,0x30fe10cbf856fd60,0x5c1f82701602ccf7,0xef33e03bf57fa3b2,0x2709821084240a42,0x11284109fd898264,0x3c890e812264220,0x89cfcd9a0ee27084,0x26403a8902809f98,0x88c82a240a421403,0xa123789f9b1c19c4,0xe7e6223f17e2fce2,0x48b102f0fd71016a,0x4c13c3f5c3f7adf1,0x7f0fd4a5c8421304,0xf130421a01989034,0x8e21081cf81c49e,0x278906c86246f340,0x8e2788ffc8483706,0xc9005106dffc310c,0xa4f41b219ffc0f36,0x9a83648370c60de,0xa26c0b80b23626c1,0x389afd626bf7a471,0x7e26e6389b244a40,0x421384c1084fc452,0x108942084e130421,0x3241bc4fc44fc44f,0xcc44109f8c2288a4,0xe84226422089cfcf,0x42709f8ca308a421,0x41b836480287e6c8,0x6218c4fc5f9888fc,0x5f8bf38622c40bc4,0x5c3f588f3170fd7,0xfde91c5fc3f52b6]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x1304c,0x1084210842210921,0x284ffc4c1404c340,0xd1308cc433121902,0x4421404264082230,0x4810842310921484,0x2239f8d044909d88,0x17880b880b5d609e,0x227e222c0d7fb87e,0xe42e421084210863,0x1b0461b04610847f,0xe4210cc82e6c1190,0x5e289084250c6c13,0x86c13c421b5e3609,0xc4517e643609036,0x9036310ccd8c455,0x81f02e07ce5adf04,0xe07c8181f01e13bf,0xd81f01607bf72611,0x304c108421084221,0x921284ffc4c1404,0xc132028c4c108501,0x84664172320ac61,0x12042108c42484fc,0x44223f17e3411242,0x76205e1fae202d75,0x827889f88bf035fa,0xe1fb90a908421084,0x218c6c1186c11842,0x11ff90843120a919,0x56309084250c6c1,0x3c6c138421a1e7e6,0x4360903609081f02,0xe07ce5adf04e07c4,0xf81f01e13bfd81ef,0xde078a11ff6321e8,0x320cc7b1045827e0,0xc843b64198646183,0x20bb1fcfb10a60b8,0x9d843108930c4118,0x4257eb02e4ac4b83,0xf04e4ac4f92b01df,0xabfd92a26c6f84c1,0x3042108421088424,0x84a1404c1404c140,0x4c2604c108501084,0x482e22320ac61108,0x42310921484223f1,0x7e34112427621ce2,0x2e202d758278903,0x880f035fee1fb901,0xa204a204a1084294,0xa449f8a217a204b8,0x4ca204aa0ca204b2,0x2aa204a10e12e852,0x191450a9291e7e2e,0x7318fe5d0461cc11,0x7ef04602c1f826fd,0xdfbc1180f155fe8f,0xc3f17e2fc604bf18,0xa2fc5f8b25cc79f8,0xbf18a6fc604bf17e,0x2c12b289b2f3f164,0x71942181f0865087,0xd1d5f8c618030665,0x3dfffa3abf1862c,0xe3207b265c0b80b0,0x1665bf799780dfbb,0xf795701e65bfd26f]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x1404c13202,0xe44c1404c2604c23,0x302dc48640913182,0x10b5108422109212,0x8421404211044609,0x210846212427e22,0x111cfc6822484ec4,0x5c40bc40583f04f,0x113f101e06bfdc3f,0x722c1304c1405c14,0x4c340d27092c429,0x13f1e4511085a8a0,0xbe04ffc421108490,0x9f88842f08422089,0xe12042142311a069,0x9213f11089a7e34,0x11242d40f85b03e2,0xbc0580b03e33c0f8,0x9f09e03c0f7fb03d,0xfb93c8982609ff89,0x8264059899481a26,0x125882225320c884,0x210842648862484a,0x1085010844111824,0x84281a2a1892160,0x427e6e6520688921,0x3b10b7154f134e13,0xc13c44fc56384eff,0x712b48f5514d5025,0xd0bdf8c51743d541,0x97419541964757e3,0x1854a73f17411539,0x4c8c2fc5ca745153,0x94c53a50355e7e2e,0x7319035d1d5fbc75,0xab301602c758270f,0xe27c4580f1d5fe90,0xd898260982108421,0x8842484a1404c13,0x202c44c340d1308c,0xc43312190244c80a,0x210882230481084,0x23109213f1108905,0x5f8d044909d88178,0x80b880b5d675e227,0xe203c0d7fb87ee46,0x4280a0210a021404,0xc108842404e14011,0x404c80a008a047fe,0x28120ffe1d89d012,0xe210a02e08462120,0x260844d3f1140502,0x6090c45124310cc5,0xa809980622405a7f,0xf0e5ffc0583f04df,0xfc817fe2bdffc078,0x1eff5ffbf72a5803,0xe8031d6100610060,0xfffcffe14c228c01,0xf401c44983f9f3ff,0x8d7e12b00600fa17,0xc79803005ffbff15,0xaffe1dc0115709e0,0xbff87700610c858,0x1707e09c857ee2a6,0x72c7f80f215fec85,0x7ee4ae2108421084,0x280984a118270842,0x8022132041120250,0x84289221404c7e74,0x2305134421405080,0x7a83f389222305a2,0x605023310445a80a,0x77ff02dffc8dadf0,0x4dffc817ff01dff8,0xa5adeff5ffcad25d]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0xa528e,0xa4377e700df9d1f9,0xd1f9fa8365f9d28e,0xa3a0dd1f9c4da3f3,0xa3f386347e2fce8f,0xcf5473f3863a84b4,0x73f3f6a0cd24e843,0x6e906e18c1b7e7e,0x8370c60dc31862fc,0xd9005f9bf37e70c6,0x188037e6fcfcfcd9,0x24e05cd391b48e49,0xd2398b48e4cd2380,0xf48e85d239266860,0xd01c07686b810e81,0x207686a81c0d01c2,0x801c0738001a6040,0x1400000210000768,0x678100d000010008,0x2800000822700e0,0x21020181080b0817,0x80b07e09c1fbc1f,0xbc2f3e1fe91501c0,0x7011a85e073a0c83,0x4070340713026000,0x34c1ad010fee1781,0xc07f60000420000f,0xc551840802000008,0x46a0e834000340,0x26044c0340420403,0x200c2d80315e02c,0x580319e00bf7802,0xfde00de77feff4a1,0x40e0380e00000401,0x4000002101da1a20,0x43a048340701da84,0xa071300701da03b4,0x32c0806800008004,0x140000041138070,0x108100c0840b8405,0x84059c33ae0fde0f,0xde179f0ff4891d06,0x5c33f4fc75075c33,0x74ed3a0fc7514dc3,0x2f510dd067510dd0,0x9610edc2ef50bdc3,0x274e82aef3f1d425,0xd42bd419d4258433,0xd451d6a1a89ba7eb,0xe634c0583f04e34,0x8c78d2fde34c077e,0xaff497210c618563,0x1615c198570661ec,0x6184a30e12c1984b,0x662ac618872de10,0xc438870ec60c2b84,0x30fe15c85856fd60,0x5c1f8262fe25ccf7,0xef33e03bf57fa3b2,0x701c00000040140,0x2101fd81c076,0x85e810e8120d01c0,0x76a1281c0001da17,0x60403400008e82a0,0x4014000004113807,0x1ce108c0840b83f,0x58405b2f04e0fde0,0xfde19a70fd48af9c,0xc631c81b03606f20,0x8c0d823c8a2fff98,0x8ebc893c81bc81b0,0xcf9025fff213c0f8,0x1fc8cb03e3af23cc,0x3787f881b8857036,0x1fe215c27c44184f,0x1b710ae38c0b80b0,0x163fc138e2fde3fe,0x698e2ff638bf727e]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x1c0,0x703407035a84a070,0x15a832073a0cc038,0x6efce1b8003dc1ad,0x1fd80000280e13f,0x30000a000001e204,0x8000035a1ca0028,0x1a80637601810810,0x20180d00a40d4018,0x5b0062bc0591b006,0x33c0193300603c01,0xa16fd5fe9582a29a,0xa04ba0eaa0cba15a,0xa0cba15aa04b208a,0xa0ca943d5ce742b5,0x3a0ea98fe5ca741d,0x5394c5395a1c6a1b,0x6365ce63a1180b74,0x3d85b0f6c0cd39a7,0x7e2cc3d9330f603,0xc937fa4554751d00,0xdfdd21bbf3847a1e,0x7473f3847a857473,0xf3f6a0cd24e8334a,0x3f37e6fce07d1f9d,0x1f9fa8fe5f9c237f,0x6fce8fce06d1f9d1,0xf9c37a3f17e747e7,0x48070de8fcfd481b,0xe1bd1f9b20fcdf,0x9bf384708c04bf37,0xe7e7e6c86f24e1bd,0x599a723618c1386f,0x2661bc5f86f42e1b,0xc933690380e03800,0x14050a80d,0x1c076a1281c076a,0x12810e812fce3781,0xc07681a000007010,0x20000082a0028105,0x62ed0084080fcc03,0x80520415840b84d3,0x84d39c33ae126610,0x1e142e49bfd25473,0xb43c74ed3b5065c3,0xbe128ed8437d3b51,0xdda742583b4e82a,0x385da83305621c31,0x863ad4351bc02ea1,0x46378eb92702e34,0xc8d83f04e34c998d,0x301e348e9926ff48,0x80e038000000000,0xa0285403fb0381,0xa0380ed4250380ed,0x425021d024000680,0x1c043f3741500,0x11bc0050226c03a,0x1ce13f37e712402,0x93f364205c249c24,0x6d49827093308bf0,0xa175be4992dbfb1c,0xefef4395fde9fde9,0xfde871c0186efee0,0xac158a7a7f70560a,0x8e182b05e37bfb7f,0x6fedfdc4385f0c61,0x8bfb7f70be17c317,0xf6fedfdc438572c6,0x1880186305dfdbf5,0x81701646cb38272c,0xe4ccb38bf2ce85bf,0x57fa54506c6fc1b8,0x63760dc0383700e,0xdbf980636e0dc03,0x86f06e100dd06e2e,0xc5d89300e0dc5d83,0x70c62efa2ec03837,0x8bae83706e0dc31,0x83706dfcc1b86306,0xe18c31836ffdffc1,0xb83706e106f506e1,0x8c1b8370c6188018,0x37a836fe60dc3183,0x707f30460dea18c2,0xb7eb02e02c8da470,0x4e91c99a4701e91d,0xba46ff691c913d9]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0xfc60ebf1226fc5f,0x8bf1222fc64cf10f,0xf3f191097e307611,0xd843626c53641d9,0x3f193226c47f0fd1,0xf7135f8f9f8c4d86,0x211340fc1fac0b7e,0xafd60fcc57eefdc8,0x5c4b88b01dfabf52,0x3913f113f1108481,0x3f1108427e242104,0x253f18f2243f1812,0x27e227e2681e27e2,0x4f09f88942408427,0xe2fc4c22084e128c,0xe128427e26211f8a,0x282208d11c5e817e,0x7efe80be7ebe98bc,0x7ef65e03f9fa934b,0x9da869da832e8a3a,0x7419a76884bb5095,0xd0274e83b4c853a8,0x42c8f309dcffd9ad,0x421107506750ae10,0xfe114613e9fac0b8,0xb0163fc137ef13e,0x3fbf78ff01e3fbfd,0x2031084fc4521285,0x2108422188214a44,0x1c4fc44a1484213f,0x11504415250c4828,0x9f88a4c86b470942,0x141b83648028a088,0x2a43117205f202f1,0xfaf1fac4798bc7ef,0x48e03f1fa90c8842,0x7e22909429084290,0x88620852910313f1,0x128521084fc44fc6,0x82208527e31e44a9,0x421a4a1890113f12,0x4bd1e45214990a44,0xaa384a149f8c1b83,0x648028a0882a4311,0x7205f202f1fbf1fa,0xc47c07c7ef48e03f,0x1fa94e3f17e2fc5f,0x8c517e2fc628ca1e,0xc79f8bf17e2fc63c,0xbf11fe3f5f8c0f7e,0x3e7e300600c0f7e3,0x285300607bff8cb0,0xc600fa00c0f8cb03,0xe65c0b80b23665bf,0xd99707dfbbf79570,0x1e65d47243421088,0x1284294a45319790,0x840fb4390a81287f,0x28421c8862894714,0x3f943110d613c278,0x2302e08eb782304f,0x29e538ff92e08bf5,0x90b57c6b81a0380e,0xd0f90381a0380ed4,0x25021d024500380e,0x70003dc000000a02,0x9c3d4540001a0000,0x70102000001ce00,0x280a1bf40210203f,0x301e01480e84d384,0xb845b83f04e1266,0x101e142e49bfd252]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x3f18a6fc604b09,0x3ca0cbf9832fc60c,0xbf17e2fc5f8c892c,0xbdef3f17e2fc5844,0xdf8bf97e3e7e3294,0xdc7a28c097e30dd,0x9c63f987f28aafd6,0x2ad598ab0163acc5,0x7eefde38c078aafd,0x48e4421285291251,0xa429308620a4270,0x942109f8bf122221,0x484fc6822085a138,0x52741913f19461a6,0x84e10a42909f8d0c,0x4921f98882278dc2,0x784fc680945c873c,0x80bc7ebc98b87efc,0x7eb11603f1fa9318,0xa5224627e2253f18,0xf2254a0c89f88a54,0x86227e24f0a42109,0x4290842930862084,0xa1284213f113f1a0,0x8821384aa384a10a,0x1c0324114110548,0x6e2e3f7e40be405e,0x3f57ff3178fde18c,0x7e3f525b2788fc4,0x887e30248a7e3064,0x8fc498a12123f137,0xbd1e48fc4842209e,0x210c637a46211444,0x109421e4310c4338,0xca37950248a318d8,0x21b0aa10d437bc08,0xccfe616bf9aa6fe6,0x69bf992703e62cad,0x95afe6b1bf992652,0x6a52a04aa30b9f8b,0x94e531f8ba0ac537,0x4255394c7e34c5d0,0xbe0a91d742554217,0x419545364337e318,0x5ca82aaf3f17398e,0x7f2e8ab02e4bc4b9,0x2f0160fc1392efde,0x4bc078aaff489d10,0x251025084214a522,0x4fc5c47d10255026,0xccef4409421c465,0xa4790a9291e7e2e,0x7318fe5d04605c11,0x7eb04602d419d6fd,0xdfbc1180f155fa8e,0x189f889f889f8884,0x813f110842210821,0x4157e2474487e302,0x44c13f133f181f19,0x44fc48fc7c46c4fc,0x45055f8c531204fc,0x5f88982308821385,0x54ca128423108fc,0x5141104688e2f40b,0xf405f405f3f5f41f,0xe3f7b2f01fcfd4ac,0x44fc44c1384c1084,0xfc44290a44a10427,0x321289cc23227e22,0x609f8bf17e71344c,0x2604c1684e14b509,0x45261177e7a13842,0x148528bb17483fd0,0xfcc4413f38622613,0xc263f30422c40bc4,0x5c3f583f3170fdf,0x45622c07c3f52b2]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x13c4,0x2d64216927884e10,0xb39a0d988594d023,0x89e216327bd17624,0x909e989d92269a0f,0xe63591c4d6129084,0xe10b0c5d8ba41fe8,0x8ba4310d026a2ec3,0x1244d33f9215f862,0x574d07f30a49a2b7,0x962e922e8158bba,0x7eb02e02c0583f04,0xdfbbf72b255e22c0,0x77eaff648c9133ff,0x78aaf8a9fb8545fc,0x94f7f3e29afe614f,0xa0ef3dc29712626f,0x87e8fb893e7f3e7f,0x31afd0be2494928f,0x134a2bf98d650e21,0xc4989312409c4984,0x2fd605c1f826fddf,0xb94193711603bf57,0xfb2464893093c4f1,0x8427884e18c623f,0x1348882789ea4272,0x78cfe49e349fcc29,0x223d0248427bd421,0x886911042728623f,0x1440321886911de8,0x13425226d14fe605,0xbf97eefe646bf982,0x703dfbd7580efe5f,0xebf99224e44f13c4,0x2109e210c6311f89,0xa44413c4f109f93c,0x67f24f1bcfe63a91,0x1e81242109e929e7,0xf2621a4447a04909,0x4311f8a22e90c434,0x88ea1291368a7f30,0x2dfcc057f3015fcc,0x137eefdebac457f2,0xff5fcc91279318c6,0x7f263529437a8fe4,0xdea60cc318c4eccf,0xccc6f3298379fcc3,0x3319f9d0de5409a3,0xf937944e62e9a86a,0x3f933ffa60d07e66,0xa3f934497e7125f9,0xc2987f30a68fe5fc,0xc5584702e11c9b84,0x704dfbbf7adf01e1,0x1bfd84701611c912,0xd02789e278842788,0x4318c47e2691104f,0x13c426e4f53d09e3,0x893c67f24f13c421,0x352509e33f921bcf,0xe6089094311f8a22,0xe90c43488ea12913,0x68a7f302dfcc057f,0x3015fcc137eefdeb,0xac077f2ff5fcc912,0x742109e26084c130,0x4340331206611442,0x6782624f1084f139,0x6c8621984541b7f,0xf0c49793c67f247f,0xe4c3ff83706c9005,0x106c8621a0091d06,0xc906e18c1b744d81,0x701646c4d7ef136e,0x4c4d7ef48e03c4d7,0xfb1364894a908426,0x9e2609c21a01989,0x3408e21084b784a,0xc9e2789e8364310d,0x2389e23ff270906,0xe0d9200a20dbff86,0x24a49e33f923ff83,0x647fe681e433ff7f,0x31860d920dc31837,0xa89b02e02c8d89b0,0x4e26bf789afde91c,0x789aff626c912cb]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x4,0xf13c4f17f2fa4f52,0x1393c67f24f1a4fe,0x614911e8124f7884,0xf78bd90863188fc4,0xd2223c5bc84216b2,0x508621a444109431,0x1f8a06f90c43488e,0xa1280768a7f3015f,0xcc0b7f316dfcc137,0xeefde22c077f2ff5,0xfcc91299f7b9c846,0xfe5fcfa30c09f78b,0xdf0bcf1fcbf97f3e,0x8c2fe608f8b4955f,0x423f3f9f3f9f0ddc,0x40dc3f9c423e4230,0x3708e36c598db15e,0x2c057eefdec7c07,0x8db2a636da320c21,0x84e70bc930ffcd4,0x3125c2e266115c85,0x64213de2a642709e,0x7e64310cc22884c1,0x384f723abf3a1248,0x8364310cc26b9064,0xcfe6903ccfe492f4,0x79331fcc1122bd0b,0xdf991f98197e6e81,0xb1ee06c0581b1662,0x6bf781afd622c078,0x1aff606c912f0260,0xbb9752789e26201c,0x31278cfe498331fc,0xc2922b1064842138,0x4c3ff33f33118661,0x144213c4e4032188,0x6611442403806482,0x20190c43308e8064,0x8070de01ba07bf78,0x1f02e02c8d81f04e,0x7bf786301e07bfd,0x81f244a88d134de3,0x78d0360197337a8f,0xe4dea40d7f31d4c8,0x81b074c6319fcd1f,0x9d206f286e524644,0xd83a6341b29e6a1,0xa86a48c8a403a40d,0x31b0a8066a403a4a,0x1ba90369481b034,0xbd1509e16c27aa7,0x12646c278b2fddfb,0xc27ac709dfec2792,0x25c2fc5f8bf17e34,0xc628c19035f8bf17,0xe2fc5f8c61917167,0xb9e8c2fc5f8bf12c,0xa535f8c0d7e3e7e3,0x2840dc43787a1036,0x1fc0d8eafd63adcb,0x80b8063ac597eefd,0xe38c078eb82c87d1,0x1cd102510bd10755,0xad506550651077d,0x1d5f8c61420b7a21,0x7a150ad4a441df46,0x17e2843a0ea14862,0x14a523cfc5ce63a0,0x6ba14c2d853a4602,0xc058531661ebf785,0x301e3abfd22a2789,0xe2788427884318c4,0x7e26911042da4f53,0xd09e3893c67f24f1,0x3de21632508621a4,0x441094311f8a22e9,0xc43488ea1291368,0xa7f302dfcc057f30,0x15fcceb7eefdebac,0x77f2ff5fcc91244]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x52,0x94a31ee7f6e541d7,0x2990354a82a6354e,0x54098a705d4e82ae,0x542f8a709e07c151,0xc3055d05624c1573,0xa0cc219dec84f09e,0x38c277eb02e4bc8d,0x92f04dfbbf792e62,0xe4bc5f8feff48d84,0x2108c48842140114,0x4c2508c11871085,0x5c4282e2140505e,0x8a7084282efc5f9d,0x8c1415141710a02,0x8104482e27f6fcc4,0x460a0abf3892fcf8,0x4662088a0ac1784a,0xfd605cf39373ce09,0xcf37ef3ce22cf3a9,0xb5bdfecf380a56b2,0x94a4c6320cca30f1,0xfcf252940c2c9909,0x6502611cb9263190,0x86518613c0fe4299,0x4238c215c6f86210,0x8e0cb215c2390ac8,0x7f02e1fc0590704d,0xfbbf787efd695c07,0x87efd486c08442f0,0x2110240802008718,0x30200a0204c02008,0x4010040008000001,0x1008020000380000,0x80070146f0140001,0x1631000100c0a412,0x80b281728b7288b2,0xbaec7ef280efd5fe,0x90fa239a204ba15a,0xa0cc0d8eaa832842,0x10a52912e210e83a,0x852188529507620a,0x206e1ce63a068277,0x42985b0a6a9c6b80,0xb0a6ebc3d7ef0a60,0x3bf57fa39c842204,0xa20ea10a52912c21,0x1025d0950a447362,0x110bd10bdd095508,0x5506510be50a5518,0x54a5473440f7fee7,0x31d03e32b9fac0b9,0x7b2365e98197b04e,0x4bbf797b01e55bfd,0x219f7bdec7206c0d,0x7f3e8a2fe608fa0e,0xfbd88ebc84fc7f3e,0x7f30a7d025fff213,0xc0f7f3e8f2fe63af,0xa17c37c40dc40d8d,0x7885709e13c4184f,0x1b613c2190b02e02,0xc8d90b04e38bf78f,0xf17e42bfd90b3b49,0xb89ef109e210c631,0x1f89a444109e2789,0x4218869111e8124f,0x13de8aa4e131887e,0x67f2681a67f247e3,0xe8a2693f9822447a,0xe9094311f8a20d9,0xc43488ea1291368,0xa7f31edfcc8d7f2f,0xd5fcc1389afdebac,0x77f2ff5fcc912ae]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x3def7b1c8,0x1b035fcfa28bf982,0x3e8a3ef623af224f,0x1fcf9fcc33f4097f,0xfc84f03dfcfa3cbf,0x98ebe8f30df10371,0xae06c3fc42b84f8,0x84f1b710ae42c0b8,0xb01642c138e2fde,0x3fc0790aff642bf7,0x2620280a028d89af,0x280a74210280a74,0x21021502451240a0,0x294002946b400001,0x5010a812230000,0x34a0028005010200,0x45a8600e70014,0x708140500ed24c8,0xac816c8b6c826fd,0xdfbb222b2a6bf57f,0xa4eea539ce540988,0x308dfca946b5c6ad,0xce54097419531fc9,0xa333aa718f539462,0x55a1cba76a11ea11,0xea1181b8470f62cc,0x3d8af01602bf77ef,0xf622c3da8afd654,0x8f90000039c6ac1a,0x5000a0380a71a715,0x2078000528cd800e,0x280e001c0508000,0x680e029d0840ab3f,0x3a01fd800e069d0a,0xc400380a542f039d,0x640a542f132903d,0xf981f98197e6c847,0xb8405845982efde0,0xfd611161535fabfd,0x2b3447342110d60e,0xe8d4ba06b9084220,0x4a9ca8128971087f,0x665d0a440142b503,0x70ad40dd40d02f03,0x614c2d85354e35c0,0x5853165fbbf7853b,0x6dfabfd1d0440944,0x9442f441d541954,0x1954194409f4557e,0x318508812883a851,0xa752a04a24fc630a,0x10e32a8521885294,0x8f3f17398e7f3a82,0x30b608e218230161,0x4c597eefde08d638,0xaaff48a80a01a500,0xd18140038068400,0x7f60d01c28360502,0xa814a041582a634,0x10541a742103a0ac,0x251417044d0000e0,0x4150415b45d8ba08,0x2a00681a10010560,0xa8e10415069d0641,0xa82b094505e2ec31,0x8ba08ba0562ec1fa,0xc0b9c301670c139c,0x2fde7099f9c31167,0xd4d7eaff4d214a3,0x3aa336a7199728cb,0xba10a8cab207b94e,0x82aa8e70d624c4d7,0x45353a29aa17c495,0x415327055d0860ac,0x4382f13624ba2481,0x3892615fac0b92f0,0x4e4bbf732326e4bc,0x4592f535fabfd242]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x2,0x9478c08540903812,0x29c7840a0380a13,0x12029404014001d,0xf0280000840528ec,0x8100001c04000200,0x14e3720513c05014,0x80008200040a0190,0x15902d90158fde0f,0xdc963f76407e3fd2,0x4402812021fdc2f0,0x3950640e7f70840a,0x380a27052000ef8,0x10fee1781c0d380e,0x7f677400008403aa,0xe3960403400200a0,0x4006b46dc1a278,0x1a02940d00981000,0x20403040185b0062,0xbc0580b005fbc018,0x3f005fbc0180effd,0xfe960a94a5419812,0xe71dd72992852a3a,0x7064e4a9ce728edb,0x94c73a10ab8a7421,0xd6958939cc642774,0x338f76b6d6c33bf7,0x7ee4c33b0f0ce03,0xc83b0e384a832a3b,0x2a812a3aee3aae3a,0x6a72992742582a6f,0xdd09551ce0cba12a,0xa29b219c8ddba17c,0x15382e84aa8e7086,0x63ba12aa29b219c8,0xe8b9505544ce4e73,0x1d125cfd61cc9780,0xb25ce7c1f82725df,0xbc9780efd5fe9474,0x2139b0ace5c2b393,0x6615c1987b04612,0x9c784b2de0ccef84,0xb14e199c58870662,0x1c2126240e15c2b8,0x7f0ae5fc2b7eb02c,0xe1c4b83f04e67bf7,0x99f01dfabfd1ef02,0x81203fb001007f60,0x1c000042041582,0xa704085409041582,0xb14c0a0415745302,0x89c04810560a9bf0,0x200fedfd820a8140,0x80082ae36a0513,0xc082a07380020800,0x10280e40b9c30167,0xc059c2fde70c1f9,0xc2fde70c07e3fd2c,0x28120000804800,0x380000840948de8,0x10a81207f6090180,0x5024e8a605025237,0x6040000601400125,0x541271b30289e14,0x80e7000410002150,0x1c817c7ebc80bc7e,0xf526e4f1fbd7580f,0xc7ea497084dcc2b3,0x6f0ae0cc2b8330f6,0x8c2536b0965bc19,0x84b14e199b388708,0x621c2125e40615c2,0xb87f0ae5fc2b7eb0,0x2e02c0583f04e67b,0xf799f17dfabfd1d9]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x280a,0x2b47fc0a029d084,0x854090380a1400a,0x294002800028085,0x1fb000420001a001,0x4040002001480008,0x200040028081484f,0xc6806405640b645b,0x64138499648b6407,0xe3fd22400000701c,0xa0380a71f9000426,0x528f9800e028,0xe028001000e401c,0x53a0c8004100020,0x1ce8320738fe81c,0x50982901c050982,0x93f30421cc202c22,0xcc0193307eb09170,0x80f87fa47e88e688,0x12885e883aa3faa8,0x32a832883b2852fc,0x630a107ed10750a3,0xf2a5224fc50871f1,0x4290c42b4a479f8b,0x9ccd40d742985b0a,0x62bc0580b0a62cbf,0x79330a603c757fa4,0x2805034000140038,0xe0680e000420281,0xa02940d3a2981da3,0xce07f60d0a008340,0x7200e0415d1f7000,0x8200040069d0841a,0xd1e90681a14050c4,0x1a06850142018200,0xc3980301670c1380,0x3356009f580322e0,0xc077eaff4a7d4a5,0x1f353b4e842a3e2e,0x5324a8a7025d054f,0x7b95c93950054e8a,0x6fecf6bfb7f70062,0x6ba29aa17b235c8f,0x2c4973f581725e09,0xc977ee7ae4dc9791,0x725e03bf57fa3fa8,0x8128812881284214,0xa5224fc510bd1025,0xc7a5102550651025,0x90cd102510750e3c,0xe85218854158e6a4,0x79f8b9cc82afe5d0,0x461cc1180b04602c,0xbd826fddfbc1180f,0x155fe90d08421084,0x28098211084609c2,0x10a0088501304222,0x9c2648423108c141,0x5108822405a14050,0x2609e23310a45a84,0x517e622405a7ff02,0xdffc9b9e704dffcd,0x57ff22dffc0781af,0xf5ffc0523b7e2fc5,0xf8bf17e3075f8c61,0x933dcf3f17e2fc5f,0x8c257e30260795f8,0xc0d7e3e7e2fc617b,0xf18c32640f7ffe8f,0x2fc611c610ae06c2,0x57e30ae18c311461,0x3632ca3ac0b8eb0,0x1665c138eafd5fbb,0xf795717e3abf528c]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x10883a0422048,0x1004014090140413,0xc27e204010002008,0x4014000042021107,0x4080219020085211,0x200002090000442,0x80002804f0800108,0xc0942d945793f594,0x594677eefde501f,0xcfd49140a521f029,0x10240a521d020080,0x480e0284c1480a02,0x8000000a70002103,0x40501c05014e41e0,0x50000701000114fe,0xc000008200042a01,0x8fdd902d8fd59016,0x37c1363f7645fe3f,0x522a0380e0000002,0x5014000840862,0x7010ea620769098,0x1c000340401da436,0x4000474150000a0,0x4800208001098070,0x1c26098fcc10a6f0,0x7eb080b52609c1fb,0xc1fbc22fe1fa910b,0x9da433a83aed4197,0x217d3a0cd3b42add,0x27509455cb77409,0xd3a11e5da66a10b1,0xac31743166b5084,0x41d425d42b843f80,0x798dfa7eb0e602c0,0x583f04dfbbf77eef,0xde22c077eaff48d5,0x10251025084214a5,0x224fc511cd1025c8,0x4d10250872074291,0xe81314d52523cfc5,0xce631fcba08c0b82,0x2fd608c05a8304df,0xbbf782301e2abf51,0xbe8130260ea11832,0x83e0cc0982318639,0xc0984a81604c1981,0x315604c538a714e3,0x9c718c3096128a30,0xef21608bf58173fe,0x2c1f826fddfbcff,0x80efd5fe8ec81c07,0x1c0700004000a02,0x80010810540e0680,0xe03b50940e044703,0x80870340711d0000,0xa04800208001080,0xe0384c131f98214d,0xe0fd610160fc1383,0xf7820d845fc3f520,0xb741d720bd209d41,0xd769da741911e39b,0x88ce855ba0ee903c,0x4340ae83ba669913,0x5d1359ad421ad423,0xc226e9fac0b7eaf,0xd60fc137eefdd01a,0x188b17dfabf51f0]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x741d7,0x42bd235d41d769da,0x741905639ba12ea2,0x1ba0ee119ba0ee9d,0xa82b055c4f59ad43,0x5a84ba84237e9fac,0xb8d30160fc138d2,0xfde34c4b8d3115fa,0xbfd1e01305e1404c,0x1404c33f927892c4,0x2913f1f46110bc28,0x301704211084909,0xf8f917884245a210,0x88850842312233f9,0x212427e2211044f0,0xb541124244afe616,0xbf98aefe625bf98c,0xefddfbc4580efe5f,0xebf980a506a8a6a8,0x12e85efc630b918a,0xa0cba0caa10b22ab,0xf18c2a8a6a73f145,0xee822a72a10b228b,0xf173f1722b5394c7,0xe2e5187579f8b9cc,0x73f9745580b156ac,0xc5589707e09bf77e,0xf11603c557fa4910,0x516c018eb080308,0x307ff87ff0a608a,0xe00c200c1782f027,0x787ff1ae0ba29803,0x5ffc017ff0ee00,0xc2f87700600bff7f,0xf1e63cbff8770062,0x1c3b9630c600bff8,0x5300621bf581707e,0x9cd17ef34625cd1,0x80efd5fecd180a57,0x8210982f08421084,0x42120b89f8898282,0xe2808505c42111f8,0xbf11404c1417130c,0xfe49e10842328848,0x2ea8c221104482e2,0x82b41120b8a0abf9,0x8173ce4dcf380b3c,0xe0fcf37ef3ce03bf,0x97fb3ce029314157,0xe305604bf18c3055,0xf8c9fdc157f7e7e3,0x5629c1581305615,0xc1582a8a60ac1582,0xb05df8c1544f0561,0xc1584305629fa2a,0xbf18c30560ac1582,0xbe272fc60ac15e41,0x589b055fac0b80b0,0x1602c0583f07dfbb,0xf788b01dfabfd2c3,0x73b48974ed419742,0x1d3a0cd3b510dda8,0x4ae813a84ae83b4e,0x82b085d14e0aba24,0xb3509750af5a86b1,0x15750ae11c11d3f5,0x8171a602c1f8271a,0x5fbc6980b1a622d2,0xb7fa41e885e8812e,0x81288d10a204aa04,0xc199de881284210a,0x529127e2843905a1,0x48f2152523cfc5ce,0x631fcba08bf58230,0x2e08c058e304dfbb,0xf782317e2abf51d9]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x14,0x501c07014e83205,0x14e832042a0ed21,0x399fc800a0294070,0x2808541d1180,0x2470010a100000,0x29c63c0050114846,0x600003c41a102903,0x4029024c85ac8aec,0x91ac8cefddfbb203,0xb11ec277fa4e4881,0x28812885e883ae49,0x2a832a8328812c87,0xaa8c2881284220ea,0x95085506512f4834,0x21c9150a4310a52a,0xea206f9ce639fc8,0x2f741185b04753c1,0x1af30a62ccad95b0,0x4603c937fa468fed,0x23bfb843a7f7a7f7,0xa7f7087491600c0f,0x7f7a7f70560a98dd,0x3fb843a8e712626b,0xfb7f6fee21bfb85f,0x8600bfb7f6fee21,0xc437f710dfdc4388,0x72c600c4d8920b5f,0xdc01852fed20c938,0x1707e09cb395b2cd,0x21cb380f2cd1dc93,0x7fa5b0e76a5a76a0,0xcba30e9d0949da48,0x2ed4257409d3b904,0x5da63210ba30c277,0x725a47fa857ad421,0xa82306677ea15c23,0x82306750fe05c3f8,0xb1fe09bf77ef0fd,0xfad2b8bf0fdfa90f,0x4118230a51ec3d86,0x70f608c3f8e30fe5,0xcc119df2f608c694,0x770461ec11c233fe,0x4ac1187f3fe9ac97,0x92f25cc5cbd8ff2a,0xe82cdf82346634c6,0x914b1a64aa398d32,0xee9582b8d30fe7fe,0x75a576461ed29273,0x211074084409020,0x80280a028082784,0xfc40802000401080,0x2800008404220e81,0x46e0413c040000,0x46a0021420000050,0x9e100020181285b,0x28af280b280b28ce,0xfddfbca22f9fe91a,0xb9da46fa83aed419,0x7421d3a0cd3b510d,0xd027509621cb7740,0x9d443741da76a10b,0xa29c15713f66b510,0x61ad42bd4258433d,0x42b8dfa7eb0e634c,0x583f04e34bf78d3,0x42e34c077eaff48d,0x7def7b9c7f2fe5fc,0xfa30bf9823e8c3ef,0x6119fa11c55f3f9f,0x4097f30cfd0279c8,0x93135fcfa30bf98e,0xbe8c31bf10371036,0x19e215c23c441847,0x1b7109636c0b8db0,0x160fc137eefde95c,0x458daff636c05272]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x10560,0xeb151c15543053ef,0xee0aa9d64157f786,0x4153db0560ec1553,0x714d4cc1584b852e,0xc21b054f7c1582b1,0xe21c1582a52d905,0x60ae20ac1582b05e,0xde0abf581707e0,0xfc1f83efddfba5d4,0xb711603bf57fa508,0xfed4abfb527a7f7a,0x7f7a7f70874a4621,0xa8f80303dfde9fdc,0x1582a64f4fee10c1,0x58e712626bfb7f70,0x5fdbfb88710e00c,0x4d8920d5fdc01853,0x12546c9381707e09,0xcb395b2cd2acb380,0xf2cd45c937fa4e0f,0xed44bfb85fa856fe,0xd43e9fde9fdea00c,0x20ac73d4257f7a7f,0x70560ae8a4c1fdc4,0x37f70bdffa857f70,0xbdfdc437f7005fdb,0xfb88710e00c01862,0xfedfac0b83f04e59,0xc45966fde59c4b96,0x7115fabfd269802a,0xe00a81840184018,0x3ffc3ff85304ff00,0x610060bc178147c3,0xff8d705d3ec01802,0xffe00c01802ffe3c,0xc79863005ffc2980,0x310dfac0b83f04e6,0x8bf79a312e68c077,0xeaff668a7b238802,0x9e600c2f82778029,0xd610060ffe1bbff8,0x4478e7021b136113,0x6113623c4d28b080,0x22ae00c2f89a9ce2,0x1a718030be26c017,0xfe2b600c4d802ffe,0x3cc7989a0ce00bf5,0x81707e09bf57eafd,0xdfba534a31162fbf,0x57ea5369bd36a6b4,0xd30ee59c4b4ce996,0x59c3b4c69852fbf5,0x8770b4f5c6996712,0xd2ea5b3231a4a090,0xb4b2fd634d1f9672,0xcc54cb39a2fd52bb,0xf596695659c4b9a3,0x12d29a510632ce68,0xbf596745527c2d96,0x6fd49cd088128424,0xb52a04c195224fc6,0x30a204a204a20ea2,0xeaa0caa04c1998e,0xa83288132822fc63,0xa10e8130750a431,0xa541d523cfc5ce6,0x39fcba08c39822fd,0x608c0583f1661ebf,0x782301e2abf52560,0x2109340844090200,0x80280a5409028082,0x784fc408424b0200,0x401080280a00042,0x200802808178080,0x8400020000a02,0x804f0800100c0942,0xd945793f79405946,0x783f79407f3fd238]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x10859e883b0255a,0x56aa449f8c7951f3,0x441d542142cd5414,0x8f3f15421442f803,0x1d510bd5085fdac1,0x5421442f94297e31,0xe5fdbfb80300607a,0xa35c3983f16635bf,0x78d6fd535c4b8d70,0x1e65bf525685eb2d,0x64c2156eace10c1d,0x85314554c2158ea9,0xd4f99b83a54c88c2,0x158aafe10c2f8531,0xe549a875029d41fc,0x217eb1ee0fc597ea,0xfd534cc388b01dfa,0xbf51e452950855a8,0x4b10dca649ca7415,0x53ae842a8e6e5724,0xe540153fb7f70060,0xba10aa17b214ca3,0xcc277f70ce1cc1f8,0x270cdfbcb38970cd,0xfac3380f20dfe8ee,0xea39b151e961ac15,0x7ee83ba8a6e85705,0x7ac4efa576ae74ad,0xd5aab376a12c43d3,0xa12c19a7698665c5,0x459ad435ad4200f7,0x50b616bf581707e0,0x9bf77ee99d32c458,0xefd5fe90e2239a2,0xea20ec2f562883b,0xa886e8570363aa20,0xea10883a853a12aa,0xec639714853fb51,0x97414f21ea4411ad,0x421bc0d076a8530b,0x614d5383f16614ca,0xd87712e14d63926f,0xf48765294299320c,0x97a28c6164998649,0xfcfb90a64abd927f,0xf2e429942f803005,0xffbffe429802ab61,0x3c01e42964219070,0x2e0fc13906fdd31c,0x4b90701e42bfd906,0xfd47e1f8c737e244,0xdf8c518f2aadf8c1,0xd8443627781b0859,0x75f8bf17e31463c,0xaa97e3267b9e8a31,0x864fc64c81fcf14d,0x7e3035f8f9f8c0f8,0x6210341cc23abf58,0xeb5660fc138eafdd,0x30df988b17e3abf5,0x26a5294a9d4ed3a1,0xaa0ec5396ee5324,0xe541588710dcae49,0xca802a7f6fee00c4,0xd7421542f646b947,0x9892fedfac0b92f0,0x4e4bbf796712e4ba,0xa592f01dfabfd1e8]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x41563f28,0x2b0264c760ab1b63,0x197f7055fdf25056,0x299c796305604c15,0x84b10e0ac1562f05,0x629c1582b05e5054,0xf4c158430558ac25,0x62705629f188c88b,0xc153ef0560ac152c,0x3282b057905423c1,0x57eb02e02c0583f0,0x7e0fc1f7eefde22c,0x77eaff4bf5ced30,0xfd41d7421d3b4e83,0x34ed4258872c5d02,0x7510dda84b10dd07,0x41585ee8a7a74157,0x44d66a12ea15e186,0xea15ea12ea1a89ba,0x7eb02e34c0583f04,0xe34c458d2fde34c4,0x57eaff48c0501404,0x21684c1404280984,0x7e6410a238a02d40,0x188627410d899080,0x713450241ffc7914,0x50544c10851bc4c,0x8bafcc857c42d0b5,0xe1a84a2d403112,0x28071bc50243114,0x601c6f13ffa6effe,0x2c1f826ffdfabff,0x7eeffd7ad498beff,0xdfa973b190617083,0xac613066213e191b,0xd9084a1ee58b204c,0x183b237b310f63cb,0x218c2f6117862c86,0x31261895d6404cc2,0x15c6f60b09581c21,0x5c6f86228c237845,0x83f581701602c1f8,0x26fd5fabf77ef116,0x2fbf57ea50d08d30,0x6030057fc015fb08,0x31a60bee00c1ffe,0x1ffbf584258032ce,0xbe6125e34c01967,0x8d2ffe68c101bff,0x8d33466fc0184018,0xd33857bce18159c4,0xf37eb098300600bf,0xf802ffe34c959ff0,0x634c018d2ffe4ab,0xff5eb52600bff8d3,0x64fc0f85b0064f,0x98b497896bcd78ae,0xf5dabae27c338d30,0xcd74ae75cafd619c,0x2d8d312d71ae18d2,0xb7e4bd51af71a521,0xc9789725625a0d40,0x325667df33eb25cc,0xfc972ae4556ecdf9,0x2f47e34c6915f1a6,0x4acffbe210e34c95,0x7eb1a68aadb85b1a,0x5fa9602217c2f442,0xf42b4a449f8a90a8,0x2aa479f8aa10a20e,0xaa10e96caa10a20e,0xca14bf18a2a44014,0x3fb7f700600c0f54,0x6b8172f609c6b7eb,0x1adfba6f8971ae03,0xccb7fa3fc85aeb55,0x69a20eaa21ad1546,0xa8a6883be8eafc48,0x9a217c2f42cb59eb,0x250a576ae54893f1,0x5214a8546751e2aa,0xfc548f214aa89506,0x9e420aa16c2d7eb1,0x5e0fc677eefdd36c,0x4b88b01dfabfd251]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x73a1281ce,0x6a20d0180769a781,0xc0d01c28098073a1,0x281c0034d03b4d2c,0x76a12800e1081a,0x380a7034070a007,0x702400104000,0x800701c26098fcc1,0x85b0817080b07e0,0x9c1fbc17dc203e1f,0xe93729a4c53962a8,0x12e85f263ae68ed1,0x5a1aa0cba12aa10b,0x1a0c984aa29c5353,0x99fb3d7453676a72,0xa29b24e5399caa39,0xb94c5394685459e4,0xe731c135d0b616bf,0x581701602c1f826f,0xddfbc4580efd5fe9,0x360a42808429084c,0x13042231f88a4280,0xa5214011408ffc50,0x24390a44e8337108,0x4c17042310901335,0x108822405a140502,0x609824390445a833,0x380622405a7ff0e5,0xffc0583f04dffbf7,0x7feba5ffc0781eff,0x5ffbf528f131d094,0x4c720b14151304cd,0x33113852d4251498,0xc25f9e84e13f1130,0x4213f1845110a429,0x128463f113f11304,0xfc5f8bf381e26130,0x26084290a506e842,0xca27e62209f9c371,0x309e131f984b161f,0xae382e202c1f8278,0x7ef85cf1162fe1fa,0x96ea10885e883b1c,0xe5ba197a15a5224f,0xc548541588710d48,0xf3f15453447383aa,0x8a7a84b09658aa10,0xa20eca35bf18a2a4,0x40143fb7f700623c,0x4d7f6fd605cbd827,0x2f596cbd7ef2ce25,0xcbd80efd5fe93001,0xc0701c0700004000,0xa028001081a0380e,0xd425038980380ed0,0x10e0680e14170380,0x28105400208001,0xe0384c131f982,0x10e61016101670ce,0xb83f782e38407c3f,0xd20b741d732bd329,0xd41d76a0cbb4e833,0x47b5d0774c9e29b2,0x57425c3237119d41,0x5d41982b055c58d9,0xad420aeb508049d3,0xf581701602c1f9d6,0xfddfbaf95c311603,0xbf57fa40e082a060,0x1c06000060010541,0x20004203a0ac2503,0xa0ab2106a0ac4304,0x15041582a082a082,0xa282e0603407020a,0xea1281c4c0980d00,0x1057506400208001,0x10541054505c4c,0x7e60c4399c301670,0xc1f9c307e70bf79c,0x2bde70c07c3fd2d1]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0xf7bdee71fcbf97f,0x3e8c2fe608fa30fb,0xd8647e847e7f3e81,0x2fe619fa04f39126,0x26bf9f11b7f31d7c,0x47637e206e206c33,0xc42b847c8471b790,0x9636c0b8db0160fc,0x137eefde95c078da,0xff636c0525c42110,0x750a745384aa449f,0x8a217a239aa10a20,0x4c1d5421742184b2,0xc55085107650a5f8,0xc5152150558fa91e,0x7e2a4411ad421037,0x50a61cc297eb07e0,0x9c297ef1a625c298,0xf1d5fe918834070,0x1da69e07034070a0,0x701ce001ae81000,0x280a000420680e02,0x1c0d01c2801c0001,0x409000410002001c,0x7098263f304202c,0x205c202c1f82707e,0xf05e7080f87fa415,0xa8e6e657a6dab055,0xfba0eea29ba15c1b,0x5b905e9afb5bd41d,0x76a0cbb4e8334ed3,0xd2b8b5b35a86b5a,0x84028ea02c057eb0,0x2e0fc137eefdd80a,0xf188b01dfabfd1f5,0x201a03fbd010002,0x80e000420201a069,0x10bc0ed369021007,0xf60d0a0083400014,0x82a001040d01c05,0x6a0c81ce6ce0d01c,0x28098000800d0342,0x80a100c10061cc01,0x80b38609c017eb00,0x5fbc015df00603bf,0xf7fa51e043a1281b,0x2b995811a6c60701,0x5a8a606c2c63a0d0,0x1c4c0980401afb5d,0x6b607f7a021acb53,0x14067ed359e800,0x2101006520420091,0xc08d448b40824000,0x280c6c068c042d22,0x4000f1030f178,0x4c2c278216c2d7eb,0x15e02c0583f19dfb,0xbf75febb622c077e,0xaff4ccc08068006b,0x207280e03b4cec00,0x10a00403404220e8,0x34a8420769ab81fd,0x83428020d0140703,0x406aa07018001040,0xd03428034076a0c8,0x35a68a0d034280a0,0xd034280a100c100,0x61cc0180b07e09c0,0x17ef005fac015d70,0x603bff7fa59a883,0xa883a8435353a29b,0x4b5224fc628a197a,0x20eaa10a204c1d54,0x21441d8475441d52,0x14c632a479f8ab50,0x65a7b435224fc75a,0x84206ea14c398530,0x160fc13852fd57ec,0x4f85301e3abfd241]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0xe812df5bda204a,0xa04c199de8813e8a,0xa8812881284214a5,0x224fc508732b4291,0xe42a4a479f8b9cc6,0x3f9741180b04605c,0x1180b07e75bf77ef,0x4603c557fa3c884,0x4094214a5224fc5d,0x950a8128f211075,0xa832a83aa449f8a,0x9fda91e7e2e731fd,0xbf974118f704784c,0x11c3b2f675e1fc3f,0x4732c557fa36804,0x220e810881204220,0x48100501fd814041,0x3c27e20422048100,0x401004200a000021,0x1ba810042a0e810,0x4f01004200ca4000,0x800001402784000,0x80604a16ca2bca02,0xca02ca0fbf77ef28,0xfe7fa4c00529bc8,0x1488120529bb8100,0x401fd81c0509807f,0x6050140500000290,0x8407014053a10,0x8144e01405380e02,0x1000000082000,0x40a018fdd902d901,0x590160bceb63f764,0x7e3fd2350380e03,0x800001000280a000,0x42021d0240ed36f0,0x38980380ed034040,0x1da6420400020001,0x540a04150008200,0x400380e1304c7e6,0x8439840584059c3,0x3ae0fde122e101f0,0xff4899d095da6eba,0x83aed4197373d3a0,0xcd473768f6ba04ea,0x129ed96ee813a741,0xda82b14f50860a9c,0x182ae2dacd6a1057,0x5097509610ce0dc4,0x29e9fac3980b0160,0xfc137eefde45c8b8,0x8b01dfabfd252440,0x9440944094210a52,0x9127e2e6de8813e8,0xaa88128813075cc9,0xd0a441742a0aa91e,0x7e2e7320abf97411,0x81704602c1180b2f,0x675bf77ef0462fc5,0x57fa3b702604c1d8,0x3b06610c19813046,0x30c7381309592c09,0x8330262ac0984314,0xe10c2f8e319612c2,0x516309642c117eb0,0x2e7fc059bf04dfbb,0xf79ff17dfabfd1d9]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x14a8c2a812a8c2e7,0xe2e5394c7e2e82b1,0x4dd0954e84aa63f1,0x86ae85f055c5ba12,0xaa0cba0caa29b219,0xbf18c2e5415579f8,0xb9cc73f974558732,0x5e25c9780b07e09c,0x977ef25e03c557fa,0x47ae76a1a7411d41,0x97451d3a0cd3b4cc,0x63caab76a12ba04e,0x9d076990a7508591,0xe618b9ffb343cf50,0x8441d419d42b843f,0x845186fa8cb0e602,0xc0583f04e32c4f8c,0xafde22c078caff48,0xbe5294892c190760,0x7b25284518f2aa64,0xc940f9724c642964,0xa07bffe171940f86,0x21c81bc8c3281e15,0x610fed7c3fd7307e,0x9c657ef0fed7c45,0x8bf0fdfa8ed81004,0x11a71204014040a,0x40108001004010,0x870e000002101080,0x6800008000000410,0x14052a04814040a4,0x27e200080604a02c,0xa05ca2dca09c9c2c,0x1fbca03f9fe90022,0x39a204a217a20eaa,0x15aa0caa0ca20eca,0x14bf18c2885e870e,0x885e883aa856a832,0xa842883b2852fc62,0x8a10e83a85218852,0x948f3f17398e81ae,0x8530b614c2d80b5e,0x614c5987afde14c0,0x78eaff498639b878,0x5f07615c19843076,0x14c5185f1ce12cb7,0x8e714e39c3390708,0x610c2185f1d63cc2,0xb8571c615c718572,0x1e05c0591b37e09c,0xcf7ef37e3bbf57fa,0x3b200000a0280a54,0x2b03900008520294,0x42197800a020001,0x7014042a1780,0x4101c073a10814e,0x832042a1081c0509,0x82900020014040a4,0x27e340321cb2bcb2,0x2cb1c1c017eec7ea,0xc80fc7fa4a92f5c2,0xc6b852e0e19c3385,0x320e3ac8397343f7,0x8c2996f1ae5ecff9,0xff1a596cbd92f2f6,0x4ad41a0b47e87c33,0x92f0ce35c8599720,0xe6fd358d31a63fc6,0x992ae066cb7f8d72,0xde3fc699072e619c,0xd790b0b619cb1289]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x842d2,0x615b95856e460cc2,0xb8330f608c2574b0,0x965bc199df09629c,0x3374710e10c43842,0x5d491c2b8570fe15,0xcbf856fd605ba189,0x707e09ccf7ef33e0,0x3bf57fa3dec643d0,0x64198f451c411645,0x183211d590661988,0x66c8130e42763f9f,0x6214fa3cc218c42b,0xc43f842b84f0c411,0x842b90b02e02c059,0xb04e38c4f8ff01e,0x42bfd90afdc80c0a,0x539f02150240e028,0xa739d0280e0284c,0x280a539b0200802,0x80e0284c0280a500,0xe4c0a7000a10800,0x380800040000002,0x80010280640563f,0x7640b640583f04d8,0xfdd901f8ff48d008,0x541d03950640a028,0xe73990280e0289c,0x1480e72ee5408039,0x10740e0680e1780e,0x1c981ce03b4e3c,0x108000200a0004,0xe0138200040,0x7e60842d83f78457,0x80b016119e0fde10,0x1f0ff498150660cb,0x915395065ca6294a,0x739c7b94c9394e54,0x737298a76b4ac49c,0xe63211ba1ebf787b,0x8ae4bc0583f1661e,0xbf587b01e1fbf519,0x673b5ad3a0cea0cb,0xa0ce9d0847a76a12,0xc2f562ed4257409d,0x3a0ed3a10ea0cba1,0xbfb352e2e64875a,0x8570167ad42bd41d,0x8411d42b86e15f50,0xee1cc699a707e2cc,0x3b9330ee85c3b80f,0x24dfe928a204a204,0xa204a1085294893f,0x1442f4409738d440,0x9541944096455440,0x9421ccdd0a43219a,0x14a523cfc5ce639f,0xcba08c3982301608,0xc0583f04dfbbf782,0x301e2abfd2034211,0x25107510750ad29,0x127e2885e8812843,0x3555e8523c854217,0xf7085506510bfd1d,0x5f8c6153fb542147,0xa3abf17f6fedffbf,0xb81efee35c0b80b0,0x1635dbd8d719dfbb,0xf78d701e65bfd244]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x4,0x220e810881204220,0xe810043c37820401,0x4040bc04010877e0,0x4014050140413c27,0xe204200840140726,0x50102909f880006,0xbe0000400000a013,0xc200040302501650,0xb650b65016519dfb,0xbf79407f3fd27543,0x8783b2dd0885f075,0xef5ddbb976e8523,0xc843b58e6853b352,0x3cfc5086bad6d0a4,0x790a3bea35a8f17b,0x7e23dc698b511e16,0xe521e2bc87817016,0x2dc7d8fafddfbc77,0x8eefd5fe91481405,0x1c073a0c81c0513,0x82901405014a03b4,0xe3c0e0284c148000,0x210b2c0050100008,0x380a0200e0138,0x200040028081484f,0xc680642d63f56405,0x6467802fdd8fd590,0x1f8fd48a54a769d8,0xc1d72b9224aa5359,0x6a6b3d64a9ca75ee,0x5714e7f6775d0654,0xe356ae17993fb7f6,0xffdfdb94c90597f7,0xb63dc0580b07e33,0xbf77eefd5fac4580,0xefd5fe8fba204a20,0x4a204a10875ea547,0x35224fc510bd1025,0xd025a2b434409541,0x9440964554409421,0xd025aba1486214a3,0xb6a479f8b9cc73f9,0x741187304602c118,0xb07e09bf77ef046,0x3c557fa47400014,0x529d681405034fe,0xc0010a4050140500,0x842c70014040002,0x1c0d3a1081c051,0x382901c0d014e832,0x7009c1000200140,0x40a427e340323db2,0x2b20fb20fc177ee,0xc7eac80fc7ea4888,0x42204a20ea20ea15,0xa5224fc511cd1025,0x10bd0d5566a148f2,0x147f5fdc21542144,0x2ff4757e31855065,0xfdaa10a3d1d5f8bf,0xb7f6ffdfdc0f7f71,0xae3dc0580b1ae0fc,0x6b83efddfbc6b80f,0x32dfe92d2a10a9cd,0xaa04a9cfb9cbba0c,0xa9ca649d0954dddd,0x9550260ccef7425,0x54536433521d742f,0x82aeadd09551ce0c,0xcc77425545364339,0x3a972a0aa8bbc9ce,0x63a24b9fac3992f0,0x164bba783f04e4bb,0xf792f01dfabfd293]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x8,0x44090280a0280827,0x84fc400421da8100,0x4220e81080280000,0x8400200800002001,0x4014073a0c8140,0x40a427e200014027,0x8400080604a16ca2,0xbca46c9e8ca33c01,0x7ef280fe7fa46a84,0x3bf8e68812883b1c,0xe5ba10a529127e28,0x440974254290c422,0x17a20eaa29aa39c1,0x998ea832883b2852,0xfc630a94a479f8b9,0xcc744d73f58732f6,0x46cbd79f2f609c97,0x7ef2f603bf57fa48,0x43cd79604010a8,0x3a0413c040108812,0x5024050104f09f8,0x8100401080280000,0x840001b280001000,0x2804f0800100c0,0x9405942d94579405,0x94677eefde501fcf,0xf480c0a0280ed419,0x380a27052001405,0x280e0380a73ad020,0x108000210b5c00,0x50100008000380a0,0x200e013820004002,0x8081484fc680642d,0x6457640564678032,0x65922d901f8ff489,0x14a529ce732e832a,0x83ae5324a569b1ad,0x55a6a7453540972a,0xa73fb842e842a85,0xee5725ad41fdba0c,0xaa17b214ca2885dd,0x3f587301602c1f8b,0x2fde4cc8b9171160,0x3bf57fa432073c97,0x8e0401da78a0713c,0x70140901da83207,0x144e0a4003b3039,0xc0769d8800010800,0x200a000400000e0,0x1382000407e6083f,0x7842d845780b0161,0x19e0fde101f0ff48,0x4fdef7b9c7f3035f,0xcfa28bf9823e83be,0xf623afa13f9fcf9f,0xcc29f409e7213c0f,0x7f3e8c2fe63afa17,0xc37c40dc3f985388,0x5709f909e36c2784,0x321605c0580b2160,0x9c717ef1fe03c857,0xfb216de92b810042,0x204814050140413c,0x27e2042008401400,0x42001004000010,0x80200a039d0640,0xa0205213f10000a0,0x13c20004030250b6,0x515e50164fd6519e,0xbf79407f3fd20b]) = true := by decide +kernel
theorem c224 : R 224 7 (p64 [0x42,0x204811a7da040140,0x40a0040108001088,0x5e04010870e00000,0x2100080200806800,0x80000004101405,0x14040a427e20008,0x604a02ca05ca2dc,0xa09ca93c1fbca03f,0x9fe90d03407010e8,0x120d01c2801c0738,0x77a05014050140,0x840001da6da040,0x1da6a20400020014,0x5014090004101c0,0x70980701c0709826,0x3f304202c205c202,0xc1f82707ef07df08,0xf87fa47c87da881,0x2a8328812c8aa881,0x2881302508776a52,0x9127e28439b6a148,0x62152523cfc5ce63,0x1fcba08c0582302e,0x8c0583f04df5c4f,0x82301e2abfd1c974,0x1d769e1bb9d41973,0x9dd419739fd3a0cd,0x3b4d3d60abf7409d,0x4255832ddd0274e8,0x3b47fdc78750858f,0xa4d8b8bfb343e743,0x5602e74247509750,0x9602de0f9c30e9fa,0xc3980b0160fc137e,0xefddf2be388b01df,0xabfd29881376e04c,0x1d782ede0cb47833,0x2608c61713025a7,0xabf81306604c5581,0x2f85ef9af3065f63,0xbdd7b6f65eb85f8,0x22fd605c0580b07e,0x9bd589f11603bf5,0x7fa3dec643d06419,0x8f461c411646187a,0xdad90663d02710c,0xd90260c892c7f3ec,0x429f46184310c0b7,0x842b8470c43d8425,0x8db02e36c4b83f04,0xdfbbf7a5701e36bf,0xd8db01480d102510,0x2510250844095294,0x893f1442f440973d,0x3440954194409643,0x34409442f439b4a1,0x486214a523cfc5ce,0x639fcba08c398230,0x1608c0597b04dfbb,0xf782301e2abfd20e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))) (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160)))) (appendSafe (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (cs c192))) (appendSafe (appendSafe (cs c200) (cs c208)) (appendSafe (cs c216) (cs c224))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk book p11u2d1 p11u2d2 231 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem c0 : R 0 8 (p64 [0xb115eaa529,0x8ad1562a5318a74c,0x694c52a6352e94c5,0x1aa914227c4e89b4,0xba2644bb1f4c6af4,0x4aaf74c224d2ea89,0x5521d43986151297,0x411a6357a2454ca5,0xd4ba97403a5d56a7,0x4cf49e34d67f4f89,0xd53aa88cf29d33b6,0x9bd3796023f47e8f,0xd66a3f11eaed2b88,0xd1168cc44a3347e8,0xfc43a3f10aaec418,0x810fe1f544a3f466,0x8fd4487b0f2ad544,0xb0747ead52487751,0x2abd548750e617d5,0x7a89042a24049ef3,0xa67a4f19e33a674c,0xfeaa33aa755119e5,0x3a674cad50187144,0x21bd10a094428251,0xa8f4121b50c86b4,0xfa1a53eab54129f5,0x4fa7d0cea7d7ba47,0xcab1501ac50c680,0xd3eb07406ad43085,0xf442a554aaff442b,0xfc02a2148eb7510a,0x994e27a558a6b3fa,0x7c5a5a77696795a5,0xae94e276cb010185,0xd44216d10a95412a,0x3d10a094428250ca,0x1b4fa1653e85756a,0x15504aa54faadd04,0xa7d53e91c29ac556,0xe80d5aac5406b150,0x1a8955e90c28a215,0x328854aa95486885,0x44a213a67a4f19e3,0x3fa7c5a59d569675,0x5a5bc53a676cb013,0x84f48613521a1d4,0x9e12d27a1d49ea5d,0xe84951211c22843,0x43a1041f83d0760e,0x41b83506697530a5,0xd51297544a5d57aa,0x2418aff48690d4cb,0x9d4ba9752eadd4ba,0xa64e99e93c678cfe,0x9f13aa8b5119e53a,0x676cea9d52aa4060,0xbd1082d442a5504a,0x8f44282510a09432,0x86d3e82b4fa0a55a,0x827412a953eab741,0x29f54fa4704ab155,0xba0356ab1501ac54,0x608c10a21532a64,0xfa2153288510a43,0x532e757fa213a67a,0x4f19e33fa7c5a59d,0x3696755a5a3d3a67,0x4cb59b881d49e06c,0xca9d53a92c0ba9d,0x4960554ea97496a9,0x54481302203db8b0,0x901adc584b7153aa,0x5db8af74ba9752ea,0x89016975448094ba,0x1d44ab75fe01544,0xa5d5fea756eaff53,0x2a754ca974e27a55,0x8a6b3fa7c545a8b7,0xa688de99db7a6b2c,0xbb14f9ef44200d10,0xa09442a3d04a8f44,0x28250e9ef4fa7bd3,0xeab54129f400a095,0x4a9f54fa473deb15,0x1ac556a80d5aac5,0x406974f7a2153288,0x54ca2144297510a9,0xd532a5ce99e93c67,0x8cfe9f1696755a59,0xd3696795e99d32aa]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x7dcfb,0x9ff23e82501a093e,0xe825479f723a86d2,0x7acf3ee9f48d9f73,0xeebdd83a473eea7d,0x4fa9f17eb3d04a8f,0x59eadd2ea894fa9f,0x53e8674faa6420a7,0xd6120353ea1b52ec,0x248ca713d2fd5359,0xfd3e2a2d45bf53ca,0xfd48ba713b658079,0xd529e759a79cf39f,0xb22a7dd189f73ce7,0xbd1fae156e79d7ba,0x9f22679d52a33222,0x79d52ae13cea7c87,0x9e73eebdd83a753c,0xeb3d67acf5c22651,0xfa9f53e0fd4fb715,0x3e74cf4b733c6dcc,0xf19fd3e2754eab73,0x44674ced95527546,0x694c86a1d42291d0,0x8a4b4669cd4ba332,0x1691d19a472129d5,0x23a75466cb5968e3,0x4ea2f53a8974669c,0xd5e90720a91d2383,0xd48e9cc1ba47532c,0x2523a7352e91c819,0xd33d278d149fd3e2,0x754eaa233ca74ced,0x9e33c655479d529e,0x720279cf39fb1fe7,0xdc7e9f73ce7bd1fa,0x7356e79c428fb1f2,0x79d529f71eec1c7a,0x9e754a9ccf38f31e,0x279cfb9e7466cb59,0x6b1f1a6c7d39b1f4,0x7e1942983b04adc4,0xf79d33d274ce99e3,0x3c67f4f89d53aa88,0xd1e9d33a6580b3c7,0x7a313fe3b510a035,0x1e7fc75a033fe845,0x3a3159e3a473acf,0x406ad5678e553eb3,0xc71b1f58aad55ba0,0x346298524ac558a9,0x7562a0360e8c55ba,0x1157a92470a5d58a,0x74cf49e34d6d6cf8,0x9d54eed6d34b5b3c,0xa74ced9552311be8,0xc5669ff51e80c6ea,0x31b67fd019ff422,0x81d678d960e35cff,0xaa553e3554faed3f,0xebb54facf4ea34d0,0x1ab553234518ab54,0xc233d18ab558aad5,0x5bac546224c3ba03,0x40698501a5d40674,0xcf49e33c6d6cea9f,0xd74ed6ceab5b3ca7,0x4ced9762cf19a8c4,0xff8cb192885019ff,0x18e80d479ff18a84,0x527a3159e30c60ac,0xf53e2fd67a0351eb,0x3d7b8bd63e80d62a,0x3156ebad2ea8958a,0x18d62a0360eb154c,0xa5d58a97562a5d00,0xe9745d9d33d278d3,0x5b5b3e2754eab5b4,0x46d6d959d33b65ac,0xb845ca5159a8345b,0xa5141a80cffa3141,0xa92521ae116ab857,0xba515c2a7d76ae15,0x9eb853aa73406a65,0x18ab55122cd18ab5,0x4628c518ab75d6a2,0x557a03406a2501a8,0x901680ce99e93c69,0xadd0a23742ed5ad9,0xd5742794e99db2b5]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x3cebdcf3acd4,0x1aadcfd8b7412654,0xfba8f496e7cfba8f,0x3ce79cfd9fb3ee7d,0xcfbaa563a7bd19a0,0xd3ce80c9b9e73ee7,0x9d089e73fe7fcff8,0xc741a29c44a09412,0x12d04a4b02e8254b,0xa0b52ecc56eab13f,0xa8dd45a8b52ed053,0x89db2c03de7bd03a,0x743686d0d9ef466,0xcb596a493de56c9a,0x9ef4367bd259ef43,0xaa5cf79934228450,0x8a494c68cd0ea974,0x926450ca1949e865,0xea97432a654ea1d,0x43aa5d0da8f6267a,0x4f19e33fa7c4ea9d,0x5626795b79db6267,0x4caa91f98f47e405,0x2bab747e23d0d98d,0x3dea3d25a8f47ea3,0xd1fa3f45e8bcf798,0xb3de8cd19a3365ac,0xb52ba3f2b24cd1fa,0x4f47e8cd1fa0740e,0x93d21a5314a8fc35,0xa1b43a86d258153d,0xee7ce9b9f66e78cf,0x19fd3e2754eaa234,0x7ae7ce9965ae1312,0x94506a5152a834c3,0xab730a60d01a3141,0xa9252bae15dabb53,0xe9575c2b3d70a474,0xe68c54fa314a2aa5,0x5da3156aa7d4cab5,0x89e8c547a5156e92,0x55eabb7729f53ea8,0x94faa253e9d33d27,0x8d35ba13e2e84c09,0xd53aae84f29d33b6,0x5ac79d529e72fe79,0xcbe9e73f65ecfb97,0x93ee79cf7a3f2ee5,0xd4f3aa53ee5cd839,0x713cebdd1996f3ce,0x21570aed5da554a9,0x9e73ee79d199e759,0xe35567ae114220c3,0x485908e0ac099ef3,0xa67a4f19e33c678c,0xfeac93aa755119e5,0x3a676cb2d4f96d2d,0x65a4b39652c65850,0x1a7d60e57caea7d4,0x656caca7d2ae554,0xa9a9f5eebb53e91b,0x53e43d239091e63c,0x474a9f4faad4a894,0xf186a7c4f8814fa9,0xf422a7d4fa19d3e9,0x4d48e0dca5949022,0x9f4e9a173c678cfe,0x9f13aa754a394544,0x6794e99db3022865,0x49f93d52a4ec9ca,0xb526e4d4998e75da,0x4c4978c15da2743f,0xab556e10d5b92d25,0x64a49380f56a74cf,0x49fd3e2754ea9254,0x5288cf29d33b6386,0x79c919e754a79cf3,0x9fb2427dcfbacd3e,0xe79cf7a3f5c2adcf,0x3aa53eea3cf3aa54,0x66e7cf3aa55c279d,0x4faf75da7dcf3a75,0x3ceb3cffaed59eb8,0x44d87d4128250ea0,0x96e2824e9a176e67,0x55b99e33fa7c5fa9,0xd56e6794e99db2b5]) = true := by decide +kernel
theorem c24 : R 24 6 (p64 [0xf3,0xbb95ee7ecd89f73f,0xe7dcf39ef47eb84f,0x397d53e5b4f39f73,0xce9d4f39fb52ab85,0x769f760e7fd5bb07,0x89e7dd479e754a7b,0xd4ba3f65ab3d18ac,0xf5c22c51fa034069,0x8501b7153e74d0bb,0x733c6dcce99fd3e2,0x754eab733ca74ced,0x9659cd56e79cbf9c,0xb39271ce29e754a7,0xdd839e759a8cce19,0xe720279ddcaf73f6,0x6bcd69f73367dcf3,0x9ef47e624f396b2d,0x279cfb9e746679c7,0x78df19a2e457a3f0,0xe21742782f03a7bc,0xf19e33a67a4f19e3,0x3fa7c4ea9d544679,0x4e99db2cb3f67ed0,0x6a9552a7fd049ff3,0xf681d17a513f6835,0x4a9fb38259ca19fb,0x3fe7ed299fb46280,0xd18a51552aecffa8,0xf406ad4ffa8f3f6b,0x3503a9745eee510a,0x2148688527a2157a,0x7a4f19e37427c55e,0x9d33aa7555e9e583,0x276caa8df9bd3765,0xfcdc9b736aa3cffb,0x73f62dd299b345e,0x23cd89af35a8354a,0xa953566a4cc9ff3f,0x681d17a0d2f6594a,0x92123e454868ff3,0xfe374ff8cb41a94c,0x56a570de16c2682d,0x3600d05a0b3a68d,0x4f19e33fa914ea9d,0x5446794e99db2d63,0xee7dcff9ab352824,0xcba954127dd0d9ef,0x31660cfb9632c24f,0xc9e9f7412c1cfb9a,0x74127dd0e9f71da8,0xc6da0951e694d18,0xc94062ac46a21442,0x90d10a0951e7fd4a,0xa1b52e81dce81944,0x274d0b9e33c67f51,0xb9d53aa74ce9a233,0xca74ce9970a3151e,0x684cf9f754a8855b,0x9f751e8254c9f751,0xe874ce9f751e7fcc,0xda09332824cba954,0x127dd0d9ef4065e5,0x1a953eeb3501a31,0x4223f5109ff4427f,0xc5488b4128250ea0,0x953a825569d53a67,0xa4f19e33fa7c5569,0xd555a794e99db2cb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk book p11u2d0 p11u2d1 30 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem c0 : R 0 1 (p64 [0x3b0e4370d4330c,0x73f0bc2d0ac2909c,0x2508c2107c1d06c1,0x905c1504c1103c0d,0x2c0901c0500c011,0x457144511ac5f10,0xc4324453104491ae]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 15]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646637572590303146 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127658__k14

open PEqualNP.Outside.V_meta_127658__k14 in
theorem PEqualNP.Outside.V_meta_127658__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646637572590303146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646637572590303146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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
