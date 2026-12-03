import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127222__k13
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
def target : Nat := 18378908668748575547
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
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 7 u).words 56 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 56 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [2, 3, 7]) run (by decide +kernel)
    have two : successiveDrops target 0 [2, 3, 7] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0xb) (L 0x1551820) (L 0x95) (L 0x1516688) (L 0x1beeb8c) (L 0x688204) Z Z) (N (L 0xc3) (L 0x2480204) (L 0x74d240) (L 0x268aae8) (L 0x35e0a20) (L 0xe32410) Z Z) (N (L 0x93) (L 0xb3) (L 0x2880200) (L 0x111) (L 0x251) (L 0x16c1240) Z Z) (N (L 0x87) (L 0x2924b0c) (L 0x1545924) (L 0x55) (L 0xa88204) (L 0x24e34c0) Z Z) (N (L 0x1c3) (L 0x131) (L 0x174d2c8) (L 0x1241830) (L 0x1551830) (L 0x3482820) Z Z) (N (L 0xe3) (L 0x59) (L 0x174c200) (L 0x1c51544) (L 0x260c610) Z Z Z) (N (L 0x2688200) (L 0x147) (L 0xa1) (L 0xc5) (L 0x2eeb6c8) Z Z Z) (N (L 0x20cb24) (L 0x1d) (L 0x119) (L 0xa80204) (L 0x612880) Z Z Z)) (N (N (L 0x7) (L 0x716584) (L 0x20ca20) (L 0x151678c) (L 0x1df75c4) (L 0xa21800) Z Z) (N (L 0x183) (L 0x1651544) (L 0xa218e0) (L 0x2cf34c0) (L 0x35f0e30) (L 0xf1470c) Z Z) (N (L 0x143) (L 0x70c240) (L 0x6b) (L 0x2828e0) (L 0x289) (L 0x174cb0c) Z Z) (N (L 0x612480) (L 0x49) (L 0x174d2c0) (L 0x57) (L 0xb25944) (L 0x26eb6c8) Z Z) (N (L 0x243) (L 0x25) (L 0x184124c) (L 0x1550620) (L 0x1552480) (L 0x34c0200) Z Z) (N (L 0x2482820) (L 0x60c200) (L 0x1845510) (L 0x260c200) (L 0x270c610) Z Z Z) (N (L 0x283) (L 0x29e5b4c) (L 0xab) (L 0x191) (L 0x34e1924) Z Z Z) (N (L 0x403) (L 0x611544) (L 0x20b) (L 0x12418e0) (L 0x6134c0) Z Z Z)) (N (N (L 0x13) (L 0xd3) (L 0xb4d240) (L 0x1553480) (L 0x280c610) (L 0xa22480) Z Z) (N (L 0x123) (L 0xc7) (L 0xb0c714) (L 0x3482410) (L 0x35f5d34) (L 0x1240204) Z Z) (N (L 0x47) (L 0x1945550) (L 0x8d) (L 0x1516584) (L 0x241820) (L 0x1882410) Z Z) (N (L 0x33) (L 0x651504) (L 0x1b0c200) (L 0x5b) (L 0xe31c50) (L 0x2821800) Z Z) (N (L 0x107) (L 0xa0c200) (L 0x192470c) (L 0x1651584) (L 0x1851544) (L 0x36c8200) Z Z) (N (L 0xb0c200) (L 0x268820c) (L 0x1851514) (L 0x2688610) (L 0x2820a0c) Z Z Z) (N (L 0x2688204) (L 0x2a88200) (L 0x151) (L 0x1a1) (L 0x219) Z Z Z) (N (L 0x2480200) (L 0x151460c) (L 0x291) (L 0x174d288) (L 0x621840) Z Z Z)) (N (N (L 0x23) (L 0x15534c0) (L 0x2aeb6c8) (L 0x1822880) (L 0x2986514) (L 0xa4d240) Z Z) (N (L 0x63) (L 0x163) (L 0x149) (L 0x35f1c30) (L 0x3b) (L 0x124cb04) Z Z) (N (L 0x203) (L 0x99) (L 0xd1) (L 0x2480a20) (L 0x611850) (L 0x190c200) Z Z) (N (L 0x113) (L 0x1851504) (L 0x24828e0) (L 0x10d) (L 0xf35504) (L 0x28e3480) Z Z) (N (L 0x2882410) (L 0x36c9240) (L 0x1ae2880) (L 0x170c610) (L 0x1a0c200) Z Z Z) (N (L 0x715550) (L 0x18b) (L 0x2515550) (L 0x2824b0c) (L 0x28e1a4c) Z Z Z) (N (L 0x70c288) (L 0x2a88204) (L 0x161) (L 0x2a1) (L 0x229) Z Z Z) (N (L 0x187) (L 0x1651820) (L 0x2c3) (L 0x18e2880) (L 0x651820) Z Z Z)) (N (N (L 0x43) (L 0x73) (L 0xa5) (L 0x190c610) (L 0x2ae9a4c) (L 0xa82410) Z Z) (N (L 0x151470c) (L 0x1541820) (L 0x343) (L 0x3688200) (L 0x45) (L 0x1288204) Z Z) (N (L 0x2b) (L 0x1651514) (L 0x115) (L 0x2880204) (L 0x651514) (L 0x1b0ca20) Z Z) (N (L 0x17) (L 0x1241810) (L 0x9b) (L 0x153) (L 0xf35510) (L 0x2a0c200) Z Z) (N (L 0xf) (L 0x2d) (L 0x29) (L 0x19e6984) (L 0x1a0c610) Z Z Z) (N (L 0x20c714) (L 0x91) (L 0x3451504) (L 0x28e174c) (L 0x28e1b4c) Z Z Z) (N (L 0x1924b0c) (L 0x65) (L 0x164d240) (L 0x201810) (L 0x241) Z Z Z) (N (L 0x1945510) (L 0x174d200) (L 0x20cf34) (L 0x1945514) (L 0x652480) Z Z Z)) (N (N (L 0x83) (L 0x383) (L 0xb1) (L 0x191470c) (L 0x2efb6c8) (L 0xb05550) Z Z) (N (L 0xa3) (L 0x207) (L 0x716480) (L 0x36c924c) (L 0x97) (L 0x1550610) Z Z) (N (L 0x1651504) (L 0x125) (L 0x249) (L 0x2bedb4c) (L 0x6534c0) (L 0x1b4d240) Z Z) (N (L 0x1241820) (L 0x1c51504) (L 0x10f) (L 0xa21850) (L 0x1524b0c) (L 0x2aeb688) Z Z) (N (L 0xb0c610) (L 0x35) (L 0x71) (L 0x1aeaa88) (L 0x1ae2884) Z Z Z) (N (L 0x715544) (L 0x129) (L 0x15) (L 0x28e1840) (L 0x28e34c8) Z Z Z) (N (L 0x1a3) (L 0xc9) (L 0x1845550) (L 0x651544) (L 0x261) Z Z Z) (N (L 0xa22880) (L 0x241470c) (L 0xb0c280) (L 0x19e75c4) (L 0x680200) Z Z Z)) (N (N (L 0x70c200) (L 0x4d) (L 0x121) (L 0x241574c) (L 0x34c124c) (L 0xb80610) Z Z) (N (L 0x27) (L 0x170c200) (L 0xb0c210) (L 0xd) (L 0xa9) (L 0x1552410) Z Z) (N (L 0x174d240) (L 0x67) (L 0x70d240) (L 0x35e1820) (L 0x705550) (L 0x240c200) Z Z) (N (L 0x8b) (L 0x1651924) (L 0x193) (L 0xb26984) (L 0x1545820) (L 0x2afb6c8) Z Z) (N (L 0xa21840) (L 0xa7) (L 0x141) (L 0x1b0c610) (L 0x1beaa88) Z Z Z) (N (L 0x223) (L 0x1545240) (L 0x31) (L 0x51) (L 0x292470c) Z Z Z) (N (L 0x10b) (L 0x1820a0c) (L 0x2515540) (L 0x715504) (L 0x201820) Z Z Z) (N (L 0x70c280) (L 0x28e34c0) (L 0x1241c30) (L 0x1a4d240) (L 0x680204) Z Z Z)) (N (N (L 0x103) (L 0x1551c30) (L 0x70cb24) (L 0x248020c) (L 0x34f1c30) (L 0xb82410) Z Z) (N (L 0x4b) (L 0x251574c) (L 0x1905510) (L 0x69) (L 0xe1) (L 0x1651804) Z Z) (N (L 0x53) (L 0xcb) (L 0xb0c288) (L 0x4f) (L 0xa80610) (L 0x2488200) Z Z) (N (L 0x303) (L 0x34c1240) (L 0x1516480) (L 0xb45510) (L 0x1551810) (L 0x3451820) Z Z) (N (L 0x1b) (L 0x2821840) (L 0x70c220) (L 0x1be2880) (L 0x2586820) Z Z Z) (N (L 0x70ca20) (L 0x2880610) (L 0x39) (L 0x8f) (L 0x2ae9b4c) Z Z Z) (N (L 0xa0c610) (L 0x1be6984) (L 0x2586924) (L 0x7175c4) (L 0x202880) Z Z Z) (N (L 0x251470c) (L 0x35e5924) (L 0x1512480) (L 0x1ae2480) (L 0x688200) Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xffffffffcccccccc) (L 0xffaaffaaaaaaaaaa) (L 0xabababababababab) (L 0xffffffff00030003) (L 0xf0f0f0f0f0f0c0c0) (L 0xf000f003f003f) Z Z) (N (L 0xffffffff) (L 0xeeeeeeeeeeeeeeee) (L 0xff0f000f000f000f) (L 0xfff00000fff0) (L 0xff000000ffaaaaaa) (L 0xffffff00ccffff) Z Z) (N (L 0xfff00000fff00000) (L 0xff33ff33ff33ff33) (L 0xffffffffeeeeeeee) (L 0xccccffffccccffff) (L 0xff0cff0cff0cff0c) (L 0xeecccccceecccccc) Z Z) (N (L 0xffff000fffff000f) (L 0xbbbbbbbbbbbbbbbb) (L 0xff000000ff330000) (L 0xffff0000f0f00000) (L 0xfff0faf0fff0faf0) (L 0xff000000ff111111) Z Z) (N (L 0xaaaa8888aaaa8888) (L 0xffffffff88888888) (L 0xfffffffffff0fff0) (L 0xffffffffcccfcccf) (L 0xfffafffaeeeaeeea) (L 0xffaaaaaaaaaaaaaa) Z Z) (N (L 0xf0f0f0f0f5f5f5f5) (L 0xf0fff0fff0fff0ff) (L 0xf000f000f000f00) (L 0xffff00000000) (L 0xffff000fffff0000) (L 0xfff0fff0fff0f0f0) Z Z) (N (L 0xffccffccffccffcc) (L 0xcccccccc00000000) (L 0xff333333ff333333) (L 0xf000f001f001f) (L 0xffffff00ffff0000) (L 0xffffaa00ffffaa00) Z Z) (N (L 0xaaaaaaaa) (L 0xff00ff00) (L 0xfffafffafffafffa) (L 0xa0aaa0aaa0aaa0aa) (L 0x30003) (L 0xffffffffaa00aa00) Z Z)) (N (N (L 0xfff0fff0fff0fff0) (L 0x33003300330033) (L 0xccc0ccc0ccc0ccc0) (L 0xffffffff000a000a) (L 0xf0f0f0f0f3f3f3f3) (L 0xf000f010f010f) Z Z) (N (L 0xff00ff0000000000) (L 0xff00cc00ff00cc00) (L 0xff0fff0f00000000) (L 0xf000f030f030f) (L 0xff000000ffcccccc) (L 0x333f333f333f333f) Z Z) (N (L 0x5555555555555555) (L 0xfffafffaaaaaaaaa) (L 0x11111111) (L 0xf0000000f0000000) (L 0xff0f0000ff0f0000) (L 0xf000f00000000000) Z Z) (N (L 0xfff0fff000000000) (L 0xcc00cc00cc00cc00) (L 0xffa0ffa0ffa0ffa0) (L 0xffff00ff00ff00ff) (L 0xfff0fcf0fff0fcf0) (L 0xff000000ff777777) Z Z) (N (L 0xaaaa0000aaaa0000) (L 0xfffffffff0f0f0f0) (L 0xffff) (L 0xfffffffffcfcfcfc) (L 0xfffefffecccccccc) (L 0xffaaffaaff00ff00) Z Z) (N (L 0xffeeccccffeecccc) (L 0xfcfcfcfcfcfcfcfc) (L 0xaaa8aaa8aaa8aaa8) (L 0x3000300030003) (L 0xffff003300330033) (L 0xfff0fff0fff0ffc0) Z Z) (N (L 0xfff0fff0f0f0f0f0) (L 0xeeaaeeaaeeaaeeaa) (L 0xffaa000000000000) (L 0x33003333333333) (L 0xfffffff000000000) (L 0xfffff000fffff000) Z Z) (N (L 0x8888888888888888) (L 0xffaaffaa) (L 0xfffc0000fffc0000) (L 0xaaaaaaaaaaa8aaa8) (L 0x333f333f) (L 0xfffffffff000f000) Z Z)) (N (N (L 0xff000000ff000000) (L 0xffaacc88ffaacc88) (L 0xccccccccffffffff) (L 0xffffffff00f000f0) (L 0xf0f0fff0f0f0fff0) (L 0xf000f0f0f0f0f) Z Z) (N (L 0x33333333) (L 0xff00ff00ffaaffaa) (L 0xff0fff0f000f000f) (L 0xf000fffffffff) (L 0xff000000ffff0000) (L 0xaa000000aa000000) Z Z) (N (L 0xffaaaaaaffaaaaaa) (L 0xffffcccccccccccc) (L 0x11113333) (L 0xf0f0f0f0c0c0c0c0) (L 0xff0fff0fff00ff00) (L 0xf000f000f333f333) Z Z) (N (L 0xffffff00ffffff) (L 0xcccc0000cccc0000) (L 0xffaa8888ffaa8888) (L 0xffffaaaa00000000) (L 0xfff0ff00fff0ff00) (L 0xff00ff0033333333) Z Z) (N (L 0xff00ff00ff55ff55) (L 0xff00ff00aa00aa) (L 0xfff0fff0) (L 0xffffffffffaaaaaa) (L 0xffff0000eeee0000) (L 0xffcccccccccccccc) Z Z) (N (L 0xffffffffffaa0000) (L 0xff0f000fff0f000f) (L 0xeeeaeeeaeeeaeeea) (L 0x5000500050005) (L 0xffff00ffffff0000) (L 0xfff0fff0fff1fff1) Z Z) (N (L 0xfff0fff0fcf0fcf0) (L 0xeeeeeeeeaaaaaaaa) (L 0xffc0ffc0ffc0ffc0) (L 0x55555500555555) (L 0xfffffffccccccccc) (L 0xfffff0f0f0f0f0f0) Z Z) (N (L 0xf0f00000f0f00000) (L 0xf000f000a000a) (L 0xfffcfffcfffcfffc) (L 0xaaaaaaaaabababab) (L 0xff000000ff) (L 0xffffffffffaa000a) Z Z)) (N (N (L 0xf000f000f000f) (L 0xffffaaaaaaaaaaaa) (L 0xf3f3f3f3f3f3f3f3) (L 0xffffffffc0c0c0c0) (L 0xf0f0fffff0f0ffff) (L 0xf000f111f111f) Z Z) (N (L 0xffff0000ffff) (L 0xff00ffffff00ffff) (L 0xff55ff55ff55ff55) (L 0xf0f0f000f0f0f) (L 0xff00ff0055555555) (L 0xaaaaaaaaaaabaaab) Z Z) (N (L 0xf000f000f000f0) (L 0xffffcccceeeecccc) (L 0xf000f050f050f) (L 0xfafafafaeaeaeaea) (L 0xff33ff3333333333) (L 0xf0f0f0f0f1f1f1f1) Z Z) (N (L 0xfff0f0f0fff0f0f0) (L 0xf0f0f0f000000000) (L 0xffaaffaaeeaaeeaa) (L 0xffffcccc00000000) (L 0xfff0fff000f000f0) (L 0xff00ff00ee00ee00) Z Z) (N (L 0xffff0000aaaa0000) (L 0x3333333300000000) (L 0xffffffffffff) (L 0xf000f) (L 0xffff0000fffc0000) (L 0xffccffccff00ff00) Z Z) (N (L 0xffffff00ffffff00) (L 0xffaa000affaa000a) (L 0xeeeeeeeecccccccc) (L 0xa000a000a000a) (L 0xffffaaaaffff0000) (L 0xffff0000000f0000) Z Z) (N (L 0xffffffff000f000f) (L 0xfafafafaaaaaaaaa) (L 0xffcc0000ffcc0000) (L 0xaaaaaa00aaaaaa) (L 0xffffffff00550055) (L 0xffffff00ffccff00) Z Z) (N (L 0xf000f005f005f) (L 0xf000f333f333f) (L 0xffff0000fff00000) (L 0xaaabaaabaaabaaab) (L 0xf0f00000f0f) Z Z Z)) (N (N (L 0xffaaffaaffaaffaa) (L 0xffffffffaaaa8888) (L 0xff00aa00ff00aa00) (L 0xffffffffcc00cc00) (L 0xfa00fa00fa00fa00) (L 0x3f003f003f003f) Z Z) (N (L 0xffffccccffffcccc) (L 0xffffffffaaaa0000) (L 0xffaaffaa00000000) (L 0xfffff000fffff) (L 0xff00ff00f000f000) (L 0xcc000000cc000000) Z Z) (N (L 0xffccccccffcccccc) (L 0xffffffffffcccccc) (L 0xaaa0aaa0aaa0aaa0) (L 0xff00ff00ff11ff11) (L 0xffaaff00ffaaff00) (L 0xfaaaaaaafaaaaaaa) Z Z) (N (L 0xf000f000f000f000) (L 0xfafafafafafafafa) (L 0xfff0fff0faf0faf0) (L 0xffffff00ff00ff00) (L 0xfff0fff0ffe0ffe0) (L 0xff00ff00fc00fc00) Z Z) (N (L 0xfff0fff0ffa0ffa0) (L 0xa8a8a8a8a8a8a8a8) (L 0x3000333333333) (L 0xff00ff) (L 0xffff0000ffffffff) (L 0xffeeccceffeeccce) Z Z) (N (L 0x113333) (L 0xffff0000ff000000) (L 0xfcfcfcfccccccccc) (L 0xf0000000f0000) (L 0xffffc0c0ffffc0c0) (L 0xffff0000ffcc0000) Z Z) (N (L 0xffffffffff000000) (L 0xff00ff00ff000000) (L 0xffeeffeecccccccc) (L 0xcccccc00cccccc) (L 0xffffffffccceccce) (L 0xffffffaaffaaffaa) Z Z) (N (L 0xffccffcccccccccc) (L 0xf000f555f555f) (L 0xffff000f00000000) (L 0xaaafaaafaaaaaaaa) (L 0xff00ff00ff00) Z Z Z)) (N (N (L 0xffffffffaaaaaaaa) (L 0xcccccccc) (L 0xff00f000ff00f000) (L 0xffffffffffccffcc) (L 0xfc00fc00fc00fc00) (L 0xf000f0f0f0f0f0) Z Z) (N (L 0xffff000000000000) (L 0xa0a0a0a0a0a0a0a0) (L 0xfff0fff0fff5fff5) (L 0xf0fff000f0fff0) (L 0xff00ff00ff03ff03) (L 0xccceccceccceccce) Z Z) (N (L 0xffaa0000ffaa0000) (L 0x55005500550055) (L 0xaaaaaaaabbbbbbbb) (L 0xffccffcc00000000) (L 0xffaaffaaffaacc88) (L 0xfaf0f0f0faf0f0f0) Z Z) (N (L 0xf0f0f0f0a0a0a0a0) (L 0xfff0fff0aaa0aaa0) (L 0xfffffff0fffffff0) (L 0xffffffffaaaa000a) (L 0xfff0fff0fff0fcf0) (L 0xff0fff0f0f0f0f0f) Z Z) (N (L 0xffffffffffffcccc) (L 0xaaaaaaaa00000000) (L 0xc000c000c000c) (L 0x3030303) (L 0xffff000affff000a) (L 0xfff0fff0eee0eee0) Z Z) (N (L 0xff00000000000000) (L 0xff00ffffffffff) (L 0xff000000ff555555) (L 0xf000f00000000) (L 0xffffcc00ffffcc00) (L 0xffff000f000f000f) Z Z) (N (L 0xffffffff33333333) (L 0xffff0000cccc0000) (L 0xfff0000000000000) (L 0xff00ff00000000) (L 0xfffffffff0f00000) (L 0xffffffff000c000c) Z Z) (N (L 0xffffffff00aa00aa) (L 0xff000000ff0000) (L 0xffff8888ffff8888) (L 0xaaafaaafaaafaaaf) (L 0xf000f000e000e) Z Z Z)) (N (N (L 0x3333333333333333) (L 0x33333300333333) (L 0xff00ff00aa00aa00) (L 0x330033) (L 0xff000000ff00ff00) (L 0xf000f0fff0fff0) Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xaaaaaaaaaaaa8888) (L 0xfffcfffc00000000) (L 0xff00ff00cc00cc) (L 0xff00ff00ffffffff) (L 0xcccfcccfcccccccc) Z Z) (N (L 0x55555555) (L 0x1111111111111111) (L 0xfaf0faf0faf0faf0) (L 0xfff0fff0ff00ff00) (L 0xffccff00ffccff00) (L 0xfcccccccfccccccc) Z Z) (N (L 0xfffcfffccccccccc) (L 0xffffffff0000ffff) (L 0xffffffff00330033) (L 0xffffffffccc0ccc0) (L 0xfff3fff3fff3fff3) (L 0xff0fff0fff0cff0c) Z Z) (N (L 0xff00ff00cc00cc00) (L 0xc0c0c0c0c0c0c0c0) (L 0xf000f000c000c) (L 0x333300003333) (L 0xffff000cffff000c) (L 0xfff0fff0fef0fef0) Z Z) (N (L 0xffffffffffaaffaa) (L 0xaaaa000aaaaa000a) (L 0xff03ff03ff03ff03) (L 0xf000f000f030f) (L 0xffffccccffff0000) (L 0xffff000fffff000c) Z Z) (N (L 0xff00ff00ff33ff33) (L 0xffffaaaaffffaaaa) (L 0xfff0fff0fff0ccc0) (L 0xf0f00000f0f0000) (L 0xffffffffffaacc88) (L 0xffffffff000f0000) Z Z) (N (L 0xffff0000) (L 0x303030303030303) (L 0xfffff0f000000000) (L 0xcccfcccfcccfcccf) (L 0xf000f000f000c) Z Z Z)) (N (N (L 0xff00ff00ff00ff) (L 0xeeeecccceeeecccc) (L 0xff00ff00ff00cc00) (L 0x77777777) (L 0xff000000ff333333) (L 0xff00ff33ff33ff) Z Z) (N (L 0xffffffffffff0000) (L 0xfaaafaaafaaafaaa) (L 0xffff00ffffff00ff) (L 0xaaaaaaaaa8a8a8a8) (L 0xff0aff0aff0aff0a) (L 0xeeaaaaaaeeaaaaaa) Z Z) (N (L 0xff0fff0fff0fff0f) (L 0xaa00aa00aa00aa00) (L 0xfcf0fcf0fcf0fcf0) (L 0xfff0fff0fff3fff3) (L 0xfff0f0f0f0f0f0f0) (L 0xfcf0f0f0fcf0f0f0) Z Z) (N (L 0xffffffffff00ff00) (L 0xffffffff00ff00ff) (L 0xffffffff55555555) (L 0xffffffffcccc0000) (L 0xfffafffa00000000) (L 0xff555555ff555555) Z Z) (N (L 0xaa00aa00aa00aa) (L 0xeaeaeaeaeaeaeaea) (L 0xf0f0f000f0f0f0) (L 0xff000000ff00) (L 0xffff000faaaa000a) (L 0xfff0fff0ffc0ffc0) Z Z) (N (L 0xffffffffffeecccc) (L 0xaaaaaaaa88888888) (L 0xff0f0f0fff0f0f0f) (L 0xf000f000f333f) (L 0xfffff0f0ffff0000) (L 0xffffa0a0ffffa0a0) Z Z) (N (L 0xfffff0f0fffff0f0) (L 0xffffffffeeeecccc) (L 0xfffa0000fffa0000) (L 0xfff0fff0fff0fff) (L 0xfffffffffffcfffc) (L 0xffffffffa0a0a0a0) Z Z) (N (L 0xfff0fff0ccc0ccc0) (L 0x3333000033330000) (L 0xffffff0000000000) (L 0xf0f0f0f0e0e0e0e0) (L 0xf000f000f003f) Z Z Z)))
def p8u4d0 := pageBank E 12 1 9 (L 0x1fc)
def p8u4d1 := pageBank E 11 12 14 (L (p [0xfb07fc177,0x13fb4bed9fb65ed1,0xfb46edfdb3fae5f3]))
def p8u4d2 := pageBank E 10 61 23 (N (L (p [0x3832d47047a8,0xe08d51c1fca084bc,0x63097cc412e9c813,0xf29025e52067ca40,0xcb94811f29023652,0x7f4a407f10001fa])) (L (p [0x4032740047e8,0x20fe58c1fdb0063b,0x6f04f69e096d3c19,0xda7832b4f04769e0,0x8cd0c0feb101f967,0x4fa8e09751c19ea])) (L (p [0x6026f4c049e8,0xcfd0411eb18237,0x620466c014eda013,0xfa4025f48067e900,0xcbd0411ab4053368,0x4ee90095d2019ba])) (L (p [0x17eb006ff,0x6101730004ed8412,0xeb1027b6304bec40,0x96d8013fa1832f6c,0x4be820cb588195b])) Z Z Z Z)
def p8u4d3 := pageBank E 9 108 32 (N (L (p [0x848196210481952,0x84811e2184811b2,0x10481192004829d2,0x84811a290202992,0x8481fc218481fd2,0x6025d218480fe2,0x10480fc2000003ea,0x7fa000005da])) (L (p [0x181c11aa101c118a,0x1c29ca3820298a,0x181c1fca00600fca,0x383c11c9004817e2,0x4837f2080825c3,0x4809d2084812e2,0x104813d2184812f2,0x104812d218481972])) (L (p [0x782013d9782012d9,0x782019d9083c118a,0x20099a78201999,0x3c11d9001c37ea,0x1c09ca101c13ca,0x17ea181c12ea,0x101c12ca002416ea,0x181c196a101c194a])) (L (p [0x8119a003c17ca,0x3c37da000431cb,0x29da083c12ca,0x6013da183c12da,0x6012da183c195a,0x83c194a0060195a,0x83c11ca183c119a,0x60119a000009da])) (L (p [0x37fa0820196a,0x1020191a0050195a,0x6c197a002017aa,0x820298b082012aa,0x4050139a4050129a,0x6c11ba0820192a,0x4050191ad820193a,0x411ea000c11ba])) (L (p [0x830126a1030135a,0x1030125a000c197a,0x2017ea0808118b,0x429cb0020299a,0x31da082012ea,0x1020139a005013da,0x182012ba1020129a,0x5012da1820193a])) (L (p [0x817cb000409cb,0x80812cb001013da,0x6c12fa001012da,0x412ea000813da,0x1830127a0030176a,0x808194b0010195a])) Z)
def p8u4d4 := pageBank E 8 51 38 (N (L (p [0x205f,0x280381012c900409,0x5b2b0383c118903,0x7046240001c09c,0x90041205f0800848,0x9c24041204b0901,0x481942404120460,0x80084829c2424080,0xa6080086025c2000,0x1017280000009d9])) (L (p [0x1805f,0x280000429ca00218,0x4b2800860194a01,0xe0805f2400860118,0xa000010272907820,0x12c90000404f6707,0x82012990000404b6,0x400820098a01e1b0,0x46640083c11c9006,0xf046640381013c9])) (L (p [0x40c05d,0x2800810194a4040c,0x492801020178a00,0x1405f2800820298,0xa000010c72901020,0x128a0021404b2804,0x301769404080642,0x800850194a010140,0x5e2904050128a410,0x140642800808118a])) (L (p [0x1017ca002,0x404b280080812ca])) Z Z Z Z)
def p8u4d5 := pageBank E 7 7 38 (L (p [0x2,0x3017498100c05c2,0x40c0201789002040,0x4b240001017c9008,0x905b240000409c9]))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 27 15 (N (L (p [0x77f617ec2ed8,0xbf327f44be8cfd19,0x7a23f446e8ffd1fd,0xa1ff43fa92fd25f2])) (L (p [0x77ed0fd95,0xfb83f60fec1f58df,0x30ff767ef8fd9bfb])) Z Z Z Z Z Z)
def p9u3d2 := pageBank E 10 233 27 (N (N (L (p [0x9027f20e097,0xc82012f902825f21,0x4be401097c8021,0x2f100141f20184be,0x42c097c87012f903,0x425f20e84be40209,0x7c80412e900119f2])) (L (p [0x17ff403067,0xe8060cbd0b0197a1,0xc032f40d065e8040,0xced01419f2003a3f,0x44c067e8004cfd00,0x209fa00347f40a06,0x5e8400cbd004197a])) Z Z Z Z Z Z) (N (L (p [0x301fc407327,0xa80036f500c0fea1,0x601fd43803fa80e8,0xf50740fea0101fd,0x40203f280a07f100,0xff90504bf40109,0x7a80612fd00825da])) (L (p [0x92825f41d04b,0xe804097d00812da0,0x2825e4093cbea1e0,0x97d0248cea41825f,0x4091cbc81c0cbd04,0x197a10033f40106,0x7a80c0cf9001d3fa])) Z Z Z Z Z Z) (N (L (p [0x63b40f047,0x641407fd0040fea0,0x193f40303fe81a0,0x7f500101fa0101fb,0x40704fe40e0cfc81,0xc11f90701fd41003,0xfa81407f50800fea])) (L (p [0xe827f40204f,0xe80409ed01413f20,0x1e7f40087fe8124,0x6f50008dea0020ff,0x4091cfc80039f900,0xc12fa16025f43804,0xbe81a097d0247efa])) Z Z Z Z Z Z) (N (L (p [0x63f40f047,0xe41c0fed0401fda0,0x503fb42007f68020,0xfed0041fca0303fa,0x40307f68580fed03,0x41fda07bdfb40507,0xf481ea9ed0601fda])) (L (p [0x817c60501f,0xcc0405e9800adf20,0x7025f41004be8140,0x97d08012fa00827d,0x40104be802097501,0x813f203025e40304,0xfe8003ffd0024bfa])) Z Z Z Z Z Z) (N (L (p [0x300237438046,0xe81a08dd020fdba4,0x802374080a6e8101,0x4cd1a411ba040a36,0x40107fa8060ffd0e,0x1fda003dff41d07,0xf68040fed00153fa])) (L (p [0x3e3f401017,0xac0004fd03805db0,0x106bb6020576c020,0x2ed80405cb0300ba,0x60208d6c0403ed80,0x8079b01013b40002,0x7681c05f981415f3])) Z Z Z Z Z Z) (N (L (p [0x10237402046,0x680a08f901411b20,0x53f4080a768001,0x4ed000d3fa040a3e,0x400147c81c08dd04,0x11ba00823740104,0x6a80c08d9021edba])) (L (p [0x81bc6000bf,0xc82003bd80407eb0,0x300fe61c01f6c001,0xced85407eb0980fe,0x6030dfe8001bfd00,0x277fa004f3f40d01,0xdec00e7fd0043beb])) Z Z Z Z Z Z) (N (L (p [0x100237401047,0xe80208f501811f20,0x3dbf460047e8006,0xfd00c11fa018237,0x42c046e81a08fd00,0xfdfa48023f40048,0x7e83a08dd00811da])) (L (p [0x149fa0028bf,0x4001976c006efd00,0x1cbfa0002ff40113,0xfac020bf500017ea])) Z Z Z Z Z Z) (L (p [0x832d406065,0xc818e9bd17c197a0,0xe832f402065e8040,0xcad0141972063a2f,0x44c065ea080cbd34,0x4197a07023f41004,0x7e81408fd02811ba])))
def p9u3d3 := pageBank E 9 425 35 (N (N (L (p [0xd0184ae4021,0xd09788040412f107,0x825d2020d04ba4,0x40a09748040412e,0x90080825c2005000,0xba40411095480806,0x12e90100c2592004,0x602be40001467880,0x11803f90000919d2])) (L (p [0x1041fb54020,0x80a6a8401014cd00,0x820299a010405314,0xc080a649801014c,0xd61820299a0d0405,0x33520080a66804d2,0x8d50082051a2001,0xf023641014146480,0x43a0fe50000031da])) (L (p [0x304919d4040,0x9233280906096d01,0x82472f202048e5a4,0x4b04bc800180bf,0x48080c196a060183,0x2e4005f01de87006,0xcad00070195a150,0x1832d42603065c83,0x8040cad0080819ca])) (L (p [0x806ef4000,0x10dfa8000c1bf900,0x6d51da00002a3b4,0x1b7afa80036f4f,0x900034377a0001b9,0xef4001d05fa80002,0xf8f50000817ea000,0x813d400000cde80,0x4a4ed0007c05cb])) Z Z Z Z) (N (L (p [0x101fb2020,0x3097a8040412e500,0x4809d90309027f2,0x41204f64006412e,0x90089c25e20000a8,0x3c42003095c80406,0x12f10028007f21c0,0x184ba4001c097485,0x40612f10058007f2])) (L (p [0xa040a364020,0x814788007c08f901,0x82051b202040a324,0x1414748001428f,0x90000451e200000f,0xbe40003147c80004,0x28e90036811ba010,0x433f54000831ec80,0x40c08d1004ac113a])) (L (p [0x3048fcf4010,0x704be80008097c81,0x44125a0201825b4,0x40304a6808123f6,0xd0102546da020202,0x5b2000404b641406,0x979028247ef2000,0x49e9e4040504b480,0x812796d0042c127a])) (L (p [0x302fc4000,0x10bf88000023f900,0xd457a000182fd4,0x30bfc80006cce,0xd0000199da000191,0xfd4000379fc80038,0x1bed0005437ea000,0x986fe40003547680,0x6f5f50000de9f2])) Z Z Z Z) (N (L (p [0x60101f84040,0x732728006c02e501,0x440f4a020181f94,0x40303e28080e04e,0x48001c09c90e0281,0xfc40a0a03f881406,0x7f1010140fc2000,0x501ff2000103fa40,0x607fc800340fe9])) (L (p [0x30053b4060,0x80a668012014ed02,0x8202992000102334,0x100a768001414e,0xd0000429da000085,0x39400060a7480186,0x14ed0000c29da000,0x6853b400050a7480,0x414cd00004d3ea])) (L (p [0x20491b94000,0x3237a8000446e500,0x907da01048e5c4,0x4091cf48009609f,0x90000473e200018e,0x7e400021cf480000,0x4bf90e00c12da000,0xe025b42a0304ba84,0xc0609790680c127a])) (L (p [0x27bfa000050,0xfb40000a37680002,0x33e58000691ea001,0x382fd400011bfa80,0x6e0bf50000417e9])) Z Z Z Z) (N (L (p [0xd03823d2000,0x70a764000ea2f480,0xc80fca100181ed4,0xc0303f88006c03f,0x50e00c0fca000e01,0xf94260303f880162,0x3f50181d016a000,0x3813d21c0203f280,0x83407e5010280fca])) (L (p [0x10102334020,0x204628180408c930,0x8119a020882234,0x23f668001014c,0xd0282811b2010282,0x3c40a03046c8080a,0x8c90701411b2010,0x28234400010a7a82,0x81014cd0082029ca])) (L (p [0x601025a4041,0x104d68080609cd00,0x87fda000128fb4,0x40404f64000809e,0xc8701412f2050502,0x5e4020504b88000a,0x3ff900000f5f2020,0x2827a400023cf680,0x10bbd0000412ea])) Z Z Z Z Z) (N (L (p [0xc023b21e0,0x814744001e04ec80,0x2009d90000013b2,0x7377e4000001f,0x50001c37f90d0181,0xed40003405e80404,0x7e500008c9da000,0x3813b2040704f640,0xbfc8081c11e9])) (L (p [0xe023342a0,0x3046a84c0608d906,0x80c113a00009fbd4,0x3046e8000003f,0xd0087411aa020502,0x33402020472800c0,0x2ed0100c119a000,0x53b40202046a83,0x80408cd01068119a])) (L (p [0x103025c4200,0x3049e80406097503,0xc12f200018fef4,0x83fe8043a097,0x50080812ea000202,0x7f21c0204b680834,0x96d0102812da010,0x102794020204b680,0x40409650300813d2])) Z Z Z Z Z) (N (L (p [0x3063a4001,0x801f68001a18ed00,0x1431d20e07823b2,0x200f04764281e08e,0xc8083c11d9010782,0x3920c0f04745801e,0x8ec8183c11d9030,0x7823321a0f047664,0x1e08ec8283c11d1])) (L (p [0x81832b4024,0xc065a808980c8d00,0x1b5fa001902334,0x805fe4044e08d,0x5000059fea010402,0xfd2000031fc8040c,0x8f100002577a100,0x1822740203046a81,0x80608d90e00c119a])) (L (p [0x2a93e4000,0x5377c8000a0bf100,0x1437f2020282b26,0x20202f0c080a03c,0x98001409d2000715,0xbe4000a2b7c80002,0x56f10000269f2000,0x195be400022b7480,0x64096d0089c12ea])) Z Z Z Z Z) (N (L (p [0x130183fa400b,0x1f680000b0ed06,0x80c1f5a0e0283fa4,0xa0a07f48040a0fe,0x10280c1fd20107aa,0x794006907f640430,0xfe50004031da000,0xc22bb40018057680,0x218ed0000431ca])) (L (p [0x113832d4020,0x606588043a0cb500,0x808196a0000326f4,0x41a0656808140ca,0xd00808195a010103,0x2940c02065497c04,0xcad00009935a050,0x5032e40205065897,0xc0a0cb9010141952])) (L (p [0xd013b4020,0x202728006802ed00,0x44095a000c80ab4,0xe02768001404e,0xd0000409da000081,0x3940006027480068,0x4ed0000c09da000,0x1813340019025680,0x3004cd0000809d9])) Z Z Z Z Z) (N (L (p [0x10103f94000,0x154fa8000002ed00,0x431ea000106334,0x20f047a40c1e08d,0xc8000009f9000057,0xbb4000f72f64044e,0xfe5008181fc2100,0x183eb4020307f281,0x8060fe90a80c1fca])) (L (p [0x601033a4005,0xf0176808060cad01,0xc191a0002033b2,0x1c05065c8040a0cf,0x10017c0bf2050183,0x2e40405067480001,0x3ed0000c197a000,0x933d40002266680,0x6d1bd000c8195a])) (L (p [0x132fb4000,0x23776800040bed00,0x80817ca000102f94,0x2060170c000417e,0x900808234b000133,0x6b400020df680404,0x3c5830080793020,0xa80f16041301e4c0,0x8061bcd00008379a])) Z Z Z Z Z))
def p9u3d4 := pageBank E 8 266 41 (N (N (L (p [0xc,0xe04c48032070252,0x4018038131220282,0x80f8210140607c10,0xa070270400d018,0x1ed20008080fc900,0x42404e480023309,0x70801f0104b84000,0xa8005c208082212a,0x1040403096084150,0x184b0400080919c2])) (L (p [0x2,0x1209790008091cb4,0x4002258252400183,0x17690008180be48,0x4040306428c02018,0x322402f808071a10,0x54060c8508260306,0x4480010203392003,0x1019d10000be04e,0xc800a0c05f844050,0x18322400281019d1])) (L (p [0xb,0x2b940000cc17ca00,0x299b500009905,0xda80000088fc4000,0x8c07b2000002a8e,0x500000405fa40000,0x1297940000028fda])) Z Z Z Z Z) (N (L (p [0x34,0xe14e4800607515a,0x40000c81ed260100,0xc0f82104c0607c10,0x340702724034010,0x1f9200881c094900,0x640407a4801c0702,0x72400a0381392003,0x1c09c1001cc804e,0x4800036027240340,0x38139200181c09c9])) (L (p [0x100c,0x123f0d00680204b6,0x401102024b200202,0x546d9000c08096c8,0x60404a64019020,0x24b20020247ed903,0x2c08096c880a0304,0xa48002049e9a4002,0x81012d1001012796,0xc80010a04ba80040,0x49199204181012d9])) Z Z Z Z Z Z) (N (L (p [0x1c04ec80000a0276,0x400000813b200000,0x409c900000c04e88,0x3402764000018,0x13b200000c099900,0x3204ac80000502,0x74400d0386ed2000,0x405ca00040e04e,0x4800064027640000,0x102fb200081c29c9])) (L (p [0x4,0x409650008092372,0x40000042bd400001,0x8dc900010604ec8,0x404091cb08004048,0xe7a200092c12e200,0x89609c900000084,0xfc8001010e784000,0x1073d10000024bf,0x100000225e484150,0x18251420980c1292])) Z Z Z Z Z Z) (N (L (p [0xc,0x1e08cc94140f0464,0x4205078238250183,0xc119100043008e48,0x300304664000000,0x13b2002860119108,0x3c1028e0807c0f04,0x74460f040a322000,0x83c09c900041004e,0x4800060027640030,0x4013320000a009d1])) (L (p [0x28,0x8096c80020404f2,0x400102025b200081,0x12c900180809e88,0xc0404b44034020,0x25b2001810139900,0x640809ac8000041f,0xf6400065813b2202,0x828129208080a096,0x10000023d7480050,0x2027a2000010f3d9])) Z Z Z Z Z Z) (N (L (p [0x204f48000015872,0x80013483f9200086,0x114ca00040c18e10,0x2050c7080006d0,0x3fb200003cc7d108,0x181e08e0c0060f04,0x4642030782312601,0x83c1191a80c1e08c,0x4cc060f046440b00,0x182332d0183c1119])) (L (p [0x4,0x456e10001340174,0x80020195b240008c,0xc12ca00040809748,0x3e0204b28206010,0x2584101044124a08,0x806094518040304,0xa48002018fe3400d,0x1012d9080808096,0x480220404d640000,0x228fb200701012d9])) Z Z Z Z Z Z) (N (L (p [0x4,0x7c08710404081460,0x803e010232400085,0x51c200007c14e90,0x11f388001010,0xa3840000f805d200,0x41063d1040c080a,0x6082c30405114000,0x8f810a208202828c,0x1007c080a6480000,0x86394000808318a])) (L (p [0x4c,0x604c900006b01e6,0x80030d8133200006,0xc099900043204a50,0x218026280000d0,0x13b200080809c900,0x2204ac80040537,0x6480020282f84001,0x14379200141404c,0x9000205027080050,0x181324001028ad92])) Z Z Z Z Z Z) (N (L (p [0x7c,0x408c5040c020460,0x8202088221400080,0x8fd8a00041014c50,0x40405046080008e0,0x2334102820298200,0x40408c50000008e,0x7680000a02fb2000,0x85017c900040c14e,0x10002c30a3280010,0x285384000808298a])) (L (p [0x3e04e500040405f2,0x4001088129400086,0x4054a000008a4ec8,0x45f68000370,0x13b200001017d900,0x4080be480000405,0xf240010301384000,0xd7da00003604e,0xc800203026280060,0x18132400a80c098a])) Z Z Z Z Z Z) (N (L (p [0x4,0x44cc500004c0266,0x4001198329400f80,0x8194a0818040ca10,0x20264d28405050,0x3224101014194208,0x8980c8500023304,0x628000008dfd2000,0x33c17e900000263f,0x100000331ec80030,0x43333200000429ca])) (L (p [0x4,0x40be4800c0205f0,0x80010105f8400104,0x4174a000404cda50,0x67768002018,0x2f1400100c2f9200,0x80647c500040379,0xe4800001b3b34001,0x54378a0008261bc,0x90002020de280060,0x106f2400006d9d9a])) Z Z Z Z Z Z))
def p9u3d5 := pageBank E 7 66 41 (N (L (p [0x4,0x5004e080003e0274,0x4001030138200080,0xc098900180604c88,0x2a0302624013018,0x1322000864094900,0x141404c880020502,0x7040050181322000,0x409c9300c0e04c,0xcc060702604a0a0,0x38130250181c0981])) (L (p [0x4,0x839e080004b0264,0x6a03020251330181,0x12911810123f0c9,0x4060404a44004049,0xe9a2025810129110,0xc180b8480024c02,0x6240011f0518411f,0x20288200041e63e,0x80060f31e442050,0xc0230211f03c10c1])) (L (p [0x14,0x80be0800a1b0264,0x401f020259210881,0x1249000116096c8,0x40c0404b04203020,0x2512601810129108,0x640809248006041f,0xc64a0a0202522102,0x81012c10000087ae,0x880020404b242040,0x48e5820258101391])) (L (p [0x8a5e480220405d2,0x40190102e9200301,0x17c1000c080bc48,0x647026240150d8,0x131200986c099100,0xd61bcc80021b02,0x6240060d8132200c,0x81017490060080bc,0x480001f027240010,0x8812920029b80991])) (L (p [0xa,0x482ed20013341749])) Z Z Z)
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 35 16 (N (L (p [0xeffa3bfa05fa05da,0xb5fa63fab1fa0bfa,0xbf2cffad5fa9dfa,0xbbfa75fa93fa0ff9])) (L (p [0x41fab9fac5fae3fa,0x3fa03eacdfa0dfa,0xdf207fa59fa77fa,0x71fab7fa1bfa45fa])) (L 0x1dfa21fa15fa) Z Z Z Z Z)
def p10u2d2 := pageBank E 10 339 26 (N (N (L (p [0x7327e40,0x6df90303fe4b00f,0xf93803fe4340ff90,0xd03fa41d01f91d03,0xfe4080ff90203f64,0x140ff10028fe4010,0x9f93a03fa400b3f9])) (L (p [0xe017684,0x5da020d76a8405,0xda02057688005da0,0x238f680405da0101,0x72808cdda0601768,0x1805d20208f68082,0x35a9e017680807da])) (L (p [0x6077e84,0xdfa06057e8040d,0xea000bfe41849f20,0x643fc8183dd20607,0x7c8400df206057c8,0x800df262037c8040,0xdf20103788182ff1])) Z Z Z Z Z) (N (L (p [0x31d7e80,0x17dfa021d7682893,0xfa0124fa80c93fa0,0xd24fa80893da002b,0xfe4380ff91003fe4,0x280ff92003fe4040,0xff90103fa4180ff1])) (L (p [0x62017680,0x405fa01017a81805,0xf20008fe808237a0,0x8de8013dfa0201,0xfe80807ba021df68,0xe005da020ef68083,0xbba02027e40009f9])) (L (p [0x1387aa4,0x403ea01077a84003,0xea01057a88003ea0,0x12e7a98803ea0105,0xfa404cdea00967e8,0x2c5fa00567a8004,0x9fa0043fe8003dda])) Z Z Z Z Z) (N (L (p [0x3ffe42,0x89dfa01277a802f1,0xfa03277e802e1fa0,0x2277680135fa0a2e,0xfe804bbea032efe8,0x20bfa022ef68287,0x5fa011d7a800c3fa])) (L (p [0xa97e80,0x2f5fa010efe8043b,0xea060efc80c3bfa0,0x697e802e5fa0d0e,0xfe9403bf200287c8,0x3805fa020d7e8003,0x5fa02057e808b9da])) (L (p [0x97fe80,0x2c9fa0039fc800ed,0xfa0113fe8004ffa0,0x1057e804e3ea0105,0xfe40017f9013b7a8,0x9803ea0113fab180,0x3ea0169fab8803ea])) Z Z Z Z Z) (N (L (p [0x202fc80,0x80bd20a33fe804cf,0xea00627e80ccffa0,0x96fe808cfda0059,0xfe800d1f20a357e8,0x4d5ea03357e8020,0xdfa023576800cbf2])) (L (p [0xd01de83,0x4b7ea0a117e80445,0xea06117c8009bfa0,0x3117e80c457a008a,0xfe80091ea006dfe8,0x4efea0042fe9dc0,0x7fa100efe8283bfa])) (L (p [0x41057c80,0x83f22036fe800db,0xfa2f107c8801dfa1,0x107e88015fa2005,0x6e88014fa00987e8,0x1affa0056fa800e,0x9f2006cfe8021bfa])) Z Z Z Z Z) (N (L (p [0xe02fc84,0xbf20546fc8005f,0xf205057c8800bf26,0x202fc8040bf20102,0xf88142df2050b5c8,0x1407f22c02fc8e00,0xbf20d02fc8143bf2])) (L (p [0x12dfa80,0x1c1fa032dfe8022f,0xfa006e7e8004dfa0,0xd075e83415fa2006,0xfe8041bea0606fc8,0x3495fa00257e8344,0x3f20010fc83407fa])) (L (p [0x53077a80,0xa7ea44077c80089,0xf2103afe800ebfa1,0x75e8401cfa0098,0xfe8c815da00197e8,0x65da3d057e8f41,0x5ea001efa90415fa])) Z Z Z Z Z) (N (L (p [0x62c7c80,0x2f3fa032c7e802e3,0xfa022c768012fda0,0xe02fe8011bfa0505,0x7e8040bea05337c8,0x2dfa000b5e8140,0x7fa05117c8080bda])) (L (p [0x1167a81,0x859f22c01fe8b007,0xba2c01de8026dfa0,0x11dfa80c77fa031d,0xde80237fa005ffe8,0x471ea061c7c8010,0xdfa3801fe828b7fa])) (L (p [0x3741,0xdfa006efe802e7fa])) Z Z Z Z Z) (N (L (p [0x32d7e80,0x25dfa022d7680131,0xda00397c83863fa0,0x6b7e8c415fa0118,0xfa80169fa3101fe8,0x3463ea0218f68008,0x5f90a2c7e804b1ea])) (L (p [0x601fc80,0xda5fa1c01fe87007,0xda000e7e80039da0,0x3a6fe85407fa1501,0xfa8002bea03a5fe8,0x4c07fa1301fc8002,0x7f200607e8b015fa])) Z Z Z Z Z Z) (N (L (p [0x201e68b,0x5da022df683405,0xda0211769dc05da0,0x24176aec05da024a,0xf6ae405da0202764,0x9d90e2d7e828b,0x5fa012d7a8018bfa])) (L (p [0xe01fe84,0x7fa1001de82807,0xfa2001fe80c5dfa0,0x177e8d407fa001a,0xfe80cb9fa6201fe8,0xce3fa0101fe8040,0x7ea03337e81807fa])) Z Z Z Z Z Z))
def p10u2d3 := pageBank E 9 735 36 (N (N (L (p [0x34a3e900008a3,0xd90002909f900005,0x9e90000d09f9000,0x909d9050e80fe90,0x1840fe9018e80fe,0x9002f80fe9010e80,0xfc900028b3f90000,0x4b3e90000cb3f900,0x34b3e900008b3d9])) (L (p [0x10142dd2010142d,0x520101407d201014,0x792068080bd2010,0x1409d10001409d10,0x31014fa004b4077,0xa00808cfca003100,0x5da0019c09d9002c,0xc15ba0000567ea00,0x2cc07ba000028bf9])) (L (p [0x6409590006009,0xd9000114dd9003fc,0x9d900011d9d9003,0xf809d90031414fa0,0x4b8077a00808b5c,0xa0031405da001680,0x9d90003931da0002,0x931da0000531ca00,0xd31da00004e5e2])) (L (p [0x18bdd20303805,0xd20801805d203008,0x35d20300834d2030,0x815d20081805d20,0x81805c2030082fd,0x107008235a000096,0xdda0080823ca0300,0x823d20000807da00,0x8079a01068235a])) (L (p [0x882ff10013414,0xfa0080c45ea00134,0x7fa1a80c457a008,0xc456a0300c45720,0x134077a0a80c456,0xa000062bea000289,0x1ea00000f1ea0000,0xc91ea0000c916a00,0x50bea0000233da])) (L (p [0x80184972080183d,0xd2080181c7203028,0x3dd20001865d2000,0x18dbf20081814f20,0x1817f1008184fe,0x20081849e2008190,0xfe2008183dc20081,0x81ce20081814e200,0x81817e1000902ff1])) Z Z) (N (L (p [0x10440f590100c0f,0xd90100c0f9906808,0xfc9012080fc9004,0x7c05d9070140ff10,0x28280ff1008140fe,0x10280c0ff1068140,0xfe1010140fd10003,0x8a3f90014415f900,0x4a3e90014407f9])) (L (p [0x8080be2000440b,0xf2000440b7201014,0x7b20001409f1070,0x80bd2080080bd20,0x10680bd2010151bd,0x2000bc05d2010141,0x5d20101415920080,0x80bd2008080bc201,0x440bd2010440b52])) (L (p [0x409d90000409,0xc90019809d900018,0x9d90001809d1000,0x11ddd9000d009d90,0xc09d90000c099,0x9000b009d90016c0,0x9d90003409d90008,0x809d9001dc09d900,0x11dbd90006409d9])) (L (p [0x808e1ca4880405,0xca0083805ca08004,0x5ca0080835ca508,0x405ca0080815ca1,0x405ca0080817c,0x900808cdca000095,0x9ca0009005da0000,0xbdda0081805ca00,0x82fd90309005d2])) (L (p [0x495ea0000235,0xda0012843f200028,0x43f20000443e2000,0x8bf20000c43f20,0x98077a000345d7,0xa00834076a030340,0x7720680c43720000,0xc437206870075a06,0x854076a0684c0772])) (L (p [0x283dda0000449,0xea000050fea00004,0x3dca008181cea008,0x1814ea000382ff90,0x402ff9000282ff,0x9000042fe9000004,0x7f90000053d90001,0x8a9e2000193bd200,0x184bd2030383dd2])) Z Z) (N (L (p [0x840fe10680c0f,0xe90680c0f690181d,0x179000340fe9008,0x740fe9068740fe90,0x8080fe9070080fd,0x9010680fd9010280,0xfd9008080fd90080,0x80fc9030080fd101,0x1cc9d9000d805d9])) (L (p [0x81407e20285807,0x720e01407d200070,0xbd20a81407e2003,0xbf2008b00be20,0x2fc0bf2008e00be,0x2068380b72008340,0xbe20000087f20681,0x40772008143be200,0x680bf20101415b2])) (L (p [0x4409590027809,0xd90100c09d90100c,0x9990c8080959002,0x809d9002ec09d90,0x25409d9002e409d,0x9010600999000094,0xdd90003809d90004,0x9d90002809d900,0x8009d9001c409d9])) (L (p [0x110415d20000883,0xd2001b405da10008,0x159a00008e7d2001,0xd805da0000881da0,0x808e3ca0080817d,0x90000817d9009d80,0x5ca1300405ca0080,0x881ca9c00405ca00,0x8084fca6300405ca])) (L (p [0xe04c07d20007027,0xd20a84c07e20004c,0x15f20000427e2000,0x4c07f2008b0076a0,0x4d8077a0080c776,0xa0a80c776a000063,0x7ea000050dea0000,0x62fea0003417e900,0x34077a0002895ba])) (L (p [0x1000414ea00005af,0xea00004e9e200006,0x1bea0009817e9008,0x9c17e9001c017e90,0x82817e9008d816e,0x9008dc17e9000046,0xfe90000605e90000,0x52de9000013bda00,0x4bda000403dda])) Z Z) (N (L (p [0x300c0ff1000d807,0xf90e00c0fd900070,0xfd90a80c0fe9098,0xc0ff1002c407f90,0x680c0f79000980fe,0x9068380f69068280,0xfe9100340fe90303,0x40fe1000d81be906,0x9280fe9068840fe1])) (L (p [0x81415e20081417,0xe1070142d7200015,0x65f2000ac0bf2008,0x142de20001407f20,0xa80be202859657,0x2158142d72028581,0x572008142d621501,0x42d6208014077200,0xbc07f2000145df2])) (L (p [0x8092bca0048005,0xda00ae405ca002e0,0x55a00009d7d9070,0x809d90106809d90,0x6809d90028409d,0x90102809d9008080,0x9d90080809c90300,0x809d11a00809d900,0x4409d9010440959])) (L (p [0x14c05ca2203805,0xd20011005d200008,0xeb9a08038055a000,0x815da0f80835ca0,0x7c05da0007c05c,0xa2900835d2001480,0x5d2002f0055a0028,0x435da00009c9d901,0xf415ca000087bca])) (L (p [0x545dea0305407,0xe20e05407ca00070,0x2bca0a80c8fe9000,0xabea0005415ea0,0x5407ea0000eadd,0xa0000ea3ea0084c0,0x7ea0804c07720038,0xc07f20004c5df200,0x84c07e2098580772])) (L (p [0x5a9e200006bb,0xea00005a1e200005,0xcde90000647ea000,0x6b9ea0000601ca0,0x9923ea0000525e,0x900005bbea000048,0x9e200004ebea0000,0x465ca0000483e200,0x4dbea100041cea])) Z Z) (N (L (p [0x190280fd9000c80f,0xd91e8280fe920828,0xff10045015f9008,0x9c0fe9008280fe90,0x30280ff1008180fe,0x1000040fe9000d81,0x5f9000046de90000,0x46ce90800c0f7900,0xb80ff90080c0fe9])) (L (p [0x2d40be2000bc1d,0xf2000405ff2000bc,0x15f21901415d2000,0xc80bd21e81415e20,0x1b40bf2003640bf,0x20001417f1009d80,0xbe2130040be20081,0x44fe2008380be208,0x40be2000bc03e2])) (L (p [0x100c451a0000891,0xca0036c05da009dc,0x5ca000090b9a008,0x905ca0037c05da0,0x957d20000a95d,0x90023c05da0023c0,0x4da00aec05ca002e,0x8055a0000955d200,0x9d5d9000692bda])) (L (p [0x2809f90017009,0xd90018809d900004,0x9f90000409e9000,0x1809f1000d009f90,0xc09f90000c09b,0x9000ec09d9000e00,0x9d90006409790007,0x409d90000809d900,0x1a409d92983805ca])) (L (p [0x300c2ff10000eaf,0xea0000eabf208070,0x75a000d439da008,0x7007ca0307007d20,0xe044075a0000439c,0xa0001839d2000700,0x7da0000eb1da0000,0xea1f20000c8ff908,0x54076a0015407ea])) (L (p [0xdc17f9000006f,0xf900006e9ea00005,0x11ea0000511aa000,0x603ca000049fe20,0x8cc4fca0000467e,0xa0000467ca00a704,0xfe20000539e20000,0x6dbea000998dea00,0x58fe900006d1ea])) Z Z) (N (L (p [0x191f90080c75,0xea0018407fa002f8,0x77a0080875ca001,0x8405da000e809d90,0x80c93ea0680c936,0xa0080893ca001240,0x9d900028aff90000,0x4afe90000caff900,0x34afe900008afd9])) (L (p [0x42d6a000a82d,0x6a0081407ea00058,0x77a0081445e2000,0x91bda01014159a0,0x8080bca000082dd,0xa000082d5a010140,0x79a0001409d9005d,0x41df2298380be208,0x380b720001415f2])) (L (p [0x104c07920030005,0xda008b005ca00808,0xb7ca0038005da003,0x7005da06838055a0,0x83405ca0303405d,0x200008959a000084,0x3d206808075a0680,0x8071a0080845ca03,0x845d20013405da])) (L (p [0x300807b20105407,0xaa0104c07b200808,0x77ca0100c771a002,0xfc05da008e005ca0,0x39da000090d9,0xa008083bca00008a,0x1d2008083baa0006,0x809f90080809e900,0x4409790003809f9])) (L (p [0x4880407ea0800407,0x6a0080c17e9004b0,0x77a0000d59ea000,0x90077a0021c07ba0,0xc3dda08018077,0xa0081807ea0000c2,0xff90309007720321,0xc07b20300c3dd208,0x1807720081807e2])) (L (p [0x2d3,0xda00029e5f9000c8,0x7bca1e829e5e9000,0xc883d2000bcdbf20,0x80801c7a0000467d,0xa000044fea000006,0x7da00004e7e20009,0xc17f9000046ff900,0x2817f90000417e9])) Z Z) (N (L (p [0x103f10080c9d,0xea000689dda00808,0x9dca0013809d9002,0x6815ba0000535ea0,0x26807ba0000005d,0xa0080cbbea000060,0xbea00808bbca0017,0x409d9000e817e900,0x3ea0018414fa])) (L (p [0xc85f90003485,0xe90000885d900808,0xb1ca0016009d9000,0x292fda000052fca0,0x192fd20000d2fd,0xa000016bea000005,0x7fa000042dea0000,0x7fa0000055ea00,0xac2d7a00058157a])) (L (p [0x82bca0104c07,0xd20000827d207008,0x79a08008071a010,0x68079a0100c5d9a1,0xa808079a00808079,0xa00808078a030080,0x79a0300807920104,0x4071a01054079a01,0x54078a0104c079a])) (L (p [0x481ea00809a7,0xca7100405ca00808,0xb9ca3100405ca008,0x817e90001834f20,0x81805e200808236,0xa00004236a000182,0x37200070235a0000,0x8235a00044077a01,0xcb99a0080807aa])) (L (p [0x231da0004007,0x7a000d45cfa000d4,0x14fa004c0077a003,0x5c07ba0000d5bea0,0xce9f200364077,0xa004bc077a0000ce,0x7f20009c07ba0000,0xc17f913004076a00,0x89c07aa0080ce1ea])) Z Z Z) (N (L (p [0x28d1f200004d1,0xe20000cd1f200008,0xd1d2000060dea008,0x8d5ca001a809d90,0x28cbf200004cbe,0x20000ccbf200008c,0xbd200028fff90000,0x4ffe90000cfff900,0x8ffd9000015ff9])) (L (p [0xce5f200008e5,0xd20000569ea06838,0x636a068c4076a000,0x9adda010c4159a0,0x80863ca0000969d,0xa010c4079a068086,0x3ca000c409d90003,0x885f90002885f900,0x485e9000013ff9])) (L (p [0x10456d5a0104415,0x5a00808235a00808,0x234a030082352004,0xc805da00a7805ca0,0x8008075a01028079,0xa10008079a000085,0xdda000d405da0080,0x807ca0300807d201,0x44075a0105407ca])) (L (p [0x7417f90087417,0xe9008183be200005,0xa5ea009403be2000,0x28a1f200004a1e20,0xca1f20007c05e,0xa000003fea000083,0x5da000095bca0000,0x8e9d20000065da00,0x81fa0000817f9])) (L (p [0x782fd1030382f,0xf1080182ff103028,0x2ff1008182fe1000,0x1847f10001853d10,0x14c07ea0011007f,0x2004c4077a000c80,0x7da000f407ea0010,0x407f20046007da00,0x58c07ea0058407f2])) Z Z Z))
def p10u2d4 := pageBank E 8 701 42 (N (N (L (p [0x340a0303,0xd842028280f91040,0x40503f0420280c0f,0x9134040503f04006,0x838a369001a5101d,0xa4000808a3c90002,0x2427240308280ee,0x900c20303fa405f0,0xc0f6900c20203f2,0x400080cb3e9001a0,0x32cda4000808b3c9])) (L (p [0x121,0xf8800010c0772000,0xa0a026c400081409,0xe1000a03026c400f,0x8080bc2000405056,0x480012d40bc2005e,0x20564821e814158,0x200040505f441010,0x144f82005e010170,0x8101014158204040,0x505f042088141512])) (L (p [0x62e02,0x66401a80c0999000,0x2030266400080c09,0x89000c0302664003,0xc0991006803026,0x6400a80c0999002a,0x30262400980c099,0x9002603026440358,0xc09990000c00276,0x40008b009c900025,0xb0272400038009d9])) (L (p [0xc101,0x364000009f9d1000,0x12201728000ae005,0x4a00020275f2400f,0x80809c9003e1a027,0x2400007c09d90000,0x1f0272402906809d,0x1000052027440000,0xd009d90000bc0256,0x400010009d900024,0x272409c00409c9])) (L (p [0xf902,0x7440000094bd9003,0xe0252f2400f94805,0xc20000023e764000,0x808e7c200020205f,0x240000056fca0002,0x2446280008089fc,0x2000321017080008,0x8f9c90003240152,0x8000809f5c200020,0x29cf2400080939c2])) (L (p [0x2064e,0xf080008184bc2040,0xc0e0f3081030283c,0xc2040c0a05b84000,0x8186fe10000540bf,0x840000942fd1001c,0x1e0bf440080902f7,0x100201e0bf450030,0x382e7100141e0bf4,0x400001a19f100022,0x40bf840008782fc1])) Z Z) (N (L (p [0x23601,0x7240008d804c9040,0x41103d2410100c0f,0x8918040303e4420a,0x80c0f8908260303e,0x44d070080f49181a,0x203f040010840fc,0x134040303d24d010,0xc0f0901be0203f2,0x4000c7c05c9341c0,0x503d8400010c0fe1])) (L (p [0x5e0105,0x3880008c80bc2004,0xc0505f840008146f,0xe100560e029c8007,0xa80b6200003002f,0x8801581564720060,0x50b588015015656,0x200560501dc81028,0x58076200540501d8,0x80008700bc2001a0,0x505f840000026ff2])) (L (p [0xc3402,0x7440030d008d1002,0x30256400500c09,0x9900400302664000,0xb809d9000035027,0x6400080c09c9000c,0x30274400a80c09c,0x9000015027240098,0xc09d10000130274,0x40001ac09d9001c0,0x30266400800c0919])) (L (p [0xd4040311,0x46810100c450a009,0xa0201c6820a80c45,0xa00007801728001,0xc910a00020242e,0x2800120817c90000,0x29d76400080957c,0x2003e8f013280000,0x7c05ca0002ba0152,0x800080955c200020,0x27572400030405d9])) (L (p [0x20602,0x7840019700999000,0x203026a400300c09,0xb1002a03026a4009,0x80c09b100023b027,0x240018ec09190000,0xbf027640008e009c,0x9000086026640008,0x64096900021d0272,0x400014009d100020,0x2027240009a409c9])) (L (p [0x112,0xf280008382ee9000,0x20a0bba400003847,0xf900001011fe4000,0x447e900000e14f,0x6400002853d90000,0x114f2400001929d,0x10000061e7440030,0x384bd200200612f4,0x90030383c52000c2,0x50564800081867c2])) Z Z) (N (L (p [0x62103,0xf8401300c0f69001,0xa2e03da460680c0f,0x61006c0d01da4d01,0x8840f6100062103d,0x84d0e00c0f493426,0x303d84006ac4076,0x9001a0303da40001,0xfe9003e0203f2,0x40011000fc9040c0,0x203f040008080fc9])) (L (p [0x56020b,0x568001058151a000,0x2020b5280010a82d,0x4a04040501e28001,0x58071a00008d027,0x6400282809990002,0x50272400005809d,0x9000016025640028,0xc099900202f071c,0x80000062de200023,0x302f080178041ce2])) (L (p [0x20602,0x72400309009d1000,0x63df4400303809,0xd100200602744003,0x2809d1000206027,0x4400081809c10002,0x4777240004a4095,0x9000113026640005,0x3c09c90000fd0274,0x40005b009d900000,0xa027640008d009c9])) (L (p [0x1c60201,0xe4800104c5d92040,0x41301e0820884c07,0x1208261601c4820a,0x84c0782001a0205f,0x24000808958a0002,0x210f0800011405d,0x2041a0201c286068,0x8071200040310c4,0x8d01054070a34041,0x301c480010882fd1])) (L (p [0x16c,0x7a400080a05c9000,0x20208d2810100c77,0xa082a031dc28000,0x8090d8a000202287,0x800007c09e90002,0x11025a40002b409c,0x900007402744000b,0x4c09c901c4010272,0x40000054fe900025,0xc0272403100409c9])) (L (p [0x18e,0xf2800009925e9000,0x16afa4000006a9,0xc900004f05f84000,0x8cc17c90000011bf,0xa4000006b7e90002,0x9905da40000986fe,0x90002374cda40000,0x992de90000004a76,0x400000079d900001,0x12f680000053bca])) Z Z) (N (L (p [0x23a02,0x72400018409d9000,0x2490272400080caf,0xe9001a032bda4000,0x808afc900003d8a7,0xa40008cc0fc9040c,0xa03b840008d814e,0x900023613ba40008,0xd806e900001558fa,0x40250840fe100142,0x103f840001140fe1])) (L (p [0x1a0e21,0x5a400027c1be9001,0xa03215a400080885,0xc900009f01764001,0xc8599001a02217,0x2400096009c90000,0x187a80000c02d6,0xa00002b01de80008,0x58076a00002a01da,0x80000ac05da00020,0x20b72800000855ca])) (L (p [0x27602,0x72401300409c9000,0x2270272406300409,0xc900027002724048,0x80409c900020453f,0x2407080409c90002,0xe0272400800409c,0x900020a027240100,0x409c90002660272,0x40002b009c900002,0x402764000000f7d9])) (L (p [0xc5e01,0xe490030080712180,0x41a01a4810300807,0x821804030be44101,0x44070a18041101c,0x4800100c8f994004,0x1501c2802a808078,0xa000415176286010,0x54078208221501c2,0x820a80c8f8904041,0x301e2900104c0712])) (L (p [0xaa0311,0x5a8026854076a000,0x49fa40001e007,0xea006a03245a8000,0x1e0076a0000018cf,0x28000006a7e90000,0x3e7e4000004f9e,0x90002026a7080000,0x467ca0002026870,0x8000809cdc900020,0x23a70800010017e9])) (L (p [0xcc17,0xd900009905de4000,0x63dca00031e446,0x28000006d5ca0000,0x1657a40008cd95c,0x90002334e7080000,0x998fe9000001a0fa,0x40000061de900000,0x17df84000006cfca])) Z Z) (N (L (p [0x2023f,0xf240000055fe9000,0x257e6400002903,0xf100000140f84000,0xd03f100000240f,0x4400093809c90002,0x9a01ea800000009d,0x900025d027240018,0xe817e9000003647e,0x40010e817c900000,0x10172800000991d9])) (L (p [0x11002,0x66400053809c9000,0x2fe0272400096809,0xc90000c502764000,0x808e5c2000072027,0x44d010c4070a0000,0xd602764018828099,0x9000231027240002,0xd009d90062030266,0x40068c409c900000,0x957e40000053ee9])) (L (p [0x5302,0x72402203809d1000,0x44027440005b809,0xd900007502664008,0x380959007a0a027,0x240000f409c90082,0xa0274400010409d,0x100008b027640001,0xb409d900400a0266,0x40001cc09d100007,0x6027640009c409c9])) (L (p [0x41501,0xe2800104c1592000,0x20209f0800104c07,0x9200a60201e28022,0x80792003e0201e,0x280290080792006a,0x21726800100c179,0x998020201c290008,0x8070a04040305e2,0x4000178079a00040,0x30be646120080712])) (L (p [0x550e,0x72801584c0772042,0x61601d8801504c07,0x6200021c09f08000,0x346fe90000018d7,0x2800008417e10000,0x45053c800680c176,0x900020310d880001,0x140772002a0310d8,0x800680c8f6900009,0xb01dc80018882f71])) Z Z Z) (N (L (p [0x680502,0x74400285809d1000,0xa160254400280c09,0xd1000a0302644006,0x81409d1003205027,0x4400c8140951000a,0x180264400099c09c,0x90000c4027640008,0x8d1c20000680274,0x40009a809c900020,0x232f0800019409d1])) (L (p [0x320302,0x46400c9bc0951000,0x8a0276400086009,0xc90001120276400c,0xc0999000204537,0x240005d809d90001,0x2702564000444099,0x90000e102764000b,0xfc09c90002047672,0x400030809d90000c,0x2023640004980959])) (L (p [0x28202,0x72400037c09d9000,0xab0274400023c09,0xd900008f02364000,0xaec09c90000ba025,0x640002a809d10002,0x950272400048009d,0x90002b9027240002,0xe009590404180262,0x4008860091900020,0x25372402983809c9])) (L (p [0x48020b,0xf440001782fd1040,0xc020bf040000191d,0xd100020201e28003,0x80792003e0208d,0x28000100235a0004,0x1105d64000900234,0xa04041105d241030,0x823420001330172,0x801a808149a00005,0x501728001054158a])) (L (p [0x2301,0xee40000015df9000,0x314f6400315007,0x62000c9d01e48003,0x940792400c030f5,0x481030900762040c,0x30f70801200c2f7,0x100061e0bf450030,0xc2f71040c030bf8,0x400308c07b100000,0x6577c400300c53d1])) Z Z Z) (N (L (p [0x221,0xf48d010140712003,0x4050274420282809,0x9104040502704008,0x81409d1002205025,0x4420280c0991001c,0x50274400801409d,0x1000a8d027440000,0xbc09d1000a0a0274,0x4002828099100020,0x50274400081409c1])) (L (p [0x20476,0xf240005dc09d9000,0xbd0276400c83809,0x5900021902724003,0x6409d1000003027,0x6400000c09990000,0x6f0274400caf4095,0x900320a025640008,0x6409590002190252,0x4003064095100681,0x90256400c80c0959])) (L (p [0x21102,0x5240030440951006,0x8110256400006409,0x5900013202764000,0xa7809c9002203025,0x6400d00c09990404,0x30262460100c099,0x10022030246420a8,0xc09890826030264,0x400c868095904320,0x2025240000440959])) (L (p [0x2024b,0x724000000fbd9000,0x12f7280008082f,0xc900000047764003,0x15005c20000063ef,0x450030380452000c,0x1f0170860f80834c,0x2000c0205f440008,0x18bdc2040c0e0130,0x810300834c2040c0,0x20530810300817c1])) (L (p [0x23301,0xe28000c8c076a000,0x2038072801324407,0x6a000203497a4013,0xc176900067005f,0xa40008dc07a90000,0x1847a400080d2de,0x900002501e680080,0xc3d5a00022401da,0x800080c3dca00200,0x30bde400080c2fe9])) Z Z Z) (N (L (p [0x4041102,0xd080158080bd2040,0x4050b70800101407,0x9200042a02f0ab01,0x142d52080a16054,0x481010142d420854,0x50b509001014071,0x2005e0201e480010,0x145d9204040501e0,0x82088140712080a1,0x601c4820a8140782])) (L (p [0xdc02,0x7640068380959000,0x20d0272400303409,0xd100004a02664000,0x8409d1001a03025,0x6400680c09190002,0x220272400308809d,0x100004d027640018,0x8809190000480272,0x400036c09d900027,0x7027240002140999])) (L (p [0x20253,0xf2400086809c9014,0x2010272400306809,0xd1000c1a02344103,0x809c100001a027,0x6400704409590000,0xb60276400084409c,0x9000c110274400d0,0x4409590404110252,0x4008ad8095900220,0xa025640008440959])) (L (p [0x20263,0xf24000006cdca000,0x2024972400091005,0xc20002023ae28000,0x94805c20002bc015,0x28000809c9c90002,0x220f0a000808148,0xa004c0205f240011,0x17c900047005f2,0x411b00816c90002d,0x8017240008086fc9])) (L (p [0x40c0e0b,0xb841030282ee1000,0x2411fc400008c3d,0xd1000c0e11fc4008,0x1847f100020611f,0x8400009053d1000c,0xe14f4400801853d,0x1000c0a14f440008,0x1853c100003701ee,0x400000211f900020,0x380d2800080c9f62])) Z Z Z))
def p10u2d5 := pageBank E 7 341 49 (N (N (L (p [0x404afc480000202,0x40f04000000056bf,0x20000000409c9000,0x11414077080008a0,0x303d840009b0181e,0xc2000200440f4900,0x1140407e0b03404,0x303c04004031081,0xe03a020980c0f010,0x26e07f080008,0x60303d8400002218,0x1f83a020280c0f01])) (L (p [0x1,0x540604c480002a2e,0x262400c15018130,0x20010980c0989008,0x4c0604888001c60,0x3026440001317013,0x220010980c098100,0x9858060488805426,0x302604000153581,0x312000099ac09910,0x49404c480000,0x2210270400000228,0x13a20010680c0909])) (L (p [0x693f480000003,0x49da400001013ef8,0x200000b5009c1000,0x5a004e08000027,0x402704002031d812,0x12015018ec090900,0x50c04c4800002,0x5002704000017c81,0x38200000005e1c90,0x4050ec480000,0x202a67040000000d,0x139200000006d7c9])) Z Z Z Z Z) (N (L (p [0xa8,0x140604c080000a6b,0x26440000021813a,0x200d0280c0911000,0xd804e880000a0,0x3026440320505012,0x220010c814094100,0x64d804a8800000,0x6c02544032050181,0x22200002a2809910,0x8143004c080000,0xb120264400001340,0x13820000099409c1])) (L (p [0xaa04e480002a0a,0x262400013050132,0x20000084c09c1000,0x14c0604c48000880,0x302644000004480f,0x320001a8b8089901,0x3004060484804002,0x30242400c240181,0x2220000300cf7910,0x801806048880040,0xc030260400c34018,0x11220100a80c0909])) (L (p [0x8,0x184a03c10000a803,0xbd84000250185f2,0x2010018782f51000,0x8900617b08004061,0xe0bf04000241180e,0x620001180c3d9100,0x8184603d0800000,0xae0f74400024018a,0x6a20100300c53510,0x8180629e080006,0x1301d8800003108,0x2ec2000018848f61])) Z Z Z Z Z) (N (L (p [0x8,0x144e04c080005e01,0x270400205050130,0x2000028280991000,0xac0a04e880040a1,0x6027040002a02813,0x8202b02858095100,0x285814048880040a,0x1602504054050b01,0x2820100280c09110,0xbc0604c880000,0xa2e0264400205018,0x13020050b00c0911])) (L (p [0x4ea04c480000241,0x270404001050111,0x200000004f7c9000,0x18a804e08000002,0x43df440200607010,0xa200000818f7c100,0x8181c046080040c,0xa02304000019481,0x29200000c4c09890,0x5fa04e080040,0xc340230400000002,0x27b20001a8280899])) (L (p [0x8,0x181c296080040c0a,0x14b04000018e80f1,0x40001300d2569000,0x5aa03d48000000,0x1acfa4000032782e,0xc20001300d2d6900,0x63ccc800020,0x2501c68000011280,0xf140000088c07a90,0x40629e480000,0xc034a64400006018,0xf322010030940712])) Z Z Z Z Z) (N (L (p [0x178,0x4040a4100040405,0x1be0400030010178,0x4030010142d42015,0x8080a038908080a1,0x601c080042a0280e,0x40000110c071200,0x7c0a04e080440a,0xa02444002110281,0x2820110280c09110,0x2d40a04e080005,0xe0a0264407a05050,0x130200002a2c0991])) (L (p [0x7d1e04648000001f,0x2724000015d0129,0x200000aa809c1000,0x24404e4800002b,0x802524002110c012,0x12000009cc09c100,0x51004c4800002,0x4f027040000000cf,0xf9200000a7009c10,0x33ee480000,0x36f0252400001af8,0x13120000091009c1])) (L (p [0x80,0x383c172880004a0a,0xbe44000011285f8,0x2001070782ec1000,0x8283c17608000020,0x686384000001288f,0x220000708c3dd100,0x404823b8800020,0x230f744020060708,0xce20000089047e10,0x4461ee080040,0xc0e11b8402006070,0xa4a20000089053c1])) Z Z Z Z Z) (N (L (p [0x8,0x82c03850000042a,0x1c280000015813b,0x20000085809c9000,0x5404e48000561,0x6025640001605012,0x3200000858094900,0xa82c04a480040a,0x302624000160181,0x2320000045817e10,0xa2df080000,0xa1616d8400030028,0xec40000010c17e1])) (L (p [0x8,0x1834046080003e11,0x25240000108a9e9,0x2001030440941000,0x43204a48000013,0x3027240001f01813,0x120002900c099100,0x3068060448800422,0x30242400c110181,0x2220110a80c09090,0x884c06048880003,0x21f0252400001088,0x129200000aac09c1])) (L (p [0x4cd5f480000010,0x1e7640000000a539,0x20000000479c9000,0x41c23748000020,0xe14b2400001050a5,0x920000303879d100,0x400c3ce880400c,0xe12948000010325,0x3820000081879c10,0x8181c256100040,0xc25052080000e128,0x5fa2000080942fd1])) Z Z Z Z Z) (N (L (p [0x62204c4800002c2,0x232400135610119,0x200000c980949000,0x62004c48000013,0x5027240000139013,0x8200d1880c090900,0x1b2ab4800002,0x9f0132400000000b,0x7d2000000585b690,0x6003b500000,0x300172800030010,0x5a9400015808071a])) (L (p [0x2a8,0x806228501340415,0x1c28000000124f9,0x20350100c910a000,0x1e0040385000002c,0x101324000e160809,0x9200000809f9c100,0x7ca404e0800003,0x2102704000019201,0x29200000be809c10,0x4a404e080000,0x2bc02524000060f8,0x13820060f86808c1])) (L (p [0x5dfc90,0x510efc480000,0x1a07240000000d,0xb9200000005e3c9])) Z Z Z Z Z) (N (L (p [0x4c0604c88000026f,0x2704000006f013a,0x2000000651759000,0x8657a04248000332,0x802544002060c812,0x820010c80c090900,0x306406048880642a,0x302424032130181,0x2220010c9bc09410,0x3783204a880000,0x66f0244400001450,0x119200000c9c0949])) (L (p [0x67dcc8018a802,0x1c0800006019f72,0x20240100c2f11000,0x1780617c880000c8,0xe01e44056020980e,0x2420209858070200,0x10a8260381000004,0x2105f0401a020182,0xe120010100c43020,0x11404038900082,0xa0310c0801a02019,0x1e120000126c0712])) Z Z Z Z Z Z) (N (L (p [0x30,0x3406048880000621,0x244401a15018121,0x200d0980c091101a,0x80c44048c8004062,0x2024240004d01812,0x3201501888090900,0xf004e4800006,0x4802424000014281,0x31200000af408c90,0x25004e880000,0x2030262400006018,0x13220000a80c0989])) (L (p [0x16e0be48000044f,0x5f0400000009f79,0x2000000051dc9000,0x40c7de08000a80,0x20bf04000012f05f,0x82000000911dd100,0x40c8ee0800000,0x113e56400001089f,0x2920002004417490,0x5b011a480000,0x2b701c2800202019,0x3e040260100c1709])) Z Z Z Z Z Z))
def p10u2d6 := pageBank E 6 78 46 (N (L (p [0xc00a160,0x2504000001513910,0xac0a0302446050b0,0xc09010a80a03024,0x4002180c0911000,0x320545c4400bd9b0,0x951000d80a02444,0x9b00941002ca,0x6c02504003600c09,0x110040a8a0220445,0x100c0f010093603,0x3c04022180c0f01])) (L (p [0x54066f0,0x2404000000c5b690,0x216f2400010,0x585b49000600201c,0x2800000c009c9000,0x601602524001580c,0x9190042c0302424,0x1500c09090000a,0x316d8400010145b,0xc10080a1616d0430,0x101407020bc020a,0x2204001801409c1])) (L (p [0x18a8030,0x2404000005513890,0x1344e442b098,0xc091184c2c03024,0x42a0980c0901004,0x62102404002280c,0x911054062102404,0x4d80c091115406,0x22024244d0a80c09,0x90d406480242400,0x3c00c0909004066f,0x2404006f00c0911])) (L (p [0x44a030,0xbe04011208c07210,0x446030f60400000,0x955d91004480314d,0x4000980c5b61000,0x20378424005b80c,0x1709008064f05c04,0x540100c2f010c004,0x1301c08020188417,0x1008062123c0400,0x100d27090000035,0x44a64010193c0901])) (L (p [0x400c0e1e14401030,0x3878c10401c250b9,0x4401070942ec1004,0x4a0a0ba04100708c,0x3c51000022511e04,0x10708c3cc100002,0x378e24000800c79,0x1900002031e62410,0x300c79110040c03,0x1e604101280c2f11])) Z Z Z)
def p10u2d7 := pageBank E 5 10 42 (L (p [0x8260316c,0x700980c09010004,0x316c240000105bc,0x8002c0416d200180,0xc0909080a0316c0,0x40028105bc0142c0,0x416d0300280c0901]))
def p10u2d8 := pageBank E 4 3 41 (L (p [0x4c060416c000030,0x20b6105018105b00]))
namespace Cp8u4d5
def R := chunk B p8u4d5 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d5 i n := chunkSafe noNext ok
theorem a0 : R 0 7 (p [0x900040,0x9000498290412611,0x40a4c26c0cc00110]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d5
namespace Cp8u4d4
def R := chunk B p8u4d4 p8u4d5 7 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe Cp8u4d5.safe ok
theorem a0 : Q 0 [0x2885f197,0x187023f120169241,0x73c32d30d32d04c0,0x2d24a210808f0cb1,0x2344805c11290c15,0x78cb9230490c3916,0x8748f48c125c05c6,0x1a9040c30c30c02c,0x30c145a480841202,0x6001c13016000000,0x3ccec02500022094,0x82a211941060041] := by decide +kernel
theorem a1 : Q 8 [0x24049,0x53831f005e43a104,0xae524925c84908d2,0x423e4249216a4810,0xf401930c4cf803f,0x54c142f90c27642c,0x141c0c40ae544435,0x32312da5924c0bba,0x3ba482cd34145d34,0xa531451519b4926c,0xee81bd24b019a692,0xe151d2232820820e,0xc1200442f8b9f0bb,0xe43a100b00042177,0xc61c61c91e00700b] := by decide +kernel
theorem a2 : Q 16 [0x24,0x929007d65ca92400,0x8904d28054a24492,0x4124834920d24234,0x860925cae524925c,0x8492423423e42492,0x16c485a860009639,0x638bb123800e09d8,0x5cb01a440101a090,0x690c9bc314e2822d,0x4502ca94212f219,0x89001e48a0b05982,0x8b940ae508884a49,0x524965c83152b6da,0x33680a966c02fb6] := by decide +kernel
theorem a3 : Q 24 [0x192,0xd0e1e7ce43009c58,0x1845c11290c2624e,0x12c1058458032870,0xf1770984b1586116,0x921f30bb4934bb4c,0x308bc01d22c34008,0xb44c04f3021d9b00,0xbed8401402784b8b,0xb84b058611600884,0x17803f1772c7986,0x9c34c30d0022d13,0x12e6043b16c03fb6] := by decide +kernel
theorem a4 : Q 32 [0x8300a6a9e49e2,0x58a2af1170900009,0xbc009bc20004,0x9c01689a04924001,0x7809a5da65a09825,0x24901270934134cb,0x4bb84ed1006a6093,0xb8b0e87013e25e01,0x606a60a138b23c4e,0x25e25a4813b84275,0x234934bbc4b49288,0x4209013163411e09] := by decide +kernel
theorem a5 : Q 40 [0x4801,0x99c01b802f0b9f2,0x10134924001b85da,0x5da61a09c0070000,0xa13385d809865c24,0x4c2400c254e017c,0xb18864209d02c06a,0x9e127dc316190384,0xc8b70f12f04c191c,0x2612d48206116176,0x904b05860003052,0xa70272c6023e1209] := by decide +kernel
theorem a6 : R 48 3 (p [0x1029309803f,0x1beb1825df21800,0xf049845803f2ef58,0xc161c26003800452,0xa7027007e1381609]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp8u4d4
namespace Cp8u4d3
def R := chunk B p8u4d3 p8u4d4 51 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem a0 : Q 0 [0x690000489b80,0xc209007000bec33,0x818cd863361b0d37,0xdd4580c160002800,0x620006e0386710,0x4630e30e26fc61c1,0xbff4f60169249240,0x2e01752492152428,0xa9015114561b0c7f,0xd86a82d561ab0354,0xf600150004031040,0x9b80e19c4087141,0xe2b3c864306ffd84,0x2c000092d82d188,0x188c20d2090a706d,0xa83b2aceca27ab0,0xb30b20b4924b4492,0x4844da4964900788,0x3d807080c901a4c,0x92580d16e82d2485,0x492052c414910d24,0x1b00e0d815809855,0x8241ec43e82d2492,0x4803c4756296292c,0x92d1202a3b122b64,0x26c803aa4b30b20b] := by decide +kernel
theorem a1 : Q 8 [0x12492,0x81249221c0901ba4,0x43892082b501ed65,0xb2e47cb0f94980c1,0x6924901ba5cc0925,0x46924847108d200,0x265b739cd8673659,0xcd59ce6136416104,0x16082080405eb2a4,0x4027590cd48602e3,0x2e30c52404050044,0x241a0b940aa5289,0x491c91c91c4df90f,0xaab00b492480bd2e,0x604234925046924a,0x8d148015143df6b,0x89b2e265ee7384e6,0x4aa0b0000009e02e,0xc00002880082a231,0x118a2c028a0bb5a4,0xbb2d591ab0aa4aac,0x34924a2492488712,0x49449401f4006937,0xa6e469b9190d37f,0x92582c1724803f81,0x774d241669a0a2e9,0xa0a8c14591c8d23e,0x46ac2a92d505aac3] := by decide +kernel
theorem a2 : Q 16 [0x28492080084,0x60802228401a053a,0xa5ae32e48e30e43e,0x92016924013c01f8,0x37008e00be00780,0x8f306e012800,0x1104a04d88465041,0x8010586c3d586a97,0xbea89fa803b20b00,0x1d00768000220,0xfe60dc0083003,0x480d95b86d960b91,0x86d868920305a412,0x48003f5110c00828,0x1098ac9151971870,0x7be420929248254a,0x495292a525480126,0xb752356b4c34a0e8,0x56016a94a9492412,0x4944924430920030,0xa6b96e7e58673b5,0xf2a0fc8ac160b080,0xa809458904234152,0x8554a41031ade48e,0x32e30e2b3fa1300b] := by decide +kernel
theorem a3 : Q 24 [0x910a2,0xbb09110d02b9412,0xc2c167de55e55e0,0x67f618ab90a4924e,0xa5ce8846924b08d2,0x49611a29029cca17,0xdc4fb713b19ce139,0x92ac324981774774,0x9059a69854749888,0xc514517685f691e4,0x6eaaad58552553de,0xc082e839d070385c,0xe070385145470a2,0x820820f0df63fea7,0xeac2a92d585505f9,0x20a24074070c0e0d,0xe113784471dbe457,0xc0cf8f7e8dfc3dc8,0x4000080bb03a0002,0x880516082a300a2c,0xcedc99fe6ac2a82,0xfab0354f7b6227dc,0x822a20e441c0ab9d,0xc0cfa9370381c0ab,0x866088cd5447b304,0x4784609cf2aa82f9,0xa69a69a8aaa3c882,0x82882883aaa0ae0,0xaa00004c33043a40,0x1100009f306e00,0x41801043656e1b40,0x78610dc0d184060b] := by decide +kernel
theorem a4 : Q 32 [0x1249b3,0xba06f492c0669a4b,0x8547488ca082083b,0x4383bea8aead8f5,0x44fd401d98528925,0x1738221c9041a0cb,0x11203fcc62f821f4,0x20c3090000261982,0x1d20000880007f98,0x370020c00821ba98,0x6ca1e1e186e068c2,0x32524904a9492a5,0x254a4a911447fe9f,0x69f68edd283a15c8,0x55295292482492c9,0x211a4124006b037a,0xe4fff907739bef95,0x7e4570c32482cd3,0x4901bf032e9a0a2e,0x9a0b6c14594f1ea7,0x539539d52b70dc21,0xb262140925170510,0x8d0aa9415214931f,0xfe55eede457f559e,0x4e42924972973a2,0x49611a4846964234,0x82c8c5cffce68ae7,0x3ed9cd59ce613661] := by decide +kernel
theorem a5 : Q 40 [0x9,0x64aee108d6c18e85,0x4234b239c48e1a68,0x1414c4c4bd0a73,0x2ba6055828461a95,0x9b05fedb64764274,0x16e9069249239ae4,0x248348348347341b,0x3ba41a399cc96076,0x8e69248468462279,0x242339ecd08c44d2,0x119cc2bd1cc21134,0xeefb618dd34d9761,0x1cd6492c8e7306c0,0x288989899f401cc,0xae9a0a3598ddb5db,0x6c1bd8f692496492,0x4434b2492c920034,0x29f00f3603cd80d,0x77ca6f90c9612e8b,0xa701dd20000c,0x531014c092098c82,0xc7631daee2763899,0x7baa00f132400c00,0xc001805300110060,0x861060061061060e,0x610609cc00c00208,0x3043020ec401811,0xc1d8300629803042,0x7e4844f399025f0a,0x8e9958ec08f84390,0xd9a65600e08e08f0,0x8cd5447b3c738aaa,0x4b34dd3231134d35,0x1554711daaa00f95,0x8288124b41108c18,0x264402a9123b33ef,0x76f2af1efd861321] := by decide +kernel
theorem a6 : Q 48 [0x12,0x4924824928924846,0x1240a6014d14faec,0xe62b3992ce676e73,0x61a2cf714140b860,0xa2a50aa94108c212,0x65de5de5de457f58,0x70270f6924968924,0x434b448869073e49,0x415bf3b576bb5df,0x2c3e5263345a4924,0x1ce9730249449242,0x38920025daece693,0x39aece7f339b0c7f,0xcf71411682281654,0xa1035f21989033e6,0xdfc18f9762b0e13,0x2282c1660a2e502b,0x9422212925c16f97,0x7827f033fa9bf157,0xf6000006bc05d80,0x5100028b25298,0xa2c02a20964b2675,0xdaa4b5417d561aa7,0xb0000033e6760128,0x1104a0415108ca,0x83002085f857eab,0xb56c7a82beac3649] := by decide +kernel
theorem a7 : Q 56 [0x4924841d,0x2760423492504692,0x4a08d1480053048a,0xe261389d8ce709cc,0xbdd526493619e913,0x74c80cd34d837a07,0xfe8082083b3a9cee,0xfcc37f368c0c3708,0xcd1720b025128014,0x2098660154890073,0x52f2ef04fe3dfac3,0x84c3da9007f80ef0,0x1ce03dc06b8202e0,0x7bc05d800005,0x1001054462231458,0x514915a4ba4d525,0xab0aa0b54f72480e,0xd30ced9019a69b06,0xf40efd01041a66ce,0xa73babb0c7cda2c3,0xd923345a4124800,0xef40ae4208108445,0xa9151770984b903,0x35869248249254a4,0xa94908c4092ed05b,0xaa5a3b74c342b87b] := by decide +kernel
theorem a8 : Q 64 [0x24b611740,0xae525b4c0a300a91,0x9b6c09eb83c33647,0x89c4b49249209249,0x2053c84692053410,0x4c7cd1ce6fb39c8,0xce62b3992c964b90,0x58841245322b2193,0x68241a5857827827,0xf2afd91c55c25249,0x281249069409210f,0x41221a0864d9eba6,0xd61d06bb41c8c269,0x34d92d210f4b9492,0x7249243211a4820,0x804f5cd1ce6a7e7,0x3919cd26735da479,0x2f0b944088d02220,0x486a2043420009a3,0x82bb054ffd91e09e,0x9e5584105820820,0x1083aca9103dd643,0x352184c09c097141,0x60202802c40241a0,0xb940ae5289415c09,0xc55c08f8abf64609] := by decide +kernel
theorem a9 : Q 72 [0x509241001,0x8c100445080340a,0xa5415c09c55c3dc8,0x7d05825249249248,0x4bd2483892127495,0x284026e026976997,0x949212f4b94a049,0x242311c11a492010,0x8d04314c2668e735,0xd9cfb673659cc271,0x32524849d2e52d12,0x484684623c924844,0x8219277b3984ce64,0x6e73659cd7692e4c,0x1621014c59225846,0x82dca087286bde09,0xe5deedfacb813848,0x3c020d06001,0x8400611f1040d882,0x619d4c667ae03cd9,0x4e18614d92e45847,0xf08be10f0407e07b,0xc0d700003089b4d8,0x61001845c41036,0x210c4c33a98cd61c,0x79b29c8c925364b] := by decide +kernel
theorem a10 : Q 80 [0x49249214f00,0xba92490a92145480,0xa88a2a2e963febb5,0x495496a9ed561c10,0x4104120147008b64,0x984fc021d0a4d53c,0x13c18e682e129048,0x147417290010c10,0x85340229a9204e58,0xc4207be12924a413,0xf40ae54801020991,0x2a4449927897a13,0x4171169248249069,0x241a490690890495,0xed0ad05ba7da91a1,0x5c55a41a49248341,0x24924188e249209b,0x886826d04433472,0x1d8d06fb41dace62,0xb249492492092484,0x6a941849240a7120,0x534333fdece62b39,0xbece76b39d2c9262,0x8285108d448342a4,0x18016100806bde09,0xe5de55fb238138ab] := by decide +kernel
theorem a11 : Q 88 [0x1a4b53600b7800,0x3c200208209c8db1,0x3c709ac394d76536,0x586c9b5261248016,0xf4120d2010010853,0x4114d481760260c5,0xc32e12924906a249,0x241a4830924826c2,0x41368241aed0668e,0x833ff41b73f22b09,0x84c202a025162410,0x8d054a155290425e,0xe04e04e2ee76fd65,0x82600600a082402c,0xe0116c930af8043a,0x24d53c26f837cd86,0x1292510167028e04,0xbc053a02f001f044,0xa0afc13f824f055c,0x1027029f2482af81,0x774d241669a0a2e9,0xa0a8c145258ad23c,0x26aaad591aa4aa4b] := by decide +kernel
theorem a12 : Q 96 [0x49249049069248,0x4692e504b94a257b,0x42b54b4fb56b42b8,0x4ae524925c849242,0x3423e4249216c485,0xa8611aece7631183,0xb88d87c8ac2fc01c,0x7401da00008,0x80018798370020c0,0xd2037530da4c925,0x86d16895b80c9482,0x490030ea2e40082c,0x1098acb1502702fe,0x1321041697292492,0xd24834920d21120,0x9057b57b4bb47fe9,0xadd0ae04c000001e,0x82941802fe000f08,0x820820db13c713,0x73d729fcca680e1b,0x86d49a49017f02de,0x85dd097a037001e9,0x242ee97296892423,0x42311e4234921120,0x8629aed76735d9cd,0x15ce6c33984f5007] := by decide +kernel
theorem a13 : R 104 4 (p [0x240480df05fe0cb,0xc167c09e003c0110,0x832f063e0bbc0a7c,0x8e003c002280df0,0x5be0c7c147c07e00,0x3d2494831eb2e549,0x200448269402a512,0x65deb1e087158709]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13)))))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 108 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x97e4,0x47c88f911f253e4e,0x7c84788f911f27ee,0xa9cc46231188ca62,0x31188ca66fe53299,0xbf88ed719f6b91ce,0xd873b8c79d8ac160,0xb168b4000001c065,0x968a404383981183,0x98118b45118e4064,0x80b32d0a8028b2d,0x1c8a2cb4732d151c,0x6d7ab91e2c3c573d,0xd64fef911f223e41,0xfc47c9bbe369cce6,0xee23e447c9fbe27,0x31188c4623299cc4,0x6232994ca62365c6,0x7b2e473b61ced73e,0x7693d582c0090e39,0x6f82a3150e80,0x6708300034454521,0x50a9cc17c08c08e0,0x8cd5447b300d362a,0xa82b8d4d36221135,0x155461105daf56cb,0x2db0cb7096c941a0,0xd068341a0c13c87c,0x9bbabca0d0683418,0x8d06aa0d06831188,0xd50473988c465311,0x94cdfc472391c8e4,0x73b9179dc33b2582,0xc160301a03bb680c,0xfc36ee0c3603037,0x1da0344061b01a3,0x2a32dcf5540bd144,0x376a28b0d86c361b,0xe45cc703319ecc6,0xb0180f26eda030d,0xbb830d80f0604e03,0xb406880c36035590,0x1f465b9a32a2886e,0xd4518631d73d73e1,0x84c70331c26305d3,0x4e4dde69e69017b5,0xdc1807d3cd3cd28d,0x2ab200e8ca8cb73e,0x7945145124564a4c,0x92598cf66384c60b] := by decide +kernel
theorem a1 : Q 8 [0xfd,0xf223e447c9bb88f9,0x3779436733988388,0xf93f711f329cc462,0x31188ca6731188ca,0x62394471deb8fdb7,0x79dfce76b9f3b49,0xd6e192243ce64c2a,0x3a23958ec0ff8439,0xd9a65600e2b1539,0x87be119aa88f6784,0x704669ba65550ef9,0xa9a69a8aaa388e47,0x230beeb7db2d8679,0x6e12d92432190c87,0x4f26ef490cddd5e4,0x86431190e921aa43,0x1188e921aa1ce731,0x188ca66fe232988f,0x86fb55b83cef373b,0x86764b861198cd01,0xdd75dc1ba33c1ba3,0x30df19a2337466e8,0xcd196e68cbaaa1ae,0x8a28a2ebb0357ff9,0xfcc33f36638198cf,0x663852492d124921,0x13692592416e200f,0x60186380c29c060f,0xe0de09e0303f7405,0xd248549249620a48,0x86920d8070cc04b8,0x8700ce02fc01b80,0x27f403d2492482dc,0x4b56296292c92d12,0x10a7b04f847b20ee,0xc857aa0bec80fb20,0xe391c8fd8118118,0xe408c00ed0a78230,0x5de4ddc0000144b4,0x52004f8101962215,0x5165a391459686,0xd4639151e54639c5,0x960b91e2c3c61549] := by decide +kernel
theorem a2 : Q 16 [0x27,0x7f223e46bc47c9bb,0x88f9943623e447c9,0xfb9cce634f29cc46,0x231188ca7888c465,0x311c4c46bb5daed7,0x73bf9ced873b49fc,0xcf7243ef9cc833f8,0x5474cac760cbc21c,0x86cd32b007047047,0x8466aa23d9e39c55,0x518f34dd3231134d,0x351554711daaa30f,0x9517f17716f5d96c,0x33cb6c32d9243219,0xc862cf4f26ef490,0xd5e486431190e921,0xaa431188e92194c4,0x6231194cdfc47131,0x5f57379b1575dcef,0x373b9179d92c53cf,0x6001500018062080,0x13701c1b8810e093,0xc10f81ff051e06ff,0xa04e003c000091d8,0x2d188188c20d2082,0xa306c26e23ec883b,0x227ea87bb203ec80,0x3ce6733f70470473,0x9c2305de4ddf4b00,0x7c9bbc920b34c1b8,0x3904df032e9918a,0x8a2e98372d145151,0xe5472dc1b0d897e0,0xdcb1df0f0e581ab0,0xe24893f223e447c8,0x8f929f273e447c47,0xc9fb88f954e62311,0x88c46531188c4653,0x37f11ca22e237dae,0x3bedf73b57f9dc63,0xcec570c303703724,0x98197401e0dc01c1,0xf87382387314473,0x9d2ce646702ce983,0x715145d306e5a28b,0x8362a38378372bee,0xb6ab97e6eb5cfc49] := by decide +kernel
theorem a3 : Q 24 [0x1068341a,0xc89d068377f39a0,0xc669b41a0d068339,0x90f9cd367341a0c8,0x6834da6c8725e834,0xda0e2642eb3ea1eb,0x5ebb5af7075af918,0x4d26ab2580121c72,0x41f05462a1d04,0xe106000688a8a42,0xa15398ff811811c1,0x19aa88f6601a6c55,0x51df1a9a6c44226a,0x2aa8c2248ac90996,0xc53cb7096c16001a,0x40001226e0030824,0x1c03cfb0cc7dc66,0x3ae331af19f16774,0xfc0602e00028001,0xc4000dc0706e20,0x8c1c7836f065e0f7,0xc0dff40dc007a492,0x490f3805d4924854,0x90a2a4054451473c,0x6fcf1c69d51df546,0x3d50d7540be73398,0x9df0470470661b1d,0x7c2305de4ddf08e7,0x32482cd306e00e4c,0xcba0e7e462a28ba,0x60dbaa3968a28a8f,0x2a396e0de0dcabb1,0x7fcdcb0355878923,0x8fc88f911f223e4a,0x7c88f911f27ee233,0x98dfaa731188c462,0x3299bfe2231194cd,0xfc465311d2d762ef,0x9b9dabfced873b15,0xa2cf703703724833,0xc0cba60dc01c1b78,0x7382381b144739c7,0x39cc9816743c7c1b,0x8a8a2e98372d145c,0x1b151c1bc1b96962,0xde2af2fcdd6c3c49] := by decide +kernel
theorem a4 : Q 32 [0x8a7d20d249,0x24735c848e68e683,0x2974834834834734,0x1c1f81da39a49239,0x9cca3d08c24908d0,0x8c44e2119cf66846,0x226844d2778ad43f,0x962efcb7df2ed649,0x32410d82090a1c23,0x9a4a2511cc4b6411,0x3000a227226c4566,0x65f104100a3510d9,0x2d909ff0af0b7ead,0xcaf5698fd20d2489,0xdd211a39ae744734,0x7339937a41a41a41,0xa39a0e0ff0cd1cd2,0x491cce64ce8e6124,0x84684622119cf668,0x461089e25f09a87f,0x2d77cbedf2d96492,0x924944924910e249,0x2892849e800d26c9,0x5d3648e9b227218b,0x3f209e41e02f2484,0x9f81774d241669a0,0xa2e9a0a8c14523f2,0x3765721f5439d504,0x75477d518f083083,0x8308308309b4d92,0x38418b506eff8e60,0xa600006113610600,0x188fc44d84181044,0xd8ccdfc20e62214c,0x866fe1070a78fbc6,0x6b3e03cd80f87139,0x1924a0d068341a0d,0x67341a6d068341a,0xd067323741a6d06,0x834190d069b5a74d,0x90e4bd069b5a741c,0x4dcfe23d43d6bf36,0xb5efb5af918ac564,0xb2584d84d80026c0,0x29e11361061060e6,0x1061361061078e61,0x36001995c44d8418,0x1044d841c1d889b0,0x2389bc45e3388f01,0x8ab80d56d1f23249] := by decide +kernel
theorem a5 : Q 40 [0x3,0xc708308308308316,0x94cbfc20c5a8377f,0xc7382300bdc002dc,0x214c1cc002085302,0x3024853c4dfc08e0,0x853119bf811ec762,0x1359f89aee271df1,0x365e24a0d065de83,0x41a0d06efe73418e,0xd068341a0d064341,0xa6d06834190ce69b,0x5a78990d069b5a74,0x1c4ce6a1ea1eb5eb,0xb5af5c75af8cf158,0xad2693168b400000,0x1c065968a4173839,0x8118398118b45118,0xe4064080b32d0a80,0x28b2d1c8a2cb4732,0xd151c4564aaf1f9e,0x35b75eac2082c104,0x1008b5d6548859eb,0x219a85bf0ade13bc,0x19f141bc04050058,0x804834172815ca51,0x2853f0a1e117c197,0x81ffe833800f4924,0x8b5d276042349250,0x46924a08d1480053,0x55e52f1326f898a,0xf9cc3dce60bea803,0x8000059f01760000,0x1440041511888c51,0x601452a728f65f26,0x754b1d50ef5415d5,0x2bf4a263f0846929,0xadd0a84711cc246,0x820901578005053,0x90a622b315388209,0x95028441a9512232,0x203e09e17fd0fa0b] := by decide +kernel
theorem a6 : Q 48 [0x241,0x248034f517200416,0x84c5658a85ef0d1,0xe157c1370427d249,0x4a9492a5254a4a9,0x2463e8a7d19fa1,0xc7424e825c007aa5,0x2a52490492512490,0x8c24800c001ae4bb,0xf93373994bf223fc,0x8479938038e4723f,0x604604639023003b,0x4cbe08c177937700,0x512d148064e04,0x65888540145968e,0x45165a1b518e4547,0x9518e7149924bc51,0x78c2a82c202a0251,0x624108d054a15529,0x4218fc28784bf06,0xde087fa10e003d18,0xfa41a41a41a41a11,0xa41a41889a11a5ca,0x49728468e6124921,0x1a11849211a11829,0xc42342302340a684,0x62b88f39d2ce6fb3,0x9daf125249281249,0x221c09187a443892,0x82b4c5ed2ff2772,0x27e46bf907f0180b,0xa492461e97302494,0x11a49211c4234800,0x8bdcbbce660e7326,0xf398839cc1dd9007] := by decide +kernel
theorem a7 : R 56 5 (p [0x4c33043a,0x4000110006bf306e,0x41801043622e1b,0x3172df2570d8fba2,0x18e0301700509241,0x108c1004450803,0x40aa5433f84bf08b,0xe0f7c147f42fc007,0xa48035f069e0c3c1,0xab82d7816e00001a,0xbccec02500022094,0x82a211941060041,0x347337d4c1d515fd,0x44ff50af6401c000,0x7401da00008800,0x34f98370020c00d2,0x3622e1b2ff2b724,0x70d8eba214e03017]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 61 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : Q 0 [0xdbf223e4,0x47c88f929f273e46,0xbc47c88f927f54e6,0x231188c46531188c,0x46532072994c81c4,0x632e2ee27e21f3b0,0xcf9d847cec0fc69c,0x1c5a2d000000701,0x965a29033e0e6046,0xe60462d14463901,0x90202ccb42a00a2c,0xb47228b2d1ccb454,0x71197137107c431f,0x10877581bfef911f,0x223e463c47c8ffe3,0x69cce630e23e447c,0x93fe2731188c4623,0x299cc46232994ca6,0x2317f17712f0ff9d,0x85fcec1fe7605e2d,0xe00e0030f1c8000b,0x3c1518a8740af841,0x8001a22a290a854e,0x62ae0460470466aa,0x23d98069b155453c,0x6a69b11089a8aaa3,0x88a389f89b89796,0xc2dcb60ee5b02741,0xa0d068341a0c49c8,0x7c8ffabca0d06834,0x188d06aa0d068311,0x88d511f3988c4653,0x1194c81c4622e21e,0x20e1ff3b0af9d837,0xcec07c3dc01c0603,0x28f76d0187786ddc,0x186c061ce03b4068,0x80c3603465465b9e,0xaa86fa2886ed4510,0xd70cf0c70bf0b70a,0xf3183398c05cc600,0xe0301e4ddb4061b7,0x7061b01e0c29c076,0x80d10186c06ab213,0xe8cb734654510dda,0x8a212e11e10e0fe0,0xee0de63067318079,0x8c01e9a726ef34f3,0x482fdaee0c15e9e6,0x9e6946955904f465,0x465b9f3ca28a2882,0x381f81b81781380f,0x98c05cc601e63007] := by decide +kernel
theorem a1 : R 8 4 (p [0x92,0x49689249089b492c,0x921d71007b00c79c,0x638e0318f167127,0x1877ba0be9242a4,0x9029620a4886920d,0x80706c0db819f02b,0xe077c07380a7f415,0xd24924875c475629,0x6292c92d1202a3b0,0xdf8d7b230ec8e7aa,0x2aec84fb209e391c,0x8fd8118118e408c0,0xed1c782305de47f,0xc0000144b45200df,0x8101962215005165,0xa391459686d46391,0x51e54639c45fc51c,0x45f10d7c425d5047]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d1
namespace Cp8u4d0
def R := chunk B p8u4d0 p8u4d1 12 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem a0 : R 0 1 (p [0x29a726ef34f3,0x482fdaee0c15e9e6,0x9e6946955904f465,0x465b9f3ca28a2882,0x381f81b81781380f,0x98c05cc601e63007]) = true := by decide +kernel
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
theorem a0 : Q 0 [0x69b69b4924926,0x741769b00221019,0x4d003303a0a0edb,0x69b6db6074141db6] := by decide +kernel
theorem a1 : Q 8 [0x10,0x604886930803926,0x900c008000308840,0x64124041800040a2,0x2181d05da6c00110] := by decide +kernel
theorem a2 : Q 16 [0x8029801200008,0x968702c149e25e57,0x79b87896084f1389,0x6924326d20b24920,0x52a5442cd32932c3,0x2d802b05b12e601e] := by decide +kernel
theorem a3 : Q 24 [0x89252043c9b6810f,0xa0a1b9a681bc0e07,0x6490c92892412481,0x1102904920924,0x8492490a42a5249,0x5212410490018201] := by decide +kernel
theorem a4 : Q 32 [0x8,0x249845260a022000,0xc49249440ec36cb6,0xc92c924b021b824c,0x224924b612749253,0x93adb680cd837b6] := by decide +kernel
theorem a5 : Q 40 [0x3,0x68b6db6c0cc2ed36,0x1a48308a4104c224,0x94506914934d2480,0x19b089249240a480] := by decide +kernel
theorem a6 : Q 48 [0xa005100,0x8860008000000041,0x240a4c2481480002,0x20004221a61b6046] := by decide +kernel
theorem a7 : Q 56 [0x40a4c2,0x40a0984802400134,0x80c0a4d240819b08,0x24040ba600490190,0x59a4830330bb4d86] := by decide +kernel
theorem a8 : R 64 2 0x2404090c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 66 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x69a0926c3,0xc01901db6c92421,0xb0cb0c3086f094,0x924834386588430c,0x133c25248420900b,0xcb0c3c4ce924210,0xb0c30cbe099e129,0x2492108058658618,0x5c25240a480b586,0x586188402cd25248,0x420161961860980b] := by decide +kernel
theorem a1 : Q 8 [0x48ec9b00fe81b,0xd0146646692e3405,0xf4c650e5041041da,0x49367740de92580c,0xb34c2a3a44650410,0x41da49367740de92,0x580cd34941174041,0x41db0924cfbddbc,0x1e2c3a1c4c06082,0xe99f7bb7801cd874,0x389d8105d0403f03,0x9d071b2e0401f038,0x1c88a28a2820828a,0x208200a8000ca201,0x882802810cd00003,0x410040a6004140a4] := by decide +kernel
theorem a2 : Q 16 [0x123b05a31c4,0x6236220d2082a306,0xd24134934d2e131d,0x309202249011403f,0x981d8e13110f720,0x39dd33b24076833d,0x1d1407e69a3a0c05,0xd776d06d303a4d81,0xc8ec036006c69000,0x483380360363080,0x3701743a1bda4901,0xda499d1037349849,0x24828901d3026803,0xe826045470988943] := by decide +kernel
theorem a3 : Q 24 [0x490,0x5124151936924980,0x46c340524a288281,0x24800004c1b80860,0x6000c020310018c,0xd8c0083002080080,0x845218aef169e00f,0x8b0c260304174cfb,0xddbc02e6c3a1c4c9,0x9d1067849249a647,0x988984c00006900,0x4750b409249b3b,0xa06f492c07693197,0xa8e911941041076] := by decide +kernel
theorem a4 : Q 32 [0x8f3,0x3b0094000ca0082a,0x211941060041d810,0x5d040ff0380dc1c6,0xcb8102fc0e072228,0xa28a0e051441060a,0x225108e682211822,0xc6a912404209013,0x4e0980b924074d,0xa48263209a013690,0x4d2080c020804f01,0x88c8108900004004,0x60b64369241419b,0x4d049641a0081064] := by decide +kernel
theorem a5 : Q 40 [0x20000004b269,0x60c80001000008a0,0x7e8003180ec503d8,0x3a0020000190d,0xa0000d20000901be,0xce308011e0206,0xe1164afb480e774c,0xec901da037e8e8a0,0xbf34d1dc082ebbb0,0xe004ce88064,0x14000802026,0x817a00046022a285,0xc07400019e605f8,0x94144412800af0,0xd04f143941060041] := by decide +kernel
theorem a6 : Q 48 [0x2492,0x4960421d249244bc,0xd2003fa05034820,0xa460a0a069c08438,0x208aec3503124082,0x4bdb020ee0a49235,0x2485495a9245204d,0x11812c1048209041,0x137a084ae26db490,0x49a08208302f6e21,0x2f007f0000000650,0xc06424905820b3,0x2220911008a88021,0x2e0044a0000007f9,0x81de0128001104a0,0xa8ca11941060041] := by decide +kernel
theorem a7 : Q 56 [0x48a0,0xb059828b940ae508,0x884a4941ca020a15,0x2cb940828c408207,0xf961b2c365802867,0xb608fd80df02282b,0x1a0e061a965ca041,0x46204102f0020060,0x8008402798108f05,0x177a000140062125,0x23011514100000,0x4f33b0094000882,0x5020a88465041801,0x76041741c0e08f0,0x71b2e070381c28a2,0x8a2a288381451041] := by decide +kernel
theorem a8 : Q 64 [0x19619621ec8,0x27c0b816f75864d8,0xab05b12e606fd059,0xa4160202523b2294,0xc910a0cc1654a119,0xdc2520338a2a1691,0x45412e29a8517031,0xaa94282ec58505f,0x922161b305972844,0x425202b82282b1a0,0xe062597281051881,0x413c00050018849,0x4008c04545052416,0xa8cca0202372925] := by decide +kernel
theorem a9 : Q 72 [0x10102,0x408600c86c86c,0xa25040c22c2ec121,0x9dc1618004000190,0x1866040270761030,0xbb048458258ac390,0x1db40f30f22c55de,0x2712e698c9f46f2e,0xc161e27047800034,0xba04940190,0x31f492a5209f4802,0x33412e9248549729,0x2208ce9485145445] := by decide +kernel
theorem a10 : Q 80 [0x1249,0x62181870c12c04d6,0x6d12092c4064dc3d,0x23c4b142789c4b91,0x6e1e25e9f7064725,0x7e12d2492c924435,0x925960a7403e180c,0x97684e9cd924a982,0x9c70c12c04d12896,0x92c60660a704104,0x96092cd0983c3049,0x496a410308b0bb0,0x482582c34924840c,0x2cc2ec12b859c217] := by decide +kernel
theorem a11 : Q 88 [0x196196c,0x1586ca9d82be030,0x820b14260843a14a,0x49084120262c6890,0xb4924a9092c0160,0x901316350824a982,0xbd298420909344b4,0x5de082f6074c15e0,0x84082c124d49824b,0x6104f6001840061,0x13601106148ce119,0x82c3693249633787,0x4294801082404c03,0xfa2402c603214810,0x170981380ee09321] := by decide +kernel
theorem a12 : Q 96 [0x24,0x94421048098b1a26,0x704a41002b09308b,0x4b10e05c5018149,0x4808100a2e820a2,0xc9248283a6824b06,0x200419240744b43,0x8178915278979160,0x44240e2ce24e12c1,0x9670b39201a1c4e0,0x9820bc4e8da09081,0x859849825a6170b3] := by decide +kernel
theorem a13 : Q 104 [0x2492510a9809884,0x58d13382524a24a0,0x8413382404c58f12,0x9289084122c60944,0xce0949059f048244,0x37ad182645b87897,0x8260c8e130962000,0x81486130271edc1,0x34f84a4a202b0130,0x4b5c352304c932d0,0xe2704c137fc4e08f] := by decide +kernel
theorem a14 : Q 112 [0x92146e026,0xa03d12b56094a21c,0x304b01319b486e09,0x492492c912925a2c,0x180290401880812,0x4008322490c9b482,0xc2104849a25a09f0,0x41692481495310a0,0x901344a097509a0b,0x904160b841014c02,0xa60088892582252,0x184c49c25820b08b] := by decide +kernel
theorem a15 : Q 120 [0x12,0x49059f0480980b70,0x4cd58000016f33b0,0x965001104a04160,0x94106004149206ce,0x269768269960949,0x24821fa8df4bb413,0x4cb04a4904836b86,0x5809a5da09825049,0xa4f1d34bb5d34e4,0xe3a6924b0bda5da6,0x5a09aede2524920d,0xae02697699682709] := by decide +kernel
theorem a16 : Q 128 [0x5051,0x12f71773b70266b,0x2c120e93681606f6,0xaecd65821307b78,0x9920924122ed24a6,0x120816f34990bb4d,0xa6d30abb4b2c2ec0,0xe776d800009a0004,0x176321b6d22c050,0x3b4d81db60749b,0x40b037b05766b2c1,0x983dbc48208a0e0,0x71a8115769028104,0x5041041051041041] := by decide +kernel
theorem a17 : Q 136 [0x2412443415ed0a,0xd0ad52d3ef12ad49,0x256a51248a76a400,0x8ed0c74906d40140,0x886910d241249649,0x4137a9bdd218e23,0x15d2fb24980d0148,0x17e2e10403302801,0x81045ef9249200a0,0x902fc01a41a08b3f,0x348104224205fc09,0xc5dc09e658260320,0x1010a665e09e5d8a,0x13cb4f0949048280,0x902b0bb0131dbccb] := by decide +kernel
theorem a18 : Q 144 [0xc9614298,0x20799010da1ca150,0x992412c15ed06bab,0x5a15a7de25249021,0x857b419e8569f689,0x2b5ca41ae924846,0x124900cf4921188c,0x211a40a628140080,0x802120808d045a4,0x904886a257b42b4a,0xdea96ad609168000,0xb41105a014c14ed0,0x441681036208086e,0x894485122e52902] := by decide +kernel
theorem a19 : Q 152 [0x164800d,0xf02b0fb16b84815a,0x4024824000864262,0x92e52492a7909248,0x46847c849242d890,0xb50db042cc8200da,0x22410db249209248,0x35d20924234908d2,0xa188125ca11a4b90,0x1be920ef4839d50f,0x9112485b1216a197,0x2925cac924846847,0xc849242d890b50c0,0x6f8400010212082] := by decide +kernel
theorem a20 : Q 160 [0x4a2490866f241002,0x24b6609e1071417a,0x1900b3096e15e09e,0x559a0bc7bd0a0900,0x52e2144a09a0ff44,0x805a49241fe96779,0x52a4929414924650,0x2a3287ba40820820,0xa5f4389c13041,0x789d1b0009a02971,0x6816d10022080922,0xbc427887ba20bc61,0x49088257b41de9f6,0x856ad6094904b057,0xb41cead68569f789] := by decide +kernel
theorem a21 : Q 168 [0x452a7027045e,0x1381609c30185a34,0xc22fb69819b4c0a9,0x66c90292c920f015,0x8098558841ecd05c,0x926cee92c027964b,0x19a4ba4b8546232,0xe92820820ec00180,0x5000ca204929,0xcdc54d04d087a25,0x130169249210f4b0,0x3ca49249020883a5,0x2a0b08a433700d4c,0x1098a0b049063789] := by decide +kernel
theorem a22 : Q 176 [0x4492904fd65ca92,0x4008904d28054a24,0x8a60a41378089040,0x8900985b2412080,0xc024d28054a01492,0x41657b425ead6856,0x9f789904914d53c1,0x3c24e282f1309496,0x49406d42b413423e,0x8950820b4902b905,0x97a581127408208,0x20e1508fe0410410,0x510414410418a021,0x490022410588c88b] := by decide +kernel
theorem a23 : Q 184 [0x49249097a402,0x4a9495290af8594d,0x2c9269855f4920c2,0x41907f8912492520,0x9249011010749a58,0xa4901da696d829f0,0x19a09fe98512788b,0x257d0104110f9b03,0xb29761529855d6db,0x407020eceed924b9,0x497281e6d428e924,0xb90724b9e45490b4,0x100da924a2504808,0x8269509145ca8a41,0x4f590a3a9059309b,0x8808904d28054a24] := by decide +kernel
theorem a24 : Q 192 [0x6914a9c09c,0x14f84e0582524925,0x9200f7d04d0a3a25,0x2bbc240890192d05,0x704de13210416026,0x94892905bd642310,0x2044133a0a124904,0x120b3c904e983b4c,0x22cf65224929059d,0x65ca9048011209a5,0xa944894cb98829,0x2004482004191240,0x2492e525ca4124b2] := by decide +kernel
theorem a25 : Q 200 [0x2512490,0x8402c32c30d1a782,0x4e1b480824822b15,0x960b0c134f061490,0x292410b5865861a0,0x5a84d24000295381,0x394384bc0b04c904,0x1248200e48088082,0x268082a40008a21f,0xc7dc16f953cd0e09,0x608003446f80b8,0x1382ae092090008a,0x54e0b3c261381609] := by decide +kernel
theorem a26 : Q 208 [0x18f9,0x9d804a00070c6502,0xa88465041801070,0x8a49302a615e09e1,0x871417a1c4e81492,0x6a9e6d7c2fe2c3a1,0x84c04482c8268a61,0x5e09e1773417a1c4,0xe9b69b0225e0aec5,0x618230e0807e2649,0x24930bfe127cbb05,0x879ede1381d05da6,0xc086b82bb358608b,0xb8200f895924a022,0xd6196186816a1149] := by decide +kernel
theorem a27 : Q 216 [0x303a0bb4d810,0xe705766b0c11c704,0x5f1292052156143,0xbb0481bf1433587,0x2482c10d9918241c,0xf009a38e20dfcd28,0x44a00b401b7006b,0xf4800298298c53c6,0x298131904c64000,0x110834f04fe2ee58,0xf10b8e9800419f84,0xaf177097885c2cc0,0x133b100000001979,0x3228643001000200,0x63c00874f4882ce4] := by decide +kernel
theorem a28 : Q 224 [0x24901da4131920c,0x241b49249b0f3e90,0x374c1df80cd069f4,0xc28bfc818cfe8082,0x83b403002083cf1,0x87055e2ef58c1292,0x524814b0a185d82,0x412c50cd61c920b0,0x4020920801345de4,0x1269402250001844,0x20efc14f8bb836f9,0x860980c824808333,0xf0a3e5d8a35f807,0xe1200040a22103be,0x2ee0ebc1cf358609] := by decide +kernel
theorem a29 : Q 232 [0x884,0x16f8bb83ff2c7986,0x992401483ef2410,0x7bc1da61207b4800,0x422107de0b3c5dcb,0x1e618252492007bc,0x74c74c0238b1c05c,0x5345249811209a50,0xa944896580af85d,0x82458c1ec561c101,0x824120228c3cc24d,0x28044a2298292482,0x4044801074101064] := by decide +kernel
theorem a30 : Q 240 [0x14059128f,0xb9db83af2136104a,0x481492085ac32c30,0xd02d4269200040b0,0x64a0ae04e1321341,0x6286002001441005,0x57027073e42682c,0x1301120b209a2985,0x7827871cd05e8712,0xa24920a21082404c,0xdba058252492490,0x40800b0480981af5,0x8a4c80882cdb2c2,0xbc13d09a0b84c1bf] := by decide +kernel
theorem a31 : Q 248 [0x340814c00,0x8281483000a40486,0x237c6d783ce0c209,0x49209002140b4cb4,0xc344ce090901254e,0xfbc20790e841292,0x8902070485da2532,0xf8240008410c9415,0xc09c2642682c50c0,0x486914a9c0bf83bf,0x21d082524124a288,0xf7d32d30d02d4309] := by decide +kernel
theorem a32 : Q 256 [0x104042090db0930,0x8bc4bf12114a9ce1,0xc20f903061048986,0x130d0e05e65824e2,0x5e61c92682c90060,0xc9782cb34904160b,0xc18608948613127,0x96082c22e4d0052,0x48200e4808808226,0x80832048091f7237,0xe0ffc87420943650,0x5702709908a0b07b] := by decide +kernel
theorem a33 : R 264 2 (p [0x29439438,0xbb99bcc304848012,0xa70d9e50e70f4209]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))) (A (A (A (s a25) (s a26)) (A (s a27) (s a28))) (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33)))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 266 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0xda2,0xd800001d0009c5a0,0x5b4410407124162b,0xc5978b0d1453e30a,0x49249007c4b52d16,0x292d1210a7b02ed6,0xcb0d964fea9af661,0x649492485492490d,0xa69244685316b0c,0xb0c300b00b10fa4a,0x41b4924802e25ab1,0x49639629689003c4,0x29ec0bb5b2cb6586,0xb05b30b24832604,0x19a03a14f6968b6b,0x1596692292c5058a,0xc3161000c20005a1,0x378400610418001c,0x37086c17ab6586c9,0x592c36c30450419,0xa4981d0a60e853da,0x5a2dac565fa48aab,0x14162b0c5840000b,0x748000e0a600c531,0x1041202ed63b65,0x8ed863b255058ee1] := by decide +kernel
theorem a1 : Q 8 [0x9215249,0x2c5029204d0c470d,0x5f0b6f08870e5709,0x7f49492c92584c9,0xb1084b7865891861,0x8058a4a492490488,0x6925a24241084b78,0x65842b8453842be2,0x5241249249294085,0x302d619601618611,0x4e21c4a4920124a2,0x492017810a60331c,0x32c30c02c229c438,0x94902924864914c6,0x85316b0cb0c308a7,0xb109a4a4925a24,0x124924848120e111,0xe1d8e160e135e120,0xf894924a04924800,0x13a00fa401751400,0x1d7df082c17ab6,0x5a15d860b453ccc9] := by decide +kernel
theorem a2 : Q 16 [0x61001826e,0x30805106002719,0xc23324660bc5960b,0x918cd86924902906,0xc14810cb0cd71230,0xb0c3109a4a49219,0xa4854924802f9248,0x31a26c4201619624,0x601618733260a2c1,0x46608b05930a2cb4,0x1165b85803349f45,0x66b2cd919a0b3586,0x6c29242a4924b1c9,0x2298d1362d619618,0x624601621f494924,0x9241896a21a492c9,0x2c52d1210a7b00ed,0x6036580d86ac8c07,0xb24a490a9249200,0x7e4914c6968b5865,0x88448c02c30fd241,0x1419a49810742983,0xa26f6968b6b1597e,0x922c8c5058ac3161] := by decide +kernel
theorem a3 : Q 24 [0x190047991848c,0x432032032076088c,0x81d8640ec1d1903b,0xc8561aac540ec16,0x4164164167652282,0x42acf65a7be66a07,0x8204009228a08102,0x68736bf32f00fc5,0x4c78209a28a080fc,0x5d4144554194507d,0xd411411750591750,0x59141d45345d4d54,0xd54164d575175175,0x1751751451751751,0x75175485567a490a,0x3d0410403011522f,0xefabd0902925816d,0x785ce42388e79520,0x8208040381c0e070,0x36634d0410410416,0x410416410a820aa0,0xc652492490625a92,0x496496296890853d,0x8076b01b2c06c356,0x4603859252496492,0xc9201b8d0062100b,0xcb0a7700b0c3149] := by decide +kernel
theorem a4 : Q 32 [0x9209a4833076,0x98401ccfbddbd0e8,0x4187259f120c9810,0x66c06707447032d1,0x5f62f6cd84584584,0x54b38a48228331b2,0x617602f83a238196,0x8afb17b7ec22c22c,0x229ec52649302ee0,0x33cd1d92c371980b,0xf34145d0517685f7,0x5bedaa0575615615,0x4900014200008002,0x8400018168003828,0x2e896a148011a69a,0x68018018543a2d00,0x3051cec0186c0000,0x986700608603f180,0x2200c10c0023cc,0x1b8e80d820c018a4,0x1741740001a10000,0x4f1442500c8028,0x40001816812c1419,0x44450a400bdf7df4,0xc00c00c0004d8c,0x430a8018b400c10,0x1a2a30038030d802,0x78001100600600ee,0x61dc03b041801059] := by decide +kernel
theorem a5 : Q 40 [0xe8073b0,0x3601d00cc06c0,0xa0e7104008461857,0x6e99f5f3a20a7461,0x4498149041a09a23,0x9f7939f813fa1061,0x84c855a9256a8124,0x9b49003356a56a8a,0xbb8930aebf1ed,0xe2097461c6100002,0x40dc16e900c46904,0x6583685f6c831d9,0xadeb0b30b2480001,0x5003498d02fc130a,0x8c40a71f73b7010f,0x2190fb082400d800,0x480e782d188d2892,0x8d2086837e029ed0,0xbed9edb207f86166,0x164992035e4b26c8,0xe98e66033e32c831,0xe331980cd333076c,0x82fc1d733b58ce35,0x5d22acc0c1041641,0x67339905bca0af47,0x54414e09f9412fa8,0x23c10e07f6756756,0x75640efaaa057559,0x54f606fd75d75d75] := by decide +kernel
theorem a6 : Q 48 [0x90a7020c,0x26c01840063a4122,0x306c337d8cde6e33,0x3daaab661019208a,0xcc6c98507606f83,0xa14f032d15f62f6f,0xd845558b08a7b149,0x4921524b24530524,0x8300cb43ec76c121,0x562107bf61828124,0xa2850508401c073e,0xf2af438f7ec30995,0xb9248ac97028e92e,0xdc766b26b191669,0x837007a83be6acc6,0x71aae915d45d45d7,0x6b359aea28a2a22a,0x3837910020200041,0x258814e47dcedc86,0x2de43a10480040d,0xa09b000c04111881,0x4e47dc4e7c06bc86,0x43a104800a000c28,0x19e4d0a71029c7dc,0xedc057c86426c209] := by decide +kernel
theorem a7 : Q 56 [0x92446882455,0x421c90d564d32a20,0xe455a920803911c,0xd028e68239cc0ff1,0xe8299123324922b0,0x20f85471311d248a,0xc07f9b31335d22b1,0x5c6ab958ac64e66a,0xa6ab958a9aa9aa9a,0x6e572b037cc924c0,0xb3a00e00f980f792,0xb348030dc8ce059,0xd306e2a28ba60dcb,0x451706c54706f06c,0x90a7020c0030,0x800c74824460d866,0xfb19a73c67035786,0xcc20324006015001,0xb0402a03de361e43,0x2187b361048a28a2,0xc146628a6c064c28,0xb01ce08b0a785803,0x361f576e6af9cd84,0xd84d6879a4a4910d,0x240a4b256e4920c6,0x8030485d78ed8558,0x841ecd84002a0068,0x63a68538820e3ee,0x76e1ee2ae43ec209] := by decide +kernel
theorem a8 : Q 64 [0x540006,0x5100c4140140866c,0x7dcadc55c097c3df,0xa90704802a025152,0x80a85210060ae2a,0xe130f721f5e63d60,0x68200814c0082,0x8149218fb89cf811,0xf963c90704a10008,0x2c12012718230981,0x3811784c84105826,0x4926b023f8147045,0xe4ba4d64d6322cda,0xc674d66b15c6ab95,0x8cc575175175dacd,0x45d45d45176bb54a,0x24a2e647dac84731,0x2153249041241048,0xc10020ccc890820,0x829912043e464000,0x1688c00e02e8a79,0x168018a25a290,0x21e1112c0658885,0x45a2d145968e4544,0x5447368a88a8c922,0xaa7321a2cd32a23b,0x10304d608a082456,0x340ae62e42e60982,0xe051414e891d91d] := by decide +kernel
theorem a9 : Q 72 [0x12c2200,0x77e0a8c541ec001d,0x71a80688a8a18069,0xb155439e150ac54d,0x5550e39a6c542a6a,0xaa9ec2a92cdab520,0xdfa4954e81436e83,0x5ea26924954c9a91,0x4d14d44d2aa92cd5,0x55d9a491489a68d5,0x50c3a54d3649240d,0x3e051dac4706e3b3,0x5920b36b19c1b803,0xd545f26355dac575,0x44bc575145dacd72,0x32d1751751511519,0x258e232067f0a8e5,0x6065f4818f91390d,0x9958ce8ac89c5744,0xcd555633c555259a,0x6ed62ba1baaa1878,0xa9a685fe50bba3a8,0x5bc2cfaa215fd42a,0xe14f0a3b3ab3ab3a,0xb213fd55d5509baa,0x7b44bebaebaebaa5,0x20b0452410490582,0x920995069b306c4,0xb4d3455c892d92d4,0x924b44924844da49,0x649049c401ec0384,0x6480d26492c068b,0x7417243608125240,0x97a9891044739058,0x209209951efb306c,0x447df455c891192d] := by decide +kernel
theorem a10 : Q 80 [0x9266e52283a,0x6a1c19c914af29c0,0x88ff4c8b7833822f,0x8431669917137b91,0x43dfcb7ff66e077d,0x74e4b14515d0dfa4,0xbe3b834e19f0b3e4,0x59a08a8834a28671,0x4115104545512382,0x33f4d154ae0d2282,0x23f1411510466688,0x9c1118a68a08a89b,0x88bc8bc8a88a8a24,0xb14515d15d151442,0xbe2a32488df921aa,0xc995914e603106e4,0x81240ae7084b8014,0xe89032f249243609,0xe705936a24c2fa1,0xe7c2075e48ae14d5,0x708a880383d47b12,0x53e4823788df9cc,0x822fc6889f4d2410,0x3faacd35cac01c21,0xc10f88f67a9f442e,0x23d9ea6083d565bc,0x190fdf74d3df7d0,0xd7cda863c28fa491,0x436091550870d566,0x932a200e4103a920,0x803511cd028e6842,0x5fb332014c891992,0x4921b0481ff921aa,0xc99591421c364daa,0x4814734212e00532,0x24660208a2a2287d,0xc1e45043de2822aa,0x86fdd41143ce09c,0xc50450455411d9a6,0x9a69aaaaa3144608,0x8c55455550e38a28,0xb28b28aaaa137155] := by decide +kernel
theorem a11 : Q 88 [0xb8177039d0,0x71a28381c0e12f8b,0x85c08a0820828b0d,0x168bf9aed125125a,0x3034921524b02924,0x4022a22961760901,0xd707b07bf5869242,0xa4921514924b1a29,0x63e63e60904b07bf,0x5b9fb020ba0e0703,0x84ae6cb81c0e070a,0x28a28381d1b8dad7,0xd76ab0d52550e3aa,0x9679229ec1148244,0x6fc9ac935c68bae9,0x32a2093d240a607a,0x114af002991205fe,0x48aa84390d9a4ca8,0x80392286c1208dd4,0x1006920508d084b8,0x15289259208e0b1,0x6a24920930a687df,0x84b922b85355c22,0xa23b01a8f6240bbc,0x924554e4d1749951,0x1d8a40608a4822e6,0x2e502b94212c5174,0x99d11d053a240b7c] := by decide +kernel
theorem a12 : Q 96 [0x209048309344dea1,0xe45e5decd82c384c,0x1378000b43a009be,0x28c03502d003005,0x100559021aac0aea,0x11168baa2a316cd7,0x50e78a2c028a0040,0x7ec60800b4c2020c,0x81c45c5dc59c5d38,0xa8570b3492485492,0x152c3e61163e6090,0x4b07b358692484ce,0xa42a49244022a20,0x84585d82422c12c4,0xcd61a4814814922,0x115108b0bb04825,0x8458819ac3492485,0x52592492c082286,0x2863e60904b14315,0xb2e9249039242674,0x90c25f4920502080,0x44af4381a2d17f35,0xdacc90ef92d40ec3] := by decide +kernel
theorem a13 : Q 104 [0x45066364,0x602083b4b7020a2,0x2d2c55dfac31442e,0x29ec53d8a4a490a9,0x2592052488045445,0x2c2ec12041e0f60f,0x7eb0d2492484ee01,0x752492152452290a,0x2a40544515174b45,0xbaed525565baa7b5,0x5860014006500188,0x51b297161f040f,0xf70f7eb95c13241,0x2490660ec200f4da,0x37977a379860b03f,0x259f120c98106020,0xed2dc08288b1b157,0x66b0c50fb8b1b152,0xce2920018400009b,0xc2009b184106c257,0xda59c371b5afaec,0x36c30f7b7fc36482,0x28331b2030107696,0xe0414458d8abbf58,0x62879c58d8a7b149] := by decide +kernel
theorem a14 : Q 112 [0x924924a4700b,0xa92490a924521454,0x80a88a2acbe96b2f,0x5daa4ab9b54f6ab0,0xe488eb247702ee91,0xd4649059a64600e4,0xc0cba2b15445174c,0x8c44514545151c47,0x2391000180194d13,0x710523ca1ca1c5dc,0xcdca18ac30480061,0x1826e26c0b4652,0x78805104c25f19c0,0xc66c319a2f15d88f,0xf363324004002831,0x545dc45c11bc45,0xc3d9ac3048000198,0x5030d14d007101,0x3bc81c45c5dc117c,0x45a81d8609145145,0x828cc514d82c82cc,0x2e1600f0a0ba6b0f,0xd459abb3444e6a2c,0xd6879a48000a0034,0x68a696c41194b8bb,0x87b821f87bf58609] := by decide +kernel
theorem a15 : Q 120 [0x8,0x1009b002d04810,0x143c920716717703,0x4f33790ae090a040,0x203201271810e430,0x981384c45820b04a,0x49249049c4756296,0x292c92d1202a3b12,0x2b6426c873d52598,0x5905a49249b74964,0x924b4490a1f02088,0x185985d859825845,0x8a85749249214388,0xeac52c52592c514b,0x44b0bb2ce96caed9,0x44baab36606ca15e,0x29208229018208a4,0x8209097166d02b98,0x89109628b32cc413,0x78a2829d1209fe42,0x6452436091590d82,0x6b848ac4435108d0,0xa847110c454293df,0x709ac1efaa4d6000,0x544a009fe028cb4,0x3a350350c8028968,0xa75e98d590c810d5,0x42ba8d46a2ea2ea3,0x5d45162239151151] := by decide +kernel
theorem a16 : Q 128 [0x12482c15,0x19a692486e585795,0x7957957eadbe1309,0x724828920a8c82cd,0x9615e2704f2afd91,0xc2612d2492492a52,0x8870c12c04d12b36,0xa46094924a049248,0x2180c54e9251214,0xfa8037c30d92db61,0x3b736493692d254a,0x4814525cae52443a,0x454e0da924814902,0x297415a4bb496db0,0x9f39be7864929242,0x9f492008a5d24921,0x52490a28a292c56a,0xb09aaab5495496a9,0x2c00301a2930cd01,0x47c81c45c5dc25c4,0x58ac304a492490a3,0xc02ea49242a48515,0x202a228a8ba5a2dd,0x76a92a92d53daac3] := by decide +kernel
theorem a17 : Q 136 [0x122d1,0x2194482d0e6de6de,0xcd8b2384c6dc9149,0xa294c91020a882dc,0x3c4bc13cba716471,0x6709720b34d2482c,0x8b36f36f36f2acd9,0x1c2612e4141d3493,0x4901074d16e1e25e,0x9ee18aa7784c25c,0x80ed3493615be9a0,0xabc19a6808a7e020,0xf0f864b25b6c269e,0xf9192492c962e070,0x28e05dc68a0e15b8,0x381c08a08a08a082,0x828c8c964b6d84d,0x1e1a24a24b92482a,0x326802c4e15e09e5,0x58b2384c25c920a0,0xe920abf699625e25,0xe09e558b238b384b] := by decide +kernel
theorem a18 : Q 144 [0x480c19e19,0xcd240d830679d9a2,0x6c662d73669a0305,0x8fa6ce82dd249499,0x24b74f6ec29248d4,0x92052c4135258a48,0x3609b8815809a55a,0x251ed43e82d24924,0x859e20b1d6296292,0xc92d12151c762456,0xc84d90c3aa4b308e,0xc1690068482e5241,0x72801149ea0ae130,0x27337157ec8c1314,0xca291441e8905b87,0x897827b362a9de13,0x38692490afc2a403,0x4a490450a9208a15,0x1142e4514964b6d8,0x4d5cdabc35495496,0x9249649221ac2bf4,0xb94964434b2c2b74,0x3e180e46032594c,0x274e6c925249241a,0x5cc0924944925114,0x9040a69364b4d84c,0x879b21f0ce723549] := by decide +kernel
theorem a19 : Q 152 [0x1240a49245349,0x5a9022f29015809a,0x25acdae1a24d25a4,0x92496045fe924921,0x7be069485ce84209,0x1341bf14160a069,0x4148c14140d22e0,0x45fe08aec3503010,0x50bbd204116fed85,0x58a4fa131436e2c,0x29248d4921524534,0x95a902688d202b01,0x34ab41af4ab44faa,0xb492485ee9002ef4,0x5349229a89245346,0x4a024563b098eec,0x71385526260b4924,0x85ce90045be92490,0xa925894c54514851,0x451491592935496a,0xc2a9ed505a481492,0x408a92c5241b0450,0xd815849a25a251ed,0x42682d2492d12492,0x11363316ba496490,0xb3c101d3b3b0ba49,0x2932496ea4bc360b] := by decide +kernel
theorem a20 : Q 160 [0x3a0000986,0x3f00c5c004410118,0x780938c1c10464f0,0x924929324973305a,0xcd162e073a0e05dc,0x68a0e070c7c1c2e0,0x4504504105d74105,0x105924929344968c,0x28a2c0000141000c,0x5f09908b382b8938,0x4b90314161660002,0x800180a188011808,0xa8a04382b8138ab8,0x4c87d0583d8000a0,0x151100000c91b05,0x702702715701ffe8,0x2c1ef6041741c0e1,0x87838d970381c0e1,0x4514507645104124,0x56484d505aa4ab0a,0xb1b4924860e93b02,0x11a4928234924900,0x559d2e26938992c,0xe70339a53d559a49,0x4492496586684209,0x1304b048137820b] := by decide +kernel
theorem a21 : Q 168 [0x2a20018642,0x1305702709721141,0x60f72482c170d244,0x7022a22088358578,0x27957957ec8e1303,0xae0000500002a200,0x2cc9415c2604e12,0xe43e82c50f604174,0x1c34707038d97038,0x1c0e145151445141,0x410491592135537,0xeac2a92a871d2492,0x19fa4ec0846924a0,0x8d249411a29000a6,0x915c4c2713b19ce,0x139a6bd524000510,0x503250984c263,0x6e42682c22c00080,0xa00046022a280cd,0xe0ae24e12e132134,0x1611600028300180,0x6481060832f84c,0x49c25c0838a0b143] := by decide +kernel
theorem a22 : Q 176 [0xcb0d961b,0x2c01433d20d5f618,0x7e0610490426282c,0x10f782282b1a0820,0xc3503922b2e62041,0x1456284fd4df8a48,0xa1e7161149924c0b,0xba0d5f2324b0dc66,0x991828ba64511451,0x7129ec48ac909aac,0x67558ceac2a92924,0x924a9492548392c0,0x560260909bf4c0f5,0x824a4925924910d,0x2c910d259240d203,0xc347d6c3692484ed,0x4dff2dff24900203,0x406600402183e48,0x10769038b389384b,0x8b3158ae16701024,0x9223811511041a7a,0xc2bc13c4bdc33647,0x984b92093412483,0x60468e20cfc142e7,0x1a1c4e098a0b81df] := by decide +kernel
theorem a23 : Q 184 [0x9249409,0x249249448042c62c,0x60262c6ac6935e09,0x4924a0492486ef02,0x1b7a4a0d9d25060e,0x35f02f7163849249,0x9d8ec698f453924,0xa49d49028e4906d2,0x43770720da481752,0x40bae805179f9249,0x21346c68c2892100,0x34f4021181820045,0x982b813963908a9,0xaf04a492436f4837,0x249411a29250469,0x20014c122b89d8e2,0x649ce139a6bf5252,0x4921b3a4ec084692,0x4924a08d2400048a,0xe264c4dd5e735ef9,0xcde6a9324835fc0b,0xba6920b34d05174d,0x5460a292c56b470,0x9aaab5646a92a92c,0x1ca020a1503922b2,0xe620411456284cd4,0xdf8a48a1f7161149] := by decide +kernel
theorem a24 : Q 192 [0x29008,0x88211ac846824a0,0xae04e58e13213514,0xe090020304020841,0xc3a808d5e2167a90,0xc2604e067c505a49,0xcdd2496c524b250,0x12056026032e0910,0x8a0b000142001125,0x4220115854520b2c,0x5415c09c0c7c2643,0xe82c1200000e1e02,0xec00002880082a23,0x1118a2c028a48ad6,0x9e935496ac2a82d5,0x3da4924924906924,0x9289283074842090,0x1304b59b48a704a4,0x92492494a9296051,0x1580982458d4291,0x4e09492483712492,0x8921bfa491810a98,0x98b182542914e09] := by decide +kernel
theorem a25 : Q 200 [0x1249241a423,0x8920d24944925114,0x9040a69362b4d84d,0x36eb721aace72354,0x90021403620108d6,0x5ca51282b8138ab8,0xab821ff646090450,0x56341041881c846b,0x2e620411456284fd,0x918aab1442e2aac5,0x24002802a30200a5,0x11b1415cf5c55c10,0x3c55fab6f0480b04,0x104367c9059481c2,0x6131b71162e8c120,0x202802c40241a0b9,0x40ae5289415c09c5,0x5c0ffc55fb2304a4,0x90a9240a58829221,0xa483601c1b02b013,0xab0483d887d0584,0x160a25952929c384,0xb81384b84b164609] := by decide +kernel
theorem a26 : Q 208 [0x24938625b,0x21a2cc3a711d8018,0x4d608209058c022,0xd92d138730c9c400,0x8740a2c8ec84a495,0x292439f008cd0e5d,0x2490a92452e4119d,0x290a88a28a4924a4,0xd525aa2475615417,0x9619621ec873e05c,0xb4dd619362ac364,0x377d863f01841058,0x249a130447e92492,0x443183692490292c,0x521b148104106d26,0xd49aa4bb5176c3a8,0x2c016002800a5128,0x138db8db8237909b,0x2304808520042806,0x20120d654a51290c,0x6dc09c6dc117a7be,0x460914542d228a87,0x2e29a8504506022a,0x11a155310b8d91fa,0xdb34266b6cd1139b,0x9a48080a0031448,0x211ac8469282b813,0x838f8ab8abf64609] := by decide +kernel
theorem a27 : Q 216 [0x92490,0xd2e604846924238,0x84692504692002c6,0xf673099cd7673853,0x9cd9769292492492,0x43bf48049f809a25,0x4d2ed6ac1292490,0xefd2e60423492504,0x69249200209dece6,0xe4f39927383f9cf5,0x6c929248d49249d4,0x9205d492580ac120,0x26096049e21f4169,0x24920d211c092494,0x49251149040a6936,0x2b4d84d379b21f0c,0xe72354982282c014,0x12410482c7014e02,0x981414e42988ac93,0xcbc4069b3222222,0xa11069b22322b10,0x59040043b75910d2,0x8a70e12e04e12e66,0xc553b82404b04020,0x431920b683a784c4,0x9c25ca18a89f03af] := by decide +kernel
theorem a28 : Q 224 [0x24925,0x249243df81283d7,0x490f1e21df849a74,0xd384c26bb5d84c26,0xcb65924ae525ca59,0x2a52490f7f44b729,0x2cb918a6cb0984c4,0x6bb1184c46be7249,0x9241210218084c0,0x9c5dc09c4e783ab0,0x4a49243d74b98124,0x924847108d200211,0xf4d78e735d9cfa67,0x384f9cdacecf4d24,0x9243cf4908d24430,0x4517b4cb4134134b,0xb5db1494924b4488,0x6925a25886921e3e,0x4100de1e0309d2cb,0x984e95d924e4924,0xb6996d812410983a,0xb14260ad7c16ebe2,0x524b943cf490f1c1,0xc924088d24088d24,0xa11804277b39aec,0xe6cb3984ce7db249] := by decide +kernel
theorem a29 : Q 232 [0x4924924921f,0x7a48870049f809a0,0x9a09a5da65825249,0x2d1221a21ac938bd,0x25a06d21efe4100d,0xe2e036580d261309,0xd2bbc49492492495,0x21049f849a09a5da,0x49a6582524924924,0xa00d249241049f84,0x9a5da09a5da65825,0x249201a5cc0908d2,0x4847108d248211a4,0x423c578e73e99c,0xd76738439cdacf6f,0x4d249254a492487c,0xe9211c09053fa5da,0x9a09a4e7a658252,0x4924879e92423490,0x8e017b4bb4134135,0xdb4cb04a49250249,0x24924900134e134e,0x976826939e9d8e09] := by decide +kernel
theorem a30 : Q 240 [0x28a8104504120,0x783102846814438b,0xa6defd659a13342,0x66aecded8a4ec2e9,0xa646ac0903d2da61,0x76c8ec08ac1203fb,0xab04906b69249244,0x31836a94b9490292,0xc521b148104106d1,0x5da13549b6876c3a,0x82c202a025162410,0x8d054a155290425e,0xe04e04e2ee76fd65,0x8252496492484487,0xff840c12026090db,0x8b17569249243ff,0x11d58a58e2964b14,0x968901762456c84d,0x91fbaa4b2bdf6756,0x92152952152490a8,0x117b0ab1eb0bb048,0xadfacb4924936973,0x242349289248471,0x240041bbd9cd7673,0x99cd39e736580c9] := by decide +kernel
theorem a31 : Q 248 [0x1141609208228,0x2913d2904063b26d,0x5e27109cd27267d2,0x49248449049111e0,0x240ac04c107c122b,0x7b5600405400809a,0x40f88628211a0508,0xd2425ee2ee04e04e,0x76fd65824000022b,0xcc44f8088e003a4a,0x21fc3486e31118,0x20c12c94109def55,0xd84c27af6f565b24,0xc5dc4649085f8121,0x3e9b5841f9aaed77,0xe70e73514e70e78,0xe735937a40788b7d,0x76b15d47ee28ba6d,0x66a28bb5175daed7,0x4536548a925110e6,0xdb022b04260b2c50,0x982bb07b78992092,0x4110292824d2620b,0xe276ac1272d7e490,0x19a6924101989c2b,0xc13dab049cb5fd5b] := by decide +kernel
theorem a32 : Q 256 [0x145150b48a,0x29a85345c44f0621,0x572854438b0a6b2f,0xd099a1334266aecd,0x5f39a4a49241246a,0x4447052041205602,0x60261763b66b2c20,0x2a02500c48211a05,0x8d2425ee2ee04e0,0x4e76fd6582524924,0xda5cc0908d24a08d,0x24908e248008377b,0x39aece61339bcdce,0x6cb0192021520087,0xe0c48211a0510d00,0x25ee76e04e04e2ef,0xd658245150208a28,0x2090dc188142340a,0x21c58536f7eb2cd0,0x99a1335766f6c524,0x44820904235108d0,0x18282b8138bb8139,0xdb05960900200041,0x45749050203ff1,0x2117e13085f09dab] := by decide +kernel
theorem a33 : Q 264 [0xc000180000c0003,0xd22049742f605605,0x62962d7090baf003,0x600c200181806,0x2000a78400383310,0x5b7bb491f1315db6,0xb24901aebc048248,0x10a940289a784878,0x2b84c7d8b6b04a49,0x28900d24a94900d2,0x811fd2bda15a15a,0xa5a7da240ad00d20,0x1a4928924a049200,0x4603237a19a82dbd,0xda477898aed7d924,0x80c56a9492490492,0x4114908e9237a42d,0x49040a628aef6731,0x59cc56738d9cdf64,0x9303703724981670,0x6e00e00f9846781b,0x85381b14a72dd2c0,0xdc845fc0905f06e4,0xf4145c1b96e9836,0x2a228b8378360214,0xa08540115c189049,0xb40a21a404233c09,0xc09c09c5db2d9609] := by decide +kernel
theorem a34 : Q 272 [0xb9e49deb95ca492,0x5caa795e384846b9,0x4235ce273ae5248e,0x68e7cd2c24972b91,0x6c5cae45a85baa64,0xdf26bf223e447c88,0xf9267931f9119cc4,0x6732539ce9689724,0xf9cc46231188ca64,0x8f24388c465323b9,0xcca64bf49241244b,0x74908d244302857b,0x56b42b42b51b4fb1,0x490104100820420f,0x7f16b02b11b0fb04,0x902b492492892257,0xa4152008d20a008a,0x80577b158ad58daa,0xfb4494456b94a948,0x96e9209248149025,0x7a48211829822bbd,0x9cc94e73b59cc567,0x37d9248010430482,0x2317b049f02b0fb,0x16b84815a4952925,0x4849249009241242,0xd02d42315a17c562,0x3a588df623b5fec9] := by decide +kernel
theorem a35 : Q 280 [0x9fe120,0x887232400ac0ac,0x52c3ec5ae1205692,0x412a524952924a90,0x257b42b42b54b4f,0xb56b04a11a4235ca,0x49211ae446bc7090,0x8f95ca491cd1cc46,0x1211a11a11a11a11,0x88c44d08d2423423,0x5388468460a6814,0xf6292512a5249049,0x25c84900180035c9,0x3bf91588c57cbef9,0xb5924a4920924896,0xe12484692118012b,0xda26fa15a15a7dab,0x58255292a572813f,0xd249449143d22838,0x900180035cdef92,0x6b8ac57cbef9b592,0x48009fe80402c120,0x8269c131c0ac3ec5,0xae12057204a02821,0x806024164d3e273e,0x15e7d8b6b8e384f7] := by decide +kernel
theorem a36 : Q 288 [0x2490a924814b10,0x524434906c634a6e,0x8568269568947b50,0x9a0b492492297c77,0x958a58a4b24b4480,0xa8e2517d8915b213,0x64a4ea92cc3882f6,0x4119838660e0714,0x7cdc70381c0e1451,0x4507238945c1c082,0x48ac909aa0b54956,0x36ac29248254a491,0xd244300257b54b4,0x2b42b4fb56b04aa5,0x249241254a490492,0x4230920030295cde,0xf9a59cc57cbef9b5,0x80c9492422450f49,0x221a48860257b4fb,0x42b42b54b56b04a4,0x9209245074910d24,0x4302857b56b42b42,0xb54b4fb149492e62,0x54a49241049cbe85,0x6856a969f6988e09] := by decide +kernel
theorem a37 : Q 296 [0x820804168857,0xf920906826588c13,0xc577c4820b908005,0x40000803104009b8,0xe0dc40adf057027,0x1570987bf4162100,0xcc0123a024f88c4,0xc461063a4105460,0xc762456c84d92b3a,0xa4b20bc614928924,0x92596c501580982a,0xf824122104169249,0x2a7907249240a48a,0xae9014a8e9020db5,0x3e526492f945d24b,0xa0b49249245579b9,0x492492d8a7e96290,0x4d153d12a1c0b496,0x54acb949604a8f81,0xc2a776c53f041770,0x20820a208a133416,0x2922c6c5852492d1,0x249289b19a496491,0x4bc0251fd8070d24,0xd29324974a2c660b] := by decide +kernel
theorem a38 : Q 304 [0x49248b4e,0x2248469221c42abd,0xab5a15a15a8da7d8,0xa4c920334c1b01c1,0x9c0669a699d80e2c,0xfe07696a6484e576,0xf924cb1b0d939691,0x6174d81db6045609,0x20bcc52418d835bc,0x4a497292433c33a5,0x24920524597480a8,0xa408208288ac9099,0x24a27b4617416964,0x815ce45a74a62cfe,0xdb4d0545979b6476,0x47021304b1e682c1,0x24184200a4005820,0x28460ae04e161e13,0x213416094924924e,0xb8c1b492c521b149,0x20524082083fb15e,0xa4bfda4f53deb0ea,0xb000001d0076800,0x22000aff306e004,0x1801a406ea61b499,0x24b0da2d14b780c9] := by decide +kernel
theorem a39 : Q 312 [0x125ca4b94b72,0x354a4637496896e,0x5242a16e29a87c90,0x988cbae232446bb7,0x2490924900647515,0x2100b04262b2c543,0xbc261321041682a,0x42410063f5118dc0,0x44317a086084c56,0x58a81385c784c841,0x584224003178582,0xb282b84c2dbc265,0x6c17982424845ca4,0x5820b682b88cf8,0x60f8e39082f30e34,0xa4313c5ca4a430fa,0xc847172213de430b,0xc904e9c120a0cc60,0xf11904459c104cc8,0x410532246642618,0x1e730bff0470470b,0xee5ef2f3e11825df,0x11975f08e173e171,0xe482cd0b7f8b6f19,0x931a58f88b44be2c,0x3c545174da95dcac,0xf0abe28a2ea54f29,0x3c576b8b5e90892a,0x52492443892c8568,0x56ad6856a369f789] := by decide +kernel
theorem a40 : Q 320 [0x49288e7172a,0x432fa0508e211888,0xc92096c124144824,0x145126544d609b50,0x28a2ad4488c96a48,0x2492497292e52512,0x15a15a303a15a7da,0xb582424018924019,0x5d44234b21066945,0x3fc313ca9ca9c7d8,0x2cc704a49248b4e1,0x248869221a512bda,0x2ffa15a15a7dab58,0x244c4000082193c0,0x82814452f521813,0x85f784e05a412490,0x1b61310a54,0xe269e17be58e3ec1,0x4478240000d26203,0x64700c7e3083482,0xa59f83155c54ea6,0x484cc3e5e72496d7,0x82c926031632442a,0x42193e482004191d,0x98178278bbe293a1] := by decide +kernel
theorem a41 : Q 328 [0x9240,0x66986603901833c3,0x3986748b34c1b80c,0x327e1983b3acef75,0x9df2a4c925ba8b19,0x929248254a490083,0xafd36d129169b0e9,0x9ae090000e800006,0x63f04009b80e0d,0xc0a54e04e36e1311,0x6acf058252492a52,0x49246a4637497292,0x2182680a1f4134db,0x44a45a5dbfa4800d,0x4803178a9002a128,0x40c15c55c261ee43,0xe82c04d2490a9249,0x620a4b1480383605,0x6026090483d887d0,0x580000003302ec0a,0x54e24e12e22e126a,0x5bc1200000003000,0x74006da052a7127,0xcbf098b3052de09] := by decide +kernel
theorem a42 : Q 336 [0x49,0x44924924331362a2,0x16b0cb00b49bf4c3,0x50e25240a4923438,0x22a4914906c11436,0x2d6196937e816986,0xa13494924b449248,0x44da49643348cfe0,0x80e9d9d85d76fead,0x960b4dfbac30d932,0x3067a69203067a6,0x89b1669a02099df4,0xd9d25d15ead960b4,0xdfbac37614921524,0x92466f04d4922920,0xd8268cc5ac32d26f,0xd02d30d43e929248,0xd0e9233f804ceea5,0x48cde92152290a2a,0x4294c4628a0bb5ea,0xd96ab0d5633ab0aa,0x4a49249049529251,0x24908c24800c0a57,0x37be5167315f2fbe,0x6d60324010000180,0x333c070ce052a70,0x2709709943341609] := by decide +kernel
theorem a43 : Q 344 [0x65a,0x65b6072966041db6,0xde0456084c1058a,0x4831b061c4829605,0x20c153bb1adf004,0x1476043785158a13,0x34162922c6c58452,0x6490660cd200c870,0x67019a69a680e357,0xe07696a6417787cb,0xc30ca9670d9208b,0x8186a481041aa9d8,0xd4f8020a3b021bc2,0x8ac509fa0b149163,0x62c2293849062d3e,0x1e7e34f8a687c6b7,0xc067100021abe167,0xe0f1e1a5c133fc1a,0xbc06082c1896f881,0xf8d1e699bf1a9f01,0x7f604174134fe071,0xa5c1c6cb81347e07,0x39114514507028a,0x208258f253901d76,0xab0d5633aa057549] := by decide +kernel
theorem a44 : Q 352 [0x6900004872f80,0x1c5c6101b7e02697,0x28f36bec73f39b9,0x7dcbce42f5d867ec,0x603f619b1c9901ce,0xe99d9203b4397e8e,0x8a70f9a68ee04175,0xdd9161977cbae427,0x5da3634414e89200,0x380133a201908,0x60f85cf8bb963808,0xf050ae1c600000a0,0x4010134d1e8001,0x1808a8a072784df8,0xbb818f871f8087f5,0x860901d00038bcc7,0xf80094144412807,0x7869bfc1bde5041,0x80104b8e4d7d5766,0xef373ea07fd586c9,0x200001b7e6760128,0x19401054423282,0xc00825bf267eabb,0x56c7a81df542bb3d,0x300000daf33b0094,0x8825001141060,0x4144ba25f55daa4,0xbd40dfaa15d95980,0xd9e25000363cc8c,0x6438c32c9afc3219,0x2232076cf4c6a,0x19075cc810d542ac,0xacc1063219059059] := by decide +kernel
theorem a45 : Q 360 [0x267620000000,0x77f932286434313c,0x5dc2d7cb1c06b82c,0x304801000200ede0,0x40ecfa44050f243,0xbbc30fc5dcb1e42b,0xa492496892484752,0x81c609ee17602ae2,0xc6019f90ae00001d,0xbe6760128001c319,0x4082a21194106004,0x130b93bf55dab63d,0x418fab0d92524924,0x8ece23ab1c56292d,0x8a4b4480a8edd35e,0x3b3d36427ead8d90,0x5fb20b0040000009,0x64d2c19086078bb8,0x75f96380b7058609,0x20000114d3e80,0x3180ec503abc2ff,0xc5dcb1c3a7c0579a,0xc30480003a002000,0x190da0874785ef8,0xbb963811f0560e09] := by decide +kernel
theorem a46 : Q 368 [0x92491f7d2e6049,0x28234524847108d2,0x22457135d9cc93,0x9d6ce6c9f6490001,0x4201208010fae82c,0x69a9c01315962a0a,0xe04e1c7e1321f416,0x94925003e7831f8,0x22b838b83cbc00b8,0x8080061f1e18de,0x113e1c3c53c7c073,0xa48148500a1e087e,0xe0e0f7e0f4e6803,0xe0304160c507c437,0xc6ff34f6f8f3f81b,0xe00028401a24a21e,0xbd007a758d3cf898,0xacb150570270ddf2,0x1f41697292479748,0xf1f0211a4846846a,0x8ca692504678748,0x14c029824571309c,0x4cdce7384e60b249] := by decide +kernel
theorem a47 : Q 376 [0x4908,0xb90000811304262b,0x2c54a9c09c2d7c26,0x42082c1210042002,0x1100e30a6b7104c5,0x658a82b813874f84,0xc84d058242112000,0x80080c16c86d2a7,0x134f0e8f2c721052,0xe090000340814c0,0x8281492a7134f0e,0x7f2c797de0000487,0xf71690c1f9c03e78,0xc20d20829abe0da1,0xa9917d34e77739bc,0x30c309ffc9512c90,0x3fb83f7832781ef8,0x397e1bba4a549247,0xef9690d4a91f1d25,0x925a2290151d816a,0x1fd5b2d561aaf3f5,0x6144949007e70647,0x76f07df036f801f] := by decide +kernel
theorem a48 : Q 384 [0x2a02,0x502a080a90350023,0x97e7ae7ae2c3e56f,0xd6af824005200006,0x605d8254e24fe70e,0x40e426c2090b0410,0x5801070f910d4861,0x3127097116282c12,0x11200060000e80,0xdb412a7127f102f,0x2190306104801010,0x2000408600c86c86,0xd102f0cbf1770970,0x34e0a15c12924924,0x431836a94a949034,0xa4b1486c52041041,0xb578f6befd57b3da,0xa2fb41dfa82c2102,0x816084c5658a8,0x2b813875f84c8410,0x58252490065703e7,0x80f077f037f802f] := by decide +kernel
theorem a49 : Q 392 [0x482100a02e41,0x245027098db88b9,0x9a0b04802235d01,0x424920023cbe0044,0xfac886a43098138,0xdb88b9982c1228a2,0x8a2a46bc14536248,0x5040a8f1f8022bbb,0xa33c682fd24d099,0xadb35166c269320b,0x410490198411cc8,0x8152230af04f2af4,0x3e82e130f6000020,0x7e02ec0000288008,0x2a30622314580514,0x915ad3d26a92d585,0x505aa7b82c000024,0x9014c19264402a91,0x8578279578f7e82e,0x1321492352492891,0x4c005245254a02b0,0x134ab47b50a27d05,0x80284821180108c0,0x20434401a82b9eb8,0xab87b812ff510e09] := by decide +kernel
theorem a50 : Q 400 [0x2a001b003,0xdf8200c603836810,0xe3ee76e2ae430f7e,0xc20949215249247b,0x705258a483609a33,0x16b0cb52340b4c35,0xfa4802841208040,0x46223801136b221a,0x82b81387b8ab90fa,0xb04802841006882,0xc03d3e00445641,0xb5057027218ab87b,0xf41609045c0c3524,0x82013553b1e7f00,0x41476043785158a1,0x3f4162aac53d8b08,0xa48000a000602862,0x46022a2810e0ae,0x4e2ae1321f4160f,0x6001500010062080,0x13701c1b40370570,0x271570987bf41621,0x4923524814b10524,0x434906c134360560,0x269568947b50fa0b] := by decide +kernel
theorem a51 : Q 408 [0x480c19e19c,0xd263014ebcd226c8,0x66cd34061fdf03b3,0xb0bacef65e2f0f0d,0xd818cc94924b4443,0x493ae9289b19a496,0x491fbc0282fd8660,0x3869677d2cb05c8e,0x9618cc9d8104660e,0x198381c82f370282,0x7c0e070a2a228a0e,0x441c1b04105a87f5,0x6cb5495496ab0d58,0x4035202515002a01,0x8ebf8138138bb80,0xf7f59609001a9000,0x1801f3c10004dc07,0x6e208df95384679,0xc8640e184129242,0xa492491f1c13504e,0x9221a483631a8df3,0x5287d32d48d02d30,0xd426920002800100,0xc400c603b141194b,0x8bb838f87b87bf58,0x6090000137363000,0x22041813230220,0x83002086e961b5da,0xaeb70d9ef56180c9] := by decide +kernel
theorem a52 : Q 416 [0x4,0xdcd8c00000880099,0x181104180104368b,0xdaed5cd86e07ab0,0xc06480001fb80bb0,0xa20020a8c188,0xa2c028aadf15ab7d,0x26a92d585505aa7b,0x4920847066703ef0,0x84f03b7803740458,0x2010c009fb590cd4,0x8613027097286282,0xc120005000006200,0x211e0386684a9c49,0xfce1c8650cd84129,0x249259241fa4968b,0x8454c24c1238628,0x62afbc000a4020dc,0x400380224a9c49f,0xc1d3ce1c819abef0,0x3af003003108745a,0x60a39d00002619,0x82180fc600008803,0x4300fff306e3a07,0x5e0830062905d05d] := by decide +kernel
theorem a53 : R 424 1 (p [0x684004,0x210942008760ae,0x4e130f721f41609]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (A (s a34) (s a35))) (A (A (s a36) (s a37)) (A (s a38) (s a39))))) (A (A (A (s a40) (A (s a41) (s a42))) (A (A (s a43) (s a44)) (A (s a45) (s a46)))) (A (A (s a47) (A (s a48) (s a49))) (A (A (s a50) (s a51)) (A (s a52) (s a53)))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 425 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x240b74964d3a92,0x40af06829d52cad5,0x2407ff532900bd90,0x13a43d007a55027e,0x904bae5023e5b984,0x7d043cb734bdf7df,0x4176bd5b2c172305,0x82da9ec36ffc2e32,0x552a9492492218d8,0xae552b954828aa55,0x2ca4902921da430e,0xd2041041b6d76eae,0xd9bbbadedf6b0eda,0xd9ac954aa5249248,0x863629554ae5520a,0x2a94953ca40a4876,0x90c3b48104106d8c,0xfdad4fb596eb91da,0xd4fb5ade6b59aa55,0x2a94924910c6c52a,0xa95caa41a5151aa5,0x1fd24a9e41490ed,0x21d8c3b481041641,0xb6d76eaedd582e0c,0xf6cb1ed6ff9ac949,0x2492a9d480ee0545,0x2492aa948d4991da,0x40d55234d5ca4422,0x6aa8a8cd34176b83,0xfb2cb7232db0cb60,0xb2dc25b25254a752,0x4aac520378d8aa59,0x51aa532932876902,0x922a9051d2a64769,0xc3b4ca641641641,0x4176b35b2cd6d4f,0x2dba9cd6d4f35c26,0xb240cf8817f102ba,0x2c813c08eae203f1,0xd80dc7602f0138ed,0x91db23b6476c8ed9,0x5551d801d964176b,0xd5b2da9ec305ba9d,0xbff0b8c91de3886f,0x601f0dca1b94360,0x171d86c01e3b9477,0x28ee5c65c551d801,0xe5c6594176bd5b2e,0x16482c970b61c2e1] := by decide +kernel
theorem a1 : Q 8 [0xa231447,0xe8ac5399a7314466,0x9cc54557e39a5339,0xcec54447b337139c,0xec54447b306f8a68,0xa68a6aa2da6aa2da,0x6bac535fa2835cd1,0x4d545d4d545d4d57,0xd2d9a69aa9aa9aa9,0xaa9aa9aa9aa9aa9a,0xa9aa9aaaa6335535,0x554c66aa53319aaa,0xa63355c4c6a9a524,0x92218d8a49254829,0x64d6ab954ae510e9,0xf18b762ef8d2033a,0x430ed2041041b6d7,0x6b2ed0582e476b0e,0xd84d64a5552b954a,0xe5520a2a954d2924,0x910c60da05ba4920,0x5258a43629020820,0xdbabb639f6eac172,0x3b5876c3a9292765,0x4926ab815aae92c9,0xaa5248d49015d206,0x807d2a9b9f4833d7,0x29c9f4dcc5a6b93e,0x5b9a469a69bfbb5f,0xed960b91fec17fb6,0x1b7fe171929954a4,0x53a914e8470cddc1,0xa49d952486630cd2,0x49205248a4306d20,0x4104144168c67f56,0xcb560ce8b0d18512,0x552a94aa7572a905,0x1cea4924a9e4619a,0x492a510c149013d3,0xa836306d52a90410,0x5d05db5bff6b99ed,0x8f782dedf6ca3ed6,0xffa2490c860c719d,0x24374664321b55c6,0x7490c063305f82bc,0x87490dd2181dc0de,0x47743601775d873,0xc20b733ead960b91,0xb53d873327119a23,0x3c1ba337467886da,0xae337466e8cc17e0,0xa7c5dc5dc51c407e,0xe86dd7546482c57a,0xb6582e46a361a8e1] := by decide +kernel
theorem a2 : Q 16 [0xc3a005463,0x323062006ca8c00c,0x3203207608801474,0xb036250c8ee1aac0,0xb20b3190c820c2f,0xb35b79cd619f2dc2,0x6b819ae13592197c,0x431f8861d16510bf,0x85df10b78ec2ce3b,0xaf855c76c8ed91d,0xb23b6476caa12754,0x76cb30beeb6ec70a,0x7851e1861841fe48,0x4ff1c4378309b86e,0x50dca1b79b8efc61,0xb0978ee51db21b97,0x1971555093cb8cb2,0xc2fbadcb3e170c30,0xc2dcbf0b26db423e,0x894ed2998ed08be2,0x8a8f126d51843ed2,0x9da5331da10756dc,0x49b7765b3583fd53,0x1eb0b57585aa63d6,0x16533194cc6aab89,0x8ca66354c6a98d53,0x1aa63041150a05f4,0x1351a8d46834d341,0x645341950bc9a0ca,0x5b4d06534d34d34,0xd34df4572b65faee,0x7f5c7ebbffd87617,0x381770cc1770cf6,0x170381a70cc101e1,0x983df03817710c17,0x710c5c0ef05dc1b0,0x5dc1b05d05d05d05,0xd46145f8f3365ccd,0xdce8bbfcdf4107ba,0x341a0822fbe8baaf,0x502cfa0b2bd1e9be,0x82c8be832a179f41,0x940a8fa0cbefbefb,0xefbefa0df15cad97,0x2b773cadc72b77fc,0xae1db63450703bc1,0x67220abb1ccef59c,0xe059c3b059c3b07,0x2ce1d82ce1d8268,0x2c9aa9aae1d82c82,0xc82c82c835c566b6,0x59ac1ce5b7439ae1] := by decide +kernel
theorem a3 : Q 24 [0xc4,0x6688cf06ee0c66e8,0xcc778b55c66e8cdd,0x19cc1c3af8bb8ca3,0x34510bfba1b75d51,0xc30cf7dd2f427878,0x6a381a8c99249302,0xec01f32482cd306e,0xe40bbe065d306e,0x4a28ba60dcb45170,0x6c54436a395f72c5,0x5e1e1cb03561c49c,0x6121e0c8688ce921,0xba332190daae33a4,0x860319cc1c39e43a,0x486e90d1c42dee86,0xde6eebaa3261863d,0x6dbcf0aad467b51c,0x20077c01930e810d,0xebc01cf003646a3,0xdd440d38002bec85,0x5e7a12f802a038e0,0x30dfc0dfa1b796e7,0x1101af01dcfdf60f,0x7d85f75bedc2ab86,0x16b79ee18421e480,0x180180001363010c,0x5a0060a200703600,0x6006c80088001dcc,0x3b8010600410dbec,0x375b0dd6dd75b0d9,0xecd75bb490030030,0x26c602185400c,0x14400e06c00c0003,0xb4110003b9877002,0xc00821b7b386dad,0xe1b6b7bad561b6b7,0x9adadf6ace06e492,0x6065d00783700703,0x4f2416401f323381,0x674c8c645174c1b9,0x68a28a88a8cafb96,0x2af5b55ca7b75d6f,0x1271ad80000150ec,0x1518110000a8019a,0x200c8ee1aac069b0,0x40d9aaa2a3888b4d,0x3617dccddbce5b55,0x96cf65b84b7096c9] := by decide +kernel
theorem a4 : Q 32 [0x32045f3230,0x44e310c80c80c81d,0x822320761903b074,0x640ec321586ab150,0x3b05905905905910,0xbbecd705f35887cb,0x76335b7fe08e08e3,0xee1ce1ce08e62739,0xdc0de2fbc7315111,0xecf62c932d11ece4,0x92630366cd8cb763,0x2d9042f159ae175c,0xacd72b0b731989a6,0xec614f630a66aa6a,0xbb194c70a78c26aa,0x6aa6aa2331c29ec7,0x1107ec7131cc6632,0x493181bc2ebb196e,0xc65b20bf3970e739,0x73139cee06f18ab9,0xa73823d8b24cb446,0xe2f90d71d70d7853,0x5e75c35ec616e633,0x134dd8c29ec614cd,0x759aebd8ca63853c,0x6b66bacd75ec4d57,0x63884f63898e49c3,0x8239216e081f1aae,0x262b8b7118ab8439,0x216e07ffd9898ebc,0x5b96c2dc2df2ec70,0xb6739dc2d9ce778e,0x7e96ce73bc5b39ce,0xe16ce73b85b85bf7,0xdc5b85bc5b2d87de,0x3afd2dfa5bca96cc,0x7152d98fd2dfa5bf,0x552d98e2b952d98f,0x2a5b3180180c0026,0x1dc0430000440d81,0x931a8b400e06f62e,0xf8e06c10c07e3003,0x2f304fe004180104,0x36fb0db79c370c2a,0xb0d9ecd70da48540,0xc5a0060a2007036,0x6006030009b180,0x8603be0004400633,0x630020c00821b0f7,0x86e3ae1b90bc2ab0,0xd9ef586d2400eca0,0x415aaf0355c01930,0x300d10001878684,0xde00a86e780c3cf0,0x366b93e5b9c0d872,0x780ee669b01a6fed,0xf7fbedc3c3fdc3fb,0x81c30847c90c8018,0x443b11c337707110,0xe801d940986700cc,0x110008cc1b801,0x60041461463af5b,0x6f3ab0a27b461449] := by decide +kernel
theorem a5 : Q 40 [0x106f19,0x38c7d118ba2a8c3c,0x60eaa22ff837ea2f,0x7d55177abaaaaaaa,0xaaaaaa8b9d555174,0xbf9aed66489fc967,0xb3dbbfd862df16b8,0xb3f36acb9cb62c71,0x5f96d515b96d52da,0x2c55e7b1538a7dd7,0x9b2d8a5cb6eb2dba,0xcb67b147d0cb73b2,0xdcecb73b2d8a1e77,0x1072de6cb627f84f,0x92cb65b2d96cb663,0x2d98cb65b2d98c4e,0xe7b2d98cb626f133,0x897cb67b00014200,0x80028400018168,0x38282e896a1480,0x11a69a6c7dc82fce,0x1c12bca1fadff003,0x30a8745a0060a3,0x9d8030d8000130ce,0xc10c07e3000044,0x18218022f98371d,0x1b0418031482e82,0xe86e10dbec36de71,0x3f0c374345bff69,0x20000011801c05d0,0x512d14802270,0x2032cb44a00a2cb4,0x7228a2901893e5a2,0xa36a8f127149924b,0xc5178c2a82ca6480,0x3420000047e288,0x237403200a100006,0x5a04b0506511142,0x9002f7df7d8fb905,0xf8ab824787b95b7f,0xc00c00c00c0004d8,0xc0430a8018b400c1,0x1a2a30038030d81,0x1f8001100600600e,0xe61dc03b04180105,0x90dbec375b0dc55c,0x3feab0d9ecd6dffb,0x4916800000070196,0x5a29023700011801,0x8a0064080b3110c8,0x28b2d1c8a28a406,0x2a22a388af124955,0xe27bc6b6eb7994c9] := by decide +kernel
theorem a6 : Q 48 [0x6,0x2334467837466ee0,0xc663bc5c2e337466,0x3a7746638fc5dc65,0x19ba1b45117fbaea,0x8d868b45fcd762b7,0xcda8e06a32401cf8,0x1bde1d0072f0d1c,0x7c0006c80367f751,0x3204f468f3502f7,0x1681c3cb7381bf46,0xff2dce06c0ddd51b,0x7fbec1efa8ba59ed,0x762a714f9ecf67b3,0xdbbfd86b32400c00,0xc00004dcd8c02d00,0x305100381b003003,0x640044004c3b8350,0x4180104374b0dfcc,0x3737f75e6c367b35,0xb0ed2400c00c00c0,0x26e6c600a80182,0x345460070360060,0x6ce000ed044000ee,0x61dc02ef04166004,0x10dd2c37f30dfcc5,0x2f9b0d9ecd72c7b4,0x9924906781974c1b,0x80392416401f3260,0x59d15c1b8a8a2e98,0x372d145c1b151969,0x72aecb79b94f6eb6,0x1e24e27b1afe3886,0xf063570dca1b1a7c,0xa1b1df8c363471dc,0xa3b64372e32e32e2,0xaaa2e79658dc6e0a,0xebb85b0c50f10785,0xb97e164c924833fc,0xa3a60dc766b2416,0x69837007263558ae,0xa28ba6465a28b911,0x51d5468ba5bad765,0xbcdbacf6eb61bac9,0x758cdc010270e800,0xcbe0a8c54221b5e,0x6000688a8d45a2,0x5351365021aac575,0x34d8a854d54d5517,0x4ba2baecb6b32dc2,0x7cb67b2db53cb6b3] := by decide +kernel
theorem a7 : Q 56 [0x1,0x24dcf4ea49548a43,0xe702a29c2ea9492a,0xb548d4955572a535,0x13654aa5591efa40,0xd552a9535535534d,0x59d2e65ebb2daccb,0x64b2d9ecb7032db5,0x3e48dd782385b8ac,0x83d7c6ab8b715c5b,0x88c1e7c21c2dc75c,0x9ecc5b8ebc5b96c2,0xd96c970b7cbcdc39,0xc39e39fa5b39cef1,0x6f964c2d96c970b7,0xb7e96fd2de2d96d,0x671d65b19bfbee2d,0xc2de562be96fd2df,0xaa96cc715ceb2d8f,0x1f16cb6480180c00,0x13730ee000001822,0xdef1a8b426c07e,0x381bd8bbe381b003,0x261afc106f04180,0x104374b0daec367b,0x16fe6c367b35b0ed,0x242a0062d0030510,0x381b00300301800,0x26e6c60039f00022,0x26c60193820c00,0x821bf986d161bf98,0xb5f361b3deac3b49,0x3b280e1782b85e,0x37bc00c034400,0x4346af00c5c5a224,0xe03b9c0d9b12796e,0x70361b9ea8efcd36,0x34d76ba2ddaebb1,0x67e6ddae8ba1c0dd,0xfec3fd9219003088,0x7623866ee0e221d0,0x3b2803398670000,0x2200260dc08820c,0x8288edd1a5fcd7,0x6acb9d13da2c3449,0x30030a8741473b,0x360060000076cc3,0x380000309b04401d,0x1b983700c3c1741,0x760cc00c10437430,0xdd0c37f3163e6c37,0x434651f6929b4d8e,0xbc66e8cc669b4da6,0xdc2e33198cc74e33,0x4d8e5d36ea6c669b,0x743634f19f8cbc60,0xeebb4381a2d17f35,0xd8aff36eff61acc9] := by decide +kernel
theorem a8 : Q 64 [0x1132994ed29da4,0x2756dc6d20f94e26,0x5389ab13c6265329,0xaa41789e253c4a78,0x94c962b5584dc0f9,0xb703aac925c0e4b0,0x309b07401821,0x80000184dcc33803,0x430000c26c11006,0x86081e07ff306e0,0xfdc0f9c174174174,0x17437030dacc36bb,0x1eb92d16a7800006,0x84001a8028419003,0x2289aa0150006009,0x60a0ca25a82a07be,0x85efb297177079f1,0x671adf2b6a780180,0x1800009b9b1802a0,0x62d003051003803,0xd80002200c00c09,0x87706a083002086e,0x961ba186d76ebcd8,0x6dade6b6a7dab300,0x1c065968a40,0x230030050032040,0x599685401451480c,0x5165a39968a8e22b,0xc492daaf13de30ba,0xc1653240002a1d00,0x81f05460002a0060,0x1a20021aacd42a2d,0x8c0d9aaa2a30aaa,0x40734d80d35174b9,0x23aecb64b2d9ecb6,0x7b2db0cb64800061,0xd0001ffcc8c64220,0x6ca8c00c3200044,0x640ec220060a3a58,0xcea043558c85591e,0xf820c64320b20b2b,0x3a59ad766b13796f,0x366b819ada9e6b24,0x7ef01465a1,0xd1a8000144b45219,0xc810d5401450cb2,0x3ef145888e6222a3,0xaa8c915bac265b25,0xd67b75c2eb05bac9] := by decide +kernel
theorem a9 : Q 72 [0x239a41ae447,0xb35ca11ae57223d9,0xae52492a52a6729b,0x4924a0492844f090,0x42d45324a62b5584,0xc479b11aac472324,0x9483483492490690,0x8e24834834234838,0xaa41a41a0d24a249,0x29aa48211349b15a,0x6f369b0990f36435,0x5f2e46eb59a41a41,0xa41a49241a423892,0xd20d20c47b34838,0xaa41a4906834a241,0xa49421fa48e62268,0x44d26c569b55a6d5,0x643cd90d57cb8339,0x24c924847fc2a3a6,0x56732486c88389c8,0x69b95873cac419a6,0xe99370466ab0d29c,0x11b6c56ab5596f36,0x5b5596e465b24b6a,0xb483483490692483,0x48470241a0f66906,0x90690690623d9a41,0xa41a49068e6a20e2,0x6925086e920844d2,0x6c569b25361321e6,0xc86abe5c8c92648a,0xc46423be151d32b3,0x98acd64366995883,0x8ac54d54d561cd53,0x4dd326e08cd561a5,0x334464b25ccbc265,0xb84f96d565b9196d,0x665b25b85c8dea91,0x9c8beaa24575489e,0xa911d521fabaaa43,0x755c2eaaaaaaaaaa,0x905d5555258ad561,0x355aaddcf2324925,0x92d24835ca4910bd,0x24604834834924a1,0xcd211a41a3988f66,0x9069250e6aa40089,0x8258ae0ee13e593c,0xbcdf2d57cb9196c9] := by decide +kernel
theorem a10 : Q 80 [0x2489fead,0x49227ba553a05277,0xa273a89a49255326,0xa4aa56264df45345,0x335557669255526b,0xad4d35229134d245,0x6484cb62772dc25b,0x5b32933dd45d45d,0x263a2e92fc96eca2,0xca2ca2caac92bd19,0x55b9ecd145145144,0x91592932496633d9,0x8e18582d20d06924,0x8348e7124920d289,0x20d20d20d20d06dd,0xf443423e5bbf1504,0xa74928e174904226,0x9362b4d84d364b21,0xe6c86abe5c8c9252,0xd20d20d20d08d20,0xe2a9069068349241,0xa423892492890692,0x508de920814d26db,0x69b6da6db643cd90,0xd567391924a41a41,0xa41a41a11ae62ab9,0x49248341a54c4924,0x1a41a51241a41a50,0x8ce972b916ae45a9,0x37c34d92d361321e,0x6c87c311bdbc9250,0x68341a0f9a493f4a,0xd06834190e9247c,0x1be941a0f94191fd,0x7cf247722f90bed,0x213f3c3e192c96db,0x992f36ee7919248,0x8e9e5abf4f34a249,0x7a4e623e69e69247,0xa34f223e446888f9,0xe5122ba36f2d6791,0x92c96db09ecf37b3,0xe1924c924906fc2a,0x3394dc921b34cac4,0x1aa48790d372b32b,0x10669ba64dc41abb,0x33559936688d5d9b,0xf5c96fd70996f365,0xbe196e465b24b64b] := by decide +kernel
theorem a11 : Q 88 [0x24,0x906b94aa11a46174,0x918120ce7b348347,0x3473492873484690,0x68468470e6aa39a3,0x9a39a39c39aa50f4,0x73480113048ae0ee,0x1383b92f979be5c3,0xcb75396c930788cc,0xe233997fcbee734,0x4bdea979ce65df39,0x9cce67339aa5d739,0x9cce67339aa50f2e,0x79cce71356264df5,0x49159213b1d8ec70,0xba1dd4e49208228a,0x88a5c70791411412,0xdf8aa821bf750452,0xdb82731411411550,0x47669a69a6aaaa8c,0x55415552d78a2304,0x4628a2aaa945c554,0x59459491592132d8,0x2cb62872dc25a711,0x88f96af88f911f25,0x9f57939b77f9119c,0xc467354e6231188c,0x46aecdace2311aa5,0x6754a6232456484d,0xc0eeb79dc41e7709,0x24800054220165e0,0xa8c543a00546a01a,0x22a290a854e650f0,0x21aa864e6150a9aa,0x9aa9a6cb4226a26a,0x2b3a5c91d265b259,0x6d665b8196dc8e5b,0x59c90b1f1190b0f8,0x5472b0affa42bbcd,0x643665615bf48ac5,0x72a6aaa959e2aa95,0x7cd372b15d0d5552,0x6bc54d3491592132,0xdc25b0596c4fedaf,0x2ab953d154a8e53f,0x55129baa52f293ea,0xa947d5d556d7aaaa,0xaa945d51f7943d55,0x5555554915929324,0x961f785c60b599ed,0x249729d492283805,0x15aa5caa52485495,0x1da1da65206aa915,0xc8baa2a35ca428a2,0x8a48add6132d92dd,0x64bac66eeb85d60b] := by decide +kernel
theorem a12 : Q 96 [0x34f87378e4000,0xd2f0d347c0150019,0x9fd5445452150687,0x4199fc20c19dc47b,0x3843f4cde23d98a5,0x607bec2bb8d7df6,0xf49ce1b62b5584d,0x56ab1e78a7d56ab7,0x73c8c92520d20d24,0x9241a4238120d20d,0x20d20d08d20e20d5,0x4924a20d20d24a6a,0x920844d26c569b25,0xa6c921e6c875be5b,0xdbdd648002068402,0xa820c006aa04550a,0x40333a00214808e6,0x8239a051cc428faf,0x4465029950570270,0x27052f03ff2b0580,0x197e0a8c543a,0x350830003400a9cc,0xbae0435514a0c034,0xd8a8e4d365a11351,0x8922b2492daacb6,0x7b2dc0cb6f32d920,0x1a10065701500,0x3550104180689a8,0x8e692051cc42b7a,0x814ca82b84c09c1,0x47c86560b54aa52a,0x52492218d8aa4c9e,0xa9e546a95caa41a5,0x151aa552a95ca4a9,0x75490ed21876902,0x820da2bb49b4264,0x92eda1db09ac1600,0x151c8064782a300,0x1508300d100069b,0x1503b08302384335,0x511ecc0ece669b01,0xaa8258ae88e132d9,0x2cb64b2daacb7232,0xd920000c7e1100c6,0xf05462a0c5e3500c,0x4e0e601a22a07601,0xa6c55530f8398561,0xccd5552d79a6c642,0xa6b2a92bc2a48ac9,0x996c4ce5b84b60b] := by decide +kernel
theorem a13 : Q 104 [0x11cd20d08d7284,0x6b942354f2d5f9ca,0xa924952953395ca4,0x92502494442410b5,0x14d56532490988e5,0xce23844706754900,0x550e4034511541d,0x8004208008045ff,0xb90b940ae4010a8,0xe851447507414ea8,0x6d784c09c163c103,0x9a0b001b3c5200a0,0xc36381980230e290,0x2026af8e17033069,0x708300510cbe0860,0xc8e0c6e6172fbce4,0x52dff259f1458597,0x2c394fc141c5749e,0xe4c70e9afe124924,0x263d715fccc16682,0x2a20d28b57c54411,0x4115154d6e08cfd3,0x458c38348a08a09a,0xbc5441199a68f044,0x628229a2a26e22a2,0x2a2897bc5e45e451,0x4545129b8a88ae8a,0xeaa0b2492426a8ad,0xd58401a8e4001c2f,0x54400003445452a,0x9a9c054086aa1de4,0x34d8a8e4d365a39,0x55472d3515546ed7,0x25dae932d92cb68b,0x2dc25b0596c90007,0x3780a8001aa80872,0x10ad00200179d24,0xae442bfa0814ea8,0x4c15c09c157c84d0,0x5a65529dc9a75151,0xa75229d05d45469d,0x493a9d492198c334,0x924814918bd21836,0x9020820a24a22b24,0x26492d13da30a20b,0xd0803980289,0xaa00189c082fa5b7,0x2a00560a6aa852,0x2149d05ea25ba82b,0x81384c153c86560b] := by decide +kernel
theorem a14 : Q 112 [0x124,0x9206f0a8e96ec673,0x26b2617587389c86,0x9ba27314e1cf137f,0x9a6e853c53823d13,0x3714cd11e3b366f6,0x1309b2bb67b65b65,0xe24e2134def5ca49,0x246f748470239ae5,0x8d72846b948e673,0x377a491ce1ce2692,0x412400413bdf2c9e,0x584f96bbe5b79f97,0xab09929229ae524a,0xd48470239ae5239a,0x491ce24234234234,0x234928734da40043,0xbbdf2c27cb2796bb,0xe5c85f96cb299200,0x462d02d82a30a6,0xd41cc720417585,0x3004604601a6c068,0x8cd119a6c2994e1a,0x3bbd84c263bf98ec,0x91dc85cb71ef2992,0x43d0820100e6f0,0x350001ac345d4455,0x373808c1e920516,0x9c46d7a0814ca82b,0x81384c16fc86560b,0x154106000681154,0x29002068401a7d04,0x290108d240a11885,0x574102a550984c26,0xb5e43e82c011814,0x2d5000040031f810,0x534b8e005400ac14,0xd5507442a7a08d44,0xcf50570270982cf9,0xfa0b0000230f058,0xc3c543a1cde10600,0x68802a1cde8336f,0x8418c9a0f670866e,0x4c47b30ef201a6c2,0xc7834d80d27f8813,0x8ae04e136eb92dba,0xf9be1f0ddcf23249] := by decide +kernel
theorem a15 : Q 120 [0x3bfd3c,0xd3cd21b01bc1e9e6,0x9e693bb86c0676f3,0xb39cff9a4e2e1b37,0xbf3cdb6dbcb8ddc6,0xe934984c26bb5db2,0xd9649223a5abfcb5,0x7e9e69469783d3cd,0x3cd2777d591188ce,0x6fcd2888f9e6d11d,0xa8b59d96934984c2,0x7b35dece84e49324,0x9206f0bacb44726b,0x26175d3630e721a6,0xe98a70e669ba14f1,0x4e08f1d9e3714cd1,0x1e3b366f61309b2b,0xb65bce5b65e24e29,0x30731c8118e408c5,0xb0460f2000000e02,0xccb44601cbc0809c,0x3e5a001458051608,0x2e24e2130984f1f9,0xe2de757576929248,0xe6b948ede908e047,0x339a491ce2492090,0x8d08d08d1cc47b30,0x5347348009277be5,0x84f96bbe5a4f96de,0x7e5b2e0fe4ab5729,0x239a11a476748470,0x211ae508d730e789,0xd7d728e67349239c,0x4734734734734731,0x1347348009277be5,0xaef9613e5aef96de,0x7e5b2cd649d5c467,0x4f119cce8e73f398,0x8ce6fa9cbce67339,0x9cf53939cce67339,0x9cce0fa9ccdde733,0x9c4f5899cc277b5d,0xaec261382fbb1d96,0xcb249a696af9c7e9,0xe69e6938bea70fe6,0x9e69d5bbf49cce67,0x7e69d4e7cf369ce,0xdd4277b717b2c261,0x3717aedc5f2cf249] := by decide +kernel
theorem a16 : Q 128 [0x2d000000701,0x965a291683983980,0x2d14e60527301902,0x2c8028b2d1cda7a,0xf145968e65a2a36a,0x8f115e213249c687,0x8c2eb05da4800034,0x200f4e0239a48240,0x101019144b42081,0xb2f7098139f395b9,0x5ead24dcf4ea4924,0x79f02a28c9eca655,0x29246a4aaa572a50,0x89b2a4ab2797481a,0xaa469a69a48ac261,0x32d925b5596cf65b,0x8196f56924b954a4,0x952019525c88d08d,0x5290a92aa9499480,0x2cae5722a2b94851,0x4514a62b29d55cb6,0xab2992533d94e175,0x82d72924972a94a9,0xca8f1e925c88d0,0x8d522a4995aa9520,0xb2b95ca428a2a22,0xa228a531594d264a,0xaca7f3299253adba,0xe3deb9e5249e0e93,0xc1e048e9e92471f8,0x91cd37bce6787423,0x4e57e5bbe8469caf,0xcb77e621bde92412,0x4004dafbd84c26da,0xf49b6bd7705fedb2,0xd97fb2508d72846b,0x942354f2d5f98ae5,0x73ca495295302423,0x492a624920920022,0x984ca6133984c46b,0xb11b79c46cb24947,0x35ca11ae508d7331,0x16a492e446953024,0x7475caa52a625cae,0x520972b9168b4229,0xc3dca70f70984c47,0xf311b79c471efb49] := by decide +kernel
theorem a17 : Q 136 [0xa9,0xa52a9d5caa572a91,0x6e7552a949248863,0xed20dd24902923f,0xba431f1d2041041b,0x49b457684c955dbf,0x3b6b7aeac0001a10,0x73000f400c8a25a,0x8000300330505941,0x50821ec15c55c261,0xee56e57ab007ec72,0x84786a0fe041b,0x807efd4fce04f4f7,0xf310c83984179cd0,0x4e046103fcb77e08,0xfd40bf2ddf0c9cc0,0xf7d9a8f7d80f1f35,0xf4277b0984c26135,0xdaee0bfdb65b2c92,0x55ab94924806908e,0x4234734235ca11a,0xe61cf148e6924738,0x73473492092002c4,0x5707749f2c9e5cdf,0xf975be5cdded255a,0xb94924806908e047,0x34734235ca11ae61,0xcca691cd248e7124,0x9439a39a40058d2e,0xee13e584f96bbe5,0xb5bf96cbb5663916,0x800000380cb2d00e,0x6390231c8b688f66,0x399694c06406602c,0xcb40028b00a2eb2d,0x16c171bde21309aa,0xf1f9e315775eaed2,0x4203c4a0000201e6,0x3ffc641fdc320e61,0x93f79f9c1cc1cc32,0x9cc1cc0074640ec,0x9e9ede321564f2e,0x83190cc64164915,0x9acfbe4926bad9af,0x578fafa5da517038,0x1c7cf059c7c7ccea,0x453dfe3983ce3983,0xce641c0e059d88a0,0x9edc1c0b22aa0820,0xca0b20ca0b248acd,0x7ab24935c15cd75b] := by decide +kernel
theorem a18 : Q 144 [0x231c8068800,0x4378398e4082eb00,0x118118069b01a531,0x1ecc08cd3614ca66,0x88c0ee1ee2b158ee,0x963b2476fb2ddaca,0x64a19f911f223e44,0x7ce3cc4ed42f94ed,0x56278c4d0ae23118,0x8c47894c477311e2,0x5315dec562b703d2,0xdc0efb2496b38ac0,0x1c059823148f,0xd839811839811801,0xf2ddf823065e5bbe,0x29b4040781013ebc,0xa2c028b07305c,0x4578a4c2613c5778,0xb79dd6cbb490731c,0x8118e408c5a288c7,0x32dc4000001c0659,0x68b4094080cb2d00,0xa2c028b0417109e,0x37b25b78fcf190ba,0xbabb490354390009,0x81944b5074000608,0x2490486082080309,0x84c267ce56c5d580,0x180180003a00c10c,0xc00c0026c600c1,0xc211c00c720060f,0x2290100f31f3e00c,0x1e7c10600c530060,0xba1b42786c925b61,0xbf9ccf57a5d49ba5,0x65c0e065c33cce9,0x7dc0e07620b38766,0xa0ff08c1e708c1e7,0x4a6e3ff838194d44,0x1041741941741975,0xd59ac925b7afcf57,0x4b8e45a000000e02,0xc8000168a053680c,0x8101665a15005165,0xa39145968e6d51cb,0x4546d51e24e29324,0x978a2f185d60bb49] := by decide +kernel
theorem a19 : Q 152 [0x91eeb94,0x235cae447b35cae4,0x47b35ca4925ca539,0x29a54a4952024944,0x90b40e408c911dec,0x562b11d2c46fb11d,0xaed252491cd72924,0x12e6949239849241,0x211a11a11a3988f6,0x60a68e6908981134,0xd57bdf2c57cba5f2,0xc57cb7df2ed6492b,0x9e766b95ca5caa52,0x4824235ca11ae62a,0xb95cd2924730972b,0x95cae444d7290b40,0xb508ef623477f2c5,0x623a588df623b592,0x4d28e7a51be8d7a7,0x9a79a519f4f34f34,0xa31e9e4e7c9cd12e,0x88f39f3cda877437,0xda85f398aef68bf4,0x5b8ac56fb7d8aed6,0x4934b57e9457d3cd,0x3cd28a7a79a79a75,0x44fd27339a25f9a7,0x539f3cda73b606fa,0x8aef6e2fb58ac56e,0x2f8db8bdf6492000,0x104298e4044780,0x6b0e69b000d214c,0x8d5d9819590a604,0x71590a6046aecc57,0x7b158acb74b2dbec,0xb76b54954569d5fc,0xa21d729249250239,0xae51cc47b35ca398,0x8f66b948e6924738,0x734da49049089811,0x34ed7bdf2c9e58af,0x974be5bef976b6f7,0x9287fb4a7694ed96,0xdc6d6b3c4ed43b94,0xed81bab13c626532,0x9e253c4a78dcca78,0x94c577b158adc0f4,0xb703dac925acf0c7] := by decide +kernel
theorem a20 : Q 160 [0x124925c,0x88d08d5201752497,0x2a948549259d22a9,0x48032ae57290a28b,0xca2a35c8a294c565,0x349924b29a2ca649,0x4e15416b95ca757a,0x29a11ae508d53ca5,0x7c17516afa4924b9,0x548a924aba4914a8,0x3529e92e57228ab9,0xe546b914511a4c92,0x588d162385105d34,0xe4dde69e694a3bb8,0x36afa4fe9e69e694,0x6955949ba32a2aa4,0xbf9e514514491592,0x932496633d98e151,0x82d73ca11a4920e8,0x46823fd248dfe51a,0xe9248af091cd249f,0x948fa11a48bf2ddf,0x423490fe5bbe0a63,0xf692412410fe0219,0xd0aef62b158ac574,0xba5bedf62bb5924a,0x11ae508d72846b91,0x8ae573ca49241254,0xa495212490490b40,0xe508c5623159cc56,0x23a588df623b5da4,0xa39ae508d72846b9,0x535ca4b9a524824,0xa9492a4249209216,0x81ca11d2c474b398,0xac474b11bd9c4719,0xfb5668e6b94235ca,0xe447b35ccc572920,0xe925c88d20b94a94,0xa94a90924824b916,0x81ca11bec477b158,0xac474b11bec476bb,0x4908ff000004e4a6,0x233c00114f24298,0x39800490a6046069,0x6429811c11c85302,0x389c3dc562b89d2e,0x26fb89daf124a62b] := by decide +kernel
theorem a21 : Q 168 [0x92,0x490473084680527a,0x1508c00801420808,0x8a8888a0a88aa35,0x2aa24e12e22e1321,0xf416901685ca411c,0xc2a500a475908c0b,0x40002005044450a4,0x42001044550644,0x6502995127147f09,0x8b3908a0b0a37148,0x5178a4289c08c721,0x43ea17507ce7281c,0x469ff09f7013de00,0x444f381d800e89d,0xf03b021a99f89970,0xa820c652fe96f096,0x70594aba4dc2a484,0xd3ae9cf24910bc20,0xd705e4e3ea7339da,0x5abe2a6ff08c1e70,0x8c1e706e54dbe770,0xb81c0e0535f8760e,0x7032a29a7d88a0a,0x67c1c0ca2aa0820c,0xa0ca0cb2dcc19490,0x9ea0b249d637ac20,0x4408c001d80ba1d,0x118000028888a404,0xcb81019401458884,0x51518a2c44231115,0x14546a8ac909924a,0xa7b561541689292c,0x9b2994ea493d3c0a,0x8ac9b298f54a4924,0x6a4aaa52bca8d526,0xaa8a8d5292a90355,0x48d34d35bde2b6f7,0xa4cb6496c965b459,0x6e12d82e06e5b1d5,0xf0a70a72dc5305db,0x5e6f0061b4c3c920,0xb306e00f40dc897f,0xc0cb918ae828b837,0x2dd0547951cb4516,0x549924b9516a82c3,0x7080c079376d0186,0xddc180c49ea34bb8,0xed01a2030d80d46,0xab296f465b9a2aa2,0x886ed45124564a4c,0x92598cf66305a8e1] := by decide +kernel
theorem a22 : Q 176 [0x740,0x186d460060061e0e,0x1d16801c0de19baa,0x7f0000440182180a,0x1f98371d0f4f0418,0x31482ed29471486,0xe10da4c92586d168,0x82c72390731c8118,0xe451183ccb4a6000,0x2d00314400285c22,0x2580cb00b45a28b0,0xa88a8cb436a3168,0xbc8c6a78c3dc925e,0x343c5f6ab99ed240,0x603543bb680d1743,0x6a36b3a9bc07680d,0x10186c06a4f523a8,0x3d19536e8b85d144,0x376a295fb6a75325,0x26492d668b7e3b99,0xc9276173a0bb81c0,0xbbca8f33a515e0fb,0x9079dc83ce19baa7,0xff70381c0b38762e,0x5038381745441041,0x74174175dc182ea2,0xb35a4c925a28b46,0x1a6911d2d5fe5abf,0x4f34a2d5f6b3a99e,0x9e69e69d591188d3,0xffcd2888f9e6d11d,0xaf3745acef172526,0x492f668bd9cf7c92,0x504a77482757808a,0x480537af5299c000,0x5114be804f78a100,0x600960a0ca2228,0x64c2112eebd493f5,0x271b70988b90837,0xc162d1c800000380,0xb229e4297c0000a0,0x4f381014d7c442a,0xa2cb47228b2d1c,0x8a88e7115e2492ab,0xc4f78d6dd6f3b495,0x4d2a954a49244318,0x7694aea95caa553c,0xa8d520d28a8d5292,0x49520a487690c3b4,0x8104106d15da4da9,0x324976a2ed84d60b] := by decide +kernel
theorem a23 : Q 184 [0x30,0x8000137840136308,0x20d15ae1b57786d3,0x6e7cf38b86d55e5b,0xf2cf86c69e08a0cc,0x6c981d959e0e88ed,0x2d1515e29effd54f,0x8a5b7155ce28d1c5,0x97c92605dcadf9a,0x2b5e4b0dc66567cd,0x5174145d133e897,0x3db9c1d5563aaa97,0x54b5ea849d57f2aa,0xddd45d45d557a2ea,0xa9d53eca2ca2ca2c,0xa8d55552e8caadcf,0x668a28a28a20bb5e,0xad960b75b98d8663,0x86164a4925ca40a6,0x294eaf4234235ca1,0x1aa796afa11aa796,0xaf8a794946e9249c,0x70124804a06c0e40,0x8c5623158ac5623a,0x588df623b5da4a39,0xae508d72846b9423,0x5cce4a694ee92492,0x9cae52a524a90124,0xa2485a0720a72871,0x1dec96d88d16238e,0xb88e39f69292757a,0xe52492092513a492,0x6fc2a194734defe5,0x51e8469cafcb77d0,0x8d395f96ef864e69,0x250251d5e03abc36,0xbef62b15b6bc56da,0xf45bedf62bb5fec9,0x5cae508d72846b94,0x235cf2d5f8235524,0x924a048469242382,0x342349209205300a,0x6a274b24267324e7,0x4b39c75ce719f449] := by decide +kernel
theorem a24 : Q 192 [0x3a01cec0000d8,0x740bd701b02ae9c,0x41040515e7a81d3f,0xe7ff39ba2b3744bd,0xe885fd24924978e2,0x6d2d16292d1200c,0xbb27dd1cecad9d95,0xdfea5df642cec80d,0xd24921524b2431aa,0xcf492230a8846f83,0xf78593831385db80,0xaffa02f483692492,0xebc45d3ac5258e95,0x25a24b9f06ae5f64,0xf7a35d93f3b2b1f5,0xc7ae1d90abb20270,0x2dfc4a000b77991,0x8c85b786595b3864,0x3200044640ed95af,0x8d4320eb99021aa8,0x5591ef820c64320b,0x20b29d745f9ad765,0xbb19ac29e6b6a7ad,0x5e55a7a3aad1d67f,0xaa2b37d565eb2758,0xfb3ab3ab3ab2b17d,0x55d55563aa407587,0xebaebaebaa73d16e,0x7df5d899ec621f0a,0x3839d86b07264824,0x920cc1da61007327,0x1f1f5f2bff2afc12,0xd3e1afe09f832604,0x19b2b7c1d11da5a2,0xa6fc538f9aab714b,0x8e2abdc51ab8a137] := by decide +kernel
theorem a25 : Q 200 [0x617c1518a8740,0x3445452032730,0x21aacd62601a6c55,0x530f9a6cb4226a2a,0xa8c2248ae48e932d,0x92cb67b2dc25b059,0x6c94924920910d24,0xb44a48184e148e0e,0xce183e0c2e07ff80,0xde000151280c1f80,0xa32d0e8d40d43200,0xa25a29d582e35643,0x2043550aea351a8b,0xa8ba8d75145888e4,0x54454547e8ef75ae,0xcb64b7589bdd619f,0x75b53cd64a482492,0x4925281258146e10,0x1e181e16ae0c1e03,0x2f80ce924840da49,0x64924c070223028b,0xc1d5c2dfc2ffc181,0xc063f017d240a492,0xc2ab7d24531a14c2,0x89c1d3c2d3c18fc2,0xfdc061cd02ba4925,0xa24124924a4817de,0x142e0e8e168e0bfe,0x45f809e92494092,0x4900bd74bc74975e,0xa28002ad75f3af7d,0x43ea0f4039cfd6ee,0xb3f31b97dc1de047] := by decide +kernel
theorem a26 : Q 208 [0x8a0cc6c98,0x10765cb83a14f696,0x8a90f1502feb2dc5,0x3378ac9f146fe286,0xdc000d08003d1350,0x171e289680195e00,0x653c17d64f88c974,0x2323d7a990ea0ae0,0x4e2ae1ee432b0580,0xc7f000018ef0d637,0xc6f78740419cc1cc,0xc47f4e622b1301,0x76e735c3813d573c,0xb53607bec558cec5,0xf1cfbecb58aea308,0xfa8b13d461124564,0x84c955accf624785,0xc60b24900000001c,0x65968a45ba80001,0x40a6d0190202c856,0xd005165a39145968,0xe65a2a388af14996,0xc978fcf1adbaf576,0x920000000380cb2d,0x14802d118005029e,0x4064080b32d0a802,0x8a39b45165a39968,0xa8e34bc4265bcde3,0x43c5adeeb6a7dab3,0x490a920654b140a4,0x8134241c30fc199c,0x311c0d9c08ffd03f,0x8b4000000380cb2d,0x14861f8005a23028,0x14f203203301665a,0x15005165a39145d4,0x736cb4546d51e2fb,0xc4261355e3f3c6b6,0xebd5da4a496492c2,0x619861b852783b78,0x323820786178a077] := by decide +kernel
theorem a27 : Q 216 [0x30800c13713,0x605a33d1c4028830,0x5eb8cd9fe3367b8c,0xd4ff89ddcd5e48f1,0x98e9e9a726ef34f3,0x4b3dddc1b57d9af4,0xf34f34a34aaaaf3d,0x1951559dfcf28a2a,0x345105bc5f56cb05,0xc8cc6c331c2a3252,0x40a42a41b0520433,0x9c29dc1a7c31fc0e,0x7c077cd05ba49219,0xa4854964975f9248,0x31a00c337c29bc21,0x1c1a5c31dc0e5c1e,0xe0af145145828cc5,0x14d82c985162e9c1,0x1614f0b0066b35fd,0x5339a83f34d1e6b1,0xbcd1c79a1d749215,0x24b258e4914c6853,0x927082f0ccf0687,0xcaf01c7f413e924,0x9248310a6886924b,0x24b14b448447601a,0x47c0682701b31d53,0x3f80c37ec825d248,0x54923525cfe4914c,0x696848b840f865f8,0x33b865381c3fa08f] := by decide +kernel
theorem a28 : Q 224 [0x5bc80000007016,0x453c86738000140a,0x6d0190202ccb42a0,0xa2cb47228b2d1cc,0xb45471943e21325b,0x78fcf10f7baf5769,0x29249248310a6924,0x9649629689088ec0,0x354780cf0e0369fa,0xa6df01879d906780,0x722300070bc15c2,0xf158980000688def,0x1480bf7021aaf788,0x94c034d8abf5da6e,0x3934d96c5bd46393,0x518b7a8c72ed715b,0xb5d26492ddae8b12,0xbc2e305fec90023a,0x80007602e8751000,0x51111480a81019,0x42a88028b11088a2,0xc44222a28a8c22ad,0x2c90996d56a8edd5,0x85505a24800002d1,0x1801c05d14f20002,0xd003144b45202fbc,0x222580cb110a8b45,0xa28b2d1c8a88a88e,0x6d151151c6a78c3d,0xcdafc3c6878c2ab7,0xfed252496492c926,0x978d1361a3e150e0,0xefe0d9e1a4e075e2,0x831c00c00c347c3a,0x2d003051ce800013,0xcc10c07e3000044,0x182180be798371d,0xd170418031482e8,0x2e86ea61b71b9aff,0x861ba1a30e70180f,0x26eda030dbacff01,0xe0dabecdf01da034,0x4061b01b0dd84ebd,0xf465577a2d0f4510,0xdda8a30d4d09ee37,0x87870381c30b41c9] := by decide +kernel
theorem a29 : R 232 1 (p [0x2de40000,0x1c0599688c0000b,0x4512dc4060781015,0x7fc6a38540145968,0xe45165a1b518e454,0x79518e7115e29324,0x9789ef185d60bb49]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (s a15) (A (s a16) (s a17))) (A (A (s a18) (s a19)) (A (s a20) (s a21)))) (A (A (A (s a22) (s a23)) (A (s a24) (s a25))) (A (A (s a26) (s a27)) (A (s a28) (s a29))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 233 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x1,0xcf9cb9c79c3aa6fe,0x5b54b66ee6de5b54,0xd9cb66be6ae69e68,0xe67eeb3372dbacb6,0x65e5b7596cc9cc7c,0xc5cb661e5b3072ff,0x2f72dcecb73b2dce,0xcb65df3b2e72d96c,0xb65b2d96f96b9679,0x6cb1cb65b2d98cb6,0x632d98cafcadcb66,0x32456484c7dc5dc4,0x9e17182cabca9e77,0xb39d94f94bcef665,0x1e50e4ff3b2779d9,0x37cee0bc99c97e77,0x3b9dcec95c93c91e,0x773b8079dc0391fc,0xec962b5584c979b5,0x5aae39e464936dbf,0xb44a663b54653b48,0xdf14547898ed5191,0x7da5331da44e53b5,0x5b7121fb7765b217,0x35907abaabac2dd6,0x40e5b1ff2998ca66,0x354c6a98d5571319,0x4cc6a98d531ace96,0xb35d8fb92f1703c5,0xba78f78f38ef8eb9,0x8c73c71cc6a31bf3,0x1a8c6dc6bcc634e6,0x3dd8cfeecc70b31c,0x2c65c63c61c5fcc6,0x633198cc66345d2f,0xe6bb177cd9ecf71f,0xec359936da2de894,0xed2998ed167c5151,0xe22bf6a8c55ed29d,0xa5331da29eadb88a,0x3dbbb2d9ac4fd531,0xeb0b57585aa63d61,0x6533194cc6aab898,0xca66354c6a98d531,0xaa631377d897bf38,0x93aaf167bc5bff88,0xf88b88788398d466,0x35187f87ba8c3bc3,0x9c37cc61ae63dd86,0x7eec31c2fc2dcc70,0xb0af31c2cc663319,0x8cc66385f75b7e78,0x557033dc30853926,0xbd427d1551551097,0x54c68a8d531a2a30,0x8f35aa6b54d6a98d,0x1ddaa6347765b358,0x43abaaa63d616a98,0xf585aaaaa6354c6a,0x98d531aa6354c6a9,0x8d53183f8adc6cb7,0x1c73e2e3ff17083b,0x83783382f98d4663,0x5704f31a8c11c0f,0xc0dcc605e6302731,0xeec07c05c03cc70b,0x31c2c01cc6633198,0xcc66305daf56cb05,0xc8dd3d86fff0b8c9] := by decide +kernel
theorem a1 : Q 8 [0x24,0x924954ea4d0e0545,0x2492aa948d4991da,0x40d55234d5ca445a,0x6aa8a8cd355fd3de,0x9fcf7cb661e5b217,0x2db3f96c31cb603e,0x92a53a925562933b,0x8c8aa5951aa53293,0x2876902922a9051d,0x2a6476903554ca64,0x1641641055dd3bcd,0x67ae6b66f2d97f9a,0xc83cd617e6b01766,0x7c597f165745964f,0x64765163f1db1b8e,0xd8bd89c76c8ed91d,0xb23b6476caacaabd,0xecb2ade9ce89e79e,0xc3ec2e60e5ee27e1,0x6e10e01ec1f8e21b,0xc1b0386e50dca1b5,0xff1df8c36bee3b94,0x7728ee5c65c55557,0xbe5c659559d37d11,0xcf1e16bce5de5cf0,0xb19785857dabbf6a,0xebfed73d15c729ce,0xedd994e776adfadb,0xad7e33b4569f66b3,0xeb2f694ed29daadb,0x8ac7dab0eafeaeea,0xdeaeaaeaaceaaafb,0xf7aab94ca6aab898,0xca663555c4c6a9ea,0x8e5353f54c6a6ea5,0xe533192932496b34,0x589bc20fe0b52751,0xf9da8bced43e77b3,0x5074ff4f74ef4e79,0xdc17cee0bd37d35d,0x33e773b9dcee01e7,0x73b9dc03a63a5fc0,0x3a5bcec577b158ae,0x974b7dbec576b249,0xb52bed4a7fda4f94,0xed29da92f8ea91f8,0xa43da8fe8ee8df6a,0x3394e776a2f94e77,0x6a2bbae776c17d3f,0x9ad13dd66b759ad1,0x1f143f43742f2994,0xdd6ebc4c65342775,0xbaf13194d07f131b,0xacc648ac955acfe6,0x25f5b71ead05d03e,0x77b39da039ffcef6,0x67ee7de7ce7be7ae,0x79f3b82f9dc179e3,0x9df9dbcee773b9dc,0x39d7cee7700e74f,0xf3b49dec26135d,0xaedf9df9d96cb249] := by decide +kernel
theorem a2 : Q 16 [0x4caa522,0x9d48a7423866ee0d,0x24eca92433186692,0x4902924521836902,0x820a2e4e8ae3a4f,0xa07aa6fe88eba220,0xe882faa552954eae,0x5520a39d4924953c,0x8c3349254a218292,0x64f4ea0d8c1b54aa,0x4104174176d71fb5,0x6ded40737729fb47,0x3ed1674415c86437,0x1719d24374664321,0xbab8ce92180c66df,0xedce43a486e90da1,0xd9dd91dd0daffbae,0xb87b83adfad7a4b9,0xff9b794b91b8e384,0xb827e23344678377,0x63374663bc5d5c6,0x6e8cdd19b7fb6fe2,0xee2ee28a2c7ee86d,0xd7546deeb4eb3e91,0xe7ee6ce51ea31bf5,0x187fa4dde92c9a75,0x249b9c1adbea9656,0xa92697f7549317b2,0xc4e90f57dd2a9b5e,0x96cf5ca6c796e62d,0xf5afe5b9a5efbefa,0xb2ea4e8ee8de68e6,0x7ed6ed5e45e36e2a,0xe1ce11e07ea954a4,0x924910c6c572a95c,0xaa414552a9652481,0x490ed21876902082,0xdaa3f6b53da8cee,0xb337b46bed0df358,0x1baa552924924431,0xb14aaa572a905154,0xa4a9e5205243b486,0x1da40820836a8bda,0xd3f6a2fbac9ded22,0x7b435cd605ea954a,0xa524924431b14aaa,0x572a90694546a94d,0x2e9254f20a487690,0xec61da4082082cda,0xa1f6b47da8ae65e4,0xdf68d3da29e6b027] := by decide +kernel
theorem a3 : R 24 3 (p [0xa9a5,0x2492218c3b4924a9,0x52c9ad572a95ca2,0x1d3e316ec5df1a4c,0xce90cc1e9020820d,0xabbf6a57dae8e73e,0x55f68f7da23e6b07,0x74aaa572a95caa41,0x4552a9a52492218d,0x8a6ef49240a4b148,0x6c52041041b5cfed,0x5d7b529ce5ca9ed1,0xe7b445f506f493b2,0xa493ab815d5d2593,0x54a491a92657481a,0xc0e954f9f4b9bae5,0x427d373169b09f2d,0xcd234d34dfdae7fe,0xd05ce3ce1ff6e5ff,0xb1df16f10f09f067]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 27 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x6b86786385f,0x98d46630b70af31a,0x8c29c27c25cc611e,0x6308731eec1fc1dc,0x1bcc70b31c2c19cc,0x6633198cc66305f0,0x5704f04703f03702,0xf02701f01700f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R := chunk B p10u2d8 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe noNext ok
theorem a0 : R 0 3 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 3 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : Q 0 [0xf00f00,0xf00f007007007007] := by decide +kernel
theorem a1 : R 8 2 0x17017 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 10 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x66,0x66c64f2490c9c10,0x41041074066d24c0,0x140148180180c00c] := by decide +kernel
theorem a1 : Q 8 [0xe01f0100c800e080,0x3803e041041041d0,0x19b4124c64f81041] := by decide +kernel
theorem a2 : Q 16 [0x4e04,0xe0e0410410407c07,0xc05c07c03c07c900,0x7d19320324007017] := by decide +kernel
theorem a3 : Q 24 [0x418801f81f81b81,0xf81781f9204e4e8c,0x9c0dc09c0bc09c1] := by decide +kernel
theorem a4 : Q 32 [0x1062,0xe80cd809c09c10,0x27809eb813c801eb,0xc82088022022020c] := by decide +kernel
theorem a5 : Q 40 [0x4018,0x1b04814818080640,0x470411c11f020820,0x822088022022020c] := by decide +kernel
theorem a6 : Q 48 [0x2514012,0x42148209e4823e8,0xc90945002a240808,0x407bf12052044110] := by decide +kernel
theorem a7 : Q 56 [0x52740041008,0x204f104402514] := by decide +kernel
theorem a8 : Q 64 [0x92c9213b0b96b8] := by decide +kernel
theorem a9 : R 72 6 (p [0x42761,0x72d70a4eb4527db0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 78 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x640028000,0x2e05a01402022000,0x9005e001e9041403,0xe0b760dc06090500,0xf9859248240d8a05,0x140a0e82ec00e0e0,0x600e0b0416600792,0xb2030482803cc2c] := by decide +kernel
theorem a1 : Q 8 [0x492412482004420,0x3a0a0820c82c1050,0x200b80283a0bb007,0xe0600c2148010514] := by decide +kernel
theorem a2 : Q 16 [0xd85d30204f81db0,0xbb0208e081fe0701,0xb8381027c08a05e0,0x8a0e05d7410703a6,0x1409f4db4c03fb6d,0xb03349300fc936c0,0xe82edb0022000110] := by decide +kernel
theorem a3 : Q 24 [0x901905926,0x7482edb6145c2e8,0x2e0415c1db0b36c0,0xe985057c2cdb6174,0x1760409f0381db0b,0xb60741769b69b01f,0xe9b027c924806f24] := by decide +kernel
theorem a4 : Q 32 [0x616020,0x8a2833680ff24c0c,0xfa407f0451451451,0x4505f145145d81d2,0x6c08208a28208208,0x20e160bb4d81de49,0x580cf24041bc506,0x714514505f145145] := by decide +kernel
theorem a5 : Q 40 [0x49249248,0x2cc11f05924c11fa,0x49269b69b03b0438,0xa2837843833c1421,0xc11451451417c514,0x514517607f14506f] := by decide +kernel
theorem a6 : Q 48 [0x12692492,0x69b4d36924904930,0x3a0ba69b47bcd249,0x24d819823f0bb6d3,0x4924da6da604f041] := by decide +kernel
theorem a7 : Q 56 [0x1200702f42284f04,0x7e24004480008918,0x25c29c9347087d19,0x212e13e483fe8c92,0x425c124906f79930,0x84bc24833e8c9242,0x5f0208248ac505f1,0x6b62bcc524180118,0x57815c539fc4e007] := by decide +kernel
theorem a8 : Q 64 [0xcf14504,0x5145142dc5160a28,0xa285fc0c7142fc11,0x450b7045145828a2,0x8a2c814064826904,0x815f240a79241240,0xaf1027e40970af27,0x464931b90280c826] := by decide +kernel
theorem a9 : Q 72 [0x6,0xfc2485f924e8c37c,0x1c0820922b142dc5,0xad8a48af30406be1,0x450c70d70bf1050d,0x7141145142dc5145,0x1451450433f0a286,0x38bb0a2e074c0820,0x8219fb6817f349b6] := by decide +kernel
theorem a10 : Q 80 [0x10492092,0x490d260f7c1df36d,0xb4983de4c1cf36d8,0x37c3dc96d928bd18,0x6f8779268e1ae4e8,0xc37c39c90cf249d1,0x86f8249218e4c2f3] := by decide +kernel
theorem a11 : Q 88 [0x4,0x820924da4104926d,0x2000440012610002,0x2000880001000b10] := by decide +kernel
theorem a12 : Q 96 [0x12,0x6c1904808300008,0x287fc4303a61409,0xf4da000087c42612,0x224820fa000087c,0xc20f0001ff050270,0x89ee820bb0020800,0x658101f401000110] := by decide +kernel
theorem a13 : Q 104 [0x60741769b400087,0x8110c240449041e6,0x892c924960413c00,0x221209010dcc2682,0x180800000c21f10] := by decide +kernel
theorem a14 : Q 112 [0x48241179b4828,0x8f83845c1c330702,0x285b82286c55f774,0x174104105d040022,0x221209309010,0xdc90180018442032,0x92020c000205110] := by decide +kernel
theorem a15 : Q 120 [0x903608904808,0x3000053e61478001,0x3f8289b8a1ba082e,0xc008200040a27e05,0x886074c289be166c,0x25f831c5a188f897,0xe9845e4817f43db0,0x63cc22e0cc2c9309,0x3ca1ed84bc50449c,0x51450b7145145145] := by decide +kernel
theorem a16 : Q 128 [0x1,0x1671457c51451455,0xc514516406416480,0x500050001703a4,0x176db0a280044200,0x53c443090112414,0x79a002000614f110] := by decide +kernel
theorem a17 : Q 136 [0x44bc44,0x140a2202ee0820,0x8208228208208217,0xf05d81d26c08208a,0x2820820820e160bb,0x4d85be490582bf24] := by decide +kernel
theorem a18 : Q 144 [0x30c38020880c,0x884d306e080882,0xff0106481b064124,0x4192480c0440418,0x102800100112032,0x4808300605000310] := by decide +kernel
theorem a19 : Q 152 [0x100880c00110d3,0x6db4da4924924000,0x1844241019010624,0x863d0a90a9242ef8,0x516f00502819018f] := by decide +kernel
theorem a20 : Q 160 [0x500020,0x112608fc083b6d9f,0x9c00220000040000,0x442002018081242,0xa492585077180190] := by decide +kernel
theorem a21 : Q 168 [0x11000482608,0xf022024044926d20,0x8206c0005fc41209,0x50dc9840dc16492,0x301101800830020] := by decide +kernel
theorem a22 : Q 176 [0x1108001871,0x1000440012000088,0x110000004020] := by decide +kernel
theorem a23 : Q 184 [0x1100001,0x1000088000440000,0x4400110000400110] := by decide +kernel
theorem a24 : Q 192 [0x4d24804da000,0xc84410701904820,0x20c01800102a1105,0xf7c0e82e9a6d1ee0,0x4400084400110] := by decide +kernel
theorem a25 : Q 200 [0x180032180,0x422002110100c,0x210000440000440,0x60221209269b4] := by decide +kernel
theorem a26 : Q 208 [0x8200041000044000,0x2200082000088600,0x4018020000a008] := by decide +kernel
theorem a27 : Q 216 [0x1bf09225e4e8c90,0xdf0492449e125e60,0x2920cb880c0df009,0x2488f935b7980df0,0x92832f09822e4933,0x4692492092482490] := by decide +kernel
theorem a28 : Q 224 [0x6bf0208,0x248ac515716b62bc,0xc52424001a790009,0x1869c48a20801a7,0x4814f04c39f00a0,0xa061cfc260a38a4,0xc01748104015813f,0x33e0914e7c00500,0x28cf891214180118,0x5784dc539fc4e00f] := by decide +kernel
theorem a29 : Q 232 [0xd2607,0xb05d92492c06dc1,0x20efc0bf824c9a68,0x248083200a0a20db,0x8425a28b24024905,0x1051601680080100,0x11af0492459de64,0xc235f0922bfa3249] := by decide +kernel
theorem a30 : Q 240 [0x492512c921004,0x32d1010401448214,0x80100a2892410400,0xe38240e7826153a0,0x801bf04818704c39,0xf0071c61bf102514] := by decide +kernel
theorem a31 : Q 248 [0x900071c011409,0x6fe4820d02001,0x4001801060200900,0xdba01bc0005019,0xc00400b681900d8] := by decide +kernel
theorem a32 : Q 256 [0x8800220,0x8801000073c441,0x24904921041a2490] := by decide +kernel
theorem a33 : Q 264 [0x248a8f22986,0x5e69207b64920008,0x8400088002210002,0x886400008190150] := by decide +kernel
theorem a34 : Q 272 [0x7dc0f7a,0x90cde022c1e71669,0x77e4828cf0b2d16,0x5a08a2c01c2df007,0x7c19ba435e3ae4e8,0xdb64a2e2400d3c00,0x1580a8019fc01485] := by decide +kernel
theorem a35 : Q 280 [0x29f8,0x47fc909907930216,0x836e25a0592d207,0xc9ee3fe0a14542c1,0x451479c529f20792,0x4807dc77e2ab8ff8,0xf78337907de4828c,0xf0b2d165a28b0072,0xf7cd0582c745803] := by decide +kernel
theorem a36 : Q 288 [0x89c521f045,0x451451451450992,0x44e4c2f38490990f,0x93a39008aaf00124,0x8248083010458290,0xbb23907820820820,0xa9f84c81c9217261] := by decide +kernel
theorem a37 : Q 296 [0x866,0xeb19bec099bed092,0x1322f2747151e20a,0x8ea2400dfc0015b4] := by decide +kernel
theorem a38 : Q 304 [0x1c0124,0x78212382341f70b0,0x237040207bf0c08f,0xc11b82a49342df00,0x9b0003371df822] := by decide +kernel
theorem a39 : Q 312 [0x314fc9897c91,0xf6c9ee2e0493f2c9,0xee082082e83b12b8,0x38124f9a0ffe1b11,0xfc8aae212b91bc80,0xaab8209278208208,0x20ec0698cdf6c000,0xd8074047e0360510,0x20c008247237930] := by decide +kernel
theorem a40 : Q 320 [0x626f64721753f,0x992f924de4c200c,0x49241899e625c20,0xf9214fc24ae13249,0x9c99014fe8712799,0xba4f12f124be4ae9,0xef850092fa7b9038] := by decide +kernel
theorem a41 : Q 328 [0xa8e01,0x227002db421fdb6c,0x41155c0132ab820,0x820820937933b23c] := by decide +kernel
theorem a42 : R 336 5 (p [0x2200011000,0x880016da117edb6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20)))))) (A (A (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25)))) (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31))))) (A (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))) (A (A (s a37) (A (s a38) (s a39))) (A (s a40) (A (s a41) (s a42)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 341 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x12490,0x492488692524c082,0x68a28a28228b8362,0x8a28030a69ba4900,0x1500019601882202,0x810cd00400e11d82,0x482e0214e4901905,0xcb48a414d14534d3,0x4194dd89a69a69a6,0xc936080912884401] := by decide +kernel
theorem a1 : Q 8 [0x8a0e04d00bc,0xc08a6ec00707032d,0x74d36da69a6828a,0x28ba6d2482833232,0x6d2092c920801064,0xc2ed34c6e9800f81,0x2669a1a69a6e9b49,0x582486803e4c8c9,0xa1b3001e43624124,0x92110490a9235028,0x1492492491292504] := by decide +kernel
theorem a2 : Q 16 [0x25000a8001,0x1740800a03701,0x1200fe0b4620,0x63880bc610690415,0x1836c40005400036,0x224c6801e2190299,0xa006c002401bc168,0xc46c65017898cba4,0x10d013c053db1000,0x208ec4000102980,0xa289249244a4a012,0x906734808968820,0xce4801f0669a5b31,0x80805e69a0cc181b,0xd342983801fa14f6] := by decide +kernel
theorem a3 : Q 24 [0x1249281225,0x24912a049248218a,0x41136a4936928114,0xd248a6a045348a6a,0x280032800470001a,0x802053080502900,0x1b000d040020531,0x8425050292416082,0x482090401bcc4882,0x828a00005080031,0x344250016344810c,0x4d370bb4d31ba601,0x3e0499a6869a69ba,0x6c0200080040a714] := by decide +kernel
theorem a4 : Q 32 [0x8a0e04d027,0xcc08a09bb009c1c0,0xcb524854925b146a,0x45305248300cb401,0x5000194403105005,0x219a00880cc0000,0x632619c4045a2c,0x6c00800c000200,0xd040a052000209b,0x8e00d10104462,0x114000001c20c100,0x84310020b200003,0x410040a6004140a4] := by decide +kernel
theorem a5 : Q 40 [0x3500002200310400,0x9b80ec6204334002,0x500ca2015001b050,0x50a0d40400a00a0,0x4336038c14514504,0x5341985145803714,0x51600d2490a90292,0xc1b4adcb000d4000,0x201882802810cd00,0x2602bc01b03194,0x5f3630018c3409f,0x620830020ca00a8,0x1b1100c72c820cd] := by decide +kernel
theorem a6 : Q 48 [0x4598,0x1141041c28b81041,0x410600c10524924,0xa4b24906344da49,0x2492492c92298d13,0x69249249259229e4,0x920c680349242a48,0x8694a9242a4925a2,0x49689638000d4001,0x2800620ea6200630,0x1d8c40d001140be8,0x10026e0386710,0x218b203067867344,0xdcc60205f9a689b3,0x40af34d01803fd36] := by decide +kernel
theorem a7 : Q 56 [0x134936830301076,0xd0000830019c199d,0x4614180cdb6041d,0xb6c01966070064d8,0x600820e9b0b8d524,0x10534514d04dc6ec,0x4d34d34dc1b34d36,0x4980800853922110,0x20489249029244a4,0x924b4492d1600003,0x410040a6020100a4] := by decide +kernel
theorem a8 : Q 64 [0x143dd66b0775,0x3acd17a3000000cf,0x33b0094000882502,0xa88465041801070,0x824c06c24041db0d,0x811b699a7e8118dd,0xb0037c922db41a41,0x60bb6c9202104809,0x803382602d64a291,0x6d82c20a05db65b2] := by decide +kernel
theorem a9 : Q 72 [0x800814c0082102,0x7f1001dd249649,0x243401a407fc9249,0x2407f11d58a58a4b,0x258a54ad1202a3b2,0x48149029221a4886,0x1c334924b449248,0x44da4964901dc401,0xec9242a49029620a,0x4886920d80706d24,0x92480ee23ab14b14,0x964a95a2405476d2,0x6926d8606020edb6] := by decide +kernel
theorem a10 : Q 80 [0x6c082e820a7c0e0,0x4f838d9702097c0e,0x7222a228a28a88a,0xe04102000019093,0x23d000000019e4c,0xec0001001904900b,0xdf0b570daf008f0b,0x578ae7924d9dd011,0xfa4960334d25c2a3,0xa4465041041d8094,0x800000c80c08,0x7020492021048098,0x438262abc000004,0x3ccec02500022094,0x82a211941060041] := by decide +kernel
theorem a11 : Q 88 [0x6c283810b3e0,0x7605dd81981db6c6,0x8a28215f342afb1a,0x6841f0268269a69a,0x835c504d3429e09,0xa69bb3a6851c109f,0xe0704dc1c0a38147,0x1a107c09a12f04d4,0x41c0cb2820822838,0x1d8dd01041c0820e,0xc8820b55f6093822,0x847c108be07043c1,0xc6841f0381ce0e05,0x79a69a68381fe0b5,0x5c1ee083b6174c68,0x3bf6051c0e37020e,0x7c0e366db6c2e98d,0x6fec0835f038dd8,0x1057e076076d8105,0xd0419f81c0c7071a,0xbf9416f81057e07,0xa28a28381451041] := by decide +kernel
theorem a12 : Q 96 [0xd8dd,0xddb022832e0422f,0x819a5076c6ec0a38,0x1c0ed85d05c0849f,0x6c0e076c0e041041,0xb3820ec19f07020,0x8aee0702ee345043,0x2f81c177073a2847,0xf022822ba0820bae,0x82083a6041c0e041,0xc0820ec88209ef60,0x410cb8382de0e342,0x7f8108be0703819e,0x28a28a0e0c7827b0,0xc3820ec283814703,0xb6c0eda6041d36da,0x40760bfcd24d82ef,0x82df340ab84de608,0x7cd018e083a3609f] := by decide +kernel
theorem a13 : Q 104 [0x41608,0x2cc1c7d20a30af04,0xf03bcdd5e27003e0,0x30482871c51857bd,0x781ce6ab7f13800e,0x82eec0c066db604,0x1151c0859f03306f,0xe6176d819a6c1b7d,0xb69ba628a0e1459b,0x4bbf692412690481,0xaf92413a60820832,0x2c7f6d85d0dd810d,0x3e07033397cd1702,0xd7c0e9b6d8105d0,0x436f81c1af071b28,0x20869f03b397d114,0x514507028a2083b6,0x174d360d3e3769ba,0x669a0e34d9b449f6] := by decide +kernel
theorem a14 : Q 112 [0xf382,0x28a28a28a28a1cf2,0x456684bcdad9af33,0x4934982c06018278,0x9c127141789d0820,0x8305141041141669,0x2284c508f8a48b0c,0x144160c2bc13c117,0x341789d08000a007,0x5e4309813810f998,0x2e1301805830af06,0x9f12682f13a1043b,0xe2875c51451450e7,0x8a48acd0839af334,0x9349361001000b05,0x702701ff21341709] := by decide +kernel
theorem a15 : Q 120 [0x90c2606b,0xe13817090740f78a,0x2877c92597e15f79,0x93087bc3ae212560,0xe157d1924c06082c,0x185782781ae682f1,0x3a1143de08a28a28,0xa2873c514524566a,0xdfcd0a79b5b35e66,0x932079c5143be492,0x14779924c3051261,0x451857827f9e6693,0x89d080f380000ebc,0x8613026f34649309] := by decide +kernel
theorem a16 : Q 128 [0x1b020cc1ff82e041,0x6092684c10cb8248,0x308c0082b813818f,0x908a0b8483b2916d,0xb4d34d05145174db,0x63b400090c2604e0,0x5fc105c26482e983,0xfe05c0bd0e24d09e,0xbbe244c1ff00486,0x1302702de082e132,0x4828334334125924,0x10020c903ef04830,0xaf06df12082f13a1] := by decide +kernel
theorem a17 : Q 136 [0x180820784c09cd5e,0x6a3c8d8a0e82ec1c,0x79b614566af5c555,0x8a48a7b1402e083b,0x4041070208a2820e,0xc082082083b4836d,0x20db48374c10411b,0x4db6045041d8d041,0x970301c4d34d041d,0x81041041040c0002,0x54e04e43037e282e,0x138490615e09e0b3,0x8a0bc4e846000105,0x7027033f21141709] := by decide +kernel
theorem a18 : Q 144 [0x107879e08,0x5e133470924991b0,0x14582b95b8f384,0x9a4c8d883c50ef92,0x4bcc926370883c07,0x5d424e8c92498d88,0x3c11451451439e29,0x22b36b66bccd24d2,0x4d8da4901082404c,0x46c02e1324902904,0xf019a4d203209a4,0x90481b140a28dabc,0x4e099ad47d1bc01f] := by decide +kernel
theorem a19 : Q 152 [0xd85d83ff81,0x58309a130490490,0x636901082404c46c,0x2e132089e404372,0x60dc9a40a03209b0,0xb81046c06c091811,0x8481f7824144c2e1,0x5e273ccd2746f420,0xa00b0570995b,0x8f334991b0000008,0x3c07be087e1316ff,0x34649323704c2817,0xaf3cf12693a37a1] := by decide +kernel
theorem a20 : Q 160 [0x1,0x3020e181d84cf848,0xe046e0c0703b0208,0x209a281379a26714,0xd3445e08a68b8114,0xd344a2834d12f826,0x8a8c361a69a69a68,0x95c5127822822471,0x4174504d1178229a,0x23f1419453511411,0x7106515144544514,0x5151145029a23704,0x534d117834d065c6,0x8268269a08269a69,0xa69a6c90100e09e0,0x5e2452746f420000,0x6004113c2604e6af,0x351e46d240420901,0x30d5700b84800516,0x2e430270934991b] := by decide +kernel
theorem a21 : Q 168 [0xc28f828a2872491,0x2b924c2f3164d051,0x6413022b0449e692,0x920c20bcc51f241,0x9fc01a1c4e1239,0x24e2768c51e28a08,0xa28a28a289dc5029,0x22b3447e6d6cd24d,0x24d7989fc424ac1c,0x46f3399ccc50e289,0xfc114514513be145,0x28a48acd1179a49,0xa49b09af30260000,0x18c9b180140104,0x104d0449e6838514,0x5141045145141141] := by decide +kernel
theorem a22 : Q 176 [0x9248,0x53e297130abf139,0x6fe4b6f22f68e490,0xa7c0a3c4c2a7c4e,0x2496de45ed18a7c5,0x143924b6c945c2f3,0x14fc13f810924b6c,0x945e8c53e28228a2,0x89dc5145149159b5,0xb355669269ecd798,0x2852f851450e492c,0xbf137930bcc52e27,0xf4212560e267249d,0x18a2971411451451,0x3b8a28a2922b356f,0xe6897cdad9a49af3] := by decide +kernel
theorem a23 : Q 184 [0x4400110,0x15f8896492c54492,0x9240015000078b8,0x280050219a000101,0x8202b70020a25014,0x924924b02924856f,0x92494000a1001e2e,0x892a012192431a0,0x15000000078b811,0x2360904826c2489b] := by decide +kernel
theorem a24 : Q 192 [0x100000000c64,0xd8c1900010001401,0x90000c4000003000,0x6060880000140005,0x4a0008c1601900,0x2800016382013,0x6003200000501100,0x163836209251,0x249249039215fa51,0x10d2484692d12492,0xd124b24856e200f6] := by decide +kernel
theorem a25 : Q 200 [0x6c2820e16f8,0x39d071b2e07032e0,0x74a08a08a8822ca0,0x832820820ca00000,0xb5e6760128001104,0xa0415108ca083002,0x89849b0d01041db,0x20006424c2cf40,0x8600000033c99d80,0x20006412404209,0x1302cf04c05c926,0xcee82cfd24b019a6,0x92e151d223282082,0xec9205242802b1e,0xb02c70f17049aadf] := by decide +kernel
theorem a26 : Q 208 [0x60f33b,0x94000ca2094082,0xa211941060041000,0x5ff33b00940008,0x8250011609410600,0x18208000380800c8,0x6800946100100000,0xc86d36185af34985,0xefb6830b9c107038,0x5bfb000106016b83,0x33b81946c2820cc2,0xf70667703b6c083b,0x6d85041c2ef073a0,0xcb8d9703819703a5,0x450454454650419,0x41041065000005cf,0x33b0094000ca2094,0x82a211941060041] := by decide +kernel
theorem a27 : Q 216 [0x1d0001a3cc33f,0x80094195118b8006,0x6f0d1978643ca083,0x20800003279863,0xf0096518b800082a,0x2119410658010400,0x61e0a0000009401,0x8c0763103d804505,0x3a028000400c3c01,0x8200008321f03302,0x9f0410000050001,0x50025025020b10a1,0x81013412e8000002,0x8000282200268011,0x808a8a1241241060,0xf84105ffb0000000,0xce0e800133b00c80] := by decide +kernel
theorem a28 : Q 224 [0x6ef30dbe012ca3,0x17000225825020a8,0x8465041960041000,0x1afc00000012c9a5,0x8320000400002283,0x3d0006301d8a0367,0x740008000064,0x36800034800d7c01,0x20d3e003471864e2,0x20c70c877d7ed06,0xaf01cee99d9203b4,0x1a7e8e8a33f9a604,0x175dd80000070004,0xce880641f5e00000,0xa0000ca0404d057a,0x88011808a8a0c87] := by decide +kernel
theorem a29 : Q 232 [0x120904130822bbe6,0x268000267601,0x900001d3c0009400,0x4b2696000640080,0x12c9a5832000,0xe9c00001cb818,0x6ee001a38c048848,0x39f920b24904828e,0x3e690519fcd26160,0x2800100404d0,0x6ba00046022a2850,0xc07400072f30e3e0,0x25051104a00e1e1,0xa37f143941060041] := by decide +kernel
theorem a30 : Q 240 [0x6930efe49b0f5,0xc0c0c041da600838,0x19669b6776041db6,0x776c002261df8333,0xb361649b61e7cc08,0x3b6347be2823d714,0x17450479e28229a3,0xc714d9453445e6d0,0xd11511451514476e,0x28a2a228a2a3b0a0,0x83877e0e741c6cb2,0x8edf0381c0e94114,0x1151151941941041,0x6504098000012c9,0xa5800c800000075e,0x2000088000003af9,0x9d804a0004a62094,0x82a211941060041] := by decide +kernel
theorem a31 : Q 248 [0x10000,0x25934b00190020,0x100c860250008,0x20f81882e20,0x80e22124b20a24,0x90480bb34828ffe6,0x828b0000020fccec,0x25000220940460a,0x8846504180104000,0x20bcc40f804b28f,0xdc0008825020a884,0x6504196004100002,0x8000328000b1e026,0x839d00014286680e,0x800101e61ffc00ca,0x88fdc412803ef868,0xf9c50e5041960041] := by decide +kernel
theorem a32 : Q 256 [0x487008fe0,0x8ee20a46f8001f79,0xa3c7100cdcd36086,0x90dc38bc85e69a28,0x14d2338229a688bc,0x1a69b2e34134134d,0x4134d34d34dd88b,0xe08a4570489f81c4,0x47071a43fc0e1f38,0x3865e69a69a0e21b,0x82d5721382080000,0x28400941a1064380,0x9a00217c04d2138,0x469a00800000964d,0x2c00640000610002,0x20008001909a0000,0x19e6800100190] := by decide +kernel
theorem a33 : Q 264 [0x4c7068,0x340047704d227a00,0xc603b14099e0074,0x47f868a4578000,0x98e05007be06428,0x6007400740008002,0x38200c86d0004bf,0x8ffa40012dc090,0x92f061eb88068f08,0xce447143577edb4a,0xa0ec0cbb4c36c0,0xbb30b85176db4257,0xc14122be9894f242,0x4f9a2e8497d091fa,0xfff419fe148de2d,0xd5dfb001d000070,0x4c48f100206415,0xde00000a0094003e,0xf34026c00640d360] := by decide +kernel
theorem a34 : Q 272 [0x51411423e,0x2e15d145341370a2,0xc828b85145c282e8,0xa2d0c00001400680,0x26341fe84c2a2838,0xbc0009fe09ee202e,0xc0001c3834408844,0xa2c105442288a28,0x228381d8dd010413,0x4106b8381041d910,0x416abec082e824ef,0xc0e273838d970237,0xfc0e07220a22a228,0xa28a0e0514410400,0x142004a0002841,0x90e04a04a0022810,0x1341ee80469a0010,0x20000137e4c4d78,0x64007414440e800,0x12de624fc00121e0,0xa45f143741060041] := by decide +kernel
theorem a35 : Q 280 [0x4,0x9a480ed2407610a2,0xf349a476480e774c,0xec901da0a48f9a68,0xee04175dd8000100,0x281011424e8005,0xa1800a0e0d004a0,0x100094018c076280,0x4f7045277a00002,0x22847e000020020,0x6428600340001342,0x2e8003180ec50287,0x8004a0004ff98176,0x141c600640000,0x27f8000140c2611,0xb843d0981273a143] := by decide +kernel
theorem a36 : Q 288 [0x4,0x904920852fc20852,0x7d3428f8000052f9,0x9d804a0004412810,0x544232820c008200,0x149e6760944a00,0x441281054609410,0x60041000000cf33b,0x940008825020a8,0x8465041801040000,0x28fccec128940008,0x825020a884650418,0x19410008000009a,0xc80001000008a16,0x740018c076281ec0,0x1a010a2e20110] := by decide +kernel
theorem a37 : Q 296 [0x2,0x48201a62b3c80cd2,0x4126d24905d3155e,0x48241495f20bb085,0x5fd0590aaf01cee8,0xec80ed0a8fa3a292,0x9e69a3b8105d7767,0x4d92153c429fc921,0xbb081bd0d92405d9,0xa690592153c5120a,0x49f82cc0865c1174,0xc094dc134d808208,0x3818e8209ee4901d,0xa682406692093692,0x69001a05de151,0xc029f8c53790145c,0x524b88069f916aef] := by decide +kernel
theorem a38 : Q 304 [0x429fc00082161e08,0x800015fc61000000,0x4b71100015bf0253,0x78001810b7a1342b,0xba0b870009305de0,0x2b7c004426904,0xd00900000006799d,0x804a000441281054,0x4232820c00838693,0x1b2e9b0044d28334,0xb31a6edb61410715,0x9c1ce83a5365c0e0,0x65c0e94114115115,0x1941065041941065] := by decide +kernel
theorem a39 : Q 312 [0x248220016,0xfc0c5b70216bc002,0x12fc440000600,0xc085fd09a169d04,0x581b40000201109a,0x49b41818083b6100,0xd2167e49a0936904,0x82092410b2f8410b,0x1fb6000d04100110] := by decide +kernel
theorem a40 : Q 320 [0x3a6041808a,0x859f020ed0a6082,0x7b924741da15df49,0x1c669a6208a8e9a,0x6c0a38ec00001080,0x101b38025001c01,0x1430e80428a00005,0xa009400258283,0x2c19003021970002,0xb7e000c84926cee8,0x5c7d2592c0669a4b,0x8547488ca082083b,0x400000012cd06,0x42000019093171e0] := by decide +kernel
theorem a41 : Q 328 [0x33800481b8000348,0x137c6104b01944b,0x2ed2402c905d84c7,0x41648ec80ed0b0fa,0x480e974d0526bcd3,0x497020cb2ec00100,0x250000700064176,0xe000015fe6760128,0x1104a023054423,0x2820c0082000262a,0x78106400008000c2,0x863d09a14d03d800,0x19c091d800188c2,0xc40d2082a211c76] := by decide +kernel
theorem a42 : Q 336 [0x1,0xa4d24db0c0c041db,0x6c0099d80000000b,0xbf26460c86800804,0x2eb8924c08324000,0xbaf33b0094000e,0x825020a884650418,0x104008000200b9e,0x419be0019f4900,0x2e7ccec025000,0x386328008a083002,0x8010010e9a11059,0xc80000002098c110] := by decide +kernel
theorem a43 : Q 344 [0xd008000064,0x24c6074000000067,0x933b00004000c869,0x249b3ba181f492c0,0x669a4b8547488ca0,0x82083b0000024cec,0xbef26460,0xc8001d0002207400,0xbff34b001054422,0xe820c0082017dc00,0x17bc003179c0,0x91000000bdf33b00,0x940008825020a884,0x650418010400002f,0x3ccec02500022094,0x82a211941060041] := by decide +kernel
theorem a44 : Q 352 [0x100004018dc6087,0x4f488337e4920b04,0x90c7f0411eaf218b,0xe48274f41458cdf9,0x74000c6f318be0,0x25051c31940313c,0x34c3e1e7f2bcfc10,0x6004100002840189,0xc03421d300d34288,0x4a9cd376c2e9a6c6,0x1fc6ed374cd341c6,0x9b36893ec00133b1,0x30bc99143,0x218008000200c1e0,0x691066fc80000183,0xe6760128001c3194,0x82a211941060041] := by decide +kernel
theorem a45 : Q 360 [0x1a433,0x7800090ccf0031b8,0xd03c9ccbf010d784,0x5973f6901cee99d9,0x203b4333e8e8a62f,0x9a4793bb8105d776,0x1c00133a204,0x3200000197e67601,0x2800194010544232,0x820c008200133b00,0x657934b00190,0x1808008800000,0x28001400809a1a74,0x8c04545079f80,0x4c63f8801280400,0x327c98c8e80c86] := by decide +kernel
theorem a46 : Q 368 [0x4000000,0x464c8a1900000000,0x31b8c220f27007,0x2e3442212482c924,0x120a62f9a611e4f0,0x51c7cd04160004ce,0xc40000033bc9a540,0x2190180080016810,0xe9c4167200200800,0x964d2a0e5fc800,0x10020011436e800,0x3180ec503d800038,0x4940100080190da0] := by decide +kernel
theorem a47 : Q 376 [0x4019bc043a7,0x90882ce40219fe20,0x20869f4221000,0xd2e341000000220,0xc905d8433fe1229,0xf24808384347880c,0x901cee99d920263f,0x9a68e8bb4343c8a7,0xbb8105d776002030,0x40033f804212bf00,0xcce0043a782cc013,0x3b100000002fbc99,0x1432180100128000,0x964d2c41cbe02190] := by decide +kernel
theorem a48 : Q 384 [0x5ff006702,0x4347c0003278c203,0xb81a41050df845a,0xbbf691dd8612480c,0x41c21afc4064923,0xa0ed0d3fa480991e,0x69a2208a8e991981,0x51476000001c009,0x9d100c8000006979,0x9d804a0007412810,0x544232820c008200,0x11000000005f7932,0x280c868b09100100,0x2086b74221003,0x57818d4e04000110] := by decide +kernel
theorem a49 : Q 392 [0x1249248d9e2,0x3ab14b14964a95a2,0x4054764924923638,0x8eac52c52592a568,0x90151d9249015301,0x31082ef82602d240,0x42090482eb82602c,0x440092051a9f3080,0x83191f2000008033,0xb8010e9801691059,0xc80010d0f1000010,0x435fa110803a0010,0x1d00190da0] := by decide +kernel
theorem a50 : Q 400 [0x209089001008,0x60b08b2c524805ef,0x85ab86d7830385ab,0xc573a48009884120,0xbfe0980b4924054c,0x4c420bee0980b49,0x20210482417bc130,0x169240420901305e,0x704c557801001036,0xb80105f7a11003f8,0x80d8e924924808ea,0x49249236b811d494] := by decide +kernel
theorem a51 : Q 408 [0xdf,0xf050e29b9c9247be,0x4c2f324dff0436f8,0x2013fe871387ae4,0x93b4789828710dbf,0x8414000dee262713,0x879e493a1cf337f8,0xa09bdc514514513b,0x8a2922b3478e6c26,0x926bccd24040036f,0xad0ddf098b7f83bf,0x499a3905373e86d,0xfd007a696e144ef8,0x5b706f122b9476e4,0x932d6e579a490108,0x2404c0ebc1301604,0x480010194997be86] := by decide +kernel
theorem a52 : Q 416 [0x4923,0x938073704809820b,0x8266ac6400280071,0xf9ab84c09c207824,0xc01fa48249287270,0xe5e091eb040704c,0x56f8168050080315,0xbf1a0f3d707fe293,0x6e92491c9c438f,0xa5a24717029c1f60,0xd922b947ee493280,0xbe55eba48148538b,0x8a00ac7ac0fbc1c3,0xc126ab7e0304829c,0x1c51857bd787ce6a,0xb7f13804fa2916da,0x5594d8a1455b2392] := by decide +kernel
theorem a53 : Q 424 [0x20,0x8305141041141669,0x2284c522b8a48b0c,0x144160c2bc13c44f,0x341789d08000a01d,0x1e43098138447998,0x2e1301805830af18,0x7f12682f13a104e9,0xe29d1c514514539f,0x8a48acd21f9af334,0x9349361001000b05,0x7027086f21341709,0x9000420639b8,0x10000e5e04512480,0x8412026083e0980b] := by decide +kernel
theorem a54 : Q 432 [0x121,0x5204009824121c42,0x9141692051bfc08,0x41202608fe099982,0xd215214015809823,0xb88412682c104104,0x1808a082282cd245,0x98a46f161149490,0x28500560c4e09108,0x24d058000a10001c,0x3cd109400469b10c,0x4d344fe212560e46,0x799cce670580c030,0x4f1388be282f13a1] := by decide +kernel
theorem a55 : Q 440 [0x802001061d7,0xe130270ede293210,0x4028181380b84,0xc24f8a4c84080052,0x2e04e18fe138990,0xa05215240a108058,0x2404c125c52643b3,0xa90ebf10ba480429,0xc9046a7c10eae28a,0x2c8924a01082418d,0xc120980b00101006,0x2e130c5f0914990,0x8000a10001c3cd12,0x5400410c91a6a18d] := by decide +kernel
theorem a56 : Q 448 [0x242a42a805602609,0x8e09109a0b010890,0x1cbc1125400406,0xb643648f2ea1e3d,0x407ac1e1c12097e,0x98adf4a24004c42,0x904b704c05800f0,0xe001a00814c61094,0x140a48049850289a,0xa78278efe693a1cf,0x3da2522db032acb6,0x3a69b1351a0ddb64,0x8010040140eee0c3,0xb3c2613095e29321] := by decide +kernel
theorem a57 : Q 456 [0x248148,0x50056026070e2104,0x9a0bc24920c2bc13,0xc4ef141789d08800,0x4861302709ce08,0x2e1301820b0615e0,0x9e1bf9a0bc4e8524,0x92800ac4202609be,0x980b010040060ae,0x2e04e135c526429,0x24944054c04c420c,0x9e0980b010006d2a,0x70270170c8e09321] := by decide +kernel
theorem a58 : Q 464 [0x10890010c40,0x10182d90d920924,0x803d38241ebc42fc,0x58e2b9c03d38000d,0x2053081e7c05029,0x1209442100b04833,0x38261292480a9884,0x4c195c13016b24a,0x158098283824422,0x82d28901082404c1,0x3fc12082d6492005,0x602609ee21048a0b] := by decide +kernel
theorem a59 : Q 472 [0x22900521a7,0x67984481421f5c21,0xf8e6c924b050743,0xe7c79a321a75f9a6,0x828a8e911470a28a,0x8e470010401f3c2c,0x284cc008207bfd,0x81f1c0751073b03a,0xd807407bf01b0,0x29d5c411d1014925,0x8412026072e098,0xb00101000c05c26,0x4e0e3c526429248,0xa988419dc120980,0xb4824824a415307b,0x710bf1630047cae7] := by decide +kernel
theorem a60 : Q 480 [0x2c9240,0xa401609013108347,0x824a052408058098,0x841a1c1229301820,0x9058805241041040,0x41064492ca0841f3,0xc121260fbf89690a,0x9204420160260905,0x3f14959258420160,0x260cfe090499a60f,0xfc0410610416284c,0x129b824824800000,0xe1820014310020b6] := by decide +kernel
theorem a61 : Q 488 [0x926c001205008003,0xb0a0838fde0e741c,0x69dff0381c0e0450,0x4544515105104104,0x14410864a4309893,0x87ef049734704120,0xab01248a282087e7,0x408052920ce0a0e8,0x7e7d1d98c3719a6c,0x66c66c66170a8ed8,0xa4a24923bb83eb82,0x42fdc2dfc157f132,0x39dc8ccea3203b4,0x3efe8e8a76f9a698,0x10417760000402a0,0x4e02e130a9e29321] := by decide +kernel
theorem a62 : Q 496 [0x920210480982bb8,0x5c2660ffa401221,0x13056f0482fcf00,0xffe00840c7f70200,0x9000f0e045000104,0xd807a7006880822f,0x7d08a4922db41a41,0x60bb6c0421041240,0x10502912492492,0x252479f504092492,0x4b248949282021f7] := by decide +kernel
theorem a63 : Q 504 [0x10190,0x15b8010510808432,0x52184c09c407824b,0x9a39261008539221,0x1440382019144842,0x900b0130587c4a4,0x901082404c15fc13,0x169250420901300,0xb069fc4a49010824,0x120d2e0980b01000,0x4000874d0882ce4] := by decide +kernel
theorem a64 : Q 512 [0x49202104809,0x82df82602c2491e3,0xc03fb82404c16dc1,0x335692502f7c2d5c,0x36bc2b9c1adf2d5c,0x10400200f5e02c2,0x40a299a492021048,0x241abc1301692404,0x20901306a704c557,0x808040dae00417de,0x844103e2040ba480,0x84120260b4e01709] := by decide +kernel
theorem a65 : Q 520 [0x417cc,0xec02500022094082,0xa211941060041084,0x900004004060b64,0x3602100200300008,0x340a0522492505,0x4c04c420160d7f89,0x840803db8080044,0x182c22cb14920210,0x480982e382602c00,0xd020530020a052,0x2412491e5d200ffe,0x901308270d4780b] := by decide +kernel
theorem a66 : Q 528 [0x4000004b269600,0x3200000041f8c040,0x880000083f99d8,0x4a0004412810544,0x232820c008200400,0x8100000321b21b00,0x4000c849906e810,0xe493677441be9258,0xcd34970a8e91194,0x1041076002000401,0x83c00874f4882ce4,0x8000064064178] := by decide +kernel
theorem a67 : Q 536 [0x410682080c1,0x44dc82096c03490,0xc00940a0000a000,0x9660654000000200,0x84f00a0430064364,0x30ba6da4d8176698,0x37a4145db6c00005,0x211c1a86200032,0x69a8022820ec682,0xcb8180e269a083b,0x208208208000802,0x13d02180321b2000,0xe8084f80bb00128,0x84780ca1e7e8808,0x8a88a11445160145] := by decide +kernel
theorem a68 : Q 544 [0x80810010,0x2180321b21b00000,0x6799d804a000441,0x2810544232820c00,0x83249b3ba215f492,0xc0669a4b8547488c,0xa0820ba0ec808800,0x19093219d0c000,0x642f81000008801,0x2002043110c86d1,0x19093215d0c0,0xd04000000110] := by decide +kernel
theorem a69 : Q 552 [0x924904,0x88692d1089249209,0x10d24910d6494912,0x404209060f048260,0x2d2482104209084f,0x482702d240a5050,0x2b08471082412682,0xd2404209013083f0,0x4c05a48084120261,0x6e0980b00081000,0x2043002006436436] := by decide +kernel
theorem a70 : Q 560 [0x430400406,0x800444088814ea0,0x61040800840b08b,0x219a494817be16ae,0x1b5e10ce16af15ce,0x92421048098a1825,0xc05a4901082404c2,0x17c13155e0201029,0x80104204103e2043,0x7a4a41082404c215,0xc1301600880cc000,0x432619a022d16] := by decide +kernel
theorem a71 : Q 568 [0x14f9bfe424b6,0xc945e8c914f8a6f7,0x24985b64a2de7b0b,0x81c0e19e19d287f4,0x3be070381c2e3778,0x383608a082e820ba,0x82ec0021fc95bfb,0x6c945e8c53f05373,0x924b6c945d6de705,0x3f2010dbe00990ef,0x89cdb249c8bda349,0x21082404c2e1c36e,0x2d24925924964b6] := by decide +kernel
theorem a72 : Q 576 [0x2,0x3a0a08208a2b352,0x6292c52459238a05,0xf001a90001447880,0x1cbc1400282cdcd4,0xa048e4e16088f048,0x6d8243c1f2f5e416,0x82810e3e05cbd7c,0x4e6d9a4e783e02ba,0x428a91c5e2c05611,0xe1560907b357ae0,0xa8006a21c400e1e,0xa00a04334507417,0x6383ed85159abd71,0x55629229ec5027ed,0x96065c3032e34d05,0xd341041941065052] := by decide +kernel
theorem a73 : Q 584 [0x1249084120261,0x161b701689714e9e,0x492f36d928b8512e,0xe8ea127464b6c94,0x5a25c11451451453,0x9f8a48acdad9af33,0x55669269ed248210,0x82404c22c02e36d2,0x485492a524b374a2,0xc924210480985c38,0x6a3c058000130cc1,0xe9088f00022000e,0x6f306e004180105d] := by decide +kernel
theorem a74 : Q 592 [0x16de8ff,0x50a35c909b6c959e,0xc8df156d8d741372,0x3dc146e3b39a6a33,0xcd3706c134d3515e,0x6a39d5af91ae2ad8,0x134d34d4779a6a31,0xc5372209b83609a6,0xa2dcd34dd12473ab,0x5c59162e8a788df4,0xa235d87f331422fc,0x4747a27c53519f85,0x41828cc53518f81,0x16445fc9a0b0eae2,0x8b0066c828b85351,0x6e29a2ac5cd8e8f1,0x60a2822822c77414,0xd4578a28b05198a6,0x8a8a758bc44fc985,0x161d5c1163b85803] := by decide +kernel
theorem a75 : Q 600 [0xd924e08a,0xb038d065c6ec41c6,0x9b83609b83668209,0xaad75987f85351a6,0xc429b8d14dd883b0,0x88d34d34556be48f,0x8bb0269a0ca6ec4d,0x14dd8826e0d826e0,0xd9a6800000140eee,0xa23de1317ef1b629,0x31160001000180b8,0x4c09c48b8a4c8400,0x41045483c6bba3fc,0x1041151de492284c,0x54878a48b0ac5d20,0xe1347392db256708,0x1428df2496d928b] := by decide +kernel
theorem a76 : Q 608 [0x9,0x259ba4924d3f6c7a,0x485489492c968947,0xc3482449b8a92f04,0x5170a28a29321f34,0x266a4fcd24d84d79,0xa4dc264b6c959c2f,0x392084925b64a2f4,0x7125e042484db64a,0xcf460a5b2b5c5cd3,0xfca249e28187e91f] := by decide +kernel
theorem a77 : Q 616 [0x4925,0x121082404c50c130,0x172410924b6c945e,0x8e25bc084909b6c9,0x59e8e0f5a59c96d9,0x28b99a59f1aa257e,0x4095740010300a53,0xc402a401e1c14002,0x82cdd28e08db4cd3,0xf492486690a92c96] := by decide +kernel
theorem a78 : Q 624 [0x249a4898f112ff1,0x62fb4c226c483380,0xcd3490672692263d,0x62e114e162e08228,0x2b17936052eeb178,0x820c7703006026c,0xc2009871826e26c,0x6612fe325dc4089f,0x10607bf490a92481,0x49241b052491a94a,0x924b3749240a4924,0xe49a7ed3f482410,0x1030486d82448df2,0xb7d28123c7858253,0xc121b6090f07cbd7] := by decide +kernel
theorem a79 : Q 632 [0x4920894993,0xcf2061f893171132,0xf244bf82083987e9,0x208a9df0587e08a,0x820820829d70410,0x52ee9bfc0c89a736,0x1a6a33cd06606038,0x8b8134194d87c7c6,0xc4e3a6dc50466282,0x331411414cf9a09a,0x8c7045045345151c,0x457451454514e78a,0x286c516271d35e99,0x7366c01c0c0537f1,0x36e9af1562f06d80,0x4d3cdb0c9bc0a67f,0x265f02ca70087478,0x45fec0f7fa419c83,0x358bcd344c39a8af,0x99d9a0ccd98e7668,0x5319bb7cd87c7d36] := by decide +kernel
theorem a80 : Q 640 [0xd,0x93ff3279e2cad704,0x1c0cc339b1507a71,0xf6c2e06254a91291,0x44dfec33c2e07038,0x1db27fd5af26473e,0x503a6df6d96d16c0,0xa7ff0395af260dcc,0x9afdb263f656bec0,0x822a77c1155af851,0x53ee28a2e4411706,0xc51511451562f202,0xe04544114158bc8,0xc0467b029d758bc,0x41041063ba4520c,0xe48a10e30fc446fe,0xa64104d3c898790,0x19a619c89e780a77,0xe691363346bcd340,0x414f7e0533f86633] := by decide +kernel
theorem a81 : Q 648 [0x249648420160909,0x30a2fc4b9149143f,0xa650b847fe8727bf,0x12484f289f12005b,0x7a87e4313cf12709,0x2497167b2dbf650b,0xe061053bec3f4982,0x4b049056608268a2,0x822820820e145141,0x410410650411702,0x8c361702ca70081,0x41205c348339019a,0x44d90e406698670d,0x47bcd34061f5f032,0xec3319bb7d41ea07,0x1650454fb822829e,0xf05de4d941351de0,0x8a68a68a28a2a288,0xa28a2a28a73c5445] := by decide +kernel
theorem a82 : Q 656 [0x9019a689b8a,0x5780a93e69a26d23,0xf34c3380c3f3e803,0xc33d2039dd33b240,0x768a2fd1d1522f34,0xd303817761702ee7,0x414702ea3948ea3f,0x49781ca27073a2a,0x43f022822ba0820b,0xae820a8dd43ed778,0xa0f24264a91c9872,0x8ddaee9072540e49,0x2a3f261932c5c28d,0xf24f27ff12492f2c,0xf43816bb833285e3,0x5df029f7049697a4,0xc125824830a49648,0x4201609013143c4b] := by decide +kernel
theorem a83 : Q 664 [0x36d22,0x4bf606104924260a,0x99c1241d1e53649a,0x7e81934514bf96ca,0x5749022b4fc542a1,0x45150228a28a8515,0x49e902a5f5810410,0x64150a2e055afa40,0x6407297d0b059b30,0xfd249c180830fcf8,0x440e0600c1076994,0xaf3656b820e06619,0x8330ce4db6041154,0x9e0ab5f0a28a28bb,0x1045c1b045c1b145] := by decide +kernel
theorem a84 : Q 672 [0x7443110208,0x2d924a4ae9248549,0x66e945924924825a,0x2436c0e05dd2251c,0x6926000014df33b0,0x94000880082a302,0x208300209aa77158,0x1e08a0a99c505d14,0x13527e08a68a08a6,0xa228a28a88a8a22a,0x228a28a88a0a4dc9,0x24953b930bcd2484,0x2090930a6f04b80b] := by decide +kernel
theorem a85 : Q 680 [0x6da44b7ec0,0xc2092484c1543824,0x83a3db03b691259f,0x6914ffb6ca7f5202,0xa4c4a4af820a4038,0x6020c4d82924968,0x9249089b492c9240,0x38803d8000098660,0x87484a7800110007,0xf798370020c0082e,0x80001a040a602010,0xa4492492c912925,0xa2c9249242829248,0x86b032a44a4964b4] := by decide +kernel
theorem a86 : Q 688 [0x808100020205b2,0x1b00100020004068,0x291248420901314,0x300b84b000004400,0x22180080c100101,0x90044590cd24924b,0x249243401a481fc9,0x249689249089b492,0xc924378803d92484,0x2090130a8f04b80b] := by decide +kernel
theorem a87 : R 696 5 (p [0x211200040008,0x816c86c10c90030,0x40040040828020a4,0x9202104809855386,0xa3c05a4901082404,0xc2a7c13016924034,0x7c12026152e0980b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (s a34)) (A (s a35) (A (s a36) (s a37)))) (A (A (s a38) (A (s a39) (s a40))) (A (s a41) (A (s a42) (s a43))))))) (A (A (A (A (A (s a44) (s a45)) (A (s a46) (A (s a47) (s a48)))) (A (A (s a49) (A (s a50) (s a51))) (A (s a52) (A (s a53) (s a54))))) (A (A (A (s a55) (s a56)) (A (s a57) (A (s a58) (s a59)))) (A (A (s a60) (A (s a61) (s a62))) (A (s a63) (A (s a64) (s a65)))))) (A (A (A (A (s a66) (s a67)) (A (s a68) (A (s a69) (s a70)))) (A (A (s a71) (A (s a72) (s a73))) (A (s a74) (A (s a75) (s a76))))) (A (A (A (s a77) (s a78)) (A (s a79) (A (s a80) (s a81)))) (A (A (s a82) (A (s a83) (s a84))) (A (s a85) (A (s a86) (s a87))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 701 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x6fa09b005e68208,0xbe8bac1e809fdf41,0x67d9e9be82c8be83,0x2c1437e8328be832,0xfb3df7df7d003003,0x30001363010c2a,0x62d00304068a8c,0xe06c00c009c000,0x80c362001803b987,0x70020c0082cedb1a,0x28391059c01f0763,0x99deb3816702ce1d,0x83816702ce1d8381,0x3550593553702c82,0xc82cb20822a145f4,0x1f5234d42a269a69,0xa0b229a0ca85e4d0,0x6514d065469a69a6,0x9bb4a2e0702ea20a,0x3867b0b81c0d3866,0xe19805f0381a710,0xc1770b800e0bb836,0xe0d83482e82e826,0xfa0805d1a68208be,0xfa00f5e92bd175f4,0x1657be9be82c8be8,0x32a151f41945f419,0x57befbefbeed2e67,0x7b81c0ec41d8fb81,0xc0b3a82ca2a3de80,0x3f0381a702cef70e,0xc1c3b070ec104164,0x1db634507001c127,0x620e4733bd670387,0x60b38760b3816702,0xce1d82ce04d355c3,0xb04d541659059059] := by decide +kernel
theorem a1 : Q 8 [0x96280ae,0x92c5248429a1d8ed,0x2a92c3b48863b252,0x27a4b24b41da513,0x1227b24922562924,0x4711143b48763b2,0x50ed0ed2513c90ed,0xed0ed68876ce660,0xed0ed320d5764924,0x2a4924854954a949,0x5292a40a0ba91a6a,0x4924a9e57281c924,0xa944348619a4a944,0x348148941b4807e3,0x6c1741741052492,0x352489490a924c8a,0x92a95292a5252814,0x1952f7d49249244a,0xc5201f8c8a652652,0x650ed205267951a1,0xda65520e4a8ed0ed,0x206aa99641641641,0x41045829a03717d,0x4d80d361a69a0b2,0x29a0cb050d9a0ca2,0x9a0ca6c34d34d370,0xf00c5573a0db9d0,0x51c337706086f0cd,0xdcce1406f81c0a38,0x660e19bbe3017e07,0x2ee070b803e0e0d,0x838174104105d05d] := by decide +kernel
theorem a2 : Q 16 [0x83b98cc6,0x6c15606f4b03783,0x72c920cc19a60dc0,0x186f1af067019a62,0x600f4c1b968380df,0x8372dc1bc1b14d17,0xa08a0fbb0228228,0x1fc534907df7df41,0x40ce28228a28395,0x141941d88a0ca2ec,0x451451606e63011f,0x24c419a685383b1d,0x821e06c15606f4b0,0x37876cc1dc040ff3,0x4c3b98e9a44c1c05,0xfd227b6db022a208,0x1df02ae037824e47,0x6bbd6702067c0ab8,0xbe093b534d055ca,0x82ae54d54d54d54d,0x541572a0aa0aa924,0xa254a480ae95293a,0x92492d44c1b49207,0x24a2492152252492,0x491a6a485490ed24,0xa817629628378a55,0x25a2488686692420,0xd10c664a21a4964,0xa941bcec0da40471,0x2dd9249246a44a49,0x2404f0524bdf521d,0xa42a487692540bb1] := by decide +kernel
theorem a3 : Q 24 [0x6403be69612310c8,0x1d83a32076190190,0x3b074640ec323582,0xeb3503b059059059,0x59000001a100000,0xaf0442500100c81,0xcbf80fa067109407,0x603202b013551154,0x77efbefa04a0001,0x900e7981bf091886,0x40640ed905383a88,0xcea481d8640ec1d1,0x903b0c806bcf419f,0x903b05905905905,0x9108c4031c000480,0xbf80a6076076076a,0xc2077876c82dc0ee,0xed903b00760af05,0x38c20ec0ef4827a0,0x5f8227b0ec00000c,0x804fcc8c18864064,0x640ec11003a6a07,0x6190ac3558077190,0x5966e3e0763b0416,0x5244ac5249204b88,0x8a1d8ec943b43b48,0x7692c90ed9ccc1da,0x1da1de890355db6d,0xa69b4c08fc09336c,0xe8a083b032cc1bc0,0xcb306f4d369a6db0,0xbb0a08a08a2e1411,0x4134d34d04103b8a,0x8a28a0e54506507,0x6228328bb1145145] := by decide +kernel
theorem a4 : Q 32 [0x8,0x10000063884a0000,0x19035936a22a80ec,0x80c16db0000744,0xd284066000004002,0x1000320047e4ca88,0x4a03b0305b6c0002,0x8400000400400c2f,0x82681dc42500c803,0xb80e1d88ca03b34d,0x34d000001c212033,0x203b000080080c1,0x6db08462022e310a,0x847331184c200004,0x810f84807f8ec1ee,0x1de0039c6109172,0xfd212012f05037c2,0x4011f13800f24460,0xa0a3918ee463b249,0x60a0e46043f131d9,0x2c341bf323017f89,0x92e46239188e4454,0x4546231733054c92,0x4104904120304008,0x22041c1060315588,0xec958a1dac562a92,0xb158b39998a48669,0x258a07f8ec1ee23a,0xb14b14b1453c9628,0xa7a2c522054763b1] := by decide +kernel
theorem a5 : Q 40 [0x3018,0x63ddb4061b7430e1,0xb01e0c2fe14f01da,0x344061b01aac82d,0xd196e68ca8a21bb5,0x1454600001a80007,0xa17f020007a04240,0x3b050013701c3b8,0x810fd002ee000b78,0x21a167802be0323,0x51e855f50a7884c2,0x2bd9053cf40ff0,0x13c00a3cf427f00,0x4dc0773f7d83df40,0x1f24360126b21b00,0x52211c3605c896c9,0x4f7d1025fefa280,0x180180180009b180,0x8615003168018203,0x45460070061b012f,0x2200c00c01dcc,0x3b80760830020b20,0xa80e9a28800,0x210d400800420a60,0x5d11d42914500006,0xa00001500060d540,0x800000054c0b310a,0x7d00009380030006,0x40c41c20004080ec,0x1800040e100680,0x6c0c16c212800ff6] := by decide +kernel
theorem a6 : Q 48 [0x1aaa3003003b546,0x6080d151801c01,0x86c00c0004d8c043,0x1770002200c018c,0xd8c18820c0083280,0x30009877010c000,0x10188030d80b7802,0x60dc04301dcc0063,0xcc08f800ae083002,0xb20003d404200c9,0x8003001a18f02000,0x2de0000a0026e038,0x671021fa03a000c0,0x640126c621880008,0x800002e8100022d0,0x661bf1c19cc61b31,0xd8cd2d83398c1dcf,0x669a5a6a30679d83,0x3d8ca6859e69b181,0xb3602ff429ec8864,0x3443219292c52d31,0x443443443492425a,0x9144354a21e21bb8,0x3443415f4964914c,0x429ec00001a80418,0x3d0cb81000025e0,0x760c4001dc070,0xee203bf400c00c00,0xc0004c3b8086032e,0x62d0038030d80a,0xb8001100600600ee,0x61dc03b041801059] := by decide +kernel
theorem a7 : Q 56 [0x34d3,0x4dc6ba69a29a29be,0xe34df45d8134d342,0xce69a49a6e06f9a6,0x9a68a6e1d9a0ba6e,0xd9a0ba6e0d9a69a,0x6a44a492252a524b,0xd3524920d38a9249,0x57c14b14814910d,0x2a520d80706d234d,0x6840000051c1,0x1094032004002100,0x3007701c3b11940,0x87efbefa00000018,0x4dcc3b8030430030,0x184d82200c10c,0x6400c26c1d00608,0x61903b9958c81d82,0xc82c82c82c800034,0x20004bc01e884a00,0xf7d10006b821000,0x7701d8892a019f0b,0xdf45345c282283ee,0xc08a08a13f14d241,0x17df7df410419e28,0x228a283876283283,0xb1141945d88a28a2,0xa49248d489492490,0x4dc14924bdf521da,0x42a48869529067c0,0xbb14bdf4000d0800,0x2ea21203200a1002,0xd028429002f7df7d] := by decide +kernel
theorem a8 : Q 64 [0x10,0x670673198828c19e,0x760cf0cdd901833c,0x339867137318086f,0xe6986713633c179b,0x34d8c4d83021f867,0x78678660060061,0x50e8b400c1473b00,0x61b00002619c0182,0x180fc60000880304,0x30020f306e3a0360,0x830062905d05d489,0x492491a2a49241b7,0x5249240a4886952,0x910c0386690a2a21,0xa21a850cd528879d,0x8334432192886894,0x3354a21e760cd10d,0x10d06dd0cd528860,0x713633c17a49649,0x3fc401ec4327064,0x32186bc67490dd19,0x90fc643d467490dd,0x19869c87490dd21e,0xa3b07bba1bc6bbae,0x80000bb8a2128006,0x8404a00a10005080,0x8d34d3401e84000,0xb7884a000a100006,0x5a000e0a0ba25a8,0x52005efbefa000bb,0x8108032603a07a68,0x80034201a7000221,0x2800738210013701,0xc1b11d4086112017] := by decide +kernel
theorem a9 : Q 72 [0x50800,0x200040021000301,0x3701c331006810cd,0x34d34000000309b9,0x8770060860000061,0x3608803043019003,0x9b074018218642b,0x32b1503b05905905,0x9059000142000080,0xd3440084004dc0,0x70cc401a01cf08d3,0x45d85045045c2822,0x8229a69a68228228,0xa283866282e83866,0x282e8b83628a28a9,0x2490a91292492492,0x34d490a9221a54a4,0x1cf02e0da469a000,0x8300d1440002100d,0x780020088ea00071,0xe03866200d00d842,0x8a00001a28800045,0xdf84036e0040108,0x9b80e198803408,0x610a28a28a08a09b,0xb02282286fc536f4,0xe0fb85f7d0451451,0x45145c3b141745c1,0xb141745c1b145145] := by decide +kernel
theorem a10 : Q 80 [0xa68a29a0ca6826e,0xc4d34d04d34d2457,0xefafd55fa4fa7bf4,0x3bfeb8e45b1132c0,0x491441020e871382,0x783de29383af9c60,0x8268a2ea0a22821e,0xf14144507dd41175,0x591416450450751,0x7535514d14d54d57,0x5175175175d45175,0x175141045140be83,0xe9a8d341a69a0b22,0x9a0ca29a0ca05b4d,0x6534d469a69a69b,0xb4a2e0702ea38101,0xe19bbb0b81c0e198,0x203c3377c61e7c0e,0x702ee218b83ae0e,0xd82ee0d820ba0ba,0xd20bae9be821e73,0x41a0822fbe877c5f,0x502cfa0b3e8f4df4,0x1645f41945f41940,0xa8fa0cbefabdf7df,0x7df769733bdc0e07,0x620ec7dc0e059470,0x2ce77d0efe070381,0x674bee1d838760e1,0xd820b20820b2cedb,0x1a28383ae0e44157,0x6399deb381c3b070,0x2ce1d82ce070ec16,0x70ec1341355355c3,0xb059641059641659] := by decide +kernel
theorem a11 : Q 88 [0x3c82,0x68ac114114460ba2,0x88c174177910f822,0x822822a208b68349,0xa0881c5045065151,0x355145151145b454,0x4515144545117915,0x1445e765241044e4,0xd91f3cf33b6382e6,0x692c8537492087c9,0x9aac93d80bc1692,0x152481952c414900,0x4d02b17ff0ab0e30,0x7b0027f416200248,0x1400100e10be2759,0x1f07fc5b1e05e99a,0x4a2070420fc23b20,0xb8612480c9840f89,0xc93c1f716c7803f8,0x1608268a2821ff14,0x1445d410fb8a0fba,0x822822ea08ba82c8,0xa0ea29a29aa8ba9a,0xa9aaea2eba8a28a2,0xea2ea2ea2e5a4524,0x2484d5649ec3cee3] := by decide +kernel
theorem a12 : Q 96 [0x92492420f11d5,0x8a58a4b24b4480a8,0xec48ad909b223754,0x96616417968a4909,0x2136ddf3ef9f7cfb,0xe7a496492d124331,0x30cc420909304b04,0x8b638a0b8820244a,0x2c33132001d0e272,0x4f08bc5275f3f02c,0x104d145541945044,0x5e28288a0fba822e,0xa0b22822ea08a0ea,0x6eac82c8a68a6aa6,0xaba8ba8ba8a8ea2e,0xa28ba8a28a88ba82,0x9a08a08a0ba286c,0x1741779113822822,0xa208a1b040628268,0x2217141945441945,0x34544514362a228a,0x2a22a22a28a4925a,0x24924226d24b2484,0x1e200f601c203240,0x69324960345ba0bc,0x8268a28a2822822,0x8a28a68afd499a4b,0x35c66d0cd01b9a0b] := by decide +kernel
theorem a13 : Q 104 [0x14,0xd2267779a79a44bf,0x6bb8312bd3cd3cd2,0x8d2ab224f465465b,0x9f3ca28a28ed047f,0x2090acec8f9e759a,0x2f46b3c0c986730b,0x2699182e06a60a4c,0x124d2583082f3056,0x720100124420201d,0xe27591f091c5b93,0xed1e998209a28a08,0x91c5051175051175,0x7dd411411411750,0x59141d4534535517,0x5355355d45d45175,0x175145175151175d,0x70a08209a28a28a2,0x81451453457ea4cd,0x259ab335166c0cd7,0x9a80820a8083a619,0xa11fe05083f03006,0x820104116114999,0xd91c5998b3315162,0xe8c534d11f8a6a04,0xd04d589a29a6834d,0x34d598afdb33faab,0xf567e9efdb07faf3] := by decide +kernel
theorem a14 : Q 112 [0x924886b449,0x24844da496490a3c,0x401ec038406480d2,0x6492c068b76bde92,0x42a49029620a4886,0x920d80706c0ac04c,0x2ac120f621f6bde9,0x2492428f11d58a58,0xa4b24b4480a8ec48,0xad909b2287549661,0x66bde00142128010,0x1420000c00038282,0xe896a0a808200d02,0x6700000301807401,0x82180c0000986700,0x608603f180002200,0xc10c013fcc1b8030,0x2770411480e00c17,0x40625f0003420001,0x420c80c8a1000060,0x960a0ca25a82a02,0x80f4095c0000004,0xff32319088640640,0x88c81d8b40601d,0x1903b94086ab190a,0xb226f0410cb31905,0x96449e92b37a7524,0x9213b815144aa524,0x92352552b2a454a1,0x135596e692ac89bd,0x2941aaa21a34d34d] := by decide +kernel
theorem a15 : Q 120 [0x500010026e038671,0x21c15c49c25cb4b,0xcbdf9b637971f492,0x4b44924844da4964,0x90a9c401ec03b8f8,0xed2e0349da5c960,0x3bdfbb637000a800,0x803104009b80e0d,0xc403729731df1572,0xd2f0f7edb9e5c7c0,0x91d8054e31031,0x1841a4105460dad2,0xe2b671dec8a7d5b4,0xbb362766e3e92592,0x4b24866261988412,0x260960914314169,0x258a490492486692,0x514147a1082404c0,0xa5c1204ff8160001,0x5128029780a300d4,0xd43200a20d46ac8,0x64086aa15d45d751,0x438d623a8d451622,0x3514549029205244,0x34910c0386605612,0x60960908b109b5ef] := by decide +kernel
theorem a16 : Q 128 [0x1242a,0x49029620a4902296,0x2f1e1561660f62c1,0xfed87d2092494020,0xa9c40c122c8e056e,0x2c6267ac4e924924,0x841e047524904a05,0x982424c0abc58c40,0xf589c000015b8d40,0xabe028c035000d43,0x228835006a1586aa,0x15d45160e66a2eba,0x8a7c6ba8a2a48148,0x1492c80ac24c12c2,0xcc5efc40cdb1ba49,0x25924921078d0069,0x4103048b23899899,0x8bdf8ba3490a9240,0xa588292590a58baf,0x85585983d8b07fb6,0xe70012c0004ce0a8,0xcb43a1560000d111,0x148542a04621aa8a,0x506026cd3622a8d4,0xd362211351554611] := by decide +kernel
theorem a17 : Q 136 [0x68a2e1fb9,0xa3ef364869a38f98,0xd34d869b87ce2e34,0xd1ef922bf6ccfe8b,0xdfd79fa4fa4fb5b9,0x240d9a3d7c3cf9a0,0xf1f4c4dc669a5868,0xe3e63477fa122b64,0x5decbcc925925987,0xba6931b06d34888,0x22b042608b9fd058,0x24824830c83b7930,0xa3afc3a79a0e7e0e,0x5e1a38f9a0ddcd37,0x434dd070e48ac909,0x8d1c5bee30592481,0x9e1920b0490d1bfc,0x99190d986ef31a30,0xaf04f04f0b5fd05e,0x27017f6c36fc8822,0xa208d9f0386be0ab,0x9c786afa8d3f6beb,0x3811a3e0702aee9a,0xbd3355355055ca9a,0x69aa9aa8381555b2,0xf82a82a8cfc66e32,0xf4464e31f18ba2a8,0xc3c60ea8bfc5ee2e,0xfd45ce2dfd5516ba,0xa2cf163aaaaaaaaa,0xab1b15faaaa48148,0x1492050c9b849825,0x8ea38bdf8819bd4f] := by decide +kernel
theorem a18 : Q 144 [0xcd269a,0x6d36227ed2111c11,0x582130465e682c12,0x412418457702ee07,0x1a2821bc090ff038,0x83e286f0a3afc08a,0x82082882c924909,0xa23274494610609b,0x69a69a4441158213,0x463e682c1241241,0x864930243fd082f0,0x80f0d1e7cc3a79a0,0xa2e828ba10dc9159,0x2131b38c5dc60b24,0x903bc32482833233,0x49a4904008306217,0xe2704f0c3c505e27,0x1bc0001d084e000,0x2620fc20b803ff03,0xef1e38839f008240,0xf849249098d7c60f,0x3305924c920b0486,0xc9872f34345987cf,0x34c2bd78fc357c4f,0xaf3c4eadc926c1bc,0x4079a0ffc1da1b8e,0xc3979a020e848af5,0x1a7924ea0bd49d61] := by decide +kernel
theorem a19 : Q 152 [0x24006,0x9008031240080419,0x34389c13c4671417,0x89d65f9248240661,0x34901d844749857a,0xf1f89cf3049d1bd5,0xb924198334d00706,0x701da4ba69a03a5d,0x369456493282d526,0x58dcb0e176934376,0xc6634d3769360456,0xf59c122ffa0b06c,0xbe0d97c1e4f8208a,0x2a2291bc11550511,0x412338ac821bf750,0x4522f822aa0ea282,0x2ca08ed5e99aa9aa,0x9a69aa9b88aaaa0a,0xa2822aaa8aa8aa8a,0xaaa2ca2cb21b0436,0x4930a0cb30e9e612,0x5c2bc13c4e19ffa0,0xbc4e864364c8cd24,0x16082cc3b7c4e271,0x3866e682f13a1901,0xc1b93092482e0454,0x66227cc2115f54f0,0x4f0dbf12682f13a1] := by decide +kernel
theorem a20 : Q 160 [0x300109,0xcb2fcb2fcb2fc05,0xe26597e4120ce407,0x10615ef5e27587c,0x1e1fec4be0478003,0x23f8c20,0x184247c2604e04e0,0x2f13237067242438,0x334d08ff318091de,0x699d80c0de9a14c1,0xc37fd137b122b642,0x6ceac955b27b6410,0xe08a0e04d23bcc6e,0xc377db614562fafd,0xb0f8bc8714914f62,0x81ff0d86c2406104,0x90426282c12418d8,0x24c8338261249206,0xc1d8447096c9aa78,0x2789c0b049d1bd0c,0x749b6d05c2ed26c,0x8ac1d9f8246f37b,0x8e0d97c1b2f836ff] := by decide +kernel
theorem a21 : Q 168 [0x6d8601e3702538,0x1241cfe8092e0c20,0x92084e660b049049,0x636292bcd84a734,0xd931a6927cd3471e,0x9b31c6c4d922bf5,0xe7e93e93e93ec6fd,0x870b84c6c1a61f3c,0x8110456084c18dfa,0xb04904906100001,0xdc2024b8940c4690,0x1a230410122b242,0x6ac6d505aa4ab0ec,0x2e18d1019070fa04,0x41158213061f4160,0x920920c6e4824920,0xcc1da610072615e2,0x704f02c12746f420,0x80002430984c,0x2668f13237201249,0x660ed308039354f,0x13827816093a37a1] := by decide +kernel
theorem a22 : Q 176 [0x2484c71308,0x4b73769844d9b857,0x9e789c4fa4e8de86,0x483306698425fc92,0x131cd1312bc0f5f1,0x389cf3c4924e8de8,0x41364c08a6c3761e,0x783a63b44d8a2b15,0xe7e922922922c6c5,0x8426c004bfc20013,0x60610409b2538834,0x1e38ce1199233d19,0x249248ce36012fc0,0xb412dc1a20053068,0x820299a49f101a68,0xefc9158eeb63b798,0xec92491dc6cd9811,0x41db0edf61426292,0x682c52452458d8b0,0x8a28a6c364c28a28,0xebc1163b85803341,0x7e92684cd24d24d8,0xd9b0826e341d874e,0xe88ed2d1456284f,0xd058a48a48b1b161] := by decide +kernel
theorem a23 : Q 184 [0x18127f8db61210,0x5f404f7061049042,0x6282c12412418dc8,0x613be630360c3037,0xa581b92419833480,0x30de35e0ce0334c4,0xcb97e98372d07103,0xf06c1273e0de0dc9,0x9be248339206cdd,0xa611373084d7370a,0xf139e789f49d1bd0,0xc824041d3096ec2b,0xc13c0bc48a4e8de8,0x640dc920cc19a610,0x99f2137e434484af,0x987ef89c4ebffe79,0x924e8de840000267,0x80000094e2018403,0xef90c26591e68e12,0x49323608a0cc6c98,0x1d87ce0e88ed2d14,0x56284fd058a48a48,0xb1b16104d700133c,0xb4d100298053069,0x27c400a60d104053,0x34d1ef922b1ddafc,0x775b1dbcc924771b] := by decide +kernel
theorem a24 : Q 192 [0x924101,0x1240769a4c2bdb3f,0xc4e79824e8deb7fe,0xdb3a2e07032f3837,0x8374e770b81c0cb8,0x91e0b38760e065d8,0x832ec450485e0cbb,0x1065155065065065,0x650659400000061,0x90c267ae133478,0x991b00a2e0601810,0x60000018409c277,0xc2604e02f1323626,0x186d848427d0143c,0x1841241098a0b049,0x490712e0000a0e0,0x26f4804861302,0x70980bc4c8d80061,0xc2132184c26,0x2f13236004d889b,0x61002838c4ff10,0x1a20d883e33058ce,0x11992484c924671b] := by decide +kernel
theorem a25 : Q 200 [0x3000784000,0x4d8c20030820d088,0xf88ac7613c61c416,0x4938c6e490a3e214,0x1e1bb4c226cdc0bc,0x4e09e27d2746f432,0x334d2490a3e2814,0x5c4e05e2712693a3,0x7a1041164d8127f9,0xb010487e0831dc0c,0x18a0b149f426292,0x2922c6c5841826c2,0x6227c8110456084c,0x18d9a0b049049061,0x1dd2027b8031,0x18400688c104048a,0xc909ab1b5416a92a,0xc3811361210df408,0x822b04260c2682c1,0x2412418dc9209349,0x20cc1da6100730af,0x4f13816093a37a1] := by decide +kernel
theorem a26 : Q 208 [0x68a8b2e69,0x63c5371a6955f026,0x8331a8d35622a34d,0x2c3e345441a6922b,0xf6ccfe94dfd27d27,0xdadfaf3d8d2bf825,0x77c0e2b7838366cb,0x81c0ec4d2abe04d2,0xb383b1070253d883,0x28248af5297924ea,0x4eb0eaf3150a6957,0xf0a69a6955d1a6ec,0x61b0d371a6ec69a6,0x922bf6ccfe949fd7,0x1fae3f61f5c7e9a6,0x953c544d2a38a68a,0x53f355151345f4a6,0xfa94bc567d2938a6,0xfa6aa2ea6faa9ba9,0xaa9ba9aa9a69aaea,0x6aaa9aa9aa9a69aa,0x9aac90482ed3089b,0x170af02f04f12693,0xa37a100000009bd2,0x10572181384c05e,0x2646e490a3f04808,0x982789c4e05824e8,0xde84193020cd889e,0xe88ed2d1456284c,0xd058a48a48b1b161] := by decide +kernel
theorem a27 : Q 216 [0x1216dc19,0xa619c9019a689b2d,0x3cd344d838ade0c4,0xdec3376174924925,0xb6ea2ddd1c85b798,0xc3669a5a6cd3630d,0x2cfcd34299a6959c,0xd853db12456cd6d9,0x24955b27b65e70b4,0xf0abe20849b23cce,0x673345cccb5e6e2d,0x38bb0269a59f04d3,0x4d2ab9a29bb104dc,0x3314dc3334d2457e,0x93eaafd27d3dfb0f,0xaf390401c8229018,0x24d6ffc4eb23ed18,0xa4e8de2521124924,0x924530214f015809,0x82a78241221c0b04,0x1c0826e2bb9ba0b8,0x5145d85171a2bf6c,0xce6951cdb939ae33,0x6135c63020e5819b,0x163e15bd157c1008,0x419058452667647,0x14a7e2ccc5998b33] := by decide +kernel
theorem a28 : Q 224 [0x12490,0xa9240a58826a4b14,0x906c03b102b0130a,0xb0483d887d05a491,0xd248401a4925924,0x968914c4b76018ac,0x69301c2492c068b,0x9417b3a9605298b7,0xe0cc33da53642d7c,0x2cbcd81241241bff,0x92db05160c20bce4,0x5216fe48a02d3cd3,0x8a658401963c4d0,0xe27591f124b6f22f,0x68d2485492052c41,0x4910d241b00e0d81,0x58098558241ec43e,0x82e63242df9b34d2,0xd98c34b3f34d0d9a,0x6c61a6961f429ed8,0x922b66d7ecd6c955,0xb27b65e62e070331,0x6dc19867b4a6c85a,0xf90aff3604904904,0x925b60a2c1841799,0xbb0209b8d04104ae,0xe282283a5041c331,0x41c331453457e926,0xb6cd24d459b09af3] := by decide +kernel
theorem a29 : Q 232 [0x1a100002f78a26a8,0x2eb802a00064012,0xc141950a4243df40,0x9417fc0004d8c05f,0x70cea000591190e8,0x2f780011190c805c,0xf987607673041801,0x5900016300179e0,0xa8c64177c6a0175c,0x5cf344540ec2a0,0xd362a0761539886a,0xa0767334d0aaa6b2,0x6aa100800a490c26,0x4e171e138170992,0x490b8f81476b11d2,0x6b24166d633a6b21,0xaaeb15d45176b35d,0x5176baa8d240a49,0x20454962920d8070,0x6c0ac24c12c120f6,0x2134169249689249,0x89b492c92107804,0x7b3b0ba49293249,0x6edb1dd05c80c19e,0x19cd24066b6689b1,0x669a031dd367416e,0x924a4d125ba7b761] := by decide +kernel
theorem a30 : Q 240 [0x24921,0x5249029258a49220,0x5500ac7ac189c120,0x910faf349242a492,0x4647c92c6a500ac0,0x4c187c175c12397f,0xee2bd24854922924,0x9246473401580980,0x9830b82e7827d058,0xc7e1106370018b,0xe0a8c00c4e19061f,0x185cd102a6ea6a,0xb350a857586aa155,0x4d36054d34018200,0xbfe1000001d98174,0x4b5030780b241200,0x82001420004058c0,0x82a00054012c1419,0x5094240d3409444e,0xd0003a00c0cdd000,0x2619c01819ba607,0x447410c02f3c,0xc1b01be41063a290,0x5d05d4caa564d3a9,0x154ae50cdd051cea,0x493a91490cdd3038,0xc3349248bee0a48b,0xbea94306d2041041] := by decide +kernel
theorem a31 : Q 248 [0x54,0x401882004dc07,0x6e201b82b8138ab,0x84c3dfa0b9080001,0x23b0195c62062308,0x34820a8c1b122b64,0x26c993d525905b30,0xa49219a4904b2490,0x88084123d6090db0,0x8bda348249242200,0x563d60905ff0db07,0xbd61f490a9235232,0x3e580ac7ac17bc36,0xc120f7ed87d24824,0x9249248a60429c02,0xb013063f04824438,0x1690292490a9402b,0x1d1f0637163048c2,0xf9b62749229a4924,0xb2492501030be090,0x13062f05e7048a0b] := by decide +kernel
theorem a32 : Q 256 [0x24,0x8249402195c42090,0x1306670482702d24,0x9249083c08ea4920,0x9280904809832f82,0x4438160000199c6a,0xcbf014601a8006a,0x191441a857586aa1,0x5d451609a8baea64,0xf1aeaa3145494492,0x492944c33500ac04,0xc120960f62104169,0x2052490292c5241b,0xe0d81580982582,0x450c42682d2492d1,0x2492113692592420,0xf1007b3b0ba49213,0x2496ed0dd05a4921,0x524814b140a4b149,0x6201c1b02b0130ab,0x483d887d05a4925,0xa24924226d24b248,0xcae200f601c20324,0x6132496038dba0b] := by decide +kernel
theorem a33 : Q 264 [0x39bca72f47539,0x39c7f544e2fa9c3c,0xe0e6ff67567537bb,0x3aabaaa2c756f8fa,0xefd75d75d75001bb,0xc222c5e1100dcf05,0x462a0f60dbe1906d,0x70c80688a8a1ab7c,0x71a854dd4d546a15,0x9a9aaaa2bf34d8a8,0x54d54d564924367e,0x51d36b0d8f35920,0xb34d76b19d4d7f26,0x3558aeb15d4d6e28,0xb35d45145d45d400,0x6a0d5e01a9e028c,0x350350c80288351,0xa8540561aa857517,0x5175145d66ba8a28,0x209a28a09a7c5051,0x175045d4134bea68,0xff75045045d41141,0xd45d416753438a68,0xa6aa6aba9aaea67f,0x145d45145d45d753,0x3b8baea08268a282,0x66f1750511414450,0x7dd4114117505914,0x1141d45345d4d545,0x355355d45d45d45d,0x45145175d5205240,0xa48102b01304b048,0xeb7884de07a48549,0x29628149020562e,0xbe1560907b10fa0b] := by decide +kernel
theorem a34 : Q 272 [0x447ca88743fa,0x1df5437a19f542fa,0x15f5427eac9f1f53,0xd3b3ab26ffd508e8,0x3fd506e82f413d0e,0xc5faebaebaea103e,0x250000102f34b00d,0x4320ea199a86432c,0x8008819020ba8d59,0x418010400004078,0xd4201e028c035019,0xd45106a00d42b0d5,0x42ba8a2c1351759a,0x8d45141ffc4a0fee,0xfdf31f9e00ca,0xa7df0c82cea7d70c,0xcd432193e79f1c06,0x750440c806179e8b,0x5c1ed90416600410,0x413451413df8a09e,0xdc5d413d78a0fbae,0xa7a7045041662628,0x3a8a68a6aa2ea6aa,0x6aba8ba8a2ea2eba,0x9e7c5145d4517517,0x50797128000078f9,0xa58032a9e1c32350,0xccd432190002cc4e,0x64082ea35641060,0x4192490eff81474,0xdac3bbcd6482c8ce,0xb263558aeb15d6c5,0xe28ba6d66a28bb51,0x75076f1283b38940,0xebf31d5e00c9d3,0xce8e191a86416753,0x9f8643270737f864,0x6a190750cc675027,0xa2cf143641060041] := by decide +kernel
theorem a35 : Q 280 [0x5078942a11075c8,0xcd41abc000281f59,0x929f004378080f07,0xef04407270667062,0xf828c3c50ec5e087,0xfc10f7c367835382,0xa7fd3ee9ef4f3a7,0x7d3ae9cf4e3a6fd3,0x6e9af4d3a67d2fe9,0x4749fa41d18e8674,0xb9efcf1e77f3af9,0xc7cb8e53f1839b9d,0x1762f34f99be4924,0x4cf82894f49ac905,0x9b58ce9ac98d576b,0x158aea28bb59aea9,0x97d05176b35c98fd,0x28aa82883ae44147,0x54c3e4761410725f,0xc144a60e44d42fe0,0x7027b7d283910450,0x5115115144144144,0x1041441452eeea2e,0x8c9d17514b7ba967,0x4afa55dd4529e947,0x451fe8f745fa15e5,0x44fce89d5ce2e8a2,0x8a2ec5e8a3249224,0xff028ce4beb35920,0xb34d76b19d526f26,0x3558aeb15d525e28,0xba6d66baa49c5d45,0xda8baea91f091712,0x84878446a0d5e0eb,0x91000446a120f323,0xfd147bce4bea109e,0x44070f020a2ff,0x7bb17820c008202,0x3bc239c237c235c2,0x33c0463c3517f006,0x5900f9feea203838,0xd4187e6be8b9ca4e,0x2df07b36b8d422dd,0x5457cd7d453aa89f,0x14344bd0fdf60f7d] := by decide +kernel
theorem a36 : Q 288 [0x1b655be94d141,0xcaaf07220eccb2aa,0x7ccface0702ce073,0x20eb99059d413413,0x5535564105904105,0x90590058bc4a000a,0x9f9918c8b6f86595,0x4b8643200044640e,0xd9c0f865511b8d43,0x20eb990013410632,0x1905905900000054,0x7cc8c6438c320320,0x44640ed9e98643,0x20e03b64086aa156,0x5660820b20b214ae,0xe80026fe64b3c011,0x1e003fb82203b384,0x6b8d46a150faa9fe,0x6b94efaa9be6a14c,0xe04f467e321f7ef0,0x41801044aaa97c4a,0x351283a8966a250a,0x577400136f3257e0,0x12a3bd10e0004412,0x810d19b845ca0830,0x2080143f2809af8,0x2a55e008e7011ae1,0x900d101cbc031bc3,0x463e54718b845d8b,0xc6a149eca91e6a6a,0x8fd951b83da8bcf6,0x69b01a685138946a,0x119a82ea23279a84,0x400a1f9404d3c05d,0x81108df000a20440,0x82a2114451601450,0xa07d6028c1a8d,0x400350c8a20d401a,0x8561aa8575145826,0xa2ebaa85e6a35145] := by decide +kernel
theorem a37 : Q 296 [0x5cbcab8f,0x4755c3adff5456ef,0xaadbd69eb2f67567,0x5659ccfad9f55755,0x469ea9ed52faebae,0xbaea16be25000016,0xaf34b00d4320ea19,0x8cea190002232190,0x20ba8d5904180104,0xd0805a7800,0x210e981efa0407d,0x1a3a0b3002b01355,0x4303e17be81285a3,0x89400167f32cde32,0x1c6196565e190190,0x7511903b67a6350c,0x83ae640593cf563e,0x303ece07c1063219,0x59059002c5c4a00,0xb0f9918c8cd7865,0x9583864000b206a1,0x9075cc810d542ace,0x7c1063219059059,0x15fe350af780,0xa300d400350c8a20,0xd40546a1586aa15d,0x451759a8d66a2eba,0xabbc6ba8a28015ce,0xeab7c4a000ad7991,0x8032cab3c3219000,0x2206416755638663,0x3a810d542ac820c6,0x43208208268a282a,0xbf141445d41445d4,0x1f75045045045d41,0x64507514d14d545d,0x4d54d575175145d4,0x5d45145d45d45d75] := by decide +kernel
theorem a38 : Q 304 [0x4acb07c4a351283,0xae964ba80000bef9,0x9d928944a0004412,0x810544232820c008,0x2000050805c78000,0x43a601a6804d1b3a,0xb3000ee0387685b,0x7c234d00060b8128,0xe1194090008100,0xb870000874c057f8,0xad707019059ec22,0xa3d027600303c301,0xc0d22ffc12005fb8,0x5f78122f5e122661,0x76eb9f5bf85ab859,0xf8c2123a6b0fe9e5,0x5fc557c146be166a,0x9f59e99e26488c74,0x5051d3231d922f9e,0x55efc7450745ebe4,0x66a5d1d4bc5d7cab,0x77929ab379a64674,0xd1e9e46238515145,0x6791c88002f3c000,0x1c00940132223202,0xdbc00866bc007642,0xdbe16c178e250bbf,0x128002ede65d7c01,0x95a7acbc32350c83,0xa8666a076ce67c32,0x74f3a38646a19075,0xcc81db204f46ae0f,0x6c820c0082174e25,0x173f34b190e3,0x1a8641d732190003,0x80ed9e98105d46ac,0xacc1063219059059] := by decide +kernel
theorem a39 : Q 312 [0x240,0x200248840403a1c4,0xeb23e55f8b727da3,0xd3349211d4924924,0x931bc088e82a6026,0x90ab70488702c24,0x82418ce800203218,0x4c09c62fc5578a4c,0x5a49249319c4756,0x296292d12d1202a3,0xb122b6496554ea92,0xcc2c82f6d8d141cc,0x5f07220b39c799de,0xb381c0b381670ed9,0xc478381675d876c8,0x26826aa6aacdb7c1,0x590590590596400,0x40805e380021d30,0x177e03200035936a,0x232866bc007642d6,0xe16c03a009a511d4,0x2e9c00021d3001c,0x18af2655071e4,0x16616c00088442fd,0xe65f3a2bdf888d4f,0x85df8642d1c00088,0x162e121e151a8627,0xb11d87f35cc37558,0x5e353ec27021a36f,0x8bb17820c00b8c1] := by decide +kernel
theorem a40 : Q 320 [0x99cc8c24621,0x9019000223207600,0xd360e8cea02b0d5,0x62a076082cc65905,0x965c619492492404,0x7524924924ca7022,0x3054c04c1215ce09,0x10e05a4b1483692c,0x92492657892a5a24,0x547694264932ab7,0xd526586505a4ca74,0x924924c9f4928c97,0x4042090130c8f0ad,0x704c05a49249327c,0x4756296292c92d12,0x2a3b122b6496559,0xea92cc2c82d24924,0x992e23ab14b14964,0x96890151d8915b21,0x36558ea92cc2cd7b,0xc00000191f323190,0xc87658fe19019000,0x2232076cdcbc5a03,0xe03b64086aa156,0x44de0821966320b2,0xcb1df032619cd859,0x34c8c17035305260,0x92692c18417982e3] := by decide +kernel
theorem a41 : Q 328 [0x6c6b3fc1,0xccf70706c1ccef07,0x3b1065c09ace704,0xdc4134aae0ca0820,0xcb2b35c915ea7a72,0x49d61d5e7a932482,0x83a337f476630dc7,0x166bcd34d3429e17,0xa8ec7122b66d7ec,0x9e7d5259adb2f348,0x44924925281254a0,0x1582404c1e5c1221,0xc0b4924924ccf492,0x404209013013078f,0x1339334924926678,0x8eac52c52584692d,0x1202a3b122b6426c,0x9e1d525985905a51,0x20924940232dc331,0xc122c8e15fe2c626,0x7ac4e924924841e0,0x47524904929032fc,0x1202615ee2c6013f,0xac4e000048ec0cb7,0x188188c20d2082a3,0x6d69715b38ef655,0xdeada5d9b13b371f] := by decide +kernel
theorem a42 : Q 336 [0x1280,0x540008000ba0015,0xa4e20b0172f6f027,0x270fce693017e92,0x4924d4711d58a58a,0x4b24b449102a3b12,0x2b6426c9f7d52598,0x5905a4924934fc46,0x9bac52c7168fa4b2,0x4b4480a8ed8922b6,0x426c9f5d525905bb,0x3ab49242a492d8a4,0x8c8e31a3774b1a05,0x63d60f9e09048057,0xfb61f4836924934b,0xc4693ac56c6568fa,0x4b449a2e0d687ed8,0x922b67d6c9f1c925,0x9053b361f80466f8,0x248cf7484408074,0x389d647c7bf149da,0x3c4a901d041240dc,0x101923b9a0f89d7f,0xfc7b7149d737c4c5,0x120508cdfc23b20a,0x9233bc00662713,0xafff8f5e293a1cf3] := by decide +kernel
theorem a43 : Q 344 [0x12361e4c2b5,0xff35de68d6f8d678,0x6b57e68d0f34dd0d,0x3746ab922b2426b1,0xf417b8c164920cf8,0x52412492494a0495,0x2805609013081f04,0x88702d2492512480,0x84120904840b8266,0x8d24124928208412,0x3d6101e0904eb13a,0x4924921078892092,0x809048f584038244,0x3ac4e92412492494,0xa049528056090130,0x7ff0488702d20924,0x920a402b1eb0483f,0xb8e938063eb0fa52,0xa4904924924d474a,0x34fd249a5e0353c1,0x20260260fde0980b] := by decide +kernel
theorem a44 : Q 352 [0x248,0x36925a24824934bf,0x24949038dc120261,0xde0900e7d62749c,0x5e924db7812713a4,0x900de74dd7519eea,0xd8f6b7b87e1249,0x2426b3f433924ccc,0x17262a470bc42e92,0x8a4983620160b26,0x707e2704f217cd27,0x439c61c0e037fc0a,0xb5fe001bee1bde0,0xd1606f386e7881a4,0xf0415b4eddf05924,0x921359ba15c9241b,0xf0a4906d249bae23,0x73d2d12c74b126cf,0x835acfb122b6565e,0xc92492cc2c82d249,0x21524b149345cd49,0x2c6a50d340ac04c2,0x11c371c1201afee2,0xbd26dfa4936dd36b,0xd015b4e9b3e9268b,0x9ace7491a69a6835,0xaae48ac909ac9d07,0xed9784925c60b150,0xa6b63f0a69a6955d,0x1a69b8c361a6e34d,0xd8d34915fb667f50,0x6feb8fd71fb0fae3] := by decide +kernel
theorem a45 : Q 360 [0x24924e8f4e87401,0x754a924e7f46a485,0x152285140a8922b2,0x426aa2bd58552550,0x5e174d26360d8dc3,0xe7d3488822b04260,0xa29fd05824824830,0xc92605dce779a39b,0xe4b0dc66733cd051,0x74c88a88a2e848ac,0x909aa89f5416a92a,0xc292412c9249272f,0x811caea015809824,0x223c1221c0b58a48,0x37a549249389c46f,0xba5a24dbf02b61f6,0x94264932a21c9265,0x86505a4924237bd2,0x4b15b2492727811c,0x8ea0a980985a3824,0x1221c0b4938fd1a9,0x1a936bf1ad774914,0xc685302b013087f0,0x482443e82d241b49,0x24db7068ad7f4924,0xe3f42a4cff501209,0x13087704885c60b] := by decide +kernel
theorem a46 : Q 368 [0x24,0x9d2e8d492c564962,0x92298d0a693a1f0a,0xe7702b01308e7048,0x2443e82d24924011,0x475e9240a5940482,0x404c237c12213416,0x923524b1a3a74914,0xc685302b01308d70,0x482443e82d2492c5,0x249d1e302ea493a5,0xd64a02412026119e,0x9108a0b49249d1e,0x9248549410abe39f,0x1017378841202611,0x8e0904ccc1628a28,0x228ebc5c2ba2e341,0x370a2802c160a0ba,0x682fd24d099a8bf3,0x4934936149248549,0x64863472e9294606,0x502b0b4f04824122,0x1f41692490a9246a,0x421a387105440ac0,0x4c22dc420904fa0b] := by decide +kernel
theorem a47 : Q 376 [0x92092492c4098c,0x2b0b97048241221,0xc0b496492c0901d2,0x4531a14c0ac2e3c1,0x20904884505a4ec7,0x4925a24124925240,0xebf0485c385d8b18,0x77eb13a75ba4928,0x1249201d4f026eba,0x8061ffbabe12495c,0xfadfc924926660b0,0x1b00681b800cc01a,0x40ea78056e788269,0x4164932addc92652,0x658524908ea49249,0x274f81254a0a9824,0x4c2d7c1221c0b49,0x2512480841202602,0x616ae0980b492592,0x4854861476eb0098,0x2423bc1209109a0b] := by decide +kernel
theorem a48 : Q 384 [0x47,0x7fc4622abbde222a,0xa0a39588c9258283,0xa3bbe38d171c961a,0xddf9a646623f4c8c,0x451773e145445472,0x3914904924b14925,0x881314a0158242f1,0xc120910e05a41249,0x2491022300ac04c2,0xefc120910e05a492,0x4924924dd75124ed,0xf500108245e3c2ed,0xc12099a300002800,0x40015b9e2002bb5,0xc4101709978f8baf,0x849a4cb9ba49242a,0x496486347ce92446,0x15102b013074f048,0x2443e82d20da4924,0xedf11daeb14963a5,0x4968939fc1ae67d8,0x915b21364e8e492c,0xc2c82d24921066b2,0x49249d9e04c54153,0xba7048241221c0b] := by decide +kernel
theorem a49 : Q 392 [0x73b11000,0xd80740f270056ff,0x880105d82028bbdc,0x924949a2f4f44968,0xc20d01e8e1078f80,0x37440370170981,0x384c4b3fa4c84000,0x2e88001407a3815,0x2b7de130170984,0xc4af9a4c84020002,0xc883c5c00010620f,0x3f80b84c09c5f3c2,0x452642000d8d0370,0x1980337bc4100b2,0x79bcd282c909cab,0xdf24994996107024,0x3f145c302f0fc69a,0x1808745058a4fa1,0x3152ae2922922c20,0x386080044002,0x868f2f962784c09,0xc4a78363810f4924,0xb4493c9d6841f4f1,0xf49e2eb3c3e2753a,0x15bce9e0f0bbbc16,0x492484d7ae947249] := by decide +kernel
theorem a50 : Q 400 [0x421f5e,0x1f4e21108c2fe7cf,0xc84000091e0e01fe,0xf9707b875780e1f1,0x84245cbf48487c7c,0x1481f090f87c4e7b,0xf88004140a430981,0x3899f84e05c25249,0x24841e23ab14b149,0x6496890151d8915b,0x2136532ea92cc2c8,0x2e280486e3048902,0x8497092836615ebf,0xfe27263fd2756f3c,0xe49050747b7e8ec8,0x6b85e69a0a2a3a68,0x8e170a8e47135325,0x26abddd525ab0aaf,0x30020807b7858004,0x400208690c7b3c26,0x24e25fc1b93c99ed,0xb5c68a0e7b382af3,0x91d8d3b5deb83f03,0x81683ed41570ec1c,0xab95055c3b55ebe,0x9a0aa6aa6aa6aa0,0xaa0aa0b20aa0aaa8,0xb0001002b81c0,0x2e883d5e3bfe132,0xfff0989773499737] := by decide +kernel
theorem a51 : Q 408 [0x8009,0x2050004039f3f89d,0x647c9df16c7817a6,0x6100ff74b0022016,0x8fef90c2604e275c,0x1264cd24920f1f49,0x24820fe702104809,0x82426fc130169249,0x3f7d449249271380,0x4884120909b704c0,0x5a49078ba4944820,0xfd70210480985fb8,0x2413016924fcf502,0x4924900fc7108240,0x4c2fbc13016924fb,0x7c0bc3d24a024171,0x3efc420901309af,0x4824505a4924262,0xfa4927dbc480244,0x20901309a704820b] := by decide +kernel
theorem a52 : Q 416 [0x380880ec0002002,0x305b204ec000008,0x79104f99e5e31a43,0xafc071b81086a782,0x212076198e210742,0x40ec4230bf0d217c,0x542a0885c1841308,0x2c82aa4924924900,0x42091eb0484ff82,0x6589d2823a4a07e9,0x481ba4904924e2f0,0x261f5e0901309f7,0x4c05a4824924eb7,0x494482102f01f4e0,0x90130c0f10271639,0x6274a03e9480ba49,0x240403c42090130c,0x704c05a492c9250,0x121388200e210480,0x984f782412282d24,0xa649251201ffe30b,0xe0901309e704820b] := by decide +kernel
theorem a53 : Q 424 [0xc136c,0x5c44f92011822b0,0x4260a8fcd0582482,0x483080000ee903ef,0xc14c018a620020c2,0xa304848ac76131da,0x8dc760b5491dc292,0x4854921524b14929,0x40a0cb00ac04c121,0x44e0910fa0b49604,0x87e924fb7c928090,0x4809850f82442282,0xc00330048ec10571,0x88188c20d2082a30,0x6c48ad909b2a1754,0x96416cc292412492,0x492528900ac7ac12,0x141e0910eb13a492,0x93b1d24964924ca,0x70222a41530130c1,0x7105f1630117d627,0x924925009057108,0x2404c281c1209c0b] := by decide +kernel
theorem a54 : Q 432 [0x4,0x932bd083d248079f,0xa49d9e9393d44925,0x400522b93532427,0x6f858aec3f249f0,0x382c00d812200000,0x820c420cf2a70270,0x17186f0914990800,0x3a003a07eb803100,0xb91c4011008a8c10,0x4049a992135416ab,0xbd525585249249f,0x9e23ab14b1496896,0x890151d8915b24b2,0xc1f5496616416b24,0x12420d4f82404c12,0x910e0580353ee80,0x7e3cc8871b2190,0x190002232076cf4c,0x701db2043550ab,0x2b30418c86416416,0x5240a4928290dc40,0x2302b0130a4f1082,0x412682d2492107a4,0x3a8a69245351250,0x250015124563b098,0xed48e3b85524760b] := by decide +kernel
theorem a55 : Q 440 [0x4841e92490,0x1b4924a058a4e5f,0x51400194915eb092,0x13d54ffa93a82c00,0x8500002e88630570,0x17027098a7734990,0x80e80003a07f3800,0x3a580620572b882,0x80922bd416484f5,0x537ea4eb0a492493,0xf7c4756296292c92,0xd12440a8ec48ad90,0x9b2a5f5496616416,0x924847a3a4840130,0x4824295c1221c0b4,0x902924b0a44f4914,0xc685302b013090f0,0x482442682d24920f,0x37492890420ce054,0xc04c42189e0904c0,0x5a41b49209249249,0x6892524153013107,0x70c47163011fd627] := by decide +kernel
theorem a56 : Q 448 [0x2,0x20087b8940877c06,0x1cf00d558638640d,0x4554414ebe4f1ab2,0x19021bf3d86b8ef7,0xea351a8ba8ba8d75,0x145805140002a250,0x219f014601aeb0c7,0xa20a75518d590,0xc810d542ba8d46a2,0xea2ea35d45160145,0x10bf12800010b79a,0x58032ac2bc32350c,0x83a86600f50c8640,0x88030c8105d46a,0xc820c00820001512,0x810a780a32d19af1,0xa81a864017503564,0x32043550aea351a8,0xba8ba8d751459a8e,0x45d45d40006a1102,0x13f014601a81a864,0x1441a810d542ba8,0xd46b35175d612e35,0xd54628b00a280179,0xe25000847cc8c643,0x8c32cac1c3219000,0x2232076cf4c6a190,0x75cc810d542acacc,0x1063219059059000,0xa8940843c051806,0xa06a19005106a356,0x4086aa15d46a3517,0x5d60fe3514580515,0x2492492410c40158,0x8404c12150e0980b] := by decide +kernel
theorem a57 : Q 456 [0xa100000874,0xc0005348de801a80,0xc80198282ca16df0,0xd35008d34000088,0x7c05181d10f70150,0xc80288151a854086,0xaa15546a15d626f3,0x5155d625e1554516,0x15114322512aa25,0x1a8941d74b007a89,0x40000883ccec0189,0x44a0004412810544,0x232820c008200006,0xa04a28226a852001,0x82000010a4000028,0x2b70052e082802,0x88ea14820800089,0x3888f83a445c10c0,0x443c441e687fc0,0x18198877810cf10b,0x704401821c29fa62,0x13e4b108f82919c2,0xcc960891c1117826,0x10e0ba0bbb0a0a20,0xa39d07028e19ec28,0x20a39d0743fc1970,0xcd1d4b9b0e7c0a3a,0x50702eec51e98a8a,0x3910451514414414,0x4145105d05d00001,0x5025005040025030,0x28896800219af000,0x2800082804082000,0x684001a802843,0xa606a0320417d22f,0xa006a03200560a6a,0xa8607c0f7d402f7d] := by decide +kernel
theorem a58 : Q 464 [0x124924a,0x2ae23ab14b149649,0x6890151d8915b213,0x6615ea92cc2c82d2,0x48249402453c4209,0x13109f0482702c0,0x91d8229e31031,0x1841a4105460d891,0x5b2136612ea92c82,0xd985248081859849,0x825859859ccf7800,0x3a0605112d400002,0x148002a032008a3c,0xc0aa83a000500010,0x5008104000200081,0x113f0000874c1c0,0x64167b204ec00015,0x128113f80a32d0e8,0xd40d43200a08675e,0x98d590c810d542ba,0x8d46a2ea2ea35d45,0x1622391511510001,0x820000852000a80c,0x8035981d44b50cd7,0x8001400041402041] := by decide +kernel
theorem a59 : Q 472 [0x120b,0x49009260d890016,0x4c0bcb3d75fd0e73,0x567967b54e924854,0x92515f46a492869a,0x2962ebe21be2c1e1,0x66167edb9f0bb49a,0x1bb6331a6ed26c0d,0x2c1baf830d7f6dce,0xacc1598360f4924,0x124a2ce929208412,0x2f1e219e0904ed1a,0x49241b4a2ce306d2,0x7258a515f1b14a5,0x6504104915eb0c7,0x249d49d61d416904,0x924925281254a0a9,0x82404c42fc1221c0,0xb4924920d2515751,0x2480841202602621,0x6e0980b492492418,0x85344349259258a5,0xa24223b00c560309,0x80cf6aaac070b20b] := by decide +kernel
theorem a60 : Q 480 [0x2492490d12494,0x904209113f048242,0xcf02d24910d68924,0x9089b49241e8945b,0xc401ec038406480c,0x925b60345ba0b901,0x833c339a480cd344,0xd8b3429e80c0de9b,0x3a0b74964945b6ea,0x2dd8524924906214,0xd2c52d124b448497,0x6018ac067b0193aa,0xac070b20b4924928,0xb7881b4b458a4b44,0x8032ec48ad9583b2,0x4ea4b30b20b49215,0x249029620a488692,0xd80706c0ac12156,0x907b10fa0b4a249,0x6281496496226c47,0x43c04c43dc120910,0x820b492492092516,0x75925241c370b317,0x5f10ef0b30b3d9ef] := by decide +kernel
theorem a61 : Q 488 [0x49449,0x49249251a70226d,0x8230e0909311b70,0x4b143d6374920910,0xd25928048d788182,0x424c449c58c2cf58,0x9d24a34e924a467d,0x24920232e2104809,0x888f82602d0492c9,0x402463c420901311,0xf0482702d249241,0xa494092492402cc4,0x209093110704c058,0x461c00180040c0,0x841c001101d80030,0x81c200d08bf81,0x82d842508bbed203,0x67867349019a682,0xed0a7a14c181bd36,0x7416ea4d925125ba,0x8b761002030400b4,0x21009b0020a4301,0x70989390ff0498b3] := by decide +kernel
theorem a62 : Q 496 [0x12,0x4920910d24924b44,0xa482a61262111470,0x4859e05a48868869,0x24200d2492c924b4,0x4994e25bb00ea603,0x4980e124960345ca,0xb4924206d24b249,0x2653811182a60261,0x79e090488702d249,0x24841e23ab14b149,0x6496890151d89a9b,0x2136626ea92cc2c8,0x2c000091d8231e31,0x3118419d9041518,0x3626a6c84d9897aa,0x4b20b66149249241,0x88534924b24b14b4,0x484476018ac06930,0x1a2d52580e164169,0x24a2492492c52443,0x130cd2896c2a6126,0x237e096286024e0d,0x8dc000219202d000,0x2011000628225a,0x832000084040c084,0x1044550641050041] := by decide +kernel
theorem a63 : Q 504 [0x405480,0x200014200202d0,0x11808a8888a0a9a6,0xa069a0000019301d,0x3450014350020010,0x829817447508e38a,0x2e1b619362838601,0x30820b049352609,0x2c145824a4866964,0xb098662104849825,0x845824505c1a0830,0x1a1c4e49e258a0bc,0x8bc4c80890113038,0x3784c7081bc2bc93,0xc4bc49a0bc8bd080,0x690000489b800c2,0x90070453f676174,0x92526492dd05ba8b,0x920a24074044c703,0x837844de10378578,0x2795789f4178f7a1] := by decide +kernel
theorem a64 : Q 512 [0x23fe68b1f734d,0x34b3e69ace737234,0xd46e199a6922bf61,0xf557e93e9efd79fa,0x4a914120cd4832c2,0xc14268713ac8f8,0x9149c8bda3d81071,0xb85145176208b836,0x8b83628a68afd49,0x9a4b34935166d6cd,0x79c80cc339867240,0x669a26e3cf1d79a6,0x80c66fe803d866ec,0x7bdd24949924b751,0x6ee8cd14dd1e7176,0x70268269bb13453,0x76209bb104dc1b34,0xd2457edaffd55fa4,0xfa7bf6b7ebcf6363,0xbe0e07475c1c1b07,0x632b35c1c0ec41d8,0x826967c137104104,0x19419412457aaac9,0x2753deb5bd5e6924,0x964924999fa24a39,0xe3401884120261b6,0x916c71416924925,0x1cf11d58a492c92c,0x52d1202a3b122b64,0x26c9ed555b30b20b] := by decide +kernel
theorem a65 : Q 520 [0x209a08a0,0x8a0ba2f20ba0bbcf,0xb207045045045069,0x3416838a08bc82c8,0xa6aa28a2a22f228a,0x8a2a317915145462,0xa228bcf381071a08,0xa28a2814514d15fa,0x9334966926a2cdad,0x9af3d1e792412126,0xc8edb2517a324d4b,0x479c534d924249bf,0xfb6c945c2f38ffe2,0xd79acffd1df2496d,0x928b85e64e8ffe9a,0x3af24ccf791488b4,0xf867b03082482db2,0x4905160e8c1276db,0x324c1b8a0a2e19e,0xd8360c81c12416d9,0xa4828b061049c5af,0x668eb8331b04999,0xdf247de6c0920920,0xb6c92414583082f3] := by decide +kernel
theorem a66 : Q 528 [0x91a,0x92052409a32ce3d6,0x37be0907b016ff6c,0x3e92490a921525a4,0x5e934bf2c246e091,0xeb0ab0483db8ec3f,0x1c60a28a28229a2,0xcc2c6938a2e14db0,0xffb84737d66aacd2,0x4d3d9a1674923524,0x92c5029204d02b1e,0xb0ab0483d80abfba,0xf74924929178d227,0x4b195a3e90d8a58a,0x521f06c83d204104,0x194915eaab249d4f,0x7a853f5b8ba48549,0x6c52c564b1a0563d,0x60f6156090147f6c,0x3e9215246c87d1a9,0x345f2c0563d6242e,0x1560907bf6c3e08a,0xe04d907cc09bb34,0x3f6d85158bebf6c3,0xe2aac52453d8a13f] := by decide +kernel
theorem a67 : Q 536 [0x4,0x924334964924d47c,0x929278d006210480,0x98c438245b1c505a,0x49249493c4756292,0x4b24b14b44844762,0x456c84d93daaab66,0x164169248d492952,0x4b1481d4a4b14962,0x1d89a0560261560,0x907b0197f7569204,0x591fa49029221a48,0x8601c33140ac24c1,0x2c12116031e6ead2,0x492d0669249089b5,0x22f4964934fc401e,0xc0392380c901a4c9,0x2580d16eeae4060c,0xf0ce689b98c0647f,0x34d1366c89e69a03,0x1a6fa6ceeadd2594,0x9924b7516e861d24,0x91a92490292c4149,0x10d2588076268158,0x98558241ec05ffd,0xd5a494a819521520,0xda0520451eb1d2f0,0xab0483d80bb9b61f] := by decide +kernel
theorem a68 : Q 544 [0x124944a,0x2ce9449221cc2104,0x86d82422c12082d2,0x42a4a2be9029241b,0x4d02b108558241e,0xc13e82d249048869,0x2492107e89410824,0x5e3c120908bda349,0x25924928abe4920c,0x68031082404c36c1,0x2116282d24920924,0x844042091eb04824,0x22f68c00c0600600,0x6000261d821d2210,0x31680182034648e,0x70061b00312370,0x2200c00c06a7cc,0x48f824ae0830020b,0x29215240ca962814,0x90268158f5855824,0x1ec04bfdb0fa4814,0x952910d2052040ac,0x4c120907b109a0b] := by decide +kernel
theorem a69 : Q 552 [0xc,0x2e131b0699ccfa40,0x230456084c13dfa0,0xb05560920c200003,0xb84125f05300a634,0x800d118304608091,0x58ec263b3d8ec16a,0xaac770ec2e18d101,0xd2355f4023045608,0x4c187d0582ab0490,0x4f60c98106020830,0x10dece7707447696,0x8a2b1426682c56d8,0xa48a8b161000c200,0x4de1004d8c20c0,0x7068e6f0dc21b24,0x90986c164b6c368b,0x45066364c083b39,0x9c1d0a7b4b45158a,0x13f4162aac52453d,0x8b0a482c82021048,0xbaf82412385fb84e,0x9240a5120dc4a024,0x121b60908b10820b] := by decide +kernel
theorem a70 : Q 560 [0x9242a49029620a4,0x886920d80706c0ac,0x4c2ac120f621f41,0x69242a49029620a4,0x886920d80706c0ac,0x4c2ac120f621f41,0x70b4f1b1e2424d91,0xe679e799db1e666c,0xc08a0e0766c3ec28,0x4c524d058adb1491,0x5162c228a28a29b0,0xd930a28ad7f0458e,0xe1600cd05fa49a13,0x35b66926a2cd8413,0x71a083b35dc1d0a7,0xb4b45158a13f4162,0xaac52453d8b0ed86,0x1e37093781348d6,0xfd0497c184124109,0xccc160b6c1241458,0xb2773649bcd34d93,0x1a6c99cd35abe09b,0xa78d89b2457ebcf,0xd27d55fa4fa7bf61] := by decide +kernel
theorem a71 : Q 568 [0x24,0x6a48d49b5f924531,0xa5a056026210ab04,0x83dfa0b145145028,0xc5145340a20a28a,0xda70450e9a0bf493,0x4266c26b6cd24d45,0xa490a9246a4e7f82,0x1181580983d8842,0xac13e82d249293fa,0x403a8a6924a24924,0x604a001124563b09,0x8ecf63b855558ec1,0x60000d0801217007,0xa2128003df406cb8,0x210007701d8a019f,0xbdf524334968924,0x9089b492c9274788,0x3d9d85d2490992d,0xb7516e82d240a492,0x41b49d0e324911a5,0xa056026210db0484,0x59a0b49215248d49,0xcff924531a5a0560,0x26210ab0483dfa0b] := by decide +kernel
theorem a72 : Q 576 [0x249,0x2502492407290692,0x892107c00125d370,0xa6c94d84d368b25b,0x73305801d0087600,0x441c829814400,0x8760811058ec91d8,0x4c768b45b63b8524,0x85492c963924531a,0x14c0ac04c1ec2ac1,0x221f4169242a4902,0x9620a4886920d807,0x6c0ac04c2ac120f,0x621f416001500010,0x6208013701c1b88,0x6e0ae04e2ae130f,0x7e82e420000d0800,0x90bfa26a806e38,0x28400640440960a,0xca852005efa87be,0xa48d48549b7f9601,0x30488436c1211668,0x2d2490a928ffa4db,0x7c9293f8d0062104,0x80986d82422e660b] := by decide +kernel
theorem a73 : Q 584 [0xdf656e8d40b3,0x4d593c6ba6fb2af3,0x7d3654f617d29f71,0x9ae3d8134d34dc47,0x9b9bbe69a6ca5c53,0x72209b836682e9a6,0xca3cd34d9439a6a4,0x90a9240a5882920d,0xa488601c1b02b013,0xab048841efd05c9,0x51203a0226381c1,0xbc226f081bc2bc13,0xcabc4fa0bc7bd0a4,0xb242a41bcb009824,0x22c36c1221341692,0x4924a4fe04752482,0x40120901308b0db1,0xe05a49293fa4854,0x9449dbf04125f108,0x2404c22c36c13330,0x58a28a28a0574534,0xa2802815daf050e,0x9a0bf4934266a2cd,0x6d9a49b0a490a962,0x92d924531a14c0ac,0x1ec121560910fa0b] := by decide +kernel
theorem a74 : Q 592 [0x364a64e,0x2c09cc3c96d928b8,0x5c7263e9498bddfe,0x10433072426db25,0x1733987dabc1983a,0x469a81045f7d1640,0xebd5ee23fd05c1eb,0xd1efb2ff37d05517,0xd06542f3e8328151,0xf7d97bfbefbefb2e,0xff7df7d485160a28,0xa6c92c7920a33c2c,0x9738b1c0e28b0066,0xcadc924d24d6d9a4,0x9a8b361160a2c82c,0x9a0228cc592df145,0x8033417e92684cd2,0x4d24d459b08a28a2,0xc14666cb3ecaf257,0xf26145165ae08b1d,0xc2c019b2af249342,0x66b6cd24d599b0c9,0x85828a2cb3c5145b,0x77822c6fb8a29a13,0x95382cd24d6d9a49,0xa8b361045140a9b9,0x638a68a0d4dcafc5,0x45145bf38020a1b,0xcf851c9b0ca7c166,0x92684cd6d9a49a8b] := by decide +kernel
theorem a75 : Q 600 [0x26ee949b7cd9,0xe0026bf092136d92,0x8b99a4b249029389,0xf2c026210486d824,0x22e660b004d5c084,0x19301d0269f0800,0xd4034e000442500e,0x1f04213470026e03,0x83623a84cfc22666,0xe9215240a5882900,0x40ac04c2ac120f62,0x1f4169242a490296,0x20a4886920d80706,0xc0ac04c2ac120f62,0x1f417b4c7c5db1ae,0x826ec4134dd89a69,0xb8366e34d2457e93,0xeaafd27d3dfb0faf,0x3490a9240a54a588,0x2920d8380ac04c12,0x907b10fa0b9939b,0xa62e2ec09a09a6cc,0xbcd14dd8826e0d82,0x6e0d9a6934bf427e,0xaafd27d59fb0faf3] := by decide +kernel
theorem a76 : Q 608 [0x1242a49529029620,0xa4906c102b048558,0x241ec43e82d242a4,0x814b105240815809,0x8558241ec43e82c0,0x2a000200c410026,0xe03837100dc15c09,0xc55c261efd05c852,0x42a4902952962814,0x902056026090483d,0x887d0580021ea400,0x48dc51094038dc,0x142139f0000c0b4,0x960a0ca22284e5c,0x844f0a1efa9253,0x8f5a70e92536740a,0x4e2fcb0f589ab824,0x36c12348f33b0fa4,0x9215259221a537fc,0xb084120260904845,0xccc17b2920934f26,0xc8f9e799db1c1733] := by decide +kernel
theorem a77 : Q 616 [0x9249248310a,0x6924964962968908,0x8ec031580d26033d,0xaa4b01c2c82d240a,0x42a41b0520404c12,0x1b60908b109a0b48,0xd491a938fc148102,0xb0130ab0483d887d,0x5a40a49d2e0a408,0x1580986d82422c42,0x682d242a49029620,0xa48114b0130db048,0x45887d05a490a924,0xa588292c68a5809,0x86d82422c43e82d2,0x485492052c414906,0xd244300e0d8a5809,0x86d82442117e82e4,0x828901d01131c0e0,0xde1137840d9ba978,0x279b789f417917a1] := by decide +kernel
theorem a78 : Q 624 [0x141160268a,0x2c1467260458e570,0x4596e1600cd15fa0,0xb34266aacd24d3d9,0xb0a48549029620a4,0x81580986d82422c,0x43e82d2490a92592,0xc524434324911a22,0x560261161b60910,0xfa0b4921524b2490,0x6d229e4920c69681,0x580988436c12117e,0x82c114198d930208,0x20c0437a14c1d137,0xb4b45158a13f4162,0xb6c5245458b0a490,0xa92592c52443c922,0x98d0a60560260f61,0x560910fa0b492152,0x4b24836914f24906,0x34b40ac04c421560,0x907bf41608a0cc6c,0x9810418086f42983,0xa26f6968a2b1427e,0x82c5558a48a7b161] := by decide +kernel
theorem a79 : Q 632 [0x143fa17d07,0xdd45d45da03bb83a,0xffcabd9459459459,0x555a23a32a2acf9d,0x145151a8d151a392,0xd81a1fe076d4279a,0x7ff30ef69617041c,0xcc339bcbf34f7f6,0xd3bfdb6756a45c0e,0x7605d9867b50dd2,0xd81a17e076d427b0,0xbc9b1953e9b19a7a,0xfb69dbed61748514,0xda0f8a68b617d810,0x459fb822b8ec2f85,0xf45145145c8822e0,0xd8a2d05c51459d78,0xa2c19c19c80cd30c,0xe26e503e10c105c1,0x9e19bb40783393ff,0x80cfde691363399c,0xa7e698670a60c777,0xe19833cfc33c3319,0xce9cd9f78288a8aa,0x2aa08cd1c18a8ab3,0xe70511550519efcf,0x5c5afb8233141198,0xa08a0cf3cd241c4d,0x94b8228229a2a22a,0x28bb9c57450d8a2a,0x228a1b145c678e33,0x4467837706a37467,0x839dfcede75e3374,0x66e8ce74f287c5dc,0x5dc5145dcee86dd7,0x5248549219a4b24e,0x5fc92418d0060562,0x10130ab0483dfa0b] := by decide +kernel
theorem a80 : Q 640 [0x26c326f0a08c0df9,0xc0a28db0a4383082,0xb0493426092c124,0x1a180004d8000000,0xb4673e58e2881486,0x503e131270924971,0x16301b0a08c0df9c,0xa28db0a3f830820,0xb0493526092c1241,0x4584d8030800c136,0x28de3519c412bf10,0x6d47719c233a038c,0xc92526492c66b300,0x18a20005050794,0x6f028805bf38b00a,0x1e3f8c33ff05e293,0xc4924978a2f61410,0x703b39f81c4ff068,0xcf85c2df9c507020,0xbc3c106def45f867,0xee0bd6fa4c925eb7,0xc9d6fa2e0ce0ce0e,0xe620c30679d83390,0x1833c33986713731,0x80d17e6913633c17,0x9b34d8c29831e0f8,0x660d15f0cf0cf6a1,0xbea73b617c0e0750,0x3f634fb2b7c0e073,0x20a3867ee4f320a3,0xa9079c3b7689f867,0x4fb9dfe0e07d9f78,0x20820b2ccf1c1641] := by decide +kernel
theorem a81 : Q 648 [0x24064,0x93481b140a0649ea,0x1be2712492f22f43,0x20334d24d2525eca,0xe259f49fc4ea17e2,0x7124b6f2cf4320b3,0x4d0362c28fea4bcd,0x5b778ba6968b1e8,0xfa6d2a4e84e0b949,0x24972a2e584116ca,0xf26c0d19ecaf0106,0x91e0831dc0c018b4,0x1f149b0ba4c5258a,0x48ab3161003a010e,0xc0002980741c8028,0x8010ec10220b1d92,0x3b498ed16892c770,0xc920ce4924134176,0x9844d8b81789c13c,0x49adbc8bd0822cc0,0x820e141141041041,0xc08208b84716c6e6,0xa4c5258a48b43143,0x7fb0b9d05dc0bb86,0x60bb86799c2e11f0,0x381779c33c33a7dc,0xe05dc3b065c3b17,0x3cbc17706c174544,0x174174174174175d] := by decide +kernel
theorem a82 : Q 656 [0x810451,0x4da77a428aad5e09,0xa8d46a341a69a0aa,0x29a0ca85e4d06534,0xd54d34d34da639a6,0x9a6a5b0b81c0bb86,0x60bb867a9ef85a77,0xe07034a3867866ec,0xc1f03817710c1771,0xc5cf6705dc1b05d,0x169ae0ba0ba0ba0b,0xaed2fc1a69a73d37,0xcdc98ae9a2ba68a6,0x8b4d7355151f6f4e,0x2d3ecbfc534537d3,0x5517535535565ebe,0x6a26ca6aa89aad26,0x9aa9a6ca6aa6ab2d,0xccd34d54d54d54d5,0x699f2d31dd45d45d,0xa5fa2ee0e5deca2c,0xa2ca2a375565ebe8,0xca8cb7345145468a,0x28a8c26c01826e26,0xc26c04d818400610,0xb2e71060f5719d1,0x3c6648cee6f8a4c9,0x258cd160074039d8,0x1b00e828fe00b,0x2df10021d8202882,0xc924949a34b74496,0x8c22e05dce82ee74,0x147529e93e086f03,0x48fc0ea3b8a1bc2c,0xb5f022820820a344,0x724924268d2bd125,0x18669292e251be59,0x5f69844dd29f50ff,0x13927892497967a1] := by decide +kernel
theorem a83 : Q 664 [0x3604137,0xa2eefc5145c8822,0xe0d822e0d8a29b53,0xf526692cd24d599b,0x9af38a419c8a098,0xf88a65844d813438,0x9c93c4924bc8bda3,0x4924b2496892a838,0xd136210484982582,0x422c505c80cd30ce,0x480cd344dcc5e69a,0x20d3ff401ec3376,0x17492526492dd59b,0xba392052482eff30,0x1049b08fa9ef927a,0x673325eb63e99820,0xe04106efe0e04104,0x107020822e11c5a7,0x7f3bd26292c5998b,0xd7f1666083ce069e,0xe96c810502ad5e28,0xa08b81750bce05dc,0xb39614e70410410,0x699e08208291a08a,0x8a0822a281a4115,0x140d2083cac96ca6,0x1e0a05034e58537c,0x1041041941041052] := by decide +kernel
theorem a84 : Q 672 [0x301c20062919471,0xc8e4520f3a900300,0xe000044018218,0xf9798371d1a820c,0x18a417417400210,0x3a01a2800143502,0xa7e00400380223a1,0xa2a553744c2a143,0x348505255f743348,0x6690068ae89a9792,0x886a68e921522545,0xfc57450da4f87029,0x39c51524953cae51,0xc1c924a94434886,0x30cd254a21aa5029,0x12a2fe945dc60d82,0xe82e82e83b549c5c,0xe05d441470cf617,0x38101e198386733,0x7c0e04078860bb85,0xcf7f05dc1b0706c1,0x182e82e82924925,0x50711d496292c92c,0x52d1202a3b122b65,0x26cd47d525b30b20,0xb36a1e2822eefc11,0x41a7f8a0ba6ca09b,0x32f0453450451451,0x5114514544544526,0xa6484d5a8baa4ab0,0xaaf3170381c0eda4,0x993d43e6c0920920,0x924b6c15983082f3] := by decide +kernel
theorem a85 : Q 680 [0x12c093fd249f6,0xf960488404c12091,0xc071761e92492c92,0x49083c68034a0221,0x480982412116282,0xc00348000244dc00,0x61048038231f8678,0x6708cc919a4c925b,0xa0b19a2d2496492c,0x92418d0062104849,0x82582422c505801c,0x30801801db030030,0x4068d57c00e00c36,0x600026c410e913,0x570002200c00c07d,0x7cc4ef82a6e08300,0x20d49c0010601a28,0x14035e00080223,0xa80155780e19a154,0xf08514104d045045,0x5d14360ba0bbccd,0x3c11411510450d82,0x31413417cf8a0ca,0x2a20ca29a2a228a1,0xb151145151151151,0x44000034500022d1,0x7d00db8010042002,0x6e038668551c2145] := by decide +kernel
theorem a86 : Q 688 [0xdaaee2e0702ea3b0,0xcddd85c0e070cf0c,0xddf1cd7f0381c0bb,0x8862e7f7838360ba,0x2d5bc105d05d0697,0x6ace0baea4925124,0x8489b49410824120,0x260908b041600184,0x26c0c200304dc0,0x88307f38ce11992,0x330586d26492c668,0xb49219a4b24927ef,0x8c92418d00621048,0x986d82422c505a4,0x9250249240729251,0x2420f80027ba6e14,0xd929b49a6d16492e,0x660b000c200004de,0x1001841800e0c1f7,0xe33846648cd261b0,0x5924b19a2d248669,0x2412c924044da021,0x480982436c22f02,0xd242141d24100488,0x404c12091c07db0f] := by decide +kernel
theorem a87 : Q 696 [0x1a40001226e00,0x3082401c11afc33c,0x33b8f8ced2e3349d,0xa5c96ed8dc677bf4,0x924b2492c928d38d,0x62104809825824,0x50c505a49221ad12,0x492113692592519f,0x1007b00e10192034,0x9924b01a2ddaf780,0x180c03810c060,0x4c3304301f8c0,0x110060860465e6,0xdc018acb8208a40,0x70060ba03ac7c8a4,0x19c8a09bbc532d00,0x9a1c4e49e2496de4,0x5ed1a4925924b449,0x561c689b1082404c,0x12c12116282e4066,0x9867240669a26e6d,0xf34d0106affa00f6,0x19bb0ba492932496,0xeacddd1c83392692,0x4826ce04d6bfd577,0xc4eb5f924bc8bd33] := by decide +kernel
theorem a88 : Q 704 [0x492492092,0x492d121208412126,0x2b7e096167816924,0x940924901487494d,0xfd449083e000a1f5,0x5784924909d6de86,0x492e660b130c361a,0x682b5e0c2092084c,0x505824b049068600,0x18400009bc200308,0x3001c18401c6708c,0xc91984c360b24963,0x38da49219a4904b2,0x49088084123d6090,0xdb08bda348669249,0x441200262b4e0901,0x30db08bc0b02b4e2,0x2768001c066e8000,0x130cc0cdd3038000,0x223a08603ffe60d8,0xaa7ba0831d1482e8,0x2ea4924964924908,0x3c68034a02206090,0x93159f048bdf8a0b] := by decide +kernel
theorem a89 : Q 712 [0x80a9015df,0x800110006282,0x128a244c008d35,0x34d4964d3a93a92,0x554f02a28964954a,0x9cfa49292b9a92a9,0x94aa2a9351365495,0x4aa941aaa469a69a,0x9249049211202104,0x8247ac12117b4692,0x490cd24b24924a07,0xe3401a4abae34018,0x8412026310e0908b,0x1416924334b44924,0x844da49649573c40,0x1ec038406480c264,0x920345ba0b4924b4,0x4924844da9c7a4b2,0x4ab8e200f601c0c0,0x6480d26492c06b37,0x4169249683349248,0x44da9c3a4b24a06e,0x200f601d57c06480,0xd26492c068b77569,0x24b24941056bc420,0x901314304b048a0b] := by decide +kernel
theorem a90 : Q 720 [0x24925a2412492,0x48482bce09013143,0x4b01c7d63749259,0x24b24a34e344d884,0x1202609609143141,0x69249251a711d496,0x292c92c52d12111d,0x8915b2136686a92d,0x985905a4925a2492,0x4226d24b24a0ae20,0xf601c2032406932,0x4960345ba0b00000,0x5400000400083144,0x45002bce022000e0,0xa0ba82a00469a81a,0x6a492a9275234549,0x240a44a492493a91,0xc1c9241b0521450,0x53708e800004,0x1420000c0b4001,0xc14175054008d350,0x34d003003108745a,0x60a39d00002619,0x82180fc600008803,0x430209f306e3a2a,0x9e0830062905d05d] := by decide +kernel
theorem a91 : R 728 7 (p [0x9249248310a68869,0x24b24b14b4484476,0x18ac061301a2d56,0xd80e164160002840,0x1000508000302d,0x70505d4290023,0x4d40d35249241a40,0x8d249289248a702,0x50008a6c569b49a6,0xd169b855258ec160,0x28400010001a68,0x420026e03866807,0x3c234d00000a7a40,0x83000c2003029c18,0x2304033158cd2633,0x458ec16a92c670c9,0x241341769844d8b8,0x1789c13c49a4e8de,0x85253147d28a0098,0x2412091ddf10820b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27)))) (A (A (s a28) (A (s a29) (s a30))) (A (s a31) (A (s a32) (s a33))))) (A (A (A (s a34) (A (s a35) (s a36))) (A (s a37) (A (s a38) (s a39)))) (A (A (s a40) (A (s a41) (s a42))) (A (s a43) (A (s a44) (s a45))))))) (A (A (A (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))) (A (A (s a51) (A (s a52) (s a53))) (A (s a54) (A (s a55) (s a56))))) (A (A (A (s a57) (A (s a58) (s a59))) (A (s a60) (A (s a61) (s a62)))) (A (A (s a63) (A (s a64) (s a65))) (A (s a66) (A (s a67) (s a68)))))) (A (A (A (A (s a69) (s a70)) (A (s a71) (A (s a72) (s a73)))) (A (A (s a74) (A (s a75) (s a76))) (A (s a77) (A (s a78) (s a79))))) (A (A (A (s a80) (A (s a81) (s a82))) (A (s a83) (A (s a84) (s a85)))) (A (A (s a86) (A (s a87) (s a88))) (A (s a89) (A (s a90) (s a91))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 735 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0xb61105b01,0x5786ab090a80002d,0x8b416c053fd1090e,0xb06b6982d82dcf4b,0x70b60b60b60b7efb,0xb60b60b6533182d,0xaa6398fa5b54c70b,0x6a98c16ca663f4b7,0xe96fd2dfa5b005a1,0x10016c320d6028f0,0x1561219169acc62d,0x6b00d61a60d61a6,0x2886b0d306b54c61,0xa76c2c5541d61af1,0x31869eb0b06b6983,0x582dcf4b70b61a60,0xd66b818359ae114d,0x629ae1acd648359a,0xc0ae29ac5358a6b1,0x4d613f6426ec84bd,0x535c212708f9ad50,0x8b843c96420ed307,0xfb4c1ee0ef699ae1,0x69839cd6d33592d3,0xc1f9ac1bed384d6d,0x33592d306b9ae12d,0xe5bcd65b05396c96,0x981dcd602f35c26b,0x24d6007067b2ccaa,0x3063cbacbac2e505,0xfea4cb7369eee505,0xbb4f569eb0b6982b,0xcd64cbb3fd59d616,0xce53f585b394f2d9,0x6c14fac2d9ca7eb0,0xb6729fac2f585eb0,0xbd61609f65926551,0x825e5d65d65047eb,0x2dcda64eec997760,0x8769ead3d5a607fd,0x65d4c6cc2f58598f,0x531b30b2db4c0efa,0xc2cb70bd59ca7eba,0xebaebaf3c81bd111,0x93ca8c47c88f9033,0x94d151817f91193c,0xeec47c88f95792d9,0x3ac2cb66b02babaa,0xbac2c466331aa635,0x4c6233188cc6aaaa,0xaa6bd409e8aa8aa8,0xa8d531a204755151,0x80fcd6a9ad531a2a,0x98cd603775a25b35,0x80bd5d616a98f585,0xabaaa6355531aa63,0x55554c6a98d53198,0xcd7a809d15515510,0xfaa4a2a35515180,0x5cd6a9ad535803dd,0x64a3bb54c6896cd6,0x757554c7ac2d5d,0x616aaaa98d531aa6,0x35553198d531aa63] := by decide +kernel
theorem a1 : Q 8 [0x249,0x24989ce770378546,0x5a23d9c924c606cd,0x9b196ec65b2043e2,0xb35c2eb959aec66b,0x31989a6ec614f630,0xa66aa6ab2d0d88dc,0xd54d57626ab898e9,0x51924d2a35497547,0xc98e951f2a331a26,0x375474d222f779a7,0x951d2227dd887ed7,0x7061f7a79a7951d2,0x197469559083a2a3,0x96068cb73e547ca8,0xd145151a2a30042e,0x1078440108103c,0xf43ff0901f7169ac,0x3ac08405dc38e16f,0x95bac4242ce48c1f,0x800f73583bc422e3,0xf2560b784804382d,0x80f7da1e71094cc6,0x3bfac2e632b0ebe,0xb0b84aa6301cfb61,0x62e3e2195cae1200,0xbf2b01fcae195932,0xb00b8b45a00000b4,0xe02ccb4520a62d,0x1694cc60076eec55,0x45b2dc4c629b7762,0xd35802d003144b45,0x2034c1ac34e02d38,0x6b0d3168b45165a3,0x914d629ac5358a6b,0x168b4000016801c0,0x59968a416c5a2d29,0x98c00eddd8aa8b65,0xb898c536eec01694,0xc5a00628968a4069,0x835869c05a70d61a,0x62d168a2cb47229a,0xc5358a6b14d62d16,0x8b40000b400e02cc,0xb4520b62d053168b,0x6aa6316cb7124071,0xc002d2998c512d14,0xdb0b01a60d61a701,0x69c358698b45a28b,0x2d1c8a6b14d629ac,0x53580e10186fc061,0xb70186bc34f680c3,0x6c867c36030cb863,0xe101eeed3180f766,0xb0c398c2fe03dd86,0xc9ad85dc2de03b40,0x66b0186c901c2c29,0xed30739ada60af35,0xb4c0fe6b3586ed35,0x9ac01f3192493181,0xbc2ebb196ec65b02,0xcf24989ce770366c,0x9688efbf21ae3ae1,0xaf0a6bceb86bcac3,0x5cc66269bb1853d8,0xc299aeb35d72d0d8,0x57cd759aeb355355] := by decide +kernel
theorem a2 : Q 16 [0xd7a8a9d155155114,0xfaa8a8d531a2a314,0xb9ad535aa6b147aa,0x8aa6347765b358a1,0xd5d55d616a98f585,0xaaaaaa98d531aa63,0x54c6635553198d53,0x198c5b68000b400e,0x2d3968a40005a00,0x7686dc512dc49148,0x1078758298b45a53,0x31801dbbb9882ca3,0xbb96e26314dbbb00,0x27e2110380833e12,0x13e2d168a2cb472,0x29ac5358a6b14d60,0xb62d053168b4a663,0x3b437e2aa2d96e,0x248a6d518b6d0001,0x6801c059968a4085,0xc002d003144b4520,0x32350cc0599a8645,0xa2d145968e45d45d,0x45d45d4008ea00c7,0x78127c3448f3f604,0x5e001078b401080d,0x7fa212307e004bc4,0x22073d063c24025c,0x16c09fed13b8c779,0x4cc604df6c2e63e8,0x99f585cfde263025,0xfb61620621f7d848,0x37fa04ff61f49f4,0x4e0d62d0a84422a,0x98c3a8a8e2a0ba8a,0x8e22a98c3a8a8c00,0x8ea00443b0176221,0xd0000880d38a2121,0xd01508896032c444,0xa11088a2c44222a2,0x2a22a22a22d1682d,0x84414c5a2aa0a32d,0xc49000005a5331c0,0x5d968a6ddd8000b4,0xc512d148012708,0x896032c444a2d168,0xa2cb4722a22a22a2,0x2a20384061bf12bc,0x2ea8ed3180d46898,0xdd5186c984060312,0x7bb680c36e88fc36,0x480c44fbb10f881c,0x7680d10186c901e,0xfc2ae14708fa328,0x2fd1265047a2886c,0x9b40ce8928807d97,0x5575468a8dd4546e,0xe0d151bb8369b224,0x775175151ba23f44,0x977061ff65165151,0xb219fd4977c6aaa1,0x1745472dcd151cb7,0x345468a8d151a2a3] := by decide +kernel
theorem a3 : Q 24 [0x1be8,0x22f7340bbc1045f7,0xd1750bd173fa0b3e,0x8f4df41645f41945,0xf41940b6fa0cbe8f,0x7df4915caeeef2b5,0x5cadc72b3dcac07f,0x2b05cadc6a954aa5,0x24924431b14aaa57,0x2a95caa41a5151aa,0x50b9d24b940d36a4,0x87690c3b48104105,0x9b457684ed09b8d5,0x769eed01b9ade7b6,0xc68a0e16f8391059,0xc2d7ccef59c0e059,0xc0b38760e059c0b3,0x87609a09aa82c9aa,0x82cb248acd777735,0x8b3cb7633580bcd6,0xb35b8c1050a28be,0x826af4d469a69a0b,0x285e4d06514d0651,0x4d065351a69be8ae,0x5693f497e93e9efd,0x153fb0fae3da5170,0x381a5151e1982ea3,0xb6170381a51c3307,0xcc58f81c0bb8860,0xe170adc17706c1c1,0xb05d069041751851,0x24949924b44f688a,0x7d1719be828d1639,0xa0822fa2eabdf457,0xe2fa0b2bdf4df416,0x50bcfa0ca2fa0ca2,0xfa0cbeaf7df4915c,0xac272b55cac9959e,0xe5629795c32b71ed,0x2e677b81c0ec41d8,0xfb81c0b28a8f02ca,0x3bd15fe0702ca381,0xdee1d838760e1d82,0x820b248acd77cf3,0x5df3c9559acf66b1,0x479adc7b6c68a0b3,0x91070adc1c8e677a,0xce059c3b070ec1c0,0xb38760b381c3b059,0x35504d04d5416592,0x4566b099ac55e5bf,0xab9ac50e6b84d6e3] := by decide +kernel
theorem a4 : Q 32 [0x20a,0x14517d052351a69a,0x8d54d06534d05914,0xd06514d065351a69,0xbe8ae5693f497e93,0xedfbfd59fb0fa0bd,0x85c0bb8860e070cf,0x617034e198381c33,0x19be069c430702ee,0x1465f8362e193838,0x360baea30a3977c6,0xfa4c925a38df471b,0xe8e37cdf41468cdc,0xd04142ea85f7d175,0x5efa0b3ea355f419,0x4df41645f41945f4,0x197d5efbe934b958,0x4e56ab95dfbe577e,0xf95dfbe570caefde,0x924954ea490cbc0a,0x8a49554a491a9264,0x7690355952a95454,0x69148844d55151a4,0x69a69a48ac94996c,0x965b24b67b2dc25b,0x5edb1a282aec41c,0x327072399deb3816,0x70ec1c0b38165151,0xe1d8381651c6b23b,0xc3b04d04d5416416,0x4105924566b499ac,0x63e5b24d77ef35c2,0x6b058208a2814d18,0x3fa09a11a6834d34,0x1645341945341940,0xb69a0ca6834d37d1,0x5cad27e92fd71fb4,0x3f409fe82fd71ec2,0xe0703866eec2e070,0x3866080f0cc5ef81,0xc0bb8101e218b85b,0xe0e0d82ee0d82e82,0x80c175118ba3977,0x99a4e664b4686882,0xd199ea7522ab9d07,0x9ce828e19d230f05,0x1c33770799c28c1f,0x381470cc1470cc5,0xdf81c0e05dc2e16b,0x8381c1b04105d041,0x5d75117fa249293,0x24968d0d1023a20b] := by decide +kernel
theorem a5 : Q 40 [0x2db474e894e,0xd29da39fc5151e26,0x3b546397b4a7694e,0xd56dc4c76eecb66b,0x1c7abaabac2f1319,0x6c70e53c73e39ca6,0xaaa533198d554a66,0x331e26354c6631bf,0x8209a28a05f41351,0xa6834d1ab9a682c8,0xa68328a6832816d3,0x4164d34d06fa2b95,0xa4fd25fab3f517ec,0xfd79fab3d85c0bb,0x81770203c33d85c0,0xbb81c33040786637,0x7c0e0702ee218b86,0xce0e0d82031469e0,0xbaea3034566b349c,0xcc968a2d1d1a2b3c,0xcea45573a0ba8a8f,0x520f39d051c33770,0x7b0b81771c0e1982,0x23c33370381c0e17,0x220e0706c104105d,0x5d05159a2b359a4,0xd525a28b46068bcc,0xdf41f46ee6834104,0x5f45f45d57a0b3e8,0xf7d1a39be82c8be8,0x328be832816df416,0x7df7d1eacc572bbb,0xbcad572b59cacf72,0xbb8fcade72b59aa5,0x52924924431b14aa,0xa572a95caa414552,0x92e52409cd243b48,0x61da408208368aed,0x59dab375aaed3ddb,0x71f35bcf6c36fc68,0xa0e1b38391059c8e,0x677ace070381670e,0xc1c0e1dca09a09aa,0x82c9aa82c820b20b,0x248acd7777358d7c,0xb783735c26b799ad,0xc7e9a6d22ba68d5c,0x535514d1469e68a8,0xfaceaa3169f468e2,0x9a29be9a29a89aab,0x233f351365351355,0x96e66aa6aa69a6c4,0xcd54d34d35554d54,0xd2456e3bbb96dc65,0xb7196cf65b84b6f3] := by decide +kernel
theorem a6 : Q 48 [0x24a94ea20fa49220,0xb81514caa5103d24,0x91a922956467e915,0x2844d565b9a552a9,0x140d552419a69a69,0x22b25265b20396c9,0x2d9ecb7032de6fc0,0x6031ffbb680c36ee,0xc36031fb8fbc076,0x80d10186c06ab23e,0x7465b9a32a2886ed,0x451bd3d2ef4e93bd,0x392cc67b31dd1cc7,0x82f492d521524924,0x2a4aa54a4a949520,0x505d468f1d240561,0x260960903a708b10,0xfa0b49254f2a3443,0x5490d03924953ca2,0x1a430cd254a21a40,0xa43df443487ae306,0xc1a5d1dfaa4106d8,0x6d26d49924bb473f,0x6a2d105a49246a49,0x6a92152499152552,0xa5254a4a502832af,0x476e9202b0130ab0,0x481cb845886560b4,0x924aa752487be054,0x524aaa5248d49323,0xb49060d552a95454,0x69148844d55151a4,0x69a69a48ac90996c,0x965b24b67b2dc25b,0x5a49249558a43d7,0x1914ca4ca4ca1da4,0xa4ca2a343b5c90d,0x39323b43b481aa8,0x2cb23af4c820922b,0x3584cd63cf2d926b,0x1c79ae13582e9a47,0x8eef34f348efed77,0x63b7a79a79a51a5,0x56475e8ca8cb73e7,0x945145124564a4c9,0x2598cf66384c76ff] := by decide +kernel
theorem a7 : Q 56 [0x36c50fc1b04544,0x1283e055c88389ff,0x89efa93bf0efd670,0x24e7c0abb5071aa9,0xb8832ec4d54d54d3,0x415550702a82a922,0xb24265b26f96c165,0xb24b776f2dc24d72,0x67931d125fa24b72,0x57929d15493e4972,0x47921f523f91df52,0x37919f5548beaaaa,0xaaaaaaaa48ac9099,0x15c89ee305924829,0xe14924888e2a4924,0x9107c5495292a52e,0x52a40a0ba90868ff,0xc0ac24c12c2cc633,0xc40c2cfdba3a4924,0x430724924a944318,0x66924a9443052443,0x754a20b8c1b04100,0x30406e8fded81dab,0x3b5273325db8cfb5,0x668dd1d52a94aa75,0x72a95ca21d230f16,0xe19bb8354a44474b,0x94b9443186692490,0x292217a4306d2418,0x20820dab3b5676a4,0xc925db8cfb6068dd,0x1d2492352492443f,0x152652440f15254a,0x4a54b949902832a4,0x27a3ef14b186f0ab,0xb307b171f0b395d,0xfdd52a954a492488,0x63629554ae552b95,0x4828aa510fd2e52e,0x502921da430ed204,0x1041b6976aced599,0x2abb4f76dc7cd77f,0x749249221ba6510b,0xc64532932924ca1d,0x82922183924ca541,0xaa82086416591f39,0x22b35a4cd64272dd,0x8cd70335accd7737] := by decide +kernel
theorem a8 : Q 64 [0x3179,0x89ed01987c061b01,0x985cc1f680cc0e5f,0xf0186c065d72d380,0xcafe54f0d94fc376,0x945c9fe4972fbc24,0x92484e660b249bb7,0xc6e17be632630bcf,0xbbfecd342ebc1d8,0xcfd2bbc1de760ef3,0xb077a0ef333d2e7c,0x1de960ef4b2263b2,0xe3fbe91ff4d8915b,0x4eeeed379b4c9249,0x69c6da75b198cf06,0x5bf2db96bc66e8cd,0xd19969dd19f8dd51,0x8ccaee3b7476e8ec,0xb3fab24777466eba,0x48af76f3249249dd,0xc6f770820965c534,0xb1e2822961c10d8a,0x8a095ffd2bb8208,0xec762b208a0947fd,0xf7df45048de4e723,0x38a08aa8256f54ac,0xe2ca0957f1b8b8a2,0x922b2426e3059249,0x24ddbe360b786155,0xe06e49310769a153,0xe0ee06f4b077a581,0xb83b808ec77a69a6,0x80ed74d8915b4c96,0x992d379bac969c6d,0xa75b854781b924c4,0x19a6853f83b81b05,0x583bd2c0dc1dc066,0xdc4f4d34076ba6d,0x76f15b4eeded3bb7,0xb4c16eb25a776f69,0xf6be06e630a6f24c,0x419a6852f83b1d94,0x9e06c15606f4b037,0x770128fcd30ee5d,0x34898388bfa44f62,0x456d309b4c26d305,0x93d97699eda60af0,0x4114544504504554,0x10d8a0945fdd4114,0x1141155047628269,0xa69a0aaa8a08a28b,0x28b2922b24265b05,0x96c92dc6cb6496e1] := by decide +kernel
theorem a9 : Q 72 [0x10d1e1,0xb90cee0cd3430bc2,0xf7c0669a14de179e,0x1a7c37e304b0fb5d,0x2cd74b0d2e1bcf3e,0x9a0389afa6c48ac9,0x9924b8c1649376f,0x8d833e183b81b055,0x81bd2c0de96630d1,0xe1b90cde0cd34307,0xcc6025979a69a680,0xe267e9b324924b24,0xb20b2496636cc324,0xd8cc598e9a5b067,0x2179e0ec59a69a68,0x29a1e63a598e9614,0xf133f8a092ff4d99,0x1592136416c92492,0xcc6d9871c18cddc1,0x8cdd1999dccde667,0x19ba3374666072c7,0xe2ee2ee28a24b774,0x36ebaa3059249213,0x24951c6d4708208a,0x2999c10de2282282,0x5fff4b5e08a08a58,0x7047628228269a69,0xa2824af283929c50,0x4554132faa657165,0x4c9f8dc5c514915,0x92137182c924926e,0xdf1b063c30c8f037,0x318330de0f4b037a,0x581b9263066086f1,0xd3401c19c0769a69,0xa0391d3694994924,0x27282d52658dcb0c,0x31fc0dcc606c1560,0x6f4b037248330660,0xd94f401c19c0669a,0x69a0391d3696edf2,0x8aeedfc4f9416a93,0x2ddbe5c07c1dcc66,0x30360ab037a581b9,0x24198334c1b960ce,0x334c1b852fd306e,0x5a0e24fe0dcb706f,0x6e531bca4921394,0x164f53e5cd3ca0bf] := by decide +kernel
theorem a10 : Q 80 [0x10bb0a28be8a7075,0xee34134d34d34d36,0x78a69a6e54137622,0x9b29bb134d34df45,0x72bbbbfae3f5c7eb,0x8fd45fb0fae39206,0xe0cc59a60dc01c90,0x870662cd306e00e1,0xc9c666ff843377cd,0x31b7e00f3b03628a,0x6c71437ce0de0dcb,0xca4cceeaf2cce67,0x3395172ccf6d9d17,0x381c1bcee170381,0xc0cb8760e070a0aa,0xe165d8820832832,0x832832cb73d45648,0x4f50596c9d637ac3,0xa9399d2ea71cbfdc,0xe071c9c1d8fa6e7,0xce828e64147320eb,0x876efa71fcc828ea,0x41e70ed938b828e1,0xdcb73f7d35f83bdc,0x3b04104164164124,0x566bbbb9ac925566,0xb3d9aeb66b79b270,0xf383ba8ba8ba6ff4,0x5dc19b9d94594593,0x7beaef8d5d4d6e8b,0xaabbe345145151a2,0xa34491592492ab31,0x9ecc7098de66a37d,0xc6ef14df7d373ad8,0x1f7d05907df7df7d,0xf4d5e2fa6fb9507d,0xd88a6cbeec7df7df,0x4915caeeef2b71ca,0xdc72b71cacf72b86,0x56e3db674dc0e071,0xb7c19706f33a9f59,0xc0e0703a5051c69a,0xa838d970ec104194,0x1941941959b9922b,0x35dddcd6f32d926b,0x8d9af01e6b27d34d,0x14d36b8a89a6cf14,0xd14d8e6aa2a3eea2,0xfa6bf64d6e28efd3,0x578a6fa6aa2ea6aa,0x68ecd34d54d54d64,0xd54d34d559355355,0x2456e3bbb96cd4e5,0xb7196dc65b84b6e3] := by decide +kernel
theorem a11 : Q 88 [0x6c2e7417703b6170,0x381c3305dc333703,0x81c0bbb117220e04,0x105d05d74e8e0ba0,0xba882d124949aa4b,0x44f68c2892a954a5,0x53ab94ea455211c3,0x3770692952490cc0,0x8f0cd249205248a4,0x306d204104144944,0x92526a92d13da30a,0x20b0000684000284,0x1901917d00320096,0xa6b225a82a1039f,0x850570271570987b,0x90cac170954aa524,0x9248863629554ae5,0x52b954828aa53292,0x48139a487690c3b4,0x8104106d15da4da4,0xbad5769eedad9ade,0x60000007679918c8,0x443203200044640e,0xc007006aac820c64,0x3248acd613359d7c,0xb649ae13582cd64b,0x329d5dd45d45d3a7,0xa2e9d1ce7eca2ca2,0xca2caac8cfd19515,0x6e68a28a28a248ac,0x949924b319ecc709,0x8c17b2d34d995b45,0xa9d9df450703306f,0x32cc1b0703bdcb6,0xd8115829305c60b8,0xe56e304f60c20b8d,0x249d492218c1b755,0x2a94924814b26a55,0xcaa57288749cdc5b,0x8372dcd236ba4362,0x9020820da2bb5276,0x92492ed45db0ea0b] := by decide +kernel
theorem a12 : Q 96 [0x258a,0x21e373433473a525,0xa248878a19a49080,0x347ef443492c93a8,0x879d81b48f8e25bb,0x4b03949252729e3c,0x96dca8b941694aa9,0x4ea49247ef1b149d,0x5aa4876c828a471f,0x4ca4552b943b96e6,0x2dd2a47bf4861da4,0x8208248acd7eb35,0x924aacd67b35c26b,0x79a49246a4994924,0x7df052f7d48f6e90,0x2921da4b100ec40a,0xc04c1dfc36c120f6,0x2e3f2bcdfa58a3f3,0xa4b149210a68778d,0xcd21db292c3b4876,0x3b48fbe92c92d076,0x91ebc489ec48ada6,0x136984da677725b6,0xd33db4c169248fae,0x9147cf491f1c0a8a,0xd523dfa1da3dba48,0xf5e6a4aa1da551a6,0x9ac9aaa55906aa69,0xa48ac90996cf4e5b,0x3b796c92de5bcb79,0xbf3cfea797455455,0x44f1eaa2a354c689,0xe1cefe6b759add66,0xb3bbaa8aa6335e0f,0xcb65b3b796cc73bd,0x55d6165b85ced555,0x555531aa6355554c,0x66354c6a98c00284,0x25000400a6801900,0x4b0536512d415081,0xd5c282b89384b84c,0x3dc87d05c2400000,0x747410c000098670,0x606600008803043,0xece286f9041803,0xeba74f461449252,0x6492d1beba20b449] := by decide +kernel
theorem a13 : Q 104 [0x249248d492,0x49211c5499485493,0x292652e52540a0ca,0x9240789e9ffc0ac0,0x4c2ac120f62104ca,0xc16a954aa5249244,0x31b14aaa572a95ca,0xa414552908e925ca,0x5243b488630ed20,0x41041b4576936924,0xaaed3ddb5b35bcd2,0x4924907e99483719,0x14ca4ca49328760a,0x481c95641aa82086,0x416593fb922b3584,0xcd682f2d926b84d6,0x49ac168279503eea,0x2ea2ea05d1770680,0xf651651651755646,0x7e8aa8cb73451451,0x4512456484c92598,0xcf66384c60b0180f,0x26eda030dbb830d8,0xd00e7ff01da0344,0x61b01aac9fdd196,0xe68ca8a21bb51449,0x1592132496633d98,0xc16638524944923f,0x3a54a4ea49248362,0x60da40e49402b093,0x483cf86d83d8818,0x20b49275729221d2,0x306d52a94924814b,0x26a55caa5728874d,0xcc5b8372dcd23eba,0x43629020820da2bb,0x527692492ed45db0,0xea0b49242a49248d,0x3523e7a401492a92,0xc403b102b0930797,0xdb04845881fb9bf] := by decide +kernel
theorem a14 : Q 112 [0x6,0xd940f8d141c9ff07,0x220b391ccef59c0e,0x702ce1d83b0ed90,0x4d04d54164d54164,0x105905924566bbbb,0x9ad28e5bc1b9ae13,0x5bccd6e39227de63,0x21a2e89efd1183b1,0xda79e0ee0ee7a3b9,0xa61dcccc1de9876c,0xe371aaec3b2456d3,0x9b4d3bed349f96c,0x969c2d305a75d94e,0x7a71d94dfa6dd535,0xa6bd34e6b5533e6b,0x2532ee369a63d30e,0x97f69a5dd2de9676,0x99ada66b699ac969,0xf4d2bfd335a55da6,0x94f35a51da693f35,0x96cd65b22b96d669,0x37599acd66b4979a,0xc935b8cd64a49d23,0xe917487a41d1fe8f,0x7477a39d1be8d746,0x7a31d17e8b7457a2,0x9d13e897447a21d0,0xfe82f3d39d7cd4e4,0x4f43b9eee7e2cf15,0x7a1bd0ce85f42ba4,0x924ce492a524925a,0xa5ca5a8c0ba92c92,0x41388080c0ac04c1,0x20960f621048a0b4,0x924909e2a492490a,0x9265252a5ca4a814,0x1952481f10dc9815,0x80982582450c4209,0xf4169254a40e4924,0x95286630cd249528,0x860a4907e306d529,0xd7502e0821d05d75,0xe8c2892484c925,0xa3434494416a954a,0x553ab94ea450ce91,0x878470cddc1a6524,0x27a492286630cd24,0x9205248374886306,0xd204104144944924,0x26492d1a1a30a20b] := by decide +kernel
theorem a15 : Q 120 [0x2,0xd9f15afad5f15a7a,0xd1d959facdd9597a,0xc9c76b1f1db23b54,0xfb2a7f1db23b6476,0xcac5d61ecac1d5fe,0xcb248ac909a59d17,0xe4920ef85c60b4af,0x758a492492bbc495,0xed0ed328779943b,0x43b48763b4b24b44,0x80baec48ada64b4c,0x969a2ddd64b4eb6d,0x379a492492b9d329,0x5be322994994876c,0x82924ca1d83924ca,0x541aa82086416491,0x59afd66b45796c93,0x5c26b24d77374ad7,0x58a567a4924958e2,0x2afd0ed0ed0ed555,0xba1de1db2aaf43b4,0x3b4876aa754fa43b,0x6724b448f5e3d22f,0xec3b2456d309b4c2,0x6d3453924b4c1ced,0x305edb1a283952e0,0xe54782ce543e677a,0xcb2a7fc0ec3b3983,0x81c3b059c3b04d04,0xd54164d541641059,0x59654ee48acd777,0x735a27cb649aeb66,0xb799ac94a6f58a49,0x249299c4950ed0ed,0xed552fa1da650ed,0xed21da4b0ece696,0x890175d8915b4c26,0xd309b4d12eeb71b4,0xe169b8d2492494ae,0x994a4f1914ca4ca4,0x9328760a5490c1c9,0x2a994a8355041643,0x20b2ca91c9159ac2,0x66b4ab96ec66b06f,0x9ad47e6bb9ba4946,0xe1b517ac52492513,0x888a1d8ed43e8768,0x7690ed25961db2a1,0x743b5490f4481aae,0xc48ada61369a83da,0x694f2d92d385a60b] := by decide +kernel
theorem a16 : Q 128 [0xd2f69,0x3b47da2ed0f683b3,0xfd9eecef673b37d9,0xaeccf663b2dd92ec,0x47613af9d79eb9f5,0x9babbd52ea674ffa,0x7bcece6c724bb2fe,0x124924269a747b92,0x4ccc16000000cb7c,0x888c320320004464,0xec0074640ec086a,0xb190a820c6432cb2,0xbc9159ac266b4779,0x6c935c26b059ac98,0xca798c45564fcc45,0x541473311924b050,0x7464be44472586ac,0xbe69951f25d32311,0xc2e4454723915591,0xe4924a4d5473ab83,0x756155c6c8775163,0xfba8ba4b745d63bb,0x1bd8cec5f758aeea,0x2c4f623b07d7bf2a,0xe5d64f2a2abf4514,0x5161f82c924909a6,0x7d1be4921178530d,0xd6292617ac524984,0xe2307d0ec76876b8,0xf58fa1da650ef328,0x76968876c17607a1,0xda650ef3307690f4,0x91fb122b69e27da6,0x98f6992492d3adb4,0xde6c07c57ff8afde,0x5657debe76655efb,0x23b6476b8f58f8ed,0x91db23b675675243,0xb2c922b4c3a5fc92,0x49241ff0b8c1697a,0xeb14924925e7892a,0x650ef328768763b4,0x3b496496890175d8,0x915b4c26d309b4d2,0xeeeb25a70b4c1692,0xf1d24bbf4bb74baf,0x4ba74973e0d5cba5,0xc7a43b1da4aa7f59,0x497bea651edc33e9,0x1bcd5e4674ca5c3a,0xab7f0cfab77556df,0xefa48ac909a5bd18,0xe4924920f785c60b] := by decide +kernel
theorem a17 : Q 136 [0x9bbe1b4924,0x99de231dd30dd25b,0x3a4959f92617a1da,0x5d7ad5329c0fab7f,0xc331befab7bd2d12,0x1e935f62456484c9,0x253ae92724909fc2,0xe305a1dac562ab79,0xd629958e65629bbe,0x1b492499ce231bd6,0x2962bc75afa4b24b,0x4481a4cfd9924925,0x925948f924b30b20,0xb49367c6694a9d4c,0xdf118cf2b17d301d,0x2617a1da5aba4b24,0xb281e26eba55329b,0x9edc76df86636dd5,0x6d7a40d263ec4d4c,0x909a73d38e492492,0x13785c60b588edb4,0xeb14cac733314936,0x7c66924cd711d58a,0x58a4b24b4480a8ec,0xcb65c915b2136537,0xea92cc2c82d24935,0x9f14999e0562ba5f,0xba4bbf4975e87691,0xa9234d48f9e0d257,0x9b3c94e994d8f1db,0x61c326b5fc76d773,0x4d2456484d36e917,0x249249097c2e305a,0x6b7ac52ab14ca443,0x20ba892dd252a4d6,0x7c52663805d52a4b,0xb7490a92145480a8,0x8a2aa49249213552,0x1ea92ac2a82d24ea,0x49351d91914ca4ca,0x49328760a4932876,0xe49329506aa0821,0x905965abe48acd61,0x335a41cb649ae135,0x926b05a6abac5353,0xd629548e66229249,0x26a3b22313d2fbd2,0x59fa4ae74ac7c929,0x5d289f4483f47c70,0x2927f0b7f0adda7e,0xd3724924269af47f,0x9363093847dc7737] := by decide +kernel
theorem a18 : Q 144 [0x92492491a93c,0x5d2493290297bea4,0xca401f49ce93290e,0xd24a804d552f7d02,0xb0130e47048242cc,0x432b05a52a492787,0xac527838ceff4caa,0x533abb7d0ed2641d,0x5240e4c8ed0ed277,0xb8f5dde994c82c82,0xc820ace966bc379a,0xdc7eb3599ad666bb,0x8f9aefee92492556,0x293b9c64532a94cb,0x2edf490292072647,0x6876903554ca6416,0x41641049159af13e,0x6b71b96c935926ba,0xd9ade69daeb14924,0x92767892a218edd8,0xe876876abafd0ed3,0x28779943b4431da4,0x3b496496890175d8,0x915b4c26d309b4dc,0x5eeb25a70b4c1692,0x492652293adc6453,0x2932932876902920,0x7240d5532990c82c,0xb2eaf04124566b09,0x9adc3e5b24d649ae,0x13582d2492492753,0x888a1da43b487692,0xc92d12d121877b2c,0xe96d349b4c96d359,0x9ad66d381b4efee0,0x74f8d4005b0c80e,0x9780ab0d61c60d66,0xb747835835806b0d,0x300510d61a66be98,0x758358aeb04d60d6,0xd3027a5b05b35acc,0x1ac1ac5358a6b06b,0x359228b0d60d629a,0xc535ba1f573faa5b,0x73beae6f75b99dcb,0xeeb55caeeb25c9ee,0x3723b8fcd6eb71b9,0xadc5eeb35bacd6eb,0x319afa6e27e996dc,0x3e4b35b85dd65b75,0x96c9be5b5992dd64,0x27758f3dd635f758,0xc7dd64b83dd6eb75,0x98dd6637598dd663] := by decide +kernel
theorem a19 : Q 152 [0x43b58a218ed,0xf2eb158aab14cac7,0x33314910c669249e,0xbe23ab14b1496496,0x890151d9959922b6,0x526cb9bd52598590,0x5a493e3d2a524994,0xb1072492512a5249,0x249d48860e492c91,0xdd21ebedb07c382,0x424c399c58c2cc05,0x1c1ba3a49efe8869,0x27bba7b7e89221a1,0x9a49ece9ebe23d1d,0x10de7ef374434f07,0x49dce9d9f967606d,0x3addd4e0527fe1b3,0xe193bd5e12492526,0xe9772f924acd6733,0x5c9118331414723,0x1dd2483b95e9f066,0x283918ee8f4783b9,0x5e5f3135dff32325,0xd33b0362a28e1723,0x9154164924a4d572,0xbaa4aab356154aa5,0x52a9492488630ed3,0xc5d52b9443a572a9,0x5154a38fa657288,0x74bb1d72a9051d2a,0x43b48627ba408208,0x368aedc4fda492ab,0xb4f76d6cd6f354a7,0x52496ab149e7e34a,0x9154828e75329328,0x769039323b480baa,0x65320b20b208248a,0xcd6e8f3592eb24d6,0xb335c26b05d34e4d,0xde69e6979bdaebcb,0xde2ecf34bc9f9a51,0x75565e3e8ca8ca4e,0xfe79451451245649,0x24aacc67b31c2630,0x5aa552924924431b,0x15caa414552a94a9,0x4902921da430ed20,0x41041b457684ed49,0xbac976aced84d60b] := by decide +kernel
theorem a20 : Q 160 [0x12,0x492352492552a51a,0xaa4924920524c8c0,0xb3e8158098098558,0x3d824053e560bdb6,0x45441c0ab9d073f,0x7f637038157320e0,0x4d57323b071a69a6,0x8381472248af9ce9,0x32d92cb60b2d9ecb,0x6496e16657ebba8b,0xb8345d45d7e7bf1d,0x945d459459565b9a,0xaababd1951451451,0x4491592932496630,0x598cf66385249251,0x2a5249254a4ca492,0xa90ed25a89b5481c,0x964b602b09304874,0x38242cc42082d275,0x2486694d2a54a492,0x4903924954876927,0xdf89954b25b0a984,0x9874f82412166210,0x416924ea443a5728,0x8630edd7a7aa5529,0x24902964d2ab9443,0xa5f2eb9443a5f6e2,0xdc1b96e693ebd218,0xa1e90236f04106da,0x9da93b4924976a2e,0xd85c60b492490a96,0x4d249248d352409a,0x5074994876921d80,0x70ed234d02b0930e,0x7f048242cc43e82d,0x249d4927b38c8ad5,0x2787a4aa1da40a48,0x1472652a903554ca,0x5597d386415597cf,0x820935324265b73b,0x96c92d925b84b60b] := by decide +kernel
theorem a21 : Q 168 [0x4,0x92492b8381514924,0xaaa523524ca40d55,0x234d5ca579518b4d,0x551519a6fec57fb4,0x996c965b3d96c92d,0xc25b05a6552954ea,0x4552b94e8b70cddc,0x1a4a54a9490cc619,0xa49240a4914860da,0x40820828928924a4,0xd525a28b46144169,0x24924aa4e9a2a490,0x29249240a495293a,0x302e8a287ff82424,0xc12c50c1202ae682,0xd249257074331414,0x92495c1d0cc02fef,0x4924fe744315275b,0xba9c0a5171450031,0x5fbeebf3dfef0924,0x92932496b345924c,0xcc1668228288a882,0x2a208cd1c18a0fa6,0x8a08a08a88233141,0x7f79a08a08a88388,0xa68a8a228a28a2ba,0x2baa82c924949aa4,0xb5516a92ac292491,0xa924932854991525,0x4a4aa4aa495029aa,0xa437afc702b0130a,0xb0483d824432b05a,0x4924954ea4fe702a,0x292491a926476903,0x5548d35729545462,0xd355454669a48af4,0x5e932d92cb67b2d9,0x25b84b60b54aa524,0x9248863629554ae5,0x52b954828aa53297,0x29205243b4861da4,0x8208368aed26d25,0xd6abb4f76d6cd6f3] := by decide +kernel
theorem a22 : Q 176 [0x6da9ce,0x9a28381d03707639,0x96547a9f59670381,0xc0e1d828e641474a,0xa38772dccd35507,0x1a73c3b041041641,0x64124566bbbb9ac9,0x2d926b3d9aeb66b7,0x9b32c0bdd45d45d8,0x13a2ee0e03f01765,0x1651651655654ee8,0xca8cb7345145151a,0x2a34491592932496,0x633d98eb66379a54,0xa4924431866eaa55,0x2b269d5caa572887,0x4f8c5b866ef8d249,0x20524a6f4860da40,0x8208368aed26d499,0x24bb4f76c2882d10,0xd10d2492d110d10d,0x24921136a01e886a,0x9443492c43a52533,0x8803d807080c9018,0x4c06139992c077d7,0x766692bbfa5934ea,0x49403c0a8a54a38f,0xaa524bd39a495654,0xbe90355952a95660,0xe9152844d565b9a,0x469a69a48ac90996,0xd565b24b67b2dc25,0xb05a49246a492492,0x4bd48760a4876920,0xd80706c0ac04c04c,0x2ac38c1ec432b71a,0x4924aa54a46a4924,0x6a49205218194120,0x90486d84582443e8,0x2d2494a854924854,0x92a92a92a92540a6,0xaa90c6bf5c0ac24c,0x12c121160910fa0b] := by decide +kernel
theorem a23 : Q 184 [0x9431d2,0x50bf49250b706c2b,0xd2656abd853eb09f,0x492a9d954fa47df1,0xe947d284bae5423c,0x7b0874bdf7df457e,0x48afd7eb2556492b,0x33d871c2dee3b97a,0x54a4924910c6c524,0x81a524902921da43,0xb187690208059b45,0x7684ed24955dbec7,0xb4935fabc1045140,0xa6c1dc1f4148d341,0xa69a0b229a0ca29a,0xca05b4d05934d46,0x834d817fa2b95a4f,0xd25fa4fa8bf6b7eb,0xcfd2761703817702,0x3c337604fb0b81c,0xe198203c33837c1,0x5f03b10e9172a5c1,0xc6df0407a06e082e,0x82e834a30a249293,0x24968a2d1d1a24ed,0x48b9d05dce828ed8,0x5c0e070cc1770ccd,0x827e070385ca8f07,0x2eec41041741741,0x74175dc1a307f449,0xd526492d145a3847,0x449ccea45573a0a3,0xa9079c337604e0a3,0x866ee0f338583be0,0x7038660db8670678,0x23e070381c33172a,0x1c1c0e0d820820ba,0xba0a24a24929324,0x968a2d185179fa6f,0xa0c1bcd106704114,0x117d5efa0b3e8f41,0x64df41645f41645f,0x41640b6fa0b3efab,0xd1efb01f24572bbb,0xbcad572b26567b95,0xd6e56f39592083ec,0x17c5045060ae2830,0x4f1418238a0b3aa9,0xfc504505914164e6,0x282c8bec0fc5f59e,0x45f4dcfaa8c51451,0x75175145d45145d7,0x580b922b75aac925,0xd67b75c2eb79bac9] := by decide +kernel
theorem a24 : Q 192 [0x24,0xea54a4ca4925889b,0x14924a249205d492,0x4a60482404c04c2a,0xc1ec069c105a2190,0xfc68868864349629,0x698a2190d10d10d2,0x49085350ff44354a,0x21e21bb0df44350b,0x7496492b1c4297ec,0x388b80c90184c06,0x132496033db8c170,0x661bf1c19cc61b31,0xd8cd2d83398c1dcf,0x669a14cd460cf3b0,0x666c2be69b174d8a,0xbfd0a7b320b69e31,0xd909b2132496c9ed,0x90cfa49248d49069,0x2f61de924a21e924,0x87690ec1490ed243,0xb00e1dfa05602602,0x61560907b018f958,0x2d251074b269d492,0x87f81514a9471f54,0xa497a9255955ba4c,0xc4c1aaa552acc3dd,0x229596e61135596e,0x691a69a6922b2426,0x5b5596c92d9ecb70,0x96c16a954aa52492,0x4431876a1dea95ca,0xa5429d24a9e41490,0xed21d8c3b4810410,0x59b457684ed0992a,0xbb4f76861cd7aba6,0x9873bbcd3cd30dfb,0x5d86bc33e13f4f34,0xf34a34aacaabd195,0x196e7cf28a28a2a3,0x24564a4c92598cf6,0x630bf98f56924923,0x52497b0cf492497a,0x921da052443490ec,0x3877e8158098098,0x558241ec05de560b] := by decide +kernel
theorem a25 : Q 200 [0x952,0x9240e49249528863,0xcd2481492b9d52a,0x23e306d52a904100,0x305db61b49b5264b,0x6ed45da4a374754a,0xa52a9d5caa572887,0x48c3c5b9d54a4925,0xca218c3349248860,0xa495be90c1b48104,0x106d26d26d4992db,0xb5176c28dd1d2492,0x352490a932926454,0x95292652e52640a0,0xca90f40ac7ac2ac1,0x20f62104cade692a,0x53a9249447c6c532,0xa94ca4921d82922a,0x95ca9423a5495443,0x430ed20410412456,0x6bf59ac92d926b3d,0x9ae135bcd2a52492,0x21d230cd52a95934,0xeae552b9443a7c62,0xdc3377c692490292,0x56ba4306d2041041,0xb4576936a4c925da,0x7bb614416a95546a,0x954f2a354834a2a3,0x54aa524924431b15,0xc7492a50292c52c,0x46c5204104196d09,0xdbc37b426492ed3d,0xda1bfd4169529249,0x10c61da49034a50b,0xf492e510c60da4ac,0xf48fce314dd20410,0x4166dd3bdbebb492,0x79df69eed0db9aee,0x5e92497a9441d259,0x34a9491b0e749285,0xfa4920524434910c,0x3867e8158098098,0x258241ec06be560b] := by decide +kernel
theorem a26 : Q 208 [0x12,0x4924a28e944fc032,0xa4ceaedf499d5200,0xb2933ca4f17e5469,0x44dc02ca428a96a2,0xea28a2922b75aac9,0x25d67b7592eb85d6,0xb49529d4924a25e,0x322a96546a94cb29,0x21da40a5ca1db233,0xf48aa41474aa943b,0x481aaa408208248a,0xcd789f35925b24d6,0x7b35d6cd6f34a949,0x2a52218c3b54aa56,0x4d6ab954ae510e9f,0x18b762ef8d249205,0x24ed74862a3a4082,0x836d2ed26d49924,0xbb5176c26b05a21a,0x21a4925a221a21a4,0x924214d449d10f3a,0x8869221d3924ecf1,0xa7fb00e101acc06,0xb301acc92580d678,0xdfd7fcc60ce40663,0xb19a41dc19c80cd3,0x429828cc73b0666c,0xc3329e80c974d990,0x5b4d66cacd959ea4,0xb6566ceedd24964d,0x3a92512702a29528,0xe3ea943b491a9255,0x975fa40d552a95a5,0xd8eb9528b4d565b9,0xa469a69a48ac9099,0x6d565b24b67b2dc2,0x5b05a49246a4a94b,0xd49248148760a488,0x6921d8070ec52c2c,0xc2cc2ac2cc2cc5c7,0xe577f749242a4924,0x85495292a52e52a4,0xa0ba90340ac24c3,0x6c121162104fb747] := by decide +kernel
theorem a27 : Q 216 [0x110d10d24,0x92d110d10d249210,0xa6a9443cea21a21c,0x53d2c925778854fd,0x807080c901920324,0x924068b99e8e6306,0x720331d8cd20ee0c,0xe40769a14f3b31ce,0xc199b8e3a680c974,0xd9905b4c9649649d,0x496516ce11d24924,0x91a925ea49205248,0x7690070ed243b490,0xec03876056090482,0x4120f62b72b79a49,0x24924431b14a9481,0x49240a487690ec61,0xda408208368aed55,0xda4bac9b4f76fb9c,0xd7eb74a54924928a,0x78d8ad524c83aa48,0x7690c3b487693230,0xed204104124566bc,0x379ac975926be9f9,0xae135f4dd52a94aa,0x7572a95caa41473a,0xa9492e524431866a,0x28e92481496290c1,0xb48104106d26d26d,0x49924bb5176c0d10,0x5a492a52a510c1c9,0x2492a510c619a89f,0xa443a41493b9d3f9,0xd44bc60d82082e82,0xedb03b49b526492e,0xd45da4a3a3492491,0xa92490a926524c8a,0x92a52552a524c814,0x1952f7d02b189f0a,0xb0483d82456e56f3] := by decide +kernel
theorem a28 : Q 224 [0x12907a5207494,0x7fd06d206c7dd284,0x7a1db2a26ebd81fa,0x492f7d4970eef758,0x78f4abe9551ef1dc,0x79c4bec5bf1b8bfb,0xe922b24271df8495,0x5924accf6e3058ef,0x1c4371d78e786e50,0xdca1bc738ec771c7,0x1db23b6436ae32e3,0x2e2aaab7f971b8bc,0xb2922b24270b8495,0x5c2cf70b058001a1,0xa03228000600,0x945f650846fc211b,0x782b8138ab84c3dc,0x86560b849a8df746,0xbc537df4dceb607d,0xf7d6415efbefbefb,0xeac1c5f4df70ec1f,0x7622fb2fbefbe922,0xb95ddde56e395aae,0x56e3959ee570cadc,0x60831a714d8cf8a0,0x8b19704362822831,0x8ff630e0823b1d8a,0xc8228308717d2e7f,0xbefbe8a0adddddea,0xff141155062fe3b8,0xbb8b28316fc6e2e2,0x8a48ac909b8c164a,0xac925667b0ebc23b,0xc710de0e2ce1b943,0x7286e2be3bf186e2,0xae3b947728ed5c6e,0x72e32e2aaab6f971,0x9652456484e160b2,0x5570b3dc2e14a949,0xd492218c3b54aa56,0x4d6ab954ae510e9f,0x18b762ef8d249205,0x24af74862aba4082,0x8368aed26d49924,0xbb5176c2e305a492,0x5248d4924814910,0xd244300e19815824,0x1209048458ad9af3] := by decide +kernel
theorem a29 : Q 232 [0x1b2,0xa714d94f8a58f36e,0xe28ce33f833652e,0x29a2fa6ca3fd17db,0x839a3334534d9439,0xb8e26ca69a6c2bcd,0x3572eeff5939a69a,0x89b24f1dc8dcd74d,0x8fb86f1ce69b27f0,0x5924921325b6492b,0x34587fe149248d49,0x21526454a9492a05,0x3554949dc6f64de0,0x560261560907b048,0x86560b4924923527,0x8ba4926520524ca5,0xefa921d82952921d,0x8070ed2f7d14b186,0xf0b30ab0b30b3171,0xf95dfdd2933a492b,0xbfa92fa525706c93,0xd491d21d8ed284bf,0xaca4876c17607a5e,0xfa90f4adea951ef1,0xdc79c00fd8bf8ee2,0xefefa48ac909accf,0x64aac9243df0b8c1,0x692a55292a510d22,0x18c3b54d2a354a4a,0x9e510d20525532b9,0x54828e955287690c,0xaaa5520b20b20836,0xd2edc37dab32daae,0xd59db71f35dfdc86,0x432190eefe8d2439,0x1f80d191b90de4e4,0x39178ee921b23b54,0x7633fa486c8ed91d,0xb2a959d964915921,0x3599ec955879e171,0x82d2492352485499,0x15254a5281419525,0x22713d90f8158098,0x558241ec42099582,0xd249246a4a21e924,0x9423fd492f7d4962,0xe902921da5280762,0x97be815809890b85,0x58241ec077e579bf] := by decide +kernel
theorem a30 : Q 240 [0x132a94aa7522a,0x95ca19bb1d716e19,0xbb834ca536749243,0x31866924902925d3,0xa4306d2041041449,0x44924264b6d145a3,0xa20b49248d4924a,0x6be8549e1e929ab8,0xa92a525526525281,0x4197d494d3c6f668,0xe2960261b60908b0,0x4886560b4a67e924,0xb16e95297a6a4924,0x2a49029620a48869,0x20d80706c2cc0ac6,0x1bc2ac2cc2cc43e8,0x2d2491a9249299b8,0xa93290a92a5252a5,0xca52814195213d99,0x78158098558241ec,0x42099582d250c74a,0x64e92c9a4ea5e9a9,0x248d4924a16e0a4b,0x3f4814910d2a520d,0x80706d217b8b1c4c,0x7c120261560907b0,0x2077182d298ba987,0xa5707433903c75d2,0x983cbfd297ba4ae0,0xe8669095bca1d10e,0x29ea27ea0df05749,0x2e7de0eb3706ef2b,0xfa7f3a92b90e47e0,0x71af8c786e2be37,0x719bcbbe12492426,0x4b6c925668b9982c,0xd400028425ce0,0x3228400018025828,0x32896a12841096fc,0x15c09c55c261ee43,0x2b05c24df65ae8d5,0x2cf34d593c6ba6fb,0x2c737d3657f727d2,0xb7356c09a68304f3,0x4dcb2f34d14dc882,0x6e0d9a0ba6e0d9a6,0x9a6fb2af249f427e,0xaafd27d3dfb0fae3] := by decide +kernel
theorem a31 : Q 248 [0x2492657a9,0x25ea4b54b2693292,0x4a78e0df677e92d9,0xc14910d243b00e1d,0x8158098242ac120f,0x6219582d2492f524,0x9235249235258829,0x221a4b100ec41209,0x486d82422c43e82,0xd2956a928639baa4,0x964d2494bdc4afe5,0x1e92f1e55afa40d2,0xcba52674a41e0d8d,0x3a469a69a484c924,0x96d924acd1621785,0xc60b4924a6cebd49,0x253b74814977e80a,0x964d255253af494e,0x9c0bece7d2577f49,0x473c0a6c59c0ac04,0xc36c120908b10cac,0x1692952480a6963d,0x24921524814976e0,0xa4914906c0383609,0x4809824120f621f,0x416929b7af524bd4,0x969e2a4aefe928ff,0x817d8cba4a72e929,0xc7817d9c38158098,0x55824120f6219582,0xd2c9a49257071727,0xb83a49250bff524b,0xaf487a5874aabbfd,0x337f5cabffd37316,0xfb7ff96e697befbe,0xfec57fb49924bfd9,0x3fb3d883e1d1782d,0x2537749249481c7a,0x6c67d2494dbd1a92,0x505f4968e0a4a4be,0x920d80706c120901,0x30db04845885c60b] := by decide +kernel
theorem a32 : Q 256 [0x49ec3,0x3bea43cd2638d1bf,0xd9a6853c683fecd3,0x41dfb707f65cec1d,0xe7644c67b2ff631d,0xf4da7ee0b6992d34,0x9b4c92496d345b4e,0x1833833351833cec,0x19e766328ff0d866,0xfd4779a4c71a379b,0x87f9a6969b28f9a6,0x86c637e9b324cfbc,0x16c92c924b6d945b,0x30dd9c11413338b4,0x6704507d370fe08c,0xc362ca08a0ef9e89,0xf417f41f6e0fee22,0x822fa28ac5714515,0x1171fe3ba2f8ae8b,0x75f0de39c5167ce0,0xbc839390749924bc,0x839390745891e183,0x383319e0e515e0cf,0x3b0679d83390119c,0x19e19cd2404661bd,0x344d8bb4d0105dd3,0x67497416e92484d1,0x25d45bb0c19c19c1,0xdc19828c19e760ce,0x4060cf0ce6920330,0xcedd1362cd34063b,0xa6ceacdd05bab365,0x26892dd59bb03833,0x83398cc41460cf3b,0x6720306786730ce,0x26e6301a27cd30cd,0xd36698670a60c627,0xe19c01e19e19bb44,0x776e8ee92ca4c925,0xbb437447e9b4d94e,0xda1fa6c669ba1ba6,0xe85e9b3038ce84e9,0xb29d07eddf3d05d3,0x6334dca1ca63329b,0xfbde8ec47a07c33d,0xf0592492932496b3,0x45b34077546a82dd,0x51a2a331cffdd51a,0x26375473f79f7cf9,0xdd45d45d9efbae35,0x1b8e4feca2ca2ca2,0xa36733eaaac3f465,0x4546acf5d145151a,0x2a351cf3d151a2a3] := by decide +kernel
theorem a33 : Q 264 [0x64b6059c0eda5,0x9a9bf81da5c9c107,0x330cf02ecc339a6,0xdb034cf049052609,0x2492c13d83082e3d,0x9d5a9170381d8176,0x619ed2a5b03507c0,0xeda53660657fa4d3,0x6d81241a63824824,0x924b05160c20b8fd,0x48514da7f8a68a6e,0xc0822d35c536e4f8,0x5045145145c8822e,0xd8a0ba2e0d8a28a,0x29b4bf349bdfa4cd,0x259a49a8b36135c7,0x6706720334c3389,0xb94f7843069df067,0x866ed39e0ce537e0,0x34d79a619bb2b79a,0x619c4d83192f8670,0x7867866ec2ed2dd,0xd24949924b7516ec,0xce99f4c7a5fa2aa2,0xaa34b754c73b4546,0x8a8f672af35aa6b5,0x4d6ac1fd1ddaa633,0x5e67cb65b647abaa,0xa0bd616a98cb74af,0x55554c6a98d531aa,0x6331d29d531aa635,0x4c6a98d53198e0cc,0x666cc76331ccc928,0xff0770677679a694,0x373654f34d3136e0,0xf31cecc73b0a633a,0x4f9b190fa6ccd01c,0x925949b24924b651,0x6ce11cd04119a22a,0x208a0fa68a08cc5b,0x838233141141a179,0xb29f04db838388a0,0x8a68a2a228a1b151,0x1514692e2ba286c5,0x1550592492935496,0xa92aa2d587119a23,0x3c1baa319d21e8ef,0x46719ba337467427,0x94be2ee2ee28a348,0xf7436ebaa39ff924,0x92932496a359a8e1] := by decide +kernel
theorem a34 : Q 272 [0x1c,0x203aafd55e176076,0xc0c070a354f76101,0x80ea8eeda030dbb4,0xf01889ea7e21f97,0x780ed01a2030d920,0x3c1fbfddeaecbf46,0x52fba24d4dea5e8a,0x21b26da93a24a351,0xf000001c0000619b,0xa000088030430196,0xf306e00c06c10600,0xc521b8436486d264,0x92c368b44161b255,0x2a954a4924886362,0x9554ae552b954828,0xaa54b9d249036a48,0x7690c3b48104106d,0x15da4da492abb4f7,0x6c26b79a4a94ea95,0x24906c60da655292,0x4902922a548a9423,0xb196e692a9011ec5,0x2041041d456484f5,0x24b64ea7bd61d417,0x4d393779a79a461f,0x6bb8396fd3cd3cd2,0x8d2ab2caf465465b,0x9f3ca28a28922b25,0x26492cc67b31c263,0x5ed2ea73bee0703,0xa9ee0ec7d96be070,0x399070cddf727990,0x51d483ce1dbbe305,0x1c3b77c7ee653838,0x1c3b041041641641,0x24566b499ac92496,0x6b3d9aeb66b79a49,0x3ab269d492a77815,0x152cf4b26a949235,0x24aa528355952a95,0x66a2e9154844d565,0xb9a469a69a48ac94,0x996c965b24b67b2d,0xc25b05b3507a7fba,0x8ba8bb4e745dc1cb,0x1d945945945d555a,0x87a32a32dcd14514,0x5468a8d126964a4c,0x92598d666384c6f3] := by decide +kernel
theorem a35 : Q 280 [0x1b0b8,0x1d866eec2e070386,0x6080f0ce60f81c0b,0xb8101e218b99fe0e,0xd82ee0d82e82080,0xc1751aa7a397799a,0x4e664b4686882d19,0x9caefc21835d7833,0xc3376b9f0872571c,0x19a619bb20334d13,0x72ff9a680c67be80,0x3d866ed6fdd85d24,0x949924b7516eccd2,0x21a4968886434ab0,0xe910c429d37e83e9,0x2592b83aadbaa510,0xc00e5a33ad7a4cef,0x10c2fb00e1019203,0x4980c924960345cc,0xc16886886ab4e886,0xa9443cea21a21a49,0x2d110c8692425aa5,0xee92c926738860fd,0x806480e101920324,0x96d80d173305a492,0x42829219d5fd2c3f,0x8077cf4d7a0ba4ae,0xe88690a92667814,0xbfeae0eb1fe43acf,0x8018b75f0dd65c51,0x6a8f0e41c9c83a4c,0x925e41c9c83a2e66,0xb433433558f4434,0xea1987626c666074,0x90cd25a2ac3a433a,0xbfa4226d24b24998,0xe200f67497617492,0x426492ea2dd05a49,0x240e492443a4619a,0x492a510c1493d9d5,0xc1d55dc60d82e820,0x608cddab7db0da4,0xda9324976a2ed251,0x5a21a21a21a21aa,0xb3a19e760cd24910,0xd68886961fd221d2,0x226d24b249ebe200,0xf601acc070301acc,0x69324960359ba0b] := by decide +kernel
theorem a36 : Q 288 [0x2d168b4f84414c5a,0x2aa0a200000b4a70,0x174536eec0005a00,0x628968a4069f8444,0xb0196222d2e2d168,0xa2cb4722a22a239b,0x49151151b6db47a2,0x53b4a70ceedb43e2,0x8d11ed51ece63f69,0x4ed29c36c45d5b71,0x26dc1fbffdf0ed37,0x561d606aea63754c,0x767fb3b94e065385,0x55713194cc6a8c5d,0x584a64c2a98d531a,0x2190d24b44886886,0x886924214d24b257,0x7566f54a21801c1,0x9a4d2f10c5fb00e1,0x192034980c925b6,0x345ccee8e887667,0xb2fa21a21d365744,0x3c4376c9e8868864,0x34ac2e9695c74434,0x92425aa62e92c926,0x9388627d8061301d,0x57c06480c26492c0,0x68b9982d2423a521,0x4149219ab83a19a4,0x1a1fa987a570744,0x348549343c0a61f5,0x7075647b1fd8dc3a,0x2d8bc37627145aab,0xc2492484c925924a,0xce873305ab0fa21a,0x7510f3b0669585d0,0x8e94b44924844da4,0x9649341c401eced8,0x3dd81ba4929325b6,0xea2dd05a4922190c,0x1c924910d5288630,0xcd254a54a2182927,0xbbab83ab038c1b05,0xd0400c119bb5ffb6,0x76aced49924bb71,0x9f6acd1ba3a21a21,0xaafba21e21bb5ef4,0x4349244321e89249,0x89b492c927b7880,0x3d8075e701c20324,0x69324960345ba0b] := by decide +kernel
theorem a37 : Q 296 [0x152a954a492488,0x63629554ae552b95,0x4828aa54cdd24b94,0xa487690c3b48104,0x106d15da4da492ab,0xb4f76d6cd60b4952,0x9d52a4920d8c1b4c,0xaa52492052454a91,0x52847632dcd25510,0xd0d8a4082083a8ac,0x909ea496c9d4f7ac,0x3a82c0603c9bb680,0xc36ee0c3603b53cc,0xbc07680d10186c06,0xab2d5f465b9a32a2,0x886ed45124564a4c,0x92598cf6630598e1,0x4a954aa52492218d,0x8a492443a414b269,0x95caa5728874f8c5,0xb9d49aae90c3b481,0x4106d15da93b492,0x55769eed84d77474,0x9241a468a9248149,0x249247305256bf49,0xd488601c33485145,0xa7c1202609609143,0x25736e8e924eac9,0xa7524ad6e05454c9,0xd2c9aa5248d492a9,0x528306aa954ab36a,0xf48a569b9844d565,0xb9a469a69a48ac90,0x996c965b24b7432d,0xc25b05a492468a92,0x4811689e92492052,0x4434a9488601c334,0x85145a3c12126096,0x9143024f36e8e92,0x4903924921866924,0xa94430524d4754a0,0xd8c1b54aa410400c,0x101bb6a7b61b49b5,0x26492ed45da4a20b] := by decide +kernel
theorem a38 : Q 304 [0x2,0x492430cd2492198c,0x334924814922906c,0x60da4082082892d1,0x27bde9354945168c,0x2882d24921836924,0x9240a4b1486c52c5,0x2946c52041041d45,0x6484f5255275f4fe,0xb0ebd1f54aa55292,0x492218d8a5552b95,0x4ae5520a2a9535f4,0xb94902921da430ed,0x2041041b69769369,0x24b6ed45db71f35d,0xfdd254a7564d248a,0x557702a29954a9ab,0xa492352452ac8cfd,0x22a5089aacb734aa,0x55206aa91aa9a69a,0x4d4c90996c92d925,0xb4596e12d82e9a76,0x3eef348c3f9a6d77,0x734fa79a79a51a5,0x595555f4e8cb73e7,0x945145126964a4c9,0x2598e131a2cc60b1,0x98cf63eebaee0dd1,0x9ba33ab7cd1c6688,0xcdd19ba33565b9aa,0xabe7d195151a28a2,0xe86c9a5929324966,0x30598d1663852a55,0x2a9492488630ed4c,0xfd254a5482962dd3,0x2b954ae5520a39d4,0x87690c63f4810410,0x6d15da93b4924976,0x9eed819ade6924ea,0xc9a7524aace05452,0x58b754a491a92559,0x481aaa552b4be5d7,0x2a5169aacb7348d3,0x4d3491592932d92c,0xb6496d165b84b60b] := by decide +kernel
theorem a39 : Q 312 [0x41145b8382,0x1bc4504506ebfe82,0x2822dffc1198a08a,0x8a69a1cd34d3450,0x5afe2822aa0de1c6,0x76d715d0730e33b8,0xb8a2e01c5780749b,0x8c16492f00e4e01d,0x162678466330d86f,0x77ff0dba3374675,0x971d8ce73e337466,0xe8cd5c6e72e32e2a,0x8edaef2e2eba48ac,0x949c2c16492e168b,0x85c293a92426b67a,0x49251240a4924866,0x2619a80904809824,0x120f621041694aa9,0x4ea492558f1a8ae9,0x3ab549320a291c7d,0x6a9154ae50eddf18,0xb70eddf1a4d6f486,0x323a408208248acd,0x61335924aacd67b3,0x5c26b05c19cc339a,0x4b67c19e760cf3b0,0x67202330de9a26c5,0xda68082ee9b3a0b7,0x497492426892ec6d,0xd8524921319dd2b6,0x3a49561e2492490c,0xc4c3350120901304,0x8241ec42082d2752,0xa527524902929524,0x9098cde95b1d2512,0x80904824120908b1,0x820b49248022999,0xd2492557f00e0da4,0x9249ace900706d24,0x8a483601c1b04824,0x4c120908b109a0b] := by decide +kernel
theorem a40 : Q 320 [0x152a954a49,0x248863629554ae55,0x2b954828aa54edd2,0x4902921da430ed20,0x41041b4576936924,0xb6ed45db5b35bcd2,0x49238a58ff02e3fd,0x2495dfd10d23524d,0xd748d35206997d52,0xaf0e43b738019b78,0x71ddb5cd36f3e2bb,0xcfa4ef3e8b249779,0xf244ff0b8c1692a5,0x5292a510d2218c3b,0x54aa5254a21a40a4,0xaa6572a9051d2a55,0xed219554aa41641,0x64106d15da93b566,0x5b25dab3b6066b05,0x90c864321ddfd1a4,0x8759f01a345f2190,0xe75e43a486c90d51,0xd8cfe921b23b6556,0x5532bb2c922b2526,0xb345924b13bc2e30,0x5a49242a49249246,0x9a920524434a900e,0x19a469a0561262dd,0xe09609143026ff6e,0x8e92570741b95202,0xdd7d2495ffd10d23,0x52491a6a4d8f0699,0x3d2aaf0e43b73801,0x9b987c6e2e69b807,0x15e01d276df84925,0xe01c9c03a2dc60b2,0x190c8643187dffc3,0x7490c061bc7390c8,0x73a721d2439486ae,0x3490e5c551db61e5,0xc6e2f2ca48ac949c,0x2e124970b45c2c16,0x85d85145f57b8d05,0x1a69a69a68a69a6e,0x1d826ec4535d34d3,0x4df4572b49fae3f4,0x97eb8fd45fb0fae3] := by decide +kernel
theorem a41 : Q 328 [0x1221a2190d248,0x489a443492d124b2,0x587f4caa510c00e5,0xa33c9fa4e0710d2f,0xb00c560384069301,0x92492c067b6982c8,0x64318790c8787f19,0xd243018cf65e4321,0xea33a486e8ce78e4,0x3a486e90f5d5bfee,0x86f3ceeba48af770,0x92932497bb3deec1,0x720ee06c366cd34b,0x64361a7f4d0d9a68,0x1b370fe2b39d81bc,0xecb46793f3637df4,0xd9915b4c16ca4d92,0x4925b27b661198cf,0x7886f0fe337466e,0x8ceb5e3b19ea33f1,0xba3374673bf0dba1,0xb7437aeadef7436e,0xba48af760b252649,0x2f767bddc2952925,0xea49248d4929bba4,0xb14014910d258807,0x62090482436c1211,0x621f416924eac9a7,0x524ab4e05452a51c,0x7d52925ea49565bc,0xe914113554aa569b,0x7bae52b2dcc5a6ab,0x2dcd234d34d24564,0x84cb6db2d925b459,0x6e12d82d2492a414,0x95b1d248863632d1,0xbd64d24910c60da4,0xddf486347a408208,0x36a4ed26d24925da,0x8bb61d4169249029,0x2a5248154a492443,0x1836906d21836902,0x820da2bb49b4925,0x576fb3ede17a3ebf] := by decide +kernel
theorem a42 : R 336 3 (p [0x2,0x4925ea49240dc69f,0x492d524932050594,0xb01582404c120907,0xb10cac16a94ea4b5,0x49255b700ca9954a,0x4532914e844165df,0x1ad52490a96ab548,0xbaa428a28a48add,0x6492137592eb3dba,0xe17582d52a949254,0xa488630ed52a94aa,0x6572a9051cea4a94,0x902921da436a9020,0x820db4bb5676a4dd,0x64bb5676c0cd77f7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20)))))) (A (A (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25)))) (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31))))) (A (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))) (A (A (s a37) (A (s a38) (s a39))) (A (s a40) (A (s a41) (s a42)))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 339 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x4fe27713,0x7dcc4ce25f12bc2c,0x49f0b12388fc46e2,0x2f76f889c43f0b10,0xbc2c41f0b677c2d9,0xde2070ff87de16ce,0xf85c2c9159213718,0x2c92561f1b013c3c,0xf21ef4447c88f90f,0x388cc7c877ca68a8,0xc3afc88f911f2233,0x1f21cf5792d9ac38,0xeaea233196c37eae,0xb0b11bb1dd8eaaaa,0xaa5331aa633186dd,0x674b59a4c925e2cf,0x78b81e2d678b573f,0x3c86bd11198f9518,0x8f911f21a729a2a3,0xcff22331f3bb11f,0x223e55e4b6197e61,0x65b35863d5d55d61,0x6a98cc61871198c4,0x6ec7763aaaaaa92e,0x172566e492f1617f,0xc5a2f170e2c166bd,0x42ee8aa63455442d,0xeaa2a354c68859c2,0xbe6b54d6a9ad5455,0x319ac2ae5b35853d,0x5d55d616a98cb614,0x755554c66354c6aa,0xa6354c6b315acd26,0xe325e2cf78b81e2d,0xe78b599af509fa2a,0x98d151aa8aa884dd,0x5454612f35aa6347,0x76a9ad535aa6344b,0x6127d6165b35847d,0x5d55d616a98d531a,0xaaaa6331aaa98c9a,0x5ae3d26492f16b8f,0xc5ae3f170e2d71e6,0xbd422e8aa8aa8843,0xd54546a98d108383,0xfcd6a9ad535aa634,0x55319ac1ee5b3583,0xbd5d55d616a98f58,0x5aaaaa6355531aa6,0x354c6632456e349b,0x8c978b3de2c01f8b,0x5e2dc66bd41ce8a,0xa8aa634546aa20df,0x55151835cd6a9ad5,0x31a3bb54d60cf551,0x2d9ac18ea98f585a,0xbaabac2d531aa635,0x5555531aa633192e,0x172566e4aaf167bc,0x582ff170e2dc60b7,0x57829c13f8b31e2,0xe104b823f1663043,0x81fc93181dc0de06,0x7c5817f170815c09,0xf8b6eb811c96ebaf,0x7c07e037017e2e16,0x2fc0f16c5f013e2c,0x962f807f1703c5c3,0x8bc5e2c9c5805f16,0xfc5c38b2716007] := by decide +kernel
theorem a1 : Q 8 [0x1496be95,0x1d34e4dde69e692d,0x3daef8dd659fa777,0xc98e9ddf263a7765,0x97a79a79a4d7bb5b,0xfbada63d746535ca,0xedfe794514512456,0xdd709b8c26e355b7,0x5cf6dd785baee365,0x3963cb0ea96d52d9,0x5fd52bb96cade567,0x2daa55f2abbacb6e,0xb2d953dd65472d94,0xfcb6eb2d927c92e5,0xb2d96cb62072d96c,0xb65b2d98cb6632d9,0x8cb65373194bcb65,0xb24564a4c925accf,0x649203f85c60b293,0xb251f28bb2a3287a,0xa5b283b24ff3593d,0xc9de6b549ced326f,0x935c99ed326392fc,0x96ed33592bda64a7,0x35b4cd6d33598da7,0xb3598da70b2d927,0xc92e6b2d9acb61ff,0x35871cd618f35853,0xcd611f359ac91592,0x93247921c92566b3,0x1bc2e30591fc8ee,0x46f233917c8ae44f,0x22390fc86e42f213,0x907c82e40f2038ff,0xc7ee3ef1f38f7c7a,0xe3cf1e38efc76e36,0xf18f8b7c50e1f707,0x7831c91592131d78,0xe9c92405f0b8c163,0x9fd472e8aa8aa88e,0x3d531a2387551518,0xdfcd6a9ad535aa63,0x358ddd544b66b1b7,0x96e16b5757585aaa,0xaa6354c6631b3aaa,0xaaaaa6354c6631af,0x922b2426492f167b,0xc5c38b27160b1abb,0x2c8d3e5518d1e5d6,0x5d6519feb2dcda63,0x37977632f699ada6,0x6b698c9f597531b3,0xbd4c6cc2cb65b18,0xf96e16b57d59677e,0xbaebaeba922b2526,0xc5f18b92db62f9ed,0x8bf0362fb57cd7a8,0xc3d1551551183aa8,0x8bfd531a22f71779,0xad535aa6b54d6a98,0xcd62e72d9ac5beae,0xa5b85ced55555553,0x1aa63318b5d55553,0x1aa6324564a4c925,0xe2cf78b87160bc59,0x22cf659163caa315,0xfcbacbaca2b7d455,0xf2dcda62a7dd8a7e,0x5dd8a5da7ab4f569,0x9ac51f2bb7f531b3,0xbd4c6cc2cb65b14,0x3eac96e173bd75d6,0x17ac2f585eb0b245,0x6e358bb17dc6e371,0xb17cf6c5f858bee3] := by decide +kernel
theorem a2 : Q 16 [0x21,0x5f0684fc1899d468,0x47c1a8f0683f41ba,0xbd04ea340fa8d02,0xe80f3bf9bdd4669f,0x5198bcabe4e7213a,0x8ee6a351a01c1649,0x24a4c925acd16087,0x84ffe7f73f79f9cf,0xbe7d73e79f1cf7e7,0xb73d79e9cf3e7973,0xc79e1cefe6ef3739,0xb7cd8e6bf34799bc,0xc0e5ff2e7971cb2e,0x55725f901c96e3ff,0x1bf8cbc5de297113,0x9ddca9e76f3b39d7,0xceae74f319d1ce7f,0xb39b9cbcc672738,0xfc2ce2e1d70cf857,0xc25e0ff06b922b24,0x264aac925667b037,0xc2e305d270fa5474,0xd2707d79a79a4dff,0x6b26f7e4c74931f9,0x31d3bb3598e9dd9b,0xbcdce6dfe69e6935,0xd2eb698fdcd6d335,0xb4c43fcf26b359ac,0xd648ac9249249256,0x67b033d6dc6f3e79,0x647aa23e44663e4d,0xae23e4d9e5345466,0xc735ff3ceef7623e,0x55e4b66b25796ca9,0xe6b35baa6b575858,0x8c46aaa233188cc6,0xa98d531aaa922b25,0x26492f167bc5938b,0x81e2de749abe951d,0x34e4f5e69e69353d,0xac9a7dd6697a498f,0xc98e9dd9acc74eec,0xd1f4f3bbddf349ae,0x975b4c94e6b699ad,0xa6217e79359acd66,0xb59d2d66b359acc9,0x25acd6605f55fae3,0xd72fcf26874447c8,0x8f933f88cc7c99dc,0xa68a8ccdfc88f9e4,0xbee635792d9ac7de,0xa9ac466335999d5d,0x616231188cc62331,0xaaaaaa94cc6a98c9,0x15929325578b3de2,0xe1c5938b573d265f,0xa4caf4993e932398,0xff9a79a4c6f6b262,0xf313987e9ddf263a,0x7766b30b98cc1f4e,0xecc0e5ffa79a792f,0xb98cd7494fda63e7,0x35b4c64e6b69883f,0x9e4d66b359ac19e4,0x8ac261324264aad6,0x67b02b813dc60b35,0xea5ef45545544bce,0xaa25df54c68975cb,0x9e5c735aa6b54d66,0xbddadfcb66b1efab,0xaaa6b147aa633596,0xfd555554c6a98d53,0x1aa6355531aa6331,0x96dc915929324978,0xb3de2eb78b79e2c9] := by decide +kernel
theorem a3 : Q 24 [0x27bd3cee,0xa8d131baa344c6ea,0x8d131ba9df51899d,0x3ae9cf4e3a6fd36e,0x8ba8ba8d745d4139,0xf7f557544c7e8baa,0xaa45746546512ba2,0x8a28a28924924921,0x3249599ec13f0b8c,0x17cf2c8f47951dcc,0x47ca33ca68a8cf6f,0xc88f91198f94d788,0xf95792d96ca0e5b2,0xbf96d34eaeaaeb0b,0x1188d531aa233188,0xcc6634cf94cc6a98,0xcc699755526964a4,0xc925e2d178b27170,0xe2c174a63e951aa9,0x877547c98e951a26,0x375474d39377951d,0xcf9a518f6ba81f3d,0x7d3cd3cd28d2ab24,0xff465465127f3ca2,0x8a2898d66b315acd,0x26492cc6b331c0cc,0x60be795ffa223e79,0x4a398ca68a8cf4fc,0x88f911f22331f297,0xf5792d9ac89eaea2,0x331ea9775758588c,0x46233188cc6aaaaa,0xa5331aa6331a5bc9,0x15929324978b3de2,0xe1c5938b05d2967a,0x4cae95f4abbaa3e4,0xc74a8d131baa3a69,0x4a7bbcd3ca51cc76,0xba8173cfd3cd3c99,0xfe931ba3495bc9ee,0x4474471f28cfd194,0x48fc879f90d3a28a,0x210f441be93f49b9,0x2492932496b3a182,0x5c11ee3573a4bd24,0xe91f48ba43d20e8f,0xf47ba3bd1ce8df46,0xba33d18e8b7433a0,0x3cf2e6ff3679a9cb,0xce5a72b393bc87e3,0x715b88fc2de1374,0x5fc24924a4c925ac,0xd173305db6fed129,0xda53b516e8a8f667,0x8fb4a7694ed56dc4,0xc76a2bcb66b21bab,0xaaba8abf131ea8a7,0x2994d55713194cc6,0xaab898ca66331a27,0xc915929324978b3d,0xe2e1c582f164b289,0x77546aa23dd51a2a,0x331a21dd51a26375,0x4687f43ba1bdd45d,0x45d433a2a3d99e1d,0x945945944bbeef8d,0x55485e8ca88bfe5b,0x9a28a2a345468a8d,0x15198d0be4924a4c,0x92598cf66384c6e3] := by decide +kernel
theorem a4 : R 32 3 (p [0x14,0xa93d48f934ebf34f,0x34a3bed43fa0fcff,0xf4f34f34993cd74e,0x4cf9ea97547f263a,0x550fc98e953feed4,0xef698da6a6fdda99,0xd94e52723f8e7c6a,0xe6b16789ff9e4d66,0xb359ac9159293249,0x2496b33d82de1718,0x2d4bea57a547c98e,0x951f263a4cafa98e,0x951d2a4f523e4d39,0xfcd3cd28e7b50ee8,0x373fb9fbe9e69e69,0xd692c7b2477d59d5,0x913bf3cebaeba924,0x92492492db59a2c1,0x5f0b8c1793c9a71d,0x37e9b7647e4d7fe9,0x4f46ffed0de82f3f,0x39c1d91e7cfc9a8f,0xd91f93343991cbdf,0x932c3943c8be3971,0xa38c3c57e25f6479,0x5ff26a37517a89d7,0xfe6350fa85e16a0f,0xfd98d40e9ff85a7d,0xc3de1af0bb84fc22,0xe0e724564a4c9259,0x24acd160a785c60b]) = true := by decide +kernel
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
theorem a0 : R 0 1 (p [0x8b88788387f87b,0x87787386f86b8678,0x6385f85b85785384,0xf84b84784383f83b,0x83783382f82b8278,0x2381f81b81781380,0xf80b807922b25264,0x92d667b00785c60b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378908668748575547 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127222__k13

open PEqualNP.Outside.V_meta_127222__k13 in
theorem PEqualNP.Outside.V_meta_127222__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378908668748575547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378908668748575547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
