import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127608__k13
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
def target : Nat := 17852486372795875589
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
    have cert : Matrix.binateCliqueM (rootState 7 u).words 22 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 22 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [10, 42, 43]) run (by decide +kernel)
    have two : successiveDrops target 0 [10, 42, 43] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], #[0xb,0x13,0x23,0x7,0x43,0x1b,0x33,0x83,0x2ba8a00,0x2b,0x103,0x63,0x27,0x17,0x4b,0x53,0xa3,0xf,0x2ba8a08,0x47,0x143,0x93,0xc3,0x8b,0x15,0x69a480,0x87,0x308a20,0x920a08,0x18e3080,0x5b,0x183,0xb3,0x123,0x2ba8a20,0x2498608,0x9b,0x30e1820,0x10b,0xd,0x79e388,0xcb,0x203,0x19,0x29,0xab,0x113,0xc20a08,0x2be1000,0x608a20,0xd3,0x4f,0x55,0x107,0x67,0x1d,0x95,0x6b,0x97,0x69a180,0x328a39c,0xa7,0x57,0x3beb288,0x23a8a00,0x163,0x308698,0x2ca29e4,0x238b2d8,0x2388a00,0x2498308,0x133,0x3be3080,0x3ba8a00,0x35,0xebaca0,0x37,0x59,0x1208a20,0x21830e0,0xc7,0x19e69a0,0x9218e0,0x111,0x193,0x3288a00,0x69a388,0x2ba9208,0x32a8a00,0x31,0x121,0x2499208,0x39,0x8d,0x115,0x221,0x283,0x69b080,0x1ae1000,0x308aa8,0x3be1000,0x99,0x153,0x3b,0x8f,0xa9,0xd5,0x259e388,0x3be4100,0x29a2cf0,0x2ba9000,0x3beb2a8,0x75,0x69b288,0x23a8a08,0x328a398,0x25,0x1a3,0x211,0x59e388,0x16db288,0x1fffbe0,0x2182498,0x2ba8400,0x2dbeba8,0x73,0xe3,0x105,0x243,0x11e69a0,0x1820a08,0x32e1000,0x69,0x129,0x3be9208,0x79,0x91,0xb1,0xe9,0x259eba8,0x2cbaba8,0x3298400,0x3be5000,0x131,0x308aa0,0x1698400,0x2388a08,0x2398100,0x2d,0xa5,0xd9,0x109,0x31e69a0,0x3beb2d8,0x1f,0xa1,0x14b,0x161,0x191,0x1d1,0x213,0x303,0x238b298,0x249a388,0x2ba9200,0x71,0x85,0xcd,0x11b,0x151,0x321,0x120a08,0x49a388,0xa08698,0x18e2480,0x2be0400,0x2be1820,0x32db4f0,0x3be69a0,0x3be9ae0,0xb5,0xb9,0xf1,0x1a1,0x1a9,0x251,0x2a1,0x308100,0x609000,0xebacf0,0x16db4f0,0x1aebbe4,0x238b2e8,0x24a8a08,0x29a2cb8,0x2bbedf4,0x2be0a00,0x2ce1000,0x30e0c20,0x3498400,0x3498608,0x4d,0x51,0x6d,0x89,0xad,0x149,0x185,0x205,0x261,0x3a1,0x421,0x309000,0x608100,0x608300,0xae3080,0xbe69a0,0xe9a480,0x18e2180,0x1aa8a00,0x1ae1820,0x238b2e0,0x249b288,0x24baba8,0x29a0a08,0x29baba8,0x29e1000,0x2bbacf0,0x2be3080,0x2be69a0,0x30e0a20,0x329a4f0,0x32e9ae0,0x32ebbe4,0x3be0100,0x3be69e0,0x3be8a08,0x3beb298,0x61,0x65,0x119,0x125,0x12b,0x1a5,0x1e1,0x420a08,0x49b288,0x79a480,0xaab080,0xeba9a0,0xfbeba8,0xfbebe0,0x1698608,0x1aeb288,0x2198308,0x23e4100,0x2498a08,0x249a3a8,0x249aba8,0x249b2a8,0x2598608,0x29e7be8,0x2ba8608,0x2be1800,0x3082198,0x30a8a20,0x33e4100,0x34db288]⟩
def E : Array Nat := #[0x5555555555555555,0xff000000ff000000,0xcc00cc00cc00cc00,0xfafafafafafafafa,0xfffff0f0fffff0f0,0x33ff33ff33ff33ff,0x505050505050505,0xc0c0c0c0c0c0c0c0,0xffffcc00ffffcc00,0xcccccccc00000000,0xff00cc00ff00cc00,0xfcf0fcf0fcf0fcf0,0xffff0000ffff,0x3333333333333333,0xffffccccffffcccc,0x33ff000033ff,0xccc0ccc0ccc0ccc0,0xffffaaaaffffaaaa,0xf0f0f0f0f0f0f0f,0xffff000000000000,0xff00ff0000000000,0xf5f5f5f5f5f5f5f5,0xf0f0f0f000000000,0xff33ff00ff33ff,0x30f030f030f030f,0xffccccccffcccccc,0xff00ff00ff00ff,0xfcfcfcfcfcfcfcfc,0xffffcccc00000000,0xfffffcf0fffffcf0,0xffffffff,0x8888888888888888,0xff00000000000000,0x555500005555,0x33ff000033ff0000,0xfffffafafffffafa,0xcccc0000cccc0000,0xf3f3f3f3f3f3f3f3,0xfff0fff0fff0fff0,0x5555000055550000,0xffffccc0ffffccc0,0x333f333f333f333f,0x7700770077007700,0xaaaa0000aaaa0000,0xc8c8c8c8c8c8c8c8,0xcccccccccc00cc00,0x7777777777777777,0xffc0ccc0ffc0ccc0,0xffffff00ffffff,0xccc8ccc8ccc8ccc8,0xf3fff3fff3fff3ff,0xffcccccc00000000,0xffffff00ffffff00,0xffaaffaaffaaffaa,0x30f0000030f,0x3300000033000000,0xccccffffccccffff,0xff005500ff005500,0xf0f00000f0f,0xcc88cc88cc88cc88,0xccccc0c0ccccc0c0,0xfc00fc00fc00fc00,0xffff5555ffff5555,0x50500000505,0x3333000033330000,0xc0c0c0c0c0c0c0c,0xdddddddddddddddd,0xf3fff0f0f3fff0f0,0xfff0f0f0fff0f0f0,0x3737373737373737,0xcccccc00cccccc00,0xff00f000ff00f000,0xffff00ffffff00ff,0xffff8888ffff8888,0xffffffffff00ff00,0x333f0000333f,0xff000000ff00,0xccccccc0ccccccc0,0xffccffcc00000000,0xffccffccffccffcc,0xfff0fcf0fff0fcf0,0x400050504000505,0xbbffaaaabbffaaaa,0xc4c0c4c0c4c0c4c0,0xfafa0000fafa0000,0xfbfffafafbfffafa,0x3ff03ff03ff03ff,0x33333333ffffffff,0x3337333733373337,0x3377337733773377,0xf0f0f5f5f0f0f5f5,0xf3c0c0c0f3c0c0c0,0xf5f5f0f0f5f5f0f0,0xfcfcfcfcfcf0fcf0,0xffcc0000ffcc0000,0x3300330033003300,0x3700370037003700,0x5050505050505050,0x5500550055005500,0xcc00ffffcc00ffff,0xcdcdcdcdcdcdcdcd,0xf0f00000f0f00000,0xf7f0f7f0f7f0f7f0,0xff88ff88ff88ff88,0xffffccc8ffffccc8,0x777700007777,0xaaaa0000aaaa,0xffffffffffff,0x3f333f003f333f,0x505000005050000,0x2222222222222222,0x33ff30f033ff30f0,0x3737050537370505,0x5555505055555050,0x7777000077770000,0xaa00aa00aa00aa00,0xaaaaaaaa00000000,0xaaaaffffaaaaffff,0xc8c8fafac8c8fafa,0xf000f000f000f000,0xf2f2f2f2f2f2f2f2,0xf5f0f5f0f5f0f5f0,0xfa00fa00fa00fa00,0xfcf8fcf8fcf8fcf8,0xff000000ff00ff00,0xff000500ff000500,0xffc0ffc0ffc0ffc0,0xffc8ccc8ffc8ccc8,0xfff0fff000000000,0xfffafffafffafffa,0xffff0000ffffffff,0xffff5050ffff5050,0xffffc0c0ffffc0c0,0xffffcc88ffffcc88,0xffffccc000000000,0xffffccccffff0000,0x333300003333,0xcccc0000cccc,0xffff00000000,0xf030f000f030f,0x33333300333333,0xcc00cc00cc00cc,0xf0f00000f0f0000,0x3333333300000000,0x333333ff333333ff,0xc4c4c4c4c4c4c4c4,0xcccccccccccc0000,0xccccccccffffffff,0xccccffffcccccccc,0xccffccffccffccff,0xeeeeeeeeeeeeeeee,0xf0f0fffff0f0ffff,0xf3f3f0f0f3f3f0f0,0xf3f7f3f7f3f7f3f7,0xf8f8f8f8f8f8f8f8,0xfafaaaaafafaaaaa,0xfafaf0f0fafaf0f0,0xfafafafaaaaaaaaa,0xfcfcfcf0fcfcfcf0,0xff00cc00cc00cc00,0xff00ff00cc00cc00,0xfff0fcf000000000,0xffff0000cccc0000,0xffff3333ffff3333,0xffffcccccccccccc,0xfffffff0fffffff0,0xffffffffcccccccc,0xffffffffffff0000,0x333700003337,0x337700003377,0x303030303030303,0x307030703070307,0x30f0000030f0000,0x500050005000500,0x505050555555555,0x505555505055555,0x5ff05ff05ff05ff,0xa0a0a0a0a0a0a0a,0x30f030f030f030f0,0x3333333f3333333f,0x3333ffff3333ffff,0x37ff050537ff0505,0x4400450544004505,0x5450555554505555,0x55555555ffffffff,0x5555ffff5555ffff,0x55ff55ff55ff55ff,0x7700440077004400,0x7777444477774444,0x7777555577775555,0x8800880088008800,0x8888000088880000,0x8888888800000000,0x8888aaaa8888aaaa,0x88ffbbff88ffbbff,0xa0a0a0a0a0a0a0a0,0xa8a8a8a8a8a8a8a8,0xaa000000aa000000,0xaaaa000000000000,0xaaaa8888aaaa8888,0xaaaaa0a0aaaaa0a0,0xabafaaaaabafaaaa,0xbafabafabafabafa,0xbbffbafabbffbafa,0xc800fafac800fafa,0xcc000000cc000000,0xcc00cc0000000000,0xcccc000000000000,0xcccc8888cccc8888,0xcccccccc44444444,0xcccccccc88888888,0xccccccccc0c0c0c0,0xd0d0d0d0d0d0d0d0,0xdc50dc50dc50dc50,0xddddccccddddcccc,0xecececececececec,0xeeee0000eeee0000,0xeeeecccceeeecccc,0xf4f0f5f5f4f0f5f5,0xf5f50000f5f50000,0xf7f7f7f700000000,0xf7f7f7f7f7f7f7f7,0xfa000000fa000000,0xfcccfcccfcccfccc,0xfcf0cc00fcf0cc00,0xfcf0fcf0cc00cc00,0xfcfc0000fcfc0000,0xfcfcccccfcfccccc,0xfcfcf0f0fcfcf0f0,0xfcfcfc00fcfcfc00,0xfcfcfcfc00000000,0xfcfcfcfccccccccc,0xfcfcfcfcf0f0f0f0,0xfdfdfdfdfdfdfdfd,0xff00f500ff00f500,0xff00fc00ff00fc00,0xff050000ff050000,0xff550000ff550000,0xffaa0000ffaa0000,0xffcccccccccccccc,0xffccf0c0ffccf0c0,0xfff00000fff00000,0xfff0ccc0fff0ccc0,0xffff000055550000,0xffff0000aaaa0000,0xffff0000f0f00000,0xffff0000ff000000,0xffff0505ffff0505,0xffff30f0ffff30f0,0xffffa0a0ffffa0a0,0xffffaa00ffffaa00,0xffffaaaaffff0000,0xfffff000fffff000,0xfffff0f000000000,0xfffff0f0f0f0f0f0,0xfffff0f0ffff0000,0xfffff5f500000000,0xfffff5f5fffff5f5,0xfffffcfc00000000,0xfffffcfcfffffcfc,0xffffff00ffff0000,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0x30f0000030f0,0x3333ffffffff,0x55550000ffff,0x55ff000055ff,0xf333f000f333f,0x37333700373337,0xf030f000f030f0,0xff03ff00ff03ff,0xff30f000ff30f0,0xff33ff33ff33ff,0x20a030f020a030f,0x303030f0303030f,0x30303ff030303ff,0x30f030f33ff33ff,0x30f33ff030f33ff,0x555055505550555,0x707070707070707,0x1515151515151515,0x22aa23af22aa23af,0x32fa33ff32fa33ff,0x3333777733337777,0x33ff33ffffffffff,0x4444444444444444,0x5555555500000000,0x5555777755557777,0x5757575757575757,0x77007700ff00ff00,0x7777777700000000,0x77777777ffffffff,0x77ff77ff77ff77ff,0x8888cccc8888cccc,0x8888ffff8888ffff,0x88aaaaaa88aaaaaa,0x88ff88ff88ff88ff,0xaaaabafaaaaabafa,0xcc000400cc000400,0xcc44cc44cc44cc44,0xcccc4444cccc4444,0xccffffffccffffff,0xcd00cd00cd00cd00,0xcd05cc00cd05cc00,0xcdcd0000cdcd0000,0xd5d5d5d5d5d5d5d5,0xdcdcdcdcdcdcdcdc,0xdd00dd00dd00dd00,0xdd55cc00dd55cc00,0xdd55dc50dd55dc50,0xdd55dd55dd55dd55,0xddccddccddccddcc,0xdddd0000dddd0000,0xdddd5555dddd5555,0xdddddddd00000000,0xdddddddd55555555,0xddddddddcccccccc,0xeaeaeaeaeaeaeaea,0xf0f0f0f050505050,0xf3f3f3fff3f3f3ff,0xf555f555f555f555,0xf5f55555f5f55555,0xf5f5f5f555555555,0xf700f700f700f700,0xfaaafaaafaaafaaa,0xfdf5fcf0fdf5fcf0,0xff004400ff004400,0xff00550055005500,0xff00dd00ff00dd00,0xff00ff0055005500,0xff050505ff050505,0xff05ff05ff05ff05,0xff555555ff555555,0xff55ff55ff55ff55,0xffff0500ffff0500,0xffff4444ffff4444,0xffff5500ffff5500,0xffff555500000000,0xffff555555555555,0xffff5555ffff0000,0xffffdddd00000000,0xffffddddffffdddd,0xffffffff55555555]
def p8u4d0 := pageBank E 12 1 9 #[0x1fc]
def p8u4d1 := pageBank E 11 8 14 #[p [0xfbedbfb6def7,0xbb9f6ddfb77ac3f3]]
def p8u4d2 := pageBank E 10 29 23 #[p [0x706f74e09f69,0xc1f75381bea7036d,0x4e0dea9c13e5001d,0xfa087de4106fc820,0xdb90437b2084fa41,0x77c820ef10001fa],p [0x343efa687cf,0x4006feb61f5d6c1b,0xbad8367530fb6a60,0xded4c1b5a986f34e,0xfbe9c0dfd381b7a]]
def p8u4d3 := pageBank E 9 6 31 #[p [0x38360ddc80041bf,0x1109837a220e06fc,0x40020ef8800003f1]]
def p9u3d0 := pageBank E 12 1 9 #[0x1fb]
def p9u3d1 := pageBank E 11 24 15 #[p [0xff6e7ec4f9c,0x1fb7ff4fbe8dfd1b,0x7a6ff4dee93fd27d,0xa3bf477a81fd03f2],p [0x53f657ec2fd8bf,0xb97f67feecfda5fb]]
def p9u3d2 := pageBank E 10 169 26 #[p [0x200fc81,0x403f22500fc83c03,0xf201147c8fc03f20,0x300fc87003f2000b,0x7c90c03f2010ffc4,0x41bf1010dfc4042,0x7f101077c40003f9],p [0xe307a81,0x1de226077a838df,0xea2c00fc84803f20,0x147e8007ffa2000,0xfc80087fa0106fe4,0x41b790109f64041,0xdf91400fc82803f2],p [0x3077a80,0xc1fa1c077a8101d,0xf200137e8801dea0,0x37fe83837f91407,0x7a83921ea02077a8,0x141dea2c077a8481,0xdea0e20faa901dea],p [0x309f688,0x27da13217684d65,0xd214077e8281dea0,0x487e8081dfa0507,0x7e8941dea0f077e8,0x3c1dea12077e8388,0x3fa0020fe80149fa],p [0x209fe81,0x427da0047fe80c27,0xfa1c09f681027d20,0x217e80165f21409,0xf682827da0209f68,0x9427da0f09f68b02,0x7da1209f684d1fda],p [0x24fe80,0xc37ba040dfc8012d,0xfa140dee82837ba0,0x50dee89437ba0f0d,0xee8b037ba120dee9,0x2437ba1c0dee8103,0x7b2200deea5837ba],p [0xd0ffe42,0x81b7a0d45de80c1b,0x7a0d26de8701b7a0,0x406dca601b7a2006,0xde835157a3906de8,0x34d77a7606de8343,0xf79020dee81437fa],p [0x45fe80,0x81b7a0506de8941b,0x7a0f06de8b01b7a1,0x206de80c1bfa0026,0xfe8701bfa0406fc8,0x131fa00457e8007,0x3fa0035fe800edfa],p [0x41fe80,0x129fa020fbe8143e,0xfa250fbe83c3efa2,0xc0fbe8483efa830f,0xbe80c3efa1c0fbe8,0x103ef2200fbea503,0xefa1406de8281bfa],p [0x5eec0,0x113fa005d7e80045,0xfa0201eec1407fb0,0x4dec0019fb0003,0x7e80157fa02027cc,0x1007f30003fc8005,0xffa140fbe8283efa],p [0xd9fa1405,0x3ec00b1fa000d7ec,0x63fa05015ec007,0x7fa005afe8003afb]]
def p9u3d3 := pageBank E 9 220 34 #[p [0x2801077c,0x4000521f10401077,0xc428041df11e0107,0x7c408a01df1020e2,0xfc4000483f100a4,0xfc40004c1f1001,0x6077c4009803f100,0x2f00fc400b003f10,0x1200fc4008003f1],p [0x1606fc,0x4026003f10001457,0xc400e403f1000111,0x7c402e803f10a010,0xdfc4012403f10096,0xfc4100427f10a0,0x109f4400051ff106,0x109fc4005827d10,0x1217c400000ff1],p [0xc00fc,0x800040df1000155f,0xc40004dff1008300,0xfc4025003f128010,0x6dc450041bf10001,0x45fc410041b710a0,0x106dc478041b717e,0x106dc418041bf10,0x126fc4e0041bf1],p [0x280a00bc,0x80004b1f1001a00f,0xc8000463f10a0200,0xdc8000477f100015,0xafc4007402f2000b,0xec8000513f1007,0x600fc400e803b200,0x135fc4100c03b20,0xa0300fc800240372],p [0x790772,0x8000451f100001d6,0xe800fc03f1004300,0xfc560041b7124010,0x6dc400fc1b790000,0x117e40834d771000,0xd115e4900427d140,0x109f4490041df10,0x17fe40004d9f1],p [0x41374,0x80000f3da040e0de,0xe4283837f900600d,0xee4203837f100260,0xdfe400000df90a02,0x75a82838836a009,0x90772810101de208,0xe20f8810981dea0,0xa260772820981dc2],p [0xb076e,0x800741cea000b076,0xa8003845f9000520,0xde8000133da04030,0x76a8280c1dea0009,0x75a800301dea040,0x4077c8001083f208,0x30778800380ff10,0x2137e800144dda],p [0x52176,0x8001085d200000b7,0xc4a02826da001a09,0xf68007426da000b0,0x9e68100c279a0009,0x9d68001827d9002,0xf09f64104c85da28,0xa073a800681dea0,0xa02075e800741cfa],p [0x70dfc,0x4a02836ba001d0da,0xe8006d13b90a490d,0xcea481037b200009,0x4ee82808275a0403,0x9ee8280c27da000,0x909de8003027da00,0x609fe4101027d20,0x80309f48000885fa],p [0x80306dc,0x820349b72000706d,0xc400024f7a002f06,0xde420e41b7200c20,0x6dc8006837ba0a02,0xdce80014937a0a0,0x30dee80024373a00,0xc0dee8101037b20,0x49027c8200c37b2],p [0x606fe,0x400149b7a040406d,0xc8200c1bf2000426,0xfc8001c1bf100051,0xcde8001073f20000,0x617c850343ef9005,0x806de402541b7a00,0x8306de400301b7a0,0x325e800181b79],p [0x7d0fae,0x8100c3eba0a030fb,0xe800243e7a000c0f,0xbe810103ef208030,0xfbc8a0281a7a0058,0x6fe400012bfa001,0xa06de800741a7a00,0xb06ce8100c1b3a0,0xa0306de800301bfa],p [0xcfe,0x800080dba0005037,0xe80000477a000418,0xfc8101007b300090,0x25cc00100df20002,0x3fc8000c0ff2000,0x39de8000057ba00,0x3eee800683efa0,0xa020f9e8002c3eba],p [0xa36,0x3e80050b0fa00004,0x6fe80014637a0002,0x1dde8000212fa000,0xc6e8000c63ba0a,0x201cec000c77fa0,0x85e8000819bb]]
def p9u3d4 := pageBank E 8 127 41 #[p [0x24,0x213b880180109f4,0x40020090be200000,0x80ff100000607f88,0x340107784a02008,0x3ae200e8041cf100,0x2c020ed8800a0120,0xdc40004c807a2000,0x17df100084c01f,0x8800a2600f440003,0x9806e20000ac03b1],p [0xf201e880007d00ec,0x680a00834e200025,0x403f10068020db88,0x3a01069c400b008,0x366201d0041b3110,0xc020d9894060106,0xdc400c00837e2002,0x8e4037100149201b,0x894040109d444030,0x84f6250180427d1],p [0x7401d880003a06ce,0x4000000af7200500,0x4d8f100500258788,0x146fc4005008,0xc6e2001004777100,0xc0231d894040300,0xcc8003008efe2001,0x3003b200000219f,0x8800401036c40050,0x81be20000044771],p [0x8207f880060e03f8,0x40050109ab400101,0x4dd200004c07e88,0x340e0dea4a02070,0x6e7220203837b100,0x84c1bdc800a260d,0xf640041306fa2000,0x80db900000a06f,0xc800004037c4a021,0x303a942020981dc2],p [0x14,0xc13ec8000000cfe,0x44040184f2400481,0x275200100c13e88,0xa0221568002021,0xba4001018279900,0x2619ec80002b09,0xe640000706372501,0xc1d2a0008180ed,0x5080803076880090,0x203ac40010380ff1],p [0x10bc80080606dc,0x400303836e200383,0x49b710000560d9c8,0x7706dc8039038,0x36e20002f81b7100,0x368ddc8012040d,0xcc80002481fe2000,0x31b9280806138,0xd000013085e40020,0x604f3400101827b9],p [0x8,0x181f5d0808030fac,0x80090207ce400103,0x1b3a0000320dfc8,0x40606ce4005030,0x36f220200c1b3200,0x100c0df880040706,0xdc400303837e2000,0x1c9bf100000077f,0x900003903fc40003,0xe836720000641b79],p [0xa0318ce,0x8002018ee7400003,0x63ba00000419dd0,0x618ee4005010,0x1a7400001877f900,0x100631d900000408,0x5c80020201b64000,0x1c63f100080607d,0x900000903dc80000,0x301fe250100c3e3a]]
def p9u3d5 := pageBank E 7 39 48 #[p [0x20209837910000,0x28080d3900001010,0xdb1005018046331,0x20180477310000,0x600463b100001004,0x33b1005010040d31,0x81877f00020,0x60041b3100000864,0x1bf0a02018042711,0x20600427910000,0x100c0fb100000024,0xf71005010980351],p [0x10641b390020,0x20181b310020181c,0x1b310000301c1bf0,0x1021710000,0x1c41b7100501018,0x27190000000833b9,0x204c21510020,0x201827910000104c,0x339900000000e3f1,0x2018380fa10000,0x48380f6100001098,0xfd1005010983719],p [0x6463b900002818,0x6339000010187739,0x201863b10000,0x181c63b10000001c,0x2171000010180fb1]]
def p9u3d6 := pageBank E 6 3 38 #[p [0x20301c1b30802,0x61dcc2008641b30]]
def p10u2d0 := pageBank E 12 1 9 #[0x1fa]
def p10u2d1 := pageBank E 11 33 18 #[p [0x97e8f1f,0xa13fe807fa287e8e,0x9fa1b7e811fa0e7e,0x989fa027e809f210,0x7e92ffa00fe403f1],p [0x547e82bf,0xa25fe82ffa83fe81,0x5fa53fe8ebfa837e,0x805fa1afe8cdfa02,0xfe84bfa07fe859fa],0x29fa]
def p10u2d2 := pageBank E 10 254 27 #[p [0x7807e201147,0xc47e01f89e003f11,0x3807e20300fc4a00,0x1f8804c7f1a7007e,0x20800fc43801f880,0x4c5f10b007e2000b,0x7c4031ef890c03f1],p [0x21807f21400f,0xc55001f885403f12,0x5807e21700fc60e0,0x1f882803f153807e,0x2018ffc6ae01f880,0x803f11a807e26600,0xfc40a01f889403f1],p [0x16007f22c00f,0xc42401fc84803f10,0x8a3f23f00fe4060,0x1fc9d003f11b007e,0x21c00fe58801f881,0x3f10005bf22000,0xfe44001f8a5c03f1],p [0x340837400346,0xe80820f900137fa1,0xbff20017fe400d,0x9fd25c41f20a007f,0x20a00fe4ea01f8c1,0x803f101007f20500,0xfe44a01fc83c03f9],p [0x13813e40401f,0xc8a004f90105bf20,0x2023a41c027c8080,0x7f88000ff100307f,0x40f107e82420f900,0x181fa0012bf44a10,0x5e8004abd0017ffa],p [0xb7f40003f,0xe42804f905409f22,0x5813e4040bf48080,0xaf900809f21a813e,0x4042afc84804f901,0x409f202097e40f02,0x7c8087bf920809f2],p [0x413f4050e7,0xe81e1cfd04839fa0,0xfbf4270e7e800c,0x5fd001f5fa00363f,0x402027e80055fd00,0x49fa020b3e41202,0x7c80803fd0d809f2],p [0xf3f402047,0xe80a08ed03c11fa0,0x217f40042de8060,0x8fd00c11ea001ff7,0x4009f7c8281cfd00,0x1cffa0e02bd4020e,0x7e86a1cfd001c7fa],p [0x900ff40c01f,0xe8000cfd00c0df90,0x1bf20027be8005,0xffd014a1fa07943f,0x4123a7c800c6fd00,0x1f7fa002eff20077,0xfe86c02dd0146dfa],p [0x47d41401f,0xe82a03dd05c07fa0,0x500fd40067fe8040,0x3fd00807ba3300ff,0x40501fe81e03fd00,0x19dfa0480ff40004,0xfe81203bd000137a],p [0x900af40f095,0xe8242cf9048597a0,0x908bf200117e400f,0xdfd03cf1fa00383f,0x400a2fc800817d00,0x1e5fa1380b740513,0xfe81e27fd00023fa],p [0x782f740005f,0xe8000bdd00191fa1,0xa83ef40507de81e2,0x5fd03c4bea07896f,0x40063fe8009dfd00,0x1b5fa09052f41205,0x7e82475f9001a3fa],p [0x123f4a602f,0xe80a3dfd0007bfa0,0x327f405017e80a0,0x2bd0d40bfa00343f,0x40512fe800e5fd00,0x3bfa07875f4000e,0xbe81e0afd03c15ea],p [0x102bf445017,0xe80045fd06805fa0,0x6bf40023fe86a0,0x2dd001c9fa00273e,0x4007f7e80a14bd01,0x42bfa25817f4050b,0xf680a0afd01491fa],p [0xa02bf414053,0xe82a0a7d22015fa0,0x223f40074fe800a,0x3fd00143ba53829f,0x4007e7e800b9fc80,0x1ebfa0034ff44b01,0x6e80021fd0082ffa],p [0xfffd0014bfa0,0x24ff4a80a3e8010,0x5fd001effa000bbf,0x400177a82a177d00,0x201fa003a3f4004f,0x7c800f6fd001a9fa]]
def p10u2d3 := pageBank E 9 593 35 #[p [0x785be2002,0x70b7c4002c03f880,0x5925f1007505be2,0x1c0b7c402a001f,0x8804ec03f1009c80,0x7e2015600fc43c86,0x1f8804d003f1436,0xa807a200d500f440,0x1d401f88005887f1],p [0x20098be2008,0x400fc40c0262f880,0x4cc03f1006e007e2,0x10200fc4002c28f,0x8800fc2df1004900,0x7e200140b7c4002c,0xaf8800082df1000,0xb373e201020b7c40,0xa16f8800584bf1],p [0x304007e2060,0x800f8400fe01d880,0x265f1140e007e2,0xe700fc4701401f,0x8107003f1350e00,0x7e200e300fc40208,0x1f88287003f10f0,0xe007e23801147c40,0x7c01f89387003f1],p [0x2f807e20a5,0xfc43ca001f881,0x4c7b1050098fe2,0x15100fc400f401f,0x8804e003f1007700,0x7e200ee00dc40258,0x1f88102003f1050,0x4007a21e0800fc40,0x10a01f8802140371],p [0x67807e2040,0x300fc4080601d8b3,0xc03f10501807e2,0x1e0300fc4019c01f,0x88480c03f1000480,0x7e2120300dc40012,0x1b88180451f10c0,0x1807e2000c00fc40,0x26e01f88013c02f1],p [0x96807e200f,0xd00fc43cf001f880,0x38003f10000507e2,0x8100bc401e401f,0x89380803b1051380,0x7e21e2700fc40022,0x1f88004403e1140,0x1807e22a0300ec45,0xc0601f88500c03e1],p [0x5807e2000,0xb00ec4d41e01b882,0x83c03710f12807e2,0x2801145c4280228f,0x88100451710f008a,0x2e2005d00fc75c02,0x28f88035c03f100a,0x9007e27e3a00ec40,0x7401f8800e803b1],p [0x51e807e2003,0xd00fc4000272f882,0x80803f10501006e2,0x6a0500fc401a001f,0x88289403f1007280,0x7e2013a00fc4003a,0x1f88787402f1000,0xe805e21e0a00fc43,0xc1401f08782c03b1],p [0x22807e2340,0x200fc4003401f880,0x53403f10023807e2,0xe400fc4000142f,0x8803f803f1050a00,0x6e20a1500fc52c0a,0x1f88285c03d1050,0x5007e20a4800fc40,0x9001f8d301403f1],p [0x74807e2013,0xc00fc4014601f880,0x28403b100aa007e2,0x13d00fc401e801f,0x8803d0037100a500,0x762013f00f4401a4,0x1f88034803e1001,0x807e2041700fc40,0x81401f8a280803f1],p [0x49807e2010,0x500fc401ee01f880,0xb803f10017007c2,0x2a1700bc4020001f,0x8803a003f1000050,0xfe200f600fc401a8,0x1f88a02803f1140,0x5005e22a0a00bc62,0x1401f88022003f1],p [0xf10007e200c,0xfc4009401f8a5,0x8003710025006e2,0xbf00fc5a04001d,0x8801a003b1004d80,0x7e20016107c40086,0x1f88036403f1001,0x7e200ff00fc40,0x14a01f88054c03f1],p [0x51b007e2003,0xc00fc4483801f880,0x31403f1007d007e2,0xd800fc4000016f,0x88101003f1002a80,0x7e2002400fc41006,0x1f8800b403f1000,0xb0b3e200120b7c40,0x816e88030403f1],p [0x1201006e21e1,0x200dc4b00228b880,0x4803f1001d00772,0x2c00fc4487e01b,0x88100c03b9050180,0x7f2000900de44806,0x1f88003003f9006,0x3007e200fb00fc40,0x1de01f89b00803b1],p [0x69807e2001,0xa00fe4019201f882,0x8080379000e805f2,0xb00ee4019001f,0x88031c03f1004e80,0x7e200da00fc4007e,0x1f8890b00371120,0xa006e2240a00fc40,0x1a201f88000451f1],p [0x250bef2006,0x817ee400402bdc80,0x247f900078bff2,0x1217fc4005e73b,0xc8000057f900178a,0xf72000015ee40008,0x2ff880001bdf9001,0x79bfe2280a00be40,0x1f801f8803d403f1],p [0xa601fe2000,0x803f44003807f880,0x580fd1003281fe2,0x927e4001620d,0xd078484172001008,0xbe20000357e40040,0x6abc80128d579000,0x1aaf2000092fe40,0x4007f88000231f9],p [0xa01fe2001,0x503fc4009607f880,0x5c0fd1000501fe2,0x203fc4006a07f,0x8800140ff1001281,0xfe2000f03fc4000e,0x6ef8803e00ff1001,0x381fe2000303fc40,0xa007f88001d5df1],p [0x120b7e4080,0x316f88000846f881,0x1011d20f02023a4,0x80304748100608e,0x10107009f2001f01,0x3e4040403fc400aa,0x7f8800900ff1003,0xd81fe2008203fc41,0x607f8800b40ff1],p [0x20200fe4040,0x401ec810aa03f912,0x1007f2050200fe4,0x1e0401fc8240803f,0x90002409f2090200,0xee40009025c80018,0x4f90200c0df1000,0x201be2004f023c80,0xbe04f9010105bf2],p [0x5813e4000,0xb026c8d41e04b900,0x90f7f2000237fe4,0x458fc6080404d,0x90001065f200020c,0xbc44e02026c80008,0x11f90001023e2140,0x200fe42a0401ec81,0x2e03e90202807e2],p [0x150205da4280,0x4053c854080a7925,0x80809b20010813e4,0x4040bf4808080af,0x90d00809f2000d01,0x3e4000423fc8d404,0x4d9120080972000,0x2103e20048027c81,0x40404b90007408f2],p [0x20200f74002,0x401fe8001204bd09,0x1007f2000201bf2,0x6c02026c800083cf,0x9000485bf2000011,0xbf2000203fe40058,0x7f8800480ff1000,0x181ff2003603fc40,0x82ef9000105de2],p [0x3b3740a0,0x20e5e8003a1c7d00,0x2c39ba000e08bf2,0x21f6e8000a3ef,0xd00000aff9270107,0x3740000067e80038,0x11f50000243f9001,0x200af40000207e44,0x80404b90001045f1],p [0xf01823d4000,0x9047e8001208bd00,0x200df9020182354,0xa0304728240608f,0x50480c116a030401,0xbd20008037a4001e,0x7fdd0000233f1140,0xe029d4001a0e7a80,0xe6fd0000206fa],p [0x3a08be2000,0x85fe40024bbf880,0x686dba051b00a74,0x21e6e8000a3cf,0xd000010d7a00001f,0x3f400002d7e41404,0x8ad0002c11fa000,0x5823740a0f045680,0x80608dd0280c11da],p [0x101bf2000,0x2036e400cc06fc80,0x140df9000781bf2,0x12037e4000c23f,0xc800184779000318,0x372000659fe40000,0x33fc800149efa000,0x3c7f400052fde80,0x1e4f7d0000035fa],p [0x7bf4000,0x5067e8001e0cfd00,0x4819fa0006047d4,0xc0cfe4000019f,0xc8100c0db9050181,0xbf20009037e40012,0x6bc800300df9000,0xa01bf20015036e40,0x2e06fc800280de9],p [0x4842f2000,0x85e44804039d00,0xc45f9020600f74,0x1e01fe800120cf,0xd00024197a000186,0x7f20014067e8002a,0xcdd000302fda000,0x602bd40002067e80,0x40cdd0007819fa],p [0x580f74120,0x201ce8141203bd00,0xc21f9000002f74,0x504de8000010f,0xc8482c073a1e0480,0xef41203085e40006,0x10bc800242b3a000,0x485ef40009055a80,0x120b9d00078137a],p [0x20500f548a0,0x201ee8003403dd00,0x1c3fa004e00fe4,0xa1401de8142a03d,0xd0285c07da050500,0xfd40a4801ee8147a,0x3f50280807ba050,0x100ef40a0201ce80,0x3a037d0283c077a],p [0xa6f4000,0x157e4000411d500,0x1423ea0014847d4,0x2908da800222af,0x48a85c06ba000038,0xbf4009e01fc85014,0x3750a82806aa000,0x477f2001a01fa80,0x4203dd0105c07ba],p [0x508bf2007,0x5117c4000422bc80,0x3c4579001608be2,0x3f115e400005bf,0xc801d845f1000045,0xfe200270d6e8144e,0x29d0003d02fa000,0x3cff4000208ee80,0xa11fd0003c23ea],p [0x586372000,0xc6e4000120fc80,0x137a0002874f4,0x505de8000a0b9,0xd000744afa000589,0x7742414051e80024,0xb9f88000239f9000,0x906af4001d091e80,0x240b9d000504579],p [0x50102af54c0,0x5014e814043dbd02,0x868057a000286af4,0x523fe8d40a029,0xd0007414fa000e82,0xd74000f0c6e40000,0x51fd0000031f9000,0x582b74000b056a80,0xa20bdd0006817ba],p [0xd02bd4000,0x4ffe8000091fc80,0x88fba00002c3e2,0x5177e8000a2ef,0x5028542eda050a02,0x8f40a15053e8000a,0x2bd000149dfa000,0x293bd49605014e80,0xa21bd028082f5a],p [0xa24df4000,0x2f7e800bc2ef500,0x15ff10052829f4,0xebe801460a7,0xd0028414ba000042,0xbf20002176e80004,0x2ed500001e1fa001,0x829f400450d7e80,0x34347d0000068fa],0x141ba]
def p10u2d4 := pageBank E 8 634 43 #[p [0x50105ae20,0x1d0b3c4000016,0x16d880138082db10,0x51385ba2000016,0x8fc400002c11f08,0x105807b100050b,0xfe20000090b5c4,0x1816f8800003,0x2dd10000a380762,0x15500bc400029,0x201d8800590c03b1],p [0x4e020e007620,0xc00fc4007022,0x1f0804200803710,0x4030098b62001201,0x315c402100601f88,0x35803f1000080,0x805e20000eb00ec4,0x7416d8800a05,0x814f100002285ba2,0x1a0b7c400020,0x2167880003ac2db1],p [0x904006e20,0x8060800e84280c10,0x1e0890182003e11,0x20304006c2001e7f,0xec4a0701401708,0xd07003e1000073,0x7e200010300bc4,0x1d801d8850107,0x371001d0e005e2,0x161c00ec400087,0xc01d880028f803f1],p [0xf27805e20,0x1a00fc4006802,0x63d88501004c7310,0x1d0076200047a,0xec40014f401e88,0x15003f10a0204,0x6a200160800fc4,0x2c1001d8850782,0x35104030400762,0x14060800f44780c1,0x1f0800482003f1],p [0x906006e20,0x280c00fc4005418,0x1d8800605c03d10,0xc05007c200040c,0xfc400081801d88,0xf03003f100000f,0x7e2000a0c00fc4,0x3c1801f8800600,0x451f1000c08807c2,0xa4f00bc40001e,0x201f8800297c0371],p [0xa0901806e20,0xb00ec4001412,0x1b8890580c03313,0xc0901806e2001215,0xcc400242e01b88,0x48280361000905,0x80662003c0900dc4,0x100c022898802e80,0xc03f100009a807e2,0x8180300ec400780,0x601f8800483003f1],p [0x8a0201807620,0xe100fc4285006,0x1b8850a80c03b10,0xa1701807a2141403,0xf8429200601d88,0x51e80c03e1000300,0x9cbe214040300ec4,0x28080601b8850100,0xc0331001d01805e2,0x141e0300dc4002c0,0x601d8890100c0331],p [0x208807620,0xa1100fc4003c22,0x1f080000a403710,0x20880742000a11,0xf8400a42201f08,0x1484403612a1701,0x805620000e200fc4,0xa028060170950500,0xc02a1001a01807c2,0x420300ec4105c0,0x601d8820500c03a1],p [0x5105807620,0x340b00ec4000012,0x1b8800287402710,0x505806e2000a0b,0xcc400744a01788,0x589403b1280a00,0x8a0e2003401145c4,0x2c022898800117,0x4037100270d00762,0x144e0200cc4003d0,0x2017880003cc03f1],p [0x501006e20,0xa4e00fc400149c,0x1f0800288403710,0xa020b806a214040a,0xdc428087a01b88,0x1004e5710a1a01,0x6e2000a1a00dc4,0x148e01f8800e82,0x802f1001d0580562,0x5100fc4002c1,0x401d8800582803a1],p [0xa4007620,0x5e00fc401785c,0x1f0800007402f10,0x78007e200420a,0xbc401143401f88,0xd0d002f100001a,0x5e200340a00f84,0x13e01f880028b,0x803f1000517007c2,0x142a1700b4428501,0x40138850a82802f1],p [0x206007720,0x240c00fc400686c,0x1d8851b00803310,0x21e00762000a3c,0xfc400010c01b88,0x1f003f1002401,0x6e208080300ec4,0x900601f8800481,0x37100004e85ba2,0x162000ec400013,0x616e8800028003b1],p [0x78af720,0x1215ec40000ce,0x2bdc800001057f10,0x20af62000000,0x6ebe400000144dc8,0x11bdd100003c,0x8bfa248280a009c4,0x483401b8800e84,0x8027100120580662,0x243a00cc428080,0x6019c920100c0331],p [0x4901fa20,0x46503fc4000262,0x7f880004bc0ff10,0x650181fc2000000,0x916e400004018dc8,0x902c4132000f10,0x8ae200000015ee4,0x942b9c800002,0xc5fb90000002f7f2,0x1e1217dc400000,0x67fc80001cc5739],p [0x3039bbe20,0x1f00303fc4000018,0x7f8800013c0ef10,0x2f81fe2000407,0x576c400029e07f88,0x1e80fd1000076,0x81fe20000ed03dc4,0x81007e8800782,0xfd100030401fa2,0x60803f0400083,0x807f880000f80ff1],p [0x3f01f620,0x4e0203ec4000022,0x7f880000440fe10,0x140181fe2002a03,0x3ec4005c0607e88,0x500c0fe1000201,0x81fe200040303ec4,0x140607f8800780,0xc0ff100090181fe2,0x903fc400240,0x607b880000240f71],p [0x1081fe20,0x41703f44000814,0x7f8800d0080ff10,0xd01fe200014b,0x3fc400008e07f88,0x1200ff1000501,0x1ee200001d03bc4,0x1607f8800002,0xc0fb100350781ee2,0x407375c40000b,0xa07e880001f80ff1],p [0x240101ee20,0xdf03fc4020804,0x7d880000c80ff10,0x1901fc2080803,0x3ec401540607f88,0x1200c0ff1000902,0x1ee200042d03fc4,0xc5a07f080000b,0x80ff100001701fc2,0x2a1703b4400501,0x40778800a8280ef1],p [0x2187e20,0x430ec4002c08,0x8e9000581011920,0x40401823243c0803,0x470800240808e90,0x48101152000404,0x1ba208080304608,0x48100608e1090200,0xc114208030401b82,0x8080370400087,0xc04d90000010aff1],p [0x20201b620,0x855037c4009008,0x6f880028100df10,0xf0201be2000806,0x11fc400100c23b88,0x1067f1002401,0xb6e400002d207c4,0x1010062dd1000481,0x5b6200041681bc2,0x404237c400004,0x846f8800200c8de1],p [0x90a812640,0x12040bd48002408,0xab1000482c09320,0x902042e2000004,0x85c400081804d90,0x1033f1040401,0x81b62001204037c4,0x240806b8800a01,0xdf100150201b62,0x8170374400101,0x406f080010100df1],p [0x2a040500d440,0x340401f88008408,0x3d9020205c07920,0x4040500f44900404,0x1cc800100640f88,0x5010100732001d02,0xde400160401ec8,0x4808080399000200,0xc21f1000002043e2,0x24160401cc848100,0x610b8800200c2171],p [0x3d903e20,0x2458fc4000808,0x32d900001a409720,0x2167e2000404,0x1968801a40832b10,0x20c8b3e1000202,0x4764000029025c8,0x82af8800101,0x23a2002902046c4,0x81115784a8102,0xe0349140202806e2],p [0x20181f720,0x903de4004806,0x7f8801b0080fb10,0x1e01fe2000404,0x176c80008082ed10,0x1081014f200001a,0x11e400000448fc4,0x80847d9000101,0x8171000002063e2,0x16040c6c400000,0x818d880000240972],p [0x20208ae20,0x480201ce8000006,0x40fc800001021792,0x4020200e64000803,0x117c400080806dc8,0x900df9001202,0x1be20004041e6c8,0x10c04b9000001,0xb5f100001688be2,0x12237c400000,0x61dc80090080f71],p [0x90401ad20,0x408036a4001410,0x6e4800401847e90,0x80308ed2000000,0x186e80000681c750,0x229f9000000,0x43f7200001c0c6e4,0x14043e9d000000,0x8afb900000295ff2,0x2066e800000,0x19fc80000088179],p [0x904042f20,0x8085e4000810,0x6dc80028200dd90,0xf0401bd2140403,0x4428002c0608d50,0x50480c114a000304,0x43d2241603044a8,0xf0240608a5090182,0x2169000304042d2,0x80608036a4280c1,0x6e480048200de9],p [0x11f3740,0x567e4000004,0x5adc8000014b5f90,0x4063f200a20b,0x4668002c1018dc8,0x2031b9000505,0x822b4000a0b04468,0x280806088d050780,0xc114a000504822b4,0x8087e400241,0x6089d000f024115a],p [0x120101a720,0x40611ce400140c,0x23bc80001100df90,0x2981be2000c23,0x1c4e401100c23bc8,0x298184771000003,0xe37200040659ee4,0x1f206fc800032,0xc0df10000010cf72,0x519fe400140,0x43c9d00000015579],p [0x20501b520,0x8a02036e4000138,0x6f880028500d790,0x50a81b72000a17,0x376400141406f48,0x29200db900051e,0x81bd2000006387e4,0x140406dc800280,0x80d7900050101a72,0x1d033e400001,0x606dc800283c0d79],p [0x9067f20,0x1956fe4280806,0x69c80048080d390,0x50481af200120b,0x34e400781206bc8,0x10300db900000f,0x1bf2002a17032e4,0x13c06f8800a02,0x80ce900150501952,0x1a037a400004,0x206dc800105c0db9],p [0xe831f40,0xb066e8004804,0xc9d000003045f90,0x2060475400040c,0xcee400003c19fc8,0x4433e900000a,0x67f20000150cee4,0x2e19ec800002,0x833e9000001067f2,0x20cee400000,0xa19fc800003c33f9],p [0x906042f20,0xc085e4000806,0x19dc800002433f90,0x4866f2002a0c,0xba680050180a750,0xa83014aa00000d,0x33d4000021066e8,0x81817cd000103,0x15aa001e0103274,0xc1bfe400000,0x37fc8002808193a],p [0xf02e740,0x91bde4000016,0x109c800007821790,0xa84272000017,0x85e400001410b48,0x42117900001c,0x842f2000403114e4,0xb603fc800f00,0x8073a0000018dff2,0x1202064e800001,0x810fc800482c193a],p [0x50e80cf40,0x30c6e4001416,0x39d000100c21390,0x501842f2000000,0xc6e400000a10bc8,0x480c3139001e05,0x80e740012031bde4,0x2c06109c800f00,0xc2179000032042f2,0x12150b8e800242,0xa0a1500000243139],p [0x19847d20,0x8afe4000006,0xaff8801082806aa0,0x1a00d74000000,0x8b7e4000006b0f88,0x50a85c069a0a1405,0xcd4142a0a01aa8,0x1404039d000286,0x8076a00051080e74,0x14041701c6828081,0x4039505010f4072a],p [0x501046740,0x265e4000004,0x2adc800001455f90,0x78abd2000030,0x8ea800140411950,0x4499e9002943,0x844d400520b08ca8,0xa4224cb4800004,0x499690002088ab52,0xa11157a400005,0x22af480000a45569],p [0xc23b720,0x12e0c6e4000000,0x10bc800001431790,0x50586272000005,0xc4e400004a18dc8,0x483139001405,0x88f200001a115e4,0x3a223c800002,0xc453900001d08a72,0x22dde400024,0xc22f8800000219f9],p [0x510828f40,0xa02274e8001404,0x4e950000014687a0,0x2a47f2000a02,0x23ce800003a185c8,0x119f9000051,0x2d7400000b466e4,0x680b5d000014,0x431b900000d06372,0xa0c6e400001,0x418d480000621db9],p [0x111dc8,0x28014ba000001,0x17b7400045e176a8,0x113fc800000,0x93fba000002ad3f2,0xa4e5a7a400140,0x42e9d00028085d2a]]
def p10u2d5 := pageBank E 7 349 50 #[p [0x40c,0xec40840100c033,0x1000004d600ec400,0xd02cf100144e,0x20b444000010582,0x3b100000a1608f44,0x105823a10000,0xa1608f040001485,0x823610014041601c,0xc4000010302db100,0xa0c0b74400001,0x302d9100003c0c0,0xb7440000605823c1],p [0x1441608,0xe4400505820035,0x10014160800c44a0,0x2018200311283c06,0x800d04005048200,0x3510024160800cc4,0x1e0482003512808,0x60800c0400b0182,0x3a12824060800d,0x520b018200321f0,0x24060800d0400000,0xc003b10000681c0,0xb84005010f80331],p [0x50180a,0xb840150602802a,0x10000340c00f8400,0x1083003b1000818,0x1700e44002060280,0x3a10078040c00cc4,0x50103003310000,0x3a0c00bc40000583,0x3b100081801144,0xc40000051803f100,0x185d00f4400206,0x4403a1000004540,0xec40000295003d1],p [0x144203,0xcc4a020b80c031,0x12808140300c84a0,0x21e80c0321000806,0x1394c40050e80c0,0x2710014160300cc4,0x1e0580c03310024,0x2a17008c40090a82,0x8022100003c0b00c,0xc40022e80c033100,0x78040300cc400901,0x3003310024160c0,0xcc40150605c0291],p [0x14420a,0x9c4000028d0027,0x10001440b00ac400,0x1a02c02b1001404,0x1100cc4000180440,0x3a10014041100c84,0x2943844026100a4,0x161100c840210500,0xc02a128542e0300a,0x44a140500c026128,0x54140300a8400501,0xc0331000001360,0xfc40050d00c0361],p [0x1265,0x3d840000000187b,0x9000024200c4c400,0x58804531000024,0xb17cc4000000497,0xb71000000005e6e4,0x784857310000,0x5415ea40000001,0xcfd10000086715e,0x4400000011bad100,0x48040c00cc400501,0xf003310000047c0,0xec40240100c0331],p [0x80607,0x374c4000004c00ff,0x10000fc0303ec400,0x10300fb1000000,0x5403f44000058200,0xfd10000160803e44,0x2018200f91003c,0x60803f040000482,0xfd10000120803d,0x44002018200f8100,0x24060803f0400901,0x8200f410000043e0,0x3ec40023280c0fa1],p [0x542e03,0x3a440140500c0ee,0x10054140303a8400,0xd00c0fe1000042,0x303ec40020b80c0,0xf910008140303e84,0x50100c0f310000,0x3a0303bc40000580,0xc0fb10024040303c,0xc40090580c0f3100,0x121503cc400004,0x85c0f510000120a0,0x3d840000482c0f31],p [0x404,0x2bec4000010c80fb,0x10000006903dc400,0x10c80fa10000d2,0x3203d840240100c0,0xf310008062d03e84,0x48b40f610000,0x420a03bc4000000d,0xef10000000903d,0xc40003f4ac0fb100,0x41103ec400000,0xa40f71000004110,0x3e84000148440f61],p [0x241604,0x444800902020215,0x1000008080854400,0x2020200d91003c08,0x80370400b0200c1,0x1820010060808705,0x20b0200c11024810,0x608085040040182,0x214110100608036,0x4009020200dc100,0x2408080350400202,0x200d81001010061,0x1f04004040184741],p [0x80806,0x11cc4000001580df,0x100100c231c4c400,0x2b0184771000004,0x419ec4000010b48,0x1710000082d08584,0x2020b40da10000,0x4802235c40020200,0xc8da100001204235,0x840000219cc39100,0x8080c74400b02,0x203191000008080,0xc6440000202021d1],p [0x80a,0x8584000020e4217,0x1000004040cec400,0x9010100d31002416,0x4034c40150205c0,0xc910050080a03384,0x15020280ca10000,0x3404037840001081,0xdb100080817036,0x44002020280da100,0x900404034c400501,0x100d3100003a040,0x33c4000058100db1],p [0x80811,0x1568400014810556,0x10000083308f0402,0x10202806a2000808,0x3204c40000200c3,0x1b100080803084c4,0x90200c3131002c,0x803084c40000219,0x217100242a040b8,0x480090a810142200,0x12040c4c400005,0x810213100002a040,0x84c40000205c2151],p [0x480403,0x3cc4000010f00fb,0x10000008603dc400,0x20611db1000000,0x4085c4000000115,0x371000004042cec4,0x4001065a20000,0x83254d84002020c,0x8b3a10000d2042cd,0x840000226865c100,0x4265c400001,0x1055b1000060040,0x8e88000020449961],p [0x1006,0x38724005010200d0,0x90008100611ca400,0x220200dc900200c,0x231c4a4044040184,0x7490020a60611d84,0xdbb90000,0xa022bce40000000,0x833b900000403204,0xe40020200c453100,0x4802034e401201,0x100d31000000045,0x55c400001010b5b1],p [0x140408,0x3464005078200d4,0x9000006080c6a400,0x50580c110a001406,0x808524009018203,0x1290078160304428,0x9018206f49002c,0x608084a401e0182,0x21490000c808085,0xa4a02018200d0900,0x1608036a400504,0x8200d49002416080,0x34a401e048200d49],p [0x4cb,0x36c400002808673,0x900000002566e400,0x2808b539000016,0x846664000288203,0x19900000a080c564,0x50582031190000,0xa080c4640000282,0x2159000012080c4,0xe40000f02c111a00,0x12081bd6400005,0x820213900003c080,0x85640001c8202169],p [0x142a0a,0x32a4000028080d3,0x9000000cc037c400,0x28680d6900000a,0x21034e40050105c0,0xd190014040a034a4,0x5010f40d290000,0x406384e40000287,0x40c7900000a0b034,0xe4000011100d3900,0x453034c400022,0x1871390000a6061,0xc4c40007c8080d39],p [0x1a,0xcfa40000008433b,0x9000004170ce6400,0x102833a900000a,0x20cce4000000743,0x2f90000000b0cee4,0x900833390000,0x41956ce40000011,0x33d9000000ca0cf,0xc40000f02c0d3900,0x3c02034e400010,0x8280ca900142a170,0x32640050a0280c69],p [0x40c,0x84e400004830313,0x90000160c084e400,0x48083339000012,0xb0cce4000108301,0x4aa0000040c1bce4,0x3031b90000,0x40c114e40000003,0xb7d900000030066,0xa80000f008333900,0x4110cea40000a,0x85c32990000280a0,0xcba40000a82832a9],p [0x140411,0x154a400014a1c546,0x90000520b154a400,0x10cc23a900000a,0x3308f24005108280,0x62a00000a030c4e4,0xf00c31390000,0x16031bce40000007,0x831390000000b1bc,0xe40000a85c203900,0x2a0a080a400000,0x4a821710000045b0,0x1ce40000100c6f39],p [0x2d009dc9000000,0xa20c2e4000000d03,0xb9000001280c6c4,0x6221390000,0xa18474e40000280,0x855390000001136e,0xa4000028c0232a00,0x52110c4a400043,0x8449869000016112,0x64a4000000c055a9]]
def p10u2d6 := pageBank E 6 77 50 #[p [0x12,0x61cc400000049793,0x10000085415e0400,0x5180440321000000,0x18d7c0a210500c0,0x2210084180a00a84,0x625f00000,0x600c00e8401e0582,0x311282c060800c,0x7c0b01820030100,0x601608e8400501,0x5823010078040c0,0xb444002060582381],p [0x58100608,0x840400432020214,0x1002c08080360520,0xb020200d01101010,0x611c048080308c7,0x1010158100611d04,0x400c80fa10000,0x601103e840210500,0xc0ea100242a17038,0x440090a8280e2100,0x11b03fc000905,0x8200f11002c06080,0x3e0520b018200f01],p [0x80833,0x8e0400000334217,0x1005408170804401,0x5020282021000000,0x77085c4021020280,0xca100000456034c4,0x18a5f00000,0xac061c4c40000308,0xca5700000085430e,0x400902020311100,0x2c0808084440041c,0x8202141001006080,0xc605204018203101],p [0x1608,0x1bc6400501820310,0x9007806080c42400,0xb018206f09001416,0x80342401e058200,0xd090008100638424,0x2220200d090000,0xb80611ca40440401,0x871090020a6061c4,0x84000020ca1ba100,0x100042ce8400202,0x2686581000008113,0x6e840001801055a1],p [0x2844db2900000a,0x30154a4000000c06,0x7a90014043308c24,0x1030b7190000,0x300cea40001082,0x832a9000004ca0cc,0xc4000002e033f000,0xb7037c000510,0x8280c29000004cc0,0x34c40000f0203119]]
def p10u2d7 := pageBank E 5 18 43 #[p [0x6d867a00,0x4b7034c00110b8,0x684802e14c0d210,0x800226b02006004,0x19e0400016c10b80,0x1c42170000203,0x14a60000c38294c0,0x1dc1010a0806682,0x2141085c0308e03,0x5810061c40440184,0x652a005180582301],p [0x146,0x338480012e03330]]
def p10u2d8 := pageBank E 4 5 40 #[p [0x136c33100041c421,0x400042d8214002b1,0x700d018030e0a500]]
def p10u2d9 := pageBank E 3 1 34 #[0x2e018a500]
namespace Cp8u4d3
def R := chunk B p8u4d3 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe noNext ok
theorem a0 : R 0 6 (p [0xc000360,0x36a00b800131b5c6,0x8000180802170a40,0x191a12b80ccd3512,0xa549205450942a25,0x4aa556cf5131d50a,0x40a8a128536442cb,0x50b14252b0984854,0x6a00000212a250a8,0xd46a15148d55b210,0x412a2500d09512,0x82e84a884174420e,0x4028180ec68de80,0x5537435d5a104028,0x186c809a6c0014a8,0x2219010418483099,0x2436038c94180e30,0x5901041864a0c049,0x828301c64a0c0718,0x29a1380b3602c1c4,0xd098308308248248,0xa28a2d22e229228a,0x2aaa922922aa2e22,0x92284c1768afb255]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 6 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x926db5d25d,0x25d26d24064ba4ba,0x496cd7892837416e,0xdae80dd7456e3ed7,0xbb27f432ae55ed62,0xb3180744a9524815,0x14250a8952a955b3,0xd44c7542902a284a,0x14d910b2d42c5094,0xac2612e8add75e20,0x7c0bb6dd46596597,0xd96195d96597d961,0x95d94670c32a6754,0x987da6d77d95b8f8,0x9dee96ebef6db89a,0x209c03cb2cb28ce5,0x86574996519cb0ca,0xe923319c32bed526,0x195d19bb0b2f76eb,0xbdd2fa68b3dd2c76,0x6300f2cb2ca33961,0x95d9659619619552,0x4672c32ab2c3284c,0x66e97f85974303ee,0xbd97d3a1d0e968bc,0xc03c921b01c64a0c,0x7182c80820c3250,0x6024c14180e32506,0x38c14d09c059b01,0x60e2684c18418412,0x41240655c0bdec06,0x8b2dd0c07ccb2cb2,0xfb2c32e32cb2c30c,0x32ab2c32c32e32fb,0x2bef109ab0b2cabb,0x6db6cb3daae874b2,0x180f00e28a28b48b,0x88a48a28aaaa48a4,0x8aa8b88a48a13059,0x34c4c954c62b4513,0x18ede68f24331807] := by decide +kernel
theorem a1 : Q 8 [0x3,0x6db0cf6bb619e94d,0x76c33daed9dd29a,0xe19e19ec33c33c3,0x300ed76a6db867a1,0xd083406cd09a4c57,0x82fedc2d170b4580,0xf9db6c33daed867a,0x5376db5daeda1d28,0x70cf6bb619e946d,0xaed4d09e19e87420,0x36680d9a1349dcf9,0xc1a4d170ba196f95,0x55a69a55b55b55a5,0x5a5501ab6ab486d5,0x6032dda1bb69b69b,0x406a3518c715e0de,0xe69dcaba8c56cb21,0x8546a00000212a25,0xa8d46a291e8555a,0x21000042544a0520,0x9aa912a09510a544,0x36a8ed3d82c874b6,0xf9475d75d75d7dd6,0xdd75d75d7dd6dd75,0xd5f7e8cc557dd69a,0x6df4a6a3a9b9799e,0xdf6dbe512190f5d,0x75d75d467adaaeba,0xebadbadaaebabec6,0x6331559751690d84,0xd062bcf6e5e66e9c,0x6b9ed163b6590f5d,0x75d75d467adbaeba,0xebacba8aaeba8cf5,0x17597514a7486c26,0x83b990f068374e35,0xe87ca2ab21c921b0,0x1c64a0c07182c808,0x20c32506024c1418,0xe32506038c14d09,0xc0582684c1c4d098,0x3083082482480d47,0xcf2034596f90180f] := by decide +kernel
theorem a2 : Q 16 [0xd75d75d75f61b7,0x5d75d754cf2c22ab,0xaebeea2e32fa2d34,0x84ca7f37d8ffedb9,0x77ddee2688ec76aa,0xb4ab4ab6bb6aa935,0x6956d56d56954b69,0x3b527698c276d368,0x4ee6dfc63b87b9dc,0xd3bd0c9f8ad96885,0x46a00000212a250a,0x8d46a151a8555b21,0x412a2500d0951,0x2a2414a884174436,0xdced1df243a40fe2,0x8ebaebaebafbadba,0xebaebacbadbaeba8,0xcf51559787e8b484,0xfd29b7fa98ffc1e0,0xdf6ebe968a28c308,0xce1f61f61b5519c3,0xec3ec36abec23319,0xda33f627ed34dbea,0xadc38ec7fa2dd3f8,0xfa74b1db2d104134,0xd36905534135d049,0x34134134060aa682,0x680c124d0592d826,0xb3592d9a0364b66b,0x26d26d26da680cd7,0x4d74d34d74d01a8d,0x4625c57a9fb98972,0xae03e41c08050301,0xd8d1bd00ab8186ba,0xb420805030d86826,0x9b00052a08864041,0x6120c24d519a0bd,0x9e4d02fb6dbddaed,0xbdd29bb6deed76de,0xe94dd867a1d867bd,0xc3300ef76a29369d,0xee841a6bbbd0da8c,0x67db85e0c677be79] := by decide +kernel
theorem a3 : R 24 5 (p [0x476,0x2b1598821b8e821b,0x8e836c7643603017,0x6120c6410602c1c6,0x120c0602ecb41341,0x7417410417417427,0xbb01dcd46a3098ad,0xd4555436ad2a84d5,0xb5549d34aa83b5db,0x550daa0bc6d0d82c,0x276d3684d57f34ee,0xdfd46a355b8f158a,0xe568a254a9240a8a,0x128544a954aad9ea,0x267a89481514250a,0x6c8a996a16284a56,0x13097456e8ef1479,0x21ba09d55526ad2a,0x84ddb5549a4e9550,0x76bb6ab4aa1349da,0x93b4276d21309eef,0xe69ddc38af15e9df,0x776b15b2c76151a8,0xc4a8946a151,0xa8546a1507d8e800,0xaa2544a00212a2d,0x40a54420ba0bb6ee,0xe91d82f3dd2eb751]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 29 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : Q 0 [0x249b6,0xd749749749b49019,0x2e92e925b35ba0b5,0x5ba0b76d7406eba3,0x9c6fdac679f716e2,0x5c37dac1f98c03a2,0x54a9240a8a128544,0xa954aad9ea267a89,0x481514250a6c8a99,0x6a16284a56130974,0x73ba31f115e23c33,0xba0de596597d9619,0x5d96597d96195d94,0x670c32bed527d969,0xb69765637e262fe9,0x629c4385f8982f1a,0xe01e596594672c32,0xba4cb28ce5865749,0x198ce195f6a930ca,0xe8cd5759633c638b,0xfa589f0fe15e9609,0xcc601e596594672c,0x32bb2cb2c32c32aa,0x48ce586556586509,0x8cd529bacb16e2bc,0x53b2c4f87709f4b0,0x3ef300f2486c0719,0x28301c60b2020830,0xc94180930506038c,0x94180e3053427016,0x9a1307134260c20,0xc20920920312e23c,0x4380c3f96c3b80c0,0xbcb2cb2fb2c32e32,0xcb2c30c32ab2c32c,0x32e32c3ec4f109ab,0xb2c378670becb0a,0xeab09f4b01e11c03,0x8a28a2d22e229228,0xa2aaa922922aa2e2,0x292284c1768afb25,0x53183f06e0bcc609,0xde607c0b80f31807] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d1
namespace Cp8u4d0
def R := chunk B p8u4d0 p8u4d1 8 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem a0 : R 0 1 (p [0xa28a2d22e229228,0xa2aaa922922aa2e2,0x292284c164d31325,0x53183f06e0bcc609,0xde607c0b80f31807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d6
def R := chunk B p9u3d6 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe noNext ok
theorem a0 : R 0 3 0x176bb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d6
namespace Cp9u3d5
def R := chunk B p9u3d5 p9u3d6 3 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem a0 : Q 0 [0x1ebb500,0x38075808c0001d82] := by decide +kernel
theorem a1 : Q 8 [0x19362361,0xa6180f530074d80f] := by decide +kernel
theorem a2 : Q 16 [0x6db6db,0x6032d3600000ec16] := by decide +kernel
theorem a3 : Q 24 [0x7618174c302e,0x5d77b6db200e032] := by decide +kernel
theorem a4 : R 32 7 (p [0xbbcbb01e,0xc3cc3db6db64d817]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 39 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x4d040660608a20,0x5280e8a25b450243,0x2000022400012400,0x8100521ac0000044,0x800024a10040a500,0xa435800380248200,0x4588100e01920000,0x102000102002484a,0xa210420000448000,0x4486a02486a08420] := by decide +kernel
theorem a1 : Q 8 [0x25920b243640dd,0x6d4d8900f46ec69,0xa07f2d94374ba680,0xd34d8c1e48800000,0x1002e8051011ec69,0xa6a005d034078069,0xb0346ac6a0946f2d,0x948969703b641048,0x445dc449b00f3400,0xcc0c11440a501d92] := by decide +kernel
theorem a2 : Q 16 [0x82a2,0x4093330c1bc92020,0xed930d037c8d4840,0x5e00022490ab0000,0x280800008f24968,0x802792260e813829,0x8607f4805f6c813a] := by decide +kernel
theorem a3 : Q 24 [0x11,0x2000092004080290,0xd60a000008100005,0x50448022401486a8,0x281409330324920,0x20810140030240a4,0x242ffa444edb61a4,0x4124a489240a8a24,0x8191446c8858858a,0x3098924092a2892,0x64510a6c8858858,0xc061336db6da6db,0x6da6db6962d8290e] := by decide +kernel
theorem a4 : Q 32 [0x2810ce81341,0xc30af0112002325,0x85f0ce09cbb84744,0x2fa8c38903f08960,0xdc2b84f03f29d134,0xd35009e86d0486ef,0x5650d4817c802382,0x85804da48291008,0xe9360ff6db6da6db,0x6da6db6942d849a1] := by decide +kernel
theorem a5 : Q 40 [0x20,0x4000105080204014,0x86a86db6db4db6db,0x4db6dec5b0424bb6,0xdb6d16db6dac5b6d,0xa85b0382352c6820,0x1064901808381044,0xd01112c84820b81c,0xa1220844a0c3249,0x25a20833c5186104,0x920bf20c08cc3032] := by decide +kernel
theorem a6 : Q 48 [0x10fb6c83fa,0x10eb3cd041a6821f,0xc13567e371a6e068,0x269a68269a0c803b,0xc042c026c37a4148,0x807749b34d3460de,0x37bb6041a31a6c0c,0x1a0227e4bbf3cb6f,0x9453f9b4fcedfe79] := by decide +kernel
theorem a7 : Q 56 [0x9008088028,0x2546012429cd3403,0x44f806897801a69a,0xb0081a857c887e58,0x3f201d4ef90ffc88,0xf66fcc86820ab017,0x603047820c060301,0x34d86c05d7410750,0x418762ffb6db6076,0xdb6cb6cb21365d88,0x701df6d9861fc06f] := by decide +kernel
theorem a8 : Q 64 [0x69a68c,0x2bc2d8634d18dc6f,0xa26db6db2db6d2ec,0x6db2db05401b6db,0x6db0db6db03b600e,0x44fcf3c9772ee8a8,0xf9e57bf329d1c53f,0x9e44ff365d1db6c0,0x829e32611604b82a,0xe6b8c4f81144d88f] := by decide +kernel
theorem a9 : Q 72 [0x1b4,0xc33e1a69a80c7436,0x824c6aca1a9025a2,0x8a37e45ba2000000,0x512d0bf48b48dcd2,0xae1c669a81a2dd0a,0x4000a35081234d35,0x215baf1db07e583f,0x2a76cdc76cdd1bf3,0xcedb6c36d80d80af] := by decide +kernel
theorem a10 : Q 80 [0xc,0x2518618083603643,0x82500000af5aeda,0x45a459a8b0e30000,0x41000211edb6da,0x5db45b4bb6d2c556,0xdb6a16c0e1112dd7,0xdd7e467827476db6,0xdb6db6d85f81b6d0,0xe9b225a288afe40f,0xa233c15d8b7d20c7] := by decide +kernel
theorem a11 : Q 88 [0x1a1db68,0x76d36db6d34bb6c3,0x7c2d80226db6db6d,0xb6d99fedb6437f6d,0xb6db6ccff6db6c14,0xa649b09de9218282,0x6db6db2db6daec06,0xdb01b01403920661,0x94f9c1dc44d21c1a,0xe914b4c34871a005,0xa54b2db6db69b6db,0x6ba6db6962d8290e] := by decide +kernel
theorem a12 : Q 96 [0xf758d6,0x18039d2c90ef906d,0x81c86618010efc8d,0x61a439d241650661,0x80820901808b225a,0x450ed22090d0a700,0x9209048900ec12,0xa124815144903228,0x8d915310b145213b,0x6db6db6db6db6da6] := by decide +kernel
theorem a13 : Q 104 [0x21,0x58acdb92d464b440,0x8e773b2592ca79b7,0x4400680be6bd6896,0x896c94f0e342bed8,0xff47906e88ff98d4,0x817820a81299763d,0xe48a020cda65da05,0x9e77db1de8f23dd1] := by decide +kernel
theorem a14 : Q 112 [0x59e77db2,0x2e8f247d1db6d87c,0xf76f10fc2ff64c38,0xc466dc7b91f20e2d,0xecba2920b288222f,0x1461808021202325,0x8ef22e8dc4f90744,0x1d8225a21e916,0x91b9a25c38cd34d4,0x83a148001469b39,0xd1ab246a439d23f4,0xce69c9689cdb92d1] := by decide +kernel
theorem a15 : R 120 7 (p [0xc,0x334fdbbafc92f0ce,0x8a61a67edbafe493,0x85f450afb64dd1e4,0x2ba26dc7f93715eb,0xdc27a20a0497826a,0x42ec8fc881d0192,0xa6cdb92725e33cbb,0x8474493c8bb8903f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 127 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x140a000,0x4142005028a40b0,0x5251205000828150,0x224014842a4921b,0x1c60301260b2020,0x8301809305066208,0x2e4a086e1a1386c0,0x58249a1304182ca0,0x9209292491aa02d6,0xb016b549234192a8,0x60aa14a33016b580,0xb5ac05ad602d6a68,0x4d06e02cd09820b2,0x69b48229a09a1304,0xd0407cd345045341,0x173413413416c8a,0x6b2c82c82684c266,0x9268a684cd059a13,0x342669a924903212,0x858924a484d201e8,0x58854815095401d0,0xb11b25a858850498,0x41852a924902a128,0x58924a29ea152054,0x250b11b212a98858,0x4a562428a0502814,0x4085005028a42,0xa8902a1490280101,0x50a050204280521a,0xa14249240c84a162,0x49292128524a710a,0x902a128524a711b2,0x12a98850614aa555] := by decide +kernel
theorem a1 : Q 8 [0x9202dbd04141d8,0x1424041c0c3a4a0c,0x409220b3400a501d,0x9292436020392832,0x4041064a0c049828,0x301c60301260a6c0,0x59b0160e26d20c20,0xc165049049924d04,0x809fb0284809ef03,0x414107030a80ae0,0xc4092a02d369401f,0xd92901041c089010,0x71d2536020e220a0,0x9e083b030a340dc1,0xef0201057fc10410,0x41017d929011e4d0,0x4807f0d80c809301,0x80c20c1058a20528,0xe8a020e060281d8,0x186086ba81c0c051,0xb2026826ec0e8410,0x7192024820e20c06,0x331a37b0d9a1040,0x28186c809a09a0e2,0x892506020838a49,0x240c8a12854a1480,0xde7b258ea4815142,0x50a6c88584aa4902,0xf05416584c249027] := by decide +kernel
theorem a2 : Q 16 [0x9243602ac,0x141c603240410558,0x2830180cc41c4360,0x86e0a08ce1b6c059,0xa1386c0582482a82,0xa496412c904bc50,0x91b29423e2848ca5,0x48980c4a1212ac3d,0x6d41be240ce94aa,0x544a481514252954,0xa08cd4b1d52c2554,0x12ea226284a2421d,0x451440ae38309889,0x49240a8a128544a5,0x2a262b6248151425,0xa6c8a94a9314241,0xc61309659ccc4cc0,0x8fc10f1320fe09bb,0x240c6594a7d342cb,0x20eecb3866c82ce3,0x102ce2caa596417c,0x1d75d75d7519eb6e,0xbaebaeb2ab6abaea,0x33d455467adafb54,0x7098cc105934d04d,0x9826826da08a0de,0x69a0ae39a09a09a4,0x8229acb20b20b388,0x229a133466684cd0,0x99a0b199a69a49a4,0xaaa86e9a656a84d5,0xb55067a695426ada,0xad21b05f0d82c361,0x34df09d2fb7dda13] := by decide +kernel
theorem a3 : Q 24 [0x146a000040851a8,0x146a05128d452a11,0x480040851ac0851a,0x9a9523d548940a00,0x281408100280aaa,0x150aa14a01502810,0x213102a240a6a43d,0x412492049514250a,0x9240c289890a4a40,0xc8a128536454c255,0x30184c2400000a81,0x418800a8014e89b5,0x5b05568011205042,0xad14a60536212a5,0x4929854108949240,0xa84a84a151292889,0x84a850b0a40a84a8,0x4a14d910b2d54c25,0x4252a924902a1285,0x8924a284fb3d42a4,0xa84a162364b50b1,0xb094ac492492091,0x29120a894242152e,0x9a4920827f245e99,0x861040a405028005,0x40801450a81512,0x5448140a050027d,0x448020404690d50] := by decide +kernel
theorem a4 : Q 32 [0x2254a924,0xa8924ad8a3a90b2,0xa40a8a128524a66c,0x88584a16284821cf,0x984a44a254a902a,0x28922410bf51d51d,0x42a957b3d81bf215,0xa16561c8858858a,0x284c5ea95256a354,0x52d4a1529bea8662,0xa196aa905ba8a3c3,0xa355fcd8a996ab62,0x8829e444921aea54,0x920495144892433d,0x4aa550c854309a52,0x64510a6c8a98a98,0xc2412613343a5db,0x6db43a6d0c218fa5,0xd2e877ba190bbb6d,0xa1d36db4b1687052,0x1d08381062060208,0x5fec16f819bd4092,0x6e48180e2c3815f1,0x9808310309061208,0x29225240a8a12854,0x4a9527878a3a90b2,0xa40a898722161285,0x8a129584c2664a45,0x32c335a1c6e80e8a,0x28a425216246a924] := by decide +kernel
theorem a5 : Q 40 [0x68069a24e021,0x1b0548246cb5925,0x857ded945b223ec8,0x3bb27b6519263198,0xe301809305822f0,0x110f06030127d107,0x828301928cc180e2,0x1b6511e33016cdb0,0x16082092a824824c,0x921a0838c06024c1,0x64041060301260a0,0xb20c06038c14d741,0x70d80b3427882083,0x8e20920929249032,0x284a1524a48a1285,0x481514250a6c8858,0x4aa490ff0498502a,0xc309240a28140a00,0x102005143dc0a150,0x2cc40a89028002a8,0x224010200a435424,0x90d80e2030407050,0x64808209305060a0,0xc06024c141c6030d,0x9c14d80b3602c12,0x41541241492043bd,0x451d42a254aa55ec,0xf5132150a1654815,0x1446c8858858a284,0xc0410efc0a04180e,0x20ec6e409337a812,0x4dc0c40c86a86c80,0xc241881848295041] := by decide +kernel
theorem a6 : Q 48 [0x8284001405,0x60448022401486aa,0x122b2433c98a7b68,0x607e7b2514924812,0x545094292534a14a,0xd061f54752161481,0x914250a494cd9153,0x954c04156184c25,0x129248150942c489,0x49444c26d8859520,0x54250b11b25a8588,0x50714ac509240000,0x8100004142008100,0x521aa048ac90c725,0xd76d0f16d93ab492,0x48150950942a4945,0x9a5214948150950,0x942925336442c255,0x3095090718493201,0x37101404144624e9,0x22b042fc113f08f,0xa1827b0445c14644,0x4dc08c5625e16e8,0xb0873d887a200140,0x1050801401020044,0x81a90d5424564dec,0x94583fd0f13d92e3] := by decide +kernel
theorem a7 : Q 56 [0x102030,0x4105892043bc1167,0x5d66d0c16d822be,0xa3057e435c36032,0x5c4180e203901041,0x928301260a0c0718,0xc049829b0166c05,0x9a13369061041255,0x490494a36100a28,0x80a010824300a0ae,0x6fc1578eb068701,0x5e229244a40a8a12,0x8548995214f8a3aa,0x12aa448227ea3aa1,0x2eb0e442cb50b103,0x8a5613090000809b,0xa10479233a1475d3,0x429e825c13db6915,0x6a495a8d514250a8,0x51d2965515b12565,0x484bd4509429aafe,0x6c54a1658a126e32,0xd84a49240c8a1285,0x49292526284fa902,0xa284a14d910b2d42,0x828126184c240000,0x8100005604480224,0x1486a812a3e486b,0x92ebb68608edb251] := by decide +kernel
theorem a8 : Q 64 [0x1,0x129248150950942a,0x252511309f521614,0x81509509429b22a6,0x5aa984a84a561248,0x290085489400,0x52010a912d3c300,0x541895033148512,0xa3d07d148f699243,0x602ec05d80ab2590,0xd80bb017602ac959,0x4180b0602ac0582,0xec065a0ab3d07d05,0xd05d774ba5d2edb6,0xd2e9b4ba5d0e974b,0xc7513a5db4ba5d2,0x85b6970da5c0e84e,0xdb6db43a5d81db6d,0xa1d2c353da5136d0,0xe961a9ec36d74a6e,0xd2ca1505d05dd249,0xa4121a0e061d2580,0xa0491059b4964409,0x2269002940669725,0x5492481914250a9,0x252442c27d450a90,0x2a284c22de853645,0x4cb50b01c6104986,0x124a529292408b3a,0x8a12ea495b147542,0x55481514250a6c88,0x596a16284a561309] := by decide +kernel
theorem a9 : Q 72 [0xdb6db6,0x8b6db60b6da6da18,0x892aaa355b6a9ee,0x956f85b78a289492,0x40a8a128544a4a22,0x50b0a40a8a128536,0x442c255314241c40,0x8100004101408,0x1005210a048ac917,0x724776eaf16d922f,0xe050280001021401,0x4517f028a40b3102,0x8002085840810a01,0x486a85000000540a,0xc400002a0551000,0x2a0504202914a605,0x3621282ac3b6db6f,0x74bb03b6db7ba5d8,0x1db6870cf68419bd,0xdeec2686106d741f,0x5dca552a4902a12a,0x1294aa552ab67aa5,0x84bb09a520542542,0x51b2216284a89590,0x92743a5db6db43a6,0xd0c22efa5d2e877b,0xa1d0fb21776db43a,0x6db6f62d0e084965] := by decide +kernel
theorem a10 : Q 80 [0x6db6d,0xb6c30c784e704308,0x6e0860879b7ca206,0x1800400939d10d21,0xba2186d9a8821edb,0x6db45b6db05b6d36,0xd0c0445546a90d53,0xdd24385b78a3b6db,0x6db6db61061c2078,0x2185bf0430ade087,0xca206c06c30c2104,0x610a40f4434b7e95,0xbd10cd4410c63f6d,0x20c3a8f93df3cf2d,0xbe66981964031f81,0x415183c83c9ecf6,0xf20b6c1e6434106,0x30c05d830e08301,0x80c04d04d04d0610,0x4124109a07f3cca7,0xc3384d5bc27c84f9] := by decide +kernel
theorem a11 : Q 88 [0x486820c061,0x80bb079c10603018,0x9a09a6c06104174,0x105d74273be791af,0x4584c77c26bee13e,0x4000089000049002,0x401484285848ac9,0x4491dda8e2db243f,0xc1c080541cf00188,0xd9b0dacc3afb4cec,0xc3380aee0e38237f,0x52a0c80c0411a,0x7041040281839e22,0xc79ef64bb1b700a1,0x9fdb6c33db619e94,0xd076db6cee94d070,0xcf6c33d0e198071d,0xb0cc6668ce9da1d0,0x83416686c26c9acb,0x2190c9a38e680832,0xb1f99ccb2ca2c619,0xb3866190db21906b,0x2cb294ecb2cb235e,0x6b2ca0d9ac84cd41,0xb65919764d49964d,0x1bf3521b76563e61,0x9a649ccb3b32cb31,0x1b096602d98cb235,0xe6b2c9a6b324c633,0x1c60301260b069e,0x233e0c06024fa8c,0x14180c94660c0710,0xdb288f016465d9b6,0x2c1041255049049] := by decide +kernel
theorem a12 : Q 96 [0x36d2edb692,0xed2edb69b6da2d88,0x3e1b32aa354f6a9e,0xd05d4be13de2e337,0x634d21fd9680ec6c,0xd0d34d65467b3db2,0x8b654fd9e593db28,0x90bed04118f3a07f,0x238fc903f206c06c,0x30c2104610eca769,0x143b43fe91348611,0x34dd8d217d8d20f5,0xb6371a69bb3281f9,0x3c9b28b647dd9e59,0xc9b28820b269a130,0x4d0982a9a1305534,0x120734d04d0982a9,0xa3fe0aa6826b2c8f,0xb821b3426c86d904,0xd0984dedcd099a13,0x3426131df3416333,0x6d34266da684c7bc,0x120f38af91bfe51,0xe7901f8200458a0f,0x78064808ac1e41e4,0x6dde3c1441e41017] := by decide +kernel
theorem a13 : Q 104 [0x4d0406,0x690451028180cd10,0x2a3079048bcde410,0x3fdb6db69b6da1da,0x59b6da2da1808caa,0x8d521aa8ba4870b6,0xf9476db6da4bb697,0x6876966db68b6860,0x332aa354f6a9ee95,0x2f84f7ca20820105,0x301001541d0d754,0xc0804140c361a09a,0x69a0854029504432,0x248208309061296,0xc94090ca0ae23077,0x11348700dd220000,0x448000248010200a,0x42150915928923bb,0x51c4864817cd089f,0x49a4b110f90bcc30,0x2a304f609ef952f0,0x4f609ec1466d089f,0x28f93d9ef93d9ed1] := by decide +kernel
theorem a14 : Q 112 [0x6da5da5db,0x4da5db6c16db0db1,0xb80b15b9ab835516,0x3352f8686e371ed8,0x67b0cf6da1d2b3b1,0x23edb6d0ea8e941b,0xb6b0ed866331b60a,0x8ace19e8742036cb,0x247fa1db6db6d0e9,0x41db6db4ba1d51d2,0x89b6da1f48df4a36,0xc33d743a9bb43085,0x4105dd08906b9e0c,0x768a97d0d1e41d20,0x9a4a088082320486,0x90c1459a4305460,0xb6c14528de5b2892,0xd2e076c824948a28,0xe733983ae0f3015e,0x2244e224d8f7a73f,0x239fcf209f3400cd,0x208a2050301d9205,0x460f20a2cde41047] := by decide +kernel
theorem a15 : Q 120 [0x914d162578a022,0xb051051398ec1e41,0x5c707990d04180bb,0x156127820c06030,0x134d86c05d041141,0x9ced7dd7dd7dd16,0x134f709f213e75d7,0x5d75d7dd417aebae,0xbafb08b0ebaca330,0x5ea0bd4261bdb61b,0x6da5d810110881de,0x21eb9ea19a8ed1bd,0xb6db0da5db4db6da,0x1731831c81dee75,0xc1476db6da2db6d,0xa50aadb61b607016,0x2b735706a8ef921c,0x343b51db6d2eda6d,0xa5db6942ab6d82d8,0x1c058adcd5c1aadc,0xfca97c343b51db6d,0x86db4bb002e63061,0xb9f297e247d43451] := by decide +kernel
theorem a16 : Q 128 [0x14f8298,0x651e4df2425a28f2,0x50e11fb6453e8968,0xa273e49fc21d14b2,0x416486c81bb044ce,0x6c48550970a5e22d,0x941780fe6ec69a51,0xf96ca1ba5d94069b,0xdb5925a30eeca2d,0x923f679641dd9459,0x67331330a1f13fc0,0x1b409bb006a0632c,0xa43eccb24bf19759,0xc33899059c64059c,0x5965927706120000,0x409bd00a200127a,0x25a450ed2293df92,0x1844d350349bd034,0x99c035080d34d0c9,0x2d145945b29eecf2,0xc92fb2892bc91024,0xf15a23b451e41bf9] := by decide +kernel
theorem a17 : Q 136 [0x4902d5a81699514,0x5aa574d5a945140,0x5a2af52a05b28b43,0x398a19b294eca145,0x96a0dc6602d909c0,0x5c05edb6db6941db,0x603b03bc3bc8bc3b,0xceb051db6db68b69,0x76da58b6db50b607,0x8a8ed51dc23b45a,0x2e17592880005400,0xc4a8955a980a8f7,0x5002a08ce0975000,0x1544a8940340b7d4,0xa54429505d54a9f,0x2594a905b30c4ddc,0x39c39c39a2d4fe74,0xd1cf0030c1600042,0x7524e8e68e6ba68e,0x68b5bf073db6db68,0xb6db6d62db6d421a,0x6115ddaa3b54761b,0x3daaeb745bd24b24,0xa7d48895d425c66,0xf83b88f243812e91] := by decide +kernel
theorem a18 : Q 144 [0x482836,0x986025177e0ee0e,0xe0ec73d0de74d220,0x500000011e44b,0x47348a39a39ac7a1,0xba09f0720530fd67,0x3399ccf68b45a292,0x4092a284a4815142,0x51b222b788140832,0x3beb77b68b4584cf,0x6ea2c971e469a6e4,0x69a093b21a404d04,0x167d673edb28b651,0x6ca2d945b288c300,0xb6db6d86427c12ef,0xa1da1dae9a1d8e3a,0xdf8476db6db61b6d,0x9760961107307305,0x5e0e6b1f9334dc0d,0xc0d2b734dc0d35a1,0xf1ab6ccface7db65,0x16ca2d945b28b651] := by decide +kernel
theorem a19 : Q 152 [0x1b6db6db6db67b00,0xbd1f3ddbc5df91d9,0x3c5ee8a292d805a3,0x3c0c049dcedc2e78,0x8f24348a39cb2cb5,0x394672c32e32cb29,0x77cb0ca5cf28cded,0xc672b17b17aa0b84,0x661b2cfc71db6db6,0x9b6db69b6dbd0860,0x82b2915d23b0de0e,0x921d37b751db6db6,0xdee941db6db6f752,0xdfd283b6d867a1d0,0x89b7bae865137be8,0xa4107d7787bd032d,0x922d7db2971b865f,0x343b459e9148b243,0x8edb6db4db6db43,0x36db7b16c108ad22,0xbf47633c1fa43f4b,0x1c947643fdb6db03,0xb6da6d96d80dd81d,0x82bfc3bc3af9d711] := by decide +kernel
theorem a20 : Q 160 [0x11,0x2000092028102028,0x29085424564a248e,0xed471219204e680c,0x886ba080dc35d069,0xa83669a0c3413416,0x632c830d05d34134,0x18682e9b2d34d34d,0x34d351deedb6d7dd,0xb7a33377bb6f76db,0xdd29bb687619e19e,0x198076d42a28a4dd,0xee841a6bbbd58107,0x6c69b3688026fccd,0x1db38337934f66de,0xc145124a4902a288,0x595124987a954abd,0x7d44cf54b095520,0x54511b22a621628a,0x4276db6db6da5db0,0x5b6c3e7bb78c1f43,0xbe3debda28800010,0x2002102082487a92,0x95568aed1d82f07,0x690dd46dbdef76db,0xddb6f74a6edb6d75,0xdb7b29bbdd1bdb17,0xbe874201db432837,0x7ba1069beba5ffbd] := by decide +kernel
theorem a21 : Q 168 [0x7020c40c041,0x357d8d3f038186ba,0xb420028180e2bb33,0xf91991020c80820c,0x24184a4964b30c24,0x212e230e711e4871,0xe1d1cc0c00347586,0xdb03b6427ca76876,0x91466e91e4861134,0x7c0d42702767332f,0x472667e00c301b0c,0x84e30c8969147346,0x4e91e4860e6ad52a,0x4ad46a8a5a95466e,0xa552ab60cd5b3156,0xa465ea2864e8366a,0xbf9a85165aa986cb,0x518bcb65a0002049,0xab042b48a1da452,0x2690d053edb6c00c,0x30063f8057022761,0x103b062e11089a43] := by decide +kernel
theorem a22 : Q 176 [0x82a3c0,0x804134180e20ec6e,0xab8186bab4a0c4,0xc869a8d822052a0,0xc80820c241848101,0x4048120414011582,0x8828b35107904f60,0x873c887fa444edb6,0x1a45120549011583,0xc823b37060f2086f,0xc452481514490322,0x88d915310b140642,0x5df9ba3bc707c90d,0xd0d7251492049514,0x49032288536454c4,0x282a03212e8added,0xe383e4f6e8679288,0x20a89024ccc33673,0x478a0209a2b37b68,0xe0cd3d9a6ae685f8,0x28ed930d0ad139a2,0x7b34f0b744d9f235,0x202b399afa27b0af] := by decide +kernel
theorem a23 : Q 184 [0x9256c511,0x31240c8a236454c5,0x140647456e8ef1b9,0xa8d46e8ac947f387,0x408312049053fcdf,0xcddc150d159a2b25,0xdccd519a8ee68ac1,0x44106238749fea4e,0x2bf592d462b15a28,0x94902a2892064511,0x2cc88dbe20540499,0x1d15bbeb25dcc06a,0x374564b8cdfd2881,0x4cb2093228a40596,0x5915fcd67eb5992d,0x664b59a8d664b651,0xddd00020501,0x1853b4bbea768968,0x9681e81e11377419,0x36f01965065991a6,0x596529dfcd67eb59,0x92d664b59a07acc9,0x6ca20a05024cc0c3,0x6290104df99a3b65,0x134866a8cd0ef051] := by decide +kernel
theorem a24 : Q 192 [0x1039f4028808f6,0x44b466eba68e9d27,0xb903ab7844d34d40,0xe7d034e5c034d81a,0x356350649665e5de,0xca2d94f7647dd938,0xf651db6db69b6db6,0x9b6dbd0b61021691,0x5d23b0da3490e900,0xf751db6db68b6db6,0xd62db6d42d81c12a,0x2b54b7d52370d90d,0x5007747600004080,0x2a8202811200a4,0x21409159261e48ee,0xd47f8bf21921ee94,0x6488946a8a42648,0xa206404560a8c1dd,0x9b73054608ae2292,0x470ea20527f85149,0xe2efc46784b4e74e,0x788ce914894ad054,0x44c49032288d9153,0x102a024c8e8add47,0x7c6e6a351ba2b251] := by decide +kernel
theorem a25 : Q 200 [0x34d3503df4368,0x24c6aca1a9324b35,0xf3076516c91fb2a7,0xec88fb28c80f3e02,0x16013675e9040a3b,0x826ae09eb9439238,0x27b0445c146440f3,0xd26c5678e69e8b27,0xf3d887a3b6db6d36,0xdb6d36db7a16c208,0x4d22ba4761b46921,0xfa20eea200c30000,0x77e10c84e30394e,0xd228768e9d23c90c,0x239766ee68e77e73,0xe4de42e75fb6d810,0x6de0edc15b839704,0xce69079a69a31d78,0xdeed81068c69b030,0x680c92ccfcbdd945,0xb271ec92fb393651] := by decide +kernel
theorem a26 : Q 208 [0x9247dea0c,0x8cc30328a4f0771,0x18cdfc90e0a3a452,0x4ad05444c4903228,0x8d91531450191df9,0xba3bc6e6a351baa3,0xe4a3b6da5db45b4b,0xb6d2c556db6a16c0,0xe11547757b70b739,0x179ee18a72510502,0x7ee810410c33e73b,0xf04280d159bdb45b,0x9cd3d9a7ae689f82,0x88119c39f79fb94f,0x9139e789b9f7a8c3,0x89293a2734793c71,0x2f4743b6d0eda6db,0x6da6976d8edc2d80,0x22522bf7b652f83f,0x4f7edec971837f36,0x73e73df28f21f127] := by decide +kernel
theorem a27 : R 216 4 (p [0x1a9604100,0x830d501809bf3347,0x6ca2690cd519a2ce,0xa20e8089a022207,0x200a8c151823b36e,0x60a8c115f0519041,0x703a212288440c18,0x64815183c8257e6f,0x20f208abc4524b24,0x11fba51861088cf1,0x183b88f243829e91]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 220 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0xd75d,0x75d75f7505ebaeba,0xebec22c3aeb28cc1,0x7a82f50986d062b0,0xffbda0dd68345561,0x2e05edb000002a05,0x6200001502a8800,0x15028210148a5302,0x9b10941561b4576d,0xeed7582e8768b380,0xdb76a248ac931939,0xb24c60b6e724c603,0x25926376d6498c92,0x6db5d25d25d31922,0xbf6920325d25d319,0x2832d9af12506e98,0xc16ab76d74c60315,0x774c6e98c914f278,0x64920b2451c97497,0x44fc9299226e4f0e,0xd99da25eedec9127,0x76f6488fda488b92,0xe92e887928378f10,0x7c490ffc5e6487bb,0xb6ba1df6873ba1be,0xe86b9249263260bd,0xa6480c974974c649,0x4c9759305f6867ba,0x4ba4ba632431ed99,0x926301a2c931bb06,0xe4cce1bcd66b2506,0xe98c941bb6ba6301,0x85fba6374c76dad3,0x582de76d4cb76e3,0x6e2f3b4a616e0b05,0xbced0af2ddb8db88,0x53db2b05ccda7330,0x9f699aed3598ed41,0x96e25cb743c60dc1,0x6ab9984be20b2d84,0x796e5ff179bcc21f,0x13183fe26bc4b788,0xdb78d4c07880c1d,0xf129837e25b06701,0xb6c17ea1c15f104f,0x47c40fc066b019e,0xcd733019ac0606e6,0xb4196e5fcd67b2d9,0xac0bc071ee5b0270,0x1d2c06db0198c060,0x3e4924920b24064b,0xa6324a6e98c92992,0x4db6ba4ba02e4807,0xba893abb490192e9,0x8c941ba6325065b3,0x5ba6305aaf179928,0x37401ed65ba63b51] := by decide +kernel
theorem a1 : Q 8 [0x140a0502,0x400a2803be82240,0x2c1970890150aa2,0x50f7a240a23486a8,0x122b244dc975923c,0xe16f4306f6d92881,0x40a1500054021002,0x8141c40aad0281df,0x155505500063c20,0xecc142142d15da3,0xaf6897867baed0af,0x676dda8a49240c8,0x4a16249282931240,0xa84a162364255310,0xa0a84a55d15bb7b7,0x5d65ba180db6e8e7,0xba881451c7028000,0x1050801451bf028a,0x40a890280280ac14,0x94480224014842a1,0x22b246dc912725d7,0x6d0c17ea1c945129,0x2481514250a89494,0x44a161481514250a,0x6c88584aa6284838,0xba2b76f6ebaf1a18,0x2bb6dd45d1af0281,0x40000810a00a28d3,0x8145205988140010,0x42c20408500a4354,0x28245648cf9223e4,0xbaeda1e2db275724,0xc63301c6024c1419,0x65e0231e0c04982,0xe230e0c06414360c,0x66470125917f6602,0xc104124154062b11,0x7bd80d1613f43019,0xec062ee03452490a,0x8534180b51248542,0xc0628902d0b198a2,0x84a14db4366a0dc8,0x6b25883decd68b35,0x8b796e866b3d9ad1] := by decide +kernel
theorem a2 : Q 16 [0x92490321285,0x8924a484a14929c4,0x2a40a84a14929c46,0xc84aa62141852a95,0x55d15bb7b75d7890,0xf80db6e80fba8800,0x150283100000a8,0x1544000a8141080a,0x4529814d887a9525,0x2a0ab68aed46d1d8,0x2d1b5101b6ed25f8,0xec86490d80bb0905,0xd8482ec263b2190c,0xc4119c74174664af,0x97493c174268c27,0xd24790d80bb0905d,0x8482ec2590417602,0xc1c6120e30905d96,0x82ecb41765a0bae8,0xcf82eba35e0bae91,0xf82eba8c30c308ce,0x1f6270f0fd89c3c3,0x9c30c23387d89c3,0xc3f6270f0c270c2f,0xdf6270ccfda5c3c3,0xa5d19dee1a9fb131,0x9a21bc43646e13bd,0x84c8bc668c30c30c,0x2e1f6970d4fda5c3,0x5309c30c3ec3ed0e,0x1227f5187574bb0b,0x87da5c333f6970cc,0xe987d21f8667ed2e,0x144b70ba59613837,0x9c1bfb4b0410416,0x4134060c2680c1c4,0xd018389a03049041,0x34d37d0613406090,0xb9bc8389ae8249a0,0x9a03061340609acd,0x1826b3406092c96,0xc1359a0364b6c96c,0x1359a0364b6680fd,0x6d9a03f696680fda,0x59a03f5b66ba0316,0x735d0198cd740663,0x35d0190781450008,0x3fe1000055044802,0x8142a15448151205,0x20401486a8122b2,0x453c920725d76d0c,0x1fdb64a307fe435c,0x36417106480820c1,0x41260a0c06038c04,0x982830d80b34266d,0x26c05824820920aa,0x3258a3dec06eb2d,0xd0c06db018fb80d1] := by decide +kernel
theorem a3 : Q 24 [0x12486c0603,0x8c05592c80820c06,0x2ac94198833192a,0xa09a1307134154d0,0x982082a83080d467,0xb3d80cf65b817019,0xec06880cf70c233f,0x7d87d89c21384a9f,0xdf61f6129f846633,0xf466131984fd0984,0xca1d56dee4321e4e,0x29d570aeab21f288,0x20b269be8329a09a,0x9a1304a5cd36506,0x534128f341341341,0x6cca6b26b26b26c2,0x6ca69a13099439a0,0xb0d9a696f0bf9e4f,0x67b2df25be4b6db2,0xdf20000000c4a894,0x512a25000042,0x544a05209a951eaa,0x4fe0c2adaa3b5b76,0x9ec170af4b6c068d,0x2db49248150942c4,0x92514f50a902a128,0x588d90954c42c252,0xb121457456e92bba,0xebc686036dba1aee,0xa205028140004085,0x5028a42a8902a1,0x49028010150a0502,0x4280521aa14122b,0x2437c924f25d7691,0x390bb6c945129248,0x1514250a8949444c,0xf50a902a284a14d9,0x1530954c50907142,0x8ae8add45d1de28f,0x243749ddd440a050,0x20428028a4de0,0x5148166205429200,0x82140a0408500a4,0x2142824564a24923,0x92ebb7578b6c9267] := by decide +kernel
theorem a4 : Q 32 [0x34b,0x2edb6d34bb6d0ed2,0x8da5d2e8743a1d28,0x574bb6d36d0c0465,0x546a90d521aa7ba4,0x870b6f946490d80c,0x92e3202083019282,0xac94180c07180ab2,0x504d0982684c1c4d,0xf4106105506101a8,0xc8643019ecb64301,0xb6c06880c87b6d2e,0x974bb6d36965d8af,0xf6946da5da59a5d0,0xe8743a50aa05ec54,0xf0a5c65546a90d53,0xdaa432190e16df28,0xe974ba1db6876c0e,0xd2e9743a1071d2e2,0xbfda1876056fb6d8,0x1db4208251e352a3,0xa487490cf67ba487,0xeb6f9476db6db43a,0x5076db69611b6db4,0x3a5076dee877a09a,0x3057434a8e921d27,0xb0d90fd6dfa4301a,0x3a5d2e976db6974d,0xa5d2ef74215d2e97,0x6da5842bb6d2e9b6,0x860234aaa8d56daa,0xdb54f7490e16df28,0x8000000312a25021,0xadc0564b080002,0x12a2500a7c1352a3,0xd54abd029510ab53,0xb547690ed3d90c87,0x4b6f946921e974bb,0x6db6d25da5d2ef74,0xba1d2edb6d25876d,0xa2da180ccaa8d5e5,0x5e553dd3cc2dbc79] := by decide +kernel
theorem a5 : Q 40 [0x92631980c32506,0x38c869f01347061,0x92e267e0c0603018,0xe30506164cdc164,0xc7c1c5906106182c,0xa08203519ecf6033,0xdf302e033d80cf60,0x346490d80e301809,0x30590104180c0498,0x2833104172506626,0x84e02684c124d098,0x20c165049049018a,0xd144065be5b44067,0xb0181b80d149252a,0x94d06280b492954b,0x18a240b52c6628a,0x42a580bc61a1380b,0x341721ad467b3d9a,0xd166b3d96f9359ec,0xd68820b269a09a13,0x4d098309a130613,0x2f34d04d04d09830,0x9a64e0c26b26b2c9,0x8f82333426c8ccd0,0x99be9a1337d34261,0x37c73426684cd098,0x4cbfcb6defcf25ae,0x8b2d98b96f904164,0xd369045341342609,0xa09879a68a08a682,0x60e682682682d914,0xd65904d64d0984cd,0x24d14d099a0b34d0,0x984cbfcd34b62be7,0x92cf4596d12df25b,0xe4b604fb6db6da1d,0x28336db69743a586,0xa626db6874b0d4c1,0xdb7ba1de82685418,0x41861a601e921d27,0xb0d90fd6dfa4301a,0x29249032284a1524,0xa48a128548151425,0xa6c8a984aa492f7,0x8483082ac2e8add4,0x5d1de2880db6e8b3,0xda882082030426b3,0x4d0182a9a09a030,0x4934060e20977821,0x334b9cda4154d04d,0x74124d01830ee6c2,0xc1019a032d9ec156,0x16cb3616080cd01c,0x2cb7c124066359de,0x3826b35665ae680d,0x6659e680c1359b49,0xb49a03b596680c06,0x7b35d35d3406680c,0xd01ba633406032c7] := by decide +kernel
theorem a6 : Q 48 [0x2,0x4041070224041c74,0x94104107110538f0,0x41d81851a6be0d1f,0x2010639c1041041,0x307d9235466f26f2,0x5ce8b3793419f6db,0x6d0e976066db6c3d,0x82eda1d2ec0ed0ef,0x7609826e87430594,0x34a8e921d27b2d9,0xfd21fadb01a321c,0x3c9a090dfe1b0190,0x12603018641058a2,0x503019a205460f2,0xf20a2cde4105fd2,0xca6efa5db6db692e,0xd2ca6dfa5dee9743,0xa592abb4bb43b4b2,0x5d2edb45b4301995,0x51abcabcaa8ba798,0x6a1f946493482434,0x1c0c3a4a81244166,0xd2580a0491348014,0xc06697250505460,0x9b383c828b379048,0x5c180c066346f603,0x3420805030d86826,0x8268388064960208,0x20e26a8cde4d45b3,0xc9a09e6f29249032,0x284a15285235f9ec,0x962252054509429b,0x2232784aa4935780,0xc16584c24929ba2b,0x75174768a3c90dd0,0x47b5102814000082,0x8400a05148160a4a,0x240a0010502a0044,0x8029086025464a24,0xf24a2ede71e4903f] := by decide +kernel
theorem a7 : Q 56 [0x1b619ec33,0xda1d2eccec78fb6d,0xe946677fb0374b0,0xec36cce19e874a03,0x6cda036ca4ee68e0,0xd268b85c0bc2cede,0x1743451db6db6d0e,0x941db6db4ba1d2c3,0x53136db43a586a63,0x619ea6e0a821505d,0xa66be97afa7a70b2,0x1fa43fe9d7e28820,0xb269a1304d04d04d,0x74194e9cd3413413,0x4174d54195904d65,0x90590d8329a69a33,0xd9a1334266aa6c2,0x5b25a2f5e734596e,0x5cb7432da25be45,0x14514362ba29228a,0x2aa4ba492286c524,0x92450986c90d98ee,0x68e0cc63be486f34,0x50612f2404e7f410,0x5076884808381874,0x9418812441668014,0xc0764815183c83c,0x828b379041fe1cfc,0x86b86c06020382c8,0x820c32506030506,0x30c94180e30d099,0xbe82684c134260c2,0xc3059410490190c,0x864301a2cb643019,0xc06db01a32486c0,0x4072506480820c94,0x180930506038c060,0x24c14d80b04d0983,0x89b4820c30594124,0x12406a3451018ecb,0x6880c860307701a3,0x249a090e3f688480,0x9a7e90414107030a,0x872e0c4092a02d36,0x8cbe187ec902a307,0x904bbc1e79e4106f] := by decide +kernel
theorem a8 : Q 64 [0x1a597,0x6c7cfb69b6db6942,0xab4ba5d0e9743a50,0xaa276d86d81c058a,0xdcd54554551df243,0x86876a38f9f685ed,0x28cf6376db4ba1d2,0xec01c33da1d2ec36,0xd29a13da1d29ae9a,0x1301b35264b45ebd,0x263b8590e1775f0b,0xa196d1db6974ba5d,0xb69b4b2edb4a1558,0xf1f6d28576871efe,0x874a1544ec74f80b,0x15b9ab835476aa3c,0x90e1a1a28edb6da1,0xd2ec0edb4b0ec26d,0xa1d2ec36c6ed0e94,0x2b2d0a834dce97af,0xa4770b21fa8fb432,0xda3a594f5f4bb6da,0x5db4da594f3f4ba1,0xd2c774bb4ba58769,0x43ab6d86d81c098a,0xdcd5e55c1aa3be79,0x86876a3b6db6da1d,0x283b6db4b089b6da,0x1d28db6874a6e0a8,0x21505da6e74e0e91,0xdc2c87ed0fd47147,0x4ba5d2edb6d2e9b4,0xba5d0e963a89d2ed,0xa5d2c216da5c3697,0x380b159af5643d5,0x90f5477c90e1227b,0x510a800000109512,0x85400e8109840010,0x4a8940342540cc17,0x414a886db9daf5f6,0x8ef921d343c51551] := by decide +kernel
theorem a9 : Q 72 [0x124b2,0x964911d2848d94a,0x87e9424652a44c06,0x250909561ec120ba,0x3c48550971183b8,0x8f243816ea552a25,0x240a8a1294aa5046,0x6a590a2612aa4475,0x11314251286ea28a,0x204ffc184c7496ea,0x2ea2731df243742b,0xed45129248151425,0xa894a544c56c490,0x2a284a14d9152952,0x6284838c2612e8ad,0xd45d1de28f243742,0x9c9459673313310f,0xf21bc4ca17826ec9,0x31965e3f4d0b2ca,0x13e65940f6416718,0x8167165520b38b2b,0x325a28acd16b3e56,0x683eb309fdb6d2e9,0x70cf6c683b6974bb,0x6c01c33d2edb0074,0x3a5346613d8d19e1,0x980d9a9325a38349,0xa2d27cc2f985d0cb,0x68aaa86e9a5509ab,0x6cad5417a695426a,0xdaa86c3681e1b05a,0xa13a6d2994c267ee,0x137992d144e63b79,0xbeff24355a2082c9,0xa682684c134136d0,0x4540734d04ffcd04,0xd04d24114d65904d,0x659c4114d099a333,0x4d0984cfdcd058cc,0xd34d24d24b62b451,0x39a2cb6896f92d84,0x796f9145145a45c4,0x5245145a55255245,0x543788a48a1305d3,0x132993898c568a26,0x31dbcd1e486833ef] := by decide +kernel
theorem a10 : Q 80 [0x1a5951bf4bb6d,0xa5db45a5d2e874b2,0x576a7a5da5d2c3b4,0xb1d5b6da85b03845,0x776aa33aa3b84768,0xb45c2eb251db6db6,0xd0e9419b6da58419,0xb6d2e874a26da1d2,0x838021505da77748,0xefd1dc2cf7ebafd1,0xdba8e974ba5db6da,0x5d16974b867a58ea,0x276da5d2c3113b6d,0xa85a5d3084abbb55,0xd6abae11da2cf70b,0xac9454a894920545,0x94a544c754b2144,0xa48bf1444c25561c,0x8915e28a0323bbb7,0x4e6e9cce67345c13,0xbaeb24e7b6974bb6,0x19ed819a5d2edb6c,0xcd0e941770cf430,0xec331360700527eb,0x1df6e168b85a2e16,0x8b85a2cd68ebaeba,0xeafbd467a82e9d75,0xd7519ea0b45719ea,0x1b0d8cdf1c66286c,0x163341fac763b99f,0x4e663b45c539cd1d,0xb6db6d0e9419b6db,0x4ba1d2c353066db4,0xba1d289867a83802,0x150557513e9ddd2e,0xbf7a70b3dfaebf5d,0x6ea3b6d867a5c33d,0xb1a0edadd2edb1a0,0xe870cf0cf6c3300e,0x3a1d2ec68ce90686,0xd27eb1d8ee163b85,0x96fc2cf70b7580d1] := by decide +kernel
theorem a11 : Q 88 [0x281400280,0x20400a28540a8902,0xa240a05028096e82,0x2810202348247a0,0x48ac944939927339,0x9ce1dcf64863820b,0x209a1304d84124d0,0x4d09826a579a09b0,0x82484d29cd04d098,0x2cbc7826c2ca4f9a,0xca439a09a69ae9a1,0xb36136d34363334d,0x2dface7db45a2cb6,0x7b2da2cb68b01a20,0xd8a4001b0c841b,0x1e84971480020836,0x123c0cc06c6a036c,0xa43819b2106c0cd9,0x88f6552066836c84,0xda7eb399cda68fed,0x33996be4e490d80a,0xb0507180c9010415,0x60a0c0603310710d,0x821b82833136d80b,0x34270134260920aa,0x820315a2880c765,0xb4406880cf6030bf,0xd2cbb6477db45b4b,0xb6d2c5a5d2e19e97,0x43a58ea276db50b6,0x9845776a8ed51dc2,0x3b459ee175928e47,0x7db69467b1a084f6,0xda5c33d2ec683b0c,0xf0cf4bb0cc03b4a6,0xe19e874a1536d06a,0x4fd63b1dc2c770b4,0x5c2c770b7580d1d2,0xe974bb4bb6da2c33,0xd2e874b1d44e965d,0xa5da245fd1cfb6d4,0x2da61158c75476a8,0xee11da2cf70bace6,0x8edb6d867a5d819b,0x6961d819b6874bb0,0xcc4d81da1d28565a,0x149eec263b858ee,0x167b858ee16eb751] := by decide +kernel
theorem a12 : Q 96 [0x36db6db7ba50,0x76db6dbdd2fbc307,0x6db0cf4386626f75,0x105208541a5d4e70,0xd8ac66eb85bd78cc,0x8633bd8cd37dd440,0x5200042544a000,0x2152250000da89,0x512806dbea052a21,0x5fcc37db49bd786,0xf1bc377b751a7949,0x256a94d0628928ea,0x94d5144ac849e1a8,0x590624d789596fa9,0x9ea5869b6fb25b88,0xaf11da383c51e487,0x8deed44000014804,0x2a44a00029008548,0x969e180006c18950,0x33148512a3d05554,0x162b0dbad2721e1b,0x6d86c8ddd4692479,0x2436030c94180bb2,0x436030c94180bb19,0x4186120c05830df,0x64a0c065a0aaa84c,0x56131d80f07c90c2,0x6884ef6ea2acad59,0x5ab7aeacac37f356,0x574aad59584fe6ac,0xad55436ad2a84d5b,0x656af0d274d2aa0e,0xd76d95ab330daa0b,0xc6d9586d10584ed9,0x5d313b6561345244,0xa952054510a925fc,0x51131d42a954b218,0x98f2152a14961c89,0x25e21628483212ee,0xedd1dba3b1d8ecbb,0xcf6ebac945249241,0x225224151284842a,0x497e924824b7c92b,0xf64c308205282b87,0x38738732e73dc0cf] := by decide +kernel
theorem a13 : Q 104 [0x8eb,0xa2b8abb2b8ec761a,0xe3a6a9bc74109c74,0x1742701f0974c71d,0x8ac5662086e3a086,0xe3a0bb6cae12ea8f,0xc86c0602ec241761,0x2c820c05838c2417,0x602c180bb2d05d35,0x105d05d05d05d05d,0x74c60baea3bddb69,0x7dd8ddeedbddbdd2,0xec6eda1c33c33d86,0x601da5149bbdd285,0x4db41a1bf98cc770,0xb7af1990c66a5e33,0xbda28c921b019255,0x6436030180bb2577,0x86c820c058309055,0x83306030154d5270,0x41741a418427f309,0x8ec0721fc90c277b,0x7517547f7bb6deed,0xee976376da597637,0x7ba39f68728bec9f,0xe01d81bbdd28a4db,0x5d50f0686c5633ed,0xa383199ec66a0e33,0xbda28c76486c0603,0x1764b21b0192556,0xa5c10627b8309055,0x84830180d32d0417,0x41a4184262b09f6d,0x1c1f27b09dedd45d,0x39eda1d2eda1db03,0xb43a5db6d81dbdd2,0x80de87432ec33136,0x8069f9fbdbf798,0x5e0fd3dfb7b451d7,0x5d75d5f7a8cf505e,0xbaebaea9ffaa7bea,0x33d4161b19be38cc,0x50d86d35d07f3398,0xee669df3347921a2,0x8a4a152a40a8a129,0x7aa54815142503ea,0x867a8966441b84c3,0x144ac8e8add1dba8,0x9adebf921bb7b251] := by decide +kernel
theorem a14 : Q 112 [0x124,0x4a481514250a8952,0xa4aef1444a165481,0x5130e44abf0942c5,0x94ac2612e8add45,0xd39a28f27b7443c9,0x39cc948a65866b43,0x8dd348a28a425216,0x234d524808ac11d8,0x3cb28827b0441c52,0x35000148342a4421,0x5bc6a036291a8a50,0xcc52000ace12af81,0x99a1523d365bcd54,0x8f552151c173b398,0xec16aae0b4792181,0x4000502810200501,0x5542a15429402a05,0x2042620544814d4,0x87a8122b25124764,0xa20b47921921ee92,0x49024a8a12854920,0x6144c48525206450,0x9429b22a612a9054,0x2612e92dd45d45e2,0x880f9743bc9e4000,0xa81418800a80a9,0xe89b55b054150112,0x50420ad14a60536,0x20a8e95254fc2a81,0xb4576a368ed146d4,0x7921da1ce924902a,0x12a12854928a1289,0x4292902a12a12852,0x4a66c8a984aa612a,0x120e2e8add45d75e,0x2880db6e8cf93ab4,0x4a492054250b1225,0x2511309b65a85481,0x50942c46c96a162a,0x41c52b13a2b75174,0x778a3c90dd45d1af] := by decide +kernel
theorem a15 : Q 120 [0x2254a9240a8924a,0xd8a2250b2a40a8a1,0x28524a66c8a984a1,0x628482b6f0984bb0,0x1eea2e8ef147921b,0xa27e4bb3a44a254a,0x902a289224159751,0x131d42a957b3d8b5,0xf3d52a16561c895b,0xe21628a425d15ba3,0xb7514707c90dd137,0x2515ea95256a3545,0x2d4a1529bea867aa,0xd96aa92c7a8a2bba,0x3619cd8a996ab628,0x953e4c4578a2731d,0xe28f243c44bed476,0xdb6dee976076db6f,0x74bb03b6d0e19ec3,0x31361ecb77ba596d,0xa010d8ac663b85bd,0x78cc863344677b75,0x14492b4ea5492049,0x5144892567d4aa55,0xcf54b09a5206451,0xa6c8a98a9054241,0x26425d15bbcba3bc,0x707cf2e893928edb,0x6db6f74a0edb6db7,0xba5076db0cf43866,0xcdb7bbd10520da0,0xdae86c56331dc2f0,0x633218cc95c668ba,0x8a954a9240a84a84,0xa52a954aad9ea961,0x34a40a84a84a3645,0x4c509512b0984ba2,0xb748bdd75e321fcb,0x6dd24f25107020c4,0xc041597d963f033,0x7a81270290301c58,0x7161d59d98083103,0x9061208268acd39,0xa289a7b355fcd117] := by decide +kernel
theorem a16 : Q 128 [0x22,0x495ff44ab512080d,0x131d44a495b1444c,0x25548151446c8a98,0xa280c8ec07ba2b77,0x778dcd46f3ee8ac9,0x767057dc1357bcd0,0x4d7412406bce6826,0x82682092d3341341,0x1acef3c135d59ae,0xf9ab35cf356669a6,0x9a0335d36d35d35d,0x34d158add1fd64bb,0x9ba3a8dd1c56e8e2,0xb01a324261209a0c,0x60321ae120acc18,0xc0602ec2417612c,0xe2d30592db2c8208,0x209ac10457f3847f,0x5c23a8e53c9708ea,0x3847259ad15d70d8,0x6e90dd25ba4174a4,0xd261b49ae7a4da69,0x32d86c161b2dbcb9,0x6c161b5582cb73bf,0x9fafd6dce4b6e725,0xb7bb7baad1924041,0x6120bb0974c60c9,0xd80c05d84ba6306,0x320830160bb0160c,0x340749a682082e82,0xe84c5613dd80e6bd,0xd1e01c262b098add,0x44104d34d74124d0,0x4934134134135d04,0x9340609a09a0b25b,0x49641359ac96cd6,0x4d74db4d36d3406e,0x9a68ac56e8f20f29,0xf7374751ba3a8dd1,0xc56034524815c751,0x4750a8952a957b3d,0x44cf54a859520545,0x11b22a621628a425,0xd15ba8ba3bc51e48,0x6e8a7928820ae3e0,0x5020c07107637204,0x99bd409381062064,0x351a6c40c2418818,0x48295041354dcd1d,0xb289a43356fcd147] := by decide +kernel
theorem a17 : Q 136 [0x5140,0xa05000810028ac3e,0x50a816620544814,0x15410140810052,0x10a048ac944951f2,0x4776bb3dd390c915,0xf9243603880c101c,0x14192020824c1418,0x2830180930507180,0xc3427053602c1342,0x60920aa082a80c56,0x8a2031d96d101a20,0x32180c55d124a4c1,0xf1444c49120afba8,0x898ea56ab63b185e,0x3a898ea25f9e44ba,0xf1450191d15bbbb7,0x4564bb9a8d46e8ac,0x94512893406898ea,0xb63a894c1e95b6c5,0x6c515a92f7a8a236,0xefcd8a98ad8a1b26,0x301f88ac5718f892,0xd46a3c4576a32480,0x92e8301921b01761,0x20c0632082ec0583,0xb60c04d34d05d96,0x82e82e82084c5613,0xddca7dcdd1d46131,0x584c56ea2892581d,0x12816898ea2612e9,0x8d1291295a092ec4,0x4c49032288d91531,0x2a024c8ea8dd15b,0xbbbc6e6a351ba2b2,0x5192406425d06486,0xc0602ec2418c820c,0x582ec05830180bb,0x2d04d04105d05d09,0x8ac27bb01dcdd1d4,0x6131584c56ea2894,0x4a05ab63a898ea25,0x129288984bb11290,0x2a12a236454c5095,0x19097456e8adddd,0xe335ea351ba2b251] := by decide +kernel
theorem a18 : Q 144 [0x49318cc07180c,0x4982c67780b3783,0x18093eb33c14180,0xc94660c0710db2e5,0xf016591d9b602c10,0x41255049049018ad,0x5fd41c068b41f3b7,0x19ec062ee034649,0xd041c60301260b2,0x208301809305059,0x60301c60a6ba0b8,0x9a1334278820838,0xe20920920351f3c8,0xd165be4067b018b,0x79ad1db6db6d995f,0x6d845d85d70ade12,0x5c32f863f082e65e,0x54e69a68ccae31ac,0x9fb1a31a6f2c1aca,0xe7ab3a7fb290ecb1,0xbb281ec98fb2c8ea,0xaa1ba6995aa1356d,0x558fe9a5509ab6ab,0x486d8dc360b0d84d,0xf1c274bedf7684de,0x64b5574ef47fe9bc,0xdf7cc5e15d568a49,0x240c8a1285492922,0x1613eb17a1520545,0x98589d0a6c8a996,0xa16038c20930c249,0x7456ea6fbaebc4eb,0xc06437407dd4524a,0xd8a2263a8544a255,0xaad8ea263a894292,0x902a288d91531450,0x90647456e8adddde,0x37351a8dd1592882,0x9a69a0926ba0926,0x82680c1341340609,0xae8249a09a030590,0x4d6c96d9059ac96c,0xd64d36d35d34066b,0xa6da680c0669aa6f,0xf3747f5ca792dd1c,0x86e8e4b7472580d1] := by decide +kernel
theorem a19 : Q 152 [0x4142000a02b020,0x2811200a42180960,0x72567c96afb4f3cd,0xfcdbc91bf4924812,0x545094292534a14a,0xd061f5444a161481,0x914250a494cd9153,0x954828156184c25,0xd51bbcba8cf8f3cf,0x2e8db928a49240a8,0xa12854928a214984,0xfa902a284a14d915,0x32d42c5094ac2497,0x456ea2e8ef144064,0x37435dd451292481,0x50950942a2525113,0x9f5216148150950,0x9429b22a65aa984a,0x84a56124ba2b748b,0xdd75e321e6cedb74,0x37c94640d3e24404,0x1446d0ecae015f70,0x565c16a743f3c704,0xd3c16770465e441a,0x7c08d7bda5d63d2b,0xd0dcd1d9bc63c002,0x8020a10028020400,0x8903520c9f012bce,0x4b479294e85e77f8,0x99f9230e68069ad0,0xe02101b0548250d6,0x577d61d45d949f65,0x9fd942764cdd917f] := by decide +kernel
theorem a20 : Q 160 [0x204904,0x10588100ae382dbe,0xa3b9a7ce09cf82d,0xae08ffc6d790d70d,0x80c9710603880e40,0x41064a0c04982830,0x1c60301260a6c058,0x2684cd099b4820c2,0x92a82482480c96b,0x7ea5e031d96eebc0,0x643018fb80d14a36,0x100a2480a0108241,0x8a30bc5af8d9f13,0x1c13df872f07bd24,0x89481514250a9132,0xa4d8f1444c255489,0x5a9d444c25d61c8,0x997e5a85881c52b0,0x984ba2b75174768a,0x3c90dd1e72510000,0x34f810479307a6b,0xf497e9b1d2239c79,0x5fa1df56a495a8d5,0x14250a9afd296551,0x5b1256549a5d4509,0x429b0ce6c54a1658,0xa126e30996e301f8,0xa2731de28f243c47,0x5ed4524920645094,0x2a49492931427d48,0x1514250a6c88272d,0x42c04126184c25d1,0x5ba8ba3b2da20321,0xba39eea200004080,0x2b0202811200a4,0x214096b72569c946,0xfb4f5ce1cddc91c7] := by decide +kernel
theorem a21 : R 168 1 (p [0x129494,0x9205b7d45097524a,0xd8a22612aa40a8a1,0x28536454cb50b142,0x52b0984ba2b75174,0x778a3c90dd207251]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 169 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x492,0x498c969769920325,0xd25d31925324c3c9,0x697b4c1dd25d25d3,0x1925ff6ccc93180c,0xbdc931bb4b24c6da,0xe6b75a65dee98c94,0x1bb6ba6301973ba6,0x374c76b159cce673,0x398a39eed603e5bf,0x5399d4cb5ea74ba9,0xb4fb4bcccb3cb1ca,0xfcadcabda7ca9e45,0xca7e97332976598c,0xa3e66d3e50ecb69f,0x1deec763b1d8ed16,0x7b75bace68db6b4c,0x160b79db532ddb8d,0xb8bced2993f82c16,0xf3b49dcb76e36e24,0xdf6cac173369ccc9,0x9da78b4cd663b506,0x5b6ff2d92fe34b05,0xaade64af882cb649,0xe5b7e7c4c6f3247c,0x5e6cae4b451398ef,0x921b2b80b91fd4e6,0x753237a9d2ea6d3f,0x5322fa991390f90b,0x907903b4b8ffcce9,0x73365ccc7de663de,0xebecb1e769fd1dcd,0x1c19cc77c90c27e8,0x68a23bf89af12de2,0x31d7c6a603c4063,0x9f894c71f12d8df8,0xc6dc6bc69c0633e,0x32e31f88c380cd60,0x317f35ccc066b018,0xbb9ad065b7e7358b,0x780cb62ce0375f2d,0x8af80c55c074b018,0xa780cc75b51f3c8a,0x3a2f9e425c03c4fe,0xa733a9f8ea74ba98,0x9bd4c4bea7e31271,0x1f11710f107a5cce,0x97330ff99d2fc61e,0xeebe1de1cf4b21a8,0xc86433d9ec86436d,0xb6f9449249241648,0xc974c6494dd3192,0x53249b6d7497437c,0x90d77433c90c7b49,0x192e98c941ba632,0x5065b35ba6305aaf,0x1799283742fed65b,0xa63b42ded62b0af0,0xa7b5bad95c27c25d,0xb611e534194d5653,0x872998ca60fe535,0x583b83783382f82b,0xb2d0609e8331a0d7,0xfc11de68303f3181,0xb8178ac09ef603ee,0xb017a1807b6c01d1] := by decide +kernel
theorem a1 : Q 8 [0x49318cc07180,0x93050644df80a6b8,0x301260b8a6783019,0x50d831991c04965,0x31c16529c1041241,0x540686e78e6ce032,0xf72671ff018bf80d,0x2fc0609e92485429,0xa0c05a89242a1603,0x144816858cc51425,0xa6da1b8684e435a,0x179db9ab9aca7cd6,0x96e5b25f358b79ac,0x11e18467efb0fb13,0x84270a57fbec3ec2,0x13846633f46694e3,0x309fa136e709aad0,0x9cebcd3cbbca5d56,0x93eab2571670f749,0x2481914250a92524,0x42c250a494d20545,0x942925336454c25,0x520e30ba83ee99fb,0xa51f88fb80c55dd0,0xbf7525c948f24c64,0xe6c93182d53c9318,0xd21c931bb6b24c6,0x4936dae92e92e98c,0x947fb490192e92e9,0x8c94196cd6e82d56,0xe98c16ab76d74c60,0x347774c6e98cdfcc,0x5ed63b657d1d6c87,0x6b02f46f31aa7a33,0xa2fa2ba27a23dad0,0xfd77f3686f9bb5e6,0xed79ba4742fb5aa7,0xa13dad53d07d77ed,0x682f6bb58ac562bd,0xd92ee6a3518ac57a,0x344940f27864920b,0x2501c974974ffc92,0x9927ee4f0ed99da7,0xdee9f3927bee9eb9,0x279f69278e4ba4ba,0x77e4a0d7dceddd05,0x9d7e2f324e9ddb5d,0x39fb4e5dd38f74e1,0xcdfc56731da28f24,0x30af027e1f0e67c3,0x377e1c4f866dfc3a,0x9f0cd9f8713e19af,0xf0e45cd5e273334f,0x659a399fd4ccdccb,0xcc9cc7cc5c56731d,0xa383e48614f7b451] := by decide +kernel
theorem a2 : Q 16 [0x28,0xa00114fc20000aa0,0x80a05028542a8902,0xa240a04080290850,0x2523c940f2551c92,0xdfb48fc77c4fc908,0xf8a7f21ae1b20b88,0x324041060a093050,0x60301c6024c14186,0xc059a1336904d098,0x20aa0920aa034874,0x73770196b96c8dc,0x63ae03537018438,0xa050281020051,0x4051f4101401626f,0x84050a8551294bd1,0x20511a412bd0251b,0xc93f724c3c952727,0xf22f1c712f241fc0,0xa050a8002a010801,0x40a0e2054485428f,0x80aaa82a8009ae10,0x7660a10a16a33da,0xa2f69f7983967da4,0xee37e24f683ba492,0x40c84a1624928293,0x1240a84a16236425,0x53104e03094aba8b,0xee9f3ba58e5b2270,0x18dbbaa1ee837814,0x5507028000105080,0x1454ff028a40a890,0x280280ac14940502,0x240148430128ae4a,0x7b927be495fda43e,0x35e34e4833a49240,0xa8a1285492890a4a,0x40a8a128536454c2,0x55314252aea27ba7,0xaee95be242e0311f,0x7437dd4ef028140a,0x2042802814521,0x5448140a00405429,0x20408500a4214282,0x511c94e724f3c92a,0xfb483c67c45c90d7] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 24 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x2fca68329aaca,0x62dca663298af29a,0xac5389f12e23c43b,0x2d061fd066341977,0xee635586f0cecb0,0xbe15c2784707e0dc,0x1782703e05c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d9
def R := chunk B p10u2d9 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d9 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d9 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d9
namespace Cp10u2d8
def R := chunk B p10u2d8 p10u2d9 1 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe Cp10u2d9.safe ok
theorem a0 : R 0 5 0x3807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 5 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : Q 0 [0x26c0381f,0x2e03c0780700e9b] := by decide +kernel
theorem a1 : Q 8 [0x13a6,0xc0780f4da6c0b81f] := by decide +kernel
theorem a2 : R 16 2 0x26c027 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 18 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x469b,0x118074ded803ec9b] := by decide +kernel
theorem a1 : Q 8 [0x1b0d,0x86cb2c041326c03a] := by decide +kernel
theorem a2 : Q 16 [0x13601d8007609b] := by decide +kernel
theorem a3 : Q 24 [0x27d,0x84605c0f81701e9b] := by decide +kernel
theorem a4 : Q 32 [0x5,0xc1b83701e041302f] := by decide +kernel
theorem a5 : Q 40 [0x15c1384f1b0d,0x8178471183f07e9b] := by decide +kernel
theorem a6 : Q 48 [0xf86f0ce05c378170,0xce23c17c2f88f057] := by decide +kernel
theorem a7 : Q 56 [0x16c9b423] := by decide +kernel
theorem a8 : Q 64 [0x9bc21,0xc4387f0ee9b4d877] := by decide +kernel
theorem a9 : R 72 5 (p [0x26,0xf08f11811e15c08f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 77 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x36db6c02,0xfb6db6c083976965,0x964803e60b003a49,0x7e041007c08381] := by decide +kernel
theorem a1 : Q 8 [0x20231,0x236db6d805f4d1,0x6db6d805f601f007] := by decide +kernel
theorem a2 : Q 16 [0x4623494e05e231,0x1aec0bd002f02740,0x9d2514422880076] := by decide +kernel
theorem a3 : Q 24 [0x1,0xbe02f900de0205f2,0x482302f806e16037] := by decide +kernel
theorem a4 : Q 32 [0x201288,0x23a01003f007080] := by decide +kernel
theorem a5 : Q 40 [0x27a0,0x4f02034d491b2d11,0x8009e1204f4003c2] := by decide +kernel
theorem a6 : Q 48 [0x58dc050040801120,0x69a86aa0000406f8,0x207a08201006a48d] := by decide +kernel
theorem a7 : Q 56 [0x5702302305702300,0x461253811802f027] := by decide +kernel
theorem a8 : Q 64 [0x12c0ae202,0x80809ea20046015e,0x400ae0460460be9b] := by decide +kernel
theorem a9 : Q 72 [0xaf0,0x180a6c6920010ca2,0x8814300a08f251b4,0x1033a500fc07d001,0x6711e002e02016] := by decide +kernel
theorem a10 : Q 80 [0x481081081bc11b6,0x876db6c0e1a80300,0x837edb6d82db69b,0x605443202308207e] := by decide +kernel
theorem a11 : Q 88 [0x76db607f1b603,0x6c360203fc8a4408,0x20c8928a0581de00,0x30982c0efb6d81de,0x6d32db5db4077db6] := by decide +kernel
theorem a12 : Q 96 [0x11,0x847c041041097041,0x410761188d08d29,0xc23c4623d823d020,0x8210e082083b0023] := by decide +kernel
theorem a13 : Q 104 [0x24a7,0xc046027c040f0808,0x25de08046c0847,0x83204bc80847c9b4] := by decide +kernel
theorem a14 : Q 112 [0x46023c2,0x87002bc1a14e003,0xb000057800ec0001,0x4e003b0000412fb0] := by decide +kernel
theorem a15 : Q 120 [0x6857,0x8069b033563500b7,0xb706853800d34d8,0x19ab1a69a936085b,0x81181185b8118023] := by decide +kernel
theorem a16 : Q 128 [0x2de406029b,0x1a4180001d8040f8,0x230000003b000041,0x7e23c00000008380] := by decide +kernel
theorem a17 : Q 136 [0x823,0x3b0000418e,0x23c00000041c0040,0xfc0460000600e008] := by decide +kernel
theorem a18 : Q 144 [0x3f,0xc1476db6c83dc644,0x3bd077e4410410e7,0x51c082082088c46,0x9fe230df1185d86f,0x811edb001af833f2] := by decide +kernel
theorem a19 : Q 152 [0x12c47c49c,0x25ca1dc623f814ef,0xdb6db08b811877e9,0xda221e11e1de8a06,0x761fe20e10e1cee3] := by decide +kernel
theorem a20 : Q 160 [0xd90db6db60702,0xe1a803000897e10,0xf1270443e6db61b0] := by decide +kernel
theorem a21 : Q 168 [0xa786f8a781,0x18a389f86b89f867,0x89baec4db6cb0023] := by decide +kernel
theorem a22 : Q 176 [0x47811571188c55c,0x46327f88c08c10ef] := by decide +kernel
theorem a23 : Q 184 [0x6c2cfb6,0xd857f08be0439f6d,0x8dc69b0334015715,0x7db618dc69b03346] := by decide +kernel
theorem a24 : Q 192 [0xff070bb87bec,0x816f07ae02bc38c,0xdc9ec081670d1e02,0x9c2f79aa5e000000,0x24e00d8611fdb616,0xfd859c6db0b7edb6] := by decide +kernel
theorem a25 : Q 200 [0xc061c,0x8c5ff6db6db0381,0x7022fe010410702,0x828a216e8a978ab,0x8081e52e043c2107] := by decide +kernel
theorem a26 : Q 208 [0x1,0xb6db6c36c067c08c,0x65f6db6d81c08381,0x19700820e041076d,0xb6c308c464b4463c,0x2fd1187db6db6c36] := by decide +kernel
theorem a27 : Q 216 [0x8f01180000761,0xb6db6db6d8611a11,0x92ec634e18f6319f] := by decide +kernel
theorem a28 : Q 224 [0x494e014b94b,0xa7fe1847b6db011a] := by decide +kernel
theorem a29 : Q 232 [0x1cf4d,0xa6d369fe39e9b023,0x11c0df1c74d8e388,0xc35c6dc6fc6bc6dc,0x33c6bc33f4db0db6] := by decide +kernel
theorem a30 : Q 240 [0x207fa4,0x1efb223bf077f20e,0xfc3be3af9073e1d7] := by decide +kernel
theorem a31 : Q 248 [0x26f0ef8,0xfb887a15a23ee3be,0x88178f7883a158f3,0x8f78ebaa38138f3a] := by decide +kernel
theorem a32 : Q 256 [0x1b6c36c8103a1270,0x94fc7fc81ca1d51c,0xdc7fc411f0808be] := by decide +kernel
theorem a33 : Q 264 [0x136234d,0x820703ee40e08fbc] := by decide +kernel
theorem a34 : Q 272 [0x1cf20f49b047,0x7c53c71e40a02084,0xd8a7a4109f8db830,0x11af13f80c52029b] := by decide +kernel
theorem a35 : Q 280 [0x48085,0xd369b20f49b21f4d,0xe2174da6c85d369b] := by decide +kernel
theorem a36 : Q 288 [0x188b,0xf117913823af885e,0x2160055d049b217] := by decide +kernel
theorem a37 : Q 296 [0x4de237046ea6] := by decide +kernel
theorem a38 : Q 304 [0x448e48,0xe0464b4509c8fd10,0x3f447e0486ac6a23,0x72371b0931ab1a6a] := by decide +kernel
theorem a39 : Q 312 [0x1449291,0x1448dd138704f512] := by decide +kernel
theorem a40 : Q 320 [0x79c,0x1492490207092430,0xff8192d96c2de36d,0xb6da2276d859c2d8,0x226db6c091ca5d4] := by decide +kernel
theorem a41 : Q 328 [0x19125f49b24f,0xdb69b4db6db49812,0x7825717f049e8a28,0xbbf90b82ba1f71ef] := by decide +kernel
theorem a42 : Q 336 [0x9bd2133e91042718,0xfc326c968933a24b,0xe0ce924901121a20,0x224928301124a36b,0x225f4a4280c392ba] := by decide +kernel
theorem a43 : R 344 5 (p [0x1a3ed86db6076cb,0x6c36c36000016c25]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (s a34)) (A (s a35) (A (s a36) (s a37)))) (A (A (s a38) (A (s a39) (s a40))) (A (s a41) (A (s a42) (s a43)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 349 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x24300bf2ec,0x3fb6d76db2d76d7,0x6db2db6c82068376,0x351a027d8d00f8d0,0xddb1a6fa0d34d492,0xb51aa296a4017468,0x3e28a1b14529baa,0x3400ea5a80000828,0x4001405604480224,0x1486aa000010200,0x8284010200a435,0x4000008100004142,0x8100521aa10480,0xc05500c082150280] := by decide +kernel
theorem a1 : Q 8 [0x36db6,0xdb017c05fb68bbdb,0x6db65b6daeda15b6,0xd905811b6db6cb5d,0xb6bb5db42b6db428,0x2008db6db602fec0,0x57023ed81076d2ed,0xa5db6db602fedb01,0x3c07fb1a6e07015c,0x9fb0c6d26ecb1b0,0x9b8dc69b8134db76,0xdeedb6376023edb6,0x1f8c037db6377a6,0xe34d003a5900bf20,0x46cb541860278017] := by decide +kernel
theorem a2 : Q 16 [0x408,0x208010200a435,0x4000008100004100,0x20401486a86db6db,0x2db6d76c36db2cb0,0x2103b25965aa086d,0xb6db4db6da5c36db,0x5d36d703a6000cf8,0x6c04036b86070046,0xdb6db6d96db6bb61,0xb6d965811b6db6cb,0x6db5db0db6cb2c08] := by decide +kernel
theorem a3 : Q 24 [0x1fc004134034d03f,0x808406c152091b2d,0x200241208d0000,0x1003ba1008f01dd3,0xc0de92412081a32,0x91003b8119a68068,0x1bc080034d356910] := by decide +kernel
theorem a4 : Q 32 [0x201201200d,0x8904000008100004,0x10020401486a8000,0x105080004080102,0xa4355010e20080,0x544020804124018,0x804900820810f021,0x50407f8904020438] := by decide +kernel
theorem a5 : Q 40 [0xd34,0xd00cf0639a81a29a,0x91a2a069a6a344a2,0x31188c460bf42358,0xf88c16e8471b4986,0xc38231576231188c,0x46963e231182fc15,0xe231188d760b7481,0x5e0d34d053827cd4,0x69a69a6c34534d4a,0x36124812e0108289,0x452200a882480008,0xf004400140200386] := by decide +kernel
theorem a6 : Q 48 [0x4623118,0x8d63e2307382fc46,0xb1f8235d9a0f700b,0x7411a9604100cf80,0x83bc140114d07f82,0xdd20412e80208281,0x12c9b39240603dc1,0xde0df92039e03148,0x81ce0df06b88c16e,0xdf40146a00d7406] := by decide +kernel
theorem a7 : Q 56 [0x251b0,0x90a01082894490c0,0x24a36100a2880a01,0x824300b66bbedb6,0xd36db4db24260b60,0xb1f010a800008100,0x4142008100521a,0xa000000ab013043d,0x64b00000050b0028,0x30c107c69a08087,0x841c2068a09a1034,0x5401068a69a11a25] := by decide +kernel
theorem a8 : Q 64 [0x2800000,0x5020a1000058d010,0x51c000f84fc26e81,0xa02097a4127811f3,0x4034d08b806a009a,0x82469a0070008100,0x8001a600000010,0x2000d800100201a6] := by decide +kernel
theorem a9 : Q 72 [0x350,0x34d0c7a110901b05,0x491a69b2d017f016,0x7002641ac861cd64,0x2ee167020360a923,0x65a6b218706857c4,0x6a48d9685fcd642,0xee0d0ab8501a6a48,0xd9684000b7841670,0x15f0ab80a7851c25,0xe047022f0549009e,0x5cd34d0a78000f] := by decide +kernel
theorem a10 : Q 80 [0x500414,0x20006be044802240,0x19e90d5400500000,0xa041420006bc000,0xc7c082a24093a2c7,0xc25f034f010434e2,0x2093afd847e40248,0x416680009388d48,0x8067c32e1378a490,0x33e104dd08197002] := by decide +kernel
theorem a11 : Q 88 [0x1244,0x39e0af000020a10,0x50158112008900,0x521aa80000002800,0x81001500035f490,0x71c15014e831e94,0x92071c13e000df88,0x2e21b70801401020,0x4481a90d540006f,0xc0000002c6a586a0,0x50051436e00400a0,0x81002240d350d54] := by decide +kernel
theorem a12 : Q 96 [0x1df4b1f420f80011,0x810381187fc3ee1e,0xf01e7019f0efa6c0,0xe7aa2307382fc28,0xe02f522103af1082,0x82808d04fd201d78,0x39e0df9209039f0,0x41414016e826e949,0x2067c110415065d2] := by decide +kernel
theorem a13 : Q 104 [0x85e0,0x4d811828048042a4,0x6c4823444e03f,0xe047045e21f9007f,0xc01188bc07dc08e0,0x89c43f200f781188,0x42e008e00f38118] := by decide +kernel
theorem a14 : Q 112 [0x8bc321bf90065964,0x30ecb2cb32366329,0x201201000d505482,0x36089e08283208de,0x802fea282378088,0x7c180c1710db8301,0x80c14360c1710633,0x23641642eecc0582,0xe3882082482946d,0x24840e9440d416f0,0xa0223701ff101404,0x1446167483ef0057,0xc46949046e207bc4,0x5010511855d482a] := by decide +kernel
theorem a15 : Q 120 [0x120025f0040520,0xa025c4600fe05741,0x482012f80047009e,0xa0000500200001,0x2c05005004142005,0x4142004481a6a1,0x4a80014010200093,0xd0151200484ae808,0xc22e8011d0000000,0xa20400127800011e,0x3f005000000a00,0x4001400120b01238,0x168025a10023f002,0x456a069a800dd4] := by decide +kernel
theorem a16 : Q 128 [0x5028127406436,0x20a9165f2227291,0x649032249024a8a2,0x481914429b22162a,0x60301000000a1a74,0x396fd8c928da40,0x151204ba18104140,0x2025f127a0011,0x1e005f005000a004,0x1218014000014,0x10028004142016] := by decide +kernel
theorem a17 : Q 136 [0x4de000000d7,0x8010828400041ff8,0x429099c201450108,0x286010005004142,0x500408011206a4,0x355000010ad00054,0x210003af1007660,0xa10a000000000400,0x73c20203df000054,0x2a84000d782a856,0x80039f10041de0a1,0xa0508105224a049,0x9020428a0050294] := by decide +kernel
theorem a18 : Q 144 [0x4d84da6e,0x4827792280c0ac04,0x11038d249220b0f0,0x2352080880189204,0x2480000105080028,0xac14224011200a4,0x21500140000000a0,0x4142000584320901,0x8200628814082945,0xa00a0040014056,0x448022401050d54] := by decide +kernel
theorem a19 : Q 152 [0x1010ba1047,0xa4102c3c011c0000,0xa2040058780047,0x8013f8403fe8411e,0x403ee8411e13f,0x87bc48230f389046,0x9241df810382c7c0] := by decide +kernel
theorem a20 : Q 160 [0x925209de28b2,0xf4903228a28dc8db,0x19d46bba05023c14,0x679020028a20284,0x96811a01a6ac3c03,0x50360a9048d9040a,0xf700470000000510,0x2002bdc0023c0200,0x45e808f004d13,0xf820100aa2270410,0x41520827f021f023] := by decide +kernel
theorem a21 : Q 168 [0x40800,0x20a1004080290d5,0x34034d57b8081b0,0x5482469ac8069aaf,0x7010412340000810,0x5604480224014,0x86a8251b0a011440,0x5008412180504fe0,0x190111bc04452369,0x24dc41211360a4a2,0x89099d02a2490c02] := by decide +kernel
theorem a22 : Q 176 [0x80a1c2d6,0xfde02874441fb82,0x44050e3f600000c0,0x180184140468c25,0x6edb6db4db6da5c,0x36db4db5c0e9a410,0x1820a0a504150281,0x4a49b6db6d16db6c,0x16db4db5c0a92e00,0x20ab5f0800280a,0xc089004480290d54] := by decide +kernel
theorem a23 : Q 184 [0x53e8a0,0xa43403453e024a36,0x828a2028482c0200,0x80a5c2823d2014,0xb880a020a23147a4,0xa44052e008c00280,0x20a1002802040089,0x3521aa868069a28,0xf01006c152091b2d] := by decide +kernel
theorem a24 : Q 192 [0x44800024a100,0x40a500a43582ca08,0x90182082c9128b58,0x972d20a251015048,0x2d04701200002042,0x8000560429204485,0xa435428000020a,0x10a0014056042920,0x448500a43542c000,0x20428000410b081,0x2140290d50a050e,0x8a58f85208287120,0x28082cfd8a7d4885] := by decide +kernel
theorem a25 : Q 200 [0x6d2edb6d81167ed,0xb6c2c79b6db6bb6d,0x90db5d90db6163a2,0x46c04d94a9648246,0x8aff6502157a8000,0x30006c30370c68c0,0x56e36db6d76c86da,0xedb21b01bdc00abc,0xdc00002486a00102,0x4481a90f55153a,0x800004480002486a,0x4080290954db6db,0x4b08a9f45b6da1c1,0x6db5d3687505496d] := by decide +kernel
theorem a26 : Q 208 [0x284c920b9f290104,0x1926db6db45b6db6,0xb16db6a16c0e0b6d,0xb6da2db6db58b6db,0x50b6f41c148202a0,0xb7e02884a6167804,0x14a642488607282d,0x740c2261678c0a51,0x41042a41216fa82,0xd78940b0b1e00001,0x48000c00a0000d08,0x2c056fb6db6c86db,0x6a301b0cb0d28008] := by decide +kernel
theorem a27 : Q 216 [0x1b6,0xdb5dbdc0edb6bb60,0x66f76c203b5077a0,0xc1c482300000001,0x76481550000000,0xc81bb1a0a069a681,0x838345fe0d36066a,0xcb6db6da2db6db58,0xb6db50b60705b6db,0xbbf6d28db6d8000,0x117ba4a04a482b82,0xe782ef05187b82df] := by decide +kernel
theorem a28 : Q 224 [0x1040001440698000,0xa40210000510015,0x342f402e823da502,0x2311c1188e08d63e,0x231a38c9c46b1f06,0x223066d26ce4906,0xae34f80c064808cf,0xe4d8d3410413468e,0x68cfc119b9a32f34,0xd469a68269a0ec23,0x4d81826826c0c13,0x41118c9c13463e31,0x734470358ffecd36,0x669a69b0334d37d,0xf461e0434034d187,0x808034d05034d18d] := by decide +kernel
theorem a29 : Q 232 [0x6fe963f8d43771b7,0x9a07ec1a01a68d9c,0x34020d36905034d,0x34db4d0000144000,0x1b0084000db21b0d,0x843300e208d75408,0x80014400d364,0x82982db04aac7c00,0x8540000054006840,0x17ef6000a02a0d,0x801400820cbf00d,0x2a1a9a35f086a8d] := by decide +kernel
theorem a30 : Q 240 [0x7ce808c7be3d,0x71e781e381d78dfd,0x3600edd5118d1c64,0xe3675860e8d3501e,0x38118efc76e6819f,0x8edc75e863e00000,0x15001a100000820,0x337d81a69a681d3c,0x469a31746ac6a340,0x39f0072e0d1c784,0xe1c006840034d4,0xd1979a35d51a2ff] := by decide +kernel
theorem a31 : Q 248 [0xa80420000aa0a,0xd00109e200b25c11,0xaea81000002041f2,0x7a00811e069a680,0x4107c040d20b8268,0x6835534d819a09a,0xe9a69a8d40802902,0x906840103c008101,0xd00a8345281b0334,0x7b4a347ee07be808,0xcd647fe6b23ef069,0xa3df068e7c006aa6,0x9b03356351ac8ffc,0xd407ae81a39700d3,0x6068d58d407ee6b2,0x3ef341a3cf068e3c,0x34d819ab1a6d26a] := by decide +kernel
theorem a32 : Q 256 [0x101e3a1008f00000,0xa80420000a8215a0,0x1dfc401d98235d5,0x200000000042f08,0x1db84003620357d,0x800005402a84001c,0x380a8215a001dbc4,0x11a78235d502a80,0x42f00d4000760,0x92437f81039054ac,0x7c20b55b5db6d76c,0xb6d76db4a86bb6c0,0x6f721aac00000002,0x6de1000d887ef6] := by decide +kernel
theorem a33 : Q 264 [0x21,0xf8080f7d00a2023d,0x80000080f5d00a20,0x23d887e3cf11411a,0x6c26d372421b8900,0x6406054405d0a02,0x3e71a41a00001480,0x100a800180698420,0xd34d4161e0d40d21,0x78341a6c0d1ab1a8,0x1a80410376] := by decide +kernel
theorem a34 : Q 272 [0x30006006069,0x11c1b84a0d0bbf04,0x4f1126e08cd341a4,0x4f06911cdc01a69b,0x334d34da5634d35,0x934d00857ba081a0,0xd069b0334135d356,0x46a0401486c0a41a,0x100af70020800684,0xd819a35d51a0520,0x820006d91ff840,0xb002a820cc8d91ae,0xa9904004d21f8040,0x2a8fdc1041591a43,0xf0cb2c8fbc32c804,0x21b65965991ac99] := by decide +kernel
theorem a35 : Q 280 [0x408ae16b0,0xfde00001618040e,0xec00000408ee46,0x7081023c0d34d008,0x23b8081a46f34034,0x1aa9a6c0cd04d74d,0x34d46a0401481483,0x42008ce00408be80,0x68a50360668f694,0x6915d1044f1fb888,0x87ecd35022b8fd8] := by decide +kernel
theorem a36 : Q 288 [0x1a68268,0x20939cd26f9a0ef4,0x134dc6820d34134d,0x3413576bb75785d9,0x35d76bb58bced62e,0x8ac5d1fd8c9c95e4,0x9758ba24d713b267,0xa27318f929d10410,0x498e0820826cec97,0xe4b7351668c5cd24,0xf9ae334d04d34125,0x79a4a73493e6a391,0x4d34db4d34d34d3,0x4d344609b0304d04,0xd81826822324b82c,0x476239a2381923c9,0xe09a69a6c0cd769,0x34d34de5e25a2891,0xfc61e8f269a68c47,0xf196041a31a68346] := by decide +kernel
theorem a37 : Q 296 [0x30006c30370c,0x68c056e36db6d76c,0x86daedb21b01bdc0,0x149cdc0935c19da2,0x7328f8d5f946427f,0xc909af2024b05128,0xb943c11a783c828c,0x25a288d1f9273a2b,0xb26bcef944e633f2,0x6fa3019d941d1398,0xcdf944104127f820,0x82082692c9ee4ef3,0x51668cbcd5839ae3] := by decide +kernel
theorem a38 : Q 304 [0x327,0x8f955fa68a24329f,0x820804aae0155030,0x1081040201050208,0x3b2ef12d14489e89,0x51ca6fb6db604403,0xc153c425c111c2ef,0xcd2979a69b8a8e0d,0xdb0042c69b033462,0x9f829b8904d269a4,0x4a7fa4a01470dac,0xda0069b8d29bec69,0x4bf1bb634d34d346] := by decide +kernel
theorem a39 : Q 312 [0x5b72d7,0x969f167cb2e57fc2,0x3c3151f2fbc9ce49,0x72af80066239a68c,0x59f03311cd3462cb,0x811963cb0e68049b,0xe57fc0aee48fdb6d,0xb0056fc3159f6243,0x8c01bb1a6957f2f7,0x30ddb1a69a69bcb] := by decide +kernel
theorem a40 : Q 320 [0xbce8961c12bc161c,0x179d1c4a734d34dc,0x5df477b01a69a6e3,0x4d24f834d34b9e0b,0x6e308d93592eb9ac,0x971d9c5b7db618dc,0x69b033403592eb9a,0x316bc6f76c083463,0x4d8183402e79ac97,0x1cd67169f6d8106e,0x34d819a302df8c23] := by decide +kernel
theorem a41 : Q 328 [0x6d8c5,0xf8d313ec089d8307,0x87bb81cf8719b93d,0xb18bf6c082583038,0x4581cb8719b93db1,0x89f6c0878382ff87,0xbf81c78719ad67db,0x6d89fe0960c2e0c3,0xe070e1c6b07c98c0,0x18030be030c061e,0x8189ee306b7e307e,0xdb181f62ffe5b6db,0x65b5c54fc86277e0,0x17df12d144bde36,0x747934d3462f78c0,0xe071a31a69a6804d] := by decide +kernel
theorem a42 : Q 336 [0xcbb57f,0xa28b1dfa3c963f13,0x5c968995c76e8e4c,0xb0f812cc9ebbf1d7,0xaeff265e7327e069,0x33c0c00180c06186,0xc3003141c61898e4,0xb31f991c74ee3c99,0x77cc7e692fd1db6d,0xb6db6c4b7d818dfd] := by decide +kernel
theorem a43 : Q 344 [0x667c6989f6,0xc69b8d379669a6a2,0x8b2c57647deca2cb,0x6bd92e388c19da39,0x3398f9d12df999f2,0xee768a23df4792db,0xe5d92d1447ae8f25,0xaf333e5de25a288f,0x3d16b3969f675792,0xccbe8915d1e4b3e6,0x5f0685fb58f9a065,0xd92d14478e8f2597] := by decide +kernel
theorem a44 : Q 352 [0x11764,0xb45120fa3c9a5f6d,0xb6d8104b069f08b0,0x4170e33560e69a6e,0x71a5f61bdc09bb0,0x231b81c69b033413,0x4d036db1a3d76096,0x11088207844cff05,0xfdb6db038104b068,0x708b04070e334cee,0x69a6e3719ff634ce,0xe32381371be9a6d3,0x8dc6e34d819a69a6,0x99bf1a62fd8dc69b,0xcb35145962bb23ff,0x6516726c975f199d,0x144e63f745b5e5cf] := by decide +kernel
theorem a45 : Q 360 [0x6,0x305803800004001,0x869845d92ec76323,0xbd8d7be6cfdb6db6,0x412c1b5c22c11bc,0x38cd5839a69b81c6,0xcfd86f71bb0231b8,0x1c69b0334134db40,0xdb6c6c75d8258b18,0xb182338b19ade0af,0xb6db038104b06bf0,0x8b045f0e334d5e69,0xa6e371adf634d5e3,0x238dc6fa69b4e371,0xb8d360669a69a6a7] := by decide +kernel
theorem a46 : Q 368 [0x92,0x2088f480a20abfd,0x863b0486e0a2090c,0xd34d1978f8d1b607,0x1a31a6c0c1a02ec9,0x68a2b0f4795e3800,0xcbeb000e0557c,0x3f7846c000603000,0x6c3032be000c51f1,0x86000180061f002a,0x7618195f018a2e32,0x20edb6d76d721b6b,0xb6bb2146d7018a1f,0x80373edb6c082583,0x6f84582178719b93] := by decide +kernel
theorem a47 : Q 376 [0x1bfc,0x14b1f81249041208,0x2081ab018d0a2152,0x35037f8118000016,0x6f70a011ec69a6a,0x6f740d377806835,0x534d81ac6ac6a0bb,0x25e2f16af7c5b37e,0xb7b6cbb04b18b18b,0xaf718badb59cccf,0x111da243f4486aff] := by decide +kernel
theorem a48 : Q 384 [0x350c7170308f2ec9,0x763b19bdec6bdf38,0x3edb6c0825838784,0x583778719a7b34d3,0x463838deed8118d1,0x8d36060d96810482,0xaa2c14001522594,0xc84596a20b86d760,0x36db6da2db6db58b,0x6db50b6070800000,0x1037f85ac0047b0] := by decide +kernel
theorem a49 : Q 392 [0x72,0x7580076982c5f08d,0x864792ce5e8a2b27,0x38f8a1ce5ea2c7e2,0x4b6db6db6db68745,0xb6d82d9764b393a2,0x6ff44f6717393834,0x258bac7c038f9c5e,0x623891038fa6238] := by decide +kernel
theorem a50 : Q 400 [0x1b6da5db45b,0x6db45b6da85b4c26,0xdb6d86d36da12d14,0x4e7e8f2087901cfe,0x232c0423fa4a440,0xe7e012d144e6e8f2,0x7f34d35039ba1b4,0x12635650d492491c,0xbd2801412c7c0492] := by decide +kernel
theorem a51 : Q 408 [0xd34d3c79e1cd4723,0x4d34d3493e69a6c3,0x4d4da6d369b3bba6,0xd88e76f4da4dc6c2,0xfbd88e4975dafbc4,0x617de9b4da6d36c4,0x73bfa6d367774d84,0xdc023119dbc02479,0xd9d37b6d803afec4,0x8718eaf86071d3d2,0x51242284b88c3a38,0x28ce6025e0001112,0x2980e8768860a281,0x1f22122104352412] := by decide +kernel
theorem a52 : Q 416 [0x21f7cd2679a8f,0x9e898e0567bf3ebb,0x8cf1ee30539f3c56,0x7c73dbb9fcf0edc7,0x4f9efcf6e692fcd,0x48edb6db6c4b71b4,0x3a1ebf23d3e44f3f,0x26257b0e2c89e9cf,0x2f21e7f63cba24a7] := by decide +kernel
theorem a53 : Q 424 [0x40ba03f648d2,0x7b9ad6f096db6db4,0xbb6d89de3201f6d0,0x85053ffc84e78813,0xff9fde26cf3e7f7c,0x89be2311a6479f9c,0x46235db0c56c3458,0x689e9ceeec34563e,0xbf3f3a26b815a27,0xef44f3e882dcfce2,0xb44fbe733cba20af] := by decide +kernel
theorem a54 : Q 432 [0x7e715a273427f28,0x83de4413c87e7920,0x2dbf051423a0fc1e,0x41441077c6dfa28f,0x27ff441ce233f38a,0xd1e4e67f7441bf05,0x68a0dce7ca20d741,0xbe48a0e084904e11,0x3ff12d02e82f71ac,0x1dc60cf4138ad03e,0x80f73fac1db8e0c7] := by decide +kernel
theorem a55 : Q 440 [0x12ec7,0x63437d8d7be28f34,0xd350437a1a0931ab,0x286a520433c042c0,0x26ce0eb20a4410ce,0x93684f47efc8a3e0,0x84904e2b613a17d0,0xafcb09c1fe82f423,0xa350ae7efd0a2e08,0x222db6c83fdb6970,0xdb62878db6da8505] := by decide +kernel
theorem a56 : Q 448 [0xd020cb04110ebb0,0x87f990443a4d9a69,0xa821fd6f46c0834d,0x74b9a6a34d412412,0x877480212817de5,0x5f40243b81181192,0xec763b1af7d0ce29,0x7d0edb43b69b6db6,0x9a5db638785b0044] := by decide +kernel
theorem a57 : Q 456 [0x92038,0xf821680311ce2ea2,0xa0a0832026c361d,0xbcaff114f1020828,0x9fda60114f168577,0x48ecea4884889f80,0xa0491903014d95dd,0x241234134ebe56f0,0x512e6830104d34d4,0x479b912f8acf31d5,0xe020c80886826826,0xa23ce9e567922901] := by decide +kernel
theorem a58 : Q 464 [0x8118e9b45fcc,0xefe11df004da473,0xa4da37d1ae8cf08c,0x738fa2fc26f009b3,0xff9ddcb2e8774148,0x8445bc881242d026,0xcb1e9489490488af,0x901442d01e7cb0e9,0x49122de028af47f7] := by decide +kernel
theorem a59 : Q 472 [0x49122e08467c042c,0x26cb4e8048f7813,0x69b052190deed903,0x463400120e91be93,0x7121e8ff90237d36,0x90f48d749b890747,0xfc8119e9b811ee9b] := by decide +kernel
theorem a60 : Q 480 [0x491247d1c90fc24c,0x196592ebb2cb2cac,0xdd90594124321bdd,0xb206a18d00089079,0x112245e023405cf,0x41448bc051fe0c06,0x3ec14180c94660c,0x437056566ec82c9,0x71d980b041055828,0x2092946d2491ce94,0x9563504816fc280a,0x45c237e021601365,0xb748246bc2d7a6d2] := by decide +kernel
theorem a61 : Q 488 [0x34d4128e127f92,0x6e6a4bd23e8a2bd1,0xe9d49123f203a023,0x179d20a4888457a3,0xcbc90249e4051520,0x278f2efa52452445,0x24e89e1d23e88334] := by decide +kernel
theorem a62 : Q 496 [0x263c,0x24bba06b29973594,0xc383454bb8d8498d,0x591a8d6532e684b7,0x8da4c6ac6a4c79ac,0xa61cd09671b4931a,0xb1a6a497f412ee96,0xf4b384afa51d27e1,0x378498bdeb24da36,0x2095f09574a79a84] := by decide +kernel
theorem a63 : Q 504 [0x28d145a,0x55d1e427e012d14e,0x3a53d13d84dc12d3,0x7e8a51d172b8a7d3,0x7e6a4826dc26bc96,0x8a299f4594e1174d,0x3a299f8bef34d352,0x69c1a69a8267cd40,0x136090d34d34d352] := by decide +kernel
theorem a64 : Q 512 [0x4605,0x689ece697f442de9,0xd702b4514bba3c85,0x9c96c27613a5bd84,0xf07f0afa75c968a2,0x9674574e15704b4e,0x7aefd34ebbf58385,0x3cd4e7e35086a492,0x854b2190500ca24,0x812d1452be8f2147] := by decide +kernel
theorem a65 : Q 520 [0x4f7e58d494d,0xb6db6db6d0ed84db,0x6053ce0a53e44a7e,0x413cf01a69b0277f,0x41a280d371ab286c,0x401a123584ec2765,0x8aeca65d9613b27b,0x6430e13ae8a2734c,0x7a2c070bfa75c080,0xd34250d451658aec,0xa61d9459603b2177] := by decide +kernel
theorem a66 : Q 528 [0x2,0xe041d80394b900e,0x5f780e87200820a0,0x6240920ccb1f4df9,0xc9d41e082a02082a,0xf06a09b758f8089,0x6a075dfaefd64e91,0xf0cfc503a92204b4,0xffaefd3cebbf3d86,0x5d3ff91a908012d3,0xde9f74efb8cf618f] := by decide +kernel
theorem a67 : Q 536 [0x413e44b4a2f4,0xa374e3583ac9d06b,0xd249042a4a2fd90c,0x821503e06510a922,0x524092a289206448,0x59502f2230bc4282,0xa032139139249687,0x2d0ec904901e126b,0x7e513ed0faa1fdb4,0xdb6db444edb183c2,0xd80226ca27db6db6,0xc6071b6d850b430a,0x87f6db4d0edb6d34,0xbb6c5ff0b6008800,0x180c250161860a17] := by decide +kernel
theorem a68 : Q 544 [0xf9e,0x4b51fa91dc6b2749,0x3871e28fe1f1e220,0x820a80cc7bf89ef3,0x1fc05020a20ed8f6,0xe882083a0d01c0ca,0x804f5fa18dd4c0a,0x40e8520400303179,0xb9289d315d38d38d,0x93da0df814010200,0x4481a6a062780950,0xf92f0f737b9bf160,0x3921b74920495142,0x524a3705444c2554,0x17c88c3f10281064] := by decide +kernel
theorem a69 : Q 552 [0x23457ae8b47,0x945b875c1c81527e,0x40920820fdf938e6,0x570464303f392d15,0x27a2b27457873c10,0x4140a0499a27fcc9,0xf102083b647df5b6,0xda5db45b4bb6d2c5,0x56db6a16c0e136cb,0x2db6db2432c83709,0x4140a91c1041f5,0xe27dcc8e0820a041] := by decide +kernel
theorem a70 : Q 560 [0x295d14,0x4e68b01d20e22790,0x295c08d1458ae8b0,0x1d1fe21f02325a28,0xa3ca3dc42e9b5aba,0x2b2739a28e7103a9,0x5c08d6ae8a28f28d,0xf0ff81192d1451e5,0x1ae1f752b811825a,0x28a2f3f46787bc08,0xc12d14514518e1e7] := by decide +kernel
theorem a71 : Q 568 [0x1a01aa671050,0xa5f34d34534d3503,0x4d34d337c9108868,0x21a9291291088414,0x351aa20a5712202,0x275cccf0028828a2,0x882c070522e088dc,0x80099279ba51a63,0x3ae41633a633c884,0x8b0da086a4825221,0x1082806a3520008d,0x1458ae89ed21e22f] := by decide +kernel
theorem a72 : Q 576 [0x164a9,0x7502748b4e38a774,0x2470000b225a547a,0x54fa71c537a11fa4,0xa97c920ad4951fb2,0xca20ad08456a5a1d,0xb6876d343b6d0ed3,0x43b6c6870b605584,0x49340a7fda4b1024,0x8ca2a1d024a4db29,0xccfebb533ec94991,0xa7fcb24da97f697,0x6db6d2edb6c36976,0xdb696e9b29df6b76,0xdb4b76537edb696c,0x3b6d1d5b19dcd366] := by decide +kernel
theorem a73 : Q 584 [0x41192d1451e556,0xe25fd0edb43b69a1,0xdb6da6876d8d3e16,0xc0184493055bed01,0x19609378d2eb6414,0x9a055be49bda5db6,0xd2edb6c36db49464,0xa3682553a4935e68,0xf5097118aaf4518a,0x8782570000aa711a,0xc8969148a454feca,0x7424f592410a913b,0x2d96434410a10192] := by decide +kernel
theorem a74 : Q 592 [0xa05,0x24833020c34d054,0x410419192f2444c,0xda4522408325b244,0x920542544903212a,0x236454c54c254061,0x24a49024a84a8920,0x64254429b22a62a4,0x1173a80c249db6db,0x43a6db6d0e9b6dbd,0x8b438292ca000028,0x3c000118611b1228,0x228b080a04249042,0xacb2406c86082192] := by decide +kernel
theorem a75 : Q 600 [0x212afc0,0x31050dce10c04db6,0xda5c6ec4eda6cacf,0xd80d0edb43b69b6d,0xb69a5db636f85b00,0x44c96596c90c949f,0xb24109e104924124,0xa374948438c949fb,0x24238411052db4bb,0x4bb68b4bb6962b1d,0x641fedb50b655fe1,0x36db6c36d86c01db,0x6d2ed2e8b697694a,0xdb6d42c2efc0e109] := by decide +kernel
theorem a76 : Q 608 [0x1922a03,0xe95be9187b426f49,0x20854925091b6190,0xbf80ca215251240a,0x845118a38ad7051,0x9cc133e4adf492c9,0x28dd251024ec9042,0xbc0903b2b5f6db6c,0xedb60765b61b607,0x6db61b6db61b600e,0x976db444ed2edb4b,0x155b6da85b004400,0x6010c25182c30c25] := by decide +kernel
theorem a77 : Q 616 [0x52bc44768a2435e,0xb89fc464b4514795,0xe3ac3c0023c89691,0x48a4578f0674b0f9,0x14d8924051057ae,0xbb1d8288243044ef,0x220bc749b34464b4,0x514795e3ac3f6db4,0xbb68b6974bb6963a,0xb6db50b607089241,0xa90db21a6032892] := by decide +kernel
theorem a78 : Q 624 [0x978,0xbc5d6f16cdf57b92,0xf178bade2d74eaf7,0x34d3505e39a84121,0xab286a40968a2bc7,0x479587c9a05e3e49,0xb364c885e3e49b57,0x388c978bc5e2d9bf,0x5b57b80047912d62,0xd62d62eb6f3f4af7] := by decide +kernel
theorem a79 : R 632 2 (p [0x6d,0xb695f1fb68b6976d,0xa58aadb6d42d81c2,0x40648082de705f1e,0x6ad7c1e415182b5f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (s a36)) (A (s a37) (A (s a38) (s a39))))))) (A (A (A (A (A (s a40) (s a41)) (A (s a42) (A (s a43) (s a44)))) (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49))))) (A (A (A (s a50) (s a51)) (A (s a52) (A (s a53) (s a54)))) (A (A (s a55) (s a56)) (A (s a57) (A (s a58) (s a59)))))) (A (A (A (A (s a60) (s a61)) (A (s a62) (A (s a63) (s a64)))) (A (A (s a65) (s a66)) (A (s a67) (A (s a68) (s a69))))) (A (A (A (s a70) (s a71)) (A (s a72) (A (s a73) (s a74)))) (A (A (s a75) (s a76)) (A (s a77) (A (s a78) (s a79))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 634 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0xa80000a8,0x1418805400a2a842,0x540a08402a2936,0x212a241c51215040,0x14500b8140000810,0x28a00f028169298,0x1400105080204014,0x86a85022b2092001,0xc0901c401602a880,0xc055101060410a81,0x400015000540a0c4,0x2a000a815440004,0x2a84a1502b310941,0xc42a890a8200000a,0x502240002814049,0x281408103521ac,0x165145145a45c452,0x4514555524524554,0x5c452450982ed15f,0x788a000050281120,0x140a02480140a0,0x4081a90d60a36db6,0xdb4bb58b6db6d2ed,0x42db6d2ed66d2c35,0x3dac971dbdd76a6a] := by decide +kernel
theorem a1 : Q 8 [0x36b081df6b,0xb6db6ca1da1d40df,0xb5deed77ba1da9de,0xeda150d3b6c82008,0xdb430ba5ed70cf6d,0xb33b43b5c067db6c,0x5f1b0cf6ac8cc0a,0xe04fdae19edeface,0x19b39964269205a4,0x995016a0ab540474,0x93203f8a0ab50580,0xdd28cad467016a0a,0xb5668fea0ac80bf1,0x13a49246a80b501,0x6b5492b4d064aa0a,0xa14a33016a0ab55a,0x82cd41b3426bddb6,0xdaed76d90db6bb5d,0xb6036bb5db6596a0,0xb340000d46a01a0a,0xd8006a2100d0500,0x1b1a809909a03d1a,0xa0d8342633028140,0x828400a2807c0,0xa1502cc40a890280,0x280acc4224010200,0xa435502a02a00062,0xa8420001502a8800,0x1502821014814d88,0x4a0e20e2890a8308] := by decide +kernel
theorem a2 : Q 16 [0x12486,0xc07180e305064868,0x20ab01260a0cb416,0x41c6024c14186cb4,0xd09ca4d19c05820e,0x2a824838ab53daeb,0xb6d76c814fb6daed,0xa11b6bb5daed77ba,0x102e876d96581081,0x4e934d246a5a82d2,0x48d062860ab54a33,0x16a0ab580b5016b,0x53506cd099beedb6,0xbb5daedb2db5d76b,0xb603f8db5db019d0,0x11f6d76ba5dec209,0xf02804bacc31b5db,0x6db5daecb6d76d75,0xdbd1bddb6bb5d965,0xb7bbd0280d9a36ba,0x823f6bb6db5db2db,0x5d410fb55a82df7b,0x5db6baec36d76cb2,0xb70236bb5d0edb6d,0xe076d76bbdda820,0xbd0e03fedeed0ca3,0x43b6c05f01fe0703,0x417040000022428d,0x4000050d20010214,0x6b250851a9a9523d] := by decide +kernel
theorem a3 : Q 24 [0x1249049441,0x39d037e20854a03,0x128484ab0c6500a0,0x50a8002a01080140,0xa290aa240aad0280,0x7380a84155480019,0xe1007660a1aa0cb2,0xcc40c06fc4c835c1,0x67a40c659a3fc66,0x604188184b2c831e,0x490d041560a0e301,0x9202082ac14180c0,0x5907182830186d20,0xb29c059a130dc360,0x2c12415410d82050,0x140a0408014002,0xa02a1a8a05028102,0x1514a2502d12351,0x5f66a435400a282f,0xc0a0000408500514,0x16e0582e25302800,0x208500408500a435,0x428028000020428d,0x40a0014042900081,0xa3580d4851ea160,0x2f6bb5db6daed96d,0xaea0afdaed757ded,0x76beed502f6bb6d7,0x5db0db5db2cadc08] := by decide +kernel
theorem a4 : Q 32 [0x248,0x4904fc2161b1449,0x90410000005028,0x11200002a42a0050,0x2810201514a2502d,0x12053521ac005142,0x6e05000020a10028,0xa12f02a240a00102,0x408034a4215102,0x800828d06d210a0,0x9a1346a093834500,0x9a0841c200820a41,0x1f4824822e920584,0x2a3416a2490a0152,0x20120408948a2516,0x8a28a425405c4a1b,0x22481690a8565405,0xa89043d2150b020f,0x1451905c42c51564,0x1ef3140b84a15905,0xa6506e44b3019ac8,0xcb28d07f80cb20f,0x7085659077a6532c,0x82c1a69a824c9a13] := by decide +kernel
theorem a5 : Q 40 [0x32c9a69acc0cf8,0x65d90c79a187642f,0xe0c671650319c590,0x6b2c82d965964134,0x9059c59341641c44,0x66b3233593593599,0x19ac9a230bb9ac88,0xc2dec859c2bec88e,0x4742f35965964591,0xb2cb2c82c16cd1fd,0x9a3fb2ce32329b2c,0xb2cd17c5145418b4,0x8b88a48a28aaaa48,0x55c9169171298a48,0xa1309db4c4c95659,0x6597d96197196597,0xd86195586119c32e,0x32fafb95f61305e3,0xa410a140a7800c4,0x8214216031448208,0x280280298a9400,0x281404900281408,0x10148a6628168902,0x9a90d60414f49a69,0x214d062492160314,0x4816a331450946da,0x69a8372248049001,0x2789043c03fe4085,0x8580c0828f12080] := by decide +kernel
theorem a6 : Q 48 [0x5028140a00,0x102005028542a890,0x2a240a05028542a8,0x902a240a040a500a,0x4354051451691711,0x4914515554914915,0x5171149a98a1305d,0xa2bec956490d80e3,0x1260a0c90104180,0x930506030182838c,0x1418684e024c059b,0x16083082482a88c,0x46088c08c11188c3,0x7e808c5a1788c461,0x9f0bba0231685e68,0x8c1c4d051a4a11c6,0xcd05061b0d2ec4b2,0x4d9c1188c180ece0,0x30462306520d87e0,0x8c37e2306069c126,0x6cc181970b7c0447,0xb3a17c041041a0b8,0x20c0c10410086dc3,0x5e09a01a4d04d808,0x69c1900229a18f48,0x10ab820104140884,0xa05028140020400,0xa051485662054481,0x40a050a8565a0544,0x8140890041435405,0x1451691711491451,0x6957114916917105,0x92284c2768afb255] := by decide +kernel
theorem a7 : Q 56 [0x2814002,0x400140103a42a24,0x140a150aa2507dd,0x1205005848448052,0x1aa0000042e00020,0xf005020400103800,0x4015080034c946c2,0x41ff0920fb802a42,0x8042090a14520210,0x4860124894902a28,0x85483cf14756b10a,0x4a5207be2d658852,0x43bf42f910b1075e,0x284a49248244a054,0x85509085483ce92,0x861a85e1041cf40,0xa05000a00810028,0xa1df028540b3102a,0x240a05140080aa10,0x4081a90d500006c,0xa40a0321001d700,0x502801cf410ad381,0x40a150c80da10b21,0xc702a240cc57db2c,0x82d02c0cd0000002,0xa0506200001502a8,0x2a000540a0aa1014,0x814d884a890a8308] := by decide +kernel
theorem a8 : Q 64 [0x140a,0x502814010508014,0x517b8142a047f310,0x2a240a05140a1502,0xef84815120502240,0x30e90d5492631980,0xe301c60a0c82e780,0x8b7c180c06424906,0x3215f8092c89fd98,0xb04104907114514,0x5ae28b3c5c458e29,0x228a2bf15515be22,0x922aa0bc41648a17,0xf05835c501b93882,0x83103010455e0c4,0x933240ca17c113c,0x454e08310309041,0x14fb3232cb268a5e,0xa3d9143b227f901,0x5320e3198cb20b6,0x4125907165913b9a,0xc89bcd645345644c,0xe6b225f359344ae2,0x4f3591448e23f644,0x6ec88bc44e6b20b6,0x456716596436cb2c,0x887f129b20b6416c,0x8ac82c16cb2c80bf,0x1013b2c800001502,0x8312a00002a05510,0x2a05042540a40a,0x6c4250710a82a814,0x51455442e487fc91,0x45152629ac524549,0x8a8335a0cc629263,0x1406d3698b477255] := by decide +kernel
theorem a9 : Q 72 [0x249240,0xc8924a484a14929c,0x490322364255310a,0xa84a564922120cb,0xd082820c10180b20,0xa839f409220a0c11,0xa12ba4248397838f,0x808e1e0305060233,0x71938301828c1c11,0x57c046fe0c8dd53c,0x1828c3c5ee0c0cf8,0x5de02297127837e0,0x11c104124104180a,0x9a0a00aa0c0194,0xcb20c409320ddc19,0x1684836f1b38d7c,0x6ae80d3e63068e0e,0x31024814788fc67f,0x66e32f1939a08c5,0xd017f8bbc011865c,0x2de846e03f42418f,0xc9209061f1980c90,0x62f01820a0a018f4,0x22f4a249240c84a1,0x62492922481511b2,0x12a9885054252b24,0x924120c3e0228f06,0x324183c045fe0c8,0x920c482ce850e94] := by decide +kernel
theorem a10 : Q 80 [0x150000a,0x8028028810015001,0x5c0007ee3d70800,0x478017c0140040f,0x407005005002,0x140012107de10,0x1692631980e3050,0x71828320ffe023f7,0x5583ef04982e23e,0x7063301c60a1b071,0x82e253063323641d,0xec84d907bb2c815c,0x1241541241545145,0x298a1b1711491451,0xef8aa8f5c91e78f1,0xc914362e2294c916,0x4621f0586c09e4ab,0x24808ebd0836f420,0xa0c8397809a0c409,0x220a0c004684ee90,0x9191dfc071018e9e,0x305c419072f011b,0x3830182e22d70603,0x18286c182e25306,0x332380b226f6602c,0x104124165663bf8c,0xb280e3c6be0c4191,0x6783006532c899d9,0x65966471024b3076,0xe0b3016841d7c989,0xac74f1980c171064,0x1c3c046ae0c060b8,0x8b1c180c060a1b06,0x3323641644becc05,0x820e3894c1041241] := by decide +kernel
theorem a11 : Q 88 [0x4921b01c,0x6024c14192020830,0x504982830180c071,0x82830d09c04980b3,0x602c106104905502,0x8140a00020400a05,0xa8551205448140a,0x2a1015002040148,0x6a801480000a8000,0x540150000028480c,0x9215610a492150a6,0xa80b51248542c062,0x16240b42c6417016,0xa236940b84a14d05,0xa3506e4d75d75d75,0xf7505ebaebaeb2c2,0x2c3aeb28cc17afba,0xbec17a84c3628a28,0xaaaa4903c9145169,0x14d62922a4c5358a,0x48a0301db4d2c954,0x28140020400140,0x550448028142a154,0x4815120502040148,0x4280005028140102,0xa280417411220,0xa3ff1ef84480a848,0x83e808c1fe8019d0] := by decide +kernel
theorem a12 : Q 96 [0x2,0x249b6fa492049514,0x4892485e928a1481,0x914429b22a62a603,0x904520002814520,0xd0802138028542a1,0xa50840a05005153,0x840dc4d05ab47a2b,0xecdb3f9a851ea00a,0x4083014812603002,0x9031436026c50182,0xc921b01560a0e301,0x9202082ac1412603,0x180e305060a0c36,0x980b34270d80b049,0x550550401401489,0x88435028140a050a,0x8151205448140010,0x508020401486a801,0x40a0000408502902,0xcc40a00082161020,0x4280521aa1400050,0x28140a04080140a0,0x5028082840540b31,0x2a240a1502cc40a,0x8902b290d5014514,0x5a45c45245145555,0x245268de2aa2e229,0x2284c1768a0af255] := by decide +kernel
theorem a13 : Q 104 [0xa050281408284,0xa05140a05148de,0x117e04480a8160c,0x3d0a8902854125e6,0x283ee890286dd21a,0xa828a28b48a48f24,0x38a48a28a2bf5552,0x2b911c52485e2aa4,0x7f18791dc91435e1,0x17b4503792007000,0xa00a00828400a291,0xbc002c1710890051,0x4008011206a42950,0xaaa4670005402a,0x8402a294c00282ad,0xa15a02a45f22b80a,0xd2100062f100434e,0xa10a064227c8a08,0x24223a3602a440c9,0x1440a80a51449204,0x87ea288525129288,0x98b586214929a40a,0x8a236442c54c5010,0x4121f82810602812,0x6204998188190d50,0x136020838c40c241,0x4aa44a25240a8a24,0x890455ea3aa21494,0xa421bc52c310a494,0xe85f22162213c501] := by decide +kernel
theorem a14 : Q 112 [0x281,0x4520d050000a150a,0x840d280140a03210,0x3713416ad029a133,0x50f4d000000540a0,0xc4a80000a81544a8,0x2a05042540a40a,0x6c4250710a82a802,0x8140a0514816129c,0xa89028140a05028,0xa42b3102a240a000,0xac089004480290d5,0x28a49f028a40a8,0x9028000105080028,0xac1494480224014,0x842a0a28a2d2a929,0xc5245145a5523391,0x3c526dbe2d228c7e,0x3648b0308fda281d,0xc9564253c9049091,0xf0d80c80c0600628,0x81408294500a0502,0x8028010028a48700,0xa89000a02b05089,0x448020a10a8051,0x493e05000020a101,0x4815120500501582,0x9289004480290854] := by decide +kernel
theorem a15 : Q 120 [0x901040,0x224008a6c2678208,0x554015468e80208,0x20ecc02909243603,0x507182832434106,0xb6824c171298301,0x80e301260a0c34d0,0x99a133693602c124,0x104905556a495a8d,0x514250a898e928ad,0x89584a55219fa8a1,0x28536c3e6c42cb55,0x31424dc400000000,0x2c08013f7010400c,0xdd00a2023c0013df,0x4e7009be09ae100,0x27ee2933c2263800,0x82e32f193841e701,0x50897e4b740461bf,0x93a007f40000000,0xa00a02a095e1000,0x5102004fdc0023c9,0x2490322492905892,0x54250b11b212a98,0x85054252a9248240,0xc892401401509010] := by decide +kernel
theorem a16 : Q 128 [0x1400a804a1e100,0x10ad009ce02aa84,0x154001b78401d982,0x8428002800005172,0x8380050050058100,0x27380001b3a010,0x4047801401405400,0xa8052728f8400000,0x5102004f7c0023,0xc00a1500a2e01080,0x856804df015542,0xaa000d7c200ecc1,0x421420213808250f,0x2838201901105041,0xc402a9b09ae08201,0x5500551aba008208,0x3b300a400000000b,0x200004ff000034f,0x4020808f0000a050,0x28102000a0502808,0x2000b310890150aa,0x240a8902b290d500,0x150000013dc9de10,0x5810027ee0011e] := by decide +kernel
theorem a17 : Q 136 [0x5028015008400a1,0x5002a10400a05071,0x2ab40a150c8401c,0x414215413e8251b0,0x9240244bf5101426,0xc20948dc854f52d8,0x804928d951ca7e85,0x48150a6ea242a152,0xb6425bcb5421ba44,0x77145ee850426858,0x4a16220fc1cfd53d,0x40f7a05051c14097,0x92d000a05000810a,0xa294c0a0008216,0x1005143be0514816,0x620502042ca01486,0xa85124c63301c602,0x4c141927ef012578,0x305c41260b891bc1,0x80c060a0e3050633,0x238092c94bd980b0,0x4104905549242a14,0xd5016a2490a8580d,0xb0951205a1628858,0x8da502e128534268,0xd41b935d75d75d7d,0xd417aebaebacb08b,0xebacba82f5f757d,0x82f50986c0140a00,0x1604c2240140a050,0x28a42b3102a240a0,0x82004080290d50] := by decide +kernel
theorem a18 : Q 144 [0xa28a2d22,0xe229228a2aaa9229,0x22aa2e2292284c17,0x68afb255145145a4,0x5c45245145555245,0x245545c452450982,0xed15f64ab2486c07,0x182838c141920208,0x24c141260a0c0603,0x8c141c60a0c34270,0x16684e02cd80b049,0x55049055145145a,0x45c4524514555524,0x5245545c45245098,0x2ed15f64aa000281,0xaae10005009ce82,0x24002c1cb84480a8,0x55128abe890288d2,0x1aa00000000137c0,0x2a0001471e800a8,0xa802a0505846961,0xac9242abc12426b8,0x4019011c3a105041,0x4150a6e812548d8,0x3108c24800000002,0x7f8002000b02000d,0xfd00aa2a7a023c3d] := by decide +kernel
theorem a19 : Q 152 [0xa051483,0x4140002854040a00,0x50280c840dc4d05a,0xb40a6da6a1e9a000,0xa814189500001,0x502a880015028210,0x148a53029b109415,0x71298541561000a0,0x5028004a23840001,0x5405448028142a15,0x4481512050204014,0x86a80a28a2d22e25,0x3a238a48a28aaab8,0x8a48aa8b88a48a13,0x5da2bec9c40a050,0x28000810028142a0,0x5448151205000414,0x2008100521aa1248,0x6c05582838c06480,0x820ab0506030180e,0x30506030da602cd0,0x9c3602c124154154,0x1028140a05000810,0x28142a154481512,0x5028142a1544815,0x1205020401486a80,0xa28a2d22e229228a,0x2aaa922922aa2e22,0x92284c1768afb255] := by decide +kernel
theorem a20 : Q 160 [0x1a,0xebaebaebeea0bd75,0xd75d7d845875d651,0x982f5f5f7abec17a,0x84c3600a05028004,0x80002a82240140a,0x150aa240a8902810,0x200a43542490d80c,0x141c60a0c9010418,0x2824c14180c07180,0x9305061a682cd099,0xb49b016092082482,0xac921b0406021082,0x8320208220a81244,0x1419104084909010,0x4a1e0c1418284c12,0x1fc855780820c168,0x8e0c1494e5670603,0x11d7c06030d814f,0x34d36029c1241041,0x931855780941c182,0x830180c35826b018,0xe9e030535820380c,0x60a6b060a6b4183,0x1671a6b3a13acd67,0x1a60920820c84a79,0x204e0921a08220a0,0xc808220248312408,0x490028a567028145,0x102005028a42b,0x3102a240a00a02b0,0x9089004480290d50] := by decide +kernel
theorem a21 : Q 168 [0x95,0xbf921b0182838c14,0x1920208305049828,0x30180e301260a0c3,0x604cd099b49b0160,0x92082482a8140a05,0x102005028540a,0x8902a240a0500202,0xa004080290d50005,0x281400204001405,0x50448028142a1544,0x8151205020401486,0xa8493135c66038c1,0x41c60a0c93df8094,0x9c1260a093050603,0x1c60a0e30506332,0x380b6426c95dd980,0xb049055049055145,0x14a68314362e2292,0x28b3df15528f9229,0x22aa2e22922c8cad,0xe0b15f64aa006c00,0xa2e020800930054,0x9acc77e134c002d2,0xb4a0d04166b34d,0x310b59d09d66842d,0x28140a00020400,0xa051485662054481,0x40a02a1015002040,0x1486a82492150a68,0x3016a2490a8580c5,0x1205a1628a236940,0xb84a14d05a3506e4] := by decide +kernel
theorem a22 : Q 176 [0x2814520d0,0x50000a1501028420,0x50280c840dc4d05a,0xb47a29a13350f552,0xc79a3d000000890a,0x35000140490a3515,0xf600102146a2bee0,0xa05428d45352147a,0xa963c00000a81418,0x80000540aa200054,0xa084052294c0a6c,0x4250558400000a81,0x410800020aaf4001,0x50282100a8a4d884,0xa890aa240a824924,0xc84a16249292128,0x524a710a902a1285,0x24a711b212a98850,0x614aa55502814000,0x2a01080142a05028,0x388155a05002a104,0x34200ba0a10a00,0x514ace05000020b4,0x47080140a0514b0e,0x514815120500056,0xa1120089005210a,0x8050280001021401,0x45298140a295fc0a,0x2902cc40a0008216,0x100408500a435428] := by decide +kernel
theorem a23 : Q 184 [0x284c,0x90485974a0290b01,0x80c105052820a0a0,0x5292249240c84a16,0x2492922152054250,0xa494e2364255310a,0xa4aaa05028140a0,0x102005028a42a89,0x2a240a05028542a,0x8902a240a0408029,0xd5049248190942c,0x49252442a40a84a1,0x4929c46c84aa6214,0x1852a95545145169,0x1711491451695491,0x4915517114914260,0xbb457d92aa49240c,0x84a1624929212852,0x4a710a902a236425,0x5310a0a4aaa92490,0x3212858924a484a1,0x4929c42a40a88d90,0x954c42830a552aa8,0xa28a2d22e229228a,0x2aaa922922aa2e22,0x92284c1768afb255] := by decide +kernel
theorem a24 : Q 192 [0xa0502040000541,0x12350281408100a8,0xa51205448d453521,0xea00502854001500,0x84a8028141c40a95,0xb416fc0082a95001,0x6bc2a4b806b5e0a1,0xa5433232ca0c9a5,0xb785af4192d3a26c,0x8032cb20e3102486,0x436cb2cb36274cb2,0xc838b2cb2836c8f6,0x490d80c141c60a0c,0x90104182824c1712,0x9832d06038c04982,0xe253061a682cd099,0xb49a684c1241c412,0x41c55000000810a3,0x5000a05010000810,0xa35810a3514d4851,0xeaa59f428f76bb5d,0xaedb6bb65b6bb5da,0xebbdd081743b5db5,0xdb0d0ed76cb2c43e,0x44b2cb2fb2c3539,0x7196597d86195586,0x119c32e32fb137d8,0x4fdc68af2a49240c,0x8924a484a14929c4,0x2a40a84a14929c46,0xc84aa62141852555] := by decide +kernel
theorem a25 : Q 200 [0x280280,0x2881001500179c00,0x175c040011e9263,0x1980e301260a0c85,0xdf80975c1809305c,0x4b9e0c0603050d83,0x8c17129831991c04,0x964b8ecc05824820,0x920aa92012482142,0x14d0625100924124,0x2840249248190942,0xc492524250b10a90,0x2a128588d90954c4,0x2c241c414aa14502,0x8140a00020400a05,0x148551205448140a,0x2a1015014081005,0x21aa12486c055828,0x38c06480820ab050,0x6030180e30506030,0xda602cdc61b01609,0x305041275d75d75d,0x7dd417aebaebafb0,0x8b0ebaca3305ea0b,0xd4261b0000060000,0x5bf0123800282db8,0x5497c00a02a02042,0xa708600a9ce30946] := by decide +kernel
theorem a26 : Q 208 [0x20c4096bd18,0x60f542f410491292,0x4950942c250a894,0x902a128584a15206,0x4250b0942b32128b,0x4f1c6850714ac241,0xc64922124c6325af,0x6204910580c8607,0x88416402539d17dd,0x48850ca4cb2c9ac9,0xa5ff4992fba26c40,0xa659659641263309,0x6506d980b650b232,0xe2cb2c838b2cb2c,0xa49240a84a162492,0x8a7a8548152146c8,0x4aa6216120e31214,0x5028140a00020400,0xa050a85512054481,0x40a0040540502040,0x1486a80005028004,0x800280aa0890050,0x28542a8902a240a0,0x4080290d50000140,0xa008100051402f3a,0x89000b0bbe10a48,0x917bd0144690d50] := by decide +kernel
theorem a27 : Q 216 [0x140a00810a,0x14500b7e821490,0x586070852692e00,0x48c5e8502d39d21a,0xa140145313800002,0xa10a00a294c0145,0x30f8010a05005015,0x82e210a481121402,0x90850b36db6deed8,0x1db6dbdc303b6d86,0x8419b7a3037430c2,0x49298140a0500010,0x2140140a290aa240,0xa85240a004054281,0x40810a01486a8509,0x24902a128584a152,0x4a284a14930bc27d,0xa37a152054250b09,0x429b212a996a1612,0x9584a55249205425,0xb1249453d42a40a,0x84a162364255310b,0x94ac48514002800,0x810a00a294c0010,0x42c20514c2e00805,0x204280521aa1402,0xa06030c1e810602,0x60704d4644812418,0xca1797fc12dba30,0x1041041052a0c241] := by decide +kernel
theorem a28 : Q 224 [0x2814520d08,0x50a8542084205,0x280c840dc40aad1,0x8a684cd43d54b3e,0x800000150282a840,0x2a050550bd000,0x540a0c4052053621,0xea240a81540a0500,0x20428028a1df02,0x8a40b31028002085,0x840810a01486a850,0x924902a12a12924a,0x284fa902a12a128d,0x914512b121450050,0x86370850000aa0,0x85240a0040542814,0x810a01486a85120,0x4e4863782490d041,0x105409220b01820a,0x84164884408510b1,0xa12492064250b12,0x49482e3094292538,0x92054250b11b25aa,0x98850615094aa252,0x4902a284a1512928,0x8942c2902a284a14,0xd910b0954c509071] := by decide +kernel
theorem a29 : Q 232 [0x924,0x3603050718283240,0x41060a0930506030,0x1c6024c14186c059,0xa133693602c12410,0x4905592afea45125,0x1914317c0515112,0x8d521290b21290b2,0x28a17be6cc3a5010,0x5496c925a924902a,0x12858924a284a162,0x152054250b11b212,0xa988584a562428a9,0x241049045bf51108,0xc1e822f3a9497081,0x410a17a082082492,0x40a84a161285492b,0x41509429262784bb,0x6df42a40c84a1612,0x8536425532d42c25,0x2b094aa4924092a1,0x28584a152252b415,0x9429261f84ba8a1,0x52064250b09429b2,0x12a996a1412cba56,0x120a2924902a1285,0x8924a284a14929cf,0x50a902a128588d90,0x954c42c252b12a85,0x152492054492514f,0x50a902a128588d90,0x954c42c252b12145] := by decide +kernel
theorem a30 : Q 240 [0x1b6db6da1d2,0x8336db69743a9a1f,0x4a0cdb6942ba5136,0x19c2037a9b82aa89,0x2cb2ca33f6195d26,0x5946667f86533bba,0x48cc670ca65f0d99,0xbe11984c66a92000,0xa41a0aa442000a,0x8081548cd1108003,0x21199e532f884d34,0x16a9b4d099aa91ea,0xa647369f40000a29,0x95c0a04480005151,0x280921a81453278,0x14081082e28524d4,0x87aa991d405a4924,0xc8a24929252a215,0x205455446c8858a9,0x24c7e092a838926a,0x40830131b826a301,0x40a0490603010603,0x20269b01052a0c24,0x1041041028140a00,0x20400a051485512,0x5448140a0040540,0x5020401486a80028,0x140a001020000aa0,0x89005028542a8902,0xa240a04080290d50] := by decide +kernel
theorem a31 : Q 248 [0x12,0x49206450942a4949,0x10b09f5148151426,0x1357a14d91532d42,0xc071841261849292,0x49032284a1524a48,0x8584fb6342a40a8a,0x1309adcd91532d42,0xc0718412618493b6,0xdb6da1d28336db69,0x743a584d5e0cdb69,0x743a5130ce137090,0x924a69248168101c,0x8ea4929221612854,0x81514250a6c8a984,0xa16030824c161285,0x50992090d4e948a5,0xb0134fc0602a1a5e,0x2885319fc020a53,0x2120005000112140,0x2a95a85240a004,0x8d2e852510040859,0x4cee01486b05976d,0xb6db7ba1076db6c2,0x9d4d0fa1076db0cc,0x6f4226defa29f40,0x229a4425244a2520,0x6450942a25129491,0xb0942a19a24109a,0x19c8512cc88ccf09,0x468f80824a161285] := by decide +kernel
theorem a32 : Q 256 [0x8949240,0xc84a89129290d7f0,0x944a16148150944c,0x46c8a98a9052b092,0x512a549205450942,0xa254aa556c85133d,0x44a165481514250a,0x6c8a996aa6284a56,0x1309db6db6dee941,0xdb6db6f74bef0c1d,0xb6c33d0e1989bdf4,0x414820d2ea28952a,0x4902a284a1512a55,0x2ab67a899ea25205,0x4509429b22a65aa9,0x8a129584c2659659,0x7d96195d96597d96,0x195d94670c32bed5,0x5fbed36d2ea4924,0xc8a128549292216,0x13ea285481514261,0x35b9b22a65a85808,0x24c309252495a8d0,0x65a958924a032d4a,0xdb2b89549952d41b,0xb65711a13365b0aa,0x50b29a6e32db5249,0x5a8d06284a1524a0,0x312b094aa4ca8a12,0x8534266c85528596,0x1a1334937184db2d] := by decide +kernel
theorem a33 : Q 264 [0x1b0a8003,0x60108039fd27370a,0x8002080a42a084c0,0x6c00db2106c660e2,0x81986d03b376470,0x309ba13a5bba1374,0xe5f03099c9c27b3a,0x5bd87eb5e71f38be,0x21391d2deddf884c,0x2613ab7db9c10593,0x4da4154d0982684c,0x13413879a6d20aa6,0x82682682c9c1c154,0xd65905904db4da4d,0x984cd0d8ccd3427,0xaebaebabef519eb6,0xebaebaeb2ab6abae,0xa33d450d8ccdffad,0xa3304164d342609a,0x1305534154d04dee,0x69a09a6ef0553415,0x4d04d659373821b6,0x4dbe0b209a1309d2,0xdcda4d099a133416,0x3334276a49240c8a,0x12ea494910b09f51,0x42a40a8a1309b5d0,0xa6c8a996a1603082,0x4c30926410150d8f,0x4152820a0828198,0x115828826cf35104,0xf60965c1353842a4,0x12363c412920ae73,0xd7f1d60a3398697] := by decide +kernel
theorem a34 : Q 272 [0x124,0x904d1a0c09a56249,0x2055b6249952d41b,0x88d099b2d54a1653,0x4d96a09855541b85,0x40002a0154201541,0x7a09c2a15a656155,0x6854040f80a82ada,0xad001e9e2009c9c1,0x10aa81555a9256a3,0x5452d4aa40ba4a2b,0x52b6a477f514b506,0xcdb0f9aa9b5536a0,0x3e1b2d34276cac2a,0x150000a804254055,0xe7ff0a8a42a084,0xc2a000aa095b403b,0xb855a700d6bc110a,0xa950400aa4d96290,0x1b00361908054520,0xfee0041064367ef3,0xf385502c2a155590,0x1b4036cc8d90330d,0xa64fbe6b27d73593,0xe79ac9f1cd66d369,0x64d3df9edcd64f5e,0xc9e9d9b4f3e7973c,0x79e1cefe77765964,0x361b659664671f38,0xbb2cdac9dbd9058c,0xd964dbec82d9a400,0x1b499d9c2a000d80,0x4200ebe150005100,0x1ba656155680d801,0xb64361b43300e208,0xd7540a4816902d32,0xa296aa51d5d25145,0x5a796a3a7a4ca19a,0xd8cd9b77b285150,0x6c167478cc05b213] := by decide +kernel
theorem a35 : Q 280 [0x55,0x5002a01447840001,0x5415a021fc52290a,0xa098555a1500fbe1,0x76608d75408029,0xd80da4d12e19443,0x8403605210fe1501,0x4000db27d708160,0x52155680dab406d9,0x91b235d53215148a,0x69958a4da514e89f,0xaa0585401486c52,0xd0809ef80104003,0x4206c0cd1aea8d55,0x50da25e909ab6aa8,0x77a695426adaad21,0xb3e786c161b09d2d,0xc274bedf7684c144,0x782ca21cd3426082,0xa84cd050de69a09a,0xaa684c154d04d65,0x93e3826dac86d904,0xd099a13342613a5b,0x9b49a0b199b69a6d,0xa684c0027be10fe1,0x50877086f0809fba,0xa020fd04817001fd,0xcf7e7b708eae0521,0x556a19d0bead0857,0x119cbce1e35d51bd,0xc2a2900520520d08,0xa4526a13c2a8161,0x513f75404103e800,0x6840d819a35d51a1,0x50a8540015008402,0x11c52084c2aad0a8,0x41f80aaa82a82a01,0xebc200ecc110aa81] := by decide +kernel
theorem a36 : Q 288 [0x376,0x34d487ec36d8d341,0x34d35925a28b28b6,0x520ec9c1d9459c98,0x3000047f8091,0xc00477846b85497c,0x23dc054040854e1,0xab45b8a73e128440,0x52151483420001,0x4a08162108f701b0,0x119e10148a504c52,0x2154db3f9a3da51a,0x150a85400150084a,0x801b1482130aa56d,0x8ff0020aa542a02,0x31c2a4b806b5e088,0x554a820000361501,0xb06840008f70a808,0x21ab0036c8433033,0x148a55a0360661b3,0x42668d7546801549,0xb2c52036006c3210,0xa8a423bc00820c8,0x6d1ce8df0aa0d82c,0x6406d06c06d991b,0x20661b4cb2c9acb2,0x8326a35d19e8c741,0x945fa34576590196,0x596515eca66d0c86,0xd966c4e99659c596,0x5945941b647a082c,0x9a684c134154d098,0x2a9a0a2dcd341341,0x54d0982a84e56683,0xab3596515e09b6b2,0x1b09cad904d099a1,0x3342613a5b9b49a1,0x3099b69a13342613] := by decide +kernel
theorem a37 : Q 296 [0x2,0x4d344dfe9289849a,0x60700e0a6dc144e6,0x3b05104860a63cd3,0x71a9afd8d4d39bb6,0xc69a6f2cd37d6496,0x8a2ca2d9457b28b2,0x99f6530e082c9a68,0x2684c134184d0983,0xa65cd3414c79a09,0xa0c26a23344184d6,0x4d6594c382ca5fc6,0x697706134df42668,0x4c26684cd099a133,0x7d09991cda695dae,0xe2ed772bdebb5dae,0xd2be9375d830180a,0xee7ff3b9ffa33ff1,0xdcffd1a739cbf921,0xcffd19282f24896f,0x4b3c060322895790,0x12583c8289cc7609,0xc9c1e4144d341041,0x352be6a55c14a79a,0x94734d069a682682,0x6b24b4516516c9c7,0xd9e5949fb28aec13,0x79609a09a09bcb05,0x7693706bdf5ef352,0x5e9273577cb34d34,0xde59a69a6f2eaff3,0xb451abf9cec4e717,0x48fa45eafe8a43f6,0x84b44768f270f479] := by decide +kernel
theorem a38 : Q 304 [0x34d34dca9780d3,0x71a6a49c1ac92d51,0xea876516c9e3d971,0xb3936545fb653fed,0xb29df1aa6fd94cfb,0x6d8ddb6c69a6a69f,0x1a947370ae4b52fa,0x95ed6e8b45f9e1dc,0x6e39f7e4cdd8d354,0x9fb1b81db1a6fa09,0xa69ac92d145945b2,0xa4764edeca2cf2cb,0x2cb26b26a8fd951b,0xb2a2f47226829964,0x36cb2cb2cb2ca47d,0x96596596436a2735,0x950f9ac9aca85cd6,0x541e6b349bea81d3,0xfe6a7dd3deca79d9,0x4efa75e94e7a26d1,0x5d96596596466336,0x4261b6533ecb34b2,0x3366bbe93f48bb2c,0xd2ca71d90d86f6db,0x6d84db6c33c0ed86,0x7b0cd9198cf0381c,0x4145149cf9d263b4,0x99d9d26880c87b6d,0xb6db6d84db413b08,0x8440ec1d7c22090d,0x37f935fa40235d92,0xd1e9a28b74486997] := by decide +kernel
theorem a39 : Q 312 [0x32b,0xdc65dced139a27bf,0x4726a07577ab9d5b,0xf95aeac7caaf11ec,0xab78535f98695f49,0xba93f464b4514514,0x6b9edd1479e547e9,0xffc357bc968a2d19,0xe8a3934fb9a68cad,0x7d857bc96acf4516,0x8c747269ef34d195,0x8f9764b451399ebd,0x1e53ceabf55b9b92,0xae4be51459e9d1e5,0x3beab75578497ced,0x54e8a2cf3e8e4d46,0xfb6db6da1db6c6ed,0xb6db0d929e276153,0xe11073079708f393] := by decide +kernel
theorem a40 : Q 320 [0x1b6f76dbdc6ecb5,0x7db6c32d3f6d8dde,0x9b8de59a1b25a288,0x6ce61b46f86d15a3,0xd65f6db6db659fac,0x9f605760961103b0,0x883fb8479219a69b,0x81cb3fd863566e09,0xbb1b8d84dc0e34de,0x59a09ae9ac92d145,0x945b27ef65167965,0x65fb6f76dbdc6ecb,0x27db6c32c7f6d0e3,0x77a6e3796686c968,0xa21b3986cfce1b45,0x62f597583e5778cb,0xb9da289ccfbe8e4d,0x44ec9acac3cd655f,0xf8d577e354ffb636,0x1371a6f2cd66768a,0x2cd7dd93ebb28b39,0x36543e6b2b0f3465,0x738c6a9df634634d,0xe5835925a28b28b6,0x4f9eca2ce4d950ba,0xc1cd655fe6e355bf,0x8d537ec6e34de59a,0x69beb24b4516516c,0x9f1d9459b27b2a0f] := by decide +kernel
theorem a41 : Q 328 [0x36db6d,0xb6d970fb6db2adf6,0xdb1b325bc4ec220e,0x6173e105e11e727b,0x6db687030ed94cfb,0x43b420edb655bc06,0x1c0a59c1a4974a2b,0x975c7d2827a51e79,0xdb6d970fb6376d81,0x4b16b713ef08b08,0x1f0e3367dfb6db6d,0xb0827616fe1103b0,0xb77088243db6db6d,0x80208258440ec23d,0xc22113486000000d,0x83420d8840016ee0,0x209110801b0d801b,0x6420d8ccd08360b3,0x4266aa47a836027b,0x6db6d96deb57c0ae,0xc12c58c74c58c23b,0xc58e98f68f34d370,0x396dfb0c6ad9cdd8,0xdc6c26e071a6f2cd,0x4d74d64968a2ca2,0xd9473b28b3cb2b5f] := by decide +kernel
theorem a42 : Q 336 [0x122eff49b032,0x49a1c0e80bb81055,0xefa48092c1441e4e,0x63b050be0a20f269,0xa68cbafc68c6ae1f,0x1b8d18d37960d649,0x68a2ca2d9427b28b,0x3936576fb6d975fb,0x2ec4ec0ec221113f,0x708f243db6db6cad,0x7da26febde096174,0xe3a61108ff08f243,0x14800520520d0a91,0x85d381486c00852,0x21a42dfc00acf083,0x60666a6dc0f6936c,0xfe68f69b6baa4d09,0xedb6db6376d86344,0xec2207611084708b,0x243db6db6563ed17,0x60961103b08841f8,0x47921edb6da1c0ed,0xb6876841db6cabf8,0xe0682e0d33e7a51,0x398ee941bd28f243] := by decide +kernel
theorem a43 : Q 344 [0x36f76db61b61,0x9ec336561fb6da11,0x99ccd17d9451498e,0xd27eb49a25d268f2,0x43041d815e3e0703,0xac1f020826a26a2,0x731d9a88f3513486,0x6cf9cd5e3e659659,0x57fe67038119e659,0x659668be8a2b31da,0xcfd6b3443acd1599,0xd673e7db6cbd75e,0x7edb2ec0ec12c62c,0x62c4f7c62eb8e43d,0x978fb6d95dfb6c22,0xec4ec2207611087f,0x8f243db6db6d95c,0xfb6c22ec12c22076,0x11087708f2435e3a,0xb7f411764b44768a,0x1bd121d6c4784623,0x93b4791da2867479] := by decide +kernel
theorem a44 : Q 352 [0x2490d80c94180e30,0x59010419283182e0,0x93ea30506038c060,0x248cd81f0534d059,0xa684cdc4d1410718,0x41255049c4125249,0x412482603a8484b,0xff412f9d42425015,0x2d0955090b5742f5,0x80c82892492b51aa,0x5a958924a2895499,0x52d41b88d099b2d5,0x4a16596aa61b2db4,0x2a150a8002a01085,0x36290ad2154130,0xaa16d0a860380105,0x50a15017de10a01a,0xd78235d50a0b2cb3,0x13268317ff132bf7,0x657de0d15d265906,0x32cdbbe32ce66665,0x9041671665aca0d8,0x3096552cb2005452,0x36006c32100a8a4,0x2f9c0082035a406d,0x95ef8550a0b0a80c,0x80da1406d991b235,0xd5326b269b81cbd7,0x186371b8dc0e34de,0x59a09ae9ac92d145,0x945b28a765167966,0xb7b6f467b6dee376,0x5e7edb61b6d8dc6e,0x3796686c968a21b3,0x986d13e1b46b764f] := by decide +kernel
theorem a45 : Q 360 [0x18eec5f107e,0xf12d1457fe89ed89,0xe5b791063b8fd815,0xb1bd145a27b62396,0xbc0000c001801841,0x41a11b912d319d22,0xd2fdd38d93da2d39,0xa8662fec1762b62b,0xa28b5f7a27b61fb3,0x232cb26a0c4f8c47,0x6587eb0cc49b32c9,0xa19071899b441596,0x6f5ec82996594133,0x4a6437b6db6db661,0xbe8bb02b1631d316,0x30be7163a63da3cd,0x34d1986e31ac2fd8,0xdc6c268c69bcb10d,0x64968a2ca2d95efb,0x28b27b6584eb2990,0x4b2d42c16d057183,0xf1183b0518438c17] := by decide +kernel
theorem a46 : Q 368 [0x325c0049688,0xed1e51e41fe68069,0xac9701080d82a412,0x86b24b4516516cb2,0x3d94593db20f7002,0x241208d84b88c4,0x5ce5946545e03bd2,0x49206450942a4949,0x10b0942a40a8a128,0x536454cb50b01c41,0x252b092400000c77,0x20fde0a87e990eb,0xa69148f24345bf56,0xa495a8d52d50942a,0x643a4a2b65a92b6a,0x4c6f52d509429b61,0xf362a5536cb5424d,0xc65b6edb6db6db66,0x2fed12ec0ac31fc7,0x4c22180e11e48629,0x140a41a152210,0xc7f0050d8010a443,0xe81400c570836066,0x6b07c2a47a29b67f,0x35523da6daea9013] := by decide +kernel
theorem a47 : Q 376 [0x1,0x508000408010200,0xa4218091592892cb,0xfb51c4f6484bd95e,0x212d11da3ca3c849,0xc04002920104018a,0x388c45ce4d467302,0x3e8248029010200c,0x25c4632de726a30f,0x7022f12922894996,0x8a45212a42521623,0x4d364922082657a0,0x8541325e0490f82b,0x88c46329d1461ee0,0x43d00995e0568a27,0x364fa27b083c9318,0xcc07180c04982c65,0x3c0593e0c06024c1,0x41671060cc180e21,0xb67180b290764980,0xb041049055049049] := by decide +kernel
theorem a48 : Q 384 [0x65935964d,0x68bb43d9683b2cff,0x651c89b19659c596,0x5919b2ca47d9668f,0xecb20b38b2cb2c82,0x4b2cb29b359a0f9a,0xc9acd07cd64d64d4,0xdb3dcd6536cef653,0x741f66f6ece766f9,0xacb2cb32d07d9659,0x986d966bbf7af48,0xbb345f66bbecb323,0x65566bbecb2946c2,0x49335c02105124a4,0x50973988c1d828ce,0x6055c51451691711,0x4914515554914916,0x9171149142613b69,0x7d938805241200c4,0x6230770866a329df,0x29e0333c0100005,0x8008510ad228f6,0x876b905141474024,0x2401b1208d82b88,0xc45c663b28c3dc09,0xf800010200008200,0x408029085025464a,0x248eed4712192137] := by decide +kernel
theorem a49 : Q 392 [0x11b53db4e92ae057,0xca27345abe8863c1,0x46a0d9f40253f0ad,0xb2e89cd1e510c39a,0x69a1b1ed87350345,0x35234540d3528e6a,0x344ac92dafed7765,0x16cb8d99f7b2e364,0x2fecb26b30d35ade,0xd6765abe0c671370,0xccd659c0c6713432,0x996527e6b2136596,0x59641641c4d04966,0x2cd6446231188da,0xae847fb11b53d08e,0x36930ff693782315,0x76c315b0d161a2c3,0x45a2ecf761a342f0,0xbb88c462311afd88,0xc46d576a388c4623,0x5db0c56c345868b0,0xce6d0f677b0d1a17,0x85bda9e9351d25e0,0x56d3f44e68b41d10,0xb39a69ad376979a8,0xd34d34d493c34534,0xd6456d2768fb28b6,0x5c6cb3fd971b215f] := by decide +kernel
theorem a50 : Q 400 [0x34034d6ff80,0x80360a904a1ac92d,0x145945b2df765164,0xf6c971e498c66038,0xc06024c1637be02d,0xe706030127d460a0,0xc064a330603886e0,0xacd07e02cb09d9b6,0x2c1061049541241,0x2446231188ff6236,0xd7b55c46238235db,0xc56c345863b61a3,0xc90d868d0bc37e6b,0x6fc353d046a496fc,0x2b44e6ddf4794436,0xe0821b1f016db828,0x2282dd76a7a40b3,0x5d00414b38281129,0xa4b3516e7b71cd44,0xde4d44d0d7c9b392,0x491b7edb76d3c901,0xb5382883c9cc760f,0x20a20869db5f0189,0x2bf212d1451e5ade,0x8867d36bdb4ed9f1,0x5a289cf96b3a2197] := by decide +kernel
theorem a51 : Q 408 [0x44a492054,0x25448949444c27d4,0x85852054429b22a6,0x2a612a2849289492,0x40a8a128544a4a22,0x67a90b0a40a8a128,0x536454cb50b14252,0xb098480050001021,0x400280aa085240a0,0x405428140810b28,0x290d50a128da0a24,0x80a9202282b96394,0xc78eb06c7298f0bd,0xe00000707c11e543,0xf5635d3563563a63,0xda3d179e40e0f122,0x20a236ffb0dc004,0x560d8c1b1d8ec60d,0x31c16f7825df9107,0x7802315a289cd13,0xdb79cbae00140105,0x80140102004481a,0x90617c048ac97039,0x28b71b8f13d925cf] := by decide +kernel
theorem a52 : Q 416 [0x1b001a0a0d800000,0xd0d829c7e006c001,0xb40e280068ced033,0x851a0b4196598818,0xe37803681717e041,0xa818cb345fccb3a5,0x65905956480b2cb8,0x9d240b48542b2a02,0xd449c3e90a4a2858,0xe178a240b05c6621,0x6280bc6128566bbe,0xa329c79000204000,0x200009922914a343,0xb488243421700000,0x102000190ad2291,0x43b48c21a1078000,0x4004ca87e9148a,0x1da44121a103a51b,0x90a010828924904,0x229cc4628e0ec146,0x7303fe946c201449,0x14021048211415c,0x46730760a33981f7] := by decide +kernel
theorem a53 : Q 424 [0x4924424753c4,0x920180e80c8082c,0x82a3c5c188124415,0x36a074904a48f0f8,0xf0780bbfe0301828,0x2eaf74f83018e7f0,0x5cef0505dee0c8dd,0x53c180b8fe0ad6f6,0x7bc0589e9ff71bc7,0xf820824aa082482,0xc05004d05619806,0x6c0865950180c8ee,0xf4093202d04a4773,0xbb7ddaeecf41d8f3,0x18ebf07180b11d3a,0xded105757ba9dd3e,0x682e874e6fb46c08,0x4db59d9de9e74e17,0x41291d2f24824747,0xc66032024c8e8780,0xc80a21681abe9df4,0xa48a4924424c632c,0x4706204910591cff,0x20281246d20bdbb0,0xfd288250507020c8,0xc04173bece6fc0e,0x6684404d04d71fc,0x673a75e405ccf103,0x2020820b97f7bb6d,0xeedb7ba1376db430,0xec290d9ae57d99bf,0xb64e780de84393f6,0x14d20114ef41ae47] := by decide +kernel
theorem a54 : Q 432 [0x104,0x179fa31edef5f453,0x43d49249048e8f80,0xbcfc180c809323d9,0xe02f5f0603202888,0x2a501683a8dd2922,0x92631980e30180e3,0x58f5780bd3c180c,0x51f510603092418,0xe213659ff016545,0xecb8e02c1041c710,0x7104966465964d7a,0x3c79fa3913640414,0xcb213641c602cb2c,0xdacb233059659071,0x65965992405e4e84,0x773c409224787c04,0xd06031024882ed02,0x6d44e920948cbcde,0x3880de3f018080e,0xb1e1f0176f83018,0xfb0506032519830,0x10dc159a0fc05950,0xfb3016082092a820,0x92cacde6f1965078,0x3bb5c18b0cc03363,0x432cb2a174cdacb2,0xcd07e02cc797a049,0x6602d04a3c9e4c4d,0x6f1f8cc06020382c,0x77fc05d9e0c0603e,0xc14180c94660c071,0xdb341f6416541ec,0xc0582082ac141049] := by decide +kernel
theorem a55 : Q 440 [0x2800,0x5020a10000590,0xad403d228e691e4f,0x6847e680a00e012d,0x144e6f8f47911bbf,0xfdfee81a012f9451,0x6f874791179a01af,0xef0056fe74516f7f,0x44f65f734034d7ef,0x806a009a82469ac9,0x2d145945b2fc7651,0x66a2ec887d964d65,0x964d7ebb2fcf44d6,0x593532cb2cbf1d96,0x5991965967165966,0xbbecb2fbf3597db9,0xacbebcd65f4e6b26,0xb249a2be7df2e6b2,0xf8f65f0ecbdfdeee,0x49b4576466cb2c8c,0xd9659c59159c7165,0x919b2a4764163365,0x9649671a0fb24b20,0xb04106031ede0c05,0xece0826a32020c05,0xd1e09a8c68b82f47,0x51fa301049041041] := by decide +kernel
theorem a56 : Q 448 [0xcb2c,0xb268320decc19d98,0x2f826e0603196716,0x742ce66604167165,0x9659a4164413c40d,0xc002b45139befd13,0xd89dd906b3057359,0x823c0dc080d8284a,0x1ac8ad1459afbb2f,0xb76516726ec89bcd,0x660ae0d817880d09,0x435925d43ea1eca2,0xd97d7b350f64f6c8,0x99e09e6b304706c0,0x9c280d34250d6496,0x8a2ca2d97d3b28b3,0x48f644be100207e0,0x5689cd17cfa27b12,0xbc0dc40be04e203f,0x77f7811c7efc14,0x25149fa325a28a28,0xbf5df2e8a3cf25ff,0x1279a69b01f00970,0x174516fcf44f6247] := by decide +kernel
theorem a57 : Q 456 [0x44a8512920495142,0x50a89261dea156a8,0x7383ea267a894819,0x14250a494daff225,0x2fc71a14150906ca,0xf0984c30df861af0,0xfb0cf87d85d87d87,0xd87d85d8786d7787,0xd633a95e18e4fbed,0x30bfa5d90463b888,0x82cfdbfbd8bf200,0x4560c2dc14514413,0xd82e7f04c0e0820c,0x4083010616e0c409,0x20e99204180e342f,0x8fe762bb30af0410,0x4184a06120c24106,0x14f0977fbc44b451,0x837a27b7a38a5e49,0xa7085709f451689,0xede7e28f7fba1212,0xe0015c23d145c19d,0x13d8a1cd40d3610e,0x8442406c154069b0,0xd649707f83bb28b6,0x60becb8d93db227f] := by decide +kernel
theorem a58 : Q 464 [0x49227ed,0x2f15c4de24e8b719,0xede9e2df07020828,0x1808312fda24f81c,0xc80c071693c83fa,0xa3d980820a041441,0x77bb6deedee8763,0x76da1876377b9a3f,0xb7ba0efb2a1c03b0,0x377bbd36d88fa20d,0x445c4171887840,0xa0081002240d482,0x9fe024564c37c9c2,0xfb8dc789ec916b80,0x222e0000003053b9,0xa961aa25a86ba45a,0x71a71b27b42cf028,0x28b10f002005004,0x80112069a829be0,0x26fde4c33c9c33b8,0xdc78d23c91638005,0x41420043fe0405,0x2241b1e90533c04,0x8ac98779310771b8,0xe7de7b2457e00a00,0x14082840087f8,0x1b0f90ad43dd439,0xd22d38e7de7b42b7] := by decide +kernel
theorem a59 : Q 472 [0x24,0x8248b7c10588353d,0x3fdd56f0022b0510,0x62ee8a209ec17478,0x230f92429e0820aa,0x12eaaf008ac18b38,0x34a7a53d29c13d82,0xf670460f24422ded,0x4715a315f45a27b7,0xaf8bfc1c0820a060,0x20c59f68afe041de,0xa049c0cd20301c5a,0x7f211eaa76602082,0x81049041000020a1,0x5015810140890,0x5210c048ac94498,0xabda8f27b245ee00,0x280008100150,0x367f215a45453d1,0xcd23c9ed0bbd12a1,0x44a48125450942a2,0x4950ab5453c1f513,0x3d44a16148191425,0xa4b65e44a9f96a1,0x4150905584c26482,0x27f1469ba843aa5e,0x4560c4bc18a3b8,0xdc609ec17ab822e7] := by decide +kernel
theorem a60 : Q 480 [0x48dfc6de4118f023,0x4b45139a348f767,0x8d5e08d7802315a2,0x8a28f2ec71a7c118,0x702302b45139a28b,0xafc68f0002315a28,0xa28f2eaf19b88d38,0x11d0fd139a28d03d,0xd4e32f8cfc65e31e,0x230e214ec774d811,0x6f5446daf6abc01d,0x58e3464b45145145,0x1e797b7ba7cc1e32,0x7910917f88416202,0x34fff55fa00a8c14,0x4145a2883c82e970,0x463f17f822deda72,0x5a3ca2d1e5d0e317] := by decide +kernel
theorem a61 : Q 488 [0x249,0x1e71231e24404144,0x702756fc82804960,0xa20a28a20d23c177,0xf823878d7c09b023,0x15a28a28f2ef71bf,0x811df000804c912d,0x607d72aa9eb906a9,0xeaa9e8048042a400,0x6c482360ae23117,0x23aeca30f706ee90,0xc865aec68c68360a,0xe23117239eca30f7,0x1ddf1bf119f02315,0xa289cd1a07bb9c6d,0xf238f1b790467c01,0x18ad146bee89eddb,0xe3678e388cb81192,0xd144e689eddae35f] := by decide +kernel
theorem a62 : Q 496 [0x2402402001aa,0xa9046c25c4622e4,0x7dd9461ee0edd219,0xcb5d8d431a0d84b,0x88c45c8f7b28cc9c,0x797c8dfc10592479,0xe08209eb07801441,0x44139a28834ef05e,0x4e08ebe479e031b7,0x60305c621e0c060,0x3050d8305c418cc8,0xd905982382cabfc1,0x71c410410554510,0x1d4fd144074ef01b,0xc7c063a749248191,0x425d49292284fa8a,0x15206450984d9153,0x2d42c04126184c25,0x28da49469d2481aa,0x7eaf750571187b8,0x734518f17839f80c,0x79c467c48808288e,0x6eaef008ac14414,0x514413d82f0f0472,0xf1978205eae711a4,0x4b451451e5e0e38f] := by decide +kernel
theorem a63 : Q 504 [0xa00a,0x828400a0082840,0x89034d4166f0124,0xb264ee4a2dc6e3c6,0x7de48f9e498c6603,0x8c94180e305926f8,0xc99c186497c1809,0x3ea30566038c9466,0xc0710dc159a0fb3,0x517659597b38b20b,0x610610495412412,0x40028020400927a0,0x2a02809495d011bf,0x7d0593a048ac9449,0x4514643f58f247be,0x144080124f0,0x23590ad229147,0x348c85ea2e87ae00,0xa000001400800280,0x241642b524748a3,0x9a46483d0f3c48fc,0xb4012d08091b801,0x22b5034d4163f0,0x624b917c89f145b8,0xdc78c81f11e3c931,0x8cc071928301c60b,0x243f0190b830c907,0xe320706024fa8cb5,0x980e325c6a60c071,0x9d47e0acd07d9a8,0xbb2cac5d9a2fb31f,0xf0610610490498e3,0x86622f200cb2cc15,0xd96561ecb3236632,0x11456753f59a2b34,0x5667b59bcdd663bf] := by decide +kernel
theorem a64 : Q 512 [0x514516917114914,0x51555491491550de,0x2292284c1768afb2,0x554946d200a49335,0xd040820a84b88c1d,0xce4d4673083e0000,0x127f927800111ac,0x8969143b48a47921,0xa20b802800500200,0x80cb948adda1da,0x4672881e00a00000,0xa00000140020a100,0xb215a454a1d1cd23,0x39440790093f8024,0x4828cd711864bacf,0xd00092c144145144,0x1e41937823ff9041,0x27f0008e12d144e6,0x8f32671fb8028000,0x1400800000b215ae,0x5228e691925f43ef] := by decide +kernel
theorem a65 : Q 520 [0x20cafc140820c071,0x5024c40920e9818,0x81064351a69a0a06,0x120830940c2414a8,0x20a2524902a21512,0x9288984fa90b0a40,0xa84a88d915315309,0x51424948944a4815,0x951244830b75094,0x4c750a9492b784fa,0x90b0d0be44c7f8a5,0x2f0951424944932a,0xf4924092a12a2449,0x32a749427d50950a,0x40c84a88536454c5,0x4826bf5090498492,0x8949240a84a89129,0x2890b0a40a84a88d,0x915315309514249b,0x3e876db6da1d368,0x6194fedb68743eed,0xb6874db6dec5a1c1,0x496514800520500d,0xa90252e02a05015,0x4295480a81408578,0x548342605448f453,0x4d43da6daea90894,0x9240a84a89129288,0x984ba85952054254,0x46c8858a90651ea2] := by decide +kernel
theorem a66 : Q 528 [0x48102,0x1250028106004560,0xa20cb3cd4413d828,0x8244704482082c91,0x3040657e0a20bac,0xd4416d82a304c6e0,0xa05000102149000,0x55042920500202a1,0x40a0408500a43542,0x8492481914250a92,0x524b8c509f50a902,0xa284a14d9104e5aa,0x980c20930c261297,0x2d20a24054920908,0x92b057256f398eb0,0x519cc31780001021,0x40002b0011214029,0x850a09a7b932af2,0x5d76a3cb6c931380,0x105085000a02b0,0x112140290861b1c,0x122b2654e4cb1ed4,0x793d9261f4920657,0xea12a21512928898,0x4fa90b0a40a84a88,0xd915315309514249] := by decide +kernel
theorem a67 : Q 536 [0x1244a252,0x49514250a894493,0x1074a5be0a88984b,0xb51f42ab54c9c18b,0xbc98fc7512dcf912,0xe5e228505028828c,0x26132cb2cb317987,0xcb0cae932cb2d796,0x7cb0cb2c776564b7,0x1d96f0cab8f98392,0x6cf965ff2f775d49,0x2481514250a92514,0x429309f50a902a28,0x4a14d91532d42c4a,0xc252b09240028020,0xa100280204008903,0x520b8780915932ef,0x2516e371e27b248d,0xe00008415002a010,0x80117f8803b30508,0x50b51b697e731dda,0x8f243b48ce000000,0x45bc20236ff2,0xa1fa451cd4b9d23c,0xd03d117c0002a015,0x420043fc15420a81,0x16f8802db7050841,0x1692ed465bf2d7b5,0x1e79b48ae8408251,0x250021005460a208,0xecd441218288244f] := by decide +kernel
theorem a68 : Q 544 [0x82,0x8400140560a10140,0x89005210c04a8c94,0x499a7da8f3c9249f,0xd2cb34fd2edb6976,0xd16974ba1d2c95da,0x9ed2e961da58eadb,0x6d42d81c20028000,0x1408284000964,0x2b48a9a3a39a4593,0xda24ba48944a4092,0xa284a15128985297,0x382a226134a155a8,0x9062ef098ea2612a,0xb77e44b9f96a1414,0x920ab0984c82406,0x824510281041820,0x4960a20cc5cd441,0xe41ad8248f028028,0x100050158101408,0x9004142180925928,0x9330fb51add23c92,0x438133f0000043fc,0x41420002dd759,0xad22a66ea64e91e,0x4f688fe94cbc2014,0x48108028211415c4,0x673263e0a3398477] := by decide +kernel
theorem a69 : Q 552 [0x26ff18f1,0x208c9688ed144875,0xb26b80009bbcdbc0,0x11e44b43b48a4523,0xc90d4fde30e24119,0x2d11da2890d1267a,0x6c26d37287e8f23b,0x451e497f24d9e48a,0x481580831a712490,0x12582883c9cc760a,0x20f2092de4426ae0,0x468568a27344f735,0xf2578000026ae008,0xf215a1da452291e4,0x86a7ef2080882449,0x20108035b051047,0x66a2090c1ad824a7] := by decide +kernel
theorem a70 : Q 560 [0x1066fe080,0x402ac6fc1041041a,0x89a89cc766a2690c,0xd519a50f9049bf88,0xdb811a288efd6890,0xd465070000046bc0,0x823ca87e9143b48a,0x47921a27fc8209bb,0x802384b45139a3cc,0xe7c9ee0000014408,0x136f0008f215a45,0x228e6919cbd45d13,0xbc00271f38700011,0xe43b44b58b58b58b,0xae390d4f7c09bf80,0x233e0411e543f48a,0x1da4523c90d139c0,0x8cb81047912d2,0x28769148f24344df] := by decide +kernel
theorem a71 : Q 568 [0x800a24,0x80a024a450971184,0x383b05195b853734,0x34d9d3806a06c15,0x2091ac92d145945b,0x33af65164f6c94be,0x498c66038c06024c,0x1652be0335f064b8,0x830127d828301928,0x301c60acd07e02ca,0xedd9b602c1041255,0x49049904d5c0880,0x8e74ebaf008ac144,0x14514413d834af06,0x7ee28a28b48a1314,0x9145155549149155,0x1639e292284c276d,0x2fb255904138f004,0x70968a273479ad94,0x9c0000005102004e,0x1c0023c8969148a3,0x9a46b748f451f000,0x11c7004792291,0x43b5eb48f2434517] := by decide +kernel
theorem a72 : Q 576 [0x44a,0x49205450942a2525,0x1133d48585205450,0x9429b22a65aa98a1,0x29584c2640271e80,0x8921189dfaf5d000,0x92c1c5838bc5e2c1,0xae3835b067be0014,0x102004e1d040501,0x240473b74179e813,0x7ff27164e2f178ba,0xdd23c99efa51b0a0,0x1124050084120845,0x57119cc1d828ce6,0x157e4dfc49018f3c,0x82291b4bc700a208,0xec14514412182a30,0x4aae9b8824226c56,0x8a3c8ed1e4a9e928,0x92532f40a8924108,0xa23398a383b0519c,0xc2a3a49493678a2e,0x5a40c8a28a372371,0xdf5146c14ccf80ae,0xfe4a0ba341751d05,0xc768a3c90eafe53f] := by decide +kernel
theorem a73 : Q 584 [0x88,0x100a20d6fc11d9b8,0xf04860a8c1adf9a,0x1a6cefc040d82a4,0x1235925a28b28b66,0xb6ca2c9ed92bb9ac,0x8069b3b701041235,0x925a28b28b66b6ca,0x2cd23d92b78a28a2,0xd2a84c5245145555,0x245245a458f78a48,0xa1309db4bec909c9,0x278e0c90107906d9,0xe0e05cda2383c82a,0x30688e0000408000,0x2b0202811200a421,0x40951928923bb51e,0x4864959c15249202,0xa20a208ecda2382,0x4305460d11e40410,0x6030180c07180c06,0x1b0d341342608208,0x28db3c075b72dd11,0xc0783701a8c07447] := by decide +kernel
theorem a74 : R 592 1 (p [0x20b3c,0x70800280ac080a04,0x48029086024564a2,0x4cf3ed4793d92587]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36))))))) (A (A (A (A (A (s a37) (s a38)) (A (s a39) (s a40))) (A (A (s a41) (s a42)) (A (s a43) (A (s a44) (s a45))))) (A (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))) (A (A (s a51) (s a52)) (A (s a53) (A (s a54) (s a55)))))) (A (A (A (A (s a56) (s a57)) (A (s a58) (s a59))) (A (A (s a60) (s a61)) (A (s a62) (A (s a63) (s a64))))) (A (A (A (s a65) (s a66)) (A (s a67) (A (s a68) (s a69)))) (A (A (s a70) (s a71)) (A (s a72) (A (s a73) (s a74))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 593 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0xa28a8314a6,0x28b48a6b1491450d,0xf94c36e294c51555,0x49149169558a8335,0x86bc541aa29ac526,0x64f3301b4ed1665e,0x4ab0309cb7e465b0,0x996c265b99f84ca6,0x5b09869e465b8186,0x7cb61972d98e0618,0xf99f861eb7e132dc,0xb7c2fe1770196cc7,0x2df41ccfc2df53f0,0x196de6f32dd0fcb7,0x43f2d96cb6632dd2,0x7d961670af84da60,0xb69855c16532d84c,0xd614f059ac161470,0x9f96c26e0b09796c,0x24e5b08f845c16d3,0x87b4d066b0839ad,0xa66b699acc6d3007,0x96de6f32db4c0ae6,0xb35db6b4c160b79d,0xa5bb71b7179da530,0x7f82c17696edc6dc,0x5e7683dc16d3077b,0x4cd76e26369a0cb7,0x43f2d82d0733c417,0x898cb60e71451451,0x506294c3629ac525,0x62bec514506f8a0,0xd70dd24d24833c50,0x638a831506aa4cd6,0x292831665e6b05f8,0xa00f2db4c1683998,0x2d56a801c16efb99,0x7bee65efbf1bec15,0xefb053bec13e097f,0x1823c10e07f997cc,0xbe66077037ccbc0c,0xe05fa1f815c92492,0x416480cc64ba4ba6,0x324a64920bb4064b,0xa4cc3dd319204f69,0x920325d25d319283,0x2d9af105aadd3182,0xd5603b4f98d55555,0x436ad204754a603c,0x6d555569a6901faa,0x37b405f6ab4ab48,0x9d54180d5b550da,0xac03e0175401e5b3,0x582d500380ed3e63] := by decide +kernel
theorem a1 : Q 8 [0x1475e3a71cf8a53,0x145145a451cb8e3c,0x52451470e37f1bb8,0xa53a556284bc9318,0xa0371451b7d2a8d9,0xc6bf627ae79233f1,0x45de2b712b87bc91,0x432e11fb6903f920,0x2f246ae492482c91,0xa792e92ebcc92992,0x34726db5d2467e49,0x4e64f69222725d25,0xd319283adf845f12,0x419eebcc1633776d,0x74c632f1938a31f1,0x4a628a28b48b88a4,0xd17c51462e30f183,0x8a53a5562835f117,0xf8a0371455552452,0x4a7327545c45268b,0xe284c1768a0c7266,0x1eaaaaaaa86d5a59,0x6a94c06adaaaaad3,0x4d2cb545ef68bbed,0x5526836580d276aa,0x5b3582d599da6335,0x8b9ed31ab33418b7,0xda748a28a83a978b,0x5c5298a83152629a,0xc52451459e294c51,0x638aa8afc915b922,0x9ad062af1538a832,0x4c62a0d2683659ac,0x541922cb7c20ed34,0x981dc95453f89ac5,0x2f88a3f1018a1f10,0x189ff12980f113b8,0x9bf1133897c06257,0x1893c48e23f11b8,0x8bc44f880cd66b41,0x98c066b0bf85dcd6,0x331887c42e0ef35,0x81bc06030198c062,0xf145150752f1038,0xa53145498a6b1491,0x450ff8a53145543e,0xe487bc91526ab150,0x6498c541a4c5419a,0xd066324c6280da6d,0x31665e4aa492498c,0x969920325d25d319,0x253243ce4da1df74,0x9749a2fba63243af,0x6920324c64cc9e67,0x53f359ac941ba636,0x9873ddb5d31da1c7] := by decide +kernel
theorem a2 : Q 16 [0x149de294c,0x529a0c9ce294e955,0x8a5324c6294c5145,0x16917129cbfc9145,0x1555711491551711,0x4914260bb457d938,0x92492482c9019249,0x4e64e4936dae92e9,0x345f75e64937ed24,0x64ba4ba6325065b,0x35e24a0dd7992837,0x6d74c60326b8a532,0x67931c5298a53419,0x2fc529d2535592dc,0x529e253257929c52,0x98a28a2d22e22925,0x39938a2aaa922922,0xaa2e2292284c1768,0xafb25514514594b8,0xa49f14a64971491e,0x29228b2af993aa3e,0x71ef922923471551,0x458e2771378a4879,0xc5559648723f9224,0xf23b91bc9318a467,0xd3851c1fe2829c9,0x545298a5314514a6,0x286c5c4524555562,0x94f122f8a5324c62,0x94c5957cc9d51eb9,0x228dbc9155171149,0x164613f058afb255,0x5555550dab4aad52,0x996d5b55555a6572,0xbb69b55a55a596aa,0xc4ceadaa96cb60b,0xdf8ed3196c8af6b,0xcd5f1a0c89e0ba55,0x223aa535487ea90d,0xc85f4909d520fab6,0xaa417207901ca63f,0xf1fbaa12fb47dea8,0x35c7ce3df1ebd32b,0x958f1d51b3daad22,0xbf12f87dc3beac0c,0x33e127b69047db49,0x2492496c901e2e8f,0x3c929ba4924da3c7,0x1afd89eb9ee93692,0x325d12792837492,0xd96dd3196c77e5b2,0x410e03b5d31da3b7] := by decide +kernel
theorem a3 : Q 24 [0x24,0x924ad449a0cb52b2,0xd4aa492b5130196a,0x565a95495a89354b,0x52b2d4aa05926344,0xb20cb506e02d2b2d,0x74b3f2d34076b2cd,0x1fa6314a7477145,0xa45293947c524514,0x555521f922923571,0x4524f8a535556a96,0x5c91e78a58f25e62,0x961d51453e2922c0,0xc2bf68a0b7255150,0x6294e9558a53c4af,0xe294c9318a5314a7,0x477145a45c452451,0x45555245245545c4,0x52450984ed15f64a,0xa28a294d06932ab8,0xa6b28b8a48a28a53,0x1493e295dd521b92,0x2922aa2a0cd62971,0x49318aab2c565922,0x7f1506498c541cb7,0xda6d31665e4aa295,0xbc52986d56294f12,0x9959cabe294c9318,0xa5314514a6830d8b,0x88a48a2ca5c55485,0xe48a48aa8b88a48b,0x230582c57d92ad34,0xa4caae1ba4a6ab2d,0xd20ba492e1b0dd24,0x270daae92a796e90,0x5d21b4986d969341,0x8a3d26d3a4b65b05,0xbcc37e32dccfcb65,0x4705bcc37e34194f,0xc161b14a6e294c54,0x18a53c4a5e294c93,0x18a53145145a4a6a,0xbc45245145555245,0x245545c452450984,0xed15f64aa52728fe,0x26b28be25bc7129c,0xbfc078923f12d907,0xc063971c780c79e5,0xf2838d3f1019ac0,0x62873580c4fe6b41,0x80cd65b35853cb73,0x3f2d93fcb66b0578,0xcc6030198c064f7] := by decide +kernel
theorem a4 : Q 32 [0x1451506,0x294c5418a9314d62,0x9228a68f14a629a1,0xc554cfe48a48aab2,0xc5419accee2a0c94,0x198d514d62a0c941,0x8a8396fb4da62ccb,0xc956492130964d04,0xd70135c05826b80b,0x92130904d06026b8,0x66f05180b86b8482,0xb306026b8d304d71,0xa609add333c69928,0x304d6e98e34c9459,0xc5a609ad92db25b8,0xd304d609ac135826,0xb24924905920325d,0x31925374924905da,0xedae98c932fba4da,0xd30192e98c941ba4,0x96cd78d2c941ba63,0x1995f1b4941a0cc,0x9f4d2930d86d5749,0x4c36aba4b7482d57,0x4c4cc8e1b0d98fe9,0x31b86e92dd20b469,0xd5a4d06934186d26,0x62f49b4e69f4d2cb,0x66270da0c16ab799,0x6e9ce5b05aac37e3,0x65983c16ab0da228,0xa28a2a0c52986c53,0x58a4a0c57d8a28a8,0x8bab0dd24d24987c,0x530b8a831506aa4c,0xd6292831665e6b98,0x78a892833196da64,0xa0c37e365983c92d,0xb86fc724921a082e,0xc24176120bb09924,0x4105d8482ec25d3,0x182ec2643602ec24,0x17612e98c17612c8,0x20bb0160bb0160e3,0x934074b2cd01fac,0xb96cb6d449249241,0x6480f174c0e494dd,0x24926db5d2ffba5f,0x724bde5e72efba4e,0xaed24064ba5d7250,0x65cf2e3ba496cd6e,0x98c165bfc492db80,0xcc76a36a25af5555,0x550dab4b2d52980d,0x96adaaaaa86e9a4b,0x4ea94c06adaaa4d5,0xa596aa0c06adaa86,0xd56aa0cb66b0586f,0xc76b2cc76b2c06cb] := by decide +kernel
theorem a5 : Q 40 [0x492486c05d8482e,0xc24176132480c84b,0xa72705d19a30990d,0x80bb0905d8482ec2,0x590417602c17602c,0x1c6120bb2d05d968,0x2ecb6124eac92492,0x416480c974e8e494,0xdd24926db5d25d37,0x793abb490192e9a7,0xc941ba496cd6e98c,0x1673fc4930fba5f7,0xb4e6eeda4eace5e8,0x944a2524902a1285,0x84a15128940b56c7,0x5130975144a4a226,0x12e9c9e128527569,0x2a128584a14d909,0x54cb50b094ac252a,0x2cac5298a71f1451,0x6914e2e29334f145,0x418a53a556a98dc9,0x3878a532513838a6,0xff15554914dee4a2,0x29b3d514d5e29334,0xf16b6e66fb4530b9,0x373f563b2490d80b,0xb0905d8482ec263b,0x24063a0ba33377c2,0x613ecc9e43602ec2,0x4176120bb0964105,0xd80b0718482ec058,0x2ecb41765a0ba680,0xe1249b9d12894924,0x8150942c250a8924,0xdbe8940b44820344,0xc25d36ba49450942,0x926cf84fb3274815,0x942c250a6c84aa6,0x5a8584a561295041,0x4060acc1340609a,0xe8249a0307134060,0xe209b1c134d7e682,0x6ba0920335b9a030,0x4d5e6a20e2682092,0xd3340609acd01826,0xb59d4fc135d599a9,0xcd01accc5eb34413,0x59a033406680cd01,0x9a0374bae680ed65,0x9a0374c6680ed449,0x2492416480c974c6,0x494dd24926db5d25,0xd34f92697749d5da,0x480c976964a0cb66,0xb74c60b55e24a0dd,0x2ebdacb76d250683] := by decide +kernel
theorem a6 : Q 48 [0x224949204f,0x2ea128584a1524ad,0x8a128524e3f09751,0x42a2512ad56c7513,0x974e8e852657097,0x5e6852756902a128,0x584a14d90954cb50,0xb094ac252a09e5c1,0x67de0b2082480cd,0x18389a030710413,0x4d34124d74124d01,0x8271735107134134,0x609ae8249a0304d,0x6680c135b209ad92,0xdb20b3406c96d92d,0x826b3406680ed659,0xa0374c6680cd01ba,0x60734076b2cd01ba,0x6334076a24924920,0xb24064bb6b24a649,0x36dae92e9d1c93c7,0xba4eaed24064ba63,0x2506e925b35ba630,0x5aaf12506e981ed6,0x5bb69253298a7871,0x4a62a0c529d2ab14,0xa789dfc529925331,0x8a28a2d22e229253,0x14a628aaaa48a48a,0xa8b88a48a1305da2,0xbec955248944a252,0x54250b0942a2494,0x8ecf14250a49bfe1,0x2ea28548904d8ea1,0x28524d0f097669e8,0x556ab63b0eef0974,0xd3e8525070974c68,0x5275768790946478,0x8a16129584a55128,0x956a495a8d52d4ac,0xb52a89449a0344cb,0x5d3b7a56d31bcb71,0x452a4ead1d9d2b6d,0x8ad96a565a9548d7,0xea5a8cff269e9536,0xcee6cb5532d54cb5,0x532d54c92486820b,0xb0905d8482ec2649,0x125d05d8482ec26,0x43602ec24176120b,0xb0964105d80b05d8,0x5b04b70905d34066,0x80e5a0bae97de5b6,0xb2c175d31cb6dd5a,0x2493afa252492049,0x50942c250a8924ea,0xe8940b44c25d3a7a,0x14929c25d31a1494,0x52252b4125d84a14,0x937bc25d450a9032,0x128584a14d92d54c,0xb552097fd2b09051] := by decide +kernel
theorem a7 : Q 56 [0x12492064,0x50942a494910b094,0x29253481511b22a6,0x12a907185d15bb63,0x75d78d8c064374b9,0xee9fdc5145169171,0x1491451555491491,0x5517114914260b26,0x98992a98c5763b19,0x8dd6f3b1cdfc8663,0x2e380000290682a9,0x108002a02055221a,0x626000c854819d31,0x334d059a13355248,0xf4164b05a273e982,0xd01e0b44b643059e,0xbc0000a051483414,0x2854040a10814,0xa03210371341689,0x1ed31334266a247a,0x8d0982c960b44e7d,0x305a01c16896c860,0xb2dfc92486820c05,0xd8482ec264901041,0x8482ec25d3ff82e8,0xcd184c86c0602ec2,0x5d3fb82efa7ef84b,0x20830160bb0160e3,0x93406e9a03f5960,0xbaea24924920b240,0x78ba4ba7e724a649,0x36dae9f7dd24faee,0xa27cf44929da480c,0x974974f8e7bf3db9,0x2832d9add059ebf1,0x79927a77407697a5,0x80cc6cb7513cf800,0x15028210000415,0x415002a050420151,0x49b10f5121544855,0xb4576a368ec168d,0xa880c876969e490d,0x80c060324041065a,0xc06620c06030198,0x9b0166c04d0980c9,0x75c7ae380d165bae,0x380f901e03c07697] := by decide +kernel
theorem a8 : Q 64 [0x12,0x49206449252442c2,0x50a494d205450942,0x925336454c255301,0x85d15ba8ba3bc510,0x190dd303ba857509,0x9209109e948a5b01,0x80a8847820aa0828,0x20a06604560f20a2,0xbacd441e412ff82,0x7df000a000224280,0x552b40a004908e,0x85028102140a0a42,0x124564a0fc944975,0xda8f24324fae9249,0x32284a1524a4885,0x481514250a494cd9,0x1530954c05d15ba8,0xba3bc510190dd2fb,0xba88140a05028004,0x80140a290aa240a,0x89028140a150aa24,0xa8902810200a421,0x409159283725125d,0x76a3c90c92f7a492,0x40c8a12854929221,0x5205450942925336,0x454c25520e30ba2b,0x7505eebaf1440643,0x74bcee9ffc514516,0x9171149145169549,0x1491551711491426,0xb2698992a98c568,0x2740f98dd6f34792,0x198cbbe924903228,0x4a1524a488584a14,0x929a40a88d915309,0x54c05d15ba8ba3bc,0x510190dd2ebba817] := by decide +kernel
theorem a9 : Q 72 [0x1b686174bdee19ed,0xb0cf33b43bdca37d,0xb6c36f70cd919a8b,0xd44fa1c33da1959c,0x33673331765264b4,0x51499cd267349a27,0xd268f24350f9aca8,0x5cd64d6541e6b2a0,0x7359a4df53fe9f73,0x53de9e7653beca75,0xd9a539e9c74dfa6d,0xd9659659198cd94b,0xbb2cd2c8cd999ba5,0x5d29ecb34b29afd1,0x92d144e68b487a25,0xd1479c9a69d33fb6,0x19c2d32fa1db6c33,0xc0ec98fd0edb6c26,0x19e870cfd89e8761,0x9ec3364663307038,0x829325a28a4f9498,0xed2688f49a203218,0x20b269a09a1304d0,0x6134260c298734d0,0x52fe68268309a130,0x6109c4cd64d6594b,0xb826d2c8cc271337,0xd099a133426684c2,0x742737d2d92d144e,0x7d32da41cb6896c8,0x65b4b7cb3dd98bf2,0xc26e84dd09d09dd4,0xb3f2ecbf41709a57,0xc272cfa1384e62e9,0x574a7e21398bd09c,0x2613acf92d144e63,0xba73a1df921d67d1,0x4164d37d0613413,0x42609a130528e69b,0xe8309a09a09a0b29,0x3f06135935964137,0xd37d342669a13099,0x6c968a2734596f92,0xda1bcb6896f9a694,0x986c36aba6561b55,0xd25ba416aba62693,0x70d86d25f4a49c37,0x496e905a34ead269,0x1f49a45c3693487a,0x4da734f49a25b483,0x86d565ba7396c37e,0x355983c16ab2da28,0xff95a3dd1deab473,0xcad1bf2b79cad1ae,0x8cf55a31d17e8b74,0x57a29d5689f44ba2,0x3d10e87f99fa1dd0,0xdeab327a19de685f] := by decide +kernel
theorem a10 : Q 80 [0x343bddb,0x7bb6dee376f77bbd,0xde9aab7d0e557c3b,0x6c329bf6d8dc6e37,0x96686e761b39a288,0x6ce61b46786d1e48,0x7b6db6f743bdc6ed,0xb43eede8db652fe1,0x9ec9efc6edeef404,0xf7a6d97cd0d92c36,0x89cc761b49786d10,0xda3c90f43a1d0edb,0x43b4381d867bd042,0x7a1caa7da1f761a1,0xca67db279f0297fc,0xd05c1a4974aa7e9,0x44e63ba524f4a3c9,0xf43a1d0edb6d0e0,0x7654bef77ba10427,0xa1ca8fdbdda19468,0x76d93bf81c0cb3c1,0xa4974a34a2731dd2,0x8c7a51e486000000,0x9834141310800000,0xc348003215206669,0xa8263d34266aa47a,0x5b25a289cc765b45,0xf96d12d90cb68e86,0x1543e876db6d0e06,0x1da153fa9df43bdd,0xe87d89e876537ed,0xed0830d3b6c9d78,0xc3814af83492e9e,0x6944e63ba516f4a3,0xcf3b6db619e870cf,0x1bb6d94cf94bfa1d,0x86c3319ec33671bb,0x7bbd14e199a13352,0x64b451498ed2691f,0x49a95d26896e7ffb,0x686174bdee19edb0,0xcf33b43bdca4fdb6,0xc33233523a8ff438,0x6633d99c33673331,0x765264b451499cd2,0x67349a45d268f243] := by decide +kernel
theorem a11 : Q 88 [0x92436,0x305071828324041,0x60a09305c4a60c5,0xa38301c6024c1712,0x9830d3416684cda4,0xd34260838aa0920e,0x2ad4c064b45101f4,0xcb6880c860359f80,0xcc4f6dad30582de7,0x696edc5e76caf179,0xda5359b82c17696e,0xdc565f6ac9f146dd,0x582da6b1f69e2f36,0x9ac5cd66369a0cb7,0x78f2de2f3a582d56,0xb41ccf140782d57,0x898cb68e2f379e86,0x1db6d0e055efb6da,0x1da11b2b7f7bbdd0,0xef742027a1db650f,0xe07032cf0699dd28,0xd289cc774a3fe947,0x921edbd19e85ec33,0x85abff32aefdb7b9,0x5bfa1db61b619ec3,0x36542fb0cf43bdd0,0x8a70cd9cccc5d949,0xced145263b49d5fd,0x268f749a3c90f43b,0xddeef77bec4f7a6f,0xab0f583e876de8cf,0x6dee376573edb61b,0x6d8dc6e3796686ce,0x61b25a2886ce61b4,0x7786d1e4870c2335,0x7ffbec213855afef,0xb0fb084e1198cfd1,0x9a83c6613f427427,0x9aac968a2731daa,0xd1ceab4792182af7,0x595779a682684c1,0x6109ab3cd341341,0x34184d098309ac9a,0xcb2a0704da59199a,0x6fa684cdf4d099a1,0x3342613a139be96c,0x968a2731d96d1be5,0xb44b6432dd6f6d95,0xcf95bfa1db2b5f2b,0x3f6557c3b2a9f654,0x78db293f651ba7fd,0x3efb297f43bdd08a,0x558eabf4c3e61a59,0xd28fa39da289cc76,0x8a293746ba28f243] := by decide +kernel
theorem a12 : Q 96 [0x2490,0xd80ab0507180c901,0x41560a0c060301c,0x60a0c061b4c059b8,0xc04d0982482a8248,0x20325a2880d165b4,0x407c80f901995c00,0x180002e7c0c171,0xe00142dfc60b5700,0x5015010215384304,0xe7c2190ad22ba691,0x4b3748f243464700,0x28140810000150,0x435140a05020402a,0x2944815123516266,0xa43d40915928923b,0x25105a3c90c931f8,0x140a15000540212a,0xa050710285cf80,0x10552a005bb84a80,0x68ce0a10a545a2bb,0x572f6a2731dda8f2,0x43b4c6e00000a41a,0x1522100054040001,0x90a9033341a13355,0x23d548f4164b05a2,0x731d82d65e0b44b6,0x4305a3a1d0e876db,0x5da1c0ec33deed7d,0x89e8743ee8404f43,0x971fb6beed86876b,0xb65b3e0568f81a0b,0x8348ae95c3d289cc,0x774ac9e947921b32,0x32ca0c9ab7f8b774,0x195b7b2b67900659,0x641c620490c86d96,0x69be996416596552,0xc819acc968a2b345,0xacd63eb345667b59,0xad7d6662fdb43bdc,0x33db619e676877b9,0x6afb6d86dafafbc3,0x3d2fb866cad3f43b,0x519ed99c33673331,0x765262b451499cd2,0x67349ac5d268f243] := by decide +kernel
theorem a13 : Q 104 [0xa2b01c0a00004,0x142005157fe05448,0x1400204008100694,0x8430122b27925124,0x776a389ec9097a04,0x1001051a0da42141,0x3426a02bf7068a01,0x3415e78401041349,0x66a26a2731d9bc9a,0x89bc9a127497de90,0x492f9d240b085468,0x2d44921402a24040,0x80612e731188b9c,0x9a8ce6047d240249,0x428429a0c4804a2,0x9214200a82b8bdf,0x88c75ce4d461ee19,0xbd240b48542b2a02,0xd4497ae90a858bcf,0x8a28c82e21628ab2,0xbb798a05c250ac82,0xd46527f21ac568a2,0x6b459ad78e8a26b3,0xd9ac21e966033590,0x19651abbf0196576,0xe10acb2baf519659,0x5834d35048d6566,0x4b451599cd667359,0xf2b345667b59841d,0x249206450942a494,0x910b0942a40a8a12,0x8536454c255301c6,0x120e2e8add45d75e,0x2880c86e999dd5d3,0x8140a05000102005,0x28a42a8902a240a,0x5015080a8900408,0x29085024564a24a,0x248eed479219265f] := by decide +kernel
theorem a14 : Q 112 [0x1451,0x5062d22e229228a2,0xaaa92c2f245a45c4,0xa6292284c276d313,0x2553192d144c63b7,0x9a3c90cc616f9659,0x65f65865c6596586,0x1865565f65865c65,0xf7d8984c278c2cb2,0x5a28b2c76ab4596c,0x27e486904285183e,0x29208508580c51,0x208200c15c462307,0x73935187b815f028,0x280298a94000281,0x4049002814081014,0x8a66281689029a90,0xf5424964a248ec9a,0xd82d13590c90aba6,0xfa4d3490a683124,0x90b018a240b5198a,0x288536d361a1390d,0x64b451358ecd6432,0xda26b9a39ac29e92,0x12402fdd24bd70b,0xbf88214216030260,0xbc482094782b88c1,0xdc46728a30f7028e,0x920124c0f08586c5,0x1240241040d82b87,0x388c45ce59461ee0,0x4fc0000a05022400,0x5485400a050204,0x2a2944a05a240a6,0xa43d50915928923b,0x25105a25b2192137] := by decide +kernel
theorem a15 : Q 120 [0x124c633,0x1c6024c141919af,0x16678301260b8b3,0x1c180c060a1b0718,0x2e2530633238092c,0xb2fc16569e082a82,0x482a80c568a20345,0xa2880cf60365b80c,0xcee2311822302304,0x4623657a0231673e,0x2311b23d8be808c5,0x119a230713414692,0x8471b341418739f4,0xb3a5d895862b61a2,0xc31db0d161a3c90d,0x868da1c34f24d9c1,0x188c180ece030462,0x306520ca3388d95e,0x2306325c1266cc18,0xc8762bc0447b3044,0x60820832cfa078ae,0x81e8d03d1398ef92,0x1d03d1b3b867c106,0x6082080594ec9f0,0x4d00d26826c0592e,0xc80114163fa40b0,0xbc1008295f050225,0x34966f26a2731d9a,0x89bc9a89a1970281,0x40a0500081002814,0x5215988151205028,0x142a159681512050,0x2240105085024564,0xa24a248eed479219,0x218f145145a45c45,0x245145a55c45245a,0x45c41648a1309934,0xc4c954c64b451318,0xede68f24331861d9,0x64d34d66323d90ec,0xb1fcd63bb2c6f063,0x38b2818ce2c83596,0x416cb295765904d2,0x4167135905907159,0x92d145668b59a2b3,0xe566c6759a2b30bf,0x88cd66466b26b26b,0x3233593446c5f359,0x11b15d9627b11d91,0x1c8d99cfb2cb2c8b,0x236596590582d966,0x66f4df4a7b2ce323,0x29b2cb2ccc5e82e2,0xb451a0b9ce82e8b0,0xfd86f41746a7e177] := by decide +kernel
theorem a16 : Q 128 [0x4a3612687849341c,0x1521402104850a2,0x8810824108a0ae73,0x1187383b0519cc0f,0x7800500010214002,0x80aa00500202a149,0x400a4214282456,0x4b3fc94491dda8f2,0xdb259de924902a28,0x4a1524a288525205,0x4449b22a612a98a1,0x20e2e8add45d1de2,0x880c86e9a7dd440a,0x502800081002814,0x2a15448151205028,0x101512008100521,0xa048ac967b92892,0x3bb51e5b649a5c92,0x492416480c974974,0xc6494c926db5d25d,0x259deea24eaed240,0x64ba4a0cc6e98e96,0x5b35ba0b55e2f325,0x6edae98ed45d319,0x8c00281400204001,0x40550405028142a1,0x5448151205020401,0x48428122b2512512,0x4776a3c90c934780,0xa05004080028a0,0x337d04050058cd70,0x24ce744811a416a,0xe8122b26c64bac9b,0x1d8ec737faa39268,0x7000000028028028,0x81001500337c0003,0x33c0084790ad2291,0x47347348f243467f] := by decide +kernel
theorem a17 : Q 136 [0x12,0x49109263195bb831,0x24882c8e6f88416,0x2049cfa6f3ad9e4,0x42804560b99c1441,0x45a28827b05aae09,0xabd991965935cbf1,0xcaecb93d9723c808,0x29907180b2cb20b6,0x4124165965664b45,0x159a2d66e3f59a2b,0x33dacdb4eb310fb8,0xdcd65c5e6b229a2b,0x2e2735970f9ac9ae,0x177079ac8ae076ff,0xb2df765bdecb79d9,0x5b22b38b2cb21b6,0x5965bbf894d905b2,0x4b21b64160b659c5,0x94d7b2ce8c968a27,0x345b75db9e8a3c9e,0xcd4e21704104060a,0xcc1340609a030713,0x4134060e20b71c13,0x5b7e682680c16db8,0xdb5e6826a233441,0xc4d04175d3413406,0x5b4566c3f04d01ac,0xdb4e6acd34eb3441,0x359a69a030198cd0,0x19a033406680db3f,0x89adb2f8b63f101b,0x61f101e20347129b,0x5fdaef8b5bdace03,0x6af80daaed4f45a8,0xe8e330f019ac066b,0x9998c066b01a2d3f,0x633b0dcd6035afa6,0x7da6ef335b4bc060,0x30198d9603440663,0x14514555a4e4b43c,0x9145152629ac5245,0x498a8335a0cc6292,0x2a0c06d325269972,0x55451cda8f363b45,0x1e4879b103800502,0x80040800280d1748,0x5405028142a1544a,0x683a240a00b09080,0xa0a4131e8122b251,0x25124768a3c90c90,0xff8000693800347c,0x14081001a2e0010,0x54200013215a452,0x2b943b48824341f7] := by decide +kernel
theorem a18 : Q 144 [0x830140134,0x1401541803299641,0x8812647b38323d7d,0x34566a26a2d6689,0xa89a7b35ade6899e,0x47abbd3de8ef3f41,0xe6f318f2f0718812,0x4395dbfe0addde4e,0xf1f78b9a0bc1d077,0x7bb5c011b21d8ae9,0xbee9df43462b4514,0x51399cd14793db6f,0xdace6bf12fc8f0f9,0x24123bfe3301923c,0x1e03041620c7f4de,0xf4ebc008ac1e4144,0x145a2883c82d5f04,0x4ae9249032128589,0x24a489205446c84a,0xa62a603094aba2b7,0x5174778a20321ba8,0xba24f92492091dff,0x172b8301923bde0,0x2eef0640490624c4,0xf4e4f4e7c008ac17,0x73828828b45104f6,0xb6dc11238140a05,0x281401050801457,0x6f8142a1bff3102a,0x240a05140a150ed7,0x848151205022418e,0xe904e3c048ac9767,0x9289273451e4f648,0x8fe498c66038c071,0x828323b1e02ebf06,0x3019092418cb11e,0x24b2e470594df82,0x83882a80c56eb77,0x5780d16e37180cf6,0x36d780c46e28a2b,0xa9c574f8b8ba5c52,0x4515d1e2aae87c45,0x2455417882c9158d,0xe0b256de9b7c55b8,0x78adcfee77ab7a2d,0xc6e39539ecd6e22f] := by decide +kernel
theorem a19 : Q 152 [0x51,0x45298a1b17114914,0x57f78aabf9c97efb,0xf5c914362e2294c9,0x1646ddf0586d44e4,0xaa6315a2898ce68a,0x2fcf9e798c54f248,0xbebd08f57420b24,0x7c7c04d062049105,0x600234e3750fa00,0x8ac144144139a288,0x27b05b3e08a7e465,0xf8f01c406fa780c1,0x710647c7c05e9e0c,0x60b8ba9c180c060,0xa1b060b894c18cc8,0xe02cb8bc16542e08,0x2082a80c568a203a,0x57a2880cf6036cb8,0xc52ecacdf8f1965,0x7c3bd1c18832e9f,0x600ca659713b2ca,0x83d966471024b31f,0x7e0b31f6e82cc968,0xa2b345acd159a2b3,0x3dacdb1eb3147c7d,0x7c989adf4f1980c1,0x710647bfc05e7e0c,0x60b8ba5c180c060,0xa1b06332364165c3,0xe0b2a07041c71298,0x20820aa0325a2880,0xd168a2039a380db0,0xe03143a49240c892,0x4a484a14929c4903,0x2236425531530184,0xa55d15ba8ba3bc51,0x190dd7cfba27f92,0x48848f1f420b0182,0x30164151f2e8124,0x41418234e174ffa0,0x8ac144139828a28,0x827b05afe089de48,0xf8f8f8780bdfe030,0x50602f2778b83018,0x2bbdc18e6f05eee0,0xc8dbdbc182bbfddb,0xe0c647b17e02e5f7,0x782b7f4fb820820,0xaba315a28a28a28f,0x27b6e3b5dcd8e26f] := by decide +kernel
theorem a20 : Q 160 [0x12490a853,0x5405a89242a16031,0xb1205a16320b80b,0x511b4a05c250a682,0xd4342721ac968a26,0xb459af92da26be4d,0x62e7d75d75d75f75,0x5ebaebaeb2c22eb,0xaeb28cc17acbec4c,0x5d4261b418ad1450,0x63b41c0fd568f243,0x1451455552604e48,0xa28b48a6b1491526,0x29ac52450180eda6,0x964aa8a39bdde6c7,0x731f47921e6c5ae0,0x140a00102000a02,0xa82028140a150aa2,0x40a8902810200a42,0x140915928928923b,0xb51e48648b3c0028,0x140a008100051408,0x17a080b0580bbfbc,0x202854250374046b,0xbf4146e8122b2512,0x4764a28a3cde5c91,0x638000540002a00a,0xa20400540102f0,0x807bf9c200011a,0xc8569148a39a39a4,0x7921a15f80280204,0xe000203e00a00a00,0x40002800202401c2,0x2c856b948a39a3,0x9a4672856f24c633,0x1c60a0e30506480,0xbc0601e0ab200e09,0x305c5ffe0c66038c,0x14360e305c4a60c6,0x646caebd909b2bb7,0x65951782482a8248,0x2a80c968a20345a2,0x880f901bfdc062af] := by decide +kernel
theorem a21 : Q 168 [0xa05004085000a,0x280b9f4001639bc2,0x140a02509f429227,0x3e905c7a14122b26,0xde4bac94514796d,0x926ff028b0970000,0x414214014529802,0x8b08f002149000a0,0x2b05c40112140290,0x86211c122b279260,0xce4baed479e4937b,0x8005000102140002,0xa801400801021402,0x90850a09159305f2,0x5124776a3c90c945,0x2492054254252494,0x4902a12a128d9145,0x144aba2b76e8eeba,0xf1b7f80db6e9c9dd,0xb7fa25128949240a,0x84a84a15128940b5,0x6c75128949444c25,0xd4293ab481509509,0x429b22a65aa984a8,0x4a56124a24c21c92,0x49059307f25d83b9,0x2ebcc9299306f26d,0xb5d260ceec17ee8e,0x493ab82bda4b99c9,0x759fe4ba6325075b,0xf5efba0b5c3e2f30,0x5c13dd41fdae98ed,0x45d4608e05028140,0x4080140a150aa2,0x40a8902814054202,0xa004080290850245,0x64a24a248eed4792,0x1922f70290000150,0xa802a00000508,0x19242ac3542b5ca,0x450ed229107942ef] := by decide +kernel
theorem a22 : Q 176 [0x22524902a289,0x129289206442c524,0x54c5482a255d25bb,0xcba8bc6d1e03e5db,0x47bb5cf492481512,0x494510a4a40a8a12,0x8536454c25531425,0x2ae8add45d1de288,0xc86e9d1dd440000,0xa05148342000142a,0x15082108140a0321,0x37102a247b4c4cd,0x99a891ea00b2582,0xd1398ec16882d12d,0x90c1673f000002a0,0x5055080000540a0a,0xa105400a8141880a,0x40a6c43d44854184,0x5a4bb51b5160b46d,0xe407cda737005000,0x90b70850000aa005,0x202a1490040850,0xa42142824564c21,0xc944975da8f2db24,0xe3f204e490b78249,0xd041105409220b0,0x415082c062110201,0x82214024b060fe0a,0x20bacd4416d835b0,0x4e2e00a050001000,0x2a80140080a8524,0x102140290850a09,0x159307725124776a,0x3c90c9857a49240c,0x84a162492905c612,0x8524a71240a84a16,0x2364b553104e02ac,0x252ae8add45d7596,0xd10190dd853ba70f] := by decide +kernel
theorem a23 : Q 184 [0x516,0x27e05000020a1014,0x8151205005015829,0x280a044802908602,0x4564f24a24c4ded4,0x79e491c380050281,0x40a04142005028a0,0x5028b0e7021af020,0x28540b1dfe854481,0x42a225f314d07448,0x1594e9053fc048ac,0x94493993127451e4,0xf648dfc514516916,0x23f11714914515d1,0xeaab0cf85f8a48b0,0x8f5621eeff883922,0xb27d7ce4d2a77427,0xaba315a28c3fe1ee,0x8a3c9eceae377492,0x481514250a925144,0x2930942925348151,0x4250a6c8a984aa62,0x5612957456ea2eba,0xf144064374e9eec3,0xbc0028028020a100,0x28b0e7000b05c420,0x28145002004481a9,0x537c048ac9ab793,0x2a72516e371e32a7,0x246de0055586f800,0x2a0154201514a600,0x14156d082a1586bc,0x33c05690800f0788,0x2c970508411692e,0xd46de4e63bb51e79,0xb46cf2431e450412,0x42fd1b2491020a8a,0x205404182004560f,0x20a208ecd441e414,0x411af81400001050,0x8014008000200448,0x40508602456490c9,0x4491dda8e2893627] := by decide +kernel
theorem a24 : Q 192 [0x249240c8924a4162,0x48150942c46c84aa,0x6209c0612957456e,0xa2e8ecb6880c86ea,0x2e8f3d2490481912,0x4802802a12021057,0x1188c1dc44d21c46,0xf1c0000a0514834,0x1400028542a1034a,0x50280c840dc4d0,0x5a2452684cd43d46,0x82c960b44e63b05a,0x20b44b643058efc0,0xa050281452059147,0x2a240a05028140a,0x290acc40a8902800,0x2b0202811200a421,0x409d1935b2512477,0x6a3c90c91d781458,0x9f81452054481400,0x828400140560a4,0xa02811200a421809,0xe4951928923bb51e,0x792474e28a28b4ab,0x147149145169561b,0xf0c71491612f48af,0xf8d922c0d7de4d2,0xa87255ada8d144e6,0x3b451e48675f1cfc,0x914792092447e1b0,0x190180c122881408,0x20c10024b0790510,0x4766a20f20d6c11c,0xb8140a0500500200,0x51622e0015014014,0x560a10140890041,0x4218092592432512,0x4776a35bc239238f] := by decide +kernel
theorem a25 : Q 200 [0x28140a040800281,0x40a0208002cc4202,0x8542a8902a240aca,0x4152e8122b251247,0x64a28a26b219240f,0x1500000469e33e1,0x5810022ee0011,0xe42b47348a451cd2,0x3c90d101e4041008,0x90022820c5bc1040,0x2aa00aaf2f401041,0x76601081a4b3513,0x51398ecd44d219a8,0x9a3ff92436030507,0x1828324341060b68,0x24c17129830180e3,0x1260a0c34d099a1,0x336904d09820aa09,0x20aa0325a2880c76,0x5b44064301a2031f,0xba49240a8a128549,0x28a2161285481514,0x250a6c8a984aa628,0x4a55d15ba8ba3bc5,0x10190dd3b7ba8800,0x58100229e0,0x2080793801440479,0xad229143b48a479,0x21a1f3800465c463,0xc08c388bf84008bb,0x8b16f082e7c0817b,0xc7de2e1066f85428,0xb3c57d011b2bd7ee,0x82a3d0d1cbdd144e,0x63b451451e486767,0x1ef8000000140140,0x54455c2000a20400,0x8a78004790ad1cd2,0x29147348f24343d7] := by decide +kernel
theorem a26 : Q 208 [0x6baebaebafba84,0xf5d75d75961175d7,0x59757afebefb1317,0x50984d562b451398,0xed571df55a3c90c0,0x140a001604c20281,0x40a05028a42b3102,0xa240a00082004080,0x29085027464a24a2,0x48eed4426432488e,0xa0054031bf0800,0x8415118f0155420,0xaa003d5c200ecc14,0x2142d15da8da89cc,0x776a3c90ed21f802,0x800011c78db80050,0x50058100008c780,0x7a78010404790a,0xd229143b557f48f2,0x4344370050050150,0x2a0475e39e10000,0x1440801197000,0x8f239a25a45228e6,0x91e486885e00a150,0x238e010800084151,0x1870155420aa003d,0x1c200ecc142142d2,0x5da8da89cc776a3c,0x90ed213c04270106,0x37f1b7040320220a,0x83880550418bf82,0x805540155e7e802,0x820ecc021034966,0xa26a2731d9a89a43,0x36b66907c0000000,0xb0200011af0000f3,0x70020808f215a452,0x28769148f2434417] := by decide +kernel
theorem a27 : Q 216 [0x1249243f,0x4922fe109202f7f,0x420b01041523fe81,0x2548d83108c2b3c2,0x92c14411d828a2,0x8824306b60923c00,0x46bc00000058,0x1001eee0055485d0,0x11ac8569148a1da4,0x523c90d121c00281,0x400a80420050a801,0x5082005028388151,0x2150a864200e20a2,0x44285a2bb51b5139,0x8eed440643b48fe9,0x46c249009459d240,0x509b0825236a485d,0x4b620ac75057119c,0xc1dc451467308ee9,0x28dc83e40e854815,0x23fea242a152b648,0xafcb54509f510715,0xdbe8504268584a16,0x281bc7cbbdbd44ce,0x705305e02abf96cd,0x18ad1479e4e63b45,0x1e793bb91be498c6,0x6038c04982832479,0xe03157060b8824c1,0x71873830180c141c,0x60a0c6647012598f,0xb82caadc10412415,0x4062b45101a2d144,0x67b01c7bc0645f0,0x5000a0081000591,0xe7080a0453d04050,0x12404690557a048a,0xc91d928928a28f24,0x32655e92485429aa,0x2d4492150b01b61,0x2a240b42c510b11b,0x4a05c250a684d434,0x2721ac968a26b459,0xaf92da26be4d6457] := by decide +kernel
theorem a28 : Q 224 [0x9,0x24f93135c91e1b01,0x92020830180c0603,0x8c06030d869a09a1,0x30410410192d1ac3,0x80ed9e5b97f80edd,0xe035180e5fe05028,0x140004080140a290,0xaa240a8902814008,0xa89004080290850,0x24564c8fc94491dd,0xa8f24324f1e49249,0x20b24064ba494cc6,0xe98ed64936dae92e,0x930af75127576920,0x325d25d3192832d9,0xadd05aaf17992837,0x6d74c76a2e98cc60,0xa05028004080002,0xa82028140a150aa2,0x40a8902810200a42,0x140915928928923b,0xb51e48649e1e490d,0x80c141c60a0c9010,0x4182824c14180c07,0x1809305061b01668,0x4cda413426082a82,0x482a80c968a20375,0x96d10190c075b019,0xdfc0140160b23791,0x78405000a0081002,0x32e8202809202348,0x2b9d024764dadc9c,0x5938bc5e2e8fe432,0x652e000281243e10,0x50231e8202802c,0x7c784050a85512a4,0x4e890288d20adf40,0x915928923b251451,0xe4864927c0000000,0x8c3800500002be1c,0x1501500540a182,0xb5c46961aa25a450,0xed229148f2434497] := by decide +kernel
theorem a29 : Q 232 [0x4921b040602108,0x2c90104110540922,0xa0c882040210074,0x60a20a208ecd4412,0x1835b04a4f2020c6,0xfc18283050983216,0xf243f0104182c97c,0x182c51e4ae0c0602,0xfaf80c061b183e69,0xa09aaf7041541051,0x45144e63b451e487,0x5b519e5ca3f26324,0x3f018db830506030,0x186b04d6037d3c06,0xa6b061ac180c14d,0x60c14d683062ce34,0xd672df5982b35778,0x20aa0828a33ef1dc,0xfbfd68a33ef21cfb,0xd473ef28bc914792,0x4e0921a08220a0c,0x80822024c8920402,0x1004960d6c14411d,0x9a8824306b60943c,0xa2c95c0a0514000,0x4080140a290acc40,0xa890280280ac2420,0x2811200a42140925,0x935b25124776a3c9,0xc92838000140a29,0x682800050a80814,0xa05019081b89a0,0xb448a4db4d43d468,0x2c960b44e63b05d6,0xc16896c860b27f80,0x28140a001249e100,0x550150140a050a,0x8551205448140810,0x5210a048ac94494,0x491dda8f243249de,0x28a28b48b894e48e,0x29228a2aaae22922,0xaa2e2292284c164d,0x313c55318ad144c7,0x4af79a3c9ecc64e7] := by decide +kernel
theorem a30 : Q 240 [0x124c4,0xd71980e305071828,0x3248de031d704982,0x824c14180c071828,0x38c1418cc8e02d90,0x9b32770595878248,0x2a82482a80c968a2,0x345a2880f901d6c,0x656714514a68314,0x362e229228b22f15,0x58e7922922aa2e22,0x922c8e4de486d60e,0x4aa6325a2898ce68,0xa35b9a398cabe006,0xc00238e020800930,0x549acdf8e104980,0x2d200b4a0d04166b,0x342169357face5be,0xb342168228d3bc77,0x4eff5d3bd1a77a3c,0x90e9de557028140a,0x20400a0514856,0x6205448140a02a10,0x1500204014842812,0x4b25125124776a3c,0x90c92a7a492150a6,0x83016a2490a8580c,0x51205a1628a23694,0xb84a14d05a8684e,0x43592d144d68b35f,0x25b44d67b35951f5,0xd75d75d7d8427aeb,0xaebacb08baebafba,0xbedf5f7d8984f509,0x84d564b451398ed5,0x726755a3c90c0140,0xa050008100005504,0x5028142a1544815,0x1205020401484281,0x22b25125124776a3,0xc90c929bc921b018,0x2838c14192020830,0x504982830180e301,0x260a0c34d059a133,0x6904d09820aa0920,0xaa0325a2880c765b,0x44064301d6c0652f] := by decide +kernel
theorem a31 : R 248 6 (p [0x5028000540210028,0x540a0507102a242a,0x54208006840174,0x142142d15da8da89,0xcc776a21321da597,0x28b257028000105,0x92f8400a05028b28,0x7028a40a89028002,0xb05080a044802908,0x6024564f24a248ee,0xd479e492c7c93fc9,0xd80c141c60a0c90,0x104182824c14180c,0x71809305061b026,0x684cda413426082a,0x82482a80c968a203,0x1d96d10190c075b0,0x195fc00249fc2000,0x820000820040802,0x9085024564a24d1d,0xc91ddb6c7be790c9,0xa3b8140a05000102,0x5028540a8902a2,0x40a0500202a00408,0x29085024564d5fc,0x94491dda8f24324a,0xee00a05028004080,0x280aa080a050285,0x42a8902a240a0408,0x29085024564a24a,0x248eed479219256f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (s a31))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 254 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0xebc26d30,0x5b4ce9c16532d84c,0xd673e0b3582ce5ce,0x3cb670e0b37f2d9b,0xb96cdbcd66ced335,0xf69a0cd66ae6b699,0xada66b34f69a0cb6,0xf3799acb64ae6b35,0xe8c968a27345f3ca,0x28f27b13702f2492,0x4905920325d25d31,0x925324905daedae9,0x2e98c9347b5a6032,0x5d25d3192832d9ac,0x16ab31ba0b74c603,0x33fb58ad146d63b8,0xff47921dac4bed68,0xd34a4c361b55d253,0xdaae92dd20b55d3,0x133370d86ccbe932,0x70dd25ba41663f49,0x8ba4d06934186d26,0x61e9305aad2660e5,0xb2ff0da0cb749e5b,0x5aacc60b1ef0df8,0xdfdc968a273e9bfb,0x97bbfba3ccb3bfb8,0x93977c4cb9cb7fc7,0x13f196bc4cb3e265,0x8e57e56e55fe32a7,0x29f29728f287f193,0xf93b937933f8e69c,0x97c95f464b451398,0xec93c91d14792192,0x492482c901e2e92e,0x91f9253249b6d748,0xddd248bdd2272487,0xc85c83ed24064ba4,0xba40e4a0c7fc7dcb,0x66b74163dee98c16,0x3ce031c7a5e8c568,0xa27375a28f243117,0x10f1df1d75555550,0xdab4b2d52980d96a,0xdaaaaa86e9a473d5,0x2980d5b5549ab4b2,0xd54180d5b550daad,0x54196cd60b0df8c0,0x638f4b88725a28c4,0x3a2dfdd1887e79e6,0x21c41c6fcc79b31b,0xfb98c6dcc76b1af3,0x18d3dae2dcc688cf,0x98dfdc65c63c61c5,0xfc5dc5bc59c57d11,0x57d5c43e6c53f376,0xb147cd89fdae2df3,0x68df389bdac4bdfd,0xc49e3fd1cd88f88b,0x887c43883dae1dc3,0xfd10f70ef0e70df0,0xd70cf0c70bf0b70a,0xf0a709f09708f087,0x7f07706f06705f0,0x5704f04703f03702,0xf02701f01700f007] := by decide +kernel
theorem a1 : Q 8 [0x5958a5,0x31567c5145a45597,0x14958f145418a53a,0x556a99392b0e294c,0x557f155549155dc9,0x56f56754547f1494,0x3716c7cd9c9a4c5c,0x922f57462b55f557,0x45139bad14796d8b,0x78b3aaaaaa86d5a5,0x96a94c06adaaaaad,0x34d2cb5553ed547b,0x5549a0d960349daa,0x96cd7686fc7698cd,0x6a7f698d599a0d4d,0xed49c438ad14621c,0x76fee8c43a3c90e2,0x1c19c514541d4ba9,0x78a5315062a4c535,0x8a48a2a938a53154,0x7c55545c950f2453,0x5a0d41d3fc541926,0x315069341b2cd62a,0xc91611cd5da6932,0x7f255cd8ad147367,0x3cd9cd147921e6c1,0x7d3df135a77e29cf,0x880d37f101a6be25,0x301e299e98f8a5fa,0x5b80d2bc0694e93e,0x92e91e90e0347f01,0x9acd6833180cd679,0xe78e6b0198d1dd1b,0xc0661e4ee030180c,0x81c06cbd18ad144e,0x68b451e4f68ce8be,0x29e0ae28a2a0ea5d,0x15c5298a2a4c5358,0xa48a2a278a531455,0x511c943f24549aac,0x5419263150693150,0x66b4198c91506036,0x9929326f255cd8ad,0x14737ce6c768a3c9,0xf3609e4924920b2,0x4064ba4ba6324a64,0x936dae92e9286eea,0x179284f692032494,0x198cb66b7416ab74,0xc60b55bb6ba40f6b,0x2ed62b451b58ee3f,0xd1e5b76b147b5a0f,0x8a28a8314a62a0c5,0x498a6b1491454171,0x4a62a078aaa03922,0x922aacb15066b3ff,0x1506a8a6b15064a0,0xcc708ed3252660e4,0xab9b15a28e6ce79b,0x39a28f27bcd89fc0,0xc2708f232d84cb61,0x32dc5384ca65b099,0xfbc8cb7033ef2d9f,0x396cc7033df8a73d,0x72dd8f96e11cf3cf,0x1c065b31c23a0e29,0xcefcb708e5b79bcc,0xb65b9a7a4f25f2d9,0x6cb6632dd03b2ced,0xec5c968a2731dd8b,0xa3c90ec5d1be7037] := by decide +kernel
theorem a2 : Q 16 [0xae4e294,0xc5418a53a556294f,0x171f14a628a28b48,0xb88a494cc628aaaa,0x48a48aa8b88a48a1,0x305934c4c954c7a3,0x31e87a2898dd6f34,0x796d98c69c514515,0xc5c570f14a6e0e2b,0x7f8a48a2b67c47aa,0xcaec9e48a48aafea,0x8aa3e99e98e2922a,0x7aacb6f76ef2529,0xdb9db7c942f15067,0xee72e499b96392ae,0x8c568a2731da28a2,0x8f24319f0a714a62,0x94c5145298a1b171,0x149155558a53c5b5,0xc529926314a62b67,0xc47aac8e48abbe48,0xaa8b88a48b2338f2,0x43657e4aa631598c,0xe68a26339a28f27b,0x3184faaaaaa86d5a,0x556a94cb6adaaaaa,0xd32b95db4daad2ad,0x2cb550697eadaa96,0xcb60b0df8ed3196d,0xb1ed31abe355b5fd,0xa1b7f715a289cc76,0xfee8bfba3c90dfdc,0x25d56b754a6ab57a,0xad4ed3f4b4baad1e,0xadaab43b3fb3b94d,0x9bd99d537fb597d5,0x32765764f647a657,0x2b6375575ed56951,0x74b7447b501e067d,0xe6ef6d254f6d3a31,0x5a28a289cc768a3c,0x90c65c23c924924b,0x6480f1758fc929ba,0x4924dac6eb9eb8eb,0x7ee936920325d4a7,0x2506e925b2dba632,0xdb17ba5b29f7406e,0x913dacbd18ad144e,0x63b451e4868a231e,0x10e2b13b0fb0b8a5,0x3145145a4560f607,0x1491455ff5f75ef1,0x4a74aac537f2579c,0x5298a2aefd2aaeba,0xe7ae3adf922abbaa,0x3a87a57a1f9229f3,0x9b7db494b91baba3,0x15f3ca289cc768a3,0xcf230e0fe4924920,0xb24064ba4bab6e49,0x4c926db5d24956f5,0x67b490192e92ea17,0x92832d9add0598fb,0xa6305ad7bb6ba44f,0x6ad3e8c568a2731d,0xa28f24317f177451] := by decide +kernel
theorem a3 : Q 24 [0x5418a53a5562,0x94f17df14a6498c5,0x298a537d7145a45c,0x4524514555524524,0x5545c452450984c9,0xa6264aa63d198c96,0x8a2631dbcd1e4866,0x30ef14514a68349b,0xd78a6b76f1491451,0x4a62b878af9eab53,0x922922aa2a0cd69d,0xe2922a0d5658acb2,0x535c541926315070,0x8ed325265ce4ab9b,0x15a28e6c779bae74,0x51e4879b0e715f1c,0x52986d56294f129b,0xdfbdb8a5324c6294,0xc514529a0c362e22,0x9228ae2e2aad3e48,0xa48aa8b88a48b230,0x5921b2df255319cc,0xc64b451319cd1479,0x2198c37e9a526f5e,0x1ba4a6ab2dd20ba5,0xc1c361ba5a5c36ab,0xa5e9cb7482e90da4,0xc36cb49a0d39d260,0xb4996cb60b0df8d5,0x65ae5b8a72dbcf82,0xcc61bf1aade5c161,0xb7f725a289cc76fe,0xe8bfba3c90dfdc35,0xc578f14a62a0c529,0xe2f0e294c9318a53,0x145145a4a6abc452,0x4514555524524554,0x5c452450984c9a62,0x64aa63d198c568a2,0x631dbcd1e486630c,0xf77f777c4d6edf89,0x6f1c4a6e7e03c5bf,0xf12db4780d83d81c,0x6c7eeceebe03597,0x19ac069be6b01a6,0xb9ad06033596cd67,0x3e5b8a72dbab80cb,0x659e0301b2c0647e,0x365e8c968a2731d,0xa28f243add6c6dc3,0x1c574f14a6294d06,0xe8e294e9558a5324,0xc6294c5145169171,0x29b9f9228a2aaae2,0x2922aa2e2292284c,0x164d313c5531f263,0x15a2898c76f34793,0xd98c2fc924924164,0x80c924a663249b6d,0x74974958f756dc97,0x37b490192e92e98c,0x94196cd6e82d56e9,0x8c16ab76d748fed6,0x5dac568a36b1dc7f,0xa3c90ed635f6b72f] := by decide +kernel
theorem a4 : R 32 1 (p [0x529beb8a2d22bbf,0xbbb8a48a28aaaad5,0xe48a48ab3e2b878a,0x535556abf792c7e2,0xbf392b6e2cad5153,0xdc5245819d793497,0x792ae8c568a28a27,0x31da28f2431bf0f7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 33 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x838ff1ee3bc73,0x8df1ae33c638bf16,0xe2bc5389f12e23c4,0x387f0ee1bc3385f0,0xae13c2383f06e0bc,0x1381f02fa315a289,0xcc768a3c90c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [10]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17852486372795875589 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127608__k13

open PEqualNP.Outside.V_meta_127608__k13 in
theorem PEqualNP.Outside.V_meta_127608__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17852486372795875589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17852486372795875589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
