import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127392__k13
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
def target : Nat := 16339323115786006277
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
    have cert : Matrix.binateCliqueM (rootState 8 u).words 23 (rootState 8 u).bin = true := by
      change Matrix.binateCliqueM roots 23 8 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [1, 35, 51]) run (by decide +kernel)
    have two : successiveDrops target 0 [1, 35, 51] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0x7) (L 0x207) (L 0x129) (L 0x75c100) Z Z Z Z) (N (L 0x43) (L 0x183) (L 0x3288400) (L 0x1865000) Z Z Z Z) (N (L 0x338c100) (L 0x5f) (L 0x65b288) (L 0x3b34c20) Z Z Z Z) (N (L 0x93) (L 0x1820c38) (L 0x35) (L 0x7b) Z Z Z Z) (N (L 0x143) (L 0x65) (L 0xc7) (L 0x639020) Z Z Z Z) (N (L 0x9b) (L 0x6b) (L 0x659400) (L 0x2182498) Z Z Z Z) (N (L 0x14b) (L 0x111) (L 0x1258400) (L 0x339a400) Z Z Z Z) (N (L 0x67) (L 0x69b288) (L 0xd1) Z Z Z Z Z)) (N (N (L 0xb) (L 0x638c20) (L 0x323) (L 0xc38308) Z Z Z Z) (N (L 0x33) (L 0x1820c34) (L 0x34db288) (L 0x186515c) Z Z Z Z) (N (L 0x47) (L 0x99) (L 0xc24100) (L 0x3b34c38) Z Z Z Z) (N (L 0x63) (L 0x3398400) (L 0xa5) (L 0xb9) Z Z Z Z) (N (L 0x38e180) (L 0x133) (L 0xc9) (L 0x68a480) Z Z Z Z) (N (L 0xb3) (L 0xd3) (L 0x798400) (L 0x308218c) Z Z Z Z) (N (L 0x153) (L 0x193) (L 0x1258698) (L 0x339a480) Z Z Z Z) (N (L 0x121) (L 0x1a6d35c) (L 0xd9) Z Z Z Z Z)) (N (N (L 0x13) (L 0x8f) (L 0x343) (L 0x1134c20) Z Z Z Z) (N (L 0x103) (L 0x3b6d258) (L 0x1d) (L 0x1c75000) Z Z Z Z) (N (L 0x10b) (L 0xc3) (L 0xc38658) (L 0x3b6da28) Z Z Z Z) (N (L 0x3b) (L 0x3324100) (L 0x151) (L 0xf3) Z Z Z Z) (N (L 0xab) (L 0x308638) (L 0x141) (L 0xc39a28) Z Z Z Z) (N (L 0x338c308) (L 0x659000) (L 0xc38698) (L 0x30db288) Z Z Z Z) (N (L 0x1165820) (L 0x25b6ca0) (L 0x1820c24) (L 0x35df398) Z Z Z Z) (N (L 0x49) (L 0x3288100) (L 0x117) Z Z Z Z Z)) (N (N (L 0x23) (L 0x12b) (L 0x1458608) (L 0x118c100) Z Z Z Z) (N (L 0x2b) (L 0x29) (L 0xb1) (L 0x21a6ca0) Z Z Z Z) (N (L 0x203) (L 0x20b) (L 0x1459208) (L 0x3be7080) Z Z Z Z) (N (L 0x534c20) (L 0x95) (L 0x187) (L 0x10f) Z Z Z Z) (N (L 0x37) (L 0x3b6d358) (L 0x1a1) (L 0x1000124) Z Z Z Z) (N (L 0x5b) (L 0x3b6d000) (L 0x1c1) (L 0x32db080) Z Z Z Z) (N (L 0x243) (L 0x338c400) (L 0x1c7555c) (L 0x3b24c00) Z Z Z Z) (N (L 0x213) (L 0x338c300) (L 0x221) Z Z Z Z Z)) (N (N (L 0xf) (L 0xc21864) (L 0x19) (L 0x1208638) Z Z Z Z) (N (L 0x87) (L 0x283) (L 0xe1) (L 0x2498608) Z Z Z Z) (N (L 0x8b) (L 0x400124) (L 0x1a38c34) (L 0x3d) Z Z Z Z) (N (L 0x123) (L 0x1a38400) (L 0x15) (L 0x149) Z Z Z Z) (N (L 0x218c308) (L 0x658400) (L 0x1c3) (L 0x1358400) Z Z Z Z) (N (L 0x97) (L 0x39) (L 0x2a3) (L 0x3324400) Z Z Z Z) (N (L 0x147) (L 0x131) (L 0x35df38c) (L 0x3b65800) Z Z Z Z) (N (L 0x73) (L 0x3b65820) (L 0x124c28) Z Z Z Z Z)) (N (N (L 0x1b) (L 0x338e180) (L 0x31) (L 0x1259000) Z Z Z Z) (N (L 0x4b) (L 0x4d) (L 0x119) (L 0x338c124) Z Z Z Z) (N (L 0x1f) (L 0x136da28) (L 0x248218c) (L 0x6f) Z Z Z Z) (N (L 0xc38608) (L 0x308698) (L 0x2d) (L 0x173) Z Z Z Z) (N (L 0x3b65000) (L 0xbb) (L 0x40018c) (L 0x135c308) Z Z Z Z) (N (L 0x91) (L 0x3f) (L 0x659080) (L 0x338e100) Z Z Z Z) (N (L 0x69a480) (L 0x309258) (L 0x5d) (L 0x3be78a0) Z Z Z Z) (N (L 0x127) (L 0x25) (L 0x38e1a0) Z Z Z Z Z)) (N (N (L 0x17) (L 0xa9) (L 0xcb) (L 0x135c100) Z Z Z Z) (N (L 0x107) (L 0x163) (L 0x11b) (L 0x33a6180) Z Z Z Z) (N (L 0x53) (L 0x59) (L 0x3b6da38) (L 0x77) Z Z Z Z) (N (L 0xa3) (L 0x55) (L 0x61) (L 0x101058) Z Z Z Z) (N (L 0x2f) (L 0x308658) (L 0x534c28) (L 0x1a38608) Z Z Z Z) (N (L 0x57) (L 0x89) (L 0x120838c) (L 0x3398600) Z Z Z Z) (N (L 0x223) (L 0x71) (L 0x6d) Z Z Z Z Z) (N (L 0x51) (L 0x45) (L 0x38e480) Z Z Z Z Z)) (N (N (L 0x27) (L 0xa1) (L 0xe3) (L 0x138c100) Z Z Z Z) (N (L 0x83) (L 0x3b24100) (L 0x161) (L 0x3b24400) Z Z Z Z) (N (L 0x113) (L 0x124c20) (L 0x3be5000) (L 0x79) Z Z Z Z) (N (L 0xa7) (L 0x60838c) (L 0x9f) (L 0x338c20) Z Z Z Z) (N (L 0x4f) (L 0x3b6d35c) (L 0x534ca8) (L 0x1c79a28) Z Z Z Z) (N (L 0x403) (L 0xc38688) (L 0x1208698) (L 0x3398608) Z Z Z Z) (N (L 0x303) (L 0x8d) (L 0xaf) Z Z Z Z Z) (N (L 0x1a3) (L 0x69) (L 0x698400) Z Z Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xffff0000ffff) (L 0xafafafafafafafaf) (L 0xf0f05050f0f0505) (L 0x505555505055555) Z Z Z Z) (N (L 0x33333333ffffffff) (L 0x1515151515151515) (L 0xf0f05050f0f05050) (L 0xaaaaffffaaaaffff) Z Z Z Z) (N (L 0xffffff00ffffff00) (L 0xcdcdcdcd05050505) (L 0xffccffccffccffcc) (L 0xdddd5555dddd5555) Z Z Z Z) (N (L 0xc0c00000c0c00000) (L 0xffff5050ffff5050) (L 0xc0c00000c0c0) (L 0xfa00fafafa00fafa) Z Z Z Z) (N (L 0xeeeeeeeeeeeeeeee) (L 0xf0f0c0c0f0f00000) (L 0x33333f3f33333f3f) (L 0xffff555555555555) Z Z Z Z) (N (L 0x8888888888888888) (L 0xfafa0000fafa0000) (L 0xcccccfcfcccccfcf) Z Z Z Z Z) (N (L 0xfa00fa00fa00fa00) (L 0xd5d5d5d5d5d5d5d5) (L 0xf5f55555f5f55555) Z Z Z Z Z) (N (L 0xf2f2f2f2fafafafa) (L 0xffff3030fffff0f0) (L 0x5f5f00005f5f) Z Z Z Z Z)) (N (N (L 0xcccccccc00000000) (L 0xc8c8c8c8c8c8c8c8) (L 0x11111111ffffffff) (L 0x505ffff0505ffff) Z Z Z Z) (N (L 0xf0f00000f0f) (L 0x33003300ff00ff00) (L 0xfaf0faf0faf0faf0) (L 0xcc00ffffcc00ffff) Z Z Z Z) (N (L 0xaa00aa00aa00aa00) (L 0xdddddddd15151515) (L 0xfff0f0f0fff0f0f0) (L 0xddddd0d0ddddd0d0) Z Z Z Z) (N (L 0xfcfcfcfcf0f0f0f0) (L 0xffffc0c0ffffc0c0) (L 0xffff00000000) (L 0xfafafafa0000fafa) Z Z Z Z) (N (L 0xee00ee00ee00ee00) (L 0xff55ff55ff55ff55) (L 0x5555505055555050) (L 0xffffd0d0ffffd0d0) Z Z Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0x5050f0f05050f0f) (L 0xccccffffccccffff) Z Z Z Z Z) (N (L 0xffffffff) (L 0xdddddddd00000000) (L 0xff05ff05ff05ff05) Z Z Z Z Z) (N (L 0xfcfcfcfc00000000) (L 0xfffff0f0f0f0f0f0) (L 0xeeee0000eeee) Z Z Z Z Z)) (N (N (L 0xc0c0c0c0c0c0c0c0) (L 0xf5f5f5f5f5f5f5f5) (L 0x333333333f3fffff) (L 0x5555000055550000) Z Z Z Z) (N (L 0xffccffccff00ff00) (L 0xccccc0c0ccccc0c0) (L 0xfafaaaaafafaaaaa) (L 0xcccc0c0ccccc0c0c) Z Z Z Z) (N (L 0xdddddddd55555555) (L 0xff00ffffff00ffff) (L 0xffffa0a0ffffa0a0) (L 0xe0e0eeeee0e0eeee) Z Z Z Z) (N (L 0xfffffffff0f00000) (L 0xcccc0000cccc) (L 0xffffffffffff) (L 0xfcfcfcfc0000fcfc) Z Z Z Z) (N (L 0xaaaa0000aaaa) (L 0xfffff000fffff000) (L 0x55555f5f55555f5f) Z Z Z Z Z) (N (L 0xff00ff00ff00ff) (L 0x33333030fffff0f0) (L 0xddddd0d015151010) Z Z Z Z Z) (N (L 0x32323232fafafafa) (L 0xf000f0f0f000f0f0) (L 0xffffddddffff1515) Z Z Z Z Z) (N (L 0xffaaffaaffaaffaa) (L 0xffffffff05050505) (L 0xfcfc0000f0f0) Z Z Z Z Z)) (N (N (L 0x5555555555555555) (L 0xfafafafaf0f0f0f0) (L 0x4444444444444444) (L 0xa0a0afafa0a0afaf) Z Z Z Z) (N (L 0xf0f00000f0f0) (L 0xe0e0e0e0e0e0e0e0) (L 0xfcf0fcf0fcf0fcf0) (L 0xccccfcfc00000000) Z Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xffff000000000000) (L 0xffffaa00ffffaa00) (L 0xf0f0aaaaf0f0aaaa) Z Z Z Z) (N (L 0xeeeeeeeeaaaaaaaa) (L 0x30303030f0f0f0f0) (L 0x30333330f0fffff) (L 0xff00ffff00000000) Z Z Z Z) (N (L 0xfafa0000fafa) (L 0xffffffffc0c00000) (L 0xaaaaafafaaaaafaf) Z Z Z Z Z) (N (L 0xcccccccccccc0000) (L 0x333333333333ffff) (L 0xf0f0f5f5f0f0f5f5) Z Z Z Z Z) (N (L 0xc0c0ffffc0c0ffff) (L 0xf0f0f0f00000f0f0) (L 0xfffff5f5fffff5f5) Z Z Z Z Z) (N (L 0xffffaaaaffffaaaa) (L 0xfff00000fff) (L 0xfcfc0000fcfc) Z Z Z Z Z)) (N (N (L 0xfffff0f0fffff0f0) (L 0xf3f3f3f3f3f3f3f3) (L 0x5500550055005500) (L 0xaa00aaaaaa00aaaa) Z Z Z Z) (N (L 0xffffffffffff0000) (L 0xf8f8f8f8f8f8f8f8) (L 0xfcfccccc00000000) (L 0xccccfcfcccccfcfc) Z Z Z Z) (N (L 0xeaeaeaeaeaeaeaea) (L 0x30303030f0f0f0f) (L 0xffffcccc00000000) (L 0xf0f0fff0f0f0fff0) Z Z Z Z) (N (L 0xffffccccffff0000) (L 0x55555555ffffffff) (L 0x707070707070707) (L 0xff55ff00ff55ff00) Z Z Z Z) (N (L 0xaaaa0000aaaa0000) (L 0x33330000ffff) (L 0xc0c0c8c8c0c0c8c8) Z Z Z Z Z) (N (L 0xffff5555ffff5555) (L 0x7777777777777777) (L 0xf0f0fcfcf0f0fcfc) Z Z Z Z Z) (N (L 0xfafaf0f0fafaf0f0) (L 0xf5f50505f5f50505) (L 0xa0a00000a0a) Z Z Z Z Z) (N (L 0xf000f000f000f000) (L 0x555500005555) (L 0xff000000ff00) Z Z Z Z Z)) (N (N (L 0xf0f00000f0f00000) (L 0xc0c0cfcfc0c0cfcf) (L 0x5555555500000000) (L 0xaa00ff00aa00ff00) Z Z Z Z) (N (L 0x505050505050505) (L 0xffffffff0000ffff) (L 0xfcfcccccfcfccccc) (L 0xccccffff00000000) Z Z Z Z) (N (L 0x5050505050505050) (L 0xc0c0c0c0c0c0c0c) (L 0xffffccccffffcccc) (L 0xf0f0fffaf0f0fffa) Z Z Z Z) (N (L 0xfafafafa00000000) (L 0xccccffff0000ffff) (L 0x22222f2feaeaefef) (L 0xffcdffcdff05ff05) Z Z Z Z) (N (L 0xf0f0f000f0f0f000) (L 0x5050505ffffffff) (L 0xc0c0eaeac0c0eaea) Z Z Z Z Z) (N (L 0x3333ffff3333ffff) (L 0xaaaafafaaaaafafa) (L 0xf0f0fffff0f0f0f0) Z Z Z Z Z) (N (L 0xc0c0ccccc0c0cccc) (L 0xfcfcf0f0fcfcf0f0) (L 0xf0f0f0f0f0f) Z Z Z Z Z) (N (L 0xffc0ff00ffc0ff00) (L 0x3030303ffffffff) (L 0xffaa0000ffaa) Z Z Z Z Z)) (N (N (L 0xfafafafafafafafa) (L 0xfcfcccccf0f00000) (L 0xa0a0aaaaa0a0aaaa) (L 0xaaaafafa00000000) Z Z Z Z) (N (L 0x22222222aaaaaaaa) (L 0x1111111155555555) (L 0xff000000ff000000) (L 0xd0d00000d0d00000) Z Z Z Z) (N (L 0xf0f0fafaf0f0fafa) (L 0xaaaaa0a0aaaaa0a0) (L 0x50500000505) (L 0xf3f33333ffffffff) Z Z Z Z) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xd0d0d0d0d0d0d0d0) (L 0x32003200fa00fa00) (L 0xffff0a0affff0a0a) Z Z Z Z) (N (L 0xffff0f0fffff0f0f) (L 0x5555ffff5555ffff) (L 0xc0c0f0f00000f0f0) Z Z Z Z Z) (N (L 0xcccccc00cccccc00) (L 0xccccfcfc0000f0f0) (L 0xf3f3f0f0fffff0f0) Z Z Z Z Z) (N (L 0xcc00cc00cc00cc00) (L 0xffddffddff15ff15) (L 0x3333ffffffff) Z Z Z Z Z) (N (L 0xfffffafafffffafa) (L 0x50505050f0f0f0f) (L 0x3030f0f03030f0f) Z Z Z Z Z)) (N (N (L 0xf0f0fffff0f0ffff) (L 0xf0fffff0f0fffff) (L 0xcccccccc0000cccc) (L 0xaaaafafa0000f0f0) Z Z Z Z) (N (L 0xcccc0000cccc0000) (L 0x3f3f3f3f3f3f3f3f) (L 0xffccffcc00000000) (L 0xdddd0000dddd0000) Z Z Z Z) (N (L 0x3333333333333333) (L 0xc0c0c000c0c0c000) (L 0x3f3f00003f3f) (L 0xf5f5f0f0f5f5f0f0) Z Z Z Z) (N (L 0xaaaaaaaa00000000) (L 0xdddddddddddddddd) (L 0x33330000ffff0000) (L 0xffff5500ffff5500) Z Z Z Z) (N (L 0xf0f0f0f0f0f00000) (L 0xf3f33333f3f33333) (L 0xcc00cccccc00cccc) Z Z Z Z Z) (N (L 0xccccccccc0c00000) (L 0xcdcdcdcdcdcdcdcd) (L 0xf3f3fffff3f3ffff) Z Z Z Z Z) (N (L 0xeeeeeeee00000000) (L 0xffff0505ffff0505) (L 0x55ff000055ff) Z Z Z Z Z) (N (L 0xf0f00000f0f0000) (L 0xc0ccccc0c0ccccc) (L 0x3033333ffffffff) Z Z Z Z Z)))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 16 15 (L (p [0x9f637ec5fda,0x1fb0ff63fef27d03,0xfa06f55ee94fd29d,0xa63f4c7a84fd09f2]))
def p9u3d2 := pageBank E 10 87 25 (N (L (p [0xe04,0xf9000b7e82007f21,0x3790814fc82023,0xc83013e41409f220,0x4f92d027c81813e,0x4102df20801f8840,0xa7c42063e20009f9])) (L (p [0x418,0x75060c7e82863f44,0x31ea0618f50022f,0xe8c0c9f26003f930,0x1bc860c7a82863d,0x41c31ea8a18f5060,0x27e82813f4005bfa])) (L (p [0xc14,0xed050a7680103f40,0x4ffa0614ed070a7,0x68015bf40083fa28,0x1fc9400de41051b,0x44029da2840ed270,0xa768a15bb50429da])) (L (p [0x8,0xfd0011fe81004f40,0xc037a0e01bd01065,0xe84006f404477a00,0x1fc8215ae830af7,0x41457ba202bdd031,0x5ee838af740828fa])) (L (p [0xa03,0xed80287e8381bb60,0x1dfa0c327d05193,0xe880c9f40c64fa0e,0x327d0200be83006f,0x414037a2001bd030,0xfe83807f40019fa])) (L (p [0x4be83009f,0x60091fa0a027d800,0x57e800bbf40806eb])) Z Z)
def p9u3d3 := pageBank E 9 160 33 (N (N (L (p [0xc08,0x1f8881600fc4002,0x33e2002009f1080,0x81478da040a7c400,0x2103e2009c09f100,0x856f88004077c46,0x2063e2281031f10,0x8a04f88006027e4,0x2813f2001c09f1])) (L (p [0x12,0x17c8c02009e8501,0x4f4100c02ea140,0x601ad005000fe470,0x3006b4000049fa00,0x1c01fc8002063e80,0x1833b4000419790,0x10027d000704768,0x4006f200002ffa])) Z Z Z Z Z Z) (N (L (p [0x8,0x40fc8027027e4000,0x3bf2300808f2000,0x848f88a02023c800,0x202be200105df100,0x823f88403023885,0x1813a40010a1f11,0x80816e90041027c4,0x202005e228100371])) (L (p [0xc,0x97d0002243e8000,0x203f4001412fa000,0x40a7d000304ba850,0x100d96000c15da00,0x450750005287680,0x3923b400181dda0,0x78fd0a0319368,0x7030c9b4003864f9])) Z Z Z Z Z Z) (L (p [0x5a,0x4f88e0602748003,0x5bb400102df1180,0x801bc8a0400de401,0x6806f2381003f100,0x2c01fc8004067e40,0x4013f2381003710,0x2c01bc8801065e4,0x802006f2301029d9])) (L (p [0xc30,0x3274800004be460c,0x6f228600379008,0xa01fc80080c7e400,0xbbf20114037960,0x20cbc901800de40,0x17006f201a031ea1,0xc0c18e50a450c728,0x2123f2001015f9])) (L (p [0x5002,0x23bc8001055e4024,0x6f2105080da001,0x14ecce020a36801,0x395bb4010481da18,0x418750000347e85,0x1061d4006015f91,0x40618e5000522f68,0x60c0c9f2286064f9])) (L (p [0x4e,0x3ed000720768002,0x95bb4001883da082,0x8017c8c1400d6402,0x6f2009c03790c,0x2801ec805600fe40,0x20807f2000015f90,0x828013c861400d64,0x2b006f201040379])) (L (p [0x20,0x1bc800300fe4003,0x807f2300856ba140,0x42b5d002b056e420,0x18ad54280c579a1c,0xc2bcd00090a3e46,0x1051b4280828da0,0x4407d0000047e4,0x13809f4100c28ca])) (L (p [0x17ed000111de4004,0x804f2100c026a00a,0x1bc8001125e800,0x7006f21004187a0c,0x20cad1002009e87,0x4006b4005c037a0,0x2e01ad000200be4,0x3006f200140379])))
def p9u3d4 := pageBank E 8 101 39 (N (L (p [0x30202ba200,0xc410274680808013,0x8a0181002e1a0302,0x6a200404063c40,0xc080ce880400808,0xf10080205ba20000,0x440fc40080840788,0x1380808f10003c01,0x3e200068027c4014,0x8a04e880381809d1])) (L (p [0x4500832b200,0xc040b7478180801a,0x880001049f10060b,0x6b200e08027440,0x1016ecf0401003,0x510080b006b20000,0x6077640080848788,0x1101f10020202,0x9e200017027c4000,0x2e04e8d0100c08c2])) (L (p [0x170a006b200,0x401051e400c020aa,0xc801120027900040,0x6f2010020a3640,0x1041ec80106014,0xe90002282bb20006,0x8193e680c3032648,0x1812f90000282,0x5f20000304ba4000,0xd001bc8029140359])) (L (p [0x31582b3200,0x9203e400010027,0xc80009c12f900304,0x8519204e0201b280,0xe08ece0105002,0x5900220004f204e0,0x2009e500c2801648,0x1380c03590062080,0x6b200002053e4000,0x60aeca018500249])) (L (p [0xb806b200,0x609009a4000f001b,0xc804804187940300,0x8309401009009e40,0x201c01ac80020403,0x7901740806b200c0,0x2009e401404013c8,0x100c02e90050180,0x6b200e0600d64008,0x560a5cd0100c568a])) (L (p [0x604804f200,0xa09009e400c12017,0x4d0100c024a00228,0x5d200001125e40,0x181c01ac80002418,0xf900201831940040,0x1061e400c020cac8,0x2012f90000403,0xbb201002009e401c,0x1001ac80005c0379])) (L (p [0x2490f90000482,0x9f200a0304b28008,0x60a65002808a0ca])) Z)
def p9u3d5 := pageBank E 7 15 48 (L (p [0x182414c900501824,0x2490000182418c9,0x20180418490030,0x480418490050100c,0x249002018ac1489,0x1380c12c90270,0x100c02490000100c,0x14c9002018041449,0x280c12c90020,0x181014c1a0201810,0x2410020181018c1]))
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 28 17 (N (L (p [0x3cfd,0x1efe8dff523fa12f,0xd1dfe80ff455fa1f,0xfd03fe8a7f443fa0,0x1fc80de413f209f1])) (L (p [0x54f,0xd06fe80bf404fa20,0xfd47fe847f40dfa0,0x5fd087ea5bf44bfa])) Z Z Z Z Z Z)
def p10u2d2 := pageBank E 10 228 26 (N (N (L (p [0x5027c44,0x9f196027c41187,0xf12d027c4f409f13,0x7027c64409f10442,0xfc58809f103027c4,0xa809f1040b7c50c0,0x9f104427c58009f1])) (L (p [0xd157e80,0x74fa2a037e81455,0xfa020fbe8183ffa0,0x50ffe8403ffa0049,0xfe9500ffa0d03fe8,0x1c3cfa000f3e81c0,0x5fa07013e8440ffa])) Z Z Z Z Z Z) (N (L (p [0x3027e47,0xc09f107027e41c09,0xf1040b7e40087f92,0x9027c48409f15402,0x7c43409f102027c4,0x808f104437c63c0,0x9f111027c41809f1])) (L (p [0x51dfe83,0x407fa0201fa80806,0xfa0201ba84407fa0,0x601fe81407fa0501,0xf684007fa030cfe8,0x33fa5a01fe80c4,0xbfa1501fc8002bf2])) Z Z Z Z Z Z) (N (L (p [0xc900de55,0x9f90d027e40809,0xf902023e48009f11,0x1027e41809f90502,0x7e44009f925027e4,0x9409f13c027c4b40,0x9f912027c4ec09f1])) (L (p [0x51e7e80,0xfbf93d013e800c7,0xfa0031de8f421fa0,0x61bfe8146ffa0046,0x7e80120fa11096e8,0x1825fa05097e8012,0x9fa00457e8ec0dfa])) Z Z Z Z Z Z) (N (L (p [0x9100de44,0x803793b00de4057b,0x795300de40c03792,0xa00de47c03790700,0xde40419790800de4,0xa403792100de404b,0x779aa00de4044779])) (L (p [0x3f02fe84,0x40b7a0503768140d,0x7a05057e40015f90,0x2083e814217a003b,0x7e8405df900177e4,0x12afa0212be8006,0xbfa0033fe4f00dfa])) Z Z Z Z Z Z) (N (L (p [0x1f00fe41,0xc03f901067e42003,0xf900047e4a403f92,0x100fe6a803f90111,0xfe408037902009e4,0x800379014d5e5380,0x3793d00de4dc0379])) (L (p [0x137e80,0x5ffa1b033e80036,0xfa06017e81804fa0,0x6107ea380dfa8b03,0x7e8340b7a05017e8,0x1404fa05107e8149,0x7fa052bfe800affa])) Z Z Z Z Z Z) (N (L (p [0x600fe41,0x803790500fe41403,0x791000fe44003799,0x600de49403793c00,0xfe4f003793d00fe4,0xdc03f91200fe4ec0,0x3f90300fe4a803f9])) (L (p [0xd013e80,0x17ba000d7e80013,0xf91d013e82c04ba1,0xa013e87004fa1c01,0x3c80812f90004be4,0x3440fa00227e800b,0xbf900497e84404fa])) Z Z Z Z Z Z) (N (L (p [0x314fa80,0x9bfa0036fe40070,0xfa0610fe81443fa0,0x116e80099fa0710,0xfc95003790d00de4,0x803f90200be4800,0x3f98f00de4440379])) (L (p [0x3d7e8013,0x7f900147e80059fa])) Z Z Z Z Z Z) (L (p [0x734fe80,0x7ffa07037e81c0d,0xda0503fe81c21fa0,0x712fe81c63ba0018,0xee81c25f207217a8,0x1c07da07077e4001,0xdf90614fe81453fa])))
def p10u2d3 := pageBank E 9 691 35 (N (N (L (p [0x4301011e200b,0x4027c50c0c04f882,0x90c09f14308013e2,0xc04427c4140884f,0x88698009f1003901,0x1e20c60027c414c0,0x4f8803400971002,0xf813e2005f027458,0x604f08010cc1f1])) (L (p [0x5403813e21a0,0x7027c41c3c047880,0x7808f10701013e2,0xe02023c4440e04f,0x8839a409f1001f81,0x3e20e06027c41c0c,0x4e88281c09f1070,0x8013e25a07027c41,0xc6204d8800c409b1])) (L (p [0xaf2f2041,0xf009e41c3c013c80,0x7802790701006f2,0xe02009e41c029ab,0xca701c0379071880,0x672003100ce41c24,0x1b8a981c0379072,0x1006d20e01125e40,0x224bc8380c0359])) (L (p [0x601806f20a0,0x300f64140601bc82,0x80c03591001806f2,0x61900de4003201b,0xcad00c0379031280,0x6f22a0300fc4002a,0x1f8800d007f9000,0xd3f21a2a00de40,0x74017c950180379])) (L (p [0x2e7f2000,0x74dfe4000e28ed00,0x1c59fa0003999f2,0x333e4001607d,0xd0001c13f90b0380,0x9740e0204be4000e,0x97c8001c4dda000,0x381bb40007617e40,0x97fc800780cfa])) (L (p [0x30c1f4000,0x183e8003406ed00,0x1813f90b0300974,0x340601368008e067,0xd000008efa060e00,0x9e40c0204be4000c,0x97c801100dda000,0x3177f2008d033e80,0xcc1fc80014597a])) Z Z) (N (L (p [0x3880fe21a2,0xa027c40074047895,0x1809f10515013e2,0x1a040b7c40808167,0x8888102df1060205,0xbe20c040b7441408,0x16f8880102df12d0,0x205be2b2040b7c40,0xb204f8818102dd1])) (L (p [0x509013e2009,0x4027c4011404f89d,0x81809f1051d813e2,0x403023a4140604e,0xc8006409f9031281,0x3e2041f023c4183e,0x4f88287c09f1100,0xf813e20093027c41,0xc0c04ec8389409f1])) (L (p [0x5301004f2007,0x300de4015001bc80,0x31403710201806d2,0x403009e40806013,0x4a700c0379530180,0x6f22a0300dc4002a,0x1b8818053379340,0x1806f2003400de40,0x74013ca70a80379])) (L (p [0x3d01005f2006,0x300de4f42001bc83,0xdc0379051b806f2,0x221200ce4182401b,0xc828480379004a00,0x6f2760600de41476,0x1bc8680c0379020,0x1807d2040300be40,0x80601748880c0379])) (L (p [0x1a80fb4000,0x333fe45404037102,0x85407d2000a867e4,0x324fc4000c15f,0x9000142bf2000012,0x7e200003f3e40074,0x67d0001474fa001,0x502bf2001f04be40,0x3e0afc8007c5df9])) (L (p [0xe025f2001,0xc04bc400040f7c80,0x81ef10004a81f2,0x9252e400125c7,0xc800241ef9000483,0xde20028103e8001a,0x447d00000fff9000,0x6975f2001104be40,0x4c027d000085eea])) Z Z) (N (L (p [0x113101362c40,0x6027c414c404f886,0x80c09f10201813c2,0x403023c40806047,0x8880c09f1060181,0x3e20a03027c41406,0x4e88800c09f1030,0xc813e20019027c56,0x80604f89680c09f1])) (L (p [0x510013e20a5,0x7027c400ae04f89f,0x81409f11102812f2,0xa06025e4142004b,0xc801d809f9001a81,0x3f20425023c4006a,0x4f8800b409f13c0,0x3013e20a3c027c44,0x42404d88304809f1])) (L (p [0x1c01004f2380,0x2009c57804013c80,0x11003790057006f2,0x7400de4011001b,0xca700802793d0100,0x4f2008c00de40194,0x1bc802400279004,0x5006f200015f5e40,0x1aa01bc803700279])) (L (p [0x501006f20a0,0x2009e4144001bc82,0x92c0379052b806f2,0x5700de4fc0a01b,0xc800041979020800,0x4f2007600de4012a,0x13c810940279001,0xa806f2780600de41,0x47801bc800044779])) (L (p [0x50100d94220,0x501d6814060aec80,0xc15d9020800dd4,0xa1001d6800062ef,0xc8100c32ea003200,0xdf40a030cd68007c,0x3dd0000832fa5a0,0x100dd4000501f680,0x698fc8100c4aea])) (L (p [0x6869f4000,0x2afe4001a097c80,0x1ff9000003fe2,0x61013e80004657,0xc8007434fa000586,0x97400022abe40004,0x4f7c8e0089ef1000,0x113de2001d04be40,0x16095c8006812f9])) Z Z) (N (L (p [0x2d44813e25a8,0x902744011204e896,0x81809f10516813e2,0x7a02023c400c604f,0x88018c09713d0801,0x3e20c37027c4146e,0x4f88023009f1004,0x8011e20c0442fc41,0x40885f88038009f1])) (L (p [0x4ff2160,0x2022e46804047c8e,0x808f10009809f2,0x1a20023c4008804f,0x88009809f91b0301,0x1f2001b023e41804,0x47c8308009f18b0,0x3013e200b1037e43,0x40a04bc8280808f9])) (L (p [0x610806f20a2,0x100de4004401dc80,0x13003f90710807e2,0x810fe4002001b,0xc830044779050088,0xef2000811fe4002e,0x1fc8005c03d9000,0x580672001a00de42,0xc04011c8d0080279])) (L (p [0x49006f2220,0x2009e4004c01bc80,0xbc03790601005f2,0x47e46c0c013,0xc8006c0279060100,0x6f20c02009e41840,0x1bcc701803798b0,0x3006f2000800de41,0x404017c828180359])) (L (p [0x1825f23a0,0x201ba82c0403550e,0x806e20201825d2,0x304ba44404037,0x500000b1fa000d80,0xdf40c0201ba81404,0x37502818075a000,0x182bf21a0501d681,0x40403e50280806da])) (L (p [0x5b7e40,0x6cfc800a004fa])) Z Z) (N (L (p [0x501011e20a0,0x4437c4149604f882,0x81145f1000228be3,0x6805027c4440a04b,0x8828180971020801,0x1e20a10025c400ec,0x4f88034409f1004,0xa811e200dd026c40,0x1b004f89680808f1])) (L (p [0x20088cf2240,0x111dc40c0223bc83,0x8044779010608ef2,0x100111de45c0223b,0xc8005c0379170088,0xeb2001700d64018c,0x19c801e809f9001,0x4013f2002c027e40,0x1604dc8006809f9])) (L (p [0x40dff2000,0x8097e4007608fc80,0x206df9000421ff2,0x801fe4005408f,0xc800203ff9000382,0x3f20007047641852,0x1bc828a40379031,0x4807d2004d00fe40,0x1029fc800e002f9])) (L (p [0x288b74000,0x5267681c0c21e900,0x1c45b2001083be2,0x7a00de4005001b,0xc800b003790d0100,0x4f2001a00fe47404,0x13c8580802b91a0,0x1005f2380200bc43,0x440013c8011003f9])) (L (p [0x29f7f2000,0x567e4007a097c80,0xf9f900319f2f2,0x3e5e4007a2ef,0xc800dc15f9001304,0xb742205094e80024,0xafc8000171f9001,0xd82bf2002c01fa83,0x40403750000c13e9])) Z Z Z) (N (L (p [0x1a01011e2260,0x2023c40026027880,0x24809f11101011e2,0x26027c4005e04f,0x88d81808f1000d81,0x1e20c02027c41804,0x478830110df18e0,0x3013e36206027c43,0x40a04b88280809f1])) (L (p [0x26806f2520,0x1065e4205201bc80,0xe00279001100672,0x4c00de41c4201b,0x8908041979081080,0x6f200015d5e40802,0x5b3c81804b7791f0,0x96ef20e012dde40,0x15a01bc803380279])) (L (p [0x37007f2100,0x200be4000c01bc82,0x82003593c04006f2,0x3600fe41c1001e,0xc800341179000400,0xbf20008013e40010,0x20fc800441179000,0x401af20005047640,0x1010bc800f011f9])) (L (p [0x903be200b,0x2076e400060eec80,0x1c01de9002083be2,0x29057e4009a06e,0xd000013bf900031b,0x7f2000536fe40006,0x6df48000104f9000,0x30e1f400051c3e80,0x420afc8001845ba])) (L (p [0x52d7f200a,0x4057e40020097c82,0x808207a000802af2,0x5ffe400042e7,0xc800145d7900002c,0x3f200005bbe4004a,0x97c800d404fa000,0x1abf2000233be40,0x780afc80018fbf9])) Z Z Z) (N (L (p [0x610813e20a2,0x1027c4004404d880,0x13009f10021887e2,0x7a027c401c204f,0x8800a009f1001601,0x3e21a02023c40016,0x4d88006809f1000,0x9813e2000009fc47,0x40404788580808b1])) (L (p [0x810006f2004,0xe045e4206e01bc84,0x4803793b04006f2,0x53045e4206c01b,0xc800d80379084380,0x6f2008700de42006,0x1bc950200379080,0xf806f20e0800de41,0xc1001ac818a40369])) (L (p [0x703006f20e0,0x600d64140e01bc83,0x84003790712806f2,0xe3100ee4006201d,0xc8384803f1072100,0x7d20001127e41c06,0x1ec8100418f9060,0x832b27801065e40,0xa01bc8180419d9])) (L (p [0x3483bf20e0,0x60776400620edc80,0x1081de9002a03bf2,0xd077e400040ef,0xc800081cf9003d83,0x9f20011077e4000c,0xefc800181dd9000,0x283bf20010077e40,0x4a0efc801e01df9])) (L (p [0x503009b4001,0xb029e8140c023d02,0x80814f9002582bf2,0x57057e4007e0af,0xc800341579000102,0xbf20002053e40040,0xafc800441579000,0x302af20027055e40,0x100aec802a415f9])) Z Z Z) (N (L (p [0x721013c2000,0x40b7c41c0604e883,0x102dd9250205be2,0x59027e4000e04f,0x88010c04f9002181,0xbf2000521fe40086,0x10fc830a409f1051,0x4813e20629027840,0x9a04f8800e008f1])) (L (p [0x200832f2040,0x1061e480020cbc9b,0x80419791200832f2,0x7601065e40c020cb,0xc8180419592a0083,0x2f23e01065e41c02,0xcbce680419796e0,0x832f2006e00de42,0x401bc840080279])) (L (p [0x515006f2041,0xf00be4183e01bc82,0x87c0379100f806f2,0x9300de5500e01b,0xc8681c0379070f00,0x5f2001e00be41c04,0x17c8881c0379073,0x4806f2003f00fe40,0x7e01bc8381803d9])) (L (p [0xd81df40e1,0xe033686c0e066d03,0x81804da001f81bb4,0x50f3e8000e0af,0xc8001c5df9000399,0xff20e3103668440e,0x12d90381825d2070,0x310b940e0201b280,0xe19ed000781cf9])) (L (p [0xd02808f4000,0x504fe4143a023d02,0x82c04ba050e009e4,0xa0204be4000a097,0xc86814407a000297,0x7f20a0225ba8000a,0xa1fc8001547f9000,0x28ff200054bfe44,0x40a023d000145f7a])) Z Z Z))
def p10u2d4 := pageBank E 8 588 43 (N (N (L (p [0x1b02059e26,0xc0c040b344300808,0x1668d9030102d510,0x5901011e2080604,0xb30400640816e88,0x2c80c09d1000639,0x11e2000a72023c4,0x1a404f8800317,0xc09d100052f813a2,0xbecf027440388b,0xe04e8803900c08e1])) (L (p [0x81c004f20,0x102200ce40001a6,0x1bc870408403510,0x4030096cd2000ead,0xd64100c0223348,0x2980379001701,0x4f2002e1200dc4,0x224bc800b80,0xc0359001700832b2,0x2e0200964005c2,0x401a8800ba940359])) (L (p [0xd023b20,0x3a08011e4002c10,0x25c800d02004d90,0x80e009e2001a08,0x101e400008808ec8,0x88200479000004,0xbef200001b041e4,0x200c023c800282,0x4d9000801040f2,0x2208094e400200,0x43674800400806e9])) (L (p [0x1403bb20,0x2c077e4000016,0xedc8000000a3f90,0xb0103972000051,0x13e4000000517c8,0x981dd900000d,0x839f20000003afe4,0x6c0c0e6c800300,0x81cd9007b03039b2,0x75037640000e,0xa0eec80000181dd9])) (L (p [0x291cf40,0x44b053a4000058,0xabc800680814790,0x1d01028f2001602,0x52e40070040a788,0x68801479001101,0x28f200002f055e4,0x360a3c800300,0x81479002701028f2,0xcb055e400200,0x40a6c80000d815d9])) Z Z Z) (N (L (p [0x41001811c21,0x4200302544100c32,0x470803200c08f10,0xa030c812a2007c03,0x26c40008320478d,0xa0100c08e1000501,0x813a2b4040302384,0x1c404037080029c,0x407d1003a03011e2,0xa3a023c400a00,0x816e880130102dd1])) (L (p [0xb806f21,0xc3c0800964382004,0x12c802701c11590,0xe3104006321c1012,0xd44014c0e08ac8,0x5c03590e0821,0x69200100112564,0x1c6c01ac802682,0x35900071100662,0x7001061e400880,0x20c9c80260041959])) (L (p [0x70c806b20,0x71a764300802,0xc2c800280802790,0x4030083192000a03,0xd640018dc01ac8,0x300802790a0801,0x4b200043600ba4,0x146c01ac801f82,0x359000703006b2,0x81276400001,0x2cbc80068200479])) (L (p [0xcdf20,0xe0907bc400000c,0x667c8003818ccd90,0x703025b2000005,0x333e400003c0a7c8,0x1d61d9000713,0x4b242c0e0201a28,0x3808060964800380,0xc12c9001e03039b2,0x73af6400c40,0xc0ecc80031081dc9])) (L (p [0x283fe20,0xa02329e4001404,0x4f78800287412790,0x50582572000a1c,0x4bc40014040f788,0x24d6f9000504,0x92972000a0907bc4,0x340a5d3c800292,0xc12e9000501285d2,0x2205049e400140,0x42f350000014607a])) Z Z Z) (N (L (p [0x980fc27,0x4040302384580806,0x450930100c08e10,0x130100dc2440403,0x23840000b004f88,0xd80c08f10c0201,0x811c214040302384,0x28180604a88d0280,0xc09510a020181382,0x1404030234428080,0x60460910280c0951])) (L (p [0xcc00830f20,0x18e01061e4006810,0x1ac8b0400802393,0x40801004b2203802,0x9c40020bc023c8,0x220200359004e04,0x8f200a608011e4,0x40086c013480010d,0x80269100201804d2,0x101500dc400e81,0x13c800f0200279])) (L (p [0x713006b20,0x7e0600d6400000e,0x8ec800f01802790,0x1b03804f21c3c06,0x964d81c0c012c8,0x7030080259000704,0x6b2000a1e009e4,0x38c40c018c910384,0x803310e0609006a2,0x1c0c4200d2400180,0x224ac870100c02c9])) (L (p [0xc927e20,0x15057c400000c,0x49f8800001493f10,0x31f9f2000005,0x3f3e40000740a7c8,0x189f9000003,0x9b3f200000019fe4,0xe0ff8800581,0xc12b90000010cdf2,0xe0207bc4001c1,0x24a5c800002466f9])) (L (p [0x601155b20,0x64e3e4000000,0x9c7c80030089ef10,0xb0302572003406,0x4b6400183809788,0x30081ef1000604,0x92972000c092e364,0x1ae067c800302,0x41ef10000031ffb2,0x6603e400000,0xa6cbc80068141279])) Z Z Z) (N (L (p [0x516012e23,0x40a02021c400000a,0x13f8850e80808710,0xa0b0101162000a13,0x13c428089604709,0x1028080871000517,0x812e2003605021c4,0x2818040438850104,0x87100621301362,0x440a62024c400b00,0x604f08d0100c08e1])) (L (p [0xe0201804920,0x60112564001c68,0x1ac80001bc03791,0x6020083072700401,0x61c401bc04013c8,0x3200379040300,0x830d2002a01065c4,0x100c020ca4820180,0x4185904030083092,0x5406010654400e80,0x20c3c800f0041879])) (L (p [0x20c804f36,0x80403009a4100c4a,0x134801a80c03592,0xa0201805c2142a03,0xd4400543201b88,0x3054037100050a,0x806e200043401ba4,0x2a34f8800000,0x868f9003a03004f2,0xa3a009e4001c5,0x1ac80038b00379])) (L (p [0x51f00e340,0x1904be4016806,0x974800280806ca0,0x182bb2000403,0x4c3a4000c4a09748,0x1a80806ca000001,0x9abb200040333ba4,0x54060970850a80,0x806c200150182ba2,0x2a020cb8800080,0x64970800280c93d1])) (L (p [0xe83de20,0xb07ac400e404,0xf7880002bc12f90,0x3c825f2000039,0x4be40000b80f788,0x1c8241ef1000006,0x9fdf20000282ebe4,0x4c097c80000b,0xc12e900000320df2,0x41be400000,0xc55ec80000181ff1])) Z Z Z) (N (L (p [0x6101011e20,0x3a1a023c4002c34,0x458800584c08b10,0xe84de200000b,0x9ac400980404788,0x10bc08e1000618,0x11e2000030023c4,0xc13f88b0300,0x808b1004703011e2,0x47023c400182,0x60278804681808f1])) (L (p [0x40300a64d20,0x86803009a4005468,0x1b880010d002790,0x6d806f2001607,0xce4581c04011c8,0x3ab8035900006d,0x6f2000e8800de4,0x1b201bc800f00,0x4487900310089272,0x8401125a400080,0x2243c80090044971])) (L (p [0x160201805527,0x40300b84880806,0x134800016003790,0x1b01804f2180403,0x9a428080601648,0x50100c02690a0201,0x8069214040300964,0x2808060124800180,0x41959041001804d2,0x80619009a401900,0x6013c801f00c0339])) (L (p [0x201829920,0x220305564009c06,0xaac800011807d90,0x2302bb2002003,0x4ba428082003250,0x800c1559000201,0x8b9d2000a0317564,0xc32097480000c,0x6ea0a020186494,0xc80501968000c3,0x20aac801f00806aa])) (L (p [0x6955f2000028,0x4be400000039fc8,0x341ef100001c,0x83fe200001a32be4,0x3a557c800002,0xcaab900000993de2,0x6104be400001,0x60f5c80000e404f9])) Z Z Z) (N (L (p [0x50f011e21,0xc620602644381884,0x4e080030102dd10,0xe020181182000e19,0x2744001c0c04e88,0x2681809d100061c,0x11e2000a38023c4,0x184404d8800288,0x809b1000526013a2,0x5002023c400343,0x40478800003426f1])) (L (p [0x200aecf20,0x165e008e400094e,0x13c803a00802790,0x6b006f200e602,0x9e458080601149,0xc0100c0261bc0201,0x804d200e80300d64,0x2200601b4ce0100,0xc0269a60201804d2,0xe60300d6402a00,0x601b4950100c0261])) (L (p [0x4703004f20,0x47009e4307004,0x138802201803590,0x8d03004f2001002,0x9e4281804012c8,0x50580802390a1c01,0x4e214044b009a4,0x8020c3c801a80,0x8027900260900672,0x580300da468080,0x601349d0100c0269])) (L (p [0x60182ab20,0x237e4681404,0x325000280c13c90,0x501825b2143a02,0x1928282c0403450,0x50e00806c20a0201,0x82592000a0304b24,0x8814040325050100,0xc14c900000291bb2,0x1a030556400080,0x60ae4800100c14d9])) Z Z Z Z) (N (L (p [0x130100dd21,0x4040302324100c4a,0x470801a80c09d10,0x714013a2000e2c,0x27c4002c0e04d88,0x1c27f1160701,0x1162000e13013c4,0x1c4c04e8800f01,0x808f1001b03811e2,0x1c3c0602344d81c0,0xc0468870300808d1])) (L (p [0x61c004f20,0xa38009e4001844,0x19c800288803390,0x526006b21c0c21,0xd44001c4401d88,0x2070f9000004,0x8b72000e0810f44,0x1a801bc800285,0xc0359001703006b2,0x7e1700d6400001,0x17ec80058680239])) (L (p [0x1103b620,0x5002009e4003434,0x13c803080802790,0x1d0d004f200161a,0xae400a040013c8,0x69100279002601,0x4f200042f009a4,0x10027c80030c,0x279000018004f2,0x340600d6458180,0x4011c9a030080259])) (L (p [0x1d01825d20,0x160304aa4007006,0x970800100c1ee90,0x20183dc2000609,0x503a4000c124a548,0x1824b8c9000304,0x83dd200060907b84,0x44060974800000,0x8b0ea000601825d2,0xa0304ba4006c0,0xa032d000100c14e9])) Z Z Z Z) (N (L (p [0x70b806b20,0x2e011256400202e,0x1ac800586808b90,0x584d7200001c,0x9bc400a04004788,0x691008f1004403,0x13a2000a2c025e4,0x6814400438800d81,0x40879003501011e2,0x4c12026c488142,0x404988b0100c08a9])) (L (p [0x4057e20,0x3a043e400003c,0x87c800681c11590,0x70f021b2000e08,0x136400440e08ac8,0x39a4115900001f,0x823b2000e0803564,0x1c1010ac80038c,0x4119900070404ba2,0xe082172401340,0xc01ac800013411d9])) (L (p [0x110903b620,0xc120774402c80c,0xecc800100c1cc90,0xc83bb200007b,0x383a40018e00ee48,0x31041dd1000003,0x277b2000006413e4,0xa827c80000e,0x14f900001102b72,0x4c05764001c0,0xc22c900030841dd1])) (L (p [0xa901029d20,0xdf055e400002e,0xaec800002149d90,0x508024f2000410,0x51e40014042e3c8,0xd412f9000001,0x1a9f200000556764,0x44240a9c800000,0xcd9e9000d01825d2,0x307f8400080,0x66574800100c9ee1])) Z Z Z Z))
def p10u2d5 := pageBank E 7 168 50 (N (N (L (p [0x6c0a03,0x2145a050100c084,0x100000a1301f04a1,0xd0100c0841282c04,0x302204005098080,0x6c18814040302104,0xa020800c08410000,0x600302384a020186,0x4084101900a03021,0x4403e0100c08a100,0x147c030244400501,0xc08c10014e2020,0x1b040590100c08c1])) (L (p [0xf203,0x4b240001c80c12c,0x90000065c07b0403,0x9018241ec1000000,0x5804ba40000d80c1,0x45900000002233a4,0xd0280c12490000,0xa0307f040050100,0xcca490014040327b,0x40050e80c124900,0x14160304a240050e,0xc12c1001404030,0x7b0400001824d6c9])) Z Z Z Z Z Z) (N (L (p [0x1607,0x9ac56070100c088,0x10000002809bc400,0x18426f1000016,0x609ac4000068142,0x67100000a1d099c4,0x282c26b10014,0x42f02184000028c,0x87100000a47021,0xc40000684c06e100,0x2c2603022840000e,0x84c06e1000016130,0x1a840000116008e1])) (L (p [0xa1d,0x79c40000282c1eb,0x10000006b07bc400,0x28bc1269000004,0x2f051a4000000c01,0x47900000047051e4,0x10d814c90000,0x1a0307b840001c80,0xc1fc10000160307a,0xa40001c80806c900,0x3a0307b8400005,0x80c1ea100e404030,0x7b040005780c12c9])) Z Z Z Z Z Z) (N (L (p [0x581c0403,0x82400201804484,0x9000000341256400,0x59bc0239580806,0x106027802018041,0x84101bc040300926,0xa020180418410000,0x16082f0e4007010d,0x80249001c102200c,0x4400001298026900,0x5c04030092401701,0x2940249000016130,0x1aa40350100c08c1])) (L (p [0x2807bc40000002,0xc72b90000006107b,0xc4000058e41eb100,0x7907bc400005,0x8181eb100000c5c0,0x7b44000068141e71])) Z Z Z Z Z Z) (L (p [0x1c4c12,0xc440050100c024,0x9001404360092400,0x40085e69000000,0x8181e40000011c1,0x7900000e0816564,0xd81c10590044,0xe08094440070308,0x8031100000e08116,0x4400b2f00c022900,0x94e030092407401,0xc024901cc04030,0x924015010d00261])) (L (p [0x4c12,0x764400b0100c1c8,0x90000a20201b2400,0x14406c90000f6,0x638324000030881,0xd9100000458009a4,0xa0b0100c02092870,0x403009040020180,0x4184900006003009,0xa403e0100c022900,0xd4040300924a1501,0xc0241005404190,0x9840000a80868e1])) (L (p [0x419,0x24b840000002c66b,0x90000160707ac400,0x12866b9000000,0x334fae4000000cc1,0xef10000000619b64,0xb0380c12890000,0x40319b240070182,0x494890000060919b,0x240000000c66c900,0x1c060907b0400000,0x2ca2b9000000de2,0x8ae400000018a2d9])) (L (p [0xa30,0x192800201864144,0x90000c8030516400,0x1f00c12a900147c,0x2018280001f00c1,0x51900000a0304b24,0x100c14c90000,0x6a0304b240000100,0xcd4c900142a0304b,0x40150100c14c100,0x15237440000a,0x86412e1000000520,0x1b840050100c92c1])) (L (p [0x140609,0x25224005018241ec,0x100440a030492400,0x28088cc9003404,0x30512401d0100c1,0x449002c040305224,0x1c0100c14c10044,0x403051240270100,0xc14490000044601b,0x240000111814c900,0x1420030492400208,0xc1449001404031,0x71240000000d06e9])))
def p10u2d6 := pageBank E 6 20 48 (N (L (p [0x50580c1e810000,0x19ac1ec10001800c,0x144903e0100c1409,0xa8088cc10005,0x994806e10003b948,0x6a10000294806c1,0x192866890000,0x18cd3e89000018cc,0x1ec100d0284c0641,0x50e84c06410050,0x584c06810051800c,0x841a3e0100c0801])) (L (p [0xb1c80c1e810003,0xc80c1ec100d0280c,0x1e410050e80c1e41])) Z Z Z Z Z Z)
def p10u2d7 := pageBank E 5 3 39 (L (p [0xa4ab01b06acc,0xa40320d3b9480681]))
def p10u2d8 := pageBank E 4 2 34 (L (p [0xa,0x4034f303baac0681]))
def p10u2d9 := pageBank E 3 1 34 (L 0x3b80d3c80)
namespace Cp9u3d5
def R := chunk B p9u3d5 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x1040100a2,0x9024825040b4590d,0x140200a009209610,0x2c02886112096102] := by decide +kernel
theorem a1 : R 8 7 (p [0x2502,0xc824100a6092882c,0x820a659008c42080,0x2884114994c96511]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 15 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x2492410022,0x1224044b0c104244,0x924904a04823720a,0x4000035700,0x4120808924a00010,0x40200024,0xb40000492492516] := by decide +kernel
theorem a1 : Q 8 [0x12405d248242058,0x90802008000,0x5104807a4b009240,0x3c24804828a0070b,0x2110c1201e005025,0x12482482401d0c82,0x8900748241408140,0x108020014] := by decide +kernel
theorem a2 : Q 16 [0x1120248a48,0xa4c1410049448251,0x4432108812108492,0x808820924824824,0x5c2414390900490,0x4904920109224924,0xb3aa2492ca24b282,0xab64530c0011202e,0x807a0fe983a84fb1] := by decide +kernel
theorem a3 : Q 24 [0x9220120920103,0x249249b051188481,0x8964a0a82124110,0x549244924926524,0x85495a9649248209,0x48a4421b2498408c] := by decide +kernel
theorem a4 : Q 32 [0x24924124901,0x6800000000041120,0x20002407c00,0x2008001044840001,0xd004000120007c20,0x7c0022000020,0x8d010a01a02142a6,0x6101215048240209,0x9802080280502492] := by decide +kernel
theorem a5 : Q 40 [0x92300,0x368909013c8a442,0x312084809d29069,0x14102934d9410205,0x102050499832004,0x8924800124030000,0xa240000000252492,0x29229148945b491d] := by decide +kernel
theorem a6 : Q 48 [0x401499488080,0xc802024092402014,0x4903701082480650,0x1bc8965164a248a9,0x17c481ba0805140,0x9241081289248248,0x240bc24142909124,0xbd2482420580240,0x5000403400540,0xd0083a000a1813e] := by decide +kernel
theorem a7 : Q 56 [0x2481,0x1e49948b288a496c,0x8250211046a42400,0x840100080,0x4004001f841,0x2492d2207e9258a7,0x2248070588905901,0xa8a1c2a000092c50,0x374f340fd09fdab4,0x9249265248556a40,0x29008850145244a4] := by decide +kernel
theorem a8 : Q 64 [0x2380036,0x925204024e80120,0x10040002882413d2,0x48049209e1240241,0x65310a2110c1209e,0x5025129249360a,0x2924ca4811d48a00,0xe28b69164a412047,0x83b8c5e0ed10feb1] := by decide +kernel
theorem a9 : Q 72 [0x6a00500001a140,0xd00c16000001a1,0x2001048815d000a1,0x4440108601412208,0x114ca0452902ba4,0x3411082659018778,0x2be99f6e0e6301b8,0x1820480004a24225,0x369b40860b64b600,0x580014] := by decide +kernel
theorem a10 : Q 80 [0x41282,0xd02fc1dc0cf3144,0x3ac625205f4a089,0x21205f8265040400,0x1008000c011008,0x21249232a4968100,0x8000820080004a24,0x90914884364c2050,0xc80014] := by decide +kernel
theorem a11 : Q 88 [0xb,0x2520400880210880,0x4090000a60906f48,0x44a04920de901864,0x1450338510484802,0x88411404f077037c,0x4de880f5889244de,0x201a48a6926c5451,0x2ca4c965119a0c6c,0x10db6c889a6592c,0x9059048338882414] := by decide +kernel
theorem a12 : R 96 5 (p [0x929904a282,0x209080d092582c82,0x41dc211046a41410,0x50041dd06f4c5c3,0x2f0c1d6292094102,0xd013c08f03bc8ce8,0x81758a8a24921233,0xc4df077197e84eb1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 101 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x49,0x24972a28ea052498,0x3d296c01a0524996,0x63a8150a8608d950,0xc31415432492321b,0x9a676022305c9187,0xe7b34c2c01f91998,0x4730b0511aef14d9,0xd0c260a4e661c2b3,0x88d769275225841,0x292082482014402,0x521665050805c24,0x124912c208149274,0x2059ca00c2052497,0x2c2081410094dd20,0x803c240000120100,0x52100072c0200078,0xad0480400196443,0xa01824422140365,0x922b00424092922,0x882800eb62b61895,0x558550501092401,0x911932aa4b308d4,0x1649e84945160920,0x1049244f2c340a4c,0xf2a24902a5400ebd,0x5120406bb42a4ca8,0x34c80cd05a8600c,0x7046cc01a763253] := by decide +kernel
theorem a1 : Q 8 [0x920674900924,0xbe824ea42809209,0x45013c242482a828,0x44e0248a2124c1c8,0x8095058a291450,0xfe28b6905905492,0x4902ba8a0a81490a,0x854a4408a925a415,0x2813d4914154305,0xca80080010080011,0xc200020104020106,0xce12008040022108,0x262a010101fa4125,0xab4a5e9252402f40,0x4ea940a4973a4e51,0xab9e7568940ae606,0xe5314e553c9ce7a4,0x392aa706d5290122,0x522144252980dd20,0x648a202458616a91,0x215249017a8a0a81,0x48542a1564d48925,0xa415029445788116,0x280346c172a01008,0x9c20010080,0x410680608c020004,0x202400110d58490] := by decide +kernel
theorem a2 : Q 16 [0x492488,0x84e698580c922331,0x26c829322332b30b,0x5db4c2c0975423f,0x2385461c49200010,0xe000a00042068012,0x8070035322350060,0xcf83e4cbf9d5f2b6,0xfcb1390f1000438c,0x1238740fe817d,0x197a53748afb1492,0x4900f96275141502,0x9248ae9490540a49,0x691d40a42c304720,0xc07100e00e1cac2,0xd344a412402061c3,0xcc1c32f88af097b1,0x40ee00000a402402,0x80001dc000900e80,0x2100e821021854,0x149068850d088d12,0xa558340de8068140,0xa961b354924a5d24,0xa8d40ce929202ba0,0x478a4ab5968ae4ab,0x5c135aa050292481,0xbd451028946a0503,0x8d86c155492d2205,0x2fa920a858a0ab2] := by decide +kernel
theorem a3 : Q 24 [0x1b25169b6f549,0x34d34531e3c45afe,0x4c944ca3a0bb2ba0,0xbb2b24010924464c,0xa880cc231019024a,0x28b04900849248c8,0x6e699d8088c17240,0xb79ecd30b1172333,0x8e6160a235de29b,0x3a13641496643856,0x6111aef430800001,0x2528b068cbd6,0xad057a25a38798a4,0x92482bd450554668,0x14921454a482aa92,0x5a41502944579055,0x62814e81caa24000,0xd004400000010f10,0x4fa06f465e94bd12,0xd1c3cc521524904f,0xa8a0a81485428a96,0x4d48811524b482a0,0x503fa91022c50550,0xe11e55249252a8a3,0xa8149233f481066b,0xa3a2a4923a3a814a,0x682a862828a8aa8d] := by decide +kernel
theorem a4 : Q 32 [0x9228849037e40,0x404a82c51452281,0x9f14526d20b20b92,0x8b4d94926d34d115,0x244a2c8e82ec23d0,0x5d959240109249e8,0x4949144ce9951019,0x951010a06bac19e8,0x400009293008009,0x280924f6090000,0x485012082c020927,0x60c120d00904e818,0xe06b820000090002,0x402a000000900a80,0x900104e817e00240,0x380249410b95464d,0x16472396b66db293,0x444231614226a396,0x1422681928a01a69,0xc35409c0d40d53,0x63c442fe64945b2,0xd00c6e4a25244601,0xa688840180980980,0x99928b640efb05bc] := by decide +kernel
theorem a5 : Q 40 [0x8140a49259d51,0x2050a85053685c6a,0x524b2829a965055,0x245324924928b485,0xc0ef96b8c3f0f1fd,0x25c35748241040a5,0xd7037e5ae630978,0x3dd6292492e54505,0x40a483dd25a41502,0x925a401a0500d414,0x98a3aa11b0af2510,0xda68a60ef8886fc4,0x6221006026026026,0x64a2cb4032514000,0xc35809c0d80dc8e9,0xa44549364a2d9680,0x1008000d400a0041,0xa0d04160d008041b,0xae35d00006850003,0x403058924451d522,0x1141602640ef9e80,0x141648a215493073,0xa40e92281ae8c664] := by decide +kernel
theorem a6 : Q 48 [0x3625cd32aa6,0x9a29320f6983fe24,0x66db2a313a21b2c2,0xec1302425a8a0a80,0x8a250130120404a0,0xa9ec516520b2292,0x7ae49208e698982e,0x92496a38982e926f,0x72b01d3d7a6555ca,0xc06dd6036cd5040a,0x4124805032a26bc2,0x5c3378b38b3f4969,0x66000000ce480e89,0x699bd1a7a25825fa,0x6ae9242a2924947d,0xf88384b866f167e9,0x2d2cf251614cd949,0x323a69a298f1e238,0xcc8a517b36572276,0x5741764a2d36dea9,0x24da69a22a493251,0x647657611ec23d95] := by decide +kernel
theorem a7 : Q 56 [0x4bc0a050008801,0x48a400220291a8a5,0x2148a69398a695ca,0x1452205b9e445cd3,0x449c47f53753426e,0xd34ea6ea684cf5dd,0xa445cda69e5dd750,0x996c66632dd22409,0xc84b5141448a253d,0x8b25058090202541,0xf5329229009096a,0x282a020250240809,0x4019a28928839141,0x793290591490cfc,0x24920125eb401490,0x83a0024825128285,0xa5ea8b308321249,0x12c2081492492238,0x4102920824034854,0x528e85085ea10209,0x249295451d40a491,0x9fa408331b1d1524,0x91d1d40a53d82a86,0x2828a894d1200040,0x2000400900402000,0x24010412018a804,0x20102981fe80810] := by decide +kernel
theorem a8 : Q 64 [0x12492,0x89242c9120212e19,0xbc34f84b880f896b,0x1000200000000080,0x6509ba10f43b58a5,0x9a59fa02e925a280,0x3492492480828f09,0x70cde2ce203e25ac,0x64828ea282c52493,0xd6a282a914512883,0x91413f5329055007,0x122cc82c8e800400,0x2010425e90690696,0xfc20c29bac400090,0x110000142d09fa10,0x743b4c1e897e8078,0x50,0xd000d401374a4a0,0x828012824e00013,0xd000d401700001,0xeb000170000025e0,0x10b00414009411f] := by decide +kernel
theorem a9 : Q 72 [0x9249049,0x2482495a8a82842f,0xe9209008a2a4a113,0x24905de69a0b8580,0xc9223b4173b0d82d,0xf36cac560aae9959,0x8580a31195136492,0xb3cd3122b3dc174,0x924476260ba49b1d,0x3e545785705d30af,0xc07444d80a324894,0x4241018904863bfc,0x73f8d3f1bba3ab98,0xc15748549028142a,0xea2892150a2ac9a9,0x2204140a052d2240,0x340e3503055628b2,0x14f0000824924a63,0x10de1cfc34f86efb,0x56b14128fcf1ade2,0x1bc79c34ff756966,0x9249286ef0efe1cf,0xc7b78d7e8a2ba14f] := by decide +kernel
theorem a10 : Q 80 [0x490,0x6bd288482409a828,0x1941a74a28944b21,0x5290551d48a9063e,0x922884926ce0020,0x254162892f5299ad,0xd45132a416433f09,0x2480490cfa412750,0x4049052488214f8,0x90505089d9215249,0xcba8a0a81485428,0xa964d48811524b48,0x2a050c7a91022c50,0x550e5708c0201000,0x240048054049230e,0x100824020dc86f0,0xefc004804969e001,0x20900a80d00a185d,0xf0b380092461c004,0x2000a0001008002,0x80900100e0010682,0xb00839581300143,0xb7e000048001201,0x5000000480540080,0x40a4020e43780600,0x900a085c9ce00001,0x10080900000402,0x240100924120988,0xefc12010208a8050] := by decide +kernel
theorem a11 : Q 88 [0x75c00000123,0x5ac50d3a79a41ac7,0x6ae4924664922b64,0xd0bc74f8d1f1d3fa,0x4bc78f073d201141,0x24a42e6ce6ce0ee2,0xcfd60f4b30000824,0x8ddd0cfa39f58a34,0xf58e0771241c7936,0x700804c37ea0dba5,0x228a41af4a2d362a,0xabc5027148a2cb2,0x9065e4c6480c1551,0x9c1c79a69a4060b2,0x23b4d204e0381c0c,0x15582aba69a23067,0xd19955749241bf9a,0x62603a0b2488ec6c,0x374164d8e9e0aae5,0x5d9a62603959b544,0xd46655540a152490,0xdba8a240a150a2a9,0x5038d40c155492d2,0x2434ea48810628b2] := by decide +kernel
theorem a12 : Q 96 [0x1249268a66e7c68,0xf9abf1a3facdfad7,0xd5d246ee985d24b,0x483ee879d5289492,0xc4393954ae791df4,0xaa573037094b52a,0xce56bc96fde54e55,0x3836a98004804010,0x2480838f0e7e630,0xd3e1bbed5ac40401,0x108a24924929b39,0xb38f38b38c2f94bd,0x629249209409046a,0x414837f0773184b8,0x3ef80bd0f7800800,0x1008007bc2000201,0x4020106ce120080,0x40022108262a0101,0x21cf400000020000,0x3ae16286dd3cd62,0x949d0f3c0274924a,0x68875d201a48e892,0x6611c50cc235092,0x8a846bc61c36f30d,0x8ef86cd3cc7abe71] := by decide +kernel
theorem a13 : Q 104 [0x49,0x240348142c512492,0x50b6a31249d40cf,0x623678a2a8184da4,0xa041b56a12444e92,0x124887d049d4850,0x12412ca621212475,0x4142270114754884,0x5058099085e7a005,0x59228855322d207,0x49141cf5199124a2,0x49276489083b873f,0x770cde0ef197ac5,0x29525a4492512207,0x42107c1dc79c3378,0x3bc65eb191592107,0xcd34cac162aac867,0xf36c2b905560ffcd,0xb482aba699580345,0x14456894f2b95488,0x1d24a689276629c4,0x94b308e286611c48,0xa23b1d86de61b5c7,0xd8ecc665fce2922,0x7592514883f07fe,0xee2dfc1da265eb1] := by decide +kernel
theorem a14 : Q 112 [0x1212fc,0x132820231af0ef20,0xf21bdb8398c1a701,0x401000094492107,0x706fe1dfc25c257d,0x8343df2291086c98,0x40a685e347c49f8e,0x9fd25e0c7839e000,0x64000a235,0x81d824702fe09630,0x7116000350028000,0xd0a00068060b4b0,0xbd4d1c8ff67a92f5,0xc1aa8b44a9511ba2,0x2f40340a054b2184,0xa49252e92546a227,0x49493143df14956b,0x20ae4ab5c135aa49,0x2050a28cd11ba8a2,0x4902854b48929085,0xe2a814ea06130940,0x8b14592050292488,0xbd451028946a0503,0xb584c155492d2205,0x10fa920a858a0ab2] := by decide +kernel
theorem a15 : Q 120 [0x249259d512496,0x512594155b22c958,0x5aa4fea9a3a2d165,0x325aa11e92480692,0x9a0a8149252a9a0a,0x8d49247415143ca4,0xfe922a0a8144d341,0x4104104d2d922ca,0x93b820824924ce4,0xae082ea6c6623061,0x4d820304a6680002,0x9000806c25f40,0x20129004c48123b,0x2461c92772547f5c,0x1913e2000092547c,0x900a800000240,0x2a0048201a092721,0xbc04804838034105,0x8050cae572594466,0x831b0041135a23b4,0x50dfd25a383c8bc4,0xde0000d000240268,0x2d600006806824d3,0xdac3500104024147,0x1278008240269ed1,0x10504ea2ac4a42,0x5f4a0892187790df,0x12f133a38398c1b7] := by decide +kernel
theorem a16 : Q 128 [0xda2c2,0xe836c59fbd00406c,0xc4dfa4cae88a5169,0x8a7d4595cca5b6c2,0x3d05482482457e82,0x414856f1e7318a4f,0xb1f02bac522bf48,0x2414081d0d70abe0,0xee20e628827ac649,0x215bcd34c2c16491,0x1da6160b0abe6d05,0x174d32b014661513,0x4000000002100400,0x208a5d0ed62855d1,0x2d153c0474924926,0x5248556a4242e147,0xc347853f1ebfd25c,0xd74902814914ba8,0xa205128d492d2205,0x281daa25290a3e0,0xa2c5055900920920,0x9240452450d70a1e,0x3ce22e22d925c097] := by decide +kernel
theorem a17 : Q 136 [0x40a9517fa2f,0x740340a85038a709,0x4924b14e4951a8bb,0xd25242c7454e96d5,0x592ad6d954956b82,0x7826124a408049d0,0x25077071e0b3c25,0xc2ffd83588080200,0x144122e7492105d,0xe0ee6ce12e17be06,0xf5884922e7092012,0xb2857e144221841,0xdc1af85df0b7d106,0x748b9c00a04a250d,0x705be0ee20e6cd10,0x5f5889216fc51092,0x4d9c004caa82c514,0x5a49b15228b21565,0x20b20b24926c145a,0x178d1f167e3a7f49,0x783be1abc4240844,0xb2505424c6bc5af9,0xe7917ea93e0e788b] := by decide +kernel
theorem a18 : Q 144 [0x1248,0xc1d292249201e912,0x42c82380376401c4,0xe8516fa8f86c761,0xb34f0daef90d89f9,0xc52460e228924901,0xd73673670771079,0x15d63209349264cc,0xd0bc74f8d1f1d3fa,0x4bc78f0d5e48a4c1,0x4100cc0f8b3f357e,0x3a7f4d3f30fc3570,0x1048201049291c9e,0x22e137c79c45faa4,0xf007c000080000d6,0xd6107c097835838,0x758800001002161b,0x9c303885840710b8,0x6ae006070000350e,0x4e8e0001481a8a69,0x55a38520534814d2,0xb0148a46b496d1a4,0xa69442e51e4265b] := by decide +kernel
theorem a19 : Q 152 [0x200800104,0x484117fa1da37746,0x4e901c1c3ac52512,0x9451048422082cf,0x773184b864f82bd,0x6290842490403282,0x10d7057e0ee63167,0xe853a598003a0080,0x2400c5c208c7d1,0x7ba1da617480e0e1,0xd6292482482461e1,0x20a1484905de107c,0xd9c147863f827d62,0x62e0011000010,0x46808500d010a153,0x3082ef277e571f91,0xdfa577e95b7e7110,0x12461e8b9d103a,0x317460f821d2461e,0x92412102d0d705be,0xffc41cd9a20feb1] := by decide +kernel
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
theorem a0 : Q 0 [0x1a8068050,0x5570082a5c000,0xd00a38004885641,0xa894e555f97072a,0x83e4f57292e50c77,0xde28140a49259d51,0x2050a85053685c6a,0x524b2829a965055,0x24532aabea85fab8,0x35541c15f565325a,0xa8b0000043485b80,0x480500000af00120,0x1500001a01d0124a,0x1c4214ec01ba0be,0x5f5c1ff07ca83f3a,0xbe5c3f90a721e292,0x492e5450540a4827,0xd25a41502925a401,0xa0500d41498a3aa1,0xdbeb83be0c372fe,0x1b62f0dcd790f1e4,0x25c5498a33145145,0x9423c5098aa8cc50,0x58a7b14662e0c508,0x797062a4d591ab83,0x14594515aaa8cc50,0x583fc4c1dd5541bc,0x506709bed519ca5b,0x15aadd3d8a28a28a,0xb1417c82f8a1b15,0x5198a0b14517562b,0x83e4c55415d504f1,0x411c5618a0be4521,0x86d5518a0be757cb,0x9f86d8bc36c30df2,0x1b03fe6b643037e5,0x56ebaebb2bb29cdc,0x64b7416137426737,0x41673f1bae817813,0xca4b7416132984ce,0x6e82f976539ba0b3,0x190c26737417cb87,0xf2bde1b2186eb7c8,0xf84cb7cd6c36ab9,0x4b6aaaaaa1354c6e,0xb54565b54162b39a,0xa0b55501700f7daa,0x2b3daabb158cd545,0x84d531aa2b55aaa3,0x15aad55190c862b5,0x586c01c878aaa331,0x96c2673159ccc75b] := by decide +kernel
theorem a1 : Q 8 [0x92489e58681,0x499e54492054a85d,0xd7aa24080d768549,0x9500699019a0b50c,0x180e08d98034ec6,0x4a61b858a389386e,0xd61b0370dacfc6c9,0x61bc524925ca8a0a,0x81490b7a4b482a05,0x24b480340a01a86c,0x1c51d50c0180c36,0x6b13f11f0dbcc378,0x86d0643167e71dae,0x15edb5a53c8cb854,0x42785445795c6e15,0xe15fc2af6f0f6a8b,0xb0ad3e54d3da2aeb,0x23caea29fb5b9115,0xe55115e55115e551,0x45115e147444ff2a,0x889be12fb65c1344,0x276bed115da63445,0x62b0bf4456e9ed11,0x58ad5688ad5199a6,0x9a6c25b3754d9a0b,0xd5a6682c062b34d8,0x75d64669ef5919a7,0xb9457aebac8cd127,0xd447cd3d88b887c2,0x9b35a7ab4e181fce,0x101e0f591cab4f0d,0xf6db1b8df62791e,0x70a886f0a88af2bb,0x6107cb3edbc8bb84,0x68ab916887fe0f7c,0x6e37dc890f06d121,0xe0da22bcaa263f69,0x479d4b78364359f4,0x43663c706cd61fbc,0xee510dfbcfb1bc1b,0x44564355a243e425,0xd12190c3bd11586d,0x5669a1ce1afa9ba9,0xb2bb49ba9ba9a5b0,0x9bb485bd3ad3cf32,0xd3298d5611f8371a,0x8382feadc64b71aa,0xfbaf100000020104,0x16039c2000041012,0x2010220104fa0,0x48250a8540555f17,0x62a838bab1437c0,0xbc9602f880402002,0x35c200100834,0x304685001008215,0x5c24001100af0920,0x2aaf8a19e28438aa,0xe2b8381392c03f1] := by decide +kernel
theorem a2 : Q 16 [0x924924969b,0xc96482cd24d6992,0xb69ae7ba1324925,0xa649ee1d4d699293,0x184c941934b36c6,0x6c0c91c71bf1b736,0x464a6ca74325a66c,0xc94d80e17576531,0xaf00000020104160,0x4008001040800008,0x4080019f4812094,0x2a1a78055df14962,0xa878aa4e292c964b,0x59e2010080080001,0x201008346b0460,0x1001008204008004,0x2432f00ad5e2a0,0xc5418aa1e2a0c964,0xb59e200009a58601,0x644200046a067,0xc00c800c2d304802,0x10c866111b4c0209,0x2533a364a6396af2,0x592f950fe601f941,0xd24b8de29248540a,0x5144034972d0290c,0xbcb6242a0526598a,0x8d0319d1c145883,0x6d5e4b2586d43c36,0xb30dace364be5672,0x4560084812524510,0x505dd616f5b0c4a8,0x2ac2a82808685e15,0xfd6bc20f863db64b,0x924010911932aa4b,0x308d41649e849451,0x6092010d0bc30f85,0x5f5af2cfb6c96814,0xa49259d512050a8,0x5053685c6a060a2a,0x49650542a5941549,0x164ac2d545aa29ea,0xdad168b2992d517f] := by decide +kernel
theorem a3 : Q 24 [0xeba,0x47e45f2ba135426e,0xf2ecae9cc56a84dd,0x9790d86c36abe426,0x1b55ba0b0586e525,0x92dd6a1eb352775a,0xeff4c96e3c524ea4,0x47e1040a48209208,0x5ea010290b32828,0x446f021083e0f7c1,0xdc59c59b6c0bd249,0x11784102924e840a,0x36a8030814925cb0,0x8205040221f48221,0x7810840f089e0f3c,0x1dc59b6c09d24924,0xea06289d492e5cca,0xc55029275028e890,0x28073d8a2a89a810,0x6209aef84c961379,0x7f5a9384c96fb25c,0xb880000010081211,0x80010f804020440,0x3402044042806a1,0x4884d69a8407211,0xc8ffa0d07ca87f28,0x3a5074b87f388000,0x240200a42000e580,0x40217015a0900800,0x32c8861403008844,0x299d1a1cc2c77c71,0xf91df38f2b3e5671,0xb01fd7520f207857,0x7f52dc3ac303d466,0x5309d8ec70c0f5a5,0xc3ac303d6965309d,0x8c7ff5a5d8ec70c0,0xec70bfd84e181c30,0x329c0e86b1f0c0e1,0x81c30329d8c06e32,0x9b8dd63ef0981392,0x48131192e0ba609c,0x142633c138ecd604,0xe0f7c1e78131192e,0xa49ef428eb8266b,0x4e0a1319c902705b,0x51c1382e09c7620e,0x44f36f3ee0efe59c,0x1d7c2b92e09aa339,0x284ce79f725b4c72,0x5c135467826131cf] := by decide +kernel
theorem a4 : Q 32 [0x21315,0x920b0585bf34cac1,0x72b0586c562aa96b,0xc555d9c73784e15e,0x372a2b2cf82aa58f,0x1d82c88ecac172b0,0x5857f3f7a5caff95,0x15e3055497f4c56f,0x1f7959ca22b855e8,0xa2e3b9554a9f2aae,0x2492482c9059253e,0x49a49a7b2416eaa4,0xa4c905924ea69a7b,0x24172aa494b9327e,0x6a6cd57f15b07aab,0x2e69269479303159,0x3ac8c928727fd456,0x4ee2b26f04104104,0x1249267257041041,0xb99a4f2092486c96,0x193496c5e79e766b,0x2edaeaef06ea4f06,0xea9f4bd5e3880000,0x4004020200004100,0x9904e80008040400,0x80120982342a42aa,0x78bb3155dc952727,0x6763d5e4f1915921,0x33cd34c2c0645641,0x3cda0a2c88ed30b0,0x1d34c2380a3091f0,0xa89a2b54f15acb8a,0xd5dd6734eb3fab57,0x15497d028149244a,0xea289128140a271a,0x85492920a2a5a451,0x424f592aa9eae2ab,0x7aaaeeb352759fd,0x58b8c9240dcd34c2,0xc064935ba127e11c,0x64659d30b01d243,0xb3007858690d53f,0x66b2e437990d49e3,0x7ab0de21b59a492e,0x5205031449248142,0xa3a123a491a81474,0x50944c5006917610,0xdaa7ecd65c36aee1,0xb5270de26362fe71] := by decide +kernel
theorem a5 : Q 40 [0x49240a04505a,0x32f5144925245502,0x8140a5a449d40c26,0x12811628b22e7555,0x3d52d7555dd5c566,0xa4e20fab17140a05,0x2152464ea2891281,0x40a271b027055521,0x532fa920a854b48a,0x285deb254d6aecd5,0xd9aaf359a0d67dc1,0xc5c521524918fa8a,0xa8148542a1564d4,0x8925a415029485ee,0x8116280346c172aa,0x9ad52cf5476ae2b3,0x2587f8278a62e010,0x800000c3c200100,0x8041068062a01000,0x2010120008817f84,0x9014d62e229638af,0x317159b7f87b823a,0x49201f260e902818,0xa24924ea06688bfd,0x240a051d1401a90a,0x86138464a6d430a2,0xa10d9acafca5c36f,0x30da0c37898f57ce,0x3249010ddce02c86,0xe69a4901813f6698,0xbde42446d384b330,0x8e68c88c105c272a,0xeb3006ce8e65708c,0x866b57f57f21bcc8,0x6aff1b4190d67c37,0x8a4924b951475029,0x245de94b600d0292,0x4cb31d40a854319d,0x1a8618a3aa10dc2c,0xadca3c363b0de21b,0x59c6c0ff95980000,0x2900900a0002e700,0x2403a00008403a0,0x8420180d00e00d3a,0x2143935957943f2f,0x3e71e507ce243097] := by decide +kernel
theorem a6 : Q 48 [0x2a4c5198a28a2c,0xa72e284c55466282,0xc53d8a3314e3c538,0x794dfc549ab4354f,0x628b28a2b555198a,0xb377898acdbd5c4,0x53170984d519ca5b,0x15a2dd3d9b39af80,0xe501ca230988e5e4,0xd3f901f21b0d88f9,0x11f2230188c36d3e,0x2301bb394ca63b1d,0xbcd5dd7bd43d7bc7,0x75b50771e2924854,0x28a3346cea2890a2,0xa524494867f12753,0xb158ac550b145b2a,0xbeea8ed557754763,0xb50fb5a838b8a150,0xa90a9235f5144a54,0x2e15c09c550a8515,0x3a7a922a91a3a922,0x8a2d9584f54d5d51,0xdaaf31da87dad41c,0x5c524900d2950b14,0x493a7a1458884e24,0x93a8073d8a28a04e,0xd09c554b6da235f7,0x118ed55d5dc46f2e,0x231df0d41e5c5249,0xf934f49d42c512,0x468e92750b3449d7,0x6629c5006a28ae11,0x84d69e2aa54510da,0xfb8ec761b7986d43,0xc363b31a83f38c91,0xd0d9ce0b2321b9a6,0x905813867f3d9a68,0xc88e519c01e118ae,0x8705c53672aae8cc,0x1e6761190d7dc76,0x3b21c6790de71b50,0xf21dac378a48cbd1,0x93a49490c7d187aa,0x502925ce93946ae7,0x930744a05732981b,0x8a72a9e4e7273255,0x4e0daa4b7ca7e76f,0x39dace7666f1305f] := by decide +kernel
theorem a7 : Q 56 [0x20004020041f08,0x80410080429f8,0x4802010008842098,0xa80404905d014d62,0xa078a3b1711497c7,0x5c9625e0cf249222,0x139a616032488cc4,0xc260a4c88ccacc2c,0x176d30b101d53ff4,0x6615184570b159fb,0x8aed68b4598c962b,0xbf5516082082082,0x9b34976504f9c104,0x12493c73b7241118,0x2493231406033586,0x3b29f5976192d867,0xde5bc19cbe200001,0x4f9c00402024000,0x100809004100d87,0x7e8022004824949c,0x553a80a6b2476494,0xb928324f7f5c19bb,0xe200049498040048,0x1404927b0480002,0x42809041601c7ae0,0x90680493a1d7800e,0x83a6b347669e79a,0xaff63259a24e6df8,0xc9243c79a698582c,0x9223b4c2c161dfcd,0xa0a2e9a656028cc2,0xa268acd62b1d8ad8,0x3c6fd0622f835715,0x4b1d240a052476ea,0x288144a3524b4881,0x40a076a894a43af8,0x28b141564a9ad51d,0xaa59eaacb8db92c4,0x3f06298ba49201a4,0xa682a052494aa682,0xa352491d05474f29,0xcfa48a82a05134d1,0x1c2c076b27f59701,0x92c078315a2e514f] := by decide +kernel
theorem a8 : Q 64 [0x68842478000,0xd01b496c52000291,0xa0a691983752a8cc,0x1a29029a54029d48,0xc0d66bb1afbd8d21,0xec66bb1b57d8e161,0xbc512a548ee91bd0,0xd028152c8612924,0x94ba4951a919d252,0x4437483f14956b20,0xae4ab5c135a88c76,0x5bfb31192c468fe5,0x308f49240a14519a,0x477514492050a969,0x1252227c55029d40,0xc2612811628b254d,0x6a8ed52d7549bc7b,0xc962bf8317140a05,0x249237a8a205128d,0x40a076b0982aa925,0xa440a45f524150b1,0x41564a9ad5277547,0x6aecc79d062ae10e,0x2e2924806902858a,0x249240a16d462493,0xa819ec4a7f145503,0x9b4940836ad4466,0xb118edcdf6623258,0x8c6bf87839710924,0x6749009248be824e,0xa428092096510bc2,0x4248ea82844e10d7,0x770afe20e22ba20,0xfe228ea9108a0b01,0x32227cf400a0b245,0x10aa6447481d2451,0x5d4664c6bc3bc87,0xf95fdb64bc28e924,0x9243751415029215,0xa948811524b482a,0x5217a92282a860b,0x846a9ad542755e6a,0xe2b36ff13706f171] := by decide +kernel
theorem a9 : Q 72 [0x99e200004925,0xd263a45f468e887d,0x25be0af4924900f9,0x4bf514150292496e,0x9490540a49691d40,0xa42c3208e00c0700,0x6a00e1cac20b4686,0xcd68ae7be1b1d86f,0x10da0c8614fce292,0x49288448f889f0cf,0xe253c4aff467e0bb,0xc9248c86e699d808,0x8c17244a79ecd30b,0x127e466611cc2c14,0x46bbc5367426c829,0x2cc870acc2235de8,0x6121a43a1f9e790e,0x33c86aff1b807218,0x1b86f1000a280044,0xa41a0011000247,0xa41d068a41aa5408,0xa93020a2054d6aaf,0xbaaa9ea9ac83d77e,0x16abe2e20d108941,0xa3510c541a00a051,0x464c011540000441,0x25c0090105102a6b,0x54d6ac27aa6b2076,0xaf85aaf8b880064c,0x1a4804c400035068,0x11001d1c80901350,0x351ac554b0426b85,0x7ddcdd53e15df84d,0x70aafcb880024b80,0x1d028110000a4520,0x4429240a52148948,0xa45229a4e6b94ec0,0x6b35d8d7dec66bb1,0x8ffd8cd7637d7e71] := by decide +kernel
theorem a10 : R 80 7 (p [0x69a9fe,0x9cfa9ba9a13769a7,0x53753426b5eed29a,0xe6d34f2eeba84cb6,0x333196e947f3ef71,0x8eccdd53dc6bbf03,0x55f71e2000004000,0x948247746ce8cbd,0x27ba23f49ff039d2,0x49249eea282aa334,0xa490a2a52415549,0x2d20a814a44af82a,0xb144ef40e5512a9a,0xd526f5476ae2b325,0x8c786f8b88001a00,0x8800000133c24df4,0x8de8d7d193a22f49,0xcf035d21524926fa,0x8a0a81485428a964,0xd48811524b482a05,0x263a91022c50550e,0x5708d535aa4eea9a,0xbabb3227418c3867,0x8b8a4924a5514750,0x2924a2e9020cc6c7,0x45492474750294f6,0xaa18a0a2a253448,0x4cd6131af098edaf,0xf661325bec31e5c4,0x133c0014000840,0xd0025411806a8035,0x68ce7cfc9a7f26,0xfca6bf297e430b7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 87 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x582c1,0x60b4d9ef05b4c16b,0xb1982c169b49c8cf,0x6d7c6679e97233be,0x75ce7b4da7434d9c,0x791edf35ecf1d937,0x69e2fc9619f066ff,0x1198cd763389e6dc,0x66d9c6743199af34,0xe67c6743a1d0c666,0x5eb715cc7d0d46d9,0xdb3d0e27c578afbb,0xdd78ec76f365e3b5,0x8f6b57ed1f114514,0x51416282f930e286,0xc55466282c51452f,0xe2977c98aa88d52d,0xe29671586282f914,0x861b5546282f92bf,0xccf70d96c3655c37,0xc86ca7f35b21aaf9,0x28ec9cd64fc9bb27,0x79acd0617c0b82c1,0x60b05dcc9782d860,0xb1982c160b24e0b3,0xdb4c8f917b982cb6,0xc33982d86c321f3d,0xce641da3b07d9b4f,0x68ecbd66b7dabeaf,0x1c5d75d76576539b,0x8c7fba0b09ba1339,0xba0b39f8dd747b8e,0xf9473ba0b0994c26,0x737417cbb29cdd05,0x98c861339ba0be46,0xff2e9c371b0dd6f9,0x1ae1355f25b0dd6e,0x52dbac678c717eeb,0x1dacd670bc0782c1,0x60b05a4c165b05aa,0xc17e30582c5b8af3,0xdb4d560bb982cb6c,0x35582cb629eb627e,0xb65b68f19c964b68,0xeb1d06b7c964b59e,0x2aaaaaa1354c6eb5,0x4565b54162b39aa0,0xb55512e23df6a8ac,0xf6aaec5633544384,0xd531aa2b55aaa315,0xaad55190c862b558,0x6c3f90c3baaa3319,0x6c2673159ccc75be,0x9c2c37867e9dac2f,0xb5785e4b0582c160,0xb4982cb615c16730,0x582c1613c2383f05,0x8cc1bdcc165b05aa,0xd460bdd3827519ce,0xb6d1d8b81fc1b475,0x7e05f5603c9601f1] := by decide +kernel
theorem a1 : Q 8 [0x34d55ea7f53,0x7536576937537534,0xb61376950f4eb4f3,0xccb4cbcaad1b9ef7,0x19b730e4bdc63fdc,0x6addd615c0000008,0x4105855e1000020,0x8090001008110092,0x6f048250a854054b,0xe2a2f14d78a5fc55,0x4e3dc5b89709e010,0x800800053e10008,0x41a018aa9400402,0x861e120008827f0,0x9202a57154b8a89c,0x534e29771de2bc47,0x847000006a01a014,0x187804159d000,0x68051c002442bd4,0x13a8bb2a4f950fca,0x67f2649e51cf2a8f,0x7d83f00000434a87,0x900a00009fc004,0x8054000068074049,0x2a08d4210b006eb4,0xf948e85cf3f265f9,0x2bfc8dfe53b90c17,0xa49227961a052679,0x51248152a4debd51,0x20406bb42a4ca803,0x4c80cd05a8608d98,0x28aca84368fd079d,0xf0d98f0da670d957,0x8d8a70d87fa58cd2,0xfa5749e5ba196e86,0x3391e3381d2e074b,0xa18cd23d2fa68fe8,0x63381c0e86d1e074,0x3719acd7c1dd79ad,0x838cf8cf0b62ed1f,0x1152628cc5145165,0x46e284c55466282c,0x53d8a3315178a89e,0x543e2a4d5a1aa7b1,0x4594515aaa8cc505,0xa17898ad07aa81c5,0x3fe1309aa3394b62,0xb3eee9ee866ba18e,0xc9fecc6392c3781f] := by decide +kernel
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
theorem a0 : R 0 1 (p [0xb0582c169,0x30596c3f82ce60b0,0x582c3b86f0ce0b19,0xaeee60b2d82d56a3,0xbe5bd5615ce6732,0x1e13c2383f21e0dc,0x1782703e05c07807]) = true := by decide +kernel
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
theorem a0 : R 0 2 0x3807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 2 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : R 0 3 0x100701e9007 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 3 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x25f4514514be8a,0x28a267d14514a167,0x48b3a88b3a884422] := by decide +kernel
theorem a1 : Q 8 [0x19f01088a90,0x25204948a24900f0,0xe8a28817403e007] := by decide +kernel
theorem a2 : R 16 4 (p [0xcfa28a20,0xcf8080067d033e02]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 20 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x7800042240000e0,0xfd20003c200038,0x21120003843000,0x4492524800c00420] := by decide +kernel
theorem a1 : Q 8 [0x7840002404e924,0x9d487bd44000009,0xbb03f00b40004dd8,0x1787de48a01fca01,0x7900000122180184] := by decide +kernel
theorem a2 : Q 16 [0x1001000000f5,0x1291204f145bb,0x111b65b6c9684edb,0x65a9291203f14492,0x405e231256db1409,0xdb2d940004080062] := by decide +kernel
theorem a3 : Q 24 [0x913eead965,0xba5b0556da8db6db,0x6ccadb6db524858a,0x29124858a2912894,0x524490a9287dd280,0x9d214fba8928a01f,0x48fbc5054928a017] := by decide +kernel
theorem a4 : Q 32 [0x17,0x7000002220480490,0x800004000000880,0x11006ec446d96,0xdb25b6db14b400a2] := by decide +kernel
theorem a5 : Q 40 [0xcd801963368e,0x65e4401b00900829,0x918a228047047040,0x44522323b0476181] := by decide +kernel
theorem a6 : Q 48 [0x9249,0x5a92492810000011,0x609065c006092c,0x41824040a409010,0x48260a41819a4106] := by decide +kernel
theorem a7 : Q 56 [0x1249b20144208,0x92c9210218002040,0x10000088492490] := by decide +kernel
theorem a8 : Q 64 [0x26ca2932c8,0x49681491d8125a0,0x524540020004d329,0x2292651593293476,0x44928a2812509494] := by decide +kernel
theorem a9 : Q 72 [0x492,0x2c8492ddddb6db6d,0xb6da13b5003776cb,0x6d9684ed506b6db6,0x4b6c933dde9a5b02,0x7a609cd6db25d254,0x95aa00100904915a,0x4859020140a60b2] := by decide +kernel
theorem a10 : Q 80 [0xb46eed16eb,0x6da2db6d1ac16db6,0xe451b6d07f6db6da,0xbdc22fb6db41f8b6,0xd56db6da0bc5a000,0x5ee8bc01a8b41b,0x803556da0bc228db,0x6db6da0bed805b25,0xb82705a929ad96e0,0x9ed6eb6d2ef26c92] := by decide +kernel
theorem a11 : Q 88 [0x1302009912,0x82b6d1a8b425ad2,0x4233316eb2db4122,0xdb776b9edb41f802,0x5b6db6a27bd73db6,0xda0dd1b6d96db6d4,0xf776cb6db41784ad,0x15307bc60aa68d4e,0xdb6db6db75b6db6d] := by decide +kernel
theorem a12 : Q 96 [0x20800504000c00,0x8601ffc9a652691,0x6902fa4905f4b448,0xb8201249208f,0x2bc495b684f8a04,0xd4b46000824811d2] := by decide +kernel
theorem a13 : Q 104 [0x1241bd0ed28758e,0x1e920ce906fd82c,0x12574837a810071c,0x81002a012419d0e,0xd1c758e00e906750,0x21005004904a0816] := by decide +kernel
theorem a14 : Q 112 [0x924922a4,0x924a40800000008,0xa40be92090830820,0x4024b04160b00a21,0x440287004080250] := by decide +kernel
theorem a15 : Q 120 [0x474ca6000,0x7745e00002800800,0x8000040004924948,0x2492532c124904a,0x6089c15b365345a4] := by decide +kernel
theorem a16 : Q 128 [0x4780113809248,0x2980c86000910482,0x4a41f8117810e8a8,0xa4a29022f01fc60,0x160001bb00087000,0x7f084030c95a03b8] := by decide +kernel
theorem a17 : Q 136 [0x100500004b896db6,0xcb45b6eb6ed68000,0x25d22f000b6d415,0xa135682f45e8db6d,0xb6db682fb75a0002,0x4100906f5020000,0x204000a00008f] := by decide +kernel
theorem a18 : Q 144 [0x8f1,0xbbddadda36da113a,0x28a28bc2285b68b6,0xdb6d098b6d92d968,0x4edd2d9b5b680000,0x438ddeed00007f0,0x16ec002db55a27d5,0xb2eef776db689fb6,0xdb6dd6db68100920] := by decide +kernel
theorem a19 : Q 152 [0x481bb0000,0x438001236ec0000,0xfe0000077095a04,0x1048a4128924837,0x8492490492402816] := by decide +kernel
theorem a20 : Q 160 [0x133,0x3026600c2d9ad16e,0x26dc138b00013330,0x26600ddccc5a1392,0xdb4122db44fc5800,0x481bb000004b8133,0x4cc0500a980090,0xaa6012000376008f] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 168 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x800480a08,0x1a3400000060,0x7100000001200006,0xa04026000a000000,0x808240000002000,0x2800002a002,0x810000008800000,0x60700050002103,0x40100e009911ac03] := by decide +kernel
theorem a1 : Q 8 [0x1241,0x2410282410412402,0x424920143824804,0x10800d00440001,0x1e249248e880,0x1d201a48e8928c94,0xe286601c50a41280,0x2d40000e00c00080] := by decide +kernel
theorem a2 : Q 16 [0x5c600008482,0x182410c905b26d6a,0x49200f4b48924b41,0x1c4806a416322399,0x549007a096510000,0x12020140000090,0x8c00000049049049,0x814920a0490081] := by decide +kernel
theorem a3 : Q 24 [0x8e0040000010a006,0x1aa28002380300,0xc001b80000009c,0x200003fca2900600,0x1f80001780010004,0x12408006e0017800,0x3e240009c00007c0,0x80020920400000,0xd012001b9250800,0x17014000000422] := by decide +kernel
theorem a4 : Q 32 [0x2ab8000400240504,0x4001a00155c00000,0xa088007f0155c000,0x4000c0e000003b8,0x100000770004060,0x12037a000c0004,0x700000219000138a,0x70004f0019c01b85,0x5f034014cc15d,0x400f000278000102] := by decide +kernel
theorem a5 : Q 40 [0x4829d29,0x500d411a82349240,0xdf11892b6d8a04ed,0x96ca000090140019,0xc0000080064cc25e,0x2f88400ad000,0x6590092500d900d8,0x416991184f847a64,0x47331267ad6632c8,0x4fb2c86616733992,0x9b219c8ed9992405,0x7d6e812fa48cb3a0,0xc4611fa629b3847,0x479911e11e54000,0x871a0000278020,0x4220021c00080000,0x4000c49204003f00,0x7f000200082481] := by decide +kernel
theorem a6 : Q 48 [0x17e,0xc8000000016e1,0x88002200fe12,0x400002ab8002be00,0x20000047010c90a9,0x24854a4892428499,0x4128000210000c0e,0x1000c48000040,0x7700040032053a] := by decide +kernel
theorem a7 : Q 56 [0xc0e0200,0xd000000001dc4998,0x6ba42a4835d29126,0x978a0a9251406f00,0xd0090000000019c4,0x998678001a003433,0x800000017c499863,0xc8c2fa6564cac926,0x5033d40c79815e00,0x6800000002e2010,0x80005f800040027c] := by decide +kernel
theorem a8 : Q 64 [0x10001001292,0x800016e002024003,0x4006c400fc009274,0x2455492485912894,0x5244000000b4e800,0x12b46170df00000,0x2014000002bc0500,0xd000685012144,0x24ca45037f4936d3,0x2828000001202014] := by decide +kernel
theorem a9 : Q 72 [0x1a000,0x200004a52073800,0x9000000000300001,0x202d38015a2100d0,0x32c884d0584c88c,0x12484ca1b30bccd1,0x3723915704d1c894,0xf239111e11b3846c,0x84fe644784689a8a,0x2aa20348541cea2b,0x22a924833e2b22a9,0x2d229204ba885143,0x7c31d509aa280c52,0x988d514462311847,0x80d5018000840010,0x800870005528000,0x17e000a00012068a,0x80021c2801a91554] := by decide +kernel
theorem a10 : Q 80 [0x8004809000000440,0x740010000,0x4112000001100000,0x80000000006800,0x8000129481de00,0x2400000003004854,0x1dea2aa2a924835e,0x2b224b48a4814ea2] := by decide +kernel
theorem a11 : Q 88 [0x1100000124928a2,0x6524924a26520920,0x103248136667a690,0x4719643df4c238c8,0x8e08f08c0799ccb1,0xfe8039249248b240,0xa4924928b0000432] := by decide +kernel
theorem a12 : Q 96 [0x2,0xd65b21929e659068,0x641aca299643dd94,0x51459643fe5ac2ed,0x2f1929e659643fd1,0xcce5633956432cb1,0xfc0924924924a258,0x9080482242,0x4124102920084a25,0x924924a2c9249251,0x64996a2494450617] := by decide +kernel
theorem a13 : Q 104 [0x998933d6b3,0x196443d964330b39,0x9ccb2c7e19cb2399,0x803cced304f22539,0xaa6888a54f4d0453,0x31140200000041d1,0x60248008380104,0x8141249249251608,0xa4b52089099412,0x8549004256a59a5,0xed4c8a932ca45a5d,0x5a1396e96c15056e] := by decide +kernel
theorem a14 : Q 112 [0x4,0x1018200d00000000,0x40108a28a2c12402,0x680120041,0xd49159248aa99699,0x25248ac8ca8b24aa,0x6c8b55acb2cb3b06,0x590f74c80d945954,0x330b2996443c3299] := by decide +kernel
theorem a15 : Q 120 [0xd00034,0xd1a0020ca6519,0x9b04801101100249,0xa6658b55b9165965,0x965154230b299c23,0xd83299010d985e66,0x89b91c8ab8268e44,0xa791c888f08d9c23,0x6443f2223643fd13,0x5145575155101a49,0x252a3a2492151d12,0x1a9a00d230ab154,0x8c28000d00200128,0x240000000202] := by decide +kernel
theorem a16 : Q 128 [0x200032004,0x7c00028000000350,0x10c000a0c965119a,0xc6c0100047c0000,0x88001ab24120920,0x800001a8d428045c,0x68060002ad580,0x3401a80141a81a85,0x2c000d00c1624011,0x70000000c8000376] := by decide +kernel
theorem a17 : Q 136 [0xa249040200000250,0x4bd2080000002000,0x882482484bc04920,0x12894472824c92ca,0x4101080000000206,0x4092095a8211f4,0x9048212700012700,0x68400000390] := by decide +kernel
theorem a18 : Q 144 [0x2452210d9840a6,0xccb280004dc00032,0x3240040a8a201,0x2008000008480200,0x22000122212f0128,0x128948940844a449,0x281080c914101804] := by decide +kernel
theorem a19 : Q 152 [0x32000524421b2,0x68840a495c426ba4,0x9b01378144c4e924,0xb8e9265a49212210,0xd9344205248a4672,0x10d93088c8924926,0x52492400006a0050,0x1a14000d00c16] := by decide +kernel
theorem a20 : Q 160 [0xd0,0x80032e006800,0x2002010496,0x4940800010004800,0x4020013782a00100,0xd489022480400016,0x5141100900100005,0x1249000048200801,0x5a92000090000892] := by decide +kernel
theorem a21 : Q 168 [0x948,0xe0e944a041289481,0x2412094002054490,0x400401010340493d,0x7cad2530427e93d7,0x8081512401416800,0xc0080d0029925800,0x27e0020120000313,0x8c904a00102a2402] := by decide +kernel
theorem a22 : Q 176 [0x1244a4c,0x8a9325940848944a,0x64a41049269a6924,0xca6404934d309965,0x404482bf25a8e9a,0x4991157d3414fc88,0xa3e8defa036cd6eb,0xb6147d80db0c0a51,0x29128104a2512810] := by decide +kernel
theorem a23 : Q 184 [0x34002,0xfe00342c0d06a22e,0xe000094c4e0128a2,0x82288bba30645116,0xf089206d3698224e,0x445bc4c120814904,0x8240200449482bf1,0x283231282ce82296,0xc2ae921024424859,0xd04853d008011229,0x24102904a0020022] := by decide +kernel
theorem a24 : Q 192 [0x8202a56848,0x82006594412432e3,0x8101504264482100,0x232d14594d144668,0x31b004325a288e9a,0xc6c802192ca23a6,0x831b040107b7ca22,0x88bbcd06d608a561,0xdb328a311986346] := by decide +kernel
theorem a25 : Q 200 [0x89447,0x2992ca2101402082,0x522a37b80b00361,0x87524830e0280290,0x6054d00804480090,0x40aca04084a01000,0x8205241208011240,0x800400d000046,0x800d400010002,0x1edc002fe0095801,0x89c0080001030020] := by decide +kernel
theorem a26 : Q 208 [0x1,0x2434e90cf84c4f02,0x2452442432e904,0x1102812081482d0,0x2008810490cb8400,0x4b40a4090c784014,0x82008492d0290243,0x1e9040110281040a,0xb40802204002400,0x6800a8012013851e,0x24138006a476187] := by decide +kernel
theorem a27 : Q 216 [0x894813,0x4a080c112410496a,0x92b518ea48d434ea,0x313c427ea556eaa2,0x8eab5209219f4020,0x1402040849219740,0x2010102350000010,0x64024124863c04,0x202046a00001200,0x104017f82be80041,0x498241a90d3806c4,0x800000680a004804,0xe15780128006a476] := by decide +kernel
theorem a28 : Q 224 [0x4,0x4021af0000000880,0x6bc000600000006,0x8400090022010060,0x1048a2514122b049,0x32c005008688a034,0x40689a2664892492,0x499495b224010010,0x9004149804880,0xd00820089ebc0810] := by decide +kernel
theorem a29 : Q 232 [0x948024ea00049,0x2812490412,0x9a4a0dbc0120100,0x4201000001449209,0x14092492492486,0xdd2502092410486d,0xd05684908821af41,0x2200000000020080] := by decide +kernel
theorem a30 : Q 240 [0x92490a9,0x24ca652438e92492,0x8118994cb2cb2cc9,0x914524924994854a,0xd482492437e924ca,0x49948556ac924924,0xca490b6a4124a440,0x2400000000042010] := by decide +kernel
theorem a31 : Q 248 [0x400011,0x400000000000048,0xc022000000000008,0x12490e7a49971249,0x492491492152c90,0x4925196996927625,0x248fa4024924ca4a,0xdfa482492492650] := by decide +kernel
theorem a32 : Q 256 [0x3ce0,0x640019000000ef8,0x4000008808004871,0xd000008003ae0034,0x4000001db000000,0x200a49232a28,0x37f0000000003002,0x400000000180812] := by decide +kernel
theorem a33 : Q 264 [0x767,0x84000,0x1080005a765,0xa800000000108001,0x288002d3b2d40000,0x5a70169c034202,0x1020000500802423,0x1a05124121025a74,0x2d3800000000004,0x2080000f38020010] := by decide +kernel
theorem a34 : Q 272 [0x9029,0x4490487bd2012487,0xbc24864825940185,0x10430487bc24ca48,0x441291490d9344cc,0x9249360a29248a46,0x600000100000073c,0x3b3b2d4] := by decide +kernel
theorem a35 : Q 280 [0xdb6db,0x2304da4924666924,0xc2da949125018b00,0x802000144121f749,0x21249264541f7916,0x896892291487dc00,0xa04a25b44723140b,0x20925204024e8012] := by decide +kernel
theorem a36 : Q 288 [0x2452,0x210d930814000000,0x5020925249a60a29,0x24920ffb314d941b,0xf924919d36511924,0x9b0516d919a63461,0xb606865a380ccbda,0x6d9145c8cb0bcdb6] := by decide +kernel
theorem a37 : Q 296 [0x924930ffcda0,0x5149249a65224924,0x9329242ab5201209,0x3aa40800128ea914,0x1648855969141c75,0x24d260a29249b450,0x71d495cd26d68512] := by decide +kernel
theorem a38 : Q 304 [0x900000144,0x1449240000000000,0x846004c24207492,0x2074124b28904942,0x4242400000000000,0x44021000500482,0x4ea56c0800100020,0x80140824928a452,0x4d82890490d873d0] := by decide +kernel
theorem a39 : Q 312 [0x12094a96814,0x94b04008400487d,0xc0014416517dd411,0x200000021fc00000,0x87c08004249,0x85e01a620f9328a,0x49b15245b692103c,0x9085d01345269248,0x41e1476051593292,0x49d4824a4084012] := by decide +kernel
theorem a40 : Q 320 [0x492,0x4a28130380a20941,0x124005124225171d,0x4112492351c6c5f7,0x2374891d24745db4,0xa623f8955e62178b,0x8e915211bc132820,0x2104920814600960,0x9004003615c01209,0x113a46041222fdb1,0x7c030242488bd24,0x92d02923b0225222,0x74924b40a48ac089] := by decide +kernel
theorem a41 : Q 328 [0x4922474,0x14900824cb515dc,0x242cc82577c83204,0x9211f80369a29266,0x77522db488049127,0x8012491496814812,0x24f090a12151d008,0x1412445e9249681,0x491d8112125a0093,0xa80012902ca62924,0x94c9088443000001,0x44904a6517dd2822] := by decide +kernel
theorem a42 : Q 336 [0x101a00530908fd25,0x80086510487dd250,0x2894846e94112400,0x2000200087c21,0xb0af4c3ff9188c19,0x4c9040a5120b4080,0x2247600904004925,0xa048552009206a00,0x24924cb8121664b0] := by decide +kernel
theorem a43 : Q 344 [0x49256c0,0x94c10eba49248e89,0x252a9a24ea96c43a,0xf1448a0b29a00201,0x32a124128a440209,0x49d4ad810002010,0x4010000944920945,0x1241240200840100,0x2812247492982657] := by decide +kernel
theorem a44 : Q 352 [0x104b25204893c048,0x5602092493a923f3,0xd124893d4d10f3a5,0x2cc2b8a689140000,0x108020010492,0x4a40921524ec810e,0xfa89252a4a5d2244,0x5e929221df882715,0x520ae2c920945220,0x824972e570201274,0xa64972d48820b4] := by decide +kernel
theorem a45 : Q 360 [0x1084a504,0xae00022006a11208,0x114b06a124948100,0x93a02092493a9249,0x242c4904ece12494,0x810093a02092493a,0x9249242c4920969d,0x493a12e5a400490,0x485882252412d3a0,0xc849481051d41249,0xd4924921625025a7] := by decide +kernel
theorem a46 : Q 368 [0x2482010000002000,0x4112000001000040,0x249209041248212,0x2482490490482122,0x4924124121000024,0x6b436e895d62953d,0x141801004ae00080] := by decide +kernel
theorem a47 : Q 376 [0x92484feca82c8,0xb21249248a333282,0x4924530503317fe4,0xd99a9a391c8e45b2,0xc93ba39129e4714d,0x1659c2345926f299,0x33a3846880e14618,0x76d36c309b009249,0x5a035124897d3203,0x51256a92a813b60a,0xad5ac8a12fb2a28b,0xff82800000100500] := by decide +kernel
theorem a48 : Q 384 [0x48840644a2505c02,0x108280020504904,0x9040211212293050,0x40166e4c885044cb,0xc50e049149828998,0x4be0249211092092,0xa49248a4c14100] := by decide +kernel
theorem a49 : Q 392 [0x91,0x80c8a4c10100836,0xc024bff246721018,0x944a0b68080426a0,0x333366d96864d168,0x2ca8cc998415a2da,0x24b42705a35482cd,0xb2aa6cacc94d9649,0xdd903008330b2ca6,0x5929701962a6cccc,0x664a6cb2c94bb233,0x2c937e6706442a08,0xcb3007242878c2f3,0x3d3491964a3f4c23,0x999c2329933ccac6,0x4d8036600f401c92,0x45313fa82e010100] := by decide +kernel
theorem a50 : Q 400 [0x1249290d707fe,0x13fcc598af98a36d,0xb6db2db6db5962fe,0xcaafb24eec963b34,0xec87bdacd4d976b,0x2cb2c963b2cb2c7e,0xcb21985964afe065,0x96442ce659658ff0,0x6a0019bb442001,0x864add96612af2a,0x700429964a7c2924,0x5305040124924926,0x555e2124514c1452,0x49229345155d3300] := by decide +kernel
theorem a51 : Q 408 [0x59e0003375300,0x10864b7d910c254,0xe01a132042cc2030,0xc96b816b2ed0c94f,0x32cb2c83432c96b8,0x65929f0996400004,0x82240000c0200,0xd1e066cb3c0c02,0x6580001000040124,0x904824104849932c,0xcb6db6d09db6dbb6] := by decide +kernel
theorem a52 : Q 416 [0x2497fc0b45acd4d,0x9b45ac80c8480a9a,0x56ab45685ba85684,0x86b49933b432480c,0x808ccc5a1396da09,0x2d415acb65a64a7,0x99659653a9964bdd,0x32c963e8ca3132c9,0x77e6d9a9aa9b2cb2,0x5eeca67e79964afc,0x321321322865910a,0x8b26c16b2e66192,0x9e6592ef65906864,0x1acb2cb1f840096b,0x47dacc09c6592e78,0xcef9a2cb256e8eb6,0xd659659cde6ed953,0x65964b9d98cfcf32,0xc95784ca6432c80e,0x32286592d708b268] := by decide +kernel
theorem a53 : Q 424 [0xbfc004800004c08,0x240a490492c12414,0x920a00090000104,0x240000000440009,0x400000400082240,0x3a008000200124,0x9048241209050e45,0x2412490412482424] := by decide +kernel
theorem a54 : Q 432 [0x919ba08,0x800502090594018,0x510886000065e003,0x171a002100438a70,0x8500e330c313e13,0xb124a28a250c9e10,0xbc1dc307c65f3192,0x432791199491690c,0x7d25021524a22610,0x7c1dcc617fe31798,0x800183800bfc2800,0x10804e8230094038,0x1a991188cc3e00c,0x600307030004812] := by decide +kernel
theorem a55 : Q 440 [0x35f09,0x1ad1aba1da41ac70,0xf800000d8020100,0xd411200001a7810,0x902080800092,0x34743ee8768d3d63,0x805d2468e9241210,0x2c92490490594018,0x5108160000300019,0xfa0021100224887d,0xed19ba33f58e107] := by decide +kernel
theorem a56 : Q 448 [0x1238,0xf4904924165310a2,0x122aa0c1238f0005,0x8a648066700000,0xd9e04018ba004282,0x84006fe000204912,0x88bd0ed628e1d638,0xfc006be01bfc911,0xbba1da66758ac510,0x3700dfc246b46de8,0x76906b1c05e91bba,0x46de91abac1609bd,0xc035f00081242a22,0x743b58a36758e027] := by decide +kernel
theorem a57 : Q 456 [0x2477e91eba3,0x77532c4edd23cf49,0x1d12531e3c58cc64,0xe8ebce9d144a6923,0xbf49248a502491db,0xa48a69281000ebc0,0x5218fa48e9,0xc249041258039f00,0x40040000c2003a02,0x402a808008223974,0x3b473e8e3d628823,0xa472e92902412216] := by decide +kernel
theorem a58 : Q 464 [0x41036a98,0x84924274a32b8492,0xfa9880a6082f90a,0x9840f0001ac40700,0x1f7866700469f400,0x10ffd0065e93cb9f,0xb800000649493a3b,0xf516e8fbd63813d2,0x491c920b14844204,0x7cfb0001f3800400,0x124cae92491efa,0x89409247be925144,0x920925040b248e5d,0x2482494502860816] := by decide +kernel
theorem a59 : Q 472 [0x922ba,0x4dfe924825020004,0x4f00000000000010,0x11000009280f47b,0xe876911d6381dc00,0x223800001080280,0x87e00100073e00,0x8040020000000a44,0x7ae90dd0ed213ac6,0xa60ce0220001488f,0x3d123a1da41f4aef,0x5305f4949143c784,0x7f07710bf20bc677] := by decide +kernel
theorem a60 : Q 480 [0x3cb8b,0x6d81965965901964,0xa7c330a6594770ca,0x453200001fb8006a,0xaa60002110b2c886,0x146f099467403742,0x64460008be008800,0xfbc0102080000c2,0xa4893d0ed6291,0x7d63821c05970040,0x8001050840002000,0x2cb880401208006f,0xe1235a45743b4835,0x8e07f4937fa48249,0x2094c128840913f6] := by decide +kernel
theorem a61 : Q 488 [0x4100400,0x144909d24a45fd4e,0x8854c24fa4920fa,0x52d8aee924996600,0xc47192c782350c64,0x470550b295f0a4ba,0x417000d00000c,0x5380428070085986,0x14eca9d4c5aa32ca,0x57b2cb303219658f,0xd32ca53844322180,0x329900040f0127c0,0x5330008614970196,0x442214ca478841ac,0x80e14c88e469f886,0x5066f25121f64841,0x21ffc9add25d3325,0x6f8a734cc94f0ae6,0x8cc319652492d224,0x7f492c5391240390,0x7142cc30a37a8a1] := by decide +kernel
theorem a62 : Q 496 [0x2,0x4120919b801050a4,0x20482052413286db,0x3336464db0000000,0xece0008004a0000,0x40111c408040,0x4bf012fc0d44204,0x210d40010fc05bb0,0xb6d56a5bab6549,0xdd04024824cb531,0x90b30590c00010b,0xc0014000840d0085,0xe006b22311a803] := by decide +kernel
theorem a63 : Q 504 [0x2492092091a3849,0x914922514c84924,0x8a28ca1225129a48,0x2c9246424ca80080,0x400e7c002409248e,0x5d209040a8028800,0xa241238f49288000,0x803a0080033f010] := by decide +kernel
theorem a64 : Q 512 [0x24926,0xfa4964923bf09249,0x37d24ca482492493,0x5d45124969124575,0x220458a2d9249bfc,0x24926785aa492492,0x476e0249248a6900,0x92492012498e9089,0x24c74914d2014499] := by decide +kernel
theorem a65 : Q 520 [0x933d3,0xcd393ac52cd10af4,0x9241241234709440,0x28764924a2492657,0x48249249249247be,0x8253249249248f5d,0x494c92492412091,0xe7a09050cc825774,0x59494c164243c709,0x4142b48a4522522] := by decide +kernel
theorem a66 : Q 528 [0x481396,0xdba6924ca487ff30,0x34009de11a980,0x7ee1242148,0x2512412000100004,0x801a7a0925a28034,0x924924003400139e,0x400fbc2006002,0x49be9e6b149cea6d,0xf05f800037f0126b,0xa79ac52cd393c0b7] := by decide +kernel
theorem a67 : Q 536 [0x9002838000001,0x236ec000043f4014,0x10482486e9253040,0x6802200000042f,0x9028520524825148,0xdf4909c255309fe9,0x24ea46d515dd2492,0x8b4ea2483e12a984,0xf7000015180006c0,0x20b8010001a00342,0x353000013fc04f70,0x103c012283282440,0x7494d30a1909de88] := by decide +kernel
theorem a68 : Q 544 [0x2451a3,0xf4991ca3ba4c02c9,0xa11200a1e00000,0xc028006580000,0x143d960000959248,0x2402012000002000,0x4112124840924027,0x674824842904a04a,0x37b8488e12a98507] := by decide +kernel
theorem a69 : Q 552 [0x825cb4104b00000,0x40001120001c9c,0x220000220e8012,0x21a110000004000,0x94a44924a265c09,0x4d02252658517020,0x412411aa0000c020,0x4a0a0040065800,0x28b8019600009580] := by decide +kernel
theorem a70 : Q 560 [0x1209049240049,0x4202002000000,0x6800401008be004,0x112100004e700088,0x6a204d045f002,0x4041522680000200,0x8000808224040001,0xc9c0040880068020,0x4d0387002401b0d1,0x5134241201040000,0x48004cc0133014] := by decide +kernel
theorem a71 : Q 568 [0x24297806853,0x50004ff0685181c0,0x34093e14cd02495,0x174f73497581e124,0xd24a6238525e101a,0x93bb08a9b2e66192,0x9eccb2a4ecb20d0c,0x835965948f659c91,0x6594120840942111,0x12490f1400010800,0x100440012008fe02,0x147d065da99298c,0xcb2cb2a10ca2e865,0x98532ca3be88b28b,0x2cb20050f0000a3e,0xaa6000012cb22185,0x1bc26414e80c2099,0x2d715365da1929ec,0xcb2cb20d0cb25ae1,0x96519d9641c99651] := by decide +kernel
theorem a72 : Q 576 [0x267686,0x490cc640ddccc5a1,0x392db4122db52de2,0xc824004121624924,0x92090492492012c9,0x2e5a4a5b1d481493,0x2cc01a4ebaa32890,0x6282a01b25352488,0xed3409c88ed34176,0xc239847113665600,0x84080200008208,0x52fd9975347226e,0x9a2ee4723918708,0xd129e652bf230b25,0xde8b2a6e89a8c288,0xa884cb99864a6b32,0xca9bb2c834221328,0x9a996529d1672459] := by decide +kernel
theorem a73 : R 584 4 (p [0x2412092410086,0x1081004000104,0x100a7f33b422118c,0x85331684d4b7016e,0x256b427160090a7e,0x1a102400141c051,0x81c0034097e14cd0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36))))))) (A (A (A (A (A (s a37) (s a38)) (A (s a39) (s a40))) (A (A (s a41) (s a42)) (A (s a43) (A (s a44) (s a45))))) (A (A (A (s a46) (s a47)) (A (s a48) (s a49))) (A (A (s a50) (s a51)) (A (s a52) (A (s a53) (s a54)))))) (A (A (A (A (s a55) (s a56)) (A (s a57) (s a58))) (A (A (s a59) (s a60)) (A (s a61) (A (s a62) (s a63))))) (A (A (A (s a64) (s a65)) (A (s a66) (A (s a67) (s a68)))) (A (A (s a69) (s a70)) (A (s a71) (A (s a72) (s a73))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 588 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x69a03,0xf01bea6ea6caad26,0xea696f53456aeb4d,0x2007a790dea5bd65,0x31aae5a400430007,0xe020009bf8000000,0x4e0244004084048e,0x1184000006e02000,0x1780080530ce000,0x1cb0000003e009e3,0xe08924924d34d919,0x2e9a493a9a6922b5,0x66ff37f349755d49,0x9427292000211a80,0x402290800004e003,0xe010081108442210,0x81108442806a184,0x422140350ba0b421,0x161d61d6139ea03d,0x451402e00f21eaa8,0xb0c30c2a8b0c2031,0x5360384000010d20,0x7002928004f1c12,0xd00000d0420940,0x38034ee01c92482e,0x9b99a992488ececd,0x24d308e69890182e,0x601c31184071101c] := by decide +kernel
theorem a1 : Q 8 [0x248d4ea5123a,0x246a752891c439ca,0x81bd4b68d9ae21c0,0xda9ece698a98890d,0x2814924b3aa240a,0x171a81492ca24b28,0x2a922980490a8248,0x24900a4912292012,0x410290b9282a4102,0x92f4240453013218,0xddea506cb0101330,0x8e33869b08d24ea4,0x124124220948a0a1,0x2124920925a28e8,0x40a4920824020000,0xd001011c00001a0,0x2c2800d000028102] := by decide +kernel
theorem a2 : Q 16 [0x92480fe904904,0xa4920928945006a,0xa10282492407740,0x6f5144925a440819,0xd24b489013d49617,0x26204069b8a24924,0x124b44924104a209,0x24124b20a56e9209,0x2027ac108ca82850,0xa52252201c4a4514,0x8b21324920924034,0x96892033aca0a824,0x9000804004000017,0xc20010080414d804,0x1a01823428008041,0x256e20a80022004,0x70920924807c815d,0x25144924809e91d1,0x11d2491d144038a,0x101cc032628406bb] := by decide +kernel
theorem a3 : Q 24 [0x492492c03e415ea0,0xa81492053a5a4150,0x2925a47502806a0b,0xc80300024004001,0x48000000400,0x24924904f825cd25,0xd54926924d2456a9,0xb49a5b25d0dd2c3a,0x790dbb48009f0000,0x1b0000000100100a,0x4b800010800,0x8048660039600002,0x249023d2592828,0x40a4924820524102,0x824104901bd24969,0x25405f4924b9d272,0x8d5cf2057494e698,0xa4aa99e90e4aa949,0x209021d25a280308,0x149241031040a410] := by decide +kernel
theorem a4 : Q 32 [0x5,0x1c009f80004bc000,0x800008004804800a,0x8124080000026e00,0x68000978009000,0x281240800049c0,0x11f08b843c00800,0x138a700083807b8,0x4837c28001a213c,0x75014e003fc00000,0x7b80003500000001,0xa001201a9959154,0x778000073800df,0x900000d7010520,0xaa40180000019e01,0x2012416800012480,0xa00002402482f401,0x13e208582ba0b00,0xc70000002fc05,0x24001049020,0x480b788482180410,0xa82c8a08a45a4489] := by decide +kernel
theorem a5 : Q 40 [0x242a49259d51204,0x505a419f5886a0aa,0xa408a920cbe51259,0x4914c02490a82492,0xa401485012485f,0x5492449201208148,0x5485592803412419,0x74bd0805ea900000,0xc78009001400000,0xc3800100049c000,0x80020920452030e2,0x9108a4422900c2b9,0x10800047c0014000,0x840d00249403801b,0x82d32231185fd40,0x1800045c03fc4200,0x678354005229029,0x1a837414d2052b98,0xb9148d46abd21a96,0x73caac3615709f84,0xdc21f485dc1de0c7,0x2182de9a69a42df4,0xd2430dd34b0f902b,0x86e9a4b7c859c2bf,0xc86c15e000157000,0xa7800e800010,0x7000200060082481] := by decide +kernel
theorem a6 : Q 48 [0xd0000010c,0x40008800004801b,0x5922003400000001,0xe803968000900959,0x7a0000000006800b,0x3800000081e8017a,0x900802908000,0x9008e58015a21008,0xd400cb20d10a01b2,0x230484ca00820820,0x82682e8a0820b041,0x34b60ba28209a0aa,0x2d34f22bb4c91588,0x40644848a6486d94,0x1561440509244203,0x2233282cca880c93,0xd484054c90400201,0x3a100080402,0x1068062a8500800,0x1020a80022140490] := by decide +kernel
theorem a7 : Q 56 [0x92482,0x4810124904925245,0x2448140a49259d51,0x2050ba140a496505,0x352ca0aa48a60410,0x4104184e6080c104,0x10412182a8a08308,0x2a8b0c2031407080,0x9215048028049449,0x4922480482052152,0xc9431a090050092f,0x54500006a1da4e60,0x90375000a62e45,0x200486a291a8a695,0x5ae57282b4360100,0x804020001d080040,0x2010083403154280,0x40201008218050a8,0x5000885012401041,0x410613982030410,0x4104860aa2820c20,0xaa2aee18406280e1] := by decide +kernel
theorem a8 : Q 64 [0x1a7068206a8,0x7001a80351a8374,0xff0000678a5452,0x81a8d55a2b52c940,0x1a7000280000,0x3e86fd000001f7d0,0xf700996385ea0bd,0x480401484000,0x480472c00ad10804,0x19641a21403644,0x621099436d91c89b,0x81465c8e176f7d44,0xd099ef0a8e455d72,0x391870a8e44a7998,0x446bbc2367338468,0x9a8c28aa88208208,0x209a5b05d1410410,0x4d05d14104d05516,0x184062bb08208208,0x209a7305d0410410,0x4d04514104d05514,0x4623118ae94c0000,0x2010072100002010,0x81c848020100088,0x1a2182342811882a,0x4caa53a9da4e69d8,0xaea5b50a3aa7524a,0x24747754a24714e3,0xaa02dd46628a2253] := by decide +kernel
theorem a9 : Q 72 [0x1d0680e7ea5b108,0xd400e06d3a0071c4,0xa9c35e034e000f3a,0x40000077e2013708,0xb843c009209961d7,0x4920924b45050814,0x9241028205208000,0xe7800000fb8000,0x12b700000005f80,0xbd924424f6282c93,0xd482832410924919,0xdcd30b01924a9e7,0xa1b9a18f0b019199,0xa00f2b01c5367417,0xe0399ceb308092,0x4100964a0a92f540,0x100000071c20010,0x5360020801bf1100,0x4100440011065c04,0x1c24800000002086,0xdc06bc2000110000,0x2044025e12048490] := by decide +kernel
theorem a10 : Q 80 [0x104104104d11b8,0x2e820820821b7341,0x1450413415450a38,0x6c0fe2ba43000000,0xd403404000000002,0x140740004804ac,0xa4cdc45e0095386b,0xc0012006a0d00011,0x3c4027e00a03a037,0xa00cf068d4087cd1,0xba9572829a3883d,0x24ea092412410310,0x4a45050894001038,0x12000000000804,0x12a009215049209,0x248028052c2f2282,0xa201041600040208,0x1ff080041001000,0x203ee10040022000,0x88049c2480068068,0x3ee00002000068,0xd0016700000010,0x20047c052661ef] := by decide +kernel
theorem a11 : Q 88 [0x68018a038000,0x13ba64520d000029,0xa44dfefa29d4b629,0x5cfa4314d2c3029d,0x57a82f4368a33476,0x5dbaa2eda8da8cef,0xed15a253b51b4c68,0xbb6a36a24331899e,0xd31a243f694487e8,0x59d1b487efa43448,0x76eb6d368aed0dda,0x2b21aaa883c3ae2b,0x298ad515aa25f0da,0xa63218ad515aaa35,0x5895c864321857c3,0x62b5586c561b0002,0x10001c840020100,0x1008012008041a01,0x823428040110d184,0x90024f0683751238,0x346a0d8134e834d0,0x38e0009000006c4,0xe80ab80124122a80,0x100820b024f0,0x8000020804020a6c,0x4800402010220cf,0x80810e8053c42806,0x8540000006ea2470,0xd00a00001bf0010,0x68056000041a0147,0x10c0014f10ac8275,0x12980000047e1000,0x208090001008110,0x80ee8120942a150] := by decide +kernel
theorem a12 : Q 96 [0xd00d001a3,0x50083752d8050340,0x3fe0020d00ac00,0x34034028e018f009,0x10ac9d08544a60d0,0x6814b8346a0d5283,0x40003ee00342c000,0xd06a38061c0028f,0x59048ab3bf143820,0xb04105820820b34b,0x60ba082c104104d0,0x5d14104d05516184,0x62bb08028f02104,0xd2c3008369029080,0x9008a038015a21,0x80032c884d0588,0x500d911824909943,0x69dfec5344379134,0xc65bc0a263c8aa43,0xc2ed33799a26e151,0xc8ab8268e44a7854,0x72253c23661c2364,0x479911e11a26a30a,0x2aa2031451438a2a,0xedd398aaaac55556,0x28a288bc3dea84d5,0x1406294c46a8a231,0x188c2fe0354060d0,0x6813f8018d41aa5c,0xe800079c6a01baac,0xd06a3805dc00,0x27759048ab3bf12f,0x9a6889c3bfa9ba96,0xcd94a749ba9a6321,0xd216fa75a44dfc90,0xe5a6531aac4ce257] := by decide +kernel
theorem a13 : Q 104 [0x1d,0x57e00000000157,0x8010001021010508,0x40000015b800001d,0x1022000008000a,0x9c0029f0004042ec,0x3ac3ac33f7d406e8,0xabc54f2ba63d426e,0xc30c3080dd69c308,0x4dd09c2000000402,0x29080000a7c02010,0x2200420102202140,0x350884429d508a84,0x200001200a46a400,0x600000985a63,0x410c2a18210a0040,0x2002080080408420,0x100804020d00a01,0xa140008012000886,0xa124102814854854,0xb14d4152050a8142,0xa050b8d40a496505,0x4965055245304c00,0x4100804105814,0xb840100004100804,0x1058090001008110,0x811e8120942a150] := by decide +kernel
theorem a14 : Q 112 [0x1242a0,0x9209240249491049,0x92081485c94152,0x81497a120128900,0x26431bbd490d9602,0x26611e519c8ed91,0x2003400000000000,0x2c740004804ac800,0x1a0034005,0x9c00000004d9c040,0x108400026,0xce0009000011010c,0x28068084d05a7542,0xcc30800026961804,0x148400048040b1c,0xad108040019644,0x2682c42806c92218,0x4264a699019a68af,0xc56fa9ba9b2bb49b,0xa9ba9a13775a69a7,0x97752deb2ba0b969] := by decide +kernel
theorem a15 : Q 120 [0x49244f,0x2c340a4cf2a24902,0xa542ef5ea8902035,0xda15265401a80301,0xc11b300680719d1a,0x4924b95141502921,0x73a4b482a0524b48,0x340a01a82931475,0x43249037191186c5,0xbf34d249027edb85,0xaf348238cb3a611c,0x644709c2301e64a6,0x23d006ea6f64a2d3,0x49b4d1140d920266,0x5528a4167e490ca2,0x994c1140d9024919,0x2406490042491588,0xc9895259846a0b24,0xf6292cc2a8a2c124,0x2092489e5868149,0x9e54492054a859eb,0xd5120406bb42a4ca,0x8034c80cd05a8600,0xc07046cc01a76325,0x3491a9d4a247448d,0x4ea5123887395037,0xa96d1b35c439cf30,0x36a7b395cc54a2a9] := by decide +kernel
theorem a16 : Q 128 [0x819416814,0x924ad01a894a0aed,0xb6ca682d032511a,0x4a54ebde54495aa4,0xaa04ed8a5a10c9c2,0x49218fa092081492,0x49004253d5289ea3,0x3122924862e92187,0xb2c60ea2492953fa,0xa242f7497aa513d7,0xa2ef5289e2e782d7,0xf62767b35f49042f,0xf0920814a5652803,0x4820525e840a4802,0x12896089a23287ab,0x9f7d4a0f487995ef,0xa0d1e8357a03457b,0x3d16bb28a28cf599,0x8fa490a924902900,0xd329248242a4b0a9,0x4895a9217951a052,0x499e5448152a485e,0xebd51320329aed0b,0x6234995006a08d,0x980352c674608208,0x2082533982a82082,0x824314514104a62,0x35451188c462aa53] := by decide +kernel
theorem a17 : Q 136 [0x1241123d09241029,0x4a932a2081490042,0x512c9044840a435f,0x435751248224265a,0x92081490042512c,0x922500d2431748a8,0x90bca8d0a9248a9c,0xa4793586a99cf297,0xbca8a06f4e54b112,0x19249248c9c5fe69,0x2e8a493492692a8a,0x6d2696c9745a69e4,0x5769f597eb23d342,0x353294645acb6506,0x4a7994c8d3d9641a,0x1906a64068a8c88e,0x328a28c6591a3a48,0xd4034307517acb89,0x3bc9cd72945efa33,0xf9ca81bd4b6a9f79,0xd4b6b99cf30361b1,0x6fa9ece5731533d1,0x9ba41121040a42a4,0x32f5ea5006920920,0x814920084a258224,0x2492752810292480,0x2144859ebd5144bd] := by decide +kernel
theorem a18 : Q 144 [0xdbc000002,0x1b3a20600,0x900d520b20000000,0xd43ba0000148a41b,0xa0a400a99c8d4528,0xd452ad21ce79002,0xa000000080024000,0x4800a50501200000,0x34000000090090,0x87800001,0x8000902148ec0100,0x8008000742001008,0x4020d00c150a002,0x100862214002201,0x24249145228a4514,0x9b1d312a28efaa7a,0x21a2442408426452,0x244da62548ca652] := by decide +kernel
theorem a19 : Q 152 [0x24920122b11,0x932a203941641c7c,0x9e810153dcb00804,0x802010080000e840,0x201008041a0182a,0x1402000410c44280,0x440248000004020,0x1039080001008040,0x900415d80402080,0x220688600d0a0462,0x2753202485412412,0xa4280a24949224,0x90082052152c9401,0xa0925e8402894db6,0x1bbfacb472236fc2,0x34487917b7be8e1d,0x1c890f06d121e0da,0x3e90d1a706c862df,0x47931e38368fa63f,0x69c1b479f46fe8d3,0x8368f3837b61bb80,0x84d304f22539bdc8,0x88a69a053670869e,0x388a6d32a021b08a,0x6995d34130b5d238,0xc01018991d58591d] := by decide +kernel
theorem a20 : Q 160 [0x124010,0x92049491448c9955,0x7300d4174c4a8a,0x3a1264000001431d,0x351a8374036f,0xd40e7f41a8d54,0x1a8d55a2b8eba000,0x10080073e100002,0x100801200804002,0x20688600d0a06ce2,0x275328140a49259d,0x512050a85053685c,0x6a0524b2829a9650,0x552453009242a082,0x52a70124bd492524,0x8920120814a54b25,0x2541200a012497a9,0x2922b248884e69a4,0x1cbc44c730ae0b20,0xe3d19899a0bb69a0,0xa8a391828b248ac0,0x2480292457dc8080,0xe5b0c4880e505012] := by decide +kernel
theorem a21 : Q 168 [0xd000ebc,0x8000004800e800,0x400000049201,0x2233282c93d0140b,0x804a4924442731,0x301d2491198980e8,0x2c88ccac074176d0,0xc074151364391828,0xa102124900520085,0x12f5292a497aa480,0x2122b27b14524514,0xc38f51445e092010,0x9074f004228a4516,0x92c124021a0084f,0x7d9cfb837ecf7df7,0xdf77a3d5e8080f57,0xba4010d3d1eab746,0x596594704616600d,0x601b384783299010] := by decide +kernel
theorem a22 : Q 176 [0x40109024,0xa48a20a0c3d6c56c,0x312a0ab0aa0a0212,0x492221398d80e760,0x32483a7466260b85,0x82c88ccac172b05d,0xb2b063fb182a26c7,0x73a890e409292571,0x45a5614183ad8ad3,0x5a88ac6d54756954,0xe40402534700000d,0x800000000077e80,0x9009500000490a,0x82490492090b3c04,0x94c6450548809215,0x492092480280492,0x914150915920edc0,0x424933630ebc2101,0x8a28a2c12402126c,0x6396c9826a00e60d,0xa8ec9366c24b3714,0x5b0ddc24804024cb] := by decide +kernel
theorem a23 : Q 184 [0x6d3,0xbfd8a6886f22698c,0xb78144c791570a23,0x5ded33799a26e151,0xc8ab8268e44a7854,0x72253c23661c2364,0x479111b234744d46,0x145575155101a28c,0xaf376a3698d1b754,0x4a76ca894ed46d46,0xd31a243b4c6890fd,0x1c3a36fa3e7b69f4,0x67fef2890edd6da6,0xd96da6dd4c65bb4c,0x76cb698cc63df464,0xad96194ca33df47c,0xfefbefbeda6382da,0x7d9cadcfa890fdf4,0x868e1eaf40407abd,0x4925aa01c56a3394,0x53494ab98ad44c73,0x954aa573036a7b39,0x54ad553399672a99,0xcda630d8f5d14668,0xecbb7545db51b519,0xdfda2b44a76a3698,0xd176d46d4486631e,0xfda634487ed2890f,0xd1bfa3690fdb487e,0x8cdedd6da6d15cb6,0x8aed0dda2bb4c61b,0x1eb80681e781a852,0xc0001d780090a000,0x24680003c7501a1,0x808200f1c084134,0xb0c020da40a42400,0x402077e00480201,0x8842682c42806,0x8110849d4248ac01,0x9248a84949261cb,0xa8a22c2832f5b15b,0xd0a82ac03505010] := by decide +kernel
theorem a24 : Q 192 [0x2492,0x1a4a692a352494a,0xa692a352491c922a,0x4ab545d74d375375,0x20b9ba9b2aba9ba9,0xba903cd9552039ba,0x8ffc7ee3efd7515e,0xb28acd3612d9ba9b,0xa9a03575d7537534,0x56ac26c3094e1d75,0x1c8f59457249232,0x212488c1a152558,0x6a0b024a28b0490,0x8492456043cf084,0x64922a125245105,0x6beb62b61895055,0x8550501045146d88,0xda1382dd42089a3b,0x788c19645188e476,0xcc81abac04756740,0x44d463ab0a8a2538,0xac8ac91544c731a2,0xb2dc073b01541724,0x88cc6c173b059119,0x9582e560aced0c1a,0x7e01c15136439d46,0x165b3bd15c451f40,0x434658b55ba32cb2,0xcb28ab8230b3006b,0xd9c23d83299010] := by decide +kernel
theorem a25 : Q 200 [0x1249201a01a,0x9a0a89444f49248e,0x82a21f80c82e922a,0xa8101b4d201c660,0xaa144d8529524034,0x94d1201a4035047a,0x2365492474443794,0x81e922a2889a6c5a,0xca934889e9209241,0x256a0884e90494a8,0xa2a0a1111c04a549,0x4a5490485691c92,0xc821ffa406466d11,0x9b6b723b2241f456,0x88888a2ee82a2890,0xbd2d224b49125b64,0x64c3efd160924904,0x92482492392491ca,0x4a82400040235068,0x21f8014008346a0d,0x10dc2801008d41,0x3885f050427068d4,0xfff107e0fbc0c16] := by decide +kernel
theorem a26 : Q 208 [0x488fe92002,0x4477410237a00800,0x24a119d250549292,0x48539b698582c922,0x3b4c2c164db4172b,0x5b6680e56028a26,0xa32a26c924823476,0x98592c22fc936d25,0xcf84701d2022edf3,0xd00785803461b854,0x4d908bf225244a4f,0x72820384c8e09e51,0xd995101086d14d14,0xda61a0410db04d61,0x4626609cca4c2bd9,0x4d1588886eca884f,0xbb4d2e7c3115e041,0xc48001008008040,0x900402002000900,0x4020904c550a0100,0x115e0a8089204104,0x1041d4d965041041,0x24d9b3d0bc14d824,0x9a280c90446080f5] := by decide +kernel
theorem a27 : Q 216 [0x829,0x3008001002401008,0x900410580412,0x98a834020804888,0x94e003021b453452,0x6a8fe9149821b2c2,0x8c481224044a0240,0x101281abd8a129e2,0x4a48082082082692,0xeca0820824924972,0x3f829b0492536280,0xc90446080cd04104,0x1058609248a13041,0x4124924f923c8ee,0x82692e88e104a60,0x80cd000008040200,0x4800080400120010,0x126121d00402090,0x92938aa14022040,0x8040008008480,0x200008249f002401,0x526002088002080,0x48888cf0412125e4,0x894848f894848792,0x25a4ca880c902101] := by decide +kernel
theorem a28 : Q 224 [0x1a28069200b1b32b,0x261f7e5165a00008,0x4000900ac0003500,0x906ac000aea0904f,0xfd498e8e00120144,0x246952a2a809147d,0x2002400012ca2524,0x28ba82a48a1e8048,0x240201021031282a,0x4010025ea8809120,0x22400134d1491428,0x3a02489416012442,0x13fc2262154d5074,0x40a8decd3292427,0xbc92564ef9a684e7,0x84df927b3135e684,0xcf83ff1f7931e7a4,0xbf9aa0e4b79e92bf,0xdcaeb3d8467d2e7f,0x7600000000848000,0x1200100106547d,0x82002482e2410] := by decide +kernel
theorem a29 : Q 232 [0x104,0x2428964044800202,0x5027450a8f145224,0x4800804105800820,0x4b9c400020104000,0xa7e1000002202001,0x2273a002480097a1,0x4200a068092f5f,0xa92920529fc068a0,0xc68decc8c030d440,0x4a06cc4d78b0b945,0xb4d05480884d4225,0x44b2026400122801,0x800000a6e10008,0x20b0010409738808,0x82000220200122,0x67a002452f480092,0x902124bd4a25228,0x2a00000825270010,0x809000100100809,0x80402012be0a8,0x12220412098aa752] := by decide +kernel
theorem a30 : Q 240 [0x4858f912912d349,0x14810da29a29b69b,0x4c10c4ed95585189,0x98b0f32932bb29a2,0xb1188ed34c1090af,0xf225225204e494df,0x4b4d34c2a08cc577,0x8b6b457915addb65,0xa4442311470a0000,0xd001253601016000,0x6eb23048342c350,0x904824238d04804,0x510890bc1a8ba1,0x20810814928a0453,0xf012428401080281,0xa024915be56929a0,0xb029bfa251292491,0x59f488a6e8a5e094,0x9d02815ae85128a3,0xe922afc84ef928b1,0x4973a90aaf1153f2] := by decide +kernel
theorem a31 : Q 248 [0x24924d345855,0x25922a9485af9128,0x32395d161542f3a1,0x2492177d1da6164b,0xb7e5a72cfc93692,0x8ba6984701d8bafa,0x616173d198544dd3,0x488ac2cd14da45a6,0x868b0b2171e4894,0x9ea5244a0db45855,0x3268228e8b23ee46,0xd56cbadda65a2211,0x411376585472b265,0x269118b0a3139151,0x18b042490b7f2252,0x4894991524101db1,0x6df28ecca880a124,0x2d7969cb3f24d34d,0x2492d474d3547e69,0xa034dfc8965f4ae3,0x84f404260bb66b75] := by decide +kernel
theorem a32 : Q 256 [0x1249ec12000,0x9002809d4f609c6,0x1f04800024280d00,0x927426f800e08124,0x924ead324d265149,0x27534d25d14d34d2,0x551752457aca6804,0x8240009002809048,0x240a427602463038,0x68048d09ae06b82,0xc2531475490c5e81,0x307a20a4282c9144,0x2acb48a133d00012,0x5260100120050124,0x9ec12000090a630b,0x8241a0124e84bf00,0x1c10d8c4fb29b187,0xf6537a617c3128ed,0x3541f0c3ff980436,0xda9ae60fc8e47222,0xe176f722607c8e44,0x5caa25f7f51c8ea8,0x392dd15713fc7ee4,0xc7f723ea2afa0a28,0x9a8ca89a0034034d,0x2ff8000581a00001,0xa160680512fb8008,0x27d00904a2897bd0] := by decide +kernel
theorem a33 : Q 264 [0x12490,0xa734d30b05924476,0x98582c09cdb4172b,0x1d34072b01466b8,0x586800004800900a,0x809000249d000480,0x70009048054410b8,0x460924f609000001,0x21404829300e3138,0x2400480140680493,0xa13dc00704010410,0x4104d25d7410414d,0x824922ba08249258,0x728392084c194d00,0x4004000052b035,0x32b8001000201,0x34d7001a0012b000,0x54d1c124b4c1200,0x193c121406829b,0x82414d827183c1,0x20d34bfe000493a1,0x3bc0070001559f41,0x242a494494a92090,0xa918a0a11292c823,0x23a41012431fa00c,0x63700451d52b894,0x164885596914273a] := by decide +kernel
theorem a34 : Q 272 [0x2052,0x469f49234b848d1e,0x129503500424925a,0x524760448000240,0x2493438048054001,0x2000480540090493,0x8b2f0123044609e3,0x37820820829b04d9,0x182eba0820a6c134,0x915d0412492db945,0xcd49821304266c86,0x7f912912911ca6d8,0x26a3a8405233b809,0x1209040a454ae3,0x8090136337a8ea49,0x2333a40a06288949,0x246a351d11292065,0x5a1662f7c742690,0x2818a3a91d5128a0,0x41041041d4d95d04,0x1053609268ae8293,0x4984b1e50f24109,0x832ea12465f40141,0x124ea492514490] := by decide +kernel
theorem a35 : Q 280 [0x8dae8,0x940340a9414da974,0xa6a6d1292494ba49,0x45469f4949114de2,0x8a415c592492050a,0x8daea28921502854,0xb4891a5d491020a9,0x5030984c5502282e,0x28b249240348101a,0x6d0b1449242a050b,0x6a312347a52a067b,0x14b9e288184a262a,0xa5b5020820829b04,0x9045141041075365,0x198a0824d2a8a482,0xa832ba0100804020,0x100820900a151a9c,0x100048004100d,0x85af4002082c0209,0x4802624000080400,0x4020101200820020,0x1b0b4e81201845f0,0x804020129024124,0xc8e08d199d004104,0x1367820ea6ca69f0,0x414992697fcb7e59,0xf28f820a6c934d8e,0x29afc934d0e67f33,0xb913f509235b848d,0x5e12750040491a9d,0x24924b40a48ec089] := by decide +kernel
theorem a36 : Q 288 [0x820,0x8342401000110,0x402010083230482,0x50ab501c8c080005,0x2400008040008012,0x80402000120080,0x412098a83402008b,0xd60408249201a408,0xd36858a249240a1,0x6d464a924ea367b1,0x4a7d4a818a3aadd5,0x136a04149820829b,0x493451410410753,0x65141049a5514905,0x5065d40008041201,0x200481249ec02092,0x4000240100834131,0x5068340244428102,0x924806929a0a814,0x925280d4cac751a9,0x248e82a36fa48a82,0xa06226c951a00040,0x2002400902402090,0x9020100824131,0x542806804c550102,0x820820a6c124d1,0x45041041d4d94504,0x1269545241541975] := by decide +kernel
theorem a37 : Q 296 [0x1209000841,0x2015002090680012,0x1d0020140304824,0x3802414ca018241,0x41049075364628a,0xc10493638249a5d7,0x2ab82080c1f9832f,0xcd250a9524a5019b,0xdd9b6246ef5aa35f,0xa4a567e22a7a01a0,0x5985131401a8cfce,0x4a03650008041498,0x40208008010a802,0x100001200820b00,0x8241315048040244,0x4547020400008040,0x2002004810080400,0x480201048262a8,0x500100c8f1540409,0x2490a8142a373a8a,0x24902854b4891add,0x491020a75030984c,0x5502282e28b24a54,0x900d0a8101a6d0b1,0x4152492050b6a312,0x357a4ea0618de297,0x3c510309b498aa96,0xd48152a373a0500d,0x36c281492485946,0x76a312353a4a4ae2,0x29fc514b4570556a] := by decide +kernel
theorem a38 : Q 304 [0x12d22492ca5d919,0x5989d24476931c9,0xf458492212493d11,0x49224ced2250e1e8,0x894922114164264,0x38fc8727f408a492,0x24b49916903b6932,0x2d4387c66486c564,0x91109cd32b0586c5,0x61c7e1c5d131c376,0xb1591199599582fb,0xb4c8b870f4665512,0x9e572a0a4c104149,0x829b049698228a33,0x41041d4d9450412,0x4caea8a482a832ea,0x20105260100820,0x20042a008040000,0x4802082c020904c5,0x41a010401115bc08,0x1004104187501ca0,0x9b3c10413839264f,0x2ef959c90446092d,0x38646280cdee0384,0x20100000104e0e0,0x2401053601048261,0xbfc6a01052600208,0x11157c0800350a90] := by decide +kernel
theorem a39 : Q 312 [0x241348efe9209,0x23b7a4943abc090a,0x802804010a248048,0xeee920021aa00800,0x2891d9d048ebe924,0x9415249028269248,0x46a48034ea3b7a3b,0x3a2504d68d03a184,0xa494874f98a39fa5,0xa409a96d5026a1c1,0x3c130924804923af,0xa42a42a002482514,0xc425147541420521,0x2049248048247574,0x85a12474f4127524,0x1288239ba0910000,0x7470000000010000,0xe7e004580081100,0x11cdc04924034814,0x2c512492050b6a31,0x249d40cf6294fc51,0x540c26d25020dab5,0x5b0af44b6932324c,0x71f452d34c72f8b0] := by decide +kernel
theorem a40 : Q 320 [0x1047ef09249040,0xa4923dbaf4205249,0x2491680280219654,0x154f54091f9d247d,0xf4932cfaea248f9e,0x8f8e8f7ea51e7b7f,0x4f5ea247a7497aa1,0xe7d2459c3d16bd3c,0xbaf6c7fec1455ea3,0x9b89027221225ec5,0xf1f9400404a00a8,0x9480489010120080,0x94299a24a50fe291,0x2920490092543f48,0x10492943f09282,0xa0848124ea480493,0xa85291e3d2002482,0x42a9141422528823,0xc3a4190924824924,0x8248240348a50508,0x91ea08f0e02254a8,0xefe8eee8152a01a0,0x643094924b492a35,0x24a498a3a3a95492,0xc956b14956b826b5] := by decide +kernel
theorem a41 : Q 328 [0x10,0xf4084006804a20,0x1cbf52924884881,0x7924f52101902727,0xaa33a6562c031015,0xf3e840504024824,0x925ea4ea0084024a,0x33224000101e0000,0x360120000004b,0x2001ea4a49109249,0xe84a489338405415,0x2870f40000201c00,0x24000018010,0x248ffe003fb80000,0x4dfc00000000002,0x1280048c00f5249,0x4924904904b4510] := by decide +kernel
theorem a42 : Q 336 [0x8870,0x34034001000000,0x8000040840048,0x4a200010fecb510,0x20211c6282f082f0,0x827081f0021dd21a,0x8340000437c4101f,0x4f6c1a3506c31834,0x201c0086748fae82,0x485f490ae9275040,0x2492482052412c94,0x1420620909e80008,0x108e10008201,0x107e22008000881,0x740400247cf40000,0x10506e105e100,0x10220200123d,0xb824248000020001,0x4e100002082c088,0xf7e00201044adc24,0x110ed881000000,0x207c000a00000000,0xfbe80d8041201f41,0xa00244a7d7a7af41,0x7a024904922c247b,0xf012497a924bd912] := by decide +kernel
theorem a43 : Q 344 [0x6ca4ab41b6467ef4,0x44758094602622ac,0xda2324d308e2599d,0x917913b08f249231,0xd248bf4929124824,0x8b74964945394121,0x2492050a28cd231,0xd451248142a5a449,0x4889f8aa053a8184,0xc25022c516492492,0x45fa8a2052428a0b,0x4b4453c145492d22,0x522bd6514156494,0x112921cbd488a74a,0x6022f46126920492,0x2dd24024922bd2f5,0xa49d4811ea490497,0xaa00c44143228284,0x4b22492292488a79,0x113fecd248a4564c,0x8975ec8a7b200080,0x41008088f0800400,0x402002110e1215c0,0x110100091f9d0] := by decide +kernel
theorem a44 : Q 352 [0x8a3aa442282c04c8,0x9179e80141648a64,0x5a40e92287975199,0x36da45b6c90fdee4,0x74c4ed24474c8979,0x32bbd8b6d86db241,0xf41b606fa3228ffc,0x6da659145c53d66,0x4db23df6924477c9,0x24d94473c8a2911b,0xea73145228b29a49,0x1588ef9a69a49223,0xb4d204e6d05160aa,0x82f4d344664519f2,0x6ca4da2ba4c8ec28,0xc4e5119b61b61894,0xa05249239d45102,0x8946a0503b584c15,0x5492d2205235d490,0x542c50559492237e,0x29249027322a235e,0x29129a28ea82a291] := by decide +kernel
theorem a45 : Q 360 [0x512c,0xea412257e282c904,0x910ab2decd943dbe,0x28a4895792253e,0x569479a69125f24f,0x6648fcd3d48bcc90,0xf991ffee2643dba4,0xffd8757deec02893,0x7510080b012040a8,0x994164510aa698ba,0xd248a2b655845e98,0xd113df54abd528f4,0x9f5237ddea3fc233,0xdf4f5f6e43d00a10,0xd40000d40000542,0x3000012300100045,0x1552250580912449,0x7cf40110aa645a40,0xc8b49143d3a8cc88,0xd42a49209a8a0a81,0x44a150a8546346cd,0x612925a415029690,0x540c915453caa244,0x924424493c809912,0x3f3d02493d9846a4,0xc8b5a450f3e8c664] := by decide +kernel
theorem a46 : Q 368 [0x8a3b,0x122489579680145,0x648a2754c8b48991,0x692287df51191129,0xd40a75259d24dd4a,0x819ac252492d23a8,0x9494aa48ea252926,0x28fdf14751b95468,0x8a4b0132251e6025,0x60281392b91652a8,0xa59322d2376483c9,0x143eba897b347904,0x51d5141602644bf8,0xf44148894164c927,0x9221565a450f9e94,0x7509141609221564,0x819113e3d0021a45,0xf8ea282a924510b,0x22154c8b1244bbcf,0x46122d143dfcb640,0x920b0080002401a,0x2493d82412082c0,0x389217800024280d,0x688a7035230924,0x9149244bbfb34922,0x9322d68a25bd4f64] := by decide +kernel
theorem a47 : Q 376 [0x249974800802802,0x8020051211282a49,0x242490080404a813,0x9145248a28a4516d,0x27324a2415c8848a,0x6ca01013012802a4,0x5241409120000268,0x949248a49048848a,0x4628b2020250050,0xd249502814924135,0x1440a251a8142a05,0x3b584c145492d22,0x52920aa282acae0,0x20240000804800,0xa0068000232004,0x228ea00c898f098,0x700451475495e914,0x1648855969143f3a] := by decide +kernel
theorem a48 : Q 384 [0x27bc,0x4f3e00,0x2601206ba0000,0x9244efc5109244eb,0xc0889939ea3b228a,0x49362a45b48ec89a,0xf44a752494ab0ad4,0x7512814ea4e3a4df,0xa950385689494ab4,0x8ea25292628fff9d,0x51d46c772a004db8,0x1a000000,0x211801829135e012,0x134e012014002,0x41209148f0093540,0x480740012682c,0x2a23dc420d432a0,0x1092750050400492,0x4ea4a2494512411a,0x9d40a75267d265d4,0xa819ae3524924747,0x51292954d1d44a75,0x4b6628fef14751a8,0x8ad1a9267d20910d,0x24828a24bd810002] := by decide +kernel
theorem a49 : Q 392 [0x494be929,0x5d20924b40900527,0x500400949138f022,0x524949e82ca62924,0x93aa641211044e00,0x249291d200000289,0x241299498ba4a489,0xbf5054924947ea37,0x517a4a28b1492051,0xc6c98ba89d2491d1,0x76e50fd4973a993a,0xf25ce9d4524a1f09,0x2412492081f60902,0x4ea00800446d15c0,0xa91e1250ba412507,0xa412503a48c0a6c9,0xcf811a3024249249,0xff48142ba338a249,0x240a15d19a3a24a6,0x47fc09a2628a1395,0x24168d75140249f7,0x48001246b8002890,0x4b293174a48ea82a] := by decide +kernel
theorem a50 : Q 400 [0x40a1524904d45054,0x8942a1552a540ed6,0x13051524b482a4a4,0x8818a0ab2b92122b,0x140811094b212699,0x600280251206c048,0x40689944b29969,0x204824a97093a802,0x24924a8f490b124,0x92d02923b0224205,0x2547a4924a25390b,0x10924a3f09201209,0x6531090aa2110c02,0x4928dd250fa00849,0x27fd29404924824b,0x2988894ed854a510,0x920ad49424d3e08d,0x4a6f4a574a4f523a,0x8bd02950e942e93e,0xf13df8d49253fa48,0xe8435db49d9920f3,0x146fe2900e94b329,0xde72b1993bf3149b,0x74516886124a6f49,0x412533a06809248,0x54524b40a48ec089] := by decide +kernel
theorem a51 : Q 408 [0x49200a4,0x1340201259048249,0x215c8a7216a82420,0x40a1524904d45054,0xa250a8542a9503b,0x584c145492c2b905,0x40a5241503141543,0x9544a4a541241328,0x48205221c4605ac,0x252a4824bd4,0x97afd81040149d00,0x2922012400010050,0xa40512f424925240,0xa56fb0af6b4a791c,0x8e47654feb74791c,0xa9a88ae545147249,0xd1c8e40bdbadb51b,0x5115a28a2ae1b0af,0x4586c2bf6646648f,0xc58546220404c04a,0xc2cd16900da2981a,0x101381a85391de,0xcc8c4645b45b4d05] := by decide +kernel
theorem a52 : Q 416 [0x24806920,0x1a054a8e89287d24,0x93fe819a240fc453,0x82340a0500e6f9c5,0xc27128105150800,0x1008001002401008,0x9004020904c5,0x502010045eb02248,0x10410414d8249a28,0xa082083a9b28a082,0x4d2a8a482a832ea0,0x42003402a04f7,0x8000048553e80024,0x3801082442a2861,0xb0d3400080400aa7,0x24090080000900,0x4023504c551213ce,0x12221408124848a,0xc8a2912ee94c2499,0x6182924812894160,0x240444c489948898,0x94d1692489248069,0x29a0a8149252a9a0,0xa8d4924741513fe5,0x263a48a82a05134d] := by decide +kernel
theorem a53 : Q 424 [0x40840a4925140,0xb101004200a1480a,0x24850928fd2494d0,0x58172d12894ab705,0x368140a274309931,0x7557a4924ac7d22e,0xda523a8dd45e9292,0x4c5d22fe29317522,0xafe2c721091144b2,0x202502668948,0xa48a448901255ba4,0x4811ea89209248,0xd74945299141501a,0x2800131391994464,0x5b45b44000210002,0x402b00000683402b,0x2a0902a380048,0x510a5450a89aa0a,0xa08a216442a9a62e,0x7a262668b492492,0x2abe69a6160b2488,0xed30b058a279b414,0x5d34cac05198544d] := by decide +kernel
theorem a54 : Q 432 [0x249040a52a51441,0x248549258bcae041,0x527400a682c492,0x54a924b0fd224a5,0x7492c1e44a3c477a,0x417a4ffa050295ff,0x2abde1309482f56b,0xc5148aef8b288481,0x3896122d14573e50,0x1012a3aa45124ad,0xf4127524125144bd,0x8127400924245628,0x2452227d2ca4cb09,0x89514490281492b5,0xd451028946a49691,0x28140ed51294893,0xf828b1415649252a,0x4b4531492567a494,0x8904949e82413a09,0x812492152b3d451,0x2496897782aa925a,0x449d5220458a0ab2] := by decide +kernel
theorem a55 : Q 440 [0x10080002400,0x9024020100834131,0x5468240002408a40,0x110a0408259fa254,0xa0359ba0502a5c6c,0x264aea49252e29c9,0x2a9529bd25244847,0x8a29057164924814,0x28a334b3f514490a,0x8142a5953f224a44,0xbfc550294ce8184c,0x260a811628b24925,0x280d66e902858a24,0x92150285b7468c49,0x2533a067b120fe28,0xaa84da4c15036a49,0x2567a4948924128a,0x6212493b204b2f41,0x2100008001008016,0x5e10001008201008,0x94f8480201000884,0x2098a8040492de82,0x492593a8a2490a85,0x4b48929129f1540a,0x753b158aa04541bc,0x516428a28b2ac7c5,0x98aa8a28b28a2b5,0x55154be4315a57d5,0x1506e1309ab28add] := by decide +kernel
theorem a56 : Q 448 [0x102a54b7,0x740a01a061a81928,0xa924a552da8c4951,0xe925b7c95c48878a,0x2813b45714b6a092,0xdbd24ea4929c8092,0x750a5258ba400490,0x48552282844a4824,0x3fa0c844a952d9d1,0x28068186a24c9454,0x9252a96d4624a874,0x92d7e4ae243bc525,0x502768ae4aa5b52d,0x54a961e958e80681,0x52829b52c851d524,0xad464a8d4a7f492d,0x5e4ae4a5d21be292,0xad604ed15c956b2c,0xa5ed31ad424a5409,0x4960e90092d7c049,0x25aba094aa453b61,0x1a93a92090ce8653,0x91e840a15a577a55,0xfa85033e681475c2,0xb492891c2b9ca552,0x8a775349cba42fa5,0xc6a982b54a22b44,0x57204e2d3e411cd8,0x1c13764911d959a4,0x9b68b47d10afa609,0xcd119a3a125a3a49,0xd49253901242a04a,0x4ae7480092090aa4,0x505081510484f420] := by decide +kernel
theorem a57 : Q 456 [0x88000046b4b9,0xf476758a937a41c1,0x538010000011ad2e,0x5d1d7d0ed6290705,0x3e000005c78012ad,0xba3aba93fa5c3a9a,0xfa59a28300420001,0x18400171e00440d4,0x5ba8014b9144066b,0x3a7927c06b7f01e2,0x3937fcd0600000a,0x40a424480da6005c,0x3800088010c2b7f0,0x440310c20421430,0xc844321108040200,0x2010010021502010,0x804020904c55020,0x2401004428102,0x492428a81428a334,0xb775169ea2490285,0x4b48929131f1540a,0x75030984c15022c5,0x164a5494a8068540,0x80d3685823514a92,0x952050b6a31254ba,0x4ea06261e2447c41,0x38aa84da4c15036a] := by decide +kernel
theorem a58 : Q 464 [0x124ea4124,0x12407aa0a1299414,0x224049049241249d,0x48daa68c20524904,0x29b3a0024800000,0x12100013670008,0x800008808500d420,0x426a7542cc309a6a,0xedd75fa9ba9a1376,0x9a753753426ed26d,0x34f2eeba84cb7a8a,0xcb74800040024048,0x477f43b58ac52ed,0xd12e0afc00008800,0x12e9d1ddd0ed6,0x2975e907056e925d,0x3a49049242a4124b,0x9f4824b974904a0a,0x1429212001d00009,0x71e00082251ad1db,0xd62b1526f48382af] := by decide +kernel
theorem a59 : Q 472 [0x49204e46,0x43734d04722ffe2f,0xde7b34d11704719d,0x1cd0511aef14d9d0,0xc8292cb30e644784,0x6239249190dcd32b,0x511aee48bef9ecd,0x32b117233308e629,0xb3953641496600f2,0xace8c4731fc2311e,0xdb325321af9f2391,0xc8e29ededa8af7f2,0x391c8b659472253c,0x8e29b203d0a2cc25,0x369a26e11a203851,0x8619249190dcd300,0xe4a235ebc9179f3d,0xdcd32b263f23330,0x8e65600c4731fc53,0x67430c80385990e8,0x6100000520042100,0x2f1c00068000211a,0x8c420430c149021,0x4219228a49225228,0x94a1fc4a251429a2,0xcc82c9a30000820a,0x168f1e876977ea51,0xe897e8b1d24925ca,0x8a3a810182d24bbf,0x494b63a814926598,0x340a8406a12ca24,0x18cc30550c2cbaa1] := by decide +kernel
theorem a60 : Q 480 [0x2492464373,0x492307e7b34c2ca3,0xfc8ccc239858288d,0x778a6ce84d905259,0x803c2b3a311af5f4,0x30c91080c8c479ec,0x9b47161541649129,0x97fe94170080420a,0x492461fc4203225,0x2491288bde8d14cc,0xe8a30dc21273e049,0x248c2fcdb09e69a3,0x7e4f669a22e4f66,0x5fbcd17df97bfee3,0x6460bb03fd8b87de,0xaf3f62bc79244203,0x23326562c2a82c93,0xd4a22e2511784502,0x1273e066621e9bef,0xb245a5f599eadea2,0xfddeaf7d9030087a,0x4367d803585f7d98,0xf81b48b0ba293692,0x6551c30364119916,0x576d917248a51fe4,0x9180f3d9a4926164,0x5117a4514f64c7e4] := by decide +kernel
theorem a61 : Q 488 [0x248840648,0xb0aa4894164603cf,0x668a22f48a2420b2,0x48c9f92452e8f245,0x2323e48a5d7e7ac8,0x79a28c9753d97379,0x319249190dcd32b0,0x111aee48c8f9ecd3,0xb117233308e4018,0x8d778a6ce54d9052,0x59803c2b25311aef,0x8c472492321b9a6,0x76022305c9190f3d,0x9a61622e466611cc,0x2c1446bbc536742a,0xc80311b3006ce8c4,0x6bbd0c324f5080c4,0xa49199a2c2a947f8,0x9417008042420492,0x31fe31de68b3a203,0x2499bc840644a250,0x5c020108281ee6fd,0x663327b1694326e6,0xd98aa6cc658decac,0xc94f3253cc818041,0x98596600d6159658,0xce049184f34f737a,0x69622e4d3df58bf8,0x37304e721b45e219,0xd7cf37ba9a64e69,0xd29d2ca43673f673,0xa5f58ae43627ea69] := by decide +kernel
theorem a62 : Q 496 [0x147548948840a0b2,0x4510aa645e9a28ea,0x8cc8924944242e24,0xbe323e4a3e4a3fd2,0x5c17ba4924997eca,0x49486b96b89278bf,0xf98fa8398a492493,0x2a686b891f96bf8b,0xf798fb5cf98a4925,0x1090b8917927f8c8,0x7928ff6eaf05df24,0x8136667a69047196,0x596fa611c6447047,0x996600f401a41cbf,0xe4393f90d7cecaf6,0x5390e6be4316fc92,0x49224b42f23ff49f,0xf2f7fd25e947e16b,0xc92464fcb6699d88,0xb924b660dccac143,0x6a393d0dcd200c46,0xbc4347526c82936,0xca73b6d21b51ea69] := by decide +kernel
theorem a63 : Q 504 [0x1121209208,0x149004448435c4af,0xc1dc61fcc7d25c18,0xfa4925108957927f,0x8c9f8ce7928f4497,0x62e924944242e25,0x3e49fe30be4a3fd2,0x5c187a4cb51288a0,0x2251e49fe309e4a3,0xe12e56cdf8307492,0x4ca921728ef12ef2,0x4ff254fe92e4a9c0,0x8800000999e92,0x6e87699aeb148382,0xff8a333d48a282c9,0x3d5141648a2154ca,0xa40e9144b7a8cc90,0x691754652f453ef,0xa00652f487bd657a,0x9d5efb31f481f748,0xcfacc746267d98fc] := by decide +kernel
theorem a64 : Q 512 [0x16b2d,0x90c94f32c834320d,0x6596596ece48b2cc,0xacc9fe8efd62ffb2,0x97f497eb49fd19fa,0x6657eb2e56caf4c6,0x8fbefad27f7df71f,0x7d52af54a3da7df5,0xa3e91befacaf1ea3,0x27b6fbe86fdf453e,0xfad17800344219be,0x256c83692d8a4,0x523d687fa29a4,0xe60df69683b3fc1a,0x29a594e0534af40a,0x7da79f59ee124924,0x9465fa89090b897f,0x8f38c47928ff6c4f,0x65e9249288485c4,0x4fc93fc603c947fa,0x4b82cf51d5225013,0x208941648a2154c8,0xbd2451d519924924,0x643734c2c04460b9,0x251de7a1b9a44588,0xe466611cc2c1446b,0xbc5367480311b330,0xacc2234de1188c00,0x908049259d0e,0xd33bd62b144b8327] := by decide +kernel
theorem a65 : Q 520 [0x121,0x524904d450540a42,0xa15231ac4c408292,0x5a415029490540c5,0x550e57132451d5e,0xcca48141648a2154,0xd47f481d244a3322,0x904924a210d7131,0xf24ff18ff26bfe92,0xe0d7c2002900c5a6,0x1c76c77c496d3f1a,0xb800d1086738000d,0x1b496c52000291a,0xa69398375243198,0xa40a69500a752303,0x4d677b35f5375342,0x6ed34ea6ea684dda,0x4da69e5dd750996f,0x515d2904484cc090,0x42a48022d484b1bc,0x32bc1dc637c94bb2,0x4b834ff597eb2bd7,0x508433e81e8652b5,0x96cb49929e659671,0x4ca7532cb4dd2043,0x30e919462659697c] := by decide +kernel
theorem a66 : Q 528 [0x492492692696c974,0x969924b5bdace692,0xe8b0c2692a8abb86,0x10180dd85a669ad5,0xf6abea6ea684dda6,0x9d4dd4d09bb49ccd,0xa69e5dd750996f53,0x1d2000000480880a,0x24cfa1da6afac562,0x8976827c0000246c,0x9a9e932e87,0x69aaeb144b4412e9,0x26a7a4824bd69241,0x24844a0a11290482,0x87320000002906e8,0xa41b8870520,0x534a800a46ba996d,0xa42964b245149244,0xa45149148a2da46a,0x3c8a28008a10e28a,0x2d228a245480348d] := by decide +kernel
theorem a67 : Q 536 [0x6,0xe38020491ad279d0,0xed36fd20d6386ce9,0x36dd241250209209,0x6500612124754742,0x704926d3a5a46cb,0xa4900d68238a1480,0x720b80680732a9df,0x34386c761bc436d8,0xf21b6bc378a49369,0xd24b289435c6cfc4,0xebc1dc6c3e41cc52,0x4d97411292410a92,0x86b89cf83b98c6bf,0xe41cc4000010d2d8,0xf00d04a10800361c,0xd7f04a80000d04,0xe823049280710860,0xc060b0012000000,0x8048235a4e3a1dac,0x5629adf106000000,0x2000080208d69aee,0x937e876b14d67883] := by decide +kernel
theorem a68 : Q 544 [0x389,0xc001c2e000400204,0x9128d6941e876b14,0x8358e07380e1f01c,0x2e037fc488d69c1e,0x876906b158a20df0,0x1c0e000dff000200,0x10248546b4a0743b,0x58a41ac7035c0000,0xd020001a9246a4,0xffa1dac512d37dd6,0x3819e0001bce0280,0x10249bae93ee,0x876b14def58e0638,0x1bce2000048d69b,0xbe91ae876906b1c0,0xbf49375d24124927,0x5049209650061212,0x4742270502416413,0x71d4422113df0773,0x18dcf98a236f8db7] := by decide +kernel
theorem a69 : Q 552 [0x13a,0x4c075780ed70e1f,0xa00ecf034014763,0xa8da7753b9fd49ea,0x2fc476ebf75be388,0xddc21e0075780001,0x8246b56474e7755d,0x748358e083a49275,0x3a09248e4920b141,0x210274fec93a5d24,0xe8f743b9fd251449,0x39dd391d275c1ea6,0x58b9bd2491d14a1f,0xa8a199b3e9ccee5f,0x4512980e4f004000,0x87002000d5245,0x5287d0ed629cae9c,0x7eb1441fe0393c01,0x40646b4e4743b4,0x834e3758fa0f749c,0x7e920938dd0493a1,0x2492097aa6222932,0x2aa82850b20070f8,0x1c0e3000389e,0x48d975200d285d0e,0xd629c5eb158a20ef] := by decide +kernel
theorem a70 : Q 560 [0xe2700078780,0x100081244a35a52,0xfa1dac520d63828e,0x49dc00040012028,0x124a5743b58ac53c,0x7d63827e001a0024,0xee0000050249e0e9,0x48e876b14f1758e0,0x9b80f0f024ee0000,0x246b4eff43b58a41,0xac704bd2493c1d24,0x124eff4927504924,0x825304909235dc27,0x7bec00132700001d,0xde104b16b169d2e8,0x76906b1c1270000e,0xef00040400001258,0xb4e8f4a3f43b4ee7,0x58e08f800400393c,0x8249d0e946e,0x8769669dbeb1c117] := by decide +kernel
theorem a71 : Q 568 [0xe,0xdf0e571086fb8740,0x880148a452290206,0xd0a490295ca148a6,0x53c8a4534aad729d,0xf6900000901401da,0xe0000099800a913e,0x3d2a1d0ed629efeb,0x16585dc001d9e210,0x2b400196402494c,0xb2dc036105a01b22,0x34c88d4fe6cfe477,0xcca5f97bbf32971c,0x385bd249d8e96912,0x49682389201c8038,0x80732aa7736386c7,0x61b9cb86df0e437b,0x786e72e924ebf5ca,0x7bfa51998a8525ca,0xe797bba5efb390de,0x2a954ae79b9cf595,0xf390de2a954a9793,0x9c0dfa43a5edf3d2,0x1ce4263354faf67a,0x5ebea9a5e5ef1f78,0xbbaddc5edef6e7c2,0xf5701d34d34d3486,0xde9fcd34b29f97a3,0xf34d2dafe467cbcf,0xde6f480000f271a0,0x3abc01840929d3,0xa537a79ac53cbd63,0x82ae03c9c0008000,0x4000e892251ad29,0x9d0ed62906b1c14f] := by decide +kernel
theorem a72 : Q 576 [0x122b,0x249154a32fe65263,0x5e54fec763e92f0e,0x5f63248ac8ca532c,0x6bd6c7cfafd8fa83,0xc38fd8eda2d367d7,0xedec8b0b36f66d32,0xa8c8a68b23b2bb41,0x76d1a05249209a8a,0xa8144a485463589,0x8810524b482a0529,0x20a818a0aa1cae26,0x25225249ea8a2532,0xa903345949a48030,0x10808099380008,0x2122562d2a5d0e,0xd629f4eb1c18f000,0x1001dde00100042,0x4b16951e876b14f9,0xf58e0c38e43e7c52,0x2114884520184522,0x190f2000ee700088,0x8234042806a1,0x2142a8598617cb8] := by decide +kernel
theorem a73 : Q 584 [0x249109119,0x32b161541649e88a,0x44b251f6e8009248,0x140a4cf2a2490285,0x49f6fef2a240a152,0x65401a90b24c01a0,0x633100d940002906,0xd25b000886ba8029,0x10368520048520d1,0x48354aa9758604a4,0x5b6908142a49209a,0x8a0a8144a150a854,0x6340cd612810524b,0xae415029490540c,0x50550e572a8142a4,0x9209a8a0a8144a15,0xa8546340ed61292,0x585720a814a482a0,0x6282a872b9504104,0x105a609208a28208,0x209b2325d1410492,0x551490550653524e,0xa412488600492b50,0x4129941422524424,0x920924921424bd41,0x24121228285a3459] := by decide +kernel
theorem a74 : Q 592 [0x240200a420,0xe59a052bc05e82,0x402000cb22185929,0x80404cb31d034d14,0x5d4dd4d545a69d4d,0xd4d545a4da69e45d,0x7554b7a8ae900000,0x1a0e800000d41b8a,0x70373c00290fc750,0x1a8d76aedba8c13,0x928000001a008806,0xe3a0954e8769f7eb,0x144b4fc7839f4924,0x93efd450540a4854,0x9490540a49690540,0xa6dfac4c40832415,0x4395d0a4924948e9,0x32585249297492a3,0x536dd25a4e51b249,0x56b20ae4ab5c13d5,0x2922522162532a90,0x324f645245949a49,0x2c922b1093d19492,0x2516156da2803400] := by decide +kernel
theorem a75 : Q 600 [0x1b69,0x16dbd9a67fbed244,0x6699fdf918b65764,0xb4db7b149b29a231,0x499fcf1667654001,0xfbe0d2402608d003,0x503506810468395c,0x6fb8e40480d66a1,0x31a8d604d3b6ea00,0x8000393c00127eb,0xa79ac512d3f7d3f3,0xf069d2493f5d242c,0x51249242fbec49c8,0xe93b4cf53d529fc9,0xc51033d548fc9fbe,0x86d24925ca8a3a81,0x4949dd253d8ea052,0x4996600d02806a32,0xa101c50550b25350,0xa493f3d27414a590,0x9928a9295252e925,0x46a71fa4a498aa62,0x9c942720ae4a8dc,0x135aa49249f9ea28,0x8149207df699277a,0xfa497bec40a71ba,0x9ec1549de2828bea] := by decide +kernel
theorem a76 : Q 608 [0x9,0x2833a49251292846,0xa49248509242a093,0xa3d209050cd05505,0xb968b2940fd51de,0x4e93f5d2505f916,0x301f4924a0afa409,0xa353c1dd0ee7f494,0x8965f00f8a4aa97f,0xf9ce4827c9563827,0x8372411e28945159,0x248a0aa45148948a,0x2da4152252152494,0xfd45121454a06eb,0x482a1524b3ebe415,0xa9ceea4408b145b,0x2492428b02f50275,0x1449242a5a449dfe,0xa4408a9d52204549,0xc516c90a924a03ea,0x2892150a2a80bac9,0x24b48939bd488106,0x28b6485492500f51,0x4490a851564d4881,0x524b489401d6514,0x5b3f9d25eb493ffd,0x492593490492412,0x6efa482f54505459] := by decide +kernel
theorem a77 : Q 616 [0x20000a,0x8ee959e876a54e89,0x6a54f254e0000084,0x38400022000883c3,0xc2480a6b1605e2bc,0xc5c566831d386dc0,0x49dc0107f0a04e,0x9e6b158a59a9c3c0,0xd7a4941dd25a2492,0xb14824ea70904e8,0x2c521224a0ee9209,0x2492c9a092482493,0x77d051414481428f,0xbb45a6dbd914d32d,0x11914d16476576c2,0x3505524510b22154,0xcac93d5245943dfc,0xb6492a42a1454a0d,0xea282a150a921541,0x9d4823a82a1524b4,0x893a5d48811628b6] := by decide +kernel
theorem a78 : Q 624 [0x24ea4a15e820,0x12492d1414205249,0x4142090410000d00,0x1bce1283ba55,0xba1dac5429d427f0,0x73d249427d049040,0xa3ea803492082042,0x920a95f12f44922,0x12233282cc23927a,0x9050648212492488,0x84e698580c922334,0x170b019119a0b958,0xeda0b8070146675,0x1872aac92210193d,0x932b141649ea88b8,0x94bb3e51f6e84064,0x210008478000803,0xabc29d3a81fa79ac,0x54f7d425e071c084,0x7800320046b50374,0xf358a41ab2bfa1bf] := by decide +kernel
theorem a79 : Q 632 [0x680000000e,0xef0a2a97a833a1da,0xc512d441f361f749,0xd42149441d209010,0x24924ea46d524ee1,0x2924a49dc294170,0x13b9d04aa621fe00,0x34024000000076b8,0x51417d43dd0ed628,0x96a1cf9b0f38001a,0x342368000003b3,0xc28a0ae958e876a5,0x2e896a1bf9b0ef80,0x24a8c000a449d8e,0xa09e957e876a72ea,0x1de897a1ae9252a4,0xa50a1b5953108d49,0x249439d4c424a1be,0xa621275f848282cc,0x21af9b10cf00d108,0x853ca73068d44321,0x8e0d0212e254f387,0xfdf0049c3a00002,0x42fd078bbb7dd6e0,0x480828b9b85b842,0x148249052a5f208f,0x773184bc3af90af] := by decide +kernel
theorem a80 : Q 640 [0x40a0082,0x5054aef43b539753,0x97516744bd14f492,0x41249457d4c42094,0x55e56a62120a949d,0x88a92846a82cc229,0xf2b1147000953ce1,0xc002200520d00091,0x3f41e3e0066fa89b,0xa0df7068a41aa551,0x2f75860414595c49,0xc00000020942d2b9,0xd0ed447d4a3d12e0,0xefd2092750092482,0x4845050948a0a112,0x820000000480880a,0x256fa1da88bac562,0x8976881e48ac4240,0x94912116156c3131,0x4142000000010000,0x1327002c5a837a79,0xac512d443c76e1ff] := by decide +kernel
theorem a81 : Q 648 [0x2,0x200252012c9d0,0xed62b144b519f823,0xf000843800809000,0xd001b10713801241,0xd4959563f28ef1c6,0x525cb1970988dc00,0x1056cf4b1743b,0x518f540744b65d01,0xd248242949d40409,0x24824a505c065a82,0x84a6505089499623,0xe000000258ecb00,0x4aca2587a1da94,0xba94ba25a8afcac4,0x4e0012c7080112c1,0xd0ed45fd501d12d4,0x55e5740700000220,0x2895fe876a2eeb15,0x8a25da21f000020f,0xe028000068003428,0x909141d57bba3b7,0x62df8e2e92c56217] := by decide +kernel
theorem a82 : Q 656 [0x1a6c4,0x9e16fa9ba9ad3966,0xef49ba9bad31cd61,0x98c874bcde9a639e,0x6f31c794e6739690,0x8400800890969e,0x876b158a25a1e7c8,0xdb800900000000a0,0x942d2d1d0ed46fd6,0x2897078e946fd201,0xa0694b952475030a,0x4a23e92920a81492,0xd20a814035098890,0x6282a8406bbc2a85,0x27546dd295490c74,0x269250af4a482a49,0x2d20a929222628ea,0xc29a235e2106eb1a,0x7068d41b0269d069,0xa0425c00220001a8,0x81341e5e00480868,0xa89a000042001004,0x3c9c001548259fa,0x79ac562966a35f04,0x9e00108f00050000,0x9030ae001e4e1400,0xd51552559bca3bc7,0x19634f2dbfc56247] := by decide +kernel
theorem a83 : Q 664 [0x35108005621b510,0x6a29005229b7468,0x8a4522902914a445,0x235b69318a4536d3,0x2db498ea1e29a558,0xa7c35c5708ae115a,0xb4d34d34d22b9ffa,0xb4d34bdbe9e55a69,0x31d43cb62b399cd1,0x46579bb51b519bbd,0xbaa253b6545db51b,0x51b512198e41f698,0xd121da6345df5ece,0x8db4fb6d3eb45ede,0x7d903dbadb4db2db,0x4dbada63a6a1f6f3,0x49a6c51e19fa9ba9,0xb1ff966ef49ba9ba,0x9ac32dc7dcc643a5,0xebf4ea5ba798f7cb,0x498d5750f9249c3c,0x11cc8c749924b51c,0x538ee09c363d5e69,0x5e9a591e7d304c57,0x8270db7598276eb1,0x3f85f88c2653f994,0xc273072984c36f4f,0xd90da1e430990c2,0x6530d94e61f3ff29,0x84f474c711e8f469,0x289ba492d24aa3be,0x9249621c92aa573c,0xbd1d2539252d486e,0x721b19a37da698e7,0xa92aa5146579bb51,0xb7544a76a253b426,0x89b6a36a3698d121,0xdba34487698d137d,0x79fa36d3eb3dfda5,0x1b65f63af6eb6d36,0x98cc7684edd6da75] := by decide +kernel
theorem a84 : Q 672 [0x4812c7002b4420,0x1a00659109a0b080,0x6c8249099416ae70,0x7e5e7cc89f994bf2,0x4b1f389bd2517f49,0x2522f8cc9576d249,0x2e79913fbece51ab,0x9e4e69520a9ea341,0x8a4aa9e4e73d21aa,0x69f4c6a9924d2d47,0x6b007a5853934b51,0x31e0dce704e73887,0x37ba99cee673b594,0xe96536ebcce6d319,0xf6baa492d500e2b,0x519ca29a4b95cc56,0xa2639caa552b981b,0x53d9caa56aa99caa,0x6d3186c7ae69b167,0x877ea6ea6ca53a4d,0xd4dd4d2d86f9a5f0,0xf4eb4f3ccb498d57,0x21f46a75485d42a5,0x46cd7431d09a4943,0x9d4aa68ea752491d,0x1d09d7fd27bfa8cb,0x8898a0a2a3377363,0xfe9d762bf0df95d0,0x994c272977797657,0x4c643099ce61fcbd,0xdf90db49c36eb0c2,0x7c84c663331c83cb,0x71f79524ea85455d,0x25198a15caa524bd,0xf606d52b994e68d8,0x1bf699cf2b9e6e6a,0x7b3952c5390dfb4a] := by decide +kernel
theorem a85 : Q 680 [0x480,0x500a1696de,0x876a4beb144b658a,0x3d292fa40340d297,0x2a28ea06149463d2,0x52d8ea0524996600,0xd02a175465120c50,0x550c2c94d428d4ea,0x92ba854a8d9aa863,0xa13492883a534752,0x4923a3a13b33a4f9,0xf519711314145466,0xee6c91d6d377d8a6,0x8d39131e44dc4c2d,0x345dc0c3b32ea68e,0x44dc1345dc2a391c,0x894f08d129e15987,0x230b2d2f4406cc93,0xd135185115184926,0x48e492d334b649a5,0xb25d25a649318787,0xf9a4bb3278493492,0x988e17cbc20391fb,0xb080003400004000,0x94804b6743b58ac,0x512d485e09fd24a1,0xee80694a0a88a341,0x49252a96d464a8d4,0xf8f4948de4ae62b9,0x8a4ab5813b456b59,0x6d09ad4004800000,0x140291ba5afa1,0xda917ac512d96277] := by decide +kernel
theorem a86 : R 688 3 (p [0x4,0x851521502972a282,0xa05242a4a482a052,0x4b482a0500d48810,0x6282a872aa14ea4e,0xa49d52a0604d4750,0x2ea49443d20668ea,0x524ea47475029f4,0xea34fe0aa188d828,0xa894d120000d0000,0x10000252012ddd0e,0xd62b144b52578297]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20)))))) (A (A (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25)))) (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31))))) (A (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))) (A (A (s a37) (A (s a38) (s a39))) (A (s a40) (A (s a41) (s a42))))))) (A (A (A (A (A (s a43) (s a44)) (A (s a45) (A (s a46) (s a47)))) (A (A (s a48) (A (s a49) (s a50))) (A (s a51) (A (s a52) (s a53))))) (A (A (A (s a54) (s a55)) (A (s a56) (A (s a57) (s a58)))) (A (A (s a59) (A (s a60) (s a61))) (A (s a62) (A (s a63) (s a64)))))) (A (A (A (A (s a65) (s a66)) (A (s a67) (A (s a68) (s a69)))) (A (A (s a70) (A (s a71) (s a72))) (A (s a73) (A (s a74) (s a75))))) (A (A (A (s a76) (s a77)) (A (s a78) (A (s a79) (s a80)))) (A (A (s a81) (A (s a82) (s a83))) (A (s a84) (A (s a85) (s a86))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 691 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x55555509aa,0x6375aa2b54563354,0x16abf1aaa865c31e,0xfb5456ae4fc56335,0x430e1354c6aaaa35,0x590c864355462b55,0xaaa31598c567331d,0x6c5145058a0b1455,0xdba290ef62aa28a0,0xb15d628a17f0bb85,0xbe262aa2f3731546,0x432d8a0b74e6290e,0xb62aaa35586c361b,0x15521d2167a61a61,0xa42be1570a7c349e,0xe105f30c6c28e13f,0x9b84bc24f0847c2,0x2e10f0590c20f4d3,0x4d3496e90590c374,0xb0d87c821c37cd20,0xfe4e61b07f9cfc7,0x483de986961d81c1,0xdf082e9869bdc3cc,0x21b9dcef14f0bac1,0xce0df89c24311d36,0x87a4174d34d2430d,0xf2aba5874b0d87c8,0x6f9a7906bf203e40,0x7c833c061b0186c6,0x6030586c18e0bf05,0xb82bc14e0321827c,0x363304b823f9e79e,0x4861b0daaf905f20,0x87e436a36186f90d,0x9cf9ad8a28a28ac3,0x1416e8a4303f8aa8,0xa28a282c503b81bc,0xce05f11aa28a0b1,0x546e8a43155518a1,0xb2d86d861b0d86d4,0x6c30d90c00eebaeb,0xb2bb2b8dd09ba131,0x9ba0b75d02b813e5,0x7426a84c66e82f9e,0x657456a84ce6e82f,0x9e4361b099cf9b99,0x8ce673a408f4c34c,0x3496dd603f84174b,0x8e1e4a6bb21c4c06,0xe02f7de2bdd60278,0x5d6fb84c653a69a6,0xb7482e9a4c643a40,0x3f68700bd2c3a401,0xf4f24300398ce673] := by decide +kernel
theorem a1 : Q 8 [0x10,0x5820b04114782082,0x8a1c4fe089dc105,0x46082c4de5b05d62,0x6712f895c0ee0822,0x4f06bbe247af788d,0xc1143be0821af043,0x1e16f09b84bc1be0,0xaf033813c05e69a6,0x9ba9ba88fcdd4b66,0x82e534d36baf5ef1,0x1b9a0b49caeb8986,0xfcdd4dd4b6682df7,0x13093c4ef8e117ae,0xb88bc14e05f95f72,0x8cdf622704160b10,0xf820b04104104134,0xb60ba0820b04160d,0xcc175baab05d6082,0x82682d26e8a0826,0x82a8b0c20311bb08,0xa28a28a2caeb1426,0x2aa33141633f18a2,0x8a2caeb7555d8cc5,0x1657456aaa331416,0x3310b90c86435551,0x98a20f0998d519ca,0x5b1416282c514515,0xd14a6207155145b9,0x8aeb0ff87dee61ef,0x140ee532d8aeb145,0xf3877e262aabb19,0xba294c55727e2841,0xc4609f1552982082,0x8208293041773f1,0xd21d707904104104,0x149821cfb9871c37,0xe08ae820b49d2084,0xdd39d34f2ed25ba6,0xd0fcaadd51f349a6,0x9a6ea6eb033752d9,0xa0b94d34d0db86bf,0x53752d9a0b94a749,0xa682cf66321d6e9a,0x752dd21a7e4872d3,0x29ccc75b04104160,0xb0cf820b04105820,0x9b4b05d04105820b,0x4104134174506e6,0x82d555820b04134,0x167b545a69e45769] := by decide +kernel
theorem a2 : Q 16 [0x82c160820b04136,0x960ba08208209a08,0xa2820b04160a4c11,0xab9a5b041628cc51,0xa78209a0aa2d34f2,0x2bb4820b041608d1,0xc1059a33f0416eaa,0xc105820b05820b04,0x1041668cdc174105,0x8208208a3cd04514,0x104d055142ce0f70,0x6b8ae811cda59a33,0x73696696f5819a5b,0x34165b95c6696cd3,0x456e287d4dd4b668,0x2e529d26ea6ea5b3,0x4165b19798c87485,0x7e9d4f748c9f921c,0xb4ca3331aac63e31,0x7bd8b7c55e27f11f,0x96e0630f75881c3a,0xf4b81d2e074b183b,0xaef61570a7dee062,0xff06781fdc6e3718,0xbdc5deebaebb280e,0x571baa82c66eba2a,0x713bcae84d5098cd,0xd05f2ecae8ad5098,0xcdd059cfc7cf21b5,0x42633e54613e4263,0x394b6082082082c1,0x58209b7b05d0410,0x582c104d04514104,0xd05514149822e734,0xb6082c5198aa38d8,0x6c362ba430416082,0xc104104104d16f82,0xe8208b5c1059a2cf,0x416aaac575820b0,0x5820893cd0451410,0x4d055142fe1479d8,0x31c5762608208208,0x20a4c1058b1c57e2,0xb7157822a7041041,0xaef891ebae08a1e7,0x410526082c36e08,0x65c2ee13f07382fc,0x16e06f2422e29f61,0x8a3314ba8c0ae037] := by decide +kernel
theorem a3 : Q 24 [0x6db6de90e,0x264d7c88af2a8d3a,0x1479d0edb133db6c,0xa24c7caa24bfc234,0x487917b7bea22bca,0xa243c1b4487837e9,0xc368d3836431f7a,0x3c98f1c1bf69e472,0xfa9479f6921db5d1,0xa4567bc1b099cd1e,0x45673c1b099ce956,0x986986925bc349ee,0x105f30aaa92bc94e,0x49f8693daa49715a,0xb4d34d34aae9058a,0xd5a69e4b6aa8e93d,0xd35be695546a3924,0x8aceec0f1593d9dc,0xc1b803c1b803922b,0x47091f1b73121e0,0xf06e22e2a1b55c5,0x64f660dce706e73e,0x86cc6ab8ae0d90f1,0xc43f706c56c3c1b9,0xc84ce7ec6e73837e,0xc6c8fe477e407cb0,0xc8de4670182f9019,0x17c8ae030d80f922,0x7911c160321f90dc,0x85e42720ff0c3641,0x7e54640f203f2a3e,0x798dc6c37787e636,0x3ff2df8f95186ef0,0xe3f70d8fbe361bbc,0x3f2730dc6edafb6d,0xb7b13c8f3806886f,0xd115e576c3e7cd,0xbc88f7f08d121e45,0xa22bc3d7dbdc890f,0x6d121e0da22bcaa,0x263f51e752de0de0,0xd9ac3f79dca21bf7,0x94457e98f06c363c,0xf1451451586282dd,0x14863c7155145145,0x58a8b1df8edc75e,0x2354514162a8dd14,0x862aaa314365b0db,0xd551aac361b5547,0xc9cc87c8d7cd34d3,0x75375819ba96cd05,0xca69a68e9c73fa9b,0xa96cd05ca53a69d4,0xdd4b6682cc643a47,0x2f4ea7ba471fc90e,0x53998d566355d6e9,0x7698698692db8c70,0xf082e971c3cbad37,0x5d1bf8dde549c29b,0x7dc213769a6939dc,0xbc6df482e9a426ed,0x2367a5474d3cf235,0xf099cce61339d273] := by decide +kernel
theorem a4 : Q 32 [0x4562b2163,0xe4933658798aff01,0xd8c062b156d98e2b,0x8aee2b2b7c2b388c,0x87fb121e3116aa2e,0x42afcaef955db654,0xf9898517c2c45c8d,0xb989ff09bfb188bc,0x4cf6de253c213ec6,0xeddb639f8377d8b,0x6edae8a28a36a369,0x4d1b4c68ab6ea89b,0x6ca89a8a2db6d953,0xd154276ea8c4c277,0xbb6529bad189da8d,0xa8da63455b5f68c4,0xed7da3136da2db26,0x3b6ca8f6927db641,0xf6de288ebedd6d7d,0xdb2dafbb753196ed,0x7d84ce76ca2b19da,0xfb31d95f6db6b4a7,0x91d71288af2a884f,0xbb6d6ecaba7b455,0x86c7f95dadc88af2,0xa88af2a88af2a8a2,0x88af121d115e29fa,0x38e56dd704ed31e0,0x9a213b4c79555164,0x92492493a94dc934,0xf6482e5249249275,0x35db1faaa3249d4d,0x34f6482c56a92fc8,0x669ec92978f7d5d4,0xb7a96e531aaa3293,0x8a0b141628a28ae8,0xa53398aa8a2a8c55,0xd80ee7290fca65b1,0x536aaec6628a51f2,0x8bc4ef62aabb1576,0xe8a531555d8a2311,0x88c554a7158ac924,0x8884e6560b9582c5,0x62b150daae2a898e,0x2b95159ee4911995,0x82aabbcaea339119,0x9582e560bb656105,0xf22e0a894e3b9544,0xa6aaaaab4309aa63,0x75aa2b3daa0b15aa,0xaaa50f28393fdf6a,0x8acf6a93dc56aa2c,0x2764754c781f5457,0x737554643218ad56,0x1b27790d55198cb6,0x63ad8acc6aa8d462,0x8a282c5058a2ba29,0xef62aa28a0b1576,0x28a4e726fc4c5545,0x76e62a8c865b1416,0xaa8d56e8a4315551,0x8aa30d86c362aa43] := by decide +kernel
theorem a5 : Q 40 [0x69a,0x69b096cdd526c3cd,0x39a0bd4d09ba69b0,0xebac8effe62f34f7,0xa9b2bbaeba9ecd3d,0xea684dd85a6682e1,0x34470387e72391c5,0x559159117dcc6c07,0x3b01924466260b85,0x82c562b0270c4e89,0x8e2b89159ee0aaae,0xf0a2b19c155bdbc8,0x8ccac172b05db530,0x8ffb982a26ca73a8,0xd3158ac30fc55130,0xbc571a2b55c05505,0xe7456ab80aa0b8aa,0xb15922a8dd7e6345,0x65d780e7602a82e4,0x90b1e8cc4c170b05,0x91199582e560bb65,0x611df630544d8ee7,0x51b6ba2fb46ebe8b,0xed131db3b44c68aa,0x13b75e1c0d134365,0xbb6589b8d134c65b,0x45195e6ed46d31a2,0xadbaa253b6544a76,0xa36a3698d154c660,0xfb4c6890ed31a243,0xf4868da2bf4c0f6d,0x3e917fde5121dbad,0xb4db2db4dba98cb7,0x698c2673b65158ce,0xd3198cbfe130996b,0xcb0e5309f0eebe53,0x29b84ce6537584d1,0x73b9d94c27c37d97,0xdca6eb09deca6eb0,0x9dee264d709c4cbd,0xf1325bcec8af13c6,0x763c729c0c46e329,0xb8c46e3e1c0e765e,0x789b8f865df34d2e,0xb9a696f581c3ac0c,0xd95c6a82cd34b4e5,0x7fd4dd4f6682e556,0x93753753d9a0b15a,0xb4d3a9ee92e7f2ae,0xa5bd4b72d2a82c17,0x158ac9248884e636,0x39d80c2e3c5517d,0xc572a2badc1555de,0x5456ab82aaeb8aab,0x2157d198982e160b,0x22332a2b287c172b,0x55517b656113f63,0x544d8ee75189c92,0x49027152df96de56,0x5af98b4f01d8c064,0x95df2abb6e626147,0xf0b1172409c55b73,0x141e139f631179b7,0x895f086e48f217ec,0x47cf8c1dfe263b6c,0x8789159ee167d551,0xe14563385975546d,0xb1d3c1bfec5b76d7] := by decide +kernel
theorem a6 : Q 48 [0x2,0x49252686f433920b,0x24942fa15c934942,0x7a11c93da0fd06e4,0x9ec926c7633505e4,0xba827b1a07d37667,0x24f6817407927b35,0xf6334f67b3d79c,0x5ce1f6324d9e697b,0x1999cd5555553ff9,0xfdd53f7aa2b54563,0x35466aaa7e754fbe,0x7d715aa2b19aa333,0xe79f1cf7e7b73d7a,0xa33199bdcd8e2bb4,0xf8ae867a781997c2,0x62b199e7cf2e28a2,0xa4c5058a29e3cf0e,0x29dfc55453bb8ad3,0x169628a76f14ece7,0x5f5453ab9d3ce8f7,0x67499cfce6e29ece,0x5e72738f9c5ce1ea,0x8cc666ef35fab61f,0xbb3995dd24924925,0x8649a49ad32416e8,0x4c9249261d4d6992,0x930184c9383926d8,0xcd3d926ff37b9bbe,0x169a6ca7080e1757,0x70c0c10410414db0,0xcdce082c16182492,0x9314260820b4d866,0xdf0416082692e84c,0x136b827b04124936,0x79b1cd7e5335b820,0xb85a69b298203355,0x55554466af54a6a8,0xad515aed519aaa88,0xd5f98ac56a8ac66a,0x8ccd4efb34f9a5c5,0x6ad87c574354d1e5,0x32988d36bbf988e0,0x62b5dfce46082082,0xa6ee668704160dc,0xc127516504105360,0x82c1061d40728293,0x5d99c1498209363,0xb4fdd9e181820b84,0x111a6d7603865940,0x7280ccff280e5118,0xac46bb9416039407,0x280ccef288c56231,0x9cb4b337ca033339,0x97ccae2319993cc8,0xe63f31b80c07f301,0x88d760381fce4723] := by decide +kernel
theorem a7 : Q 56 [0x29349a49c,0x105820a4c10414d8,0x248228a082c149eb,0x30416ad0c105820,0x829349ea6ca28209,0x3635452415419753,0x4d919a6c25b37537,0x53d9a0b018acd2d9,0xb0df5f534f72396e,0x5e2bd75d4d417eb2,0x33523e7df3b3c26c,0x2d38607f38406677,0xd6519fce86482c90,0x5924924ead324d26,0x554905927bd53648,0x2e548b927b249d4d,0x34f72375534d3493,0xeb9d7f52457aca6b,0xaebae80ce72cae88,0xd5098cdd05d8fecc,0xeeba03965b97baa8,0xcc67fb9657456a84,0xc66ea43c06e8ac06,0x131980d362394263,0x396462a4c6690714,0x6628a28b2a3fc509,0x8aa8a2a3dc5a5ca8,0xef14162b19c0d1ce,0x29ec51651456aaa3,0x319a2fe262b413aa,0x29d5c261356515ba,0x820820a37d1ae8c,0xf04149820b241151,0x8e0820820a6c105e,0xa6fed17e0a4d2649,0xa8073e79f1ce5e49,0xc1c13538249ecd45,0xbb4d15e8a7a1a27d,0x12e66fd4104149c8,0xd11e082c10416982,0x4822a21c1a582930,0x41041d4d96264c0c,0x13dbed0fe0a4c149,0xa4c9b19efce4e482,0xfb065d4924924943,0xb9269269ec905ba2,0xb249249d4d364648,0x2e5159249a7b3d9e,0xdce3e69269ec9819,0xa7c901eae8cfe743] := by decide +kernel
theorem a8 : Q 64 [0x3,0x4b857b6d694f2391,0x15e551570ba5c2bc,0x9c7c9bfb787a544d,0x1c8f0af2a2b3ded,0x6e44579115e55157,0x2a8a28e4517936e8,0xab935e2b4d3db911,0x5da63455b5f688ac,0xd3d829b05360dcc1,0x4d820b4d92c30536,0x2a8e54a382082082,0x9b05269b4cfc3a80,0xe5051be082930532,0xe4a17cffe78f2411,0x1824b4e191b4ecce,0x2aec078c701c293f,0x4ddcd37734da63cb,0x6d339a3fd1ae8cf6,0x9dcd30e87742b9fd,0xcf0ec3619abee6c3,0x4bfa5dd4696f33f9,0x6c925a64b0c92586,0x49a0b3dba7309924,0x924ea69a7b241728,0x4c924d34d3d92967,0x3f79dfcd24d69929,0xb299203d5d5d88ec,0x7e2aec5145a18aa3,0x15d39caa8cd7628a,0x28a039446aaa3315,0x2628aea13c56aaa3,0x3152bee8a2b1555d,0x8a9b1184d55d80e4,0x6282c5198a957141,0x72a53c5058ae4628,0x2c5146628b2a51c5,0x98aa8cd7628b28a,0x2b5551518e88715a,0x11d514eee1309ab2,0x8add041041041608,0x2c176670527e0920,0x8a2820b058209a5b,0x25d1410492551414,0xd834b264649ec519,0x8a935dd99c905504,0x668208208373041,0x4d820b2411650410,0x5269386fafa80e50,0x4105360a4dc9b19f,0x9cede4822304969c,0x2d314660349780e1] := by decide +kernel
theorem a9 : Q 72 [0x84c15,0xc9245fbcd32b05c1,0xb8ac360ae2fbe2f9,0xe2f7e128c38dca9a,0x7b828ad7af2488ec,0x2b82e15c564caabb,0x18a47d32b1f7bb73,0x9445688af06d551e,0x15aa338bcf8bc792,0x3abbf5dbc16495ae,0xbe69bb73184c5d3c,0x1573e338b972571f,0x170eb7f5bbc5b7b6,0xd6cf2c796bf0982a,0xd5d69f1591b732d1,0xe60dcedb6d67f28c,0xe2b916b3745ce450,0x5e597b6f2aaec628,0xfd59ea376dc4efee,0xdb6e37917837158a,0xc924593cd32b05ca,0xc162b158aaab1f8a,0xcbe7c570af2c5e0a,0xaac3e4911d9582e5,0x60b160f3682aaa3d,0x32b3d7958fb45171,0xdcaa2aff42a15242,0xa1524af751415028,0x542a145577a150a2,0xab9d5bfd0b158adf,0x42a1524b482a052b,0x5d3b856854a4567c,0x15551c50556b7c9b,0x744820ab1c104105,0x820b04155faadc15,0x5782082aa707154f,0x82a9f0552f5d7547,0x822aa1c149820b04,0x153f82a77537a99f,0xb76b761a97d16082,0xd4aea4f523a8fd46,0xea0f4ebc2604e492,0x8e6982705c138ec,0xd604e28be289e08e,0x6ba1475c1335a705,0xd6972496a382705c,0x138ec50fccdbcac5,0xbec6283ed09cb82,0x725b4c725c135467,0x82613ada0504d249,0x4a23503a1508d48e,0xce53a8941349ff49,0xf74288d76850416b,0x8681d0c25241311a,0x7bd0a9690269d49e,0x74aa52277e6293af,0x26aa2d522a4ed09,0xcb026a9c13c1340a,0x952494a03c63a150,0xd452546ad54aaec,0xebd6a501a73d00d0,0xa0a4e428ea92950a,0x95a8c951a9d14669,0xd4a36e7ad5aded7d,0xa16292aa33b4c6b5] := by decide +kernel
theorem a10 : Q 80 [0x8,0x2c162b1592444273,0x4cac160b1582c5cb,0xa32c172a2b45c262,0xb1a2f1a1e8bee1b9,0x5159ee4466566560,0xbb69b18a87466551,0x29e572aaaec90592,0xb249249d5a649a4,0x8ad524f649ec9059,0x2b8fd536482c567b,0x683924ea69a7b25d,0x54d34d2562eadfd4,0x915d2f5159ecd3da,0x50a92485428a334,0xcff51415028942a1,0x50a85041685159ee,0x99de8190c250a2a5,0x8a720a814a482a05,0x4aa270571582aaa3,0x408a938a0aa9c134,0x4a054a92480694a8,0x58a4a8d5aa95339d,0x337d00d02a505368,0x5946721475490aed,0xbc3464a8d494abd7,0x1b7314a7f8a4ab58,0x13b427255466b597,0xb7698d6bb5c2bd85,0x7b5a53c8e455c2a2,0x2bcae370ac56cd7c,0xccfccc7b787b5461,0xca9a7b455d647851,0x5b2ff14f5bc3d951,0x5a22bf9dcdf2a8a2,0x8e5a3a22bc2a38e5,0x3bdbad09dafb4457,0x698d1158ad1688ad,0x115aaa34456a8ce1,0xb1582c16491109cd,0x32b05829a338a927,0xb84c5632de32bd17,0xdc376b0982c55196,0xb9515a2e0a282e4,0x46654579582eda6c,0x629bd1995448795c,0xaa05329d249327d9,0x2ec8f49d42c53958,0xab1a643a63fa63bb,0x1bd8ce98be814eb1,0x5d89e856238ce30f,0xf1a924a542a3a46d,0x76d3aeccb2f98ac1,0xf14a578a1f53b6a9,0x8ae61b84d85f3154,0x66984eeb07d145a2,0x1a05305d24e8ad81,0xe854904d453958a3,0x544d3b13ce3a141a,0x5a603a5ffa7da066,0xb8d51342a4923a10,0xd4ee3ed2b226af6d,0x52eb0d3aec6dcc52,0x93e291354a243443] := by decide +kernel
theorem a11 : Q 88 [0x42a152490a851466,0x9bbea282a050a854,0x28ad8756ff42c563,0x45d242a152d20a81,0x4a45c3c155c5029d,0x4ec562a8115baf14,0x155adf22d1228a28,0xa282c519b73db8ed,0xbf6db8adaf155145,0x145058a336738acc,0xf65baa2b1fd80ebe,0xf5bfaddd558f8aa9,0xf7589eda749aa7b6,0xcf9ec554fb65d45e,0x9ff56ece9c7750a8,0x542a15249363d450,0x540a150aa542e15c,0x5cbc155c50a85428,0xad8759342c56343d,0x24b482a0531dd490,0x5408aa978a0ab979,0x16891526282c5145,0x15afed7715ade2aa,0x2e229ec519b59d36,0x2d2dabed576a7ae3,0xd5b27b51c5159be2,0xb31d95ea8bdb637b,0x19d7febe75b7ab64,0xf155cea274fbab64,0xff5a6fdd52a95249,0xd2950b14951aa5,0x52ab7fac9a16519c,0x11a2fb49252a16d4,0x64a8d493abd71b73,0x26abaf1495519ad6,0x4ed09ad652ddafb,0x5acb280e501b4fe5,0x1a6e51988e511ca,0xcef9407280d3728c,0xf86fb11cac5f7de7,0x7d89f6ff69baf7d6,0xcf7cfb7faa3c47c3,0x11d0c069b11b4f86,0xd301a6d37c301bac,0x149a4da5e082c104,0x10414d8249a28a08,0x2c149820b0697ac0,0xc105aa93a1820820,0xea6ca28209363545,0xd4155260a4e5d75d,0x61d61693eb0eb0b4,0xf50580d587587587,0x58647aa4c06ab0ff,0x5856bf09ed568f8a,0xd586185a70a6ca70,0x80e46139184e4723] := by decide +kernel
theorem a12 : Q 96 [0x5209005211a40000,0x7378011021000861,0x733847084d698661,0x8408610807b935a7,0x7cd9fc8ef972ff38,0xf2b331a0c1052608,0x20a6c124d1576282,0xc105829304160b95,0xc14d829325a669ec,0x5058cc1041075365,0x1410495e7aa2920a,0xa0cae8a0b14662b9,0x3c505cae47141613,0x918a0b5466bb1466,0x28a28ce571f8a137,0x78aa8cc5198a2ca,0x28ad5545653b05c5,0x6bc754556384c26a,0xca2b75032a6d4b2b,0x8fd4aa540352a165,0x82352c9446e346cb,0x8ad54a9b7e9afe80,0x68152829b42ca339,0xa3aa492950b28ce,0xd464a8d4c9f49d4e,0x3792b98a55fc5255,0xac09da2b098ce4aa,0x8cd6b2e2bed31ad6,0x569cadf76efb6ddb,0x1ed7701b4fe54d80,0xee72b8bc46d2709b,0x4d9ff280e501cae2,0x72984c46eb97b6c9,0x764784c06e1f5fba,0xebd64f8abdd56e23,0x1188fb6038188f02,0xee1711b8c07894d1,0x60375c2604c26e0f,0x9027047208e6155c,0x1329bae3b0d8138d,0xaf8d6f82384e871b,0x9535a705098ce491,0x1d9582e09c764db2,0xb1c0fb18aafd304e,0x4b82725445725c13,0x54672574f6492482,0xc905924ead334d26,0x514927534d25db1f,0x8a0b24164b7ff54d,0x9a93364649ec5058,0xcec669a4aa2ea4ab,0xaca68a93146628a2,0x8b2b7dc5098aa8a2,0xb7bc519cade71526,0x2b81aa7b546763f1,0x4594515b35d55466,0x28cd90f1315ae9d5,0x1554e1309ab28add] := by decide +kernel
theorem a13 : Q 104 [0x908000b4,0xf800440000440429,0x430a109a942e82f9,0x35a87ce0fc8ef9c7,0x9c791cb86dd5e000,0x9a5860100521000,0x12010ecf002b4420,0x1000659109a0b10a,0x1b20310c213aca6,0x61e4d6a1737ff2f3,0xe5d8fce3c92e3638,0xf75d75d95d95c6e8,0x4dd099cdd05baeba,0xfdd6f2ba132984eb,0x6e82f9e6574c6430,0x99cdd05f2eafe437,0x1b0da8dd6184cc67,0x32d84ce67331d6cb,0x669ae9f74bea6ea6,0xcaed26ea6ea684dd,0xd69a69e79d4b7acb,0x296e5a540e6e7718,0xef1c5c6ea77192dd,0x6387003a03a7c000,0xe870004e6f0,0x102101044808d69,0x3fe876b158a59a41,0xc1bf800074b80000,0x1d00102200000800,0x39fc00e7700008d6,0x9d1e93ee876b14b3,0x483837785d875875,0x86e5fa80dd743b9f,0xe574c7a84dd86186,0x10180dccf0c21397,0xe70d91cd69ef36fe,0x38d91eb4f81fb8bd,0x91c6de0000004022,0x90800039dc020102,0x20042010220214a1,0x188442806a175a6,0xa11c9ad3ce6d7e5e,0x7ce3ce3ca0c36367] := by decide +kernel
theorem a14 : Q 112 [0x41041041,0x299cc15410410412,0x18a28a0825311aa2,0x88c46a80ca6eaacd,0x6b4f41baaf1c71ad,0x92d5640749295729,0x26795124faf4a54f,0xa75ea8900d0a8069,0x9d1a6406a08d982a,0x6592986cd6b47417,0x86ed61b77f86f18d,0xa0c378a49227961a,0x5267951248152a7,0xcfaf5448101aed0a,0x932a00d411b30515,0x95086cd6b3f40f86,0xc761b7b386f18de2,0x7c363ff92481b8c8,0x8c36f979a6924813,0xf6dcf8f9a411c659,0xd308e322384b30c0,0x1e1600c878ef597a,0x1c875b721bbbe36,0x8321da5c863ef924,0x81b9dbe1e08e4f67,0x734c1b8030de99e4,0x8f7f8238f778db9a,0x60dc45c0d86dedf0,0x3727b306e60dce43,0x68bf4371b7b3c0de,0x21fb9556721b39fb,0x39c1bf6361bb6be0,0xd86f17afbd5c3623,0xd88de9ef471190c,0x46433988c16f3ff1,0x86de6ef2f793bc7d,0xe2fc378788c86337,0x83a2c361b8dc6c86,0xeff0d90d561b51bb,0xdd1643777c6c86ab,0x2d86c36a361c6c36,0xe5f218ce375b773d,0xb5c878bb7d24ea41,0x2412407a82767a53,0x28284481217145f0,0x773198c25b6c74f1,0xd7e92482493a91b5,0x4742052490402b4f,0xa00435c76bc513c1,0xdcc612db639f8eb7] := by decide +kernel
theorem a15 : Q 120 [0x89092,0x49d49040a4920084,0xa03ebd51448435c5,0xcfc1dc7bfc80bcc5,0xb64b844740ca0b40,0xa4925680d44a5057,0x685b65341681493f,0x7d7bca892b549540,0x9db15a8466b11c03,0xd72eb8f118ec478f,0xc962321f8500709,0x249ffe8248205249,0x240113d52331086b,0x8b7f83b8f2f98cc5,0xb64b84374924ff74,0x93fbd96fe7512493,0xf7fd5127dba4bd51,0xf4ebd7cfa8f8ff60,0xabd4e6fd43c2d70e,0xb77ae3d6ddeeef27,0xae3d71f4ee4b2479,0xbd2413f5c248205,0x29594a0a9040a4bd,0x8149004448435c7,0xe7c5b7c1dc78fcc5,0xb6838427089a2328,0x7ab9f7d490f48799,0x5efa0d1e8357a03f,0x67af8f672459f543,0x2b35b6d6cedb1db6,0xde2edbc5b64b6dbf,0x1db641f51d522522,0xa0b24510ab4d30a,0x932b1af2d7f0ef3c,0x3f63e92f121f3efd,0x242f2a340a4933ca,0x8902a5493edd7aa2,0x6406535da1526540,0x1a823660a2b2a10d,0x9ad6ae83f0dbdbc3,0x7886f18d92c3640f] := by decide +kernel
theorem a16 : Q 128 [0x1008008000,0x74200100804020d0,0xc550a0020100862,0xa80022012405358,0xb07f157ae2dac5c6,0x264b5492e920891e,0x84920814a5499510,0x40a480222421ae2f,0x3e41de0ee3d7e63e,0x92e11fd20890814a,0xdea0cea24904484,0xcb81241029200889,0x98b98b8bc783b8f,0x5798acc9708ee922,0x500d24ff748a890b,0xca8d0a9248a9ca47,0x93586a94bde54503,0x7a0a2a2a95dfa1be,0x763b9dbe1e7705f9,0xde2fb25cec8de492,0x4930077eb9a4ba29,0x24d249a4aa29b49a,0x5b25d169a79e5da5,0x76e867bd8eef7057,0xc71bd92ec0e467f5,0x97eb23d342353297,0xa85acb65064a7994,0xcc13d9641a1906a6,0x4071911c67245965,0x43ee2e5685ff477e,0xbd3fdc7d25fb047f,0x48be923500d3f9d4,0x5eb2e24ef2735ca5,0x17bec0fe72a06f52,0xdaa7de752dae606c,0x36f9753d9cf3153e,0xaa575e8579d8ee76,0xf479de33b25c0de0,0x5f3b22ba41121040,0xa42a50275ea53469,0x20920814a3ebd004,0x448435cb6fc5d3c7,0x9c79bcc5b683844f] := by decide +kernel
theorem a17 : Q 136 [0x480080020000,0x90020000800b16b,0x16982e876966b144,0xbc0f7249249857c2,0x9cd25d54926924d2,0x456a9b49a5b25d0d,0xd2c3a7931bb4b03d,0x11f7b1ddee16f8e3,0x7b25f4c1de042bc0,0x6c0000000400f,0x40511ad301d3cd2c,0xd62b144b6d839c00,0x429c00008400402,0x46b401cb00001001,0x1ad427d2ffd3cd2c,0xd62896db06fa4924,0x969254ea4925ce93,0x946ae52539e6292a,0xa64e64aa95fba1de,0x776b9de33b25cee1,0x2f1325bcef1492a9,0x49040a482894505,0x505081421ae2fbe5,0xae633184bc4af98a,0x4920925a24920824,0x9086b908f8be796b,0x98c41e253cc52482,0x4a20886920964848,0xa0a1430d717bf2d7,0x3184b9087b493f31] := by decide +kernel
theorem a18 : Q 144 [0x465c,0x118f8c3c5fc0080,0x13a04c08bb88ab,0x804c4dc28001a2b4,0xf8521cf8b35c5be2,0xcec77633e23b59a0,0xf1c499e12f022be0,0x455c0001b0000,0x87d401201aa2,0xc8aa8d698be876b1,0x483514f58b6c24e0,0x451c00044fc089b8,0x480008978182921,0xbea401a35a62ba1d,0xac520d62b14423e0,0x893804804905,0xa000049202800009,0x920bd0051f1e82,0x160ae82dd35bac4f,0x7476ee2b325bb893,0x1c22e000223e0000,0x88b80a000004800,0x4092251ad443d311,0xd0ed62906b1c10f4,0xa20e92092812412c,0x8287f84248ea8284,0x6c35c61fc1dcc620,0xe62892fe43dd2492,0x5cac03e61dea00d1,0x29250e74b490df44,0xa4806b480350a403,0x828b8068366b61ba,0x2dc363b0de21b86b,0x90d061bc49249261,0x24d2d92aaac92498,0x67c31cd25526184d,0x9192a8b0c20301aa,0xd334e66b617a2bce,0x63bc7139c2fd5683] := by decide +kernel
theorem a19 : Q 152 [0x49008205,0x2152c94150492f42,0x1490d7243f195f2,0xdbf077316ddc5e13,0x7c000090b8009001,0x4000009078001404,0x65c0008004092256,0x2d62d329d0ed6290,0x6b1c1671489078a4,0x4229108a4030ae44,0x200118f000500021,0x3400925411806c2,0xb50c01a803e716c,0x9f46ff23be71e640,0xfce2430af800461c,0x457c420089383540,0x52290291a837414,0xd2052a06d72291a8,0xd54e54b39e556c97,0x46bfec77fbc7f6b3,0xfdc7fff78c4c2ae1,0xb8e7c6de35f17fa6,0x3ef14788fc41c474,0xd34d31efa692186e,0x9a587c86df2f4d25,0xbe4371e7e4370ef6,0x47a33f11de38c77e,0x3af8e24d70a78004,0x73c00000238e003a,0x45dc0008001c0,0x4092251ad5b7d321,0xd3cd62906b1c1470,0x46fc08db800469c,0x8000100048048,0xa81250cf46b4c7,0xf43b58ac520d6382,0x7e000008d780001a,0x234e002400000a,0x49431d1ad467d31,0xbd0ed62906b1c137] := by decide +kernel
theorem a20 : Q 160 [0x480401484000,0x480472c00ad10804,0x6a006590688500d9,0x18242650e4d7eb4,0x9bf2f3e71e71e507,0x1b0d38208208209a,0xba282082c104d2d,0x82e8a082682a8b4d,0x3ce8dda46692719e,0xa9c663bc71bd92eb,0x619f915924442734,0xd248fe22639a0aac,0x923746682e166da3,0xebf4462288acd62b,0xb58ad9af8e2fb258,0xaca1e2bc64915884,0x9121248afaa28fa7,0x4203b65055851014,0x31af333f5af63b16,0xd92f141f63249109,0x1588cca4b32a2032,0x48de4f521019ea99,0x208635e917e663eb,0x5ec5b683c4ffd880,0x4020100001d08004,0x201008340315428,0x4000821882a0008,0x8049014d62c89c56,0x5f8b6b1718992d52,0x7b80000402010390,0x8000100804009004,0x15d8040208022068,0x862a80604620a921,0x4d62a47c51d8b88b,0x8c6d061b27780921,0x50490480290a024a,0x292290b8cb796df8,0x3b98cc5b795f84e7] := by decide +kernel
theorem a21 : Q 168 [0x9009040,0xa52a59282a090050,0x92f52521ae4a3e4,0x9fe343e5ae62db25,0xc28baaaaaa84d531,0xbad515aa2b19aa0b,0x555943c9fdf6eb54,0x567bb1faaaa2d561,0x354c6a8ad56a8ad5,0x6aa8c86431586c86,0xa30dc9dcc613158c,0xcc75b159ecf60003,0x50ed273000481ba8,0x5303685200486a,0x291a8a6955ae53a8,0x254b3fd27ffb79fe,0xf1fde3fbb8bfee4d,0xf3b0eb8040201008,0x7420010080402,0xd00c550a0100804,0x20860142a140022,0xa8049014d62c99c5,0x67b8af317189a0d5,0xe7820820820c273,0x406082082090c15,0x4504184156862c30,0x80c060385466b92f,0xc95d46f351e35bb8,0xbaac38e003400000,0x43010005a0000120,0x6d6491ad33bd3cd,0x62b1483524fb437e,0x3400000001e803,0x97e80012012b248d,0x699ce876b158a41a,0xc5b61b7000000000,0x340051b400000081,0xe801246b52474cdf,0x43b58a41ac5b61af] := by decide +kernel
theorem a22 : Q 176 [0x240200a420002402,0x396005e88402000c,0xb20d10a01b203108,0x4ca1c9afd6d37e5e,0x7ccb5f9c7941951c,0x45e9249201a52a76,0x292a3524b269d962,0x2fb9288d76924a54,0xeda8c951a92c9af5,0xc6dcc9aaebc52509,0x8ce04ed7ddafb5ab,0xaebaecaecb2cf742,0x6e84ce6e82dd77d7,0x5af963cae82d2613,0x89d2c26735dc93dd,0x95d7dc4c26737417,0x14f89c21df8f757c,0x7d72bf09bec26331,0x9beecaf29ec10410,0x4104d2d82e8a0820,0x82682e8a082682a8,0xb0c203d1bb08ce56,0xe336978cc778e273,0x25d6c43e9249251d,0x25249297492a3544,0x1d25a4954a9e492a,0xd6415c956a236938,0x8c778e2232588e55,0xe5329b88e52e0000,0x10080254e1000020,0x1008012008040022,0x68862a80621fe20,0xa9214d62b47c51d8,0xb29f17159a0ca7e5,0x2f1451451459652e,0x284c55466282c514,0x516575555767b546,0x763f14595d15aaa8,0xcc505c3dc862b7df,0xaaa31416130984ce,0x7296c568b3d80924,0x2a0824fdf012f544,0x9292290b92878d17,0x96b98cc5b64b851f] := by decide +kernel
theorem a23 : Q 184 [0x204,0x249200a401097a94,0x1525ea90d7272f26,0x9f1a9f077316da0e,0x159c0040000138f0,0x800414d8008204e1,0xc440104011000491,0xba1177092029ac5b,0x6f8b32715e62e2b3,0x41957c49e0000000,0x89bf84000227ef80,0x2bde120008812124,0x5358b7af15b0e28,0xec5aefe8bc975dfa,0xef800000020cddc4,0xdbc2000110000204,0x4234e1204849014d,0x62cc7c5798b88b8a,0xcd06557123a150a9,0xa924a6cea282a05,0xa85535f42e9abc9,0xa7a42a1455935220,0x45c524b482a0545b,0xd48811552f141563,0x917b11459a38a28a,0x2ccfe66e2ccbc554,0x66282c51664e2deb,0xe63e2e4e5be2ab28,0xf17198b8a2c91c59,0x17c87d5558a0b8cf,0xc59e13f08f7e78ad,0xd7987bb5dd1ea8ce,0x60f5b97fa2e5ef88,0x4b9c1a081aa828,0x35006a3506e822b,0xe00112714a8804c6,0xa355056a59280da7,0xe031de3880c96039,0x7780e59e5311f800,0x25ce0005000007,0xdf79000001f7d115,0x7009aff85ea0bdc9,0x9af272dfc5e793c5,0x6683c9cb1ca9e237] := by decide +kernel
theorem a24 : Q 192 [0x92150492092412,0x80f80948a0a242e3,0x67e5ae503e63316d,0x92e167c02082c000,0x80410280e1000820,0x200044ffc29e380,0x88002211970920,0x2e2c5c58b3471476,0x2e2b325963c51e01,0xa01a009ff8000080,0x1a00340051b400,0x80010231e028,0x8158b533f4d7f43b,0x58a25a9fbe6c50e1,0xd0689dbea5b108d4,0xe04d00c09c789b,0xfcdbc4b9c013ef48,0x9f3c4235f187,0x8bf80124129efcd9,0xe66ed8f6bbe23bc7,0x15992e7af3cf2c38,0x9fd275253c741009,0x25a282840a492081,0x41208485c997c6b7,0xc1dcc612f15fe4ef,0xc0004edc0000051f,0x4000015ef0000008,0x8b849235a9afa6b3,0xa1dac520d4ebdb62,0x6f92442446282c93,0xd482832410c6bd35,0x7cd5fd6bd8b6d078,0xaefa74f249222139,0xa616032488cd05c2,0xc06446682e5603b6,0x82e01c05188bb211,0x59ac56d5715daf1c,0x4c64b1595bc5739f] := by decide +kernel
theorem a25 : Q 200 [0x10,0x820b148f0800002,0x804020a6c048004,0x2010248fd009409,0xc471c42806854053,0x58adef15e62e22e2,0xb341971c5ae00000,0x375a438068050000,0x9c380083402b0000,0x20d00a263c008e38,0x857a8275176535ca,0xde794778e32a0e5c,0xc7bec59e00000a3f,0x8400008202400040,0x2044024fef048250,0xa85405358adcf147,0x62e22e2b32596fc5,0x8e0820820826d1dc,0x17410410419bb9a0,0x8a28209a0aa2c6fc,0x36abffdd74666b19,0xb71c663bc715992c,0xb6e2bf000000d403,0x4040000000020014,0x6f6580012012b288,0x158b4dbf43b58ac5,0x12d519e562b7004d,0xfe6de00090035068,0x517e211b700515,0xd27f388938346a28,0x9e6d11d4a9d412a1,0xfb77db6f88ef1c71,0xc5664ba1bd0bcb5e,0x2af48249d4024824,0x8441509d29141422,0x5090b8daf83b98cc,0x612f169e507c0a0b,0x8001200000000080,0xf4025446b4da743b,0x4b358ac52cdb629f] := by decide +kernel
theorem a26 : Q 208 [0x295687f3df15,0xc22b8456ad34d34f,0x348ad555d34f31e7,0xa790dd34b85d2efd,0x31ddb3ed9f527a8f,0xf4c97d3a7bcb2d0d,0xe7ae039406e396a2,0xe233188f194b7fb9,0x407280dc72dedc75,0xfe1bec46e3b43e3,0x2d2ff71dffd80dc7,0xfba83cee06f3bc65,0xa588ff62371baec4,0xe2375f0fa74ffa7b,0xf0e9df03a7380e07,0x4ba4bd0be79f2ef2,0xdcabcb74df39c9be,0xf703a5c0e96eba6b,0xdee3ff1d7a5c25e0,0x5f4cfbdc0e06ebb1,0x3d89e98f4bf71a4e,0xaa5ba52a9214929e,0x3a52415249690549,0x49152be28ea09c2c,0x26e0f098ef1c4264,0xb15975c2749f0295,0xe04209a5860106d2,0x521200020114270,0x240100800442134,0x162140340310842a,0x43985b81d2cfcbcf,0x9a53f38f24b0d973,0xdd7693eeba7395c6,0x395c6e84d5058cc,0x267375baed07e77f,0x2ba135426337417c,0xbb2ba2b542633741,0x7cf21b0d86d46eb0,0xc27c84ce7296c563,0x32d8001008000e42,0x10080080400900,0x4020d00c5500c020,0x8868c2480a6b15b,0xfe2e228ec5c63683,0xd8b9c523c1a0dd6,0x90e0d1a83604d3a0,0xd3409c7800240000,0x1b0268473c009209,0x2b2db7e56fbcaf3c,0x7194972d25c262df] := by decide +kernel
theorem a27 : Q 216 [0x341a2b0e0d1a,0x8354a0d0009ff800,0xd0b0000341a8e120,0xf0055fd32d04ea2a,0xcb8b95c7f28ef1c6,0x525cb56fbaf8cdc1,0x582082c1041059a,0x5b05d39820820826,0x82e8a082682a8b0c,0x203827bb08cf2de3,0x34cf8cc775cfae79,0xcc9660f1978157f0,0x2104d2c300836902,0x9080009008a37801,0x5a210080032c884d,0x588500d90182490,0x9943985b8dd32fcb,0xcf9abbf38f24b303,0x8c9ddbdbb56f76f6,0xe9ce571ba7395c6e,0x82cb61375ba73099,0xcdc6ebb4679fbcae,0x84ca613cdbba0be5,0xd95d3190c2673b23,0xe2e82f9903f21b82,0x386d46eb0c27c84c,0x663331d59cb755f9,0x4f60d068aab8018d,0x41aa5c030009f78d,0x40375580001a0d47,0x8fb802a8e996827,0x51565aa7cae2f947,0x78e3292e5a8bdd7c,0x61e69b45f9f3ea6e,0xa5b36529d26ea698,0xc874c7be9d69a9ff,0x303f96994e66355b,0x89d31ee31dd73eb9,0xee325b8ea1e5f718,0x3800d00314570001,0x5474c8a41a000053,0x4d4ffdf453a96c52,0xb9f7914d2c3029d5,0x7a82f436e1f4c3fe,0xde7fba9bfef1fd92,0xff75072f78bfd249,0x6a80715a8c15a852,0x52ae62b5131ce552,0xa95cc0da9ece552b,0x554ce5536f34e05d,0x2ff3bb5cef19dd4b,0xe764be1d3fe765e7] := by decide +kernel
theorem a28 : R 224 4 (p [0x10080,0x820020102108004,0x2010083402806a5,0x2004800221a84,0x9014d62d65c572b8,0xaf317101a0cc4e35,0x7145198cc5146628,0xb2b8c5098aa8ce86,0x28a28b28aaaaa8cd,0xa628b28a2b555198,0xa0be790dc1dd5518,0xa0b09f2a8ce52d8a,0xef6ee9ec00000410,0x8041058ac3854b7,0x820100820b0,0x1200020102201283,0x7824128542a029ac,0x57278a3b17117159,0x92cc3e3470680680,0xd1a8041ba96c02a,0x5000140700106805,0x6001a01a0147090b,0x804885419d0753a8,0xbb2e2e5723ca3bc7,0x194972d63cc2e33f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (A (s a21) (s a22)) (A (s a23) (s a24))) (A (A (s a25) (s a26)) (A (s a27) (s a28))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 228 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x1cabc80f901f,0x28be030d80c36330,0x182d55515d13d11c,0x62b543633550ff9,0xe79e456a86d57c82,0xf9e436a35186f90d,0x8cf9adf4cd64fe38,0xfd3b5e38acc97d30,0xf7e9e286e85fc80f,0x961a13a0f80c17c8,0xd05d03c061b01f2,0x80e7fe0b019fb9f7,0x9f39ef9ebf0cf3c0,0x7ca8cf1ceff951f3,0xcc6e361b3b7e6367,0x5e5bf1f2a30d9d3c,0x6c36a351c6f933fc,0x59ac9dc6ff11d9cf,0x9cbe38acc961de1c,0xeebaebb2bb2b8dd0,0x9ba1339ba0b75d38,0xf38795d0994c2673,0x7417cf32ba632184,0xce6e82f937fe4371,0xb098cf9377319ccb,0x6eb8592b8d3bac77,0x8e2eb25c4b867bac,0xdbe97698698692db,0x8cd9e105d2e38797,0x5a6eba6be6af2a4e,0x14dbee109bb4d349,0xce2dcd3e905d3484,0xdda4d1e951d34f3c,0x99f98ce65b759ac9,0x3c67dd63bc7175ac,0xe25d06eb0c71999b,0x8cccbc66335d8ccc,0x9cc7c6662e33a1f6,0xc6788ccc3c6660e5,0xfe5ee5de5ce5be5a,0xe332cfa196395f95,0xb9578cca9c6653e5,0x2f43c467db28f287,0x27f27726fc499c97,0xc95c93e87db247c4,0x8fd16f8f8bf7bf7f,0x8dfbc8dc8bdfbc89,0xdfbc87c85c83dfbc,0x81c7fc7dc7bc79c7,0x7c75c73c71c6fc6d,0xc6bc69c67c65c63c,0x61c5fc5dc5bde3d5,0x6eb558b38afaafa6,0x2aeabf1f4f155f8d,0xe3c53c51c4fc4de7,0x9c4bc49d5623fd3c,0x445d16eb78f89788,0xfe9887bc7883f4f1,0x78f4587fc47f4c3d,0xc3bc39c37f178f0d,0x78970cf75863f4f1,0x89785f0bf0b797ff,0x1d1ff8c2bc29fc61,0x3fe309708f08707f,0x7706f06705f0579,0x7f04f04703f03702,0xf02701f01700f007] := by decide +kernel
theorem a1 : Q 8 [0x1416282c5,0x14515d14a6731551,0x45518abb01dce53f,0x72996c54d8a2ac3a,0xbfc4ef62aabb3dba,0x294c55576288c46a,0x80ca6eaae16ab577,0x2bf2b755daf1c679,0xc96ab11f04104104,0x10526082ee7e3a55,0xbc1e410410410526,0xab3dcd57d55c115,0xd041693a4109be7b,0xb4d3cf3496e980fe,0x556ea8f9a63dcd65,0x5e41f1eef38f7c63,0xdf159c4fbac15cd3,0x4d375375819ba96c,0xd05ca69a6aa7aa3e,0xa6ea5b3417294e93,0x4d059ecc734e43a6,0x9d4b74a9ff31b969,0x94e66339b8cd654e,0x40ee31de38b8e27d,0xc78c4b827820820b,0x5a9b820b0410582,0x9b4b05d04105820,0xb04104134174506e,0x6082d5ad820b0413,0x4167b545a69e636e,0xd233358cc7fc66b3,0x19daf1c6f64b88f0,0x47555555a184d531,0xbad515aa2b19aa0b,0x55552f52751f7daa,0x2b55762b19aaa2e1,0x37cf54c734eaaaa3,0x5590c862b0d9db8a,0xd561b50f3184cc67,0x331d6fa66b29f1f7,0xe9daf1c625c97d31,0xfe9e228a282c505,0x8a2ba290ef62aa28,0xa0b157628aa0e9ff,0x1315515db98aa321,0x96c505ba290c5554,0x6ab0d86d5e486ebc,0x7c2ca5c7bde3e19d,0xe3c778e311f13ef1,0xe20f4a7bd30d30d2,0x9de9ce9bf0d27b84,0x17cc31b4d74cf4c7,0x4bf4b7852bd29d27,0xc1692e23a69a69a4,0xb7482c861ba586c3,0xe43674fc9bfd3c8c,0xc3691e73487c59ac,0xa3c75f11de38acd0,0x78e21fe05f4a3fd3,0xd2c378f47784174,0xc34dee1e610dcee7,0x745f0bad1bd19e27,0x90c474c07d20ba6,0x9a692186f9add2a3,0xa586c3e637cd38b3,0x59438e7c47bce23d,0x678e311e4b88f027] := by decide +kernel
theorem a2 : Q 16 [0xebad4eeba739,0x5c60395c6eaa0b19,0xbaeb27b0fcae84d5,0x98cdd05f2ecae8a,0xd5098cdd05f3c86c,0x361319f2d3e13e42,0x67394b6eb8598b91,0x3bac778e2eb25f4c,0x55dd6d2e08208208,0x2c1058209b7b05d0,0x410582c104d04514,0x104d0551414982d1,0xe696c1058a331547,0x1b0dabcbae8ccd63,0x330f198ec678e38c,0x4792de3c25c10582,0xb04104104135a1c,0x1741059fc1059ace,0xe082d5ad8abb0416,0xb0415f734114504,0x1341554bc54d79da,0xa80eeba33358ce19,0xc6660e3379e38acd,0x629e11e08208208,0x20a4c105b37b33b2,0xfb2b82c9e082082b,0xdebceebe08ab0e08,0x20a4c105aa782a4e,0xa0e99e8de8ae7de7,0xce4a53b23b0c519b,0x1fa8ce3cd7f166b2,0xff2f7c4778e38e2b,0x3258a3843820b041,0x6082c6e082082c5e,0xc4e0b0f820a8c105,0xb0b96c175b07b03a,0xff9fb820afb82bde,0xbceeeeb8e08aafe0,0x82a8e0a8fa7fa63a,0x5fa33a279ef9c39a,0xbe2cd6bbebae5de5,0xcf88ef1c5668313f,0x7f34d34dd4dd573,0xcdd4b6682e534d35,0xd7dddd71cd05a4e5,0x89ded55cdd4dd4b6,0x682df7134b789ca7,0xa53bafadfa239ebc,0xafb94e6fb39e2cd6,0x5be5af88ef1c5664,0xb5b75af137077041,0x60b5a70416082082,0x82696c174104160,0x82c1b982eb76b60a,0x6c104104d05a4dd1,0x4104d0551618407c,0x3761199ac66b3199,0x678cc778e27389f9,0xe706f14514514595,0x67c5098aa8cc5058,0xa28a2caeaabb3d8a,0x2cae8ad55466282d,0x25c862b3cf54662a,0xcb84c261339ca5ba,0x19ae8658f431de38,0xacc9625e24f4358f] := by decide +kernel
theorem a3 : R 24 4 (p [0x82c160820b04,0x136960ba08208209,0xa08a2820b04160a4,0xc171f34b6082c519,0x8abb041341545a69,0xe50ddda4666b1999,0xb8cdc5c663bc71bd,0x92c5dc2fc105820b,0x5c3c1059ae0e082,0xdd55820b04160b04,0x16082082cd6ff05d,0x6a7041041058dcd0,0x4514104d055153dd,0x1fd542f75d19e2c6,0x78b199978cc778e2,0xb3258b785b9b4b35,0xbfcda59a5bd60669,0x6cd0596e5719a5b3,0x4d65f62fd4dd4b66,0x82e529d26ea6ea5b,0x34165b6f73190e94,0xefa753dd2ddfca0b,0xcb4ca7331aace7e3,0x71e2cc9c8ddc63bc,0x717192dc6dce2ce1,0x5f7b6876576275cf,0x2dc0db7d67ce6adf,0x4b81d2e074b6d775,0xded39d37ef7036cf,0x45f40f71b8dc6d8e,0xd7e63e45f88ef1c5,0x664b6b76af15f0a7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 28 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x1be35d9ff8dfff,0x8c678c7f18bff18b,0x715e29c4f89711e2,0x1c3f87767e1bc338,0x5f0ae13c2383f06e,0xbc13e2cd607c0be,0x23bc715992c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339323115786006277 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127392__k13

open PEqualNP.Outside.V_meta_127392__k13 in
theorem PEqualNP.Outside.V_meta_127392__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339323115786006277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339323115786006277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
