import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130677__k13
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
def target : Nat := 6014368186151990256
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
    have cert : Matrix.binateCliqueM (rootState 7 u).words 44 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 44 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 8) (xs := [10, 14, 47]) run (by decide +kernel)
    have two : successiveDrops target 8 [10, 14, 47] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], #[0x23,0x13,0x43,0x83,0x7,0x103,0x63,0xc3,0x203,0x33,0x2f38a20,0x183,0xb,0x35,0x123,0x49,0x113,0x47,0x27,0x107,0x87,0xa20010,0xa20040,0x2fbaa88,0x223,0x303,0x93,0x69,0xa20080,0x143,0x163,0x53,0xa3,0x2f3cb24,0x243,0x2f38a40,0x2d,0x2fbaa80,0x4b,0x51,0x283,0xa40010,0x45,0x1c3,0x2f38a48,0x2fbaaa0,0xf,0x71,0xb3,0x2ba6d30,0xa40080,0x403,0x2ba6d10,0x3acb384,0x2acb344,0x8b,0x91,0x10b,0x133,0x89,0x65,0x213,0x2b,0x59,0x2d30a20,0x2f38a80,0x379ef38,0xa1,0x25,0x147,0x207,0x3348a20,0xd1,0x187,0x2da6b8c,0xa80010,0x2b8f340,0x3f79a60,0x2acb384,0x17,0x2c3,0xa80040,0x1a48218,0x2f38a88,0x338eba4,0x2a88248,0xc7,0xe3,0x1a48288,0x383,0x1acb384,0xa7,0x249a60,0xa20050,0xe1,0xa20090,0x28aaa0,0x1a4b384,0x3dd7718,0x39,0x1a48210,0x67,0x20b,0x3f79a40,0x153,0xb24114,0x3be6d10,0x3f79a48,0xa20084,0xb24144,0x2f79a48,0x1b,0x127,0x2ba6db0,0x2f3cb44,0x3796d30,0x3acb344,0x29,0x263,0x14b,0x1b4f380,0x2d30a40,0x34f3c0,0xa200c0,0x2ba6d94,0x2acb34c,0x2ba6d50,0x2d34b24,0x2db2a88,0x37d6d30,0x61,0x248a20,0xa40090,0x55,0x6b,0xa48288,0xb24184,0x2d30a48,0x2db2a80,0x1a3,0xa48218,0xb4f3c0,0x2ba6d90,0xcb,0x3f78a40,0x2b8f3c0,0x2f3aa88,0x37d6da4,0xa48210,0x2d10040,0x3340020,0x10f,0xb4f380,0x2ba6d34,0x3340010,0x3348218,0x379efb8,0x3acb38c,0x3dc7348,0x3ffbae0,0xd,0x2a3,0xb24110,0xb44114,0x1a40010,0x1b4f384,0x2a80040,0x2a88210,0x2b8f348,0x2b8f3c4,0x2da2a88,0x2dd7718,0x2fb8a80,0x3349a60,0x3388a20,0x1b4f3c0,0x2dd7758,0x2fb8a20,0x3acb34c,0x1d,0x8f,0x20a38,0x249a70,0x34f3c4,0x34f3c8,0xa4b384,0xa80050,0xb44184,0x1a40080,0x1a4b3c4,0x2a88258,0x2b8f3c8,0x2d20a48,0x2f3aaa0,0x2f9f7d0,0x2fbaac0,0x33cbae0,0x3796d10,0x3be7d70,0x3dc7318,0x15,0x4d,0x18b,0xa88218,0x2a38a20,0x2a8b344,0x2aa2d10,0x2acb38c,0x2acb3c4,0x2ba6d14,0x2f3ca20,0x2f3cb4c,0x3acb3c4,0x3f38a40,0xb1,0xd3,0x288a20,0xa10040,0xa88248,0x1acb344,0x1acb38c,0x2a88218,0x2acb324,0x2b38a20,0x2b8f344,0x2d10020,0x2f38a10,0x2f38a18,0x2f39a48,0x338ef38,0x33c9a60,0x3be6d30,0x3f78a20,0x3f7db4c,0x3ffbac0,0x97,0xc9,0x343,0x248a30,0x24b3c4,0x34cb24,0x34db64,0x38eba4,0x38f3c0,0xa32d94,0xa40084,0xa48298,0xa4b3c4,0xb24154,0xb3ef98,0xb4c31c,0xb4c38c,0x1a48280,0x1a48298,0x1a4b38c,0x1b4c31c,0x1b4c38c,0x2a88240,0x2b8c34c,0x2ba6d54,0x2ba6dd0,0x2d20a88,0x2da6b88,0x2f18288,0x2f79a40,0x2f79a88,0x2f9f750,0x2f9f7d4,0x3380010,0x3380020,0x33caaa0,0x3796da4,0x379ef3c,0x3dc7388,0x3f38a20,0x3f7db64,0x31,0x4f,0x85,0xc5,0x111,0x121,0x193,0x1a1,0x24b3c0,0xa10080,0xa48010,0xa48080,0xa88210,0xb24140,0xb24180,0xb26d10,0xb44010,0xb44080,0xb44110,0xb4f3c4,0xb4f3c8,0x1a48010,0x1a48080,0x1a88210,0x1acb3c4,0x2a88040,0x2acb340,0x2b87348,0x2ba6d80,0x2d10060,0x2d30a80,0x2d30a88,0x2d34b44,0x2d71a48,0x2d71a88,0x2d97758,0x2dc7348,0x2f18a20,0x2f38a24,0x2f38b24,0x2f3aa18,0x2f3ca40,0x2f3cb14,0x2f3cb84,0x2fb8a40,0x2fbaa18,0x3386da4,0x3796f38,0x3d71a40,0x3f7ca40,0x3ff8a40,0x2f,0x57,0x9b,0xa9,0x11b,0x48a20,0x14f3c0,0x24f3c0,0xa40054,0xa48280,0xacb384,0xb26d30,0xb26d90,0xb44180,0xb84114,0x1a40088,0x1a5b384,0x1b66d10,0x1bcb384,0x2a5b384,0x2a80010,0x2a80048,0x2a88a20,0x2aa2d30,0x2aa2d90,0x2aa2d94,0x2acb314,0x2acb348,0x2b38a40,0x2b38a48,0x2b38a80,0x2b38a88,0x2b3cb24,0x2b80010,0x2b80040,0x2b8cb24,0x2ba6d84,0x2ba7348,0x2ba7d50,0x2bbaa88,0x2d10080,0x2d14124,0x2d71a40,0x2d72a88,0x2da6b84,0x2db2ac0,0x2dc738c,0x2f1cb24,0x2f30a20,0x2f38ac0,0x2f39a40,0x2f3aa80,0x2f3aac0,0x2f3cb48,0x2f3cb88,0x2f3ea88,0x2f7b348,0x2fb8a88,0x2fbaa8c,0x3349a20,0x338ca20,0x33c9a48,0x3718248,0x3759a40,0x3a5b384,0x3a79a48,0x3ae2d10,0x3d71a48,0x3f78a48,0x3f7db44]⟩
def E : Array Nat := #[0xaaaaaaaa00000000,0xffffff00ffffff00,0xf0f0f0f0f0f0f0f,0xffffffffffff0000,0xff00ff00ff00ff,0xffffffffff00ff00,0xf000f000f000f00,0x55555555ffffffff,0x3333333333333333,0xcccccc00cccccc00,0xffffffff,0xaaaaaa00aaaaaa00,0xfffffffff0f0f0f0,0xffffffffffffff00,0xffff0000ffff,0xf0f0f000f0f0f00,0xf000f000f000f000,0xfff0fff0fff0fff0,0xffaaffaaff00ff00,0xffccffccffccffcc,0x5555555555555555,0xcccc0000cccc0000,0xfff0fff0fff0fff,0xff000000ff,0xaaaa0000aaaa0000,0xfcfcfcfcfcfcfcfc,0xff00ff0000000000,0xff000000ff0000,0xff00ff00000000,0xf0f0f0f0f000f00,0xaaaaaa0000000000,0xffff000000000000,0xffffff0000000000,0xcccccccccc00cc00,0x55005500ff00ff00,0xaaaa000000000000,0xfcccfcccfcccfccc,0xafaaafaa0f000f00,0xf0f0f0f000000000,0xffffffff0f000f00,0xf0f0f0fffffffff,0xfc00fc00fc00fc00,0xffff0f00ffff0f00,0xf0f0f0f00000000,0xf0fff0fff0fff0ff,0x5f5f5f5f5f5f5f5f,0xa0a0a0a0a0a0a0a0,0xcc88cc88cc00cc00,0xffccff00ffccff00,0xffaaff00ff00ff00,0xcccccccc00000000,0xfffff0f0fffff0f0,0xff00ff00ff0000,0xaaaaaaaaaa00aa00,0xfff0f000fff0f00,0x50505050f0f0f0f0,0x5f5f5f5fffffffff,0xa0a0a0a000000000,0xafafafaf0f0f0f0f,0xcc00cc00cc00cc00,0xcccc0c00cccc0c00,0xf0f0f0fff0f0f0ff,0xf0fff0fff0f0f0f0,0x3ff03ff03ff03ff,0xf0f0f0f0f0f0f00,0xfff0fff0fff0f00,0x8888888888888888,0xffff00000000,0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0000,0x33ff33ff33ff33ff,0xfafafafaf0f0f0f0,0xff00ff00ff000000,0xfffffff0fffffff0,0xfffffffffff0fff0,0xffffffffffff0f00,0xfffffffffffff0f0,0x8888888800000000,0xaf00af000f000f00,0xcc88cc88cc88cc88,0xfafafafafafafafa,0xff000000ff000000,0xff0fff0fff00ff00,0xffaaffaaffaaffaa,0xccc0ccc0ccc0ccc,0xf000f00ff00ff00,0x3f3f3f3f3f3f3f3f,0x5f005f005f005f00,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaaaaaaaa0a000a00,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0ffffffff,0xf8f8f8f8f0f0f0f0,0xff00ff00ffffffff,0xff00ffffff00ff00,0xf0f00000f0f0000,0xf0f0f0fff00ff00,0xf0f0fff0f0f0fff,0xaaaaaaaaaaaa0000,0xaaaaaaaaffffffff,0xf0f0f000f0f0f000,0xfcccfc00fcccfc00,0xffff0000ffffffff,0xffff,0xff00ff,0x50505050f0f0f0f,0xf0f0f00ffffff00,0x3300330033003300,0x3f003f003f003f00,0x5555555500000000,0x5f005f00ff00ff00,0x5f5f5f005f5f5f00,0xa8a8a8a800000000,0xaa88aa8800000000,0xaa88aa88aa88aa88,0xafaaafaaafaaafaa,0xccffccffccffccff,0xf0f00000f0f00000,0xf0f0f0f0f0fff0ff,0xfcf0fcf0fcf0fcf0,0xfcfcf0f0fcfcf0f0,0xfcfcfcfc00000000,0xff00ff00ff00ffff,0xff00ffffff00ffff,0xff88ff88ff00ff00,0xffaaff00ffaaff00,0xffccffcc00000000,0xffccffccff00ff00,0xffff0f0fffff0000,0xffffffff0f0f0000,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffff000000,0xf000f000f000f,0xff00ffffffffff,0x3333330033333300,0x44444444cccccccc,0x55ff55ffffffffff,0x70707070f0f0f0f0,0x77777777ffffffff,0x8c8c8c8c0c0c0c0c,0xaa00aa0000000000,0xaaaaaaaaa0a0a0a0,0xaaffaaff00ff00ff,0xcccccccc0c000c00,0xccccccffccccccff,0xee00ee00cc00cc00,0xee00ee00ee00ee00,0xeeeeeeeecccccccc,0xeeeeeeeeeeeeeeee,0xfcfcfcf0fcfcfcf0,0xff00ff00cc00cc00,0xff88ff88ff88ff88,0xffc0ffc0ffc0ffc0,0xffffaaaaffff0000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xffffff00ffff0000,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xf0f0f0f,0xaaaaaaaa,0xff00ff00,0xff000000ff00,0x33003300330033,0x55005500ff00ff,0x30f030f030f030f,0xf000f000f00ff00,0xf0c0f0c0f0c0f0c,0xf0f0f0f0c000c00,0xf0f0f0f0f0fffff,0xf0f0f0f0fff0fff,0xfff0fff0f000f00,0x333333ff333333ff,0x3f3f3f3f3f003f00,0x5f5f5f5f5f005f00,0x77007700ff00ff00,0xaaaaa0a0aaaaa0a0,0xaaaaaaaa88888888,0xaaaaaaff00000000,0xaaaaaaffaaaaaaff,0xafaaafaa00000000,0xf0f0f0f0f000f000,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0ffff,0xff00f000ff00f000,0xff0fff00ff0fff00,0xff0fff0fff0fff00,0xffa0ffa0ffa0ffa0,0xfff0f0f0fff0f0f0,0xfff0ff00fff0ff00,0xfff0fff0ff00ff00,0xfffafffafff0fff0,0xffff0000ffffff00,0xffff00ffffff00ff,0xffff3300ffff3300,0xffff5555ffff0000,0xffffaa00ffffaa00,0xffffcc00ffffcc00,0xfffff000fffff000,0xffffff00ff00ff00,0xffffffccffffffcc,0xffffffff00ff00ff,0xffffffff55555555,0xffffffffa0a0a0a0,0xffffffffaa00aa00,0xffffffffaaaa0000,0xffffffffc0c0c0c0,0xfffffffff000f000,0xfffffffff0f00000,0x50005000f000f00,0x5050505ffffffff,0xccc0c000ccc0c00,0xf0a0f0a0f000f00,0x11ff11ff33ff33ff,0x3333333333003300,0x50555055f0fff0ff,0x55505550fff0fff0,0x5555550055555500,0x55555555ff00ff00,0x555555ff555555ff,0x55ff5500ffffff00,0x55ff55ffff00ff00,0x5f5f5f5fff00ff00,0x5f5f5fff5f5f5fff,0x8c888c880c000c00,0xa0a0a000a0a0a000,0xa8a8a800a8a8a800,0xa8a8a8a0a8a8a8a0,0xaaaaa0a000000000,0xaaaaaa88aaaaaa88,0xaaaaaaa0aaaaaaa0,0xaaaaaaaaaaaaaa00,0xafafaf000f0f0f00,0xafafafaf0f000f00,0xcccccc88cccccc88,0xccccccc0ccccccc0,0xcccccccccccccc00,0xccccccccccffccff,0xeeeeeeee00000000,0xfafafafa00000000,0xfcfcfc00fcfcfc00,0xff00ff00aa00aa00,0xff00ff00f000f000,0xff55ff55ff00ff00,0xffa0ffa0ff00ff00,0xffaaffaa00000000,0xfff0fff000000000,0xfffcfffcfffcfffc,0xffff5500ffffff00,0xffffaa00ffff0000,0xffffaaaa00000000,0xffffaf00ffff0f00,0xfffff0f000000000,0xffffffaaffffffaa,0xffffffffffccffcc]
def p8u4d0 := pageBank E 12 1 9 #[0x1fc]
def p8u4d1 := pageBank E 11 10 14 #[p [0xfd,0x57c5fed6fb7decb,0xfb2eec7db4faebf3]]
def p8u4d2 := pageBank E 10 42 23 #[p [0x1026d6905fa9,0x20b75241f6a4817d,0x4902ea9203e5082b,0x73a82fe5505bcaa0,0xfb9540bf2a817655,0x1f4aa09f10001fa],p [0x282ff4505be8,0xa0fbd040bb3282f7,0x4505ae8a0f9d000b,0xfa080fa6201d6c60,0xbed0c16da183eb43,0x2f68605cd0413e3],p [0x8f98031,0x7b082de62059ec00,0xbfd041f73782ef4f,0x59e8205f9880b3b]]
def p8u4d3 := pageBank E 9 50 32 #[p [0x48141f2900240be9,0x82407c21024074a,0x543172000011f2,0x10541672002016f2,0x10540b32a81417f1,0xa81416f110540752,0x10541362a8240be1,0x3f20000057a],p [0x100c165a080c1f52,0x80c0bd2100c0b1a,0x80c0b92002013e2,0x24316a082416e2,0x1024166a08241f62,0x8240be210240b2a,0x481417e9481416e9,0x48141f6908240ba2],p [0x201f72083c1672,0x200bf2081416f2,0x1014163a08141f72,0x317a00200bb2,0x81416b208141f32,0x14313a00040bf2,0x80b3a002007d2,0xc315a080c16d2],0x60167a000416f2]
def p8u4d4 := pageBank E 8 14 38 #[p [0x1005,0x7dc40400c0bd101,0x902f850481416e,0x181205058a504814,0x1f610100902e8504,0x8141f21012050c4a,0x4008240be1004090,0x2ca4000200bf1010,0x505bc60a8240b21]]
def p9u3d0 := pageBank E 12 1 9 #[0x1fb]
def p9u3d1 := pageBank E 11 22 14 #[p [0x17ec57b9,0x7ee9fb5fe96fa7fe,0x9f7a2fe8bba1fe87,0xda4fe93eaafeabf2],p [0x27ef7,0xfb37edbfb0fec3f3]]
def p9u3d2 := pageBank E 10 146 26 #[p [0x936fa82,0x40be9010afc8019b,0xfa020ade85417f90,0x40afc86c2bf2060a,0xfc8342bf20037fcb,0x342bf2020afc8082,0xb72120afc8502bf2],p [0x303f680,0x7f90104fc80813,0x7a1404fa800dbfa0,0x902fe41013ea1b04,0xfa81813ea0d04fa8,0x413ea0104f88081,0x3ea0204da84813ea],p [0x201fe80,0x8077a1201f68000f,0xfa0305fe40c1ff90,0x302fe41007da1b01,0xf681807da0101f68,0x407d20316768080,0x7da0201d685007da],p [0x3b7e81,0xbba0d02ee8040b,0xba0102ec8143bbac,0xc02ee814393ac402,0xee8b40bba7602ee8,0x1007fa0601fe8340,0x7da0101fc80059fa],p [0x602ee83,0x40bfa0102fe8040b,0xf2050efe8003bfa0,0x667e8080bba0202,0xde8080b3a050e5e8,0x397a00627e8480,0xbba1402ee8005bfa],p [0x227e80,0x81f7a0052fe86c1f,0x7a0607de8341f7a0,0x107de8041f720f22,0x5e8481f7a1407de8,0x3d4b7a003ede8100,0xbfa1b02ee8180bfa],p [0x2efe80,0x147fa6505fc800cb,0xf20205be808167a6,0x805be84816fa1405,0xbe82d48fa5f05be9,0x7416fa0b51be9941,0x6f20407de8041ff2],p [0x43fe85,0x3f300537e81016,0xfa1b05be81816fa0,0xd05be80417f20105,0xbe80416f20205de8,0xd1fa1205fe8501,0x7fa00527e800bffa],p [0x357e80,0x145fa00047e81002,0xf30600bcc3402f31,0x300fcc0411f20004,0x7c80031fa0200dcc,0x8156b02065cc083,0x17a000c5e84803f3],0x34fe80111fa]
def p9u3d3 := pageBank E 9 203 35 #[p [0x1b04817520c0,0x902fa4341205f480,0x8240be90104817c2,0x12050efa4081205d,0x4810240b69020481,0x65212050e5a40000,0x1f90000011f9000,0xaa23e2000237dc80,0x81415b100009b972],p [0x104817e2040,0x902ce4001288f480,0x1b3ea0400825c4,0xc0104b883402097,0x10980413e2000022,0x7d4040104d880818,0x9b100009136a120,0x827c4020936f880,0x18a09b5020240be9],p [0x20600ea4040,0x308568500203e902,0xc0fda010181fa4,0x2801b68005603a,0xd0001007f9000300,0xff2000101fc40004,0x3fc800080779000,0x1ff2280104f880,0x26df9000018b7a],p [0x20183ef2000,0x707fe4100605fc80,0x80c0bf10001872f2,0x32376800061ee,0xd0200406d2060080,0xda4260101f480406,0x2c690014c07da000,0x1843b4040101d480,0x8062cad01028074a],p [0x1042f4040,0x30c5e4000618bc89,0x407d2000201ff4,0xd03f68000207f,0x90000050fa00000a,0xef40c0305be40058,0xb7c8100c1779003,0x400ff2000705fe40,0x4060ff88000c89f9],p [0x760081764000,0x237e8000669fc80,0x3dfa00019abf2,0x80101bc81802037,0x90680406d200008b,0x1e4000029fe80000,0x10fd0000c31f9020,0x80ee40002165e80,0x81403b5010300772],p [0x140081764000,0x416fe8001a2ded00,0xb403f2003b007e4,0x51aee81002055,0x9068040ab2910081,0x76402050eac8007e,0x5cd008143932050,0xe87274082d02ee83,0x45a05cd168040bb2],p [0x875e4000,0x1ff68080205b900,0x83b7a020081664,0x4050ece80814059,0x5010300b32060287,0x27402050e5c8003a,0x1cbd000080b3a000,0x3072f400010e5c80,0x2bd090040bb2],p [0x120083ee4280,0x107dc8000c7dbd00,0x1f4037200000d7f4,0x802fe41002057,0x9030040af2060081,0x5641a0102bc84c02,0x5d90024403f2010,0x4017e2000802fc40,0x40a1d79000fc0bda],p [0x82de4000,0x232dc808140b3501,0x301672006182cf4,0x45f059e808ba0b3,0xd011941672040083,0xce40001223c80000,0x60fd030041e720d0,0x83ce4260107dc80,0x41e4439001801f7a],p [0x49862d400b,0x60c5c8002408f900,0x50ff2000a023e4,0x1537c84c020b7,0x9010041672003400,0x5e4240105bc85002,0xb7900001877a002,0xf805e400022fde80,0xba017900008bb7a],p [0x3021e4000,0xd043c8001023f900,0x411f100000fbf4,0x49fa8000408b,0x9000095f6a000137,0xae4000a0c5a80018,0x18b9000087d7a000,0x124ed400025b5c80,0x218b9000f8317a],p [0x3e7e80000baf,0xd00000f1fa00003c,0x3d4000134bc80002,0x6a790000544f2000,0xa9fe40013047c80,0x223f90001010f2]]
def p9u3d4 := pageBank E 8 105 40 #[p [0x100ff9000004,0xff10000246be940,0x8240ae16008240a,0xe1d008240ae11048,0x143ae101f8240bc9,0x2008240b61200824,0xb212048143b2920,0x60240b210012240b,0x2910481439610048,0x7439690010240b29],p [0x2980406d20000f8,0x7d920080c585200,0x500c214a00600c21,0x520010f807594008,0xc0ed200009807d2,0x3df9002004,0x6f100300406f100,0x21f900100407,0x7100102807690010,0x3007710000082179],p [0x20040ef2006804,0xed20000004df200,0x7816f90010b016,0x790001a00ff90008,0xc88f100018007f9,0x81c1ff100001c,0x89f900000c6bf940,0x80c0af100080c39,0x710001e007d90008,0xc8cd200080c3cd2],p [0x4168040ab2d16804,0xa920001f007f900,0x48cf20000043c,0xf200080cd4f10001,0x4c02f20010045872,0x28216a000030,0x217200500c316900,0x600c317100004031,0x7900080c317101f0,0xc315900001cd3f9],p [0x10200b71001004,0x3a722008143a3200,0x12bc0b2960081438,0x3200401439710008,0x7438720030043872,0x2039710020b4,0x2f20068b402d200,0xb411f10008146a,0xb201f8040a921028,0x7438320000b46bba],p [0x117c0272001174,0x27200018002f203,0x41e720031f402,0x720000046af20000,0x447f100024411f1,0x20200af1003020,0xaf10068200af100,0x214ff10040143a,0xf101f8040ad20000,0x203af10000fc02d2],p [0x1f002f2,0x2e802f20001e0,0x2f200004c11f100,0xf8156a0000f819,0x720000096a720002,0xd430720000210ff1]]
def p9u3d5 := pageBank E 7 26 47 #[p [0x36be2,0xc00101bc40000,0x40e44788000080c6,0xaf1000780080da20,0x7c0a01d24000f8,0x1803a8800000043c,0xf10000005042d200,0xc085c4000100,0x20778800000004df,0x100001048d5c20fc,0x20902b06008240a,0x1d10801048743861],p [0x1035788001f8200a,0xd1000001f821a200,0x4080e9c4000203,0xa1c3880003020387,0x10000416821e2000,0x1a2d04344000b402,0x3559000001f00fb9]]
def p10u2d0 := pageBank E 12 1 9 #[0x1fa]
def p10u2d1 := pageBank E 11 33 17 #[p [0x9efd,0xcfea77f423fa12f,0xd1e7e853f4b5fa54,0xfd2e7e86bf45ffa5,0x1fd21fea5ff407f9],p [0x4fd,0xdfe81bf44ffa0df,0xd19fea87f403fa01,0xf9507e94bf405fa0,0x2bd3bfe8d3f42dfa],0x41fa]
def p10u2d2 := pageBank E 10 238 27 #[p [0x80ff20101f,0xc4062cfc94807f90,0x100ff20201de4680,0x3fc85807f90c80ff,0x20330fe42403fc8f,0x7f90a00ff20303,0xfe40007fc8008bf9],p [0x28807e40228d,0xe80c43fd00487f20,0x110ef4004d7e800f,0x1fd25c03f20125ef,0x4004afe84003fc81,0x7f90d80ff20601,0xfe41a03fc8cc07f9],p [0xd05bd400157,0xe800fafd05035ea0,0x167e40417fe80c2,0xffd0045ff20033bf,0x40217fe8042fbd06,0x45ff2002fbf40017,0x7e40c51fd001e5fa],p [0x2a007e4022a5,0xe80050f5018b9fa0,0x347f45c00fc8045,0xcbd00137fa0015ff,0x2040d7e80c1afd00,0xf7fa0d0cfd41a00,0xfc8041afd008357a],p [0x407f4060a7,0xe81a14fd05003fa0,0xa007e40065fe8041,0x4bd050e9f2001d3e,0x4062d7e8025af900,0x19ffa0116af40063,0xde800f8fd018a9fa],p [0x9007f41200f,0xc8004afd008257a0,0x9047b4061e7e81a3,0xcfd00109fa1e007e,0x4021e5e800c8bd00,0xf3fa0011ff2040a,0x7e82880fd00101fa],p [0x34bf41100f,0xc80411fd008237a1,0xa047b40064de8002,0x5f50002ff90204bf,0x4007cfe89612fd00,0x97fa0906f740609,0x7e81a12fd04867fa],p [0x105af40018f,0xe8007afd27803f20,0x127af4040cde8021,0x9f9001a1fa01066f,0x4003ffe800fdfd27,0x403f201276f40408,0xfe80c11fd03423da],p [0x8000af40069f,0xe8ee01f9008ef7a0,0x303f4007ffe8004,0xdfd0d0417a1a06ff,0x43400fc800bbfd00,0x167f2010d2f4040b,0x5e80085fd05803f2],p [0x106ef406015,0xe80427bd034057a0,0x10cef4a1015e8040,0x1bd00803725000af,0x402335e89402bd00,0x8157a0102ad4cb01,0x5e8040cbd0081972],p [0x2fff40010f,0xe8000efd008417a0,0x200af4020dfe8042,0x7fd00803f20119bf,0x402057a8000af500,0x819f200033e40229,0x5e80421bd038057a],p [0x19807e4a100f,0xc80224f927003f20,0xa3fe41300fc8023,0xaf912003f20093be,0x49600fc80208f880,0x1e9fa50007e40629,0x7e80086fd14803f2],p [0x2005f40600b,0xe81a017d04c03fa0,0x4ff401047e4000,0x8fc88003f202007e,0x40400bc83601f901,0x803f203005e42700,0xfc81a01f903402f2],p [0x306ff4060de,0xe80c1b7d0804ffa0,0x209ff40613fe80c2,0x77d00183fa000a7f,0x2007afe81a90f900,0x121f20689fb40040,0xfe80099fd00169f2],p [0xcafd01093fa0,0x127f4045cfe8086,0x4f9000c9f202082f,0x49f0dde8009fbd01,0x971fa0308bd40011,0x7a80c36f90006df2]]
def p10u2d3 := pageBank E 9 404 35 #[p [0x81ff2000,0x103fc4005007fc80,0xa00ef9000101ff2,0x203de4006807f,0xc800580ff9000c81,0xff2002b03fe40056,0x7bc801d40ff1000,0x3117f2000122fc40,0x445bc800508be9],p [0x140080fe2000,0x557e4100607fc80,0x80c0ff1001601ff2,0x2801fe40050037,0xc801840ff9001580,0xff2002b01de40040,0x7fc800100ff9000,0xd81f72000603fe40,0x1a07fc800cc0ff9],p [0x40c80ef2021,0x901fc4083203bc80,0x1fc07f90101987e2,0x8301fe4080661b,0xc802f007f9040900,0xff2004b01fe44802,0x3f88012807f9000,0x1ff2008401fe4f,0x203f8801e407d9],p [0x4a0100ef2040,0xa01de4081403b481,0x300779020600ee2,0x403085e4000410b,0xc8013407f9340080,0xfe2043401de4102c,0x3bc8021407f9160,0x80fe2041601de40,0x6203fc801e807d9],p [0x20080fe2040,0xa01fa4001403f481,0x3007f1000600fe2,0x2087e4000610f,0xc8000021f9021080,0xef21c0201de41804,0x3bc868080779021,0x980ef2040101de40,0x80203b88100c5979],p [0x60080fe20c0,0x101bc43402037880,0x89007f19c0080fe2,0x260101fc4007601f,0x88080c58f1004100,0xff2005301fe4010c,0x3fca900407f1001,0x80ff2000e01fe40,0x84003bc820080779],p [0x191bf2082,0x1de4184403f480,0x8807e9061b00fe2,0x3601fc4000c1ef,0xc8000c3df9000007,0xbf2008101fe41002,0x37c8300406f9000,0x980ff2400101fc41,0x203f88200406f1],p [0x10baf2001,0x9177c4000058fc80,0x1abf90628805e4,0x51047c41802437,0x90010c11f1020090,0xee4009a00fc80000,0x1f90025403f2000,0x12567400ca01fe41,0x9203fc8219007f1],p [0x1166e4080,0x117bc818022f7900,0x4c5ff20067005e4,0x40117dc808142fb,0x5010305f72040c8b,0xee4041917dc800fe,0x2ff9002f803f2000,0x20bbf20006177e40,0x22ef8800085df9],p [0x1a0b007c4041,0xa0b5a800621af500,0x1055fa00030ab74,0x2a19fa8005401f,0x90000855ba00010a,0xa74002a0b7a80000,0x40fc8a06803e2000,0x2167e400062cfc80,0x72f900008b3f2],p [0x315ff2000,0x12bfc4000457bc80,0xddf900021edf4,0x63dbe801021af,0x50206802f2060d00,0x5e400023dde80834,0x33b5010680372000,0x13cef4041a055a80,0x8340cb9020682d6a],p [0x11d2e40c0,0x12d3c8019e017901,0x4b5720063806e4,0x15e818a8017,0x90015011f1000314,0x3d4005000f880004,0x50b50317002f2006,0x8805e4045c00dc80,0x13601f900009373a],p [0x2a3f2000,0x623fe4001a47fc80,0x48ff1000111ef2,0x6403e8002808f,0xc8205002f2060a00,0x5e41a1400bc85002,0x8f880009017a020,0xa006e4001439fc80,0xc74f900000e7f2],p [0x409005e4961,0x200bc80096017903,0x4802f20d09005e4,0xc200fc8480208f,0x8810480372002584,0x7b4241100f481878,0x179068f002f2004,0x2005e4043c00dc80,0x19001b9001e403f2],p [0x208832e4004,0xd08f68d02201e900,0x32403720002097d4,0x612fa8004a01f,0x1000084bea000109,0x6d400040bfe4000c,0x17fc800042ff1000,0x105ff200020bde40,0x55f48004811f9],p [0xc823e200d,0xbc8002222f502,0x4402f20608805e4,0x1a1100b4801a4017,0x90003823fa040104,0x6f4041100fc80022,0xaf501084237a0e0,0x1046f41a0208d680,0x82201b901044156a],p [0x205032c4040,0xc725c80004edb500,0x34c02f2023b806e4,0xc000fc8009a017,0x9002ec03f2000039,0xfe4000259dc8102c,0x1390021402f2000,0x20c6f4003100fc80,0xf401f9020043272],p [0x13bad4000,0x274dc8001c0ab501,0x6c156a021382ad4,0x40a00d8808cc0ab,0x500128156a024c02,0xad40002745c8001c,0xcb90106c1972021,0x3832e400020fdc80,0x8cc0cb9001281972],p [0x12d2e4000,0x2045e43804013901,0x6c03720601004e4,0x42700dc83404013,0x9010051f72020980,0x6e404011d5c80890,0x1b9010049d72024,0xb006e40401045c40,0x8cc01b900008c779],p [0x118ff2000,0x4055a8004e0af500,0x2803e2000102ad4,0x4065c800001ff,0x900008197200013b,0xed40002755c8001c,0x213d00008456a000,0x10dae4000214de40,0x490b900009333a],p [0x1300823e2001,0x3047c4041023f880,0x447f10024023e2,0x11c7c4009c08f,0x88000515f1062900,0x5e4008600bc8017e,0x1f900008c972000,0x2084f4000214fe40,0x1c0179020080272],p [0x8e7e2084,0x800bc81890017900,0x3402f200009afe2,0xc01273c800fc01f,0x90017803d20000a3,0x7e20c9600bc80128,0x1f90200410f1060,0x821e21a01043c40,0x4106f788009011f1],p [0x19007e4000,0x400bc818028f7900,0x3f003720000a2fe2,0x81300bc8000c017,0x90304c02f20d0980,0x5e4263000f880060,0x1f10200474f2060,0x8e9e400241d7c80,0x263af9003dc03f2],p [0x24807e4082,0x9c81092017902,0x2e402f2004f806e4,0x2200f881836017,0x9032e002f2061100,0x5c4082700bc8184e,0x1790030403f2000,0x8a7e2008100fc80,0x13201f9020044872],p [0x1388bd40c2,0x7113a8184e367900,0x8053f900020a7f2,0x614fe4000c297,0xc80000adf9000980,0x7e40013047e40002,0x23fc8001810f9000,0x6821f20001047c40,0x1023fc8000047f9],p [0x22b3f2000656fe40,0x3622f5020804e7a]]
def p10u2d4 := pageBank E 8 356 40 #[p [0x20640f79000864,0xff10001300ff900,0x20ac0f790158040f,0xf10000f40fe90260,0xac0f790158040f71,0x158f40f690021d4,0xff10002dc0ff100,0xa0ebf10000a0ea,0xf10030048af10010,0x48b7100a0048be1],p [0x840ff9000038,0xff90020080f7900,0x10040ff10000280f,0xe90000300ff10010,0x840f790070080f79,0x10040f71001028,0xf690010300f7100,0x1340ff901a0040f,0xf10020580f7900b0,0x40ff10000c40fb9],p [0x20040ff1002004,0xef10030040ef100,0x68040ef10008900f,0xf104e0040ff10000,0x9803f10000980ff1,0x4df1000248,0xfe900016c0ff100,0x20a00ef90140040e,0xf10260a00ef90142,0x480ee901416c0ef1],p [0x1416c06f10000a0,0x3cf90009840ff100,0x20c0ff900000021,0xf901580407710158,0xf407690000ac2179,0x21240fb9002190,0xff10020800f7900,0x880fe90000d80f,0xf10020040ef90000,0x4df90100040ff1],p [0x2580406f1000010,0xff90000040ff100,0x157f904200406,0xf103c80407d10000,0x555f10001180ff9,0x40080c0ef1000098,0x7f10008b00ef100,0x2080ff900014c0f,0xb90000003df90140,0x406f101424806e9],p [0x282169001030,0x2171000030217900,0x30217102680406,0xf140b00406710428,0x406f10000582179,0x20c40779018804,0x7f103d00407d140,0x864067100006421,0x7904180406f105e0,0x407f140900406f1],p [0x20080c5871000008,0x2179007028076920,0x5004076102502807,0x6924c02807490070,0x30077100107c0771,0x250300771205030,0x76100500c216900,0x600c217100008421,0x7900100421710010,0x2821690000282179],p [0x2030077100007c,0x7f1001030077100,0x2821e900003021,0xf100008021790000,0x421f10000088379,0x70840679001088,0x7690010d8077100,0x83d79e0100406,0x716010040671d010,0x406710010ec0371],p [0x30ec02f10000ec,0x49f100013c03f100,0x13c03b100004c77,0xf10000051de10410,0x406f102980406f1,0x4300406f1000000,0x83f9002084067900,0x700406f140100406,0x7100202807690050,0x407e10010280769],p [0x4100040671424804,0x6f100080c8cf101,0x100407e10000043d,0xf161100406e10030,0x43cf100080c3cf1,0x43cf1400890,0x67101900407f100,0x200406f100300406,0xf101800407e10000,0x5aff10020ec02f1],p [0x10305d71000008,0xe3790020645d7100,0x10645d710001fc5d,0xf1000010b1f90000,0x4b1f1000064b1f1,0x314410f100310c,0x10f100110c117100,0x26811f10002f407,0xf90000883de90000,0xd83df10000043cf9],p [0x1081f90000cc,0x81e900000481f100,0x5881e9000010e4,0xf2000018e4f20000,0x8e572001028b362,0x9cb72000001,0x63f90020045cf100,0x30045cf100004c5d,0xf1000000e3f90010,0x45d710010285d69],p [0x1004af71000004,0xddf1000008dd3940,0xd05802620020c435,0x6a01886803e20020,0xa802f20030a802b2,0x10a8672a0010a8,0x3320010a8152a00,0x10a819320020a82d,0x6a01505803e20010,0xa82d2a000000cfea],p [0x4abe1000008,0xab6900030811f100,0x5b7f102584402,0xd200000551f10030,0x48ef10068048ef1,0x10048f71000018,0xe6f2000008e77200,0x315010f100314002,0xe200014011e10000,0x161f9003004aef1],p [0x15df9002004,0x2ef10030042ef100,0x382ff90020082f,0x790010042ff10000,0x282fe90000006ff9,0x10842f79007008,0x2f790010042f7100,0x10282f690010302f,0x710000086f790000,0x6f79000018abe9],p [0xd010440252007044,0x156a208828036200,0x704419720010443f,0x7202684402d20020,0x9402e200309402e2,0x20084b6a001094,0x3e20010844b6a00,0x70084b6a00109403,0x62000008cf6a0010,0x9419620000882fe9],p [0x10051571001004,0xc771001028536900,0x70280262001028c7,0x69001029cd620010,0x3053710000383e72,0x1030c771001031,0xc5710020c4027200,0x6447f100704402,0xf240104402720070,0x84227ae010440272],p [0x103e72000008,0xd979001004537100,0x100517710010c003,0x6200100473710010,0x4d7710011f80332,0x11780352001005,0x1b71001250033200,0x104c117100100447,0x7100112011710010,0x471710011381171],p [0x7d804477100004c,0x47f100212010f100,0x312010f100200470,0xf100300470f10000,0x9071f100004c71f1,0x313810f10001f8,0x11f100013847f100,0x17811d100300514,0xf1000000d9f90000,0x2853e90020280262],p [0x63004107107b004,0x10f1002090107100,0xc811f100000447,0xf100204c10f10030,0x4c10f100684c10f1,0x9820def10098c0,0x11e10000c011e100,0x4c11f100200446,0xf100680446f10030,0x446f100009047f1],p [0xc075e2002004,0x72f100300472f100,0x9073f100004c73,0xf1000004e1f10020,0x4d6f1003004d6f1,0x5a9f1003178,0x2d20030051af100,0x565f100000519,0xd100325002b20000,0x5b1f1000005baf1],p [0x308852e90030d8,0x52f1000018c4f900,0x80adf9000010ad,0xf900200558f10030,0x55af100200452f1,0x300452f1000004,0xadf10020c8027200,0x300516f10030c002,0xe20068c002e20020,0x9074720000c875f2],p [0x1153,0xf900208052790000,0x8853e9000000c5f9]]
def p10u2d5 := pageBank E 7 155 43 #[p [0x4d0081de21,0x2c01039c4001062,0x79c80188040fb10,0x8010c81ce2009801,0x3bc420ac0207388,0x20f40f69003d00,0x81fc3305601039c4,0x5626b880260f,0x40f69563d0081ec2,0x8b703bc400000,0x26f880000a04cf1],p [0x42d81de20,0x985b03bc4001042,0x73c80070040ef10,0x8020081ce200080a,0x3da400280207f08,0x20300f7100000f,0x81fe2001c21039e4,0x7008020738800000,0x84d71000e0501ed2,0x8140103d8400381,0x807b8800107c0f71],p [0x130b1e20,0x1040103bc4000002,0x1e78800016c3cf10,0x830081de200003d,0x85a420800207388,0x4248040eb1080112,0x1ce200080103bc4,0x104c0778800001,0x4cf1000003099e2,0xd133c400004,0xc4fd88000099c7e1],p [0x75806e20,0x44f00cc4000802,0x8eb0800002883691,0xc0a0080cc200000a,0x85a400001841b88,0x707c0671000006,0x42e200140108584,0x2601410a4800503,0x216100000f842e2,0x106201019c400000,0x2ab7880009180ef1],p [0x2200879c21,0x6401019c40001d8,0x17880020ec48710,0x190efe2000c4f,0xac400a09e01588,0x7f13c0331000018,0xefc2000c0147384,0x24178840500,0x4066100040f80ce2,0x21209e400080,0x2413880010043c71],p [0x600955c20,0x4012ad840018a0,0x870800000560f10,0x2009ba6210621a,0x98820a82c01310,0x200480f100040b,0x102d2002c0120784,0x2b178800002,0x8e3690000061c6e2,0x8012c3c400103,0x258b8805e80406f1],p [0x10bf20,0x1c010bbc4200802,0x1738800000885790,0xe1085cf2380401,0xb9c400381417b48,0x2050042f61000e06,0x5ee200041f0bdc4,0x4237bc800100,0x46f710000050ded2,0xc1bdc400000,0x237b880000ddad69],p [0x200a32a20,0x430045840008fc,0x898800117811510,0x51b2d200000c,0x365c470441401310,0x70443e72080212,0x804c4001c21129a8,0x70084a0131000003,0x8cf6a000233806c4,0x1c250658800084,0xa1fb100000055cf1],p [0x180e7c20,0x801383c4000048,0x70f8800300518d10,0x419020e2018c13,0x41c400186008708,0x68c010e1000412,0x8ce200003011f84,0x1048383880000c,0x871f10000180e3c2,0xc5e0434400000,0x2dfb880010056531],p [0x22,0x313a400006c62788,0x2080ac79000400,0xaa5e2000001313c4,0x10025678800000,0x5c0f10004190e8e4,0x170bc400104,0x8393880000c873f1]]
def p10u2d6 := pageBank E 6 24 43 #[p [0x510ad23,0x814010b984000018,0x42b8800707c2e710,0xf8dee2102c01,0x201840010643b388,0x5004826100000f,0x904e210140103984,0x103e07388e0500,0x40e61000e0f81ce2,0x106201038c420f40,0x20730cc1e8040e61],p [0x419,0xe4e2000824381c4,0x10643838800719,0xc0262000e1287cc4,0x1213c400004,0x2423c80010048471]]
def p10u2d7 := pageBank E 5 2 31 #[0x28024230807c8471]
namespace Cp8u4d4
def R := chunk B p8u4d4 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x4,0x1e41079079e41061,0x4980410410418526,0x1041061c0830180,0x820b4c1041ed8286,0x70820820820c3082,0x820a8410618756c,0x104106b60820820e,0x808208208308a082,0x838101820c38d00,0x8083021281010601,0x250201101180000c,0x220c410610c6218c,0x4240786134924801,0x106021094080830,0x9281008808c0010,0xc95b909a043219a1,0xc21e60a2c92483b8,0x610c62083086310,0xc6212039b09a4924] := by decide +kernel
theorem a1 : R 8 6 (p [0x820,0xd6c1041041018381,0x4104106110f2082,0x820820c1d830830,0xc25ff0c22c292608,0x30c25ff082930418,0x6107030830830c00,0x808300084a040418,0x4940880c0460008,0x64adc84d02190cd0,0xe10f30516440c920,0xee02083a820ea083,0xab4f404104104184,0x5041041c0ea08308,0x38104106b6082080,0xc1c0820820830887,0x9041041041060ec1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d4
namespace Cp8u4d3
def R := chunk B p8u4d3 p8u4d4 14 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem a0 : Q 0 [0x6104318830863,0x10c6212039a69a49,0x24ad93792d55dd29,0xf2580392d9a6260c,0x841f64ad83010603,0xac98d0080e192b72,0x134410c86430cce8,0x87982c1649249200,0xbc83b90905a60eba,0x93782082082083ab,0x4c21c1e6180b4c1d,0x416983a82d305a70,0xcae24c1041041d41,0xf61441041d41d610,0x41d41d61c01fb460,0xfa082082082080c1,0xc082030410182282,0x82083810418743a,0xb636f2b5ef9594ff,0xab4feaadd89a4964,0x6682c80cd019ac8,0x2086c801dad7d237,0xf4803bab4f4b0e98,0x98039083144a4410,0x9068e4534803c104,0x109f423c62280c53,0x351cc258e60a2894,0x8aec90984ca61292,0xa94b12a125284105,0x104109200490c909,0xb2c9a0b24364c2d2,0x4b2084ab20334066,0xb20821b20076f3a4,0xf74b2eaae961d313] := by decide +kernel
theorem a1 : Q 8 [0x34da6d303,0x769b4da7db018cd2,0x6d369b4da7dbf453,0xd26d369f6da63369,0xfbe8a7c6dd02ff40,0x1c8418a201388212,0xd1c8a6901f82082,0x13e8478c45018a66,0xa3984b1c8a051291,0x5d92130994c24107,0x904141820c341041,0x41820820c2082082,0xe04106480a4d6fd,0x2678e55e6ffafcf5,0x59a1b0410410506,0x820e0410182080c,0x1141041041c0820e,0x7035b587959abca,0xcabfd5a7f556eb0c,0x1041041041018300,0x2082082085790410,0x418450418080e186,0x3d19c7faaafeaf7f,0xa37fe9ee989a4aa5,0x2c4a8415a9a52841,0x5104109200489b9,0x21301707734164ec,0xc9641041e4107906,0x41041041840208,0x20c22820c20c3077,0xa9c7ea4dfe8dbeab,0x5fabcc7713007704,0x1040ae104102b36d,0x31b248698f80783b,0xba36e6eccd21930b] := by decide +kernel
theorem a2 : Q 16 [0x410,0x79041e4180104104,0x1061008208308a08,0x301e61075397d413,0xfd587d56bf5798ed,0x860823b041d41061,0xa010410410610a82,0x820c2010648646c,0xf3c11c0dc0678e03,0x7f0184c90d80404,0x1810940808300928,0x1008808c001015e0,0x238a55f017e32061,0x1062083086310c62,0x1203c309a4924ad8,0x2792c0bdd2af2580,0x392d9a5860c841f6,0x4ad8326057041066,0x340203864adc84d1,0x4321874333a21e6,0xb0592494c92483b,0x90905a60eba82782,0x82082083ab4c21c,0x1e6180b4c1d41698,0x2d304060b4e195c4,0x982082083a83ec28,0x82083a83ae075075,0x75841da307d05a6,0xd6c104104704104,0x1018203d016983e8,0x2d305a60fa0fb0ca,0xe52930af04104104,0x60fb0c041040608,0xf020fa0fb0ede92,0xd860fa083c820f20,0x830a4c020820820c,0x29300820830e0418,0x64052656e9303701,0x9bfea07fab204e1b] := by decide +kernel
theorem a3 : Q 24 [0x5a6082d30,0x4105420820820830,0xc208208308208281,0x69a07b6befdb15f6,0x9ac3b4c6dfd79d6d,0x560835b04104060a,0x19c20820820830c3,0xc820820a04105428,0x18d9f3a039c380cf,0x1c06c5e0309a4c17,0x830c26de2c29260,0x830c26df08293041,0x84187030830830c4,0x2be901e12af8419c,0x566186186136f874,0x2a186370c31b8458,0x524c070c2b28742a,0x1583bc57f1547959,0x57caca7dd6656ab0,0x4169820820306114,0xf84104104106114f,0x8410410618410618,0x50229e2be29e70ed,0x337f6983b80d9758,0x2d2552962542aa84,0x94a1041441052440,0x13b3241fc17c0fcd,0xf9921b2616082082,0x8ec104180104104,0x1042bc820820c228,0x20c04070c31e8ce5,0xfd02ff4d5fd1bff4,0xf74b0c01dc104102,0xb841040aed84c6c9,0x2a7cc869e782b95b,0xbab7e6eccd21921b] := by decide +kernel
theorem a4 : Q 32 [0x430c30c30a1,0x9c50f30c30c28550,0x80e185650ad0b4da,0x7ab708ccfde562bf,0x1b2b78d83bb2c869,0x364105a60820f6c1,0x4338410410410618,0x410410502082a1d5,0xb0453cfdda670ed3,0x376985bf2c26936,0x41041041ad82083a,0x20820820c228208,0x20e04060838101a4,0x3b2fd547f40bfd55,0x7f4f64b6402020c0,0x84a0404180494080,0x402060008cb9cb15,0xd7009e00b8184110,0x620c218c43188480,0xe6c2692492b6cb25,0x8f7baeb2580f92cd,0x749ec10790414182,0x83cf6e1a0820a0c,0x1041061041041070,0x20830c912636e936,0x2f067077d7e7a82c,0xd85820820835b041,0x5420820820830f2,0xd30410414080c105,0x20340a43afbfaa8,0xfe9abfabdfe9ee56,0xab861adc30c30a85,0x43cc30c308b0a879,0x8615943b42d369a4,0x9e199f38af8afc6d,0x6fe3636ee90d260b] := by decide +kernel
theorem a5 : Q 40 [0x411d820ea0,0x820ebdb868041041,0x41842a082083080,0x4180c91b31f06f0b,0x701b1780c1fc0613,0x26170c30c30c2a12,0xa1d618618545080e,0x18742a1da169b4f1,0xb8b3cfde567cf2b3,0xcf9598f9a438d84c,0x2020c0421281010,0x6012502011011800,0x2007c06f1419e02f,0xc66192b721340864,0x3219843cc1459248,0x4190773167a22bf8,0x15f007c641041d41,0x75041d5a7a02082,0x820c22820820c20,0x820e075c080d97e8,0xaf80c13c064dfabc,0xeb6c820835b04104,0x60e041041041844,0x3c82082082083076,0xc259e0a038208e0,0x837c641041041041,0x1d83002082082085,0x7904104184504180,0x80e0203d18d3fa3d,0xfe8e3fac3f62749e,0xc1079041e41041e7,0xb70a4c020820820c,0x29300820830e0418,0x6405260ee930b701,0x83bea07fab202f0b] := by decide +kernel
theorem a6 : R 48 2 (p [0x410410410,0x7969c30820820820,0xc30820820b4e1041,0x5a68169ecd365b4,0xd7dda672ed338fd5,0xe7a33d803b820820,0x5708208159b698d9,0x249cf268d7b2c35d,0xd0cf3425cd137259]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 50 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x72091e81de0182,0x66a3984ea43e0900,0x7704104242b84104,0x742b34d09c6c9098,0x4c2612482b9a4be0,0x6e32ee91f9bb3351,0x7cf209faf3af3af2,0x932407cebcebccac,0x9d407a80e36eebaa,0x4f5499a08e34e95e,0x5ed0fab2d71a76f,0x71a721c2cd6031d8,0xf501ea031a7d4d2,0x407efbe80f59592e,0x30180c06038d98c0,0x60334071b3497d2b,0xde3d9ff56d6fab70,0x7d584ca66b007210,0x62882522120d1c8a,0x6903f8208213e8d7,0x8c45018a66a299a8,0xe60b05948aec9099,0x4c261206e05e7378,0xf159df9cc05ce6cf,0x3c80f9d79d473f94,0x99baf3af3af29336,0xfa7501ea038dbbae,0xa9325a4f51976872,0xaf67fd59dfe2dddf,0x16c9acd7cf3aa0f5,0xe751cfe4de75f409,0xf5e75e527cebeebc,0xbbeebaa4cd499a47,0xe5ae55ed6e77e77f,0x8b6efc582d766b55,0x52dca6aa4b8d5255,0x2de203e4aa4aa4aa,0x6e24ab4aa49a696c,0x92766dee53707017,0x7775db7794c36533,0x5aaa96e535525524,0x3d52de200e4aa4a,0xa4aa6e24e24aa49a,0x696c92516432984d,0x965760b2986ca66b] := by decide +kernel
theorem a1 : Q 8 [0x124b212a0,0xb20334066b2082cb,0x2007617f4867d214,0xee833d203f48038e,0x4123d03bc0304c24,0xd0c71ccd47200ee0,0x8208485708208e85,0x70c2138d92130925,0xc709849a9de13e7a,0xeefccdd99a8be790,0xbfd79d79d7949920,0x3e75e75e656480f9,0x1f31b775d4dd487,0xd27a8d3a5b84b9eb,0xeadafc69dbdc69c8,0x61b0d80c7603d406,0x16fa80f534901fa0,0x3d7df6564b8c0603,0x180e36630180cd0,0x1c6cd4ef4b708f07,0xfd5a73eadc1f5613,0x2986c01c8418a205,0x7882120d1c8a690a,0x78208213e8d78c45,0x18a66a3984b1c8a,0x512915d92130994,0xc2427c25ce611e2b,0x3cf3980b9cd9e790,0x1f3a843f3af29337,0x5e75e75e5266df48,0xf901f31b775d527,0xa92f53d73d72af07,0xfd5a4fe2dddf16c8,0x3b86f9e7541ea0df,0xcebc9bcebe833ebc,0xebca4f9d79f7977d,0xd75375375f9b5f95,0x7a739e7a4fe2dbbf,0x160b5d86d24b2080,0xcd6406680cd64104,0x30c00ec13e905fa4,0xfdd027a407e9007] := by decide +kernel
theorem a2 : Q 16 [0x20f208283041868,0x2082830410418410,0x41041c0820c32449,0x883a4c3dc3bc37f5,0x6fd445cd00f0410,0x4104105060e04101,0x82080c1141041041,0xc0820c3b035b0ff9,0x5887cac39fd067f4,0x9dd00785a70a4e1,0xf61adc2d385a70a4,0xe3620f0b4f3b0eb0,0xc35b86186150a49c,0x3cc30c308b0a761e,0x61856493875d0a49,0xc3aa4c73d24f1a33,0x1df27f27f8dfce36,0x47eea2da6d30ff69,0xb4da6d3edb4c9bd2,0x6d369b4da7eb4e56,0x9369b4fb60326f69,0x80da63369bcf8cc0,0x6c9ea0e4fe4fe92e,0xd7e92e5afab2182c,0x1603ad80f50187be,0xa03d46693f7d01eb,0xeeb2b498e780c060,0x3018cc0603018cc0,0x633018efa83a93a5,0x3ead39f56d6fab09,0x95782e186169c291,0xf0c30877c22c2927,0x9b0b4e195cac39e,0x18618542927e9b7c,0x3ec2d386570b4e16,0x98aec20386142a49,0xc3e8b0a49c3aa958,0xa693f93fd2d49c89,0xcf3c89cefc56cb4d,0xa6d369b4c37da603,0x699379ad369b4da7,0xdb69937c9fcada6d,0x3ed80c9be5603699,0x37b4f10193f93fca,0x7a539d7a4f9d79df,0xead97582d2552962,0x5424a50820a20829,0x220090c7242dc2bc,0x21cd06f2435c900f] := by decide +kernel
theorem a3 : Q 24 [0x1908,0x3ec95b06020cc2ce,0xcc6804070c95b90,0x9a20864321866744,0x3cc160b249249299,0x772138fbd127fc1,0x3f80dc16983aea2b,0xe0820820820ead31,0xa70798602d307505,0xa60ea0b4c169c32b,0x89304104107507d8,0x5104107507584107,0x5075c0ebb460fa03,0x3efc993f80c25c06,0x5ecb64169835b04,0x10410455c1040608,0xf405a60fa0fa0fa,0xb4c169c32b94a4c,0x73c10410410183ec,0x301041f41f702080,0xc101e077a4b14f07,0xd3ef3efc9a93e4c2,0x3f26f1e736410790,0x41e4106149804104,0x1041852601041061,0xc0830c8624c4fd26,0x26e030dfd421f514,0x712700f85a70a4e1,0x69c29385a70b4e14,0x9c6c4fe169a19c01,0xc30c30c30a19c493,0x87986186142a49c2,0x38615924e1d5429,0x270ea931cfd5b875,0x198ebcac9fe367af,0x1b19765a2da6d369,0xb4da6d3edb27ea4d,0xe9369b4da6d3edfa,0x4df2b69b4fb60326,0xf69f6da63369bcfa,0xd3fac9ea2e75e4fe,0x92e7ae92ed0ecb21,0xb2d969b4da6d3698,0x9bb4fb60319a4da6,0xd369b4fb7e937a4d,0xa6d3f7d19b4fb6d3,0x19b4dd12ff475d45,0xcebd29cebc1fcebd,0x9ff96132af6401c8,0x418a20824e2120d1,0xc8a6911f8208213e,0x8d78c45018a66a29,0x9a8e60a28948aec9,0x994c2612cb659cf,0x962b759cc1dce66b] := by decide +kernel
theorem a4 : Q 32 [0x770,0x41040ae104102b36,0xd31b24939e4d1771,0x6713f7441cd0c734,0x11c900f041079041,0xe418010410410610,0x8208308a0830830,0x1e7518fd457fd0ff,0xd42ff504f1d8038e,0x4123d03bc0304cd4,0x73093461c7200ee0,0x8208485708208e85,0x66c2138d92130984,0xc249719a1365b2dd,0x59a1b36160823b0,0x41d41061a0104104,0x10610a820820c201,0x603246c5dc55c4d,0xc061ee030b7018bf,0x9201f0b4e1d1c2d3,0x8637080e169c31b9,0x58bbc2d3cecd6186,0x1861854254ae1d61,0x86185451b84070c3,0xa151b8407a151b84,0x71b1a7c6e34fbc7,0x5e563bf2b4ef9592,0xf9a8b69b4da6d369,0xb4fb7a90f937c6da,0x6d369b4fb7a937ca,0xda6d301b4e36d301,0xb4f169a4bba033ef,0x5173af5073af4b73,0xaf4af1a72184c260,0x10106042502020c0,0x24a0402010300041,0x6782ae2877c0af82,0xde06104418830863,0x10c6212039b09a49,0x24ad8af92c4bdd0e,0x72585392c0fe9007] := by decide +kernel
theorem a5 : R 40 2 (p [0x92a94b12a,0x1056a694a1041441,0x424801208e48bf8,0xb78a39a22e486b92,0x1e08208208208ec,0x1801041041042bc8,0x20820c22820c0407,0x101e8c63fd12ff4,0x43fd0cff417e9007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 42 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : Q 0 [0xe4,0x123d03bc0304cd47,0x309344fc7200ee08,0x208485708208e856,0x6c2138d92130984c,0x249719a23e1fe1be,0xe8579a0ee681ff3c,0x89bebcebcebca4c9,0x1f3af3af32b2750,0x180f98dbbaea93d4,0xdd477c59c45c3dc3,0x5f5614e2ce0de2ce,0x6e25e00e031d80f,0x501ea03127d4d240,0x7efbe80f59592e30,0x180c06038d98c060,0x33406680c47c45c3,0xbc33f5613fab067d,0x581794c01c01c841,0x8a20821e2120d1c8,0xa691078208213e8b,0x78c45018a66a299a,0x8e60a28948aec909,0x94c26121fe1ee730,0xef1584b9cc17ce60,0x4fcf203e75e750e7,0xe5266ebcebcebca4,0xccbe9d40603e636e,0xebaa4c9693d437c3,0x5c9bc33f5611f8b0,0x57c580f863803f3c,0xea83d79d42ff9379,0xd7d0b7d79d7949f3,0xafbaf2efbaea9334,0xdd42bc29c9bc27c2,0x5c23f1609f8b0175,0xd803aaa96e535524,0x21d52552de20fe4a,0xa4aa4aa6e24ab4aa,0x696cd2d92483b837,0x94c19c17c15d7609,0xe5300f29803aaa96,0xe535525525c6a96f,0x1047255255255371,0x27125524d24d2490,0x3f0372981781380f,0xaec05ca601e53007] := by decide +kernel
theorem a1 : R 8 2 (p [0x92a94b12a12528,0x4105104109200489,0xf9224e21e1ce685f,0x9210e48a7a496410,0x956406680cd64104,0x36400ec4de9147a4,0x41dd0b7a41fe9047]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d1
namespace Cp8u4d0
def R := chunk B p8u4d0 p8u4d1 10 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem a0 : R 0 1 (p [0xaaa5b9,0x4d54954904f54b78,0x82392a92a92a9b89,0x3892a9269a5b2490,0x3f0372981781380f,0xaec05ca601e53007]) = true := by decide +kernel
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
theorem a0 : Q 0 [0x6d40a050381b502,0x8140805248151241,0x83822022102a01,0x10601250201101c,0x300049011b441c90,0x104104110104980c] := by decide +kernel
theorem a1 : Q 8 [0x102a,0x28502a0201d08040,0xd09c7c18140a0442,0x836a05210c20da8,0x1408841c0a056408] := by decide +kernel
theorem a2 : Q 16 [0x903f84105104109,0x1580008488600ff0,0x8208208220209321,0x8082082101124925,0x9550a4828dde71e7,0x1e8de00e8de43481] := by decide +kernel
theorem a3 : R 24 2 (p [0x107,0x440242056104094,0x24a040220206000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 26 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x830230d0001,0x27082018000041e0,0x83820078c220c441,0x884a4f6c26924920,0x33007806480c1a68,0x839248020c511062,0x805063863109498,0xa05105924900c220,0xc410610c6218c078,0x6d3492480820dcc1,0x410070602082082,0x888384190830820,0x820820803c041041,0x12104126420c20c8,0x611062083086310,0xc621203c309a4924] := by decide +kernel
theorem a1 : Q 8 [0xc0e880b,0xd2405e0e0740e2d2,0xe042d28208390234,0x1809c01007c20107,0x80342202054000,0x830200fa04041c,0x212810088086bf0,0x848010601fd,0xac20806000008083,0x10d4080830092803,0xa804404608de0012,0x400f80803810c866,0x8220e0a2c0179248,0x814401708101060,0x1250201060386000] := by decide +kernel
theorem a2 : Q 16 [0x1041c2823c,0x586781081c902341,0x6c0673332ad041d8,0x280817a06482496e,0x720f61411d60410,0xb03903b61b6141b6,0x214104514214660e,0x4811a0b760720f0a,0x7b581b6db5607207,0x6c36d68a0db6a141,0x140628a281fa1411,0x50228a08145168a0,0xdb6a141140628a28,0x1ba141150228a081,0x4516836e408228a0,0x7e28a06e0e4811b0] := by decide +kernel
theorem a3 : Q 24 [0x4107030c28,0xf0bae1758291e09,0xb8b6b16036a1418,0x8a2a060281d0110,0xa6d360830837b227,0x148fc52971575c53,0xd8aab4d82082083a,0xf64ae28e78afde29,0xa78a07e282ba6c10,0x4104106f64ae291f,0x8a52e2c578a06e28,0x27db81b56828a0ae,0x28a09e81c0a07604,0x42082089782dd6a3,0xe0b02f6970410410,0x6104106192f8447e,0x192707e60c9be027] := by decide +kernel
theorem a4 : Q 32 [0xe1c201,0xbe104420006f1080,0x4000cf818517e182,0x23bc2c833a3be061,0x1cf0616971010410,0x526082c838104107,0x604104187020820c,0x4480e1417d03810,0x540503a02214dec0,0x820c20e11f75baf2,0x8fe5d7cce05e0410,0x41841bdb438aeb15,0x23c52171411c505f] := by decide +kernel
theorem a5 : Q 40 [0xa4887c3,0x1cf05b5f89fb2082,0x820820832105c21,0x385d60a378331f99,0x40a8920810c04c52,0x7e05838700fe2c20,0x8841108861841041,0x4516104191c8c11,0x2304086184104104,0x51410486810814a4,0x70c3927a0a689b42,0xde01de1db2d0eb3,0x6db42603be044072] := by decide +kernel
theorem a6 : Q 48 [0xda8140a0748,0xde62e6c5558afde2,0xc4c52df06d40a050,0x2246f317362aac53,0x8f1626296f8b0c8e,0x462d161144061145,0x850a282bc15022c1,0x4586314586472316,0x8b08a20308a2c285,0x1413e0a28b210458,0x6316191822470820,0x514430c208228a08,0x228a0820820835b0,0x413d82dfe0820830,0x1041041864608208,0x20c8e020c3231230,0x61028a08208310a2,0x8a2c8430021e1184] := by decide +kernel
theorem a7 : Q 56 [0x808f0,0x4113739f1cf1cfb9,0x86bb201dc8801822,0x1fc117ceb8abf211,0xc3243d01881087b4,0x1d928811b86cb381,0x7851f09fe21e0502,0xb20448fd629d38bb,0xb1451c5107166bc5,0x86182d1611440611,0x45150a282fc14514,0x5841160ec5492407,0xac5ac322eec7ec08,0x3db6a59022467b15,0x915562b0c5e98af3] := by decide +kernel
theorem a8 : Q 64 [0x2085382,0x92082080fb70120,0x8208208225241041,0x61c4820c0648906,0x5f2d902f6976bf09,0xf492caa480810fc1,0x6f86740c23780970,0x9f1a0a6a5825f439,0x2da524406c01fe6,0xdb0c084783399083,0xb96d3eebd73c1af1,0x98c820820820c293,0x820ea0c3810619,0xc4988b80dd7aaaf,0xeb08ecb20820a4f0,0x2083817583730435,0xc1641673211ecb7b,0xf45f45f53f9b753f] := by decide +kernel
theorem a9 : Q 72 [0x83010816e8,0x9384100c00002,0x102180a7887b8c8a,0xab8c3816e1e72404,0x6d2592624f15d780,0x3f167c3dc640418a,0x220c4100a0c70c62,0x18c6709498a05105,0x924901041064853d,0xc17583730435c1b5,0xc6410410d7041041,0x42bc18082082082,0x220e106420c20820,0x820822020930180b,0x2082c1007042bc12,0x1c09820840436b05,0x907760fec10a71eb] := by decide +kernel
theorem a10 : Q 80 [0x4180840cf40808,0x3804250201101013,0xe000000842400830,0x853ac2080600000,0x80830843502020c0,0x24a00ea011011804,0xb8000040104a9a01,0x50386004b242cf,0x80857810cd342220,0xe0a2c0c792440812,0x8049408040230c00,0x13962bae00bc0c70,0x2de0820815c0d82,0x24c094c736d31a48,0x5fc924a9c4853c20,0x8288208484c00909,0xb2c9a0b2463c90bf] := by decide +kernel
theorem a11 : Q 88 [0x924814109f707b0c,0x8a4ae09bc2efa59a,0xcd03a7741e2b538a,0x7b155629378bd349,0x2552487ac5ac320e,0xfbb1fb083e083142,0x903397397eb4078a,0xf16bc5ad24815f8,0xb5867203850706fe,0x20e48800840a89c,0xb8c83382e00fc0cf,0x43008010940084a,0xa18009084010942,0x1021250094310000] := by decide +kernel
theorem a12 : Q 96 [0x59a5b20,0x6609a1f89be6702f,0x337e197c9240e9d9,0x5f8a9ee28238a0be,0x2b378a20e9252a49,0x494482a904b24b3,0x4a153b29f1736281,0xf8a0ae2b0c589a4b,0x348153b29f1493c5,0x371413c5a5f1626,0x820f6c108104106,0x140830e841a99eea,0x6cc6d575361b6de6,0x820820830f6da60,0x820830c20828169c,0x9db24fed913f6d86,0x24eb5f533d804008,0x425008020a070000] := by decide +kernel
theorem a13 : R 104 1 (p [0x124a501205240261,0x90c90c4bc3378197]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 105 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x20d06ea0dbdc0dc,0xc64b318179aed24b,0x27a49603f492cd9,0xd49dda5da496e92c,0x964b2592c960fa0d,0xcc10410170410410,0xf0407a03e83e83e,0x83e83e83eca49600,0xe0820830cac1f614,0x4960830cac1f7030,0xcac1f61c92a94b12,0xa125284105104109,0x200490c909b2c9a0,0xb24364c2c02406de,0x4c1090af3094980,0xdb820848561215c2,0x848563a159b1a0b,0x78dc6c26130984c2,0x4900031938410910,0x9f407608208480cd,0x7c2b81b0411dd669,0xa1b8d92130984c25,0x24b20b2033406686,0x790410c3003b857a,0x687e965d55d377f4,0x9ed2952150406685,0x43303342a0820281,0x401db43d313a4d71,0x35c7a525e93da496,0x41019a19e4066b20,0x8218600773af4c4e,0x935bb39f4a4bd27b] := by decide +kernel
theorem a1 : Q 8 [0x410410790,0x41061f4620f20f3c,0x9c3820820820cf40,0x20304060ea0f20ea,0xf23134104106114,0xc608308320028129,0x25204240e451017,0xc204b0020c021b58,0x4100c00000200602,0xc4a44021a80cc10,0x51015c204041804,0x9401d4020c0460dc,0xe0010191bde0531a,0x191bde082026806,0x407500f301d44a70,0x22814582c9213213,0x2484c8ec800338e4,0x20c17ee628057821,0x209e80e251c84181,0xf81bc1041090170d,0x8945018b9cd45ce5,0xcc7228a28868ab3f,0x242646fc0dc26107,0xd80cc09e0101c900,0xbe0201e2086430e8,0x220e0b05808f2492,0x483908314841a222,0xc410220314ca753,0x871cca49758e3986,0x349c258a612c5309,0x629863259b38a510,0x8888c9248007420c,0x5100fc411860d144,0xa44a44a7d36715d1,0x4c258a612c522814,0x4a4576494ca65329] := by decide +kernel
theorem a2 : Q 16 [0x124b212a09219,0x8410433c820b2d80,0x1dcffd371f4d63bb,0x3ef4e23d2ca52a52,0xe528590950956410,0x5b6400ed39c76c30,0x3f03760750fa1b93,0x8ecf694a90a84a82,0x150cc0cd0a820854,0x2a00769cf4b0e902,0x760750fa525e93da,0x4964254164066b20,0x82cb6007734f4b0e,0x901f7667e9497a4f,0x69252a4924104a00,0x6de0d5c1df8b98a7,0x7e36619000084a00,0x42540cc0086df0d5,0xe5cc5f9c59788b81,0xb492c84a82486790,0x4066b2082cb20076,0x6df49abd37377e74,0xb1fd28b029010628,0x12910080de80cc00,0x4080ce102020e010,0x940804180859f000] := by decide +kernel
theorem a3 : Q 24 [0x203226,0xbc82098d00c89af0,0x41013403203a8973,0x64d7300f3051441,0x6490990372492332,0x1320b312e18f26bc,0xc4b863d05989729c,0x4b989729c6fb8962,0xba2c15d94e1712f1,0x2f12f12f12f12f6c,0x4bc4b00031938424,0x4109f40760820848,0xcd7c2b81b0411dd,0x70c21b8d92130984,0xc2524b212a092198,0x410433c820b2d801,0xddafd342f4dcdd5c,0xfa7674b294b12a12,0x528409412b104149,0x100486c95ef067b9,0x9dfbcb9313e4b294,0xb94a25494a104164,0x105b6400eff63b77,0xf05fb99dfb83d0de,0x3c776b4954a50929,0x4208284a08292400,0x936f24d5c15ee669,0xdf93b32594929524,0x92890952581b7835,0x71b317317e636619] := by decide +kernel
theorem a4 : Q 32 [0x4b7634,0x1c83d897b6366142,0xfd4576c2ba0e142b,0xf2c4bc0821607207,0x6046c240b7d82bf1,0xb393607a635d662b,0xad09fdace74d3131,0x5c68b03c2e145077,0x863dae371b8ddb13,0x8dc6e365a8da8836,0xda91c6828fa8e25e,0x4712e228853a8a8a,0x2822fa0a3ea22a22,0x846942e28828a051,0x44108a22db45c2bb,0x9062e1427f0a7bc6,0x8aea3ea212f9108f,0xc8843ec45745f451,0x45145745c45f4574,0x5745f45145a45745,0x745a5107f140785d,0x3170a0ef85374ae,0xb078a8ba2a3ea391,0xc2928e2ea978a031,0x7d145140628a28a2,0x8b8fa28a2922ba29,0xa292eb8d24924a24,0x1548250836f06ae0,0x362e62fcc6cc3200,0x10940084a0a9824,0x468f8bbf2e62ae7,0xc0dc85c6524b2084,0xa9219e406682c820,0x86c801db47d2bbf4,0xe5fbab9f486e944f] := by decide +kernel
theorem a5 : Q 40 [0x828,0x304104105060a6c1,0x40608a1be082082,0x8a0820c228a0d6d,0x33e5693f2b75faa1,0xfeaac23cf69b4d83,0x811450e71450df04,0x107030ec0ded33d1,0x49f452dd150f4571,0xd10874435c104104,0x5041041079070208,0x30c274f09cbc3f38,0x5d60fcc1058acec0,0xc0433c10410582c1,0x6ebf99fb83fabf86,0x7838506039078184,0x1c83041061da0383,0x1c53a7059cb8aeb1,0x7e6282c5077155fc,0x1041341040608283,0x702082030410418,0x41041041c0820c3b,0x35bb4795b3fcaec,0xffd707f6d5dd60f0,0x4104104105060e04,0x10406080c1041141,0x41041c0820c3b03,0x5b4cf95e0bcadd7e,0xa87fab8eea978b6c,0xc68339d26364cca8,0xac901982de2b4107,0x60a020fe81901120] := by decide +kernel
theorem a6 : Q 48 [0x20a0c14183,0x841c104141820820,0xc20820820e041061,0xdb56d47eb6cfeeb7,0x5a6bb83d0d23c2be,0xd608208283041141,0x41041e41c0820e8,0x4e9e139785d70bac,0x1f9820b159c9b0ef,0xd34d34e70b851661,0x43ff6db6d927b6a0,0xb39775baddf9bb09,0xeeb2e82c10410410,0xff041041041041c0,0x830c274f09cbc2eb,0x85d60fcc13f71591,0x5360c04514504184,0x114060e061d01bd9,0xd3a272e8bad1f9a2,0x7ee8853a21ee0828,0x304141820e0ef041,0x41820a0c14d82082,0x8381041876d5b4c,0xfada4fbadd69aea1,0xf435584f9ed37850,0xef0414da6f038187,0x60454cfbda4f8a96,0xe2a878ab8e29ec55,0x5820a0c104104141,0x829b041018228738,0x208208228208308a,0x2835b4cf95a4fcad,0xd7eb17fab8e12e7b] := by decide +kernel
theorem a7 : Q 56 [0x1a468c323918918,0xa8820385195a22ba,0xa22ba0a28c7f807,0x5161461440a88aec,0x28a308aa568c3ec4,0x51151888a8ca4594,0xa3c386113fc11a44,0xdc50510614656882,0x88301f4234c30c22,0xa221154ad188a22e,0x889288a2ca51848a,0xdde2c22b204bf093,0xb77e06144706157f,0x1049c1c2b0f8b08a,0xeb15164645dc0b77,0x8b9b861830223f85,0x40708aeb0450451,0x454470080e114517,0x2345155fe0b85145,0xc28b19c29a0820fa,0xa4c104111f04164,0x1018b81f41f41041,0x41f41f5175d07d0,0x7d07d07d86562ba0,0x820fa0fa2820fa0f,0xa28229a0fb2610f0,0x6029bd8184180c32,0x38e9f1cbbadd7be,0x78fdf338160e1441,0xc106038078184107,0x30e808a74f7b397,0x15d62fcc53f7142f,0xc511704141820c10,0xf04105060ea083a8,0x308208208219e082,0xc324499d3a4c16e,0xb75eaf2fa82c2dd9] := by decide +kernel
theorem a8 : Q 64 [0x249641095243,0x3c80cd0590410d90,0x3b79d2aaf4e6dd5,0x5d3a0f4c4c195f14,0x101c22d6c5040608,0xa080c115116700f2,0x2c22c30c02c22814,0x5845161153a2c145,0x828b0515d16462be,0x2e170b85d7122e15,0x1151170a0345168e,0x145145c4a4c58dc6,0xc5145175140628a2,0x80c5d45745745018,0xe472be08a283ec2,0x2d6c104545e608a8,0x8af804062c32391c,0x8c48ed161140a2c2,0x28b08a9d14555c14,0x5145828a2ba2c1d8,0xa2bb24901988710b,0x1da8339d3418951,0x5b410672312a022a,0xe81901120051be10,0x7d141845a2f04115,0x121838101814762c,0x300a3b4455e18611,0x45840621153a2c14,0x517414914515d165,0x22e376dc391e8724,0xf0ac8c28a7c06470,0x82038724c5045d05,0x3403ae844fc0b21d,0xb6493d0eb36db6da,0x13a120ed0e1453f0,0x91c30e49c14d1368,0x44dc614787687249,0xe8759b6d36d09d09] := by decide +kernel
theorem a9 : Q 72 [0x16836e408228a,0x37e28a36e0e4811b,0x91bcd119f47368a,0xad160747a689ee47,0x2346191c8c48ed44,0x1f6146568a235e0a,0x288d3828a233e01f,0x5185108a2ec28a30,0x8aa568a21af11445,0x45d46222a2ea3291,0x51741041f41ad820,0x8232e0827b04072e,0xf2307d07d0410410,0x7d07d4497e83e83e,0x83e83ec32b4463c1,0x41f41f5107d07d0,0x7d441f512583e820,0x820a0c1045041041,0x41041c0820c2438,0x4270c0e1758277e0,0xa478ace07442fe92,0x18746fe1a2382d67,0xd13d904104104104,0x1045dc1041041908,0x2e1a2f84270bac16,0xe705cdf322fe0e07,0xbbc5a5c085a5041,0x72046830b78a431,0x3f098a88e282c559,0xf16162b292356406,0x684a921984105904,0x10d9003b60fa7d74,0xb1bbbbba72be9787] := by decide +kernel
theorem a10 : Q 80 [0x35a38fa69a68ae17,0xb85c28e7edb1b15,0xe76db625909b2cba,0xb7501dd85ba4349,0x64073d2510412011,0x6026190c8a0b01b0,0x6b141b6214104514,0x214660e4811a0919,0xd18ff4736882d13,0xbf46168b28c8d186,0x47231ad04146107d,0x85195a20a20c4496,0x1f7028c28880c28,0xa30e4934510f788e,0x1517519b226a329c,0x89b6ec0e41e1471d,0x606db6d581c81db0,0xdb0af3918cb8b9b1,0x581c5e9da083851c,0x7b6dcb2408d80a2b,0xf233d8ac8aab1586,0x2a1f8a7bb4506db5,0xa08a03145146fd0,0xa08a81145040a289,0x1bcd11af47368b17,0xa313b4506db50a08,0xa03145146dd0a08a,0x81145040a2891bcd,0x11a747368b03a313] := by decide +kernel
theorem a11 : Q 88 [0x480ed44c0,0x8e44041c0c8263af,0xc71e2baf5cf5cf1a,0x7c660330f3c5683b,0x51204483237ee1b,0x2ce05e3bfc6bcce0,0x7438521e10191c30,0x8a2c1368461c0a3d,0xf0ed0e493d81736d,0xa6d8dd09d8d04107,0xa3bf1619e042072,0x408d00a2cf23098a,0xc3e282c53bf1513c,0x564104507d845447,0x5c50080f022c30c1,0xad16114406114587,0x2498a288bc170a2b,0xa2cd8534583bc29b,0x6c067330f3ab4107,0x60a022fe81920926,0x21ee1893c8be3bfc,0x76f6e0720f61477d,0x60410b03903b61b6,0x1475e47eb1587c53,0xbf14dfc107904141,0x820ce4d041418208,0x20c20820820e1770,0x4106491260b4984d,0xd6ebd4eff548f359] := by decide +kernel
theorem a12 : Q 96 [0x1203,0xb50b24c15a880820,0x1914c75f8e3c575e,0xb9e34fc69f198618,0x61861c41f143cc30,0xc30a14d5080d2642,0xf0c3b285649a8751,0x99c7cadd71bb9c6c,0xd3d96526c8208203,0x41041e752170610,0x820820830a4c020,0x83a830e04186420a,0x4d969338f01baf57,0xd7d4d6cb20829304,0x10483c150a4c1041,0x610618526083082,0x81841508ccebd57d,0xd71bb9c6cd3d9652,0x6c8208241e083818,0x410527818418415a,0x16582eb06e609ac1,0x6416732081881c11,0xff04165b2d85d11d,0x11ee66b6403b9020,0x3841f70018232e32,0xe1c7e75c7d786b0c,0x8ff82280c0c3ef05,0x3419c80083b03a8c,0x21829d7b271e2a23,0x8a88e2dcc534f159] := by decide +kernel
theorem a13 : Q 104 [0x20404020,0x800f204380875f0e,0x3e322bae5ce1a786,0x744b42374196cbe5,0xb20feafeb3e6b492,0xcaa4b2045e920206,0x586585570ce8186e,0x706b2371a0a6a588,0xbf205b4a48a0da12,0xb0acb6555c564507,0x7155fc559f1489c0,0x2128008b680014c,0x8d1f177e322ae7,0xc45c0dc85c9887c4,0x20ed8438060903c2,0xce6420c20e65ee5,0xaafbaf5cf1ae3319,0x41e410610f80410,0x75041d4185260104,0x10611ff041864312,0x675e9361791775eb,0x73d4d3d964107904,0x1863601041041061,0x498041041870fb82,0xc3218933af499c7,0x80dd7adcf534f659] := by decide +kernel
theorem a14 : Q 112 [0x104105260820a4c1,0x4150104125f0419,0x216616582eb06e60,0x9ac16632082092f8,0x208249e0c0410410,0x4111070832106106,0x16582eb0405c1257,0x8c8208208249f010,0x4104484104990830,0x83242cb059041608,0x7826b0598130308,0x220c418431886310,0x901cd84d249256d9,0x64b4c775d64b0072,0x59ae93d820820920,0x820920c008208209,0x2384042cc28b0590,0x416086c135809820,0x9238209208301208,0x2082082252410410,0x61c4820c0643486c,0xb223e0b3436691f9,0x213492c8212ac80c,0xd019ac82086c801d,0xbce93dd2cbaaba58,0x74c4c02020c08682,0x10402042008cb9c,0xb8c8aeb973924e19] := by decide +kernel
theorem a15 : Q 120 [0x277820820570,0x3608091298e6da63,0x492879249093426c,0xb2e82cd40734a3c9,0x21a49435041524a1,0xd2478e1041441042,0x425004b2c909b2c9,0xa0b2501c93580020,0xc084ee8000938410,0xc0011971915d700,0xfe13f80402213b80,0x10880c0f1c00232e,0x1ee322aae30e21f8,0x3d8083c1070426f1,0x8441888310949cdb,0x4d249256d975b4c7,0xcdbad35c0de86a8e,0xc9ee033137806480,0xc1a692c924ccbc98,0xe2baf017e35c3dc6,0x40418a20883100a0,0xc70c621293828a20,0xb249256d964b6736,0xeb2593392cd749ec,0x418a20883100a0c,0x70c621293828a20b,0x249256d964b4c7cd,0xbac9604e4b35d27b] := by decide +kernel
theorem a16 : Q 128 [0x83c10710,0x6218d270410425f1,0x36d3492495b76fad,0xbefb0fbad35ee743,0x34f66d601010621a,0x8101060125007500,0x8040c08bc00235bc,0xe58aeb80af0abc02,0x20c084820104007,0x9021c0465ce5c645,0x75cb9c34f0c88401,0x940424a01251002,0x32e5fbc645bef91b,0xf0b3e163c064a1c9,0x8b731a0192870410,0x1340301901d4434f,0x98d3c03c8a28a2c1,0x6492490990b1e466,0x42402bf1c84195b9,0xa78a0abe09496e12,0x53e51e251c84193f,0xaa3c10410925723f,0x128a03124f35069f,0xd3c7305145868a4,0x4f242642e153c264,0x84df0124f0219a43,0x441c145852f2493,0x72d175e04fc53f19,0x40a214b84081280,0x4940804020e18002,0x32e72c575c04786b] := by decide +kernel
theorem a17 : Q 136 [0x20823b04106,0x20820c20104150a,0x4383cb0796084c13,0x5704261904104180,0x82083a830104140c,0x290e09ab8271e09c,0xb826ae084c329448,0x2a905524b205be82,0x9b809864338e5c1a,0xb84174aa48b7e254,0x28aa082882084900,0x2521c9659642672e,0x49ab92130042d708,0x41c8200d0080815,0x8cb9cb8c89782,0xe037c3586603250e,0x410c531a01928704,0x101340301901d403,0xccce8079140a2c16,0x4924924264264a64,0x2400830216ba0404,0x1c82128100804023,0x70008cb9cb12775c,0x67857e001090020,0xc0248eb082018002,0x333962bae02fc2b7] := by decide +kernel
theorem a18 : Q 144 [0x77,0x8130424dc2082056,0x6da092132130d09f,0x2d85f860b357bcd6,0x9725900770130404,0x8549c208202ef9b6,0x80b7249212684d96,0x453c16686cd69724,0x869248177a4922da,0x8820822c04c32191,0x470580d8358208ec,0x11d8334601041041,0x6105be082083080,0x4180c9a3537e5bef,0xfad9ff46efe73f41,0xe3bb58208ec1061a,0x1d41041041842a0,0x820830804180c91b,0x487e59c780c26033,0x570184c96410411d,0x8208301041049060,0x4140c290e0afb83,0xcb04e5c135704261,0x91669a684e85cf85,0x145d0c7a00f6db6d,0x927b00f9671e1339,0x774d5dd827359342,0x60102173a04180c0,0x620ac29447f9cb9c,0xb099cbc357882e19] := by decide +kernel
theorem a19 : Q 152 [0x3b820820570820,0x8159b698d9249cf2,0x6a43b2cebdd3a734,0xdbcd40f259492c82,0x12f39019a03301d7,0x7ac82086c801dbce,0x93dd2cbaaba5874d,0xf820f20f20cd180,0x4104104184020820,0xc33b041864079d54,0x5f565bcd33f59efd,0x5a1c767b041e41e4,0x19a3008208208308,0x410418676083083,0x250f5517d596f34c,0xfd539f59e71d9ec1,0x790410410418010,0x4104106100820830,0x8a08308301e7547f,0xd4ebfd51fd539f56,0x871da2c100000f20,0x10410441001211e3,0x2e32d14cf89cf1a1,0xc1ec113b9dcec100,0x820822114596f847,0x4647d115f45e68a7,0x3a3d314f60820f20,0x83cb4eb9c1801041,0x41061008208308a,0x83083acc7eacbf5,0x47f54e7d615c767b] := by decide +kernel
theorem a20 : Q 160 [0x92a12a1,0x5db4a5095082562,0x8212400964909b2,0xcebc8674e49b7928,0x1e00504110546881,0xa2820c4878cb8cb4,0x4870dbe20786400b,0x109100085141062,0x43c36f875e89d3c3,0x6f881e19492c8212,0xa486610416410436,0x400ede74aefd2cb7,0x557486e944f49548,0xbfc20828aa5420bb,0x711a1045b1240094,0x87259659259d3926,0xde4a07a492c817fa,0x492c334104807983,0xd83d8645558618e9,0xe5997be8ae9a682c,0x570b85c2edb76f6d,0x8dd88690ed6e75ee,0xb2e82dd36f7503d6,0x7a45852f7152cd67,0x90d90af39d9ec591,0xf14f62aac5618bd3] := by decide +kernel
theorem a21 : Q 168 [0x82082082,0x8ec180104104104,0xccc608208308a08,0x30101e8ec5fdb0ff,0x527fd61fb13a4f60,0x8208208208eda661,0xe0c008208208215e,0x4104106114106020,0x3d1d8ffa98fea4ff,0xac3f62749ed24a54,0x928524104a2081e0,0x260c1c4938a91e36,0x6190080212804010,0x5038000465ce5c64,0x581c3bf860e19492,0x4a1494484a92c103,0xc04c2cb834f14163,0x661900040200a070,0xc0002586df0d5e32,0x2fce06e2cb86400b,0x109110ed84816c5,0x140890f19719689d,0x3c36f8430c8a20ec,0x41d882514410405f,0xf051458297bc924e,0x79d1b63b2d96f34c,0xfd1a739cff4c767b] := by decide +kernel
theorem a22 : Q 176 [0x4a548541095,0xa86606680ce362a,0x820281401dcf3d3,0x13a4d71355d292f4,0x9ec0144107620945,0x104015e60a288299,0x3c92360390c7a351,0x725b235e93e4b619,0x2e2749ec01441076,0x20945104015e60a2,0x88298fc9218e00c0,0x7a351725a638d3a4,0xf92d864b89d27b59,0xe4967a4428a64e28,0xa63f921b29da8ba2,0x7b47368843a21ae8,0xb0d189a496410956,0x40671b033590416d,0x9003b9a7a4f74b2e,0xccfd2c3a62692590,0x425e4c5d6406680c,0xc0790410d9003b9d,0x7a4f74b2ece7d2c3,0xa6260823b0411d82,0xcd180410410410a,0xf20820830cec1060,0x23b9077a36c76531,0xc65d27f46c339f72,0xf1d9ec102773b040,0x145041041108a28a,0x2cb7a8ba298e88cf,0xa231e8b0d189a27b] := by decide +kernel
theorem a23 : Q 184 [0x94b94a2540d8d,0xa528410590410db0,0x3b37f1dd0795b9a,0x79bfa478ede3db76,0xb4954a5082a934a5,0x820a12820a49002,0x503c9099579a79a9,0x1e4ecc9640200410,0x940084a811801103,0xe2fbc34f1523e6ce,0x167c2c700901b781,0x30424d4df01b7041,0x90ac242b8410906,0x5f0b3c2b36371b8d,0xc6c261309848b125,0x98a2288516243453,0xb6274555d16510a7,0x443dd140744d6925,0x90425490cc211b41,0x64105b6400ee7fe9,0x5dfa59767de945d2,0x6b4a54a5ca5080ce,0xa790950956410436,0xc00efa63b72f27f5,0x47e9aac76e4edb3d,0xa52a42a12a085433,0x3340671b150410a,0x85400ee7be961d24,0xcec5ec5f4a4bd27b] := by decide +kernel
theorem a24 : Q 192 [0x492c82,0x12a4866108da0b20,0x82db20076d1f4d0b,0xd2cbab9f486e9358,0x3b821a21a02a4e1,0x4101a3cdb4c67f2,0x4939e4d09b2cebc8,0x674e686cd40f2590,0x7704104128a2080,0x2bcc145160a66f24,0x83b80301e8d4dd97,0x6f1d751fd1fece7c,0xdfc776b007704104,0xae344104063db6c,0x69324935d4d4876b,0x73af741669b79a81,0xe4b201004a9a0100,0x50386004a0465c5f,0x78c8aeb9b3854e19,0x4929524824a24154,0x825810c04c153834,0xf141636619008010,0x940084a0a1800942,0x1c09c34f1417237e,0x42e3294b12a1056a,0x694a102504ac4104,0x24801281e4b4b95f,0x9a79db82c989f259] := by decide +kernel
theorem a25 : R 200 3 (p [0x4,0x9240d1d2494a028a,0xa0824810c04c3219,0x1ef0580d835c894c,0x67eb3096d9091621,0xe09b2ce6702f06f1,0xac48a2c299be0944,0x8688545ced4dc564,0x50bf1445c50d8a6b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 203 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x9,0x552e354a2525c686,0x62525c695490ccb7,0x9d410954a94a1041,0x6410430c00ecd63b,0x858ece4e6b359d7c,0xe0e3bd9b6d94aa55,0x62a504a542a4b8d2,0xa925153420aa5529,0x4208284a08292400,0x985930b24e4e6b35,0x9aa4727664b2aaa5,0xb94d54954b78805c,0x954954955c66e24e,0x24e249a49a4930b3,0x8f94c26cb2bb0594,0xf6653652a9545b4a,0xc352a094aa4aa52c,0x4a8415a9a5284105,0x1041082004c2c938,0xf92727359acd3839,0x3b32594aa9562a54,0x91410c5226ac4624,0xb8d623125c695433,0xc452b114ac452b14,0x50410442200ecffe,0x233588cebe2335c2,0xce0e23d988d99657,0x65765a4674805e57,0x71a401f8d2007c5d,0xc69c69c69769769a,0x7a699789c4cd66b8,0x9a35cf4e7a73a79e,0xd24aa951a85410c5,0x2556296210410256,0x2094a8b89a10588a,0x28140859ffc46727,0x119ac466b15a91c4,0x7b311b292550cd21,0x5043149558a58841,0x429ab11892e34a8,0xa82aa8405740a042,0xcffe2339388cd623,0x358ace0e23d988d9] := by decide +kernel
theorem a1 : Q 8 [0x51012e2522122502,0x9820948848c69047,0x8a2018f228140a68,0xaeca6426121b33f9,0xcccce73b98afe673,0x4a79cd16730d88c1,0xe2b03f81dee62b0,0x37819c0bf49ce902,0xb9c5dd0d88ce7e23,0x27811c07e73119c,0xc4673119cca60370,0xd88ce2e2bd588ee6,0x73c588ce7e73b988,0xce7e2b118ac46735,0xd8ad15e73399cca6,0x73299cc367329804,0x80dbc0982125b3f7,0x85406dc104242b09,0xae1042463090acd,0x8dc6c271b0984c26,0x121554d219a72735,0x9add3839bb336166,0xb2954aa2da561a95,0x4a542a480bd2552,0x9625420aa5529420,0x8288208488025924,0x86484d964d05921b,0x24d6000288236c0c,0xe5225144a44a4632,0x9188a20948c65231,0x828ae8c6522bb299,0x4ca6526af799cce9,0xe73358ad567352bc,0xd61b3270d5e2fb0d,0xc039ae35d21c2753,0x73e340666f849a43,0x90d5fa698d84e361,0x38d848b34c6c271b,0x9c2b84e1457618f,0x1a2bb8d15dc6e371,0xb8dc6e371a6c2f1a,0x694f1a694f1a6809,0xd62a586a5412950a,0x92e34aa5554a2082,0xa954a50812825620,0x821040093af928e7,0x2557e6b359d7ce0e,0x4ecc96524332de41,0x2da49d45b4a96dc,0x6104164684163518,0xc129504a54618031,0x9ffcc6727159acc6,0x1f74e0e63d998d9] := by decide +kernel
theorem a2 : Q 16 [0x248,0x665bc816d0493a8b,0x6952db8c2082c8d0,0x82c6a318252a094a,0xe59006333f98ccce,0x2b03f98c1deefccc,0x7b331b29552e354a,0x2525c69512d20e74,0xaa48665bcea12d0c,0x1ae824a50820b208,0x2cb200761b1d86c7,0x666703bdccd9ff3a,0x1ecc76ca552ab152,0x854971a541295492,0x8a9a152419e824a5,0x820a12820a49002,0x436486c933381bee,0x669b3c9d992c8048,0x143c090ad4e00287,0x4242b090ac18424,0x2b0918c18d05bc6e,0x37084c26130934cf,0xe6999c0cf7377e66,0xeccdd99acaaa837c,0xb72835cd5419e4aa,0x5b9416e4aa4aa4aa,0x6827c9063825d534,0xd34b64921b33f86c,0xcce05fb99b3fe7b3,0xd986d94aa9562a54,0x9142541226ac4624,0xb8d2a31a417e9543,0x3c452b114ac452b1,0x450412291400eccf,0xe2338b88ce2e2302,0x79b3fe623d988d99,0x65765765a182dc67,0x48cddc69057e3482,0x9f1771a71a717717,0x71a690d9fdd86c30,0x2380fd22e81f52b9,0xe9d867b492aa546a,0x15004fa092ab14b1,0x8208129514a545c,0x4d14a085428a006c,0xcfe2333388cd9e23,0xb98acd9e23d988d9] := by decide +kernel
theorem a3 : Q 24 [0x442ce280f0b,0x850afe171a29b906,0xe855c545d472391d,0xe8a9347d7429e28a,0x280c517d018a28a2,0x8a9315d14514d175,0x74d2e0b35b82cd4e,0x2b758afe62b3838a,0xc23e2b4479cc28ee,0x84fdd5d9b0374d74,0x26e6bac9a6775184,0xbc24eee2ce673f51,0x9aa33546533666ea,0xec5703518add258a,0xc23e4b40bbb8b757,0x6eaeddc5baeba537,0x576eaedd29804803,0xbc09848561215007,0x704242b04242b842,0x4045e0810f0ac271,0xbb63416e130984c2,0x4d33f9a66707fdcd,0xdf99a8a7000144a4,0xce0ec4a40cc5129,0x18ca44a46228948c,0x60948c6522ba2815,0xd18ca6532994e8cf,0xee73619cc1ee2b40,0xf9ccf4e92550cd21,0x5008ba092ab14b10,0x8208535623125c69,0x518d22a08628b62a,0x154ac00d99fc4666,0x71186c477315fcc4,0x7b311b2000289488,0x10f10912814c1291,0x424634841c51351,0x8c105140a68aeca6,0xc7184c251699f39,0xa3bce77315a37ce6,0x1b399d7ce6cc9358,0x7e746639ca703fe6,0x39ca71b1d9ac399c,0xc1efa639c11e98e7,0x478dc9aee08d1f6,0x1cf1cc078b82339d,0xcf00e6b8e6a3b9c1,0x1ea73fc7344568c4,0x4570478e688af1cf,0x1cf1a7329e399cc3,0x78e78e78dc6e399c,0xd9c69cca6b152c35,0x2a1525c69504a552,0xaaa51054906fa092,0x94204a0958820a28,0x802436486c947f82,0x1ee66cff993b3259] := by decide +kernel
theorem a4 : Q 32 [0x410407a82083a,0x8381041741d41e75,0x34b820820c208208,0x208a03041d41e41d,0x41e71a098c1061d8,0x18d9ade366a715ba,0xe360b01fcc067077,0x5907905060a0f534,0xb82030507a9a5c1e,0x7073c1e4104101ea,0x820a0e861bf0702,0x4b04141820820c20,0x820820e041061d81,0xadbaeb60bad9a9dd,0x6eb3f3fce8670709,0xfb2083a820d0c104,0x1e5a79d041068608,0x20ea0f20ea0f3082,0x820ea0f20ea0fa2,0x820ea0ea0ea0eb0e,0xc683ae371b1b35bc,0x6cd4eeb7580fe603,0x38380c16eb3cf21c,0x7d5061bfd793435f,0xcea830cbebcebca4,0xf9d42dfa86dc2be6,0x3d75499a69a0b35b,0x82cd4eeb75fcfe60,0xb0584dd9936d31ae,0x86be4e75c9b0c7e9,0xa6992739c2e82cc6,0x8a1a7db6c93c6ed8,0xddaba6b7059a9dd6,0xeb77e6e9c1dd65d0,0x583c828307d05060,0x820820a0c14d820f,0xba9a5c1f41f7534b,0x83ca219f0790407e,0x83e83e83e83ec32b,0x7d0410414410418,0x51441ad9adcddeeb,0x37782cddeebc9fcf,0x26707097b28341ba,0x83f407430cb80c31,0xe6fa187f7d0bffa1,0x77f7df7df5df7df6,0x56ebbeaacfbe7af3,0xd7badd681f40faad,0x1ae1273d82083c82,0x3041041042de08a,0x83c83e820fa0820,0x830820fba9a5c1e4,0x5741f41e79041141,0x41865628a082cd6,0xe6ef3539bbfe66ef,0x75e4fe7933838ad9] := by decide +kernel
theorem a5 : Q 40 [0x12d46d44,0x1b6d48e34147d471,0x2f23897114455ea2,0xa28a08be828fa88a,0x88a11a50b8a20a28,0x14510422889190df,0x62a77d87fdf79b7d,0x9b3df70bb6d170ae,0xe418b8514fe1452f,0x8d15d47d4451f911,0x43e444ffb115d17d,0x14514515d17117d1,0x5d15d17d14516915,0xd15d169113bcc4ee,0x26f15e6c5691715c,0x4c1041e414182682,0x820899c11410790,0x7d041f4104106104,0x1d41f41d41e45f5d,0x4107d045f41f410,0x451450505e433778,0x4cddf03377baf266,0xcfc9a91c56ca225f,0x140785c257170a24,0xfc29ba57448e2a2e,0x8a8fa8e470a4a38b,0xa23f14062fa28a28,0xc5145145171f451,0x4524574534525d71,0x885c861f7098acea,0xe2b058ad15e2b3af,0x8ad9c03c77f17262,0x88dc577dd5e49ba8,0x2f17dc0315d1590f,0xc5745622fc480c,0xcde2c8c44e2c6f24,0xc5c2e14dc48aa3c2,0x1f15d4505e2a22e4,0x442f89688af12c58,0xd8ae8ae8b1b15d19,0xaec575d058a28a68,0xae8ae8ae8ae8a68a,0xe8aebabb15d35162,0xbaeaef28f70c5918,0xaa3c93170a20fc2b,0x3891440f8962e4df,0x61ff1637eeaf24d4,0x6777145780628af0,0xc53456bbc480f16,0x2a8df66ef15f62e7,0xd87df08df62bc731,0x6362a8c5518b1b15,0xd199ddc551c6f162,0x8a29a2a8c5518ae8,0xaa314d15462ba2a8,0xcd298ae9a537d87b,0xd1f45497a22b15d6,0x88a8879c545915d4,0x5d15d4726fbcd8af,0x3689bbdf66ef7d8a,0xfb15f6731446fb51,0xe4c3be2a8d115fba,0xb44dde2b75a39344,0x568fa8fa88ac5675,0x74447eead1377a22,0xb445689bbd17696b,0xb44562b447a28a27,0x344568a8d115a22b,0x44e68ba8ba88ace6,0xca2e8ad760fa0a0c,0x1d41e41e7534b83c,0xc0eb83c83cf20820,0x820f3a871c180820,0xa0c1d41075061041,0x41042ce0820c320,0x29305a4c169305ba,0xdd7afcf5383851d9] := by decide +kernel
theorem a6 : Q 48 [0x390630308,0x220c41006299a8a6,0x6a398208213ecd84,0xd249256d967364e6,0x69f51bace773399a,0xc46ca231714064b3,0x37e318b861e2e146,0xf853723c92cd2fa,0x9151a51c8e47dc2e,0xa2ba2ba033378bc8,0xa28a28b4cac51451,0x45345659afd934f8,0xaceae2b3ab8aee62,0xb358ad99059b5863,0xc4b985ff34d36b49,0xa5e5389734dec140,0x62bb85166176bb5c,0x4bd8925eccb35fa8,0xcd3e2b75a8ee6a3b,0x9a8cd673645b6634,0x19ce931b2617ba8a,0xc901985af15a083b,0x50112fa06404483,0xbbf1dff70c3de86,0xfc6cfc75f96ec683,0x907b12f6c6cc28b9,0xd4576c2ba0e1459f,0x9625e0410b03903b,0x236028b7c511bc8,0xc262a4bc53678a75,0xf07907907d05060e,0xa0f20f3a9a5c1e67,0x2682082082083cea,0x2c706720f2082830,0x41041841041041c2,0x5704106491260b49,0xa0bd261375baf536,0x7eaa47359905afb0,0xb3f1b393458fa635,0xd15fc575a29fdace,0x74d31315c68a267c,0x2e145127c31ed71b,0x8dc6ed89c6e371ae,0x90c41e130f3a1bdd,0x367bb0b936c039ce,0x98d7457f35a297d3,0x4d31315c2e174c68,0xa2b7db68af3b6271,0xb8dc4ba22f6426cb,0x2e82dd38bba6b759] := by decide +kernel
theorem a7 : Q 56 [0x510,0x9033948835f00530,0x427153b8c6522014,0x4249848c6014d15d,0x828a2130994c45a6,0x7ce68ef39b22b46f,0x9cd16730d9ccd608,0xc1e41d41e41e753,0x4b83cc1ab83183cf,0x20820820f3a8d3c1,0x8402083a820ea0c2,0x93008208308c5c10,0x6190829365a4d969,0x3493a1bdd7adcf53,0x5b2c83c83c83a83c,0x83cea69707986360,0xc60820f203041079,0xd468e0c201041041,0x61498041041870c,0x3c106190829365a4,0xd969334f80dd7adc,0xf535b2c820ea083a,0x82083cb4e18dc041,0x410750790750798,0x637010410183c820,0x3040708a0ea0ea0e,0xa0eb0e85260eb0a4,0xf3b1b35fc6cd3feb,0xac0773019ac0665f,0x659e791a780f91a3,0xebca4c66e83d79d7,0x9d79498c9d07a80c,0x6038d8c1f5d5262,0xff498cfd966bf64d,0x3e86f75dcee665f3,0x2fb2cc30c3ec30c3,0xa4e363378618c07,0xc30c30c3863f124,0xe1e61861850a6a49,0xc203498cbe187649,0x387550a49c3a8cd9,0x63334fcadd71bb9c,0x6cd6cb293641bc9a,0x5c18f00c18e6a0c7,0xdd4cde390308220,0xc43180e082080313,0x61349248eb2eb66b,0xfad9a7dd75bb7374,0xd6eb3ea4e36038d8,0xc9c0631f018cd27e,0xfbefb2bf6572b41b,0xfbecafd19fb2bf46,0x7eb2cd7e86f75a83,0xee6a0f35b2c9ddd9] := by decide +kernel
theorem a8 : Q 64 [0x3a10628,0x820fbc41f3834512,0x9129129f4cee2ba2,0x984b14c258a60a28,0x948aec92994ca652,0xcb659cd915bace60,0x47399ad068375064,0xb31d0c7be631eb9a,0xed24b1e7d24b1e3d,0x24b33ba0dc96ebb4,0x92dd2592c964b259,0x2d96cb64faf9b758,0x3dc07e6b35b27b07,0xd0477e08208208ed,0xc10475e080f407d0,0x7d07d07d07d07d94,0x92c74e0820830cac,0x1f6144960830cac1,0xf7030cac1f702cb6,0x5e4dd79301be4cd6,0x7367d1cffa49a033,0x472e03349f7df7df,0x7da471e677f7df7d,0x95ba677f7d37d37d,0x4590d9643be0b5d8,0x6d766b2984d2a866,0x9259042548665b14,0xac412b104a550cd6,0x210416410436400e,0xd96236446c88d951,0xa37c46717119ac01,0xc8418a20838710d0,0x3914c10413d13514,0xcd473298d8a28a25,0x22d3249298cb659c,0xf96736456eb39dcc,0xe66b11b200e418c5,0x1041bf8807229820,0x827a05018a653a9a,0x5c730949c15d1441,0x6484ca64659afce6,0x69f39b22b759cee6,0x733588d9446ee298,0xf0a6d2677c33170d,0xbc5c28d9f0a8ba89,0x6e953bec45471472,0x38534d14d1711451,0x4d14524574574d33,0xb8a5b14514514565,0xb2d94338ad915847,0xc5688f15a2bc566b] := by decide +kernel
theorem a9 : Q 72 [0xe,0x420f00c20e20f534,0xb831c41ea6971cca,0x5260674411074321,0xf894825c1041077e,0x26c2692492b6cd6d,0x975b577a4bdd67e7,0xb9d0cd6cb2002006,0x20e0129021a80cc,0x10051086e102020c,0x24a00ea01008230,0x1b7800465c65ce58,0xaeb806f86b80c943,0x82198d00c9438208,0x9a0180c80ea01e6,0x3a8948a05160b24,0x92484c84c84c8ee6,0x5ee5a2ebc067c6bc,0x4570089e39083223,0x90fc50437821240f,0x1ff894721063ef1e,0xfc1041091db8e5c4,0xa280c0e1e6a06ff3,0x5042f828a2c3451b,0x3c909835f84c213b,0x2d96cf2c3ceeb07f,0x817c83e417841f60,0x33103c0203920f5e,0x23af10433486111,0x70582c203c92492,0x665ee5a2ebc057c6,0xb8c803d14ef44109,0x347fe001f3c10410,0x90ae06c1009699b0,0x84e3491fbc90984c,0x26126b2cd09b2cba,0xb34e2e69ac9651a,0xab8d0cd625bc6a19,0x8250cc1a499dd2a9,0x2c512f2084a92342,0x82c82086c807516,0x3b458ed1deeb2eba,0x5dd0dba6b1c8418a,0x420d110441881101,0x8a653a9a5c5329d4,0xd2e3986349c258a6,0x12c5309629863259,0x9dc5311444464924,0xadb2ce6c9cd24f9b,0x759cc09e733588d9] := by decide +kernel
theorem a10 : Q 80 [0x120b3,0x4c6ba48f909d459a,0x69a13a37090f8516,0x6863d1b803db6c6e,0x1ed8dc0374f1fcb,0x34f84cd4ee999dd3,0x939ac9a130750476,0x80c1041041048fe,0xc00fa0fa080c1d6,0x1958241f40608208,0xc18462082083080,0x4180c042678fc9f2,0xf27cbc984f26667c,0x99c9c46c83a82030,0x41041041048ee0c0,0x80c1f41f40666f0,0x7584b075041075e4,0x106118820fa08308,0x4180c042678fc99,0x99f2669fc99a9f26,0x667c99c9c46cc30c,0x30c30c3a387451b8,0x4770c30c30c309d6,0x186185451b87d861,0xd0a8dc3ee8546e10,0x1b25cf1e6ef34f9b,0xbcd4e6ef3339bbce,0x4e7364ddecaaaba4,0x6f25aa4aa4919d52,0x5b8d525525525e24,0xe24aa492c965b249,0x99e3ca6cb2c84cd,0x4e5333394ce4e052,0x20c5100948108be,0x80cc0040844f0810,0x1072084a04020104,0xddc00232e32e72c,0x3deeb808786b0410,0x41041079061f4620,0xf20f3c9a5c104104,0x1067a01018203075,0x79075079189a082,0x8308a6304192105,0x26cb499a7f565fae,0xbd40ffa9ac56c802,0x8129025204240e45,0x1088e10258010601,0x1cfac208060008cc,0x65ce58aeb807786b] := by decide +kernel
theorem a11 : Q 88 [0x39,0x481841093496e00,0x1dc04c100549c208,0x212095f3610905b9,0x2130984c24d49b9a,0x1365910382cd0d9a,0x6b25160903b01110,0x41d883b033440629,0x949a6771eca4d33b,0x8d6532b444104a46,0x26353bc45112918c,0x92994ca653a3219c,0xcdee7349387fc167,0x338b9ccebe236400,0x51041d884894722,0x9820806348e3c510,0x4105144246324265,0x30984e8c8673099c,0xd91582ce61b399ac,0x46c8203018208208,0x2030600410182082,0xc21d04060ea080c,0x1d410183ac31b05b,0x25c6082083080418,0xc065678fc99a7fd,0x9fa6a7f4ccfe9c9,0xcc6c8203047608ec,0xd33b820304760333,0xb83acd182410180c,0x1f4104104766af25,0x3830020820820c20,0x8de0820830804180,0xc0746847d184f96a,0xef099a9f46667357,0x9c9c76c820304760,0x80c1d41d40666f07,0x5868241041d40608,0x20ea0324f83003a8,0x2082083085410410,0x6100830180c6c271,0xb09f2cd3e030980c,0xcce0339392c8209a,0xbc104060820ead3c,0xec04104104060ea0,0x80c1a61848208203,0x406080c101c3010,0x182030406080f038,0xd04078dc6cacf2fc,0xb34ffa6a7f4ccfe9,0xc9fd099ac80c764a,0x701ea49f01ea6923,0xc90191fcd23b80c9,0x2fa3248ce030180c,0x71b3180c06680cd,0x3426797e59a7c266,0xa7333999c2613659] := by decide +kernel
theorem a12 : Q 96 [0x79079041e410410,0x410610080c1e41e7,0x537383ccd183c820,0x83cf208308041f41,0x614410610603cea,0x78fd4cffa9aff266,0xb7d4cffa9ffd16cc,0x30cae18618618744,0x9387995937e18618,0x618613ac30c30a45,0x46e1f6187429270e,0xba195a8dc3acacdc,0xec973c79bbcd7e6e,0xf4179bbc366ef3ff,0xe8d172b458e41201,0x35e0820831203373,0x8266a399a8e70760,0x8213acd8425e9248,0x4c24d5ab9acb65b2,0xd466b734cfe69ffc,0x96459d933c5d7122,0xe170b85c8fb89151,0x151172385d45018a,0x317914514514c71,0xb14514515d15d21a,0x11d966bf1588bc56,0x431599fc567ff759,0x9347a69a684e49ce,0x459a69a13a3739c2,0x8b30aee8d8a03db6,0xc93daed526e9e5d9,0x66bf159addd33fba,0x71f3593487cf24c7,0xd79d79d52bfca4c9,0x1f3af3af32b2750,0x180f98dbbaea93d4,0xcdec9f65b2f5682f,0x33786ccde71f45b2,0x3d03bc0304cf46b0,0x90199bc6b09340c2,0x849a4bf10904e10,0x4102b36104909909,0x8684cd49bf2d24fc,0x3059a8ff3557e4b2,0x904924bf0077813,0x424d25b85418c0e,0xe00c130d1ac34138,0x41041d8566da120b,0x724261309849a436,0x5910782cd0d9aa5f] := by decide +kernel
theorem a13 : Q 104 [0x2,0x4db1a6e362ba635d,0x287ccb3283e262ba,0x69a0aec570b85d31,0x38dc6e2dedb6ce90,0xd909b2cbacba0b74,0x36e9ac02401de04c,0x1091c85790077041,0x4242b84104242b3,0x6109c6c909849a43,0x3426cb2e82cd0d9b,0xb2591c8247a0778,0x6099a8e612693fc,0x1dc1048d8848570,0x8208e8566c2138d9,0x213093426cb65ba0,0xb34366c2d554b729,0xaa92a9202f37396f,0x127b92a92a9266f5,0x4dc49c6954934d2d,0x924a2c865309b2ca,0xec16530d94d90406,0xf20f3a9b9c1e41e,0x7537383ccd18241e,0x7907507907507907,0x5079852628608208,0x2083080410418676,0x8308301e7565ea4,0x3d5964335bea67fd,0x4ffe3b67de75277f,0x3a939f9d1d0fde75,0xe75e6564d7d7df79,0x95933f5d527ae8f5,0x263a09cf1ecb65bc,0xcfbe7f73fbbcd32e,0x8b3d8e413006099a,0x8e66a39028701304,0x10949e104104d84d,0x24909849a93734f1,0xecb6590d05e686cd,0x3ff928b079079041,0xe4104104106100ea,0xf20ea0f30cac120,0xf2030410750610e8,0x20820c28820c20c0,0x79d4f1fab2f565e4,0xc87a99ff53ffa2d9] := by decide +kernel
theorem a14 : Q 112 [0x121a,0xbf4d31b09dace742,0x459a6361380739d0,0x9c28aec318a03140,0x785771b8ddaed76c,0x6ed4d373ed7574f2,0xecb35f8acd6ee99f,0xdd21ba43359318ec,0xa8e6926926926925,0x3f74a6e694bcd2a7,0xe8c928f9aebae9ae,0x943cd34d34d3739b,0x9c86797659afc866,0xb733f99fc8671f45,0xb20762863d03b17d,0x3b9a8e60ecd5e54,0x71c8a20ec41d883b,0x128a20823a0a2f05,0x144745283c92994c,0x1dca4764f7d1a75d,0x96cb113aaf461b35,0x7f4d2aaa552a9441,0x54929fa58a54129,0x504a5412954a5095,0x828820848802486,0x4b2484d96cb10f82,0xc90d930b04007d00,0x7601f4020104429b,0x82000a0804750546,0x810340a000318138,0xcb8cb4505f037216,0x800900f20804020,0x8852f04001602120,0x41da0a8010a05000,0x18c09c0dc65a20b8,0x1b90b00721d14410,0x7604ae80ec104109,0x18ba527144104145,0x10915d92132984c2,0x5d71e8c87a3098ad,0x962b058ac362b3af,0xbaca48b65b45b58c,0x25a082a4947d22da,0x55228b841051535c,0x69504a54129588d0,0x8212200921921325,0x96592582c90d926b] := by decide +kernel
theorem a15 : Q 120 [0x1814410ace2120d,0x298208212311690,0x188200c0c40628a2,0x815da6484ca61309,0x65b2ce7cb39b22b8,0x19ccd9e733588d94,0x924928905525814b,0xc11dc155c0dfc50b,0x7808b82af8000a20,0x855710912814c104,0x109188a213a8802b,0xcc15d144a4576494,0xd30984d2e30d99fc,0xe666739b22bf99cc,0x36733588d91c8a1e,0x18266a3984ea6e7,0x1cc2526050e08688,0x68848270820826c2,0x692484c24d219a93,0x765b2cefe0b34366,0xa39c964107d07907,0x9f4dce0820820830,0x20fa0820830ea0b,0x6080c1d41d41e410,0x183c82d920820830,0x8a0830180fa4b3c7,0xe4d979321e4cd6f9,0x333fe4cffe636472,0x286280c0ee0ef537,0x38e60ef53738e63b,0x2b00770410402882,0x8e8a60a288e8b24,0x9077077a345e8c26,0xcb6588dc17a30d9a,0xbe163b6472091c81,0xdcd47309d4dce398,0x4c6c01dc10410634,0x41041b6d09c4c924,0x2612690cd09b2d96,0xea0bcd0d9b0b2590,0x482418c0ef3a0986,0x82401dc1041090ae,0x1041076159b684e3,0x6484c26124b8cd09,0xb2d96e82cd0d9b0b] := by decide +kernel
theorem a16 : Q 128 [0x1554c0,0xe5b94bfe6aa5f725,0x525c67ef2dca5cf2,0x5525525534ade495,0x7cbdea9269a6924c,0x2ce3ea5f09905ccb,0xf0b05a29f665e764,0x520760222083b109,0x128e7d14cf453096,0x3d84b1e8c7d44410,0x57988a22128977e,0x484ca692ebc26134,0xb8f46cb399bdce6c,0x8a9dd67338b9ccd6,0x23652952972942c8,0x4a84ab20821b6007,0x65471d963c7de3df,0x14f865c760b76d97,0x3d295215042542a1,0x9819a15041014540,0xec9df496de91e78,0xa3c30f4971e9007a,0x52a42a084a854330,0x3342a082028a801d,0x939e92d7d23c7143,0x85fe9057d25bf03b,0x3b0111041d883b1,0x2a3e8a6524b2db8f,0x6524b2d78f511040,0x31a54ef11444a512,0xd3c92994d259f94c,0xa692cbe8d04e7364,0x4ee7af39b0ce713f,0x477e8ec960335796,0x3c07a31dfbefbefb,0xed2e334bfbefbeca,0xcb0fefa4bf4afe4b,0xf4aee9d73c7b27d7,0x1379ebd86c33a7c4,0xcf67b49295249208,0x250029b823f82b38,0x1c38a267009f056f] := by decide +kernel
theorem a17 : Q 136 [0x73e817d1,0x41d9abcc5e01a03,0x7704104244a288,0x200af30514424532,0x3c909948ecc7f098,0x48edc7a345e8d08e,0xcb22df75e8c366af,0x358ed9000c480c41,0x934c4e02ba803b8,0x20821215c6882094,0x831edb6349921309,0x84c249719a433426,0xcb65ba0b34366c2c,0x96402406de04c109,0xaf3094980db8208,0x48561215c2084856,0x3a159b1a0b78dc6c,0x26130984c2493486,0x684c8ae65f74166e,0xccd859aca52c4a84,0x94a1025025441042,0x480126372497e44f,0x1a78b5c38e4837c9,0x303a52e528952528,0x410590410db003b3,0x178ec94e44721f8b,0x3c37e3b06bb6cbfe,0x92a94a1252841050,0x9410524801262724,0x93e4371a39a2c724,0x19e497dd24a54924,0xa24154a1c0a9e092,0xe0c3e085e286dc03,0x1c185c02406de04c,0x10934fde036e0821,0x21584857082120c2,0xf0c1e159b1b8dc6e,0x36130984c24d219a,0x1320f997dd059bb3] := by decide +kernel
theorem a18 : R 144 2 (p [0x13c8030821269,0x8dc0579007704344,0x340549c2082520ca,0xf36109c64f921309,0x84c249719a433426,0xcb658bbc16686cd3,0xaf92c80018c9c208,0x4884fa03b0410424,0x666f0ae06c10477,0x59b086e36484c261,0x3093486684c56cb7,0x416683bcd00f98d9]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 146 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x4652e2b28,0xf28727f1593b9ce9,0x26f267a497c95dd2,0x4f11abb88c91c8fc,0x8dce6233988ce623,0x3994c8bc89c4643e,0x2bd588c85ce78b11,0x9079cf1623577398,0xac562339aec5640e,0x73399cca6731ff39,0x94ce65365b2d9e58,0xa7bac33c1dcd66b5,0x771f7d58f7e2d33c,0x79c77d33c75c73f1,0x6aef8b577c5abbad,0x78e38dfe2f57ab57,0x78471b7c5e2d6bc6,0xbd6bf16cb4f76535,0xda9dd773b99acd6c,0xb2731a77467dd5d9,0xa32ee9ae8c79ae8c,0x39a95ea317f17777,0x1673577519aa3354,0x6533666eaec562de,0xa315ba4b158b392d,0x93ddc5babb7576ee,0x2dd75d29babb7576,0xe94c57c862ae1314,0xf6a74bf5074bf597,0x57714713f137c5a6,0x7897893a6788fa57,0xe2c45c43f16aef8b,0x5775af577c5883e2,0xd5dc3fd93f178b5a,0xf5daef160b4ef05a,0x6fbadd7f3f982d4f,0xc3dd9249318edd24,0xd2992e3343bc934a,0x64b8cc6230e73493,0x4a64cccd24d29933,0x37446694c461be69,0x2730d72666694dd5,0xdba6375766353734,0xa6694cd299a530da,0x5bf8d27c33ee697f,0xf3f1bc3ccc31c2fc,0x2dd7615e14e13ee3,0x29b8d4dc25c23ca7,0x3329ccca7335d843,0x94e660ff335da9ba,0xed4dca6530da5b86,0xd27c1dee6a0ff3d9,0xecc36c92498db6e9,0x2692683792e334a6,0x483398c460be6926,0x92694c9999a53266,0x6e88cd119a532666,0x694c9999aebabb31,0xa9b9a537576694cd,0x299a5334a60ae43f,0x184cd66b4bf05f8f,0x673304f04703f5d8,0x1b94dc65302f0275,0x3701f01729ccca73,0x329ccd7601e53007,0x29ccca6bb29aeca6,0x5385b1b9ad57cd66,0xb59753f787d99ad9] := by decide +kernel
theorem a1 : Q 8 [0x2554ab152a48a,0x84a9135623125c6,0xb11892e34aa19e22,0x9588a5622958a282,0x8228a00766be234,0x371197b88c91c5fc,0x45c4612e2301f965,0x765765a466db42f1,0x9bb8d284f8d283f8,0xbb8d38d38d2ebb8d,0x349d79aba0ba0791,0xf91b8bb887873847,0x82f80ba49552a350,0xa82080e92ab14b10,0x820812b104a545c4,0xd085285145401cf9,0xa388cadc467fe232,0x17158b788c21c460,0x1e92550cd215040f,0xdd2556296210410a,0x6ac4624b8d2a2a0a,0xaa1015d150072e67,0xe232af119f788c83,0xc5620e230df11803,0x92a3e49f398cf7c7,0x67aeeeac93cf3529,0xc951f34f1cefcedc,0x951f318ecebcd24d,0x24d24d299274ee9c,0xf9a72e693a338f24,0xe1cd75d319abb74d,0xfcd34d299a5334dd,0xcd299b79b3a2c26c,0xb658af82c361b057,0x85a679af9aba53a8,0xfa53a8fa53a8fb37,0x9a7eacd1d29ccfd2,0x9d47ccdccbd29f57,0xab4cf8473274a74a,0x766f4a731f4a7317,0x21ae3b2d3dc869de,0x96e96e4363745b24,0x94c930f318ed4649,0xa49a60e49a5fe4b8,0xcc6c9e232f737564,0x94cd5d938b35764e,0x2d46233446692732,0xef26666a8d466334,0xa66353734d34a669,0x4cd299a534590d96,0x455c17e30df8cd65,0xce5bfab2d75da539,0x67963a5395fa57ea,0xcadd7655fabc5953,0x94ca7f57abd5eae1,0x1d93f57ab5dead77,0xab09ae3f2d35c269,0xbe93e93e1355f659] := by decide +kernel
theorem a2 : R 16 6 (p [0x58a9,0x61a9504a542a4b8d,0x2a955528820a928c,0xe9294204a04a8820,0x848802523c93e724,0xc3ca5c7dc69c51c9,0xc72413d24332de4,0x102da49d45b4a96d,0xc610416468416351,0x8c129504a546c803,0x19ef98cb9c5651e6,0x3487744fcc617e63,0x474aa971aa51292,0xe34331292e34aa48,0x665bcea084adb45f,0x494a104164104364,0xed1fc767ae3b2d,0xf28727f19f1371d8,0x5bb6c0fd2a9558a9,0x412950a92e34aa49,0x454d082a4a2ba4a5,0x820a12820a49002,0x51dc93cf24b5c9dc,0x7bcd197242bc9037,0x901b7813005790,0x1b7041090ac242b8,0x41090ac246336341,0x6f1b8d84c2613093,0x4efcd2cf26f1e774,0x4bcd0a7341bcd46f,0x5554672dca8be6aa,0x8ae4aa5b950bc954,0x954954d40724fdc9,0x44f24d34d2493c73,0xb73072c72671df18,0xf1270ef09f44743f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 22 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x99857,0x85384faec25ca6e3,0x8f087718ab83f83,0xb94e66539994e66b,0xb06f2983394e6653,0x5daec55ca65305f0,0x5704f04703f03702,0xf02701f01700f007]) = true := by decide +kernel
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
theorem a0 : R 0 2 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 2 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x52cd020148,0x148140a04140a40a] := by decide +kernel
theorem a1 : Q 8 [0x782,0x1e801c100740a27,0x704200a053681598] := by decide +kernel
theorem a2 : Q 16 [0x13fb,0x18dfaaccfc4fec63,0x7eab52f00700f007] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 24 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x3c1,0x40a40803a4944928,0x10200e9003828140,0xa4902a2482494482] := by decide +kernel
theorem a1 : Q 8 [0x90,0x239e080170b30082,0x2e080b820828100,0x2902803d02803d2] := by decide +kernel
theorem a2 : Q 16 [0xbc140a408,0xfa4081380fa4944,0x928820409d202705,0x28101f4807c140a] := by decide +kernel
theorem a3 : Q 24 [0xa481481405e902,0x90280dc0bd0280dd,0x2037050290280bd2] := by decide +kernel
theorem a4 : Q 32 [0x4,0x200292497481439,0xe920025120873c18,0x2492482022100884,0xcfa8544924067c2] := by decide +kernel
theorem a5 : Q 40 [0x514,0x8002814b02815902,0x3028159020149036,0xa050281c0a481481] := by decide +kernel
theorem a6 : Q 48 [0x1b50281408,0xb41b5076ab650502,0x9b40acc020820820,0x8208201b50281050,0x385a0da8356ca0a5,0x9a0402cc8080bbbf,0xac0a054408b4022d] := by decide +kernel
theorem a7 : Q 56 [0x8610902088408,0x1289206d9d823,0xa05028159da0da83,0xb64608e9560813a0,0x6d2374d859a6d360,0xda8140a07036cec0,0xfd0281408b41b507,0x6db2303f4ab0407d,0x3691ba6c2cd369b] := by decide +kernel
theorem a8 : Q 64 [0x1,0xa76e02102000a,0x24ad06777b40a59a,0x45b019cc9995010,0x3740c90492d80ce6,0x6654040bd0324124,0x6d9d81fa052041b,0x67608f6dec0fd029,0x368100db6a056408] := by decide +kernel
theorem a9 : Q 72 [0xc0a05039038,0x2cc9102c13c2862,0x502214dc8354e08,0x6a609f249013c108,0x800004000020000] := by decide +kernel
theorem a10 : Q 80 [0x19382b82b99,0x3993e4b249b5965b,0x64dac8159240da08] := by decide +kernel
theorem a11 : Q 88 [0x289251,0x24902a1494096400,0x800002763b1bebbb,0xf897e0c04ec60ae0,0xb79f12f3276602b8] := by decide +kernel
theorem a12 : Q 96 [0x41bc19d03,0x3827b0417d028105,0xf568281b417d036a,0x50281d8105f40ed,0x90281c0104141da0,0xa0414db63a6d65b6] := by decide +kernel
theorem a13 : Q 104 [0x9705021,0x2e102cc96a08f087,0x7f06f050211e0ce,0x81087077067b5020,0xfe0ee81dc13d836a] := by decide +kernel
theorem a14 : Q 112 [0x43b1d8df5c1625e,0x13e3de51f6326f55,0xc4c29c27dedc7bec,0x6f7fbb3ef0a71ef2,0xe7b1937aae2614ef,0x31efb1937aafa613,0xe3de5cf6326f55a4,0x784fbcc7bec64dea,0xb4a7c0a076cb2070] := by decide +kernel
theorem a15 : Q 120 [0x410410418,0x9249429449449285,0x249489250a5303ad,0x496c0eb52410539e,0xf36ab077619f7a09,0xf3de6d560cec35df] := by decide +kernel
theorem a16 : Q 128 [0x10092492492,0x49b904815e249240,0xaf00400210040049,0x285404100a040000] := by decide +kernel
theorem a17 : Q 136 [0x10012,0x40105ba0b7408208,0x20c4924a14154a24,0x82bc1481481ed82a,0x14a24824a2490490] := by decide +kernel
theorem a18 : Q 144 [0x4964b2090084,0x2a14b00804d96417,0x43e17fb06b2cb24d,0xc982fc2de49105f8] := by decide +kernel
theorem a19 : R 152 3 0x36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 155 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x2714101f150a,0x33141140628228a2,0xa040a28146781d10,0xba402e0e9a2be2d,0x2e042caae0820e40,0x8d0600f492554482,0xa9000f4924b40909,0x5209246ad00cd000,0x7490cc0a105b040c,0x686c80cc0c020024,0x10180000c0200241,0x180012592882ab2] := by decide +kernel
theorem a1 : Q 8 [0x40,0x2f804005f0700402,0xe006076057496c0,0xec813d023a05704f,0x50207e08408e082,0x7f10a3314114062,0x8428cc1045045408,0x160155c0ec06e809,0xd01bec0e81e5a5c0,0x80fe076408d8602f] := by decide +kernel
theorem a2 : Q 16 [0xafd81d03cb4,0xa084b843e076c811,0xb0c14e13e28212e2,0xa146608a03145045,0x145408145028cc23,0xc50421c5428cc114,0x628a08a28281028,0xa0519ed103fa40a0,0x7f05038240af3820,0x1dc0378598077070,0x4033e016601bc10,0x419c5141140700a0,0x8228a080c5408145] := by decide +kernel
theorem a3 : Q 24 [0x3bc15810,0x42fe20520760e749,0x6c0ec83bc37d06b8,0x63a0e70df050219e,0x17e084835c10433e,0x21466282280c5085,0x198208a08a8102c0,0x2aa18e08217f10a3,0x3045045018a10a33,0x411410502058051,0x985b8281c0843e48,0x1d82dc2bd04f847a] := by decide +kernel
theorem a4 : Q 32 [0x48,0x49d76d08fe822e10,0x55003a414e179c20,0xb608087a1b6020e3,0x3b45867810b0cc1,0x41c811a0ca87f83,0x81d03da2d2e042d2,0x82083902341803f6,0x7041fe902bec0e8,0x1ec085a5c0ec811b,0xc00f81d83dd2c0e,0xc08586781d902361,0x8661efb03ad5f604,0x2d2e076408d86007] := by decide +kernel
theorem a5 : Q 40 [0x606,0x214f0418921470e7,0x41fe07102bca1be,0x83b89f8409f2820,0x830340859c025e24,0xe1ce0e81ec085a5c,0xec811b0c23e0fe0,0xe8b4b81042d2e075,0x41db640cd361171,0x3f040201c0013705,0x20c490846084a02,0x84a9a0945b00a80,0x4bf69a2bf6cb003,0xee870b017edb6d86] := by decide +kernel
theorem a6 : Q 48 [0x1c851d25818,0x84dd240a0453d258,0x1d1619e042c33041,0x72046832a083a2c,0x33c0858660820828,0x11a0c330402f8060,0x211820330a10104,0x254d04a2c8054000,0x2a02a29e0a050212] := by decide +kernel
theorem a7 : Q 56 [0x16ed81c83,0xd85167581042c0e4,0xed86db020ec28b3,0xe042072408d8022b,0xe00040b760744282,0x2be92141b6214104,0x514214660e4811a0,0xb760720f0ad7eb60,0x6db56072076c36d6,0x8a0db6a145045018,0xa28aba141150228a,0x814502836e42820,0x8a28ab8a0e4811b0] := by decide +kernel
theorem a8 : Q 64 [0x40c61edb41,0x414da6e1da68af9,0xb0a2ff3035be26db,0x6076d86d8558f177,0xd68ad7e08a08a292,0x2ed03145c28b8514,0x5ff0a28b78bba062,0x520708480010502,0x20838516f8b0cf,0x21039204682ddb0,0x3907b0a2deb02085,0x81c81db0db6c0ecb,0x208581c81d811b0] := by decide +kernel
theorem a9 : Q 72 [0x5bb0a2df81042c0,0xe5b6db6d81d109ba,0x484dc1c0e81c5a5c,0x85a504107204683,0x7820c9863e28ae,0x42062408904d019,0xcc9863d60410a039,0x3241249a03399b0,0x20cc08c0c8088609,0x6e0720e2c0840e5b,0x20468061c5a0192d] := by decide +kernel
theorem a10 : Q 80 [0x2,0xcc19790106f55f43,0x2f81670220326408,0x33aafa9a0339d810,0x4407032424110892,0x3c0ed70ac8c0da0b,0xe01db020e9b6d203,0x7b140228a0504100,0x8a08b058dc96c067,0x3332ad041d82808a,0xfa0648249682ce05,0x406d408b41644de2] := by decide +kernel
theorem a11 : Q 88 [0x2da2da8316,0xdbd8dbe16d945140,0x628a28a28a331451,0xaf14514660314514,0x53d8a2db68368a85,0x45018a28d38a08a,0x8140814500def5ec,0x228a28145041008,0xa28a2822c16362da,0x2da83175ec67ed16,0xd945140628a28a28,0xa33145145018a330,0x18a28a28a298ed99,0x9b410760a020fea4,0x924927781dae1591,0x81c32e0ee01d9ddc,0x1db4c4ed36d34067,0x3332b0208501c819,0x2092022cec0228a0,0x5041008b08a28a33] := by decide +kernel
theorem a12 : Q 96 [0x2d,0x141b6d428a28df8a,0x8a8514504514516,0x8a0db6a141140628,0xa34e85045408a282,0x5140a9b91c8f5a2,0x8a28a28a28a28a28,0xc51451451537239,0x1eb4514514514514,0x5145018a28a28b68,0x36a0ed56ca28208b,0x6dec67d0a6829036,0xdb6836a0f2b65041,0xb67636f6dec67c1c,0x936811b0b6d06d15,0xa08a031451a7141,0x150a81028a01170b,0x3b008a28a0514104,0x228a2c228a28a33] := by decide +kernel
theorem a13 : Q 104 [0xa9b91c8e47a,0xd145145145145176,0x418a28a28b6836e4,0x8228a3ae28a37e0,0xe4811b0b41b5076d,0xb231e756836cec77,0xed4ab0427d036b27,0x821669b16da3bf6d,0xa0da83b6d919ed5a,0xda83b6db64636e9,0x56084ba06d64f4d8,0x59a6d3768a0db6a1,0x451475c5045428a2,0x8228a28b6d045b45,0x45018a28a35e28a,0xb04514515560884,0x502da0da83b6d918,0xe7ab41b67638f6a5,0x58211e81b593c10b,0x34d8b6d1c7b6d06d,0x41db233dab41b507,0x6db2319f4ab0421d,0x36b27a6c2cd369b] := by decide +kernel
theorem a14 : Q 112 [0x2d06d4,0x1db6db2321756836,0xcec71ed4ab042dd0,0x36b27821669b1b03,0xb2c08a28ab03903b,0x236181d96045145,0x581c81d811b0b702,0xe1481f2c3306db7,0x2072408d85a0da83,0xb6d91907ab41b676,0x3bf6dec71ed5bb04,0x2bd036b27a6c2cd3,0x69bb703907b0a40e,0xb036db6ac0e40ed8,0x6dadd853de06db6d,0x581cb6db6d937b60,0x2b6d64d8847fd26f,0xc3eeb6db6187bc6] := by decide +kernel
theorem a15 : Q 120 [0xb60339926654,0x6621f8a0218e819,0x11209087ed80ce6,0x6655a083398312a0,0x217e81920925a283,0x6da85045018a28a3,0x7e85045408a28205,0x140b6836c428a282,0x280c5145140a4a14,0x6608a8540816016d,0x6d8811451411406,0x28a28a05250a3304,0x540a040b0036a146,0x628208a2a14d0520,0x6db6d06d41c56cb6,0x820ceef615b28392,0x6d023416da42e0db,0x3b20fc81b6763cf6,0xdec73c540e4811b0] := by decide +kernel
theorem a16 : Q 128 [0x4d019ccccac08214,0x7206482496836ce,0xc8be2b419ddec207,0x2408d05b019cc999,0x5019887e280877a0,0x6404482d06d41db6,0xc8c8bd5a0833bbd8,0x5bb0439d036b27a6,0xc2cd369b96eb6d06,0xd41db23655a0db88,0x9edc43f6a05821be,0x81b593d361669b4d,0xdb019cc9332a0331,0x13c5010d740c8089,0x4844f6c06732665,0x5a08339906254043,0x3d0324124b4506db,0x50a08a031451475d,0xa08a81145040a28] := by decide +kernel
theorem a17 : Q 136 [0x9bdb0,0x149bd610d0d26f0c,0x4aeb6db6188dc690,0x99d3720d534dcca0,0x86a64bf249208402,0x57c10961007dc212,0x8874212110000001,0xf0c35386149c30a0,0x49f0c30c28123aa9,0xc30c2b2854553854,0x10f5e71a6d90bdb1,0x81db423f5803f2db,0x6c92a911bc048490,0xf78010530414822a,0x5b019cc99956c06,0x73b4c4a808bba064,0x824968a08210a0e4,0x18a28a2de850640f,0xb89408a28a05145] := by decide +kernel
theorem a18 : Q 144 [0xb69038b6a0e77,0xaf768b6ca28b0314,0x5145145b58a28a2c,0xf4a831451451452,0x6fbde076b8564607,0x13b89f8076c0bc0e,0xd36d899e6277c0b3,0x8110193288164bf6,0xc0673332ad041d82,0x8089ba06482496e0,0x720f6145bd60410b,0x3903b61b69a0320,0x7266560410a03320,0x6480b824908fd360,0xe0740e2d2e042041,0xcb6408d0600f4dc8,0x31293786254c4cf0,0x43534bcf24904544] := by decide +kernel
theorem a19 : Q 152 [0x5b019ccccab4107,0x60a0229e81920920,0x2ce808a3c06291e8,0x28ba4d03187850fb,0x6d273b6da680ce64,0xccac082140720648,0x2496da08b850720c,0x5d05356970210396,0x408d05b81c83c293,0xfac08216072076c3,0x6d6da2839078527f,0xd81081cb2046c051,0x53723d68a28a28a2,0x8a28bb20c5145145] := by decide +kernel
theorem a20 : Q 160 [0x248149429248,0x2430002044202010,0xc360000020442020,0x2186c0001240a4a,0x1494482a90492d8a,0x1e036a046c283852,0x7f8b0cf021039640,0x8d00385070a2df16,0x19e0420720502340,0x2837bc01145028a0,0x8a01145141160b53] := by decide +kernel
theorem a21 : Q 168 [0x1369b,0x4da14514529f428a,0xb0221140a2e49b4d,0xe408a29538a294f8,0xb90a10a361526e4d,0x439a2f3947822189,0x362a6c514516bdc5,0x1702211725e70bce,0x5828a2e1618c5c2,0xa87688a5d147a297,0x768b4b850b4a083,0xb05868b147822c14,0x5150a33045040a85] := by decide +kernel
theorem a22 : Q 176 [0x30783dad,0x798a7b15915562b0,0xc5627041c2957c58,0x6793616cb0586995,0xb26655ba608a5d41,0x8915bb614abd60b,0x2c211b2130db431e,0xd9422a6e21411451,0x6bdc214662e42842,0x8d0556ed853da4da,0x6d36b65b0870db24,0xda6d368514514a9d,0xa2a141108a05145] := by decide +kernel
theorem a23 : Q 184 [0x39f,0xecca2c7857e2642e,0x647141db6cb6858f,0x32ebed053539fe64,0x72b70092b6db6c16,0x1a4057ee7e295b8a,0x2b238a2a14514515,0xa2cc18c1c8210e7,0xd96602e06e517e0,0xe4935aedf5e676ef,0x7ef48fe0e4c1e0e6,0x79da7bcce55e61e8,0xb7c1e0f686d798a7,0xb15915562b0c58b7] := by decide +kernel
theorem a24 : Q 192 [0x9,0xb498862d8f323e05,0xe0de637c1c930783,0x92621dace647c0bc,0xc3dd3c1ec1edb5a4,0x31591591c5058ac3,0x164bf07b07b6d690,0xc564564714162b0c,0x592fc1967809b47d,0x8cafc1776ec6e59f,0x83c182184ec656e0,0xbb1c2f07b07b6d69,0xc5b18ac8e282c5d,0x9f158dc0c0010870,0x262d8e747c05c637] := by decide +kernel
theorem a25 : Q 200 [0x1841da00210b7d6,0x181000008c109402,0xdf084a0820c41000,0x69042df1061618c4,0x3189b0da482459c2,0xcf2d792609d8ec7b,0x73f3bbe77fca8e0b,0x5c009affd8ec77ce,0xabf132d7008613b1,0xd8d8fd57e1783511,0x67821f0d92c70586,0xd51f0724c1c93336,0x84f2ebe05efde50f] := by decide +kernel
theorem a26 : Q 208 [0x21ed000145e4209,0x900004924a0b58f5,0x8676ec7ec48fa492,0x48281e60f619cab0,0xc3116e9205250a4b,0x240bbd2096490294,0x305ac7ac33b76366,0xbbd25522ef8890b,0xb615a9a4aae10414,0x4103509098002088,0x5ce10082d1008018,0x85ce80416181000] := by decide +kernel
theorem a27 : Q 216 [0x12,0x5522ff8090922f70,0x20a60829040124b,0x405ee82c2819a033,0x5b041643009252a4,0x904920aa412c0100,0x21280109402820ae,0x9800924908253c48,0x38673ac4ab8cf79a,0x498d5a050640c40c,0x1200008aee0005b6,0xb2504c8000000425,0x1250480320000] := by decide +kernel
theorem a28 : Q 224 [0x35f04f609,0x978266e2a40ec6ce,0x6be6ae69e67f6a35,0x7c0e75e14f681347,0x33732704c3c1db6d,0x842317bec0d3c134,0x73da045018a28a63,0xe08a28a28a21028c,0xc51419f8266e7b40,0x8a0314514c5c1145,0x145044205198a283,0x2fb41327150208a0,0x314531f04514c5c1,0x45170a1020519e1,0x4020820a0c104130,0xf045b41040608208,0x308a330410418450,0x18208a60e08a0a52,0x20aa41549640bfd2] := by decide +kernel
theorem a29 : Q 232 [0x20820e14,0xe1e2c33c0840edb2,0x81195d01bb831d7,0x3328dbc1d8625030,0x4dc1821115901bb8,0x39d7b0a70f81008e,0xd03b6d842317fec0,0x190dfcddc280e654,0x36f92d46ee6de0b2,0xc96821280c88506,0xe0c4a060a0c108,0x8ac805b41b620450,0x41140628228205d5,0xa3307208102aba0] := by decide +kernel
theorem a30 : Q 240 [0x80efc0dc75,0xffb1d8ef9c1713c1,0x9df8043b1e2fd8d8,0xfc170b3b738f79b0,0x3eefd8da1d571390,0xedcebce9ce5d81db,0xfd81ec6d0eab899d,0x7c873e71f24933cd,0x81d81f58f343e55e,0xe99d39cfedb668f7,0x98ac0e2d8c568715,0x562c4ce5ce3f6db3,0x47bcc560716c62b4,0x38aab16260c8b020,0x1250330304222b20] := by decide +kernel
theorem a31 : Q 248 [0x924140ab07b,0xce758618d0f479e,0x74e7b6ffcdaacd3d,0x87133cf491cfbccf,0x79b559a3b0fa68f1,0xce5cf6dff9b5599f,0xb0e29cf1d2471ef3,0x3de6d5666ec38bf4,0x900002c70c331d63,0x7c2a3e0c1dfc804,0x21ce1d8ec718fe02,0xe2a3e0e4924d79f6,0xfaf58f5ebedde50f] := by decide +kernel
theorem a32 : Q 256 [0x2,0xd06db502280c5145,0x1bf045408840a284,0xda6d368514514a7c,0x5150a08845028a2a,0x4924154154822d70,0x130c86465c162a1c,0x2a38040000406680,0x492c1daf86ceecdd,0xff6a8e94877e4367,0x360b36fa87547478,0xe76e7b6a7cdaacd7,0xd8713479e78e75f6,0xb3de6f766affb807] := by decide +kernel
theorem a33 : Q 264 [0x2002016,0x18002dc0e41e14f6,0x81d6db6820e58423,0x6168a08b6da08a28,0xa29efa150840a285,0x9a94f3d041059a6e,0xd00767b6591df558,0xed86db807b41b6d4,0x8a031451475c115,0xa21028a30783db5,0xaf314f62b22aac56,0x18ac4f68a08b6da0,0x8a28a29eba150840,0xa2859a944a8f1d04,0x1059a6ed00767b65,0x91c7558ed86db9f7] := by decide +kernel
theorem a34 : Q 272 [0x249281e,0x6355c49be558d5f0,0x7ce0012a60040088,0xeb6c09ffa861000,0x218610e33817,0x1b5e30e74d24a549,0x209259207ee90c92,0xc00010940c221800,0x95b92d2ed854b5b6,0xa582db6c9bdb05a5,0xc9b4d85a5d82d2ed,0xb01955f600084040,0x40fbc6181f3e000] := by decide +kernel
theorem a35 : Q 280 [0x252c4a,0x85104109200484d9,0x6487c164ad79304f,0x68a08b6e408a29ef,0x8a29ebe410d85b81,0xd853ddb6dab2c211,0xb000087b000281e2,0x2026c00012492512,0x103cc1ec33956379,0xc1fba6f6c29ed369,0xb4dad96db61b64de,0xd80b5359369b0b05,0xb6d80d924924a40f,0x307b0ce5586183ef] := by decide +kernel
theorem a36 : Q 288 [0x20,0x80430c105f00024,0x94a9250a491f7c48,0x2a904925b0040000,0x160000125524178,0x95082b5348f9c208,0x288208484c000010,0x80586000b45045b,0x6214114508519e41,0xd0414192022c831,0x2854211204a58950,0x958820849002426c,0xb244e0b256bc9547] := by decide +kernel
theorem a37 : Q 296 [0x4250,0x2218009249249249,0x43756a515926b56,0x2dad12814924b52d,0x2edb0b924b05b6d9,0x37205154de990bc2,0x8ac5e70a2b248045,0x644ded82d2e4d85a,0x5d82d2edb01955f6,0x910bd372089b8a2b,0x109c49249179c69b,0x6586db6883eb65b6] := by decide +kernel
theorem a38 : Q 304 [0x210104578408,0x6a708490940415c2,0xa49227a492092890,0x4374b24aa489f122,0x384a856a691fb841,0x510410dd09107e0,0x9252a490494482a,0x904b00021288221f,0x8425050b40090040,0x425002128054c004,0x8000042588600240,0x21f820000212a012] := by decide +kernel
theorem a39 : Q 312 [0x6dc104e42b2a615,0xc2080308af236159,0xb6b8dc93c6ce6732,0xa73901b60150a00a,0x12c3236840505619,0x53408b08a0830820,0x36f026084a4f0820,0x45f887e269b217e8,0x4c902aaa48be9295,0x24a1494a921120aa,0x414492138040084a,0x425050c0049252,0xa490495482890552,0x92f3a4903525920,0x89e904b2494a9206,0xa494552088e90496] := by decide +kernel
theorem a40 : Q 320 [0x8c10940425,0x7000000f4928359,0xc7ac49bedd8d6f08,0x2e0012a602002db0,0x28cea18400002004,0x250101c212820c41,0x4083c820a33820c,0x790413ff0410418,0x41e4104106020830,0xc2640008618cc09e,0x5c4df9fb8a1e004,0xdf0042500dae0125,0x41120008618dc,0x30c30c0a1edc6e39,0xe18618503543db86,0x142a84072150894d] := by decide +kernel
theorem a41 : Q 328 [0x1008210e04f33017,0x391e23fa6e4cca6f,0x4c91e12f3a3ba924,0x82489bdb0a92f936,0x16cb6db0db4891e9,0xb9326e6490e8df24,0x9225e71a6d851b68,0x8ffb6d91dc1da2d2,0xe46f0b4a083b0586,0x8b26e41aa6937b05,0x158149240244ded8,0xb53582c16db6036] := by decide +kernel
theorem a42 : Q 336 [0x2ddb0a96,0xf82cb0846c12bc1c,0xe8b4b82d2820e08,0x6830cd24920aa0ac,0x4824f809864324ee,0xb0b5e117c002253,0x80011da114226c00,0x124a182d63d619d,0xbb1b3089e9249004,0x30130cc818d98447,0x4dc49f920c13659c,0xbcb5fa09f247a4f,0x82184d964161b487] := by decide +kernel
theorem a43 : Q 344 [0x2ddb0a9afb0875bb,0x61533f610ec18385,0x4d7c2a67ec3263a0,0x425b4498e95e95a0,0xc999b41d824bf504,0x2241683907b0a2df,0x81081cb0846c2d93,0x336ec1257a821120] := by decide +kernel
theorem a44 : R 352 4 (p [0xc0,0xe892fd256c935a0e,0xc931c43260649360,0xb21089060c1c0822,0xe152de2d82c821a0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (A (s a34) (s a35))) (A (s a36) (A (s a37) (s a38)))) (A (A (s a39) (A (s a40) (s a41))) (A (s a42) (A (s a43) (s a44)))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 356 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0xfe08207747608d,0x28828fa8c3023482,0xa20fa2a288a283e,0x80511623a224c149,0x88d2881bd1033a20,0x817d148e22a22828,0xfa8a2057c8e15114,0x147d472391169441,0x45021144238a204f,0x15dc2e818b85023e,0x15dd2bb2b7151745,0x47d4407f91c2ba2f,0xa28a2ba28a28a28b,0x8fa28a2d22ba2ba2,0xd2ecabd101b8a03c,0x2e77b8b85017e14d,0xc0277403e2a2e8a8,0xfa8e470a4a38bb2a,0xf14062fa28a2ba28,0xa28a28b8fa2ba28a,0x48ae81b084810902,0x1280cc0140801708,0x12c0090406000009,0x2fa1b091090a8,0xf921220848570,0xb0001e0848661389,0xdb1a4c2642612000,0x2e948800f129068a,0x8ca44a44a46228b0,0x6304a46329169140,0xaed32992994a4954,0x90b8001d04954962,0x1108214d14624b8d,0xa2841542a15dc40] := by decide +kernel
theorem a1 : Q 8 [0x65c11411,0x607a1c056d8a081d,0xf228c02b6c104504,0x628a080c5145145,0x15d008a28a2c170a,0x6c149c29b050c786,0x1c2fe177140782de,0x2e81859e062e14dd,0x2847dbce2839c17e,0x2827d7ae08fc15f0,0xab8a4817e5023b41,0xc5018b0314514062,0x8a28a2c0c5660628,0xa2922b229a2853c2,0x8e13f440df85770a,0xe81e1426fb0a12f,0xc8849f0aee141d03,0x1761423fb0b4e042,0xd2e072046c3009d1,0x8b8aee17467c508,0x7e1420f8545d1519,0xa3a391c2d28e2eca,0xdc57457451457451,0x4514515d745145a4,0x5745745a5d00f83f,0xc1ee883bd1041ce8,0xa47114147d45106f,0xe45106be44514147,0xd44544502d291c51,0x514502114423883,0x3c18e2bb85d03170,0xa0bfc2bba57650e2,0xa3ea20b7c882bf0a,0xe8be8a2ba2ba28a2,0x8a28b8fa28a2d22b,0xa2ba2d2ec9bf029d,0x10510413f1232822,0xfa88b9115dd05252,0x38a288a8a31238a2,0xfa0828a28828188,0xc08aa09704147023,0xf046944147d45408,0xd208288a8a208705,0x114545d00c449451,0x160a4a28bf1f4449] := by decide +kernel
theorem a2 : Q 16 [0x96a36a20db6,0xa151476a0a3ea389,0x7b44510efa8a8a8a,0x22ba0a3ea391c8a3,0x4ad8a20a28145104,0x228846d170aee418,0xb850ebe15a0f8d15,0x1745751f510e7e47,0x221c7d88ae8be8a2,0x8a28ae8b88be8ae8,0xae8be8a28b48ae8a,0xe8b486bd10410c3c,0x48e28828af5c2465,0x151141c4b472380a,0x4a46504105021181,0x15437e2ba0f71410,0x53c0c5c1b715dd05,0x25a037ca1af44104,0x2fe1970bbc412794,0x1de0825c0fe1019e,0x50410502167000dd,0x5041041d41041018,0x30e25ba082030415,0xeb8208208a8ba080,0xc101820820306114,0xd7567e08208229ae,0x8208a2c2080d107b,0x8a0e81e1434fb0a1,0x9fd85141c285bf2d,0x2e042d2e072046c3,0x3c5d105382280f0b,0xb0aee829ab4a0e17,0xa1678b4b81042d2,0xe075041db640cd26,0x2410721701691414,0x51805a4104514504,0x514515d00c149145,0x160a48a2b83f4149] := by decide +kernel
theorem a3 : Q 24 [0x2d98514116062,0xa2ca985041085c68,0x22a0c5c68a28a24f,0x50c628300a811455,0xd38a281400e28a2a,0x368b85c83170a24f,0xc29b8d15174547d4,0x72385276228be8a2,0x8a28ae8b88a2ba28,0xa2e3e8a28a48ae8a,0x68a48a2c0c5123ed,0x688fedb41041823f,0x45170b03151117e,0xd851078a2af5c3df,0xb5a2875c50406282,0x2820314514514581,0x8a2e145170a288dc,0x1870a888bf615c1e,0x2af5c5113eb45683,0x8228228a2887f681,0x8a28a2e14517614d,0xc29a28a21796e14d,0xdb1a0e41ec4bdb1b,0x30a21751546dc2ec,0x2ba0e418bb0a20fd,0x85707ac6e0410b03,0x903b023608da2bb8,0x57720c5103e143ff,0x850fbe34545d17d4,0x5068e47234e258ae,0x8ae8a28a28ae8ae8,0xbe8ae8ae8be8a28b,0x48ae8ae8b4a20821,0xef143cf8234a30a2,0x8a31146904104545,0x1a5147d008a2c445,0x17444982928a21df] := by decide +kernel
theorem a4 : Q 32 [0x12d145045650a1c,0x4ef14b7625ed8d98,0x510bec2ba0e144ff,0x9625e0410b0396d8,0x1db0143cc289ff0a,0x2822c0c545952d14,0x1042c2e145144de2,0xe370ab1a28a28a28,0xa28b2d45106db523,0x89791c6c4510efa2,0x8be828a210b8a20,0xa291451051451088,0x9dc501e1740c5c28,0x9bf0a6e95d6f38a8,0xba2a3ea391c2928e,0x2eb41c5018be8a28,0xa03145145145c7d1,0x4514915d14d14975,0xc720ba63419ccc4b,0x931b26133a8ae989,0x60c13097e28ae041,0xa0390320224185c,0xe81ed3097f0ac81,0x4107698d80506014,0x3b03aec257db4db,0x4c4ec6ed20bb1b39,0xc4b984af34c8bbb5,0x9ce25cd3415d17dc,0x298c582ba2ed71b8,0xddae2527897b13b6] := by decide +kernel
theorem a5 : Q 40 [0xbd,0xe076ba1c2b230385,0x153e170c0e4d81fc,0x3b60582083a6d31,0x326c2a7bde076ba6,0x370ac8bd820ed668,0x29a303b26c0ee01d,0xb12f6075c0ebb4db,0x6376c4b989989bda,0x20ded1d7b08828fa,0x8a30a288a7c220a2,0x2a28805145155822,0x83e8a0fa88b11462,0x34c16982d29b9910,0x5369b51145dc8820,0xa3ee08d291c6822f,0xa8e258a8e25c4457,0x5455106245028a28,0x82c108a211c7691e,0x8724f0ac8d30a5e4,0x708203828b01d742,0x1ef1851f0eda4e66,0xdb6da4360b6cc683,0x39d26364cca8ac84,0xbb60339d30a5e625,0x5a083b05010f3a06,0x404483230c8e4605,0xb5104070a22ba88a,0xea201d5185102a30,0xa28c28a3ec445151,0x828a8cb510451eca,0x88a2ee44117d0514,0x42d8a38d051f70ba,0x228877d4c51051f7,0x228d281451042288] := by decide +kernel
theorem a6 : Q 48 [0x4905,0xbf25b019ccccad6e,0x931b2626d9b5da28,0xac0413ea4924920b,0x6a20db6a461a8a38,0xd051c4b4712d1515,0x14544515115d1514,0x6944145228a20a28,0xa227781daad85646,0x76145af86070afc,0x12e01d974e0ec0cc,0x4ed36920ba63419c,0xe931b26654564044,0xc2cf8b0208501c81,0x901120d85af3bc0e,0xd74c2cfc2b227608,0x3b58b414d181d856,0xe08f00ecdbfc0ebb,0xabf6989db4c4ec6,0xed3b441474ee7611,0x51f5148a288b1c2,0x20a22a2880514574,0xe283e8a8ba88311a,0x5144582d288aea30,0x57f32208add95114,0x5dc8820a3ee08d29,0x1c6822fa8e258a8e,0x25c445754c51051f,0x51c8a208740a28ae,0x9d104238a288936c,0x6ce74c2af9a645dd,0xace74d313312c5f7,0xba0aecdae3712cd,0x59fed71293db13b6] := by decide +kernel
theorem a7 : Q 56 [0x35b6a20db6a44,0x577222bb91446ee8,0x8aea288d7d14467e,0x8a17144145228a20,0xa28a227688288a8e,0x9dcec220a3ea2914,0x5118384414511514,0x4220fa8a2d27141f,0x4545d44145188d28,0xa27b44582d288aea,0x32db46de8da8aaed,0x41a36dec6ce2c8cf,0x62ca8aad1f46bf03,0x4466e8a230f1978b,0xfd1c5155a3ea28a2,0x8a20b747147d446a,0xe8aad1f51451a513,0xda27b469bda20dec,0x5bdebd844147d451,0x851445de11051445,0x45100a28a2ab441f,0x4545d141f5145116,0x228a27b88d288aec,0x169b6d1a7a36a2ab,0xb50688b7b1a3db23,0x3d8b2a2ab47d19fc,0xd119ba288bdc64e,0x2e747145568fa8a2,0x8a2882bd1c51f516,0x93a2ab47d4514694,0x4f689ed1a6468a6e,0x4723145b5107d451,0x4465e8a2327441f5,0x1451445451451451,0x47d451145451145b,0x463f6a36a36a0d11,0x6f631715176d951f,0x51f511878c1c5fe8,0xa22f71778b9d1451,0xf51451451751c514,0x51451c7d45146945,0xd45d46916dd26364,0xccc80cc2df8ad041,0xd8280829d4901920] := by decide +kernel
theorem a8 : Q 64 [0xb6d1dfdb6836,0xa0edb6467b56836a,0xedb6d918c7d0a8d,0xa2ba0e25a3adbd8d,0x1f5a2bab12d56083,0x3d036b25c10b34d8,0xb45741b50768aeeb,0x45775b231e3ac33b,0x6d1dfda0db3b1cfd,0xaad06d9d8dbedbd8,0xd3ed4ab0418e81b5,0x92e0859a6c236e15,0xd0720f0a3b7d851d,0x7ec28e9d619dbb61,0x5d070a397cb12f03,0x6db6ac0e40ec08d8,0x2368b85d8577614f,0x76e15dc28e3f2c4b,0xc0db6dab0396db6d,0xb0a0e428a0505145,0x1451028228a28a01,0x1456938a0fa28ae8,0xa0c169145160b48a,0x2ba2c9d8a2822d0f,0x422a27b02837bbde,0xbda37b028228a28a,0x28045145558a0b2b,0xc515d14574514516,0xa28a7b82b6c515d,0x14576db473e2e1cb,0x8aabc831c7c0c5c2,0x9ec6fe7bd28aabb5,0x73b1b3ebd8d1ed9,0x18c5f4a2aac5818a,0x28a28a0bf14f62aa,0xc56938aab160628a,0x2803c53d8a7b1470,0xf23141f70a88dff0,0x20315372391c8f0b,0x68a28a28a28a28a2,0xec83145145145145] := by decide +kernel
theorem a9 : Q 72 [0x4b6d21,0x3db6da41fb6d06d4,0x1db23655b8d06d41,0xdb881fadc3f7b6d9,0x18f3d45451411556,0xda839d8b7bb448d,0x942ca0b041ce81b5,0x92e9b0b34da6e5a8,0xda8836da91c4b051,0xf51c4b88a23e7515,0x151051f4147d4514,0x5108d291c5105140,0xa2882114448417d6,0xe05ce74c40f9998a,0xe4480fb59c92d6bf,0xa12f4c4bab3f8ae0,0x5a3ee474441bf31d,0xae25e25ed76c4e25,0xe25e265a8da8836d,0xa91c4b051f51c4b4,0x51447bea2a2a20a3,0xe828fa8a28a211a5,0x238a20a281451042,0x288907ffadc4b9ce,0x987ef33315c88fbf,0x6b3925ad7f4d0978,0x97567f15c4b47dc8,0xe45106bcc76b8978,0x97b5db1389789789,0xb6d46d06d45220a3,0xea288f9d14511efa,0x28a28828fa8a28a2,0x11a5238828a40845,0x108a29b91c8c5d6a,0x2883ea28a28a20fb,0x9145d45145115145,0x1451451f51470a8a,0x3b223d7b51b51b50,0x688b7b1e78a89b6c,0xa8a237747d47d445,0x8e8a229f451251c4,0x38ed07451f514514,0x51751c51451451c7,0xd45144945d44d449] := by decide +kernel
theorem a10 : Q 80 [0x9240,0x66227c5ad9b50673,0xa69332a2b6c0673b,0x4c4a80889d032022,0x4136145741151223,0x8ab0ce5a2820842e,0x341c83c2e828a217,0x5311411607851443,0xe81145040a28905d,0x31a0ce7498d9332a,0x2b34c4b06621fc51,0x5c08214072064044,0x830ba621fe076b85,0x650a282085811503,0xb5062f5f4d062543,0x183b61b69085f6c0,0x6732665490dc8cc6,0x8339d261fbc98d51,0x5b410672312a020f,0xf40c808905b8d06d,0x41db897adc6cb646,0x437515b6d06d9d90,0x9ed56820ceef6102,0xc107ba06d64b8216,0x69b16da0db6a4414,0x7d4514511eba1510,0x45f4115d44544502,0xd28575105140a288,0x21144444db70b6da,0x2ba0da83175a2bba,0xd91b2b0ce5a42fb4,0x1b67641fb55a0db8,0x82f6e1ffda816083,0xbd036b25c10b34d8] := by decide +kernel
theorem a11 : Q 88 [0x96ec683907b13,0x9f6149bea2b6db85,0xc2eec1c831761595,0xa5c08216072076c3,0x6d6da42717779062,0x7f818a4d7c2933c9,0x8e4bfd28b68e5c57,0x67da839debddb231,0xde945dd8b0314514,0x5142de2dac5dd8b1,0x8717762c0c514500,0xb8b6b16d6291fe41,0x6fec27fd31aeb3ad,0x1c7ed673a69898ae,0x34581e170a2859e1,0x8f1b8dc6e376c6e3,0x71b8dd896f7bc0ed,0x70ac8bd820ed6682,0x9a303b12bc2be01d,0xb02f6075d8dda6db,0x11de627636484a79,0x2d80ce66656b6634,0x19ce9332a2b6820e,0x98280855d0324124,0x4dcc2927f0a2822c,0xc545952d1410421,0x71a08b0317125c51,0x45247a8a8a0c42a0,0x45145058a0514514,0x8bf2121f623fe361,0xba625d662b936387,0xd34c4c6d98ae23bc,0xc68b85148df1b233,0xc570a45fd8dc69b8,0xdc6e24d22be271b8,0x5918dfc5772f5c5c,0x2e159c68b889e2ba,0x8c0c5445451117e2,0x58a8911c57457457,0x45771a6c0c514574,0x574514574574515d] := by decide +kernel
theorem a12 : Q 96 [0x5b68a03c2,0xfb9062e149be5072,0x5fe14dd287ddbce2,0xda3a716d41cef5ef,0xa4db28a2c0c5145,0x145745645145174a,0x8314514915d14d14,0x99b0a08a2a888a08,0x210b8d045f45c4b1,0x45c6c145754c4506,0x150228aba714102,0xe228a27781dae90e,0x15913b041170a2a7,0x9858303a065c03b6,0x5e075db69b66662,0x769d8a08b43145d0,0x8a8941c0a0837bd0,0xa08a2e140228a2e,0xec505b2e28ae8a28,0xb05145b5c168628a,0x2bb3614114551114,0x1042171a08be8b89,0x628b8d828aea8a8a,0xc42a04514505820,0x5140b8c84ffb6033,0x999956820ce60c4a,0xd683b50673a68312,0xa2b010c3a0648248,0x2db31a0ce7499951,0x5909ffad98160ce7,0x4999515b410760a0,0x217f40c904909ef6,0x909f02e722df81e9,0x99277b315d6907f6,0xb39c2d79896f3131,0x5c0b143c0f5b9362,0x3f0bbc676b9b7f81,0x7a07b6273399c487] := by decide +kernel
theorem a13 : Q 104 [0xda6149dfa69,0x23d05174d340c48f,0x3147f6da4e76db6d,0xad80ce64ccad302c,0x1989ff1456d041d8,0x28086bd032022412,0xdd8960e41ec4b985,0x28ba8aed85dd8385,0x26be5a5c08216072,0x76046c2417605ce,0x74c4e79998ae4476,0xfb59ce9a6262b816,0x2fb85d050d3cc76b,0x897897b5db138978,0x978996ec683907b1,0x2f614a1ea2bb6177,0x60e1493f96970208,0x581c81d811b0936c,0x6ce74c6cc6c57223,0xafdace74d31315c6,0x8bee170a2867e63b,0x5c6e377bb6271b8d,0xd4db68a0e41e14a2,0xfb0a50fdb0a0e149,0x9f96970210392046,0xc01141f70a8931c5,0xc080f615d1454dc8,0xf6b4514514514514,0x5176418a2e145176] := by decide +kernel
theorem a14 : Q 112 [0xa1002002d86,0x861000ce3ce1ee32,0x2aae3a1e14be3c7d,0x240a4928905520aa,0x496c086026190c8a,0xb01b05274954a58,0x9509294208288208,0x49002486484d964d,0x5921b2616009404,0x150173e105401100,0x430870271914172,0x4af0372160610411,0x73e3086310c6309b,0x924953a9c6d90c9,0x6cba0b259ac96c32,0x5c4e6b45b41b6d51,0x145d471a0ef51c4b,0xc8e25c4457545454,0x41051f4234a44145,0x28a208451185045,0x6513df40437f0188,0x5b663419ce9332a2,0xb24066253c56820e,0xc140436e81901120] := by decide +kernel
theorem a15 : Q 120 [0x9b4,0xd8b85c2e14b1f853,0xde3454512c3e44af,0xf912bbec45145145,0x15d15d1711451457,0x7d169958ae8a2d22,0xba2baec856fc9bd3,0x4c4b9999912b3e84,0xbd33b15c8e472255,0xf44a8f36d8dd7129,0x3c4bdb6362a8955c,0x501e170b852a7e14,0xdd2bb6b151745451,0xc8951f0a4a38baf2,0xf140628a28a0315d,0x14514514917115d1,0x4524574534555d00,0x901b7a1304247309,0x4980db820821215c,0x20823a159b1a3138,0xd92130984c249490,0x2924920b0b58f586,0x4497c56cb8fd829f,0xa45b48a7e8b695ed,0xe86840b7534ab68b,0x695082091a95c820,0x8128b60b648d8dc0,0x28404005b0d08,0x12d73d7191777215,0xf0a6f1f9e012014d,0xf026084857984a4c,0x297c104242b0610,0x910905278e898d84,0xe371ba130984c249] := by decide +kernel
theorem a16 : Q 128 [0x13724,0x9a30be030609e623,0xb2ce05e5fbe777e2,0xb7a6c51451451451,0x70228c33bdbcd13d,0xa2ca2ab45868c4d1,0x2b3b0bc0a05828a2,0xe1618c5c13643442,0x68b28b2882d10da2,0x55f4929524928820,0xa00430130c864505,0x80d8858a9bd3498d,0x9332a2b24c5af893,0x7a62b7840aaea022,0x18249137b6c4bdb1,0xb30a5b7515d85c29,0x69f2c4bc9b0b6581,0x10e1b690b5fb169f,0x4374c6bacc5726cb,0x1fa6989731315c2e,0x170a59f14a9f15db,0x634dc4a4f1bb138d,0xc69b1589b45369b4,0xdac8a389791c4b88,0xa259751514515144,0x54512b38a11a50b8,0xa28a44110a211451] := by decide +kernel
theorem a17 : Q 136 [0x30783d34d,0x3173e61452e3c14b,0x7f36db6db6d916f3,0x3d9edd65d55bac37,0x58df6c8a2b6e9828,0xa090621ee1b2ce05,0xe0de5c7e2d7dbb65,0xa5c16586c05b5c8f,0xd62b22eec5fd8ab5,0x714b4e261b6863d8,0xa4344262b22b228,0x2c50d8a59f4954a5,0x8950929420828820,0x849002486484d964,0xd059347726176ed9,0x695369bcb65b61b0,0xc3315e77b3d8b9b1,0x5562b0c5e98a58f4,0xda6c5428a2a14662,0x8a8504502dede689,0xed1cda2ab45868c4,0xd12c3a6d362a1451,0x50a33145581140a2,0x8c33bdbcd13da39b,0x45568b0d189a257f] := by decide +kernel
theorem a18 : Q 144 [0x30,0x783d34c63f98c6f3,0xa298be0a6279b6c,0x6edb6d8dc8b21b2c,0xbac8f7416eb0dd7b,0xb987f062985c514c,0x1e8514514582c303,0x8acd721a21346c68,0x979d105a363458fe,0x897fc5cc1f170a5f,0x7c297bf0a6e54545,0x91eeb23c54512f3e,0x47224fab3fca8a2b,0xa28aeba28a2bae8a,0x28a28b48a5b15d14,0x525d14d14d149c18,0xd86d09534274d852,0x1da1316c62d8c564,0x38aba71617b07040,0x2120010bbf839222,0xe22e70d96602e06e,0x385c60e490c72426,0x49a62ebccce45da1,0x3cce05e0de70b805,0xdf90baf01304c197,0x3e08209a69a49099,0xd21b21365934166,0x86cd6b78c18b83c1,0xc14586382c31cdb0,0xa2e175a434594577,0xe8b2882d10da2d6f] := by decide +kernel
theorem a19 : Q 152 [0x12199d,0x672459a86430b995,0xe49310f04ec763cc,0x87cdbfd63d0b598a,0xb31611451453078a,0x2e1676f34589e8d8,0xd1643a2ba7457be8,0xc89ccbe0cae0582c,0x145860782c318b05,0x159ae4344268d8d1,0xb1a2c874574e8b1f,0xf0796c64f88c3e11,0x68be1b25ff0586cd,0x78392493498c8f30,0x7266722ed09e60fe,0x5e0de35c585c63f,0xc2eda6863c290d10,0x98b6314bee282c50,0xd8ac7f327cc6478b,0x2bb60f18dd2ca985,0xf6da41a1316c290d,0x9098ac8a5ef14162,0x86c585e0c582e0c5,0x160ab0bb0a2983f0,0xb8516d21a2ca2bbf,0x4591e882d10da26b] := by decide +kernel
theorem a20 : Q 160 [0x5,0x9e5b64967b191d6d,0x8baeb0d85b5cefd6,0x2b22fec58c38bfb1,0x56aeb3d8659a59ac,0xf2d86d8b9e8579ce,0xcf62b2286c5558ac,0x31626b0a28bb18ff,0x6d8579a2c4f16c62,0xb33c56938a1b1644,0xeb3d96cb34b359ec,0x6375b62e7ac3615e,0x73b3d8ac8ac315a4,0xe2b0c5e9acd66855,0x98a28170a6a17614,0xcf0a296fd0a2ced,0xe689ed165161a2ab,0x45868c4d66b342ac,0xc5508a28a298bd0a,0x28a5c75859dbcd13,0xda2ca2c345a4e8b0,0xd189acd6685598a8,0x514514c4e851452d,0xfa140b3b79a27b45,0x945868b49d161a31,0x359c32693199cc3e,0x65f9304f335ec763,0xcc87cba7cdc7cc7f] := by decide +kernel
theorem a21 : Q 168 [0xd,0x8424084810d1e82a,0xa21a1c20105860,0x40000240343e86c1,0x93590a8067f9208,0x21215c2c10433b85,0x66349db1bac90926,0x130900017410cfe2,0x1ec0cc5465225225,0x2311458209492ccd,0xe3182bb48a0577d9,0x2534ca6520001817,0x410cee21225029a4,0xcdf11820848c6968,0x38a03166a200c414,0x5029a2e324246309,0x84ace08b35b690bb,0xf887b86cb3837817,0x8378d6b3d86d26d8,0xbae2dae77eb15914,0x362eec50d8b27f13,0xda18e684e98521a,0x21316c62d8c56438,0xaba7158feb38a459,0xac5b53199f193d60,0xe42efa824c43dc36,0x59c1bcdbfc1bcb8f] := by decide +kernel
theorem a22 : Q 176 [0x128905520a,0xa4b2069f4a181908,0xb0130ce058d9835a,0x4aa469f8890bb692,0xe7c20828820aa121,0x3002486484d964d0,0x593b324d2e925904,0x173eb20334066b20,0x82b534363500db79,0xd27ba5975574bc7e,0x960b8c02128082c0,0x96b9eb8c8bbb90a,0xf86878b574954a58,0x9509294208288208,0x49002486484d964d,0x592d17261606084,0xa02010970023ce1e,0xe66c555c743c33fc,0xe9a494a924929620,0x828860430130c864,0x50580d885a496410,0x95219ac816d019ac,0x820863720076f3a4,0xf74b2eaae961d313] := by decide +kernel
theorem a23 : Q 184 [0x2496410357ac,0x80cd019ac8660666,0x3410c6e4022de749,0xee965d55d2c3a58d,0xe000109448720009,0x6b9eb8c8bbb9fb8b,0x5786b4954a589509,0x2942082882084900,0x2486484d964d0593,0x46f2669e00084a00,0x886400000ce3ce1e,0xe66c555c61ce9c35,0xa4aa52c4a8494b10,0x4155104109200490,0xc909b2c9a0b268ce,0x4c2d24b2084ab203,0x34066b20821b2007,0x6f3a4f74b2eaae96,0x1d3134902924b240,0xd3e94385ac7ac321,0x917763f60d4e92a9,0x54af6d2353c46308,0x2b534aa5525cf841,0x50d4a854934ba54,0x2a4c41075090c700] := by decide +kernel
theorem a24 : Q 192 [0x9,0x249259206b749616,0xb1eb0c8645dd8fd8,0x5aba49249425204a,0x4960430130c86458,0x1868b885800012a6,0x82c042509446d,0xa0a8010428a28a28,0x24924924b20903,0x57a4860f307b01b0,0xc8aab0c311349249,0x259206af490583cc,0x1ec321915561863a,0x6924925125810c04,0xc321914160361ade,0x94482a9055259035,0xba4a06422c04c338,0x160360d692a91ade,0x224248d5e1041441,0x541084c801243242,0x6cb2682c90d92d6f] := by decide +kernel
theorem a25 : Q 200 [0x905da6,0x25cc6d798d8ae45d,0xd312e69898a8ae8b,0x85318b05745c76bb,0x6c5bd712f6271b8d,0xc48180848109022e,0xfc0e45021b3c2000,0x2db5928264000000,0x424084810941518,0x86c708000928240,0x190000004806cfc0,0xd8f091093590a806,0xbf821220849ac854,0x5102aac1117acdb6,0x3416e132124c2612,0x740a25221afc43,0xd8198a252252253e,0xa2c574418d309625,0x24b828a057463299,0x29a65329492492c8,0x1add2c2d63d60361,0x9177603624fe0000,0x2044200082c04250,0x5446da0a8010428a,0x85140000492492a9,0x1120aa4b0608638,0x6190cda0b01b0b8f] := by decide +kernel
theorem a26 : Q 208 [0x12481b7d2103,0xe5c22c3d3c339d61,0xf3e24ee9236fa492,0x4308b787a787cb86,0x457587cf88580000,0x84b92830025ae7ae,0x322eee7ee1b3e2d5,0xc0010540082a1290,0x108702719d038d1,0x786c790b4954a589,0x50aa4a50820a2082,0x124009b592136591,0x2f82c9fd92b57000,0x10940c8418011e7,0xf7191557248f0d7,0xf3a692a94b12a125,0x2841541441042480,0x124325a5ecb2682c,0x96193d39a28ac992,0x994024424c43c131,0x59c6d7c257c1bd0b] := by decide +kernel
theorem a27 : Q 216 [0x494a924900104,0xa00431c30c86450f,0x301b0b8f4924104,0xb016b1eb0c864581,0x8fd85aba52895252,0x841058dbe820b6d8,0x1ddac77eb65913f,0xc0c77fb6dad5d24a,0x549248209602d63d,0x6190c8b031fb0b57,0x4929524904128010,0xc04c321916061a2e,0x2169252a492482a9,0x43810c04c3219160,0x60360dde000db000,0x953000414021281b,0xbc4373a0a8c21a82,0x68a28a28002494a,0x924924104b201e60,0xf6190c8b030c31d3] := by decide +kernel
theorem a28 : Q 224 [0x1,0xebcf4fa69a63cfc1,0x4f2f30a29e3e6376,0xc6edb6376ccd779b,0x13d89eed8dd667ba,0xab762629d9f031d7,0xa4c6c99951590198,0xeef11d7c1d862503,0x4ee0884456410ec,0xf81cebd8f0fb6366,0x14eff85141c29dbf,0x2c4bc08047681db6,0x108c707d848777d8,0xedfa126baf4c6bac,0xc571d5ce5fa3eff4,0xd31203662b85759a,0x28b85144de03db63,0x71a6ed8934dff8dc,0x6e261d9d13af8275,0x7656051f51c74fc8,0xe25c4513a38a28a0,0xa3ea22a22846942e,0x20a28a28884238a2,0x8839f9cdc5c2e758,0xb85397e14f78d151,0xf51393e44e3f9138,0xbfa70f145f5d15d1,0x4514575d14514516,0x9958a28b4ba6f715,0xd15d16955534e0e6,0x9249bfd52552de26,0xf726925525535da5,0x527134b649a49200,0xdb0004088400105,0x84a0a88ea0a8c2,0x1a82188a85140000] := by decide +kernel
theorem a29 : Q 232 [0x1f9d0,0xa8fbe85198a85150,0x1453c78a916f344f,0x68e6d155a271f458,0x68c4d2481f5d2000,0x58458e18663ac4a,0x3c1ad23eba492492,0x40004300b0bbf0cc,0x7df80d885a4aa52c,0x4a8494b104155104,0x109200490c909b2c,0x9a0b25f4e4c2f60e,0x8042401043e79ef,0xe4119af19af38763,0xb1c643c05c63f8c1,0xc86392484893698f,0x8f24d63ccd7b427a,0xc7990f81798fe01f,0x3e43e3c10130f6e7,0x9f8208369a692132,0x424d21d8c2763b19,0xac8734166c2c60c5,0x3df9edc586079051,0x618c6c2ec28b8514,0x566b90d1b1a32a74,0x6c68b21d105a2c7f] := by decide +kernel
theorem a30 : Q 240 [0x4596881790f7f0c7,0x623b39b059d7d7ef,0x1340fa05d252208f,0x6e436577ec82ceae,0x1b85c51415419851,0x58a412181e2c43c1,0x3459c0bc74fcbdfc,0x6b407a49647df3d7,0xbccf6e9fcdaace7e,0xc389ad901e8073fb,0x9f9cf4e7b6a39ef3,0x6ab39bb0e2692490,0x3ffa4205584583d8,0x673ac30c4e3d00f9,0x63ffe5a547ef3efa,0xdb61b1e7f215e67b,0x3d8b9b155629cbc5,0x618bd33fba151fbd,0xa33150a28a0514f,0x2e2a45bcd13da39b,0x455689c9d161a313] := by decide +kernel
theorem a31 : Q 248 [0x92,0x5b5e036f02608485,0x496d7c2526036e02,0x608685708212173f,0x104e268482de25e8,0x4c2648485554954a,0x5895092942082882,0x849002486484d96,0x4d05921b25b5ea29,0x9051552090c71621,0xe098ace05e3c3e0d,0xe35a07d43ebc5154,0xba0a2bb290487cf,0x8b10f70d96702f1d,0xdf06f2e3d03eb1b7,0xf6416956d86c7c7c,0x85b5dafd62b22eec,0x53b78bfb156ae91f,0x5d236f8491ffc224,0x20820a426400d05b,0x21365935d66c99cd,0xa5fa4aa52c4a8494,0xa104144104248012,0x432426cb2682c968,0xb930b52207d60d96,0x23f0d9059d9c366b] := by decide +kernel
theorem a32 : Q 256 [0x24aa52c,0x4a8494b104144104,0x248012432426cb26,0x82c90d92f27492c8,0x212a15019a033590,0x410d9003b79d27ba,0x5975574b0e989814,0x3c098308488105f0,0x4c6679b692130d09,0xb2c8b5c16686cd6e,0x39ab8f4954a58950,0x9294208288208490,0x2486484d96459e0,0xb24364ae3d249249,0x2a820bd055055206,0x5f0130c470c86457,0xe0b0bf71134905e9,0x2952494a924a2415,0x482a9208cae08602,0x6190c8adc1603621,0x7345159921141242,0x5098878262b397bf,0x855f837a1600ef02,0x60c20820966da092,0x132130d09b2c8a9c,0x166afdcd6d79af87] := by decide +kernel
theorem a33 : Q 264 [0x252a42a08,0x4a85433150410145,0x400ede749ee96466,0xeaba5874c4d369b1,0x50a28a2a141140b7,0xb79a27b47368aad1,0x61a3134506e92590,0x42559019a0335904,0x10d9003b79d27ba5,0x975574b0e989a4aa,0x52c4a8494a104144,0x104248012432426c,0xb2682c90d930b000,0x42500041051e70f7,0x1915570f71873a69,0x252a49252a4a2082,0x8802180986432282,0xc06c42d29424a508,0x12812a1f5d041492,0x490c9e1b2c8b7e,0x64b45c95c7a4925,0x5249255441040860,0x26191cbc0b01b10b] := by decide +kernel
theorem a34 : Q 272 [0xb359a,0x15662a146628a28a,0x298bd0a28a2a15d0,0xa059dbcd13da2ca2,0xc3446ae8b0d189a4,0x96410956406680cd,0x6410436400ede749,0xee965d55d2c3a626,0xb35289524b341096,0x8684747e74104166,0x9b400ecf63b6a3b2,0xc8d3d563b61b6ddd,0xe9249202a0820f30,0x7b19b0cb45561862,0x26b3150ab3145428,0xcc515014553b79a2,0x7b47368aad1427a2,0xc3462694b2a11d29,0x566a50966a512a3e,0xfa0820b34dda00ed,0xe63b3db2c8d1d563,0xb61b6de0eb342a59,0xa14662a152028aa7,0x6f344f68e6d155a2,0x83f45868c4d29521,0x5042540668519a08,0x214515003b79d27b,0xa5919fc0e961d313] := by decide +kernel
theorem a35 : Q 280 [0x124b208,0x4a85406680cd6410,0x436400ede749ee96,0x5d55d2c3a6269259,0x42542a0334066b2,0x821b20076f3a4f7,0x4b2eaae961d31359,0xa944a9259a084b43,0x433a3fba0820b34d,0xa00767b1db51d964,0x6deab1db0db71349,0x24901504107983d8,0xcd865a2ab0c31135,0x98a85598a2a14662,0x8a80a2a9dbcd13da,0x39b45568a1bd161a,0x3134a5950ce94ab3,0x52852acd4a25529f,0xbd041059a6ed0076,0xf31d9ed9646ceab1,0xdb0db7d359a152cd,0xa33150a85028aa7,0x6f344f68e6d155a2,0x85f45868c4d29521,0x5042540668519a08,0x214515003b79d27b,0xa591afc0e961d313] := by decide +kernel
theorem a36 : Q 288 [0x49295249259208,0xdf592183cc1ec321,0x91556186114e9bd9,0x369bcb65b618579d,0xecf62e6c5558ac31,0x7a62a35edc969764,0xb5b6a582db0af391,0x9ec56454678b0315,0x862a25c000040041,0x18fb0c117f0c31e7,0xf71915571d0f110,0xf116e0008040088a,0xf59430c79c3dc645,0x55c61c61ce980db0,0x1b6286dc11b6b773,0xd8a236c46d89636c,0x4a288274c229e227,0xc1ee0a2f4c544b8a,0x88f14f7110f3a710,0xff0f6b3cb4b96956,0x59acd6586c8579ce,0xcf62e6c5558a8771,0x5862f4edb45c2e41,0x8b8543be14f78d15,0x1f5d450bf9141fe4,0x46efe8a2fa28a28a,0x2ba2e228a28a2d32,0xb14516915d15d169] := by decide +kernel
theorem a37 : Q 296 [0x9259042559,0x19a033590410d90,0x3b79d27ba597557,0x4b0e9e9814301b62,0x86dc11b625e65293,0x1446d88db12c6d8c,0x45104e985cfc7463,0x517a62b62ba2bb0,0xa5f0772994c1d8ed,0x66a512a59a12d0d0,0xce84adb423a403a0,0x820b34dda00eed63,0xb3db2c8e7f763bfd,0xb6dc9e924920b208,0x20f307b19b0cb155,0x61863a694b94a255,0x90950956410436c0,0xeed63b3db2c8e5d,0x563b61b6e61eb3cb,0x64b359e586c8579c,0xecf62e6c5558a8ef,0x15862f4d2952942d,0x2a12a12ac7ff4105,0xb6c00ede63b3db2c,0x8e3e063b61b6fa60,0x443600479c3dc,0xcd8aab8c39d388e7] := by decide +kernel
theorem a38 : Q 304 [0x925904255901,0x9a033590410d9003,0xb79d27ba5975574b,0xe989a4964109564,0x6680cd641043640,0xede749ee965d55d,0x2c3a626b35289509,0x524b341096868474,0x80f41041669b400e,0xcf63b677b2c8efd5,0x63b61b6e269219ac,0x8212ac80cd019ac8,0x2086c801dbce93dd,0x2c8edd57486e989a,0x496410956406680c,0xd6410436400ede74,0x9ee96475eaba5874,0xf4edb45ce8b906e8,0xb85477e14f7e8a8a,0x286fc8a13f228f7d,0x88a28a28a28ae8b8,0x8a28a28aeba28a2d,0x22ba2ba2d2925904,0x2559019a03359041,0xdb003b79d27ba59,0x75574b0e9e9a4964,0x6684ab20334066b,0x20821b2007643a59,0xa596e82e961d2f77] := by decide +kernel
theorem a39 : Q 312 [0x12d46d0,0x6db56051f51c4bc8,0xe25c4510ef8a28a0,0xa3ea22a22846942e,0x20a28421144252c4,0xa84a855251041525,0x20ea208212200909,0x92c4765920b82c95,0xfb931382a9058145,0x6442458878268b38,0x17921f97bf8d692a,0xaa41d29625425529,0x4254254256208212,0x4009219213659207,0x82c95ef930b4a548,0x5410950a86606685,0x41040515003b79d2,0x7ba59203aae961d3,0x134a5895082a954a,0x2082a4a3fd441042,0x44012132588ecb23,0xff0592bf725dde92,0xaaa3fd29625424a5,0x950825620821240,0x92192136591fb82,0xc90d92f274a54854,0x10950a8660668541,0x40515003b79d27b,0xa591f7aae961d313] := by decide +kernel
theorem a40 : Q 320 [0x1249041042d63,0xd61916b17763f616,0xae92a94b12a12528,0x4105104109200490,0xc909b2c90fc16486,0xc95aba492a924924,0x104810c04c72c331,0x7ae0362169259042,0x559019a033590410,0xd9003b79d27ba597,0x5574b0e989a52c4a,0x841549441054947f,0xa88208488024264b,0x7fd96485e0b257ee,0x4c4e5b6da8828db6,0x839147243f238971,0x14522ea2a28a2a28,0x8a88a11a50b8a284,0x211442cd4a25494a,0x10a1a0db481f4104,0x1669bb401ddac77c,0x3659213eec77fb6d,0xae3d2aa552a9566a,0x5096684a4a41d094,0x947fa40ba0820b34,0xdda00ec863b65964,0x83e0b1dc33db6b8f] := by decide +kernel
theorem a41 : Q 328 [0x1b6,0x11900041602120,0x44ef89c840b628a2,0x8a0009275d2aa54e,0x7ad5d16d273c549c,0x708329bf4aa95245,0x38410429a8dde136,0xe4a6bd4a12ef0b15,0x412ee8b6051528e,0x28101926c608db90,0x41046dc075001e45,0x145160b2492009a7,0x133e39098f14265,0xe08489531f6b0113,0xf041130e212254bf,0xbcbc5104d425de0a,0x28b09159892f9098,0xc8652ef225bf64b3,0xe2dc54d85e361ba6,0x35dd6a25f16e2ba6,0x9a6345377e345c28,0xb3138b78d376371b,0x8dda44afec957c6c,0x374c4c54d6726d11,0xfa69929f31315362,0x2f8d170b854a3e24,0x564d927ec6e371b8,0xdd89c49b43fc69a0,0x12024ff026084a4c,0x443c104242b0610,0x91090937892f131b,0x9c692927c6e84c2,0x61248048091fc098,0x4884854043fc1041,0x90ae10424424333,0x6374271b0984c249] := by decide +kernel
theorem a42 : Q 336 [0x12028bf0260849ac,0xb70116f04104242b,0x8424424451385663,0x71bb1baa87c16e4a,0x9d4e124c24900200,0x21142eb286196b9e,0xb8c8bbb9fb9fb8b5,0x700285c04150022b,0xc20a802200086184,0x38138c8a0b8a0f81,0xb90b01b78130424d,0x65b80db821a2126a,0x7bc2b090a93117c2,0x8484ebc4cf8566c,0xb8fc96fc95fccc26,0x13098480db1436e3,0x6c46daddd40e036e,0x8236c4b1b625144,0x116ae139f131e2d7,0x5156ae2a59c54ab,0x8b6b893f8b57891f,0x96b00901b70424d6,0x7f80db8208485612,0x15c68821a138f132,0xe0c7b6371b8dc6c2,0x6130984c8b77d34c,0x9384e2dc27424d4f,0xf8b34d2b89bfd8c2,0x744fbe1458d8ae8a,0x3315dc2bb9279278,0xb7927b4249858049,0x29ef01b781304252,0x6036e02608685708,0x21213cf130e2684e,0x37253f4261320555] := by decide +kernel
theorem a43 : Q 344 [0x2453be,0xca6fd0dd31aeb393,0x68d7d34ca679898a,0xe170b8552f8aa578,0xaedb1a6e34dc6ec4,0xe371a6da94564b56,0x2dad928149310f70,0xd967293f40f06f25,0xbed4b4bb6c92582d,0xb0b6b91fac564552,0x38b0317f62a59d25,0x529424a50820a128,0x20a49002486484d9,0x64d8192d17261722,0x93f6523e361ba625,0xd65bc5726d19fa69,0xa6262b8d170b8515,0x47f0c7b1b8d37634,0xddb1389c69a00010,0x16c3051bc30cb5c,0xf5c645ddc857c49f,0xc517a494a9249246,0x3c482a905524a1d8,0x10c04c3219141603,0x6126e92a928de254,0x24917e1041441042,0x42600490c909bdfd,0xefe682c99fb92927] := by decide +kernel
theorem a44 : Q 352 [0x4929524928aa415,0x2e92870218098643,0x22c0c345c271d249,0x53e924928943810c,0x4c3219141636613,0x6e92a92a7e254b84,0xaa48df0820a2082a,0x848a7f8012432426,0xcb24970593b32535,0xe9b89bd32a3c2617,0xc5241310f70d9670,0x2f06f2e3f29dd37b,0x64d85b2db0c2daef,0x7eb15917762fec55,0xab8aa6f9151e9b89,0xb8a2a1e49045710f,0x4d96702f06f3c9f,0x299d85e34d86da29,0xfc0a434d84c56456,0x45058a1b154be925,0x2a49251041400860,0x26190c8a0b01b10b] := by decide +kernel
theorem a45 : Q 360 [0x1,0x2557a4a54924a549,0x28905520aa890543,0x821809864324af05,0x80d84f3a52c4a849,0x4a10250254410424,0x8012432786cb24a7,0x5921b2571e00002,0x1288a1d8012d73d7,0x1917773f716af154,0xe92a94b12a1252c4,0x1055441042480124,0x32426cb2682c95fb,0x930b0090154f81b0,0x424d640473c10424,0x42406c8570360815,0xa9c4efeb36d8dc6c,0x26426130925252a4,0x925520224154a161,0x78218e1864329b05,0x80d84eba52e52895,0x2528410590410db0,0x3bb58efd6cb249f,0xdd8eff6db5aba492,0x5920a9f4a1c2d63d,0x6190c8bbb1fb09cf] := by decide +kernel
theorem a46 : Q 368 [0x94b9,0x4a94a10416410436,0xc00eed63bf5b2c93,0x5f763bfdb6d6aeb3,0x8b30b68a091621ee,0x1b2ce05e563e0de5,0xc7acf6c16586c85b,0x5cefd62b22eec555,0xf8bfb156ae9252a4,0x9251041400860261,0x90c8a0b01b10b915,0x8fb2aff4e4dd31ae,0xb3ad477e9a69898a,0xe170b851556f15db,0x6371293db138dc6e,0x2524a5492494482a,0x905525810c04c321,0x9141603621692952,0x4aa494a925525104,0x102180986432c505,0x80d88580dbc09830,0x821220557cd951fa,0x692130d09b2c92dc,0x166afdcd4f79adcf] := by decide +kernel
theorem a47 : Q 376 [0x49,0x2495492495494410,0x4086026190cb1416,0x3621694b12a1252,0x8409409510410920,0x484c9687b2c93fc,0x164afdc985a49295,0x24a80928820810c7,0xc321964f70580d8,0x5c7acd459a0b68a0,0x91621ee1b2ce05e5,0x6be0de5c7a4aa52c,0x4a8494b104155104,0x109200490c909b2c,0x9a0b257ee4f4d255,0x2962542552942082,0x8820849002486484,0xd9649ce0b24364c2,0xd249252a00e41042,0xd63d6190cb17763f,0x616aeb35a5d904b2,0xc3642dae77eb1591,0x7762ab3c5fd8ab57] := by decide +kernel
theorem a48 : Q 384 [0x4929,0x5249289055287021,0x80986432282c06c2,0x69c001b600080800,0x82c0424084a0a88,0xe89ca0816c5428a0,0x406410c11b720,0x8208db80ea203a81,0x40a2c16492490901,0x50310286286dc6d8,0x8db12f31d9580db8,0x208db12c028822d5,0xc1a9e3a20a2ad5c1,0x4fc5745853794392,0xec76012036e0848,0x57984c6c06dc1042,0x42b0634410d06383,0x6c6e371ba1309921,0x2480480dbc098212,0x6b2dc06dc104242b,0x90ae10424269e27,0x7c2b36371b8dc6c2,0x6130984c0648218a,0x8db9041046dc075,0x1e45028b059249,0x2490901500721d14,0x4113be2122574076,0x82209c42462ebcb,0xc5104d43b0514424,0x5763b2132984855d] := by decide +kernel
theorem a49 : Q 392 [0x99493,0x51091621e098ace,0x5e587e0de35acf6,0xd30b6b9dfac5645d,0xd8aaff17f62bd7d6,0x7b6985b5cefd62b2,0x2eec557b8bfb156a,0xf22c5ed0649ad831,0x2b5b819ce9a0c4a8,0xaab9d0844805b74d,0x26364ccc8b17b419,0xa6563cd6ec12b7d0,0x844825bb6cb0fdb1,0xb30ab07b6dc28a0e,0x1761557fb0b82c84,0x23616da2e74557fe,0x155ef85577fa2a2e,0x8a8a391c8e145145,0x14515d1451451457,0x5d14514515d155ce,0xadf14079d173b9c5,0xc2aadf0a6e95d151,0x745451c8e1494717,0x5e5e280c51451406,0x28a28a28a48b88a2,0x8a48ae8a68a4bae3] := by decide +kernel
theorem a50 : R 400 4 (p [0x5,0xb70339d26364ccc8,0xccad78ad0760963,0xe8422412dc0e41ec,0x4bdb1b30a217d850,0x70aacfcb12f02103,0x90846c1249248669,0x25528820810c04c3,0x2196282c06c1ad67,0x22cd2da4c13cdff6,0x59c0bcb17cbf7c6b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))))) (A (A (A (A (s a25) (A (s a26) (s a27))) (A (s a28) (A (s a29) (s a30)))) (A (A (s a31) (A (s a32) (s a33))) (A (A (s a34) (s a35)) (A (s a36) (s a37))))) (A (A (A (s a38) (A (s a39) (s a40))) (A (s a41) (A (s a42) (s a43)))) (A (A (s a44) (A (s a45) (s a46))) (A (A (s a47) (s a48)) (A (s a49) (s a50)))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 404 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0xd82f,0xe2dec551ed45c285,0xdf0aa3c68ace2457,0xd85bc501ed5478b1,0x7639c6c53456bbc4,0x8aa37de4c57d8aa3,0xc2bafb0b3bec07f8,0x46280c5518aa3518,0x2c5018ae80f162ba,0x3c58a28aa315d14,0xd15462a8c5354653,0x14d74a629ae94f28,0xf0b2315479262e14,0x2bf8567122bb82ae,0x2bec29e2c6fdd5e3,0x98a2bc28af63980f,0x162a8df6d3715f62,0xe7d831f08c551bec,0x28e2c6c5518aa316,0x378e6736c38a28a6,0x8aa315462ba2a8c5,0x34574575f613f449,0x6284dd174544562c,0xd11510978a8b22b,0xa89cdf612745f62b,0x4726fbc9bec57d8a,0xfb118b4b454688ad,0x175125a22b15847d,0x115babb45145d451,0x15a34b757688ad11,0x5a22b47268a288ad,0x115a22b4447b2228,0xa2bd031547857704,0x5c5087e159ce8afb,0x158a03d931547855,0x1e39a8d762e14dc2,0x344568e4d125d28e,0x4456888c5018aa31,0x5d01e2c551a8c20e,0x2a8c5018aa314534,0x5518ae8ae8a6a8ca,0x62a8dd5d8aa314d7,0xdda892c575115115,0x8b03445441fe2a2c,0x8aebece62a8d17d8,0xad1c9bef26fb15f6,0x2bec462d2d115bab,0xb47262b693a22b75,0x76892d1158ac1ee8,0xd2c96e5f44568e4d,0x125d28a288ad1a5a,0x39344562b693a22b,0x47268a2888c56007,0x445688ad111bec1d,0xe8fa2a22b160688a,0x8839c5441be2ba8b,0xa2835c560cf45f62,0xb4456fb6abbec57d,0x8afb0638aa34546f,0xb05f8ac16e88afdd,0x5a22b45147d45115,0xfbab445688ad115a,0x22b44562b81a28a2,0x2b44568a8d115a22,0xb44568ba8ba2b5d8,0x2bc14e2b04f825c5,0x608f81821dd03f81,0xddd15aec0def8f03,0x3bd9c5605f02b8ac,0x9ed57023a8c07ea,0x31594c06f147017b,0xa1c57ab15c0c562b,0x15eac562b158ac56,0x2b66062b158aca62,0xb6456bb1594c04f0,0x972497403ee9a694,0xc93402e49a532597,0xe6311803cd399a53,0x24d24d2993337456,0x688c00e7324d2988,0xd934a6e94dd31bab,0xb299a5334d299a53] := by decide +kernel
theorem a1 : Q 8 [0x6c32f1,0x451938aeed5d818b,0xb1b1b15d15b38916,0xf62171407b5170a1,0x77c68aa3c7314dc4,0x8aea30315115dc4b,0x15d4463e881ff12c,0x5018ae8aeba0b15d,0x1bc5c575d5d8aeb,0xabb15d15d15d15d1,0x4d15d15d75914d76,0x12e2baeaec575d5d,0x8c5c61e307745fe2,0xf774166c0c5df037,0x4d759163b26be3c5,0x4e27f107ba0b0dfb,0x55c33e68b9c5be15,0xf64d8a3ba0b097c0,0xc21e0ff745ae0e70,0x3b92d97416eb49dd,0x5bb0375d7402eeb,0x2eb2e8b3f614515d,0xf7578d170ae8ac58,0xfb1a0365b8b23103,0x8aee6ab8b85c2b38,0xd15dc2bf15d46062,0xa22e441bf8962ba8,0x8adc574574574577,0x1a6c0c5145745745,0x7457457457457457,0x7644515dc2af1547,0xb5170a2a7c2b38b6,0xfb158ac501ec98b8,0x5c298f52c551a393,0x15117222bd4b1406,0xee2f64ce6d571547,0x8962bb896298d465,0x3d4b25b97c5018aa,0x31546280c5145318,0xaa31546298ed14fd,0xa2977d8a3ed143be,0xed7d82ed41bed1bd,0x89fd191b28cafb05,0xbabb7de4c24f037d,0x89dd4626f7da8df6,0x26751897df66bec4,0xae24f123bee966cc,0xdf62b15bef262b55,0xbef261b76abbec32,0xefb15bec2defb15b,0xec4614f65f74b15b,0xa1df60b7de4df6fb,0x7dbedf605f7dd2df,0x7937db49df60b7de,0x4df6fb7d88df6cbe,0xd97d88c47e237158,0x8bc56ab113c0c43e,0xe885c41ee881cf6e,0xd01c56ab0ffc0c3e,0xe1ef51879c3bea30,0xeb873d467b15aac5,0x703158ac562b1581,0x5c567b15aac56ea7,0x15aac57337158ac5,0x600f159ec567b15c,0xfbe1b038f0e735b8,0xe739d306fe6662b9,0x46fb093e51c371cd,0xd5dc371cd4653cfb,0xdbe39bb8bca3994,0x731ce2a4b99e39be,0xf279f7a3ec09f297,0x8e78e78e7b5db1cf,0x1cf1cf13b06bc59d,0x8aa3da8b8551e0d3,0x8a19fc2b38915f61,0x971407b551e2f1cc,0x662e14d15aef122a,0x8df7931546fb1546,0xfb0c78b9f6047c23,0x14062a8d46f3f15d,0x1e2c551a8c30e2a,0x8c5018a28a6a8ca6,0x2a8c5518ae8a6a8c,0xa62a8dd5d8aa314d] := by decide +kernel
theorem a2 : Q 16 [0x1441d8,0x19c10760512918ca,0x44a40a2524b1cf8c,0x60805746305144a9,0xd4f46f3399ece6c8,0xad5673619cd86738,0x9800347c51090ac1,0x74e00a691cfc109,0xad2e38201453053,0x2a29a31828a2130,0x984c2654ea711643,0x3984ce6c8ac16733,0x59cc367335c1bb9c,0xf5b81739d30c5e66,0x62b9f628fdace4e6,0xd57d34c4a8ca715c,0xebec72fb57717393,0x4a79470dca386e25,0xd29c54d29e39bef2,0x79f7a3ec15f297b5,0xc73c73daed89c73c,0x73c48e3c5768a5f0,0x2dd5dce438f03ca3,0x86e1c3babb86e646,0xfecc54d71c1bb9cf,0x5b81739d30c3c65e,0x3079998aeb450fb5,0x9ce0d7cc17f9898a,0xe0584fe07add01de,0xa78ced7349f02f6,0xbb6273399c4ec2ba,0xe8aee345c2bb8577,0x1a8bec562bb8e6ea,0xec577355c5c2e159,0xc68aea22b76068a2,0x2e4457e827f12c57,0x5d5de2592dcbe2bb,0x8962bb8962baeaef,0x12c96e5f15d15d15,0xd140628a2ba2ba2b,0xa298ed39da297141,0x6eaef20c26f03146,0xdea31b3e7451afba,0x357c68a34f1a38cf,0xf4a6b8edb4575d14,0x162bdde418b8517f,0x8c9c5ef85674aa37,0xb38b688bc5827da8,0x39debde918ef4a28,0x2c5818a28a28a097,0x15914162b49c5058,0xaf171451403e2b22,0xb22c25e1ce071f3b,0x826f9d86e35d5dc3,0x71aeb326d8d7577a,0x635d177cc6c54d29,0xeb444fb59ce9a626,0x2b8d160785d05047,0xc31e371b8dc6ed8d,0xc6e371bb0a28aeed,0x71a3315dc2bb8915,0xf621f1407b5170aa,0x3c73170a6e245751,0x818aa344575119b8,0xb91043e258a0315d,0x75a4e2ba03c58aeb,0xabb15d140628a29a,0xe94c574574574535,0xd298aebabb15d14d] := by decide +kernel
theorem a3 : Q 24 [0x916d21efa2d,0xa57b7a1a1255b45b,0x4a841048d4ae4104,0x945b1b1b803190c,0xc61365931cf7dd78,0xb98c36631eba492a,0xda198b8215b4b158,0x8a862862962b1150,0x410a5620515df408,0x5bbcc467b11b2236,0xcb8ae66e236188db,0x2e0602120424084a,0x330051079e10080,0xb61a18633117027,0x1914171eaf0d7229,0xe01200f3f0260848,0x56a600efe0820848,0x5708488488481dbc,0xc6e374271b254ea7,0x98492e33486684d,0x965d059af573478e,0x6c53c00051041df8,0x948198a252252252,0x31144a44a44a4630,0x5745744a457654ea,0x68b799ccf6736456,0xab39c01ce6d9739c,0x27d24aa19a42a080,0xedd2556296210410,0xa6ac4624b8d62312,0x5c695150555415a9,0xa02ba2ba804590c4,0x61311b22364560b1,0x186c466b00900778,0x1302b090a803b821,0x215820c21231820c,0x682dcd8426130924,0x75f099538690cd09,0xb2cba0b3436686cd,0x358048143c098485,0x60007704242b0418,0x41d38560831a0b73,0x6d2a70d219a13659,0x74166cf5cd0d9b0b] := by decide +kernel
theorem a4 : Q 32 [0x2552a8b6a586a54,0x12950a92e34aa494,0x350415248be92942,0x828820849002516,0x4a2c909b2c9a0b24,0x3649ae26d14da6d1,0x5914712f2389711c,0x6a47114515144545,0x121b8a05a5238a28,0xa44144237b21bed9,0x7db4fdf6cbec16fb,0xdbecd6fb203a6d3,0x62e170b8522be15d,0xd28a8a244fc8911f,0xaea388a28a28a2b,0xa2ba2e228a2bbe8a,0xe8a2d22ba8b799ec,0xf62bcd8ad562b618,0xae262b1ffc843fc9,0xbd34c4b989732243,0x7d097a68a92f2391,0xc890bf12d1db6375,0xc4bdb6c49ae34590,0xd46136595182d461,0xb51b69d463f7492a,0xa545b42a08109d25,0x56296210410a6ac4,0x12b104a545350409,0x40515008b2188c26,0x236446c8ac16230d,0x88cd67320fba4177,0x4d74d7481e6bac9a,0xcbf51901c7fee9cd,0x466a8c7ee6a8ca66,0xccdd15a8c56e92dc,0xbe2b1f792e66ebae,0xbabbc5ba536dfbab,0xb75d29babb7576bb,0x4922da4ae4816d21,0x8a492ada1501efa4,0x920b021908b0130c,0x8358af1701b06b48,0xb6956f42d840b695,0x4ab68b6950820916,0xd6390416371a0945,0xb05b2475e8b63635,0x632198c26cb263,0x1f3ba0b3186cc66b] := by decide +kernel
theorem a5 : Q 40 [0x24283e59e9a6,0x25cc4ff99127be8a,0xa4f425e8892dd1c8,0xe449dfa625ec6edb,0x12f395c86a309d8e,0xc6a3703a8de7ea3b,0x1a8dbfe8939c5c4d,0xf14dca8b8526be14,0x99f854498ee92fc5,0x2da2abae31514496,0xf91c28ae8a2bae8a,0x28a68a4b14915d35,0x97e29a296c514514,0x57454590d9098ad9,0x1592bc560b1586c5,0x66b492a86690a821,0x2a4aac52c4208218,0x92e34a8a82085145,0x400ec86230988d91,0x1b22b69388c36233,0x5a38314c785c2e17,0xa4a7c8d38545d47,0xa8a38574d65f8a2,0xba68a2ba6b2fc515,0xd34514514515d145,0x15cae43b184c5763,0x15d8c56e0715b49c,0x56dffa493e6925cd,0x24d24d247924b243,0x91fcda496492c935,0xd25ba6ba69a69a69,0xa8b21b2136595d82,0xd761b5dbe5c54de9,0xa4c6c98d51592623,0xbc49bd310fc21140,0x6099179b8fb86cb3,0x8178378d7883f137,0xb6c4bdb1b3635697,0x6170a46fc2bab26c,0x2d96070c2b22a2ef,0x6131591416286c53,0x58a417908efb11bf,0x4374c6c54d22fe4d,0x915f4d312e6262b8,0x5c2e148cf8d1484f,0xb6c69b8dd89c6e37,0x126b8dd21b213659,0x7416e86dd85ba40f] := by decide +kernel
theorem a6 : Q 48 [0x124ba57,0xf74d34934aee49ac,0x92e33188cade69cc,0xd24d24d299333745,0x6688ce649ccace4c,0xccd75765374c6eae,0xf1669a694ca6694c,0xd298ab39896a2ba4,0xc4b931b2498abea4,0xc54759ac5b53141f,0x139d60e424fa8264,0x5e45ee1b2ce0de69,0x3e0de35c59ec4b58,0x67b6c4bdb1b36c29,0x55d0bb0a53fc92cf,0x626fadb125d61856,0x4545cec262b2286c,0x56938a1b14d72157,0xf62abe86e84e3665,0x994df16e2ba69a63,0x45c70b85d31b8dc4,0xe371a6923f16f6db,0x67486c84d965d0db,0xa0b7436e9ae4db45,0x74c6cc894bf4d312,0xe682935c5c2e14a9,0xfa6376376d8dce90,0xd4613b1d8dd0dbad,0x277436eb7fe42a3e,0xc53fc6c574371b32,0xcca4f8b715d313fe,0x682933c5970b8525,0x3e171a6923f16f1a,0x4ec6e373a436426c,0xb2e86dd693ba1b76,0x171668acd669159a,0x3896b63914712f23,0x8970515238a17115,0x145127b8a88a8a24,0xc748a28921d22119,0xd90df6cbeda7efb6,0x5f61b7db49df61b7,0xd9ad66b3170a537c,0x33170a52fc2949f2,0x251fd88a8a2517c8,0x943f0aeba4bf1711,0x4514574514575d23,0xf8b88aed228a2ba2,0xa2de67b3d8ad915b,0xc56ea715b0c5713] := by decide +kernel
theorem a7 : Q 56 [0x24aa552bdb48,0xb9f118c24aa55268,0xf841050d4a85492d,0xba562082a8486380,0x124324264b2cb24b,0x5921b24b8e9268f,0xa19a42a08347d2c5,0x622a18a18a15d588,0xc692d7ac4541056a,0x60515d4036de6233,0xd88d911b22b5588d,0x86236cbaaa96cb7e,0x6924aa496dd52de2,0x5af2552552553712,0x71a5c6a9269acbf2,0xd924a2c865309b2c,0xaec1653d994cd606,0xc212042509442400,0x2842169c04160046,0x622e04e32282e3d5,0xe15fe1ad2a9546a9,0x61a9504a542a4b2f,0xd2a9250d40b682a4,0x967d252841051041,0x91004a2c9459213,0x6593416486c93580,0x4805a7d0d8212152,0x4b3e0165e4821215,0x830b0424163e0c69,0x3b4909849a433426,0xcb2e82cd7ab9a577,0x36160002e8252258,0x59702a32912918ca,0x40a2c12918d25878,0x576914492994a2d,0xe6733d9cf362b559,0xce00e732b79ce269,0x2554a8b6854102c7,0xa4aac52c712c3841,0x429ab104ac41295,0x14d406681280ae8a,0x804590c461311b22,0x364560b1186c466b] := by decide +kernel
theorem a8 : Q 64 [0x2a,0xa96cc1e6924aa498,0x1d52de25ff271255,0x255371a5c78938d2,0x6b2fcdc492516432,0x984d965760b2986c,0xa66b030109021200,0x1442fb884a002128,0x8a1c8011988b8138,0xc8a0b81b86b86b00,0x900bef81b04242a4,0x97bc02f3c1042442,0x42a4977f0360815a,0x9cdb6341b0990984,0xc26124b8cd219a13,0x6597416686cd859a,0x6b4aa5516d4b0d4a,0x8252a1525c695491,0x6d435041524bde92,0x9420828820848802,0x4d64a2c909b2c9a0,0xb243649ac0005104,0x2f388e8945129129,0x28a612c056a7051,0x40ae8c6532532945,0xbcce67b39e6c56ab,0x39b0ce713399ad55,0x4b729aa92a925df5,0x4b78975cd5495497,0x1aa6e24e24e249a6,0x96c92516432984d9,0x65760b29b5dca6d9,0x749549a3f118c20a,0xa552a9549a3e1041,0x22dac61a8c6094a8,0x5491d7a562082a84,0x86340124324264b2,0xd964960b243649ad,0x24b14958905520aa,0x49a3e921502e7a4b,0x240b7e9438321160,0x26190c8a0b01b06b] := by decide +kernel
theorem a9 : Q 72 [0x12,0xa8678d43303325c6,0x95492c8212a48661,0x4164104364052c8,0xee3cf484e965d05d,0x21ba4d69258a4331,0x520aa43149195d24,0x2a063f49648183d2,0x5832116026190c8a,0xb01b06b49255219,0xa41218a48c690a81,0x8dd24a12902524b0,0x45845809864322c0,0xc06c1ac000204001,0x58084a0a884a188,0x10428a851400210,0xe04e331944170370,0xd70c9e9191d2aa54,0x8c7e2a31b849552a,0x461f082085354a0c,0x2e4981d4a2a0aaa1,0x1494e28a022c86c,0x84d9659641fe0b0d,0x86cc5f0b4aa19a49,0x641095635623125c,0x6954b1084ad05904,0x10d9003b2188d911,0xc83c46ca8c16230d,0x88cd692313a19a42,0xa08187d2c5622a18,0xa18a15d588c692ff,0xac45588c69080ae8,0xa8045bcc467b11b2,0x236456ab11b0c471,0x3492a86690a82061,0x749558a588410429,0xab1150555080ae8a,0x804590c461311b22,0x364560b1186c466b] := by decide +kernel
theorem a10 : Q 80 [0x12,0x1abf0353c244242,0xa49a7c034bc10910,0x90a9268f80501556,0x9a138d0fb426426,0x12690cd09b2c843c,0x16686cd3339b0b00,0x3a0512912912c34b,0x8144a44a40ae818d,0x309620b2915d144a,0x64a6528b799ccf67,0x36456ab39cf1ce66,0x5f39c4d554b729aa,0x92a9268f54b78975,0xc954971aa4aa6e24,0xe24aa49a696c9251,0x64329babd965760b,0x29b0ca713905d8d8,0xae989731a1e645dc,0x5b8ae98973415d17,0x115d170a63166271,0xb8dc5bc4edb12f22,0xc86a3098ad95199f,0xd461075186d466b2,0x491599dc5666f34a,0x649a66724d649719,0x8c4665f3446694c9,0x34934a6bb649998a,0xc46688e673339927,0x345e2cd51a8cc6a3,0x5d98da8e694cd34a,0x65334a6694d25521,0x9a58a15048629249,0x548191d255202241,0x54960c22c22c70c3,0x219b4160360d6922,0xda49249289055242,0xa09030ba48504301,0x30c80d86510580d8,0x35a4aa465788c612,0xa154954aa4627082,0x916d630d4a8252a,0x1524c0e95882a821,0xc7100490c909921,0xb6592582c90d926b] := by decide +kernel
theorem a11 : Q 88 [0x1,0xb6004080020a0109,0x4151094311843508,0x6a150a2800421c09,0xc66328c0e06e1ae1,0xc1d237fa554a6f73,0x77a351b9c546df09,0x2aa548d8e1041025,0x4a0946d714d6e684,0xd428a28a022c86c,0x84d96596425f030d,0x86cd9f0b4aa95629,0x245042543125c6b1,0x1892e34aa588a50a,0x50a5238a08245145,0x3b2188d911b4fc,0x46c849e06230d88c,0xd692754a9d42a081,0xb1d2c5622e286286,0x2852b114ac45c5d0,0xb114a14515008b79,0x88cf6236446c8ae0,0x6236188e269246bf,0x48541035ba4b14b1,0xb108208214a0851,0x5d15008b97788e19,0xe2388b88d915bac4,0x711f11cfdc0c0424,0x84802a628084357,0x8010972506004662,0x2e04e32282e06e19,0xde1ac000424084a0,0xa8848180421a9c00,0x82a1290011171170,0x2719d0381b866f86,0xb4aa5562a586a542,0xa4b8d2a1525c6954,0x916d425a0aaa82a4,0x9a7d252841051041,0x91004a2c9459213,0x65908b82c90d926b] := by decide +kernel
theorem a12 : Q 96 [0x12552952,0xc50a824314924903,0x7fa4800825004584,0x58e18643213f8180,0xd835a493b118c20a,0xa4aa55274208245b,0x58c3518c129504a5,0x6208212200921921,0x325962b64960b243,0x649ad24314862927,0x50a81bdd24104b00,0xc845809864322c0c,0x6c1ad2aa51292e3,0x4331292e34aa4866,0xb3a8212b6cdde929,0x42082c6bf4105b64,0xed91da2c761365,0x909bc0c761b6d9ad,0x248679040d492468,0x41041058d410356d,0x900e90ec6e1315cf,0x3dd65bb037436ed6,0xdd24b14a542e290c,0x5218a49d490a81b9,0xd24104b00c845809,0x864322c0c06c1ad2,0x48c694a9628241d4,0x918d242a06df4904,0x128022c22c04c321,0x916060360d600508,0x421204250c601,0x8050502810870271,0x98ca30381b81b86b] := by decide +kernel
theorem a13 : Q 104 [0x4aa5562a5,0x86a5412950a92e34,0xaa48d50d4105493e,0x7a4a50820a208212,0x200945928b2426cb,0x2682c90d926b90fc,0xfb1f7f424d3ebe36,0x2a69f3f4c7b73c7e,0x876fc4c54d3b3e9a,0xa6b7345170bb6c6,0xe271a69d3f1b8b7b,0x3a436426cb2e82dd,0x393ba1b76170f8e8,0x9efd228f6f9238a3,0x8f5f91c4b828a2a4,0x7102d291c5115115,0x22884513a3a29164,0x37db2fb69fbed97d,0x82df671f7d86df66,0xb3d39e7c5c2e3cb8,0xaee945c29e3f0a8e,0x289e1f2277fc2e2e,0x8ae8a28a28a28a2d,0x22bae9cfc5745c45,0x1516f33d9ec579b1,0x5aac5671715b0c57,0x1348eeea94944103,0xb7a4b1086292c662,0xb114a14a08292988,0x4590c460b11b4fc,0x46c9ce27e230d88c,0xd6aaa5b94d549549,0x3b3ab8e25d735525,0x525c6a9b893892a9,0x269a5b2494590ca6,0x136595d82ca71272,0x99ae93af9a757349,0x34934e9e492ce8e7,0x3f25926d24b25d74,0xd74d319a69acbf34,0xd35cae43b184ec76,0x35db81d760b5db7f,0xce673774e5ee9aeb,0x74d74e4e6bac9acb,0xf519c7ce2ee9ce27,0xea335466a8ca7ab6,0x4d99ba2b75aec562,0xb74962b08feadd75,0xd75d5daedd75d29a,0xece1eeaedd5dba53] := by decide +kernel
theorem a14 : Q 112 [0xdb0111046d8948,0x95114ca44a46a888,0x2522523188a24371,0x2918c92994b3dde6,0x733d9cd90b7aace6,0xc3399ace766749a3,0xe9552a48a08347d2,0x55638975d16d6216,0x21058a26ac4624b8,0xd623125c69545041,0x5a9a08a242f4036c,0x86230988d911b216,0x70588c362335a4aa,0x52c4a84154aa552a,0x8b6b186a5412950a,0x923af4aa52841055,0x4410424401243262,0xae484d964d05921b,0x24d6954af6d25529,0x6254245b4ac352a0,0x94aa528410554410,0x42480124324d64cc,0x3d964d05921b2616,0x92950cd21504254b,0x155c6b1150c50c7d,0x48678ac457562295,0x88a82080a2a00764,0x311b22392388d915,0x82c46d7711b65c53,0xe3e50eef31aa2ba4,0xc6c914531f9cf7e8,0x28aeca090ebf1645,0xe6e3ee1b2ce05e39,0xbe0de35c3e3e58d7,0xfb1fbf6c6cc28ab0,0xa6ac29f7f20b4ab6,0x1b1d5f21591516c8,0x4c5645058a72f143,0x629ad23bba46bf08,0x12924a1282049a7d,0x7491e5c22420820a,0x426400d059a8b642,0x6cb26bacda079a6b] := by decide +kernel
theorem a15 : Q 120 [0x50c,0x44412912ca18445,0x32912b948444a44a,0x46304449ef2945d4,0x4492994c59de6733,0xd9cd90cbaace61b3,0x9b57ce6d974903e9,0x552a48a08205d255,0x638975d16d621621,0x621226ac4624b8d6,0x23125c6954562312,0x50411277a2804590,0xc461311b2236431e,0xb1186c466b936c6,0xc574d3203e645dc5,0xb8ae2669a6258b8e,0x258b85d3138dc4b3,0x597f8b789db6c8b2,0x1a8c262b6546d5f5,0x1861d461b519ad2a,0x954954a58950916d,0x4a094a8252a94a10,0x5526144104248012,0x4324364c83d964d0,0x5921b261692c50cd,0x21504254b155c6b1,0x150c65686290cf15,0x88a56229588a8208,0xa2a00764311b223,0x3d88d91582c46c31,0x1f4c06de04c1091a,0x81841093500e2126,0x8c2084881a3f3621,0xf882484c34266a2d,0x9642fe0b35aee69a,0xcd8838049280701b,0x781304242a49fdc0,0x6dc04c102a4e1042,0x4424347e6c4bd090,0x5b92130984c24971,0x9a433426cb217705,0x9a1b34ffe6b2954a,0xa2da961a9504a542,0xa4b8d2a954944105,0x493fba4a50820a20,0x8212200945928b24,0x26cb2682c90d926b] := by decide +kernel
theorem a16 : Q 128 [0x924924916d,0x254240b692495400,0x4a20820430d3f0d3,0xf0c865e6ab80d835,0xa552aaa13d2a954a,0x589509211d4a094a,0x854941fa552962a4,0x82502543b7a08292,0x40092192d3f25a7e,0xcb21bf6ab921b261,0x69248b695c820847,0x49638a2da57171e4,0x1059621058d58825,0x2a094a8d9008b218,0x8c26236447cb5182,0xc461b119ad554b72,0x9aa92a9283f54b78,0xa0dc96a92a92a9b8,0x9389389269a5b249,0x4590ca6136595d82,0xca61b29b69d2a94a,0xa5491410952c5571,0xac51c4d43125c686,0x24b8d2c71588a562,0x31a506eb14714104,0x8a28a00764311b22,0x3ae788d90dbb55c4,0x7127119ac0a1e04c,0x938480308212212,0x6a0bc610910207e0,0x98a0f36124261a13,0x3516cb21af059a1b,0x35e8e69ad2a9558a,0x961a9504a542a4b8,0xd2a9549441541525,0x4e9294208288208,0x488025164a2c909b,0x2c869c16486c9358,0x49282f028781304,0x242a4a09c0a1c048,0x5527013842442420,0x5e0989ff09c80fda,0x484c24d219a13659,0xcf82cd0d9ac9b0b] := by decide +kernel
theorem a17 : Q 136 [0xa543,0x3492c8212aceac46,0x34a1bd6390c50c7d,0xc82086c801dbcc46,0x7b119ec46ca8d562,0x36188e26954aac54,0xb0d4a8252a1525c6,0x954aa4a1a820a928,0x67494a1041441042,0x440128b2516484d9,0x64d05921b24d6012,0x50f0261215250cf,0x85f8a93041842,0x4215e0826da120b7,0x905b90d219a1365,0x974166b2686cd858,0xa2522582217c0,0xa29948948144a463,0x4105144a4632918,0xc88b799ccf673645,0x6ab399ece6c339c4,0xd24aa9516d0a8208,0x5749558e25d745b5,0x88588410a6ac412b,0x104a545350588250,0x1454022c86230988,0xd911b22b0588c362,0x335a4aa52c4a8415,0x4954aa2dac61a950,0x4a542a4a0fd2a94b,0x1041441042440124,0x3262ae484d964d05,0x921b24d6b1528252,0xa1525c6954aa4a20,0x82a4a13d25284094,0x950eee820a48802,0x5164a2c9e1b2c871,0xe06486c935a4aa51,0x41549621055258c,0x250250254a504149,0x100490c909931576,0x5939b55c9893926b] := by decide +kernel
theorem a18 : Q 144 [0xb143358a19e7,0x50cc528669259042,0x5e720334066b2082,0x1b20296cb8ee94f4,0x9ee965d55d2c3a62,0x6b3598b85d28aee9,0x45c2a43f238ba8a3,0x3f2288fc28b88ae8,0xb88a28a28a28a28b,0x48ae8ae8b88a2a2d,0xe67b3d8af362b558,0xad20e2b618ae26a5,0x52a95248a084a863,0x4a3fd6231a51eeb1,0x47174634a31d0c69,0x443a47141048a28a,0x76f3119ec467b1,0x1b21ff8188d8623e,0x9814301112903394,0x89650c222918cae5,0x21112918ca46304a,0x5128bca517511299,0x4ca653167799ccf6,0x73643eeab39b0ce6,0xc339c4e5951de8e7,0x951bf2d32b6d1ae3,0x3467e28c7a50ff89,0xe1f1a71a71a517e4,0x4fc69a516f33d9ed,0x9643deab61b0db2f,0x1352a19a49641095,0x6756231a516eb1c8,0x632b18ac82086c80,0x1dbcc467b119ec46,0xca8d56236188fa60,0x36c044411b60671b,0x625445329031f511,0x4a4632918c45122,0x38c5174632994ca6,0x52cf7799ccf67364,0x3ceab39b0ce6d973,0x9b65e59515e8a795,0x13f2d2336da25e54,0x47e2887a50ff89df,0xf1a71a71a4a1e877,0xc69a516f33d9ed96,0x43beab61b0db2f13] := by decide +kernel
theorem a19 : Q 152 [0x248665b150,0x412ce85411ce8229,0xd0a9d0ea085753a2,0x958875620515008b,0x799ecf62bcd8ad96,0x2b558ad862b89ac5,0x4b9d5289694d3a19,0x89694cfa19a95219,0x96f3a8212b6d2beb,0x212a12ac82086c80,0x1db23b458ecf6cb2,0x22f558ed86db89ac,0xd662e774ae8b854a,0xbe15115d471451bf,0x9144fe14515d1711,0x4514514514516915,0xd15d17114545bccf,0x67b15e6c56ab15a6,0x5c56c315c4d62a55,0x8a945286625a531e,0x866a549695d084ad,0xb4a7ad2a12a12ac7,0x974105b6c00ed163,0xb458ecf6cb222781,0x8ed86db898000a00,0xcea7286051291291,0x8ca40a2522523182,0xa52f948ae8a2494,0xca62cef3399ece6c,0x887d56738039cc36,0x7389ac50cd0cf14c,0x3a19e750cc0ce94b,0xfa19a49640675312,0xac80cd019ac82086,0xc80a5863ba43d27b,0xa5975574b0e98981,0x4301b6286dc025e4,0x511b6236c4b1b631,0x14410bce1a3f1d18,0xc14522b8ad8ae8ae,0xc1dfc1dca652cf77,0x9b3dcf6cb221755b,0xd86cf76cbb3dd2e,0xf2ca96f4b3ca95f4,0xabca94fa1ca90f96,0x868d795b689794f1,0xe6c734b987d28e93,0xf2cb949d26e92f49,0x3a47d16f33d9ed96,0x441eab61b0d22fd3] := by decide +kernel
theorem a20 : Q 160 [0x8b345669,0x14b348e28e25e471,0x2e0a28a91c40b4a4,0x7144544548a08a2a,0x76437db2fb69fbed,0x97d82df69ff7d86d,0xf66b4aa9562a5491,0x41095224b588c497,0x1a550cf114ac452b,0x114ac51410411450,0x3b2188d911b4fc4,0x6c89dc16236af88c,0xd6aaa9f72dca9ef5,0x495494f3aa5bc53b,0xe4aae32557192a9e,0xbf127125524964b2,0xd924a2c865309b2c,0x89bc16536af94cd6,0x9552ac54a9228212,0xa4496b11892e358a,0x19e229588a562295,0x8a28208228a00764,0x311b22369f88d913,0x382c461b119ad555,0x3ae5b9496a92a929,0xcf54b78a71c955c6,0x4aa4aae325e24e24,0xe2492c965b249459,0xca61365912f82ca,0x61b299ad24962a51,0x5041c5e854314314,0x2a08214ac452b114,0xac40a2a028aef311,0x9ec46c88f962b558,0x8d862389a9654d7a,0x52acd4a10952cd4a,0x2542549d58acdd44,0xb14ac44adb44bac4,0xf4e82082cd36801d,0xbcc767b1dc07d964,0x47eab1db0db71359,0xbaa512d29bf43312,0xd29b743352ca9af4,0x9668212d0d2de966,0x84b43477a12b6d15,0xe8f3e82082cd3680,0x1d9ec76ec71d9ed9,0x6446eab1db0db713] := by decide +kernel
theorem a21 : Q 168 [0x124aa5528820a,0x2f4954aa58cc5041,0x2c562094a8252b31,0x4105244022c86230,0x988f962364e6d571,0x186c466b4955543e,0x94b12a10552552aa,0xb8d16d630d4a8252,0xa152539e954a5095,0x828820848802486,0x4b2c909b2c8a7c16,0x486c935accd52894,0x971a19894971a554,0xa9259a084b43507a,0x4a50850d06da3e3a,0x820b34da0076c8e,0xd163be1b2c8a5c16,0x3b0db6cd694a92cd,0x42548ac46286296,0x2b114a7452b114ac,0x5141041145003b79,0x88cf6238ab88d914,0x7aac46c311b65d2b,0x8b8d4aa5c54ab375,0x4a2943312d2a2743,0x34acaa1f492cd042,0x5a1a81d2cd09494f,0xba12929d747bf410,0x41669b400ee48e3b,0x6e38ed965914382c,0x76d776dc4d249259,0x205b4816d2496296,0x21041208a0820430,0xc869f86432df60b0,0x1b06b8b359acd148,0xacf228e35238a393,0xdf91c4b828a2a205,0xa5238a22a22a2822,0x8a9d90df6cbeda7e,0xfb65f60b7da85df6,0x1b7d9ad2aa59541e,0xa552caa074a559a9,0x42599aa512929e75,0x289494e7a950cdc5,0xe10bea51435286da,0x94f6e82082cd3768,0x3b218ed91db4fd9,0x644fe0b1d86db70b] := by decide +kernel
theorem a22 : Q 176 [0x24056be04c00249,0xe082084857084884,0x8848567cc6e37427,0x1a4ab1e54ea6690c,0xd09b2cba0b35eae6,0xa93cd55f80480ab7,0xc0984856120048fc,0x1090ac1061155e25,0x820c682dcdb4a9d4,0xcd219a1365974166,0x86cd0d9b0b249553,0x98db6a9f74954b9a,0x49acaa3d931b6d22,0xe6926926aa1c9859,0xac9329774d9e698b,0xcd85a9fd4eea6f53,0x392c9aebb0b754be,0xea95dd64d5279b0b,0x3548e6b29243345b,0x4ae4102da4b145b4,0xa96dc61041658841,0x76f1ab104a541295,0x1b200c6433184c46,0xc98cd6e82cc61b31,0x9ad2a9545b4ac352,0xa094aa4aa52c4a84,0x94a1041441042480,0x126b2662e484d964,0xd05921b261696481,0x6d205b49242a0a3f,0x4820820c84580986,0x432282c06c1ad2a9,0x558a961a9504a542,0xa4b8d2a9548b6a12,0xd04152546e929420,0x8288208488025164,0xa2c909b2c8abc164,0x86c935a45b4947e8,0xb6952da8df22d848,0x66e2f0820b208204,0xa5178252a094a8db,0x632198c26cb263,0x6454e0b3186cc70b] := by decide +kernel
theorem a23 : Q 184 [0x902878121,0x5240a1c104242b06,0x1091090b97826361,0x38dda42613093486,0x684d965d059a1b34,0x366c2d2a954b8f52,0xc352a92a94b12a15,0x2529420828820849,0x25164c79c909b2,0xc9a0b24364c2c024,0x95c380dbc098006d,0xc04c015270821221,0x216ff3658be84e36,0x484c24d219a13659,0x17382cd0d9aa8735,0x94aa5555bba552a9,0x4b12a122da961a95,0x4a55294204a0a93,0x104109200490c969,0xf93c365916f82c90,0xd930b009016df81b,0x9478208488485,0x495b3e06c015a9cd,0xb6371b09909849a4,0x33426cb2e82cd0d9,0xb0b356be92d5d2aa,0x55a3ad3d16d2d1c5,0x4b3f092aa54927e1,0x410a6a36b859b92,0xb2f528a820ad4c0a,0x2ac3c50116436426,0xcb2cb22d70586c36,0xa7f53bc8b27d963f,0xa1ba64da4df4d32c,0x5e6262b85c2e1561,0xf8d1560fb634dc6e,0xc4e35d21b2136597,0x416e86dd85baaff9,0x15efb2bbf16e2a6a,0xb9f1b0dd35a92fc5,0xb8ae9a698d14daf8,0xd170b85c4e2dec6e,0x34dd9d21b2136597,0x55beec0dd0dbaa5f] := by decide +kernel
theorem a24 : Q 192 [0x25ffa961a9504a5,0x52aaafdd16d4b176,0xe9504a55294204a0,0x4a88208490025164,0xa2c9e1b2c8c3c164,0x86c985afbe5507af,0x9d542792a96e5503,0x92a9282f5495c3aa,0x7e737f92647256ae,0x4951d64eaf724945,0x90d9e1b2c8c1c161,0xb0daa9da1e916d62,0xbcfc8d0924b3a2da,0x54b6bdf0820b2342,0x8b78d46304a5412,0x951b600c6433184d,0x964c6cb7416630d9,0x8e169552e354a252,0x57aea552a9562bcf,0xcbaf528a1a952942,0x82c82086d801db2,0x3b458ec26cb22ff0,0x58ec36db85cb2a83,0xd78f29bbe86bbf95,0x47f2a57e872d0e56,0xdca7df3739abcc7e,0xb6f5a3969ca7eb1f,0x577ab5d56f6bb5da,0xfd6cb22f7ddfeff6,0xa9f66bc8bb7d975f,0x15374cb34abe9898,0xae9a6171a2ae9f0b,0x85db637138dc6e2d,0xece90d909b2cba0b,0x7573ee86dd85a552,0xa8d528252a954aa3,0x54b153412954a508,0x20a12820a4900251,0x64a2c909b2c9b032,0x4364c2d55509e6ca,0x6ef2552dca94f255,0x25525534fae6df35,0x398dcd59f9a69a69,0x24d75c86c84d9645,0xdf0374bba5d52f0b] := by decide +kernel
theorem a25 : Q 200 [0x1,0x43c09821215e40a1,0xc10d1093500e1584,0x9a30821215826c47,0x705bda130990d219,0xbc365919782cd0d9,0xa6b35e5e050c50db,0x8db11b625e406dc1,0x46d896014410bee,0xb9f09105148de07,0xbe2ba2c1e7ca1c8c,0xf7b5b3dfd6cb2327,0xddfeff6cf735b3dd,0x84e012036e084857,0x901b7041090ac18d,0x1043418e0db1b8dc,0x6e84c2643486684d,0x965d819ae9734d66,0xb07c001b60040001,0x58084810941512a,0x684a98a851400210,0xe04e331944170370,0xd7186e92554a8b68,0x541061fa4aac52c4,0x208214d588c4971a,0xc4624b8d2a2a082b,0x53405148ce804590,0xc461311b2236463e,0xb1186c466b90d91,0x9ee2c374849b8d75,0xcff233df4d31b09c,0x6c271b0916698d84,0xe3630df30be13851,0x5d86315d15d15d15,0xdc6e371b8dc6e371,0xa6b2492f2f31b6d8,0x4ee92c1f3493582e,0x4c2da5e694dcfe63,0x6da5dcd24d24d3ff,0x930b34a64ccdd383,0x9a64f36164971d81,0xec0726666baec2cc,0x63d77576eaecd1e3,0x9b0b34a6694cd661,0x695557ee94b12a12,0x5284a8412a8b6a50,0x4a54129504a56208,0x2124009219213259,0x65918b82c90d930b] := by decide +kernel
theorem a26 : Q 208 [0x319d8beeb15d89e,0xe9b0675dba6bab9f,0x35d6756a350ba65d,0xd39a8cd519aa3299,0xb3374562b15ba4b1,0x5b11c973375d75d7,0x576bb75d74a6eaed,0xd5dba5349225a2da,0x572081a92c516d2b,0x8b8c2082cb1082c6,0xa318252a094a8d90,0xe90c461311b2236,0x5ba0b1186c466b4a,0xa5562a504a5524a2,0xa68415255ce92942,0x8284a0829240094,0x5928b2426cb26c0c,0x90d930b5552dca6a,0xa4aa48ebd52de298,0xf25525525535d271,0x27124d34d2494590,0xca6136595d82ca61,0xb29c2d24820aa492,0x4a0aa4a50820a12,0x820a490024164a2c,0x909c19e0ce6c19c9,0xb239353f492aa545,0xb42a082e5d255629,0x6210410a6ac4624b,0x8d623125c6951505,0x5541014a9e2a0116,0x431184c46c88d919,0xb82c461b119ad24a,0x545b4a8a86282e3d,0x258e298745b4ae2e,0x30820854e8588429,0xab104a541295028a,0x804590c461311b22,0x3658ac16230d88cd,0x6aaa5b94d5495491,0xd7aa5bc52fe4aa4a,0xa4aa6ba4e24e249a,0x696c92516432984d,0x965760b2986ca70b] := by decide +kernel
theorem a27 : Q 216 [0x4b241,0x91e902da4854120b,0xcf49219a4a5c820b,0x20820c8458098643,0x2c50580d835a590c,0xc0cd019a4b215343,0x1490cc2082c82086,0xc80a69de2345d213,0xa596e82e9b13d355,0x74b205b40b6922da,0x45b08208542a682c,0x6a081286c8031dac,0xc7eb15b26365bbbb,0x31fecc70df9190eb,0x3522ce0515cb3ca2,0xa312a2ba69109162,0x1e09e6596702f319,0xf06f1ac559e9a4c6,0xc9190eb3534cbb75,0x985b442459179b8f,0xb86cb381798bf837,0x8d7167b6cc7fdb1b,0x166b3c2ac2ec2aeb,0xf60b21b215915173,0xb098ac8a0b158ae2,0x86c535acd662e745,0x63be158df8545d15,0x1151472385145345,0x1451451451451451,0x5d14516d76bb5fac,0x56c8af762b6278af,0xf62b86fa49552a2d,0xa1504174e92ab14b,0x1082085356209588,0x252a29a8204a028a,0x804590c461311b22,0x364560b1186c466b] := by decide +kernel
theorem a28 : Q 224 [0x94b1,0x2a105522da8c8741,0x5495fba4a508128,0x12a2082122009099,0x28b25d1ecb237705,0x92d7724d6921996f,0x20816d24ee4102da,0xc8d082c6a318252a,0x94a8d900632198c,0x262b75b98d96e82c,0xc6d7731c4d554b72,0x9aa92a92bdf571c4,0xbae6aa4aa4b8d537,0x127125524d34b649,0x28b2194c26cb2bb0,0x594daee5389c59ad,0x2ec4bdb1b3615615,0xd5855e3e412c86c8,0x564545cec262b228,0x2c564b8a1b14d695,0x52e25a944a4b8d2a,0x921996f31dd04256,0xdaefd25284105904,0x10d9003b64768b1d,0x84d9646de0b1d86d,0xb66b555647cac7f5,0x495495ebaa5bc534,0xe4aa4aa4aa7efc49,0xc495492592cb6492,0x8b2194c26cb23670,0x594c365335a554b8,0xd52894971a19a486,0x65bcc6f41095b6b4,0xf494a10416410436,0x400ed91da2c76136,0x591af82c761b6d9a,0xd554b729aa92a923,0xaf54b78a67c95495,0x4954dc49c49c4934,0xdc492516432984d9,0x646ae0b2986ca66b] := by decide +kernel
theorem a29 : R 232 6 (p [0x2554a94a86,0x69668212a4aac712,0xeba26ac4624b8d62,0x3125c69543358858,0x841228208228a007,0x64311b2230988d91,0xcb82c461b119ad21,0x98a824314924905f,0x7a52a49501288208,0x22c22c70c3219638,0xf0580d835a490cd1,0x6d2a2a082ffd258e,0x28b695c5c610410a,0xb10b10853562094a,0x8252a0515008b218,0x8c26236446cb1582,0xc461b119ac559a8a,0xe931b24514cbe759,0xa0b68848b22f371f,0x70d96702f327f06f,0x1ad62a586a541295,0x4aaa944105495bba,0x4a50812812a20821,0x2200945928b2786c,0xb238705921b25b4e,0xaaa5b94d5495491d,0x7aa5bc544e4aa4aa,0x4aa6e24e24e249a6,0x96c92516432984d9,0x65760b2986ca6da7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (s a15) (A (s a16) (s a17))) (A (A (s a18) (s a19)) (A (s a20) (s a21)))) (A (A (A (s a22) (s a23)) (A (s a24) (s a25))) (A (A (s a26) (s a27)) (A (s a28) (s a29))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 238 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x2aaaa20,0xf55c65b10392cc64,0xaa487fd55666accc,0xb74b0fb92a92a92a,0x92d76accc99994c3,0xdeaccc974b269623,0x99a15c92592d25e5,0xb2494590d10e1344,0x3b2cb2c3f05a21c3,0x688735924ba1e774,0xd34934a64877cd0e,0xb926311873cd399a,0x49a532666692e8ac,0xd119a5311871ce64,0xbabb29ba6334d34a,0x6694d1643f184d96,0x4f3e0bf1a89fc61b,0xff19ace61b77435e,0xe869cd71ba6ba19f,0x35d0cb9aa30c7861,0xd468173666e9cd46,0x17f354668ac2ee2b,0xb7ba2b518ac2cee,0x92dd5daec2beea05,0xdd5d94dd75d5dba8,0xb21b2136593cf86c,0xf3e7f73cf86cf3e6,0xb39855dd0a7ba6ba,0x6ba14735d5d9a13f,0x5184dc25ee9cd466,0xa8c24e6ba5339ccd,0xd15a8c56e92d25ee,0xaec5611f75d75778,0xb7576eba5375768b,0x21b2136593cf82cf,0x3e1b3cf9acf3e117,0x2d96c6610f19841c,0xb6e374d3196cc60f,0xf2d8ce960f719a05,0xcb7333196cc65b31,0x96e96bb2dccdda59,0x8e96232d98ca6334,0xb98dd75778b3198,0xd16434ef84d9653b,0xe6b3cfa79d3be1b4,0xef9ac924c60ef749,0x349341ce49a5325c,0x66311837cd24d24d,0x24d2993337446694,0xc46694c934a62306,0xb9aeaedd5d98cd29,0xbabb3520e9074590,0xfc6136593cf82fc6,0xa27f19afc6c1f249,0x318edd24d06792e3,0x3493418e498c460b,0xf34934a64cccd24d,0x25d119cc16e4cccd,0x119a4babb31a05cd,0x75d319a907483a2c,0x87e309b2c9e7c17e,0x335f8c37e33582bc,0x14e09f04b9e7c160,0x8f81821d7607f03b,0xaec0decaed4be067,0x2f815cf3e0b027a,0x9c08fe301ff8c06,0xecf8d82e79f0580b,0xe0602700f9e7d87e,0x17007b0fd93cf82,0xcf3e7f73cf82cf3e,0x9e73cf9e7cf3e007,0x3cfb279f64f3eb67] := by decide +kernel
theorem a1 : Q 8 [0x5666ab8,0xd554b729aa92a923,0xe754b6817a5895c9,0x29ab3324a6acccb7,0x4b1ef92a93334479,0x2a9b4b26964aa49a,0x696c925164344386,0xd10ecdf659f182d1,0xe1b4439ac9247ae,0x636da8c93493479e,0x49a532478e63118e,0xfcd24a66924ccf16,0xa3119a2334a649a5,0x3118edcd51a8c24e,0x6334a66340b9a69a,0x5334a68b21f8c26c,0xb203f05f8c37e335,0xf8d95475eab8d554,0xb729aa92a923a754,0xb681756666aed599,0x925356665ba58e7c,0x954954999e2cda59,0x34b25524d34b6492,0x8b21a21cd68876ef,0xb2cf8c168870da21,0xcd6731cbba38f74d,0x1c3babb346fee9ae,0x8ddcd518dbc6cee9,0xcc6bee94ce7335d8,0xd5d466a8cd158b7d,0x762b15ba4b75d75d,0x74a6eaed7634f757,0x6ea05dd751643642,0x6cb279f059e7c68e,0x79f0d9e7cd74b19f,0x8ac66e32f1938ac6,0x3e317158c3c60ee8,0xbfc5ef8d2e674b17,0x7d2e962e711d2c47,0x4b11d2c4653a585b,0xc4653a5ccc562df5,0xd88e96235dd2c562,0xb15d2c46234590d9,0x9b2cb2c80be061b,0xd9acd64922b16b8,0xac59e694c934a648,0xb1cd15f9263118ad,0xcd119a5324d29933,0x3298abcd24562311,0xcce667324d519a53,0x518a9d466334a669,0xa5334a68b21f8c26,0xcb202705f8c37e31,0x4ff8cd74b14b8a3c,0x50f889fc56277158,0x9bc478899c4bf8d2,0xe674b12bd2e9624f,0x11d2c474b11d2c56,0xbba585bc46247298,0x8fe973315d2c4733,0x9988e962315859c5,0x74b1188d16436426,0xcb2cb201f0586c36,0x6b3592498c46ee9a,0x692688bc93576488,0x9cc62310f9a23349,0x34a649a532666531,0xbba235d9cc46239,0x9a15ce6eba237576,0x235d9a5334d299a5,0x34590fc6136593cf,0x82fc61bf19afc66b] := by decide +kernel
theorem a2 : Q 16 [0x191cc7e637317,0x989cc3e617307981,0xcbfe5f72c3951c98,0xe46f21b901c7ce5e,0xf2f38ddc5ee2bf12,0xf977cbae1d70cb97,0x3cb8e5bf2dba2c86,0xc84d9640ee0b0d86,0xcb5f0b5666ab8cb6,0x5a755c66aed57192,0x5355c6aaa5b94d54,0x95492cf9ffcb7892,0xfc954954954dc49c,0x4954934d2d92494c,0xd68b6f394c26cb2b,0xb0594c36533596cb,0x62b2cb8cd02e5b2c,0x7a8cb6632d98cb0e,0x5ba5b69ca2e63a59,0x8cb6632da8e9663a,0x598cb66329d2cafe,0x632996e66632996e,0x666351a8c666331a,0x2c869df09b2ca77d,0x903382d3be1b4ef9,0xae52bbca56fa5959,0xe52af955e52a7ca2,0x3c5b6547c4a7ebba,0x58bbc465372994be,0x9625711949ca651f,0xa5cce96da728b88c,0x8cf4b20f88c7ff4b,0x1ef88c77f4b1cf8d,0xbe9623a588e96230,0xc784de962311a2c8,0x6cb2ca03d9640be0,0xb0d86cd66b287941,0xc9fe4f7277939c9b,0xe4d7267931c97e4b,0x7257929c93e49724,0x7921c8fe3671738a,0xdc49e21f0fb873c3,0xe12f07b837c17e8,0xb799ecf6cb205755,0xb0d8686789924bb4,0x374934a6491dcd24,0xd237926311919ce7,0x33299a49a4ba2334,0xa62322f9a2334935,0xd74c6694cc681734,0xa66340b9a6a2c87e,0x309b2c9e7c17e367,0xc61bf19ad522baa4,0x4f5488ea90fe539a,0xa4aa490dd5a590be,0x962ef24a6accc999,0x94c84eacce974b20,0xf9ce665324a6a925,0x354e635fa588e962,0x354e6733996c9251,0x643443a03d10e80f,0x659027a09d10e1b4,0x439ac92482e63a1a,0x8c934934a64903cd,0x2039263118ffcd24,0xa64ccd11e692a311,0x9a53119a53118fdc,0xd24d5185fcd29a8c,0x7dea3319a69a5334,0xa68b21f8c26cb204,0x705f8c37e367c66b] := by decide +kernel
theorem a3 : Q 24 [0xece75f94ade7,0x575daa44f24a6ab8,0xc93a794ce8eab8d5,0x39fcccb729b7d525,0x524c7e67f31baa5b,0x94abe4aa4905d524,0x7aea8e5c67e48a5c,0x95490db855cb6492,0x8b45a2d16cf0d964,0x14e0b0d86cd66b2d,0x96cdfe6f7377ba69,0x8cb66331796c5655,0x727f8cd02e5b999c,0xdce5ee90fcc65b31,0x96dd158c7c562b31,0x96dd5d92d25e6329,0x96e66635d96e66eb,0xae8ccc6634590d90,0x9b2cb2d9609f0586,0xc366b35cb3394ade,0x7275dca327a19c7c,0xa6717944fedb3879,0x4ce0f2b8e594dfe6,0xf73779b5cd9f2d0e,0x56d989ccee61f94b,0x2f293de872d0e56d,0xca38f18b8b5c4ee2,0x37103879c35e14f0,0x8783bc76cb28b45b,0x21365904b82c361b,0x359acdce6df74dae,0x6cf34d3ebb74d74c,0x2e6a8ca9e4ef74e6,0xe94ce733519aa335,0xd15babb159b1c562,0xb7496ebaebae94dd,0x5dbabb7502eeba8b,0x21b2136593cf82cf,0x3e6bf3cf86cf3e6b,0x5666a913cd35bca3,0x2724a6ab8c935794,0xcd4eab8d554d94d3,0x4faec954930799bc,0xc0ea96e527392a92,0xa92a9a3871878b3c,0x4de698cd34d34925,0x168b45a2d909b2c8,0x23e061b0d9acd649,0x263a1ba492e34839,0xa5ff24c62326f9a4,0x9a49a532666692e8,0xc1cd2988cd2988cd,0x2e6926ba19f34a6e,0xaedd319a69a5334a,0x68b21f8c26cb2087,0x5f8c37e30df8cd6,0xaccd571e268f1989,0xfcd5daae325c6533,0x43aae35552dca6aa,0x4b8d20e497dd52de,0x24d725525525535d,0x27125524d34b6492,0x5345a2d96e5309b2,0xcaec16530d94cd64,0x9267f31b6cceee92,0x66f34924b3e7ff31,0xb6c99e69269268f3,0xc91d39a532666e8b,0xfcd1339a22f243fe,0x6aeccce65f35d742,0x8e6307fbabb75766,0x839cd0639a5334a6,0x8b21b21365903f82,0xc361b359accae64f] := by decide +kernel
theorem a4 : R 32 1 (p [0x54e7f33,0x2dca6e7549549323,0xaa5ba5959c95488e,0x4aa4aa5b40bd2ced,0xe494d52992535666,0x494d5999ce964d2c,0x9549399ccb64928b,0x21a21c2688765964,0x15e0b44386d10e6b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 33 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x41c3fc3dc,0x3bc39c37c35c33c3,0x1c2fc2dc2bc29c27,0xc25c23c21c1fc1dc,0x1bc19c17c15c13c1,0x1c0fc0dc0bc09c07,0xc05c03d16436426c,0xb200e0b0d86cd66b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (6014368186151990256 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_130677__k13

open PEqualNP.Outside.V_meta_130677__k13 in
theorem PEqualNP.Outside.V_meta_130677__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6014368186151990256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6014368186151990256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
