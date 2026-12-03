import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128084__k13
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
def target : Nat := 17298888096424262673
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
    have cert : Matrix.binateCliqueM (rootState 7 u).words 11 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 11 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [8, 40, 56]) run (by decide +kernel)
    have two : successiveDrops target 0 [8, 40, 56] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], #[0x7,0xb,0x13,0xf,0x23,0x83,0x17,0x43,0x1b,0x27,0x103,0x4b,0x47,0x183,0x2b,0x87,0x38a0800,0x8b,0x107,0x10b,0x53,0x33,0x334c100,0x203,0x34d140,0x2f,0x303,0x113,0xc3,0x93,0x5b,0x38a0100,0x934510,0xa3,0x213,0x9a6180,0x830510,0x4f,0x63,0x8a2180,0x143,0x31c38a0,0x334d140,0x38a2180,0x39a6180,0x57,0x1c3,0x38a0828,0x3aaa280,0xab,0x20b,0x153,0x38a0830,0x187,0x223,0x37,0x32c38a0,0x334c200,0x123,0x283,0x1f,0x38a2100,0x9b,0x207,0xc7,0x3a69240,0xb3,0x29,0x35f38a0,0x3b,0x6b,0x375c510,0x3288a0,0x39a4934,0x51,0x1008a0,0x34d240,0x375c200,0xa7,0x8a38c0,0x934100,0x15,0x314c100,0x25,0x383,0x328830,0x75d550,0x3aa8200,0x92c34c,0x184114c,0x186baa8,0x14b,0x73,0xe3,0x82834c,0x97,0x403,0x100228,0x31f38a0,0x38a2280,0x530828,0x334c328,0x375c100,0x38a0810,0xd1,0xe1,0x100830,0x610534,0x9b6590,0x147,0x2a3,0x34f1c0,0x610530,0x38a0200,0x91,0x111,0x1a1,0x32fba68,0x45,0x1308a0,0x334d240,0x3828200,0x39a6100,0x12b,0x200134,0x8b2590,0x39a4100,0x39a492c,0x3a6924c,0x3aba690,0xa1,0x10f,0x129,0x1a3,0x2008a0,0x1871550,0x36f38a0,0x67,0x121,0x163,0x243,0x9b6180,0x1975550,0x89,0x49,0xa5,0x127,0x200830,0x34c100,0x75d240,0x124c32c,0x22aba68,0x3a69870,0x8f,0xc1,0xc5,0x191,0x293,0x1008b0,0x2288a0,0x34d268,0x510638,0x5308a0,0x75d570,0x8a2100,0x8a2280,0x1141870,0x124c328,0x126baa8,0x187155c,0x38a0838,0x3a69840,0x3b6d974,0x109,0x18b,0x193,0x3288b0,0x1571868,0x186924c,0x1934510,0x1975140,0x32f38a0,0x375c500,0x3a28200,0x3a68200,0x31,0x141,0x253,0x2c3,0x100238,0x228830,0x32c934,0x32c9a4,0x34c200,0x53492c,0x75d140,0x75d574,0x8a31c0,0x155c738,0x1830510,0x196fbac,0x197555c,0x314d140,0x31a0100,0x324c100,0x32c31a0,0x32c39a4,0x334c32c,0x38f35d0,0x39a6280,0x39f75d0,0x19,0x1d,0xb1,0xd3,0x115,0x151,0x13492c,0x1349a4,0x22834c,0x328200,0x34d174,0x530800,0x738610,0x75d650,0x830100,0x830500,0x834510,0x928280,0x930510,0x934500,0x9a2180,0x114c328,0x1571840,0x185155c,0x197514c,0x2180228,0x22a0828,0x23aa280,0x25b38a0,0x314c200,0x324c200,0x32c314c,0x32fba28,0x334c610,0x334d100,0x374c100,0x38a0834,0x38b2510,0x39f71c0,0x3a79650,0x3aa6180,0x3aba280,0x61,0x8d,0x95,0xa9,0x125,0x131,0x149,0x161,0x189,0x1c1,0x211,0x221,0x229,0x241,0x249,0x251,0x130828,0x200130,0x200530,0x2021a0,0x24c328,0x34e280,0x75c610,0x828280,0x82c34c,0x830610,0x834100,0x8a32c0,0x8b2180,0x8b2510,0x8b2580,0x8b2690,0x8b6180,0x8b6590,0x9b6580,0x114c280,0x12438a0,0x124c200,0x1871510,0x22838a0,0x31f79a4,0x324d140,0x334c110,0x334c130,0x334c280,0x375c610,0x3828800,0x38a082c,0x38b2590,0x39b6590,0x3aaa200]⟩
def E : Array Nat := #[0xffaaffaaffaaffaa,0x55005500550055,0xffffffffcccccccc,0xff00ff00ff00ff,0xffffffff,0xffaa0000ffaa0000,0xffff0000ffff,0xf000f000f000f000,0xcccc0000cccc0000,0xf0fff0fff0fff0ff,0x3333333333333333,0xffaaffaa00000000,0xffff000000000000,0xffccffccffccffcc,0xffffffff00550055,0x5555555555555555,0x33003300330033,0x55ffff0055ffff,0xf0f0f0f0f0f0f0f,0xffeeffeecccccccc,0xeeeeeeeeeeeeeeee,0xf0a0f0a0f0a0f0a0,0x550055ffffffff,0xaa00aa00aa00aa,0xffffffffffff,0xf0f5f0f5f0f5f0f5,0xaaaa0000aaaa0000,0xff55ff55ff55ff55,0xffccffcccccccccc,0xffff0055ffff0055,0xf000f000f000f00,0xffffffffffff0000,0xcccccccc,0x11001133333333,0xff00ff0000000000,0xffaaff00ffaaff00,0x33003333333333,0xffeeffeeffeeffee,0xffffffff33333333,0xaa00aa00aa00aa00,0xcccccccc00000000,0xfff0fff0fff0fff0,0xfffffffff0f0f0f0,0xffaaffaa,0xf055f055f055f055,0xffff0000cccc0000,0xcc88cc88cc88cc88,0xffccffcc00000000,0xffff3333ffff,0xffffcccccccc,0x11001100110011,0x330033ffffffff,0x5500ff005500ff,0xff000000ff000000,0xffcc0000ffcc0000,0xfffff0f0fffff0f0,0x33333333,0x3333ffff3333ffff,0xffaaffaacc88cc88,0xffee0000cccc0000,0xffffff00ffffff00,0xffffffffcc88cc88,0x33ffff0033ffff,0xfcccfcccfcccfccc,0xffaa000000000000,0xfffff000fffff000,0xffffffffaaaa0000,0xfffffffff000f000,0xcc880000cc880000,0xcccccc00cccccc00,0xf0c0f0c0f0c0f0c0,0xf0f3f0f3f0f3f0f3,0xfcfcfcfcfcfcfcfc,0xffcc0000cccc0000,0xffff005500550055,0xffffffffffaa0000,0x440044cccccccc,0xaaaaaaaa00000000,0xaaffaaffaaffaaff,0xccddccddccddccdd,0xccffccffccffccff,0xeeeeeeeecccccccc,0xffccff00ffccff00,0xffff000000550000,0xffffff0000000000,0xffffffff00330033,0xffffffffaaaaaaaa,0xffffffffff,0xffaa0000ffaa,0xf000f000f000f,0x3300ff003300ff,0x55005533773377,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xa0aaa0aaa0aaa0aa,0xafaaafaaafaaafaa,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccccccccccc0000,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xf0f0f0f000000000,0xf0f0f0f0f000f000,0xfafafafafafafafa,0xfffafffafffafffa,0xffff0000aaaa0000,0xffff0033ffff0033,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0ffff0000,0xffffffff88888888,0xffffffffcccc0000,0xffffffffccddccdd,0xffffffffff00ff00,0xaaaaaaaa,0xffaaffaaffaa,0xffff5555ffff,0x11ffff3333ffff,0x33ffff3333ffff,0x44cccc0044cccc,0x55ffffffffffff,0xf0a0f0a0f0a0f0a,0xfff0fff0fff0fff,0x3300330033003300,0x5055505550555055,0x5500550055005500,0xaaaa0022aaaa0022,0xbbaabbaabbaabbaa,0xcccc0044cccc0044,0xcccccccc00440044,0xf033f033f033f033,0xf050f050f050f050,0xf0e0f0e0f0e0f0e0,0xf0f0f0a0f0f0f0a0,0xf0f0f0f0f0a0f0a0,0xf0faf0faf0faf0fa,0xfaaafaaafaaafaaa,0xffaaffaaffaa0000,0xffee0000ffee0000,0xffeeffee00000000,0xfffa0000fffa0000,0xfffafffa00000000,0xffff0000ffaa0000,0xffffffaa00000000,0xffffffaaffffffaa,0xffffffff00440044,0xffffffff00550000,0xffffffff0055ffff,0xffffffff55555555,0xfffffffff055f055,0xffffffffffaaffaa,0xffccffcc,0x55ffffffff,0xffcc0000ffcc,0xffff0055ffff,0x50005ffffffff,0x11001100550055,0x110011ffffffff,0x11ffff0011ffff,0x33003300ff00ff,0x33003303330333,0x44004400440044,0x50005000500050,0x55000000550000,0x55005500000000,0x5500550055ffff,0x55005500ff00ff,0x55005555555555,0x55555500555555,0x55ffff00000000,0x77007700770077,0xf0c0f0c0f0c0f0c,0xf5f0f5f0f5f0f5f,0x55ff55ff55ff55ff,0x5f555f555f555f55,0xcccccccc0044cccc,0xccdd0055ccdd0055,0xccddccdd00550055,0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xeeeeeeeeaaaaaaaa,0xf0f4f0f4f0f4f0f4,0xf0f5f0f0f0f5f0f0,0xf0f5f0f5f0f0f0f0,0xf0f5fffff0f0f0f0,0xfa00fa00fa00fa00,0xff00aa00ff00aa00,0xff00cc00ff00cc00,0xff00ff00aa00aa00,0xff00ff00cc00cc00,0xff00ff00f000f000,0xff55ff5500550055,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xffaaaaaaffaaaaaa,0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffbbffbb33333333,0xffc0ffc0ffc0ffc0,0xffccffccfcccfccc,0xffccffccff00ff00,0xffeeffeeffaaffaa,0xfff0ff00fff0ff00,0xfff0fff0ff00ff00,0xfffcfffcfffcfffc,0xffff0044ffff0044,0xffff0050ffff0050,0xffff0055ffff0000,0xffffffff0044cccc,0xffffffff00500050,0xfffffffff0f5f0f5,0xffffffffffff0055]
def p8u4d0 := pageBank E 12 1 9 #[0x1fc]
def p8u4d1 := pageBank E 11 8 14 #[p [0xfd0afb3dec9,0xfb26ee7db5fae1f3]]
def p8u4d2 := pageBank E 10 34 23 #[p [0x9813b5302668,0x20bf1ac0aea581ed,0x4b027a9604d52c27,0xca0073e7002bca00,0x7b94009f28013650,0x9f4a00bf10001fa],p [0x81ee67029e8,0x204d98015db0063e,0x6402be8807bd2809,0x9b206366402ae880,0x79d0009fa084fa60,0xff6e6056d4c0f5a],0x2f9840af3]
def p8u4d3 := pageBank E 9 56 32 #[p [0x2c3fca000031f2,0x700af200700f72,0x7009b2002821d2,0x5f280100af1,0x80100f7150400992,0x1005b2004009f1,0x7027d200403fd2,0x7017e2000003f2],p [0x7c0f5a084c0992,0x7c099a004c31d2,0x98100ad998103192,0x2c05e2082c0ae2,0x82c0f62082c09a2,0x2817ca002c31e2,0x58100f69502c098a,0x581031a2082c27c2],p [0x280ada00600af2,0x8100f3200280f5a,0x600f7250100a9a,0x20600ab250100f1a,0x20600f32000409b2,0x100af9004c05d2,0x15da084c0ad2,0x7c0ada084c0f52],p [0x80af200080f72,0x81c0a720028099a,0x3fda001031b2,0x39f208100ab2]]
def p8u4d4 := pageBank E 8 12 32 #[p [0x101c0a7198080ad1,0x280ad9f8100a99,0x502c0f4958600f61,0x50400ad100080af1,0x50400f5100080f71,0x2821d1000005f1]]
def p9u3d0 := pageBank E 12 1 9 #[0x1fb]
def p9u3d1 := pageBank E 11 20 15 #[p [0x3bf747ec1fd8,0x3f317f42be87fd0f,0x7a13f426e93fd27d,0xa2ff45fa90fd21f2],0xff64fec8edd5fb]
def p9u3d2 := pageBank E 10 112 26 #[p [0x4afe8a,0x21f201087c800fd,0xfa000e7e84009f90,0x3087ca5421f20908,0x7c82021d22a087c8,0x3821f2103f7c8702,0x1f2000e7c84009f1],p [0x13fe82,0x417ea0e05fa80417,0xf2003e7e82c0ff90,0xb03de42c09f92705,0xfa82017ca2a05fa8,0xa017ea0105fa8041,0x7e20b3e7a82c0fe9],p [0x51026e81,0x31ba040c6c93c09,0xba2a09f680427f20,0xffe80c27da0909,0xf683827da2809f68,0x427da0109f484c3,0xfda000ff680c17ea],p [0x1026e80,0x409b200057e82809,0xda000576800a3fa0,0xc7e81031f2000c,0x7c8009ffa0402fe4,0x100af903026e8240,0x9ba0a026e828099a],p [0x103fc80,0xc0f7a0803d68a80f,0x7a0e03de8a00f7a0,0x103de8040f720302,0x7e82409fa0802768,0x20099a2a026e8380,0x9ba28026e80409f2],p [0xe02fe80,0x40bfa0102fc80043,0xfa0039fe8240afa0,0x802b68a80afa0e02,0xbe8a00afa0102be8,0x40af20510be814e,0x6fa0903de8380ffa],p [0x1cfe80,0x75fa003df6800b5,0xfa0008fe8015dfa0,0x17e80418f30300,0xfcc040d730104fcc,0x42dd3010474c040,0x5f200017c80c0afa]]
def p9u3d3 := pageBank E 9 157 35 #[p [0x5043b2000,0x17e400205af880,0x13c21f1000e213a4,0x1c047480c2004f,0x88484009f1080801,0x3a2001c027c40014,0x10f88504009d1000,0x5043a20010017c40,0x802f88000005f1],p [0x1d01ef2060,0xb027a4004e04fc80,0x2817d90000047f2,0x20c05b889c020bf,0x1008181762010b02,0xf84020805f080100,0xbf10014417e9010,0x581fc200000e7c80,0x1f90000439b2],p [0x187fb4000,0x90ff6800021fe900,0x1803fd2001383bd4,0x60105f88004e01f,0x90082417e2000580,0xbe20000407c82416,0x7b48702c0fe9010,0x581fe2060b03da40,0x4e07bc8082c0f71],p [0x30501334140,0x90266828be04c905,0x103192880206324,0xff68002602f,0x880000c1f200002b,0x3b400003d7680418,0x13690180427d2010,0x304ea4020909f480,0x27ae90018027d2],p [0x81364000,0xa0c748001018e900,0x431b20044063a4,0x60402be4001405e,0xc8001043f9090201,0x5f2100402b640408,0x578800280af90a0,0x2015b2000a02b641,0xa217c820600af1],p [0x2bb4000,0xa02668000018f900,0x8200992010601164,0x601026c8040c049,0x90082409b2010b01,0x32400040c6c80414,0x4c90000c15da000,0x5027b40001057480,0x145fe9040103192],p [0x102885e4001,0x103fe4041207b900,0x80ff100038e6f2,0x1103de4000407b,0xc808300e72030081,0xee4021603d480002,0x59b9008200f52010,0x101ee2000203dc40,0x839fc800e809f9],p [0x101017e2000,0x202fc4001c21f500,0x443f2002d015f2,0x1102be40004057,0xc808180a72010481,0x5e4021602b48040a,0x2c790000458f2010,0x4015a4020202bc40,0x405788701442ea],p [0xb00ba4000,0x10d748000602f900,0x3c05f20007809e4,0x9017c8003c02b,0x90002005d2000e00,0xb64001a017480002,0x2f8800440bf9000,0x1017f2060102bc80,0x40c05b90000459f2],p [0x91da000006bb4,0x10bbc8000239f,0x900004257200008e,0xbe4000156f480002,0x7be90003004f2000,0x7807e4000f00bc80,0xc02b9000780372]]
def p9u3d4 := pageBank E 8 78 38 #[p [0xa087,0x440000005f100000,0x3efc40182821d101,0x409087440007015d,0x10000a3ef4400068,0x21d10000a0174400,0xc05f10000f017c,0x40003c04f1000090,0x17c4000780571000,0x8017440006805d1],p [0x60a02b,0x640002843d90000a,0x2b64050240ad900,0x20a02b440517c0ad,0x10140510b6405060,0xad10060b0178400,0x9c05f14120b03d8,0x70082c0f6104e010,0x3dc4008e80f71006,0xa05f240009c15d9],p [0x2071cd,0xc4060080e7101e01,0x3dc4078040e7102,0xc0203d4400008b37,0x100001095c401808,0xf7101e0203dc407,0x8080e710100203d4,0x40d0080f51000120,0x15c40002873d9000,0xa1d764000295fd1],p [0x1a02b,0x64030080a7103c01,0x29c40b0080ad100,0x405163c40000858f,0x10021a02b4400004,0x2ef10120202bc40f,0x80a710100202b4,0x40d0080ad1000170,0x13c40881442e9004,0x510bc4048080f71],p [0x2,0x1cfc40780858f100,0x3a017c40003004f,0x100006015c400058,0x5d10021202dc403,0x80b7100002167c,0x4018080af101e020,0x2bc40004443e9000,0x210fc4001200ad9]]
def p10u2d0 := pageBank E 12 1 9 #[0x1fa]
def p10u2d1 := pageBank E 11 32 16 #[p [0x37fad9fa11fa11da,0x55fac5fa1dfa51fa,0x3fa03f2c3fa93fa,0xbdfad1fabbfa2bfa],p [0x1bfa41fa47fae5fa,0xcdfa57fa53fa07fa,0x9dfaaffa6dfa7bfa,0xc9fa71fa13fadbfa]]
def p10u2d2 := pageBank E 10 153 26 #[p [0x12f7c80,0x185fa005d7e800d3,0xfa01347c800dffa0,0x12efc80183fa0d0a,0xfe8802bfa230afe8,0xc2bea150dfc8016,0x7fa00137e8042bf2],p [0x10b749a,0x403f20117fc89803,0xf201047c80411d22,0xa00fc804c5f20e00,0xfc80405f100017c4,0x18ffa0130fc8019,0xbfa0e24fa80493f2],p [0x111fc9c,0x803f201337c8ac03,0xf20114fc80c03f20,0x1037c8040d729100,0xfc8046df23d00fc8,0x4c9f23800fc8041,0x3f26d00fc8042df2],p [0x35e80,0x413fa010dfc9b003,0xf2010b768002dda0,0x1047680451f20114,0x6e80405f900017e4,0x3403f22000fc8041,0x9f201063ca5c03f2],p [0xe047683,0x823f90008fe42051,0xda0d00fe88003fa0,0x1067e80418fa0006,0x3e80447fa2b00fe8,0x453fa0300fe8049,0xdf25700fc8040d7a],p [0xe183e80,0x60fa0e11fe8ac1d,0xfa0e14fe80c1dea0,0xe1bfe8386f7a001b,0xde8386dfa3d077e8,0xe01dfa0e04fe8383,0x7fa0e23f68008fda],p [0x23047691,0x10da0304768209d,0xda5704768f411da4,0x2045682013da4004,0x72a2411d203157e8,0xa813fa005a7c8341,0xdfa20077e83861fa],p [0xd04de80,0xe1fa3604de8e013,0x7a5304fe800a7fa0,0x5e7e834377a030d,0xfe80087fa00127e8,0x177fa00223e8008,0x57a00207a80113f2],p [0x64fe80,0x16bf203175e8005d,0xfa00175e8017dfa0,0x306be8018bfa0029,0x7a800d57a005efe8,0x187f2002abe800c,0xbda00237e80197fa],p [0x33f90031,0xfe8003bfa000efa8,0x189f20033f6800d,0xd7a00667e8017ffa]]
def p10u2d3 := pageBank E 9 269 34 #[p [0x49017c,0x4017805f10068017,0xc401bc03f2005d01,0x7c4000003f200005,0x5fe4005433f9060d,0xaba868543772061,0x50df88010c2bf200,0x240afc8000067f90,0x6010af88005405f1],p [0x2527c,0x4007805f1001e015,0xc4002005f1000801,0x74400a805f100620,0x17c4003805f1001c,0x17c4000947f1001,0xa017c4006805d100,0x2517c4014005f10,0x61017c4012423e9],p [0x20017c,0x4008c05f10072017,0xc4019805f1002b01,0x7c400a405f100030,0x17c400094bf1000f,0x17c4003c04f1003,0x6017c400f405f100,0x64017c400e005f10,0x9017c401b405f1],p [0x6017c,0x4081805710006015,0xc4024405f1020901,0x7c4f004057102160,0x1744005805f10016,0x174401a405f1002,0xf017c4009805f102,0x801744087005b10,0x21a01744003405f1],p [0x3700dc,0x800048fd2000108f,0xc4680405f1400101,0x7c4083005f1000c0,0x17c4083004f1000c,0x13c4025c05f1022,0x3017c5580405f102,0x29017c4180405f11,0xe01017c4780404f1],p [0x142f4,0x800985fe2000119f,0xc4011002f2004200,0xdc8000481e2020c0,0x434a200410d20601,0x4748081811527a0,0x10464a1004115202,0x804f48090011c20,0x3000bc8183803e2],p [0x700104dc,0x808302cd206010b7,0x4808182d52021604,0xf48000411d2008e0,0xbc8023403721a01,0x17fc900045ff2003,0xe00fc800048bf200,0x8c00bc8189803e20,0x8b00dc800980d72],p [0x5601035c,0x8081853720601035,0xc808188b72020609,0x5c40004257100900,0xbc800050dd20055,0xbc80004cbd2000,0x1237c86804137202,0xc04bc801c003f20,0x20604dc808d81372],p [0x62e00dc,0x800b803f2002e00d,0xc8000477f2060d00,0xbc8180418f21a010,0x35c900040d72004c,0xfc818040df2000,0x1097c408300d7202,0xc031c8081883729,0x801035c808184772],p [0x1457c,0x80004c7f2001400f,0xc8005003e200010b,0xfc4a00418f228010,0x638808302ef10001,0xbbc4023c0372000,0x143f48007403f200,0x1d00f880004cfd20,0x6e00dc8000195f2],p [0x29017e,0x4000c05f9004e017,0xc4015c05f1000f01,0x7e4003c04f900090,0x17e4006c05f1006c,0x17c400780579000,0x80176400a005f100,0x1017c4006805d90,0x4f017c4000433f1],p [0x6a00dc,0x8000425790001035,0xc8000025791a010d,0xdc8180437f200430,0xfc800042dd2000c,0x17e4003004f9000,0x6015e4005805d900,0xd017e4008005f90,0x23017e400ac05f9],p [0x6b08fe,0x401ac2379000808f,0x64012023d9005108,0xfa4000433f900140,0xfa800042ff92801,0x63a808302ef9000,0x10bbe4000418f200,0xbbe4007403ea0,0x60d00be80004a5e2],p [0x3708fe,0x400dc2379004708f,0x64003423f9002008,0xfe4008c23f9002b0,0x8fe400a423f90003,0x8fa4015823f9005,0x608be400d823f900,0x3d08fe400e023f90,0x908fe4006c23f9],p [0xe1a7e,0x470c068f9000e1a3,0xe4000068f9060d07,0x3a800387ff91c371,0xfde400387f790000,0x1fde400388dea1a0,0xe0dde8010c1dfa00,0x3004368183811ca0,0x3008fe400c022f9],p [0x3ade,0x4000153f100002c3,0xe40024337900092d,0xfe40034a77a00002,0xdfe4006c3379060d,0xd9e80034497a000,0x3127e800006bf900,0x1d047280020a5ca0,0x5504368003833f9],p [0x4bf9001d25,0x5a800744be900001,0x2fa4000151f10000,0x647a8000141f9000,0x318de4000063f900,0x2e18de4000063790,0x30cbe400014ff9]]
def p10u2d4 := pageBank E 8 295 41 #[p [0x1,0x2402f8800092013c,0x40006700ae20002d,0x805d10034a002f88,0x4050017c4000388,0xbe20001bc05f100,0x2f88006150c,0xba40150d866e2306,0x854366200344815b,0x90006240af880000,0xa8d7e200185405e1],p [0x5a02e880000016f4,0x400018009e200183,0x805e100006e02b88,0x4701744000420,0xba200034804f100,0x19e02b880061a01,0x74400f0d00ba2007,0x86804d100681202e,0x8803c1a015440000,0x400ba200007035d1],p [0x3c,0x3c02b8801e1e011c,0x401e4080ae200011,0x4f100008402b88,0x4001784000000,0xb7e202202004d100,0xc1002e8801e0801,0x74400f04009a2021,0x20055100201202e,0x8803c08015440400,0x400b820000b411d1],p [0x1c4,0x1e0278800055013c,0x40003280ba200011,0x805f100341202b88,0x70017c400f048,0x9e201b024057100,0xe01202b88000b101,0x7c40004980be2000,0x24c04f100016e02e,0x8800081017c401e0,0x480ae20018780571],p [0x5c02b880060d013c,0x40006800ae20002e,0x5d10000a802f88,0x82017c400f068,0x9e201003c04f100,0xac1e0278801e2901,0x3c400307809e2007,0x95004f103501e027,0x8801e23013c40d30,0x7809e2007a0804f1],p [0x30,0x340268801e010d74,0x400f00869a200306,0x8055100002c02e88,0x21c0d644000258,0xbe200018c05f100,0x3a02f880001d01,0x7840006000be2000,0x19c05d10000dc02b,0x88000b2017c40031,0x700ae20000b805f1],p [0x3402e880008e013c,0x40004680ae20068b,0xc05f100805e02f88,0x3e017c4000228,0xbe200023004f100,0xc4c02f080008b01,0x5c40004280ba2006,0x2004d100181002a,0x880000116f4400c0,0xe009620030700531],p [0x3c02b8800090013c,0x40004300ba200602,0x404f100181202b88,0x3c0c011c400f0f0,0x6e2007878027100,0xc02b880181601,0x3440060b00aa2001,0x85805d1003c2c02e,0x8801e16013440160,0x480ba200f0580551],p [0x180278801a06015c,0x40200300ae200013,0x5f1000c0c02f88,0x1806015c400c030,0x8e2003104057101,0x300c02b8800c2301,0x5c402b0300ae2003,0xa40571000c0c02b,0x8801e06015c400f0,0x3008e20031140571],p [0x1,0x1402f88028010178,0x40000a00be200005,0x5e100001e02f8d,0x20c01384014060,0x9e200a03004e100,0x1e027880008f01,0x5c40004380ba200e,0x80405e100007602f,0x88c1a01013c40030,0x6009e200783004f1],p [0xf8,0x1a01790000014f3c,0x4000130efc400000,0x53f71000c4c06b10,0x26095c40001f0,0x9bc400180467e100,0xc33b880002f19,0xf840010405da2000,0x8202551000002347,0x88000011fdc40030,0x847c200012c03f1],p [0xac,0x212b8800229095c,0x40030084ae200084,0x9557102500212b88,0x122cdc4001091,0xe2e200000532f100,0x258788002090c,0xdc40010485de2000,0x824257100042c176,0x8800216095440000,0xa71e20008bc33f1],p [0xc,0x212f88028010358,0x80010305ee340083,0xc6208300c17388,0x2060b9c4001031,0xe6e200e8040d6218,0x40c413900024109,0x5c404c0084ae2300,0x818257100048a12b,0x880020c095c40010,0x6048e200088c2571],p [0x74,0x9401b1003a0112f8,0x400000897c200000,0x13bf1000c0231b88,0x118fc402e008,0xc6e2000004637100,0x25cf8801a011d,0xbc800300865e2001,0x8042ef100040c19b,0x88c1a01031c800d0,0x84ae20100042571],p [0x222f880283c00d8,0x80140088bc200000,0x445e10004182278d,0x78010618a801060,0x89c200083044e100,0x500217788028010b,0xb840010b8b1e2000,0x5c58f100042e4d7,0x880021726b840000,0xa6ee20000044bf1],p [0x212b880021b0cdc,0x40000a00bd200a03,0x4e900003a02f48,0x60d013e4000290,0xbc20001a8057100,0x343602b880061b01,0x7c40002180be2000,0x5bd900001e1ae,0xc80000f0d3640000,0x9d3e20000054df1],p [0x8611fc80007f08fc,0x406b3f846e200182,0x23c900000083ec8,0x56247640002b1,0x21b200000445e900,0x41822748028010b,0xba40000b8b1f2000,0x85c9ae9000002177,0x880000112fa40030,0x865f2000004eb71],p [0xc,0x36193c8000240cde,0x400306890f400003,0x46b7900000635fc8,0x812f24000041,0x61b20000d130f900,0x3868217480060e0c,0xba40001fa6af2007,0x6c3379000010346,0xc80060d08ba40002,0x3047d200686c2379],p [0x1d3b,0xda400025096d2000,0x9c4ae9000000a1f,0x4800000193e40002,0x9866f2000034b779]]
def p10u2d5 := pageBank E 7 71 42 #[p [0x3a4a01,0x58400192c04f1000,0x654013c400787404,0xe100e254013c4000,0x3c5ad100009616f,0x440002585ad10000,0x316f4400012ca1f,0x1000015193a430a8,0x6c32610048150cdc,0x43068902a62001a1,0x51adc40018546be1],p [0x62609,0x5840000ec67e1000,0x60619d840000f867,0xe100283c0158541e,0x300461001a3b013,0xc400192c02f1001e,0x1401384306818047,0x1002806015854060,0x180461003a060158,0x43031040471007c0,0xd013c40000185b51],p [0x5002060b,0x98400305c5871040,0xc17269840008184b,0x610c02063c9c4300,0x9042471002801095,0x854008302461003a,0x109584000ae4255,0x10002b0095c434a0,0x424710c02123c58,0x40688042471007c0,0x10cbc4000098b9e1],p [0x4e0111,0x385400830ec61f00,0x20c1118406300444,0xe15078010b98400e,0x804ef6100940112d,0x840138044ae1001a,0x12e3c40008ec32f,0x1000001193c40018,0x4e8f10c02060c9c,0x4306804247100020,0x6115841060184461],p [0x6c647,0x90006240c9e40018,0x346a7900000e193a,0x400000d07c900280,0x13b58401e0044561]]
def p10u2d6 := pageBank E 6 4 38 #[p [0x241,0x91e40a86c6461c48,0x150c987068546a61]]
def p10u2d7 := pageBank E 5 1 33 #[0x120546461]
namespace Cp8u4d4
def R := chunk B p8u4d4 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x884308168110b4,0x110102400000110,0x84002d8620008520,0x1280800000440924,0x34000242404480,0x13102400313,0x129011244800,0x442184002d880,0x1688808102000001,0x6c42d00057440016,0xa404081d40000012,0x201b0092a04c,0x5400000096a0000,0x4186002270086145] := by decide +kernel
theorem a1 : R 8 4 (p [0xc001b,0x100006012000880,0x2522410400000158,0x800a804ab0000440,0x2b024a8000004409,0x2400340002424044,0x80000001a0800006,0x8204221080d8d08d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d4
namespace Cp8u4d3
def R := chunk B p8u4d3 p8u4d4 12 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem a0 : Q 0 [0x44600000,0x7221060e728f1c8c,0x391c8e727f041711,0x168e7903ea002,0xd1c82073c81716a3,0x4105820b4924a489,0x248151240a285910,0x24a05c9705caf059,0xa79647ccc6ba203c,0x14258000008,0x240009409005169d,0x1d2b7d50df28e724,0x38ec2692cb24949,0x1159659248151159,0x23a8691594b0171d,0x26469451159101ec,0xc8eac08ec900e894,0x924a48924a288151,0x150194a881673c17,0x65c179b01a5f35d1,0x7a714924a4892481,0x51252522c8a02882,0xed382d9382cd3cb4,0x7e67e34407800000,0x2800002009008048,0x46a1488fa447d38b,0xadba68b9af1002a0,0x1022d000080540,0xa285420507536e88,0xfd00ee84dd41ca5b] := by decide +kernel
theorem a1 : Q 8 [0x249252449251,0x449532416246020b,0x45e0b6ce0b75fed1,0xf97c68b6c0000012,0x20180095a404,0x3435171a22325564,0xe6c878d388000004,0x430020180100091a,0x89ed92e324fb9273,0xf911f4e200000110,0x5401105401100940,0xef6e111f29fe1b2f,0x88fa71000000400,0x406004c480952,0x6a44fba29fd15592,0x97ed6dbb88000002,0x4000040360125409,0x80a9105e881f44d3,0xa3ab94df8ec26000,0x96a0000418600,0x22700861454413a2,0x5c928e4c0e56dfa,0x13186000002a0906,0x570ac2a30e44209,0x54fb820b0a800054,0x12a82f500168e418,0x155413855054820b] := by decide +kernel
theorem a2 : Q 16 [0x108000,0x22168025a05a008,0x80492258b7e45bf2,0xd3f93ffc88dd2da4,0xa94940625aa4a289,0x528516524c51526a,0x189701b4f1d8e70,0x1bf79426e96c0000,0x120000101b00aa4,0x30810a8897441fa2,0xdb47c7c9bf942600,0x90000100c004,0xad2021a1a8897441,0xb9233c91fe43c691,0x1e111800001c8841,0x839ca3c7230e7969,0xe3918105c440005a,0x39e41fa800b7906e,0x39040e45aa020b04,0x1692494912494512,0x4502a0b0940a0589,0x70596f05baff647c,0xa35d16d800000240,0x400004a04a115,0x2c1e958eaacfd556,0x4e28b6d254a4a031,0x2d52514428b2950d,0x94a88066bc067fc7,0x6c3c06fde541ba5b] := by decide +kernel
theorem a3 : Q 24 [0xc000b4180000802,0xd04020a4ec7f2a1f,0x96cfcb27e4460bf1,0xc90170104180c84b,0x80c06030514105c0,0x416a830d80820b49,0xb47498779986f95f,0xb80c260341c92020,0x8301921b0180c345,0x6030134166ab012,0x494984749a8795d7,0xa8cd382c6b82fc60,0xa0000008001,0x22520b0013502693,0x9f4877548b90c7f9,0x3882c7f8c3000002,0x10a9a08c39168561,0x68e21b4238c680c4,0x20002d1c9a080218,0x4e7885010886141e,0x684e9a9300000048,0x800022415415,0x755bbabdf559eaaa,0xd5cdd297c0000012,0xd40000830c0044e0,0x10c28a8897445b92,0x39c961f2807f4b63,0x22180130180,0x100090a8916e4897,0x244b926bf94dba5b] := by decide +kernel
theorem a4 : Q 32 [0x22000b402,0x5200082280d3bb25,0x7b92b1f911929fe9,0x55a4a94940625aa4,0xa289528516524c51,0x526a01e8c06231d9,0x470186f9473ba131,0x86000002a0906057,0xac2a30e44209574,0x6082c2a0001504aa,0x13d4005a39060555,0x71855054820b0000,0x50960000020900,0x1222248028a81348,0x57a543aa1be561e4,0x8071da0c00000120,0x201b0092a04c2,0xa884f444688d747,0xc72b6c7603c12000,0x6000900920004,0x804002c042b11d50,0xaeab47e4d7929b01,0xa0c0000001800048,0x200001802a80221b,0x1f0847e517c369d5,0x9e0bf1884000000,0xc005a01b4002d00c,0x100835c47e543f,0x21df93ffc88c0683] := by decide +kernel
theorem a5 : Q 40 [0x220492001a000121,0x202241527ea97f55,0x17f225d505e884c0,0x220480062600,0x252022495edabb,0xb54e7f225c971a38,0x884000000c168004,0x248368000b540010,0x826bd1f2b7f90ef,0xcb4fe44603098000,0x442184002d8801,0x688808200593fe4b,0x7f223e41ff207d10,0x98000004421000b6,0x18800214808203af,0x6f911da1ded06f0d,0xad1c400000018005,0x4280000c0a841030,0x97f8423f225e192e,0xa84f058d70000008,0x8001501548002249,0x287770ab7e583aae,0x354fbd2ab0000000,0x6002d00c000040b4,0x20105265ff950fc,0x96fe657f223058d7] := by decide +kernel
theorem a6 : Q 48 [0x13102400313000,0x129011244aa17d5,0xd1aa15f912e4a6d1,0xe0000016c42d00,0x57440016a404081,0xd41617f95bfca87e,0x45bf22344038c001,0x84c0600010000240,0x4408382fed1e88f8,0x5b929b2588d24929,0x2249205449028a04,0x58812502cbf82cb7,0x82e072b6e6669d10,0x9a49252449240a89,0x29290458a02882d1,0x782c460b81cbe399,0xead1098000002400,0x400004a0481153,0xbba446a917d46793,0x8a32300000050000,0x401201009081429,0x71d36ba71764748f,0xf3588f0480000018,0x900025504900004,0xa800b102ae8d5d1a,0xad1f912e4a6c0613] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 56 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x280000200900804,0x840a14837d20cf48,0x3bba0bf480f9ac03,0xc924926d85524168,0x92cb26de55241bc1,0x64ab6aa4d28da492,0xd1a55e9f6c11d49f,0xa665f0b567e99eca,0x78a30db0db0db082,0xd1b6c7cdbcf30833,0x82d1b6db6dd51b6d,0x5dba9aee7db03f5,0x4785a43c2c79e162,0x329e292cb2494911,0x5965924815115923,0xa8691594b0171d24,0x17d28a22b220aecc,0x8eac08ec904f4482,0xc11c1607e0bd58cc,0xc7e2613db6d89251,0xdb6cae476c4e4510,0x37b4945199817ab8,0xb527c5aa3c6d47e1,0x6a6e76eab027c514,0x51469a4160b05a28,0xa2ea29344168d328,0x2c1603e0b0174486,0x305a20ba481ccbc,0x81d21f56a3ed356f,0x37f3194f1db6d895,0x51a76da1ceec2bc4,0xaa01e8d24e4710e1,0x29ab394c79cc7d4d,0xca6ade51f8b4f1db,0x6d89551a76da1c03,0xd85789951f401c9c,0x8e0190ca67b2988c,0x26ab2998da78bef1] := by decide +kernel
theorem a1 : Q 8 [0x490984c,0x80820c04171184c2,0x6436030105c46132,0x50610407330f7041,0x6930ef849ac83010,0x1c44186a4d50e794,0x820b04160bc5a4c3,0x7d263ae33477387d,0x582c26492492aaaa,0x93492493092a9349,0x30daa93482d525d0,0xd701a4d58de4d05f,0x268af0b42f28f51f,0x8daae0663002a000,0x1022d000080540a2,0x85423507431dd0bf,0xf433dd0b77421e50,0x7db6dad84168e45,0xed831f98417b626d,0x45126d471ae921fe,0xd8fba3390f9439f7,0xab3c2cf653c5186d,0x86d86d84168db63e,0x6de42ff984168db6,0xdb6ea8db682edd75,0xb9f6c27d09e1672f,0xb1e78588ca78a4b,0x2c92524456596492,0x8a22b24750d22b27,0x7d0b780b84a51445,0x6442be331d2429d6,0x654482c7dc1613e,0xb4777998f8cc27b,0x6db124a3b6d89c8e,0xd89c8a212e4da884,0x7a32ab8b467c5a13,0xc6d0bccfd4de16ab,0x6de28a28a34d20b0,0x582d145175101a20,0xb469f421c160b058,0x3fa2032182d105d2,0x40e50e40e72e8ee8,0x5e3feaded33194f1] := by decide +kernel
theorem a2 : Q 16 [0x90000100,0x1281204548a7d2,0x27ea86bea11e483b,0xa20bfb6db138168e,0xdb12a8aba28ec4f2,0xb46114f85dced2c,0xbdda2d05ccfd19d1,0x6a4e25e7bc5aaf6d,0xb6e702d1db627914,0x7451d89e4178913f,0xe4178174903eeccf,0xd15ccfd09ccfd51c,0x4623c5aad2596492,0x9222b2cb24902a22,0xb24750d22b2962b1,0xd1d89ba514456444,0x7c1663ab0203241d,0xd120b12f0588c170,0x319b6e2604e92a52,0x501896a928a21459,0x4a80ca5440311701,0x8838ec49c061ef28,0x43ba00e924949124,0x902a24a4a4116280,0xa20b10f0587f82c3,0xbe507f9980ba223e,0xaab6c30ab0aa9305,0xdbcc2a88bc221eaa,0x4d586db553582e18,0x5d85270d8d6dc37d,0x5e1650f6332fe99,0xec81cc60b86d86d8,0x6d85260bb79b7910,0x7e43fe14982edb6d,0xb5276db6a4ed49da,0x41eb6e3ae8af0b39,0x785a43c2c4640e63] := by decide +kernel
theorem a3 : Q 24 [0x1080000,0x22168025a05a0088,0x4a0258d7f236fc8,0xb7f220fc85fba00f,0x8fbf6db0d7c2a8ef,0x6db12aa3eedce1df,0xb0e4724d2653fbb3,0x3f5b733fed99ff6f,0xa67bb988d254a4a0,0x312d525144a9428b,0x292628a93500c61c,0x62de3b02f0187bc,0xa16ee80380000024,0x403601254098,0x415117f4459d11a7,0x4467e50af1d82b80,0x240000403001,0x2b4808686a22ee88,0xaf9232e487390c29,0xe918f186000002a0,0x9060570ac2a30e44,0x2095461c10585400,0x2a09545fd4005a3,0x90605551770aa0a9,0x417094fc21bf5b1,0xf78411c1613088c0,0xe4420c1ce3ef,0x1c8c391873c8b782,0xb888000b473c8b3,0xa800b4720816f22b,0xe3904020b0416932,0x9fad8ebd6c27eb60,0x7e0b09a492524492,0x40a892051408b102,0x4a058ab82c51c161,0xdf284bccc0dd111f] := by decide +kernel
theorem a4 : R 32 2 (p [0x4b5000,0x20c30011380430a,0x2a237e88db9205e4,0x893ca19fe8038c00,0x886004c060040,0x242a246bc91bf24,0x61c9117e431dd007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 34 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : Q 0 [0x2a0001022d0,0x80540a2854205,0x7483ba3ffd21ee8,0xef744fca1bc92492,0x6d8552416892cb26,0xde55248382c956d5,0x49a5156d25a34abd,0x31ee35c5bf4c47c2,0xc33f4c1b94c03a30,0xdb0db0db082d1b6c,0x7cdbcdbc8ff05a36,0xdb6dbaa36da0bb41,0x76dcc7b8cf15f0b1,0xf0b0bf0b05e5300,0xe92cb24949115965,0x924815115923a869,0x1594b158e8ec77a5,0x14456447382cc756,0x40648df4482c6b8,0x2c6782c3f8cc2bc4,0xc13edb6c4928edb6,0x5723b6272288c756,0xd451a45fd38b16f8,0xb15f1b0ef0b09ec1,0xc0f8a700e8a28a34,0xd20b0582d1451751,0x49a20b46994163b1,0x3e0b12e8a4c860b4,0x417495711e55c438,0x7f0eed308eb3c0b9,0x4c03edb6c4aa8d3b,0x6d0e77615e2790de,0x8d24e473a4329867,0x2985f0ae13ca611c,0xef80f69807db6d89,0x551a76da1c03d857,0x89951a41f9391c43,0x74a60dca60bc1381,0xf298176980f7d807] := by decide +kernel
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
theorem a0 : R 0 1 (p [0x6db6c4a,0xa8d3b6d0e01ec2bc,0x4ca8fa0fc9c8e019,0xca60dca60bc1381,0xf298176980f7d807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d4
def R := chunk B p9u3d4 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x96a00,0x4186c025750051,0x4021800080006802,0x6a0100284924a1,0xaa240235249214d4,0x928a2d56aa0a89d1,0x45a8a290c0100000,0x10004400000096a,0xc0044e010c2,0x8a00006012d40c06,0x20c0227004a2754,0x58a280000025a800,0x106180095d40145] := by decide +kernel
theorem a1 : Q 8 [0x90,0x100d804950260,0x2a0000004b500002,0xc30011380430a28,0x25a80001061,0x8009120218514021,0x8000800000040340,0x801100000,0x2040000405b9162,0x80492a904d000000,0x96a00004186c024,0xa8028a0000009000,0x100c0049502602a] := by decide +kernel
theorem a2 : Q 16 [0x8,0x6000008000680200,0x6800018010d00006,0x802006a092412090,0x1201000000011d0,0x34000000016802,0x2000028000814904,0x8140140020430000,0x2492481091a0000,0x6a0088000000100d] := by decide +kernel
theorem a3 : Q 24 [0x42d48040289246,0xa42a49208241246a,0x920b0b200000044,0x924003400024240,0x4480002000000022,0x180000110da8604c,0x6c0400242a00000,0x881248006800480,0x8925049058848909,0x6b28200000011024,0x9168189800480892] := by decide +kernel
theorem a4 : Q 32 [0x24000000060000,0x400000305a000ae0,0x60005aa01682103a,0x8005a0016c400574,0x5a02d16da534b01,0x2075000000b6216,0x8005b6c402404081,0xd524920645aad524,0xc569294916aca8a,0xd410482c92350490,0x1405120900924904,0x8212000000240000,0x403601254098962a] := by decide +kernel
theorem a5 : Q 40 [0x8214,0x24920920800a2b40,0xd46b6c42d000b,0x6d88002d4808103a,0x8000004406a00000,0x880006b08000110b,0x4016cb40b4011009,0x400000016c42d000,0x574400b6d4808103,0xa8000005b10b4002,0xdb62000b52020075,0x444200000885a00b,0x65a88b4011009320,0x111000400002] := by decide +kernel
theorem a6 : Q 48 [0x4000000044,0x88120018980,0x9480892240240,0x2400098801898005,0x4626869602248900,0x262048006260,0x120224890000108,0x904801058901040,0x958440c04590140c,0xdac82094228243,0x64422425aca09321,0x290512010004001] := by decide +kernel
theorem a7 : Q 56 [0x220,0x48000d0000909011,0x2000000c48301200,0x1890400012a016b3,0x10288d8000088600,0x4c0600400242a000,0x2620480062600,0x625202248904180,0xa06404400a8932cc,0x6520412800000012,0xc04800624100004,0xa805acb209248c00,0x886c04c060040,0x242a180000110c0,0x989180100090b0a] := by decide +kernel
theorem a8 : Q 64 [0x4100920624a209,0x410924804045112,0x8a25148851549240,0x2022811090449288,0xa28010b520104a2,0x490290a908900995,0x148a251488515493,0x59208a486a4a0985,0x12410a124120520,0x9058582800000440,0x90001a0000480890] := by decide +kernel
theorem a9 : R 72 6 (p [0x410a12416481482,0x405010b2402322c8,0xa251488514593500,0x4000000010002120,0x4180000855b,0xa8c0044e010c28a9,0x2494362d524a1a95,0xcb550d44e8a2d451,0x48600000096a0000,0x41860022700b6145]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 78 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x922564914a488ac,0xb225245205445659,0x4b0171d264695325,0x2b220fecc8eac08e,0xc900f44a492cb250,0xd94a2525964a294a,0x253a9953d241dd3b,0xa46a98033658a52a,0x17415c5954200030,0xc30c02400c30c301,0xd86c2b1804a110,0x8d30ec1bc6048c91,0x1994924522925244,0x5648a45248151159,0x228d0d52a580b8e8,0xed5fd20514cc92ac,0x8ec903f44edb6c4,0x833a3aedb02fe1de,0xc2b15932a3e82bcb,0x87609fa5f6492404,0x50499a828ca476eb,0x92406023b98101cc,0x3b15c1dc0590499e,0x932394920c049981,0x4661d823b32cf592,0x1b32800904800024,0x6507609048000246,0x412092543c12151,0x2c74772300123120,0x7e81225199676db6,0x240dd102f027db60,0x1fc3bc02f803f132,0xfb8c8c9c8e007965] := by decide +kernel
theorem a1 : Q 8 [0x4,0x924808a093350519,0xac9203011dcc08ee,0x68030182c824cf41,0x467acc04773023b9,0x811db32b32cf6492,0x40450499a828ca47,0x6eb92406023b9810,0x1cc3b15c1dc05904,0x9567b29241809330,0x28cc3be5823b6656,0x486cca0924a49249,0x4911592492054456,0x48e4948ead928964,0x41fd99115a228900,0x48ca0000009,0x1810090002555292,0x40048c8084666024,0x8ec1dc0000009500,0x2500402420503,0x4b8e9b5d38bb23a4,0xc3cd653e0000004a,0x8000012802102814,0x6971d36ba7176474,0xe26b29f4a54160b2,0x40a51d0b20124004,0x10c82495f0d10a08,0x19c5529028037080,0x4900b04920a14320,0x90c90ee404a48205,0xf4018a3a160400f8] := by decide +kernel
theorem a2 : Q 16 [0xa8,0x408b40002028a,0x1508d46ba9b74b1f,0xd6dba5eeea8fca13,0x2a00015408b400,0x480aa028a8d46d2e,0xa6dd2c7f5b6eb8bb,0xa5b9426000000900,0x80c0055201014,0x545368c3fa25be8a,0xf9937942600000c,0x30090000c30100c0,0x6c04292b86180406,0x87a634d2b2ca753a,0x9d49250d8ea557ab,0x95aa75729d9ca753,0xa8361b8eae53aa0b,0x1d50c51d50c7516c,0x14000010048,0x40242050a5c74da,0xe9c5d91d261e6b29,0xf002a0001022d000,0x80540a285420507,0x536e88fd0777426e,0xa0e52d8015000081,0x108000402a48540a,0x28541a1075c6edaf,0xd91bad6ee98790f1] := by decide +kernel
theorem a3 : Q 24 [0x12492020,0x836c74125c84b920,0x2084b83cc74125c9,0x180db2d066a6b20,0x82ed06d969a6b36d,0x4d8a54112164929,0x24f52d0092202280,0x980d14bfc1434502,0x3c53424d4863f124,0x910b248a4818a0ec,0x2c82c12482540410,0xc824e7e0d14bfd04,0x10e2a9483424c249,0x24b208f82c45043a,0x4926dac1b525593a,0xeaca58ccb1152a95,0x6665525599e59959,0x1db32a4924918fc1,0x6229595d6924906d,0x47569456a54b6519,0x952b92d1445694c1,0xd9656cc80d994420,0x402a0d040011,0xa930a846a0e963ba,0xdbd4a9dd2f77506a,0x30980280010a804d,0x341050209a082696,0xcd4d9a58e2b6cd2f,0x73506696c4200000,0x408b41a430400132,0x2d08d41769bf5b7e,0x963fa5efea0d4613] := by decide +kernel
theorem a4 : Q 32 [0x300,0xbf0480b742ca0001,0xb630946644a25030,0x94122564d768c302,0x4642566566566566,0x5000000480000806,0x24a8080a2a29b4,0x446884d141ca5b1d,0xac7a492b53a94935,0x4b54ad5ea415e0c8,0x4b4ad56a52456ad5,0x5b11455b6c662075,0xb548a22944a3a843,0x2081b02448a41b92,0x4452561b244a28cc,0x828a2a361a29a1b0,0xc8a054c857a1cc1c,0xa15d14361b0d86c5,0x64546c1451528851,0x458e8aa5163a2c2d,0x844422d108b44221,0xb418416531080000,0x2110830062100053,0x80a8300014021042,0x4722110db631088,0x6d1688602d3a3500,0x4221108109684200,0x2970027e20004808,0x60805a00006a029c,0x12c04fb228e40e47,0x2391cb3c81c81c8e,0x472396591c8e4723,0x94cb24b1caf59097] := by decide +kernel
theorem a5 : Q 40 [0x24434902a249204,0xd4a78e78e2bbc81c,0xf18bab4134924a25,0x1912887f15de40e,0x78e78cdd5a09a4a9,0x4940625aa4a28851,0x6030d01c4f80c463,0xb8180e072b6fba13,0x4924a53224920755,0x12525228b102e2fc,0x162305c0e588f99b,0xc7a2130000002400,0xd116293fd14ba6d,0xa73f4631559c1043,0x280000502682082,0x9a0826aecd5d9a1,0x4e285f9a5fe6a0cd,0x980280010a80502,0x69a08208209a0c34,0xb66a6cd09f142dcd,0x2ff3506696c00000,0x80000000093682bd,0x36d17ba4182d8a5b] := by decide +kernel
theorem a6 : Q 48 [0x2492524,0x49240a89292988a0,0x458a020b43f05af7,0x82d71e5f1ccf5689,0x83a49252449240a8,0x9292988a0458a028,0x82e33c168fe0b81c,0xae0f33d5a3cb4ea4,0x928a234194a4a1a9,0x38a03295100ca1c0,0x70325a0c064fea34,0x1ba130510d0a9288,0x1341809a0c04d419,0xa833503c5819a4fe,0x6a0cd09a75249406,0x234135cd525018a0,0x3355120cefc77031,0xda0c764fea341fa1,0x3922912062914881,0x3bf0503c181824fe,0x2a0c141c2da4a949,0x40625aa4a2885160,0x32950d01c5780d1f,0xc77030193fcadcee,0xf2d249294c892481,0xd5449494c450a2c5,0x1140b8c70594382c,0x9fe56ef99bc7a213] := by decide +kernel
theorem a7 : Q 56 [0x1221a481512492,0x36085cf0b9e1bfc8,0x1c76f14edd04d249,0x2492064421c7c37f,0x9038db86fe69dba0,0x9a49252449240a89,0x20458812502ce3c1,0x66fe0b81cadb999d,0xba21300000050000,0x4000860116938f,0xa4dfd581cadb2426,0x3b57f00000048000,0x800009022a501e9,0x48f551bf56d938a3,0x234924a489248151,0x2525208b1405105a,0x1f82c460b81cbe39,0x9ead109800024120,0x246507600241200,0x2460412090480091,0xa52485412a904824,0x6659488240000011,0x280000968180092a,0x2440a2a29b44468,0x84d16ef94b63b06f] := by decide +kernel
theorem a8 : Q 64 [0x6000005b00c00030,0xa80347000000e70,0x1500906006b0a,0xc150150000a8241,0x830e442095746082,0xc2a04201209543bd,0x4440168e4181555c,0x6154152082c12012,0x9000048c0c04800,0x12ab8c1240249d18,0x24723904d6090012,0x3121bea0e472cc48,0x824b001209048240,0x220492092596090,0xd00b4720955960,0x954a442a390a8255,0x291022402a150000,0x2a09060555158e4,0x722104aa71e0a4c2,0xa00542800e4720c0,0xaaa18e154152082c,0x92492439ed54905a,0x24b2d97cf2a921be,0xb279e550d726945,0x5e433d1a55901901,0xc0583010533e32,0x1b4e704105c40a20,0x154180867c401e43,0x609a6b9033258802,0x824b40d201e42a1,0x50000a8240882aae,0xec2a391c8255d1c0,0x185400a82550c701,0x548723902254aa52] := by decide +kernel
theorem a9 : Q 72 [0x1254a4,0xa0312d525144a942,0x8b292628a93500f4,0x603118ecd5c064ff,0x297bba1300000048,0x806c09095d40,0x82a218e888c92e72,0x4272b6fd05700003,0x90006020012b48,0x4a269a1c35171a2,0x2325564e243c69c5,0x254a4a0312752514,0x4a9428b1454c3406,0xe8e0371f1dc8c06d,0x9e436c7771000000,0x4800008060025690,0x21a8b8d1b5932326,0x43c878d38c1cc511,0x4308040aa88c0528,0xa448c523e3a159c1,0xc5140ff660203520,0xa886a448a4522894,0x4a455283fe2b0949,0x248151159228a523,0xb115920515115816,0x607bac08ed131445,0x41228ea89451448c,0x5220ba159c1c88a8,0x3b8a07bc51166020,0x342a21a04191d911] := by decide +kernel
theorem a10 : Q 80 [0x1254a4a0312d5,0x2514428b29261b15,0x26a01e8c06231da8,0x780c9fe52f774260,0x90000100001,0x28120454eee911aa,0x64fa96f938a32349,0x529280c4b5494512,0xd51a18a2cd49351a,0x80671e03118ee11c,0x703960fdd098043,0x10000000806a1,0x1741fe8468b9d78d,0x478a0ce00000000,0x40089073a59a2e75,0xe34db421e082f801,0x5000081168000405,0xba8628a155502687,0x437dd11fa07ee973,0xbadbf2b6c0000012,0x201b0092a041,0x510d744468973a21,0x395b63b107000240,0x120090008005462,0x5646860454eee911,0xaa64fa96f938a323] := by decide +kernel
theorem a11 : Q 88 [0x480000,0x806c024a813082a2,0x1de888d12e747c72,0xb6c760fe92494912,0x4902a248145022c4,0x9281671e0b37f05,0xc0e56dcccedd1098,0x24000040300,0x12b4808686a2e344,0x464aac9cd90f1a71,0x495292a60312d525,0x4c511228b29261a0,0xb4ad26a01e8c0623,0x1da8780c9fe57177,0x4269d4925144a946,0x832925286a4e28a2,0xa4d4031180cd5c97,0xa30193fa8cbddd09,0x8288685494409a0c,0x413410082697f9b,0x83344629ab9a4fe6,0x97f9a134ea49280c,0x4b546826b8ea2940,0x628a2d4d583d18ec,0xd5c769de3b27f519,0x7bfa139229129228,0x229103a3056609ab,0x824fe297b838385b] := by decide +kernel
theorem a12 : Q 96 [0x23a000,0x6800042fe846051c,0x8c20780a7342621,0x4404b40b401,0x1009404b34fe457f,0x911f223e4b1dd098,0x840000110b4002d0,0x44025012e19f915,0x7e577f986fe4b1dd,0x958840005a04404b,0x40100680b5286025,0x9a7f225fc88f911f,0x258ee84c2368bb8b,0x400001c816fe459c,0x1839e457c72391c8,0x3c82c55c7239000e,0x79b583001c8e7947,0xf507239042f41f47,0x629e8dbca348a3f2,0x27e26e0b47912fe7,0x9e79b5b5782d1e79,0xe79127f51e7905f3,0xeccc47e24244a251,0x45118918a47ff42b,0x25ff222968a08bc4,0xcc0406901510d406,0x4764460114421222,0x52451d80982080e0,0xe020b43451410f82,0x20410400d483b911] := by decide +kernel
theorem a13 : Q 104 [0xa6,0xc02b2cb205345405,0x405b50657fc3631e,0xca73b277eca6c52d,0x8a9b92451d8a4120,0xd882d511890a944,0xa288c4944086e332,0x2323b02920902802,0x57fc11870566,0xa07b215e084bc2d,0xa45229249483b88a,0xc9148ae522861d72,0xf29148a4a528c45,0x64a24622b06c3711,0x52c4411da49225d4,0x903096a1d56a927e,0xf485fc19355ca494,0x93556a5a8295a482,0xa6aad9a824bd6c60,0x257802d10f363,0x60e40b7003910e0,0x601c802d1cf2bdea,0x39e4102d1c8216,0xa0fa4bb180000391,0x68b443cd8cd04720,0x1ce1c8871a08039,0x1c8b473ca3fa0472,0x39168e4d039e4d05,0x8e56a6fa6bb18840,0x1210000010e21080,0x2201282d1771d88e,0xd11da50f6963ba13] := by decide +kernel
theorem a14 : Q 112 [0x1000000,0x4817fc0df8d183b,0xf09b09b85b180000,0x110130180100090a,0x8934f2479c9d1929,0xbe536e84e4514640,0x9040924ca64504d3,0xc11df07060c9f86d,0x7729717630000022,0x180168c008004996,0x49e1923ae4e8c98a,0x7e53de974b180180,0xc04404c008002522,0x45449a79235e4e8c,0x94df29b742609247,0xdc1200000246247b,0xc18092479c12391c,0x8248ef8eb8241200,0x189718200048c48e,0x7a8391c86e244144,0x9638e49249237f6a,0xa48db82d1246bc9e,0x7925c680e0b255e5,0x52469e9479e463d1,0xa6919f8a33043624,0x25a0c4b8232e0a67,0x8316e1b4ff98c4ff] := by decide +kernel
theorem a15 : Q 120 [0x48a230130080b301,0x2a2ee42375147628,0x914cb30122f4b451,0xd8a28ec4cb2ca93d,0x91d48a45228944a4,0x552889e2b087d249,0x205231159229294a,0x31159289188accb3,0x83d604768941648,0x248540a09589ff04,0x7085e20bc31b38ac,0x4d145341a09a6a06,0x8a28341410355153,0x6288d920f17062a0,0xc52d9a5b0000000a,0x8241815c0000904e,0x400002550ef5000,0xa8e418150aa0a904,0x160000001504f2cb,0x60e40b7003910e0,0x401c801504f240ea,0x39e411978151ca,0xa907d05b2c00000,0xa8242a0955966821,0x5000561048255340,0x150485412a8ffa0,0x42a39168e4360855,0x554855526d20b658,0xc008660000044300,0x2001215123ee4a6c,0x9d19277f6a6d7613] := by decide +kernel
theorem a16 : Q 128 [0x2180000430c00012,0xd4515140745abc99,0x1928df6b6fdc4000,0x12d40000830c00,0x4aea00a2a234e889,0x39309e4c0e56dfbc,0xb4967495d6a92505,0x8eaa5fb4b5efa49e,0xb249453d4afb2b5e,0xe247599959957aa3,0x2b9f718a3aa1f796,0xccaccb24024912bc,0x81551d8a2314485,0x4a25144624a0242e,0x81659523b2220820,0x8009aca0ac04c0ac,0x4060a0502883014,0xa440c4a20510602c,0x8acb3120411d8289,0x41018311345a990,0x80468a69a68a29a0,0x9a68abb1446c9138,0xb8315062aecd09a0,0x92014351a8209040,0xd108de11fcc1c418,0xabb482c100a0a024,0x10a90405362ee70e,0x117cc1c41b34b54b] := by decide +kernel
theorem a17 : Q 136 [0x4b500,0x20c300113805b0,0xa2a23ce88af92a1e,0x4c0e56dfa13002a0,0x1022d000080570,0xa2854204d0e8e7ba,0x8ffe803ba5feeb73,0xcadb008600020001,0xa00801a89bd113a1,0x4706ae20602fc509,0xa0100284924a1aa2,0x40236117c21f827f,0xd5e40c56daa5a49,0x2429a925145aad54,0x1513a28b51452193,0x38eb8ec4dc770ae3,0xb81cadbf69600800,0x80022437e861,0xc1ab88186d825f85,0xb0000004b5000006,0x2270086145446d,0xd11572617c981cad,0xbf65600006012d40,0xc06020c0227004a2,0x75458a2a235e8897,0x92a1e4c0e56dfa13] := by decide +kernel
theorem a18 : Q 144 [0x1241,0x24024904820844dc,0x9784bf307106296,0xe16d254a4a0312d5,0x2514428b29260329,0x46a01a6c06231dc0,0xc064ff2a8fba1349,0x529280c252d5248c,0x52d428b352517019,0x482cd5500d360311,0x8ee060327f94b6e8,0x4c0000020c000042,0xadd4600227008614,0x5445dc919f24d5c9,0x81cadb7426000000,0x2820016800046806,0x854b4bb42de80bd1,0x7fa79715b600b550,0x14d168000405a0,0x514862d08542969e,0xfe8b3fa04fe97ffa,0xf2f2b6d249286c5a,0xa494352b96aa1a89,0xd145a8a290c8dc7d,0xc7623e3b3571dc0e,0x56dfa13002a00010,0x215b4000d015028a,0x1508141d1ef7577f,0xd0177656ec77cadb] := by decide +kernel
theorem a19 : R 152 5 (p [0x48000,0x8060024a8104151,0x207457bd12e747c7,0x2b6c767ae0000009,0x100c00495026,0x105447fd147f455f,0xd170795b63b04718,0x110c00989180,0x100090b0a444688c,0xf93a32507c953ea1,0x334510134d40d54d,0x14d068282000abb1,0x45fd926f14bfc541,0x8abb342621000004,0x42d005b2d445a008,0x80499047e9bf447f,0x94efe507c963fa13]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 157 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x42000000485,0x541680211a104084,0x91ea948009190,0x1602038eeae3d5e9,0xc11d69f5d5eac8fa,0xe26bc76db61592aa,0x34edb0ae1c03c4ca,0x8d20ae4c31b45d8d,0x90dd29b8ca76b03f,0x6ff29eada6a2efbc,0x4018600001218600,0x20048c91186c02,0x4a808329171a36b4,0x41bd15a747563351,0x73984c019462b0a8,0xb1e850aa8dd6,0x300000c812e158cc,0xcacd225015253328,0x10a0cb2e371daed6,0x3364f19b7f8cf563,0x37df19e292492524,0x4564924815115922,0x9294929451159991,0x15282dc60bb582d6,0x9c17ab19b23c4c27,0x4833a4b2a524a032,0x944aa564928a5289,0x54e15ac690d52a95,0x19949314a52a69ad,0x2a037180d93c0789,0xce2fc07ab51a8b80,0xf1249249549549a4,0x6492a92a93492a8,0x2f926b25505755d9,0x6985c6e3b5daf1c4,0xde478ac3e2a2e8a,0x28d0d1a1a28d209e,0xb1d82ca688ad1a1,0xa343451047462688,0x2ca688ad103fa1b7,0xfa2b4f4c2c66dfe0,0xb5a73981bc5fc8e9,0x4416882ca6881781,0x380f8cce63369a30,0xf1301700f007a71] := by decide +kernel
theorem a1 : Q 8 [0x152b,0x2ca95963486b4a51,0x495292a6032954a4,0x94512a54162b628a,0x1a9301e2036180ed,0x63b5580d61c87880,0xf1000000048ca000,0x9181009002565,0x20024640120862c9,0x4d212f4b8e9b5d32,0x3a561e551757135e,0x292ce8ad52925058,0xeab553ebad64928a,0x7a955ee15acc90d9,0x963a8af54663ab97,0x421e28ea8599572e,0x3719ced67301739c,0x639cf563364739e2,0x9249252445649248,0x15115922928ac752,0x8a22b02cc454b3d7,0x423c167b0588c161,0x30598c678c4f1a42,0x692ca949280ca512,0xa95924a294a25538,0x56b1a4354ca5154a,0x8cca572e843c5294,0xaca4d3580dc603b5,0x80f139c8c06b0ea3,0xc407882082a82a82,0x9ac9b4823b34160,0x8ecd358203055055,0x4134136260a26c4,0xc144d3582030626a,0xb6f83133790d8ccd,0xa6191827389c639a,0xb6af09827356466,0x826d20a2682c144d,0x3582738983f9b130,0xd8cc363304e61b94,0x1199a6b89e26c4e9,0x6736271307734d6,0xbc42aaa9b8c3054,0x618d018c15000015,0x250200001a02a005,0x8f4080c040d499ae,0xb27bae375e9c13d6,0x9ddd5bac9e43c552,0xb2ca95963486b24a,0x9495301949292514,0x4a95058898a2352a,0x3c406e301b278ed,0x69c07ab21a8b80f1] := by decide +kernel
theorem a2 : Q 16 [0x2556592aa9c2,0xb58d841552a53a92,0xa6032975248d512a,0x541433e226288d35,0x2603c4067b01a87b,0x6d55c066321befbb,0x8edb6c2b255469db,0x615c39dc4f216e8d,0x24c31b45d8dba432,0x99eca6a1edb55729,0xbcfadba8bb4f1006,0x1800004861800004,0x12324461b00aa40,0x209944f68a87a2db,0x45b6898eb6a2e330,0x9800000024650000,0x48c80240861500,0x48c8215231da547,0xe950fa555e931daa,0x2eae32e200d08ac2,0xa0002116a142bcf4,0xc60001c85501ce15,0x8cccac9ac720430a,0x644221417accac33,0xdbcd43de6db79b6d,0xe663adb238cf1555,0x8435ed8558557433,0xf90c756156156556,0x10bf5659610b755d,0x95d85769b09f53f6,0xdb6db6ade5b4196c,0x2692492524456492,0x4815115922927652,0x4a51445665988ae5,0x10af059ec16a1e0b,0x5570598c66c9e330,0x9a214e894d129a28,0xa28d2e82c060b29a,0x22b46a6894d185a2,0x53d5efd15b725c2d,0x129a2534697984f8,0x2c060b29a22ba510,0x5a20b29a28b25cec,0x1653d56dc1653d71] := by decide +kernel
theorem a3 : Q 24 [0x54618,0x2a15c2b182a49a03,0x690151080150a85,0x50200001a02a0015,0xf428a78081a6a4dd,0xc5d3dba21e1deab7,0x4c6eb6c878884000,0xc15012168021016,0xab0840c390051e21,0x86012108856c85d4,0xf7a897b6d55f531d,0xb8dac8fae292ca31,0x5a5524a0b10afa55,0x47d35924836a252e,0x15accc2ccb1d454a,0xa332c753b1450b2c,0xb0cf624ea1e336d8,0xcdb633318cdf7c67,0x89a68aa314534534,0x584d15715d3453c3,0x6a33453453451473,0x5516535516535995,0x995995994594d161,0x36515d1651611611,0x5d1615da6c47c41c,0x6627e3357719a0d2,0x4924a488ac924902,0xa22b2452c9d91d4a,0x288accb2a5762208,0xed113705b8c16230,0x584c166319e233c5,0x109c25c25c924460,0xc114105c74125c7,0x60ee12e73097351d,0x897c46d5b764672d,0x497cc2e224b29c2,0x5c88c1270553c47c,0x105c74125c762311,0x6020b88824b9ab3,0xab33b04960b29cd7,0x569b26b6676092d9,0x9412582ca6092c97,0x88eede6de6a7688b,0xf36f373b443e664b,0xe6175be6175b50fe,0x6b620f5b11dab6f3,0x325f30be617cf3cc,0x2f985fa3be617cc2,0xe6773e617cc2f985,0xccf9f5efe661ff24,0x2613244607b82c82,0xb81de092e3b0984,0xc91b71154f808ce2,0x2092e3b0664c2e0c,0xe224c2e0cc66db07,0x90d8cc66aee082c6,0x6138332617118883,0x105c44125c198cc,0x39c36f30d8cc1258,0xcda7066885386e26,0x1b1986e519e30660,0x8cc661be092c16d3] := by decide +kernel
theorem a4 : Q 32 [0x2752492a,0x55301896a922e9aa,0x12d24a943b808cbc,0x177468b11a930407,0x16918896b5e4b6b,0xf81acf92cc64b319,0xf57ae29245478b5,0x4a492c7c16254a8e,0xe6914920da89949b,0x32c941637e9154d3,0x19964a996600d446,0x35af31a7f8ce0633,0x83f1998c67ab19e3,0x2492020820b88832,0x490d8082e220c901,0x1a4c105c3450417,0x860c06020b94a4d,0x95d269fe9359f94c,0x64358749e6c178c9,0x1101e2e02e404504,0x735064058eee711,0x901808ee520c6486,0xcca08ec1636f1105,0x90406930477011db,0x32830101820331ad,0x7c4e53e270389c0c,0x666389eace78d34b,0xa35fabb480c69c07,0x4fa33f4bb48cbd20,0x3a65940631f480e5,0x18b7ba037506c6e,0x834ff81c0f369ee8,0x34184c2724920208,0x20b88820b88c921b,0x105c44105c46404,0x101c449359041711,0x417250417290416,0x6ccc1630e935af49,0xa7fa4e063331b57e,0xac161305e6d14514,0x6917f0592c168a28,0x8bba33344168d328,0x2c762df339417282,0xe662cfe36b7f188e,0x703f1f8f1d584c2,0x6a9554dd6592ab2c,0x6c2b4a5154a49280,0xca5529246a8952a0,0xa2af11314469a930,0x1b0c06c30188b87b,0xcd780cc64364f771] := by decide +kernel
theorem a5 : Q 40 [0x2492cb2524492cb,0x240a89648a514488,0x28aaa8e916598892,0x92817bb0588c170,0x30584c66aae335a7,0x4426924925523144,0x512924a944c52959,0x24aa26033388ad4d,0xd52b564194ab4da,0x5501b3f80dc1dd6e,0x7f5b6ec5fc4f1a64,0x6492492abaa934a2,0x493492a920b25525,0x52479e92477e5241,0x7aaaf76b311aad67,0xd56aae13c6472349,0x24965a0312492cb1,0xaa24a12918a2a612,0x9135988da5501eec,0x62301c0c66db018,0x4dabd69e909a4914,0x8a49491245229240,0xa89529180b48c441,0x63ae9494c45220b3,0x1440b5af0588c166,0x305c0c666389ead1,0x9a49d49275530d8,0xea557a924eaa628e,0xa553aa96598ea553,0xaa986c75430069d8,0xea84969b2588ce63,0x9e4b098ccb692491,0x48a5244564922914,0x815115923a86914a,0x475529180b48ac88,0x2cc454b11047688e,0x382cf60b1182c260,0xb318cf189e2884d5,0x34a9ba4522a93526,0x9180b48aa524a9a6,0x312491aa24963e0,0xa34f05fd1a6a4e28,0x806630198c06d7f0,0x359f0198c87ab771] := by decide +kernel
theorem a6 : Q 48 [0x1b6db12,0x93469db601e01ec4,0xdf8997d08f267272,0x3897c064371b8d66,0x2309aaf1cde38e38,0x8000000246500000,0x48c0804801234aa,0x63a02446413a302c,0xd27ba4474aae9318,0xcdb7484e260cf017,0x171105e2e22ae2e,0x2b017007095c1841,0x54105c3738882ca7,0x1188c921b0105c44,0x105c4602d1c5c05c,0x4634782e824bc1e0,0xc10582f171146872,0x30105c441649e08,0x2e22686c125c4412,0x47889a6ba5c72936,0x272904160b29820b,0x594d515aa2b5552,0x3fe61561e9aacb49,0x82d523715eed575f,0xadb33d6dd1e1ddaa,0x45fa3d1a4d4bd5c5,0xc35b85587a6a9139,0xf90bba0b86b75b8,0x5d6dc641e0b85c64,0xee384f6ec2edcd2,0x7731b58c61860a8c,0x91186000d8040000,0x4000121ff02148a,0x4ea45568aad11192,0xb3e4cd7dab4e13c4,0x6000030c020061b0,0x86006180487dc04,0x82a0948a455291dd,0xa2b32567c9557255,0x70ad384f14965922,0x914a489659229148,0x1512c91051568691,0x54a4602d23110582,0xcc4092817bb0588c,0x161305aac66db89a,0xd3a213451451a47f,0xc164b05a28a23ee8,0xccd105a32a3331ef,0x46672ca8ccc79e95,0x5f6075f75f7b8f81,0xcf3b6eddd8bc2613] := by decide +kernel
theorem a7 : Q 56 [0x92601d,0xe13202282039a83,0x2123b5479a406023,0xb948320ef50e22cd,0xacca080e90602038,0xe8307608ed995980,0x80c764ce080f07a3,0x89f0e272389c0c66,0xdb89c639cf1a6974,0xb7f57690196b80e9,0xf4b3e97692c7a407,0x4ba57f4cb28ec99c,0xadc06e80dd2af95d,0xc1e8d66235775cf0,0x9a7babbab784c260,0x30c30c02400c30,0xc30100d86c2b1804,0xa1108d300c563024,0x6488d194489d111a,0x2ab44268e6c66db3,0x9817a49148a49491,0x1592291492054456,0x48a34354a9602e3a,0x3b2af4814502cc95,0x60476493ba241643,0xe0b1182e06336dc4,0xc09f6db624a9d1d7,0x6d8a7f0ef6158ac9,0x951f4a5e5c3b28fc,0x3b9493c85d662309,0xaaf84fc61cedb07f,0x1f0000061804800,0x618080600924122,0x14a1048c021300dd,0x6332ca2e344468aa,0xd181a213198538ce,0x1e492404d049948,0x28ca649018080e60,0x4073401c0590499e,0x80c99e7a0306024c,0xc0a3300c56080c52,0x1820314866b719ae,0xd713919ad61e5c4d,0x7880f10012090000,0x48ca024120000918,0x100924a1c121512c,0x74764fe00246249d,0xd0244a302cd240f4,0x88d5818cdb673037] := by decide +kernel
theorem a8 : Q 64 [0x4a54160b240a51d,0xb2012400410c824,0xe4e0d14b5d0454e2,0xa9483424c430f84a,0xf04720703dd904f4,0x248058249050a19,0x486487620258e92,0x8a7d00628e85810,0x3108fe2ce40e36e,0x1839a08e92256491,0x4a488acb22524520,0x54456594b158e8ec,0xb9d2a64a5644bfc1,0x663ab0203249bd12,0xb2370588c170319,0xb6e2607fb6d43d95,0x269db50f6549449d,0x8564922b44565eea,0xda8a34943d38bdde,0x2c471b59f85aabb6,0xfb7f84f14965924a,0x4896592481512c91,0x8aa46228a5144522,0xb31024a05baf82c,0x460b5582e06336dc,0x4d69d109a4b28e86,0xb249393c1625946a,0x8eb24906d44a5d43,0x48b2ab32c75149d8,0xa2959663a9d6654d,0x1ee8eb3118cd5633,0x83f19b6c66dfe33c,0x4000000123200000,0x24640000123280b,0x122d062565329a,0x5dddba238567f955,0x786470aac178a49d,0x49d54a50d8ea557a,0x93aa94a28ea553a9,0x9667a4977a75d2e7,0x54c019b2c51d50ba,0x52e2caa12591792c,0x467300f25e6c66db] := by decide +kernel
theorem a9 : Q 72 [0x4ea753a,0x924a1b1d4aaf572b,0x54eae53b0dbd729d,0x41b0dc75729d50d8,0xea8628ea863aa525,0xa6ce66ce4b5992d0,0x623e13e11108b442,0x2d10c84165310800,0x8550227442006d7,0xcfe20004808608,0x3535fd4462311dad,0x7f688bdaf4eee28c,0x36c363b61b6105a3,0x6f36f264e0b46db6,0xc76db63d5145db68,0x2ed05db73ed88c47,0xb11c2d43e176b29,0xe21110800000442d,0x1c8b4730162110c2,0x1cc40009010400,0xb5c7ad88eb623ad8,0x8eb6a1f5bb5a2131,0xdb631080000dae0,0x4439b6c639168e67,0x20bb188472042a81,0xcc4072024041008f,0xb75b357ad88eb69f,0xf5b50faddad67880,0xb4420c16800,0x7368300005a2d500,0x168b410085a820bf,0x7b75b11f29ffca87,0xf36be4460bc4436d,0x8c4200000e45a0c1,0xcdb631c8b4720f20,0xbb188472001cda0c,0x72395072390402,0x4b1cf0fb75b34fad,0xf0eb729f5b50fadd,0xace78ea68f6eb6f2,0xe92ccfc96ef266fc,0xf3c92ccbf9e4c9f9,0xe7925ebcf3eea4be,0x446b8e63e62e2311,0x88d3fc41d4fd6613] := by decide +kernel
theorem a10 : Q 80 [0x9b,0x5960900000088724,0xb2c12151cce496cb,0x48e40855039800e,0x40480870e903df6e,0xb67af5b747adad7d,0x6cf75b71b0f10000,0xa824181500025,0x50400005412a0015,0x168310548561edc3,0xbb8595eb6a3f0b8e,0x17182f10492cb048,0x91818092596,0x9168e4124d6cb04,0x8240009541000246,0x5012390dc488255e,0xdaa79eae8d55afad,0x9ed571b0f1c78fb6,0xd8efed25bb8edf73,0xc9d79d3ec73fb9e4,0x9789e51d4dff54da,0xe39cb9c7917e8d36,0xc6e9b4daec272492,0x33018e824b90c25c,0x90e1c10d9bf824b8,0xeb0990180cd41a6,0x5a4bb1b2ccb35259,0x8cd2cab33ed907ee,0xe66b5f333d8cdc64,0xbc4967b492492341,0x94a2552924913695,0x2944a49404072944,0xa5eb20ca55a6aaab,0xbdb759fddbbf79a8,0xfbae335e34b0d249,0x256a7603354b5492,0xb50ee026df35492b,0x55b14569accb55a6,0x9ac1b55b6c3477db,0x59acc76d7e3b12f1,0xd87fa8de9f5c5249,0x149049d421482403,0x61245021b5110954,0x91a824104cc3dc37,0x78b3863824ea9f6b] := by decide +kernel
theorem a11 : Q 88 [0x9248a04a012,0x49b5c049d48248a0,0x5951d0b248d4120a,0x1f7864411c4278d1,0xf0c71861b71c8a23,0x130080b30128690,0x6a28a2450acc040,0x6969018a28a32ca9,0x3d91d07860a0f838,0x304c61b6182e34ea,0x756ab2d56593b096,0x6a0ba40f49251475,0x2a9d4cb3101d2a9d,0x50d8ea8628ea8453,0xe75092c467fe7ee4,0xbc192d06bb5da4ea,0xd524eac9d86a55d4,0x9248551d593a923e,0xf8c9f3c457a94511,0x59d158a290c5018a,0x3259ec962324755,0x92cc64bc65c5dc64,0x8039200c13412613,0x2926490180c04073,0x401c059067a0a33d,0x603014660452182,0x316135b0cd76b89,0xaacd66397135e203,0xc47200b44248116a,0x2d000541201dfc00,0x54120240441504c,0x25aa50e7b647fbbe,0x56bf93df27be5c7a,0xe2492492cbb61549,0x5a36f2a9273e0b2,0x55b5a5d525174a28,0xb56d25a34abd3ed9,0x1beefa67b859efa6,0xe329e20904800000,0x442d048541301609,0x492001a00004808,0x905571d53df55d7d,0x55afad9ed571a213] := by decide +kernel
theorem a12 : Q 96 [0x82181,0x4000026828104d06,0x1a99e6a0b9a67e2a,0x379a5ae68d39a2ae,0x21000002045a0d04,0xd60008116840a081,0xe78fea47fa98fe96,0x7fa33ea30c749049,0x9048210efe1b7c,0x457858f065c51478,0x97e00540002045a0,0x101450a840a35d,0x3b774cdfd47f74af,0xdd4b7942fc00a800,0x55022d001202a80,0xa2a051b4ba73ee99,0x3fa88ee973ba95f2,0x85ba4b3a94eb5492,0x82c7524ffa92ebdf,0x523d64928a7a95f5,0x21d7b91fd6665665,0x5ea8cae7d0878a3a,0xa1f51dd995994ffc,0xe5ce663e7357739c,0xc66dbdb6d8946f4,0x519d17f6d915f0ef,0x227e447c4cbe84ba,0x1f9391c86f2ca7ee,0x71e6ce62e01eb9e3,0x9f0313f6da1784d3,0xb0d8d229144a2522,0x2aa898e92d249215,0x47527524daf19417,0x8928a214521c753a,0x2a25b0c962325755,0x92cc64b61cae3771] := by decide +kernel
theorem a13 : Q 104 [0x13a,0x92496a54352aea49,0x242a8eace8ad3a92,0x5ef8ca67c452a945,0x115851486b6888a0,0x325b0c966be61eab,0x2598c96c39593ddc,0x53a924929222955a,0xa49d4b420a8eea9d,0x494897f114aa5144,0x5604588c2080c101,0x92cf64b0ff307559,0x2cc64bc4d78eb8a2,0x8a28d3482c160b69,0x745145d4526882ec,0x68d3282c7695e0b1,0xd78da4c86038da29,0x38dd2a5e7b52f11c,0xd67da6f3ed4fab2,0x9e29249252445649,0x2481511592392523,0xab64a25912ff0598,0x8ad114482cf7c162,0x305aac166319b6e2,0x60de884d24924965,0xe0b114acaeb49248,0x36a3ab4a2b52a5b2,0x8cca95c968a22b4a,0x9cecb2b66406cca8,0x4e7ae6ee6ae33558,0xce06336d8cd93c67,0x8a49249491159249,0x205445648a4a4740,0x7115528a22b022c7,0x560406497782dc60,0xb1182d560bcdcb89,0xaf105e3249202282,0x4cd4146523b75c92,0x3011dcc080e61d8,0xae0ee02c824ab3d9,0x4920c0499814661d,0xa6f823b6656486cc,0xa0924a0f9e7c4cd3,0xe272389c0c66db89,0x80b9cf1108000010,0xa834100046a4c2a,0x10283a68eea53ea9,0xaee96fba35ea30d7] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 112 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x45146868d,0xd146923f058ec16,0x5344568d0d1a1a28,0x91ba313441653445,0x68917d0c89d121fa,0x61633217059079cc,0x81c7fc7de9441688,0x2ca688f78f38efc4,0xc663369a23af131c,0xf1c71bfa46dc6bc6,0x9d662309c0c31db6,0xae00f43a1d0e862,0xb19f8d9efe2e8743,0xa18cbd0d5de878ba,0x18ae871ba1e2c63c,0x61d5de16cae2fe2e,0xe2de2ceabddacc46,0xab437559f7c8d0fc,0x278a28a28a253471,0x74ba0b0182ca688a,0xd145129a38bd5135,0xa20b29a22b44a688,0xafd233059cc55c16,0x29e88ae9c9a25305,0x9e3a25335ca0b29a,0x28b0594e965dccf7,0x731184d5670f8a2b,0xe38bc594f1793147,0x3c7b99e3e2ca78b1,0x3fc5a9fe2cf1f16d,0x313712f12711f117,0x10fc5a9fb4cf1ca6,0x78f9331a2398ce5e,0x686e6331a0feaf1,0xc5d77577577545ba,0x20e4b2192ca6e87f,0xeaeeaeea1eee8ae7,0x6e92da6e8af5698c,0xf5698cc3be519873,0x8cc37dd50fd517aa,0x2c97a92ca7aa2e54,0x4f95a72bee569b0c,0xf61ae19e18eab387,0x319c3e22b15a2c56,0x8b15b2fa6530bf45,0x8ad162b44f15b4c5,0x68b0b70af0a709f0,0x9708f50f65a2ca68,0xb3bf69b0cf610e74,0xedb3efc4c789d7e3,0x880c064b0192c066,0xb219ad9603759aca,0x60307f2580c96033,0x580cd6fb018acd6f,0xb018ac96fb39ca33,0x3583b9cc1be260ce,0x305f3592cd6cb25,0xa2cd65325a2cd6fb,0x95a72b4c9677ee37,0x1a2bdac15e468ae8,0x3e70f88ac568b15a,0x2c56cb04f29823a2,0xc568b1581f8adf62,0xb4581b817b4c09c0,0x7c05c03d968b29a2,0xda677ee371daed60,0xe87f8eaf13afc71] := by decide +kernel
theorem a1 : Q 8 [0x328,0xc56150000109d0a1,0x551bac6000003604,0xb856332036651280,0xa92999408506592f,0xf2bf28725f199af8,0xcc85c6626e330ef1,0x9813a49249491159,0x249205445648a4a3,0xa034a288ac08b114,0x430595b82c95c164,0x1e0b12f9429cd60e,0xe0b3574967456a94,0x9282c755aa9f5d6b,0x249453d4aaf70ad6,0x6486ccabd5198e80,0xe28ea867acca5ee5,0x5e7324f399a79cc7,0xfce624e3309f3983,0x7aaac268f6c2ac2a,0xba67fc99bab0ab0a,0xa65eac264eacb2c2,0x63eabb2bb0977953,0x93f92398b9879038,0xfb8ab88f87384ba2,0x5344a68d4d129a27,0xbe894e975ba60e0b,0xb980d968a28a3aa2,0x6b4416534456894d,0x1a4bfc165ee5de0b,0x29a22ba5105a20b2,0x9a28b35ca4b2e745,0x166b2dfa59773118,0xd7aaee66361b0dc6,0xe33df659efb2cb5e,0xc7d365dcca67be59,0xe58f0b2bf2b72af2,0xa7b994fa70be99ef,0xbaea7d38594fd4ca,0x5fa67bed8d3eecf6,0x88e7b3db8dc6c3c5,0x129a253451451a5d,0x580c165344568d4,0xd129a30b44a7a947,0xa289e6b50f4513d1,0x29a3494382ce64fe,0xb29a22ba5105a20,0xb29a28b35cec1653,0xd5a60b299adf7733,0xdacd67733186b843,0xa2bdaea6538594dd,0x64ef73b1dcca70b2,0x6f2678592f92b927,0x923dcca70b85c2e1,0x6caf5385c2ee70bb,0x9c2c47db1188c467,0x2e19e74f6bb5acf1] := by decide +kernel
theorem a2 : R 16 4 (p [0xaaa79e30c151,0x8634063054000054,0x94080000680a8010,0x9d0a67e02069a937,0x4dfdd307749dc8fc,0x67dd1477441c8609,0xe21000000242aa0b,0x40108d0820420004,0x8f5432f001232008,0xa080e3ba96bea51e,0x46e32fa89fea1efa,0x9bb9ac0ff6db6159,0x2aa34edb0ae1c03c,0x4ca8fa63e4c31b45,0xd8d80c86532cf299,0x3791791394cdbda6,0x16efb03700618000,0x486180000801232,0x4461b0092a021194,0x4b1d126744d9d121,0xf4457c6615e7302f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 20 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x158ad162b458a,0xd9627ca6eb458ad1,0x62b12e2b7d8ad162,0x3c43b4c3f8770de1,0x9d968b29a2df6d30,0xbe15c2784707e0dc,0x1782703e05c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d7
def R := chunk B p10u2d7 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0x41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 1 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : R 0 4 (p [0x34d00e6f,0xec039a68201c1060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 4 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x21821,0x8048149004d068a6,0x8a05c537f7fb34d3,0x4d140b9bfb01e680,0xf34d364d0e03c03f,0xccc78807041001e0] := by decide +kernel
theorem a1 : Q 8 [0x20840022,0x8209a08208200004,0x26820010a00234d3,0x4000d40000204000,0x1a0800428008d34d] := by decide +kernel
theorem a2 : Q 16 [0x450418080c10,0x4104104104060822,0xc04060c801401060,0xb0101c00a0082282,0xc80140104000085,0x20420640808134d] := by decide +kernel
theorem a3 : Q 24 [0x45c032e1,0xa78a09a09a69a69a,0x69a08245c13fe082,0x820820917041041,0x41020203042001a,0x8203080040209ff] := by decide +kernel
theorem a4 : Q 32 [0x68002,0xa04af692089d048,0x117092154487ec8b,0xfac504d04d34d34d] := by decide +kernel
theorem a5 : Q 40 [0x104100826aa,0x2821401014246808,0x34d1fb22e002,0x2e00340010000468] := by decide +kernel
theorem a6 : Q 48 [0x45fd6d3c03fb,0xfd9a28a6faff6682,0x68fd822ffb22e011,0x7000069a01a20228] := by decide +kernel
theorem a7 : Q 56 [0x200000200040041,0x18082c02082082,0x8201041342a0800,0x8000000800000040] := by decide +kernel
theorem a8 : R 64 7 (p [0xa4d,0xc9b81f145140b8a2,0x8a681f34d01e0800,0xe91378bf69028000,0x800040000000800]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 71 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x96a0000418600227,0x86145351a68a05,0xe68a68a04e68a6fe,0xcfbcd35914d1409c,0xd42b22ecc07c5160,0xa28a0180ecc05cd6,0xbf3409fe72334c66,0xe26e202e0827b01f,0xf0998f1c600bc8,0xc361af7803fccc78,0x80780382c9ac32c8,0x359645a1904326b2,0x6b268170269f7890,0xd058269a0d80d04d] := by decide +kernel
theorem a1 : Q 8 [0x1008,0x144492494362480,0x46a492429b16a925,0x145aad541513a28b,0x51452180000025a8,0x106180089c021,0x85140000012d4000,0x830c0044e020c28,0xa190001b80282570,0x3000000d00400d48,0x860202041449008d] := by decide +kernel
theorem a2 : Q 16 [0x4b5000020,0xc30011380430a280,0x4300010000d00026,0x835009014249250d,0x51208d4924853524,0xa28b55aa82ab7515,0xa290c0100000014,0x220000004b50000,0x600257500514000,0xc025a8180c04180,0x44e00944ea8b1450,0x408000080b7,0x22c0a01248548268] := by decide +kernel
theorem a3 : Q 24 [0x12492d61b114c,0x7fa82ba5aa5ac535,0x5b545acb582ab751,0x451486292f6d8904,0xf047440ff6b722d1,0xc4da8ea43d400000,0x20c000042942ec6c,0x6002270086145002,0xa000003400688680,0x4b5000022d4,0x6a0044e010d45140,0x12d40000830c,0x44e0094b514500,0x30096a06030106,0x186011380489d516,0x28a00000096a0000,0x4186002270096145] := by decide +kernel
theorem a4 : Q 32 [0x21803002,0x34002010d03f,0x35008214249250d5,0x12404098fcd4924b,0x514d4b54b58a2d60,0xa89d0525ab750571,0x452180001804b503,0x1060113802513aa,0x2c5140020000000c,0x8001446200003009,0x6a0603000227004a,0x275458a280000090,0x4a84b00900120904,0x120444914505125a,0x2c0000b4123128b5,0x24024123128b40,0x124a828a9188ea8b] := by decide +kernel
theorem a5 : Q 40 [0x80400a1249286a8,0x8046a492429a924c,0xa5aa82a274516a28,0xa430006400000010,0xc8a800060025a,0x8030020c30011380,0x430a280000025a80,0x30020c3001138043,0xa280000090a12c0,0x12010480091112,0x4120515024000618,0xb52006180c80246,0x94812324461450,0x12d40c30c0418,0x44e00944ea8b145] := by decide +kernel
theorem a6 : Q 48 [0x80001001,0x2002b52016492082,0x101520101044924,0x9436208046a49250,0xd8b54928a2cb5505,0x44e8a2d451486000,0x96a0000418600,0x2270106145000640,0x180000200000a,0x8010000040009004,0x300010000d00400d] := by decide +kernel
theorem a7 : Q 56 [0x1a886924817c,0xd14d34d80d34d000,0x4b5000020c300,0x11380430a2800000,0x25a8006020c30011,0x380430a280190000,0x100066320002,0x43802010043,0x40004000009,0x1489491211466256,0x8100080000d54a42] := by decide +kernel
theorem a8 : Q 64 [0x164925,0x1289240549008d00,0x8a48908a0b12257,0x356a69a8869248d8,0x68379a29a69b01a6,0x9a9240bea249286c,0x48044ae924ca4b66,0x9240225749329241,0x129434506708942a,0x490a9248549008dd,0x9b229a2c428b0504,0x4428a2bcf8a2a257] := by decide +kernel
theorem a9 : Q 72 [0x910c0000,0x8302180113804086,0x28a00000001dc080,0x1f780000025a8000,0x106180089c021851,0x40000012d4000083,0xc0044e010c28a90,0x4b5481bd28020208,0x900a2bf66c8a68a1,0xba8b00a28141000,0xa28a28ab20005124,0x94362402652d5249,0x44a24b6692402257] := by decide +kernel
theorem a10 : Q 80 [0xc,0x2804300000014,0x50040001450a8108,0x40833807f0000,0x68540005142a0da5,0x5415412d42882250,0x411202c00a2a0104,0xa82280001804b500,0xc04186002270096,0xa28a00000096a000,0x418600227008614,0x54904b5482257410,0x590410082c28a850,0x80006802006800,0x2000020000020000] := by decide +kernel
theorem a11 : Q 88 [0x41800,0x855ba8c004aba0,0xa28000000a08005,0xa00011a0034002d5,0x40005345a0001016,0xda28a43168428a12,0x49286c5aa494352b,0x96aa1aadd45428a4,0x30000004b5000020,0xc300113805b0a280,0x1500008d16800040,0x2aa8549148628b40,0xa05012d52481dd24,0x860801428920101b,0x8004000000080022] := by decide +kernel
theorem a12 : Q 96 [0x340aa9a699,0xb814134c9c134d34,0xd34d34d340000012,0xd400008b0c0044e0,0x10c28a00000096a0,0x4186002270096,0x145000c06020c001,0x80855ba8089c0128,0x9745628a92496b0d,0x8b54b54b586a5743,0x513a0a4b56ea10e2,0x8a43006545621000,0xb51a2db421c602d0,0x2d402a48a431750a,0x8b50a28a00000086,0x214ae1800024,0xe8a280000025a800,0x95c300004b5145] := by decide +kernel
theorem a13 : Q 104 [0x12d4,0x830c004aea00,0xa280000041800004,0xb5180089c0218514,0x12d40000830,0xc0044e020c28a11f,0x1b003510c0400a1,0x8f869a69b01a69,0xb029229024008ca4,0x1060000214a,0xdd46002270086145] := by decide +kernel
theorem a14 : Q 112 [0x1249286c5aa49435,0x2b96aa1a89d145a8,0xa290c0000020c000,0x42add460022700b,0x61454924a1b16a92,0x50d4ae5aa86a2741,0x55ba8a290c021800,0x800068020081a80,0x410a1249286a8900,0x11a92490a6a49451,0x6ab550544e82ab75,0x1452180200000020,0x4220000004b500,0x60022700b6145] := by decide +kernel
theorem a15 : Q 120 [0x4b5000006002270,0x861450000004b50,0x20c3001138043,0xa280000025a8000,0x106180089c021851,0x4000000280040011,0x8a0028886424484,0x5058910c00000000,0x855ba8c0044e01,0xc28a00000028200,0x16800046800d000b,0x5500014d16da000c,0x8168145218b42150] := by decide +kernel
theorem a16 : Q 128 [0x4928a24a24,0x8240295a4a248040,0x250d3427c225742a,0x4945124944804023,0x6486c91212242282,0xc4895cd44349250d,0x97361a0820d0603,0x4d35249214d4924a,0x1aa048246a492429,0xa9250d56eab550d5,0x6eb145a8a290e452,0x41529224228ca443] := by decide +kernel
theorem a17 : Q 136 [0x106000,0x2156ea300113804,0x30a2a4905ba496a9,0x250d812aa008052b,0x4928a20a20004023,0x52d4040408251249,0x9c9d2402dc0212,0x49286c0a96924940,0x4d0af08040235249,0x286853aa5ea9250d,0x4ae5aa86a274516a,0x28a434920974a009,0x250534d612a8052b] := by decide +kernel
theorem a18 : Q 144 [0x4924853524a,0x28b55aa82a274516,0xa28a434924a1b16a,0x92514596aa0a89d1,0x45a8a290c0000012,0xd40000830c0044e0,0x12c28a68a0584104,0x134c9cd34109f06c,0x341628a28a68541a,0x69a0b041341619e1,0x9c6c34521a348605,0x801450a82051451,0x451450cf042dc101,0x8e0cdc104cdc0c00,0x20a00069a040054,0x2019152415a9250,0xd142fd04aa0ad145] := by decide +kernel
theorem a19 : Q 152 [0x2416502b52d42,0x412a1010008052b3,0x4502c208209a64e6,0x9a08578361a0b145,0x14d342a0d34d0582,0x9a0b00600034521,0x8043000000140020,0xa285408400020,0x49617e64e037c000,0x1a1500014d0a8369,0x5505500801424925,0xd512011a28a0853,0x814504549b2cb228,0xa21069a64e28a2a4,0xcd34549804300000,0x28a00a290c0100,0x196406b81080001,0x442000c8a00069ac,0x2fcc9c4205761421] := by decide +kernel
theorem a20 : Q 160 [0x5eef629a29a29a1d,0xe29a4365915964d6,0x5e5c86290cd14d14,0x8643145145218a43,0x21deef629a29a29a,0x1ce29a4365915964,0xd159218a43145145,0x2190c51451486290,0xc863003018088098,0x9020009489161421,0x16811016cb510,0x212d016a56b20600,0x4430026245606,0x400242c2842000,0x885a0096816802,0x2012140228001009,0xa08208209a082082,0xb4002d0031c00a,0x8000028202a10f58] := by decide +kernel
theorem a21 : Q 168 [0x105d362,0x310f08f09a0cb630,0x221801312060,0x400242c298dc514,0x1061a68a56eace23,0x143dc510717e62a0,0xc4200000885a0096,0x8168022012144910,0x5e405760aec10ef3,0x370ff07e60a0c420,0xffd9dec5a19,0xb4b7c5a006590132,0xc804d417360209ab,0xb357666e233439cd,0xf99a8334d143dc13,0x4cdc504134cdc10e,0xf34d34d34d363dcd] := by decide +kernel
theorem a22 : Q 176 [0x30000022180130,0x180100090aa482a9,0x192451010000080,0x8a0520805,0xb140a0080400c000,0x88098918010009,0xb0a10800002202d,0x96a22d0044024c81,0x80000110c00980c0,0x800485421f2f62a] := by decide +kernel
theorem a23 : Q 184 [0x8000020020800,0x20002d08000240,0x887e00024e00,0xff08011f80a9367,0x2411409413743f41,0x2c10025e12424ea2,0xbda8904924a48922,0x929158b25144cc8a,0xd1447d0fd26445d9,0x659659819b596532,0xca0cda00c0000088,0x6004c0600400242a] := by decide +kernel
theorem a24 : Q 192 [0x8,0x2e9b09715715f09a,0xcb692157815ed24,0x2028b42410fd008,0x81451257b512082,0x2ae5b337347ce05,0x2330181401000000,0x440040000014f,0x88084010c8510000,0x51e210802201214,0x2002000004fe2] := by decide +kernel
theorem a25 : Q 200 [0x104065c,0xb666ff3920b24809,0x5b8231e08578a29e,0xfcc141a41240286,0xa48d5104820682d8,0x920b011870429c11,0x7f6451c1f9828346,0xa94b4900a0268bfa,0x9040d05b0300219,0x85dc000088600400,0x2428b7a49242bea2,0xbda8ea8a24103416,0xc482c9202bb0459c,0x109f144fc1098283] := by decide +kernel
theorem a26 : Q 208 [0x37ec9b11a29a80,0xaa8a28a20e6a1454,0x101450c6f04636e1,0x9e37e134196cd436,0xe91a28d78cf9a29a,0x29a66e34e68269a2,0xd4c840234534d345,0x141a09a6aa924867,0xd457b51d0a281208,0x1a105d3633e16e32,0xe134196d2432f020,0x10080412bda4821f,0xa0101028a2482490] := by decide +kernel
theorem a27 : Q 216 [0x9,0x19202bb0473c11d,0x7341fc1098283040,0x2a82683012d80473,0xc020c041628a0100,0x1145041041042a04,0x200010238e059c00,0x20a8540a2854235,0x852d40000,0x830c0044e010c28a,0x15d001a0001,0x2482090502490482,0x824904120a04824,0x10340840000110b4,0x12d02d004402428] := by decide +kernel
theorem a28 : Q 224 [0x1b6a34d,0x4d642011a29acb2,0xc8b4d34134d34d2d,0x9a08ef8228bf8268,0x26826a4c16593413,0x4134b709a9304532,0x784c9cd498269a69,0xb20bb88a28090cb3,0x20802499497e9964,0x1009002194,0xc00080c332c8a01b,0xacb2c8640a0d15,0x5405b45005bc0,0xaa021092ff32,0xc884274214085084,0x4200000885a00b65,0xa05a008804a03450,0x2828134d01035534,0x514514d00a340400] := by decide +kernel
theorem a29 : Q 232 [0x68a68141,0x409a68081aa9a28a,0x68a68051a0200480,0xc920256e09038241,0xe686f83f30506080,0x5504d3418096c024,0xe0106020b145008,0x8a282082082150,0x21108002047fc0c7,0x80004150a81450a8,0x46a068a0202c22b2,0xcb20814d34d141a8,0xd010020208268f79,0xa3ee286b9a3be6fc,0xcd418347bc0269a0,0x9a9365906806b2c8,0x2096cd34d34d030e,0x420001084421964,0xd498f38842150] := by decide +kernel
theorem a30 : Q 240 [0x12237a524,0x53513448492b0240,0x8de025a80808104a,0x249201393a4925ac,0x3622a1492d629aac,0xb282c455a28b115a,0x6a292d0090142412,0x49286a9aa411a924,0x90a6cd52494512a5,0x4162b4553550521a,0x4164869d4093aa28,0x15ed2080a6a49441,0x2092095ed24820c8] := by decide +kernel
theorem a31 : Q 248 [0x21000004,0x42d005b2d445a008,0x8049912434f4a033,0x672431452034500a,0x4d32734d0083493,0x4504d34036001035,0x5005145008149159,0x45029a69938a00b,0x80b08068a0140,0x9a64e69a01069268,0xa08a6806c00206aa,0x46f0083ef04000,0x12275658000106,0x180089c021851524,0x9286c5aa4945165a,0xa82a274516a28a43] := by decide +kernel
theorem a32 : Q 256 [0x5,0x4000018320802b20,0x1322826a4d0a08,0xa0b22b2c8153a851,0x4c9c534d34d14d04,0x301408101100022,0x40b22a760aca0404,0x920124084000024,0x24e8ac8010002099,0x180000110c009891,0x80100090b0a00600,0x15000030141000,0x8534d3cd34f5fb3,0x4fbc4200000885a0,0xb65a05a008804a0] := by decide +kernel
theorem a33 : Q 264 [0xa9249248255248,0x2c80340082c04652,0x412a9200d0020b01,0x1948241249204081,0x10b9a000010c0217,0x4680010c0640c012,0x10a43030a28a2800,0x4400000090000,0x1100001005400,0x95a0410500600001,0x5000030141000085] := by decide +kernel
theorem a34 : Q 272 [0x24214,0x480cc061b1212d4,0x92a524a10fa469ea,0x2fda40c8a2880b14,0x4824a0801104b413,0x4f07660820004800,0x44001a0015032580,0x84a4484004123784,0x81013c3a4920b206,0x80100ca37c1649b3] := by decide +kernel
theorem a35 : Q 280 [0x208a85648dc5,0x34f34f22f1450271,0x4582c92117c060a0,0xa8080e40182a201f,0x808202e7b22f2270,0x998f1c6422752990,0x294c04848400f352,0x9011382000382300,0xc024a8006010c0,0x2a9004a44a340009,0x880034002a064,0xb011211450016080,0x494054049411210] := by decide +kernel
theorem a36 : R 288 7 (p [0xa8000022a40000,0x8ac215000ebc4024,0x680a800001254000,0x44e0a80073e2012,0x4685400150000000,0x95215000e3c40248,0xd180030012540180,0x861800aa402191a,0x93a92d50a46ea12d,0x2752443f0d3c6be2,0x4a289d14502f8854,0x9249448151d49201,0x2412a90095410094]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 295 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x804,0x13413404f203b351,0xb9adbf3446680dfe,0x72334c66e26e229a,0x9a027040a680413,0x5266dec03e68a7b1,0x405e13558a631711,0x7117104d0410404f,0x21a082a2f00b9ae7,0x735cee6b3bfe7233,0x4c66e26e20829304,0xd34104d361a083eb,0x35866b0cd7e7b3fd,0x56698cdc4dc403e6,0x82017059499acb21,0x935964d35b269acd,0x65867b0dacc3600f,0xd84c36630de21bc,0x767b36456456454f,0x3b2290d9445d28ac,0x361b64361b1436d5,0xf1594437a515b32b,0x2cb2cb32b32cacb2,0xcb2ca2ce9589ecca,0xcb32caccb29b0501,0x822aaa371602a020,0xb34134d04d15a4e2,0xb49ddbe231400e2f,0xcc5318b8ac7d63ec,0x8ac8ace17322801d,0x915272a61c361b64,0x361bc2e0d8ac90c3,0x72b32b2ce9599596,0x5935dace6732cb2c,0xcac90e5673243665] := by decide +kernel
theorem a1 : Q 8 [0x6186002528030c3,0x20c30c3002150d,0xb07630c4a1996400,0x123283b00000,0x1230209048001234,0xa49014c3ba98244a,0xcb209248000c3000,0x25e8030c001061b0,0xc30012b80ec69911,0x8098665900860000,0x4080803425da5da,0x11a023a09a418a5b,0x92490114126011c1,0x83b92406023b9818,0x3b83b8cb20933d94,0x920b2093303076cb,0x32823b1d80150000,0x81168000402a0514,0x2a10283a9b7447e8,0xfdd09ba8394b724,0x92022830146523b7,0x5c9203018080e61d,0x8ae0ee32ab20ab3d,0x94920b20c0519876,0x9cf05995921b3810,0x18ec124515915234,0x501b9a2b22a6514c,0x8ac80bc56455b358,0xf8a6a428a2c44558,0x5045148628a290c5] := by decide +kernel
theorem a2 : Q 16 [0x4965aacb250594,0xa27d4abaf565964a,0x294a27d62faf7033,0xd66655eaf748d7b2,0x56658a52a1f410ec,0xcacca92492520ee2,0x2b220c749248148c,0x4564417e91494a51,0x59156fa5322cb311,0x528000c30c30097a,0xc30c3010618618,0x60143e894603b1a6,0x459676db62416e88,0x2bc14fb6c09fc3bc,0x97c08fc4cbe821d,0x88f2e965d9ecd915,0x915915c5ec8b2b28,0x8a07f940ee1b0db2,0x1b0d8ac86e564761,0xbd281bd995965966,0x595996556fb2cb2c,0xcaca2ce940ceccb2,0x817c0aec8ac8ace1,0x409ec8ac8a957952,0xae1b0db21b0de170,0x6c56650dcaccacb2,0x4b3eb2ccaccb2b24,0xb399659665665940,0x123283b0000,0x123020904800123,0x4a491894076cb291,0x47600006180094a,0x30020c3603002,0x14ae026180986659] := by decide +kernel
theorem a3 : Q 24 [0x4924808a0c1d82,0x8c0d78ec34f2480c,0x99183b80b329467a,0x3b91830183b05198,0x7619f6599411db32,0x8c30c30000097a30,0xc30c032e30c30c30,0xc78d32230011380,0x4306c37b6db12187,0x442fe177db60b7ec,0x117c4cbeb17df7e4,0xe47025e594000618,0x61b059c04bd030c3,0xc360af81061b009,0x5c09192230242b28,0x55d13e853d9676db,0x60a39213f4426e12,0xfd9a0fb049c23f87,0x7822e4cbee323265,0x87fa10707f83de5,0x940186000012f461,0x80000830246488c3,0x6012be8086659000,0x48ca4a000002,0x4604120902125c76,0x500123204b2c828c,0xac570065183bc6a0,0x39d0b28f5460,0xdf180000644a25c0,0xd7199959f44a0424,0xb665940850959665] := by decide +kernel
theorem a4 : Q 32 [0x425f5965aac,0xb0a2573409e849e8,0x48e842eb55ea11fc,0x11b9a22f9e8ed24a,0x2882fe826ea0a89d,0x1440af1454ab889c,0x43e217d7d107881c,0x3ffefbefa1cf518e,0xfd0bbfa12ff6597d,0x4abbe9c7728efd05,0x3cb2a55c0c00c300,0x25e8d8001c71061,0x80095c30c0912a87,0xd8d80860d86c6c1f,0x71860000025e8d83,0xde300f38d07630d8,0xc04186cd0700227,0x860d86c0000c30,0xc025e8036020c301,0x86012b80c86048c9,0x1199646180c00002,0x5e8c3094683b180c,0x3601bf106180089c,0x218361b01df0000,0x24075d40e780e3,0x80037e37a080c780,0x8f800123d9492002,0x464013e1b0d823b8,0x1b71860000004946,0x30c30d07630000de,0xc186002270086145] := by decide +kernel
theorem a5 : Q 40 [0x30,0xc30c058e341d8c36,0x484848e30030,0x106180089c021b66,0x57180d800484842,0xe00c300041860025,0x70c3024422bf15ba,0x8455f1b010ccb230,0xc361538c091aa456,0xa00d80c025a80001,0x6180089c0218514,0x6c025e8000c36,0x14f8106180c30095,0xc06430244a915eb2,0xc8c30c30246488c3,0x30d8121211f803,0x20c30011380430,0xa28048240048b495,0x46e000002460412,0x900024694920024,0x640965948c4452e9,0x57028f14389fc618,0x6a30c28ec013c09d,0xc0000b494688bc00,0x14061c04fc000e,0x71407080802dc571,0x78a9249253d1da49,0x240a4622b2226f48,0xa4a528ac8c8d2891,0x88ac8899d96622a5] := by decide +kernel
theorem a6 : Q 48 [0x1b6db123a74,0x473e397db61c7e1d,0xe1c3e047e265f719,0x1932fbcb1bfcb280,0x361bb8c000025e8d,0x86de30000106128d,0x32230012be8130cc,0xb23671afb22b22b2,0x2b248a3576459436,0x1b64361b143634f1,0x7321b95995965995,0x9259f59965659649,0x6732ccaccaccaccb,0x2deef6ce518d1c5c,0xc8ac8ac8a33f645a,0x5cb4b0de518cdc5c,0x1b0db21b0d8acca1,0xb959970cbd9cccb2,0xb32b2cb2ccb2b2cb,0x2ccaccacca92ce8c,0x9d6a925ec163aa97,0xed2d7be8c7d64bd4,0xbd8a7a95f656ccac,0xcb195cfb8c6476b9,0xf462eccacca92ce8,0xc3d649282c752bea,0x55d6f460eb249451,0xd4afac5f5efa03f5,0xee91af59959957a9,0x95147573e8b5d995,0x995259d17fad524a,0xb1d42f7f45debdf,0x45ceb249453d4afb,0xcb5efa2df6656655,0xea8cae7d16bb2999,0x59946c3003002774,0x849e0600077c4186,0x18618121469142cf,0x180089c021b6605f] := by decide +kernel
theorem a7 : Q 56 [0x447744,0x6f59119d24a117e2,0xf57abd5eaf60f7d2,0x8e0ed2becad65eac,0xb41a786e54ae5ea8,0x1b44e8a2f4361b95,0xa22bea44f5aa4925,0xd9eaa5fb4b5efa3,0xaf5e8b29aa349286,0xae7d95af543573ee,0x314f573ef2c5518a,0xa322390fc86fafa4,0x2f213907c7641720,0x7fbefbe901d47eca,0xc7ffe8c7fd9547ee,0x23071dca3bf45cf2,0xcb2b1b0fdc600000,0x4bd1b0fbc6128d3,0xec0000986180089,0xc0218516083e7914,0x529720f7c4894525,0x700e3c06c37011a7,0xa9ec8947628a72c3,0x61b93d4a5692ce8f,0x5d6a925058ea1e7f,0xa3c75efa3bf4920d,0xa5ee1c3acccaccab,0xd5195cfac5f8a3aa,0x1f796ccacca92ce8,0xedd6a925058eaa5f,0xb4b5efa3af5924a2,0x9ea57d95b32b32af,0x546573ee3195cfbc,0xb665665000186186,0x12f40186186020c,0x30c30c02570244a9,0x15bde58244ab6659] := by decide +kernel
theorem a8 : Q 64 [0x36db61f3e25,0xe1ebedb124cf2639,0x21e964bfc327c4a8,0xf5c461e4e470bfe5,0x956be92dd65ae257,0xac2cab4d514924a1,0xb355aa494516ab55,0x544e8a2d4514868,0x2c92882a5a443709,0x20a1430659414294,0x159253849574142c,0xb290582c944a3a12,0xa82c9251054b4885,0xe12095430145412a,0x8254516084c90591,0x4a5c842711451d80,0x90cb3012a7b2251d,0x8a28eb2cc8ea4957,0x154a856493e16492,0x167a08b2b24b8649,0x1e68b0d345a5917c,0xd20f814115c8e281,0xd381451467e28a28,0xa9334d1589e28bf3,0x1524b249322a4912,0x1d2d524a0aa7a910,0x5d20879e90e7d0a2,0xa095410bdc515244,0x87748fe924c8abdf,0x481ebd4928a7ab9f,0x478ebdf472ebd665,0x6655ea8cae7d4abc,0x53d5cfa2ef665665] := by decide +kernel
theorem a9 : Q 72 [0x2a00,0x1022d0000811681,0x4d16834146aed37e,0x945fd06ffa13f507,0x296c00a8000408b4,0x2015028a15081,0x46d2ea6dd11fa0d7,0x7426e84e52d9a68a,0xa314534534534a1e,0x2ba696e52d86d466,0x8a68a68a68be9aac,0xa1316535995967d6,0x65165345849668b2,0xca28b08ae8b0ca9c,0xf1618520b24892e8,0x2a5a44770a20950b,0x25ea494154742283,0xa180d9ef6825504a,0xdee56913fc2c9251,0x29e84aa41651054b,0x488de12412a86035,0xfbda095412b7b95a,0x4964928ca8e854b4,0x88ae124142860cb2,0x92505649ee152d05,0xa0a165918618618,0x6048247a4572487a,0x58c3000010618618,0x6048849de4e75c93,0x7c60022700866595,0xaea44f5924928a3a,0x9576569dc3b75859,0x4d51a4940d935d52,0xfda5a7543542ee31,0x47542ef2c5518aa3] := by decide +kernel
theorem a10 : Q 80 [0x1043028,0x42a00209a082818,0x9b0135766aecd11,0x8a13f3426684cd2d,0x884000016a04d04d,0x605a05a8140a3755,0xda6fd18ffa527f42,0x7e84d465b0480480,0x48009505a0101500,0x12832ca051a5374a,0xce959fad07a59eec,0xf767b80150000aa0,0x45a0025014540a36,0x97536e88fd093ba1,0x37427296d2482490,0x820898844dc59c0,0x8fc09c2d8a5b85b4,0x9529280ca552b549,0x2314a55228b0101a,0x6c06231d843c0613,0x94b60309802d0000,0x80542a0008101854,0xa685420507446e9,0x47f5077ba1375072,0x96e480b164924064,0x36480aec15d82230,0x4a1e2839c1098283] := by decide +kernel
theorem a11 : Q 88 [0x54000,0x2045a000100a8145,0xa840a35d4dba23f,0x465ee84dd09ca5bf,0x5fac5359a29a29a2,0x9a54f64d66b2c8ac,0xb268a43145218a28,0xa28abb4daafc4729,0x4de509ca8394b77b,0xbdb2a31486c8ac8a,0xc8a54765d1559696,0x1b55fa8ca7e286c3,0x6c86c362b2e86d59,0x5c8eccacb32ca537,0x6599656656596599,0x65c5965975986562,0x7b32ca0054001508,0x1168002a100a8145,0xa840a0ea6dd11fa,0x1677426ee6e52d80,0x15000081168002a1,0xa81450a840a0ea,0x6dd11fa15f7426eb,0x35e52da4a9494065,0x296a928a52851652,0xa03295294034d80c,0x463b0ab80c27296c,0x79b108000240550,0x341000551a9340a3,0x697446e8c9f5297b,0xa137426a32d80150,0x2045a00242a1540,0x515028da5d4dba23,0xf428ee84dd09ca5b] := by decide +kernel
theorem a12 : Q 96 [0x15fd,0x237d69b11961c6cf,0x834196cb682f5aed,0x76b31afe0d065b2d,0x9a08605000028257,0xf350269a6953cd34,0x55d8abb5988c51ab,0x8a131506296d2412,0x4132904226e2ce0d,0x3e60e20c365b85b0,0x5a000100a854001,0x2030a814d0a840a,0xe88dd2bbea34774,0x26ea0e52d9b05059,0xa295bd80f0514105,0x80f0abe69a68a9b7,0x1536eed7118a5471,0x467e2fcc54180150,0x8116800040854,0xa685420507536e9,0x59fd19bba1375072,0x96c14983ebf59a09,0xa09a0957cd3582cb,0x26b2c8269ac13413,0x4d5da6d4653f55f9,0x55d461351a0d465b] := by decide +kernel
theorem a13 : Q 104 [0x1209,0x4905137167037f1,0xc2f19ae296e16c42,0x40d040011a9,0x30a840a35d11ba3b,0x7d4b3ee84dd09a8c,0xb608218140000268,0x281341809abb3576,0x688c51d39a133426,0x696c4200000409a0,0x9ac001022d08146a,0xed37e8ebfd2cbfa1,0x3f426a32da482480,0x41211089b8b3838f,0x98385b14b70b6005,0x40002a8116800901,0x540515028da5d4db,0xa23f411ee84dd09c,0xa5b005a000100a80,0x408540a2854205,0x7446e963f51bbba,0x137507296c00a800,0x408b40002015028,0xa1508141d4dba94f,0xf46dee84dd41ca5b] := by decide +kernel
theorem a14 : Q 112 [0x15000,0x81168000402a051,0x42a10283a5bf7447,0xe87ddd09ba8394b6,0x540002045a0001,0x5402a05142a10283,0xa9b7447e87bdd09b,0xaad794b669a81645,0x34206b2c83414101,0x5362acc361e71706,0x2a0c52d8a5b491a1,0x248008869211370b,0x6f03bf307106296e,0x16d2480481a82410,0x8b383e785af98388,0x314b70b6010c0000,0x810020000976976,0x96683ae826906696,0xd2411a82b5214209,0x5482113707bf0b4f,0x3071061b2dc2da41,0x241234056c4dc0e3,0xc09c09c41b25b85b] := by decide +kernel
theorem a15 : Q 120 [0x800,0x401012ed2ed10b,0xd17fd04d66cd2da4,0x90291a82b5048211,0x37084f0bef307106,0x296e16c100835800,0x4c7e0a060255f8,0xc35766aecd20f98,0x9cbde684cd419a5b,0x4904ca4284821137,0x80f0c3f3071061b,0x2dc2dad5231ba317,0xa494313c09a2daf5,0x6c36abf9e8ee56b,0xd5eae57b0c3e1be5,0x7aa06e7ab98a7ab9,0xd84d28cc2e60fb4,0xc0f6f25ff2fb97bc,0xbce5dfe4b2fcf3c9,0x55c76ca72ebf2527,0xe79e477ef3cfbe97,0x3f9002a0001022d0,0x80540a2854205,0x74b8ee88fd1fbba,0x137507296c00a800,0x408b40002015028,0xa1508141d4dba23f,0x47dee84dd56bca5b] := by decide +kernel
theorem a16 : Q 128 [0x5a0000,0x40008003d612ed2,0xed297d119d04d20c,0xb65b00034b9ac078,0xbb5dacc8be67f09a,0xcb68d1e8d0e9d49,0x250cff1d45b5eadc,0xaf57ab95ec2d3ae6,0x7beaf506c36abf8e,0xa2bd50371d5cc51d,0x5086c26a10000004,0x804000050133b84,0xbb4457466f461741,0x348334b621068293,0x102667000408,0x842050d489e65f32,0xbea60fd427aa0c86,0x5b000063f1eb0800,0x10a092c24da223a3,0x1ba327a09a4196cb,0x60000200043d6004,0xbb4bb443f462f413,0x4832d96c00103400,0x2041323a5da21ba,0x303a09a09a418a5b] := by decide +kernel
theorem a17 : Q 136 [0x506800826,0x828104d061abb357,0x669b7c51479a1335,0x6696c0000000080,0x810126d2cd1b,0x5d0a1d04d20cd2d8,0x2100008106b0000,0x81043028a0860d05,0x1abb4d9b3cd8f289,0xfe509ca8394b66b7,0x64d0caa6a04026b0,0x28a295bc00051410,0x58a2b2bb5988d924,0xfb26bf6426ca0d92,0xd820d6e01a5c134d,0x40b01c186a6cd119,0xa6af24b89dcd099a,0x8334b66884320000,0x134d15026822bf9c,0x511b248f14d4e284,0xc5418a5b00006970,0x2d000408f5841,0x26d1a7d11dd1a3d0,0x4d20cb65b0000100,0x200801297d2ed11,0xbd1a1d04d20cb65b] := by decide +kernel
theorem a18 : Q 144 [0x632be,0xdb62d7da4b77167f,0x73c9cbd77e727c52,0xfdcf24bc4f28ea71,0xf38bea0054000234,0x5a00010168145218,0xb421505da6fd387f,0xa4b7f427ea0e52d8,0x150000811680004,0x2a05142a10283a9,0xb7447e92bdd09ba1,0x394b60805504d04d,0x801218041828a010,0x114504180826aec,0xd119a7076457e684,0xcd419a5b80b90070,0x149820c06437fc34,0xc8f0180c14506030,0x105c0417126bb498,0x8cdee6ef2538add2,0x61349a0c00a80005,0x5022d0000aa01502,0x8a1508146ba9b744,0x7e8a9dd09ba1394b,0x600540002045a000,0x100a81450a840a0e,0xa6dd11fa29f75c2e,0xea0e52d801500008,0x1018b40002015028,0xa1508d41d4dba23f,0x4dceeb3fdd41ca5b] := by decide +kernel
theorem a19 : Q 152 [0x542000b,0x4003d60008109769,0x4be89fe8f0e82690,0x65b2da40a0920824,0x120844dc59c163cc,0x1c418a5b85b0402a,0x8269a09b00243008,0x305140200228a083,0x104d5d9a2334efe,0xc93bcd099a8334b7,0x17200e029304060,0xc0643bbc34cef018,0xc14506030105c04,0x171269b74988cede,0x76727b939d27f349,0xa0d3a9d5aad72d56,0x593b09669a9e3a8a,0x337a4928a3a954ea,0x65994b253aa1b1d5,0xc51d508a5b84b6a,0x1069ac0269a0b208,0x4035964d34d3413,0x4d144629d7c364cf,0x14e7e284c5418a5b,0x4eae08a66704d49,0x82682682cb268268,0x26a4c134d3413526,0x90c4674f3a3935c,0x98e4339b90fe6434,0x1a32fa5aa7524a29,0xaa856a8361b94b26,0x96b55964ec258a43,0x39f9cdd6aa0b3550,0xc51d56b25bb4b6ad] := by decide +kernel
theorem a20 : Q 160 [0x618,0x12f46c30c30,0x946987630000130c,0x30011380430a2c92,0x4808a09335051948,0xedd72481b808ee68,0x3b80b2092acf6524,0x83012660519877cb,0x476ccac90d99412,0x49924907608a0933,0x5051948ed4df2132,0xec1808ee6040730,0xedd60b2092acf652,0x482cccc1267b3d1d,0x9e9c11db32b24366,0x5049240000001232,0x83b0000012302090,0x4802524800919024,0x12256590511d8ad2,0x59d23fad524a0b1d,0x54bf696bdf477eb2,0x49453d4afb2b5ee1,0x6facccaccabd5195,0xcfb8c51d50fbcb66,0x5665924901141266,0xa0a30f3e3b3cbc92,0x3011dcc08ee61df,0x2e0ee02c824cce7b,0x3d1db3011dcc08ed,0x9959959941249000,0x48ca0ec00000,0x48c0824120004ab2,0x9240048c81225199,0x65275d5aa5aa49d8,0x69abe3a4b469f493,0xa942dba8e92d3a8b,0xf7b878f4aa75436,0x3aa18a3aa114b6a1] := by decide +kernel
theorem a21 : Q 168 [0x8208a088a02,0x306020100920830,0x900300401241645,0x64024c9ea051912a,0xe00b2592482823b1,0x31a080c0aa9f5c50,0x41a8115267b70681,0x55145005040080ac,0x4f1451400e68a931,0x400012002405291d,0xbac0000048c08241,0x200048d29240048c,0x8120912927cf6590,0x511dad7d3e3acb65,0xaacb495694a2b249,0x250d94ad524a28b5,0x5aa82a274516a28a,0x4392491916024a9a,0x4924045808ed4d60,0x2038a294c8121145,0xf3f053459249246,0x4504773592406023,0xb9e823b948edd707,0x7016411dab3d9492,0xc04773d04073d1d,0x9e5c11db32b24366,0x504763b041822808,0xc10640402018410,0x601200600803cb04,0x36286c1047727a08,0x2039256043dfc924,0x4f6e0930f5e0c1d,0xc1dc90760c0661d8,0xae0ee021b0499eca,0x4906024cc0c1d823,0xb0dca1b0dcac1249] := by decide +kernel
theorem a22 : Q 176 [0x92490164024a99,0x28a8a6f92082692,0x404564fde01254f5,0x4a600900109a326b,0x20492480c0497302,0x398962b92404367,0xe70498ec5378edd7,0x97011412558eca4,0x906024cc0a3312f9,0x6092d995921b3282,0x4932492022823b9a,0x82038a6f1da9be49,0x11411dcf67a3b15,0xc1dc0450476acf65,0x2483011dcf4101cf,0x477cb0476ccac90d,0x99411d8ee4924045,0x499a828ca476eb9,0x2406023b98101cc3,0xb75c1dc059049567,0xb29241641267b3d1,0xdf2c11db32b24366,0x504926490fae1252,0x980c04f7e209a490,0x114024a9ea051529,0x8024004268b1f365,0x60492032023b1340,0x4062690109294c90,0x413401200213458f,0x9ac6f02480804949,0x4537c90413401212,0x22b27df0092a7aa,0x5202134645640924,0x600491320511349,0x2020125252990413,0x401200213414d140] := by decide +kernel
theorem a23 : Q 184 [0xa8000468b,0x4000202d028a4316,0x842a0bb4dfa807f4,0xf8fe84fd41ca5b10,0xdb63168000039168,0x30736d8c722d1c83,0xcccec639000e7906,0x391ca8391c86c0,0x23b1c88400000811,0x68341358002045a1,0x282ed37e8effd3f,0xffa13f506a32d92e,0xdb61b61b613580ed,0xb1f3cf3cf27ff998,0xedb6db7525db6d8,0xe5b4d653b524aaf0,0x10482b55ed051370,0xfef0f7f0271065b2,0xdc2da4155ea2f057,0x6bb599edc26832d9,0x6c0b400000800100,0x7ac25da5da52fa3,0xd7a09a4196cb6005,0x40002045a0001014,0x50a840a35d4dba23,0xf45bee84dd09ca5b] := by decide +kernel
theorem a24 : Q 192 [0xb0105814506322b,0x228841a28a69a69a,0xcf0c3683f64fceca,0xdd970fb263654cf,0x200d49145122850d,0xc054df0080b21b41,0xbc04a1a40628a281,0xb0d8c548ec8e8249,0x658240000048c0c0,0x492cb048b4720928,0x2f65824000954100,0x2465012390da09e,0x2441221000002015,0x6820008d4985420,0x507446e91ff540fb,0xa137506a32d92492,0x4db0aa482d125964,0xdbcaa4a07c164ab6,0xaa4d28ab692d968d,0x2cb54d140a482082,0x6c04160d90534534,0x2a0d0410411536e2,0xf0d940b8a7df1656,0x298c5533820aabc0,0xd9a8dcf6234079f5,0xc2663c71002a0900,0x408b40002015028,0xa1508141d693ba23,0xf4f9eefcdd41ca5b] := by decide +kernel
theorem a25 : Q 200 [0x492482,0x55249241b43ba492,0x4836944500680105,0x8081b4924924f3c1,0x6229595d6924906d,0xde94a96ca332a57,0x25a288ad2a73d965,0x6cc80d9952492952,0x433c16229595d692,0x52a41b51d5a509ad,0x946654ae4a58ccaa,0x5950becb2b66406c,0xca9249249e782c45,0x215e5427a49241b5,0x76b4a9cf52a5a95,0x19954b2a5994cb2b,0x66476cca00000180,0x4a5000000830c06c,0x4295c06010c3065,0x9914464880f8a032,0xd406027f750189,0x142ece02034b480c,0x5145163eca93d91d,0x345029208209b010,0x5836414d14d0a834,0x10410454db8bc365,0x8e29fbc570f8a63,0x154cf2288c04c020,0x2cc04a1a29006a28,0xa2450acc04072031,0x451465918a93d91d] := by decide +kernel
theorem a26 : Q 208 [0x93ce96c,0x92c2a94ac912e924,0xa1b2949e7492637a,0x893ce90cea0a50f4,0x4e8a24f38a2a79d2,0x4924966454924924,0x9e782a8ea095481a,0x241215c282a4924,0x9279d91524920da8,0x3b4acaeb52a4ee51,0x9952b929628eaf65,0x427b2ca9656406cc,0xa92482f5241b4164,0xa0249415994254,0x20b0103694a92412,0xa94a92447a0da51d,0xb24905900680105,0x8081b492412a924c,0xa51d0b24906d0590,0x6801058081b4924,0x14292482852090a0,0x249049cf0836c858,0x10da21d8df10fe0c,0xd80c361b48181b0,0x186c00dc0d9a0440,0xc0d8ec361b50021b,0x186c18886c36d5f] := by decide +kernel
theorem a27 : Q 216 [0x924,0x905ea49241b4a3a1,0x4d24920db216481,0xa02417a140da4924,0x9279e0b1d4a8f955,0x1e924906c5413945,0x6a549dca332a5725,0x2c51d5eca9cf6595,0x2cac80d995249249,0x3cf0588a56575a49,0x241b51d5a575a952,0xd946654ae4a58ca9,0x654e7b2cad9901b3,0x2a4924897412a922,0x1d05924924a382a8,0x884aa00d0020b013,0x66924906d28e8592,0x4904aa482c803400,0x82c04d9a49288254,0x7a482c801404924a,0x3f82b3284a841602,0x3292482d12888592,0x4928825520b200d0,0x20b010549248285,0x2411280485002482,0x24080b3285017059] := by decide +kernel
theorem a28 : Q 224 [0xd6db61b61b6,0x125bb6d8f9e79e79,0x28bccddb6db6dd75,0xb6d25da6bb400000,0x190010978e966911,0xe8269e9e944e1b51,0x3c557c165ee1ed14,0xe88756f98f1c7115,0x497ad86c359a1fc,0x2663c71000030100,0x60214890125402,0x52261a888d144fa2,0x1347151e203c400a,0x800000036249b749,0xb742348674134131,0x54ce924924b41544,0x42547a482c924925,0x1fc1599425500680,0x105808ca4924932a,0x3ab4a2b49249d7f0,0x551a547caeb52a5b,0x28cca95c968a22b4,0xa9cf6595b3203665] := by decide +kernel
theorem a29 : Q 232 [0x124914094,0x2493a02493a9049,0x140b2a3a92350482,0x988644a127524824,0x8a0436a2a3d00924,0xea70c8e5246a0905,0x3102851804dacb04,0x8000004439259609,0xa8e6728c7658e40,0x855039800e404808,0x8bf4bd04924936c2,0xa920b44944f93cf2,0xa9251f0592adaa93,0x4a2ada4b65a34b2d,0x50012000155e06cc,0x44f3f42348b74897,0x413463557a99d249,0xd49049d421482403,0x61249d4086d44524,0x6a0904036ca4ea49,0x2093a810da813482,0x40361246a0904036,0x2886db18b4000059,0x38110e6db18e45a3,0x99ca2bec63902154,0xe620390120200d8] := by decide +kernel
theorem a30 : Q 240 [0x48,0x68009aaaf557a3bc,0xd3404e69a29ec547,0xf84e46298c5c45c4,0x5c52491de92411b0,0x254c001f87b88f78,0x8e7813863c7198a0,0x423bc020020805d8,0x6c359a37c2663c71,0x88e792480a37c180,0xa3291dbae123b920,0xec180cc080e61dc1,0xd929978086c1567b,0x2924180c05198769,0xcf043600f0da8c37,0x2828a20921502100,0xaa801600015040,0x2a0c4682d034ba,0x9b774466b46bba13,0x7426935338000180,0x489000c040024a80,0x4a44c35171a22346,0x468e243c40788000,0x180480030100092a,0x129130d4519e888,0xd155a3890f101e29,0x248a49245ba893a9,0x2453a892281d9a8e,0x859246a0905310c8] := by decide +kernel
theorem a31 : Q 248 [0x12e1b,0x61b61b613580edb1,0xf36f36f28073580e,0xdb6db7525db6d8cd,0x769aeddb6d89551a,0x76da1c03c2bc2bc4,0xca8d389391c43749,0x24926d8552416892,0x8cf279e5524b7e0b,0x255b55269455b496,0x8d2aaf525aa5aa4e,0xeb019a8ed6a92492,0x1f012dbcd5249451,0x5a6b32d569a6b061,0x2d5a6a4920a10b24,0x9050a08650049049,0xcf40181604100000,0x80047b490f49,0x741346358cc5241,0xd2492524452a3b75,0xac3b490ed2054756,0x1da1da5949ea5725,0x144561da73c10dc4,0x56040608ec199820,0x826b34547f9a09a0,0x80e934d6a304d609,0xa8a73413fb9a0a3d,0xcd35826826826826,0x824b3590179a6b65,0x904d059b69a6b36d] := by decide +kernel
theorem a32 : Q 256 [0x54084,0x150a0058002a01,0x540302a11a0b4,0x1d4dbba2335a47dd,0x9bb9b49a99d2591,0x492296b244564524,0x9205445648a5948e,0xad928a22b22e4f05,0x98eac080c9c51235,0x108b4422d10c8496,0x5300010aa044e884,0xb2700dbf100024,0x430409d4ea49252,0x4452ab54eab53ab5,0x50826b50c7754ea4,0xa436bc452a945115,0x811622b444101a75,0x3a9249491d4aad53,0xaad4ead54209ad42,0x9d49486cf8ea5528,0xa3aa10458ea863a0,0x80f586d86d86d849,0x6edb63e6de6de4d8,0xe4b76db6db75d6db,0x497692ed4ea45229,0x244551d25a45d275,0x25aa151fea3a4b4e,0xa4916f101e6af892,0x8a214501bc750a92,0x5914922949ac4564,0x5249205445648a4a,0x131d5b251445645c,0x9e0b31d581019289] := by decide +kernel
theorem a33 : R 264 5 (p [0x4ea4925b554c3622,0x957524942b0aa3ab,0x3a2b4434b251fc64,0xe0f114aacb451158,0x584521ad85018a43,0x480480005000018,0xc00b08d37fa1,0x4a6de9497d293709,0x84e931a4d4cea94b,0x522b54a494065289,0xa714ad292f59248d,0x52944d31b5928fd6,0x58d84135a35a8c9b,0xde3a898a52953526,0x69af0af6db12aa34,0xa49f6da1cee15e46,0xbe2502e6ef469272,0x39d21edb6c4aa8d2,0x2bdb68700f0af0af,0x132a34e24e4710dd]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))) (A (A (A (s a25) (s a26)) (A (s a27) (s a28))) (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33)))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 269 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x34d14d001,0x340fc1340b80a68a,0x6e29a29a05c0dc2,0x826a4c504d499a2f,0x7fb00d829ec5118a,0x8e13558a6317117,0x117114d14d02e06e,0x14d345519a69a05c,0x504114d00d345ef,0xf601b05598ac3156,0x613558a631711711,0x7114d343383268a6,0x8a68028a19645340,0xb8d34d629a69ac53,0x4d35802c6586c88c,0x36136426c98d9c59,0xc59c414982682682,0x6aa4315826a4c060,0x8207e09a09a09aa8,0xc1341059a09a09a,0x9a05e09a9314516,0x43cd1403cd34d348,0x6e321b8f07c47f39,0x190cc643c48789a0,0x6e68a68a68a68a68,0x178a68138b29a29a,0xa314dc29a2a8c361,0xb0dcf78a1b143603,0xe28a28a28a2a8c56,0x19ee76b309aae766,0x39de33bc67788000,0x30c02400030c040,0x30c07a943e8c3008,0x2410d22897456cb,0x289ed111a2ab44c6,0x8e233c4e78deef6c,0xe518ac5cc8ac8ac8,0xb21ec8a430de518a,0xc5c1b0db21b0d8a1,0xb9ef159970ad9ccc,0xacb2cb2ccacb2cb2,0xccacb0cf7c5e2319,0x80b8cc2633318cf1,0x19e3fbfdb2a31526,0xc8ac8acc22aac8a0,0x1e1b99a8e2dc50d8,0x6d90d86e11550d8a,0xccacb3c90c56ccac,0xca438b7659959661,0x9599596598598596,0x5867be27118cc01c,0x66131998c6788cf1] := by decide +kernel
theorem a1 : Q 8 [0x124ea49286c,0x752abd492514752a,0x9d599653aa1b1d50,0xc51d16525a6c9623,0x3983b92c264bd6f1,0x996c961300618000,0x486180000806c2b,0x18122548a87d0571,0xb00122a1012d1944,0xf6888d109a21344c,0x633c4e788000c300,0x2400c30004030c0,0x250ba36158c09043,0x48a55d8d80911054,0x5c6888d155a38a26,0x397125e200d85630,0x90d856300001,0x846180092a04c2,0x3289ed1e1a39b465,0x6898c6789cf10042,0x108540468e4002,0x10a8080e498d8544,0x3832c88610a88423,0x57a214353debc379,0x837eb2bd737ae7b8,0xcf154d316eb2ca95,0x9680305580354aa5,0x2494018311492514,0x4a9468b1033c3628,0x6a4e901b0c06c301,0x88c26ab0198c8788,0xf1493a924a0b1d4,0xcebd492514f52ab,0xd4cb32af532cc757,0x3198ea85769b3988,0xce60be73c19cd063,0x32d9ccb692ce8ad5,0x2925058953ebad64,0x928a25ee15acc90d,0x99600d73e82baf53,0x2036600d73198a33,0x2b0cf673119cc13c,0xe6133998c6789cf1] := by decide +kernel
theorem a2 : Q 16 [0x410,0x55519478369b3314,0xd04d04d04a1c1e54,0x64fe0aa1b9982682,0x682682cf2cca6cb0,0x93b82a9b282ccac9,0xb282692f534d49ae,0xd36b3118cc9bc661,0x8e33098cd06332d9,0x3392f92b92792391,0xffa46e45febcc89c,0x87c85ce61320fa59,0x3d2de63fe3ee3de,0xf31e779bcde6f31d,0xf9d9cc26f3958ebc,0xade639e38e37ef31,0xb7198d78cc69de63,0x3ef3198cde788cbe,0x273199cc26f3e58c,0x7f2c661319cac61c,0x5fc5dc5bc59c57c5,0x5c53c51c4fc4dc4b,0xc49c47c45c43c41c,0x3fc3dc3bc39c37c3,0x5c33c31c2ff19184,0x783f85b85785384f,0x84b8030c00002430,0xc00004036158c091,0x2a457a36009092a0,0x6423289ed111a213,0x4426898c6789cf14,0x93a924a1b1d4aaf5,0x249451d4aa7532cc,0x75729d50d8ea5458,0x5d25a6c962339847,0x92c264b418ccb64b,0x98036158c000024,0x36158c0000410063,0xc004950108ca27b,0x44468e6d109a2631,0x9e273c4016800054,0x4211a14600004205,0x252636043832c88,0x61021085498a10d4,0xf7a88c6610fa84f5,0xcdeb9b19e200b400,0x210a88423428c002,0x10a8840a04a15128,0x659108544211a931,0x617754dea231983f,0xea13d737ae6c665b] := by decide +kernel
theorem a3 : Q 24 [0xaab09bbdb0ab,0xaae9b7f26ceac2a,0xc2a9afab2cb09abc,0x2ecaecabb4dacc46,0x39e37e130984c265,0xb2d801554d3c2a15,0x810aaa68e151,0xc800040d942a15cc,0xb21508141d4dbbc3,0x7736f31b77656ea0,0xc665b33f33765462,0xb22b22b22b2e8a65,0xe1b518a1b0db21b0,0xd8a1b32715566565,0x99652f7665659665,0x65d67965965d6615,0xda6d6623198d78cf,0x633418ccb6332df,0xafd6caaa331f1556,0x666290d915915914,0xc5c36aa8cc3c5543,0x790f3330714361b6,0x4361b1599612ff65,0x56656599652f7665,0x65965965769be171,0x18ccbbc6634e3309,0x8cd06332d8021000,0x842a210ac25ce8d1,0xc801510854421584,0xb7d0108559642aaa,0x353a214e8a0394b5,0xf54dea2379873ea1,0x3d737a84c665b555,0x84b3ed8558552c77,0x4aff92b756154abe,0x154a9ca7d5965765,0x7652975da6d66231,0x9f0df0984c26132d,0x96c00a8542a00010,0x2150a8e400020210,0xaa742a150cb21555,0x283a9b7446e84de,0x61aee84dd418ccb6,0x92d52494363a954a,0x349242a8ea553a99,0x653a8d25eb147542,0x4b4d92c46330cf25,0x84c96831996c9613] := by decide +kernel
theorem a4 : Q 32 [0xaaa79e15002a0001,0x21584f1c2a6ca15,0xaf200080540a285,0x420507536eacdd11,0xbcc79dd95ba839d9,0x6c08442001085404,0x68e40561011c3810,0x80d86c4211a210aa,0x74d950d537a88de6,0x25fa84f509ea832d,0x96c2aa9df8542a02,0xa000102390a85613,0xb70a9a75e151c80a,0xc202a805406c3615,0x54abc20507536eac,0xdd59bcc49dd09ba8,0x32d96c0108000544,0x215468e400152501,0x810855964420421,0x546a10a7443aa6f5,0x11bcc47f509ea83d,0x426332d8542a02a1,0x50000811c8544215,0x528547200542a4a3,0x7f01501b0d854205,0x7536eacdd59bcc4,0x5dd09bb80e5b2da3,0xa748e7d2494363a8,0xe5d1c7a470e9237f,0x355e51afa0d86e19,0x3ae514fa14d8eae6,0xb1d50aed36b3598,0xef88784f065b4196,0xcb65b2d8542a0084,0x2044a15108544,0x21513300006abc85,0x40a285420507536e,0xacdd11cec41dd09b,0xa839d96c01080042,0x15108551a3900084,0x2a210aa015ccb221,0xa884428d4e8953a,0x2cbaa6f511bcc71f,0x509ebadfa84c665b] := by decide +kernel
theorem a5 : Q 40 [0x4205a02a48,0xb53420380042150,0x1010865910846884,0x2a9d352694e93e86,0xabbd44645e2efa84,0xf509ea832d96c2a1,0x5108b42b0a4b8553,0xa2d002a02a480aa0,0x45a000100a81450a,0x840a0eaedd4dba23,0xf45bdd09ba8394b6,0x840015851a3900,0x210ac291e80840,0x8472cb2210210aa3,0x50853a2cbaa6f511,0xbcc59f509ea83d42,0x6332d8542a210a88,0x42a9d0a85408400a,0x85614e820ffc0015,0x80540a285420507,0x576eaedd119138af,0xba1377365b2da4ea,0xd52d524e9a6b751f,0xba4928a3a954ea65,0x98eae5d4874ea86c,0x752b1475424b4d92,0xc4643e2ae4bc192d,0x65b2d92cb60a3fa,0x3ba3782a8a8ce0aa,0x6c20da6c20aa0a2f,0x826a2b9a68268269,0xadd4373ef04d04d0,0x4d04d36f04514c5c,0xd2bf04d04a1cd357,0x6bb5daed66232171,0x4f0984c26832d96c,0x227844710810843f,0x486e15e472391,0xc8e51c78998e406c,0x3790e211c8842a8c,0x9c3728e420da0bb4,0xdbce63de63fef342,0xf7984de6832d96d0,0x9d07ed41740f407b,0x793ff3f73efe4d9f,0x951cccc1f9e79e4f,0x9e67c95bf2a399fa,0xa35da6c7dc7bcf7c,0xf5c261309a0cb65b] := by decide +kernel
theorem a6 : Q 48 [0x12401c901,0x34180c84b9203018,0xc8038cb20c06030,0x114114d7a7e6bd17,0x89c8cd798f2e5f9a,0xf135e57c916fc96b,0x6f0772480b209ce7,0xa09ce4cf9ce67e1c,0xce6b5f0e72480c04,0xe71e609ce3cce72b,0x87339ad3c3986c66,0x1b19c39c043609ce,0x271e673c41809ce3,0xcc139c799cf9609c,0xc36330d8cc363304,0xe67309acfacbac78,0xece6b0eafeaef135,0x6f1dab3c4ca6abf3,0x3eaaf33e73399cce,0x6a9f3b89aa39cd4f,0xe26fb398ad4de567,0x352f398cc6713527,0x919cd47ce78c8e26,0x338983b9cc1be265,0x339f2d45f971305f,0x198038cda63395c4,0xc26a1e1554420420,0x55028be113c00a8,0x8e9c08472210a88,0x42a9d054615067fe,0xb0a840a0ea6dd11b,0xaa0e4ce30ee84dd4,0x196cb613fc2a210a,0x8842a93dc2a15544,0x200013a084470210,0x2a805419bfac2a1,0x283ab37576eacc9,0x7c5fdd09ba832d96,0xc422116aa2d0a884,0x42b53515c2138108,0x5400101086591088,0x442154e9a934ef4e,0x710846a1aaef5119,0x2b927ea9bfa84f54,0x196cb70a0fab6c30,0xab0aa73f0c26eeaa,0x8e676ab0c3aa6ba6,0x7c259eaeb3376d59,0x88c91c8fd31d2fc2,0x61309a0cb65b16f2,0x96e1516c295e1516,0x50a802d540011a2d,0x80b40a290c5a,0x10a87abb5da6fde1,0xfa46fecafd41ca5b] := by decide +kernel
theorem a7 : Q 56 [0xa6977576,0x901a4c074bbebb48,0xd2603a631dd75fa,0xa35180fd5ef01ba0,0x37406438b7619edf,0x6bce1309becc6d3c,0x5f78c1219145200c,0x48945042050dc040,0x6a7b2280c5140dc9,0xea5c827b05660aa7,0x838304c719f88388,0x38a5df49d4925175,0xe3a973d7ab2f525e,0xc4bd41b0dcf7af54,0xdc75731475433d0,0xdcabb4d9ce63ce6a,0x8e73099cd065b2d9,0xccb6150a80150000,0x8104f31b0a85610a,0x8842aa50a8279000,0x80540a285420507,0x4f6eacdd11bcd4fd,0xd95ba639de292cee,0x4d52925058eab553,0xebad64928a7a9564,0x86ccabd5198e80e3,0x31d5ccf5995867b3,0x9f0ce6b4e73959cf,0x119e273c76db6255,0x469db68700f615e2,0x6547d5c726145d8d,0x80c86533d94c4613,0x5594f169e2fbc525,0x9dc9aa524bd82c75,0x5aa9f5d6b254a5ec,0x53d4ab2436658cc7,0x407191dc75733d66,0x5619ece7c339a979,0xce5673c46789cf14,0x93a924a1b1d4aaf5,0x249451d4aa7532ca,0x7543628ea863a2ca,0x4b4d92c467352725,0x84c96831996c9613] := by decide +kernel
theorem a8 : Q 64 [0x1b6db43807b6d895,0x5968d31bd93c4a8d,0x17589c9c8e0190ca,0x62329b0f84c26533,0x1b4f1c7fc5059251,0x4a424e8490430159,0x4a25056585d4742e,0x504cc61ce1c58f92,0xb92b8630de331482,0xc164a251d0954164,0x928a3a12a42410c0,0xd1528821630e30e7,0xe2c3c95cf1f6719,0x8c109920b2290062,0x28a0240acc04a9ec,0x8a031451991d4b90,0x4f60f0c157f07060,0x98c3788388388aa5,0x40b26b0b2490b3d0,0x52ac1e19541161a6,0x826a4c2eb8228541,0xa28b21e28a69a69a,0x28a2807b2c36586b,0x311b2aeec84d931b,0x38b38a49d54aa524,0xec357a924a28ea55,0x3a99653aa1b1d50c,0x51d50c74595d6072,0x5b0c962339ab792c,0x264b418ccb64b2d8,0xb795ff0a82798d8b,0x42b08b4421552854,0x4aa00011a2d000,0x80b40a290c5a10a,0x87abb5de83fbc3f5,0x59fd95fa6394b6a9,0xd5d6b54924a1b3d5,0x6af5d75af45219aa,0x349286cf572bd50d,0x9e92e29eae67a2a8,0xd867b39ad79cd7dc,0xe72b3998e7789cf1] := by decide +kernel
theorem a9 : Q 72 [0x1946e3e1,0x5000940717428554,0x6eb1800250036190,0x1b3288614cca04a9,0x995965867b5988c6,0x6cde33098cf119e2,0x33c524e1f3b70752,0xa49252df19833537,0xe339bf4dff3b6f75,0x3b4924a33d419a09,0x8cc26866336ef433,0xd8cc363343349da,0x606c668663369a43,0x38a0cd0cc671fe1b,0xda198cc261b1986,0xc66dcedbedaf28cd,0xb3db1f7fdafc6728,0xcca6d6f37ed5f37e,0xd4ed3e3369768f9d,0xb43cec66fb67f15b,0x3b84c66cde3319b4,0xe1633198cc9bc673,0xef0b198cc21c6633,0x1994c671feccf1fe,0x33198cc26cbe337d,0x8cc2692492294911,0x5924914815115928,0xe80d2a64a622b022,0xc4510c16e30588c1,0x6ab05e32e26bc417,0x8a41649307a09521,0x45177c0592a524a0,0xaa3a1728606ded28,0x82fdc3dce1c6578b,0x3f2570c78e3314a9,0xb24944a7a12a905,0x94412a42482181b7,0xb4a20bf7263e30e4,0xc7c59792b863c719,0x8a4964928ca8e84a,0xa548490430359492,0x82b2c9ea3a172944,0x13318738716fe323,0xc95c3186f198aa75,0x75ac9249451d4aa7,0x764d614866a8d24a,0x6d8fe3a954ea86c,0x74071475431d1546,0x4be192d6dd8dd8bc,0x972b2598e77892f1] := by decide +kernel
theorem a10 : Q 80 [0x55587,0x585585576987d855,0x85501d30bafd8546,0x3f49fe185d84064,0x3619edf6e7e1309b,0xecc6d3c5f7880300,0x1080006c0c206c,0x680023599423da,0x11a6a74134134635,0x8c67e204a0018003,0xd03012801cdc06c0,0xa80001840d80010,0x8f69669669a7d04d,0x18d6319f88000c00,0xa8180019002a000,0x36061036000423d,0xa59a59a69741356c,0xeb18cfc401080001,0x80000210086c000,0x1a000db28f69669a,0x3d04d18d62b18cfc,0x5cbe0a03943e9c9e,0x6c070361b003700,0x7010d86e7bc36080,0xc06e50d9a086d06c,0x540361b0e33dc67d,0xae33da1e33e83e33,0xcc719f8c67e319f8,0x80328f2615000024,0x3d0a1551bac60000,0x361901b32894054,0x94cca04a99659619,0xed662319b778cc26,0x33c46788cf1db6d8,0x9551a76da1c03d85,0x789951f49dc98636,0x8ba032194cf65311,0x84d5653c5a78bef1] := by decide +kernel
theorem a11 : Q 88 [0xa90,0xdd630000000a028f,0x64c614066a8c0000,0xddf46ccc28c05494,0x2a8c0b501455988e,0x76e0eeeeedf3b09c,0xecc73bc6778edb6d,0xe01edb625565a34,0xb2f38fe25468ea51,0xe4e4700c86531194,0xdd9c26132998da78,0xe3fe200c00010108,0xc232003400055,0x7a35994261a11a6d,0x74134134635886f1,0xc060000aa000c,0x2015000c20a0,0x4261a61a11a6cf,0x41359b58b3880090,0x420000900b20,0xd0028cca8f684,0x69b1d04d18d62b10,0xde2243c026abe360,0x2aa801514075f009,0x8400023463b8000a,0x1f0243c0a2c87871,0x7085287425be39e3,0x9e39d662396f6bf0,0x984e5bcc72df32e0,0xa80000a800001b,0x2a206c00000db2,0x423da59a6ff4e,0xae8268c6b18cfc42,0xa43758d40000031d,0xd1a1470bac7a280c,0xd51800001b3428c0,0x54942a8c051a028a,0xc33dcedbddd3dd1e,0x76139d98e778cef1] := by decide +kernel
theorem a12 : Q 96 [0x2492495,0x5556364c6e905924,0xc24ab1b263693255,0x9691d94ba4c874a4,0xf17933de4c461355,0xb4f1c9e344f89249,0x24aaaaa4c6e90592,0x4c24aa4c6dd255e4,0xd5e995d21d203c5e,0x4cf7931184d5714f,0x8e4f169e204a00c0,0x6000800000002000,0x454c34c34234134,0x1346358b38800002,0x1000000048190000,0x40448f6966826826,0x8c6b158838edb6c4,0xaa8d3b6d0e77615e,0x2790574652723886,0x43299eca62309aac,0xa6638a7c5a788006,0xebe02a0072f0,0x300a800001468503,0x97b000211ed08d3,0xc3a6e741346358e3,0x880a81800000d800,0xc00015000184bd8,0x109669869669b7,0xd04d18d63c3f8800,0x600000428d015000,0x184640000155e856,0x650002130d08d387,0xa77f4134635886f1] := by decide +kernel
theorem a13 : Q 104 [0x6036030242,0x450030c060200128,0x4618122135bcfa45,0x2b4c6c0252260a8b,0xd111a2134426884,0xf1c4978edb12aa34,0xed8578570e01e265,0x47d2c72618da2ec6,0xc0643299eca62309,0xaaca78b4f17de215,0x562dc6182a3054d0,0x18c150000a854940,0x8002a01a00717429,0x5f80aa341669a937,0x586eb0dd1184d56e,0xe2ee243c5248a491,0x4a524a4922902a22,0xb2523b11592a64a6,0x22b022c4510d1797,0x5b8c162305c8c17,0x8cb89af105e2a9a5,0xd6b2ca95953006b2,0x49254c06524a4953,0x145058ad8682e256,0x1a9301b0c067b01f,0xc76ab01e243c407,0x88d9e3c618000601,0x2108d00630d80c04,0x24ad255e012913,0xd44f68acd159a2a,0xb471c7101e3b6db0,0xac9551a768700f13,0x2a3e953930c6d176,0x36032194cf653118,0x4d5653c5a78bef11,0x800084004855416,0x80211a10400091ea,0x853e0420910a8e82,0x282038eea7bd5661,0x355eb8eb8eb89af1] := by decide +kernel
theorem a14 : Q 112 [0x6,0xc01c924061a080c4,0xc69af7e6828114d0,0xda1f5d74f5e81a6,0x8179a0d545718ae3,0x16c9c272314c62e2,0x2e22e2a9a5d6b2ca,0x95968035a00d52a9,0xa5249401831149d4,0x953144a951c9e25c,0xf8a28681380d8603,0x6180e63c26ab0198,0xf1c4078a7b74b3a2,0xb54a4947af8953eb,0xad64efa92f628955,0xee15ac1b5186e580,0x35cfa0aebd75d6a0,0x6e00d7314503603e,0xc33d9ce63ce6f4e7,0x3099ccc78e273c40,0x6180012030c300,0x4e40c004a174618,0x120d6914ad31b010,0x82a27b4446884d10,0x9a26319e24bc76db,0xaf12aa34ed857a1,0xc03d85789951f4b9,0xc9c8e0190ca67b29,0x88c26ab29e6da78b,0xef1db6d89551a76c,0x2bd0e01ec2bc4ca8,0xfa5be4e4700c8653,0x3d94c46135594ed9,0xda78bef124924955,0x556364d20b249849,0x56364a4c95655636,0x4d23b2d756364a4c,0x874ab933de4c4613,0x55b4f1c9e6e89f12,0x49249555549a4164,0x93092a92e92af20a,0xeac6c9a6556364ba,0x43a49c99ef262309,0xaae29f1c9e7bb4f1] := by decide +kernel
theorem a15 : Q 120 [0x5a008,0x40840561505a0084,0xd080ac316ea0840,0x3eba874e000802,0x282039a9ef57e709,0xaaf531eb8eb89af1,0xaab16e30c151861,0x85600c60aaa0000,0x12121080150200a8,0x1239701086bac37,0x586eacc26ab74c6e,0xe203c40168000021,0x505a0003db543870,0x2102184086175a8e,0x800200b2092e7a7b,0x984fd09fa63f71f,0x7199e2210000000a,0xa82d004208108000,0xf5437f0012100450,0x407353deab309aaf,0x5b67d71d7135e200,0x840004200b400042,0x60001280891ed,0x2cd3efa09a31ac56,0x20e21f5c0ce8ac2a,0x2415f5d63087,0xd007a0403dc2b184,0x2258035e8f402425,0xc80840db0cf67359,0x9cdf3ce6133998f1,0xc4e788000c300024,0x6186005a2018010,0xa508c30242a9150d,0x31b01082a27b4446,0x884d109a263d719d,0xe30972401826bdf8,0x3019493097240182,0x6833420ca406eb80,0x380b9783177c18f6,0xe0c060301140dc10,0x18a6b3d9adf1c272,0x33598f1c4d789af1] := by decide +kernel
theorem a16 : Q 128 [0x6db6c4aa8d2,0xcbdb68700f6797c4,0xca8fac0e4e4700c8,0x6537194c47f39194,0xcc6d3c5f78d34bb4,0xbb480d2603a5da5d,0xa407480e975d7e90,0xe501fabfe037406e,0x80c8716ec33dbedf,0xfc26ab7d98da78be,0xf1000c30c0008940,0xc3000403001285d,0x18604835a452b4c6,0xc0420a89ed111a21,0x34426898c67892f1,0x249249555549a416,0x4c6392aaaa934aaa,0xf20aea93492d58da,0xaecb4ab933de4c47,0x34efee1309e4cc73,0xef8edb6c4aa8d3b6,0xd0e01ecf1f89951f,0x4efc9c8e0190ca6f,0xde531184d565331b,0x4f17de3b6db12aa3,0x4edb0ae1c03d8578,0x9951f4edc9c8e019,0xca67b2988c26ab2,0x9d1fb4f17de22100,0x242a8d168021,0x308461408400e6e,0x91ea0d9d7800919,0x145518a0315dd4f,0x7aacc26abd4c7ae3,0xae33bc4018600001,0x2186180180806c2b,0x1812324461b00125,0x40423289ed111a21,0x34426898c6789cf1] := by decide +kernel
theorem a17 : Q 136 [0xd85630d80180b5,0x21860000201b0ac6,0x489522a1f521c60,0x9092a0211944f68,0x88d18374426898c6,0x789cf1db6d89551a,0x597b6d0e77615e27,0x948746527239d219,0x4cf65311e17aaca6,0x638a7c5a788842a2,0x10a9a030a8540000,0x5494080000680a80,0x243d0a8fe02069a9,0x37586eb0dd82f09a,0xadd31bb890f10a85,0x460a8000090842a2,0x10a8842b00615182,0xa30c210ac018c150,0x248ee0210d74f6e,0xacdd82709aadd31b,0xb880f15558558558,0x5576985585585501,0xab0c5bcb0ca03951,0xbe185d840643619e,0xe07e05c26ab6998d,0xa78b4f1180186180,0x484801860008060,0x2b9284618121556,0x369150d31b010145,0x4586888d109a2134,0x4c7ae38e21518600,0x63400a802106bdf8,0x484085400ebe,0x983d17c040d340fd,0xd3dba237603c26ab,0x74c6ee38e200d856,0x30d801804ad18600,0x201b0ac6048952,0x2a1f415c60024542,0x211944f6888d180,0x74426898c6789cf1] := by decide +kernel
theorem a18 : Q 144 [0x4200000,0x541215505a00840c,0x21181021000247aa,0x27b8009190045040,0x71dd4f7aacc26abd,0x4c7ae3ae26bc42a0,0x65456150000ac209,0x4085558b7180002a,0x9340c2518634060,0x9ac1ac054557a652,0x9c2a1540d499a6b7,0x586e88dd8670984d,0xd31bb8a8f1263649,0x2cb2555552690593,0xbe4aa4aa4a4c956,0xabd525264b85e7d5,0x7585d27dd57271cf,0x9311c2bc2784c279,0x331ccbccb924931b,0x255555269059318e,0x4aa4aa4d24abc82b,0xaa4d24b5636abb2d,0x2ae4f41f26239a78,0x470984f26639f72d,0xedb6c2b255469db6,0x15c3807b0af132a3,0xea4b930a2e80c865,0x33d94c46135594f1,0x69e2fbc76db62554,0x69db68700f615e26,0x547d48f272380643,0x299eca62309aaca6,0x6369e2fbc4018618,0x180486180000806,0xc2b18123d48af46c,0x4950108ca27b44,0x46884d109a26319e,0x273c46006c30d856,0x3004848a00618600,0x4030c02508d85630,0x24426b83f48a5698,0xd808415161a22344,0x26884d1cde3892f1] := by decide +kernel
theorem a19 : R 152 1 (p [0x8a25329a35345,0x144a74bb01e0b018,0x2ca77345129a28ea,0xfce89adf1d10594e,0xe6894d1a5e1c16ca,0xea0e0b29a22ba510,0x5a20b29a28b35823,0x92f145166b7dd2cb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 153 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x4b,0xe4ae49e2b24723ff,0x5d646febcc8bc89c,0x87ce642fe907bcd8,0x1c81c7fde62b79bc,0xde6f31f79d9cc7bd,0xe63cef31df458ebb,0xcc19c66d319807bc,0xc73de633199cc71c,0x6fce6333983fbcc1,0x7ce609e33007619e,0xd7bf8636e35f2b95,0xe263c71c711a719f,0x19718f18717f1771,0x6f16715f15714f14,0x713f13712f12711f,0x11710f1070ff0f70,0xef0e70df0d70cf0c,0x70bf09f0875da6d6,0x6230b70af0984c26,0x832d96c924924925,0x585565922ba40649,0x2493692ab2c9159a,0xc925964aa3355964,0x853d27309fb516cb,0xa6d35cb494c96a0e,0xeb3dbac461355bac,0xc699f8baf159fc76,0xdb22f0af22f130a2,0xeed917857917adc4,0xbd9a7825f34f1233,0x8f446610e4b7de4,0x5da8b65eba596a67,0xba988c26aba9e353,0xc533f14cfc514514,0x514697416030594d,0x115a28a28ea89ad1,0x594d115a2534691,0x982ce60fe0b29a20,0xef4ea4b4594cd728,0x2ca7ab4ee67bb988,0xc26abb9ab3a67e2b,0x3f8dcf1db6c8bc2b,0xd89851776c8bc2bd,0xadc4bd81bf033e50,0x7c48cd17982fdafb,0xc8bb712d165325cb,0x5371d4ed72b91d4f,0x1a998d33f1717c40,0x6032580c96033590,0xcd6033594c060ae4,0xb0192c066b019ac0,0x66b7d80c564b7d9c,0xe5199ace609e6b29,0x9cc11cd729ac966b,0x2992d172b4df6c33,0xdacfdac26ab59f31,0xa67e2b3f8acfe207,0xe06e05e4394872a2,0xc862b948604f290d,0x45e76d1f2b47ced1,0x64315cec873b01f2,0x1cad3198cc05c660,0x1f28ce519803ca8b,0x95172cb2cb2b4df6,0xc33dacc461355a67,0x98d33f14cfc533f1] := by decide +kernel
theorem a1 : Q 8 [0xcf1c064b01,0x92c066b3bf3580cd,0x653019db92de9c06,0x4b01becd603018ad,0x65c96fb39ceca5cd,0x6731ef3594ce675e,0x6b259ac966b2992d,0x166b9d80f9adf73b,0x69b8cf6b3f6b09c8,0xd67cc78e2b3f8acf,0xe3857857b6db12aa,0x34e3a7c2bc8bc2b8,0x5a7857b6d0e018ad,0x65f303e26768bcc7,0x9c9c8e0190ca67b2,0x9acca62395aaca66,0x380fc601f1db6c8b,0xc2bc8bc2b459cf93,0xa2eed9178579178,0x568b397b712f6158,0xac919a2f30df2597,0x9a6894f28392cbb5,0x9dda671e894f5677,0x50738725cb533dd4,0xc461355d4f3753c5,0x33f1717c4562b37f,0x15a2c566eecb36f3,0x6735f459aba2c566,0x9e68e2b7db03b4c9,0xfc99c73c35d96d33,0x3f29a8399bbeda6c,0x33dacc461355e38e,0x38e38ed857857b6c,0x4997a3ee15e15edb,0x193e39e25a7825d1,0x7de067c2b1592334,0x5e619e4e471cc66c,0x33dacc46130984c2,0x61331e38e3892492,0x4924ab0aacb24574,0x90c924926d255659,0x22b9d924b4c919b2,0xbbd3d2330c754955,0x964a2e926596929c,0xad350731f619ed66,0x2309aad33cc699f8,0xa67e299f898b9879,0x838acbfcbde57597,0x7ca332e72df5cf2d,0x719ca59ec0e58e57,0xf3b1595b9578cca9,0xca7e7652f3b19947,0xa2ca1c6612e337d8,0xcc03c664fe3319b2,0xbbd38cc6617e3319,0x8478cc663319b0cf,0x6b31193b93784c27,0x898f1c71c5145145,0x14692182c060b29a,0x22b45145135a26b4,0x4165344568933a34,0x8cce638e37f4a20b,0x44165345166b9416,0x5395a6e371acc461,0x355e263c71c71c71] := by decide +kernel
theorem a2 : Q 16 [0x2,0x28a35345144a74ba,0x375b2d145147544,0xd6882ca688ad1367,0x4691982ce642e0b2,0x9a288f4a20b44165,0x345166b941653d5a,0x65343fb9b8ee6230,0x9c8ee663c71c71b9,0xe34bad81d0de915b,0xa85f4badd45d22b0,0x1b4e915d34bb4bb4,0x80d260375b2dda5d,0xa407480e974d7fd2,0x1ca03f483c06e80d,0xd0190d45df6c3619,0xedf7c395aadf6636,0x9e2fbc7645ed9178,0x57b130a2ee15a2f6,0xb4fbf12de9f645e2,0x4add17989be45e15,0x92cb8595d129bace,0xec0e84e4e4712e77,0x533dd4c461309d4c,0x275331e38b8be385,0x62b41fc2bc2bdb6c,0x4aa8d38568b417c2,0xb8503f0ac06fbc2b,0xc2b45ec2b8700f63,0x57c4957a2f312f27,0x23806d1e533d94d6,0x6535984d565331e3,0x8c03e3b6db0af22f,0xac9851776c2b45d,0xb897b22f645e4072,0x4668bcc49c9c8b47,0x12cbc8b44a79164b,0x96a67ba988c26aba,0x998ea78a67e2e2f8,0xe15e15ec2bdb6255,0x469c8bc2b85a7856,0x37de15ec2bc2b45,0xc27cf806fbd85789,0x2a745e623e4e4700,0xda3ca67b29acca6b,0x309aaca6f8f8e300,0xf8c27ff0db0db0db,0xdacb84fdf501da7,0xdf0db09f3c22b507,0x35c369a3993da53f,0x6b2cf7cf5cd63ee2,0x2f6db6b2ed45eb69,0xae766b7d92d41d86,0x7b59acc26abc4c78,0xe38e38e3857857b6,0xdb12aa34e3cfc2bc,0x8bc2b01bef0af6da,0x115a8380f615e267,0x68cec43c9c8e0190,0xca67b29acca62309,0xaaca66380fc603f1] := by decide +kernel
theorem a3 : Q 24 [0x30ac57917b61592,0xaa27a34ec2bda13f,0xfc033c7d91785791,0x78564b2d568744a7,0x4b03e15e24c5d125,0xf1a7272380607e53,0x3d94c46534c709aa,0xca663c71c71c8bc2,0xbc8bc2b852ff0ac0,0x6fbc2bc2b15edb12,0xcb551a722f6c2b87,0xf615e24c3d1257,0x19f272380606e535,0x994d86535984d565,0x331e38e38e45ec2b,0x45ec4a93c28d4ddd,0xb22f0af6b712f637,0xfc4977a246e2ff91,0x78564b2e16774b74,0xaf44a6eb3bb03a53,0x9391c4b02fa9b0ea,0x6230984ea613a998,0xf1c71c70af0af0ad,0x1693f8564b4d575a,0x2fba5d7b615a2f61,0x592aa34edb43807b,0xaf132a3e8bb9391,0xc032194d86533d94,0xc46135594cc78e38,0xe3b6d8568b26145d,0xdb6c8bc2b45a4bdb,0x897b22f645e48f24,0x668bcc5bc9c8b471,0x2cbb5a6894f55072,0x5cb533dd4c461355,0xd4cc753c533f1717,0xc70af0af243e1592,0xcbc2b45f7857857b,0x615e15a2c965aa89,0x4e9db0af43807b0a,0xf125ce89178b3939,0x1c032194d8653619,0x4c46135594f378e3,0x8e2492cb2549c924,0x965c3d365d203249,0x249b49559648acd6,0x492cb2552df55964,0xa3fd244e2bea92ab,0x2c945d249ae5a4a6,0x4b29a83a3bbacf6e,0xb1184d56eb31e38b,0xaf1c71551bd19d17,0xd515c28aeabae145,0xaa2b21bed515aa89,0xeac2ac2ac3d365ba,0x938558558553bf56,0x136f32f8573cb5c8,0x643e2af0c2ec2432,0x1813b0d86c361acc,0x461355e263c71c71] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 32 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x3fc7b8ef1ce37c6,0xb8cf18e2fc5b8af1,0x4e27c4b88f10e1fc,0x3b86f0ce17c2b84f,0x8e0fc1b82f04e07,0xc0b80f00ec33dacc,0x461355e263c71c71]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17298888096424262673 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_128084__k13

open PEqualNP.Outside.V_meta_128084__k13 in
theorem PEqualNP.Outside.V_meta_128084__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17298888096424262673 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17298888096424262673 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
