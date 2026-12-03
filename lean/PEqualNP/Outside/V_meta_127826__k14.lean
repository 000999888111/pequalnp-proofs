import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127826__k14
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
def target : Nat := 1528258993311474272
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
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 9 u).words 31 (rootState 9 u).bin = true := by
      change Matrix.binateCliqueM roots 31 9 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 32) (xs := [33, 37, 39]) run (by decide +kernel)
    have two : successiveDrops target 32 [33, 37, 39] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0xb) (L 0x57) (L 0xe7) (L 0x3251c0) (L 0x27961c0) (L 0xd9) (L 0x1e71d54) (L 0x1d90418)) (N (L 0x33) (L 0x193) (L 0x1248a0) (L 0x1755470) (L 0x85) (L 0x1755180) (L 0x2ba8a68) (L 0x23a61c0)) (N (L 0x93) (L 0x1e61924) (L 0x19a6388) (L 0x1660824) (L 0x718080) (L 0x3994718) (L 0x39a6380) (L 0x37d7188)) (N (L 0x3b) (L 0x163) (L 0xaa8b24) (L 0x824114) (L 0xcd) (L 0x1cb) (L 0x714080) (L 0x3dd7180)) (N (L 0x2f) (L 0x1d) (L 0x1e68b24) (L 0x369a794) (L 0x1618490) (L 0x314124) (L 0xa69e70) Z) (N (L 0x8f) (L 0x1d551c0) (L 0x124860) (L 0x33c9260) (L 0x5d) (L 0xba8a18) (L 0x1060824) Z) (N (L 0xb24180) (L 0x8610c0) (L 0x279b6d0) (L 0x1754388) (L 0x1924718) (L 0x1460824) (L 0x1755188) Z) (N (L 0x11b) (L 0xdb) (L 0xc35d54) (L 0x323) (L 0x2ba8a38) (L 0x17554d0) (L 0x1d14124) Z)) (N (N (L 0x13) (L 0x1924180) (L 0xba0860) (L 0x1924188) (L 0x27d71c0) (L 0x263) (L 0x2194718) (L 0x1d96180)) (N (L 0x17) (L 0x1d14418) (L 0xa38c70) (L 0x1914718) (L 0x15b) (L 0x1924190) (L 0x31c1618) (L 0x23c1060)) (N (L 0x8b) (L 0x133) (L 0x279b6c8) (L 0x3996180) (L 0xba8a68) (L 0x3ee0b24) (L 0x11f) (L 0x3996188)) (N (L 0x123) (L 0x20b) (L 0xba8a38) (L 0xc71454) (L 0xf7) (L 0x253) (L 0x714860) (L 0x3dd73c0)) (N (L 0x107) (L 0xb25960) (L 0x21a6ba8) (L 0x3d96180) (L 0x1990418) (L 0x325154) (L 0xb14418) Z) (N (L 0x6b) (L 0xcf) (L 0x714490) (L 0x33c9618) (L 0x79) (L 0xc18288) (L 0x1155618) Z) (N (L 0x31c1060) (L 0x6f) (L 0x3996388) (L 0x17571c0) (L 0x1d55618) (L 0x14d1688) (L 0x17d6180) Z) (N (L 0xd3) (L 0x14b) (L 0xf38a68) (L 0x325960) (L 0x33c9268) (L 0x1755618) (L 0x1d141a0) Z)) (N (N (L 0x7) (L 0x1924388) (L 0x79b6c8) (L 0x1b69618) (L 0x36d1454) (L 0x314180) (L 0x21a6388) (L 0x1ea0824)) (N (L 0x2b) (L 0x243) (L 0x10608a0) (L 0x1755460) (L 0x16b) (L 0x1d15618) (L 0x3688314) (L 0x23c9260)) (N (L 0xc3) (L 0xa7) (L 0xaf) (L 0x6d) (L 0xf38a60) (L 0xa5) (L 0x18f) (L 0x39a4388)) (N (L 0xa3) (L 0x283) (L 0xc38a68) (L 0x1670414) (L 0x119) (L 0x2a3) (L 0x718860) Z) (N (L 0x2ba6180) (L 0x3d) (L 0x3dd71c0) (L 0x13b) (L 0x1b68a18) (L 0x718414) (L 0xb24080) Z) (N (L 0xe3) (L 0x2ba71c0) (L 0x1dd71c0) (L 0x36d1414) (L 0x318080) (L 0xf39e70) (L 0x11c1068) Z) (N (L 0x67) (L 0x9f) (L 0x7d) (L 0x19551c0) (L 0x1d70c18) (L 0x1618114) (L 0x17d6388) Z) (N (L 0xb3) (L 0x1690414) (L 0x1714180) (L 0xc71e68) (L 0x33d71c0) (L 0x1796180) (L 0x1d14318) Z)) (N (N (L 0x23) (L 0x223) (L 0x1924114) (L 0x1e38b24) (L 0x39a6188) (L 0x3a0860) (L 0x239b6c0) (L 0x2190418)) (N (L 0x103) (L 0x213) (L 0x3ea8b24) (L 0x1b68a38) (L 0x173) (L 0x1d553c8) (L 0x3688b24) (L 0x279b690)) (N (L 0x47) (L 0xb24190) (L 0x1755924) (L 0x7151c0) (L 0x1471e38) (L 0xbf) (L 0x1c7) (L 0x39a61c0)) (N (L 0x2796180) (L 0x10f) (L 0x17d71c0) (L 0x1914388) (L 0x233) (L 0x124388) (L 0x718a60) Z) (N (L 0x143) (L 0xeb) (L 0x218414) (L 0x147) (L 0x1dd7160) (L 0x7196c8) (L 0xb241c0) Z) (N (L 0x9b) (L 0x5f) (L 0x2ba6190) (L 0x1b3) (L 0x79b6c0) (L 0x11d1470) (L 0x13551c0) Z) (N (L 0xb24860) (L 0x3ee1924) (L 0x324190) (L 0x1d34c18) (L 0x2180018) (L 0x16188a0) (L 0x1914318) Z) (N (L 0x303) (L 0x3ef1d54) (L 0x37d6388) (L 0x1661924) (L 0x36d1460) (L 0x1924318) (L 0x1d16388) Z)) (N (N (L 0x43) (L 0x37d71c0) (L 0x1e60824) (L 0x1e71414) (L 0x39a6ba8) (L 0x418080) (L 0x2796188) (L 0x21a6ba0)) (N (L 0x63) (L 0x2388218) (L 0x1155470) (L 0x23a71c0) (L 0x207) (L 0x1e38714) (L 0x3698b24) (L 0x27d1414)) (N (L 0x183) (L 0xf3) (L 0x19610c0) (L 0x13c9260) (L 0x1926388) (L 0xdf) (L 0x3196c0) (L 0x39e31c0)) (N (L 0x10b) (L 0x796180) (L 0x218490) (L 0x1924ba8) (L 0x343) (L 0x180018) (L 0x754388) Z) (N (L 0x5b) (L 0x1d34718) (L 0x1d54718) (L 0x114718) (L 0x2ba61c0) (L 0x7196d0) (L 0xc38860) Z) (N (L 0x3698714) (L 0x153) (L 0x3796180) (L 0xb14180) (L 0xa610c0) (L 0x1260824) (L 0x13cb6d0) Z) (N (L 0xcb) (L 0x114490) (L 0x1618b24) (L 0x1e71924) (L 0x27971c0) (L 0x16a8b24) (L 0x1916388) Z) (N (L 0x388218) (L 0x3688324) (L 0x39d71c0) (L 0x1d14180) (L 0x36d71c0) (L 0x1926180) (L 0x1d54180) Z)) (N (N (L 0xf) (L 0x18b) (L 0x36a8b24) (L 0xb7) (L 0x3dd73c8) (L 0x16551c0) (L 0x2796190) (L 0x21c1060)) (N (L 0x53) (L 0x1d14718) (L 0x414124) (L 0x2b96180) (L 0x2c3) (L 0x2ba6114) (L 0x36a8b14) (L 0x27d6388)) (N (L 0x113) (L 0x1618080) (L 0x2d) (L 0x1d34f38) (L 0x2180060) (L 0xef) (L 0x324080) (L 0x3bea388)) (N (L 0x73) (L 0x187) (L 0x1618288) (L 0x1e38824) (L 0x218714) (L 0x1a0860) (L 0x7543c0) Z) (N (L 0xb24114) (L 0x324180) (L 0x1e71454) (L 0x324860) (L 0x2ba8a60) (L 0xa39e70) (L 0xc38b24) Z) (N (L 0x1618414) (L 0x12b) (L 0x114418) (L 0xb26180) (L 0xba8a60) (L 0x1269e70) (L 0x1618024) Z) (N (L 0xc7) (L 0x718288) (L 0xc5) (L 0x95) (L 0x279a388) (L 0x16c1060) (L 0x1960080) Z) (N (L 0x39a6180) (L 0x79b6d0) (L 0x4d) (L 0x1d34c38) (L 0x19) (L 0x1d55180) (L 0x1d54388) Z)) (N (N (L 0x1b) (L 0x39a6388) (L 0xaaaba4) (L 0x383) (L 0x39) (L 0x1714124) (L 0x2ba0860) (L 0x2380018)) (N (L 0x27) (L 0x17551c0) (L 0xd) (L 0x36c9260) (L 0x313) (L 0x3690414) (L 0x36d1470) (L 0x27d63c0)) (N (L 0x1f) (L 0x7141a0) (L 0xd7) (L 0x7f) (L 0x3ea8324) (L 0x111) (L 0x3241c0) (L 0x3dd6180)) (N (L 0x203) (L 0x1a3) (L 0x1618324) (L 0x27961a0) (L 0x7551c0) (L 0x288324) (L 0x79b690) Z) (N (L 0x4f) (L 0x19a6180) (L 0x37d7180) (L 0x1268a38) (L 0x37d6180) (L 0xb25154) (L 0xf34c60) Z) (N (L 0x1618714) (L 0xf35d54) (L 0x1470c38) (L 0xf34c70) (L 0x1618824) (L 0x13c9618) (L 0x1755060) Z) (N (L 0x3f) (L 0x117) (L 0x127) (L 0x9d) (L 0x279b6c0) (L 0x16c9268) (L 0x19a6188) Z) (N (L 0x11c1060) (L 0x418288) (L 0xfb) (L 0x1e60b24) (L 0x89) (L 0x1d70418) (L 0x1d70c38) Z)) (N (N (L 0x83) (L 0x7b) (L 0x99) (L 0xb248a0) (L 0x75) (L 0x17141a0) (L 0x2ba6388) (L 0x23a5960)) (N (L 0x4b) (L 0xab) (L 0x716180) (L 0x1e3) (L 0x7141c0) (L 0x36c8324) (L 0x36e1924) (L 0x2ba8a18)) (N (L 0x87) (L 0x77) (L 0x124ba8) (L 0x1d3) (L 0x3ef1924) (L 0x131) (L 0x3c1060) (L 0x3dd6388)) (N (L 0x37) (L 0x23a6180) (L 0x1d71e68) (L 0x33c9690) (L 0x1618314) (L 0x28a3a4) (L 0x8a2ba4) Z) (N (L 0x714180) (L 0x8d) (L 0x59) (L 0x1914418) (L 0x45) (L 0xb34c70) (L 0xf38860) Z) (N (L 0x714124) (L 0xbb) (L 0x1d71618) (L 0x13c9268) (L 0x1914180) (L 0x13c9690) (L 0x1755160) Z) (N (L 0x1c3) (L 0x324114) (L 0x19b) (L 0x105) (L 0x2ba5960) (L 0x1754180) (L 0x1b69e70) Z) (N (L 0x97) (L 0xb251c0) (L 0x403) (L 0x2396180) (L 0xa9) (L 0x1e68324) (L 0x1d71e60) Z)))⟩
def E : T8 := (N (N (N (L 0xff000000ff000000) (L 0xffff3333ffff3333) (L 0xeaea0000eaea0000) (L 0xffc8ffc8ffc8ffc8) (L 0xffff1515ffff1515) (L 0xffffffffffffaaaa) Z Z) (N (L 0xdddddddddddddddd) (L 0xffffffffffff0000) (L 0x15555500155555) (L 0xa000a000a000a) (L 0x505050515151515) Z Z Z) (N (L 0x33003300330033) (L 0xff00ff00ff000000) (L 0xdddfdddfdddfdddf) (L 0x1113111311131113) (L 0x111f555f111f555f) Z Z Z) (N (L 0xcccfcccfcccfcccf) (L 0xaa80aa80aa80aa80) (L 0xff888888ff888888) (L 0x555f555f00000000) (L 0x5577777755777777) Z Z Z) (N (L 0x5555555500000000) (L 0x4444444444444444) (L 0xccccc0c0ccccc0c0) (L 0xaaaa8888aaaa8888) (L 0xccddddddccdddddd) Z Z Z) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xf0f00000f0f0000) (L 0xeeee0000eeee0000) (L 0xeac8eac8eac8eac8) (L 0xeeeeeaeaeeeeeaea) Z Z Z) (N (L 0xffffffffeaeaeaea) (L 0x11555500115555) (L 0x37373700373737) (L 0xfaf8faf8faf8faf8) (L 0xfafafafaeaeaeaea) Z Z Z) (N (L 0xaaaa0000aaaa0000) (L 0x557f557f557f557f) (L 0xccccccccc8c8c8c8) (L 0xffccffcceecceecc) (L 0xffe0aaa0ffe0aaa0) Z Z Z)) (N (N (L 0x5555555555555555) (L 0x55555500555555) (L 0xf0c00000f0c00000) (L 0xffddddddffdddddd) (L 0xffffcccceeeecccc) Z Z Z) (N (L 0xfff0fff0fff0fff0) (L 0xeeeeaaaaeeeeaaaa) (L 0xf000f000f000f0) (L 0xf000f005f005f) (L 0x507050705070507) Z Z Z) (N (L 0xffffffffc0c0c0c0) (L 0x1133113311331133) (L 0xecececececececec) (L 0x111f111f111f111f) (L 0x1515000015150000) Z Z Z) (N (L 0xffcc0000ffcc0000) (L 0xee00ee00ee00ee00) (L 0xffc8c8c8ffc8c8c8) (L 0x5577557700000000) (L 0xaa888888aa888888) Z Z Z) (N (L 0xe0e0e0e0e0e0e0e0) (L 0xeeeecccceeeecccc) (L 0xccccccccc0c0c0c0) (L 0xaaaaaa00aaaaaa00) (L 0xd1d1d1d1d1d1d1d1) Z Z Z) (N (L 0xaa88aa88aa88aa88) (L 0x151f151f151f151f) (L 0xff00ea00ff00ea00) (L 0xeee0eee0eee0eee0) (L 0xeeeeeeeeeaeaeaea) Z Z Z) (N (L 0xffffffff) (L 0x1111555511115555) (L 0x5f555f005f555f) (L 0xfdfdfdfdfdfdfdfd) (L 0xfcfcfcfcecececec) Z Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0xc0c00000c0c00000) (L 0xcccccccccccc0000) (L 0xffdd0000ffdd0000) (L 0xffff4444ffff4444) Z Z Z)) (N (N (L 0xffffffffaaaaaaaa) (L 0x2222222222222222) (L 0xf0c0c0c0f0c0c0c0) (L 0xfff5fff5fff5fff5) (L 0xffffeaeaffffeaea) Z Z Z) (N (L 0x3333333333333333) (L 0xfffff0f0fffff0f0) (L 0x3330333033303330) (L 0xf000f050f050f) (L 0x515555505155555) Z Z Z) (N (L 0xffffaaaaffffaaaa) (L 0x3030303030303030) (L 0xf0f0f0f0c0c0c0c0) (L 0x1537153715371537) (L 0x1515153f1515153f) Z Z Z) (N (L 0xff00ff00ff00ff) (L 0xf1f1f1f1f1f1f1f1) (L 0xffccffccff88ff88) (L 0x55f555f555f555f5) (L 0xaaaaa0a0aaaaa0a0) Z Z Z) (N (L 0xc8c0c8c0c8c0c8c0) (L 0xf0f0c0c0f0f0c0c0) (L 0xcccf0000cccf0000) (L 0xaaafaaafaaafaaaf) (L 0xeac0c0c0eac0c0c0) Z Z Z) (N (L 0xfafafafafafafafa) (L 0x3333000033330000) (L 0xff11ff11ff11ff11) (L 0xeeeceeeceeeceeec) (L 0xf050f050f050f050) Z Z Z) (N (L 0x3f3f3f3f3f3f3f3f) (L 0xf0f0a0a0f0f0a0a0) (L 0x77777700777777) (L 0xff150000ff150000) (L 0xff110000ff110000) Z Z Z) (N (L 0x5555000055550000) (L 0xcc00cc00cc00cc00) (L 0xdddddddd00000000) (L 0xfff0fff0aaa0aaa0) (L 0xffffddddffffdddd) Z Z Z)) (N (N (L 0xc0c0c0c0c0c0c0c0) (L 0xeae0eae0eae0eae0) (L 0xf0c0f0c0f0c0f0c0) (L 0xfffcfffcfffcfffc) (L 0xffffffffaa88aa88) Z Z Z) (N (L 0x1515151515151515) (L 0xffffff00ffffff00) (L 0x3333ffff3333ffff) (L 0xf000f555f555f) (L 0x537373705373737) Z Z Z) (N (L 0xffc0ffc0ffc0ffc0) (L 0xeaeaaaaaeaeaaaaa) (L 0xfafaf0f0fafaf0f0) (L 0x153f153f00000000) (L 0x1517151715171517) Z Z Z) (N (L 0xcccc0000cccc0000) (L 0xffc0c0c0ffc0c0c0) (L 0x33003300770077) (L 0x888f888f888f888f) (L 0xaabbaabbaabbaabb) Z Z Z) (N (L 0xff55ff55ff55ff55) (L 0xff550000ff550000) (L 0xcccf000fcccf000f) (L 0xccceccceccceccce) (L 0xeae8eae8eae8eae8) Z Z Z) (N (L 0xff00aa00ff00aa00) (L 0x55ff55ff55ff55ff) (L 0xffccaa88ffccaa88) (L 0xeeefaaaaeeefaaaa) (L 0xf5555555f5555555) Z Z Z) (N (L 0xf5f5f5f5f5f5f5f5) (L 0xff0f000fff0f000f) (L 0x1111333311113333) (L 0xff151515ff000000) (L 0xff111111ff111111) Z Z Z) (N (L 0xeecceecceecceecc) (L 0xcccc8888cccc8888) (L 0xf0000000f0000000) (L 0xfff0fff0faf0faf0) (L 0xfffff0f0fafaf0f0) Z Z Z)) (N (N (L 0xeaeaeaeaeaeaeaea) (L 0xffffffffffaaaaaa) (L 0xff15ff15ff15ff15) (L 0xffff5555ffff5555) (L 0xffffffffeac0eac0) Z Z Z) (N (L 0xffffccccffffcccc) (L 0xffffffffc8c8c8c8) (L 0xaaaaeeeeaaaaeeee) (L 0x33003300220022) (L 0x537557705375577) Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xfafa0000fafa0000) (L 0xff00c000ff00c000) (L 0x5050000050500000) (L 0x1f1f11111f1f1111) Z Z Z) (N (L 0xffccccccffcccccc) (L 0xffddffddffddffdd) (L 0x55005500550055) (L 0xa8a8a8a8a8a8a8a8) (L 0xbfbfbfbfaaaaaaaa) Z Z Z) (N (L 0x33333300333333) (L 0xffa0ffa0ffa0ffa0) (L 0xd5d5d5d5c0c0c0c0) (L 0xd0d0d0d0d0d0d0d0) (L 0xeaeaeac0eaeaeac0) Z Z Z) (N (L 0xeac0eac0eac0eac0) (L 0xccc0ccc0ccc0ccc0) (L 0xffff000fffff000f) (L 0xeeefeeefeeefeeef) (L 0xf555f555f555f555) Z Z Z) (N (L 0xffffff00ffffff) (L 0xffffffffcccccccc) (L 0x3f3f00003f3f0000) (L 0xff5f555fff5f555f) (L 0xff151515ff151515) Z Z Z) (N (L 0x505050505050505) (L 0xcdcfcdcfcdcfcdcf) (L 0xf0f0f0f0a0a0a0a0) (L 0xfff0fff0ffa0ffa0) (L 0xffffffff40404040) Z Z Z)) (N (N (L 0xffccffccffccffcc) (L 0xff555555ff000000) (L 0xffaaffaaffaaffaa) (L 0xffffc8c8ffffc8c8) (L 0xf000f000a000a) Z Z Z) (N (L 0xaa00aa00aa00aa00) (L 0xffffffffffc00000) (L 0xc0c0ffffc0c0ffff) (L 0x33003311331133) (L 0x1111111115151515) Z Z Z) (N (L 0xffc00000ffc00000) (L 0xffeeaaaaffeeaaaa) (L 0xff00ff00aa00aa00) (L 0x5555555544444444) (L 0x5070507050705070) Z Z Z) (N (L 0xf000f000f000f) (L 0xffeaaaaaffeaaaaa) (L 0x1515151500000000) (L 0xaa000000aa000000) (L 0xcccccccccccc8888) Z Z Z) (N (L 0xfff0f0f0fff0f0f0) (L 0xffffc0c0ffffc0c0) (L 0xdddd0000dddd0000) (L 0xdddd1111dddd1111) (L 0xeee0aaa0eee0aaa0) Z Z Z) (N (L 0xfff00000fff00000) (L 0xf0f0fffff0f0ffff) (L 0xffffffffeaeaaaaa) (L 0xf0500000f0500000) (L 0xfac8aa88fac8aa88) Z Z Z) (N (L 0x153f153f153f153f) (L 0x22002200220022) (L 0x4040404040404040) (L 0xffcc0000ff880000) (L 0xffccccccff888888) Z Z Z) (N (L 0xf000f000f000f000) (L 0xcfcfcfcfcfcfcfcf) (L 0xfafac8c8fafac8c8) (L 0xfff5fff5aaa0aaa0) (L 0xffffffffc8cac8ca) Z Z Z)) (N (N (L 0xf0f00000f0f00000) (L 0xff555555ff555555) (L 0xffffffffaa00aa00) (L 0x3f3f3f3f) (L 0x33113300331133) Z Z Z) (N (L 0xffffffffff000000) (L 0x55555555) (L 0xc8cac8cac8cac8ca) (L 0x33003355775577) (L 0x1111151511111515) Z Z Z) (N (L 0xaaa0aaa0aaa0aaa0) (L 0xffffffffc8c0c8c0) (L 0xff0fff0fff0fff0f) (L 0x5555555555550000) (L 0x5555555550505050) Z Z Z) (N (L 0xc8c8c8c8c8c8c8c8) (L 0x505555505055555) (L 0x5555111155551111) (L 0xaa0aaa0aaa0aaa0a) (L 0xcccfcccfccceccce) Z Z Z) (N (L 0xffaaaaaaffaaaaaa) (L 0xcccc0000cccc) (L 0xe0c0e0c0e0c0e0c0) (L 0xdddd5555dddd5555) (L 0xeeecaaa0eeecaaa0) Z Z Z) (N (L 0x555f555f555f555f) (L 0xffff0033ffff0033) (L 0x22222200222222) (L 0xf0c0e0c0f0c0e0c0) (L 0xfac8c8c8fac8c8c8) Z Z Z) (N (L 0x8888888888888888) (L 0x5f005f005f005f) (L 0x888a888a888a888a) (L 0xffcceeccffcceecc) (L 0xffccffccffc8ffc8) Z Z Z) (N (L 0xfafaaaaafafaaaaa) (L 0xd5d5d5d5d5d5d5d5) (L 0xfcccfcccfcccfccc) (L 0xffff0000aaaa0000) (L 0xffffffffeae0eae0) Z Z Z)) (N (N (L 0xeeeeeeeeeeeeeeee) (L 0xffffffffe0e0e0e0) (L 0xffffffffaaa0aaa0) (L 0x3000300030003) (L 0x33333300777777) Z Z Z) (N (L 0x1111111111111111) (L 0x5050505050505050) (L 0xccccffffccccffff) (L 0x505373705053737) (L 0x1113555f1113555f) Z Z Z) (N (L 0xffff0000ffff) (L 0x333300003333) (L 0xff880000ff880000) (L 0x5555777755557777) (L 0x5557555755575557) Z Z Z) (N (L 0xfaf0faf0faf0faf0) (L 0x1515555515155555) (L 0x5555555540404040) (L 0xaaa8aaa8aaa8aaa8) (L 0xcccfcccfcdcfcdcf) Z Z Z) (N (L 0x3f003f003f003f) (L 0x77007700770077) (L 0xeaeac0c0eaeac0c0) (L 0xe0e0eeeee0e0eeee) (L 0xeeeee0e0eeeee0e0) Z Z Z) (N (L 0x50f050f050f050f) (L 0xfffffffff0f0f0f0) (L 0x33557700335577) (L 0xf1f11111f1f11111) (L 0xfaeaaaaafaeaaaaa) Z Z Z) (N (L 0x5577557755775577) (L 0xf0fffff0f0fffff) (L 0xcccccccc88888888) (L 0xffccffccaa88aa88) (L 0xffddddddff000000) Z Z Z) (N (L 0xff88ff88ff88ff88) (L 0xea00ea00ea00ea00) (L 0xffa0aaa0ffa0aaa0) (L 0xffff1111ffff1111) (L 0xfffffffffafafafa) Z Z Z)))
def p10u3d0 := pageBank E 13 1 9 (L 0x1fb)
def p10u3d1 := pageBank E 12 21 15 (N (L (p [0x2bf637ecefd8,0x9fb23f793e98fd31,0x7a6ff4dee95fd2bd,0xa2ff45fa82fd05f2])) (L (p [0x6f,0xb07f63fedcfd9bfb])) Z Z Z Z Z Z)
def p10u3d2 := pageBank E 11 143 26 (N (N (L (p [0x20c7e40,0x837f9020afe40817,0xf90205fa40405f20,0x7017c87005f20d01,0x7c82805f206017c8,0x1005f209017c8081,0x7f10205f840005f9])) (L (p [0x9efa0300bec006b,0xfa0303bec040f7b0,0x3c7e80c38fb0046,0x7e80c1afb002c7e8,0xc14fb000bfec003,0xdfa03033ec1803bb])) Z Z Z Z Z Z) (L (p [0x4105fa82,0x817ea0e05fa82ca7,0xea0b21fa80c04f20,0x1017e81c05fa1c01,0x7e83405fa0a017e8,0x1805fa0e017c8100,0x5fa08017c80013fa])) (L (p [0x105fe87,0x17ea0d05fa800d7,0xfa0020fe81817ea0,0xe05fe81017ea0029,0xfe82017ea0021fe8,0x2c37f90305ba8041,0x7ea0705fa82cd7ea])) (L (p [0x4bfe81,0x2bda080afe800fd,0xfa150dfe40c2ada0,0x10af68702bda0d0a,0xf6854d3da060af68,0x382bda970af68202,0xbda7e0af680c16fa])) (L (p [0x457e82,0x37fa030dae81c37,0xba1c0dee83437ba0,0x40dee86d15ba080d,0xee80c2afa010afe8,0x1c2bda0d0afe800d,0x3fa0a0af68382bfa])) (L (p [0x30c1e82,0x8317a060c5e83831,0x7a040c5e9b8317a0,0x80c5e860cf7a900c,0x5e80c36fa010dee8,0x1c37fa0a0dee8183,0x7ba0e0dee81037fa])) (L (p [0xa193e81,0x864fa0e193e81064,0xfa08193e80c30fa0,0x10c5e81c317a1c0c,0x5e834317a060c7e8,0x1031fa00377e8203,0x1fa0033fe80121fa])) (L (p [0x157ec0,0x23fa00367e80024,0xfb03023ec0409fb0,0xd027ac101dfb0002,0xfec0067fa01047ec,0x21fa01193e81c6,0x4fa1c193e83464fa])))
def p10u3d3 := pageBank E 10 280 34 (N (N (L (p [0x120205f8,0x4080817e10e0205f,0x84102cd7e1820205,0xf84500817e1040b2,0x9f84102c21e10001,0x17e4001c05f9001,0xc017e4003405f900,0xa017e4001805f90,0x4017e4000013f9])) (L (p [0xc010ae6,0x800a82bda06970ab,0x68037c2bda02080a,0xf684054d3da067e0,0xab68180416fa000b,0x1afe4187016ea060,0xd05ba8000cd6fa00,0x320be80104037a0,0x60605ba8300417aa])) (L (p [0x3463e,0x800349efa00032c3,0xe800289efa000017,0xfe8000c3cfa00000,0xcfa800189efa0606,0xaec00186bba000,0x1c7e8000c22fa00,0x108ee800018efa0,0x427be8180408fb])) Z Z Z Z Z) (N (L (p [0x40b21f8,0x4081c05720002467,0xc4300405b2001201,0x3c8081005f21a040,0x1788000867f10209,0x17c8481005e2000,0x221fc4080817f138,0x205f84680817e10,0xc0205f84200817e1])) (L (p [0x80e0af6,0x800142bda02080af,0xe80020d3fa00100a,0xfe4000cfcfa06150,0xdbe4085437b90815,0xdf64405437f9000,0xf7e418042ada06,0x1c0ab6818342ada0,0x61534b6818182ada])) (L (p [0x1,0x27be8000c6afa000,0x727be818040e7b00,0x71ade8000cf0fa0,0x13c5e800709efa])) Z Z Z Z Z) (N (L (p [0x41017e,0x4300817e91c0205f,0xc4200817e9000229,0xfe4400817e100090,0x5fa4000021f90602,0x5b84080817e90e0,0x205fa4102cd7e982,0x205fa4500817e91,0xc0205f84102ca7e9])) (L (p [0x61b452e,0x818042afa06070ab,0x68081c2b5a060d0a,0xbe80054b1f900033,0x4be818282ada0017,0xaf6801b02bf9000,0x34bbe80001bffa00,0x120ab6818102ada0,0x2040af6868102bca])) Z Z Z Z Z Z) (N (L (p [0xe020dfe,0x4200837f90002457,0xe4002437f902020a,0xfe468082bf900023,0x4fe450082bd90097,0x17e400242bf9007,0xe017e4180816f102,0x205fe4e00817e91,0xa0205fa40008d7f9])) (L (p [0x120dbe,0x8181036fa02040de,0xe8203837ba00050d,0xfe800cc37f900034,0x53e8082037ba0010,0xdfe4181c36ba061,0xc0dae8183436ba00,0x120dae8181036ba1,0xa040dea8001437ba])) Z Z Z Z Z Z) (N (L (p [0x80e017c,0x8001405f2000219f,0xe4082005f2000104,0xfe8002409ea02020,0xc5e4380831791a02,0xc5e4300831f9080,0x20c7e401b805f910,0x20c7c4002431f90,0x233fe4024005f9])) (L (p [0x6040c1e,0x82038317a00050c5,0xe80238317a066e0c,0x1eb7020317a06183,0x39e80234317a0690,0xc1e8180436ba060,0x70dbe8081c373a06,0xa0dae8005c37ba0,0x6060dae800a837ba])) Z Z Z Z Z Z) (N (L (p [0x23c7e,0x4187004f20002467,0xe4183404f200022c,0x7e4182804f200170,0x17c800083df90606,0x13c8300405ba002,0xa017c8000823f900,0x12013e8181004f20,0x204017e8681005ea])) (L (p [0x1a040c5a,0x8001431fa0000477,0xe8000cdcfa02080c,0x5e801b811fa00100,0xc7e4000ccefa0001,0x33de800011bfa000,0x3483e81828307a00,0x170c5e81818307a0,0x2a0c5e80048307a])) Z Z Z Z Z Z) (N (L (p [0x60705ba,0x8081c176a060b35b,0xa8190416ea820105,0xda8182816ea00170,0x5fa8000117ea006c,0x5fa4182ca6ea020,0xb21fa8014c87ea06,0x1013c800086bf90,0x607013c8081c057a])) (L (p [0xc01192e,0x800a864fa0204193,0xe8681064ea080e19,0x3e8001464fa02081,0x93e81804307a0607,0xc1e81870307a060,0xd0c1e8181830fa0c,0x10c4e8004431f90,0x6040c3e80810317a])) Z Z Z Z Z Z) (N (L (p [0x2a05fa,0x801b017f9001205b,0xa8181016ea020405,0xfa8203817ea00050,0x5fa8000ca6fa0208,0x5fa8000487fa000,0x421fa8182c36f902,0xb0dee4010c37f90,0x8fe4180416ea])) (L (p [0x41afe,0x8183408eb00042c7,0xa800005bfb000436,0x7e800040bfb00000,0x67e8000c66fa0001,0x19fe8003467ea000,0x5afe8003867fa00,0x81afe8000421fa0,0x207191e8005c64fa])) Z Z Z Z Z Z))
def p10u3d4 := pageBank E 9 172 43 (N (N (L (p [0x120102dc20,0x4080205f84082404,0xbf0810380817610,0x24f82fc3040202,0x5d840000048bf08,0x10102c21e1000103,0x80af2000017017c4,0x180202dc800004,0x804f900010200bf2,0x1a04017a400000,0x209fc800002409e9])) (L (p [0x1a39f40,0x747e80000dc,0x10fc8001804ce7a0,0xa36f4000038,0xc5e400005a18bd0,0x1a38307a000074,0x62f40c02070d8e8,0x1804081b5d00000b,0x437ba00010286f74,0xc0dfe4000c6,0x61b7c80008cc37b9])) Z Z Z Z Z Z) (N (L (p [0x2070102ed20,0xc040b35b84190404,0xb70c10080817690,0x60a0102dc2002e02,0x5f840000048bf48,0x30102ca6e1020205,0x90fc200045321f84,0x40433f8800680,0x867e10009010cfc2,0x20221fc400100,0x443f0860080817a1])) (L (p [0x28d7f40,0x1067e8000c02,0x337d000183466ea0,0x1ad5f400006c,0x19fe400002035fc8,0xb464fa000102,0x8c9f400000c193e4,0x181802181d000184,0x430f9060102060f4,0xc1a040c1a800040,0xa18bd000003031f9])) Z Z Z Z Z Z) (N (L (p [0x27ff20,0x8201015e4181804,0xb70860080817a90,0x2a0102fc2002402,0x5ba41810040b708,0x10200817e9080e01,0x2fc2000a0205f84,0x820040bf0800082,0x417e900000494fd2,0x1087e418040,0x40b70830380816e1])) (L (p [0x10393cf4000607,0x1a9e8000c02783d0,0xc32ea000600,0x93d740006061aae8,0xc02115d000081,0x9efa0003020d5f4,0x1a0427ba8000c0,0x8587500000006dfa])) Z Z Z Z Z Z) (L (p [0xc0101062720,0x408020c5e4681004,0x18b4800280831f10,0x4700bf2041002,0xc5c400240818f48,0x808cf79000046,0x80be20024020dbe4,0xdbfc800b80,0x82bd10000049fbd2,0xc020205bc418700,0x40b70830680816e1])) (L (p [0xe3f20,0x263be4180408,0x27900020086bf90,0x60d02009c4000802,0x2c7a400005a02f90,0x81405f2000301,0xcde200020219fe4,0x340433f4800000,0x96bf9000e010cfe2,0x67e400001,0x235fc800002467e9])) (L (p [0x12186f720,0x308be4000002,0x11dc830081c166a0,0x6410082cd400002f,0x5fa40000068b750,0x33e9060103,0x808e4000e021ade4,0x40478bc800180,0x918f100000c80bd2,0x17fe418180,0x20259000080823b9])) (L (p [0x1879f20,0xc0c010aa68000070,0x15ec800036c2bd90,0x3058d5f2000641,0x9e81818020b550,0xe017e9060102,0x2dd400080b1afa4,0x5a0bf500021b,0x17e900010282fd4,0x100b1afa400008,0x635fc830082c36b9])) (L (p [0x60d0206d540,0xc02070a968000c2a,0x587c83008102ada0,0x60d0205594000815,0x2c72400005a15ed0,0x21b02bd9000102,0x857b40002100afe4,0x2069fc830085,0x436b906040a86db2,0x408150de6400142,0xa1bec810405437b9])))
def p10u3d5 := pageBank E 8 29 47 (N (L (p [0x30084572,0x30cba40180,0x4043378803068086,0x6e10000000833f20,0x40a020c5c400005,0x1a02b8800000053f,0x79c0c010102d4380,0x4080205b84000b40,0x40bf08010280817e,0x1c02070102cc3904,0x202059840000c04,0x8b708010127c1761])) (L (p [0x306,0xbf900000000dbf20,0x36193e400004,0x18327c8000083031,0x79000001b062f200,0xc02330dae4018102,0xa5864800000022bf,0x9c02040a86d32004,0xa150de640181016,0x35748000282c6be9])) Z Z Z Z Z Z)
def p11u2d0 := pageBank E 13 1 9 (L 0x1fa)
def p11u2d1 := pageBank E 12 26 17 (N (L (p [0xdfd,0x1cfe84ff47dfa0af,0xd3dfe81bf41dfa86,0xfd027e8ebf453fa2,0xbfd1bfe823f405f9])) (L (p [0x127f4e1fa75,0xfd01fe80df403fa4,0xcfd03fe92ff439fa])) Z Z Z Z Z Z)
def p11u2d2 := pageBank E 11 235 27 (N (N (L (p [0x300bf20e017,0xe44802fc80049f90,0x200bf23a017e4520,0x2fc8ac05f901143f,0x234017e40034fc8d,0xc05f90400bf20230,0xfe41202fc80013f9])) (L (p [0x501b740608f,0xe40011fc9d41dfa0,0x1839f487073e8020,0xedd01c1dfa0683bf,0x413077e800defd02,0x81dfa0303bf42007,0x7e80020fd0801dda])) Z Z Z Z Z Z) (N (L (p [0x1809f20210b,0xe400217c80405f92,0x600bf207017e4960,0x2fc87005f90680bf,0x239017e42602fc80,0x877f96280bf23e01,0x7e41402fc9ec05f9])) (L (p [0x2481bf403037,0xe806067d01835fa0,0x6bf4060d5e8001,0xabd01803fa030077,0x40603fe80c1cfd01,0x873fa0981bf40042,0x7e80c2afd00055fa])) Z Z Z Z Z Z) (N (L (p [0x416bf406047,0xe8100efd02045fa0,0x8bf40811768002,0x2ed02009fa1d023f,0x40814fe85608fd02,0x21f900043f24901,0x7e4e002fc9d405f9])) (L (p [0x2fff403057,0xe8060a7d0005dfa0,0x50baf400175e8140,0x1fd02803ba05073f,0x40a1cfe8146df502,0x82ffa0005ff40a0f,0x7e4001efc80cf6fa])) Z Z Z Z Z Z) (N (L (p [0x10374041bf,0xa89208fd1c011fa0,0x1821f401047e8980,0x8fd01c11fa25823f,0x40854fe8101cfd03,0x411fa040e7f41304,0x7e87c08fd02811fa])) (L (p [0x18ff40070f,0xe81a01fd0340ffa0,0x18e5f4004a7e8006,0x2fd00c26fa000b3f,0x400166e80073fd00,0xf9fa09806f40d09,0xde8063e7d01c7dfa])) Z Z Z Z Z Z) (N (L (p [0x24bf40315b,0xe8022bfd000abfa0,0x68aff42b1cfe8142,0xbed0ac1dfa0007ff,0x4000ffa8003dfc80,0xc6efa008dff40a1b,0xfe81c37fd00081fa])) (L (p [0x181df40103f,0xe80207bd01d79fa0,0xfff40325be800a,0x1fd00237fa01873f,0x4030e3e8021cbd12,0x839fa0012bf40306,0xfe8060d7d034c7fa])) Z Z Z Z Z Z) (N (L (p [0x43013f405027,0xe80005fd00c74fa0,0x8ebf400627e8740,0xefd001bbfa1d013b,0x40314be80229fd03,0x453fa098a7f40e14,0xfe80065fd01053da])) (L (p [0xa000df4035c3,0xe81e017d0001efa3,0xa807f40300fe8060,0x17d09803fa0009bf,0x41d00fe8001dfd09,0xc03fa0009ff40326,0x3e800e2fd00c0ffa])) Z Z Z Z Z Z) (N (L (p [0x6813d4003d7,0xe8cc04fd000cdfa0,0x20e7f413027e87c0,0x4fd02809fa05013b,0x47b027a80c04fd05,0x9fa00053f41402,0x6e80014dd0101dfa])) (L (p [0x28fe800b,0xafd00145fa0024ff,0x4703abe892037d1c,0x6fa01bfdf54101,0xbe806967d00d7afa])) Z Z Z Z Z Z) (L (p [0x83b43c077,0xe8003cfd2180ffa0,0x321b74004efe4920,0x4fd00025fa09011f,0x400093e80604fd00,0xc08fa00813f44c02,0x7e89604fd03409fa])))
def p11u2d3 := pageBank E 10 742 35 (N (N (L (p [0x48e7f2001,0x304fe4007c09fc80,0x2813f9002e827f2,0x2efe4000c09f,0xc800241df90004b9,0x7f200f204fe40012,0x4fc8002409e9001,0xd027f2000914fe40,0x5609fc8002013e9])) (L (p [0x130300bf20c0,0x21dfe4010802fc80,0xa805f90a0300b72,0xe10be4041c02d,0xc8383805f9001000,0xbf20020017640078,0x2fc8019005f9003,0x200af24801016e49,0xe02fc8009077f9])) (L (p [0x10408bb4005,0xa117680090226d00,0xc44da000088bb4,0x131176800440ee,0xd0001445da000902,0x1f40208027e83410,0x4f5008ac11fa002,0xa823f4000002fe80,0x103dfc8082021f9])) (L (p [0x81817f4000,0xd02fe8000a39fd00,0x4c0bfa0009817e4,0x3e02fe8001405f,0xd000280bda0002a0,0x3f4000602fe8000a,0xefd0001419f9000,0x33f2000f1d3e80,0xc023a7d0009c75fa])) (L (p [0x18f1f4000,0x11e6e8000e3cfd00,0x14ffa000014bf2,0x8608ee4000e9df,0xc8014409fa037f81,0x1f40696023e80d7a,0x46d01ae008ea0f0,0x811f4000f023e84,0x802047d0004802fa])) (L (p [0x512bf4060,0xa36ba801100a7d00,0xb82f7a003685fd4,0xa17fe40006177,0xd002202efa000085,0xff400010bee80038,0x17fd00001d7fa000,0xb8bff2000017fe40,0xc141e7c800b83d79])) Z Z) (N (L (p [0x90200bd2000,0x9287e4006809fc80,0x24c3e90024827f2,0x7004fe40012bb7,0xc8000c12f9000082,0x7f2004c04fe4000e,0x9fc8012c13f9000,0x4a9bf2013b04fe40,0x121cfc8003413f9])) (L (p [0xa3680bd2141,0x7017c4002e02fc80,0x5c05f1490300bf2,0x606013e41804217,0xc8001842f9060d00,0xbf2001a017e41834,0x2bc800680579060,0x80bf20c01016e41,0x80e02fc8307005f9])) (L (p [0xd022f40c0,0x1046e8010808fd00,0x2023f9010403b74,0x20047e8004008e,0xd0012010fa010408,0xbf4005a117e80000,0x487d0000c44fa000,0x88bf40013117e80,0x440efd2402044da])) (L (p [0x102813f41a0,0x5027a800cc05fd05,0x1409da0040013f4,0x1402fe8002805d,0xd0001019f9002481,0x7f4003102be80000,0x317d0000c0afa000,0x817f4004c02fe80,0x9605fd0001503fa])) (L (p [0x70c3f2000,0x3103e8000030fc90,0x8c1dda201183b94,0x400e187640006206,0xd0008047da001008,0xf9400200bf680040,0x30ec8021c78fa005,0x383bf400201e7e80,0x403ced00038a5f9])) (L (p [0x30684cf4060,0x71f3e80006bf7d00,0x1f7fa0001bedf4,0x3173e80c142e3,0xd0000c5c7a000782,0x9f4060a00be80014,0x27fd0782802ba030,0x500574142700ee80,0xc141c7d05004393a])) Z Z) (N (L (p [0x1100bf2002,0x201764006808fc80,0x84c2f90101187f2,0x13a017e4004861f,0xc800096df9000488,0x5f20209017e4014c,0x2fc8002477f9006,0x2827f2005d017e40,0x4809fc8039405f9])) (L (p [0xd0980af2002,0x11dbe404043bbc86,0x8087779071f00bf2,0xbf017e400012df,0xc8182804f90a0108,0x5f2000a10be4005c,0x2fc850b80579001,0x700af21401017e42,0x80202dc8507005f9])) (L (p [0x103822f4003,0xf047c8000128fd00,0x821537a0104072f4,0x94047e8005808f,0xd000b011ba130082,0x2f4002e047e8005c,0x8bd0500411ba000,0x3abf400080f7e40,0x4105add0006811fa])) (L (p [0x302039f50e0,0x4073e804080edd06,0x8101dea000237bf4,0x2804076e800280ed,0xd100101dda001001,0x3b4002d027e8005a,0xefd000005bfa000,0x9219f400044efe40,0x62047d000480afa])) (L (p [0x504772000,0x3b7e4023811fc80,0x24c1dfa000783974,0x601072e80c0e0e7,0xd0081c1d3a001f83,0xbf40063077e800e6,0xefd098041d3a000,0x707bf2000e08fe40,0x460efd0008c1dea])) (L (p [0x30698df4000,0x6c7e40c1a017d00,0x4c7fa030681df4,0x1a0103de80006947,0xd0000cc4fa00002d,0x3f200f7166e80006,0x737d0000cf8fa030,0x9804f4000139de80,0x27cbd0004c3b7a])) Z Z) (N (L (p [0x8d3f2000,0xd1a7e4006839fc80,0x187f9001a03bf2,0x3402764006e217,0xc808dc05f9002000,0xbf20040016e40048,0x37fc820dc05e9000,0x27f2000810be40,0x41002fc8009011f9])) (L (p [0x39ff2060,0xd013e43404217c80,0x3442f90d3180bf2,0x63017e4340202f,0xc8681c05f9001c88,0x5f20094017e400c4,0x2fc800b005f9001,0x600b720073017e40,0xf802fc898040579])) (L (p [0x2026374004,0x156e8008068dc81,0x8106eea01020dfd4,0x14041bf28000a37f,0x50014411fa0f0082,0x1f4000f043e80c02,0x87d1300411fa001,0x3023f43a01047a80,0x3a08f50081c11fa])) (L (p [0x167f4000,0x147e40024145d01,0x85008ba140b01374,0x2816024e8342804d,0x50a010b3ba14020a,0x37200030a2e80028,0x16dd000502d3a000,0xa167740014146e44,0x8080e7d000481cfa])) (L (p [0x303045f2001,0xa08fe4003411bc83,0x423b90015047f2,0x4908fe4000611f,0xc8000c22f9000084,0x7f2000108ee4000e,0x11fc8007023f9001,0xc847f2001308fe40,0xde11fc801bc2379])) (L (p [0xf0081cf4060,0x103de80c02073d13,0x40f5a1d0081ef4,0x4e0103de80c0ebc7,0xd0000c7efa00008f,0xef400002ffe40006,0xa17d0000253fa030,0x870f4001c397e40,0x24abd00000e5f9])) Z Z) (N (L (p [0x11580bf2005,0x5017e4345602fc85,0xac05d9000f80bf2,0x1f017a40042507,0xc80808a1f90d0114,0x3f200026afe42804,0x50ec808d005f9001,0xa0eff200c3017e4d,0x802ec8000c68f9])) (L (p [0xe80bf2004,0x700fe4000047fc81,0x81c04f90701085f2,0x710be4040e02f,0xc8081c0579075e00,0xbf2003f017e40142,0x2fc8187004f91c0,0x1085f2001c10be40,0x43802bc8039c39f9])) (L (p [0xf83bd4000,0x50ffa800063d7c80,0x47bf900068f7f2,0x391efe400143de,0xc800387bf903008d,0xdf400004cfe8006e,0x1efc8000c80fa002,0x7740000157e80,0x68fc8000c80ba])) (L (p [0x9019f4060,0x6023e8003404fd00,0x68097a060081374,0x4157e8000811f,0xc8004828fa030a01,0x1f40016027e8002c,0x4bd0a00409ba000,0x2167f40004147e40,0x6147d0005003ba])) (L (p [0x20bf4001,0x3427e800342abd00,0x1871f900018a9f4,0x104153e800022ad,0xd0001c55fa00788a,0xbb4002a1c7e40000,0x38fc818280cba001,0x701b74002e034e80,0x141add00028353a])) (L (p [0x7875f4061,0xd00be8000283fd00,0x983bfa0000897f2,0x30ebe8000083f,0xd0000235fa000009,0x7f2004500be8003a,0x27fd0000485f9000,0x10bf2069603be80,0xc02077d000740ffa])) Z Z) (N (L (p [0xa00b72080,0xe017e4900802fc80,0x9009f9000280bf2,0x7f027e400007ff,0xc808e805f9006200,0xbf27404017640052,0x217c808a405f90e1,0x480be20065017e41,0x5202ec8024805f9])) (L (p [0x5d00bf2000,0x6bfe4014402fc80,0x22ff9004980bf2,0x6b7e5c0ea027,0xc8780404f9000780,0x9f2ea01017e40c02,0x27c8080842f9000,0x885f24c01017e40,0x4c02fc8e80405f9])) (L (p [0x3050adb4002,0xb0bf6800561eec80,0xac79fa0000135f4,0x30fbe800021ff,0xd000343fea000507,0xfb4001f077e8009a,0x1f750000c3eea000,0x87fd400c60ffa80,0x141fe5003043faa])) (L (p [0x16013f4002,0xc026e84c0204bd06,0x84c096a00090f9f4,0x63e023e800240a7,0xd0182808fa000205,0xff400040f7e44814,0x46d0182808da0a0,0x8133400040bf680,0x81eec819ec08ea])) (L (p [0x303005740c1,0xa00ce8184e01dd00,0x184fba030301df4,0x1a03de81802079,0xd000187ffa030307,0x1f40c010e4e8000c,0x4afd0184c0cfa000,0x2b3f40006166e84,0xc0c019d0000d08fa])) (L (p [0x1c09f4000,0x38f3e80006fc7d00,0xdf2fa0001bf5f4,0x3993e80006b97,0xd0000d72ea0001a6,0xdf400034dae80002,0x93fd01a5802ba030,0xaf5f406015c3e80,0xc4c017d0000c4cfa])) Z Z) (N (L (p [0xd0200bd2007,0xa017e5980802fc80,0x19805f9041c80bf2,0x2604017e410043bf,0xce281005f93e0200,0xbf21404017e42808,0x2ecbd81005e9060,0x200bf22804017e40,0x2802fc8a01005b9])) (L (p [0x1c843f2001,0x3087e4020010fc80,0xf821f90005043f2,0x6087e4001c10f,0xc802ac21f9000204,0x3f2003a087e40052,0x10fc800ac21f9002,0xd843f2005b087640,0x1210f48014405f9])) (L (p [0x1dff2060,0x414b68040829ed06,0x81053ca13020a7b4,0x514f680006927,0xd0004d25fa00078a,0xdf4060115be8003a,0x2bfd0000caafa000,0x956f4060d15be80,0xbefd000acc5fa])) (L (p [0x1206811d4060,0xd027a80c1a047500,0x11c3ea0d00813d4,0x33d3e800027ab,0xd00000a9fa000015,0x3e40666023e8012a,0x4fd0003409ea030,0x20e5f40062027a80,0xa8fd0184c08fa])) (L (p [0x1be1f4060,0x60d3e8000c01dd00,0x1580dfa0001869f4,0x6060d1e9580c1ab,0xd0000c347a000d20,0xaf400560d5e8001e,0x67d0181802fa000,0x309ff41e0600ae80,0x1e065d0181803ba])) (L (p [0x1,0x2afd0000263fa000,0x49f400035d3e80,0x6a27d0000e78fa])) Z Z) (N (L (p [0x9580bf2000,0x3123e4004801dc80,0x900ff90009893f2,0x9204017e4002402f,0xc8901004f9000900,0x9f20604013e41004,0x217c8001042f9010,0x200bf29804017e52,0xc0802fc8681005f9])) (L (p [0x54843f2005,0xa087e4015608fc80,0x8821f90011043b2,0x5b047e400b608e,0xc8012421f9003804,0x3f20003083e40002,0x10fc8013021f9000,0x3843f2004b087e40,0x3810fc8003421f9])) (L (p [0x1b11f4000,0x707e80000c8fc80,0x5bbfa031d011b4,0x3a02f680c02297,0xd000b053fa00160a,0x774260114de8041c,0x29dd0000ccafa003,0x280774001332fe80,0x17fd001941dba])) (L (p [0x300813f4060,0x1023e8980204ed00,0x9809da1d00813d4,0x1d027a800b804f,0xd00000b9fa270081,0x3f40027027e80024,0x4c7d0193008fa000,0x238bf4001225be80,0xc96047d0183408fa])) (L (p [0x3687bd2001,0x70f7e4001419f480,0xc3df90001879f2,0x10f7e400021ed,0xc800703df9001c87,0xbf200ad0f5e40000,0x19fc800643de9000,0x67d2000064fe40,0x1c61efc80018a3ba])) Z Z Z))
def p11u2d4 := pageBank E 9 876 43 (N (N (L (p [0x104813d20,0x12a6027a4019812,0x4f4800982409e90,0xa0481392002809,0x26a403c81204e48,0x1413e9003a04,0x8139200120414f24,0x12409f4800015,0x413f900000487fd2,0x20804fa400004,0x409f4800008813c9])) (L (p [0x140080b720,0x2414012e4a05808,0x2dc940b01005391,0xa140200b52002816,0x16e400502c029c8,0x903804f9000407,0x85f204080e016e4,0x800802ec80000b,0x405f9001212009f2,0xc804017e401900,0x802bca40081005b9])) (L (p [0x791df20,0x3a07017e400008e,0x7fc8f0081c04790,0x60103808f2040e02,0x109e400040e213ca,0x60081c05593a0103,0x80af2008e0103de4,0x25807fc80008f,0xc057900013180bf2,0x340207015e403dc5,0x802dc80009cc0579])) (L (p [0xf87b920,0x6c10faa801343e,0xe7500003a43fea0,0x10287fd4001405,0xff2800003e0cf48,0x3c7af9000300,0x8f5f200001d1efe4,0xc1a3d7c800018,0x87bf90003050f5b2,0x3c1efe400000,0x6997d000000167f9])) (L (p [0x1205015b40,0x4402768001408,0x17e900028103dd90,0xb017f4000016,0x2de800500205dd0,0x5bfa000002,0x967e4000005147e4,0x62145d000a05,0x80bba00140b01674,0x1a1402ea800002,0x82ddd000a014b3b2])) (L (p [0x43949f20,0x20297e4000040,0x52ec800003c78ba0,0x3008f174000003,0x53be8000006527c8,0x4a5b9000003,0x94bf2000702023a8,0xdf8046d034b00,0x408ba062600811b4,0x62602368003c3,0xa0475030e80408ea])) (L (p [0x2507bf20,0x527e4000d5a,0x1e3c800000c32f90,0x86772000019,0xe7a4000000b7fc8,0x18643ce9000056,0x866d20000030cfa4,0x61974800000,0x433e900000086752,0x1951fa400003,0x239f480000656fe9])) Z) (N (L (p [0x2e807720,0x132efe4000034,0x9fc800006813790,0x60082772000209,0x76e400004009ec8,0xf013e9000004,0x813d200001204be4,0x41204fc800682,0x409e9004904813d2,0x12bb023a400481,0x20474800182408e9])) (L (p [0x204010eef23,0x408021dda400487c,0x27c800902804f90,0x40b80be2481404,0x136450040802cc8,0x205c05d1001203,0x9f2003404017e4,0x680802bc860081,0x5b900120a009f2,0x2c04017e400580,0x802bc940081005b9])) (L (p [0x102043f20,0x917e4000456,0x10fc800015421f90,0x12d843f200025b,0x876400041210f48,0x4804f9000149,0x80bf20000016b7e4,0x8c027c800000,0x8cf9000f0e809f2,0x283017e400983,0xa02fc800020c05f9])) (L (p [0x158bfb20,0x62b0f364000056,0x19ec80000ac33c90,0x1594bf2000601,0xfbe8000c1a1f750,0x7c3dd9000000,0x3a7f4009a010fba8,0xc021f75000026,0x83fea00036307dd4,0x9a0a0fb28000c1,0x41f65000007c2fca])) (L (p [0x70dbf20,0x10516be8000006,0x2d7d00000045bba0,0x68b7d4000020,0x16f6800005a23f50,0xb46df9000000,0xdbf20000124ebe4,0xc402047d000900,0x40afa00002e017f4,0x620d023a800012,0xa05fd001882808da])) (L (p [0x23070c3920,0x407d077240000ae,0x206d000188046da0,0x571008d94000620,0x11b2800800a23e50,0x8c2fca000010,0xbfb200062018364,0x4630ec800008,0xc61c90000101f792,0x3c187e400807,0x823e500100f061d9])) (L (p [0x336879d20,0x880f3e4000c14,0x197480000b833690,0xc85fd2000003,0x833e400001e1e7c8,0x18043cf9000013,0x87bf20000003a7e4,0x3c021e5c800180,0x43cb900270087b72,0x7400ee4000c3,0x81e7c80008703d39])) Z) (N (L (p [0x30bf20,0x20704de4000012,0xa1f480008254d790,0x104872f2000062,0x4fa400005809fc8,0xb013b9001300,0x826f200002e04fe4,0x5c09bc800500,0x413b900007d027f2,0xfa04de401740,0x209dc800000cbaf9])) (L (p [0x60d02009d23,0x4080210ba4003408,0x21748d0081005e90,0x13d00af2000054,0x17c402540802fc8,0x681005e900041c,0x885f200c404017a4,0x15002fc801601,0x5f9002c0200b72,0x4c0204015e4684c0,0x802b4800208476f9])) (L (p [0x16043720,0x2601085e4040002,0x10bc80000b821f90,0x17042f2001401,0x86e400003410fc8,0x682179000600,0x84372000084087e4,0x41c10dc800008,0x21f9000010043b2,0x133087e402ac0,0x210dc800004820f9])) (L (p [0x332805740,0x607e8004cca,0x19d00000005ff90,0x19ddf2000001,0x3bee400002677fc8,0x16010539a001302,0x8a7a400002906764,0x12ffd00000a,0xc4bf9000300954f4,0x35f3e800000,0xd0fc80000ad69f9])) (L (p [0xb166740,0x143cee4000c28,0x285c800005851b90,0xb0a272001e04,0x72e81804080e5d0,0x247fa001602,0x3a7400080e18764,0x24206d000188,0x8da0000020c3b2,0x1216be800000,0x836fc800021c5afa])) (L (p [0x6f00846720,0x60a08ae400005c,0x11dc80000b823390,0x19d9f2000001,0x3b6e400002676fc8,0x38bff900000c,0x83bd200ae23073a8,0xfa0ef4800000,0xc60f90000001f7d3,0x5c40230732800805,0xa23e5001183861d9])) (L (p [0xf0085d740,0xc000ee8000438,0x179d00000024ffa0,0xbaf74000000,0x68fe40001102f7c8,0x5db2f9000001,0x8bdf200002f6cbe4,0x22ffc800000,0x45fb900000e0bff2,0x2f2876400000,0x91fc80018b83c79])) Z) (N (L (p [0x5d0080b720,0x6404fe40000c8,0x9bc801200413b90,0x902085d2001204,0x1dfa400d01204e48,0x824c3e9000004,0xadbd200005104fe4,0x12a2f4800780,0x412f9000007825f2,0x2095dbe4000c0,0x2097c800030803f9])) (L (p [0x240102009f20,0x2401013e4180408,0x27c810200842f90,0x102085f2980204,0x176400980802ec9,0xd0081005e9001d02,0xbd200b804017e4,0xb802fc802380,0x409f9000023813f2,0x244c013e400489,0x6027c920681004e9])) (L (p [0xf00841f20,0xf083e4000c02,0x107c801300421f90,0x13043f2003a01,0x87a400003a10f48,0x269f9000103,0x843f2000207085e4,0x7e10f8800000,0x1e1f900010e042f2,0x737e400012,0x810fc80000b021f9])) (L (p [0x644bf20,0x101067e400007c,0xcfc800002819f90,0x5033b2000006,0x67e400001c0cfc8,0x21419f900001a,0x33b2000009067a4,0x7442fc800000,0x231f9000001b21f2,0xcfa400007,0x40cec800030059ba])) (L (p [0x6140b011753,0x82816020e8004828,0x161d030a058083ab,0xc140b012740c1a14,0x22a8005808599d0,0xa010f3b900120a,0xa1720c2804142e4,0x580828dc800b01,0x513900030a05974,0x9c140b0e8000c2,0x8161d002f0502d3a])) (L (p [0x300847720,0x60108ae4009c02,0x11dc800009c23b90,0x303845f2000207,0x8ce400007e11fc8,0x187022f900010e,0x467200004a08fe4,0xc26117c80000b,0x23b900130084672,0x66f08be400000,0x211dc80019bc2279])) (L (p [0x3009ccf40,0x6013e1e8000026,0x25bc800000199f90,0x1b31f200000a,0x217e4011414015d0,0x500485b9060a00,0x87074001401254e8,0x126fd000002,0x8e5f90000170bef2,0x6d17fa400001,0xe177d000009c2ff2])) Z) (N (L (p [0x24008df720,0xa3701784000002,0x9fc800082042f90,0x240082372000048,0x13e400044402fc8,0x2408804d9000111,0xbb200003411764,0x442617c801200,0x4c3b900009e809f2,0x2025b7e400041,0x2217c80008247779])) (L (p [0x640380af20,0x48011dce40001dc,0x2fc800003c48b90,0x31200572000624,0x3be40000483ffc8,0x9059b9005102,0xbf20000046bfe4,0x4a07c800000,0x140f9000052809f2,0x52be478040,0x8027c800781004f9])) (L (p [0x11033b20,0x255045e8000002,0x5fd000000019f90,0x1040f7f20002a9,0x85e40004b410dc8,0x5580411b9000024,0x41f2000222087e4,0x12044106c800088,0x821d900012d823f2,0x25b047640000b,0x622ec800014421f9])) (L (p [0x40833f20,0x103067e4004c0a,0xcf8800501419d90,0x40033f2000085,0x2fe40000920cfc8,0xc18f9000006,0x279f2000001067e4,0x980cfc800012,0xc19f9000006833f2,0x39067e400002,0x60cfc800004c19f1])) (L (p [0x302045f20,0x20408ee4000c2c,0x47d0027058087a0,0x9058f4000616,0x21e801782c04bd0,0x30a00408ba000002,0x1e7f2000012143e4,0xc08287c800081,0x51b900030a00574,0x3cfe400000,0x6287c800000451b9])) (L (p [0xa2b06a740,0x61a08be40000ac,0x11fc800186822790,0x560d046f2001e06,0x8ae4181802115c8,0xd0042339000613,0x8477200005108ee4,0x6cd7c800003,0xc22f9000300845f2,0x2708fe4003c0,0x2115c800003c22b9])) (L (p [0x6260081cb40,0x1e1d039e8187402,0x73d000081c4b790,0x450081cf4003a27,0x3de800040e42bc8,0x18047e7a000001,0x97df20000012fde4,0x10ffc800000,0x4e579060d0081cf4,0x35a3e400005,0x8efdd00000b20fb9])) Z) (N (L (p [0x101356f20,0x142128364005c04,0x50e8800005c05f10,0x34020efb200000f,0x1a3e4000c02347c8,0xd0c7d9000001,0xb0df200063402364,0x46804ec80000d,0xbd900011b885f2,0x99017e401000,0x202dc802026005b9])) (L (p [0x26060080a721,0x802021dce4000104,0x2fc80018a804f10,0x15085f200022a,0x16e400b80c02dc8,0x170180539000a0d,0xb7200141a014e4,0x804602ec801008,0xc05c900200b80ba2,0x23c016e400014,0xe02fc80323b80579])) (L (p [0x300889f40,0x2601115e8000090,0xe7d00008881dba0,0x113f400905a,0x113680004b422cd0,0x180444da001300,0x88ab400902207368,0x4440ecd000011,0x45da000000113b4,0x311136800040,0xa22ed000981445d2])) (L (p [0xa00817340,0x52276800000a,0x1eec80000c500fa0,0x102a037400001a,0x2fe800003405bd0,0x30040bba000002,0x8abe400000508fe4,0x620e7d000081,0x41dba000010017b4,0x31063e400000,0xa9e7c800081419f9])) (L (p [0xc813d20,0xc140102268004808,0x176d00008102f9a0,0x20bfb2002404,0xf364000c081e6c8,0x8103d9900000c,0x8139200061a023e8,0x241a3d000186,0x8087a00560d012f4,0xc0c01022e800000,0x838fc800004822f9])) (L (p [0xd0e2f20,0xf152e8000c02,0x2a5d00000aa15d90,0x820e1f200002a,0x6d3e40001e238ec8,0xc70f900001c,0x369f20000011c6e4,0xe38fc80000e,0x22dd900031701974,0x62e030e8000c1,0x41a5d0001828343a])) (L (p [0x1cd9f40,0x6260ebe800001e,0x257c80018044af90,0x13097f2000001,0x57fe400000119fc8,0xc4af9000000,0x2bff20000450ebe8,0x4e83fd000009,0xc4bf900000e90bf2,0x190fe4000c3,0xa077d000001c4bf9])) Z) (N (L (p [0x114885f20,0x1c2910bc4083852,0x2d8803280405b90,0x12a80af20000be,0x17e400ac2e02e88,0x13404f900010f,0x80bf2001a1f017a4,0x1343e0274800087,0xc05e900c60f80bd2,0x141f0172403043,0xe02d48000884a0f9])) (L (p [0x62880b720,0xc01016e4006904,0x2bc800781804f91,0xe060080972001e06,0x12e4181802025c8,0x60080842b9000600,0x88572183401014e4,0x188e01dc800d01,0xc05790c010380a72,0x18021c014e400015,0x802fc80030b005b9])) (L (p [0x1d03823d43,0xc0207041e8e8040e,0x8b500008fc11720,0x417fe2000001,0x756e8000000d2fc8,0x8203db9000004,0x67d200020808ee4,0x1030fc800008,0x89da00200408f94,0x40081876400009,0x5a7d000096845ba])) (L (p [0xe817d40,0x4e0102fc800004e,0x5f900000c502fa0,0x102a06f40000aa,0x2fe800015405dd0,0x184c0af2000016,0x17f400002c02ee8,0x4c0205bd001884,0xc0af2001300816e4,0x50bfc800000,0xa1efc80188280ada])) (L (p [0x183f20,0xae2a3c8000002,0x54b90000150c1f10,0x183e2000695,0x23e8000c1a04750,0x198808ea000001,0xaa1f40c2601021e8,0x4c3a04b5030684,0xc086a00000905df4,0x417fe400002,0x41e7c80018103cf9])) (L (p [0x4503005740,0xc01216e4001834,0x279d00018680e7a0,0x6060081c74000c01,0x1fce80000012efd0,0x18bff9060600,0x87074000c01254e8,0xc72fc800000,0xd58fa0000002c3f2,0xc2606008e800015,0x8019d000000d04fa])) (L (p [0x43bf2000000,0x84fe4000006cb7c8,0xd9cf9000001,0xb29f20007375caa8,0x69c7c8001a6,0xdecba00034da7172,0x6f900ae8000df,0xa015d0001a6c02ba])) Z) (N (L (p [0x9091f20,0x624023e4009002,0x4dc800019849f90,0x1312013f2000031,0x13e400000a217c8,0x81405f9001302,0x80be200002402fe4,0x247f7c80009f,0xc09f9000d3f813d2,0x13ffe4003c7,0x4027c800038005f1])) (L (p [0x13e00af20,0x1a211d9e4003c14,0x27c8f0500404b90,0xa238077228021c,0x14e400b82e02b88,0x3685c05e100030b,0x809e200001710be4,0x2202e0278800b80,0x842f100000b885e2,0x217017c400042,0xe02d8800e05c05f1])) (L (p [0xc8dfd20,0x6e7e4000c80,0x15d000000071f90,0x19a1f2000001,0x346e4000c80985d0,0x10071b9000320,0x1a172000098346e4,0x13204f500020d,0xc3dc9000f0e821d4,0x4c1d047a800041,0x25f480000204be9])) (L (p [0x14028a3720,0x12063e4000408,0xcfc800681019e90,0x33033f2001404,0x67640000280cfc8,0x5019b9000028,0x817f4001e0102be8,0x1e057d001880,0x40afa000300815f4,0x4c0102f6800004,0xc05ed000e8040bea])) (L (p [0x260e813940,0x20412fa4000c3a,0x47500000104be90,0x32e011f4000003,0x2e3e8011402047d0,0xe89c09ea000102,0x10bf2000004217e4,0x125fd000001,0x1b1e9060d00811d4,0x6013d1e800000,0x654790000004a97a])) (L (p [0x76867d20,0x364be4000000,0xe4f48000065c7e90,0x1b3df2000606,0xae800000c71fc8,0x3068e37900030d,0x208f400001a985e8,0x3471bc800001,0x885f900037c00574,0x1e060d0e818183,0x4011d002b018033a])) Z Z))
def p11u2d5 := pageBank E 8 390 52 (N (N (L (p [0x11810f9000,0x118c2f9000000,0x11812f90000004e0,0x12f900000003d84f,0x900000003cbab900,0x197402b900000,0x782408e900120082,0x408e900002e02409,0xe900001602409a90,0x120502408c9000a,0x82409890000098,0x1413e10000240881,0x2c900000088813c9])) (L (p [0x3cc19f9000,0x4280419b9000009,0xa1419f1000009824,0x19e100000000c32e,0x90000000b165b900,0x165f900000,0x1804eeb900000980,0x4ef390000098a419,0xd100000000219f90,0xda0f90000,0x18ac32c90000000,0x651fc90000000011,0xfc9000000001a7f9])) (L (p [0x98104b69000,0x485ef9000000,0x4832e9000001864,0x8e90000090105ed,0x90000008105f9900,0x24409c900030,0x8103c9900000906,0x408c900000186408,0xc900000086409890,0x116fc90000,0xd010e3790003008,0x1022b900000b0111,0x37900030081050b9])) (L (p [0xe40e90,0x1bd938b90000,0x18059cb90000018,0x594b90000018053,0x8b900000000e10f9])) Z Z Z Z) (N (L (p [0x120b009b9000,0x81442f9001300,0x8140571000012004,0xbb90000098900bf,0x100000011852f900,0x4d0087c04e900004,0xd07c05e9004d0507,0xc04c900000f85c05,0xc1000000118a0f90,0xb884a0d10000,0x1fcf90000078,0xd008d90000001186,0xef900000026449b9])) (L (p [0x9c19f1000,0x26bf9000001,0x84c18f10000000b0,0x19f90000000b019b,0x9000009804197900,0x9804197100008,0x804197900000005,0xc19f100000500419,0x9900000006819f90,0x6819790000,0x300419b90000000,0xa819f10000008381,0x9b900000008019d9])) (L (p [0x181196d9000,0x31307408ca000007,0x8104ae9000300810,0x4ae90000130104bc,0x90000018104ae900,0x2287408ea00001,0x38104be900000e81,0x85e900000000227,0xf900000000cc0f10,0x4c1790000,0x57004a8720000002,0xb8c0f1000000950c,0x171000000004c171])) Z Z Z Z Z) (N (L (p [0x90680479004,0xe0b0100479000009,0x5804799c140b010,0x43900120a058043,0x9004e0a058043900,0x3940f900000,0x2941cf900000908,0x4d90000000b442,0xf90000008b405b90,0x919004790000,0x789008b90000090,0x9002b90003120040,0x8b900000017049b9])) (L (p [0x1882818d9000,0x11019d9000000,0xa0019b9000042804,0xbb9000009a140bf,0x100000014419f900,0x47418f100000,0x780418f900000003,0xc18f900000180418,0xf90000008313cf90,0x1300419d90000,0x9819d900000e8,0x419e90000000741,0x9e900001380419f1])) (L (p [0x1804ecb9000,0xcfae9000010,0x8c6dc9005711838,0x60c900001688c61c,0x900001008c19c900,0x2b88c2eca00000,0x8c5fc900000188,0xc60d900002b88c60,0xc900000188c60c90,0x288c61c90000,0x1880fac900001e0,0x8c61c900000003ca,0x4b9000001804a4b9])) Z Z Z Z Z) (N (L (p [0x571008c04c9000,0x1185c05c1000000,0x540f9000023010,0x4f900000011808f,0x90000000054af900,0xf0e81004e900260,0xe81005c900000791,0xc08f90000000488e,0xf900000095005710,0x2a042f9000d,0x208476690000090,0x5c04f100120205c0,0x4d100010205c0591])) (L (p [0x1433e9000,0xc488da000000,0x14d5d9000018814,0x3cd90000008143d9,0x900000001433c900,0x2b0680b7200000,0x81423b900000001,0x461d900001880418,0xf90000008153cf90,0xa0419790000,0x2a819f90000002,0xa819b900001884c1,0x8f10013008141971])) (L (p [0x2b0042339000,0xd09c2339000001,0x8059ab9000022804,0x22b900030081c223,0x90000008fc233900,0x300870223900000,0x928233900030980,0x4223900000180422,0xb90000079bc22390,0x33780422390000,0x3789c23390000018,0xb822b90000018b82,0x23900000003cecb9])) Z Z Z Z Z) (N (L (p [0x9542179000,0xf0e81c0479000007,0x91c0e790000163bc,0x5b90000078288eb,0x90000003f82ef100,0x785c04f1000f0,0x85c04b100010e05,0xc053100000311804,0xb90000000188cb90,0xf0306804390000,0x78188eb90003008,0xa804b10000008a84,0x2b900002b88004d9])) (L (p [0x5819f9000,0x58197900000a,0x419b9000000164,0x19f100000a05819b,0x900000a058193900,0x685019a900000,0xa16419b100000787,0x40aea0000130740b,0xca0000008144be90,0x144be90000,0xe89c0be20000188,0x5027a0003098040,0xa720031098040a72])) (L (p [0xbb433a9000,0xdc8e9000000,0x6a1779000001805,0x9eb9000003004e33,0x90000000021bf900,0x3004bf3900000,0x3004e53900000000,0xd60f900000000561,0x3900000003c70b90,0x180470b90000,0x4e4353a0000050,0x68e3390000078682,0x23900030d0042239])) Z Z Z Z Z) (N (L (p [0x4fc88da000,0x11047ca000000,0x110d5d9001300814,0x455200000088819d,0x900000988819d100,0x419f900000,0x96c45d900000787,0x420e900001307421,0xe900000e81c21e90,0xf0081c2079001d,0x81c21690000008,0xfc2171000000005e,0x179000000005cd79])) (L (p [0x286409c9000,0x270580a7a00002f,0x580b72000000000,0x6df900000081451b,0x9004e0a0580a3a00,0x5e0a0580b3200000,0x585b3a00000005,0x6db900000b01451,0xb900000b01451390,0x900418f90000,0x17019f90000002,0x5419f90000090281,0x8d900000205c19d1])) (L (p [0xd48f9000,0x54939000001,0x80432b9000001864,0x38e9000000864392,0x900000012833e900,0x1ab4326900000,0x3c32e900000180,0x432e900000009c33,0xe900000780432a90,0x180432a90000,0x1380433a90000018,0x6546e90000008654,0x7290000003b033e9])) Z Z Z Z Z) (N (L (p [0x1167e9000,0x11b9c9000007,0x8204ae9000013020,0x4be90000038204be,0x9000f0e81c106a00,0x1038204b6900000,0x820bf7100000000,0x5a5b900000082033,0xa9000000080d5d90,0x11061d90000,0x408c61c90000000,0xd5f90000001208,0x8da000000088d5d9])) (L (p [0x21c6cf9000,0x3c5aba000001,0x8045aba0000000b4,0x61d90000004146cf,0x90000000b5a8f900,0x806dd900000,0x8c6de900000000,0xc6cf90000000d9a8,0xf90000000046db90,0x346de90000,0x4888da0000000,0x10d5d90000188103,0xcd90000090143cd9])) (L (p [0x5a3b9000,0x3c5ef9000007,0x8045eb90000003d4,0x3b90000008705f3,0x900000000523b900,0x18b8326900000,0x22032e900000000,0xe3ee900000000ce8,0xf90000228043cb90,0x3ce8b90000,0x19d002b90000000,0x9ce9b90003008703,0xc390000009283d39])) Z Z Z Z Z) (N (L (p [0x1a683eea000,0x7d63e9000026,0x87c2eca000000490,0x3fca00000007c5fc,0x900002687c3cc900,0x187c3cc900000,0x7da7e900000026,0x80bea0000001103f,0xca00000287c3dc90,0x87c19e90000,0x507c19c90000000,0xd66f9000001804d,0xb9000001a60d0b9])) (L (p [0x180450b9001,0x40b011133900000b,0x10f33900030b010,0x50b9004e0b010503,0x9000009058503900,0x30b0105039005e0,0xb010513900000a05,0x91339000000058f3,0x3900000185850b90,0x2705850390000,0x1858503900002f0,0x5851390000018106,0xd90000000486cf9])) (L (p [0x18984af9000,0x3d5ef9000000,0x1144af900000020c,0x85f900000181c4af,0x900000781c4a7900,0x30081c4a7900002,0x28740e7a00001381,0xc4b7900000e81c85,0x79000001804be790,0x223f90000,0x5004e5390000000,0x5c85f10000000056,0x5b900000000221f9])) Z Z Z Z Z))
def p11u2d6 := pageBank E 7 61 43 (N (L (p [0x1a3d920,0x547f24000c3e,0xb174800007e29c90,0x4d0f8bd92000005,0x58fa400003e6ae48,0x26819e91e0704,0x94d200002335724,0x9804440ca88f0e81,0xc20690000230a973,0x5c46170130400008,0xc057ccd0f85c04c1])) (L (p [0xf02895d20,0x4c0512f24009c0a,0x25f0801881432c90,0x10286712003405,0x38dc40001e8057cb,0x109804187100007a,0x31f2001e1d063a4,0x983a0ce4800e89,0xc19e1061300830e2,0xac1a065c4004de,0x60cb880004f91ec9])) (L (p [0x1248811920,0x29102624180432,0x444800003c6cb90,0x3008d972006219,0x232400480a19648,0xb0151371281602,0xa26620000161b4e6,0x70580a281cde0b01,0x45131004e0b030f2,0xbc16065c670502,0xc0c1cde0a0581931])) (L (p [0x2281c4a790,0x7bd572000045,0x3a2e4000c02a41c8,0x3008643829000125,0x6652008a010caa4,0x180432a3148000bb,0x33290057118bd92,0xc4c0412b2401140,0x825748057004c071])) Z Z Z Z)
namespace Cp10u3d5
def R := chunk B p10u3d5 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x2488c9248a,0x482440a9945a2c20,0x4a104120150100a,0x1280480a8a688dc2,0x4924904922b01492,0x501c968a492494aa,0x14a64920524824a6,0x694e981da60428a0] := by decide +kernel
theorem a1 : Q 8 [0x454a59044c904,0x220000120c80124,0x41006d0832b029,0x458d4a4c81926034,0x91004492637046ec,0x24d200160760660a,0x4800db6066910824] := by decide +kernel
theorem a2 : Q 16 [0x4922,0xb249249249249048,0x94da1ba440ed01d0,0x1590536c08504104,0x900824009b01aa28,0x1610d86a1b3b2418,0xdd0dc6850237434d] := by decide +kernel
theorem a3 : R 24 5 (p [0x8d02034137,0x86844c004920124,0x241208920004820,0x1201008049940000,0xba0ac6e3501202a0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk B p10u3d4 p10u3d5 29 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem a0 : Q 0 [0x28130c624249,0x4cac110a9248c004,0x826910a31321a024,0x925b65513288f123,0x341a52a4b6caa172,0x4b2caa17214dc565,0x50b284f06d0ba904,0x660a428a9430222f,0x189092d221462629,0xa9822156814a3122,0x4126036d8dc0e07d,0xc8c22be0dbcc0f23,0xb1b81c0d395059ca,0x8208381a706c1670,0x6cd34df4df4db4df,0x41a4184164184dcc,0x31a04a405dda021d,0x9208d30019816183,0x6dc94dec110a0c80,0xd225b10320935304,0x42c0402008601400,0x402c040900a1010,0xa06ab2120002000,0x10c20794350000,0x5341400d40a10d5,0x5d56216b6a371] := by decide +kernel
theorem a1 : Q 8 [0x24,0x9249b4996568a249,0x24da4a24a24b2ca3,0xaa24cb6cb6c2c802,0xd801280100a14148,0x4c8050112006601,0x40253aa0a428a492,0x490c82c924905934,0x920b04920b206e41,0xa493492482c92456,0x120b20a2c828264,0x828b20a284e40245,0x22b00b4d9b6c0e07,0x9c0ab91076007c6e,0x7120ab89043781c,0xe055c2838dc6ca6,0x8a09a082283082c8,0x48091480240a,0x2d1801c004a04a44,0x92542089180a28,0xa28a2ab63a492453,0x18a28aa8a49228aa,0x8a48aa96c5445318,0xcc37b68410b6341c,0x6276044c2820838,0x15910092b62a6164] := by decide +kernel
theorem a2 : Q 16 [0x420,0x40a8006100a02089,0x8000b044c0881249,0x430b21a800,0xe405000411205,0xa1016d04363d01bf,0x5028ea13005a8226,0x420560160011,0x3000c80354e844c0,0xac9008034e000000,0x297294014002a02a,0x6490005284c80054,0x12a1015124822492,0x486b90d7010c1924,0x90590d0640dc1648,0x37241437206cd0d,0xea686f934371250e,0x11292070885490c,0x4c4b6c8624245090,0x6522492581e70ad6,0x58a491a0e590a963,0x9639625658e19a14,0xdd51bce3bdf64924,0x14511c915804160b,0x5915801320b20a8,0x5264162b00264534] := by decide +kernel
theorem a3 : Q 24 [0x92401f9159249059,0x2414492532492492,0x4164561a01b00000,0xcb20e4c8540005a,0x323e80020990a800,0x84c8f410532294aa,0x4524b2c8a3924552,0xda541e52ba14aa01,0x740acb23ee59640a,0xd083b60b00ba0515,0xa1b862703cb1802c,0x8431208494010d86,0x524a62b249295428,0xad3638aca6492052,0x994ea46601f1594a,0xb20d64a6694e9249,0x24162be96e2a1bb1,0xc1a7b2482c1641a4,0x82c16414482c17d0,0x9cf60a0cf60a28d4,0x16419249241653e8,0x7c543763948d3d9,0x24160b15828d2416,0xb1582890582fa63,0x8afa5b82833d1a83,0x6823381bdb604104,0x670821bc0eb91d8d,0x41c0e84167220e0,0x7021bc0b38366e38,0xdf750410d830821b] := by decide +kernel
theorem a4 : Q 32 [0x401,0x9005a840041200da,0x16850414002f5,0x2400224404134134,0x1345051e457cd018,0x268204e09a09a282,0x49a0b2682e838ba2,0x8229aeba09b6f223,0x345365371346669b,0x2ca6e3a9a29a6e32,0xeda1881d8d808a01,0xda022cc0820c0455,0x910702b221131242,0x4924320b24924164,0xd2482c12482c81b9,0x692493052492435,0xc90363492482c80e,0x920b24127b0593d8,0x1b0d821b82807597,0x6d0e0b6341c26576,0x44c282082b620e0,0x92b622616412492,0x2b22b1554b724555,0xa2aac01f9298100,0xbc94c8a8664a6532,0x98a86523269a4924,0x9298acf5500c01f9,0x1556400c9298ac82,0x486c9ec54326f26c] := by decide +kernel
theorem a5 : Q 40 [0xdb6070381d082,0x4e47023e3703a907,0x2a09395070381c09,0x385370269b69a282,0xa820920eb9557458,0x79c02cac8ddb4cae,0x411e6d01a60995d,0x1040c824c3490371,0x593d9206d50a2bed,0x8e2b00fe49205037,0x2994c0de0db3206e,0x6e60dc0dc9a6924,0x32403f915924920b,0x22b3491992416092,0x4964566924034924,0xf6482c14361386b8,0x466490582c80490,0x58286d2703705120,0xb050d84e4520a282,0x4320d336d8dc0db9,0x18457c197995e441,0xdb1b8167120a3890,0x702082ced41476a0,0xe36d36d36536d34d,0x610590610510417,0x4137104d0d828f22,0xbe6f389b88206e09,0xa09bc8289a09a0c2,0xe8389b4ba1be4966,0xbaee209a6e268ccd,0xb4de4d0d9b6fa69b,0x89b80dd4081d00c0,0xcc014e8204027510] := by decide +kernel
theorem a6 : Q 48 [0x6db0381c0ab9107,0x9d813f1b81cc82ae,0x541ca8381c0ab850,0x71b8df4d14dc0d20,0xc20b2082cb320c0b,0x3fa341781c0c0100,0x71b2020db44a54f4,0x3a8083b80281041,0x56a08a415a82990,0x4b144a22302,0x8000092240a00090,0xa89028c465412890,0xd84c0b814c81712a,0xc9249058a86cb715,0x35d6e0d21924160b,0x203a482c16414482,0xc0dc8086e4145048,0x38b2086d18000002,0x18590d40000141c8,0x508202d029bae,0xa85a0eb484c2d6d5,0xa838edb4316496c6,0xc06940a5879f4980,0xff2051008301a56c,0x41c81456440de61a,0x6524924a62b29541,0xd299248037919253,0x159049ccf64064a6,0x5391441052a91492,0xcb228e4954a83ca5,0x74295c8b2902b32b,0x2291cb2c815a5076] := by decide +kernel
theorem a7 : Q 56 [0x1b7216,0x22740a2b006d0862,0x7030c81619a0514a,0x8600a40ac15c89,0x4e8244eb602480c3,0x540028015d206092,0x422791592494c920,0xb0492492532482c9,0x21a10f62b6434636,0x174d0415e481d241,0xacc8ea92e00d741a,0xc8db1a69a0907235,0x326817634d374a6e,0x5166180594903b49,0xbd00b332904ca410,0xd52a868366a62146,0xb6216020f231a083,0x4900826e904574a6,0x6949b3419900e40a,0x646c083123520a48,0x84161b120900b209,0x2448c69a9023023c,0xe8d97020836d0802,0xca051832da401004,0x281408209e0a641] := by decide +kernel
theorem a8 : Q 64 [0x105,0xd04d0d82686c1379,0xc4dc406b305106f0,0x4d04d0419cd04d61,0x828ba086cd0dba6b,0xaea21b2d83a9a6fa,0x1b34d0d9a33d4d34,0x366cb69bc9b89a0d,0xeb05a018174029dd,0xa491405f03020ce8,0xd971b209e8420a08,0x16509403004209,0x48420b8020141661,0xa0515948081ad40a,0x200432010c81a8dd,0x81c89c3dc89c9900,0xb504cc000124402,0x664800b60020a200,0x44c1ebb0104d04,0xd04d04d079349018,0x8c14417c13413413,0x41a4d24155d04366,0xbae82692e8a69a1b,0x37d0d9a6b268a1b3,0x7d0d9a6926ea1b37,0xdf42252581624811,0x2224200895900120,0x92d0802ac084a492,0x486b9206c10c1924,0x90590d0640dc1648,0x372414370370d0d,0xeb0361b3437c8375] := by decide +kernel
theorem a9 : Q 72 [0x5200196289944,0x6050c80004112050,0x485a51368140c9,0x12aa4c0a81653205,0xc4d2082e826826da,0xb26ca0b268269a6,0x826da090cd941219,0xa0baebbabbabb8bb,0xa9ae9b69bc9b29bc,0x9a69bc9bceb0b379,0xe5e5cdc41480c6a4,0x61e44edb61a2c0dc,0x1bdc60b0d3b02980,0x1d08d0d3481cec3,0x401b000683004c3c,0x12270489cd6d828b,0x419c1719a013489,0xd3b8830036d43100,0xcc6808600da10c4a,0x6a354c890b2b649,0x1512492482c12416,0x49058220a9e145c2,0x338458467005ee8e,0xc1514d11a6c8a9e0,0xaedb69a2da604e3b] := by decide +kernel
theorem a10 : Q 80 [0x4a48c3d36d30d22d,0x1139a03e9372461c,0x8ac12492532482c1,0x24814921322b0292,0x4c32c1622740a2b6,0xb210c482b40928,0x8043006a46ac15c8,0x94924903b228e451,0x291496c8d3964436,0x9659645126acb72a,0xd041061a72391492,0x4b6caa66561e2466,0x834ca9525b6550b8,0x942a596550b89429,0xb8acaa16531e2436,0x2342ef4119836ad5,0x2492db2aa5c48cc4,0x68952a4b6cb12854,0xb2c85c4a14dc5642,0xcb890da17020b2b5,0xc492004400024004,0x949fa227445e88bd,0x103e03f42ef37a16,0x22f40a2b02062502,0x8859190294a8aa50,0x410052532242c99] := by decide +kernel
theorem a11 : Q 88 [0x49,0xbdc96471b90c482b,0x480831028a94a990,0x430396c8949254a5,0xb6c51281fd25b659,0x144e2234b1069f56,0x54ad697565b156e0,0x41669d8e44000524,0xc6000903fa009019,0x81280a484c0140a,0x12a40a2808202a04,0xa2a244924824915,0x80823f060e1b5c50,0xc5ce00f9a9b49405,0x2da2c66f897f183e,0x61f0687805f20fc9,0x249059ec54365b8a,0x8d3d924915828d24,0x82c560a2482fb15f,0x60a0cf4124804119,0xc0dc924814a64920,0x52482494e948d6c3,0x7daf4fadcfdb25fe,0x8078cc1dc5145145,0x155549641dc5318a,0x28aaaa48a28aa8a4,0x8bea4c524531da33] := by decide +kernel
theorem a12 : Q 96 [0x54ca2,0xd1633725f30708fb,0x9dcc0ddc6124423d,0x6c44904552105414,0x54044e5914360b62,0x4380b2200b9d09,0x6a84009344104805,0x402e50102243ee,0x905d40ba16f42dee,0x81781d88922ead88,0x5120148836024815,0xb118475694414453,0x24890540a68b603e,0xe5ae6ae10eadfcb0,0x271d8c0826f3a480,0xd250301101a4834d,0x42c887764082330,0x40bb0208208cc1c9,0x647022b524990c4e,0x130281446190c860,0x702b6db1c890603e,0x8db02e836dc0ec0c,0x439b8d820b81199b,0x31b0e94e860e0158,0x28114e0410703fe] := by decide +kernel
theorem a13 : Q 104 [0x92496da,0x544a9525b659144c,0xa234aa2b2c725aca,0x6e2b29512ae07220,0x8ce5077d2e46494c,0x9249a400cbc11b8a,0x189b7943840e85de,0x49059240dc5692dc,0x1448ac9248ac1749,0x241458aab0512456,0x2b05d01228072a88,0x4e2b2492481b8a9a,0xcb7050a49248ac17,0x2924162b051248ac,0x1706e026900b34e0,0xda315046d8134f7a,0x4825b81da20f8220,0xae39b8d8502023,0xc029dc0104184114,0xe04104104660e452,0x401492596c66f907,0xf443e41f0687ae78,0x79e488c922920910,0x99704be249c2e38a,0x1c03fc2ef249ec92,0x6e2a6b2dc14288c,0x9248ac1429241437,0x150dc144922a1bb1,0xc17404d22959181b] := by decide +kernel
theorem a14 : Q 112 [0xc0a486e340f7,0x9e784ba2d16ade8b,0x1d9a68d00301753a,0xbb0006a041d2208,0x390349d0040d04d,0x84004d051269a14f,0xa6a40cb6c62e01d9,0x64414333a531d066,0x94ad8a813e06482b,0x815b6da5cecc03ac,0xff9d0427e1a08741,0xd036e88287757644,0xee20828d77621d40,0xd56ba29ce9a6ec5d,0x912a022427d24a50,0x96112c4414227481,0x6a26c022404b8080,0x152489900759fdd3,0x410978867410e922,0xb1d764ce8cdd488,0x507512681410413,0x5d04174d34119bb1,0xd4088a3b1d422081] := by decide +kernel
theorem a15 : Q 120 [0x2492492640a,0x7c18387b7957f1b9,0xe36cd71a512da256,0xc84c65f8c5f50f1,0x1b9b43c8b49b001d,0x81344869b818003b,0x234d0af00d355a8d,0x94d04d19a809b8dc,0xa269bc833436437,0xf646e13ffbb9d0d1,0x6e3592db6c0440fe,0xc10af048dcdabf06,0x860a2c171a49252e,0x42bf2c924aaca5c,0x932aa52e59139158,0xd4492895722b22b2,0x3848053408240281,0x2640448a043de9,0x6fd157ae1a16f751,0x6076244abab62125,0x1052254048641138,0x475694414451256a] := by decide +kernel
theorem a16 : Q 128 [0x49249058,0x24164884039f1d70,0xa5e0dfc417837e68,0xed25145441960160,0xffd26f8c5f07fba6,0xf9b69373686cc10,0x7ff4ea613e60e16e,0xdb71c80536080080,0x500a1050a091088a,0x7d3ad157a75a8177,0x519c0ee60a086c00,0x147b6db612edb357,0x6d8ee47514d1c682,0xdb810741744d63ae,0xc5290e9200403ab5,0x340481ae80e9a6a2,0x5d44bb00c5315e74,0x10b786ece82e89a8,0x81b75d99d854a400,0xa756a68c8d7406f,0x3ae9aeec4dc8c895,0xb75910924826704,0xa2b12c7459110510,0x92012005c1244a] := by decide +kernel
theorem a17 : Q 136 [0x400c9241004321,0xc9bc31faa7a866c,0x53e4de61c40a9248,0xab0182e40836fdc,0xd7dbaeb351668539,0xbcb35a7b1a01376c,0x2038434de70269a0,0xc30d144345904936,0xd811898a4d8141f0,0x621c141f36cfc125,0xf0479f20fedb0301,0xa00011d82db05f6,0x6e53825ae0823820,0x9f20b24925315f4b,0x7050a492414594ab,0x5d299248a8a1382,0x8922b15828915542,0xc8ca6490592482c9,0x2482c920b2442003,0x9f1d716fe05fc417,0x8a2e077169228958,0xa458118f06a6091b,0xba4be0a6c11bfc9b] := by decide +kernel
theorem a18 : Q 144 [0xb0046741,0x34098328f1d8f786,0x78fbaa78ec33cd74,0xd74d74db5d44d65d,0x34a6690dd2994cd7,0x512992e9aeba4377,0x521baecae924375d,0x77521baea2e82c86,0xebaeebabae80dd01,0xf2f2eea292856591,0x9108b2c89f897f27,0x7e2370497f113a17,0x7986596c4bf24926,0xd29591000432d8e5,0x9200adb6d91d9137,0x2524d3123f4c95c8,0xdc97c91c89dc7249,0x241240407af0f6f1,0xede11bc71c22705c,0x66ec24d010060db6,0xfb3cf0c72d70571d,0xc34d4ea38d0431e4,0x92406da9d441ac84,0xd74008034d01206,0x9a01aad34d4c9a89] := by decide +kernel
theorem a19 : Q 152 [0xc685,0x346809a3b7db6d,0x161ce10ed31d8224,0x931b820cf0c76d87,0x3a2f96d31d829458,0xd49c648e16ee3a1d,0xcc1bdc720324c369,0x2200b8c13c705c66,0xb7383430419c171a,0x1264820964b26f26,0xf07fea19b73cc3c9,0xb0ead88591092084,0x8024b22248b62108,0x841505304837d224,0x1581379d2480a00b,0x208809a802482100,0x4977008020c20800,0x8208308289000000,0x240400240201211a,0xa0154439e8a7d0f7,0xa0d743ee5354f03b] := by decide +kernel
theorem a20 : Q 160 [0x24b259,0x2cb093227e9e7c2e,0xf8cbc1997d27e85d,0xd60a491099019617,0x7c9dfaa7a6dc15c7,0xc45e85de2a52c822,0x648201169e7c4bfa,0xa7a860c93e22f42e,0xf9205dd9d448e1fe,0xe3fd99bb8cc3dc79,0xd911a0e4e3257a9f,0xec23dc6c371a5902,0xa07206434cdcd7a,0xf74a7cdfd9ae334c,0x3c171a05407440ac,0x44699b9af6ee983,0x9a15e69e39a44e0b,0x8e1a113001248049,0x9048220d7417e9,0xd6b8685bdd46703b] := by decide +kernel
theorem a21 : R 168 4 (p [0x492c92491194983,0xff26f197e4dba47f,0x8c3d26e692490012,0x13624de50e26e3,0x6bc61a4da496c148,0x100564de0ffc9bc4,0x6e6dcf113a4d8000,0x906400920020803,0x684195a50f795e9f,0x1a9cb25e33b5cac3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21))))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk B p10u3d3 p10u3d4 172 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem a0 : Q 0 [0x49248a45125a5b6,0x55128b0f13088d12,0x914500fd6876550a,0x884f13088d0a94b9,0xbf2b096d0b8942,0xa21352a974385795,0x84b6894447898446,0x89457601f59542e2,0x50ba905a60b2801e,0x9249295238dcaab7,0x161e2456bb56a01f,0xa48a38dcaa171285,0x494a91cb2a85c4a1,0x5d59542e250b806e,0x8cf2b096d0b8a4f1,0x23341a15149e0dba,0x3775403db6d8104,0x187220d39185860b,0x3caaf23a1db030ca,0xd3a9059d4ec0e06,0x1c8834e541672aee,0x407b1069ca82ce5,0x4df4de4db4de41a6,0x12de9655582cc223,0xd2cbdbc8e876d81c,0xe069c8c2c3059e5,0x5791c8e44d01e441,0xa6179e5612d82cf2,0xabcaa213d8dc0c32,0x834e5612d82cfaab,0xca8381c0d395059c,0xa9a017c0fa6fa6db,0xbd06906105906149,0x2291492db2a99958,0x78919a0d32919666,0x9152a4b6caa17128,0x5065e496a5d28cc0,0x6e854427a5849685,0x94c6a547205e550b,0x89429a0b59542ca6,0x3c49ad7685de822b,0x6d4434922914b14,0xb6caad416c3c4dee,0x46b548e33348a017,0xa4b6caa57129540b,0x52ea456cb42a213c,0xcc24b4282d46902c,0x1058af528505a8f3,0x22b59a14a6b2a85c,0x4a175208ac16510c,0xd35d35d35d35d84d,0x840602774366f203,0x61bbacef166f201f,0x35d35d3402ee80cd,0x85d0d9bebba9be94,0xcd05ba0b29bb094c,0x16035994d9669add,0x194cd6ee20b7436,0x2b85ba1b77574360,0xb85ba1b15c2dd01b,0xbaba0305801dd0d8,0xaeb6e80c06d37750,0x1c0dd0182d664384,0x87a90f52198e3664,0xfd4460b8417aacc0,0x1fa80f5e4c7a84f9,0x8417090c86433190,0xd460b2182c864351,0x90d260300390c164,0x30592d560b25f2b3] := by decide +kernel
theorem a1 : Q 8 [0x6b8,0x4d61b3586cd6638d,0x993c365b35c6c364,0x3840de1b0186f931,0x86c27c86f984d66b,0x3598cd6a3359ac86,0x6b35a8cd693359ac,0xf6fef35f2b359f2b,0x33592c5145145098,0xa1309c4c51552daa,0x492284c262819c55,0x4b62924815c514c6,0xa8a13244628a6314,0xc6a96d5ad9223244,0x6a8a88a047645145,0x145145318a1356b7,0xe9368a0671450984,0xd5149b45145318a1,0x3545245545c4556c,0x62a4c911eb0301ea,0x492492492caad945,0x14446484c9249259,0x55b2888ec6492c92,0x892888c909b24c24,0xa2232527cca888ed,0xf992132446492492,0xc92892d144924461,0x3899213b606484e1,0x2f9213240ae4da4,0xa24a223b1b24a24a,0x24cb6a2abb616451,0x45098a1314514556,0xc749248a1331987c,0x5098a63145155149,0x27d798a6344c7330,0x278a1314c6135452,0x5762ab5b15114c62,0xb35a28a28cb2c258,0x719c28c22344468a,0x38ca339614557088,0xd111ca8c28c35b46,0x111a2a319acf1c52,0x6bb3de30384978c0,0xe184670f30f31b87,0x987911c24b023c20,0x387987987911c223,0x3d8af9159ee1e446,0x2b0980c567b01f24,0xb01a4d6713e556f3] := by decide +kernel
theorem a2 : Q 16 [0x1,0xc02840080580a12,0x140020140d56424,0xa237ba56ba397a6,0x5a3efa04b8206f40,0xf0000010c207940,0xb000000a682801a8,0x1421aa000baa1a9a,0x1b00b7dfbb1d10e0,0xb39782d160b04780,0xc13e0b00382e105e,0x20bc45708ae3788a,0xc47888d679b04be2,0x3c79879c4562384,0x260b058ac162b058,0xac460b5180c11e0b,0x1582c56bb05a4f97,0x9acc17cacd662b79,0xbcc0003219655600,0x1412a5c890a86591,0xa802da6304a94224,0x2acb4dc0640a0564,0x10e8328994460516,0x8b40b698c12caed4,0xb8568994461564b6,0xee054132054882,0x6f05a6291451451,0x4514c6284d5b1d24,0xb2298c514556926b,0x6c96c5145318a135,0x4524516062a4d516,0x51552dfbf364b623,0xe6d2426488c92492,0x5925125a2892484c,0x909db032426892c9,0x9a22311924da4a2,0x4b25111922364944,0x944996d45076c2c8,0xa28a13142628a931,0x4554cee1b2491426,0x9330f8a131410e28,0xa2aa1b2491546298,0xcd6f315468a8c462,0x8aa335acc545462a,0x8d515114566bb6dd,0x6dd6dd4c7688e060,0x7fc747ce3681dedd,0x6dd607688f1b71b5,0xe643b577a98c86a3,0x81e6c064305aeedc,0x7581e333d5278cac,0x6b3d5269301eb0b] := by decide +kernel
theorem a3 : Q 24 [0x21c24,0x3d487a90e37a82e1,0x588f52daccafe0b,0xfd407af3af3082c4,0x7084c86432190c16,0x430588c86a32190c,0xf60b72182d764349,0xf2b321bcc86ab79c,0x920b2492024482c8,0x28b20a20b20a2c82,0x8a139009048ac04c,0x937b9272f25964,0x9f7c956bea06701f,0x8ec9249249259651,0x25a2888c90992232,0x4925964466345944,0x475b249649449444,0x6484f52512518192,0x9397995565b8496c,0x96e49241452dc920,0x244160b059158099,0x20a20b20b1580912,0x8012dbf24fde49c,0xbc93db9267f6410e,0x2f2dfaaaaaafaad,0x2adb0345557d5695,0x59569a695590dfbe,0xdbeb30aacdeeab44,0x39a5ce5f034c3aac,0xfe0272d3c93d922,0xa249248ac120b249,0x5924a6481b91591,0x50ec90000dee15ae,0xe5e196130e00ee0,0x15e01f39c9249249,0x48b7416482882c92,0x4a60b6482c948820,0xa01b4def69fbed3f,0x7ea72fb530f6829c,0x2e73b6dd6dd6dd6,0xdc747ce223d1e6ed,0x2d82bedd6dd6d053,0xe36e2cbb4b643b54,0x7aa8c86032182c47,0x5b89daa3d7549a8f,0x1d6078f6d77880c1,0x3f8a0d060369eb5b] := by decide +kernel
theorem a4 : Q 32 [0x5b2dd6cb70b2db,0xccafe57f5992c21e,0x5b08396de65b07b8,0x3bfe60df79d6fb73,0x385c2c18f0b59ace,0x4925329a5e724162,0xb4843e2be96e2a34,0xa6980ff90582d213,0x8afa5b828c0e793d,0x82fa6382c560b484,0xc5b27b3d82fa638a,0xd25b8afa5b8ad35b,0x16e860b058ac1418,0x17e0b20f2e23249,0x24f653059e86c20f,0x1535d6e7a0d80ff9,0x29a60b058ac141b2,0x4f6530582c560a24,0x160b1582bb20be98,0xe0a1b49c54376382,0xd29316ba03003775,0x740731000001219b,0x41ee19d5561940ab,0x452000090cda4b0c,0xeaab0c83086c0048,0x243209415a290482,0x43209342b406cde4,0xd955a888c7b6bccd,0xe4d855a888c7b6fc,0xf53a1db60702ce46,0x1077828f24bc883b,0x434bcf52680f520c,0x3ebcf13088c1879e,0x5e26909e073e3702,0xce24147120c21b07,0x2ce24147120e06d,0x36d365d683c9a0c2,0xb20c20a324a6532,0x490594fa0df8a86e,0xc7291a53efce533d,0x924160b15828d3d0,0xd835e0b484e7bebc,0xe0be98c1f4f60cf9,0x4cf6982c162b0504,0x390582fa638afb5b,0x82833d04306d0457,0xd628a28a6314514,0xc6284cc71356c749,0x2c8a63145145318a,0x1356925914556c74,0x84c9358a63152663,0x899ac5945a426132,0x4476aacf66b04104,0x134d36504667b063,0x9b0965cb0e08ccd0,0x4db4184105d34dc4,0x194d198329a0f26d,0xa0c26826ca0a26c2,0xa269ac136d04d66,0xe2ee27b95ba3305a,0xcc1c5d0d90cd219e,0xc16e6e2690e15d9b,0xce30334f669ac672,0xb379849669ac672b] := by decide +kernel
theorem a5 : Q 40 [0x323a1db6,0x70381a7230997c1,0x67955e4742892f22,0x680f220c30830c24,0xbcac25b061e42ff9,0x5442782ef8dc0c3a,0x1069ca82ce541c0e,0x69ca82ce54de703,0xe9be9b6ef41a4184,0x164186494ca640dc,0x90581b3585be2ab2,0x733bc0d8d290dfce,0x5302cf2482c262b0,0x363435cf61acd615,0xf82d21386bf5e705,0x35a8c135db21ae1a,0xe0a6b51c359ad670,0x504d70d70582c560,0xa0c04305904570d6,0x1680050c8b4336,0xaad620a64522d000,0x14322d0ca0991480,0x506b5882ca64520,0x27e05168d6d5594c,0x2b42a2d14c62db7b,0x6a534d60b2ca6651,0x18f6d799a7b1e9a6,0xba6ba6bbe9b080c2,0xaeeea6f2030a7bb8,0xcef466f2e9a14735,0xd35d019b0bba9b6b,0xb89b6ba6f2533456,0xefa533580d665309,0xf9a437406532194c,0x566bba9ee06eeaee,0x2eea2b81ba7b7717,0x7535a8dd0180c26e,0xee20395ba0335acd,0xdc436e8ac0608f77,0x57406e8af1818208,0x209a69a09b682333,0xd9c7cd94b2e62704,0x666c20c2082e9a68,0x23337506d37106d3,0x6106134134d609b6,0x82c9b282c9b0820b,0x7456086cdd5dd4f7,0x377121cac1d4dd4,0xd70334f66e269ecd,0x611f0710d9a2b957,0x66f3ac2cde65559a,0x2bc6070c23387987,0x931c24be6370f308,0x4be101c3c98e111f,0x30f309ec567b31c2,0x13e4567b84070395,0xe6c6613018acf603,0xe4964be566b3e797,0x9bccd709ac366b0d,0x9acc71b32786cb66,0xb0dacc870849c360,0x30df2630d84cd70f,0x309acd66b319ad46,0x6b3590cd66b519ad,0x266b359ec23e6b35,0x92c97cacd6643e56,0x64b86119c3cc3cc3,0xcc2b3e447092c22f,0x80e1e61e61e4470,0x96cf62be4567b879,0x118ac2603159ec07,0xcaac069359c4f979,0x92f9e566b3e5e6f3] := by decide +kernel
theorem a6 : Q 48 [0x924522,0x925b6556a0b61e26,0xf7235aa4522925b6,0x550b8942ac65c2b4,0xbca8ad968544278,0x984968505a8d62a5,0xcb2a85c4a14a60b5,0x954282d478935aed,0xb8d608ac121a21a,0x4920daf513bb5da9,0x71b902f02d6a9201,0xaf5128974dcb02d4,0x28d68d68944e5960,0x5a21a2416bb449ad,0x46e82c068b46bc6b,0x40bc0bc702d141a2,0x192a3c0b7457816e,0x9ec1619fc0bc0b04,0x104134d365061341,0x37d04667b619b696,0x5cd1e08cc105d34d,0x94184d0466686c1f,0x4dd41f4d04d94105,0x9a2b04df41a4db41,0xa5d0182dd058389a,0x1b74367b85bba9ae,0x6086cd0d8ae166f,0xbcbccdd79819be82,0xd46686c570b34f66,0xea69ec1619f86115,0xc27b87959c24be56,0x72be567092c32f08,0xe1e431f0861f987,0x961c265f3d8af9f9,0x8ac2dfc8acf73386,0x66030a78ae160315,0x9ece3e0381f2b3e5,0x67cacf95982083cc,0xc30219746cbb6041,0x761bee001651b28d,0x810bb8320216706d,0xa10059c6c28d361b,0xee04560db7030a36,0x5c08af1b0e0610a3,0xc0100508c82084bd,0x2883024f8104b82,0x2904108be4cc9249,0x3d94c1653e863e2a,0x1bb1ca4033d92416,0x531594835830c93d,0x94c160b158289007,0x370582c560a6c82,0xfa639efaf38afa5b,0x9efbf306184de4db,0x4de4d9753a1db607,0x2ce4610c3828f24,0xbc883b53a93407a9,0x59f5e78984460a3,0xc92f13484c186dd8,0xdc0b38984460a369,0x2f120c3a10702ce2,0x4147120e06d36d36,0x5d68233341841641,0x841476db6041059c,0x8c2c3051e4979106,0x1c8edb026b061059,0xccc2ab051d49799d,0x81c0b389051c4830,0xe45dc0b389051c48,0x30ec4db4de4d94de,0x4186106144460c36,0xbcc185111830caab] := by decide +kernel
theorem a7 : Q 56 [0x49,0xb05986814565b36e,0x6c02196c74d867a5,0x3300591155291890,0x10c810402c8c4a05,0x1189c0c2b220a696,0x591382b913913202,0x94c36e1d29b0d22,0xff76eba6b6e3a082,0x205334a7a0af435,0x94c19ee298ac14d9,0x621ad43582990f60,0x90c21886530456e,0x8048653453c0b74a,0x78160164a65369a2,0x982ca7816e822b29,0x83094d10dd003751,0xca6877b6db02082,0xcec456c3051d9faf,0x620c391db6041059,0xc4828e2418723a9d,0x4838167120a389d2,0xd25315e059c48ad7,0x60a24399e241219a,0x7b341781608af02c,0x115a2bb06164960c,0x2888c115a21af497,0xabd4913bb41a4703,0x902f02d6a9b6bd49,0x1289341cb02d4281,0x6816890dc2d120b5,0xde0da05e15af5128,0x92982d6581688781,0x72e05a2bb44324c7,0x81668af02d10f02f,0x2f6c33902cc340a,0x2b2db645c040c4a0,0x51196464d0e00b21,0xc4e0615353b4209,0x4c02cad2a0515817,0x8185605a2e08c8c4,0xa0511090d34b0391,0x382b9139138d9002,0x6b0d3b8820ed8d74,0x735201d41b6a771,0x18934119e361361b,0x8036d43106e90040,0x1c69a8b8206c1b6a,0x36510360d469a09a,0x33055a68f4d5682a,0xddb6d81341674a33,0x618289ee67a5061c,0x8ed8d7a904d059c4,0x828e2760702ce241,0x47120c3917702ce2,0x41471391a41d5d69,0xbb8e058233779199,0x2c185111823319ca,0xc119a2830611992e,0x494ca64920b0366b,0x61c5564e67781b1a,0x521bf9ca6432486b,0x84c4606c1d0d61b7,0x9c35c359ac34f05a,0x4270d7ebce0a6b51,0x826bb6435c35c161,0xae0a09ae1ae1ae1a,0xe1ae1ac135c04304,0x16cd6c135a22386b] := by decide +kernel
theorem a8 : Q 64 [0x1299ec924,0x90594fa69f8a86ec,0x72900ca6530d7299,0xefaf382fa639e86e,0x1705a4266fa43924,0x9ec167b053640f7c,0x9ecd6632935d9ecf,0x67b3d37d9e8b4d96,0xd799becaab9ecdb6,0xb1a7d028acb6874,0xa760ffc924129199,0x40a222bb006d1894,0xca3138185647604,0xc4a065196058086,0x401481593382b933,0x9131d04177906ba6,0x9f453059ae9a1f79,0x243607bc186b05de,0x442187754530589a,0xec0e77901074a7b0,0x75086d5d7403aba,0x9dc1cf75d01ba016,0x5d743ce9dc5ddcba,0x6f2e821df756ae80,0xdbab5756a9249148,0xa58dcaab7161e245,0x6bb56a4b1452291c,0x6e550b8942a95229,0x659542e250aee203,0x95a4763092d0b8a4,0xf623395a15109bab,0x2a85c4a1706dd69b,0xbaa2183e83c8209a,0x9a48309a09a0304,0xde418410eb83eba6,0xb07934901a0c167d,0x319a6b07d34060fa,0x6826920926826826,0xf208addd466ab049,0x74174137975a66c3,0x29bccaab37924c66,0xc26f26f26f26f26f,0x2955ca4922406834,0x8e072e702d4298ee,0x9546b4aa24068344,0xaa1334d60fba95ca,0x48944e596e510d12,0x897439eb2dca21e8,0x65dca22344324c7a,0x1379379379c0bdc8,0x208209a09a09b683,0xf265f36501cac18,0x4d8418410e382e82,0x6fa0fa6da0b26ca0,0xb20c3e9a09a09b68,0x2c9b282c9b0828f2,0x4b740609babbabb8,0x83a9bcbb89b69bc9,0xb29bc9b0ca23379e,0x437e6f32aacd8792,0x5a4924a548e072a9,0x995878919a0d3292,0x5a1c7620c39554ca,0xf3c486d06a94b429,0x1cb2a85c4a170ad2,0x2eacaa171285dec2,0xf342ca63d6c2ab42,0xca6337d37936d379] := by decide +kernel
theorem a9 : Q 72 [0x49,0x25324f4492492492,0x9124927b24562915,0x9049e148138e131e,0x196116027e043f19,0x6531d8209a09a09a,0x2828f25d73413406,0x891c13413450553,0x4134165d07174504,0x535d35d37de4b668,0xa69b89b29b89bcfa,0x63361365b4d94dc4,0x69c70f398dda6db,0x1a2c06d30184dc0,0x63b34d74d74d74d7,0x753790188fddc677,0xa33797619daccd84,0x46e6ba6ba688bddd,0x4db5dc4db5d1139b,0x94cd35ba6b2994c,0x43e690dd0194c865,0x384d6f33416eba1b,0x35bba9ae06eeaee2,0xeea6b81ba7b21bba,0x9ae06e80ddc5d019,0xac40ee8cf5745603,0x59ba03d616e80c06,0x21774578aef6d0c4,0xec6c0458083a022,0xcd8106022ac882b6,0x20e895882409bdc1,0xeb82db05a6d35d7,0x82d30425e08ec010,0xc028000805808120,0x142020140d564240,0x4968e98ee9b684,0x1e916a960849d32c,0x43081e50d40,0x14d0500350284,0x354001755885ada8,0xdc416b470e7bbdc1,0x6db05a2c16f47018,0x81c16cbdb53a1856,0x7b02082ce46134f8,0x28f24bc883b61983,0x83fe0b3caaf120a3,0x8984460f391d4ea4,0x1f41f4167d79e461,0x25828f24bc8d25bc,0x8d21f7c0b389051c,0x4830e06d343ae6cb,0x98ee6871f028830b,0x25b06144460a3249,0x2994c90581b359a7,0xe2ab2733bc0d8d24,0xa65324660b118282,0x2b924161ae2b0d60,0x879186b9ec17d31c,0x359ad771535d6e1a,0xe92de46982c35c56,0x1ac6051059051051] := by decide +kernel
theorem a10 : Q 80 [0x1a8240b40496,0xa4826d418240a3c0,0x920350ca446a06b,0xb5c5621d08600b3c,0x39a7cc6e0b38f82c,0xe3e0b458ac2de0b4,0xda50c0851e312125,0xa4428c4c53530442,0xad02946244824c06,0x2b7e0ffe143e49be,0x33f82167924a6492,0x2b05a427856a5324,0x922b05124922b05a,0x5262d42c91582d21,0x3ca53290b5428b69,0x5bed4c7dacb159f7,0xed0affacb158ef6d,0xbdd8104167622b38,0xf828ecfd7b1061c8,0xe143ed8104167320,0xa399061c88ac97b0,0xacdf43781b713efc,0xc194370bc4e05fa5,0x3c0b389051c4822b,0xd88369a7b365c0b3,0x65f4115a2bb061b4,0x960c2888c115ca27,0xfdb6370381f72309,0x75c1b7981e476370,0x381a72a0b3950410,0x7034e0d82ce0d9a6,0x9be9be9b69be8348,0x3082c830f2277e4c,0x6e1b76d80d17c855,0xc105d04dd4137504,0xdc414792eb9bcea2,0x6f04d04d044be6f2,0xa2682e83a9baba6,0xa2eebc92cd74db75,0x34dd4d3753793750,0x19e1cd3e63761b6c,0x68b01853c0623f0,0x1b8cdc26f1a04a40,0x5dda021d92082470,0xade1f76d899d161,0x4711b8330225f06d,0xb929bd822141901a,0x44b62064126a6088,0x580804d2b79a2573,0x43deeb6cd459a22f] := by decide +kernel
theorem a11 : Q 88 [0x1b6db02682ce946,0x669f0513dccf4a0c,0x391c2afdb5348268,0x2ce241471208ccd7,0xb038167120a38906,0x1c8bb8167120a389,0x61b41d5d01bb8e0,0x1ba03d2830a28304,0x66cd8c119a283061,0x4446924903b2289c,0x8b291496459c92cb,0x2289c8d5b956e408,0x3914cc278784c6f0,0xb6c068be431f08a9,0xe14dedb6c0820b39,0x18454e0a3c92f220,0xc391d0ed81061f41,0x67320a39906135ec,0xe059c4828e24187,0x22ee059c4828e241,0x1ec4db4de4d94de,0x4de7d06186660c2c,0x96c186125830a223,0x44a4524b2cb22ca2,0x5120f289d0a25205,0x6459d4acb2c8112f,0xa056d09e1e134fc2,0x69f19b6d868b8430,0xf0a6c104104d04d0,0x4db4187934f9b280,0xe560c26c20c2082e,0x826fa6b04db41679,0x559b2eb2b0590610,0xd9a09a09b682c9b2,0x82c9b0828ba25704,0xdd5dd5dc41d4de5d,0xc4db4de4d94de4d9,0x7d36194466f36bcc,0xde65559b0caab003,0x2090004932482594,0x18243200490ccc22,0x30ca443219250d50,0x7508363094f0f29,0x8de56182cebf2b0c,0x560df953692496d9,0x544ca23c48cd0694,0xa92db2a85c92cb2a,0x85c8537159542ca1,0x3c1b42ea41198290,0xa28ccade3331b8ac,0xebe330d39ec1ae33,0x698cc77b6db02082,0xce9466c30513dccf,0x4a0c391c33db0208,0x2ce24147120c3911,0x992f530e070ac167,0x120a389c0b19ba2b,0xc0b38919a0c14487,0x33c4e46907534f66,0xe38160c269ec6629,0xf04668a0c184664b,0x61444608cc66297] := by decide +kernel
theorem a12 : Q 96 [0xa,0xaaaaa63555a69f9d,0x25b7995fd509b28a,0xa5b555569a692daa,0x13651555a690998e,0x92dd8d9359ad5a6b,0x66330faa13855b44,0x66321cb0cce92ded,0xb020821bc0eb91d8,0xd041c0e84167220e,0x7021bc0b383609a,0x3337dd41d4107506,0x13d9ebcf7e6d73d9,0xdfc07433d831cf6e,0x33ddcc0108102a00,0x184028082260002c,0x11302204511add1d,0x3d1f3d1efd70c02f,0xc1a580938000006a,0xb21a800000e40500,0x411200b5016d40e,0x3ea051d4260b673c,0x2fdfce0b41b82e1e,0xe4305b9ede8e4308,0xf800900904922301,0x2449209240afc245,0x24400ca028f4090c,0x86522b1488244de1,0xc113c3a269f45b6,0x8b0d868b0cb843d1,0x4dedb6c0820b3918,0x5860a3c92f220c3c,0xacf23b534e15be07,0x90416713088c1479,0x25e24186dda90724,0xdc167955e2414713,0x88c186d133e059c,0x4828e24115e441b4,0xd699b2e1079bce94,0x186199830b25b061,0x84960c2888c00000,0xc82502ad240afc02,0x4940a00064128206,0x841726caa5049a31,0x3c3e269f61b6f145,0xe269f01841f14da8,0x10afc6242494cac1,0x10a9248c00482691,0xa31321a062b7e6d,0xe15be45e157ba0ff] := by decide +kernel
theorem a13 : Q 104 [0x124924a62a0182e7,0x91556400c9298ac8,0x2486c94cf4326f20,0xdd4d6faad3d34e77,0xfd687adcc3610701,0xa6e4905924905ce0,0x482c828b15809920,0xa2c828a139009149,0x502d00935b927cf,0x24f2e4a0bc9c983f,0xc0cfa8ec00000726,0x42a00003391f4001,0x4c8540042647a08,0x29914ca6b794daf2,0x9dfee743b41efca6,0xed303a5522925964,0x9154b6950794aea5,0x2285be8159647dcb,0x2cb03a107684d6f0,0xdae154ba69ceffcd,0xe1077c36b000009,0x1216fa009028b46,0x4804a4424400925,0x42089182266f44e9,0xe8a5bd154bcbc307,0x3815d9413c9298ac,0x920515a6c71594c9,0x240a7b15d48cc59f,0x1594ab20d6494e94,0x8d69aded36bda9a7,0x21a0ded703fa0df1,0x5a6e492482cf62b1,0x5f4b634f64924560,0xa34920b15828920b,0xec560be84c19e804,0x6a0b3a9adf53cb90,0xd06faf0c360d70d8,0xb5cf63b145145145,0x5691679248a63145,0x1551492451551491,0x5514c688a63d6d41,0xb39d067975da0dd0,0x6c5f067813fb62c7] := by decide +kernel
theorem a14 : Q 112 [0x6da18b6c6c,0x451b6808b010410,0x6022ac8838159108,0x98824099bc13a782,0x7cf0462fcb4f383c,0xb0425e08ed250a01,0x12920508854b0c4c,0x4b6c862424509165,0x968f98ef85ff861f,0xb860eaf025d003d2,0x492c0f3963962924,0x6839642a58e58e58,0x95866b0cd0b8dc4d,0xe7115ad1e31eef71,0x5c39c566df01eac5,0x608f05801c10413d,0x83e9a09a43046668,0xac1199a7b0610460,0xe0fa5304db41199a,0x9b08289734f60c2,0x680c13d9b686e160,0x90cf6a3f34060fa6,0xc20359820bf7e653,0x4d3824334a669eca,0x60b34f608acd219a,0x7b37905accd3ddbf,0x3345669ecd3d9bc9,0xa7b158bdcde6199a,0x4954acb63491291c,0x8c1f2299c902d22,0x7141a47297229995,0x9ef8669958a5512a,0x84d232ccf0cc1f72,0x23325a65531a6554,0x7cf44e5a544e4ce8,0x4d3e7e455a498cd1,0x7fab74ab4a88bbf2,0x3b6f77bb02083856,0xa39115ccc115ec7,0xbff7bb1a0838147,0x1208af4385785608,0x6f0ac13def4144f6,0x4bc4fbf3298af038,0x1471208af02c1b4d,0x159a7b15822bc0b0,0x45608ac115a2bb04,0x56888c924924c649,0x2cb28e22f7444648,0x4c917792492cb28b,0x2888c909aee26492,0xbbb4c69326527e64,0xa8cc6432512515d9,0x29394f7698cc68ae,0xed25c9159158aaa5,0xb9028aab05cf2454,0x216fc94ca60664a6,0x53298a8652326833,0x26b764daec9dfd93,0xdfdce874843ed69b] := by decide +kernel
theorem a15 : Q 120 [0x2493d9240dc560a,0x1b09851192491582,0x85248286e2b050da,0x4c4922b050d84f41,0x4a04a64866b784f2,0xe4341b90d05e6b0a,0xf9ac68f28ed24ad4,0x92a91c09ef4a3395,0xa67229952a492a91,0xcb4a99c8a6524aa3,0x5e059b74b8e45328,0x64e9535605b2bb4c,0xe95138d669ef4b09,0x2d5aa98cd97d3456,0xadd2cbdbc8ca2324,0x9249b499512eba24,0x924da4a24a24b2ca,0x3aa24cb6cb6c2c92,0xdc9e4b6efab9dcef,0x2b767855c0feab2d,0x3820ba09b882686c,0x14792eb9b88233f0,0x4d04de4144d04d06,0x1741c4da5d0df24b,0x74177104d199a68c,0xcdb4d0d9bc9b6fa6,0xe2680cf5ed1f5a7a,0x69cefe03b980ee60,0x30a780dc600b6004,0x8cfc0100a0414804,0xc805411200660140,0x2502a0a529063f22,0x466f474f47cf4337,0x46df5cb0a381dc1c,0xc449175056a8900a,0x441b010282b708ea,0x8a8432f132448c66,0xfc74fcc8fc6dfdcb,0x2984ff0c9d0ec104,0xd04d04d1414792eb,0x9a0f268231f04d04,0xd14124d059341741,0xc5d14115d05d04db,0x79119a29b28ccd34,0x6669b8ea68a6e26c,0xa03337abbd11e96f,0x4b780d3ce03e580c,0x26e031dedb020821,0xbc0e391d8d041d28,0x38147220e043781c,0xa3b5371de8268cc,0x10d83adf41c4184f,0x6e371b07cf75301d,0xcf7733d9c7cf6e3] := by decide +kernel
theorem a16 : Q 128 [0x249248948e046bf9,0x14ce94672b4ca4aa,0xa95489550691ca5c,0x8a655413e9594954,0x4a2653dfe19ac88c,0xc9689d2b2866e89c,0xb4a89c0b4ce84d18,0xbe96125ab49319a3,0xf569a7b56e965ed,0xe95111c9249298a8,0x3a53249006f2324a,0x62b209399ec80c94,0xca7228820da6b7b4,0xc0f69dfc0743f6e7,0xe863f94da5522925,0x964954a83ca57529,0x1c8b2902b2472291,0xcb2cb03a507684f5,0xf0a0fe136b8cd47f,0x6ba1c21878536924,0x903b2289492c1bc8,0xe48a596591449ab2,0xc8ab4107228e4723,0xa6e14dc257771d0,0xf9b9c2c395368948,0xa49659244911a241,0xe513914722914357,0x40ac8a472cb2c818,0x5607686d70dae1e9,0xa25ea7cd0e1b9c26,0x5f924915924086af,0x1582cf64555d1591,0x59150cc92454294c,0x10664cdeca09d967,0xbb2827b786cf2c2e,0xed379206e2b27b20,0x515f6c715834f924,0x8140dca606e2b836,0xcc81b90378370372,0x68310cf5e60736b9,0xee64351f90e866b,0xb78ad3724920a28,0x8e49069e04160b05,0x920a01320b118852,0x6416494026450024,0xcde49efc976b927b,0xf2786167043b25bf] := by decide +kernel
theorem a17 : Q 136 [0x124920a298e49,0x6ee24160b05920a,0xa0b15891905927a0,0x9122801266725b9e,0x4f0c933fabc333f9,0x9fc92dfc920b2481,0xb8ac155098915924,0x91582e924828b158,0x2aa63124562b05d0,0x20944b29364ccec,0x9c3d9393d282f359,0xf7e91b78ac77240d,0xc5649028ac564924,0xca7b03703715924c,0x1b664c1b836a435e,0x3d0cd5e437190cf1,0xe6ba19ad860b71c9,0x249206e2b050d84c,0x2924922b05ca4905,0x8ac144922b05c1b8,0x16691aa6590990c,0xf4f09c3c869f735a,0xbcd67df358d9d13,0x9c93d924920b2492,0xb24120b253240dc,0x81d8859203338423,0x8643845c45c4f3c5,0xd79cc76813444a44,0x8437228dc8c37dd8,0xd86fa0d74ccee9c3,0xca69077516ea79dd,0x5d7ba3b751724903,0x72981b801922b299,0x3d90d062b0370372,0x41206e7b0370d0de,0xa0dd4867a7a19abc,0x8678f35d0cd74335,0xa2c06e3db68624b6,0x36034ac961abe930,0xd3c140a20106034a,0xd8839028ac88cfe6,0x132c09ebc136b823,0x7046bf6ba182197] := by decide +kernel
theorem a18 : Q 144 [0x124aa5,0x5244a24169bfce8e,0x7f2d8ab50e5d2a96,0x2a544e59605ab522,0xad6d02d12a84d120,0xb5de393a35ea5120,0xb5de1594f4289d8a,0x21a2bbcc94c71e89,0x27628a0d10c931e0,0x5ac0b403d8a2bbc0,0xb9004e94cd05d347,0xf0a612298253341,0x4c86210d14d15158,0x5329c3600c1299ed,0x14c168125300a653,0x443741aca791355a,0x53c8ba89d8a66ba5,0x334a65375d34f653,0x34f6492492492cb2,0x8ca37f4446484c94,0x192492cb2892888c,0x909a0e26484c464b,0x24aed124951a0f55,0xd9289283242613c4,0xf6888edf9a0c58e8,0xa0c664b922b22b15,0x54b7209155653245,0x745641bbca60664a,0x606e53150cac64d0,0x664f4ec9abd93c7b,0x343a1d0e945b8d37,0x24924a62a24a64a5,0x5901924a62b20920,0x325315061dc806d3,0xd3da70fb4f1e1ba1,0xfb43f516034dc565,0x3249209158aca652,0xc3299252ac94832,0x49049019e806d3d3,0xdb43b4d5fa9e3fda,0x1fa8b71a6f6d8104,0x1c0b395d81041d95,0xf41c0e0702ce5413,0x4134184df612d820,0x82c830f27a7e4d5e,0x7b3c7d0e87ca2c66,0x9b19d0e481b8ac94,0xc82457db1c560dde,0x4926903715d0c0dc,0xf7d93d1ac9341886,0x7a7a19abc8743219,0xe3cd74335a2c169b] := by decide +kernel
theorem a19 : Q 152 [0x244aba82b525105,0x2254019644611d51,0x50879e224006f199,0xf211f1c9f1b7f70c,0xa68bc3c743b04134,0x1345069e4bae6826,0x83c9a08efc134904,0x534134144d05d141,0x14d75d04d771379b,0x4466fa68cf534536,0x1199a69a3334666c,0x203333a2d46e38f3,0x9380d16034f380d1,0x6031d9a68d003010,0xba0ba20880f4238,0xe1ce63b7e5b4c026,0x83a400007036d1a1,0xa8904d8523413610,0x4d7476ea8dca6db7,0x516e8ebdde5bad37,0x47669ae9ae86cdf5,0xd35d3406ea26f2ef,0x26c23b735d019beb,0xa6ba6ba89b6ba3af,0x361299acd35ba532,0x99aea25325d3d94c,0x56e80dd35ba6b740,0x6ee21bb1ba480d06,0xeea4375d0590dd01,0xba7b775d5d3dba03,0x7794446e80f181ed,0xb02083ae441c76c6,0x820b391074a0e070,0x2ced41c7038de753,0x75d68268cc1c4184,0x1c413db8dc6c1f3d,0xd4c07433db8cf773,0x3db0f6c2bd4e21e6,0x4174115e44115e97,0xe9f53a879905d07,0x22bc8822bd2e645,0x7dbc43a4f1e09af0,0xac13dea4187d59e0,0x58aea6531cfe2182,0x43c2b04560b71ec5,0x9ad82530456533d8,0x22bc0b045608ac11,0x5823304662b1bf82,0x2b866692552a896d,0x12894b61d3e45139,0x245148fa254ab247,0x22894447a144a251,0x11a4552da5502f43,0xa9c8d25b44a2bb44,0xaa872e89d0a47228,0x92427870f9156e44,0xe453391591450791] := by decide +kernel
theorem a20 : Q 160 [0x492490,0x581b8ac54365b1a4,0x324922b05074920b,0x158289245606c10d,0xc1a8388241c59219,0xe9f938790d3ee6be,0x19ac34e6be18cc76,0x924ca552a96c2bc8,0xc33344e451291491,0x4aa59645139144a5,0x51ad2d8967232e45,0x12878e9504d691c8,0xc33344aa13c53d8a,0x2722ad051a72208a,0xf228a0f22888c01a,0x8240012048240012,0x405acac46ab1048b,0x432820eea10d5605,0xb8dc66af05b8c175,0x305d0c577305b0c0,0x12c512052426,0x248902800242,0xa240a3119504a240,0xa4e05122945f0e8b,0xed181ba28b3deac5,0x6cb4435e28a28a28,0xbed25d7945145145,0x5459451455692755,0x7d96d96d41999d06,0xde74df9c9ec6ecf4,0x5a61e065a7041741,0x37104df41a792eb9,0xb8823e704d047be6,0xf20d26826826e2e9,0xb4ba1be5e6e826bb,0xa9a3334d84dd4df4,0xde4dd4366e2680ff,0x7fb3578e7dc3e03b,0x980e86034580dc60,0xb64028f9c000066,0x48054a0035805,0x80540a80369483bf,0x902333a6fba1cba4,0x5a36fa45a2d30e0e,0x6000000cac3df401,0x214a122000c84194,0x65040540814544,0x894ccf28f5e545e2,0x72795168b4c3da73] := by decide +kernel
theorem a21 : Q 168 [0xdb604107023,0x3caec0820e07030e,0x55d19e070cf2b482,0x68381b76208208cc,0x1a4f6717a9d4cf67,0x8f019dfcf6db15b8,0xc575349296441248,0x7ef3241132245659,0x1112a9239dc96442,0xd47cf22592ce3c6a,0xfc3a7ce3b5dcf30d,0x2492a95c0e487eeb,0x3960da252a95cb2,0xcb726fba952a255c,0x6e376199e9c6743a,0x19e3c674301d0c66,0x8bc5360004800243,0xf740014900948848,0x8005242602495028,0x64204814546a0822,0x6674523e8a2d1423,0xe282f459f7c91da0,0x64c9204de6257020,0xe9502883014082a4,0xc81047bf2020e065,0xc09ae3347de69abd,0xda99b6b358692489,0x44a58d1f7e953391,0x56a4b144a5555963,0xb14cab5544a252cb,0x4a99c8a256388f5d,0x13886b1d8a28344e,0x283ceec55b8f6d12,0xaec56b915ae46511,0xec7181a492581c8a,0x25241b4ae0724b2c,0xb2289356489571ba,0x5361944791d28cd3,0x6334d8acaee33a1d,0xaee63361e29b9206,0xe2b2481457db1c56,0x232493281bf4b703,0x703715c1b6640dc9,0x837037260dc1b521,0xaf1e135790e86433,0xc79adc0e6b61ca9b] := by decide +kernel
theorem a22 : Q 176 [0x2,0x83e83e9a09a09a0,0x9ecd441199bc8308,0x2db07d2982682682,0x6a20b269ec184d01,0x827b343609ecd018,0x3e9a886cb60927b1,0x194c134a66ca5324,0xf62334f608acdb48,0x669a0b219bc9a7b3,0x6db4d3d9bc9bca22,0x334f6888e4922b15,0x9348aab249a2b249,0xa40dca65315d0c56,0x40b464e2ecd4e93c,0x7d353359dfe96da6,0xd3724924f62a0c92,0x534c80cf6481b8ac,0x80c9069ec545ba50,0x66a717d6a66b3c78,0x6cefe1ba986db70a,0x6e2b299249019037,0x1594ca41862b24a6,0x99290641ffc90192,0x41969c5eda9db5,0x3a99e3fd51ffadb1,0x9a6c5145145155a4,0xbae48a28a28aa8b2,0x8a28aa8b88aafa4d,0xb8fa83383a0d00f5,0xb393d8dceedb3979,0x69cb4f240dc81b93,0xd9486cbaeec9241f,0xfc0dca6476454370,0x371d19c81b81dc67,0xb0362d7718446ec2,0x19c5ea75335b87cd,0x677f35d4cd6db4db,0x8e4924905907fe24,0x82c56282c905920a,0xa4562464802aa127,0x724f9e4afbd5393,0xaab5f6d9cbf539c9,0x2416521b2ebc9206,0xc4920b0592455d90,0x50d98e0b206e521b,0x8ef3206c509cf5d4,0x62b290dc0ebb0867,0x1775a01cd672735b,0x6cd696f35b6c763b] := by decide +kernel
theorem a23 : Q 184 [0x5028002caf7,0x4c85432050004132,0x15168140a19528a4,0x416a1540a6452b5,0x14ca5a795f60b4df,0xcaae70db9a5dd896,0xceabddd0485f0dd9,0xd05d5315036ee94a,0x77176259dd89b8d7,0x56b9d3762ee45d34,0xa69b4d9b3ca639f2,0x9a69ca640f29b0e4,0x280192178000640,0x50082c0351050195,0x240128a015107d40,0xa847074db4eb4397,0x47cf44076d9cbc1c,0xd252bb2216249449,0x2a21769950b3b32,0xa1109f04cc92638b,0xe75e393e647e7594,0xd979d687720ceabd,0xdd34120fc013a0bb,0xa0cc3a488ac75d81,0xd646c0ba08ccd741,0x20ba89340bb1aeba,0x694d1fe3b7d94c71,0xe5320b94d2de5369,0xa4954aa4967481f9,0x1bd92d33b156a203,0xa5524b1cb2299c0b,0x56a05a2555da255a,0xda05e75a35e44564,0xb44aa634892710d6,0x951c0b4576b5c432,0x9e451d8a2192a329,0x8ad10f02d00f02d1,0x5dec5111a4925b6c,0x512925b659144a55,0x2b9649955dc5658e,0x762b5d8e4456e37,0x19b3c575315b8cf7,0x7315b0c16e3901f4,0x605d06920d04dc6c,0x693a53302333668,0x33230289090209a7,0x735b66b6c70ec87,0x35b669f3cd6d823b] := by decide +kernel
theorem a24 : Q 192 [0x1249158ac814,0x9298ac9269298ac9,0x265298ac86fbe8d6,0xea6070dd4cd5e6af,0xda6c366d70d98de,0x54da4914aa25b4b6,0xc8a44375a1d923a1,0x44a952ba9c33d0a5,0x512a90bd6591381c,0x99c8e84aef0f4e1a,0x98e9cf1e3073bfc2,0xdb4536a248244378,0x920ad512954562d1,0xdb2591089412c9b,0xc6cfd43c9b29a69f,0x30c02400004886e8,0x48a012284c0480,0xa2808202864204a4,0x40a9d40544844e0e,0x8a01d148fa2db059,0xf3db672f24772456,0x2b24994555b1c564,0x924cac8afa5b8aca,0x62b9519cc648ae56,0x2b205aecca6d9367,0xb353a4f1e7b41bd2,0x75f05a6e492482ca,0x62b15a4b63492491,0x582834c833920b4c,0x560b484c19245672,0x3028820a20d369c5,0xed75fa9f701a0dfd,0x3affa75f158ed258,0xa552db2b523292d2,0xa96d96c52c52b866,0x95d8daeacb2d703b,0x1071db115a6d2ce6,0xcf15d4c5678f3da8,0xfc5671f05a6d2492,0x70cf2a859427952,0x92596450ba54903b,0x2285942796365caa,0xb7207d5ee257b48c,0xce2e33759ece4e33,0x41b9ed963375ca3b] := by decide +kernel
theorem a25 : Q 200 [0x124564564a6,0x7a1b6038364562b2,0x53150dbce4764555,0x94c125306b253036,0x357488e1d21991cd,0x9f53359abcd6b4f3,0x5981cd663771b8e4,0x9259241649253249,0x24905922b04922b2,0x113c208191e3ae21,0x1e1d3e3ee263e60d,0xee4920b3d0db01e,0x490360d9298ac164,0x91d9050d98e0b253,0x29f609036284e7ae,0xcae9329a608066e9,0xcc8efb4039ad46e,0x6b31b9ad11e6b31b,0x8ec76000001412b1,0x11d00000c8150400,0x281504480292130,0x2a7512a8548250a6,0x53b3caeb94e1e0b3,0xcbca3b31ba63d91d,0xc9158ac9205158ac,0x9249a45437638aca,0x62b2499566408664,0xc8f4d4e94dd26af3,0x6b9b5e931be29b92,0x49249210fe41640d,0xc924d6408480c8f1,0xd7146f0e1f0c6f11,0x1f0c6ee8ec000034,0x14c8f40000379099,0xaea5b1a80105a85,0x4037df4d35320360,0xb323f4ea64381390,0xd52e4334ff36bd7a,0x724924167b206c03,0x2492982c86f3248a,0xc164122b3d8ac06d,0xa6ca6b2692690cc8,0xefb4039adf8e6b54,0xb9acc6e6b31bf23b] := by decide +kernel
theorem a26 : Q 208 [0x32000b119d,0x19019528405642,0x60002ac15140a104,0xc840a048bf2a09e5,0x67bcafbc4dbf29d3,0xc38ed376504fb6c0,0xe0702ae441d0e22f,0xe370399049ca8395,0x70381270a0e371b,0x69a282682c830824,0x83c8ef97d8edb603,0x45f3cbe42ffc86fc,0xc8241c00091,0xb55b914190122094,0x1058824d08244320,0x832a6e5303cb5371,0xd0e54df260795871,0x58ac92481457d2dc,0x565315cac25b8ac5,0x55915934562b2454,0x4904199323d26afa,0x4d9f49abfd36bd26,0x3795372492416531,0x58ad25b1a4924165,0x305065329920b4c5,0x60b484c4922b3d10,0x219051b4c8febaf,0xd38786cf2fe98dfd,0x31b8cc77158ac8ac,0x9205158aca62b958,0x4b7159158ad322ba,0x2b24824820cc991e,0x936bd26cfa4d5fe9,0xb5e931ba6d3720b2,0x492531582d2130a4,0x92414594c16909e9,0x4c924560b484c491,0x58ac144083391b4c,0x8febafd38786cf2f,0xea63fd22bca3b145,0x14514557d60392c8,0xa28a2ca2ca28a2aa,0x2922aa1b24596d5d,0x991df6807adb79eb,0x6ddf31ba21d565a7] := by decide +kernel
theorem a27 : Q 216 [0x249249059092,0xe0416482ca621499,0x590591494c42442,0xd03d2584e4afbd55,0xf7aa8b54e61ef3f7,0xda73868c6c269a09,0x23e481d241acc911,0xb2e00d741ac8d813,0x4d341209a99340bb,0x1a69ba535d3b38ed,0xd6ea2dd243baaef7,0x43cf249249158284,0x47f920b20b298aaa,0x27b2491582892456,0xa24f4531c141a19,0x82b276764faecbad,0x945eaaef64761df6,0x5800024120204016,0x920904a0500c8240,0x41036de55609488b,0x4d0823714de3d305,0xd4f14de343553c31,0xf161c041e4604106,0x920134dd208ae94c,0xd2980e8332010532,0x1204137066b6cd7d,0xa11d08e69d3cd3a7,0x9a1d70477b404d37,0x6d203a434d23bcc2,0x9a6f381361bec01d,0x3b3bafb29badd1db,0xa8b748deef2dd698,0x3e83c8209a09a09a,0xf26a20c26f20c20,0x9d3c1f5d3583c9a6,0xb07d34360f26a21b,0x2d82cf2ab3413413,0x413510493790456e,0x826ba6cae93c88cd,0xe5d2379b6c269bcf,0x26f26f26db69bc9b,0xc9bccaab3794447b,0x6c0e07028e47119f,0x1b81a7520ec8d20e,0x703814713088cde,0x70268309b6820828,0x830f36be7a69ba98,0xe87cdaf932fc36b] := by decide +kernel
theorem a28 : Q 224 [0x4,0x924562b26524562b,0x249b192483544c0d,0xca653036895640b6,0x21991cd9f5335d0c,0xd695f35ad3cd669f,0xc53724924a62a0e9,0x2494c5640619240d,0xc5641241eeb65303,0x7adf410486647e6a,0x66b3879acc0e6b30,0x39acc6f0a6e2b299,0x249068ac5606e2b2,0x994834eb24920321,0x25e4809b2034ca40,0x2cdbd3b7a7ed4cd5,0xe6aff4dafe9a7e14,0xdc49241245455225,0x7c924892c9644225,0x2c905aa182593789,0x4f92cfa860981f1a,0x7c00092556000912,0xbd000952844a2230,0xa05090cc0a2808,0x22420532105513b3,0xa274f4551e8b73e5,0x3df87fcfde496fd2,0xa91489492d894f91,0x44e45129144e9e95,0x4aa552a95dea9723,0x496d12888d225124,0xacad44939144a2bb,0x4b2c8a272289c6a2,0x49d2a2722add2a67,0x22888f22888e1a96,0xc6c268249f924061,0x25f40de36186a591,0xb09aea58d371a6f2,0x6e34d0613711fcd3,0x5d71a6ea6efedd68,0xfbae374d3f00d400,0xc927c02400012948,0x20b04144140661b2,0x82085448f09911,0x1d9d36d173d37dd1,0xd3d185c3eead7073] := by decide +kernel
theorem a29 : Q 232 [0x12090480c84,0x9400254a100090c,0x8486691028082081,0x4305513b3a270744,0xb7e8999e533795bd,0xb7e496fd4a924b2c,0x8a272492d89b7228,0x99577b14903b2289,0x944796365d2ab720,0x4115e474a888c666,0x47199c5f66667199,0xadf6656f1995be51,0xd800001900024000,0x1280168008603203,0x28d5006c04912fd4,0xac4767470747346,0x67466f4732b79bdc,0x1cc1200256210000,0x16842d400240b504,0x14a1046a1e9a3dc4,0xcdf8b09c16707c4c,0xcf89ccade6f7b4e6,0x9248249294049028,0x2d72c88c53591089,0x8f826424b5c647c7,0x17c667c66fc7345f,0xa71f0ed0ec97e6ba,0x6ba49acba6ba6cae,0x9a5334565324d25d,0x2994cd74d77501aa,0xdd25d7456e8ccf6e,0xbaeba03d506ef2ef,0x2e80c931ba3315ba,0xebaeba033b3991d1,0xfe7179d999e764b7,0x9d99be769c7018ec,0x105d06920d041069,0x20134d341a4e0613,0x7022b34137023319,0x9008481370669c1c,0xd1da03ccce699bcd,0x3379a6f704769149,0x548a24b4b6c92972,0x257e8568512954ae,0xa753a948a25524fa,0xcb22b020919d6c8c,0x3d387a70f4cd5e6a,0xf36b9b5e134fa29b] := by decide +kernel
theorem a30 : Q 240 [0x1693bc22,0x6000002056016041,0x13000c803540844c,0xac90080288e68c2,0xe880e8e6916b9623,0x70578398000002c4,0xe75280280055e84c,0x9200083299000a82,0x542a42249044a739,0x4fcf29cf15afca8b,0x117829ed39800000,0x244df44814002802,0x8650b40010448140,0x41120546a242aca2,0x47a88ed11da2db45,0x178eac44ecb64761,0xd415ab2212410900,0x591124415a845150,0x86091207b8e79f79,0xd7b87b965310fe26,0xba1d8c0826f3a480,0xd244041101a4804d,0x40cc8770208cc10,0x2a408308208268ec,0xd7d9adb39a2cd267,0x9a31735a608ef6d0,0xe0b6341c26576044,0xc282082b620e0092,0xb622616412404cde,0x9d3c16d824cf1db,0xa2c1e582d3047601,0x20124804a4420012,0x4804922301240501,0x4032102504ea182,0xa89c1d11da266745,0xd0e0b35b95bcdee4,0x8ef0cf6c0820e051,0xc483b6070389051c,0x4839d15e07123305,0x1c48cc460e04d065,0x34f66e04119b3630,0x610466888cf6647d,0x99c5cf67a72cb9ad,0xcf656f3d95bc663b] := by decide +kernel
theorem a31 : Q 248 [0xc,0x947c2d6492010500,0x10500004a000416,0xb1056c44ff099815,0x76239a2e7a75a45a,0x19ba39899d960e60,0x6016c3204a2e0943,0xc124b9a3ff047be0,0x939c112f8000005a,0x81287a000005085a,0x29140240b5044852,0x8405468145448c4c,0xdf8afbc167cfc47a,0xf89f9c4ae7efb4e7,0x248a9b2492482c92,0x41669058010098e0,0x89e084e079e0a0e0,0x65ee893e0019742d,0x6000080001990003,0x5ac420153a15b00,0xa221dac1a75a1e3a,0x193a26b94d968760,0xa814d11ba425f923,0xc83e4ff1df93dc63,0xe247041341341341,0x341e4d2406230512,0x7b8268268268349a,0x482aba086cd75d04,0xd25d14d34366fa1b,0x34d64d14366fa1b3,0x4d24dd4366fbe80c,0x96e48731b905db60,0x34580f96036980c7,0x6082e82686c13436,0x9b880d660a24ef0,0x4d04d049ce682693,0x7c145d0436686dd7,0x417510d96c1d4d37,0xd0d9a1b34d19ea68,0x6cd365b4dc4de406,0xe371981c81f5301d,0xc07730188fc06e3] := by decide +kernel
theorem a32 : Q 256 [0x8801008208,0xa7e895e8a5e8a6e8,0x6ef869e851e00000,0x914dd2205048140,0xa00a1015124802a9,0x4224901040540a64,0x60aa25bf4551e8ba,0xd133fca7bf49b9ed,0xc92df80052001962,0x899446050c800041,0x1205000485a51368,0x140c912aa4c0a816,0x53205c4d3295be52,0x2bcaeb158dbe51a3,0x8ad9728ed24a94b6,0xd8a2514bd25b6591,0x44e2234b1069f565,0x4ad697565b156e04,0x1669d8e44567af25,0x39b5c575315d0cf7,0x73159c7c169b0001,0x49318002452f4012,0x321025014909802,0x8142548145010405,0x40814544844e0e89,0xd3d175a3c395dae2,0x87397925bf659d59,0xb59959959b6db599,0x4872b3aeb8eb2eb2,0xf32dbceb0b95991c,0xb4e707d1999e56e4,0xf13b9bdd565a7293,0x9ae9ae9a51774066,0xc2e9ae9a533416e8,0x2ca6ec2530580d66,0x5335d29bb882dd15,0xbaeba0b7456ebae8,0x2dd15ba037797406,0x2b59ba1b0db8cc8e,0x9b38bceff73b3d7c,0xedc73b3c380dc60a,0x406352293927c85e,0x51f1f38cfc9de26f] := by decide +kernel
theorem a33 : Q 264 [0x492481d914,0x4a4525b234e5910d,0xa596591449ab2dca,0xb41041869c8e4614,0xdc260786a603a1f3,0x738454f0a6f23913,0x40791061d083ce47,0x637030ca0e841c0e,0x70381c6945f0268,0x381041041a69e4f5,0xfcf4cf6717719e9f,0x93d7f27878537b6c,0xe07028e47637034,0x86f03a1c8fa0e070,0x38147126943f0268,0x309b682082cd20a2,0xc3c9ebf9e99eea6,0x3efa1f283fe4d3f0,0xa6d232ccd22a5496,0xd9640cbc92d4b866,0x91d0a954a8e40bcb,0x23416b2972c082b2,0xaa8ccc8e335e3ded,0x36335e3eccd6e333,0xc3ca9b4924b6caa9,0x7123311a254a92db,0x2c4a152cb2171285,0x371590b2e243685c,0x82cad71248ccade,0x3331b8acebe33e19,0xec5ae33698cc7692,0x496da544a9525b65,0x9144ca234aa2b2c7,0x25aca6e2b29512ae,0x72208ce52a3e972,0x2335e38ccd5e2ba9,0x8ce867b4d38cd872,0xa6c5145145155549,0x64a8e298c5145555,0x245145545245f526,0x292298ed19a0d01e,0x837daecebe8362ff,0x6f5629f65a47199a,0x4514fd25b659205a,0x970ad23a140b4816,0x82c57902f0ad14d,0x6596041595553664,0x7bd9ebef69bbd9e9,0xf667afbd9e1c169b] := by decide +kernel
theorem a34 : Q 272 [0x1228a2afad0e,0xc91c9297229fe856,0x48a954ba1c2bd0a4,0x7428945765275965,0x8105655587a7095d,0xe14db8cf4e7af35b,0xc27874536924525b,0x646199a252555455,0x75a1d92391652572,0x29be85645928facb,0x6289c0830a672391,0x85370f4e1a9b8e86,0x35f3dfc2c345368a,0xbe9228e372c9252a,0x472cb275659601ba,0x33d0ac742a5cebab,0x2aa8acc8e9b38b8a,0xcf4e2b4dcecd6e2b,0x3c3e29b000010001,0x2822afa21ba2aba1,0xfba2a79a2e742bf9,0x2492490aae09120b,0x20a2c82ca6214992,0x4048160b24241205,0x900c091d92807551,0x6abed53cb8add964,0x8ed2492c0e45128a,0x9e92555c0e5a50da,0x596591449ab2c8b3,0x8d3794ce474a334d,0x8cd2be9ba98ce860,0x3b98ccd3f8a6c000,0x900048a9e8004804,0xa442440a01228092,0x540a02089251aad0,0x82a8ba1d16da2fb4,0x508f8e4c55ead724,0x77a1db030ca0e076,0xc0e061c88381cee0,0x407b107038d34d34,0x1874a0c20c20d34f,0x2647e4e2f3b3d380,0xcd6fca6f93c3c29b] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25))))) (A (A (A (s a26) (s a27)) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk B p10u3d2 p10u3d3 280 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem a0 : Q 0 [0x2a1354b6aa,0xaaab4ab4aacaad15,0x426a84fd85aa1365,0x56a84d557d5692d9,0x8d955ab4ab4aacab,0xe833d5b7d66155a9,0x5d56b4f55ad3fb6a,0x8f65b39d56097013,0x8ec5145098a13145,0x1455552506c8a133,0x1a5fc5098a631451,0x5554916931bce262,0x98e5258a6314c613,0x54551922faa31495,0xd8b690d06a5741af,0x9d06cb91c69d06cb,0x4c7815c03e3b1451,0x426284c5152628aa,0xaa4c8f51426934bf,0x8a13141ce28a2aaa,0x92a8aa314c6c92c5,0x518a2a8e951d6d95,0x98a6b14915921c8d,0x4aeb4f5f3c8d48f2,0x38c3c8d67e98f047,0x805c77efa1bf437e,0x86fd0d96fd2dc2c1,0xbfae2f906bfa1bf4,0x37e833c370bf4b7a,0xfa6bf5461b519ac3,0x65b35a8e168df019,0xac369351ea1b85ea,0x305beb0301acf16,0xa575a7af9d96a8fc,0x5b39f16087c5831c,0x1e7321c243d487a,0x90cc71b4d7ea2305,0xc20b8dea0bfd407a,0xf263d427cc3cea43,0x2190cc6435182c86,0xb2190d46434980c,0x16e430590f925ace,0x36a57913af9d96a8,0xf65a8fe360af8d81,0xfe3600755aafb6ab,0x81aae069af55e6e5,0x6cdf59caf36ab46f,0x829d578b55c0c13e,0xab04bcad572b65aa,0xd48e9ef4c7c0d56e,0x98f047c6d31e9874,0xcfaad89f8b043a63,0xd2dfa3c5a61d48f8,0xb4b7cad18f1b03fc,0x6da703513c4e2697,0xf89a6be268df777a,0x37f379b03bc4c0df,0x1346fc4c0ce05f55,0xb815d44e9b74cfa6,0x7d5ae96f027a5bc0,0x8e93f2592e664b95,0x92d66b359a37c979,0xb463b0d679b64fb0,0x5c979b01f92c06e4,0xb017809d668df25c,0x4d679b25c4d30e01,0xf473805d1cecb25a,0x6dd668c7f5a6dc01,0xfa348bab5f4696f4,0x8ba79f4696f8da89,0xe36d38da4fe36007] := by decide +kernel
theorem a1 : Q 8 [0x42f,0x385670c233879e79,0x55c24b59a7ff925c,0x6d18f092f959c24b,0x8449f0bcc5624785,0x67ca65f911ff2ab8,0x5a4fe111acf37c92,0xe368c78446f3cd8c,0xc67c88df955c223e,0x497088f959c3eb11,0x78acf7db15aecf73,0x315aef9598ac44e0,0x38180c43e039580c,0x42e031078cc40fca,0xcc979be566ab46ff,0x2b325e6f95992f37,0xc30bce1798ce1e4,0xf7caae199a39d87c,0x92dd1ee7f8667cac,0xe125c2db85e61ff8,0x793df2ab8447c92e,0x111f28e784963348,0xbded57fca43ef6c9,0x7e5571b65c22379b,0x13f925c2d44f088d,0x1ce99f0fbdef6698,0xfbdc8f67ebbdc8f6,0x61ef87d7b34f7a3d,0xda68f74c3dec3cfb,0x38d8cd30fca39c96,0x99fe566ab463f2b3,0x25a67f947392c763,0x3198ac662bf98cde,0x67b019efb63395a4,0x5d867b99bc1dafe3,0x3959ed663325877c,0x662b458cde73b0eb,0x9efb633419ee6633,0x419ec39e3325ded7,0xae330e3ecef7b365,0x8ce467b48bdee467,0xb473dec37f3b458a,0xd22e7bedc6d27e2b,0x5da45d3ce7b99c6d,0x18e2b5da45d3cfb3,0xc5ceda73bd1dec36,0xe7b48bcec35e7b48,0xbccd3ce7b48bf6d5,0xae7b48bccd3ce7b4,0x8bccd3cfcf27be40,0x7c80e17cacc0703e,0x5671b0d380e56c57,0x66ff2b301acf9598,0x67f99df2030cbf21,0x8f01c0f95580e57c,0xaac06187e42fe8f7,0xd980da7fb30bba3d,0xc2dfca63c071bd9a,0x63d1ee8e7e51cf3b,0xb3ecd21e8f7c5ce,0xf173bd1ecf168f70,0xafcef460381c6d27,0xe038dc6c2ae0395c,0x6d18e038dc6c29e0,0x38dc6c15e038dc0d,0x44e038dc6c28e038,0xdcad27ef379fcde7,0xb79c2d35ef346fa,0x89c27f0b46fcafdd,0xdef346fc0d661377,0x984bde70b4d7bce2,0x70b46fbce2612708,0xfb4fc22ed3f087bc,0xd36f0b513af5d36e,0x9ef473a43d2de90f,0x4b7a43d5ae90f4b7,0x841d21f1b07fc6d2,0x7f1be5c6d18e28a2,0x8a284c50984e2628,0xaaaa488c91426131,0x41ee2aa5b549118a,0x28a6354507392284,0xc5318a6354b6ad6c,0x91192bb06b8a48ac,0x82fc46a5711b8dc4,0x6a8f11b2d96b3f05,0x381dc07e3b145145,0x14514c6284d5f495,0xdda283dc51426135,0x7d24514514c6284d,0x514914362922ab0b,0xdd8c9418a93d406,0xbb52baed69ecb547,0xaed67ebb5a7e2c0d,0xe0371daaaaaaaaad,0x34d25b5426caad15,0x4b6aaaad25b31b34,0xaaad2ad25b5426ca,0xa1b56985aa93655b,0x7964472f6d56a575,0x5af9d56a8fc5acfe,0x609f5583bc05e3b] := by decide +kernel
theorem a2 : Q 16 [0x6db6c0820c3910,0x69c8c22f7059e557,0x91d0ed81865069d4,0x82cea7607030e441,0xa72a0b395770203d,0x8834e541672a6fa6,0xf26da6f20d3096f4,0xb2aac166111e965e,0xdf28cfe532fcb6e7,0x68b01865f9177e47,0x43b6c0e07034e461,0x17382cf2abc8e472,0x2680f220d30bcf2b,0x96c167955e55109,0xec6e061941a72b09,0x6c167d55e541c0e0,0x69ca82ce54d143e0,0x7d37d36dde834830,0x82c830f28cfe45bf,0xc88fcf6db0eba2f9,0xc7a49148a496d95,0x4cca2d7c48cd0699,0x48cb3348a9525b65,0x50b8942832f24b52,0xe94662cf42a213d2,0xc24b42ca6352a390,0x2f2a85c4a14d05ac,0xaa16531e24d6bb42,0xef4115836a218cd1,0x9e334cb8cc58f7b5,0x5f8cc38fb308ba49,0x148a58a5b6556a0b,0x15fe26f7235aa471,0x99a450add25b6552,0xb894aa05a97522b1,0x57a15109e66125a1,0x416a34816082c57a,0x94282d479915acd0,0xa5359542e250ba90,0x4560b28877b46788,0xdd32f7b153ded92f,0x7b45ecc2eeaaaaaa,0x5b555a69a4b6a84c,0xb71365568aa5b555,0x569a692daa136695,0x55a696556884c4fe,0xad25b55265b898ad,0x5a4b7efced05a213,0x9aada4eab677aad,0x96cb59f85bc21ef3,0x65a39c7669ae9ae9,0xae9aec26c20314fb,0xa1b379018a5ddd67,0x78b3791479ae9ae9,0xa28774066c2e86cd,0xf5dd4df4a6682dd0,0x594dd84a60b01acc,0xa627f34d6e80ca66,0xb77105ba1b15c2dd,0xdbbaba1b05c2dd0,0xd8ae16e80ddd5d01,0x82c4aee86c575b74,0x60313bbba80e06e,0x80c16b39da33c45e,0x9970fbb6e768b9d8,0x59e7626f86119c3c,0xc3c98e125f30f31b,0x844cf080e1e4c709,0x6f987984f62b3d98,0xe109f22be4560385,0xcad1be330980c560,0x315f24b55f24be56,0x71b52b887d32ed36,0xdb4de1f1b69c6c2a,0xf1b1d90e121ea43d,0x486638da6bf51182,0xe105eab312fea03d,0x7931ea13e6105c24,0x32190cc6435182c8,0x60b2190d46434980,0xc4ae430590c164b5,0x582c97cace36ea71,0xba65c3cedb0dba8,0xfe374b8d853e36cb] := by decide +kernel
theorem a3 : Q 24 [0x12132446,0x492492c928a23674,0x49244613899213b6,0x6484e1799223246,0xbe4da4a24a223b1b,0x24a24a24cb6a2abb,0x6164969cf25ac7c9,0x6df7667ae5e57c30,0x8f817d574b145142,0x6284c5145155a46a,0xe492284cc697f142,0x6298c5145545249f,0x469e284d131ccc68,0xe284c53184d51495,0xd8aa8a634453190e,0xd41a85d06af741ea,0xe46b9741b0dc22e0,0x574c78ed555554c6,0xaab4d3f3a4b6a84c,0xb71365154b6aaaad,0x34d25b5426ca2aab,0x484cc6c9acd6ad25,0xb55265b89c2a90e5,0x64472aad56a1755a,0xbdd56b97d5ae3da7,0xe10f798cfe963b45,0x1451965846633785,0x18446888d1471946,0x72c28aae111a2239,0x5185186b68c22345,0x4633c6578a4d767b,0x193e30aef181a39d,0x39eb1f5f7a39d65e,0x917e1841c09e9873,0x9a61f26438487a90,0xf521eab305c20b11,0xea5b59a37c65fa80,0xf521c3cc20b11c21,0x32190c86430590c1,0x62321a8c86433d8c,0x9c860b5d90d27cac,0xde71b50bac7d5ef4,0x175cbeaf871b07fc,0x6e971b0a788c46bb,0x11c0c46b32592f37,0x9b18f88c61e2317b,0x8b9c9623ed8b5e66,0x2bf25aec52f0395c,0xd66b3463ab9d3fe,0x99761b6d868b0d38,0x4fd18e9b49248a45,0x125a5b6551288c7f,0x13088d1291450c1d,0x6876550a884f1308,0x8d0a94b90adf2b09,0x6d0b8942a21352a9,0x7438579584b68944,0x4789844689457628,0xf59542e250ba9044,0xce0b284bf0a33e11,0x27c2db8462e1df45,0x867c26e924929523,0x8dcaab71187e2456,0xbb56a183a48a38dc,0xaa171285494a91cb,0x2a85c4a15d59542e,0x250b806e8cf2b096,0xd0b8a4f123341a15,0x149e0dba03775403,0x15a33c562470ffb6,0xc568b158bfe7612f] := by decide +kernel
theorem a4 : Q 32 [0x1965966d,0xb6d665198f1e511b,0x25b659d6db5941e3,0x6ca2364b76b36a8d,0x99599446ca8f55db,0x293c7581e32b3db2,0x9349cabbd6169873,0x99cdf698775e8f86,0x987c9857d48e9ef3,0x9c308ce1e61e4c70,0x92f98567cc23bf84,0x70f2638447cc3cc,0x27b159ecc7084cf7,0x9ee101c0e579b19,0x84cf6033d80f959a,0xcf959f24b8da73dc,0x9ebef667b33f96d4,0x78df2e361578d8ec,0x17082f105e22b845,0x78acc5623c446b3c,0xd8edf101e3cc22b8,0x4562384260b058ac,0x162b058ac460b518,0xc75e0b1582c56bb,0x5a4c56f3e567cac,0xd671b753acde6be3,0x9775d2f871bd5c6c,0x15f1b003cb2cb639,0x6c78cb8a0e5998cc,0xf63a71992e5ed8ce,0x572aae51cfcb63dd,0xcb8a0e5998ce5199,0x2e55c38cd30f2aaf,0x1d1ca987c5075b56,0xbcb234c3b83c66eb,0x95a7e3325a45d18f,0x2c8ec6ab7ddb91e5,0x91def76334c3eee4,0x6334c3ca98f19a39,0xd1eeccf19cafd68c,0x7c53de8355ba3dc7,0x2f8a7bc66987c636,0x334c3fac71e33959,0x2d33e5b2dd6cb70b,0x2dacc963872d8dfc,0xb6f32d8dbc6cff31,0xabfccb7db99c2e16,0x33785acd6693f50b,0xac7d46ed0756fdce,0x86a2709fdad3628a,0x28a284c50984e262,0x8aaaa38724914261,0x3146ee2aa284c924,0x6be28a6354b62922,0x3145318a6354b6a9,0x6c91192235454451,0x97b22350b88d55e2,0x359788d63fab5c78,0x4dc0ef4b1d8a28a2,0x8a28a631426afa37,0xf26d146ee28a1309,0xaa29368a28a63142,0x6a8a48aa8b88aa96,0xc5499223d60603d5,0x76a175dabddc8eb2,0xf5dae3d779309781,0xbf163b2492492496,0x591b7a28a2232426,0x492492cb24b44476,0x3249649449444648,0x4d9261251119293e,0x6544476bcc96a172,0x5abdc96b2fd5ae3c,0x24e067958ed06b37] := by decide +kernel
theorem a5 : Q 40 [0x6432ca,0xac0028256223a242,0xa19646a00b698c12,0x832890ab24170190,0x28159203a9422651,0x18145a2d02da6304,0xb2bb52e8513288c2,0xac96c0f7c0a82640,0xa910477e08edc532,0xa73e5557ca39f948,0x7f4be1867c14e28a,0x28a28a298c509ab4,0x90dc9645318a28aa,0xd24d6d92d8a28a63,0x1426a8a48a2c0c54,0x9aa2ca2aa5bf5e6c,0x96c47cda8350ba0d,0x66e835cbe8d71f63,0xd5865c13f031d921,0x32446492492c928a,0x242f4492426484ed,0x81921345e6488d11,0x188c926d25124468,0x88c911b24a24a24c,0xb6a283b6164969cf,0x25ad1c96bef99baf,0xd68fc30c7825d563,0xb249249249659451,0x213a223242649249,0x2ca8d911a2caac92,0x59251251119213d4,0x944944464a4e5e59,0x2d88d111daf3258e,0xc96bef25b6ce68b9,0x5eac30ecb418ed50,0x9aa5b555555a55a5,0x565120faa5b09c4d,0x509fb0b5427496cb,0x7092d52daa41757d,0x5692daa5b655a55a,0x55655f5e6adbeb30,0xaad39eaba5aaf06b,0x8775c0f86abe585f,0xd48e28a284c5098a,0x2a4c51550d903c92,0x4509a4d2fe284c52,0x38a28aa924922a8,0xc5319ac7fe284d15,0x188c515466b15468,0xa8c551aa2a2290d9,0x91a73d63eaf791a5,0x1e46e0f91f0c2ee0,0x8f4c78ed24ad492a,0x91c09ef4a9995579,0x14ca95249548e5a5,0x4ce453292551ac16,0x6dc8a650f5d2a6ad,0x2ad6555e95138d66,0x9ef4b496d5b2f6cd,0x15ab723288d5b6bc,0xc669cf19aabc66eb,0xa5f0d1ee16f198fd,0xedb75b75b7531da2,0x3818fbf1e47cf8da,0x3dfb75b7581da23c,0x6dc6d7990ed5dea6,0x321a8e079b1eb90c,0x16bbb7195eb8ccf5,0x49e35b018f3f549a,0x4c063afd7469cf72,0x7c99dc8eb2fd1a8f,0xf47cb0b3821f1673] := by decide +kernel
theorem a6 : Q 48 [0x1,0x426298c514514515,0x5a492e48a284c509,0xab6314c7292c5318,0xa28a6309aa298e51,0x45155149155f6515,0x27ada834e3a0f868,0x38a7aed50f63e1a2,0xd9ce731da28a28cb,0x2c30923e146111a2,0x1345196585144276,0x3951851851844688,0x4c6645787184978a,0x4c97138658447cac,0xd669c759a9bd1cec,0x67e1ae3d16b3f998,0xee668b1451426284,0xc514c628aa86c90e,0x48a284d2697f1426,0x291fc51455454455,0x48ee284d1258aa31,0x526935455192bb15,0x535a2290d991a71d,0x16a6f91f0e46d574,0xebf0d16b3f918ed5,0x55554c6aab4d3f3a,0x4b6a84cb71365554,0xb6aaaad2ad25b542,0x70aaaab484cc6c9a,0xe935d25b55470aa4,0x33db2239447db4bf,0xaad38eab537aad50,0xfc35c7b4fd67ef3e,0x19cc7628a284c509,0x8a28a2aa1b237924,0x8a13142628a28a6b,0x251245498aa33591,0x9c5098a29ac54546,0x23359ad1518a4366,0xb7235b7a2d74f236,0x3fc8daae9d75c7a2,0xd972339fbe86fd0d,0x84fd7986fd0dfb0b,0xd7d22ffa1b09fa63,0xdfa1bf48afe9ac2,0x7e84c366b35fa433,0x580e164b8986d261,0xbb1d8c066b2180f1,0x69c745a9bd8fea87,0x487a2d21ed47487b,0xc3ce63b145145142,0x6298c51550d913c9,0xb45145098a631454,0x99aedc6d14262a8c,0x5518aa8a48a6b958,0xa9335cacd78a8d76,0x43d617234e3a2d4d,0xf23543a75f869d7e,0x1a2d67f8b39c308a,0xe13dc3cace125f2b,0x3849644784070f24,0x378485fcc3c909e1,0x20f9ec57cfcc5640,0xf3dc27b99c333018,0xf9c570b3d80cf63c,0x701c0f959f2b3e56,0x7cace36b0f4b3a8d,0xc74f53b5d0e361a7] := by decide +kernel
theorem a7 : Q 56 [0xa28a13142,0x628a28aaaa4ea52f,0x1426284c51451555,0x491454998d5ad8aa,0x324a4e284c5498a6,0x354524535a8c5245,0x5190c57235b79cdf,0x72339c8dd72345a6,0x3f561bf65db6eb6e,0xb6ea63b4c70328fe,0x3c945f1b4a1f6eb6,0x941f581da63c6dc6,0xdd57643d4c64351c,0xd35e4ff21e24351,0xe32b01e24bd5478d,0x8c064f7d546a3c60,0x7ae8d38e8b8af92f,0xd50fa351fe8d168b,0x673e2ce669ae9ae8,0x6cdf5d24de5d35d3,0x406ef26c24ef35d0,0x19beba49b6ba6ba6,0xba4e7361299acd35,0x94c934974a65335d,0x3d94c56eea0381ba,0x486c26e80dd35ba6,0xb7406e80d141bbce,0xaf3771c5d01ba7b7,0x4f6e80e76b6f39be,0xc96ec679d937e77c,0xb9db4e9a69a7df7d,0x31d25bf69b4664d7,0xa690dfbe98e92dfb,0x4d8f5f7da7d31d2a,0x3f6b74db486e16a3,0xda8e949ea1b85eb,0x3f5e7ac0cf69ef3,0x99cdf69ef75e2d16,0x9ef39a7bf261af65,0xa28a25b44b6888d1,0x11ca0b84564cf849,0x6888e199a2834498,0xe896d163fa223941,0x70a30fad111c3eb4,0x506888fd699f4646,0x5b633ca9d747d70b,0x19d15ebc24b79a31,0xd191fadd7bb25fa3,0x23851ce8fae1f5fa,0xd8fe8aec469b7bd9,0x2de1f5eed3df0fad,0x191c3eb9531f0fae,0x548bc333f592be1f,0x592d33e5b2dd6cb7,0xb79accb64a72d92,0x7c92ef32d923cb7f,0x3243fccb7db237c2,0xe16b3227acd6693f,0x583d0d41f43577d0,0xe86a2745b8d3628a,0x28a284c50984e262,0x8aaaa4a724514261,0x314c62aa284d1142,0x628a47f54b629223,0x145318aa354b6a96,0xc91192bb548be88a,0x8b2234e388d74e23,0x7f388d17c35c7a2d,0x67e731d8a28a28a2,0x8a631426ad249f24,0x514c628a6309aa2c,0xa28a28a631426a8a,0x48aa86e51552dd36,0x39496cc0e5b5069c,0x741a9bd06a87adae,0x3ec68b45acff163b] := by decide +kernel
theorem a8 : Q 64 [0x1efa1b,0xf43613f5e61bf437,0xec2f5f4d7e86c27e,0x98c37e86fd01fa6b,0x51fcd35fe84cd66b,0x359ac067b0192c36,0x130dd8ec7a80c061,0xbc5a9ddd6b67633a,0xa1d21edb487b33d2,0x1edb1d8ee594172e,0x32b94b62be4672b9,0x4465779712b7ca5b,0x1957c6728cca9f2,0x88c175b94a8e2b05,0x8ae519ccc1652f01,0x945f1958cd678cac,0x560319cac064d719,0xcac672b48bb8dc6a,0xf267d4ed77348bb,0xc00012092506050,0x280915dd12050492,0x924ace050c84094,0x48149098140a488c,0x2522112888c0a05,0x2426092446190434,0x8a9512888c0a4a8c,0x143c0a9104a277a2,0x452890aa2b6f4574,0xe8931d139d2f561d,0xf659249249213242,0x6cda8ca56f44924a,0xce4b36a24a35b242,0x6484c909b24a24a2,0x4b303d526896c941,0x921309e203475459,0x99a71e668b63fb55,0xe668bd1ae3d16b3f,0x5d8ec122d0000281,0x4040957d32150482,0x45bac0c0a484d622,0xd56a2830ada5b005,0xa05169285aad0a81,0x40a020990a8b6d28,0x381506c5a8d568a6,0xdb1ab47b8adbf12a,0xbe317705b19f15a3,0x875d96492492492c,0xda8ca54f4446484c,0x924951921366d449,0x2496494494446484,0xf52512490984f127,0x3a283d5e68389a22,0x319cae663b99b65f,0xd6db99a2e97ab0e7,0xb2d763b145142628,0x4c51451550d951c9,0x24509a4d2fe284c5,0x118a28a6b2512455,0x1a4e262a8cd653f1,0x4268a8c4628aa335,0x8a8a8c5519acd68a,0x8c521b35b91adbc9,0x6a6f91b0de46c674,0xebb0dc38ecb418ed,0x24994aa552d85791,0x44a283c8a2522922,0x954b2c8a2722894a,0xa35a58967228944f,0xf4a826b48e4692da,0x25141e29e4510f22,0xadc8822bc8a2234c,0xb35b856df0ae9e16,0x33d2f57b365c2537] := by decide +kernel
theorem a9 : Q 72 [0x1,0x24924924b2ca3897,0x3d11192132492496,0x594494446484c909,0x921364944924c613,0x21aec94495d82cf6,0x8aec951a2bb6497e,0xb399cdf7eb75fad8,0xfe98770787bd9723,0x3982083e83e9a09a,0x482333413413d9bc,0x830825c707d29826,0x920b268268269ec1,0x84d01827b34901a0,0xc127d099a1b04f66,0x80c1f4a64315f6c1,0x24a609a5334f608a,0xcd3da22337924c66,0xcb29bc9a7b34f66f,0x28f762f8edf64b76,0x3fa3dcb7e8f7667a,0x3dda65b2dd6cb70b,0x79accb65b72d96bc,0xb4ef32daccb6597a,0xdfceb657f99c2e17,0x395acde693f53bd,0x4ea753577d4d5bea,0x276da6d3628a28a2,0x84c5098a2aaa96dc,0x91450984c5155151,0x142628aa8a88a2a8,0xc531aa5b1426892c,0x509aa6b24946911a,0x99c46b672db55cb6,0xdb4ebacbdb6a8f1d,0x8ec5145145145318,0xa1357d2d79228a28,0xa6331aa2ca2a4c51,0x45518a1354594554,0x364b2ad8c3763250,0x6ca0e50daed4cebb,0x5b3a75d50f5b5cbd,0x6db6db547aac7628,0x4c5318a28a28a2ab,0x4969c9145518a135,0x6c6298e5258a1314,0x514c66354531ca28,0xa58f155165155f49,0xb65f506a6741bad0,0x6eb633aa1ec6ebf6,0xdaa3fb63b1451451,0x4514c6298d4659f5,0x4365972451451452,0xc78aa314c6a8a0b1,0x4509a8d5ad8a0b99,0x8aad6cd6490d76ad,0x8cd6587250643ada,0xae260b35c8d4ceeb,0x5b3a75d50e9d7597,0xa75dd6db5478ece6,0x8a28a32cb08ccaff,0xa3088d109a28cb2,0xc28c28c24b44260b,0x99a30a33344265b1,0x580e146141a2bb86,0x586672bcd1cea677,0x5ad9d1ced5748bb8,0x3db7367f59cfd6eb] := by decide +kernel
theorem a10 : Q 80 [0xa28a28,0xa13142628aafa63f,0x24914514c6284c51,0x4362a228a6314262,0x8a1b2512436f3142,0x61b0de293b1eacd8,0xd76ac7adbad25ea6,0xfadafbeb6af74cbb,0x3bd063b451466689,0x6c1688ac670ccd11,0x1a263744b662f461,0x19c28c33344472ca,0xc1661f86160b307c,0x2b344b65f7058ac1,0x62b2e7a2bb159ec5,0x6b397b70cce125a3,0x9d369b517933e863,0xa7683a39d8649248,0x4c90988e26492cb2,0x8a263744924c4e4b,0x2ab6512446892c90,0x992832426c98d9ed,0xa24b44b6484c265e,0xf25125124272971d,0x124c6888d925a99c,0x96db25b6c98efe71,0xcfacbdb6a8f118ec,0x2814004824048c,0x5e89028249313814,0x1248082240a4a4c1,0x205049283048a130,0x2825221501044814,0x32194882512888c0,0xa484d14d12054485,0x5162fa2fb458fe88,0xef76e470ffb2c514,0x5098a13145145555,0x30f9248a1309a5fc,0x5098a28a2d22a213,0x14509a4e26284e93,0xb8a134427331576,0x2d2284d1098a1354,0xf6492a345911b17c,0x46fb11aafcb6c674,0xc3ae5d57f1a7918e,0xc924909921324965,0x9471307a24a4c911,0xa0f36484c9259651,0x6515d924aec909ca,0x60724268aed06432,0x51251254729ed15d,0xdabb46d59fad8bed,0x677dfadd7eb6aba6,0x1dc1ec978c3c8c76,0x8a28a32cb0c2b384,0xb6884c97138512da,0x28cb2c32c24b4427,0x92d12f3a27b4612,0x5a21325c4e144660,0x384b78c0c668f2f3,0x95e72bcde6b353ba,0xcdd6c67543bad72f,0x1b65acdb64b1d800,0x50280006432432ff,0xa74beeb51e82f781,0x400350c86504431e,0x82182455d8245518,0x2186453182486bb4,0x5e706b0492816110,0xd15d80da0594d6a0,0xd64a8d22532efad5,0x15d835b25b443003,0xddb17c76fbdd92ff,0x76e47dd975c3eecb] := by decide +kernel
theorem a11 : Q 88 [0x5b2dd6ec70b7,0x9aac9763353bccd2,0xef32daccb667fadf,0xceb6b332fc2e1664,0xf31faad6693f4d3a,0x8bea6a0f507a8dd4,0x6ea274cba6d36284,0xc5098a28a28a2aaa,0x9a9c924509a4e262,0x84e934f8a1344264,0xb898a13142613145,0x9d22a2284c5098a,0xa8a1324557d24565,0x911a69cb6fb2dbec,0xb6a6fb1abdd32ebe,0x7418ec5098a13145,0x98a28a2aaa9a5c9,0x245098a13a4d1e28,0x4d10992e26284c51,0x426284cc748a1344,0x5098a2aa2922abe9,0x22b2c88d34e5b7d9,0x6df65b537d8d5ee9,0x975f38ec774d263a,0x69f7df6979fa5ba4,0x26f389da8d34fb4d,0x21331c34bcccef4f,0xb4fa5ba426f389c3,0x4fa1bf4b61b498cc,0x376cb688e125c0d3,0x4f0b75ae9d4deaaf,0x57bc2d9df0bc192c,0x7628a28a28a298c5,0x49a8cd0ea86ccfe4,0xea28a13142628a63,0x1426a34d799dc505,0x8a284c26ad6c5245,0x56b66b25762aa5b3,0x599bc95d90ccce0b,0x21c8d34efb5b3a75,0xe2be9d7933a75df6,0x9975f39cce628a28,0x4c5098a28a2aaa99,0x7c9245098a131451,0x45a454451426a34b,0xf8a13a5e6284c516,0x91510988d532b924,0xb2c88d58e5b7596d,0xb2e5b537afbd5ee9,0x975f3aec77efa1b0,0xd86c27ebcc37e86f,0xd85ebc86fd0d84fd,0x986fd0dfa03f4d6,0xa3f9a6bfd099afd0,0xd9ac8665701cac36,0x130dd8ec6430dea0,0x3c5a69df6b677da9,0xbd21e997487afbd2,0x1e9971d8ec924924,0x9259d4c9e8ca888c,0x9499249248cc919c,0xac94446484d77132,0x5764b24a24a2bb24,0x26c90f149d8c678a,0x22321991fd69a77d,0xad9d31f3df4c7b7d,0xd32ebe795d2d7783] := by decide +kernel
theorem a12 : Q 96 [0x145,0x14514514c6284d50,0xd9cdc96451451453,0x18a13945955628a2,0x8aa31426a8a48aa9,0xac9b1b29354b66b9,0x5b29349e36c8d34f,0x2b5b3a75d4de9d75,0x9ba75df69975f3aa,0xc76284c5318a28a2,0x8a2ab49cbc964509,0x8a131546284fd798,0xa6394c6bb145145f,0x4594514dfe2fbacb,0xafbeca6314c76daf,0x341ab1d0783b1bae,0x2ef14fb1afbc47eb,0x4f558ec0a0904824,0x240012393a240a0,0x924460914260924e,0x3e05028140a05548,0x6412095282512888,0xc0a484c02412ca04,0xa240a4a8c0411205,0x40a640a990aa2ac7,0x44e2e8b59d145cab,0x1f11bad3c0a35000,0x3219d5568d387a,0xd47a0e0e05028140,0xa2d14dfe19154619,0xd556816350090480,0xc827555a0b506b04,0x92b10b501b58bab5,0xc6060369174deeb5,0x9556036c9bbd6a03,0x60b5638edd60b458,0x2dc9e0b3988bd69e,0x28a28a284c5098a2,0xabe9369b9c514549,0x84c5098a1357d245,0x14c6284c51551491,0x4369385a6bc509e2,0x4b15261b14917536,0xbaed58ebb497c8dd,0x6bb1daed16d2fd58,0x89d960fa0f208268,0x26920c2682683c9b,0xc830826df07d74d6,0xf2692034182cfa6,0x334d60fa686c1e4d,0x4d24124d04d04de,0x4115bba8cd56092e,0x826ba6f2e9b5cde6,0x5559bc926336594d,0xe4de4de4de406ac7,0x1dbace68b019b3c0,0x6e4f01887d965966,0xd66d66584d8f288d,0x92db26bf67566d31,0xb26395964b663b59,0xb599599446c84d57,0x13d606ce3acaabd5,0x272f3288f935bcae,0x972bc18edd7a351f,0xcad63e20f523aae9,0x628a28a28a298c50,0x9ab492c9abc51451,0x552da4d549d25b26,0x9798a2aa5b1426a8,0xa48aad6c50986c52,0x45b556298ede506a,0xc741acdd06eb39a2,0xd063b81acdc40ecb] := by decide +kernel
theorem a13 : Q 104 [0x911a0d33e488c941,0x92492cb28928936a,0xe079b2506333c39,0x2234496488c94188,0xd92646892893ac8c,0x944941a24e3b3949,0x19b36399a69e66b6,0xf77fb17e66b6f877,0xa85d19ea57418ec9,0x11aed33e488c93bf,0x92492cb28b28924c,0x8c941ca777244689,0x2c911924c8ed91a6,0x3e526468fac94779,0x28928932ece526f6,0xca75d58e9a777fa7,0x3ddfec5f77fa71e1,0xde9cf467a95e463b,0x44968a28cb2c32c2,0x4b44470a28a32cb0,0x88d570cad13afa3b,0x346125a2bb25e6e1,0x44668f784978a7bc,0x668f32aae125c24b,0x25e6d669a759a9dd,0x6de9c74e7a85dd1e,0xd27598ec963b3b7e,0xa43d487a9d9c878b,0xd5560bd417aa3bf5,0x9190e468ef21aad1,0xdf23c5a4fcebe8ef,0x5ea435dc8c17a32,0x182c860bd1cec164,0x305fae7675705cac,0x8690f55a37e76434,0x87ab1d34ec5f533b,0xa5d38ee974e7ba5c,0xe68cf52be2ce674f,0xe677c80d07caac07,0xc80f901f28f7d9a3,0xdd07c88c07b347bf,0x203e6778b48ba4fc,0xf6239decd1ef3b01,0x9ec071b01a0c072b,0x9580c060301c6d58,0xe9a762fa9dd6de9c,0x762ba73d8ae9cf62,0xba95e363b44b6892,0xd147147986125a22,0x344e8e896f139fa2,0x4b84e6f09cbe179a,0x24b96584e4f0a309,0x2d15d9c3f119e309,0x2f1373f3cf26c794,0xd5f092e125acd369,0xba9b8e8696758fac,0xd3fe492484c91188,0xf36492cb28a27474,0x4924941b249c7d12,0x592892c909921324,0x26c98d931a2f3449,0x6484c26707251251,0x119329b7e535f928,0xb25b25e0c96db25a,0x4bd74eba7557aabc,0x49ee37118ec51451,0x45098a1314554367,0x3f2491451426284c,0x51511515d8a28aa9,0xac95d92131546298,0xd52d9ad76484c26a,0x9ac925166469a77d,0xad9d3ae8b4ebbed3,0xaeaf7123ad3d763b] := by decide +kernel
theorem a14 : Q 112 [0x8268268268a0,0xa3ca4dcd04d0793e,0xb8268268a0aa6826,0x82cba0e2e8a08a6b,0xae826fbc96cd14d3,0x71365199a6f3e98c,0xd84d971340675737,0xb99bcbbe5870193d,0xc067cf018f3c0627,0x7b6dd6dd6dd6dc79,0x3e3e223d1e6ed2d9,0xefedd6dd6d3dbe36,0xe27afb4b643b547a,0xa8c867a72182c475,0xb89daa3d7549a8f1,0x95eb8f6d778cac07,0x8a0d060359eb0bd1,0x9cce6fb2ebbaf468,0xbd1f2c4de0c7c59c,0xf6d0c5b636022c07,0x6808b30208301156,0x4415b10744ac0013,0xa7826df04b8e09e7,0xc9de45f04f2e08ef,0xc1133c308ce1e61e,0x61e6159f22384967,0x9784070f30f30f22,0x384b67b15f22b3dc,0x3c88c5613018acf6,0x3e5560349ace27c,0xbcc97cf2b359f2f3,0x79c6d39e6cf4cb96,0xfdb64df45c6f971b,0x69c6c76488c4649e,0x3c96556ca2488d12,0x492506c9277f4496,0x4a2492832506caad,0x94c7a24b4496892c,0x90988d2fe76f2512,0x512653a7ca4c2c96,0xc978325a99c963b5,0xb7a71d39ea17467a,0x95c463b24f1e4922,0x311b3aa24a249249,0x2832446c92892892,0x43251251259c590f,0xb6892c95da24b250,0x60b9d82c915b35bf,0x5a69d8bea67f5a71,0xfd63b74ba85d19ea,0x575d8ed955b2cb36,0xaad072db2b2cb36b,0x36aad911caccac90,0xd9b716caee566567,0x101e2cca4b19cae5,0x25daabe6d79cad34,0xf2b533ba5d38fa35,0xbcac768cf52baac,0x76c88d911eb8b644,0x72cad955cb2b6446,0xcb3ab36aad072b2a,0xb959b59b59959959,0xd4ecece3acaccbcc,0xb6f36bce569cf95a,0xb1d30ea675b7a71e,0x569cf467a95d563b] := by decide +kernel
theorem a15 : Q 120 [0xa40032c512056426,0x19000082240a0009,0xb4a240aca4c0c91,0x2056426816532299,0x4eef29a3e53038ac,0x8ef28ffc562af950,0x5e49249263249659,0x471413a22324264a,0x7c9249659459444,0x6484d77132495dda,0x634993293f325466,0x321928928aec949c,0xa7bb4c6634577692,0xfd69cf38bbefd6eb,0xf5f0d30e947153a9,0x1e463b2492492d92,0x4b2ca28ccd11192f,0x36484c91192492cb,0x28b2888c909924b2,0xca2884cb6888d567,0xdf24564a2bb2da5f,0xc909ca7b9556498e,0x11196c963b25e0c9,0x6db29bf0c7ee33f4,0x73b2c963b555555f,0x55a55b5149baaafa,0xad2ab2ad34d2ab21,0xbf7db7d66155a05d,0x566872ff967e0651,0xf558fbc53e0df041,0x74137504dd413710,0x51e526e80704d04d,0x4fee6f20a2682e8,0x3a9baba6a2eebc92,0xdd04db7537134dc4,0xd37137901a03ce1e,0x67f2fb965c065170,0x18f9c067c7018a5e,0x49ec915403c92491,0x5924164920a2494c,0x903722b22a019000,0x7d7076f070705ef0,0x7ff050f03df07bf1,0x47835e4924924a46,0x3fbc164828b64924,0xa6094c82c9488198,0x1b4ecf69fbed37f,0xea58fb4a0f69edc5,0xe0cf80065d107a0,0x2000066403083d,0x411313a11301f9d1,0xd7d19dd179d13fd0,0xf5d1e9ca627f47df] := by decide +kernel
theorem a16 : Q 128 [0x24924924965945,0x143fa2232426488c,0x92496591198d1651,0x11d6c92592512511,0x19213d4944946064,0xa4e5e655596e199b,0x25b258ec96fb25b6,0xf468b95eac5de0ef,0x558ed1291492cb24,0x4a241e5139148a40,0xac8b39239659027f,0x7581da143bc286f8,0x4e5e332d3957c92f,0x90be1173b2cb2cd,0xacdaccb0a1be511b,0x25b659d59b4c6a36,0x656556c96d276b36,0xb32b3288d909ea7e,0xf671d6555ea93979,0xb4c66394476bce56,0x9cf95e0d30eeb2ab,0xf0e56b4716fad3d5,0x63b0032090004812,0xca0c121900248666,0x1118654a090c9286,0xa803a84195a5433c,0xa6a7950ae0b30fca,0x547158d5e516ba49,0x25b6554b8944ca23,0x52a4b6cb12854b2c,0x85c4a14dc5642cb8,0x942ca13c0e641198,0xccf0e3334f8acc2e,0x3329f9ec69e33167,0x8cd0be492492492c,0xb28ca8574446484c,0x94192492cb289288,0x8c909a0e26484c46,0x4b24aed124951a0f,0x55d9289283242613,0xc4f6888edf9a0d09,0xe8a0c664b99adbe6,0x6fbf5aafe66c374c,0x3eac58ecb418ec01,0xa8240b4048136a0c,0x12107e004901a865,0x6209035dae286ae8,0x41605a11ce4e6970,0x5a09c1660f05921c,0x5640f058afe49241,0x452dc920083f82c1,0x60b22b0416414332,0x4162b0096410624e,0xfe49c7c940f92837,0x248fec901c56e0e7] := by decide +kernel
theorem a17 : R 136 7 (p [0x11,0x7e4b45792d10e877,0x5992d664b4c3a19d,0x1ce84747392d67eb,0x407e8d22fa359e8e,0x371b8dc6d668df46,0xfa6d34e9b53bb8d6,0xeb0f50bb27d5ce8,0xc74d800900904922,0x30120492114e1229,0x24065041fa44064,0x329158a441280708,0x2c8a2fd13a3a2637,0x4516e577253911c7,0xe88c7c924924925,0x96514516e888c979,0xb242649213099289,0xf25955b289223444,0x62324909b24a0dd1,0x2592888c467ff251,0x2515d921394f3f2a,0xac931c33364b64b1,0xd92d25e4b6d9cd16,0x43f58f8c5d96231d,0x800001904a04229c,0x24940a000641282,0x6841726ca9116a3,0x71457e273f31796d,0xf12b7e2897018dff,0x1187c920b2492008,0xa790590516414132,0x4145905142720120,0x915820a0d24f1e49,0x89c944f925672511,0xfa8ddc60e0f72492,0x4924966d46544ba2,0x2324264a23c92490,0x984d9b5125141d6c,0x9259251251119213,0xd49449444623c407,0x8c0c931a28366c73,0x31dccdf63b6dccd1,0x7a3c98bfd69ebb1d,0xa49240ec8a252292,0xc8b392596451391a,0xb72adc8107229985,0x10f09cde12d780c9,0x3fc90de143fc22f7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17))))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk B p10u3d1 p10u3d2 143 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem a0 : Q 0 [0x8c46238988e268,0x311aafb64b998adc,0x979b11c4c462af11,0xc4c54e2355f6c962,0x325955c471341967,0xe4629f55949e4629,0x7258a3c46807143c,0x8fd723f589fc4656,0xf29f89dfd64f7419,0x9bc965575591fd46,0xe8171dbec3be8370,0x93a71c0eecb89c4c,0xa6f132b3959c92e4,0x97137e6e26267898,0x97c4ae4978991fe2,0x624f2b7a01cade24,0x72ab9a3c47e59f2c,0xf91fcbbe7cf30fba,0xce3e81f31fbace9e,0xdb3238ec768341ae,0xd06bb29ba0e27db8,0x1cce5623799e6d07,0x13117a0d7622741c,0x4f1621f99a0e6621,0x741c4e4656f41883,0xca8f23103c8e6655,0x79187ff161f75d96,0x7e6647f5d967f461,0xef99967f161e7999,0x67fb668f49b9c9ce,0x6fb0efa07e97ab03,0x7b2e271329bc4cac,0xe56724b925c3af9b,0x89873e261c70df92,0x5e261b78999bc35e,0x1a72b7955c33e68f,0xcb91fc31e47f27b,0x9f3cafe8b313a0dc,0xc7fc33a3a2cdee73,0x1daad57db55c0d57,0x32b3aaf372b5986,0x1e579b55925c2fea,0xbc5aae061775585b,0xe56ab95859d5615f,0x2d3951e0666f2a38,0x55c29e54729f955d,0x56807c5851ca8e52,0x7d1e2ca7e13fc594,0x9e5647f8d84de361,0x2f81977d12e58737,0x79e9c24eeba5f0c0,0xce01789c4ca6f132,0xb3c4c92e49708fe6,0xf3611789843e2649,0x789841c1fe66f07b,0x83bcade5572ab9a3,0xca4e0e7293837c9e,0xe7cf2e79b5cd5e9c,0x73a7eace8e05f007,0xd2c764b25ccc972b,0x25acd66b324b92f3,0x647f06bacf368573,0xe792f360cf25831c,0x960bf05bacc92e4b,0x89acf364b8994fc1,0x5e49f053927c13e4,0xb2b7acc8ffeb2b78,0x25f464cf347e8ca4,0xe4cf2cfe8ca4f1b2,0xefc6c11f1b27bc6c,0x10e85724381fca9e,0x776d81bd1606702,0xfc4e2653789959e2,0x649724be6cf9f9b0,0x2bc4c09f1302380f,0xf371333780dd00e0,0x2f23f95bc04e5272,0xcf949c9ee01f3e79,0x83ce0e79f65991d9,0x66f700b803c00e3b] := by decide +kernel
theorem a1 : Q 8 [0x1451426284c5145,0x1555496484e284cc,0x65371426298c5145,0x555245a4c6f3898a,0x639483e284c53184,0xd5154648bea8c524,0x531da2b418dfd062,0xf741905e4629f418,0x83ca8e0f705780dc,0x5145098a13145498,0xa2aaa93a903c509a,0x4ca6e284c52038a2,0x8aaaa4aa2a8c531b,0x23ff142628aa3a54,0x75b645519ac52456,0x457231bb8cbc5df2,0x31fbc8c52f230d79,0x51c2ae0a70179249,0x2496c92596514666,0x888c90988e26488c,0x9249659459444648,0x4c92596510996c78,0xe48ac944464a4c47,0x1394f6888edf992c,0x6de4b17392c51e20,0x70d3853c1de49f04,0xf92c7dfefa1bf437,0xe86fd0d96fd2dc2c,0x7cfaf23df1ebfa1b,0xf437e8f3c370bf4b,0x7afa6bf5461b519a,0xc365b35a8e164971,0xe39ac369351eb030,0xdeb0301eabb018ef,0xf163671938b7c50e,0x24fc587df16147c5,0x8edc12e02786119c,0x3cc3c98e125f30f3,0xacc75f080e1e4c7,0x96f987984f62b3d,0x98e109f22b3dc203,0x85cac92e330980c5,0x67b01f2ab55c6c6b,0xe31716789dc47e1e,0xf0cbc6c74f1b09bc,0x6c11e39fcd8e5f36,0x38f1c391ff3647fc,0xda89c6fea2f1bb8d,0xbd1de47fcd8d9cf2,0xe9373cb91fcaae89,0x71afa25cb3e85727,0xbaa9ccfe55f40b98,0x7ce4e57f2c3973c9,0xe60f3e78ec47131,0x1e6c46234188d56a,0xb2592c6ae4bcd88e,0x26231a788e26bb1a,0x388f36ab19faac66,0xe4b23f88f368341a,0xac65e4b1192f3623,0x2b78c9d77335d92f,0x36bb18fcac62f2b1,0x87a0c60e4bcdaac9,0x2e47f33f8edd6734,0x59bbcdae07f383c4,0xe2653729b959cace,0x49724b8bff379b29,0xb8bdcace2ef173c4,0xc8ff1316f95bd00e,0x56f23f8b5cd1e2cf,0x1638afc8fe4f73e7,0x957df671f7d989cf,0x4e6af2a79e7c763b] := by decide +kernel
theorem a2 : R 16 5 (p [0x46235d88e,0x6235992c8de2322,0xf88c88e4372588fb,0x642799903e66231e,0xfc0e570359acc8fe,0x4771ab8bfc56e26f,0x11b875c30e11f23f,0x835c5145145098a1,0x309c4c5155549248,0xde284c262915c554,0xb6a92284c514c6a8,0xa407244628a6314c,0x6a96d5ad92232446,0x3d71491591d788c7,0x3e231a788c55e232,0x3388bc39e17f08b8,0x33c0ae28a28a28a2,0x98c509abe936917c,0x522b8a284c26afa4,0x8a28a298c509aa29,0x2286c524556161bb,0x192231527a80d763,0x975d8d1c54e2675d,0x889d7644fc5843c1,0x8e04f555555555a6,0x9a4b6a84d94488ea,0x96d5555a4b663669,0x555a55a4b6a84d95,0x436ad30b5526cab6,0xf2c88e555aac71ea,0xb19faac4bf8b0e3c,0xc2eeab21f82fc08,0xea84d52daaaaaad2,0xad2ab2890dd509aa,0x13f616a84d955aa5,0xb555f55a4b663655,0x2dd2ad2ab2afa3cf,0x56df598556387559,0xbd56337ed895c43,0xe1bf5585bc16e03f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk B p10u3d0 p10u3d1 21 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem a0 : R 0 1 (p [0x2271316789,0x8cbc4c31c31f379b,0xa709f8984bc4c23,0xc21f371329f07f43,0x707706f19f067157,0x1cf15712705f3ff0,0x5704f04703f03702,0xf02701f01700f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d6
def R := chunk B p11u2d6 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x20d81,0xda410480c5945244,0x28885930059da4d2,0x481292600b3b49a4] := by decide +kernel
theorem a1 : Q 8 [0x910782424820ca,0xb45883f6d209324,0xa45b03b4820981da,0x4c04106c0ed20822] := by decide +kernel
theorem a2 : Q 16 [0x24c241,0x2492480c06406490,0x220f8ac904915106] := by decide +kernel
theorem a3 : Q 24 [0x102104020d,0xb2d883f659038224,0xd054a2816524c81] := by decide +kernel
theorem a4 : Q 32 [0x29002,0xa492412483000208,0x10a49018248a4901] := by decide +kernel
theorem a5 : Q 40 [0x3b6,0xc860300081804060,0x81928209049248b,0x6db6996d068aad14] := by decide +kernel
theorem a6 : Q 48 [0x14100b004024024,0x24000a080582607,0x6926024880000001] := by decide +kernel
theorem a7 : R 56 5 (p [0x80001000000,0x82400080490090]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk B p11u2d5 p11u2d6 61 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem a0 : Q 0 [0x83b,0x1a08340180044101,0x810081db4db03321,0x80c00808010c02c8,0x84c8406022496,0x85648a40acb2c6e5,0x9020820e2494922b,0x2481c92db60adc80] := by decide +kernel
theorem a1 : Q 8 [0x33b011603b,0x44b6808b30312b00,0x898061000440,0x2891640402c04080,0x50048050a4000404,0x2c0408050048050,0xa4000500a0402c03,0x820b2000202482c,0x92401182c9240244,0x2d32083002808801,0x10008820120402] := by decide +kernel
theorem a2 : Q 16 [0x22ca6e0165,0x6d209b60401e6995,0xd20930c925b003e4,0x8e852456d96594b9,0xb90b81847052145,0x2089802120644c,0xa880592092496492,0x499492481b124130,0x6e40d86f12a8c006,0x4009200009264120,0x20803a84195a4124,0x9249004000201421,0x2a06100a0402812,0xb04924924124824] := by decide +kernel
theorem a3 : Q 24 [0x1015248160b0046,0x74100f0125802a08,0x69a8400a8145a403,0x403b000084028420,0x140995100a201013,0xbf106934c0d90161,0x846c094c06924698] := by decide +kernel
theorem a4 : Q 32 [0x8b1278,0x6d5a41241010603,0x2618000000900000,0x9001001231aa0570,0x34dd75e20c82d248,0xa2c49e01d5441482,0x4824c3492220c924,0x92482c9200019244,0x5492492050148052,0x231482c924914920] := by decide +kernel
theorem a5 : Q 40 [0x8,0xb127807551040c82,0x4824c3678f094924,0x11a6068b12780755,0xa2081d01a609bd90,0x4986d10e14924113,0xbc0d163f700da81d,0xa034c13531052093,0xd023f71890929a9,0x8221600241260010,0x4000a401b41436d9,0x502092083dc20544] := by decide +kernel
theorem a6 : Q 48 [0x451,0x48200234e2552895,0x8949244820022601,0x80500d12090040,0x8080000001006354,0xae0083249248a48,0x2031028836d04192,0x480c80aa0c80c808,0x36d0702083202082,0x82d306488143129,0x1ab2044c10391924] := by decide +kernel
theorem a7 : Q 56 [0x98153706db81904c,0xc8202080bc06656,0x201492d805f2471,0x3088d2456d96594b,0x90b90b816982ad42,0x8a00010008000072,0x8154b41810949241,0x1a6049248ac92492,0x2a0c82c924144800,0xf924924824922b,0x20c9860d8205248d,0x30c300c0a4824698] := by decide +kernel
theorem a8 : Q 64 [0x3600,0xb3928b4cac80a44e,0x9125a44a8c4c4966,0x5c510b0244624482,0x4c04160b24164560,0x8ac82c82a01f9248,0x232083408fdc624,0x29a9822160024126,0x2014000402c0809,0xa0216480009959,0x60b048a811334030,0x38600665601f4312,0x2490ba2c49e01b5,0x690490404180c986] := by decide +kernel
theorem a9 : Q 72 [0xd9a48c310486c0,0xd3100a0410400000,0x2150cf1e36901020,0x1400201420000021,0x4400000064009200,0x9008200ea10656,0x502246254894cac8,0x855221649a44312b,0x4596c2215442c9a4] := by decide +kernel
theorem a10 : Q 80 [0x41202741,0x29045820a440a0a0,0x9809cefe4804e0a9,0x2492492492480c92,0x924936d36052920] := by decide +kernel
theorem a11 : Q 88 [0x124b0c7,0x8f9b5f3ac1697d9d,0xf9a7b6d32008ec1c,0x19aeb040dc159705,0xa7202d2e0e361408,0x301526408206f202,0x81c0cb8148023b74,0xf6d92b817a2f9608,0x2f5263704b03a4d,0x29d00bf6d2098112,0x498dc102a492698d] := by decide +kernel
theorem a12 : Q 96 [0x1b1a0,0xe995992d241068b1,0xb011603a2512b06d,0x5c0480834940830,0x4904041037901c20,0x10490124f0720440,0x5499020990151038,0x197023020820000c,0x5120c1048083494,0x830490406404092,0x1048925863c7cda,0xf9d60b4bed27cd39,0x1697041aca04181,0x49a03202a2181944] := by decide +kernel
theorem a13 : Q 104 [0x9492010414401289,0x4400003294a80640,0x820c80ca0832814,0x65405f533a6c07f0,0x1176d01041089512,0xd24020824909fc0f,0xdb68b27f0276981f,0xc984091a92101512] := by decide +kernel
theorem a14 : Q 112 [0x49,0x141de0c15db68b04,0x769edb4db2008ec1,0xc19aeb0413c15970,0x5a630290e0820808,0x100134105120ec08,0x328208224d3023e0,0x6cd8024ada09b607,0x4c2e1241244b6224,0x912022c80480c125,0x1529658293682009,0x454a5960a4da0802] := by decide +kernel
theorem a15 : Q 120 [0x600809,0x37d306f1fffddad8,0x601bc2264920a048,0x20b020200822602b,0xc8a4db6930245e0d,0xf79b5ee0dcb8200e,0x82fedb4c802e8e0,0xc8f9aeb0419c1ce7,0x611d24b605fc91d,0xa48adb2cb297217,0x217020ab71248002,0xc90e806400820c80,0xca03d6502852ca64,0x1492d921f22922b6,0xcb247297256a381c,0xdbee47406844c00,0x4104020342264904] := by decide +kernel
theorem a16 : Q 128 [0x480,0x489d824a01049249,0xa4921a1132012480,0x4120100914894052,0x8803260844080000,0x906400920020802c,0xda0fe1692482c164,0xa40b65320b059048,0x2c164a440c814032,0x8a28a2aaa8439248,0x3f8a131555491551,0x4c648ac83bc34226,0x24900920120904] := by decide +kernel
theorem a17 : Q 136 [0x23e6360408,0x8a612047c904924a,0x749a480000241900,0x248008200da10656,0x486242116c124a00,0x221890844b089210,0x1124b2c16c12402] := by decide +kernel
theorem a18 : Q 144 [0x41a,0x4812410192492482,0x4915d249249ec924,0x904131b8290d0e92,0x810425c280d22490,0x4927a04901124936,0x1247649049248248,0x1400100c041a4a06,0x904060334920124] := by decide +kernel
theorem a19 : Q 152 [0x18183692412,0x61a4910a948a4920,0x136900d0180d2304,0xfe1a49011201b080,0x820d2541015760a0,0x33492012409f1819,0x24362904924a6491,0x59249e9b24044cb0] := by decide +kernel
theorem a20 : Q 160 [0x4,0x1a4a8202ac040808,0xb24124804901013e,0xa0c6e48000174158,0x2fc6902bd0c0e824,0x904c241240b7902b,0xc29c1ae830df4490,0x49bd120926910538] := by decide +kernel
theorem a21 : Q 168 [0x1b61b2db6076c0,0xedb6c0838d850381,0x5320603140410702,0x8820e12028030150,0x28b48201d8008926,0x8000040a000a020,0x80029aa840537d08,0xa69268924c16f82] := by decide +kernel
theorem a22 : Q 176 [0x90124f0411,0x1488104cc26d8197,0x2080c7596376416,0x8ce8219e028680,0x602080602240b080,0x820d254101570501,0x9a4900926db61b03,0x818760c7db2db063,0xa0411a0869a05e20] := by decide +kernel
theorem a23 : Q 184 [0xb4c,0xa9b82083a409490,0x156022829604182e,0x492c326f74f54c1a,0xbfcc4f9a720357e0,0x9a083348810413e6,0x83819702082083,0x81809a0820a43830,0x10410439c107038d,0x56472d2a58104e9,0xb6c1bfb2496c1cf9,0x652a0df40ecb2272,0xcb2041de909ac8ca,0xa0040ec35c95db68,0xb097e5cc10324004] := by decide +kernel
theorem a24 : Q 192 [0x12,0x41077830ff6da2c2,0xdda7209077834587,0xbb6c2bda61ff0281,0xef03bf034d80db62,0x92c0692b65129241,0xde0c3bda6db45853,0x83964d8ffa6ff69b,0xb9b4e000a6df1c7f,0xd37fb09fb9ec814d,0xbe38ffa6ff618f73] := by decide +kernel
theorem a25 : Q 200 [0x882038dc1,0x49047cd0e9281041,0x1170a0348268868b,0x241249e812404492,0x4c6821491d924124,0x924808d049263705,0x43c10692a034820,0xc36d1011761070a4,0x824929024981364a,0x44d32a241209248e,0xc96c920924925324] := by decide +kernel
theorem a26 : Q 208 [0x10d0898009b8,0x1208048048241260,0x2206086c00212f18,0xd487341181127060,0x3591b0209a682413,0x5123694d34dc0893,0x4c6e08106c80e360,0x1a4808924c681301,0xb41b6076c261a400,0x2240020a60201924] := by decide +kernel
theorem a27 : Q 216 [0x981157d81,0x14f041901ca4c819,0x41948c0a3b28a480,0x9fc76db4588f9e7b,0x4e00441d8a392bb6,0xd1622fcb86844c00,0x4920124024120930,0x40c10d8008949240,0x4fe25f20e8b10f3c,0xf4ef100009cc4fc4,0x9c95d1620e4df203,0x24120b348003987f,0x708b026e09bcd61f] := by decide +kernel
theorem a28 : Q 224 [0x4913a4a15f,0x52922024c044220,0x5241001208048040,0x241d8059c57d0104,0xac9209209241015,0x2412012080249618,0x8bf213e7582d2f93,0x5f34e405a5c1341c,0xc06406980806d80,0x8801041c08208301,0x3410410455c10410,0x4038104206026820,0x864198104114f041] := by decide +kernel
theorem a29 : Q 232 [0x24342,0x2600249009201209,0x148a493490027f10,0xce116059c1e7e65a,0x41c668f53fd8afdc,0xeebc480534082402,0x8100264064502a20,0x3422401008040685,0x1083400000004800,0x48040242360550,0x741a113001240141,0x2010482406844c00,0x4104020342264904] := by decide +kernel
theorem a30 : Q 240 [0x4862424a6a4442,0xc904106900640032,0x954a00012150540c,0x92a0540a02e26949,0x454a4b6cb048a936,0x820110002490e800,0x240524041015028,0xa2a242490e96da5,0x496d92469356595b,0x81c0b34e9704921d,0x2006489196080892,0x90124f40ed1480d2,0x3006d8088a1a1130,0x100804068510804] := by decide +kernel
theorem a31 : Q 248 [0xa2a52c822,0x549b41008b0524d0,0x113f080019350004,0x80651402a86faa01,0x44981d8186cc1001,0x993f0008004a2805,0x425f02a006400164,0x874000160a8a0208,0x7a81429655a24fd2,0xd8d4873410760625,0xb1b8d347ff1a69b2,0x9b27f80181b8093a] := by decide +kernel
theorem a32 : Q 256 [0x249241855,0xe532494c12492910,0x32080453c0005a16,0x15702de000720021,0x6a0a508196490592,0x4a4016f82c9ec129,0x90592900320021be,0x3294a8321900,0x60832033820ca051,0x950a5909e99290d0,0xd70a6c0cc1613252,0x43451c29b030d982] := by decide +kernel
theorem a33 : Q 264 [0x34082,0x82c03246db22060,0x20d6502089040602,0x180102492532419,0x4de5325324124904,0x94c129008c16054d,0xc107658008036808,0x1481809a0e041064,0x41045fe02082020,0x62c91ab2060c10bb,0xcd000000350b0bfa,0x168177000390010b,0x5056b28195205246,0xa494a0858216fc22] := by decide +kernel
theorem a34 : Q 272 [0x36051a681089,0x8209049048241000,0x722490093c00b,0x2002080210041502,0x24fc94cac88546c0,0x241011249248084d,0x81ff09b143030e0d,0xcc0000072649030e,0x59001040108020,0x8800c3844c100b00,0x805101a248240503,0x2482c92024482c82,0x882c82c9e8120801] := by decide +kernel
theorem a35 : Q 280 [0xa0281,0xd9404600da088b07,0x19a3fec65c7fdc6c,0x38063c080510004c,0x824a07fc8863e64,0x865e6032e2482892,0x152904003de448d,0x50dd14961ab60688,0x810e334718f1fffd,0xb8d8631e201120ef] := by decide +kernel
theorem a36 : Q 288 [0xb48092,0x7a056d12901a4607,0x6d808880016487,0x403200410019410f,0x5022965320a496c9,0xf914915b659652e,0x595b8106df723860,0x521c1041010009a0,0xa241d81065041000,0x120c80124004100,0x59b5065600034010,0x80440a805920924,0x924a549245644199,0x24422b00a2834c9a,0x988d066591910822] := by decide +kernel
theorem a37 : Q 296 [0x22a5,0x6411302190000090,0x6400920020803684,0x1958034226002080,0x50d08992088d413,0x290410402407a000,0xc834000004802206,0x1540a8041069381,0x8260440412419859,0x4926db4930245e0,0xa139b5ee0dcb8202,0xe08cfa496c33f954,0x8e852456d96594b9,0xb90b8114156e249] := by decide +kernel
theorem a38 : Q 304 [0x490290804,0x5152964113241008,0x800004921d120001,0x10448408a49448,0x4921d05948844324,0x924874148a2c9292,0x49249a4920924926,0x92492692c9269202,0xcd3a49249252a532,0x492204c922120a49] := by decide +kernel
theorem a39 : Q 312 [0x480402022,0x49243a0820100225,0x152b2089810c9259,0x44a9368101124a2,0x9e88320ad1104048,0x22906d9299289,0x26724b0800082112] := by decide +kernel
theorem a40 : Q 320 [0x4,0x8824ac884922110c,0x1291592491512492,0x4028b24884886124,0x92494ab649248849,0x2254482802ea698a,0x9585596120120812,0x44804734d1e895,0xd70f6ad393a01251,0xb24112106900000,0x4921d0000480a480,0x8202a040a2a24249,0xe964112b20ad022] := by decide +kernel
theorem a41 : Q 328 [0x1a2c,0x6c04580e8944ac18,0x120c8012400,0x41006d0832b21890,0x94014120868d2454,0xe596420002494ca8,0x4201244113005449,0x814020810c0090,0x21224a6542420824] := by decide +kernel
theorem a42 : Q 336 [0x29b8,0x100104004900200,0xa6e2400416491001,0x124920036f05915,0x820b05922a091058,0x20a30000db8090b4,0x21af48320248022d,0xe10656800db81201,0x420248820804121a,0xf410082424564924,0x86be49159050a0b,0x22b04540210d3c00,0x1a7900924100b30] := by decide +kernel
theorem a43 : Q 344 [0xe7,0x80094104004b3284,0x82c924800e7c920b,0x22a04905820b22a0,0x7048d0520471d6,0x49000816f192c824,0x38e820104848ac92,0x4810e3c922b20a14,0x1645608a80421bf8,0x37f2012482016,0x6000002419002480,0x8200da10656920b,0x2490053782c92412,0xb24141320b04146] := by decide +kernel
theorem a44 : Q 352 [0x120,0xc801240041006d08,0x32b0000048010000,0x92000012c82256c,0x10eba426436ea492,0x49001d790582c8ac,0x105924541220b041,0x46000eb804840240,0xeb880040082c,0x413206d92d2acb65,0x1c38e921cfc92d8,0x2082244092050dfa] := by decide +kernel
theorem a45 : Q 360 [0xd8d07,0x4cac4b4d040a2189,0x844b41128848001,0x165968b6810efa8a,0x40000077c0810100,0xd303944b4d202,0xb200000404010017,0x70020000120c8012,0x401210b5006d0832,0xb000009264321900,0x248008200da10656] := by decide +kernel
theorem a46 : Q 368 [0x1e7,0x243524962422520,0x9020a4862424ac11,0x8a21001124b24a0,0x510a20910c489220,0xa48965968b609280,0x2012560822884004] := by decide +kernel
theorem a47 : Q 376 [0xd2,0x4d80cb8402252050,0x892c34422cb64b0f,0x3c069c96d3028103,0x1f86116c14014881,0x83ce008104240288,0xfe443cea680836,0xb1e71ffa1daed6c3] := by decide +kernel
theorem a48 : R 384 6 (p [0x483200,0x490010401b420cac,0x9454a5960a4da080,0x29a988d072c8c404,0x4925905b0490c945,0x4a590526d04012cb,0x922422c80482c12]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23)))))) (A (A (A (A (s a24) (A (s a25) (s a26))) (A (s a27) (A (s a28) (s a29)))) (A (A (s a30) (A (s a31) (s a32))) (A (s a33) (A (s a34) (s a35))))) (A (A (A (s a36) (A (s a37) (s a38))) (A (s a39) (A (s a40) (s a41)))) (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk B p11u2d4 p11u2d5 390 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem a0 : Q 0 [0x10c20794,0x3500000d05003501,0xd50028d56b8a4c2,0xd6d46e2924816b03,0xce58e58a49226839,0x64b15963965aec65,0xcb5971be8cf1bc8c,0xc9692496d856b2c5,0x2481d9649659646e,0x3892d6575594a0d3,0xa84d6b41c75b6802,0x140020164004804,0x2c029b9416c8000,0x800000290d261940,0xf286a00005029a0a,0xc81a8140a86a801,0x40ba98cdd46ab5c4,0x2d6d5a9b8a4a1c92,0x40e4b2c96d82d724,0x800f80a024929523,0x81e70ad658a4a548,0x9a0e592c56396596,0x8563866a537558dc,0x75b6a28ca8c28803,0xe159a30a24b003a3,0xca30a30a233c61c4,0x668f388cf9844623] := by decide +kernel
theorem a1 : Q 8 [0x47003f00010d0000,0x7e00801a80354037,0x420402001a00029a,0x84004000d50069a8,0x6009a08201a0d805,0x409a6c04d0740602,0xa0080010000bc01,0xc803d341100a0842,0x814001401700000,0x10c2c02743516800,0x1f000a0e406a3558,0x8028435416aca071,0x10c20794351,0x6800014d05003501,0xb08002eab10b5b51,0xb88000218043081e,0x50d40000341400d4,0x435416b8a4d6b6a,0x3714924b03ce15ac,0xb1492341cb200ba5,0x8e59646e3c92d658,0xec4668de7531ec71] := by decide +kernel
theorem a2 : Q 16 [0x21840,0xf286a00000a68280,0x1a81421aa000baac,0x42d6d46e3b6c6e06,0x9e5e791061c0e876,0x37034e5418703810,0x41a706c1c0e37d37,0xd37934d341459051,0x61366869a2000c7,0x43ab400030df7020,0x806886fb00a96a0c,0x4ac0411203204802,0x1a0a00000882,0x81008000014074d,0x4002181400434086,0x800290c021a05844,0x3d53a034354e8ac1,0x4d04d04d0182683,0xc80fc1341341a4de,0x413417410139a1b7,0x4d77974134df7937,0x934d96d34de40006,0xa06a43b1a0790000,0x19341400d46a10d5,0x2dd56216b8a371] := by decide +kernel
theorem a3 : Q 24 [0x1241648,0x28a0579240009f05,0x82c16456002c82a1,0x599240259041a080,0x50000a80ccf92440,0x1300150420000020,0x1400008058050420,0x100a06a0e40492,0x2000000a43318,0x256435000028b41c,0x80168140a08400a0,0x5775082d595a8388,0x10c0280008058081,0x20142a4402842400,0x517a1129241120d,0x4108aa9028504142,0x92085581c8800000,0x52198c12b21a8840,0x5028390000a054,0x101a814dd420b565,0x6a0e29248a5b615a,0xcb148a481d90b925,0x965615922ee2b2c8,0x1a7509acc838e659] := by decide +kernel
theorem a4 : Q 32 [0x100a0,0xa41100142806,0xb908200100040280,0x100b00a0e40002,0x160141c84824000,0x40000014866304ac,0x86a0000502839000,0xa05435400a05375,0x82d595a83888050,0x100b0102014042,0xd00b0000f800200,0x805000020140141,0xc800040281a83909,0x2400040000014866,0x304ac86a00005168,0x390000a054100281,0x5dd420b5656a0e20,0x860140004028040,0xa9805024000400d,0x486a302d01204da8,0x30480278012406a1,0x95ae202086ae8416] := by decide +kernel
theorem a5 : Q 40 [0x1486130480024,0x86a05b42605000c9,0xd40a05028156ac8,0x820eea105b5100a,0x240284001ac12,0x80586c17f700200,0x10c2c86a00000,0xa0e4000284100053,0x75082d5940e22014,0x1201400a00481aa,0x520000206061aaac,0x83202a8201366c0,0x3ac869b86041492,0x4b6c2b59629240ec,0xab2b2952cb217237,0x159559034ea13599,0x71c492000218050,0x24020140667a0,0x80100a00ab202000,0x200084002f26304a,0xc842000050283900,0xa199eb201e7e05,0x3405e1048b291061] := by decide +kernel
theorem a6 : Q 48 [0x924921ae481b00f,0x3249248683206e49,0x40dc81b81b90361,0xb371e40004300a00,0x24120142020140d,0x5642400040000021,0x8256850d40000141,0xc80005086a80029b,0xa8416aca07180500,0x100b01024028404,0x28005f590900010,0x5e4c6090721,0x8000140a0e40002,0x816102ba10af4014,0xa6811c209165220,0xc200805868120140,0x40402804300019d0,0x2848000300042052,0x1900800002784,0xc81aac800020a,0x140000be2016003,0x820b20002012400] := by decide +kernel
theorem a7 : Q 56 [0x4943,0x26bb8c48496810a,0x31212d4c0a518912,0x930000100a00004,0x280283900008050,0x3507212480008000,0x290cc609590d40,0xa2d072000140a,0x8200502bba8416ac,0xad41c4010c028000,0x8050080201400a01,0x4090001249244ba6,0xe59240b44ac81796,0x40b48905e15ac817,0x8178e74579d01ad7,0x546a4128a9b02090,0xb20b54b1a680000,0x86010c207943500,0x5341419035028,0x4354001755ae2b5b,0x56a6e32486492480,0xc9249240dc834916] := by decide +kernel
theorem a8 : Q 64 [0x1b68,0x74598601656c6831,0x6f180595b605a734,0xca82082b6301a564,0x402cad8c698532a8,0x6c0074924a82ec69,0x1c0f39658a495489,0xa0e5932b14ae5965,0xa958ec6d37d5b137,0x1d2e292492c8848d,0x482252490acd0704,0x775910994265b03,0x9200438400001130,0x861048b2db6370,0x381f7230b29c1b79,0x81e476370381a72a,0xb39504107034e0d,0x82ce0d9a69be9be9,0xb69be83483082c83,0x9ac3582d0040ba0,0x14eed248d3490448,0x3520112b24822520,0x5e072c101bc0492c,0x20894900895820a,0x2b240b5012496040] := by decide +kernel
theorem a9 : Q 72 [0x42840280,0x10120008402a10,0x21c0805012492c0,0xf39638569248d072,0xc74a92c72cb1cb53,0x7de4b6b2c74ab136,0x50dec71004300a00,0x201602048050808,0x503559090001020,0xba0d241a0820d240,0x268269a0d270309b,0x81159a09b8103f8c,0xc8592076db4316d8,0xd808a81db034ec0c,0x4b44ac036d8d8703,0x81f7230b29c1b798,0x1e476370381f7220,0xdb910410702d3c1b,0x61c1b34d37d3793,0x6d37907d06106d06,0x13730c1abc63269c,0xc0a05d8087640a34,0xc48b6d81c0fb9185,0xa60dbcc0f23b1b81,0xc0fb9106dc882e83,0x8169e0d830e0d9a6,0x9be9bc9b69bc83ec,0x25bd2836830c200f] := by decide +kernel
theorem a10 : Q 80 [0x65904f800240964,0x46090c8012433308,0x8c32999404100750,0x832b0000d4870b1a,0x840f200003268280,0x1a8d421aa005baad,0x7158846e32404bc8,0x24924920b2412416,0x482c804900492481,0x6b03ce5962924683,0x964ca58e59646e3c,0x96f2c76233379f4c,0x6b4b8a4924822520,0x5044a492072c884c,0xe0811e9044a49014,0xa4918134bc664249,0x14903225466624b1,0x4b69a90891890b54,0xa6a608810ea41264,0xa88484943029238c,0x48496912a313129a,0x9822152da6542446,0x242d6412601250c0,0xa48e312125a44a8c,0x4c4a6a608854b699,0x50911890b5904980] := by decide +kernel
theorem a11 : Q 88 [0x60b30d028ad802c8,0x4312b60925910100,0x6a5921606e486492,0x499435c35c359ac1,0x4f2435c86b94c90d,0x78d724131ae40d86,0xf12a8d2492481b81,0xb35829e0d2192492,0x3a49037206c4903,0x621a1b90361bd2ca,0x134924b6caa26511,0xe2466834a5496d95,0x42e49659542e429b,0x8acaa16509e0da17,0x5208cc1485140420,0x115120004002c200,0xde124924828a1382,0xc92016c90582c920,0x90582c920a159298,0x2a1498097885828c,0x16802800120200,0x640401203202486,0x100249206e49205,0x8c922b248248ac92,0x922bbdb67b34f46] := by decide +kernel
theorem a12 : Q 96 [0x6e61,0x85a049480a776808,0x7529240234c04083,0x302c306db92354de,0xc06906db10a0c80d,0x225b10320808332b,0x442c04020826826,0x826fa0c3cc09cdb4,0x703061067826826,0x826fa0d26da0d2e8,0x20bf35de5d6b3821,0xb379743669bc9bef,0x2f337d36d37de5e6,0x6fa6f26da6f29294,0x19f02618c4849691,0xa31312454cac110,0xa9247031e6542646,0x242d54cac110b1a6,0x204198161836dc9,0x1aa6f6034836d885,0x341d2034836d9819,0x404180d30406980,0x8052492d817f9544,0xa2c3c4c22344a452,0x456d9542e250a0a2,0x91c8c20b742e450a,0x884f2c72a85c4a17,0x520b4c1656a92496,0x79caab71b07e245,0x6bb56a952581caaa,0x712a94b1d8a17628,0x53563bd19d8d0bad,0x42e293de9bc9b6ad,0x524b2c888a1501a5,0x20894942903b040a,0xf591089922412112] := by decide +kernel
theorem a13 : Q 104 [0x2,0x4964112900594112,0x92481cb221138206,0xba09048014320000,0x490000489650640,0x2c204b2821920814,0x416830a928864359,0x1d164402ce056935,0x20ad2c489c32cac8,0xc066d289228137b,0xc62424b40bc63121,0x25a58a2156995002,0xd548851099300963,0x2618c4849299582,0x2152452815a31216,0x910a313241234c05,0xa026b0c3ba82b032,0x1be89ac4b4821a8d,0x365d3530df41b6c4,0x29ba03ec101f61a0,0xd4924b6ca5c334a5,0x496d96496590b90a,0x6cb882dd69437811,0x98290a2edb1b8187,0x3ee461653836f30,0x3c8ec6e07034e541,0x672a0820e069c1b0,0x59c1b34d37d37d36,0xd37d069061059061] := by decide +kernel
theorem a14 : Q 112 [0x20c40a28d970,0x2d3698209bc820db,0x602a826f2082683b,0xc1a2c04100b2a040,0xdf04146204264182,0xe4102802e094cf60,0x8313accf747668ec,0x1073c40df75038ba,0xe8ecd75d750808ae,0x831d56259d82e4b5,0xdb63703ef30bc883,0x819743b1b81a72a0,0xe07120820d38360e,0x71be9be9a69b29a,0xd20c20a2c828826,0xcd1210031d756064,0x437dc082048054,0xb58bd80805912032,0x152a50408021805,0x100b14048900a,0x10100a06ab281190,0x40004a04ccf18909,0x48224a05608859bd,0x8851ad8854a44289,0x6c9804924b6caa26,0x511e2466834a5496,0xd9542e49659542e4,0x29b8acaa16509e0d,0xa175208cc15aa145] := by decide +kernel
theorem a15 : Q 120 [0x248a9a,0xcb71593d9240999f,0x15f58ef158117924,0x8140dca653037836,0xcc9260dc0dc820ce,0x94cd608093accf71,0x9ae30421e6a4e807,0x574de5d74de43bab,0xae8083baba080927,0x64811f92045c21f2,0x492456490592482c,0x1249020e0c800073,0xc922b22915905905,0x9248148ac9229248,0x248a03fe488e70d5,0x24001bfb6c6c3818,0x7030f303d8dc0e06,0x1c8830e441041c0b,0x4f220c3999e69a6f,0x26f26f26f20c20c2,0xc20c20f735d35d2,0x4d65d35d36574d29,0x9a2b2992692e94ca,0x66ba5301bba80d56,0xe92eba2b74667b75,0xd7406e80f541bbcb,0xa89bcc2ca774662b,0x75d74066f3c9b986,0xf740ef1de4d3073,0x82b3ae826bbb2412] := by decide +kernel
theorem a16 : Q 128 [0x12490492528,0x920082d05aa0564,0x4204a6b22104df04,0x14775d00d60161a0,0x62041a31a228d309,0x7a5363427f013586,0x1dd41341da4112c8,0xdc6410d46ec61b10,0xb37a68356b32a69a,0xd306da6ad72cec30,0xd75860a61373425e,0xb1b20992771d1dc1,0xb008cdd753a8e741,0x19c766c5d365066a,0x5d37906daea166c5,0xd0eec768768b333c,0x2435b049f688274,0x1076069d306f03ac,0x824c366183769e31,0x1776903aa48234c,0xd9d093c35d61829,0x90cd34dda78c1a96,0x46cb20894c1b8220,0xdcc1b743ab599575,0xd698775756a6eaf7,0x8d025302248234c0] := by decide +kernel
theorem a17 : Q 136 [0x4943026df8c484,0x96912a3131253530,0x442a5b4ca8528c48,0x5ac824c06db1b81c,0xfb9186a6e0dbcc0,0xf2382bf8dc0e069c,0xa82ce55d04187034,0xe0d82ce0d9a69be9,0xbe9b69be83483082,0xc8309b9b7e01da41,0x1480bbb4043b2411,0xe6e0059f6342bf01,0x35b7e1dd4146ca69,0xb1d833c10df41076,0x916f00a537b045ec,0xde9a0d56cca9a6bc,0xdc1b69aad06605b7,0xe0db73aa6f608850,0x41901a44b629049a,0x982216020bcdc02c,0x82924a18136fc624,0x2496d32b12a31312,0xa929a9822152da65,0x42446242d6412601,0x2482ae96d954ccad,0xbfc48cd06994a506,0x552ea466cb42e650,0xb298d2db2aa2df89,0x4c9ab2a85c4a1752,0xc20b2ad00e05a60,0xe06104d0a7e06407,0x2185295b9d809a08,0x4fdd10104140ec1b] := by decide +kernel
theorem a18 : Q 144 [0x1b68b333c02,0x435b05ff69047418,0xd3352016660d838,0x19306c02cc904986,0xcc30b290405dda02,0x1d4a48234c0d9d0b,0xfc35d6182990cd34,0xdda78c1a8d9564ee,0x320894c1b8220dcc,0x1b743ab599575d69,0x8775756a6e6bb8d0,0x2901c689208e8703,0x6da2cccf0090d6c1,0x6fdb4823a0e061d0,0x1a660d8059983608,0x381d01a660d80599,0x83720930c6e61859,0x4821a0bbb4043a94,0x92411a6005df6742,0xdf0d75860a64334d,0x34dda78c1a8d951b,0x91b2c760cf047436,0x94c1b8220dcc1b74,0x3ab599575d698775,0x756a6e6df8d02901,0x776868764823cdc0] := by decide +kernel
theorem a19 : Q 152 [0xb,0xd6c040647400834,0xd2d2491872067e49,0x2992456490492982,0x454d904041a41d30,0x2e3f0690f03a4101,0xd2092080e80d3306,0xc02ccc1b80807606,0x60599e0db76079c0,0x8320808308209a19,0x7995041860348381,0x90406406900eb202,0x140e04d0cbc04de,0x43ba9a6820e06449,0x646e3244a6f61be9,0xb17b37a6a99534d6,0x99a6ad6498169836,0xdc0838190404104d,0xc7c06034820820c,0x82406904020809e0,0x20b4c02c82818157,0xfc624248d915233f,0xfe24b061e28854b1,0x60026a400803f01,0xcd31190924960431,0xf9638915aed20c3a,0x491341cb258acb1c,0x85c85c335ae58e35,0xa633699a1b5aa145] := by decide +kernel
theorem a20 : Q 160 [0x9209249228,0x2481410282d502ea,0xc8841a7c17269a05,0x5fcd809ac30eea08,0x3a026fa26a0a48dc,0x64114dec110b37a6,0x8050b32a683762b1,0xb0c04d6187434e0a,0xd0137d1350725208,0x6ad01f609b134199,0x534de41b68285995,0x341bb137453c2594,0x801fe0ada0222904,0x69806ec6c30135e7,0xe1dd41076904056c,0x6c30100ff48dde38,0x6c5ecde9a0d402f9,0xa934d69836d35439,0xa5e013704a477475,0x48203bc00660683e,0xdb702a540ef6031,0xa0a04196a066068,0x39180c42c0402940,0xcfa4b99124924520,0x902905a82905a82e,0xe0b95910b934d112] := by decide +kernel
theorem a21 : Q 168 [0x240826da9,0x3a5c0e4c820e068,0x3e0c71e409b81341,0xc88208299041041d,0x8d04660d18934d00,0xdb540cf8c68081a0,0x1b42189341a8d341,0x58609001268cc21,0x68000b4216a00120,0x5a8216a94216a350,0xf41718ac16189205,0x26981b26d1661805,0x95b2d01a60995cea,0xc8c414824341b120,0xd78c4a000000a09b,0x4468144e2831480d,0x78000a0540a24520,0x140a82240a05029,0xa1120537d3614492,0x6ca6f26e618d0252,0x2eed010ec904698,0xcc0b0c1b6e4a6f,0x6088506406912d88,0x19049a9822160201] := by decide +kernel
theorem a22 : Q 176 [0xec3,0x5d6182990cd34136,0x47630e21ce24a6c5,0xd0ead5038e764126,0xc608858ebad30e8e,0xdd3730c3aec0682e,0xc043a0e92480378d,0x3196d0c598601652,0xc8ece83265402cc5,0x962ea074caac8805,0x94b507680d304c10,0x790498681bf51482,0x23aea46b4e14fd,0x527436eec34370d,0x48d764820b03babb,0x3d0eea6801077534,0x493aeb4f68b325c,0x36a3703a034cca8,0x59995da41241241,0x261b68b325c036ad,0x81d01f6654036cca,0xed20920920930d30,0x2d306db9d061bec1,0x1a41901a44b6606,0x412034c101a60201] := by decide +kernel
theorem a23 : Q 184 [0x1ad306c00e9,0x1741d010ec9007f,0x1a636db431664b80,0x43deb6341932a016,0x603a034c13045c10,0x41d01a564402cac1,0xb7904986370cd2f7,0x1a4c308782eece82,0x6ba8209869b0085b,0x694c1041a8a61e,0x70020d3481618000,0x190002400012800,0x2d0010c0640651aa,0xef8082081eea00,0xebb8ca60b0c68149,0x2071f4c1d81a6019,0x8161836dc0ed2089,0x29bd822150381904,0x9a90402b58082d30,0xb20873d861d8205,0x2071f48c38764698] := by decide +kernel
theorem a24 : Q 192 [0xdd,0x14f09480ed010ec9,0x469800002104d3d,0x85ac004100001220,0x1841ee107b8d0898,0x2190105d04d04de4,0x1b4de41b4d04d34d,0x4d6b38243379048,0x6683cbaebbabbabb,0x8bbabae9ba9bc9b8,0x9bc9a6830c2ca70f,0x7dbadbadbcdb8da4,0x3b7521853c87890e,0x7aeb8eb8eb8f38e,0xb0b29d66082e8268,0x26826f20fa6f20fa,0x69a683c9a09ad670,0x4d66f209add75d75,0xd0dba1b775743669,0xa686c18616539baf,0x30337934366f26ea,0x6f21d7f437e86fd0,0xdfbcfa6bf4366b85,0x86cd61473586c361,0xb0dea1b0d86f5859,0x4faf398634094808,0x73f68080dfc90469,0x81b1b0c04d79f877,0x5041da4112372361,0x8197043423e94dec,0x11025e6f4d06a023,0xcca9a6b4c1b69aa1] := by decide +kernel
theorem a25 : Q 200 [0x128130c624249,0x248c0025209209b4,0xca851371890858e8,0x90012000922800,0x4804e25100048540,0x5010448c0a242145,0x4a04c31890940025,0x209209b4ca8428c4,0x844c740145142628,0xa2aaa92488c5098a,0x28aaaa49228b48a0,0x5744265b08f8a48b,0xc20024909804922,0x3012048245a12290,0x240670027a251012,0x4090878416005000,0x9b005a000026c02,0x4d01000248402810,0x7700160000a24,0x108049107400292,0x1304804922301240,0x9029213028140092,0x2401d81752199e89,0x24049120907f8416] := by decide +kernel
theorem a26 : Q 208 [0x9409b7e312124b2,0x9958851898a94945,0x16800522144264c0,0x24925b655332b6ff,0x123341a654a81956,0x950ba542a5b65545,0xbf129936559542ca,0x63c4fa2342ef4184,0x1b55a81d8d103c04,0xd61877504d40ed20,0x892c8dc641123763,0xd8a99bd34d69836,0xd356b35269ad306d,0xa6ad52492c087ff2,0xa9995878919a0d32,0xa5496072a85c4a15,0x2472c72a85c4a174,0xb087dd0ba542a213,0xde9ad336d5aa4925,0xb65513288f123341,0xa52a4b6caa1724b2,0xcaa17214d9710fba,0xc1b42ea41198290a,0x2e0619816bb836dc,0xe9b8d52034836d99,0x4d9100db903191f2,0x6a41190b32a08072,0x2b3b0c35d6182990,0xcd58d904c93b8e90,0x4d010dc136268332,0xae9bc836d750b306,0xdd0eec528130c624,0x24a0012904904da6,0x54289b8c4844c740] := by decide +kernel
theorem a27 : Q 216 [0x502a078cc84,0xb140ac4a9a900216,0x1452603059aee8,0x145600da10c4ec12,0x480430052c90a924,0x604c318909482249,0x23209209b4ca8568,0xc4844c740492652d,0xb622b4217496d914,0x4e4965915ae24bd2,0xad5d5b156e223cb5,0xd88233056ab5d708,0x3f6c0820e051c483,0xb6070389b4147122,0xb5d8385653c082f0,0x28e245623070269e,0xc1c4db4137638e05,0x82d4635b9610bec0,0x883d6064d4ac8194,0x44195a14ad592c8e,0x50105248549409ae,0xe312124b69958851,0x898a94b489518992,0x920930092496d95,0x56e2d77c48ad76ad,0x52a4b6caaa712a94,0xb5285cca14d59542,0xe250ba904660b2b5] := by decide +kernel
theorem a28 : Q 224 [0x24120901908328,0x4e10784090090c,0x8486680a488bc041,0x40a0997e434844f,0x26bb8c485353044,0x2ad02f18c485a05e,0x3189120930100a00,0x10f8020160404805,0x10b240004025026,0x18c4849249180049,0x2464124132995885,0x1898898e80a04d77,0x1890929b18221524,0xb1800904d227db8c,0x4c8681a2cd7700b2,0xb407d826572882d2,0x90100c4ab1e3129,0x25026978cc849149,0x62a6560895491490,0x3a6a422462421568,0x12a332145260124a,0x18144fc624248a52,0x894d48428cc84cc,0xf5a0528c48514980] := by decide +kernel
theorem a29 : Q 232 [0x125,0xc0999e312125208,0xa6a608855a0528c4,0x89049804a18135dc,0x62424b48851898a6,0xa608855a0528c489,0x4980492302618c4,0x8494002492320920,0x9b4ca85137189089,0x8e80925026678c48,0x491494822535310a,0x33310a92d35310a3,0x3310b209301026bb,0x8c48496910a31314,0xd4c110a96d32a14a,0x3121087e41260124,0x92db2a918639f89e,0x556914227496d954,0xae252a96a6d65a17,0x3285840ae6acaa17,0x1285d483082ca852,0x50ac4a4b20a81eb3,0x2fc25842e10404f5,0x9052ad084105b0db,0x206650288d81658,0xc313b021619a0514,0xb08dc04002924d77] := by decide +kernel
theorem a30 : Q 240 [0x12,0x492db4a3341a9525,0xb6451392596456b9,0x6a6e2b4aad944783,0x6add88233052659c,0x33db02082ce24147,0x120ed81c0a389051,0xc483866e8af020bc,0x48cc1c7123311838,0x1c4d3d8389a7b04d,0xd2cba59413e92496,0xda519a0d29525b64,0x51392596456b96a6,0xe2b4aad9447836ad,0xd88233052659c33d,0xb02082ce24147120,0xed81c0b389051c48,0x3866e8af03ae2466,0x2304166b053e241c,0xea69ecdc702c137,0x124e965619283249,0x2596512512492592,0x512512507aaec905,0x9283449c4f68db28,0x95d56924849f0224,0x62525a442e4b2995,0x885d10a96d32a178,0xf05aa910b24d2249,0x91d2db297123341,0xa58ac23fd90b2e19,0xa4b6cbc790a6861d,0x642ca13d0a1702e8,0x7052145ca2c88059,0xd847f94994916526,0x56480ccaa4e97ca4] := by decide +kernel
theorem a31 : Q 248 [0x1d302d2f06db81,0x5030df6080fb920,0x71986374824041a4,0x2c83014c8c48329,0x924f649ec924827b,0xa40cfc904ca4137b,0x253482cd2324a04c,0xcf18909229482205,0x14b093e215646215,0x2532b0442a910a21,0x3260204dbf189092,0xd221462624b091e2,0x8855a6540084bea4,0x42884c9808050009,0x7c0100b020040280,0x10a20b20002000d1,0x66df80594b6d8111,0xfcd32b92d2c412d2,0x654466404031274b,0x8c4a4924b6caa265,0x41e2466834a5496d,0x9542e42a45658e55,0xb90a6e2b2a85942,0x783685d482330521,0x454924b6caa26511,0xe2466834a5496d95,0x42e4a559639542e4,0x29b8acaa16509e0d,0xa175208cc15aa145] := by decide +kernel
theorem a32 : Q 256 [0x9dd8612808121bbc,0x61d81a620140026f,0x1041641059000000,0x10a0004808402800,0x900120024105105,0x8000904487540a49,0xe31212496c420854,0x90411ab12a290d00,0xd70385065202b404,0x3b24821ac3120920,0x381102db431689f8,0x594b23b482099d4,0xd4ac880594999e0e,0x62d280595a0ee4c,0x325026f78c484929,0xb182215280006442,0x8c4cd22146264340] := by decide +kernel
theorem a33 : Q 264 [0xa48,0x4c12000922412052,0x42605009026f0914,0x890481412284c0a0,0x5d4802fa249004be,0x8087d12898c06fc2,0xb30c281680818d9,0x4698100a00100b0,0x492082882c000,0x124204c31890925,0x32b0442a49222779,0x95002137c826910a,0x313234c049625249,0x6c420ad492450410,0x4320a49eb26c234d,0x1b6c01642189db6d,0x8492c0b010c0818,0x940a203a924c3009,0x92402522102402,0x49009244602480a4,0xa8c0410243210250,0x4ea093643502618c,0x48520894cac110a8,0xd800d22146264040] := by decide +kernel
theorem a34 : Q 272 [0x6e,0x70385065202b4043,0xb247038000840581,0x61130000044c0011,0xa0000e08981511,0x8924922816b43b2,0xa854427898446854,0x914b6caa25111e26,0x111a25297211be56,0x12da17128544261e,0x75af4e85c0af42e6,0x582d3040ee80de28,0xa28a1315462aa5b5,0x49142628a1314555,0x5249118a298d5144,0x5e488c50ef8a0d71,0x411e07f5b4598601,0x652c8ec277c08ce4,0xca80598b28688ea6,0xa564402ca405fdb4,0x698265439f20936,0x698c4ea23e703850,0x65202b4f187648e0,0x701863234d832da4,0x11033012071e0698,0x59d861aeb33c14c8,0x66ad209b24ee3a41,0x34043704d89ba655,0xd37906daead63a1d] := by decide +kernel
theorem a35 : Q 280 [0x1b8d8b405d07076,0x141281435,0x281502801a81,0x40a8200502ea1334,0x5ab106fa35448151,0x269a27f9369b02e8,0x21d024376340227f,0xd0d13610d34dc0c3,0x7d00930df4434590,0x490d34d9b4c0820b,0xa1d1b68705b1a0e1,0x32bb02261410415b,0x10700495b1904924,0x90c9249349249240,0xdc834920db6c6e07,0x3ee461653836f30,0x3c8ec6e07034e541,0x672a0820e069c1b0,0x59c1b34d37d37d36,0xd37d069061059061] := by decide +kernel
theorem a36 : Q 288 [0x1b4382d8d056132b,0xa0348985041582d8,0x8985904901ce835d,0xc689b039d85d1302,0x23a29b8134024c74,0x590490036820ace9,0xa0e050059c060615,0x8d06104024c80a82,0x20d3b038d009a6e,0x3709b038434db702,0x69a0b30d14dc09a6,0x830c345904936d81,0xc0e074209391d0e3,0x70381c0939507038,0x1c0938536b6f8134,0x184d1610983486c1,0x750d834d3b60b3a,0xe0b2bb02082b620,0xe0092b6384130b20,0x926d0e0b6341c166,0x4bec0ad8e009284c,0x2c8249b6c6e0703a,0x1059c8ec6e070381,0x672a0820e0702ce0,0xd9a69a682c9bec25,0xb069441061841a69] := by decide +kernel
theorem a37 : Q 296 [0x36,0xda1070381d0824e4,0x76370381c0939584,0xb60820e07024e64b,0x9b8134184d161098,0x34a20830c20d34ec,0x16c6e059532bb020,0x6156c410b6334c2c,0x8249b4382d8d076c,0x85992eb638024ad,0x32b16d26db60b637,0x381c01266576341,0x7038024ccae104c,0x2c8249b6c0e07038,0x66093a5d8d041c0e,0x49cabb81c330702,0x4e14dc09a0b268a3,0x30983486c10750d8,0x34d3b05b1a0e132b,0xb03a6172d884b098,0x5904936db05b3b81,0x581c012665767410,0x56c41c0125664be1,0x30a26164124db607,0x381c33049d2ece9,0xa0e941c093992e0e,0x841c0e049c28cc26,0xee05d0597451984c,0x1a436083a86c1a69] := by decide +kernel
theorem a38 : Q 304 [0x689a020e15787,0x3c820a9cd009b8d,0x35d10d141d8d198a,0x7c381c4345361a29,0x710d147c82492492,0x4920060a5e492486,0xfb2492435d927bec,0x37d9ec86fb3d36de,0x64920b1592400f30,0x51f20b1591590d90,0x582c920067b3d142,0x715829a4cf643603,0x41046041c09a202a,0xe48e046631a202ac,0x408208208a1e4db6,0x7022e441c0e870a,0x1f1b81172a0e441c,0xe045c28381c6fa6,0x8a6e04d055075049,0xca82483b1a01371b,0x4db086e04d00b30,0xd170221a2c8249b6,0xda1c16db09950703,0x81c01246241041c0,0xe0092b2ba6164124] := by decide +kernel
theorem a39 : Q 312 [0xc16c2a70,0x70995d81130a0820,0xac2bf0700495992e,0x26164124db637038,0x1d0824e476370381,0xc09395865ae0e074,0x20db81270b084cdc,0x9a0b268b084c1a5,0x1041861069a76da1,0x896c68392cc97d81,0x43120820ad883902,0x8ad8e189504d81c0,0xcc240456e1d9b023,0x6046781c26c0e070,0x59808a082202088,0x8b209224857e924,0x29f412904582c2b7,0xc862505224925965,0x8e4a5490abd658e2,0x56293ab2a1b58941,0xbcb1cb12b1cee25d,0xc72aaa48548a5965,0x962854aa4e075965,0x8a150ba9745caad7,0x1295cb2c72756776] := by decide +kernel
theorem a40 : Q 320 [0xdb6361c0e,0x7420db91d8dc0e0,0x702ce441041c0e06,0x1c1b34d34d059379,0x8604e0fa8820c308,0x3efa6e34d763ed30,0x2082e8740b1e2db6,0x703a106dc8ec6e0,0x7038167220ba0e07,0x30e0d9a69a69bcc,0x302707d47030c200,0xf07df76d0ec16c68,0x382cec7d81d32a08,0x20ad883802cad88b,0x1f0b16c00790d34d,0x9b4c0820c05d82c7,0x9b6862db1b011603,0xb4045981041808ab,0x220ad883858e9500,0x104d04d54144d141,0x4798139a09a0f22c,0x704df4144d14154d,0x4d05dc4155d15d1,0x4d75d04df4dc4db4,0xdf4df4d199b29bc9,0xb6da6edb68705b61,0x32bb0226141041c0,0xe0092b6226164124] := by decide +kernel
theorem a41 : Q 328 [0x41341341e4d04d0,0x7935901aac1445be,0x9a09a09a08b5cdb,0x4145d74366bae826,0xc2eaa69a1b37d0d9,0xa6e21b37de4d36d3,0x61e4966fbe9b3410,0x76db7d8ed1627fe5,0xb4c15029a237483b,0xc1b6c768b167f2da,0x6082682682682683,0xc9a480c460a22cf0,0x4d04d04d06934905,0x57410d9aeba09a4b,0xa29a686cdf43669a,0xc9a286cdf43669a4,0x9ba86cdf7d342d06,0x402e820e026041e,0x41181c08268808b8,0x187644100938d101,0x1410765620419303,0x8233b81341101a7,0x30e04678024ec0c,0x45041d859049368,0x62db1b011503b604,0x5c0c5915b1d12b00] := by decide +kernel
theorem a42 : Q 336 [0x124a45154b05,0x6e1738cc3fd197cd,0xbcc9f39a2f4f9f78,0xe4c1647046c801c3,0xf4102e0f0623e0b,0xadd86f839305a60b,0x83e6a76c683968a4,0x59107229023b0706,0xbace68b07960b4c,0x16dc40a390230f04,0x18814a640ca56041,0x581068ecd7dbaeb3,0x460e69ccde59ad34,0x92c85ff9648a4502,0xb2cb2cb2045eeb03,0x89508ee1c18cdd62,0xefe1c2fdf85a6925,0x914902b2cb1b9640,0x820838950a6e1e9a,0x6ea7ca2e1b9c2d30,0x54173a5163741de0,0xdb63b16fa2f96d3d,0xb60515b6445cf81c,0x3004760cddc164f8,0xedb608b5c14583cb] := by decide +kernel
theorem a43 : Q 344 [0x5021058635c6d8f6,0x23b8ff6e3b9b0d49,0x20341ce56edb64fb,0xbbce793f1cd30591,0xc14801ca8c0b83c1,0x88f82eb7611e0e4c,0x16982e0f98d10180,0x9cd9ceeb7779cf26,0xd36da5102882082a,0x44a480ab01141581,0x60b9020d1d9afb7,0x5d66bbbcd18b9bcb,0x35a6a24a235280c5,0x90ce0fd11fcebce0,0xf761bfb279a69229,0x246e492382496187,0x7b079d79b67345ee,0x5e69a49229240e49,0x6db056e4326f74f3,0x11f26dc743d73cc3] := by decide +kernel
theorem a44 : Q 352 [0x6db02082,0x2e941c0e19e19be3,0x41045ca8381c0e04,0x5c28381c686f1b1e,0x14dd70268cc119d2,0x6304660b2c8301f4,0x605d06920d80e061,0x80d274d341990682,0x890902083a4009a0,0xe34d801ba4001c69,0xba8829b21ba1a890,0x4da52341346609a9,0x440b25c104152252,0x208bdd604182e40,0x834766e0dd759a32,0x73465e6bf7cd69cc,0x820c924041045ef,0x1034766e0dd759a3,0x1f36b6e6bf7cd69c,0x801341c69b003748,0x38d3464e20a69a,0x31f90d351209b0a4,0x68268cc13568b68b,0x280cdb02e0f0623e,0xbadd84782e0f072,0x60b4f63602a639b3,0x9dd6eef6d9cf26d3] := by decide +kernel
theorem a45 : Q 360 [0x8a,0x483b9138d7db68b1,0xd8abda7341abc819,0x8edb1da2d98e2a77,0xbb4c6af202a483b,0x1a7b6e44e8b1d8a7,0xda60034090114000,0xa1da6da7da1a3a45,0x9a2975cb4924b039,0x64868e9234559649,0x3a0e591bef2b2cb4,0xa68ba5d2ec68301c,0x86506d9004e60b39,0xc1759aeef0467e0f,0x2c179bedb0208381,0xc33049c8e19fe341,0x70381272ae86f03,0x8660e049c29b8e04,0xd1982c9a286c10d8,0x20920ea1b0490690,0x4605d06920d07030,0x8236046781199081,0xd01448290208cdc1] := by decide +kernel
theorem a46 : Q 368 [0x4962a94b6d8ab50e,0x1d5296d96c522b15,0x8ef563866a97565b,0x15ae0762b5d8ec40,0x281493180024387,0x4012032106522050,0x48140a1948aa40a2,0x808202a050151224,0x120b249249209158,0xe619ce06fe1b,0x61160e699692494b,0xb0cf297252a4b2c8,0x9944794a94b96454,0xab5971b08cf2b651,0x1ab437a50769651b,0xbc490d5e65529850,0x14da0170ef60f0db,0xf36ce68bc2bfcd34,0xc52439b39ce6367,0x6d9cc56ed3db0dbf,0x6c34f808bb6808a0,0x8208d9e022e072c8,0x844a896db0381c0e,0x1983b61afe045970,0x38660e198386608b,0xce07039dd7141e05,0xd05d071045071051] := by decide +kernel
theorem a47 : Q 376 [0x258a,0x240b698c12000104,0x4816d31800208902,0xda9316da10251205,0xb4c681640000012c,0x5120516800041120,0x5b4260564016a089,0x2da2db46ee10b51,0x2051503aa6453698,0xd5b9100044008008,0x4904cbf4f97438f,0x4cbf543cf9f52470,0xa40032c513288c,0xa19000082240a00,0x90b4a26d0281922,0x554981502ca640b8,0x9a5258aa52db6289,0x438f54a5b659144a,0xc563bd58e19aa56b,0x4bab2d8a2703914c,0xec72200140a498c0,0x121c7a009019083,0x291028240a050ca4,0x5520514041015028,0xa89000088010010,0x920997e9f2e870e,0x997ea879f3ea48e0,0x14800658a2655d8,0x1432000104485400,0x121694cda0648955,0x260540b29902e269] := by decide +kernel
theorem a48 : Q 384 [0x9252c412,0x59208989159044a4,0x91cee4b221131411,0x644a403a20048000,0x8008037810898158,0x360412491d102b2,0x2066491a81d2820e,0x950288281054c818,0xc501c0a208201a2,0x11a24000800924,0x98d089829c20a649,0x206e492053d91192,0x49940dc0dc0d86e6,0xdc0dc81b9306e06,0xe4c1b81bdaa20074,0x40001200008040dc,0x124c6844c14e1052,0xe800120004803000,0x5a0248008449b5d3,0x43974c47543cf9f4,0xd2f0000004872e89,0x944605005140a00a,0x1065124814014065,0x4a11248140dfc208,0x902a0594c8176215] := by decide +kernel
theorem a49 : Q 392 [0x24924965,0x91eba288f3d12491,0x192cb28928922364,0x941a24929311ca3a,0xf46d49a4d111c200,0x2d0b4219002c801,0x6a008b54a1038b2f,0xd97ecd7c6a78bcbf,0x9b5e360f86882902,0x120344148898ee9,0xcde9d69b5ea96eb5,0x9d31de492986c924,0x920b24920b0d0080,0x3b0fb0eb08b03c70,0xcb775960b81e0d34,0xc3bfd077836d8ed1,0x63a7e5b4e2cf7fdb,0x69060476f36c0c99,0x204760e0c11d7baf,0xe70473e0bf7c1698,0x209a09a09a0f2683,0xc9a480d060c23a70,0x4d04d04d06934906,0x97411cf9aef2e826,0x92e8a69bc9bef269,0xb69a2f26337d0d9a,0x6ea1b37df4000001,0x2951205000010448,0x14909804804a6422,0x40a484c0272a8802,0x928d448a4909e555] := by decide +kernel
theorem a50 : Q 400 [0x24,0x9153649249059248,0x2cd20b00200ec3ec,0x3ac22c101c32ddd6,0x5c9252e07924922b,0x49159068031dc39,0xbc36c31dc22c52c1,0x9ed6700064381c00,0x80048400250ffd00,0x926d74d311d26d7e,0xed76b4c3925307ff,0x20b2493d92416482,0x8d22b20900efc0ec,0x60c0fdc36c22c3c3,0xc18ecb1b60010b03,0x965b6c0a6c1e983d,0x34dd4c1fd836b058,0x7249204f7f8ac8ac,0x9048ac570fbe48a8,0x8332c7765cdec8f5,0xf563bb341705fb59,0xc00480127bf82402,0x42486241291085a8,0x2c8a6d1e9a23cfc5,0x3730f94fa2c3492d,0x87df923922915b65,0x9652e42e42e07023,0xe7865cf0d6bc66eb,0x80fccbe105bc23df] := by decide +kernel
theorem a51 : Q 408 [0x92496d94b86694a9,0x2db2c92cb217214d,0x9711efad286c2781,0x56b89252492db4a,0x94a92db2ca54aa2b,0x2c725aca6cb88f3d,0x6952b81c08ce520f,0xe974b24924915948,0xc339ec9248aca449,0x24162b05127be98e,0x4f7d49c145a08241,0x198a28a28a2ab492,0xc907c5318a28aad2,0x48a28aa8a48be98c,0x82e40f16d19c01d1,0x40048201a809,0x9805001086724820,0x28200606a4026fa6,0xc474dfedf3f6b618,0xc300085b61b640a6,0xc1b8b83d336a60fe,0xc1b582c300004824,0xb52c50168048240,0x410b41209b506051,0x6a00376a9512911e,0xda93468cd0f4556e] := by decide +kernel
theorem a52 : Q 416 [0xc902b2c86,0x1a5cfb07993f9b60,0x90df55bf22e49249,0x37206c10c192490,0x86f21a0c92481b12,0x7a1b9206cd0dc0d9,0xb6fa6e3c98e48a9b,0x2492416492416416,0x64100ec3ec3ac1,0xbc22c3c3dd6580e,0x880480480082c100,0xd404cc0280105ac7,0x6446802d00040120,0x824da623a4da4d,0xaa1daee6986160b0,0x20204020b29020ac,0x6a6cde9bb533484e,0x6fecd7cf9ac30000,0x40909d12150000,0x2842d4485400d808,0x2240a2d01b41b099,0x2a35120515123d0,0xd10090d10010402,0xd013300a00424904] := by decide +kernel
theorem a53 : Q 424 [0x200209,0x9c69b1e888e9c6,0xa87ae69bdf002448,0x41649120020130f,0xd327d113d38bd70f,0x6ad78c0124812402,0x61fa95ba21fa64fa,0xe1ed5af1a4925b65,0x54b891988d12a549,0x6d96250a96590b89,0x429b8ac8597121b4,0x2e041656b8925258,0xa4b6d2a25111d25b,0x659144a95658e19a,0x5ae2ee2b2c72289c,0xe456ba5c8800120,0x9111d00480c848,0x87e910282400ca45,0x14904840940540a,0x14a270480489000c,0x91310a910ff2ca21,0x52c124a002205248,0x1182981c8e39e64f,0xe75ec99bc3de3c8b] := by decide +kernel
theorem a54 : Q 432 [0x92486b92481b0,0x4306492492934190,0x372482481b81b0dc,0xf4370d0dc0d9befb,0x2492435c90360860,0xc92492119cd0640d,0xc9209206e06c370d,0xdc0dc0d86cdd794,0x90c484a089280459,0xc4c42a484024492,0x4b6caa97123311a2,0x54a92db2c4a152cb,0x2171285371590b2e,0x243685c08cc1656b,0x89252492db4a8952,0xa4b6cb2289944696,0x592d65371594aad9,0x70208ce522fe9722,0x28a28a28aaaa4b24,0x5f14c628a2aaa922,0x8a2aa2922fa93149,0x14c768ce49249240,0xd8218324924949a0,0xc81b924127a1bb1c,0x34370373d0dc3437,0x366fbec00902402,0x44804804c3f4c9f4,0x4574e2f5c3dab5e3] := by decide +kernel
theorem a55 : Q 440 [0x6a75104d0,0x4104d64140d74d06,0xa069a69bc8351a69,0xa69bc8069be820f2,0x82083594e826826,0x826c069263c06904,0xd67040820e80c046,0x643417414c9ce83,0x4070924121aeba6,0x83498e8b20124041,0x9810693810790410,0x741013790413497e,0x826c301141c0880,0xc901024900924924,0x92481b043d3d9096,0xf249150740dc0dc0,0xd86e021b81b90372,0x3a1b9290dc043703,0x60d3482082e82992,0x895e6929c124f9b0,0x476021b8e925c106,0x931d16021b74d341,0xacc9209240d81240,0xe9a0bbca29a3891f,0x1d0508e849951d8e,0x9ae921c112435d4a,0x8eba1b04a67b041,0x7414c9447f048ee4,0x6f09d8086cd75d06,0x2e9a4c904920124] := by decide +kernel
theorem a56 : Q 448 [0x52,0xf35d35d35d36d751,0x35974d0194cd21ba,0x53299aea25325d29,0x80dd7486eea4375d,0x95d2486eba037752,0x1baea2e82c86eba0,0x3775d5d0180ca9e6,0x8254729f94dc14bc,0x9408269b09ae4cf1,0x98eac0496e49f24,0x78847715d2938251,0xf34a2ee943dd2838,0x24ff06929d27bc90,0x4920124041041a4a,0x3413413410693011,0x4106090492092402,0x48082083494e8268,0x30df4106db01141d,0x4c20301a4406402,0x48082083594e8268,0x30df410693011415,0x1a4486880c90490,0x118190d3413794ea,0x38137d5a3aea1243,0x4d4249e9a6a50434,0xdf41066049de0d25,0x24e726f8209bc82,0x9bc828d2602a935,0xc104df5405593010,0x184379a490102492,0x4924920b74a64a7d,0x929f5e701a653099,0xf2492906994c8ac8,0x8df2520ca402467] := by decide +kernel
theorem a57 : Q 456 [0x34d04de4d0e92096,0x9c137d0e92082eba,0x21a69b0d10d34d34,0xd379041561a0d364,0x41041aca04b3e59,0x7041379041379041,0x34980c055c102083,0xa030118192604b1e,0x8d970209a09bcc04,0xde4100b258704df6,0x208059d322af820,0x8b5e020805906520,0xa04100bcc095fc1c,0x68af02083b038134,0xaef0104134140e2e,0xc05d408239f80820,0xe071041471a0bbcb,0xa0a64e2b7ba0c11d,0xc0125d74d7490f1d,0x80c86bae9aeba2c8,0x4901299ec106275,0x99ee8ec12b3c455f,0x75038bae8a6bae82,0x9d808a0c75589676,0xb922ab826826826,0x820d2602a8208208,0x3495040558249049,0x2012404174134360,0x9a1b04d440623051,0x29b826826826824e,0xf3650517410d9aeb,0xa09a8ba49a686cde,0x43669b09b686cde4,0x3669b29ba86cde79] := by decide +kernel
theorem a58 : Q 464 [0x86a81488d4920b0e,0xf4ddf3af22dd24be,0x98fe7d7c19d6e7ba,0x6825c700d4e82ebb,0xdf41981297640607,0x591b02e823335d04,0x82ea24d02ed8baeb,0xa6ee66db25303992,0xfb029b07a60d4dda,0x87837305a60a6e60,0xa407020778375a2c,0x91fcb69b6e20592e,0x832052020a30140,0xe060b9234766e0dd,0x759a5bf3490e6bf7,0xcd69820ba09bc826,0xf209bc80c465b704,0xd04d04d04b1e6a6c,0x145d04afe6bae826,0xc2eb33cd379379e4,0xd361379e4de7934d,0xe4d879379e4b5e6b,0xa6ba49acba6ba6ca,0xe9a03299a2b29926,0x92e94ca66ba5301b,0xba80d56e92eba2b7,0x4667b75d7406e80f,0x541bbc9bcf2ca774,0x662b75d7406e80c0,0x69b34b6e5af2d396,0x1dd8e095bcace0ba,0xba09ae8b7d0e9d2] := by decide +kernel
theorem a59 : Q 472 [0x164,0x81c11281452582b4,0x682a5877b078bbf9,0xfce092df3f7f34d2,0x4bee082082b6481,0x476e8140e041347,0x66e0dd759a57734b,0xde6bf7cd69edb020,0x979c1c0e1983b177,0xf1a08381c883866e,0x8b81c33076c46668,0xebed11e0466686c1,0x8467810466332eb8,0x2330466b6d902b03,0x992fb6c0a6c1e983,0x5376a1e0a6c1b982,0xd35a240840c1de0d,0xd68b2b7b6f96d352,0xd11b94807719f1d,0xb6d164afe5b4e235,0x92e6831025cf40a3,0x24355896360b92b5,0xd1d8edf6eb6dd45b,0xa4a77796eb4c1502,0x932d20647bfdcb8e,0xc8f6a7927d96ee87] := by decide +kernel
theorem a60 : Q 480 [0x545268b283bc,0x1c21c768b273f2da,0x60c40a20c3458345,0x81051881c0c17246,0x8ecd64f8edb66a2c,0xd26f9bcb35a68c1f,0x802a286a4a30fe32,0xedb64fa2c9af3e70,0x77edb6c0e061c0c2,0x607c0e5b605360ce,0xfc19dfa6ea60fec1,0x2c78373060700404,0x509900940283d173,0x80876a32e9b6993e,0x916587267ae5c041,0x90280c8810523476,0x6bedd759aeef3497,0xe6ccfcd69e04026b,0x73cd34134d040468,0x26cb1cd07006ba68,0x35906926ec09a69a,0x68241351269b0ec6,0x9a697fcd34de76db,0x2c097df6c083b67b,0xfec0a6c1e9825e77,0x536095fc183782d3] := by decide +kernel
theorem a61 : Q 488 [0x34d0,0x6437d10d1421ad90,0xd14274763bc1ba62,0x775b6ea2dd287bad,0x3c2411430f8ef06d,0x36d8ed16507e5ec2,0x380808a10836181,0x1d82c9f05a63b6d8,0x28b049fe0f2c1041,0x30be07640820820e,0xc0830835366c83d3,0x6c4737f66a6cdb99,0xad334c2e0c041064,0x476db7da2cb4e3b,0xe5b4c15149a25077,0x838438ed1659fe5b,0x4c1881441868b068,0x81051881c0c17246,0x8ecd64f8edb66a2c,0xd2cb9bcb35a7b098,0x600c06900b260f80,0xe18605360f4c1e9a,0x6ea60fec12778373] := by decide +kernel
theorem a62 : Q 496 [0x54534520ef06d,0xb1da2caafcb69a81,0x4d118ff483bc1b6c,0x768b2a3b85da7102,0x8830d160510b0190,0x156258182e48d663,0x9aee71db6cd459a5,0x3f35c2e6b4c130b9,0x81f6d91b9381d37d,0x3623a6ff65b7b9b4,0xc140c1e8608dc826,0xfa6c474dfeca6f73,0x61e81490c6ea0ef0,0x68b6d8eca4efdf69,0xeda0501552d3682a,0x408ec1c1828b75b6,0x947c17ef82d331f,0xc90431bc30fc1de0,0xcc5edb1da2ca2ed3] := by decide +kernel
theorem a63 : Q 504 [0x9067,0x5b9ee9a09adcd357,0xc00d4e82ec27ddd0,0x661d75894bb036ee,0x75d703ac8d817411,0x99ae8241751268e7,0x6c4d75d1dba6ee41,0x4d04d04d04df41e,0x4db4062305135382,0x68268268349b682a,0xba09a3cd75d04d65,0xd0d9a6f26fbc9a6b,0x26fbc9bef269b69b,0xf26fbe9a6a706c8,0x99be02e9a69f043,0xb2410020836dce83,0xdf4404506034898,0xd04c9e2406910116,0x20832020820d651,0xa5c134134186fa08,0x349808a69b01a440,0x55c20301a4406023,0x324c09a3c106938,0x10703a0808209a68,0x70602282083010d8,0x901a400759011240,0x413417414c9467f3,0x4cee099bc13608ec,0x436e9bcbb1d3338,0x20d263a2bb010dba,0x6bae9a0de63a2c90,0x49206c0920209a09,0xa09a09a0f2692035,0xd828997ccae09a09,0xa0993cd069349055,0x7410d9bcbae991c1,0x37974534d0d9be86,0xcd3593450d9be86d,0xe669a49ba86cdf7d] := by decide +kernel
theorem a64 : Q 512 [0x1,0xd502911a925877a,0x6ef9d7916e999f4c,0xff3ebe419d6e7ba6,0x826df801a9d05d77,0xbbba0cc3a4894bb1,0xd760303ac8d81741,0x199ae82417512681,0x76c4d75d74ddca49,0x28ac8a4e3f40acb,0x23764564082083b4,0x2e3859aedcfa9f3f,0xb86e70d4dc15260a,0x4d11ba40736739ad,0xce68b32fb2dde6e6,0xd788171f8281461a,0x6c780828df7458d9,0xf0156258182e4993,0x4e669abce6fb3516,0x6995cd65b9af37d8,0xd808a133a4ca8826,0x14204e60bdbc1b37,0x9aeb05160993c179,0xbc922a6c86c79249,0x2482cd20b00201cc,0x3ec3ac22c1afc32d,0xdd833c3545e80a44,0x6a4924ce39e7de75,0xe45ba647d33fcf37] := by decide +kernel
theorem a65 : Q 520 [0x4c,0xb6d0604e3fb6066d,0x1558163b82e6f04e,0xeeb1dc134782f1f,0x5a60e409c7c1070,0x2a03902882103813,0x4766bdddd759a717,0x35e3e6bffcd69c92,0x492492980820761e,0xee1d60d0e267e1ff,0xe6d49c0269c3c104,0xd3839a68009a0e34,0x34d371a3374d345,0xa8d449a09b09a69b,0xfc104d346669a0a9,0x3a23729201dc67,0xc76db4599ff96d33,0x7bc46b25cd041881,0x377a051868b01361,0xaac4b1b05c95ae8e,0xc76fb75b6ea2dd33,0xbbbcb75a60a8149a,0x2341901cd9ce6df3,0x9a2ccdecb779bc92,0x2a6c924920b24905,0x9a41600401d87d87,0x58458373865bbacb] := by decide +kernel
theorem a66 : Q 528 [0x7a0008d39f,0xa24e6e230a839780,0x393a0890a801b0,0x284e86d13a814015,0xd0d84c920541b751,0x20515d247a000000,0xb42990a80000b264,0x2a001a834da006f5,0x104c8f502991e83,0x4d20839637271b63,0xd88ee3fddcdc6d30,0x541a688dd231ddcd,0xedb63ba2cd4f9369,0x828d801d11ab4920,0x39b39ce6db459a7f,0x26d3d8dc0ecb605c,0x60c45c1719b5307f,0x60b8c16982a05344,0x6c83bc1b6c768b34,0xbf2da7b6cb6c0edb,0x6c0a6c18938270f7,0x5360c1bc187b82d3] := by decide +kernel
theorem a67 : Q 536 [0x9d41,0x1dfd644248212029,0x66448823a7a0228a,0x8426007b21b24924,0x8ac924561b253002,0x31dc39bc3ac22c1,0xd7c48ddd6b3a411a,0x8a3b7840a00db523,0x41a4ac682ce40a75,0x369be9bb5377f6e9,0xcfddb9bac390eef0,0xedf2492491581482,0xcd2000e619ce1d61,0x160e5e196e12f65c,0x80c920a249249101,0xd87b78c187584583,0x939acb92454d9249,0x2416493482c00803,0xb1830eb0767074f1,0x31775972494c3649,0x2490592490586804,0x1d87d87584583a3,0x865bbacb0003afba,0x11d5e000080006bf,0x219c001d3c3a13,0x3003a384ea102aec] := by decide +kernel
theorem a68 : Q 544 [0xc9a000240341e,0xa511aa0363a39a91,0xfa45ac9a39bb0674,0xdb52255d415a9288,0x2912a10cb2202263,0xaa2a11d9c44006e4,0x92490264bc564920,0x924824a60306658e,0xecb9bd975db08f65,0xe3e13f6b380902c9,0x707240200da08490,0x26a6cd893bb5334f,0x1e6c1bcd87b9ac30,0xa05b611e813,0xc7a02d00321902a0,0x80240140b698d040,0x5529a80b6a4d2a69,0x6fc0a2a24d92454d,0x924924564922b0d9,0x29801018ee1f61d6,0x1160f0e326eb59e0,0xf0ee85ac000100,0x1afe0100742262,0x100a9d8051249158,0x6c924920b249059a,0x416004087f877387,0x584583bf891bbacb] := by decide +kernel
theorem a69 : Q 552 [0xc800652a0c8,0x242a0a819202b2,0x1340a14ca739647e,0x3345cbab19b2e53d,0xb800520019628995,0x76050cb27b700008,0x2242a0064242d299,0xb40c912aa4c0a814,0xc8a7134a4b154a5b,0x6c55a8f5f29e7d52,0x96d96c5238c5dd62,0xb1071f5e6b1c3354,0xbab2d8ad703b1046,0x7892f63b1048240a,0x524c600091ebd00,0x4824321948865220,0x524b609028143291,0x54814501040540a0,0x28a8904927a72496,0x594653cfa24924b2,0xca279724b663d494,0x4944949cbca3698c,0xc68a0ed925324924,0x82080eee198e2,0x55e1161c2e198e19,0x69b736c08276f71b,0x63ea7fbb9b8d86db,0x922a6c924920b248,0x2c8248280403987d,0x8758458398c9bacb] := by decide +kernel
theorem a70 : Q 560 [0x28,0x1400166e7a642a19,0x64fae05000413215,0x6613e35028645318,0x654a290105a8f502,0x9914b25b5a8a5d89,0x6ceb73dd04fce69f,0x3e1bb3a0bb177754,0xc5d81b75d8967762,0x6e35d75379d75d4d,0xba681201400c9f9c,0x5a0320328283d,0x20b00d441406549,0x4a280546b78150,0x1f7c0003219d4fa,0xe8d3e7a005a05a19,0xca3e38f450492b1,0x9101b58ba806f56,0xda45d35780deb635,0xa800001100049000,0x20124138d363d1eb,0xd38d7ef5cd36fe49,0x2401c7f20b058286,0x649201208312cc72,0x4f4e4cd3c945b2e1,0x70abb59c320071f8,0x900ce6432a50024,0x802105a571ca79f7,0x1b67e5fdc37395b7,0xf0071f8022b24880,0x10a8247347bf479,0x74c9f48bd12f516f] := by decide +kernel
theorem a71 : Q 568 [0x2b2431,0xa938db1e7e771fee,0xe6e36dfc915967c8,0x2c824924001b5c33,0x1c1f7c4d3c22c385,0xc331c2ced6792456,0x490271fc94c562a1,0x9924814820cc9cd9,0x3ebb2fbb516ce4c2,0xbf0170659e0240b8,0xfc02c8209bb24024,0x8135c669f3dc6d9f,0x37f66dccd719adbf,0x967a924421a8d9e7,0x33fb9f1d93e8bc99,0xce2de06342db0581,0x718377f05c66d4c1,0xfd82e305b7e000c9,0xa000240341ea5143,0x7d501b1d1cd48fd2,0x2d64d1cdd833a3f7,0xc0032e85ac00fde0,0x1009000305ac420,0xdacebcdc2b60a44] := by decide +kernel
theorem a72 : Q 576 [0x800,0x65d0b58000200006,0x64020182d62100ab,0x3afaf0ad80510002,0x81400166e7a642a1,0x90280020990ab356,0x7168143228654a29,0xa8a020b50aa0532,0x29656a297625b3ad,0xcf741403c3767417,0x62eeea98bb036ebb,0x3d4ee2ec06259dd8,0x9b8d75dd73aeba8b,0xa6c8050032807000,0xc8107a041601a88,0x280ca920094500a8,0xdbf02a0001100200,0x40248271a6c7a3f,0xfa71afdeb9a6df80,0x520019628994460,0x50c8000411205000,0x485a51368140c912,0xaa4c0a814c817134,0xa4b154a5b6c5128f,0xfea94b6cb2289c44,0x6b158821bf563866,0xa95ad2eacb6289c0,0xe4416437b1c88005,0x2926300048ffe80,0x2406420ca0292130,0x48140a1948aa40a2,0x808202a050145448] := by decide +kernel
theorem a73 : Q 584 [0x44b675b9ee8281,0x7376741762eea62e,0xc053b8c06259dd89,0xb9d775cebaee2e9b,0xa006502e000190,0x20f4416000332401,0x28a015171e054028,0x200e35201c6d8f71,0xb11ff77371b0e48a,0xc75e492482c92414,0x480037b866389a78,0x6d845870b866385d,0xdacf22b249204c97,0x9159240a4a645433,0x24106658eecbed96,0xdea8b672616f6b3c,0x75cd0123592e0820,0xa4016402802c9a02,0x48d75c6e36cfbac4,0x777f6edcdd71bac3,0x8eba92446a021bbc,0xe680f64fb6d17933,0x9f8c148635271b63,0xd00ee3fddcdc6dbf] := by decide +kernel
theorem a74 : Q 592 [0x28a28a2,0x8aad283f26d41b8a,0x82f14517da71a451,0x55152648b6a09f5b,0x4dfe5d7410c6a403,0x8db1ee3623feee6e,0x361c9249204c9792,0x4902929904904199,0x63bb2fb65b7aa2d9,0xc985fdace0246b25,0xc105200b21036d01,0x246bae371b67dd81,0xbbbfb76e6eb8dd61,0xa92446a00b9e7340,0xfb27db68bc99cfc6,0xa43265fbe5d02ec,0xbf797dad97ed7780,0x65d0b5800020000,0x664020182d624201,0x5675f5e15b00a200,0xa000b373d32150,0xc800041321566ace,0xa1914214854501,0x5a8f50229656a29] := by decide +kernel
theorem a75 : Q 600 [0x49,0x241653245653ea1b,0xc028679ec9eca64a,0x62b29120b0582c8a,0xc17d498905146b3d,0x169a0934bfe00c00,0x40080b724a1eea2,0x4e908ea1eea0de0c,0x3dd57fe020838104,0x1901041808209c7c,0xd63b9af7775d66bc,0x7cd86f9a18f350be,0x8189246a48183613,0x391cfffcf77cebc,0xf1f3787830f90ae9,0x2496050bf9558e15,0xa48574922683964b,0x1596390b90b866b2,0xd71427e36a4e3334,0x36b5c4920000204e,0x1e80b400c8b42085,0xa2d168145a800dda,0xa5350f6d41fa34e0,0xe3db55a6a492c560,0x4e1fb14908e9244d,0x72cb158ac4da563,0x92d71c33596b8a0d,0xf1a333750dec7000,0x120016a484740120,0x91a842d409009250,0x605a9014952a4052,0x505e8d2ef814544e] := by decide +kernel
theorem a76 : Q 608 [0x8205141605000858,0x1c8106b8cd6cfbb5,0x337f66b8cdb99ac3,0x581401a8c1ee3b57,0xb11dc7fbb9b8da5f,0xd93d92482456440,0xdf41cc4adc21fc5f,0x9c22c3c3dd8c381b,0x64658619605c60d,0x9dc1b3f9b64f07f6,0xb8c1a0f83010814,0x4104482030110154,0x26b1dcd7dbaeb36,0x11e6e4cd0cb9a877,0x40e04d43bc343ba8,0x269a08381112591b,0x8c112d0d06c581ab,0x5c69ad306da6ad40,0x1680102dcf4c8,0x545a05a00413215b,0x6e3e0564016a0037,0x68b4216854546a64,0x7b6a1bd5a6c28158,0x135b9e68269a0838,0x134136eee68291b9,0x1b8ba6a58d34dc69,0xa6a19f1a69a3334d] := by decide +kernel
theorem a77 : Q 616 [0x2492581caa66,0x5457e24662344a45,0x3a4b039554e250a9,0x659542e250a6acaa,0x17128535537936d3,0x75caab249203a227,0xe4920d2482480c04,0x1b5376cefd3753b6,0x876a25f9b9c920b2,0x4889f024162b0416,0x416403d91440923b,0x25b64bec945a23d1,0xf2eac000002866d,0x44ba05138a0c5211,0x1e00028a50289148,0x502a089028140a,0x6844814df4de4d94,0xde45145145155a49,0x41b22a21c5145569,0x269145545245f452,0x45b79052031a938d,0xb1ec4771feee6e36,0x181805b0c8171831,0x1705c66d4c1fd82e,0x305860207204000d,0xa1206b8cd6cfbb53,0x37f66c45cd719ac3] := by decide +kernel
theorem a78 : Q 624 [0x6e1,0x8252028bfda3b034,0xc2d8d84d0eea083b,0x4112372361804352,0xc22f70356b8d35a6,0x164dd0c92454192,0x92493482c00803b,0xfb0eb08b08b70cb,0x735960000016e52a,0xc40000090b6aa40a,0x2205a9224295202,0xa365405c4fb8271c,0x45dc6c4771fedc6c,0x34924164684480c9,0x7c9bcc47c9bd4336,0xe793798724924565,0x20e8c97924834920,0x92030106d4ddbd34,0xdd4eda1da8afe6e6,0x8192e040113003,0x4482400a61fa6da7,0xda45a4539bab41af] := by decide +kernel
theorem a79 : Q 632 [0x111ef249,0x253249051209018d,0xc1cc339c22c237c3,0x6c1cc38ecb0023bc,0x239c0100a20a4026,0x41120046fc02848,0xc78294a18be4401a,0xe04d0021ad46a35,0xd71b8db1eea35dd8,0x1bbbfb75c6eb0c00,0x3546a35d00000,0x28410fe85228048a,0x83028d5044843309,0x102a74c4e0515dc4,0x28d341c6e4e36c7,0xb8d88ffbb9b8d861,0x245044a46e410b4d,0x192592d9c79b1f9c,0x7988f37ffdeb9e61,0xa406467a4e36c7b1,0x1dc7fbb9b8d868cf,0x86c124061f39b39d,0x18e8bf6da2ce7187] := by decide +kernel
theorem a80 : Q 640 [0x40,0x1d100d4002012082,0x94e844c1ec904,0x16c02d8640b8c18,0x8b82d9f36a60fec1,0x7182c3016c90c105,0x9605360c49c147fb,0xb53060de0c3dc161,0x829039271b63d88f,0x53fddcdc6c3c823d,0xd38db1ffb623b8e0,0xdee36181b2400432,0xcb02e30624e0fedd,0x6238306f05c60b0e,0x4467c9249ec92412,0xb20063f0730ee70,0x8ef0db08b0730e7b,0x2d19e6847ba71b63,0xd1cec4771fedc6c3] := by decide +kernel
theorem a81 : Q 648 [0xa400285,0x866890a864000128,0x2242a00142d4a240,0xa0021320541b040a,0x28388a40003a2000,0x200040201a8040,0x4cc0280080998059,0x208000c8002c3344,0x8543200009411215,0xa1665120515cf,0x84c81506c1028a,0x922992492409192,0x7b24544924d05281,0x2ad663db2af663b5,0x3ed487dacc785d0e,0xb2211a0a04641048,0x165f82f9706a6cbf,0x7978290706d60b5d,0xd046a28205006da9,0x6072053ae371b67d,0xda9bbfb75c6edcdd,0x61edb520e043781c,0x723920f9dc0e941c,0xa39107034e07520,0xa3b57702e823376d,0x436082cd20e20c2,0x14b290f0005920,0xe80d40b42a83282a,0xc96c00155a941500,0x1080a95040a28248] := by decide +kernel
theorem a82 : Q 656 [0x92496d9552e24,0x662344a9525b6589,0x42a59642e250a6cb,0x8a51d642cba50de0,0x41656b892524906d,0x2b81d2a254a94a95,0xc0e5a544a5506f2c,0xb22b536549fa4bd0,0x6f06d4b8dd29a339,0x523fa5d280002432,0x502db08f40a4fd0,0x1680486432054100,0x48240a05b4c68201,0xb529a31f48816d49,0xa54d2df8145569a4,0x92492cb293745149,0x7a24922325965125,0x1259250689289293,0x9524f6a4d26888e1,0x1451451455552594,0x8f8a631451555491,0x4515514917d31a4e,0x514c768cc4803a20,0x1000248000201688,0x2890488d08982942,0xa43b2486c924924,0x92440100763061d6,0x122e2b9e262eeb2c,0x4803a20100024800,0x2007671050122f2,0x46844c14a10521d] := by decide +kernel
theorem a83 : Q 664 [0x249,0x229259f619e45128,0x88f248a4b2c8a272,0x486789472273b914,0x95f44ab910532cd8,0xc00090004b144814,0x9318240002089028,0x21490493813814,0x48a649248ac0992f,0x1592482492092980,0xc19963bb2e6f65d7,0x6c23d978f881dace,0x648164b82324004,0x1b40481409a9b36,0x24eed4cd49f9b06f,0x3661e6b0e492419e,0xff299248248ac948,0x80a53e006d63bdae,0x6fd5d76a4deda0b8,0x7fdace000190b3df,0xc320059000942d41,0x221032a6e5e9e353,0x9525f30f94fcac39,0x817bf8208320d202,0x822f780822a468e,0xcdc1baeb3524e6a5,0x5cd7ef9ad3492d92,0x9f9548e48a456d96,0x594b90b90b811702,0x2f78587f0e0c66eb,0x80fccbe10fbc2947] := by decide +kernel
theorem a84 : Q 672 [0x90,0x4b144814931824,0x2089028002149,0x48c0944814931e0,0x5122986882902012,0x344148898ee9cde,0x9d69b5ea96eb59d3,0x1dc00090004b1448,0x1493182400020890,0x28002149048c0944,0x814931e051229492,0x41b4ae074a8952a5,0x2a57039695129541,0xbcb2c8ad4d3c7a0d,0xe0da9512ae374a68,0xce54bbe974a28a28,0xa28aaaa4b297714c,0x628a2aaa9228a2aa,0x2922fa9316514c76,0x8cc1a20a40804068,0x898ee9cde9d692ce,0xa82eeb59d31de492,0x986c924920b24340,0x200ec60c3ac257c2,0x5bc4c5dd65a4a44a,0xba82b524a2094895,0x8675644248be089,0x8ea8a8476711001b] := by decide +kernel
theorem a85 : Q 680 [0x4929af0,0x4934e890282406,0x42048028142499f0,0x28a0208902a04524,0xa24532494c926513,0x2f2a63e49249b198,0xcc7d9253b194cc64,0x98ec663203a86f68,0x2c1641649244cb89,0x582c160b1582a46,0xb20b05920aa0b24,0x8a48051541451451,0x4557d4c79228a28a,0x2aa2a22a0c515515,0x11550dda6331a21b,0x492a52d925fd25b6,0x59144e2234b2ca95,0xad2eacb62adc0823,0x3c400292530e0009,0x25fd024120321225,0x149098002548149,0x10405408a490a20,0x1129373c003244e5,0x9442c114c82d44f4,0x31286c33982082a9,0x6c31283a9d404d95] := by decide +kernel
theorem a86 : Q 688 [0x64000059,0x39e800032012b054,0x5003210415468545,0x5938e1524c699102,0x48249c7036482660,0x5689208004002912,0x538449329288253,0x8f490396c422524d,0xfe59044c92088089,0xa498c00129c7,0xa240a09000082240,0xa484c0140a12a40a,0x28182240a81028b9,0xb9e290002400124d,0xfa00902d08904800,0x2405140c10150229,0xa712124920926dd2,0x5b649269d25b64b2,0x3144221924000292,0x630004936e802406,0x4204a02921300502,0x84a9028a02080a81,0x28a8909252a5b6c,0x512934e92db24b10,0x7119acb15ae2eacb,0x62adc08233c76391] := by decide +kernel
theorem a87 : Q 696 [0x45,0x4803244849454a5b,0x2d92c82264820112,0x49529e7813a5b64f,0x7a49df5939fb24df,0xe44a69c46963bdd9,0x52aebf5340bacb2b,0x7020b34e4bfe0927,0x9e454a0112b24112,0xc9121499608089,0x492534c09e4924a4,0x482c92494cc933f2,0xb059a982c926520,0x2cd3a994c490493b,0xe920ad894c648221,0xb64b2215a2240120,0x249df40024500,0x9152602405140410,0x1432104eba029293,0x4e81454488021004,0xeb80040281059249,0x22601408a44a,0x6596c9cfcb2d0c93,0x4f54532c94c92676] := by decide +kernel
theorem a88 : Q 704 [0x2449b9e90493ee82,0x41427c26624b4300,0x402a8652a4910001,0x493180024dcf4050,0x4800041014909802,0x8142548145010405,0x408145448492a52d,0x927bd25b659144e2,0x234815952b5a5d59,0x6c55b8104678ec72,0x200240a0009373d1,0x2050482400104481,0x490982412051412a,0x5148145010448150,0x2051512294924dcf,0x4125920894a65904,0x96d9051774044824,0xdcf91200249044a0,0x4c14803244802a52,0x25a0880892240000,0x493ce8024064204a,0x29213048140a194,0x8aa40a4808202a04,0xa2a240a28a28a2f,0xb4c09d1145145155,0xa512535e28aa9289,0x2afb698cc68a61fd] := by decide +kernel
theorem a89 : Q 712 [0x1000143f,0x92241008e6a1ae,0x942e993ea54fb56a,0x2de924904940e92d,0xb259109ece926dd2,0x5b64112a64120224,0x14480448493ff964,0x1128120019224015,0x490440449129252a,0x5b6c512940e92db2,0x4f67c44694a0d233,0x5962b5c5d596c56b,0x81059a7639109241,0x24003244802a49f,0xfcb044a990480892,0x2400481400126e7a,0x240a092541e09000,0x41120526f3e0904a,0x94520208902a0452,0x496d12294926e7a0,0x9281d2c904f674b2,0x5905177432952000,0x24950780024a0740,0x12032124ff814909,0x804864249f702929,0x3010405408145448] := by decide +kernel
theorem a90 : Q 720 [0xa549259645139,0x2496c4db91c51394,0xa903b234d6d13963,0x65d2a272051f41d8,0x80052ca8bc003251,0x3a940c40b420ca94,0xa00090b4ab42a06,0x49502a045405c4d3,0x411300c4010090,0x811300482260140,0x824922b2481b8ad3,0x5b82891592491582,0xe92494ab15a60a24,0x8a8260ba0d451800,0x920020997e9f2,0xe997e932e9e5fad6,0x9aee000024190024,0x800802105b165fb2,0xfe75f8a63f17978c,0xed78b5dc00004100,0x20138d363d40dd3,0x8d38f5cd36fc0000,0x4832332100124016,0x420cad2b8e581bb8,0xdb3f2b8e1b9cadbf] := by decide +kernel
theorem a91 : Q 728 [0xc800658a,0x265118143200012c,0x5121502516848565,0x1328140c912aa4c0,0xa81453205c4d3249,0x2494a94c92488482,0x20c882814dacc7b6,0x55ecc76a7db747b5,0x972a8be2a5641481,0x2302266ccbfcf97d,0x53d4305f3f842f94,0x4f248ac9206e2b05,0x542624564924560b,0xa49252ac560aa98c,0x49158ac1740d8051,0x2334980052001962,0x9994461900008224,0x2a00096b4a26d028,0x19225587f81502ca,0x640bb1a54a924b2c,0x8a272492d89b7228,0x9957794a903b2289,0x944796365d2ab720,0x762996426000c800,0x658a265118143200,0x104481400121594,0x4ca05188c962aa4d,0x2ca640b89a524a9,0x4b6d88ad76944e92,0xdb2c8a252cb2d69c,0x8dab57565aec436e,0x344e0590614cec71] := by decide +kernel
theorem a92 : Q 736 [0x49,0x6410ccbfc9cfd3af,0xcf2f06d7997f9aee,0x8050850a481323,0xd271d42fd353d291,0xc1993aac7a490092,0x292523a9044a6550,0xccc42a5908858240,0x24000009005a1004,0x80324020936ba694,0x7e988ea879f3e9a5,0xe000280024a3f448,0x1432ca8dc0002aa9,0x8902aa00a05090a,0x89028a0608902a05,0x3205c4854002d182,0x4cbf564749bf4cbf,0x543d6b540f924164,0x900b649009240245,0x62591e4a8dc98af,0x92d4f67578b2c004,0x800004a4824da943,0xaa9aa1a4dbb734c3] := by decide +kernel
theorem a93 : Q 744 [0x4020,0x124132fd3e5d279d,0x32fd3cbf5ad35dd2,0x50a189092d10c4c5,0x35222152da641083,0x48038fc40a808582,0x44c8f49f7515f500,0x74d4fd12f5e30000,0x24000941049b49,0xb4c4754349b76e69,0x8600010005a8265f,0xa4efa9d7a797a65f,0x9b6b4d7782466292,0x480323c275c42fc2,0x93c353c44bd3ede4,0x9051233249059248,0x2c80403b0fb0eb0a,0x5708b1ab4cb00210,0x2400a4f82019044,0xc02801044c822124] := by decide +kernel
theorem a94 : Q 752 [0x4800000949049b4,0x9b4c4754349b76e6,0x9870024080090092,0x206a1da7da6da537,0xa45bbab51374924b,0x6c91c4a252292da9,0xcad2912aa4a17cb2,0xc4a15109a07d6589,0x42e04164119e5554,0x924312124525044a,0x6a50c4c42a4b4c86,0x8841a40114020022,0x120997e9f2e94cea,0xa69e5fad69aef249,0x248038fe41433249,0x90418966392a0f,0x26f9e4b53d966388,0x9dd0e0071f841008,0x265fa503a65fa65f,0xa797eb5a6bb8020b,0x200854c8f4a5f49f,0xf515f4d4fd12f5e3] := by decide +kernel
theorem a95 : Q 760 [0x36d810411,0x74a0e070cf29ff1a,0x822e541c0e07022,0xe141c0e34378d8f0,0xa6eb8134660b2ca4,0x925b29525b659144,0xca234b2c96b29b8a,0xca556cb81c882339,0x54ee28a28a28aaaa,0x4b2a7714c628a2aa,0xa9228a2aa2922fa9,0x314914c768cd2492,0xdb2a99c4a954a92d,0xb2a85c96a8acb1c4,0xa17214dc56250bae,0x42ca63d68233d682,0x9254e296c33d88ad,0x299d25b659144a40,0xaca9c8dab57565b1,0x44e0418533b1c880,0x110020104132fd3e,0x5d26dd32fd3cbf5a,0xd35dd24804914929,0x7e48244a6550c4c4,0x2a59088510691248,0x4a6a50c4c42a4a5,0xf9208964221441a4] := by decide +kernel
theorem a96 : Q 768 [0xa28a28a2aaa92c,0xab3c5318a28aaaa4,0x8a28aa8a48bea4c5,0x24531da33028140a,0x5028157aa50c864,0x5a2d168654aa54cc,0xa1900248008200da,0x10656659d6db59c6,0x555faa9d9b5954bc,0xb2b3ab38eb8ea867,0x41bdb2da41fc4672,0x4160b05828aac792,0x40157f05160b22b0,0x4160b058ac141305,0x82c162b1504855bc,0x160828c28a28aaaf,0x1455552595538a93,0x155547aa48a63145,0x5552553fea0bc524,0x531daa7f9249248a,0xc14254bc555547c9,0x22a2892491582890,0x59158288a8041295,0xe00000094a89029,0x2930480004292000,0x82240a3108128902,0x9263c0a245200000,0x9628902da631680,0xc11205b4c60018,0x2240b6a4c5b6a09c,0x216a240b698c1659] := by decide +kernel
theorem a97 : Q 776 [0x2482,0x4b07012413310082,0x104488014890994,0x814ad74a492482c1,0x64015ff05155ef24,0x82c14509c8a8a249,0x1582c824560b0582,0xb158ad263048640,0x292496da544a9525,0xb649545658e4b594,0xdc5652a255c0e441,0x19caacfd2e476d81,0x41d7220e3a5caef,0xc6820b391055cfa5,0x70381476a0e3b50,0x71bceb89350cfaa0,0xdf5a09a330710610,0x7104672494c92456,0x2a32bbe06e4f62b1,0x5f55bf1513d92456,0x2b151a0b059e8a82,0xf8289e8b41048233,0x79249248ac142573,0xc55556fc92454512,0x4922b05120b22b05,0x115008252b5c0000,0x12c51205b4262d0,0x182240b684c003,0x44816d16da82708,0x5a8902da816594c8,0xa6d31a4925b69532,0xa5496d9695332ab3,0xd06d1596392d6537,0x1594aad0de074ba5] := by decide +kernel
theorem a98 : Q 784 [0x9373d20,0x248225024003244,0x844c496942484592,0xadd244c90582c82c,0x9200b3782c14509c,0x160b05915820b051,0x60b0582c562a0904,0xc160b2082c160828,0xc000024b2f401203,0x2102501490982400,0xca45014959382420,0x4814540a1492aaf4,0x4e492597a5b6952c,0x56587eca5c899446,0x915b0cf24b1f94d4,0x23aca544ab81c0ab,0xbe5553e9704965e9,0x89592089006489,0x4b2d284b17484c95,0x3e94924828ab2792,0x40163f20a284e0b2,0x2b04164164541224,0x1640162f05820a36,0x596cb0fcb2d0cdb2,0xd8acb2ca6072b9f2,0xd91495ffb00c8000,0xb2c3d0000649009,0x6506b05590480c84,0x190a8a8d43d655be,0xb2c1d054957ba641] := by decide +kernel
theorem a99 : Q 792 [0x12492db4a8952,0xa4b6cb22899506a5,0x45658e4b594dc565,0x2ab65c08233948bf,0xa5c8a4925b6954ba,0x544a9525b659144c,0xa234aa2b2c725aca,0x6e2b29512ae07220,0x8ce55a3e97220064,0x32000906595a7864,0x3200490cc8cc46a5,0xc8649435401d420,0xcac28a28a28aaaa4,0xb2b4f14c628a2aaa,0x9228a13155152648,0xbea4c524531da334,0x924b6caa97129995,0x68ea5496d96250a9,0x6590b89429b8ac85,0x97128594c7ad075a,0x8cd2492d94a92db,0x2c8a26511a5964b5,0x94dc5652a255c0e4,0x4119cab3fd2e4400,0x4800049b9e890282,0x4000208902921302,0x9200252200a48242,0x4814540a24524ab,0x1d13914924dcf412,0x592089896590496d,0x904b37484592afd2] := by decide +kernel
theorem a100 : Q 800 [0x24925b694668352,0xa4b6cb22894b2cb5,0xc8ad4dc5656cba50,0xda27020c2b5d2cb8,0x67b604107028e241,0xdb0381c4828e241c,0x33745781c48cc1c4,0xd789070269b2e058,0x26828a20a3a54924,0xb778862424b21898,0x965a21a24b6c178c,0x6242d54424000492,0x5b7a5b6554b86696,0x2b2d7f652e19a152,0xdb21725b39a85759,0xb2e850b81052d5f,0x124e5300595b2d7f,0x2132822ca6120072,0x1894b502492481b8,0x1b86b83486492480,0xe9240dc81b124103,0x6686e0d75d2ca000,0x14866304ac86a1,0x6ae00028141c8000,0x502a080175029bae,0xa84f086ab5b5038a,0x4925b69512a5496d,0x9266511a95159639,0x2d65371594aad970,0x39104672ad3f4b91] := by decide +kernel
theorem a101 : Q 808 [0x892ca,0x25b4c14510bb1cf3,0xb9f1cf70c170be12,0x3e5b780200844824,0x239a673a5c7a39a,0xe1ed5af1e9b6512d,0x34ca829224139832,0x3f07866d61c13982,0x23f056bf00009904,0x920826410ed3ed3a,0xd70d2e1c1d5a74be,0xc68301c8283200b2,0x3c17fb82eb37860a,0xdfc1e582e87db604,0x1070386609391cb7,0xfc6820e07024e541,0xc0e07024e14dc702,0x68cc164d1466086c,0x10750d824834a492,0x5b6954ba51988d4a,0x92db2c8a252cb2d7,0x22b5371595b2e943,0x689c0830ad74b2e1,0x9ed81041c0a38907,0x6c0e07120a389070,0xcdd15e071233071c,0x48cc460e04d06534,0xf609a0a3a5d2ca23] := by decide +kernel
theorem a102 : Q 816 [0x12092c804,0xc848671e587e6cfe,0x718373ce3cdbf000,0x2404128201604734,0xb074fb52a74b9f06,0xb0e9d2f0024004c8,0x24120826410ed3ed,0x3ad70d2e9c1d5a74,0xba480491492e7e41,0x1028ac9646215242,0x28851201224925b6,0x554b891988d12a54,0x96d90b8942a45658,0xe42e250a6e2b2165,0xc486d0b810595ae2,0x494924b6caa97123,0x311a254a92db2c4a,0x154ab2c721712853,0x71590b2e243685c0,0x8cc1656b89254402,0x250896832b144221,0x46cc3fcee7d087dc,0x305c2f849f96ef00,0x8048204c3f58374b,0x97570f5c3d83f5e3] := by decide +kernel
theorem a103 : Q 824 [0x20304138d31,0x1d367d50d38cdb9a,0x6f7ecb6181406b41,0x58036b0588e0a6cd,0xa182f9f06d60b4bc,0x1619a019000,0x645099028028142c,0x89010fe010820466,0x5141c42496294bb,0x6554b8919a254a92,0xdb2c4a152cb2c4a1,0x4dc5652e250b8105,0x95ae272a9258a52e,0xda519a9525b65914,0x4a5965915a9b8aca,0x5c8a27020c2b5d2e,0x4524312124528220,0x514b2e5d2c8c42a4,0xa654449080480008,0x8240271a6c7a59,0x7a71a71eb9a6dfa4,0x312125a2189892c4,0xa8855a6542484024] := by decide +kernel
theorem a104 : Q 832 [0x2492581c8a252,0xebd2581d2ad2a252,0xcb513d645126ad2a,0xc8ab71bc9bc9b0e9,0x650002400125d7a0,0x120293f0cd20292,0x13009032405032a1,0x1211a347568caabb,0x6c0e0703a1049c8e,0xc6e070381272a082,0xe07024e14d34d34,0x164d1610690d8209,0x20ea1b069a524914,0xb6c91c925cfe4a47,0xd0ac85442696d8d3,0x96449ab217128154,0x1059072aa83926fa,0x6c474dd0d376b61e,0xdb03810de051c8ec,0x6e069c0e84147220,0xe0706c1c0a389362,0x2f8134184db410d8,0x20b34828830c922b,0x1d7924922b269002,0xe6193e1d61160e6,0x326267658000ac98,0xc00169c7a242a190,0x82242ac96c014,0xa285a90a8a00213,0x20540814505b9e29] := by decide +kernel
theorem a105 : Q 840 [0x8028,0x24daa1a623a4da4d,0x8329f4c39178f249,0x4920927b06ae198,0xe17ae1b6116198e1,0x98e27765af1c0051,0xa9b5e7b11d37434d,0xdad8602f5d79e200,0x204113001406645d,0xfc804805020f469f,0x228000100012bc74,0x824da623a4daa1a4,0xddaee6986bc78243,0x696bbf5dbb6db5f4,0xba5f8d2189092532,0xa221524915dbcc10,0x990c4c0240000021,0x4000100a4da623a4,0xda5d7aa19b73524f] := by decide +kernel
theorem a106 : Q 848 [0x92496d9638944e,0x22349207658e250b,0x8a59658942bb8acb,0x1285c0e208cf1092,0x894978eb4a8208b,0x81c2492c8cf5937b,0xa797df988ee3a1eb,0x5e61b81d49140736,0x4faf9db68b39e4fc,0x6365f7e480ccecbb,0xf80d3b25b0640100,0x6f2071415d360502,0x118f86116c8ad802,0xca591da2edf02339,0x808b2857cea6a700,0x594b5db4044c8bf1,0x30db190010c02800,0x805808120172022,0x540d52d8a1201100,0x9029b817af7d88f4,0x34ddad86005ef880,0x900920105820120,0x142011307a35f914] := by decide +kernel
theorem a107 : Q 856 [0x1210006000,0xb40c900100936ba6,0x980e988ea87ad698,0x68020a090c8f771b,0x63dc6bff623b8ed6,0xc3000000a165f7a2,0x42a03217ae00b698,0xc20ca242ac80c814,0x32a5089940a11de1,0x4c8150236f028a0,0xafdc53b6cbef4b65,0xe7c069c967b3e981,0x40a2015ffc069c0e,0x591473e1845805ff,0x880322002c828120,0x8050190804cc0289,0x202008df020146c,0xf228925fba011292,0x508854b0c4c4b6c,0x824508b2000000cb,0x144ca23028000083,0x289a40a000922650,0x28c4248955260540,0xb2ca643605d8d3b6,0xc0e07038e4765efe,0x6997038660a3911,0x9838660d381c0a3b,0x5751af8174119bb6,0x8208cc1669071061] := by decide +kernel
theorem a108 : Q 864 [0x24b1496,0xda544a60ba4b6cb2,0x28952acb1c334b5c,0x5dc5658e451381c8,0x8233d2e440005a12,0x4432004900100420,0xb62cbf859af8d4f1,0x797c36bc5aee92c5,0x5296db144a607aa5,0x2db2c8a2562b107d,0x58e19aa56b4bab2d,0x8ab70391059d8e44,0x2200400402482,0x65fa7cba613a65fa,0x797eb5a6bba4b154,0xa5b6c55a984ea94b,0x6cb629158ac41f56,0x3866a97565b15ae0,0x76208cf63b109229,0x2072412ccbfcf97c,0xc1fd539bfbcbf5af,0x35dc000200209009,0xc69b1e982e9c6a87,0xae69b7e000880800,0x804904cbf4f974c0,0xf4cbf4f2fd6b4d77] := by decide +kernel
theorem a109 : R 872 4 (p [0x3,0x6d8dc0e841d0824f,0x391d8dc0e07024e5,0x41041c0e049c29a6,0x9a682c9a286c1a43,0x6082483a86c1a690,0x4134134184d04d07,0x934901828cdfc134,0x1341341349055741,0xd9aeba09a4ba29a,0x686cdf43669ac9a2,0x86cd34d24dd4366f,0xbea4920dac0e9512,0xa54a5581cb22894a,0xacb2c8ad4d47faca,0x544ab8dc89a33958,0x5fa5c8edb520e043,0x781c723983f9dc0e,0x7028e441c0d381d,0x4828ed5dc0ba08cd,0xdb41041669071061]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (s a33)))) (A (A (s a34) (A (s a35) (s a36))) (A (A (s a37) (s a38)) (A (s a39) (s a40))))) (A (A (A (s a41) (A (s a42) (s a43))) (A (A (s a44) (s a45)) (A (s a46) (s a47)))) (A (A (s a48) (A (s a49) (s a50))) (A (A (s a51) (s a52)) (A (s a53) (s a54))))))) (A (A (A (A (A (s a55) (A (s a56) (s a57))) (A (s a58) (A (s a59) (s a60)))) (A (A (s a61) (A (s a62) (s a63))) (A (A (s a64) (s a65)) (A (s a66) (s a67))))) (A (A (A (s a68) (A (s a69) (s a70))) (A (A (s a71) (s a72)) (A (s a73) (s a74)))) (A (A (s a75) (A (s a76) (s a77))) (A (A (s a78) (s a79)) (A (s a80) (s a81)))))) (A (A (A (A (s a82) (A (s a83) (s a84))) (A (A (s a85) (s a86)) (A (s a87) (s a88)))) (A (A (s a89) (A (s a90) (s a91))) (A (A (s a92) (s a93)) (A (s a94) (s a95))))) (A (A (A (s a96) (A (s a97) (s a98))) (A (A (s a99) (s a100)) (A (s a101) (s a102)))) (A (A (s a103) (A (s a104) (s a105))) (A (A (s a106) (s a107)) (A (s a108) (s a109))))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk B p11u2d3 p11u2d4 876 11
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem a0 : Q 0 [0x15b8f6e7c6a086,0x3546a043000028d4,0xc6ae9a80043043,0x2821821a0802190,0xd26e90c10d02c221,0xeae90c0605f821a0,0x5821a21ba2b00004,0x36e3dbb71a80056e,0x3d462d5902180066,0x35000a0507200860,0x8600140a8208860b,0x9582190d26e90c86,0x2784086887aa218,0x20b34d74d74d7437,0x3b6ebcde5d219bcb,0xa0b36101816ee9a0,0x302bcd74d74366fa,0xe80cd029dd019b0b,0xa694cd21ba6b299a,0xdd2194c86e82ca64,0x301acca66ba1b743,0x64351ba4321807ee,0x82dd7467aba3305c,0xadd01ba0b7406430,0x27c87a90f521812f,0xa82f9023c17a810e,0x3fea03d4077d4c6,0x301bc1603390c86,0x2f90d46430590c0,0x570590c864349809,0xe0b00dc860b95c0c,0x1603011c00010c6a,0x15b8f518b56408,0x600198d40028141c,0x8021821800502a08,0xa486f30290d2688,0x60b9582180d90d26,0x574864300fd021a,0x21ea886082d24925,0xaeef16a5c0e40bc0,0xb5a82d6692489529,0xa0e5816a14902d13,0x9658168868905aed,0x62e82c1601ba4430,0x5e05e38168aed10f,0x149e059a2bc0b34f,0x62b00bc00010c6a0,0x15b8f518b51a810,0xc000138d4002815d,0x350b410c10c02181,0x40a8200864385ba4,0x301803e086086052,0x1a4dd21821a2182d,0x10f544374160b841,0x7882f115c22b8de2,0x2bc56600be203c79,0x879c457082c162b0,0x58ac162b0580c00f,0x95800e0b1582c560,0xbe566b3898ad56ab] := by decide +kernel
theorem a1 : Q 8 [0x924922,0x7768348e07205e05,0xad416b349244a283,0x489a0a8416922513,0x9658168868944ba0,0xb59605a21e05cb81,0x6888d6a884f02cd1,0x5e059bc8ac1571a8,0x84000002f26304ac,0x84221053c1471a80,0x18d443cbcc1e7420,0x13f000640ba84c1d,0xa841600a401ee82,0xe60534067085a9,0x165220c200000218,0xd40adc7a4c328140,0x860000863502814d,0x50043218140a820,0x50294c86100290c,0xc60521a8d02c10d0,0x2c10d10ed4433416,0x218d40000adc7a,0x4c32b2043009bea0,0x978d4024e0002814,0x1c802190d6605219,0x8c121f2b304340b0,0x43043218140a810d,0x290d4605348643,0x17c2043443b510c,0x10580086dc7b70e3,0x5035000adc7b73e3,0x5590218047f5045c,0x6a010f000146a0e4,0x10c10d10c171eb8,0x864351a0810c0a,0x52990c208864344,0x3041628a284db9f8,0x98a13145498a2aaa,0x93a820e284d26e0f,0x8a13140ff1451555,0x4903dc5518a6305a,0x8c7628b48a0b1546,0x6b14914862b0010c,0x6a06a0015b8f6e7c,0x6ab20430077ea073,0x8d401be00028141c,0x80218218a486f302,0x90d468860b8f5c10,0xc0218a486a302824,0x305a04302814a643,0x8221b2886082d24,0xbd4913bb41a47039,0x2f02d6a0b59a035,0xd2489449a0e5816a,0x149121b85a05e488,0x7ea05a24a60b5960,0x5a2182c0cfc0b970,0x2d111a2182d47816,0x68af02cd3d8ac0c7] := by decide +kernel
theorem a2 : Q 16 [0x10c420d3833e0,0x141973182564018,0xf10da0177005059c,0xc6050415fc8027e0,0x24e0502821e07fa,0x6fa035c0218218,0x179318061c860bfa,0x5e15a058840a050,0x2bc07f0824594882,0xb8d46a00000148,0x66304ac86a086350,0x290cc605d4260f23,0x540b1a886d000a05,0x72000140a820050,0x29ba8416acad41c4,0x431081676a3,0x16a35001805dc0d5,0x902815d3500010c1,0xc0a0541002815d0,0x18400a0385814869,0x37406e8cd02c6a03,0x819d63aac5d018d4,0x6a0000014866304a,0xc86a086350290d46,0x5d4260ebc82de35,0x40b1a8035640a050,0x72000140a8200502,0x9ba8416acad41c40,0x280d26190431,0xa050e402ce00109,0x2133419522000281,0x4720868200502801,0x821ba03b8414369b,0xc9bca05885426f23,0x5d56635000000a43,0x3182564350431a82,0x18d56a0b25800084,0x9098390d40028d50,0x406a05375082d595,0xa8388208209a09aa,0x80ec60a268309a0b,0x75341e41057c174,0x1355069061b4d04d,0x4d54154d04d0582,0x4334175505574060,0xba0374866ba6c369,0xb09bc9a0b379dae8,0x76d81c0d3cbcf220,0xe0743887b53407b5,0x69e5e795d4260a2,0xb25e87637034ca5,0xbca830da0e841c0d,0x39507038df72a681,0x4f81341459051061] := by decide +kernel
theorem a3 : Q 24 [0x92492ddac68,0xf02d6a0b61e05de,0xc1df5aa49252ba6e,0x5a82df03aeb5481,0x6816b205e05a21e0,0x5a21a5882f02c56f,0x6fa21e05a2182c1c,0xfc0b15c2f02dd018,0xada6e80cd60dfa21,0xa4924b5dde2d4b8d,0xc817816b549244a9,0x5d372c035aa46b40,0xb44e59605a21a256,0x26b41ba0b46bc6b4,0x43c0bc702dd15ba0,0x335837e886886430,0x436e3dbb71a80,0x56e3d462d590218,0x6635000a050721,0x6821821800502a08,0x2190d660521a4c1,0x21f2b30434430582,0x190e160574864307,0x3c221821a21ea886,0x82cd709ac366b0d,0x9ae361b3586d6643,0x841c70d80c37c86c,0xd70f309acd66b359,0xacd643359acd66b3,0x580c1bf359ac964b,0xe566b300db8d400c,0x6a05e4c605d4260f,0x3a140b1086e3e102,0x1000bc98c12b2108,0x140a0e4000281,0x50400a053409f082,0x459488308846a086,0x350290d4605d4260,0xebc835e3540b1a80,0xd6d0290cc6095a,0x1435000028141c80,0x502a080140a6ea,0x105adab5071065c8,0x73b2180d264331b7,0x1fc80f9ddf2dc7b7,0x1edc7a4db8f6e7db,0x8f6e3e37bb6e3f76,0xdc7b71edcfb71ea3,0x6e3db8f9d812edc7,0xeedb8fddb76f8bdd,0x80f764359eedbb70,0x1c6c87090f521ea4,0x359c6dcc705c20c7,0xea03d794dea23e61,0x5c2432190fb6430,0x41c16430590c86e3,0x21c0c0604390c164,0x305acd660b59f2b3] := by decide +kernel
theorem a4 : Q 32 [0x41e,0xb9d82c06830588c,0x7cdef9bdf3bbdde,0xed07bb91def777bd,0xddef771bddc8f76b,0xb9d83bfbbbdeeef7,0xbbbdb76fa3bdb76e,0x38ddec060b59acd,0x25ca52a4130d6083,0xc2492951a82805d6,0x81c24903fe96658,0x4103ce9252a40bc0,0xac0b0a15b9088692,0x4105a940e698301c,0x7492494a91c0e553,0x32b0f123341a654a,0x92c0c39586c699c4,0xa65179a4a548e595,0x42e250a806b17565,0x50b8942e84de72b0,0x96d32884f13088d5,0xb2f6f7a6f26dab94,0x9249120341a47039,0x73816a14103a4912,0x9154b6683eea5429,0x22513965b944344a,0x25d075d65806887a,0x197426f26f26f2a1,0x846baacc6a000001,0x4866304ac86a0863,0x50431a86487db02e,0xa13075e566355a82,0xc000324bcc0a0e5a,0x82180291aa080d40,0xa6ea100dad595a83,0x8a491dd92d229629,0x6d955a82d8789bdc,0x8d6a91c6669140ff,0xa4b6caaf1e256a81,0x6a5c0b15b2d2cb02,0xd0a0b51e058ad768,0x529acaa171285c6b,0x456090d10c00436,0xe3db871a81a80056,0xe3cc60959021807d,0xf507bc6a01e70001,0x4120e4010c10c324,0x35581486a30487ca,0xcc10d10c16006486,0x6302a08860860502,0x94c861044321a218,0x20b492494a91c6e5,0x56a0b61e26f7235a,0xa49201a471b955e3,0xc4ad5205a9502f2c,0xb42e05a15d58e54,0x575b443c4a2182e1,0x6e80d02f2a2bada2,0x1e293c48cd068860,0xb59e0dba03775443] := by decide +kernel
theorem a5 : Q 40 [0x69ae9ae8ccd85d,0x94d840612bba6ba1,0xb37901b0ddd6778b,0x379093cd74066c2e,0xe26c2e9ae86cdf1b,0xba9aefb94c5668ac,0xa7294c16e94ca6d3,0x34d6e80ca66b7406,0xe8add0d9ee16e80c,0x70b77501c0dd018,0xac2377406e9edd0d,0x8cec6e80c06d3775,0x1c0dd01e2937436,0x2b85ba0377574062,0xb003e184670f3084,0x8fcc3cbce125acd8,0x7caae36defc24b08,0xfe101c3cc3cbce1f,0x1f2ab85df73d8af9,0x159eda70d6f9598a,0xeb603159ee160369,0x80e062b08df985ac,0xdb7f19caf981f2b3,0x59800fb6d8677b6e,0xdf4209a08bb10703,0x857b619e85d34117,0x7a0e075b8578560e,0x45c28381c08acf7,0xb079c2b04567b74,0x60b08df0ae90f02,0x2b74f60e20b08bf1,0x5e20bc40788af11,0x592f155eef105eed,0xb97dd8af77a31592,0xf76230582c560b15,0x82c57a305aec56dd,0xb80dbb71582f47ca,0xcd66038db76e2b25,0x8af460820f2302c3,0x46845fb604174d00,0x1651b28c6c381041,0xb68401089f205134,0xd37022b06db81851,0xb2e04578d87022b0,0x10085d08c820c071,0xc105a791d0edb038,0x1c0d39185860b3ca,0xaf2391c89a03c883,0xce841a612de5612d,0x82cf2abcaa213d8d,0xc0cb81a72b096c16,0x7d55e541c0e069c8,0x82cec4dc0fa6fa6d,0xbbd0690610590610,0x5adc7b91e2d0350,0x58568901b0cebd,0xb0c8089c00003912,0x31043168b410c121,0xca000090c10d10c0,0xa0208860546b0416,0x8ac1669ae9ae9ae,0x9aeea6f20361bb8c,0xef466f2ec26c2030,0x87c21735d35d35dd,0x4db5dc4db5d199b0,0x94cd35ba5329b2cd,0x21ba032990dd84a6,0x880c96eba6b77535,0xc0ddd5dc5dd4d703,0x77535c0dd01bb8ba,0x335837ee80c06d3] := by decide +kernel
theorem a6 : Q 48 [0x49229140b58a5b65,0x56a0b747f137b91a,0xd522914147ac52db,0x2a95c4a5502d4b85,0x6817a915b2d0a884,0xf33088d0a0b51a05,0xa05e15a05ea4575b,0x4282d479915acd0a,0xb5194d6550b8942,0xea411582ca2182e1,0x5e20bc45708aeb7,0x892d670bb8ad771b,0x6f7f125850f880f1,0xe6115bce12df2abc,0x4b60b058ac162b65,0x82d462b5982d4603,0x58aeb60b518ad76,0xb518ade7cacf955,0x82d6600b5b8f723c,0x5a06a000902d1205,0x21a8c33af6c32027,0xf0001922412435d8,0x218b410ed55821e2,0x1ca887288c0a4351,0x800621821a218148,0x6a3043082240a435,0x1824321edb6c09a0,0x30437b115b8be0e1,0x5838ecf47b1db674,0xd0437bd074a2b958,0x38eb76158385608a,0xf1ac119e15822bc4,0x304367b85e0d83b1,0x15838ed457030436,0xe80c5613b82e80c5,0x72b77135caf02f02,0xc1605f90e121ea43,0xd486638db89fa88c,0x17082f55984dfa80,0xf5e4c7a84f984170,0x90c86433190d460b,0x2182c86435190d26,0x302fc860b2182c9,0x6ab0592f95984cfc,0xcef901a0f95580f9,0x1f203e5b97d9b72,0xe83e44603d9b72fc,0x80f671b9de2dbb76,0xf7cf6239decdb979,0xd80e760325f2b301,0xcae560301c6f959a,0xcc1041e560702c30,0x4d099f020ba8d971,0xa0e05dc704d1de05,0x1b2a04135a781c08,0x4be69a8d970309b8,0x1158269ef030826f,0x38115849f823f40b,0x4c77810590752083,0x8017db437b6e1f43,0xb420e045d88381c2,0xbc3b198ef43825fc,0x53c08bb107038a63,0xbc2b04567bf983ce,0x15822b3d8381670a,0xe0457a1299ac175,0xbc294f0253048643] := by decide +kernel
theorem a7 : Q 56 [0x49241,0x60a285af05142705,0x924002cf828b0514,0x270582c8ac10582c,0x14531c82c8282641,0x4509c14531c160b1,0x580b048b65305429,0x302af885828d059e,0xc9245437638ac920,0x58c160b150dd8e2a,0x284e7a1b0b1e0bb1,0x9ec9150dd8e2b24f,0x5513d8ac5649049e,0xd25b8aef6d9efa63,0x9bd9e8c000092446,0x90004b144814951,0x800924460900042e,0x209048002089028b,0x413954512888c0a4,0x84c02c6541289029,0x293c0a240ac51450,0x998e26284c514515,0x5549642bf1426638,0x98a1314c628a2aaa,0x922d26379c4c531c,0xa631d8a2aa2922fa,0xa314914c768ac001,0x504922304800240b,0x4481494982402412,0x92240a0924460,0x900042aa2d04e545,0x68944460524c6016,0x32a0944814949e05,0x12057efa1b0d86db,0xaff437e86fd85eba,0x856e157fa1bf437e,0x98c37e82fd35faa3,0xda8cd61b35c2c16,0x6b0d86d26a305c2e,0x7ac0c87a80c2a70,0xa7f105e20bc76788,0xac97888f479b15e3,0xbbc417bbd9eec564,0xbddc8f46def8af77,0xa305e8c162b058af,0xd60b5de8f362b058,0xe572b1582c56b35,0x982f178b731f6dcc,0x59c5fcb22810a7d6,0xd8d935396450328d,0xa03eccb051e8609f,0xf604180fab438185,0x60a5d032ac0bd265,0x91401d4a88a4826f] := by decide +kernel
theorem a8 : Q 64 [0x634026,0xb0d3b8820ed9dc01,0xd413794ee20e94d7,0x407b226e009be343,0x104dd1d068071b04,0xd9a6c0d8351a682,0x69beedb6c09a0b3a,0x519b0c144f733d28,0x30e4705ffb604d05,0x9d2828e9760702ce,0x24147120c3917702,0xce24147120eae80d,0xdc700c119bbcec71,0x49c92492435c0d9a,0xd870d709385ef036,0x340dc90c921ae231,0x181b07435c35c359,0xac2ef86b86b86b35,0x88e435c35c35c35c,0x35826b90d70d6087,0xd669ae696531a4b,0x1491502618c48492,0x452d221462624a54,0xa65608854914a54b,0x69950ad18908860a,0x5954a21542660000,0x12488c120009628,0x902824024120014a,0xa50a090480020890,0x28b413894405be31,0x20944817028906b4,0x28a9246525a4524b,0x6caa66561e246683,0x4ca46525a454a92d,0xb2a85c4a14197925,0xa974a330b9d2cb2a,0x85c4a14d05acaa16,0x531e24d62342ef41,0x15836a21a492dda4,0xb1a03c1b5a82d87b,0x5bde2d6a92494ae9,0xb816bdc16faf5205,0xa05ac8178168d781,0x68d69620bc0b15c2,0xf06c570b443daa21,0x82c1cfc1b74062b6,0x9bba9ae068876da4,0x3b7581e2dc0fd6d0,0x5e2167dbaa0ed11e,0xb680f1c6d21aeed0,0xafc87682c860bb45,0x6b3d6078c0e56030,0xadf5c607ac0c162b] := by decide +kernel
theorem a9 : Q 72 [0x24b14a04c3189,0x9241afa5a4428c4,0xc491494aa6560885,0x491491494b8a732a,0x15a312110d067e19,0x3a5894b2aa21634c,0x4b14922914b1b95,0x56e2c3c48ad76ad4,0x1afa491c6e550b8a,0x4f122b5da1522914,0xb2caa17128558ac7,0xdd19e5612da171,0x49e24668342a2137,0x56550b8942e0dbad,0x37754013a376809a,0xc30eea0a46ba1abe,0x48ba8dd8c37d35d0,0x1c429b8d521be894,0xb9b690434d0cdf1a,0x6da6e341f4d80fb0,0xd06a492496d954cc,0xac3c48cd069952a5,0x2a4b6caa17128552,0xe24b40caa5d28cc3,0x4f42e950b298d628,0xac8179542e250a6c,0xa0b0c5d694d6bbde,0x822b06d44334d74d,0x74d7713797613610,0x1868ee86cde406c3,0x7759de2cde433f35,0xd35d019a19bba033,0x6174366faeea6fa5,0x33416e82ca60b761,0x2982c06b329b2cd3,0x5ba03299add01bb8,0x82e56e80ddc4064b,0x74362b85ba1b7757,0x4360b85ba1b15c2d,0xd0180e16eea0381b,0xa0305803ee86c56f,0x374060369bba80e0,0x6e80c16b3965c65c,0x6519f21978cec72a,0xae56c319a0dbb772,0x1e555864f2e3280c,0x31f19d8e5318cd07,0x298c172862e2b058,0x61e2b65caa319cac,0x16a301e32b19c2d6,0x6dbfe29319c0f149,0xcadc4f15c2c06d30,0x1c0c1600f860e0b0,0x5e20bc4f63315e22,0xb99e223ddeec2f70,0x5eef66cbdd8af77a,0x31592f76230582f4,0x62b6edc575b1582f,0x462b9d8ac162bd18,0x2e063395cac56bba,0xd8ac962bd1ed8661,0x661a04307596d810,0xb402e81456042ff5,0x343b02d3186272c8,0xeda104a601656950,0x28ac0bc0c2b23046,0x5284869a410ba485] := by decide +kernel
theorem a10 : Q 80 [0x92452292,0x5b655332b0f12334,0x1a6523292d22a549,0x6d9542e250ba5198,0x70e854427a584968,0x594c69659542e250,0xa682d6550b298f12,0x6b11a177a08ac1b5,0x10d24924b1a03caa,0xd41728be26f7235a,0xa4924e9b836bddaa,0xf5205a5902f2a85c,0x4a1706c570b42ed5,0xa0b51e0d8ae1688,0x7b544305807f836e,0x80c570dfbba9ae06,0x8861bf82c17882f1,0x3d8cc564bc4462bc,0x777bb05eef661bbe,0xeef64bddc8c57bbd,0x182f460b15aee662,0xb058adb9715fac16,0xe478ac163395cac1,0x78bc5b81fb619c59,0xd1fcb22810dfd6d8,0x18b78f2c8a0515b6,0x436f9960d9f0c4e,0xc08301a5697030ad,0x2a05158179655445,0x407029242edb23b0,0x20821bd28ae560d3,0x9115ccc167661bbe,0xc1b7ed81041a74a0,0xd3a9076c0e069c0b,0x15c64e0c389298af,0x34ec4575b04d795,0x43669ec1f4d3d9b,0x81a692d822b1985c,0xf89572aaa49148a4,0x96d955a82dd1fc4d,0xee46b548a4506ce9,0x2db2abc7895aac54,0xb856817816330b9d,0xa884f02e111a165,0x31a95640bc0b15c6,0x4e85c0b4282d4653,0x5acaa1416a3c49a,0xd7685c6b0456090d,0x10f6db604d01821b,0xd88add1f070ac1c7,0x67a3d8edb42e9a08,0x6f78c1c0e3b1c2bc,0xe15822bc6b0702c,0x115e21821b3dc2f0,0x2c1c0b19838e058a,0xc0370436e80cf6f6,0xf82e80cf6b377135,0xcaf02f02c170b041,0x4134d3650613413,0x7d04667b619b6b72,0xee47823304174d36,0x506134134360f8cd,0xd41199a09b2820b3,0x4134f60d269ec1a5,0xd018ad660e2e80c1,0x609a1b74067b85bb,0xa9ae0608acd0d8ce,0x1669ef9599baf2ab,0x4578a4cd0d8ae16,0x69ecdd4d3d8ac02f] := by decide +kernel
theorem a11 : Q 88 [0x5c20bc41788ae1,0x15d6f125acdcef15,0xaee36defe24b115c,0x44fc4078f308ade7,0x96f955e25b0582f,0x95982c56cb05a8c5,0x6b305a8c060b15d6,0xc16a315aec16a315,0xbcf959f2ab05acc0,0x2094c4478e94d86e,0x9a5301a7afc43f74,0x437741064299a86c,0xe298aca60d6910c,0xa7b14c115c29ba53,0x10bca6302e022b29,0xba08cca68a781701,0xf4a65369ba0c2532,0x9884e8a63b29e059,0x4ca66b35ebf6e5cd,0x37629883f1d29b0c,0x3d7edc7ba20bba20,0x79a203bbb4f1874a,0x68d0594dd0194ca6,0xe80d14c165329b2d,0x2c8a60b29c34d653,0x748694c6b82235cc,0x6b29829a21cca94c,0xa6d30532194d10e4,0x9ec24efefcf640dc,0x9245606cd61ff874,0x3f78730d9ce7b03e,0xf92481b8ac0f9c07,0xbf0d705f5470d61b,0x85c35c3586e17053,0x5a8ca66b1dc82c35,0xc8ac14d6a3299ae1,0xae0a2821c0432982,0x4a61db9a6ba6ba6b,0xb29b080c3d774d74,0x66f20361ba039d8,0x79e6f21e39ae9aee,0x26c2e9aeb4cd0efd,0xd1d9aefb94cd1594,0xe535174a653699a7,0xb7406530eddd0180,0xd66ee2eba2b74067,0xb7b7dd01ba037406,0x2b0a9dd0180e56ef,0x2e80c070374062b0,0x9ddd01ba0374062b,0x11cd35d35d35d0d,0xcedbaf37974d7416,0x6c2030ebdd34061d,0x39ae9ae86cdf5d34,0x39f74066c2e9b294,0xcd21ba03299add21,0x94dd0594c8603599,0x4cd7436e86c870b7,0x4864374660b59bae,0x86dd2180c0bf7467,0xaba3305cadd74660,0xb5dba0321c243d48,0x7a90cc71b713f511,0x82e105eab30e5f50,0x1ebc98f509f3082e,0x11190c86433190d4,0x60b2182c86435190,0xd26032182d7643e5,0xe6435982d76bb059,0x2f949071e9409863,0x12124914b4885189,0x8929529958221524,0x52952da6542f18c4,0x844399faf8851918,0x854a4428905fc980] := by decide +kernel
theorem a12 : Q 96 [0x74dc094c,0x4ef8e94d861ebf6e,0x3dd299aee06410d0,0x5645305c822531ae,0x88d6ea2982f3b0a,0x2982e14cd71d3587,0x7585335cc6b29829,0xa21cca94ca6d3053,0x2194d10cd3503813,0x44e7809ac30eea09,0xa680cd34d041c0c8,0x21ae80cd35d137e1,0xbe9ae80e1be9a0a3,0x72341720894c6b86,0xfa0d21c5ecde9a0d,0x44399534d69836d3,0x510d24924b0226be,0x556a0b61e26f7235,0xaac52133d2489a0e,0x5aa70ed52816817,0x8162b131d0b81685,0x5a8d02d02cd05a0,0x5e05a1702d0bbd15,0xb2d10f5a8860b017,0xf7a6b4c56d336d35,0x8ed10d24924b1a03,0xcaad416c3c4dee46,0xb54924a5c6e557b8,0x95ea40bc530582f2,0xa8d78946bcb105e0,0xd8ae1685daa1416a,0x3ce8ac064bca8cec,0x688789443c607836,0xe80ddd510cd34dd8,0xa625fc74a6c30f5f,0xb71ee896ee895e68,0x94eeed208534682e,0x14d970df43a03853,0x35a3416537414530,0x5c8e9ac3a03894c6,0xb82235cc6b29829a,0x21cca94ca6d30532,0x194d10cd35d37629,0x893f1d29b0c3d7ed,0xc7ba24bba2479a24,0x39aeed208534682c,0xa6e80ca70a6cb869,0xac3a038533594d1a,0xb29ba0b2994dd15,0xc29bf2f1d3587407,0xa66b4a635c111ae,0x63594c14d10e654a,0x6536982990ca6886,0x924522816b14b6ca,0xad416c3c4dee46b5,0x48e33348a11fd629,0x6d954ae252a816a5,0x417c92d02f522b6,0x5a15109e66125a14,0x16a340b40b04162b,0x40bd48ad968505a8,0xf322b59a1416a329,0xacaa171285d4822b,0x5944334d74d74d7,0x4d74566c20311ddd,0xd9bc80dcef7759d,0xe2cde446f119cd74,0xd74d117dd019b0ba,0x1b37d77537d299a0,0xb74065329bf2e69a,0xdd0194cd6e82c16e,0x86c570b7436eeae8,0x6c170b74362b85ba,0x377574060b015dd,0xd8aeb6e80c06f33,0xbba80e06e80c16b3] := by decide +kernel
theorem a13 : Q 104 [0x104104d04d04d04,0x58737d05862bfb0c,0xdb457715bc139ba0,0xb04d06537d19b2c1,0xa4db41a65318ace0,0x9a09bc826fa0d228,0x7c16e6da27b9cc1a,0x5d05135d117dd658,0x21b34e6e86cdf617,0xebcdf4db4df65319,0xbe9ad336d3439fdb,0x6d81341872203258,0x34ee406c30599de2,0xf73855fdb026f20d,0x3bd059deec0e061c,0x880e660d395059ca,0xbb81a72a0b395743,0x6e80ddd5d01834c2,0x5bc03c455705919a,0xf00e5ed9a6838d8,0x6026b0c3ba822a79,0xae9ae8268a8f1d0d,0xc37d0eeb0df5d741,0x35d19c86fa1dd602,0x6838d86410d361be,0xc10df61be9a0d340,0x6f80d269ad306da6,0x830e4743b6c0e070,0x34e4616f5c167955,0xe472391340791079,0xd0834c25bcac25b0,0x59e557954427b1a0,0x3c08cf034e5612d8,0x2cf2abca8208381a,0x7220b383e734d37d,0x37d36d37d0690610,0x5906104177986bac,0x374d74068a629f9a,0x68209ae86d4059bb,0x39d15c85329a1b4,0x4371d750c0b8086,0xdd75d745374ee05c,0x6975d69ba0c2eba,0x297a7717702cd37d,0x34dd8d86026b8be1,0xdd4134527147cd35,0xd019a6ba03373a03,0xc6c26bba8a2e09a2,0x87ec6c26ba1b361b,0xea591b0c0407be91,0xbbc70d8bd9bd341a,0x80679a934d0efc1b,0x69aa104177906bac,0x3453141cd74d13fc,0xd827b820bbc88433,0x4d9aec0e77901074,0xa7b00750860b7dd7,0x5d018075753b81d7,0x75d74060165d75a6,0x9dc5ddcba08cdd37,0x934df4d34066ec6c,0x30135861dd41299a,0xe9aea36535d01a35,0x135d0d83b1b0df4d,0x9aa591b8c043a91b,0xb186c5ecde9a0d5a,0xcd49a6b4c1b69ab5] := by decide +kernel
theorem a14 : Q 112 [0x218467080e1e61e6,0x170b7ae1ebb4f981,0x8c5e313c2deb8bee,0x2cb80c58fe61e5e7,0x96f955c25b13bc4,0xe7e44bf111dc9785,0xce7e5ba7107c3ff0,0x180c070b01c2c070,0x301c2f979f2d3e55,0x7c816e69a5335d05,0x9ae82cd74566c203,0xf5dd01cef162f79,0xae9ae9a2bfba0336,0x175866b8beeb8cd9,0x2bca6682dd0594dd,0x84a60b01acca6c33,0x4f6e80ca61fbbb88,0x2dd018add1f7406e,0x80dd0182c2b77406,0x2b717dd01ba03740,0x60b021dd018ad66e,0x80c06c37406034db,0xa0305acc5e774a6e,0x94dd15dca73b7792,0x9b2ddd4a6283bba9,0x4dd7afddbd94ef6f,0x5f94f97afef73b8d,0xbd7ecb75b8f29ced,0xebf6e3ca6f5fceca,0x62bbd94c87b3c594,0xc86530594c877bc5,0x94ca73b2990f678b,0x29ceca60b29ceef6,0xef94ca73b2990f6,0x6e1794e773b6994c,0x173bd194e777b8d9,0x4f929cec0630fba0,0x301b0c5dfd487a90,0xf515bc878bd55629,0xfea0bd5b8fd64643,0x91b71e4355b71f23,0xc5b7be21fb71e0b6,0xe3f16435dc8c17a3,0x2182c878b05e8e76,0xb21e2c17eb9d879,0xe0b2590dbafc58c2,0xe0371c6dd3460f18,0x1f617fc5f78c317b,0xd8605e7177ce669a,0xeba2b3e7455fd20a,0x2f00b813fce711a2,0x67a129f2121c47f8,0x21bb2e0820387de5,0x3175cd173dd171ca,0x62dfe761c2db8b5f,0xa6cbf19be30eea2,0xd394c59f4a67ebe0,0x882af9996d30057a,0x1fe655a61e3b4c0,0x42e3b0e9d072e69b,0xb1a2cbc04d618775,0x5d353a03373a034,0x6a31d65c37d0e80e,0x1be9a683b4822591,0xb8c8225306e08bd9,0xbd341ab599534d69,0x836d356a69bb1a2c,0x7c04d61877504a66,0xba8d963a1b86fa1d,0xd61be9a083b48202,0xb237190446c37d82,0x1becde9a0d5acca9,0xa6b4c1b69ab534d3,0x41071b0c04d61877,0x504a66ba6c74370d,0xf43bac37d371ba43,0x7d13588d741c6c32,0x86a9bd822f61be9,0xa6b4c1b69a6814f0,0x1a4d35a60db4d061] := by decide +kernel
theorem a15 : Q 120 [0x1249252a473,0xb955a82d8789bdc8,0xd6a924866f48e772,0xabc7895aa52a9523,0x9605a1702d0a5340,0xbca8aeb685c4a141,0x6a32980d02f2b096,0xd0b8a4f123341a15,0x151e3594da65321a,0x2192492bb91b8ae4,0x922321920bc494da,0xd36488c9197c919,0x5c947144921a6c86,0x15f8ad6643041d15,0xdccd921a24345764,0x88c3f72182c860b1,0x58a28a1314514261,0x3199c51555492465,0xf1426284c5498aa9,0x6d5249318a298e91,0x40ff442623145555,0x2491187de292284f,0xe12fc90515270590,0x5920b05900195e0a,0x28ee0b05152720a2,0xc804160b05147705,0x1427037054293241,0x60b22160b209158a,0x8240c9e0a6050480,0x524260900901240,0x9049213049232381,0x40a05c6b5882491d,0x81412498c0096289,0x440ec0ba9007ba25,0x9010448243df082c,0x31f9ae9ae9b9d01e,0x3618e80e1be87463,0x786fa69a6ec6c301,0x35e6f0eea083b482,0x2591b0c822537b04,0x5ecde9a0d404fcca,0x9a6b4c1b69aa1c8e,0x872391340791079d,0x83ec25bc8c2deb8,0x36f303c8a223d0e8,0x70cf426f3a1079d0,0x83ef30bc8c2deb83,0x6f303c8c2debec6e,0x7034e541672a082,0xe069c1b059c1b34,0xd37d37d36d37d069,0x6105906134d74d7,0x4d74d74366f20369,0xbbacef166f22ff9a,0xe9ae9a2c3ba03361,0x74366faeea6fa533,0x44d7740653779298,0x93e0311dca6e4b9a,0x6b74065335ba0301,0xba1b01c2dd0dbbab,0xa1b01c2dd0d80e16,0xe80ddd5d0180c08f,0x7437cbcdd0180da6,0xeea0381ba03e43af] := by decide +kernel
theorem a16 : Q 128 [0x24924522a548e,0x372aadc5878915ae,0xd5ab14b148ac5238,0xdcaa17128548a954,0xaa5cb2a85c4a15dc,0x4072b58ec466173a,0x17149ec4668342ca,0x637442f58ec4675b,0x42e293d88cc7685c,0x527836eb4ddd510d,0x14514654618612da,0x22325b0e111acf36,0x888d125a38a30c30,0x96d109c22344272c,0xb082e12da2a38446,0x8a8c6af1a9f1198d,0x3f8a4c663b94c62b,0x79f2d3e5560b033c,0x1041061341365061,0x34137d04667b619b,0x6b72ee4782330469,0x704a609b28309a08,0xccdf41a4db41a4d0,0x4d941059b0826fa0,0x8ae1f99b6f2b3045,0x6531a3c1c4a609a7,0xb29b2ca63b04566f,0xa2b659a7be5666db,0xcaac11582d466fa2,0xbf99a7b36d34f62b,0x31d229148a4524b,0x6caa25161e26111a,0x252291433fa47438,0x679584b68947c789,0x84468944269148a1,0x9bd4ba1c2bcac25b,0x44a213c4c22344a2,0xbb4b2caa17128510,0x5d6550b8942ea416,0x982ca07dd1451465,0x46119c25b4507336,0x1c2236e1dc3f4506,0x8a2343e308ce12da,0x3e384468a0e5c61c,0x612da2138446884c,0x40f058aeb60b518a,0xd760b518afe67b69,0x9efb60b07bd248a4,0x91449696d9544a32,0x8fe26111a2522915,0x8ad0ecaa25131e26,0x119dd1294a0a07ff,0x23096d2db2a89444,0x789844689101d655,0xb8942e98bc16982,0x113a079d2c524a04,0xc3189090cfe92c52,0x80049219bd245d4b,0x2a92885589904da6,0x542819c62422614c,0x12488c1201200,0x922890282491182,0x41248cee0002954a,0x2412091682712880,0x624128944460501,0x44817028914a249] := by decide +kernel
theorem a17 : Q 136 [0x24928138be332121,0xc3d24521c1d240e5,0x89491490dff96a54,0x4aa5352112332101,0xee96814a33214526,0x36c1661a051596d,0xed86f7825294576,0xda312819462703,0xac0bd8103128194,0x6079402190052c0a,0x4aa4924a548e772a,0xb505b0f137b91ad5,0x2490dde91cee5578,0xf12b548160b52a05,0x82d665305ac0b42e,0x5a14a68179515d6,0xd0b894282d465301,0xa05e54575b42e2a3,0xc48cd068505a8f1a,0xca6d32990d10f6da,0xdd8104115ec45637,0x3830e44564b0457b,0x31b7f6386d7db020,0x83eea4187220cb99,0xd81c0fb8176fcc18,0x702c56b3065c6078,0x1653c08af02c115e,0xc4564b04578160fa,0x69ec1159a7b365c0,0xbc0b05a8d24b1492,0xdb2ab505b9df89bd,0xc8d6a86cfc46c748,0x6bf946b7496d9554,0xe25528160b59a041,0x7cac0b4282d47816,0x2b59a1502c16b02d,0xb816853416b2a85,0x5a8f126b5da177a,0x8ac1b510d125a28,0xa32cb0c3092d111c,0x28a28cb2c22355c2,0x892c43f47661bba3,0x92d15d92f370a3b,0x36e5e125e2e47c38,0xc33399a22311b8af,0xb6ccc2abd81041a7,0x230b0c1d0828f24b,0xc8e15e079041a753,0xbdce0e461051e49,0x799d81041a722c88,0xc1c8c24b05195579,0x110df021b7e541d8,0xc24b04778907d35a,0x609a34b9b2e035f2,0x2884c6d1661e5b14,0xa2b615ed26486c8,0x2a932b4cb638020c,0x6959ee7c0c2b628,0x14564614f14d2485] := by decide +kernel
theorem a18 : Q 144 [0x124,0x92502618c4849148,0x737496d32b12a313,0x12a94d4c428ccc42,0xa43bba4b69950bc6,0x312110d2d2214666,0x4824c0245229148a,0x496d9544a2c3c4c2,0x2344a4522872748e,0x87239584b6954427,0x8984469545069148,0xa1bbd4ba1c2bcac2,0x5b44a223c4c22344,0xa2bb486bfcb2a85c,0x4a144b759542e250,0xba905a60b280ef48,0xa4524a54b6caab71,0x61e2456bb56a05ac,0x7522b65a15109e66,0x199a17149a1cdd25,0xb65578f12ad4a507,0x119ea50b8a4f3233,0x6efd0aeacaa17128,0x5d482330595aa28a,0x28ca8c23384b68a0,0xe66c38446dc3b87e,0x8a0d14476fc6119c,0x25b47c7088d141cb,0x88d6f0e3096d109c,0x223442625782c575,0xb05a8c56bb05a8c5,0x7f33db4cf7db0581,0xce924921d9e04c31,0x890922925a44a8c4,0xc4a6a62146662152,0x5a6a62146662152d,0xa6542f18c4844390,0x49804924a11d7c75,0x74b6caa729c74f72,0x9f123a38e7e9bbf4,0x39ba450e3eb0e2fb,0x2a951bffc7891bdd,0xbbf4aa52ea46d765,0xa17328507fc0ff48,0x17857b2abc633f1e,0x27955a1cbc4a7595,0x42e250ba905db705,0x9406fa4928130c62,0x424393a4871f4a41,0x12486ef4a5999710,0xa36310a9240b5a44,0x28cddfc904da6562,0x7b9c626221c2981b,0x6ca2cc300b2b6876,0xc38be5209b407d99,0x500db32b9038115a,0x932a01b665209010,0xccaa4ee38c4a443] := by decide +kernel
theorem a19 : Q 152 [0x492291492db2a,0x9995878919a0d329,0x196669152a4b6caa,0x171285d28cc7c742,0xa213d2c24b42ca63,0x52a3902f2a85c4a1,0x4d05acaa16531e24,0xd6bb42ef4115836a,0x21a4a552a496d954,0xccac3c48cd0694b2,0x8f9ea552a4b6caa1,0x720653d8f8ea5c33,0x42ca6352a3902f2a,0x85c853416b2a8594,0xc78d685de822b052,0x145db6d8104119e9,0x4663df830e44664b,0x4667b1edf4b867b,0x60410467a5061c88,0x233d2ec0e0457816,0xc381608af02dd15,0xe0467b119869e08c,0xf6233258233358ef,0x6208acd3d822b34f,0x669ef02f4b298e59,0x71c719466331996e,0x5118f5f9b19a0c7a,0x71e7e51e5c78f971,0x94787198ccb7284c,0x67282e51582c565b,0x5a8c560b5189be2,0x63e233b1e2931a7e,0x26330bbf1498ade6,0x7b699ec17298cc69,0x2292290efe92da65,0x6214626215249286,0x4dff8c484914a41,0x129a98851998854b,0x4885199920930092,0x5a452c52db02ef7,0x2348e33348a1d3d2,0x5b605a717f26d6a8,0x16a5c0b158dce886,0x888f02e125a2182c,0x1074816082c57816,0x8860b95e058ad668,0x8653581688781688,0x781608ac115a21e8,0x456dc3e870e8fb60,0x41059cc828e641da,0xf78660def66cbc4c,0x22306f7cacf137b9,0x183cebded7b36f7b,0x306dc4dee460cbb3,0x8de241d7b7aff02d,0xc7e241dde241c0b7,0x1e6eccdddedd826e,0x582d86488d76e1f,0x92232473f2492596,0x51651249919283bd,0x8dbe488d12593232,0x4991db2370be5264,0x6893236e3c9dd928,0x93bbd9a3682d378b] := by decide +kernel
theorem a20 : Q 160 [0x68466dc3e870cf6c,0x820b389051c4838,0xd1980d6786608ccf,0x63d3e261118233e5,0x678919a0c1e70cf0,0xce1075ec167120a3,0x89070cddbde05b8f,0xc48cd060eee1270b,0xdf120e07537666e3,0xb7609ba59586488d,0x6e1f92232506492,0x4b2ca24a24da8381,0xe6c9418cd063db8f,0x3e488d1259283250,0x62364991a24a24a0,0xf59193bb25068938,0xecd1b654db85e914,0x8a4522925b655128,0xb0f13088d129148a,0xc523a1c33cac25b4,0x2a213c4c22342a26,0x348a4562a5d0e872,0xb096d0a884f13088,0xd0a898d2c86cfcaa,0x171285356550b894,0x2ea416982ca04dd2,0x2914924b6caa6656,0x1e2466834c8329ee,0x66a5d28cc7cf42a2,0x13d2c33342ca6352,0xa4b6caa17128552a,0x39639542e250a6e2,0xb2a8594c7890da0d,0xbbd04660dab5451,0x4519518467096d14,0x1ccd87088db8770f,0xd141a28e32c23384,0xb6898e111a26305c,0xb082c6c784b6884e,0x111a21301e233b1e,0x29319a0f1498afe6,0x7b699efb60b04bd2,0x49243f7c09863121,0x24524b4885189881,0x452c3cbc42ac8c42,0xa594cac428c4c42a,0x5b4ca85e31890886,0xa442884c98049248,0x7e74b6caa66573bf,0x123341a654a9158a,0xc3ebecaa16531e24,0x667342832a974a33,0x1e3d0ba542ca6348,0xad857955e3c4a1f7,0xcd133d6550b298f1,0x308ed0bbd05e6706,0xd4093ed945986016,0x56d0ed87d7ca4111,0xb2ec0c2b4b811e1e,0x657030ccaedb2c0b,0x9045949951199010,0xccaa4ee38c4a443] := by decide +kernel
theorem a21 : Q 168 [0x1b6d,0xb0381c0d39185c5f,0x59e55791d0a24bd,0x91c6e06185e79506,0x1caa213d0e37030c,0xb8187d558381c0d3,0x91059d89a287e046,0x66fa6d2f7a0d20c2,0xb20c2892d145196,0x51fde185c25b8512,0x5a28ca8c28c2892e,0x125a223141d13da3,0xa30ccd15d80c070,0xe3092f181c24b25c,0x2232dc24b8497b6d,0xec0820b39185860,0xa3c92f220ed8660e,0x1bdc167955e24147,0x1308cee0e461d810,0x7d059f5e791051c8,0xd25b07230ccc4ffc,0xb389051c48217fe,0x6d35a66cb820706,0x13722884e4924927,0xb29f5873d0d8fef2,0x900ca6493df5e729,0x9eca692dc924f652,0x2d949b209ef27b19,0x63194baecf67a2d9,0xe9bec06184b69250,0x2618c48492491904,0x49248c82482252a5,0x8e06656214626217,0x2995885189885853,0x124922914b6caad,0x416c3c4dee46b549,0x22914b6caa571295,0x48a05a40b0416b52,0x85cca1502d63a915,0xfcd0a884f330aad0,0xa0b5194c16b1ad0b,0x88685d4822b05944,0x31451451426dcfb8,0x3e284c51550d924a,0xec5145098a131455,0x712491426284c514,0xd62a2a3145518a93,0x35bcc551a2a3119a,0xc505a8c5218ad252,0xa4524b6d28cd0691,0x96669152a4b6d2a6,0x74a99065e496a5d2,0x8cc7bf4ca223d2c2,0x4b4cca15fa951c81,0x7816887816886682,0xd6955b2b0f4a6b4d,0xab702c115822b443] := by decide +kernel
theorem a22 : Q 176 [0x45,0x145196584464b851,0x4519518518496888,0xe1449629fa27b461,0x25a2bb851d980e12,0x5e30387184964b44,0x46238c1d24922914,0xb1b9556e2c3c48ad,0x76ad49629158ac6e,0x550b8942a452294b,0x96550b8942ba0348,0xe561b1a17149e246,0x68342a2137563951,0x9d8d0b8942e293c1,0xb75a6eea88608208,0x26826ca0c26826fa,0xc3cb0cdb4070306,0x1041741365061361,0x4df41879799b686,0xe060c26826ca0a26,0x820b37d06936d069,0x74060a2e8a6e09a1,0xb7596eea08acdf61,0x799bcf2b336de556,0xc2884cdf4575b37,0x936d3791582ae924,0x5229148a24b4b6ca,0xa25181df13088d12,0x9148a452296d9542,0xe250aa552e850e0f,0x9584b68944278984,0x46894464752a9743,0x8579584b68944478,0x98446894426293ad,0xe342e1da17520b4c,0x165029e8a28a24b9,0x5186184b6888c96f,0x2bc22359e6d111a2,0x8e28c30c25b44270,0x88d109cb2c2407c2,0x5b4447088d1191c5,0x1fc467e3c526331d,0xe293e5e7cb4f955f,0x20a3a49248a95238,0xdcaab71747f122b5,0xdab5100e92456291,0xc6e550b8942a4a55,0x2e59ee742ec50ae8,0xd6550b8a4f12334,0x1a1700dd15e54676,0x342e293c48cd0685,0xc527836e80ddd500,0xc104104d04d06136,0x105137d061e5c5f3,0x6d01c0c18411ffc1,0x741341865361051e,0x4966fa0d26da0d26,0x826826c2082cdf41,0x359b6826b74060ba,0x37713436e86ddd4,0x10d9be9bcf2f336d,0xe5566f26fa2b799b,0xccaab36d84466f20,0xb59a49248a5b6551,0x28b8bf8984468948,0xa45100e811fff646,0x111a52e437fea617,0xb9d139944a2634b6,0x15ea612da2732894,0x57628bade342e1da,0x17520bb8e0b2813f] := by decide +kernel
theorem a23 : Q 184 [0x1965966d66,0xd31b91ee27b22396,0x1959edb2c80f5b4c,0x6c84e586511b3690,0xed31b21394872b24,0x35190d26032182c8,0x6a3e5e64359ca231,0x182c97ce4743b6c0,0xe07030f2abc8e44d,0x1e44186125e4612,0x5830f2b3c8a223d8,0xdc0c32830e461717,0xc187db5e441c0e04,0x6791061d89a2bfe0,0x4666b0cd4dec4184,0x184184184184185d,0x9d8309bcf2b3059e,0x5566f2038d82cc22,0x3379079041741379,0x199b682cf2ab3650,0xd8fee0b268268268,0x26da0b26ca0b2683,0xcba2bb826eaeeaee,0x20ea6ba6ea6f26e2,0x6f269a0c30b0d911,0xb223d716c88f959b,0x2ab9496caad96756,0x6d55a0e565572b36,0xb36b32b32b2abd45,0x6f671d65d71e65b6,0x14dfacd341d01358,0x61dd41299b8d863a,0x1b86fa1dd61bee37,0x1aa437d135981d20,0x86e80fb04de9a68a,0x8fa034c37d06db37,0xb0d069a6ba6ba6bb,0x29b0ba6ba1b37901,0xc30eeeb3bc59bc90,0x3e6ba6c2ee26c2e9,0xae86cdf5dd4df4a6,0x68aca729b2ba5329,0xb2cd35ba73299add,0x7456e86cf70b7436,0xeeae86c56163ba03,0x7466e86c67637436,0x385bba80e06e86f,0x149ba1b7406eeae8,0xd6db43166180594,0xb24481f535332a01,0x662176205f6932a0,0x1666d01a60995041,0x7406959100b2b62,0x2b3c824c3234d074,0x4d618775052754c,0x1b86fa1dd6214817,0xc69aec86fa1dd603,0xa410d90434de7406,0x986fa0db66f61a0d] := by decide +kernel
theorem a24 : Q 192 [0x924b18130c62424a,0x411248c824826066,0x5621462621714e65,0x42d4624220be14c0,0x49248a452c6e555b,0x8c2ff8915aed5a88,0x274b148a58dd8a17,0x628548a452cb3dce,0xadd8a193d62b1740,0x6e8cf623341bab62,0x85d8a1706dd01bba,0xa018208209a09a09,0xb08309be830f2c33,0x6d01c0c184105d04,0xd06136106137d069,0x36d06934d36104d8,0x41059be826b36d04,0xd6eba8ba03771743,0x6e86ddd5d0d9be8a,0xde66f26da6f20b05,0xbcdf4575b379e5a6,0x6dbcaacde416b3db,0x6d8d04187220c3ca,0xaf43b60619418722,0xc391d81c0c39106,0x1c8830e45dc080f6,0x2080f00c101e019b,0xc9bc9bc9bc830c33,0x3d2caab0618497a5,0x97b60f208209bc8c,0xcdb41b4d941b4d07,0x904134137906136d,0x59365059341e4a6,0x9b3b0456690c164,0xd0582c9a0ba43740,0x6e82dd019aef26db,0xcaac1198ce566cbc,0x92c1198cdc273790,0x4660c30b0d955b2c,0xb36aad072db2b2ab,0x659b59b556c88e56,0x6565564366dc5b2b,0xb05b32b20b01cbaa,0xae5258ce57292d94,0x1c29bf5edb43b020,0x8381a7230b0c1679,0x55e4761f5c1c38b8,0x391841a7979e5416,0x72b096f604115ca0,0xe46199834e441672,0x2ee0455fc0d39505,0x9ca9be9ad336d341,0x5f069d2caee382cc,0x223d2a492495c6c6,0x91c0e953394aa549,0x255520c36e452495,0x4ae5a54ce4954aba,0xb00d10f224df4de7,0x22c9b09b919446ad] := by decide +kernel
theorem a25 : Q 200 [0x3,0x6c8e876070381a76,0x22b6182cecdc2fd8,0xe446733d0ec43be0,0x4672e069ca8afc60,0xb3ed2f2b91c0b299,0x10fa506915b2f02e,0x19982cf2abc0b058,0x2fe0e158233c0d39,0x5059ca94c5bfc08a,0xca6cb298ef02c1a4,0x1158ada60b22b1d8,0x22b000a484c12002,0x412490fe02481205,0x2426050492083709,0x14890481412284c0,0xa05d48061d124803,0xefa0397a2514180c,0x821a4502d128a0c1,0x22d3841624924272,0x3899223249649471,0x4495d921341b83e4,0x84c92486f251c514,0x192bb2426484c86a,0x32198c56f32182fe,0x8a0c46c90d121a28,0x32459f2182c860b1,0x5a4924a548e37622,0xb5da217d2451c6ec,0x55bb156a4a548e59,0x86add8a195dd5b15,0xaec56b806e8cf630,0x92d6b8c2ffb119a6,0xd6a8a0f00dd01ba0,0x3403c42bed0c20ba,0xb389051c483857b,0x619e841c0b389051,0xc48385653c090f12,0x82f120e15833b29,0x9ec167955e2456bb,0x513dccf130aec1e,0x742090ca73b2982f,0x4ec129ec71619242,0x792488c46cea8928,0x92bb2492506488d9,0x2512512576432416,0x4a24aed9c590fb68,0x92c95da24b24460b,0x9da243c536e47a49,0x2c528130c6242496,0x205e656214626215,0x2491532b0442a4a5,0x4a5491c43bcca856,0x8c484437c826d32b,0x10a31310b1a60249,0x10ce9258dcaa6190,0xbec3c490ae427a1d,0xa58a48e390e3f951,0x5b2d0b8942e29348,0x84745247199e20ff,0x2abc789441bbab2a,0x85c4a170abeee550,0xa413c02f890bfc76,0x85c1b75a6eea8177] := by decide +kernel
theorem a26 : Q 208 [0x8a28a38a30c30,0x96d11192de578446,0xb3cda223451c5186,0x184b6884e111a213,0x947ef847671d5e12,0xdaad96884e111a21,0x3258cce303871e33,0xb1e2cb19a0f10b5f,0x979f2d3e557c833f,0x92392c91da122fd4,0xc8acde38048b7489,0xdb43b03166f1c02c,0xad8d064ca80599b4,0x69826541041d01a,0x564402cad8c824c3,0x249149148a24b4b6,0xc8c22348a2885f5a,0x1d9144a2e2fe4614,0xda2529721d3f230b,0xd139144a232fa95,0x4ba1c2bc8c33344a,0x223c8c24b44a2bb1,0x7bd6747d30f26d05,0x9f9c5f05860a6d03,0x1fa18710af81e410,0x59c4c223051e4978,0x9076c33070e8e0b3,0xcaaf120a38984460,0xe870cf0cc1e41d98,0x2cf2abc8c24b051e,0x4979187d60f39184,0x8af179f02fd7e241,0xc1f120e05966b4c,0xd08bf041e09b9145,0x86488c464909e4b2,0xab65124468924928,0x36491cfd12592892,0x2325064a0d955b2e,0x17a24b4496892c90,0x988c8a7177c90dfc,0x94490a7c26746d45,0x372349252c098631,0x21245249108fa442,0x8c4c494a0a995885,0x189885494cac110a,0x94b888f995099189,0x8862ebc88518991,0xa60249148a496072,0xa9995878919a0d32,0x91966691494a8ac0,0xe550b8942a454a6f,0x2a5ca8cec6854427,0x8985068594c6a559,0x2f2a85c4a14d173,0xd6550b298f13088d,0xbbd35a66da886b6,0xd889f8b30c02ca59,0x1db107f8115c9950,0xb31643bb912ea6a,0x566f1c02ca40c3ed,0xa034c132a0911f81,0x19c0695bc6016560,0x58b8f20936698c4e] := by decide +kernel
theorem a27 : Q 216 [0x36db604,0x184187220d391858,0x60b3caaf23b6c083,0x830e441a7520b3a,0x9d81c0c391069ca8,0x2ce55dc080f62086,0xf2a0eb9537d37936,0xd37906984b7a5955,0x60b3088f4b2f6c91,0x1924922324965945,0x11192dc3f44464bc,0xd921324924965945,0x109a2232426492c9,0x2892888c9098c6e4,0x8cc945064a4f9e51,0x11daf34426130410,0x4174134187936106,0x1e48c734360c3cb0,0xcdd4078b06104174,0x134184d84184df41,0xa4db41a4d34d8413,0x610417caccdf4135,0x9b6826b75d45d01b,0xb8ba1b7436eeae86,0xcdf456f337936d37,0x905835e6fa2bad9b,0xcf2d336de5566f20,0xb59db6ebaeb8bb75,0xb6078a22325b7bf8,0x88f479bb4268ebad,0xbadb0a3888ed0990,0xc87a90e12d90f111,0x90c27aeb8e293c50,0x7aa4f1e7155eaf34,0x4261334d74d74d87,0x976536101918ee9a,0xe86cde4070c3bbac,0xef166f245f9ae9ae,0xe26c2e9ae86cdf5d,0xd4df4a668add94a6,0xb74a653659a6b74,0x65335bae8add0d9,0xee16e86ddd5d0d8a,0xe16e80dd19ba1b19,0xd8dd0180da6eea03,0x81ba03c606e86dd0,0x1bbaba03b6dd75d6,0xd81eb8bb718496b3,0x6d9f111e8f37696c,0x8b7b75b75b79b711,0x1da5b21dba90cf64,0x3c4464309ebae3ae,0x303d5278f32bc557,0xabce12592f430918,0xfb6d81879c0fb958,0x4b60dbcc0f2bb6c6,0xc3ce07dc8c2deb83,0x6f303c8ec6e0703e,0xe541b72a0820e069,0xc1b059c1b34d37d3,0x7d36d37d07d06106,0xd0614924b6caa251,0x61e26111a25228a2,0x19d6876550a884f1,0x3088d0a90fcf90eb,0xf9584b685c4a1510,0x9a954ba1c44fe561,0x2da25111e26111a2,0x5121fc60f59542e2,0x50ba905a60b281a7] := by decide +kernel
theorem a28 : Q 224 [0xd35d35d35d35d,0xe4d8406483ba680d,0xdd4de48ff35d35d3,0x5e9f74066c2e9aee,0xa6fa533416e80ca6,0xef2531580d665335,0xdd4a66b74060b745,0x6ebbaba1b01c2dd0,0xde2eba0301817eef,0x2e80dd0180c8f774,0x361bdb6c33d08268,0x381c2b049d8ed867,0xa174d070381272b8,0x578560e070381270,0xa086cf70bc33059e,0x5578515a4dd0182c,0x174560b2e8a2b498,0x21b3582090cd6086,0xc3608208269a6826,0x827b3790613daccd,0x44119820ba69a09a,0x9bc8309a882efb9,0xa09a09a09a7b0456,0x68cc125d1582e80c,0xf66e2ee27b959a1b,0x359a6f269ecd059a,0xcdd43669ecf70b34,0xd74d74666c2e9ae9,0xae9a0374937923bc,0xd748e736174d74d7,0x4df5d24df4a62b36,0x1299a2b74a65335d,0x24a62ba0301c0dd1,0x9ba03e556e8a0349,0xbae8add019edd01b,0xa280d26e86cd6eba,0x4335ba1b0d9a6ba6,0xba3336177936174d,0x74d01ba49bc91be6,0xba0336174066c2e9,0xae9ae926fa53159a,0x2b299ecd15ba5329,0x9ae925315d01ba2b,0x74f6e80dd01ba2b7,0x4f6e80dd01f22374,0x366b75d219add0d8,0x6e184670f30f30f3,0xacf911c24b235e1,0x1c3cc3cc3c88e12,0xd9ec57c8acf70f22,0x31584c062b3d80f9,0x8592f9e566b3e617,0xb35c26b0d9ac366,0xb8d86cd61b5990e1,0x233c36030df21b35,0xc3cc26b359acd66b,0x3590cd66b359acd7,0xcaccd6b33592c97c,0xacd669248a29148a,0x24b4b6caa25181df,0x13088d129229148a,0x5b6550b8942a52e4,0x3bfe5612da171285,0x4426a552e870af2b,0x96d12888f13088d,0x128aec63f59542e2,0x50ba905a60b281b7] := by decide +kernel
theorem a29 : Q 232 [0x4104134,0x1341341e4de41879,0x599a8830820ba09a,0x830f26a20c26826,0x8268269ec1159a88,0x24ba09ae9bcba4c7,0x9b2ba4f22337d359,0xa6f26f2682cd66db,0xe9bcf2f3d0e876d8,0x1c0e074209391d09,0x30e4bfe84d01e841,0x87955e84147911e5,0x612de25df1b81d08,0x30f20a39584b60e0,0x7038167126e04df4,0x184d16109834a208,0x30c20d34e8743b43,0xb0381c0e84167238,0x57a13407a1079d08,0x3ce8712df8dc0e84,0x1d0830f223070381,0xc0b39bc737026830,0x9bec25b069441061,0x841a690410412982,0x6f20c26826827b34,0x904660825304d3d8,0x309a09a09a483494,0xc567b34134134904,0x52982694cdb4a629,0xecc66f208acd3d82,0x33349e44608a2b51,0x9be9acd34866b37d,0xf76d0e8760410703,0x856093b1c4b38cc9,0x5fd0e255f1a08381,0xc093950457cacf0a,0xc13de84115f2b3c2,0x8acc653159ec1c2b,0x7024e14d05e04d1,0x582c9a28acc60fa6,0xb041219ac1f7ddb4,0x3a1da1070381c2b0,0x49d8e253c664a3e8,0x7127f8a781d88381,0x272a5324df0ac1a4,0xf733d082cf223c28,0xad460e15822be41c,0x33059c28ad4653c0,0x94c164a628ad460d,0x26b041219ac1a690,0x41041b4d04d04d04,0xf66f20c27b599a88,0x2330492f04a609a0,0x9a09a7b061351059,0x341341045769a882,0x894c134a669eca64,0x939ec91f34f65324,0xf62337d359a6f269,0xecd059acdb7d34f6,0x7bf9eda1d0ed0838,0x1c0e15824ec7122f,0xa1c487e29e070381,0x27378e09ef0ac1e7,0xac13de841c0e158,0x3a10457c88ca7812,0x982c94c51584c135,0x9ac104866b04d66b] := by decide +kernel
theorem a30 : Q 240 [0x6874,0x3857a1079d083ce8,0x41b7955e16109edb,0x1b0f20e841d0824f,0x223c8ec6e0703812,0x72a0820e07024e14,0xd34d34164d161318,0x3e86c10750d83efb,0xc22b84f70f2b387,0x925c24b27be101c3,0xcc3cc3c92e18c1cf,0x62be4567b879258a,0xd7603159ec07cacc,0x70359e6f999ccf9,0xe566b3e566b3db6c,0x33d093fe4fb8381c,0xe27bc127378fa18,0x49bf26df024cfe07,0x12ee0939525bddf7,0x712ae0e24fc124b,0xf024e1490f09827b,0x279c9df079c4eb8a,0xc9cf04f7a1049e44,0x79bc715938e47fe0,0x48ef059237c5235c,0x260d2882084de467,0x834d3a1d0edb0381,0xc0e8412722680f42,0xf3a1079d0824f22,0x3c2c213d0c26e070,0x381272a0e0703812,0x70a6e04d05934584,0x260d21b041d4360d,0x349a6ba6ba6bbc9b,0xba6ba680dd24de4,0x9bf26dcd361e5d35,0xd35d24df4a6694cf,0x668add2994cd7492,0x98aebaebaeeae8a0,0x349ba037466ef2e8,0x6c064d7ba4f22374,0x3603269dd0de2eba,0x301ba1b0de8743b,0x6c0e0703a1049c8e,0x15e841e7420f3a10,0x6de557858427b1b0,0xf20e07024e541041,0xc0e049c29a69a682,0xc9a2c2130690d820,0xea1b069a4104104d,0x4d04de4184d0793,0x590610499f05d041,0x8653413590693413,0x4137904566826b20,0xaae82e80dd019ae9,0xb6baaf25b37d94d3,0x79e4de4de4de7926,0x5cdf7dd0e876d81c,0xe07420b391c2bd0,0x9a03d0834f2f3d08,0x2cf223cac213d8dc,0xc3283a1059cac25,0xb0703b10702ce54d,0x7a7f02682c9bec25,0xb069441061841a69] := by decide +kernel
theorem a31 : Q 248 [0x83c820,0x9a09bc8309a09a0f,0x26920c2094ae0ba0,0x9a0c2683c9a4f223,0x6134134f60c2682,0x68269208ae80c119,0xba09ae9b6ba2f263,0x3793793793790618,0x4b66fb29a6f3c9be,0xfa08208309a09bc8,0x309a09a09ecd2411,0x982527825304d3d8,0x309a09a09a48349a,0x9a09ecd061349e4,0x4608acd3d822b298,0x2694cd3d94c53d98,0xcde4d3d9a7b37904,0x562b099be9acd348,0x66b37df76d0e8768,0x41c08bb107038578,0x77a1c523e29e045d,0x88381c09ef0ac115,0x9ecc60f385609ef4,0x20e04578584260e1,0x583a1299ac175bc2,0x94f025305964d35d,0x35d199b0bbc9b080,0xca3f74d74d01bba9,0xbc946e6ba0336174,0x66c2e9ae9aeea6b,0xbee53159a2b299ec,0xa62b74a65335d019,0x4cd6e80dd15ba7b7,0x406eebcaadd0180c,0xa0f7406e9edd3dba,0x374060349ba1bc5,0xd740603003dd0d86,0xe184670f30945fcc,0x3cc2b3e557092ca2,0x784070f30f30f2ab,0x85df73d8af9159ee,0x1e5662bad80c567b,0x180ca0f59c4f985,0x92c67cacd66003f3,0xb859a6ba6ba3336,0x177936174537974d,0x74d01943e6ba0336,0x174066c2e8a6fae9,0xae9a53159a2b299e,0xcd1594c534574a65,0x335d0180e16e80dd,0x15ba7b7406e80c06,0x507ba28cc26e80dd,0x15ba7b7406eebac3,0x8ce1e61e4c7092f,0x9879856650bc2038,0x7931c25be61e613d,0x8acf6638427c8acf,0x7080ca0f95b6fe03,0x159ec07caad578a0,0x7d09a03d083ce841,0xe742093c88f2b096,0xf430ed08381c0e84,0x12723b1b81c0e049,0xcac25b070381c093,0x853702682c9a2c21,0x3069441061841a69] := by decide +kernel
theorem a32 : Q 256 [0x6db1b81a7220,0xe0743b1b81a72a0e,0x7020834ea41c0e3,0x7d94b79534d34d05,0x96796e9f97db74ee,0xb01a2f9241f9c9f2,0xd3374344c0c05d07,0x439b82edb39a2c8f,0xfc99cda73020ba0c,0x37d8845010448814,0x6034c40d399af4f9,0xa7375b66a2cd7a7c,0xd399ad334a778369,0xb030174129be483b,0xc1b6c7652fa2c8ef,0xe5b4cdda02694efa,0x406ed21a6c345995,0x37020db61bec01d1,0xdbafb1db6dd1dba8,0xb748e77796eb4c10,0x4d04d04d1414796f,0x5cd04d07929bc134,0x134505534134165d,0x7174504535d7413,0x7de4b668a69b89b2,0x8ccd379f4c66c26c,0xb89a031d8edf63b6,0xd80d1603299c07cb,0x1b4cd35d35d35d2,0x4de5d35d3406ef26,0xc252f9ae9ae926da,0xe9ae9b2ba0336129,0x9a6b2992692e94ca,0x66bbc94c56e80c07,0x374975d35ba0335,0xbae8acd6e80d141b,0xbc80de6e8cc56e80,0xdde406b374060304,0x107907020e041741,0x34a57c6820e05df7,0x4134a4fc09a0e04,0xa4734d04d3de0613,0x7022b34104de7022,0xb28df144f81287c1,0x285d2041005c1051] := by decide +kernel
theorem a33 : Q 264 [0x1252c492512a8dc,0x922b3e25a2552470,0x382d72030ef60f36,0xf0ef144e7345ee5e,0x69a49229548e456b,0xe59628acf49548ba,0xb2cb2c72c724752b,0x1d4ac70cd4aeacee,0x250ac763bc18add6,0x2b1d9cf862be58ad,0xa6aaaaab4ab6a254,0xbaaafaad2ada8d21,0xba552adc37efb6f3,0x688e555ba7eab7db,0xa7eeb81c65eabc98,0x48ed3451c5119a25,0x4bc24b44ac747946,0x146144678c388cd1,0xe7119f30a0e559a6,0xd37d34dd4dc74359,0xdcd66c39248ac555,0x2dc8ac81158f1556,0x7b253022afe45645,0x7155f2532994c155,0x4986523202a3c129,0x91db38365b6c8ece,0x68b679611fb4d2a9,0x1492c91cb2452303,0x7c1fe9507d48e469,0x2da45157e8159239,0x1872cb205604a87c,0x4a84770e0e16f3c7,0x6db39a2e1e5c3e3d,0xb6a41c55b8381c33,0x59c88cc978aafce,0xe07038167220e198,0x3b2b4bb8174165d2,0xa9c6654f828e059d,0x89ec763bc19edd67,0x3e19ef967b699ec7,0x60826826aa0a3c95,0x2e683c9a09a0f254,0x7826fa0a26826826,0x82543bb882abaee2,0x6bae826f3ebccd94,0xd371361199b0f268,0xc763b7d8edb6032,0x9fc068b01f2c06d3] := by decide +kernel
theorem a34 : Q 272 [0x371b0d4583e40c0,0x4105d873705db673,0x787ca3739e4da792,0x80cce961ee960eea,0x80c894ce8aee9a93,0x52aeacec828268ce,0x3ae9b014e8298ec7,0x6fb29baca6f0f94c,0x76533994f265369a,0xaaaaafa5b56956d4,0x5bd7555f55a55b51,0xa4374aa57786fdf6,0xde6d8556e9faadf6,0xe9fbae06f0faaf26,0x12bb4c105d04dc41,0x44db414796f5cdc4,0x12bfc137905136d0,0x5134134177107175,0x977535d741379371,0x34666f26f268ccd9,0x4de4dd4d01b8dc6e,0x67a6ea603fd80dc6,0x3b980d8724f6492,0x2a57fc927b241642,0xbde48ac9058573c8,0xac94c82c94c90360,0x19049014de01cc38,0x2e1b60e61e1f0731,0x93093da7014a2051,0x4181fde6f80cf50,0x2a882c055067a095,0xee0a10104d4a0056,0xcc81059069ccdc,0x19ade78edd66bc3e,0x69ccdc99be39b0ce,0x95dee805de4ae777,0x1d8274991dc0b,0xa0164d743601ce84,0x49ae95be83a531d8,0xedf6537594de1f29,0x9cca79329b4ca63b,0x4925ea472ca5492a,0x913565922b5d539d,0xcb234d34dc492337,0x4fc66fb74fdd6332,0x8bc067319e4c66d3] := by decide +kernel
theorem a35 : Q 280 [0xdb607,0x22e941c0e19ece9,0xa08ba5074a0e0742,0x8bc98f0a0e073a1,0xbc6c7857702e82cb,0x27b1d8edf67b6d9c,0xd167b251cf7cb3db,0x4f6862db1b011602,0xb680d31022830115,0x2b44ac0016efc17,0xc9c12cdc16efdbbf,0x71fc124fc16f9c17,0x6dc1d0d75dd21bb0,0x39d864763a1b9818,0xe86e614dc09a014c,0xe6737d94dd653459,0x4ce65324dca79329,0xb4c104107d341349,0x4666826827b3790,0x6104b3704a609a48,0x2c9a08ccd04d3d83,0x9ede273413d9b68,0xd7609269ec3609a,0xfa0c3e94c862bed,0x82494c134a669eca,0x63b34f68aecde6d3,0x19a0b059a7b3d9a7,0xb379856701f46041,0x741a48341c08da4c,0xc2573e2abc1a0c2,0x90268ecdc19aeb39,0xa2cd24bcde59ad33,0x5b7b03a0269a6e37,0x49b03a434d2b7e61,0x4d37dc09a69a1b98,0x53702680e8edd7d9,0x4dd6e965ee9cdd24,0x9dde5bad3db60702,0x2e441c0e87438dc0,0x8b95070381c08b85,0x7038d2c9e52a7f0,0xa6963f81341659e4,0x77ce0cf6eb2c5f87,0xc923fcbe1fcb4f6d,0x8d8703ee441c0e87,0x637034e441c0e041,0x4b0fd48381c6fb2,0x96f4a69a69a0b2cf,0x2e9ff2fb74fdd603,0x787f928ff9c9f2d3] := by decide +kernel
theorem a36 : Q 288 [0x1a2db1a01666069d,0x1a4606034a5b104,0xaf7455fc0002db78,0x306382db05bcf39a,0x2c125dc18c5c1771,0xf6da2db1ba022cca,0x8381db1a0c045995,0x703a4d12b000476,0xc4ce08ec16d9a8b,0x496707960b4f6d8,0x1c08ba50703867b1,0xa0822e541c0e7702,0x2e141c33071bee36,0x3c29b813416593d8,0xec76fb3db6c068b3,0xd92be7be59eda7a2,0xdb1b011603b025ab,0xcd81d12d8c4ac180,0x4e60b82e0968e09,0xccd39824ab83cb05,0xe67db6041045c883,0x81c33c5abe341045,0xca8381cee381170a,0xe19838df712de14,0xdd70268cc119d213,0x4660ca0c20ea09e,0xc763b7d9edd6737b,0x5cf65a79ef967b69,0x8208209a69a48233,0x3413413d9bc83082,0x5a382e9a6920b268,0x268269ec184f70fb,0x94cd60304d24124d,0x4f668208acf6e90,0xc57db049741609ae,0x9edd159acd3da283,0x3793daccd0582cde,0x4d3d9ecb3f34f66f,0x28196605d868b302,0x6833247030e04668,0xb074567cc08201a3,0xb37066bace68b34a,0x4f35b66f2cd69edb,0x45b6774045985056,0x76ce83011564415,0xb1076808b2256000,0x8ec1833c11d82db3,0x9a2c1253c1e582d3] := by decide +kernel
theorem a37 : Q 296 [0x2,0xdde0269b8d8e8b0d,0x741d8d19c04b6f86,0xfb21a2c341a5b380,0xe8edd6d8edf6ea2d,0xd1dba4dbbb9375a6,0x814016ce00,0xda420000e82800,0x6fbc98c2b6d06dbc,0x84311de2fb1db6f1,0x2d7f14580c9afc79,0x724924162b20d0c9,0x3d9058ac83490582,0xc80c9efa5b82c80d,0x94ca4120c2190753,0x9eafb1db6f5787f5,0x39ebcbe5a6083ccc,0x830d16604136648,0xe061c99062561a08,0x201a3b35b66bece6,0x8b34a5734766f2cd,0x69833020c35580e0,0x4d9b06702339a986,0xa009a3b35b66bedd,0x459a4cf9bcb34766,0xb4f6809a6e3641b6,0x921becc29b81361b,0xecc080e9cdd7d94d,0xb6e9cdd39ba4c7bb,0xcb75a7b6da18b6db,0x404580e808a30a0e,0x7020c0455910703,0xa07f5037c0011d83,0x8305fb7047673e18,0x24c383cb05a7b6d0,0x838117220e0743b1,0xb8117931e541c0e0,0x41045c88381c6bcd,0xf2c1ff853702682c,0xb3c8ef96f3c76db3,0x9a2f925ff9e5f2d3] := by decide +kernel
theorem a38 : Q 304 [0x45b62,0xdde022c076808b30,0x20830115644158b9,0xf0744ac0011d8383,0x5b608ece68b049f,0xf05d4705a7b6c6e0,0x45c88381d0ec6e04,0x5e4c795070381c08,0xb298f0a0e841f71b,0xeca5bc29b8134165,0x9e5bf7e5e171db6d,0xbf745f24fbf2ea3f,0x2d3db68425b1a016,0x503b005918104100,0xb2b220ad8838aff4,0x56380014d83d305b,0x770536e3a1824f78,0x37305860e0669203,0x3172f0e6e0b9cdb6,0x733993cfcb69ed30,0x38119e0749b437d9,0x8507038190180d30,0x104034e66b82e69c,0xca6db34e6693be6f,0x2cd69a48b9f4922d,0xbe6552985014caec,0x5cbccaaca0170ef6,0xf171f9b78767345,0xe275f34d2492cb2c,0xb152a48b7f595656,0x58a4eaca8cc26b12,0xcacb1ca8cd64e86f,0x549ace8ac763bc18,0xacb8715b6ce68b15,0x939e2b699b268083,0xa025bfc900ee2676,0xd8ed163b26ff26d3] := by decide +kernel
theorem a39 : Q 312 [0x92,0x482c1452dc92005e,0x7c14582c8ac11590,0x59050cc82c162b15,0x4846410625bbf25,0xf2724bb725bbf25c,0x7f6756143b2c0029,0xcb14481594986,0x400020890a800216,0x903244815949a059,0x4c8a656dbe57fbe5,0x758adc7f97562b65,0xca5e3924926324c6,0x492cb28e25dfa2bb,0x25264976e498c925,0x96516515d925b257,0x64aeed4992bb95d6,0x4fcc864a24a2bb25,0x4729ed15ddbf3457,0x76acd24962b03ca4,0x91a0e59338aad2c7,0x2c72d2ac70cd656e,0x38de71c6f38aac56,0xe371b80e2ba98aff,0x603718adc5f15dac,0x1684000040280c8,0x40001901250175ea,0x4a0151cd382e9b6,0x8e69168e7996a960,0xca58a0c8640,0x64008202b213c330,0x990c80ca0890ca05,0x1c50a5909cadb7ca,0xf53ca5d382e29f96,0x5cf15b2e57d3d249,0x2c0f396396292468,0x3a55962963965ae5,0x89b6f2235a519acb,0x115b6de3b7d8adb6,0x2b983c072478ac27,0x715c49fb6da18b6d,0xa022cd0116604106,0x22ac88381d12b00,0x4760e0c16d823b3,0x9a2c1281c1e582d3] := by decide +kernel
theorem a40 : Q 320 [0x9250a48,0x1482252c822fbd2d,0xb259108c0f482240,0xc9bdd3cdbbe4dea1,0x82f67e717f5ae482,0xc15509c92480181f,0x582aa139155606e,0x4a608ac162a2a4e0,0xb0594c5432099299,0x150cc85d7c106559,0x6dbd9c1b2603b2db,0x39a2d9d5852ecb49,0x2492d8579144e283,0xd8ab562924b2c8a2,0x7141e95338aad2b2,0xa4b1cb2289c57688,0x78ac712e9d658e45,0x138a0d32a9a0b05e,0x956b897ffb10457a,0x54447b1c4bf7006a,0x91a8b4048120905,0xf78b404901a86562,0x35588246a35588d5,0x62357420b02d369b,0xe982cbdf05a6c174,0x315bd9e0b747e492,0xb0514b7248017df,0x20a2c1645608ac82,0xc828664160b158a8,0x2423208312ddf92f,0x93925eb92ddf92e3,0xfb3ab0a3d9600148,0x658a240ac84c32,0x1044814001216,0x9448159498192240,0xac84d02ca64532b6,0xdf2bee5758ad172e,0xac56cb94be724924,0xc6498c9259651c4b,0xdf4446484c92f5c9,0x31924b2ca2ca2232,0x4264aec95dda9325,0x772ccc9f992a3319,0xc94494576484e53,0xda223b4c68aeed2d,0xea8eb6eb6e28979f,0x6f36c28e28ebae3a,0xe3af3ae3ae30acdb,0xef6fbdc072efea6d,0xf7d0d66f67ace177] := by decide +kernel
theorem a41 : Q 328 [0x2a000637a58a,0x240a498c12000104,0x48140240c50aa804,0xe19844814931a751,0x20c6744768e0d175,0xa28ba5eac56cb447,0x608268268268a0c3,0xcbeae683c9a0f262,0xf8268268a0d26826,0x82cba098aee8a08a,0x6bbcba09bef2f334,0x534de4d97934d971,0x18ec76fb1db6c06,0x8b01989e03e580da,0x72ca0b97195ca2be,0x4664b944661fcb8c,0xa0330bc6728ce572,0x88c172983e2b058a,0xe51992c16bb01e32,0xb19cad678e303958,0xac06339580d672bc,0xd8ce572b00004824,0x9311c001230fd120,0x5049209019081289,0x292130092446012,0x9108902921304824,0x911864186e9152a2,0x5111814909804e55,0x10052514be891492,0x13caaa0916800000,0x204c2f4c85412091,0xa824d198b55a8a0c,0x2b696c0005aca16a,0xb42a006c04132151,0x680d9be86c0f4368,0xd568a6d2d9befa92,0x4925b0cf22894577,0x9144a49258919e45,0x1291ad2cb2289c8a,0x252358349ad64512,0x893582ee45184f91,0x56a223059a532cd6,0xcd649ac366b0d9ac,0x366b0d983e432491,0x186c91186d90d9ac,0x94493588cd623358,0x8e4ef35a2233588c,0xd66b5d9acd6888cd,0x623359ad1119ac47,0xd6eb6924ca496c2,0xbc8a25141e451291,0x4925b645139144a4,0x6b4b12ce451291ac,0x164d6b2289450689,0x358253c8a305f22a,0xd444608ad14cb35b] := by decide +kernel
theorem a42 : Q 336 [0x2492482c,0x164a40d65325320b,0x590494c16909ca6,0x52b190582d2938ac,0xa440c814038da3bb,0x5ea7b4cc721be2f6,0xce9f6be9e0b65c00,0xcba20f40000800,0x33200090013841,0xea7422600da74226,0x32fd0ed60d3ad39,0xbea0df54b29b2d0e,0xe9a7da7da6d85f57,0x32de9f69f69b690d,0xd264bfa1b7998de1,0xbf7d79daabf6de60,0x6dd3b74eecfb74ee,0xb81b9bf03a5865ee,0x4bb2ceacdaab6718,0x5f5732bd9b59e4c9,0xf959d59323f1d4c7,0x7c59e6d55ca4bb71,0xe6569b4df4d37539,0x5feed76b95b0e492,0xb0514c724865b80,0x657c14582c8ac105,0x905142720a099058,0x28a138ac329c1219,0x90504c062f923b27,0x64b6c91d928ba5e,0xac32765c16532492,0x4948c64fc160b3d8,0x28b65324f64a5512,0x99159291253290cc,0xda3bb7076e0c76,0xdbb5176bbce18fb2,0xc514514515554c97,0x249323c5098a284c,0x5555245a426284d1,0x321c554549922b26,0x2b88c7623c188cc7,0xf5dbe2efa7bffe18,0xbb2c5145145155a5,0xe64da63b8a631451,0x55a49a45152788be,0x8a93b5062dbcaedb,0xbf6efdfef5dbad76,0xe3fc0dbe70c3df47] := by decide +kernel
theorem a43 : Q 344 [0x19000090,0x640640092019b446,0x332194cca05a4843,0x5401675323c2d2a6,0xe5e9ca67b82d3729,0x83e2b873e561a492,0x5b652e52a9525b65,0x9259642e429b2e26,0x43ac0e046633885c,0x6726f8add63393bc,0xf736f8cc34f1999f,0xe492492492cda8ca,0x67ba249283249259,0xb512512506484c46,0x4b24aed124951a0f,0x541998e63f928a0c,0x909e27b47533bd06,0x673a28319a0e4923,0xb2492492492432fe,0x41640dc920b2028d,0x40761f61d60c1708,0xb066f86f9ca6cb55,0x5555f55a4b6ada8b,0x7aeaabeab4aacab4,0xd34aac86fdf6df59,0x8556dd3aadd9f6e9,0xdd703737d573ab86,0x8ee4b820ba09ba82,0x6ea0c26e20a3cb7a,0xe66b826826f20999,0xe6f20a2682e83a9b,0xabba9a8bbaf24b74,0x137936dd5566f26d,0xbc88cdc4d3713793,0x7137901dadc07701,0xd375301c61e037b3,0xc076b01b0e49ec92,0x454cd792482c9159,0x24a6482c905124a6,0x41640dc8ac8a8064,0x82c90502029bc0ec,0x60c36c0ec22c41be,0x29619fb2e0b29924,0x924a46333e0b059e,0xc145b2992494c129,0x90592912532904c0,0xda3bb6747b707ab,0x6ed45daef3866ecb] := by decide +kernel
theorem a44 : Q 352 [0x4924160b24805b2,0x414549c164904828,0xa1382c82c8285641,0x7d31c164150a4834,0x96fdc9785c96d926,0x23928b6fddd47c59,0x60016800000d1f01,0x9003210048048,0x194ea00cd732bc0,0x926d74d36ee9368,0xc3f4e3b5dcd30e49,0x1d90592492490d2f,0x905920a81924a648,0x1b9240e81d8c1834,0x9c36c186e1161e3f,0x29b2c0b400482404,0x8347c004a050b41,0x209010405a2d5c9b,0x2a445a68411b8a6f,0x184fd36dbbe29bc6,0x876bb9e2c3924145,0x49c924801a3f20a2,0xc82c828264828a13,0x90516402d82c8ac1,0x5904053b923b25b,0x64bec91d928ba5ea,0xc35f658052c00269,0xa2e81268055a0828,0x100a48104ccf40a0,0x71a9b37a66f4dda9,0x9a6179ae336d66b0,0xe4920b15924009a2,0xf24162b24a609ec1,0x60b2532093d82cf7,0xd31c54333d9ecf45,0xb01ba8ef57d8edb7,0xa9a1faa2f5779c35,0x765c921b24901b24,0x9249ec82c9ec9248,0x11a80ec3ec36c184,0xe1160d070ef3bacb] := by decide +kernel
theorem a45 : Q 360 [0x124924924b2ca38,0x9abe888c909926ab,0x92492cb289a9e888,0xc909928326d25762,0xb75924a8d76435d9,0x2892bb4446484c16,0x7b44476fcd1418ac,0xb6924b1581e52491,0x341cb258acb1cb2d,0x70cd65acb8df4678,0xde4664b15b8dc6e0,0x38aea62bb980e862,0xb747c568b005a100,0x8003402803101,0x25052a09a0551cd3,0x82e9b68e6b26b879,0xfaf48b0000006524,0x50646214a9064001,0x2450640670405408,0xa85329ce57a7e539,0x8cdb72f0e17ebe54,0x5840a491a8e10b50,0x524882b243040e3,0x4fc1c8e39e775f37,0x9f9d7b266f0f78f2,0x2f6d810790703866,0xe19ec6820e071a7,0xe0e070381c0ec4de,0x6d11e06119e07627,0xb885c76fb3db6c06,0x69b9ee49f3dbdbe7,0xb45edb020836e441,0xc76c6820b3910703,0x81c0b3b507038de7,0x125eb4de75c09a33,0x6506107504f76b4,0xdf4cf75301d0cf76,0xb3ddacf6c39a2db4,0x6af20227b32ba7bb,0x9b0300291808196,0xd2c1c182de782e,0xb37860d2c1a583e3] := by decide +kernel
theorem a46 : Q 368 [0x2494a96d94b894,0x4ca23492db2c4a15,0x2db2c4a361cd351d,0x2165c0e6418d5c66,0x7319b79e3b758cf8,0x74bc98cfc63339a4,0x2250012c0235bf6,0x144366dbf43cf9b,0x79bcfdc30727bc78,0xe6333364b2381cb2,0x1990169520ae9962,0x4140ada504e60b82,0xe0bac1e19b930436,0xf05b609cc00c8246,0xa0048120906bf801,0x2405a19588d54a09,0xc8435588775086a,0xb02d369be982cd5f,0x5a6c174315dcc16,0xe8fc92482c92006b,0xfc828b05915801ad,0xf20b20aa5905922a,0x9105820a3127325,0xc1724d5724e64f0d,0x9d586cefd7c10000,0xd77905005924400b,0x35bd0424080080,0x4db7ac1a6f3d1a9e,0x9d5f5c3dab5e3492,0x4b6caa9712899446,0xa5496d96250a9659,0xb89429b8ac85971,0x285942781cc82331,0x9b6de337d8add633,0xe19ef56330b9c666,0xb38002a000962812,0x150000922400060a,0x824604a241281429,0x45b6f4658f45d68f,0xe5d58ae32745d5f] := by decide +kernel
theorem a47 : Q 376 [0x641,0x2000902591182432,0x49052824041007,0x50832b4a9b97a729,0xb3e0b4dcb4315dae,0x561a4925b6554b89,0x44ca2352a4b6cb12,0x854b2c85c4a14dc5,0x642cb8942ca13c08,0xcf3208cc66db78cd,0xf62b758cf867bd58,0xcc387199b4e49249,0x2492cb28ca6cfa22,0x324264a0c9249659,0x4494446484d07132,0x49649449254683d5,0x764a24a0c949a0f1,0x3ddbf3419b2e8a0c,0x664b005a84028002,0x100a06100a000904,0x4c1481008050226d,0xbd60d36d0ed70d41,0xbf9faf54b0001a81,0xa840f200001a0a00,0x6a021aa0b10b108d,0xc41716bc5af30f82,0xea60b8c3c176b01c,0x5ae0b945d2492c0f,0x39658a491a0e5932,0x96396591bef25b5a,0x519a0d1bcfa635a5,0xc50ae0bf82fe2971,0x5c78e2b737c066c7,0x8ae69715c37e9252,0xa4b2411296411afe,0x96d92c884ca096ce,0x3ce5fe6ddf38f50c,0x1b9e747f38d2094a,0x8044a410896590c4,0x8428436411211aee,0xa21b36df9bcfcfdb,0xe1dee18393de3c73] := by decide +kernel
theorem a48 : Q 384 [0x5,0x33a7739a0bbcba76,0xfc8e829d750a9d77,0x18e9ae9d3f9d05d8,0x2826bae9bb14c763,0xbc194dd6534594ce,0x5f298eca7cb29b4c,0x104189d6ffdd3b5c,0xd3b3c13b1e4343a8,0x1c63a65fc0454e9d,0x7e0a07190115d34d,0x8eab12cec1725a94,0xc763b7d94ceb7298,0xeca68b299bae536f,0x9ca6d3833a757ba6,0x82ef2753809d0705,0x15763ae8cc674174,0xd74e9f74120ec6ba,0x531d8ef06537594d,0x1653373ca7cb29b4,0xca63b34d74d74d74,0x66f2033a5dd35d3,0x406e80e767479bc9,0xd0e6ba6ba73f9a73,0xbba6ba69cdee8ecd,0x77dca669cce53397,0xcd3dba53299ae80c,0xa672bba030194fee,0x80dd7406e80c06eb,0xa037406030a9dd01,0x80cc4f7406e80c06,0xeba03740603011dd,0x180e567b393c07c,0x80f901f203e4e470,0x188ce3fcdf2deb9c,0x6e71780ce27019c3,0xe70b9c1e7039bfe8,0x337dcb66f79bce6e,0xf80cdd7373cf6031,0x19b8e130180cd8f0,0x1c2cd370180d5603,0x499b7e0385c91e03,0x1a0c06b336dc070,0xb85c924160b24803,0x7ff24160b2482416,0xb24828260b60b05,0x14414625bf725e17,0x25b64b7ee4b7eecb,0x7ee1c7b2c001bff0,0x901000320200,0x90190124100024da,0xe9a6ddd26d5ad50f,0x5ad30e00dff80240,0x82c13d10592200,0x8800152d379e8da,0xf4db54b5c3d4b5e3] := by decide +kernel
theorem a49 : Q 392 [0x10620510413d5cf4,0xf041379041379041,0x3451a20414602082,0xca7204d1d9b8335,0xbcf1db6cd459a73b,0x9bcb35a608310288,0x2e826830df602aa3,0x65064040059521b0,0x1560296065390268,0xecdc19b8375b66a2,0xcd387cd779cd698c,0x6c269a09bc8c09b2,0xe01d741ac8d8134d,0x34120ed29a6ba3b7,0x5f6536dba8b74e17,0x7796eb4dd1d820c4,0xa2b027a38279f9e,0x6e0826f20836d80a,0xa09bc82797834580,0x826caa0581051881,0xc69f8060b9204d1d,0x9b8335bcf1db6cd4,0x59a7079bcb343bf0,0x58f27403203,0x368069e4c61332aa,0xc03c7c000d328419,0x959004a8708329,0x90651dcb153cade7,0x8edb72a2ce6f381e,0x5e59a0ccebadeeba,0xc801d247558968e,0x8b0d14d75d35d828,0x2914c763b7d94db6,0x534594c765337bca,0x79329b4c10569816,0xffc1041e41041d20,0x4d2b7e022826f20,0x8269e2e083a40602,0xac045052c08305c9,0x1a3b35f669e1e537,0xc5cd399a6f39bcb3,0x5a692496c783e596,0x2a548eff40ecb224,0x1c4ef72a7d6c563b,0x119a745596390262,0xbd213591c50ac763,0xbc18aceef15be2e7,0x339bbe2b7c3c56d3] := by decide +kernel
theorem a50 : Q 400 [0xfbf04d061a2c0,0x5534134104106205,0x1061a2c0a480ab12,0xc0c172468ecd1d9b,0x831db6cd459a7279,0xbcb35a6082e826f2,0x9bc827d38268269,0xece0a2682682793b,0xa09e0ee9dce0a26b,0xae826f3c952e6f26,0x9bc9bcf269bcf2fa,0xb9b09bcf2680d369,0xbe9a6ea603fd80ce,0x9701dcc06d34516f,0x1d1e5bd74616f5d1,0x6f1dbc7e5bc78518,0x5175bdbff85bff3a,0xbd1e79e79861883d,0x37107f4d37538b1f,0xf76bb987aed30417,0x4137104d6414796f,0x5cdc413e7c134136,0xd0513413413d1dd0,0x7175904935d74137,0x9e4966da69b89bc8,0xccd379e5566c26f3,0x89a034da6fa69ba9,0x80ff603391c07730,0x1b0cd04fb73ebe23,0xe9dbc73e7c104d87,0xaf8b0d07979e3e81,0x3bfe1dbe2c3b1cea,0x774f9704f8f8e8a8,0x144d3e1dd3dfdd3d,0xdc13dbe151eac4b1,0x8bf05c90ec763bc1,0x8edb63b1d9cd1674,0x39c6f4be5878ed30,0x418816f1c1341868,0xb0114d04d0410640,0xa480ab12c0c17246,0x8ecd1d9afb74766a,0x2cd38bcde59ad304,0x18816f1c174186fb,0x114d051b2820e90,0x69202ac050288305,0xc91a7334e669cdd6,0xd9a7334e2737966b,0x4cd809a7b39a09bc,0x9a7af8268a09b283,0x23aec37d869a6e34,0xd829a69a69a6f38d,0x7476ebec76db7516,0xe9cfee8edde5bad3] := by decide +kernel
theorem a51 : Q 408 [0x350af429e1a818,0x827830174d427c19,0x22473705db673459,0xfdf9339b4e605097,0x4174186fb11b2c8,0x8059d21a0a02f01,0xa62045409a7335e9,0xf361ef75b66a2cd3,0xf9cd399ad3041881,0x441423c134186fb0,0x154d051b2826c345,0x868059d2405580a0,0x69065390269ccd39,0x9a731db6cd459a7e,0xf9aef39ad3981421,0xf60507f041064c0e,0x409a83bc04104d41,0xbe40410503883291,0x8147634766bd4e6a,0xce537c5cd3f5cd7,0x93cd7cbcd69c927b,0x24a5d924924920b2,0x49ec8a41648ac882,0x38340740ec3ec3ac,0x22c0ec64c1cca6cb,0x4134189d6ffdd41,0x7cd415c1413c190d,0xea0718ea08f0115,0xd379753a81f82ea0,0x718e8b0115d35d74,0xd8eab12cec1725a9,0x4c763b7d94d03729,0x8eca68b299f9e536,0xf9ca6d3041341341,0x345051e502f34134,0x1e5027407c134134,0x5055341405cd0597,0x41c5d403c114de5d,0x7500704df792d9a2,0x9a6e26ca3334de7d,0x499b09b2e2ab3406,0x7339becfff7580d1,0x6033f1c06df380de,0x6734d74d74d74d74,0x66f2033fddd3406,0xeeb3bc59bc9fde6b,0xa6ba69fcee80cd3f,0x7dd37d77537d299a,0x7ebba0329ba03299,0xf9e033f1ca66ba03,0x299add0180dd0d80,0xe16ebbaba1b01c2d,0xd0d80e16ebbaba03,0x1817ee86c070b74,0x6e80c06b374361b] := by decide +kernel
theorem a52 : Q 416 [0x4924924,0x562bea25e01449e7,0xb249298ac5449058,0x2c8ac17d49893d82,0x9b8c169a0934e9fd,0x477abd4e4375ea88,0xfeaf27eaf97885ec,0xb924f64888bbb249,0x24927b248807c927,0xb23b27b01a03a0e6,0x1f61d6116110f193,0x7329b2c00197440,0x88380008000c8040,0x9008810d700909,0xd411310ed60d3ad2,0x2d21fe9be729b2d0,0xee4925920b1543dc,0xb720350ef8873c92,0xb15910df124c60b,0x5403d271581d0dc,0xdc150d709c8aba3,0x3910cff4c7290cbb,0xc8c5d1d8ec76fb1d,0xbace68b431d0bfa5,0xb7ce213b2e48ac56,0x49240918ac564924,0xa7b1594ca649037,0x8374c820c436e9e1,0x7d90d0b721b6c868,0xb21e4e1739c00000,0x323521a16e8d01a,0xd47a00006a1910a3,0x56a3d0090430430c,0x82486bb2990c8601,0xac86092502c2d406,0xc870b40b756a0364,0x385a45d01ad51118,0x35b35b7406430417,0x4137904de4142bc1,0x341341425cde4144,0xd05d0508737974d8,0x5d6fff940bdd04de,0x7937934de4d36137,0x901b8dc6e03a6ea6,0x3fd80ee6037180d,0xa60826826826fa0a,0x3cb7ae6826ca0f28,0x53826826fa0aa682,0x682cba0a0feed208,0x6cd75d04df792d9b,0xe9a6f26cbc9a6f3e,0xbccd84d9793406dd,0x3b74efb6e9dd6034,0x580cff701e4c06d3] := by decide +kernel
theorem a53 : Q 424 [0x896ce9d5e8a7,0x9bb3a0a593b8bb12,0xce9aea24f8dd2bb9,0xd3722eba87794d36,0x9be994ea653fd94e,0xe6537194d86534dc,0x65d0001000032,0xc03083d411313a1,0x130220ea02f4f0ba,0x75a45a859d405e53,0x65a1dc08ab801945,0x3c00006408000033,0x241e81a0f5288ea7,0x5021ce8e69c174eb,0x48b59347310dd969,0xb701a20a40242089,0x8001052049841488,0x10df43b4f4fac1a7,0x5a45a39bacb43b00,0x32e883d000000048,0x841ea1006d3a113,0x228e8e69f69d691,0x6b268e65365a39c0,0x32e883d0113f000,0x80403083d411313a,0x1130201e8e69f69d,0x6916b268e6537e5d,0xec00150004b1448,0x1594982591180004,0x11205003212540c1,0x1205652681448a65,0x1dcb2cbcaeb15a2e,0x5895c56cb9476000,0xcba20f400040000c,0xc006411313a11302,0x1ae876b069d69137,0x4f27a7cbca6cb43b] := by decide +kernel
theorem a54 : Q 432 [0x14,0xa000190c90d1bf4,0xea36eb51e846bf54,0x69c0a001a8643282,0x218f486fe7821824,0x55d8218aa30434eb,0x6b0492816110d15,0xd80da0594d6a0d64,0x31da44a67ff83590,0xc76886007aa3adba,0xdb8a28cfa31f6f36,0xc28e28ebac24bd71,0xd79d71d718566e37,0x1b80e8b7d4dc7fb5,0x9dcd66e77c160b24,0x160a296e4900467e,0xa2c160b158a8262,0xb20b05828664160b,0x158a824232083127,0x325c172516724e64,0xa2d96f9c457658a2,0x8a2a32e28aaaa4b2,0x8c78a298e9318a63,0x6517f14515554946,0x1fd1491598506734,0x1a2be737da0d16ab,0x6f9c44f7d1c00290,0xcb144815949865,0x945fc00020890a80,0x19085a40c9120565,0x26814c8a6539cafb,0x95d62b45cb12b8ad,0x972a2ee492498c93,0x1924b2ca38a2de8a,0xec949928b3a0d15f,0x24c6492cb28b28ae,0xc92daedfcf25764a,0xeed5da4dc4f25772,0xbac9f990c9449457,0x64a8e53da2bbb7e6,0xbb6dfd15ddab38e8,0x83d0001000033200,0xe883d415b13a1330,0x222e9ba74fb4eb48,0xb59347329b92e9ba,0x7000a40001c757a6,0x42ac96c32000104c,0x85400306e901d099,0x1eb2897a05322995,0xba795d9f95d67345,0xcb93111dc9795ba7] := by decide +kernel
theorem a55 : Q 440 [0x1,0x4800658a240ac84c,0x3200010448140012,0x1694481594981922,0x40ac84d029914cad,0xb7cafb95d62be1cb,0xab15b2e5485c9249,0x3192632496594714,0x83d1119213252072,0x4c6492cb28b2888c,0x909aee264aec95dd,0xaa34992bb95d64fc,0xc95198c864a24a2b,0xb242729ed111da63,0x51a2bbb496aaaaab,0xeab4ab6a2817aa8f,0x7abeab4aacaa1ba6,0x92daac86fdf6df59,0x85567355bed1bf75,0xc0d16abc988eefa3,0x820ba09ba826ea09,0xb8828f2817a3fe8f,0x3826826828eb9bc8,0x289a0ba0ea6f2eba,0x9baea6e269b89a6,0xe26f20371b8dc074,0x6dea603fd80ee603,0x7180dcef9249ec91,0x547fe492494c8ac8,0xa8920b209253240d,0xc8ac8a806400204e,0xe61c1708d783984,0x58c983988defa3c9,0x223ef249158afa8f,0x78051e7905f4c73d,0x9e8473e494c94c56,0x2a11df828a2d82d3,0x4126a03fa9cf5469,0xce6fbd517ae4f539,0x88cefa3c92492494,0x8c8ebc0dc90516c9,0x4c925304a641440c,0xc00a02f69ced9dfe,0xd39eaebb51769cc4,0x5f7d1e00197441e8,0x8e7800402403083,0xd415b16750070898,0x100f4734fb4eb48b,0x59347329bf2e91c7] := by decide +kernel
theorem a56 : Q 448 [0x1d05d04,0x49d6ffd26f35257,0x524704d49d00eae,0x9bcbae82e807574d,0xd5d74dc5d340493a,0x5371b8dc0729a45e,0x534d94ff653b994d,0xc65361c924f648aa,0x4df2492482c8ac82,0x8924f6494c903722,0xb22a019059248289,0x82f8398705c1c,0xc36c22c64c1cc497,0x65c8933c9249158a,0x86d25f06a4af27b2,0x7b27b158a8493e41,0x7d31c167b1582fa6,0x3089fc828a358357,0x412ea0ae43399cdf,0x6436d90d1643c990,0xce6247b2e49ec915,0x491e49248ac920b2,0x9253240dc8ac8a8,0x36400209e0e61c17,0x9138398458c9839,0x890ecb80065d107a,0x20000664107a0,0x6107a82b62cea07e,0x1130208e8e69f69d,0x6916b268e65365a4,0x8fc0028140003219,0x21a46e9d48bd6a3d,0x91381400350c865,0x4431e90dfcf0430,0x48abb04315460860,0x862a4c12435da758,0x358f450492816110,0xd15d80da0594d6a0,0xd64351a44a681b83,0x590cb688600600d4,0x123516809026d418,0x24243e2d012406a1,0x9dac2231aac41235,0x1aed711aac46ae84,0x1605a6d37d305a41,0xe0b4d82ff62bb982,0xd8724905828a5b92,0x40121f82c160b22b,0x4564160b050cc82,0xc162b15048964106,0x24e64b82e4a40e49,0xcc945b2df388fecb] := by decide +kernel
theorem a57 : Q 456 [0x49158ac8ac92,0x4dffc5554abe2b1,0x59248240dca43329,0x9298ad2206e41066,0x5ba765f6ca50ecb7,0x4e4345b34b12fdc9,0x774104049d6ffd2b,0x7352a70529735274,0x3aba0807574dc1d,0xd4d0124e94dc6e37,0x1ca693f94df6729,0xfeca76b29b8ca6c3,0x924922a95bc92490,0x5915905124925324,0xdc8ac8a80641649,0x5900076b8398705,0xc1cc36c22c64c1cc,0x4b765c924924562a,0x1b4abc1a953c927b,0x27b158a84a7e417d,0x31c164560a1b4989,0x5146b06ae825d3b,0x3c867339bec86db2,0x1a2c8793219cc4af,0x65c9ec9154a5e492,0x48ac920a24a64922,0xa6c8003b1c377e1f,0x27093b86efc38fe2,0x961bbf129ddb7800,0x65d107a000200006,0x64107a06107a9056,0xc59d3afc226032fd,0x1cd3ed3ad22d41be,0x8e65365a4a3c0005,0xc86486943a75,0x27f5a8f424ee0003,0x50c86504431e90df,0xcf00915760862816,0x82486bb40d63d141,0x24a0584434576036,0x8165306b21a8d225,0x33adc1ac875b4430,0x3922b158ac56490,0x26ffe2aaa4bf158a,0xc56490481b94c569,0x2dc54330372994c5,0x698a86606e410665,0xba765f6ca46ecb74,0xe4345b393127dc97] := by decide +kernel
theorem a58 : Q 464 [0x40e0,0x4d4c7e1a0137934d,0x41c08892c8dc608,0x96868d6c37dc35a6,0xe34d3c5c624d34ad,0xf74e6ebeca6eb75e,0x1f7726e9cdd137dd,0x4c5c000122d00322,0xdd530f46a60eb51e,0x8d40d45a05a1916a,0xb51eeb3bb8d6d04,0x8246a1904eabb401,0xaf504928163501bd,0x562ead406f54bfd2,0x2e9e1e037afcd6ae,0x80e4924906421e53,0x2532456530494ca4,0x14bbe4a653299488,0x19040283fdadd3da,0xf53da96b90dba7b5,0xe4fb5f2f135dc970,0x6a001a859087168,0x97b80090720351a,0xac40d46a0ea35416,0x2103882d3702bc0a,0xe0b4b3c169b05bf3,0xf013c04e0b61c924,0x82c9252025ef0590,0x582cf6094c160a92,0xe7920a2a4e4a400c,0x8009dfe4be5e4bd4,0xe4a58e4be5e4bc9f,0x6be5e267b2d2492c,0xa5df9558e58a4b9,0xd2489a0e592c5658,0xe42e42e19ac335ae,0x3506f19e35077199,0x53e2b6dbdea77a9c,0x56eb15bc9ef97f0c,0x562638ad2df24924,0x924966d4b5d1c52c,0xf449252c72492447,0xada2bb5125764aec,0x95dea6325762b249,0x51aef12e9c16892a,0x35da57f8a0ce777e,0xaa351a2bb158000d,0x40b41a0f20000328,0x1400d53baea8216e,0xab108dc7911a9423,0x4169b4df4c175305,0xfec169b01b8c16c3] := by decide +kernel
theorem a59 : Q 472 [0x9249ec91581fe4,0x9249241641648ac8,0x28924a641648ac8a,0x8064401e7e0761bc,0xf0fdb81d8458c983,0x98a4ecb924f64922,0xb15f4b60179be492,0x4a62b15124a60b22,0xb15f4b601828a69a,0x8f05a6864d3cdf53,0x9eade78edd7aa2f5,0xc9ea73147d97248a,0xa66f2494c9ec8ac9,0x299248a892265f24,0x54488047979e3e0e,0x621e70db0de78458,0xc98398a2f00bc924,0x924948c993ca4531,0xc82c901a6d929905,0x929920b2523028c0,0xb369ced9cbed9cd,0xc77387da8bb624f1,0x43e0b79249253159,0x675be4925315904,0x94ab209209298a86,0x606c036b74f6beed,0x7590d176b74f6e4c,0x4ef725dd7410b3ae,0xb7ba09ab03820eea,0x2343baa3510eeae,0x9a93a5371b8dccf2,0x9d4ca7fb29b8ca77,0x329b8ca6c3922b15,0x92532419bff8ad2f,0x38aca64a64824a69,0x2dca414c7e2b2956,0x4a4494c12900dadd,0x3dafbb530f21b74f,0x69cedc989cee4b82,0x8c1605bff041e41,0x41d9604de413410,0x7005007501029026,0xb8cd701cd4c1ca69,0xb35c66dccd719ac3] := by decide +kernel
theorem a60 : Q 480 [0x28a2,0x8a28aad29bb92c8a,0x9b78a28aad24b228,0xaa8a48aa8b28b2f2,0x831da0df63b6da0d,0x169b3a6bf2bd5820,0x820e40a29ab82682,0x6e0534f34134dc09,0xb28381c814410410,0x7026b8cd719ae34d,0xd4cdfd9b7335c66b,0xe49ec9154d5e492,0x4915924164920a24,0x94c903722b22a019,0x8478398705c36,0xc1cc22c64c1cc54f,0x65c924924948c9a7,0xc164828b64924a60,0x94c82c948819801b,0x4e76bd3f69cf56dd,0xa8bb4e62a3b2d2d8,0xd841d81352c8dc5d,0x752c69b8d34d4d1f,0x1a6e44d3533f75c6,0xeb99e53a9bbfb76e,0x6eb8dd61bae39249,0x2493d00a68f24925,0x315801f64160b241,0x7d498920a2d82d34,0x126ea73d5f6436de,0xa8bd5e9fd4e629bb,0x2e492482c57d2dc8,0x14cfe4920b15900,0x2cfb2630582c824f,0x60b27a2d93d94824,0xde4126ea73d5f63b,0x6dea8bd4e7abbce2,0x97b2c10410120510,0x607f79bc104de410,0x4de4146f28145337,0xc0a64e9028826808,0x2880920413d1cd7,0x19ae039ae03a6ea6,0x6fecdb99ae335c5f] := by decide +kernel
theorem a61 : Q 488 [0x9249241909781b92,0x522d924929825322,0xb2522066006d39db,0x32bdaecfeaebb517,0x69cc587725c4a649,0x2094c9b6d81c0e07,0x60405b0c81398273,0x5e9f04e66b6c145,0x8273058799db1b81,0x67039097375c0e64,0x197273f81c0c381c,0x9939b8904d475cdc,0xa20820b8dc7023c,0x8ee371a6ea6e3fd,0xb8dc62bfb0c00000,0x2dca542d00001216,0xd405b4c602205a92,0x24295202a36543dc,0x4e78bec56dbc5178,0x9cc66cbc53a79253,0x139f920924924160,0x922b20c01cc3d3e0,0xe61b60e61160e62b,0x3b2d2492341c8a27,0x911a4e5d25818724,0xb2c8a27941e46ac8,0xd3722b9b538f01a6,0xd36e03a6ea603a18,0xee6034d80d87248,0xac9248a849cbc8ac,0x8ac82aa19922b206,0xe415509852080d08,0x94e1d36f6476cb6d,0x97db28bd756c8ec5,0x5f65800000504da2,0x340a24536a71e138,0x7000140a81448a40,0x28150448140a053,0x42240a6fa6c26926,0xf388ef17d8edb78a,0x2f14dfc07abc4557] := by decide +kernel
theorem a62 : Q 496 [0x13cf054524,0x880993c748d3ddce,0x6e0ba77edb39a2f2,0x673f1c04179bd205,0x1064c9020cf609ec,0x13d05455028806a0,0x6ca6c01240827b79,0xa7335bcf353b71db,0x6cd459b9334e66f8,0xe2b1592492409bc7,0x9ec5653150cc562a,0xac920924824820cc,0xb74ecb74ecb74ecb,0x74f6a2d9c98b2ee4,0xb82080902de39a08,0x379051bc80493410,0x41c9008036809204,0xd4d9ae039ae03bb5,0x337f66dccd719ac3,0x326883d0008200,0x66080611044c46,0x844c09d7a1da7da7,0x5a45ac9a39bacb43,0xb8ac5649249026f1,0xe2b1594c545b1592,0x2aac824920920833,0x27365d9f65d9f65d,0x769cd9c98b1ee4b8,0x20821205bc774134,0x2c9a083b258200d,0xa0105204d719ae33,0x5c6ed4cd719b7335,0xc66b0c10403b2051,0x7413413410502810,0x9b9028821020e04,0xd719ae039ae03bb5,0x337f66dacd719ac3] := by decide +kernel
theorem a63 : Q 504 [0x1203,0x24468292031a91cc,0xe6e0bb6ce68bc99c,0xd86a13ba0a79ef37,0x809215ede38209a6,0xa73e8d4e5d266e01,0x4bdc252e8248e90f,0xa29eea83e0a82e6a,0x80eea7de8d4527be,0x9ebba080923e7dc6,0xe371b97e9b6dddc6,0xe371feed77371b8c,0x5ef61c9298a0fc92,0x4915920b20924124,0x4ffe4560c0f97073,0xe0b84586d839879,0x3c1cc5d765c92492,0x4948ca0bca64922b,0x1582482c828a2d90,0x594c565220641009,0xf1f69ced7a9ed459,0xdb76bc9f69cc5cf,0x65c9140f8a03c924,0x90372490482c8248,0x9ffc8ac09e383e1c,0x1cc382e13f70db07,0x308b073171d97249,0x249206c1a9f7cf65,0x32493d82265f0592,0xa28c5d905a52715,0x81b106303a7bf90c,0xe673705c869f390d,0xb6434590ce62dfb2,0xe49ec9154f7e40dc,0x92490372493d9253,0x240d8064a64922a2,0x400213e0e61c1707,0x30db08b19307316d,0xd9724162aa96e492,0x4093d782aa138ac8,0xac0dc94c11582c54,0x549c0dc16531504a,0x464a62b150cc9041,0x9939b2e0bb27365b,0x67345b2f1f8b5ecb] := by decide +kernel
theorem a64 : Q 512 [0x410,0x12051c902e9a6826,0xe0543746a28144d0,0x40401d4049026b8c,0xd733cd7194ea66fe,0xcdb99ae335860ba0,0x24eb78ea13ba09a9,0x83ba82eba0a85e,0xdb5d46a29d6ffdd,0x40493a534da6fa6,0x53a994d3653fd94e,0xe6537194d8600035,0x814790000193414,0xd46a0d1aa085ba,0xa3467c92d6216211,0xb882dc6e3701c175,0x305fec177301d0c1,0x6c30001a840a3c80,0xc9a0a006a2d1a,0x9a35410b7558846e,0x3c88d6211b882dc6,0xe3701c175305fec1,0x77301b8c16c3922a,0x9e7c924915924164,0x920a2494c9140f91,0x591500c8003edc1c,0xc3c2e1b60e61161d,0x47073183d9724924,0x9158afa5b00bcdf2,0x49253158a8920b05,0x9ec560be96c22af2,0xa28b60b4d049a7d,0x7eadfbeaf0b8edb7,0xaa2f5751f56fdc60,0x765c927a857c9249,0x3d924a64922a2494,0xc903725322a01900,0x8538398767c36c1,0xcc22c64c1cc5ff72,0x5e2b248ac5552dc9,0x204de3c5559ec94c,0x1159299150cc94ca,0x653150ca46410665,0xba765d9f65b6cb74,0xe7345b39317ddc97] := by decide +kernel
theorem a65 : Q 520 [0x36d9,0x10703ae441c76517,0xf3b8167220e941c0,0xe059da828e0722ea,0x8afad7702e838830,0x838827b4da6fa67b,0xa9b8e867b513cf76,0xb3db0e4929a54679,0x24906517e06e4f62,0xb3d8a894c922b22a,0x32320b2030320824,0x1b5bbfb5f27b5d6d,0xdfb8ff6a88f6b7ce,0x34bbb6f2491d9037,0x2492492492416456,0x48a8741a00ec3ec3,0xac22c0ec287e2965,0x365c9249058a86cb,0x7203545792482c56,0x4f4491582c143693,0x8ac124546b27b290,0x4bbc8d5d219cce6f,0xb21bac868b219cc8,0x7931a3d96cb2cb2f,0x3b59b599466a27ca,0x2364b6ca88eca87e,0xcdaca0e566511b25,0xbb59b4c6cca2bf9c,0xa2365464364f666f,0xcbdb21a4e5999eed,0x3198cf6bbb5e74d3,0x4d263f69f69f69f9,0xdb4d263a4927da7d,0xa5125766ba4c7efc,0xd274a3f3a4c66b35,0x9acd6893efb6fcfe,0x68fcfdf980000090,0x4809628902824024,0x9012448149498009,0x4804e5590052404,0x112050c86522b144,0xa2230292934ea240,0x6f2aac924f648ac0,0xff2492482c924144,0x9299245645403200,0xfbf12eb8c186d81,0xd8458c98398c7ecb] := by decide +kernel
theorem a66 : Q 528 [0xa28a28a,0x2ab4a9be4b2a6b8a,0x63145155a4914514,0x26a8a93245954c71,0x6d533d063b41e0d7,0x6eb41a94efa7bffe,0x353b2d2492db2aa5,0xc4a26511a9525b65,0x8942a59642e250a6,0xcb8a98e90b2e0732,0x8cc66db78cf062b,0x758cf867b7ffc663,0x4f8cd4bf24924924,0x26484d9b51954b74,0x446484c941924a0c,0x909b36a24a283242,0x6484c911b24a24a2,0x232547aa0d4af529,0xc9518cf864a0f12c,0x5d141ebf341a93e8,0xa0c663b924a6482c,0x562b0619ca649058,0xac8a8924160b1583,0x5303705901819061,0xc836c05f6bc2f6b,0xae02fe1daa3fdb25,0x39ed96000cba200d,0x80008000c8800220,0xf404e844c0823a08,0x988769f69d69168e,0x6b265365a1dc9249,0x1d92492492492491,0x47905903701927b,0x20b20301a00ec3ec,0x3ac292e0e614770d,0xf394d972494c9058,0xac830ce532482c56,0x4544920b058ac1a9,0x886bc16291f01819,0x610c8368eedc1da,0xeb521f876a8df6c4,0x8e7b65a494a92581,0x3de95332a8ff914c,0xa952492396953391,0x4ca49540c32e4532,0x91ab4a94779546fd,0x2a271acdd2d25b56,0xa2553456ad56daf3] := by decide +kernel
theorem a67 : Q 536 [0x124914aa552d85,0x79144a283c8a2522,0x922954b2c8a27228,0x94aa35a589472289,0x489ba54135a47234,0x96d128a0d12ae29e,0x45292f9156a2a97e,0x44115a659ad8000b,0x4122d04a045a05a0,0x9168250280243219,0xca081b6f2ab16a9,0x45a6a24e2d528b51,0xb8a6f1e982ea78aa,0x4f8b8ed773c58649,0x2492484c909b36a3,0x2aa4e888c9099283,0x24941921366d4494,0x506484c909922364,0x944944464a8f5447,0xc9518ceb64a0c909,0x84f12cbd141ebf34,0x1aa3e8a0c6763000,0x197441e80001000,0x66003274226052,0x3d3a113021ae876b,0x69d695074f27a7d,0x3ca6cb43b0002400,0x15174b1448149318,0x2400020890280481,0x8a149c3309d44854,0x3d11da38345d68a9,0xfefa7bffe2b65a23,0xb492452a954b615e,0x45128a0f228948a4,0x8a552cb2289c8a25,0x2a8d696251c8a252,0x2a83a9fe9504d691,0xc53c8a521f22ad45,0x4f7c8822b4cb2732,0x49249b49c5124464,0xda4a28a24b2ca3aa,0x24a9cea6bdb2db8c,0x24b4d92fa733a9a9,0x6f4388fe1cf25b0e,0x492482ca62b15f54,0xef00a9cf3d924165,0x3158a892530582c5,0x60bea4c4828a6e30,0x5a6963e1934e9fd4,0x77abd4e4375eaa57,0xeaf27eafa78d5ecb] := by decide +kernel
theorem a68 : Q 544 [0x4002865c442a,0x5880940841400128,0x85743b877b079d79,0x547dc329eaf3dcf8,0x77007441e8000800,0x900220f40402260f,0x4443b4fb4eb48b47,0x359329b2d0ee0010,0x8050310008048008,0x5032089805110ed,0x3ed3ad70d1cd64f3,0xdce876000c800648,0xa0c8c40b4000242a,0x2819202b21340a1,0x4cadb7cb063cb377,0x8cd172eae17b9e56,0xda4922925b0af228,0x945079144a452496,0x59144e4512888d2a,0x8a48578945128a15,0xa05239144a28344a,0xb8dc8ab722ad4553,0xfc8830e45139a494,0xa925b0af22899577,0x914ca9524965914c,0xe45332ccd215a571,0x58915a6654815914,0x4cabbd2a271ba556,0xa2550456add2cab3,0x8000197441e80001,0x664000009c2,0xf53a113006d3a11,0x30208e876b069d69,0xcdf59354b29b2d0e,0xc001500054dd2c51,0x20524c6090000822,0x40a0120628554027,0xcc2240a498d3a89,0x867a23b47068bad,0x145d2f562b65a23b] := by decide +kernel
theorem a69 : Q 552 [0x14514,0x5318a28a2ab8aaee,0x4922aade83559c51,0x4514544545762aec,0x55da4c5158a63457,0x6298c55d8a88abb4,0x5762aed53ddaa351,0xa22b24924979924b,0x2ca38aabe888c909,0xaee264aaae4924b2,0xca2aa7a2232426bb,0x89924da48ac9f992,0xa3f990c944945764,0xa4c167bb7e6bb000,0xf40003209070ad5a,0x291680000c865056,0x8a6d99802b1686c2,0x9413e98d627df98a,0x7d01220907215805,0xa945a8d847b6822b,0xf507000032e883d0,0x80004c801107a0,0x2742260f4443b4fb,0x4eb48b47359329b2,0xd0ed555557da6954,0xb68aa5b555f69a55,0x449455c965544911,0xdbedb6a8ceab6fdd,0x570efb7ee8b6fddd,0x4755b2c96db49255,0x12da5b2c5687648e,0x44a296d90aae44a2,0x23453d6595a888f0,0x381517e14dc3d386,0xa6e3a1daee70b0e1,0x6dc492c524121105,0x6ed82865d6442b53,0xb9379f5fd53d43c9,0xb29dcf30f26c0240,0x4b14090090090,0x12150140c1014949,0x864258a0292634ea,0x1b44768c2de8a2d,0x11dd2f262b65a2db] := by decide +kernel
theorem a70 : Q 560 [0x2412090492b13800,0x24b0fa240a092412,0x321065120524260,0x904815904a941205,0x2412090c86522961,0x70292fe78082240a,0x81028a8914924924,0x98d60f581c925965,0x157fd5f7449255d7,0x25956fd9459567d1,0x2426abfc4c92576c,0xa4d9455ef579c99a,0x1dd693b928928929,0x394b37b4c6634555,0x7b40005001209012,0x577d12050492aeb8,0x492020890292930,0x50482455d814508,0x12051404112050c8,0x652215cf44a22302,0x9293453028a89188,0xa0001904acae3,0xa642a19655bf0006,0x4941321565e600a0,0x5140645498250f42,0xa2801904a0990aa3,0x42a2a472b6e1524c,0x6991ea497a925b0a,0xf228945779144a45,0x2496665c8a25111a,0x48a555597b9144a2,0xbb44aa9659144e45,0x138dc8ab515da255,0xc8ab722888d32c96,0xc1209000a4001256,0xbd12150cb2ad3824,0x120916865328aec0,0xac84c32cab3e0001,0x9ccca9902b213005,0x148a12a42a281823,0x98150229a72a9e29,0x482412090090004,0x959744814124ab1e,0x904824321948864,0x124aafe090482432,0x194886512888c014,0x1228409028a02089,0x2a04524a2452492,0x4928324965947156,0x1d11192132557f24,0x925965164925776a,0xefb64ca4aec951ae,0xc864a24a2bb25272,0x9eedf9aed15ddb33] := by decide +kernel
theorem a71 : Q 568 [0x1240b58,0xa58a5b605ad52cef,0x8acceb14b27a4b6c,0xb02d3d2e0b7a5d02,0xd02f0ad02d205820,0xb15e40b44305caca,0x6b2c0b443c0822b0,0x5caf02f02c120904,0x824024001259dd12,0x50492b238241209,0xc865221944a2230,0x292f138249563c12,0x90486432914b378,0x1490980481590812,0x524041120540814,0x5448a49249250649,0x2cb28e2b33a22324,0x264ac8e4924b2ca2,0xb2f92f13aee26492,0x83b4c7db26525764,0xa8d76432512515d9,0x2a394f7698cc68ae,0xed9980090480492b,0x2b80024b27a240a0,0x9256470482406420,0x4a240a4bc4e0904a,0x941201219092c7e0,0x525fcf0104481502,0x2926c68914a494a9,0x240e15e45132aef4,0xa9952a492cb2299d,0x2a665789d215a35e,0x2b62457f3d2a2655,0xda665481d9144cab,0xbc2b40bc6c3a556a,0xb4d608afd5dab55b,0x692c124ac6e09048,0x2432194882512888,0xc0a484c124802926,0x300049cff4481412,0x1044814909802,0x8145085205140411,0x205408145448a512,0x8944aa4931a2513a,0xdc33d8a2bb449213,0x40b4e7fa05aa7179,0xa05ac70af0cf622b,0xc88ac9689c44695f,0xf496d964513888d2,0xc41a7d5952b5a5d5,0x96c55b81059a7639,0x105b9fe0bc5e60bc,0x4563315ac5f888d6,0x1f57df1577f1571c,0x662b56bc5733565c,0x46ac3bd2e0b05aae,0xe7bf9c2c162b05fc,0xc1733f9a4fe0b158,0x2c56e305a6c567b3,0xdf6fe62b557c564b] := by decide +kernel
theorem a72 : Q 576 [0xc80065,0x8a240ac84c320001,0x448140012159448,0x159498c464816532,0x2995b6f9629795d6,0x2b5b9e57ffc56cb9,0x56cf492952481c2b,0xd2a6655b7f4a335b,0x5d32a54925969533,0xa54ca496c0b974a9,0x994bc7d28ce06994,0x81da540b956cfc2b,0xa4e699c6cba556e9,0x55a08afd5db2cb2c,0xbcc178dac8af15b1,0xe511ad7f9b6426ca,0xd6ecad5ecdaccacc,0xa236427682ed6650,0x5a8fe7288e06ca8d,0x28f058ac162b5dad,0x4e73642729efb72a,0xaed318ad76bb000b,0x400120b4fdab4b80,0xb47b2b438012406b,0xa92c6d61086a35d4,0x200ea10d5605b8dc,0x6e0382df6705aaee,0xb718aed60b73be0,0xb059059249005a7e,0xb0582c162b1504c,0x160b24162b045641,0x2410625bbf25f272,0x5bbf2556f25c7f65,0xbe71b3ddb7145145,0x14555526d5a5c531,0x8a28aaaa4d228ac8,0xbe8a48ac8cd76ddf,0xb77eff7aed5675db,0x8ffdb6f9c6c77d1e,0xb059249240168f8,0x2c160b058ac14130,0x582c82c520b24540,0x82c1051893992e0b,0x93003927324e6cea,0xc6bf88dc51451451,0x555496568714c62d,0x2631651451555495,0x9ffd318a48a63b61,0x419cd070039cdf68,0x3875d57ab1addf47] := by decide +kernel
theorem a73 : Q 584 [0x49,0x24905828a139005c,0x1e0b24164124160b,0x51427209209158a,0x8245a1d24764bec9,0x6d928b247643c98d,0xdecb924120b24164,0x82c82c9249049245,0x6452000e63061bcf,0xeb08b0731935e30,0x640032c5120564,0x26190000962890a8,0x128b4242b28902b2,0x9303244815909a05,0x14c8a656dbe57dca,0xf9b8ad172eac56cb,0x956ff00321901900,0xc816899646050cb,0x2b7f864320001044,0x85402c02d4a85058,0x4d33292c005866d4,0x8505a8d332acc0a0,0x648955460540a299,0x14e269492a52d92d,0xde92db2c8a252cb2,0xd69c8ad7125bab2d,0x762adc4478167620,0x8cc569b4df4c5753,0x15d0cf6f678ac6e7,0x15ad8e0014800658,0x86400020890a8002,0x5ad28902b2930324,0x4815909a0594c8a6,0x56e9e5767e5758ae,0x872dcc56cb956df0,0xa595bdc00325bb,0xd0646205a1065015,0x9000485a505592d8,0x19202b213408a853,0x2b77f2be4f2badbb,0xf71fe5d58daecb95,0x6b7802100a062008,0x482014402809044,0xc028110ed3ed3ad2,0x2d0ed41bf99696af] := by decide +kernel
theorem a74 : Q 592 [0x9,0x24124524b9fa0964,0x865b10904326f380,0xf95c7c9bd4306d79,0x37987248ac924812,0xe7f22a2d9248ac82,0x8524560801097376,0x5bbf655bf65fef65,0xc7fb5be765bbf1c5,0xddb70040006400b9,0xbc890020a6014224,0x829810924c90ed3,0xed2b6e876916972f,0x62574ee38000002,0xe4e012040de00c80,0x2400b8ba08040041,0x26d74d74d2b5e936,0xa87ad69c5f920b05,0x9159240172782aa1,0x382c5555c3e4922a,0x991514270582c16,0x53150c8264a65300,0x5645066476cb79ec,0xae3ecbf6e7345b3a,0xb1c3d9724160b20a,0x296e490081be0a28,0x4e0b05924824160a,0x1902c82c56012c8a,0xc48ec96f3c9569c,0x91d928b65be71c1d,0x9724920b24802e2f,0x51570f905929920,0xa191248048a0c4b7,0x7e4ce0e4ab3e4c11,0xe4b8fecc0be37ff8,0xc0006a06a0946800,0x5c1c128d400d750,0xc8d7525bba841d1a,0xac43bc8d5622d4e8,0x2dc6e3733c175305,0xfec16e3b5dcc16c3] := by decide +kernel
theorem a75 : Q 600 [0x2f3e004577f83fc0,0x482f1e090baf84b9,0xfa417170194b7780,0x3558a4254a5c20b3,0x7dedf7b7def63ac9,0xeafbb7dedf7b7def,0x2fdaed63a7b94f24,0x920a2af2f24802f1,0xf20a19905915802f,0xf20b15802edf208,0x312ddf92b2392ddf,0x92ddf92e3fb2df38,0xe6eedbc0177f004a,0x900a10102b0042,0xc91009049bbf4f93,0xa57bd2eee9bbf4e3,0xfe817d78c0000465,0x83fc0490942ede00,0xa00493202a896c00,0x91a4002ea51a1058,0x66ddf8ce08f58fd5,0xe719be6eddfb8fe3,0x3817c67e3000002e,0xce005d7c00005c1c,0x650000d42092093,0x69f5f4aefa4daa1a,0x4d94ed6987249241,0x60b200bb3c164828,0xb05828a139009058,0x2c14509c82482456,0xa098287491d92fb,0x25b64a2c91d90f26,0x393b2e4905924900,0x5d7e4160b0518c90,0x516414549c804824,0x5608bab83496efc9,0x575c97fbc971fc96,0xeff5a58e3eedbc92,0x4120b245d5e4922e,0x9f20b22124164824,0x92003b0fb0ae781d,0x85d1c22c37ce9ee7] := by decide +kernel
theorem a76 : Q 608 [0x2492482c14509c8,0x2f7f05905164024,0x160b051427209209,0x158a8242f6e1d247,0x64bec96d928b2476,0x43c98edecb028240,0x4902412284c0a,0x502ea54a0900258,0xa2510167f4104a7c,0x20b223b457af45bc,0xf45b67345d2f568f,0x8e482c160b059240,0x1bff828a1382c160,0xb24824160a1982c1,0x60b0554330590418,0x96fdc9785c9589c9,0x1d928b65bf71d9d9,0x6000006ffc024001,0x1000240049049b,0x5d34b0fa4da4daa1,0xeb5a6181006ffc00,0x12240040ac02801,0x4a04144164880082,0x9b6f4de7a585d2f,0x4e8769179be75e39,0x249240177f82c160,0xb22b04164143320b,0x58ac54122590418,0x96efc9785c9583c9,0x6efc971fd96fdc75,0xf76dc51451451555,0x49460ff157971451,0x555495451595bdc5,0xf4524566155b7eea,0xb785d657581dbf77,0x1fd56dfb8eaeedbc,0x820b2008c9100000,0x110120800804104d,0xdfa6efd3e4e95ff4,0xddfa71ff40be9ca7] := by decide +kernel
theorem a77 : Q 616 [0x16ea02588241,0x2179f002480246ba,0x92c6a1958ac56209,0x304357420b02d36,0x9be982d7df05d4c1,0x74315dac16c30000,0x480bc78012400,0x4005f5c009200209,0x36a1b74b3ba4da4d,0xaa1eb5a61c924828,0xa5b924017d782c16,0xb22b04164143324,0x162b0096410625bb,0xf25f272558f25bbf,0x25c7f65be71ddddb,0x7800020160048017,0x874108a882882c92,0x20022400821da6f3,0xd2f9e966f43b48bc,0xdf3af18241209048,0x24090485d9c129,0x144a4412090485c1,0xc329158a441202d1,0xe82095b841645368,0xc36e8a6d16dddc74,0x3b5dcd1618b41200,0xc8090d45ab10485,0xe3c00920033ad950,0xb4d082d8a6f1599d,0x369bc5378d0c676b,0xc587000008a88288,0x2c922002c400bc3a,0x80410ed2f8e965f,0x4de7a1da45e6f9d7,0x8c92492752719492,0x57bfb51951259b56,0x8746d4494a9f5c75,0xc467334da6d37336,0xdddc743b5dce66c3] := by decide +kernel
theorem a78 : Q 624 [0x9249,0x25b0cf2289457791,0x44a452496251c8a2,0x5111a55149239645,0x1289450ad648e451,0x28a0d12ae3722adc,0x8a3da2c07e441872,0x2888d32c96c92492,0x492596519586f444,0x6484c94192492cb2,0x892484c464b24aed,0x124951a0f55d9289,0x283242613c4f6888,0xedf9a0d83f450633,0x99d34d34fbefa63a,0x4b7ed8e9b1da3361,0x9e9617e90dfbe98e,0x92dfac2bd3633dfb,0xed3e96e951fb5ba5,0x476d21b85a8e9098,0x6d2ff51a57f4a4c8,0x61b33bf5613cf6b3,0xd4bff3d967e49249,0x2492cb28cac23a28,0x324c64a0c9249659,0x4494506498d06c1f,0x92a31192c92bb449,0x254683d5764a24a0,0xc949a8f13da28319,0xafce6331a4d26933,0x1d8ec68360dd82f6,0x9d81f31a4cc6c0b,0xd8d80f31a8cc75b5,0x1aa7ea34bfd2bf49,0xaed26673b00ebff9,0x24924924b2ca32af,0xee888c909a0e264a,0xc92496594494446,0x484d071324964944,0x9254683d5764a24a,0xc949a0f13da223b,0x7e6835fbf6db6041,0x59d2828e19830e4,0x70cf6c0820b38907,0x30e446733c33870,0x38560a3890713816,0x3374578147123309,0x838919a0f6233071,0x34f609a0c269ec66,0xbf3823344472482c,0x828a5b92401bff82,0xc160b249049050cc,0x9058ac0259041899,0x5bc9c192b1b923b2,0x5c7f65be71dfddb7] := by decide +kernel
theorem a79 : Q 632 [0x492492492cb28cac,0x7fa22324264a0c92,0x496594494446484d,0x6e0f92831192c92,0xbb449254683d5764,0xa24a0c949a0f13dd,0xbf3419b2e8a0c664,0xbdb6d81041670cc1,0x474a3363dc119e97,0xcf6c0820e051c48,0x233d28ce1f7c6b87,0x38560e241471381,0x633745781c48cd06,0xa38919a0f626b04,0xd07134f608ccd3d8,0xcd8df04668a0c119,0x82331992c5145318,0xa631451455552596,0x3bc53198d8e714c6,0x298c5145555245a4,0xc7f389cac6f8a631,0x4c61354551922faa,0x314914c768ad1289,0x44a251289dae19e9,0x5141a26511a954ab,0x158ac54b867867a5,0x19e44664b44ca235,0x2a4b6cb228994469,0x545658e4b594dc56,0x52a255c0e44119ca,0xc1be97232ca0bc71,0x94563319b1af288d,0x8c7629e5c65623c6,0x6339467339446c37,0xc8fe0badcae51582,0xdf671582c16e3a9a,0x60e967e233c4cf7c,0x5775b159ec664b3d,0xb0cec23b05e335fd,0xc664b00120904824,0x9633c0012631d120,0x5049209019081289,0x292130292090c82,0x5220902920904864,0x32914c5f814962dc,0x1210240a2a051229,0x2582744e44924925,0x8af249659465629d,0x12495d92cb10eca2,0x4a0d124268389922,0x325967b68b13e4b1,0x2e83d52c72512506,0x484c278968e8dac2,0xfa0d81f450633000,0xc8256623d321,0x50cb2c43800324a0,0x990ab2f302b20064,0x3209657680559048,0xc8250642a2a3532,0x3d6585748e61fd32,0x888c2a4b0ee99061] := by decide +kernel
theorem a80 : Q 640 [0x249,0x2663e2011292c844,0x2a596886262152db,0x4cc38c4846bba88,0x4428d9b6fd83cfdb,0xe1dee183abc3cbe6,0x4bd24997f4b6caa9,0x729562b32dfb2972,0x1654b6c85c997735,0x2e7590b2e42ca13c,0xe0595f199cc66e0,0xb9cdd633e1d2f563,0x31e3c66c93e53059,0x1d996fc84ca08b29,0x84ca807218949967,0x4760bec17583c33,0x75608ec11e1c1647,0xf6d8104117220e07,0xcf32bf8d041172a,0xe070381170a0e07,0x1bee25bc29bae04d,0x1983283082c827b1,0xd8edf67b759cf867,0xb655cf7cb3db4f6d,0xb6041046786608cf,0x4a33653c1199ed94,0x7d2e19ed81041c08,0xcf4a08cf4bb0381c,0xb045781608af02d,0xd15e0762330467b1,0x19a97e08ccd63bd8,0x826822b34f669ef0,0x2c1198cd072cb8e3,0x8ca33198cec72b27,0xe3311b26f9b9446c,0x97b24f2e32b23e33,0x19ca3311ca1305ca,0x2b058ac16a31588c,0x16a34c5d2dfc4678,0xa4ccff19a0d917c4,0x262b3d9ed560b643,0xc668341a4a552a49,0x6da54ca965641d4a,0xa5496d9695332c8f,0xe0ca7b63fd4b866a,0x552a3902f244395c,0x6682d652ab6581e0,0x74a08ae563bf4ba5,0x2492492496594656,0x41d1119213250649,0x24b2ca24926341c4,0xc94188c96495da24,0x92a341eabb251250,0x64a4d0789ed111db,0xf341b1ce8a0c6733] := by decide +kernel
theorem a81 : Q 648 [0x4000640,0xcdbc8000cd7c028,0x5908012090402cc,0x10ed3ed30fe9f175,0xeba669c1d5a771c,0xc824001204b283,0x486400920a50486,0x49435401d420cad2,0xa6e5e9cac7f82d37,0x2b8c576b95860064,0x1200092643209650,0x6090c80124333088,0xc32a504864943540,0x1d420cad2ba7f2c0,0x9f2b1ee0b74fe580,0xbc570b3cac34924b,0x6caa9712899506a5,0x496d90b8942a4565,0x8e42e250a6e2b216,0x5c4a16509e073208,0xcc66db78cdf62b8a,0x7c67c33deac663e7,0x8cd99f4924b6caa9,0x712899446a5496d9,0x6250aa5596390b89,0x429b8ac859712859,0x4278119e641198cd,0xb6f19bec56eb19bd,0xae7bd58cc7c719b3,0x2e92954a925b6554,0xb8919a0d32a59599,0xf52a9525b6589428,0x329ed99752e19a16,0x509e94664b52a390,0x2f21712853416b21,0x6531e24d6bb42e04,0x1b510f124a4925b2,0x9525b659144a5965,0xae456a6e2b2b65d2,0xab6511e076208cc6,0x69b19f4c575319d0,0xcf773198f7e3364f,0xd2492db4aa552a4b,0x6cb22894b2cb5c8a,0xd4dc5656cba556ca,0x23c0ec41198cdd3f,0x19c09e2b758cf867,0xb859c663d78cd94f] := by decide +kernel
theorem a82 : Q 656 [0x124160b0592,0x48037ff051427058,0x2c924120b484e0a9,0x98f82c14590504c8,0x2c1051896fdc9785,0xc9633c91d92dfbb2,0xea38fdecb0000037,0xfe01200080c48400,0x41001240049b5d34,0xc63a4da4da71eb9a,0x6181006ffc004890,0xd778051890133,0xe04164910002640,0x4db7a6f3d317e99d,0x74eafa7b5f6ad78e,0x4924900673e0b058,0x2c8ac10582c1532f,0xf20b24541220b041,0x4624e64bc2e4b15e,0x49cc939b2ea38fcf,0x11b801900339e024,0x19048b4266fd20ce,0x6432a50090962802,0x97b84195a571cae5,0xfcac53b8dc72b8ed,0x77395cef80339e00,0x12014200065de001,0xb244104c808e69c,0x174c4fa671d1cd4e,0x7fb56bc692092292,0x66fd000b29644267,0x24920b50824326f3,0x80f988fc9bce306e,0x7937987248ac9248,0x1337f058ac562b99,0x6f9248a8b20aa98c,0x282c8ac1150084cd,0xbb2736588765f6c9,0xcedd5b2731f5e237] := by decide +kernel
theorem a83 : Q 664 [0x112924b2c,0x922488d22502b228,0xa48a056459596590,0x2993ac0ed0dae186,0xde186dc6753b5d0e,0x1b5c2e2f80000000,0x48000240640b5641,0x4126d3ebeaa6a86,0x93693653b9a61800,0xd41202400241202,0x480246a06bb5080d,0x45ab104bba841605,0xdad37d305d4c176b,0x5d0c576b05b0c00,0x282591181a80ca49,0x90c8140a19002480,0x140a0502aa562a50,0x4808200ea1065695,0xb6f95f72b3ce0b75,0xcbc315eae5618006,0xa032902412190024,0x80246a2d0cac562a,0x504808200ea10656,0x95372f4e5677c175,0x396862bb9cac3048,0x2412090004812091,0x682522a548824120,0x9168652291488240,0x4169f401082c8a6d,0x17d7d14da2dbbcb4,0x3b5dcd1618641200,0x259919a0c32a50,0x48640092019250b5,0x6d0832b4a9b959,0x795378a6e5718ce,0xe72b0c924926d271,0x94926d6519512756,0x51d5697449e6d96d,0xc467334da6d37336,0xdde5743b5dce66c3] := by decide +kernel
theorem a84 : Q 672 [0x1965966d66,0xd66585a179446c96,0xd9675b6d31b32c2a,0xb9446c96ed66d654,0x72b3288d909eaf4f,0xb389a0f2aaf549cb,0x5be6d3198f911daf,0x3920b1591554b724,0x8140df055427158a,0xc92412341f050ca4,0x64a62b4852c9a0cc,0x8ed96f3d9681d91d,0x9cd16cb7ce407b2c,0x245a0940867f,0xc0048b412814000c,0x865040de4216ae4d,0xc54a2d46e2e3c5cc,0xf4dd4f1a1e2e301d,0xcf1747f6d81c0e44,0x1c71399f7c6e0722,0xc828e261118381c0,0xe051da838de71bc9,0xb6826820c20e20b3,0xcdaf9701d375301d,0xf97b3f9b5f2e2f8,0x90090480902412,0x19ff199f7403282e,0x2e9100258a44266e,0x105914da309fa2db,0xba29b71d0ed77345,0xc5f9241641649006,0x7fe416414590518c,0x90590590094c1058,0xac10506927325b64,0xbec9e19273d72640,0x3c02f2494c922b20,0xccfbc9ec94c82d22,0xd9248ad322b4d8c6,0x9ec8ac100348059b,0x6976b6ed7deae6fd,0xbabb6963ffb2e492,0x49240b18aab63915,0x9245699059206549,0x4c5605132f9a0d8b,0x34b6675f659ef65b,0x74b737d978fc57e3] := by decide +kernel
theorem a85 : Q 680 [0x20ac9d050289a,0xa0502015902b020,0xa69eb026b8cde99a,0xe376a66fecd719b6,0xb3586cb2cb3adb6b,0x30a24b94472bcdb2,0x13659d6db5995109,0xaae511bcd909db2d,0xacca8ca236427aa7,0x4fae38e28364272f,0x2ab9557698e111bc,0xc249244204ba6e12,0x49a1f4925b6cb24e,0x7f26f74f74f36ef9,0x36e3a1eb5e61c93d,0x91d379249059248a,0xc90582494c82c8ac,0x801824101cc382e1,0xb60e61160e632640,0xfb2c020e401a102d,0xfa041341c810418,0x5604d4d9bd335369,0xba99b4335366dacd,0x61c927ad0fc92412,0x490494c8ac064900,0xec60c36c42ae1160,0x7629640bb2c00012,0x916840802d048b4,0x205004824065040d,0xe41291169a2d5284,0x6e2e3c5ccf05d4f1,0x71e2e3b5dcf161ed,0xb038167220e3b637,0x2ce4414703a1070,0x2ce241da838de712,0x6a68f81341441841,0x641e537cf4cf7537,0x1d0f9685f9b5f2c3] := by decide +kernel
theorem a86 : Q 688 [0x124,0x82c92480348f0582,0xc82c8babac4482c8,0x2c884164f6488580,0xd2d9c96dbc96d92f,0xb25a3725174bd590,0x4f00b924924924b3,0x6a32b47e888c9099,0x2d1b92493ada33b1,0x928a0c909924eaba,0x3aa8f2a2232427a9,0x233b192888c949e2,0x32d7f181eaf319d,0x8ec7b6c6e075c0e3,0x91d8dc0e44147220,0xe041051c0a3b5071,0xa6926f26da69a0e2,0x838830f2e3e5c07,0x4dd4c07fbe6e7cb8,0xf961edb038117220,0xe0743b1b81172a0e,0x7020822e141c0e3,0x7d94b78534d34d06,0x1a4260c20b2c83c8,0xef97d8edb60345f2,0xd17f3cbe5a691492,0x2903b2499bfc973f,0xc89474292db16722,0x5141e46ac9cbac81,0x726614dc2dbbc29,0xb71d0ed77385370b,0xf6db6041061c883,0xa1059c8e876c0c30,0x834e059d4ec0e061,0xc88381672aee0407,0xb1072a0b39537d34,0xdb4de41a612de974,0xb2f6c1a690006400,0x16419019b7168150,0x5cdd4a000095b145,0x28342028348209,0x20cadb7cadb95f67,0x345cad13d2f572bb,0x8e8a28a32cb0c30a,0x24b8446888d1689d,0x1c6586125c25b461,0x11a213959a78572f,0x8518446884c06031,0x9e29319a0f149f25,0xbe7955f2b384b65b] := by decide +kernel
theorem a87 : Q 696 [0x924,0x92401a5f90590516,0x4141324145905142,0x7234ee0912091582,0xa0b7725bf725b64,0x8ec94592dfbb7eee,0xa390cecb10590492,0x4040000010210002,0x25043b43b4db4,0xfb48b43b37269862,0xd0034be0008102d0,0x9b505d7d620069f,0xc9009b5069a6f40d,0x824e5cd41a4746a,0x6d369b6ddd369b71,0xd0d369bb5dcc85f6,0x1c92482c9200d3fc,0x82c82482c8282648,0x2c9e8115820a0124,0x764a2c96d932fb92,0x3bb5fff211d97248,0xd3bb4df241649058,0x1924824f6456469,0x5e481b85b781d869,0x9c36c42ae1160762,0x9641fb2e00d2f802,0xb24820b01000085,0x25a570904db7a,0x693d36d379e9169e,0x47a5e4d78c0005a0,0x12b209d4126d3,0xebeaa6a869369365,0x3b9a618000241202,0x4348e05a090102a,0xd009048082865c0b,0x45a6f26ca6856846,0xf38a6f1e9a6ea78b,0x47f8d0c0773c617f] := by decide +kernel
theorem a88 : Q 704 [0x659659b59b59946,0x6d63ca2364b6cb2d,0x43b3698d06ccacb3,0xdf288d92df6ed67b,0x7698d99599446ca8,0xc869f3b27b349e5e,0xd90d2729ecb87b4c,0x6633db57f6bcc004,0x803204921a5f0914,0x8120339e82efe910,0x190ca45356e9104a,0x79e105914da3d345,0xb774536e3a1daee6,0x8b0c289356e82254,0x89549a575b14a055,0x244212b55e129528,0xac9145524964f1d6,0x6dbf60f354f9a9fc,0xdb39a2f3c7fbc692,0x49148a24b4b6c91c,0x4c22344a4514d27a,0xd0ecaa4713088d0a,0x9338f92eef9584b6,0xb12854426a552e87,0x353f9584b69144a2,0xbb4efd658942e041,0x65352f9555145146,0x54618614497088d6,0x79b44468a38a30c3,0x96d18446884e567,0x5e15e9df3784b6ab,0x46111a21325a76e6,0xd78cf184478a4f9e,0x7955f2b384b65b00,0x2d000000019019,0x94ea09209369f5,0xf55349b54349b29d,0xcd30c0000b400004,0xd0fa000048400640,0x64025351e824824d,0xa7d7d36ee936a869,0x376bb9a61c9246a3,0xe4164924924920b2,0x2a0192456493d821,0x6fe07621570d4386,0xd84581d8a590eecb] := by decide +kernel
theorem a89 : Q 712 [0x2482c564922,0xb026ade0aa84e2b2,0x2b1a77915a6c7045,0x60b1514b71bff828,0x652322b158a86645,0x3e083173ecb7eec,0xbc2ecb5decb6dbf7,0x45b2dfb913ecb092,0x49ab70894934deb6,0x2820bebba6e12496,0xcd7bad2e4a03ac9b,0xdd3cd73e6ddf26dc,0x743d6bcc39237ff2,0x455d3792482c9245,0x6482c82494c82c8a,0xc81aaf8240e9b839,0x8705c36c1cc22c1c,0xc64c89765c9235ef,0x22b2416493d93d92,0x2b20b24564560924,0x164a60d248244ffe,0x172e0e61c170730d,0x6f86d839878fc88f,0x6580006432cb5de0,0xb35ce890a86590,0xd33802da63083289,0xab2f1380c81432a,0x50899446051686b7,0xc0b698c32a5cd538,0x5592d84fdc209902,0xa04b8f028a0b5ae2,0x9496a914b2c9132a,0xd229351eb4acacb,0x144ad5d6ffd33b14,0x8e58e9564ea7deb3,0xbb622b4da6fa62b6,0xb1c56dbbb8e862bb,0x58ad8724924162a1,0xb2dc80d6ffe4920b,0x15904915560b050d,0xa4e2b049151ac9ec,0x5412ef21d219cce6,0xfb21bac868b219cc,0x8793221d96000001,0x9628902b21300001,0x651205642600092,0x240aca4c62124481,0x5909a05965322964,0x272b6df2bee5758a,0xd172eac56cb95acf] := by decide +kernel
theorem a90 : Q 720 [0x6a091a8b40,0x4812090d838b4049,0x1a8674235588246,0xa35d88d562357420,0xb02d369be982db2f,0x5a6c174315dac16,0xc3d51d6dd6dc516c,0x9ede6d851c51d758,0x75c75e75c75c6159,0xb7dedf7b80ed8fd4,0xdbef797d676b59b9,0x4f24f64922ae9bc9,0x24164922b2416092,0x5320b22b20060903,0xa6e0e61c170db073,0x8b07319322fd960,0x49223012009245,0xa122902402491180,0xca4d8ba44009204a,0x84e105914da3d345,0xb7746a6e3a1daee6,0x8b0c002d00000200,0xd8784000c80cac,0x8009209c69cbf4db,0xba71aa1a7183734c,0x3492856490282490,0x4d83e481cb22135f,0xf904121937ba79b7,0x7c9bd4306d7ad798,0x60000320120001a7,0xf4000ce0800100ca,0x6bdd0507c271a72f,0xd38d36ee9c69c76b,0xb9a618019048002c,0x965060900324859,0x486418432a5048,0x6421aa00a82e1065,0x32b8e572fe57182,0xdb7795c76bb9cac3] := by decide +kernel
theorem a91 : Q 728 [0x2252292596452,0x2522894483ca2722,0x9148159159239659,0x2a1bac0ed0a6e1e,0x9c3d319d4dc74386,0xd70b0f6d81c0e441,0xc713b1b81c8828e2,0x41c0e07028ed41c6,0xf38de4db41341061,0x71059e6d7cb80e9,0xba980e87cdaf9b5f,0x2c30032090032160,0x4824320321640121,0x9059844619528243,0x21040150bc20ca06,0x54dcbd395b4f05d4,0xe571daee72b0d25a,0xa452472d8a44a453,0x62e9d5964895abad,0xffa676291cb4ab29,0x5d59dd8569b4df4c,0x56da38aea70cbd0c,0x576b15b0c00c8246,0xa004812090d87801,0x2405a19d08d54a09,0xc8435588775086a,0xb02d369be982db3f,0x5a6c174315dcc16,0xc349256a4703cec5,0x2489489a0e592256,0xb96591b8f24b56e9,0x54a6f3aac6e3b0ae,0xd69be98aea62bb58,0xe862bb58ad87b6c,0x6eb81c7230838e46,0x16f5f637030e4414,0x7220e041051da828,0xed6125838de4db4d,0xe4db4d341c41841c,0x41879b5f2e03a6ea,0x6038c3f9b5f36be5,0x86492493688c9c51,0x6f5c926d26145125,0x9651d5b37449e6d9,0x6dc6125a6c97d34d,0xd4e57fbb5dcc96c3] := by decide +kernel
theorem a92 : R 736 6 (p [0x36d8dc08,0xb9185bd707420e87,0x637022e541c0e041,0x45c28381c6fb296,0xf0a69a69a0c3484c,0x18416590791df2fb,0x1db6c068be5b5fe7,0x97cb4c104d04d141,0x4796f5cd06534134,0x1e5d3704d14154d0,0x4d04d05d14115d07,0x135d741379f4b668,0xa6f3e98cd94d3713,0x61199a69a031d8ed,0xf70cbb6c06dab80d,0x1603e580da6aaaaa,0xbeab4ab6a2debaaa,0xfaad2ab2ad34d2ab,0x21bf7db7d66155b7,0x4eab7db74eeb81a2,0xd5793231dc974924,0x81d9144a496c8e45,0x1392596451391ab7,0x2adc810722998537,0xb80f0d4c07fbe6d,0x70a6e161edb1bae0,0x71d0838e4616f5f6,0x370391051c883810,0x4147028ed6125838,0xd34937936d34d071,0x41c4187971f2e03,0xa6ea603fdf36be5c,0x7cb0c12090000484,0x8120904827420948,0x8240048490010401,0x82c8b8d171a2e67,0xa35395c76bb9a2c3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27)))) (A (A (s a28) (A (s a29) (s a30))) (A (s a31) (A (s a32) (s a33))))) (A (A (A (s a34) (A (s a35) (s a36))) (A (s a37) (A (s a38) (s a39)))) (A (A (s a40) (A (s a41) (s a42))) (A (s a43) (A (s a44) (s a45))))))) (A (A (A (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))) (A (A (s a51) (A (s a52) (s a53))) (A (s a54) (A (s a55) (s a56))))) (A (A (A (s a57) (A (s a58) (s a59))) (A (s a60) (A (s a61) (s a62)))) (A (A (s a63) (A (s a64) (s a65))) (A (s a66) (A (s a67) (s a68)))))) (A (A (A (A (s a69) (A (s a70) (s a71))) (A (s a72) (A (s a73) (s a74)))) (A (A (s a75) (A (s a76) (s a77))) (A (s a78) (A (s a79) (s a80))))) (A (A (A (s a81) (A (s a82) (s a83))) (A (s a84) (A (s a85) (s a86)))) (A (A (s a87) (A (s a88) (s a89))) (A (s a90) (A (s a91) (s a92))))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk B p11u2d2 p11u2d3 742 11
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem a0 : Q 0 [0xcc,0x662b198ac667b019,0xef163395af0ec33d,0xe8dd77093c672b3d,0xacc664b091c662b1,0x9cec23f3df6c67e3,0x3dccc66ce39ec237,0x1992ef63308bf677,0xbd9b4c67233daf0f,0x7b919ed677bf5cec,0x56bc39efb71b5ebc,0x57a315e8d787615f,0x678b9db4e77a3bd8,0x1ef3b051ef71b15e,0x8f46befe3882f105,0xccdd076fbf12582f,0x1158ac575bc607a3,0x618ad76e2bb49f8c,0xc227c41733c4960,0xbc6762b15b2f1498,0xac21fc527bbf5e21,0xbeef1bdeeef6cbc,0x576f15e8f76bb7ec,0xe360bd18af46bc3b,0x28f3b083c162bd18,0x2d47a35f7c57a35e,0x1d857bdaeffb369e,0xcf17bb03bd269351,0xa8d46bf7c24ef9ba,0x4e26a349d6e16bb8,0x1840e0ffa4d46bf7,0xa4e26a349aefe0fb,0x83de935dbd827498,0x3cebb7a4d8475dbc,0x1df5dbd77f625d46,0xbefe8d7df615d77f,0x75d47a35f7d46be,0xfe2c16fbdf37b15d,0xec57b3e766bbf8ad,0x671b60bf66b31592,0xe36b9becf46d6383,0x9e2b59838e2b9d8a,0xc07cece17cbcf66b,0xabf24b8dae6e0395,0x8ad577bbdecef7b3,0x65ded757d9acef60,0xdfc6c1b7d9c6ef60,0xd7cec1a7bdecd77f,0xbdaeffb38ddef471,0xb5cdf67a3bde2c07,0x1b8db12e0395c6d7,0x37bdc6ef71b8d833,0xfcf27be407c80e57,0xcacc07c80e37cace,0x36c301c6dac7065f,0x959831fccef901ca,0xf95980f901b4f966,0x5c063be59c75d9f6,0x6bb3afefc92c07b3,0x5d9da7caeae038de,0xcc1879d82febc382,0xee7b99cef66bb3b5,0x5f3b69cec77b305b,0xc071b8daf5e038dc,0x6d89701c6c071b8d,0x800fcf27be407c80,0xf901e2f959c6d860,0x3d1b58e0b3f2b301,0xacf95982bfccef90,0x1f20381f2ab01caf,0x95580d67c82aebb3,0xecc07b35d9d97cae,0xae038decc14f01ac,0xf67eb9decd767c5c,0xef173bd1ecf173b0,0x51f67a301c0e36bd,0x780e36038dc6c0e7,0x1c6e36d3ddf3bb0,0x5eec17bb95b58eda,0x782c977be6f71b05,0xace36c3bdc6dac70,0x4fc16b304dc173b0,0x580c12f0592c07cd,0xed97cf8c0609382c,0x11fddeef76bfbeec,0x117bdeeef6cbddae,0xaf7b8deec10fdd82,0xfbbd1cec0ffddde,0xfc7bb65dec0f7dd8,0x1df7b8dc6d897bdc,0x6c071b8db4c071b8,0xd81cebab81bebc3a,0xce3606bc6d81f033,0xdf3f59e6e36b38da,0xcc0c702fc0b702bc,0xa7027c7604bc4c0,0x8f021c07f01dc06f,0x19e36c9380be02b,0xc6c04f011d75700f,0xce601bafbe017804,0xe00f802e007c6d73,0x75ebe36b9bc6c007] := by decide +kernel
theorem a1 : Q 8 [0x1b,0xb137f764b0592f76,0xb59eec177b15ded,0x84705b0c4d761dee,0x46267898e0b1d897,0xe25b895e25382c96,0x24f892e0b123c162,0x438aef6cb11ffc62,0x3b8ec16ce3eec46f,0xdd857f7b6588cecb,0xddaede4b89dec76b,0x35cdf76bb7822e02,0xbeef7622fecd7878,0xdded97bb5dbd7876,0x2def63b8daf1fbb5,0xdbc31fddded847dd,0xaedf7b91eed76fbd,0xb48fb369ecd7ffdd,0x809f0c30c2ab19c3,0xc9ef979c3335d5d8,0x7cace125aeaeb9bf,0x24b73fc457866708,0x89f0888f0f27be5e,0x70b56fcaeaf092f9,0x25c33319def9bdc3,0xeb55b57fc92e56bd,0x7c3eb0bdef7b30a7,0xef6cbe5757bd887e,0xbab886fb31ddec1d,0xfd9b2d76769f2b35,0xd9c42f5d9c777b01,0x1e1f5fad82745144,0x96eb7b9de892d144,0x972a308ae12da2bb,0xf5b0e111bd3edd3a,0x2bb4442799883e89,0x2d1105d1103d1845,0x70fad1f1c2203a2b,0xbdd87ffbb085f671,0xbdd822f0fad75765,0xcbbb87770fad1099,0x2d82787d6b3603c2,0xefddded847ddaedf,0x7b91eed76fbdb2f6,0x6d3d9829fbb043c2,0x61309c4e11f7cbc2,0x7130984d7ef31a8c,0xb75b11aec3f7098e,0xd7ef1d84e26130fb,0xc261f3a8cb75bf58,0x7bebb78ed76f079d,0xa47625d76f015fd6,0xc138ed76f5dbda47,0x5dbfd6c1384d8270,0xb9d76f91aede0d78,0x30ebb387af3b01ce,0xc073b01ced66030f,0x3c3c70efe76bbf80,0xd861dbb0e778b0eb,0xc3a7019cc39f0e5e,0x761c7cec3870dfe7,0x61bb86de1b386bec,0xb0d5fc61a79cc347,0x8d5c33f0cdc32f9d,0x864e18fced6618b8,0x61e18385fe17bb2d,0x76762de76730bbc2,0xe79de8c2b79daefe,0x147b16f3b5dfe778,0xb9daefe10783af3b,0x5dfc1a765ceda73b,0xc5cec02f03fc0279,0xdaeff1b625e76d30,0xb7da73bc5828e3b9,0xd85af1b0b3f1c416,0xb05ccf12582f115,0x8ac575bc607a3618,0xad76e2bb49f8c0c2,0xc7c41733c4960bc6,0x762b15d6f1498ad7,0x78a4f77ebc42bfdd,0xe37bddded97bb5db,0xef74bddaede2b5df,0xd78762dc16a399af,0xde2bc5acd73705a8,0xf46befcef4615b8a,0xd77f05a8f46bef8a,0xf16bc3b91e0b51de,0xd77fd9b4f678bdd8,0x3e33198ac662b19,0x9ecf67b5dfc672b5,0xe1d8ef3dacc664b5,0xe1d7373de8dd770a,0xbc672b0a9c662b19,0xcecf67bf98cfc67b,0x598cc967b998cd9c,0x7bd8cf677bd9853e,0x33611f66babdec29,0x73daf0f7b91cec28,0xf158af46bc3b28e7,0xb99c6d73715e8f66,0xbbfaeced57ece36b,0xb3850ebb3e8ef600,0xb8af47a35f7f1c41,0x7882e67892c1788a,0xc062bade303d1b0c,0x56bb715da4fc6061,0x3fe20b09df12582f,0x19d84de2b65e2931,0x58ef149eefd7892f,0x77884cf7bddded97,0x8aede2bd1eed76f9,0xde8c25f095c17331,0x5e8d787615e760bd,0x18af46bc3b28e2bd,0x182d47a35f7ef6bb,0xfceda73bc5eec00f] := by decide +kernel
theorem a2 : Q 16 [0x424b85670,0xc23387987987979c,0x2c317dd87caac5ef,0x179e11d8afd7092c,0x5df175e125f2f359,0xb2e12dacd74fe557,0x1b1dc25b25c4c5cf,0x845c787959acf979,0xc25b15ffc7caac56,0x7a5c25b3d8af9159,0xed970d6f91d8aeb6,0x1c386fe2b3db16e1,0x37b2c23f1d8ac1f7,0xe5e7cb4f955f2043,0xc30c308ce1e79e5e,0x7092d66c3e567092,0xd66b9bf24b8d8b7f,0x92e184570f3cc24,0xb59ae9fc92e16b9b,0xc24b198cf9bdf2f3,0x8497caeaf0faf925,0xc3eb0d7c567bf98a,0xd97cacc562db9ee6,0x62b07bf670b01b4f,0x95d5c062d780e577,0xb01fe12592e26892,0xd125a28a28ca8c30,0xc25b44464b60be11,0x1acf36888d1258b4,0xe2cfa24bc4597449,0x7c8b1f0ace125acf,0x3688b0e8e28c308a,0xff092d66ba7c24b4,0x4264b89cb2c223fc,0x2d5ba2238496887b,0xe1abe233f1e29319,0x8ef149f2f3e5997e,0x557c80ef0c30c233,0x879e7955c24b59b0,0xf925c6c5778497ca,0xce125c22b7c22b87,0x9e4567e5570b5ebe,0x125c24b79e6c6633,0xe4477e557092f925,0xc2203f2b387d61a7,0x8acf7db15b2cf733,0x15843e7b08dc57a3,0x1c0c06d301cac06,0x93f2b301c6e1259,0x2e26892c96b9ba24,0xb45145195186184b,0x6888c96c38446b3c,0xda22347d6892f1d1,0xa24be636892e125a,0xcd74f451c5186184,0x96884c97138496f3,0xcdcb2c20b8666888,0xe125a2bb0d1f119b,0x16f8a4c66ce3e293,0x15bcf969f2ab0582,0x3f2cb2cbbb97195c,0xa4b199ec676397b6,0xbfbb0c66837d9dcd,0xf97b72ca2afcb8af,0xef292c667b19d8e5,0x318cd07298f76bfb,0xafee33dd8cec72ae,0xde3341cabb7867fb,0xbbdb08fbb5dbef72,0x3ddaede3359eec55,0x719d8d7576afe55d,0xbe66c2b8cd06b3cd,0xcabb7fac54fbdb75,0xebb3b4d767617f76,0x37cb2ca4b949788,0x2f194662b19d8e56,0x18a8ec319a0c53f1,0x4de51dca2978a4e2,0x8fca4b145c50f971,0x94507158cd97298c,0x663b94c7b313fe36,0xb9bca15f8cc4f713,0xbc4e794c64b898cc,0x76b35cde531842e0,0xf3eed7f75fdef7bb,0x117ef6cbddaedf7b,0x1deed76f0cdc32fc,0x466c23e293099d96,0x3391845e3bc5277b,0x65ecda7b31deec06,0x786186119c3cf3ca,0xce125f2f38666bab,0xb0f955b9fee73c33,0x38619dc3cf3cace1,0x25f2f385e7caae17,0x98cef7b35e1e37cb,0xce1691f955c2d23c,0xec327bdf2b3bde8f,0x66bbfded847d9e2e,0xf6c23ece16038d80,0xe077b8df2f359ae9,0xe335fde56bd7f2ab,0x59e6c66bfbcad7af] := by decide +kernel
theorem a3 : Q 24 [0x259,0x2fd64bd192e36b35,0x9ae6ed87b50e3579,0x2c667258c4e2fbac,0xd864b60bd669b25b,0xdaebfb8a8ebab89a,0xebabb0c96c07acd7,0x37f587ee1dbe8d78,0x763bf46c35e1d37a,0x3081e36c17c6d871,0xb4dc6c0c71a9d663,0x2facc61f17be36cb,0x59e6e362bbacf371,0xb59bece29fb9fe26,0x7b9fecb59b74f1b6,0xc3de9f6e9e36f4fb,0x61e1d7b8aeebbb16,0xee2bb49eebb849ee,0x2bb49f1b715dac76,0x5b58ed36b1c1676b,0x1c13f8db58eb35cd,0xd737618d3f9b195f,0x3630b8bce2dfe6d7,0x37cdb9be29bb9ce2,0x6388aedd3ae6edd3,0xb50e1d3b49e157b4,0x9eb9bb49e0e7832e,0xb9bbeaeb9ba6da87,0x4514514666892c6c,0x71afe54611ade12d,0xa2c31abd87088c6a,0x71a7d11da24b258c,0x9e323a308c1e2e7c,0x25b44262c3b7cf08,0x8c56f1da21394517,0x143e1127c49784b6,0x227b2d109c223442,0x620b87df2afee34b,0x8d1f0acc68719fe1,0x2daeaecb47c64bf1,0xc22359e6d119dfd6,0x337873e163854edb,0xf84fecb091c76113,0x83fe0e3b2c18f698,0x2be3b04dc0bf4496,0x892d145146546186,0x12da22325b0e111a,0xcf36888f1d1a24b8,0x636892e12dacd968,0x84c97138446b35cd,0xd10992e26892c978,0xa30c3096d109c223,0x44272cb082e12da2,0x138446884c397c46,0x75bc526335de2931,0x5bcf969f2ab05816,0xf8e20bc417882e57,0x892c560315d6f161,0x8ccec315aec65f19,0x5f11d8c9e323e389,0x2e573b171c575bc5,0x262b5de293157f11,0x8fd7f7c7d73b123c,0x44765e2c5b8ac762,0x787cf3b058aeb60,0xb518ad760b51cec3,0x779daf0e2badacd7,0x4f05a8c63770dc56,0xbb08dc760b51ccd8,0x579daeff3b69cef1,0x73b02bd125a24b45,0x145195186184b688,0x8c96c38446b3cda2,0x2347d6892f918bd1,0x25c36359b16e884c,0x97138506b31da213,0x25c4d147125caf98,0x61b1a2138506884e,0x596105c25b454708,0x8d151871f88cec78,0xa4c6683c5262b79f,0x2d3e5560b029e186,0x18467cf3cf2b3849,0x7cbce1618c4ec3e5,0x5630f8c2f08ee118,0x3e19df3cacd67cbc,0xe179f2ab85e63314,0x1f9121f959c3ebe5,0xe7096f955c25b9dc,0xee761bbcef473b5d,0xfe76bbfcef173b5d,0xfc070b01b4c07030,0x1811fcbcd7576afc,0x66ccbcad997e556b,0x3cd8cc6075fdc5ff] := by decide +kernel
theorem a4 : Q 32 [0x6db619e8413411,0x7620e070af6c33d0,0xba6822e541c0ec2b,0xc2b07022e141c0e0,0x693dfcf0a3309838,0x9ee07866e86c175b,0xc2ba032182e8ac1c,0x417b3a58edf7b375,0xece973be1ecc737d,0x9d2f66d304104134,0xd34904666826827b,0x3790613dacc105d3,0x4d241199a09a09bc,0x8309a09a0b049341,0x34134f608addd457,0x307174160ba033d,0x9b8e26f269ed7673,0x99cdf6bb3bae77c3,0x5d9c72f5d9f26bb3,0xb55ebb39ccd35d35,0xd199b0ba6ba29bcb,0xa6ba680c82735d20,0x7cd85d35d14df5d3,0x5d36d298acd84a66,0x8aca629a2ba53299,0xae80c0640bba28cc,0x26e80c070b7466e8,0xc070b74575d15ba,0x33dbb882e763b1d,0xbec76db9d901f3b4,0x5cec7279df2e76d3,0xe793df203e4071be,0x56603e407cc6c071,0xbe566403f33be406,0x3fff2b301f203e40,0x71be59c75d9f66bb,0x38fefcaeae03d9ae,0xcfc80e37b31fbe76,0x3f3af0e3ef9ed787,0x9decd7679d80e373,0xb1f5e363e780e572,0xb01c6e3600380e37,0x1b5cdd7571f1d787,0x59c6c7bf8dace36b,0x31ede379b59b44e3,0xd78f4e3cf8f2e3c7,0x8f0e3bf8eef1bcd8,0xedece38ece3afc6c,0x7571d3d7578de6c7,0x47609c73f1cdc72f,0x1c9e36bd78e3ebef,0x8e2eda3c6d8975cd,0xe371b067c70f8db1,0x2ec4ba2383a24bc7,0x46892e11bfe159c2,0x5b59ae6e884c9713,0x8446b31bdd10992e,0x26892c968a24b951,0x86184b6888c96c38,0x446b3cda223451c5,0x186184b6884e111a,0x213965844df84b68,0x84e111a2130f5f11,0x9d8f1498cd078a4f,0x979f2d3e557c81be,0x892d125a3eb4497c,0x8dde892e185acd73,0x744264b89c303598,0xdce884c971345145,0x1c4972b19c2367c3,0x6344464b61c28359,0xb0ae888d14714798,0x61b1a2138506884e,0x596105c25b454708,0x8d15180f119d8f14,0x98cd078a4c570be5,0xa7cc0c1606bc24b8,0x56633f5c24b018db,0xf092f985acd73784,0x96b3689f981c6c6d,0x784964bcdc308ce1,0xe611b3f959c6f979,0xc24b59b44fcaae36,0xbd7c24b1ade101c3,0xcc3cbce12df2ab84,0xb67b15f22b3db2e1,0xadf2b315d6c062b3,0xdc2c070b01c0c570,0xbe5e7cacf955f2b3] := by decide +kernel
theorem a5 : Q 40 [0x8,0x208329a09a282333,0x790613413413d824,0x87825304d141a4d3,0xd8309a09a09a0822,0xb94266827b34194a,0x645b82c87704534f,0x608aca609a533793,0x4f669ecde4db6d5d,0x9c763bc1aeceeb39,0xf0d7671fdd7671da,0xecfcb5d9da7b6874,0x3b420e045d88381c,0x2bc4838cc8ffd0e2,0x3df14f022e541d88,0x38a6477e158349ef,0xe78584260a27bede,0x841c2b0693da8f0a,0x8af9070cca66b05,0xd6f0a53c094c1219,0xf663b1dbef66473,0xecc767345ecc757d,0x9af6fb369820820f,0xa68269208ccd04d0,0x4f66f20c27b59824,0x6f825304d24164d0,0x4d04d3d8309a09a4,0x8289a0822bf4a644,0x78ac84f049298269,0x4cd3d94c8d73d919,0xe6cb29bc9a7b5d9c,0x763bc1aeceeb39f0,0xd7671d3d767e5aec,0xed35d9c7669ae9ae,0xe26cae86cde5de4d,0x8406463ba6ba680c,0x8bf35d019b2ba1b3,0x7974066c2e9ae9a5,0x3059a0b29916e6fa,0x533d94c56e94ca66,0xba03c6c6e80dd05b,0xa2b7406e80dd3dba,0x7b7406eebacece67,0x37d8edd73b67be76,0x3f3cece73bc9ceda,0x7efa1b0d86ec7e96,0xc3663f4b70b22bc3,0x7eebc914e44f86c3,0x70bf4b61b49fa5b0,0xdfba912e6bad9aeb,0x66b319ad461b3591,0x1e6b0dc2c375bd60,0x6038586e161bf9ea,0x8301902fac0c078b,0x399cdf63b75e2d9e,0xfc59cf179305fda7,0x2cb8cb8d8e5258ce,0x5221c6728ce59590,0xff2e363949603946,0x728ce50590ef296c,0x560b1982c57280c1,0x62b018cd06835e1c,0x763b7d8edb6bc38f,0xbe7345af0fcb5e1d,0xa65b2dd8ec6f32d9,0xdef32daac964339,0xbf638596de65b55,0x90aff3adbceb6427,0xd6e175b81908f03c,0xdcad7af1d8edf63b,0x6d9cd16bd7f2c177,0x699a6ba6ba6ba1b3,0x7974d77936101907,0xee9a0320dcd74d74,0x366fae9a417ba033,0x6174d299a43299ac,0xdf5d0194dde4a62b,0x1acca66ba1b01c2,0xdd0dba0321ba0b75,0xdc7577974073b399,0xcdf63b75ced173b1,0xcfe77939d9ce76d3] := by decide +kernel
theorem a6 : Q 48 [0x343a1db6,0x7022e441c0e870a,0xf420fbc92df85842,0x60f3a1079d0ec6c3,0xc822e541c0e04104,0x5c28381c6fb296f0,0xa69a69a0b2cf273e,0x4e7c9cc76db399cf,0x91e5f9e5f2d3041e,0x4104d04d14184de4,0x184d04d079049670,0x5d041865099a0ca6,0x83c9a09a28229a7b,0x6134134174378d8,0xc115d01823374135,0xd37937937937936d,0xb4063b01bec76db3,0x9a2c063ff80c7603,0xe580da6082082682,0x6aa0c26826f20c26,0x83c824af82e826aa,0xd20c369a09a09aa,0x82a9a09bc822b341,0x7436337982aba0ba,0x374066ba6cb69bc,0x9bc80c76037d8edb,0x73b4580c78f01f2c,0x63b01b4f43a1db6,0x7034e441c0e870a,0xf42680f420d3cbcf,0x2b096c147955e876,0x37034ca5bca830da,0xe841c0d39507620,0xe37d94b7953482fc,0x9a0b2cf23be707c,0xe0cf6db39a2f91e1,0xf966df9698208209,0xa09a48309a09a0f2,0x6f20c3cacc105d04,0xd24184d041879341,0x34904934134134f6,0x8addd466ab04974,0x135d379749573659,0x4de4de4063b01bed,0x7676d9cd16031dfc,0x7cb01b4c063bd0e,0x876d81c08b910703,0xa1d0929e4a3e84d0,0x1e84167955e5612d,0x830f2f3d0e24ff1b,0x8167979e541d0830,0xf20e069c48381c69,0x12f290af8537026d,0xa0b2cf23be707caf,0x3e3b6d9cd17c8eef,0xcf2f9665c104104a,0x609bc8309a282333,0x413413d82094c134,0xf60c268a0d268268,0x253159ecd14114d0,0x4d04a66b05d6c114,0xa609a533453d98c1,0x146613379045669e,0xc1199b6dabb38ec7,0x6fb5d9db67345aec,0xe3b5d9c7675d9f26,0xbb3b4f6d0e876041,0x45d88381c2bc49b,0x8cc92fd0e249f1a0,0x822e541c0e04567b,0x247f0b084c115f2b,0x3c2b04f7a1298acf,0x608b85070ac1c69a,0xc175bc29a43c09a2,0xb048643d98ec76fb,0xd9922fb36b9ce6d5,0x3ecc75fd9f2f66d3] := by decide +kernel
theorem a7 : Q 56 [0x28cb6a,0x349a8d275b2daec9,0x650393fe9385a4de,0x65b5596d46a379a8,0xc9f751c2d46bb51a,0xad66bd7af1ebc7b7,0x7e4f7bad78f613d7,0xafd5836ecbb6dd6d,0xd6dd6d81e3893cf8,0xdb03277edd6dd6dc,0x6dc6d31c0d81f21d,0xa4ebea43818ac878,0xa0c8703c657ae3aa,0x4e07880e564e7e3a,0xc2e06c0fe8ce6737,0xd8edd7a345e8f560,0xd3b2f474bc4e3e84,0xd01e84117931e561,0x2d83ce841e743a18,0x76841c08b910703a,0x1d8dc08bc98f2a0e,0x70381170a0e071b,0xeca5bc29b8134165,0x9e477c8ef9c18edb,0x67345f23e3f3cbe5,0xa7a1d0e15e841f79,0x85e1610983ce841e,0x743b6c6c3c822e46,0x15e9c1d083a1d8dc,0x8b9507038104117,0xa0e071beca5bc29,0xa69a682cb3c8ef91,0xdf2fb1db6c06cf7f,0x23dff3cbe5a70c22,0xb84f70f2ab8497ca,0xce126be101c3caae,0x125f30f309ec567b,0xedc223e4567b8406,0x453cac86719a0c06,0x2b3d80f9edf6e369,0xb4df4d375371d0e3,0x63dbc6ee71b61edb,0x619e849bf26dc1c0,0x8b9797070389afd0,0xc24c392ff8114967,0x31e541257f03893f,0x7124e08a48798f0,0xa0e23dc1237f027b,0x269c99f0453d98f2,0xf2f0ccc1e7132e2b,0x263c13de848bf227,0xc87f217f0a41be04,0x82705964763b1de0,0xc76db1d8ece68b20,0x1c7afa5f2c18f69e,0x8743b6c0e045c883,0x81d09a03d0822f26,0x3c2c213079d083ce,0x874309b81172a0e0,0x70381170a0e071a1,0xb96c7853702682cb,0x3c8ef91df2fb3d8e,0xce7c3e47a7e797cb,0x4cd35d35d35de4d8,0x5d14de5d35d34064,0xc392fe69b0f2e8a6,0xfae9ae9a5334a67b,0x34565314d15d2994,0xcd74360385ba2bae,0xbaeba280d26e86c6,0x7637406e8cdde5dd,0x4064bbbbaeb3b1d8,0xedf63b6dced173b1,0xdcec79f9de4e76d3] := by decide +kernel
theorem a8 : Q 64 [0x3d,0xf437e86fd0da4fd7,0x986cb7e96e1656fe,0xbc95ae567fa1bf43,0x70bf4ac70dc2fd2d,0xebe9afd2afc36a33,0x5a8c365b35a8e16b,0xa7956e6b0dc2c369,0x385b03e1b8586d27,0xb89eb030deb0301,0xc2f55580c817c5d2,0xd9a7669c76ebc5b1,0x5f8b72bf174b097d,0x966331a4cc69331d,0x8de6557a0d565539,0x53e634998e1654ba,0xcc6a331951f5b51,0x950e53fa8e169360,0x7e079b49c0ca7761,0x5c763b7d8edb6c2b,0xa2e97ab095d96834,0x1aed76bb41f6e073,0x39594df33cda0e26,0x533a0d7683c594be,0x52ba0e66c2ba0e27,0x2341949ebffc8ca4,0x791ccf3723609f16,0xbb615d787651d737,0x5daed7df615f4640,0x7ccd857c5b12ec2b,0xb68ebc3b28eca382,0xe105e20bc4570947,0xf880f1e6115c22b9,0x9c22359e6c160b15,0x82c560b1592c1651,0x3acca070193ce0b1,0x582c56b305c0d679,0xbe7b7db8ddad7d75,0xf5d3753b5d0e36d4,0xfc6d82f8ddac0003,0x21965560009147e8,0x902b2130cb23502d,0x8328902b21302d0,0x19528448159287c5,0xa2d168654aa144ca,0x230ab251b8277c20,0x8902b2130596655c,0xfe5c1cadb9476734,0x5cbab071d972d2c0,0x168b400004816890,0x2da630cdbdb0c8b4,0x208902da6316d,0xaab16e158b55b2aa,0xc0b698c5ac816a08,0x902daa316da4eb84,0x2d44816d31824321,0xe34bc59a7c4a2fdd,0xbcdf8d2f1d5ded97,0x8d2d24ad492070af,0x4a9995579144ca23,0x52a492cb4a99c8a2,0x6511a49621db914c,0xcabb42b40ed2ad65,0x55e9513288cd965d,0x2ab65ede46511e96,0x5285c66b9f8cf063,0x375ecd8af19eaf66,0xcb198ec674b14514,0x26284c5518a93145,0x555275289c5098a1,0x314a1f152628aaaa,0x4aa2a8c531d2f315,0x46c942e284c5518a,0xa3a6b62a8d95d8aa,0x3358a48ac8ae46b9,0xf8edf723283e463b,0x91a2d7ffd5837ecb] := by decide +kernel
theorem a9 : Q 72 [0x29,0xa69a7df7d31d25bf,0x69b4665a7d3486fd,0xf4c7496fda752d1f,0xda7d31d2a3f693dd,0x21b85d6d74fa5261,0xb85a8e9d4070bd60,0x67b59eb033db0bf4,0xb1dbed85f75e2f86,0xc2fd2d85fa5850ed,0x3b6d21dbaa0ed11e,0xb03b417c966f6ea5,0x93da23d6d01962f8,0xda435dda2321da57,0xf82c860bb407032b,0x5caa7d50603d6078,0xc0e560b01e8d369b,0xe9a6ea7a329bf46e,0x3b5dcf46c392482c,0x1452cfe0b0592400,0xb37828b0514b1f82,0xc16456082c14509c,0x16414531c8282641,0x4509c14509c160a2,0x98e2b0b2f048b60a,0x567953f059054292,0x82724764e0c96d9,0x23b24a6725174bd5,0x84fecb145498a28a,0x13142628aafa4da5,0x938a58f8a28a1357,0xd245498a13142628,0xaa8a48a2a4c549ab,0xb0dd8c9118a930d,0x8a48ba903ebb1dae,0xdf63b6daec76bb45,0xd2f5613bb2e0b3d9,0x248ac564900258bc,0x160b3d0d961f1514,0x27037053719ec93d,0x8ac93d544f62b159,0x299049efa563c567,0xb3d37db41ba8ef5c,0x1eb831db6f5297f5,0x45eacdb84decb000,0x48240012c512052,0x54600241200085c4,0x1209009010448141,0x3aa0c12013954512,0x5cea24160e88ed1,0x7da2db44a5745174,0xbd58ad9688ec5145,0x145145155a4964af,0xf14c628a63145155,0xa4914531a4e262fa,0x6314c7298caf7145,0x4984c554551922fa,0x632afca8f16d15a0,0xc7683c1a0caef91b,0x5ce83293db1f6f3c,0x267658002a090480,0x240b44814949824,0x241200092240a09,0x48048085541255b,0x94fe09009ca8ad12,0x525278a6890573a,0x23b47068bad1291d,0x145d2f577b65a23b] := by decide +kernel
theorem a10 : Q 80 [0x514514,0x5145155f6164ea5e,0xf8a28a28a286fdd7,0xd145518a2aa2a8c9,0x175818bac0c87a80,0xcbd791b91ee47bcc,0xf237e5e46c57c8e9,0x78be1856eec7cb28,0x2e5c65158ccbcf97,0x194063319ca3325c,0xa2305ca2b058ae51,0x5ccc165d380cb77c,0x7181cac567b15acc,0xf65a7af0ee371b13,0xe9ba9af0f43b5dcd,0x78763bd787718000,0x24124a0c00122f3d,0x1205242609241203,0x2122edd120524260,0x120138baf0890292,0x5cf824121902b48a,0x9512888c0a498c16,0xde10a4a05122944e,0x68afce8b6d139a3c,0x3a5e4c2a76dfd139,0x8b45a000000b0cd3,0x215b4b60160916eb,0x316ac70cd328a0c,0x2b696c0005baac33,0x4c856d2d80002132,0x1516da5b3837db50,0x29914e273c70789c,0xcf6ebc7878d2cf6c,0x5be27356a952492d,0xb29712899446a52f,0x1cbbf44a254a0eb8,0x668bb7496c33d28c,0xf22854b2cb328b97,0x34b5f48597039904,0xb47199cc678319af,0x3e3b758cf874bc98,0xcfc63339edb33b02,0x834e15838e94572,0xb051c88ae678bafd,0xb0208381474a0a39,0x9d81d896414702c5,0x65c394c57b2a2b05,0x1d88ad7609a0e269,0xec194d3d828a2230,0x456332e3f66b9f8e,0xdf7b375ecf86bb3e,0x4f6614fecc77b339,0x8a28a13142628a28,0xaaaa4ea5d38a1314,0x262973e28a2aaa92,0x5cb8a9314c74bcc5,0x5182cb8f1426298c,0x5a455182cb8714d6,0xa314915464315c8d,0x73f1dbee465bfc8d,0x92f91f0d7ffd5852,0xec5bdb6ebaeb6eb6,0xc0f1c4b77c6d8196,0xdfaeb696cfadb896,0xbf8dbac0c87a90e0,0x62b2182c86a3c656,0xbc7551c0f101acc,0xb57c7585c0d74fd1,0x9cce6fb1dbaf4793,0xd1f0c28f62df468b] := by decide +kernel
theorem a11 : Q 88 [0x249ecf6492,0x48ac0d9acd1f009e,0xe7b3d92490371588,0x8061ac370b9ec358,0x6e173d8a86eb7053,0x584e4161ae1ae2b0,0x535a8ca66b35c145,0x4380866824d3dae,0xbe7339bed75f345d,0x75f6daebe8b5d7f2,0x6baf9cd76762dcd3,0x5d35d35d0d9bc80c,0xd0f74d74066f2033,0x41dd340667f9ae9a,0xe86cdf5d34cf7740,0x6699dee9b294cd33,0x9ca666f9a6b74065,0x3740653335c06667,0x94cd74360385ba1b,0x74060374660359ba,0xe80c370b7406e8cc,0x72b75d1980e573b,0x399cdf63b75ced17,0x3b331e77939d9ce7,0x6d33d997e03e407c,0x80cc7caf4e65b995,0xe03e407c994e64f9,0x92e03323cc874998,0xfe5b0198ee63798c,0xe62f98ae627988e6,0x1f98cf61301986e6,0x179ec070b211d74f,0x1a4c06032f5c072,0xb2d5c060329de16c,0xf80d660395939e0,0x31d8ec76fb1db6ce,0x68b309cc1fa5f2c2,0xdf69db690f5d6076,0x88f5b4178981f6ea,0x83b447ada03c71b4,0x86bbb4bff21da0b2,0x182c878caf54180e,0x65efe3ac0c162bd,0x1dad37d34dd4f476,0xbd1d0ed76bd1b0e4,0x920b0514c1782c16,0x4900303e0a2c1450,0x9c160b22b04160b0,0x514c720b20a09905,0x14270514c70582c5,0x62a09060382f9e0b,0x514414624764e0c,0x96d923b26964f0d9,0xa5858ecb14514262,0x84c514515554964b,0xff142663898a1314,0xc628a2aaa922ca5f,0xb8a13145545245f5,0x46292298ed15a0c7,0x6837da0cbef91b25,0xe83e1afffab0afd9,0x60001b0482400120,0x5a240a4a4c120120,0x9000411205048240,0x10a6bc2b04a2511,0x18149498249c0944,0x814949a051229447,0x68e0d175a34b4787,0x2d2ef6cb44776dba,0xebadbadb8cb2bc44,0x7684e07132f9f5d6,0xdd6dc65c447684c8,0x643d4862b2182c46,0x4351eb0381eb8e29,0x381e283d5270389e,0x27b81e2abd7e7a3a,0x58edf63b75e8f87a,0x372bd78762df474b] := by decide +kernel
theorem a12 : Q 96 [0x145145145,0x1455693abc9d4ea7,0x152628a74f8a28a1,0x3f6905d22a8c5518,0x2ce97145518aa3f5,0x462a8c162da4eb90,0xed339cc47918eda7,0x769de46747c8dae7,0x91b43ed7fb54e197,0xb2c5145145145155,0xf6164ea7438a28a2,0x8a298d5f49f45154,0x6a9ad46a324d6a8a,0x9351eb031550dd6e,0x1713250643d40723,0x1d8edf7236dc8d17,0x231de2f56193b2e4,0x9ecf64f64922b153,0x59cfe1d39de1cde1,0xb399e7b0e5f92481,0xb8ac54486b82faa3,0x72bcf6417d51c35,0x86e530535a8c435c,0x1450438086530494,0xcc375d7ce6737dae,0xbe727aebedebaebe,0x8b5d7e96baf9cc31,0xf65c93d9ec0dcf64,0x922b15359c8e1d38,0xfe1c6e1b38be7b0e,0x279ec9206e2b1512,0x1ae0bea8e1ac370b,0x86b070fc35c35c17,0xd51c3586d470d70d,0x61bad8355e1ae0a2,0x821c04329824a666,0xbaebe7339bed75f3,0x85d75f1daebe8b5d,0x7f26baf9cc317658,0xa28a1314262a8c54,0x98a2aaa93a9c1e28,0x4d26bf78a1314e07,0x152628aaaa4aa2a8,0xc531d2a379c4c551,0xb26ff8a1315462a8,0xe951d6c551b26a78,0xaa3358a48ac8ae46,0x3b1dbee466fbc8c7,0x72345affebdb861e,0xcbf7d0dfa1bf437e,0x86eb7e96e166f7eb,0xc9bce6ef9bafe86f,0xd0dfa6e786e17e96,0xf5f4d7ea8c370b35,0x9b8e6b0da8d47ac0,0xc37ac0c07aaec066,0x67e2ce6737d9b7ee,0xbc5a2f1793c59cc3,0x76c5d465b51a4d4,0x693ad96d764b36dc,0xdaf369d270b49bcc,0xb6ab2da8d46f35d3,0xd466cfa8e16a35da,0x8d56b35ebce6737d,0x9b2eeb39a2d7af5e,0xdc2ff6c5c0003600,0x190c9b1e6c3a74d,0x7f5a8f4d7785835b,0xc0001ace190ca08d,0x5f1e800b0480c864,0xd57353ca66b35824,0x9298ac22180d9a8e,0x69fa1594d6a8a0c1,0xad4a5330bd6a888c,0x1a6e6979a4e3b1d8,0xedf63b759cd174bc,0x99cce617bb2c763b] := by decide +kernel
theorem a13 : Q 104 [0x534d34fb4fb4,0xfb49eff69eee7b78,0x6d474fb498ed3d9e,0x93d7e9f69f5e74db,0x49dce1ba427e86cd,0xcf359c37696cfeda,0x67b9cce6d37b4de7,0x3398edb673459cce,0x61bfb2d555555556,0x9f692daa1385c4d9,0xe4f5754f4f555569,0xf5e6cfaaab4ab496,0xd509c2d7ef6550da,0xacaba80d91180e56,0x7a39e7f8b1d8edf6,0x3b6de2d178bd5e2c,0x761bbb2e7b3d9249,0x2494c57d2d804f37,0x8797cf606e7b0372,0x9f4f271acf6481b9,0x37299e86ec627b2,0x533d9298afa5b127,0xbe8b60b4d0c9a677,0xea73d4e7a9cc76eb,0xd517ae4f53986dec,0xb5426a96d5555569,0x569559457a75426a,0x84fd85aa13a5e6a9,0x6d911aa5b555f616,0xad36355954b74d34,0xaaca3efb6facc2ab,0x39aace6ab398edb6,0x7345aad9b70d9d96,0x190ceaab46,0x9e3eb51eeb0b0000,0x2d0c864df7500160,0x901904eaab411abe,0xd609d56216a036b,0x1756a037a9e2e917,0x4c6f5aa22301bd4f,0xf059cc16fb1db6c,0x168b05e4c16730d7,0xd960b39cf67b2492,0x49158afa5b009e0f,0x3d3bfcef79ecf437,0xb9ecf4370b9ecf4,0x370b8afa5b8777c9,0x24a7d3b9e7b15f4b,0x66fbac94cf64a62b,0xe96c0305f4d2d7e0,0xb4d0c9b298ce62fe,0xa73d59a7d579f1db,0xaf545eb93d4e61ab,0xf8e492481b9ec915,0x949acedf0e9daf24,0x90d73d9037159489,0x3da60b22b0535a8c,0x4828a087206e0a6b,0x51c54365b829ad46,0x870d6086530494c,0xc575d7ce6737daeb,0xeeb5d7d16baf9cd7,0x5fc9aebe730cfd97,0x24f67b2416532456,0x53e9d9e013b1e7be,0xc2e7b3d93d94c94c,0x565224f4370b9e9a,0x75fcf67b4c167b15,0x82faa3120a2821cf,0x45a6824d313f539e,0xafbd4eb75d7d92fd,0x4e7ae4f539866ecb] := by decide +kernel
theorem a14 : Q 112 [0x3df437e86fd,0xdfbaf2687a01fe8,0x6fd0dfa7bf86e17e,0x96f5f4d7e9d5e1b8,0x59ac36f3359c8f0b,0x37bcd8f3586e170b,0xd6061bd60603d556,0x3341f167339bed7,0x7775e2d178bc9e2c,0xe61e3b0ce5b2dd8c,0xb70b2dbccb7035e9,0xccaf401cfaf859f2,0xef32daacb676f9d9,0xef339fcd87347e17,0xb81c2d5641faeee,0xbbbaeeefb5dddd67,0x345d2f261dfb0ce0,0xfa0fae9ac1f4dd43,0x70b07d3750dc2c1e,0x4dc4375b051e57a7,0x4f60b47e680c1e4,0xd0183c9a03079351,0x192c14795e9cde4,0x67ff826826827bb,0x9bc8289a0ba0ea6e,0xae9a8bbaf24b7413,0x6dd4dc4d37134dc4,0xde40673019cce6fb,0x1dbac068b01e4c06,0x7301b0d03f68fd03,0x7e406817f203409f,0x901acf95e9cd0f32,0xbcff73e9c067c780,0xcf873dbc067ab9e6,0xebd39e3e7839dae7,0x639d4e033a1ce770,0x192ce3f383cde736,0xdcd7f3d80e065ef8,0xcb770180c9e7018,0xd6603329dc6e371,0xafae9ba9b8ff76bb,0x9b8dc61dbb0e4920,0x6e7a80fa02f24915,0x8aa01e80383ffcff,0x79efb037206e1ebf,0x150d9e9f1510eef9,0x5f4e9f82c397e2b,0x5389ce0706b7c86,0xb87f7fa7f3c0dc3f,0x7cd67ebc54365b8a,0x9f9e7e38357cfbf3,0xede0a282dbe0277c,0x8370499fe64f9cce,0x6735f9c76db399cc,0xe68ba5e4ce6730e7,0xd973d9ec92492456,0x2be9f5e013e9e06e,0x7b050dc2e7b150dc,0x2e0be84c1f3f3d9e,0xfb2494c562a2482c,0x164560bea4c4828a,0x3582d34126992fa8,0xef5669f57d90dd7a,0xa2f5c9ea730e5d97,0x3d9ec924924562be,0x9f2e013e3e1ae7b0,0x3705f4c6359ec93d,0xa64a62b15124a60b,0x22b05f5262417d16,0xc169a0934c8fd4e7,0xa9cf53990dd7a9cf,0x5c9ea730e3d973d9,0xec92493d94ca62be,0x96c027c3c35cf606,0xe7a359ec924f559e,0xc544f64167b03729,0x8afa5b127a28b60b,0x4d20bc32698efa9c,0xf5669f5669c86ebd,0x517ad2f539870ecb] := by decide +kernel
theorem a15 : Q 120 [0x130984c26630996c,0xb62311a19e138984,0xd26132d96c461331,0x98cb6a311a8d0c74,0x2fd2685ba4d56467,0xe6c779bc1b01eeb4,0x2bf86d8fb79e21bb,0x2c002d0012190102,0x7b568a6d429c5a00,0x48640650568a400,0x4864320186d084f8,0x240342b4212f6a11,0xea534f6a5355a888,0xf11de383c5d673e1,0xe2843e2bdbaececb,0xc4774d34d2f3f69f,0x4c7496fda6d19a0f,0xf4a0ef4a0df4fa63,0xa4b7ed363b69f69f,0x4c74a8fd2dd368af,0xe66b419e9499ae93,0xd95cf6942e7b59db,0xdb3db0be3b1dbed8,0x5f759cd16c2fa0be,0xc2faf6e217b2e482,0xc164920b05900b60,0xa2a4e0b059051640,0x20b05828a63828a1,0x381b82c90582c82a,0x1559048ac54122d0,0x6923b25f64a09e4b,0x6c945923b5d7f278,0xb16e28a28a28a931,0x45555275958a9314,0x5b18a28aaaa4ca2a,0x8d46ba78a28a0b51,0xfcc514551d2a3798,0xa6b14914863391af,0x1ebc7b77f23415e4,0x6d83c8d84f5ffd7b,0x75e1d8b71188c462,0x341aed57db2592d7,0x3725e6c47131188d,0x4f5daafb6b32592,0xf362389c8e46c2fc,0x8db075d5d80f5ebc,0x4623609d80f345e4,0x7eb9192f37235f7e,0x371b25e6d85f625d,0x66b9bb01f10479ec,0xdcf606e7b150dc2,0xe2be96c00e7b3df6,0x4f64922b15f4b601,0x68fe4924a62b1512,0x4160b22b05f4b624,0x14516c169a0934cb,0xfd4e7a9cf5669c76,0xdbd517ae4f53987a,0xecb5426a96d509aa,0x13f616a84e979aa5,0xbb4468af4ea96d52,0xdab6354b7ebcd52d,0xd2f354b76c0d15e9,0xd557d569559569a6,0x95590dfbedbeb30a,0xac76ab1daadf63b6,0xdc0d16abc9879ecb] := by decide +kernel
theorem a16 : Q 128 [0x2432001480,0x2c334c85592d864,0x911864226e095286,0x532888c2ac96c320,0xcb2832990ab25b,0xcad20d670084c,0x8f592da05322966c,0x728ee5c1cb8395d6,0x73e1cacdb9ed9728,0xec12090005400324,0x5120564261924461,0x908978245a190cb2,0x893800067332a665,0x1181400112a81926,0x40ac84d028914ca3,0xb97072e0e5759cf8,0x72eae16ade51d924,0x924924b2ca28ccd1,0x11921311c4c92492,0x596516446492c928,0x926af92892888c94,0x988e2729ed111dbf,0x311afde4b1d92df6,0x4b6d9cd174bd5aea,0xecb258ec00482402,0x4001205a240a498c,0x12488c1209000082,0x240a09b44609c2b0,0x482490016852402c,0x604a240a498d0289,0x14a23b47068a23e8,0xb5ce8b54fb3d5ded,0x9688ec0048640640,0x1205a240aca8c12,0xc88c321900008224,0x2a0160952a440058,0x66d4282c0c112056,0x546814c8a651dcb8,0x39511794777be1ca,0xd07ded9728ec0009,0x4824120901205a2,0x40a4a4c120120904,0x8240411205048241,0x209010a482510f44,0x1c138560906a3827,0xac128944468a689,0x84ba23b47068bad,0x143fd139d2f577b6,0x5a23b14514514262,0x84c5318a1357d26d,0x43dc5498a2a4c509,0x8a931426afa48a28,0x4c5318a6314c6a8a,0x48a1b49c2d81f152,0x78971e2a4c3669f8,0xa93c5762a4f5235d,0x763b5dbee46eb5da,0x1debb39d2f5621fb,0x2c92492446492cb2,0x8a3334446484c471,0x324464924b2ca2ca,0x2232426492cb28a8,0xc46873a1be48ac99,0x4f6888ed423c963b,0x25e0c96eb435f86d,0x8fb79ebabb2c963b] := by decide +kernel
theorem a17 : Q 136 [0x145145498a28,0xa2aaa93aa44e2a43,0xe93485c51520f31a,0x40e28a2aaa9348aa,0x351ae9e2d2a3798a,0xb15462a8d46282c,0x5f5462922a8ed15c,0x8ce6737dc8dbd791,0xa2ff23769d7ff5ed,0xc45f6c5c92499192,0xbb2495d924b2ca20,0xb47fd19192a3251f,0x75da3de4aec9479c,0x924965945946464b,0x3ef2367dc9919323,0x951df264649323b6,0x46bffca4c8c95dbe,0x46ca3aebe4a24a32,0x32576f97676b48f2,0x3651d191da3b91a3,0xaf235db03f235daf,0xffdbf5a39e8e3faf,0x36bb89a37e8dbaed,0x1af5da34fdb467d1,0x97f5b01e8c7c4d18,0x767de472345fd85f,0x649d7df91a22f234,0x15e46d5fb24e727c,0x8fd723f59ce463b5,0xfdc8e7617d927649,0xfd68bba2deb9b824,0x32090c8459c120c3,0x8669944461564b60,0x1480c866d586699,0xab25b0c80004132,0x15000cad20021323,0xd64b6814c8a651dc,0xa3b97072bace6c57,0xcb933db2e51da28a,0x2896c1688ac668a2,0xae8a29e8c2338518,0x666888e505c20b45,0x765b35fc162b05c3,0x3305a1ef33433c56,0x7b84967b41fd7574,0xda6fa6babd4dc743,0xb5dcd75761aeae9b,0x2492492d924b2ca2,0x8ccc91192492cb28,0xb2888c909924b2ca,0x2232d9aee48ac944,0x464a4c471394f688,0x8ed429c963b25e0c,0x96eb6fff8703bba6,0xebabb2c963b24924,0x92d88d15f2496594,0x51455d124464a28e,0x4b2ab65165127449,0x988c92596514506,0x5b4490988e266b79,0x25d7928929311c4e,0x5237d1b5077258ec,0x978325bace68ba5e,0xac44f6592db6000a,0x800904809229e890,0x2929304928a38049,0x2020890280090480,0x85540c1120525261,0x90ca45227e894446,0x525268a6890837a,0x23b45f68bad1e1a2,0x3ba5e4c44765a23b] := by decide +kernel
theorem a18 : Q 144 [0x1451451452da62e9,0x878a2aaa92983a5f,0xe2a5ee284c54b3c5,0x552b75495528f145,0x31b29278a28aa356,0xb6a92977a5ce72f8,0xa48ac91eebc7af1e,0xbc7b5ee8f3a36ebc,0x7af1ebc7b09f4b5e,0xdc497661e482c164,0x16482c164012df82,0x8a96bc160a2a59f2,0xa2c824160b05152,0x7f828a630923c164,0x160b051547055441,0x64122b1504c4b1c1,0x4c91d92fb251af24,0x764a2c91daebf4b1,0x23d9724562b22b24,0x915828495fc5552d,0xc562aaa56f248a8a,0x24562a2d8ac8ac16,0x98ad35b8288ac915,0x82880104a4abd91d,0xb2fb651a76476ca2,0xed5edd91d890ecb0,0x120900900048168,0x90292a3049223048,0x240002559048254a,0x944a22302921300,0x904b2812890292a3,0x104481502891492,0xa344768bed1467d1,0x1da28b957b7bdb2d,0x11dc160b24162b22,0xb2480254f155529f,0x828a138aaa94bc16,0xb0594c562aa84e0,0xb155528f9248aa55,0x9893bc1432099298,0xad204b2283323b67,0x6caf3eca32ec8ec,0xe68b657b711ffc62,0x8a28a28a298c509a,0xa1b2754a1c514514,0x549fc509aa1b2527,0x714551a8c5318aa3,0x51ae9e6b518a0b14,0xd62a8c95d8a6b858,0xaa325762a8c86477,0xc8ce6737dc8dd723,0x45c8ce74bc988dec,0xb003219019000c81,0x68902b2a30cb2937,0x8643200010448540,0x2c02d0a0b09800b0,0xcda90a0b51a640ac,0xa8c0c91205654681,0x4532299573f95f72,0xa3bf2b60f7b45cad,0x7ded972a4cecb2c,0xb2f305e36b22bc52,0x5f9446c84d25789b,0x2927b2923b36b32b,0x3288d909da0bb599,0x416a3f9ca2365464,0xfbae9e72b82c560b,0x95760b49a47f1394,0xf7db95576fcc76b9,0xf8edf63b759cd174,0xbd588cecb48dd22f] := by decide +kernel
theorem a19 : Q 152 [0x1051427051427051,0x538782c160b158a8,0x260b05160b059051,0x4b724802f9f05142,0x70582c924120b050,0xcc164160aa882c82,0xc48ec91d9383251,0xd724764a2d95edc4,0xdf658140a3515460,0x9142605168a93028,0x1552b10430be7824,0x862304ea2304316e,0xa4b0431aa05ac56a,0xb04da830484c1c0,0x920350cac41206b,0xb5c50d5d082c0b1d,0x82c763b7d82d1cf0,0x58ec168b15b41e0b,0x6190d7cf21a6ffa8,0x8c87a92c87a82f14,0xddd35f4d5d347d44,0x6993a5ffaa5bfaa5,0x7f882d2a721a50e4,0x32ffc1692f90c464,0x321a44e2b95acc16,0x43959cee430590c1,0x62b4da6d37d347fd,0x1c74da6dc743b5da,0xc4d761c160b0582c,0x160b20b248026ef0,0x5142705152f782c1,0x60b158a8262b0582,0x8660b051536f82c1,0x60b158a82426cf20,0xb055441641062476,0x4b93e4a3ee48ec91,0xd928b657b712fd96,0x284c5098a1314262,0x8a28aaaa4929af8a,0x1314262a5ae284d5,0x2daa132446a84c50,0x98a131527f14c6a9,0x6d5ad9223244628a,0x907aa29229cde292,0x2b248388c7623727,0xc463b11b6ce68ba5,0xeac4b7658a131426,0x28a28a6314555526,0xd4d5c5518a936526,0xf14262a5ee28a2aa,0xa929a78a298e949d,0x8d915261b1491591,0x9aec76bb47bc76fb,0x5d8ed768bedaf6e2,0x57b2c26130984cc6,0x132dd8c46834d1c2,0x6134cfd265bb188d,0x33731a4d2072da4c,0x4613399d46bb51f6,0xc8ff603c763b7db0,0x1edb39a2e97ab129,0xd9724160b0582c16,0xa2a65f2480264f0,0x5142705828b05915,0x822b05828660b058,0x2c1550cc160b058a,0xc5412131f9041891,0xd9383251bf247648,0xec945b2bdb893ecb] := by decide +kernel
theorem a20 : Q 160 [0x248ac564,0x9248ac142523e2aa,0x96e2b15554879245,0x45120be98e2b15a4,0xb70554c7942f8ac5,0x559158ac15551890,0x59158288a8041294,0x7f6476cbed94f1d9,0x1db273b756c8ec50,0x7658009048000094,0xa890292a30492230,0x4824000214904da2,0x304e1982512888c0,0xa484c124804a0890,0x2805840944814931,0xa05122944768bed1,0x4efd11da273d9eac,0x66cb447628a284c5,0x98a28a2aaa92ca8,0xee284cc6bf78a131,0x4c628a2aaa922caa,0x2f8a1314c6135455,0x1922faa314914c76,0x8ad063b41bed069f,0xfc8d92f41b54ebff,0xeac4ff65a4a552a4,0x96d9552e25332a8d,0xea59546752a9525b,0x6589428329ed45f5,0x2a16509a951c8179,0xb89429a0b590b29,0x8f128594c781d682,0x2b19ae7e337d8cd3,0xf7bdbcde336a9f67,0xab1989ee33515e59,0x71c7194663319d8e,0x5513c66239446a23,0xe6d43f50de5c6550,0xbc66339466239426,0xb94560b1582d462,0xb1182d4675f9d2f8,0x8cf14995ee3341e2,0x9342de262b3d8ad5,0x67b509c76b9f8edf,0x63b759cf874bd589,0xde273a83ea0b9249,0x2832506492492cb2,0x8caa07a28324c64a,0xd06a03928325064,0x924b2ca24a28324c,0x683771ed41b0be9f,0xf928319a7ee4a0c9,0x4188d926468924ae,0xde8339eb23251250,0x64a4d06befe3b345,0x76b48e834fbd141,0x8cc768341aed76bb,0x41f6fb7334f9d3df,0x99e6d07134f5d3cf,0x41aed069e3f6d3bf,0x41ccd80f41c4d3b7,0x771e46c13b0ae835,0xffe46deba23f2391,0x9cdd675b9d1ebbf5,0xaecaef5db04ec139,0x45e48bccf36c2fa7,0x5e9d3a73f334e5d3,0x8f5cdd145144168f,0x30c24b44468a2034,0x6186125a22385194,0x162b95ace1440674,0x382e12582e062b05,0x8af984972aad7574,0xda6fa6babd4ed743,0x8ddcd7574daeaec3] := by decide +kernel
theorem a21 : Q 168 [0x1451451,0x426284c5155549d5,0x4ef1451426284c51,0x55549545098aa314,0x551d2a3159145518,0xa9367b6284cd6a31,0x4862b22b91d2c76f,0xb91bae474b91b15e,0xbffd2c557658140a,0x19654e7048a13028,0x140a055eac432190,0x4b22304b223168d4,0x5a1952ac53328259,0x418243200490ccc2,0x230ca941219250d5,0x750832b4a3b947,0x72bee54f9c16d73c,0xad538af572b0d965,0x9537d91190f5b590,0x5e2ca9aea67a98ec,0x88d4b7527d9b5952,0x3f195915a8eeb3cd,0xb25ffcaa27b22321,0xf6fb60b21a44e0b2,0x19d8e753db2da57f,0x82c569b4da6fa6a0,0x7a7be9b4db8dc76b,0xb98a8ec31426284c,0x5098a13145145555,0x249535c5098a1315,0x26284d52dab63244,0x6284c5098a131526,0x298d52daa5b24462,0x84c51551521f245f,0x4524564937118ec4,0x6f1b88c76236da0d,0x174bd58a5ecb1426,0x284c514514515554,0x9654cfa4c7f35fbc,0x531caa338a1314c6,0x28a2aaa9228a6309,0xaa2a4c917d498a48,0xa63b466831da0d40,0x741bed76c97a0daa,0x7edeac5276584c26,0x130998c265bb188d,0x6a6384c26933196,0xec62331a8cc65b51,0xa42e2309c2d26834,0x9f6c92f603c763b7,0xdb01edb615d174bd,0x58a3ecb920b0582c,0x160b05154bf92401,0x4b7828a1382c1458,0x2c8ac10582d21382,0xa50fe0b05162b050,0x4c160b058ac54121,0x4af82c1051891d93,0x83253d7247648ec9,0x39b3ab145d9628a2,0x8a28aa538a2aaa92,0xca93e298c5098a93,0x155521d524531d26,0x314c72a86e28a131,0x5556b64a92fe9d3e,0x292298ed249d0673,0x41afce834f3ce673,0x419ce97ab143de07] := by decide +kernel
theorem a22 : Q 176 [0xa28a13,0x1426284c50984e26,0x28aaaa492e238a13,0x1426284c5098a2aa,0xa9228a6314c6a96d,0x54a5c911921314c6,0x298d52dab5b24464,0x88ceff14bc715925,0x3c463b11e0c46dc3,0x88c7673e1d2f562d,0x3b2c26130984e266,0x30996cb62311b44e,0x1309a4c265b2d88c,0x26633196d5371188,0xcef749977e935592,0x8f9b1de6d79f1db6,0xce68ba5eac59f658,0xa28a28a284c5318a,0x1357d26d54bc5545,0xc5145098a931426a,0xfa48a28a298c5318,0x6c544bc50dc2c524,0x549ab0b0dd6c9418,0xa93d406bb39aedf6,0x3b75aef86bb39e2f,0x262cbb16f4d34d3e,0xd3ed25bf4b7484ed,0x85527a550fa4374f,0xb496de7e96e909bc,0xe276d3efbed3e96e,0x951da6b0dc2c361b,0x8586d27a86ede5e7,0x6aaf955c0e970366,0x9c76ebc5b15f03d5,0xc0e962c7b2c51451,0x45142628aaaa492a,0x8f8a1314262aa2e2,0xd2a87aa28a63a554,0xa3d9449c9145a555,0x41d911927778a5db,0x8ac927e235cfc46e,0x4b88db6235e7ce68,0xba5eac5876f9d555,0x5555569569559454,0xff54b61389aaa84d,0x5f5584b6ab5552da,0xbeab496de6ad34d2,0xab28fa773fa33f59,0x85574b55b93eab72,0x7c76eba5b15eab78,0x7c57ff1b2cb2c90d,0x9b7b6c88c1633659,0x53dd9b7b6c88e519,0xcac90fb7db94872b,0x276b90c164394964,0x353be599b283059e,0xd7f74da6fa6bfbd4,0xdc7435fdd376bb9a,0xfeec3924920b0582,0xc164014f782c828b,0x5828a13904828b0,0x5828a13904904828,0xa63828a938aca413,0x58ac14130505324,0x764bec96d928b247,0x648ed75fc98abecb] := by decide +kernel
theorem a23 : Q 184 [0x7be86fd0dfa,0x1b31fa5b0dfbaf2e,0xabaacfe86fd2d86d,0x27e96c37eebe9afd,0xad9acc7e98c366b4,0x4dcd61b0dd6f5818,0x6c370b0dd8f54186,0xe17a80f167339bec,0x76ebc5a2f1673c5e,0x4c5d765b2cb2ceb6,0xdacc2892e511b213,0x55c4d9675b6d6654,0x426ab9446c84d571,0x3b65b599519446c8,0x4f53d9f5c719507a,0xa4e5e5572aaed79c,0xad73f95bed7576d9,0xcd172bd5acd972b5,0x5de0b159248ac555,0x2dc9204ab7c162a2,0x84e2acf050cc562a,0xac555e4555115915,0x9150cc94ca653150,0xca461ebf041991db,0x3836706cb6d91d9c,0xd16cb36e2e7b2e0b,0x3d93d92494c56400,0xaabf0582c0dc146b,0x3d8aabc8afb3d0d8,0x9ec9298ac824f609,0x3df5e7150ccf41ba,0x8ef5c1eae938edb7,0xaa2f51deb4b171d9,0x68a28a38a22b8514,0x714618511192e596,0x105c28c333457678,0xfe233c6125e2aa78,0xaf98667caa8eb34d,0xacdd0f5d5d74771d,0xed77359b0d669b1,0x451451426284c515,0x5f49b554f1451526,0x284c5498aafa48a2,0x84c5098a298d5149,0x14370b14264a0c54,0x986c549928317525,0x5d76735dbee46db5,0xd9cd7673a5eac5b7,0x65d34d34fb4fa63a,0x4b7ed36c2aa3d348,0x6fdf4c7496fd2dd3,0x6c2f3f69f4c7484f,0xda5476d21b85d213,0xd9e2f4ea583daab,0xe5676aef9818ee06,0xfb617db67345c0d5,0x3f81b36e2d7b2c91,0x1922324464924da4,0xc289223711da2724,0x476aa5e488e1549d,0x12592a8f936928a2,0xa7fa22325b2ca295,0x3a249e0f6cb6c309,0x2d364be992fa69ba,0x9b8e876bb992d82f] := by decide +kernel
theorem a24 : Q 192 [0x4aaa52a954aa541f,0x74391a4b68944469,0x148a4522a550e874,0x3918496894447918,0x52292c8b39259645,0x1391ab72adc81072,0x299847708ee17dc2,0xdb01a2f9d5c23b85,0x868a28a203879861,0x99a2234559f44070,0xc24b25c28caa47c2,0x95fc24b45770a203,0x180cf5701c0c060,0x3e7986672aad369b,0x4dafae9ba9b8e876,0xbb9a6d36313b0d55,0x5554b6aab4d34aac,0xa2acfaaaa90f4aa9,0x5bd2a84cb6caad55,0x55a69ad98e954265,0xb5fbd94436ad27a7,0xaacab692beccaac7,0xaac76ab6daadf673,0x45d2f56ab1d8c1ec,0xb492492a91c0e953,0x394aa549255520c3,0x2e4524954ae5a54c,0xe4954abab00d6b91,0x26fa6f26c26e4651,0x18cc76337d8cdb73,0xb458cd59701eac66,0x3b19b32ecb2cb36d,0xb698d911cb0cacaa,0xd9563d9d6db4c6c8,0x4e58557288d9b547,0xfb4c6c84e54abe56,0x7549ea130180f1d5,0x27cbcf959f223e65,0x63b95bec76db39a2,0xe56ac3d2f572b665,0xd12a96d22a96d2a9,0x54aa577a95d4a451,0x2888d22892d22915,0x2a474291d0a47230,0xa25120f289c8a452,0x56459c91cb2c813,0xddd6076847708ee1,0xc1c38319b6ce68b8,0x5a0f8586888d125a,0x28e288cd1851c576,0x888d57f755d111c2,0x4b4496ab7a2aafa3,0x92c970a2a7f8cf1,0x87119a27c39edf88,0xccb178614da6fa7d,0x34df4d375371d0ed,0x76b17dd873d9ec92,0x49298ac80155fe1a,0xe7b15f4b6359ec92,0x2b3d8acf4513d915,0x94c564127b1516c9,0xefa793c54333d06e,0xa73d707a9cc86ebd,0x517a9cf5a58bbecb] := by decide +kernel
theorem a25 : Q 200 [0xb6d585edd6dd5,0x57688c07cac1eaf7,0xdb688d5603557f1b,0x54f7b55cfeddabb0,0x1a5be8a7da03d71d,0x4067ab80e57892f5,0x571c06034da6d36d,0x97a6ea6e3a1a6d37,0x6bb98ccec382c164,0x82c14549c90582c8,0x2c1f05160a2c562,0xaae0982c82c160a2,0x84e4141320b0514c,0x70514c7051427158,0xb038245b209158a8,0x260a098724764bc6,0xe4b6c91d928b2477,0x4bc98c9ecb145145,0x57fc5145155f4957,0xdd5ef145498a284d,0x26a8a967928a38a2,0x8aaf384c51426935,0xfbd5577c9575c362,0x922aa7a786c9155b,0xfd497f1d8ec76db1,0xdbece68b1d8ee979,0x3191d9724924160b,0x5828a93900573e0,0xb20a2c82482c1450,0x9c82482456520982,0xc561ac1235053247,0x64bec96d928b2476,0x48ed75fc98c7ecb1,0x451451426284c515,0x5f49b55c7155bf14,0x5498a131450dfb8a,0x4c51426284c51436,0x963a27f68a931526,0x1b8586ec61b17149,0x8ba80c9775d8ed76,0xfb1db6d76adbaed1,0x74bd58c6ee1b9223,0x24464924936938a2,0x4aec911c2ad79223,0x4496488c926d11aa,0xe1451259651d5124,0xf8fb65b718496e32,0x5b8c96e34dd4dc6e,0x3b5dcc96c3a69a69,0xf69f69f4b7496ed8,0x55afa690dd3ed25b,0xf4b7496eda7df7d2,0xdd3e96e951da6b0d,0x86c261b8586d27a8,0x6ed55f36aef9569e,0x67381bec76ebc5a,0x2e0793819cc62f65,0x924924924eb6c289,0x2d111921341c4c92,0x49259b514426888c,0x909924ea4c24a223,0x2427aea8e2134506,0x4a4f1e515deaf399,0x9ce66fb5d5db733e,0x1d2f56b362de6673] := by decide +kernel
theorem a26 : Q 208 [0x514,0x5098a13145145569,0x2595a1c50998d7ef,0x142628a298c262ab,0x49228a1314c7ebcc,0x53192831426298c5,0x54551922fa7f38a4,0x8a63b499f419cd06,0xbf3a0ce7236da0ce,0x74bd58d1ecb920b1,0x5922b155567f9240,0x967782aa138ac555,0x8aefc8ad35b822b0,0x58a8a9b7c59be0a1,0x94bcbc8ac562a199,0x298b33c569b18652,0xc5f0fdf820c4cbb2,0x3b6706cacbecb6d9,0x1d9cd16cb41e343b,0x2d555509aa5b555a,0x55a55671595d509d,0x8d7ef54b6aaab03a,0xb4d8cc6ab2aaa0ea,0x84d5519ad64f54c6,0xcac8e0b99d2ad6e9,0xb1aacaa6b3f5d515,0x965ec8ac98f5ffc7,0x63bc1affeb1faffe,0xdb39a2d7ff683c67,0xf6580050492b1b80,0x904922301240902,0x81490982490aeb84,0x8a4482412284c0a0,0x502aa52f2e0292e8,0x25de894506032194,0x8a58bd128a0cfbf0,0x82c8ae7e8e0d1589,0xd16da23b39a2e97a,0xb47c6492484c9118,0x8da2724964945144,0x9119213242649369,0x28a2888c92446138,0x99213b526484e179,0xa333654af4531f4b,0x9d14196c93edcc07,0x96d86125ae7e4b5e,0x7c96b0f8edb67345,0xd2f564bf19223244,0x64924936938a36c0,0xc911a2b32446892c,0x911922311da4a28a,0x24b2ca3aa249f4f6,0xcb6e3092d364b4d9,0x2d37334db8e876bb,0x992d86492492492c,0xb28a24b4446484c4,0x71324464924b2ca2,0x884d111921324965,0x945109a22324267c,0xf923325111929397,0x944476fcc963b25b,0xec96dc39cf874bd5,0xacd964b1d8140a05,0x28140a1914c6091,0x4268360f22d168d4,0x5a3516867555826d,0x11ac41e55b8857dc,0x24940a000641282,0x6841726ca9116a3,0x711de23bc5f63b6d,0xe28bc47603c9e2c3] := by decide +kernel
theorem a27 : Q 216 [0x2446488c95,0xd92238446b67ad8e,0x488c924926d11c0f,0x1457a7249b498514,0x49659475449e6d96,0xdc6125a6c969b25f,0x4d375395feed7732,0x5b0c17082f105e30,0x92d66b4be203c798,0x4573384462b84160,0xbe4162b2582d6bf5,0x9ad6e2b0580d0270,0x58ad660b818ac162,0xbe5662b5982d571b,0xb5afaebeba6ea76b,0xa1c6ed71bb5c6d86,0x28a28a28aaaa492b,0x1b8a13098aaff8aa,0x96d5245098a2a94e,0xa8a98b9223145318,0xa6354b6aacfe488c,0x911a03e2922b24df,0x88c7623c188db623,0x1d9cd16be3b22e36,0x3b2c26130984d261,0x32d96c4623689c26,0x134984cb65b1184c,0xc6a5f96d32f4c3c4,0x68af84d017305d06,0x59faac9b7cdaf8f9,0xb679c76db5f1d16b,0xe3b22e35fb2e2a28,0x4e2b0582c54509c5,0x552dc5abe0a114bc,0xbc924562aa96e456,0x2b484bcbc5559ec9,0x4c1159159150cc94,0xca653150ca464106,0x6476c8ed9c1b2db6,0x4767345b3931add9,0x6050282450981412,0x284c12488c0a0554,0xa5e5c12090482412,0x4a0c12488c320948,0xa5e5d12882490afb,0x848a409019413074,0x880c86522b148824,0xfff082c88ed11da3,0x8345b688ece68ba5,0xead16192492b5392,0x4aec911ac6ed13ad,0x3e4ad2ebcb922311,0xac1eaf7928ab3eab,0x7a24aa3eca96ea4f,0xa2993a5fe8a2ae4b,0x3db5a3d6874496b3,0xbacae8ccc9119fee,0x607979e59b947e4d,0x7a6d369be9a6d747,0x4da6dc743b5dcc6a,0xf61c90582c905828,0xa639240168f828a1,0x382c145828aaf3c8,0xac10582c14531ca6,0xa0982c160b20a09,0x90514c7158b33824,0x330fef820a09a724,0xe64afce49cc96d92,0x7324e74bd58d2ecb] := by decide +kernel
theorem a28 : Q 224 [0x1efa1bf437,0xe96de61b31fa5b85,0xae3e1bf75e5d575a,0xbfd0dfa1b49fa5b0,0xdfbafa6bf6b61b31,0x9ad461b35a2ce6b0,0xd86eb7ac0c361b85,0x86ec7aa0c06b93ea,0x3c59cce6fb1dbaf,0x168bc59cf17931b7,0xd96a96cb6b8faaaa,0xaaab496de6adaa96,0xd555557d2dbcd5b5,0x15e9d557d56956d5,0x69a695590dfbedbe,0xdb0aad77755aeeea,0xb7daeeeeb81bdfea,0xbc98d9ec33921311,0xc4c91192e239223b,0x606488d15c5d125a,0x2232592232446132,0x4924276930a24936,0x928a2892cb28af9e,0x892d1fdb2db0c24b,0x5f1c96be392fa63b,0x6dbd2e8b5f1d9172,0x5b0c90988e26488c,0x91192232576488e1,0x5c3c911a22325922,0x3249249b44693271,0x457a7249b4985144,0x9659475449e6d96d,0xc6125b21e4b643c9,0x6fb643dd72b67be9,0x79325b0c91188c92,0x6d24168924da4a28,0xa2488c95d9283655,0x64ae0e8ccd15bfd1,0x2592236594486892,0x81fdb2da0b84969b,0x25a6c969bf5ae8ee,0x3a1daee64b619223,0x711da2724476c0c9,0x11c2b7ba24b24462,0x324911da4c28924d,0xa4a28a24b2ca2be7,0xa24b47f6cb6c3092,0xd364b4d92fa69ba9,0xbd2f43b5dcc96c32,0x492446bb21920bc4,0x95a9c92576488d61,0x7251c5125921a243,0x44911b3db21adde8,0x92c16b73a3332446,0x81b90c1643058afd,0x69b4df4fd753f5a6,0xdc743b5dcfd6c3b6,0xd21db688e060b19a,0xd3f6eb6eaabb4460,0x319e3690ed21f6c8,0x6b6f82c860bb4068,0x17eb8eb0305acc56,0xb6be32bd5060b3de,0x8dc6e3627d3753d1,0xd0f46e3b5dcf46c3] := by decide +kernel
theorem a29 : R 232 3 (p [0x1,0x451450984c5098a1,0x309c4c515554925c,0x47145098a1314262,0x8aaaa48a28a63545,0x4e1c9118a298c531,0xaa5b56b6488c911a,0x8e2922b24e388c7,0x623c188db6231d9c,0xd174bd58e0ecb555,0x555555a692dd25b5,0x426ca2b8baaaaaad,0x3496e92daa136695,0x55a55a4b6a84d954,0x36ad30b5527aab6f,0x2c88e555aae96ab7,0xdaadb78b45c0f56a,0xba58dfecba69a690,0xdd3ed25b79fa5ba4,0xb6f35c7f58570fa6,0x90dd3ed25bf4b749,0x6eda7df7d2dd3e96,0xe951bcd74fb4d61b,0xd84c370b0da4f50,0xddaabe6d5df2b97c,0xe97037d8edd78b4,0x5c0e9703a58ddecb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (s a15) (A (s a16) (s a17))) (A (A (s a18) (s a19)) (A (s a20) (s a21)))) (A (A (A (s a22) (s a23)) (A (s a24) (s a25))) (A (A (s a26) (s a27)) (A (s a28) (s a29))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk B p11u2d1 p11u2d2 235 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem a0 : Q 0 [0x4c26138984e26130,0x998d465bad88c468,0x3709c4c27130984c,0x7cea32dd6c96233c,0xba01c2713537a2fc,0x27133cb9e5d4de79,0x71effad09eae717f,0x9e5e467973bf9dfd,0x79e7671dbed79e3d,0x75e7b6ce68ba5ead,0xa2e8df5eb8f3cf4f,0xb3d3c2cf4f0b3d3,0x9dde163c71df8edf,0x163af1d38e7c72e7,0xa71c79e9c70e37f3,0xd38ddc6de3671af8,0xd5c69e34719f9e9c,0x66e32f3d39ddc64e,0x31f18b8c3c60e2ff,0x3d3a01c57f8b1439,0xe9f161f70a3e2cfa,0xe2f71779cce6737d,0x8edd67345d2f2673,0x39817d969349a8d4,0x6a340ba4e26a349d,0x6eb6bb818b9c5be9,0x351a05d271351a4c,0xf4f5b5da4cf2e84f,0x498b5cf2e934379e,0x5c59e797c58b1d46,0x8173d3a01c57f8b5,0x1a01f1613f53bd2c,0x76fb1dbad4ef4b53,0xbf0e974b02bb2d06,0x835daed7683c5c0f,0x472b15bccf368389,0xa1fd6de2af5daed0,0x78b153ccc53f33cd,0xa0e272391e2e4629,0x791fad06f23147e2,0xc50f8bd1a01d0ffa,0x309bfacfaf8b13fb,0x5ce6737d8edd6c1,0x7e1d2f2604f46fb0,0x5ce69349a8d46a34,0xba4e26a349d6e16,0xbb8189dc4de93518,0x99d271351a4cf4e2,0x5f12ba4cf2e84f49,0xc4cf2e93127a1bcf,0x2e2473cb9e9d00e2,0x3f11ba8d02e7a751,0xa01f4680743fe2c2,0x5ea771d8edf63b6d,0xa9dc45ea7745d2f5,0x604765aad57db55e,0x2e070355e8d66227,0x95e6d57133ebadbc,0x43eabc5aae06ab95,0xaae5683755c4cfae,0xb6f443885e068271,0x79dfe579b413881,0xcfae1ffc587df17a,0x3c5cacfaf8b4039f,0x5d6df1b3eb9f5d6e,0xf4b4e7a73c76eba5,0xa35d6efab013b2d6,0xef4b3bf87bcf5eb3,0x8d879e3684759a93,0xe36b38dacc3be1d7,0xe7871c37e1b7423,0xacceee1af0d3867c,0x32e18f0c385fd29e,0x77f89c6c2ee16f3b,0xf859c2be1570a79e,0xbd02e14709f84dc2,0x5f1b3eb9f5c763b1,0xdbec76db39a2c24e,0x11fa5f2c03ed368b,0x845d82e75f5bb843,0xd66e10759bb61ceb,0xec307fb0d66eaaf0,0x7b83bcebe3b07383,0x7c1ae0cf06382fc1,0x6ecb057f8c14e3b0,0x4fa7bc12e08f0438,0x1fc0eecb68ba37d6,0x6e3b037819c0be05,0x7027a37c08ecb01f,0x8ec06e02f013b2c0,0x3ed300b8ec01e007] := by decide +kernel
theorem a1 : Q 8 [0x5b8996ceee5b,0x2dd8cb6f32dbccb6,0xab30b983eb684f2d,0xc4cc0e5ff2dc4d56,0x5f72d9ddcbde5b2f,0x396de67773bbaacb,0x6597f9d6de75b21f,0xd6c70e37fad8a9c4,0xbeab0d38ec7783c1,0x8ef063b6d9cd174b,0x4ef82fd96231188c,0x468341aad564b259,0x77c979b11c4f36b6,0xf1188d768355aac9,0x713cda0ca6eab253,0x92c964b21788d09e,0x35f5dccc4ae4bcda,0xecbaf2b0cf92d06f,0x32e79d7c7675f7d,0x8edb67345d2f560b,0x7659d7c76138984e,0x26130984c2663099,0x6cb62311971c2713,0x2df96dc27134996b,0xc271379969cb6777,0x9967c269309bccb,0x659725c4f366331b,0xcc93e437118d5d26,0x29f49aac32f9b1de,0x6f079b3e38edb673,0x45d2f560aff198cc,0x663319e5cc693423,0x98e2763f9a0fb658,0xf3198cb0e6349a53,0xcc713b1fcd06633c,0xba53d29f633cba0c,0xf2e34f3cbc8cf2f6,0x33bb9e5cafe8341b,0x9e5d0fe8870c7b41,0xc763b7db41db6734,0x5b41c774bc9825d9,0x6633198e266389a4,0xd469331d8eb6832b,0xb95bcc65672af955,0xcc7132a7951cc693,0x3194feb653731a9b,0xca5e8bf5b798c5ae,0x52728f98e267974a,0x7a53d0de79723f90,0x9cf2e34719fa4e46,0x93127885c30e3b1d,0x8edf65172878ed2a,0xe73567d2f5608f65,0x96cb65b2dd8cb6f3,0x79bcceee5b89aae6,0x65072d96cf4e5b79,0xbcde67772dc4d56f,0x3b1a1bd4de96f45f,0xaad4de7a719ba1bd,0xe6777437a01f1686,0xf81c6d579b40f9f5,0xda1e3b1de0da1edb,0xa5a35deffab6878e,0xc10ecb3cb93fcf2f,0x1351c4cf2ea33bb9,0xe5d4686fadc8c9ee,0x4ef273937c9ae4cf,0x51c4c98e4bf5192d,0xd464afad929c93e7,0x9724b9e5c5ae48f2,0x439e5e267973cb91,0xfd4de96f45f907cf,0x2e3df1979e5e4679,0x741385dc763b1dbe,0xc8ee46f1d8ece68b,0xa59f7c0fecb1188c,0x46233bba0c46ab23,0x392e6645f25e6c47,0x1322badbc4644f11,0x911c46ab21f92c86,0xe4b21788e2683213,0xaac83feb427ab9c6,0xe2cf14b891c9683,0x720b903c80e3ff10,0x785bc979b1fb8fbc,0x763b1de0c76eb39f,0xe97ab03bb2c763b] := by decide +kernel
theorem a2 : Q 16 [0x2dc4,0xcb6777b1a13cb713,0x859cfcb713819d7c,0x96a4f2d96ec65b79,0x96ce6ef33bba2fd5,0x64b5279b7cb70b2d,0xbccb6ab2dfceb6f3,0xad919eb70badc0e1,0x6ab599f5c767d71d,0x8edf63b6d9cd1ae7,0xd7c9841d96238988,0xe26bb42788e27034,0x388e26b345f92d4,0x9e2341b88ce5e834,0x3f88f36ab3eb88ce,0x4e4b3af92d49e4bc,0xd9d7cdae2334388c,0xc7e6172588fb6577,0x9993de66231d7c0e,0x570359accebe3b3a,0xf8ec76fb1db6ce68,0xba5eacebec338f9c,0x5ce1f9b3839bfcde,0xea4f3679a5ccfe65,0x731b983cbbe5c72c,0x795bca0e4ef22fa0,0xdc74e2e715b89dc4,0x4e1df4da6d37d34d,0xd4dc743b5dcc1fec,0x30984c261309a05c,0x27133779b9cc6132,0xd9b7c466d736784e,0x271333b99bc265b3,0x1797bc46132cf98c,0xa9e5472d931c97e2,0x322784cc694f3639,0xafcb677735b9abc4,0x642f3539a7c73e2d,0xf15789bc43e1d71d,0x8ec77831db6c763b,0x39a2e97ab073b2c2,0x71309c4c26130984,0xcc6132d96c462334,0xba4d00e138996d17,0xe138988cd1e13898,0x4e27134984cb65b1,0x184cc6632da8c461,0x31cba4d769355873,0xf363bcd8ef36fb41,0xb8ece7c3a5eac1be,0xcb49a4d469351a4d,0x4684749c4eb70b5d,0x9a1ccfe677337a4d,0x27134239e9cbcebb,0x49961d266674a7a4,0xd09e7a725b911c7c,0xe7a751aed467a71b,0xb9e9d2debbcda8cc,0xbf8b0e38ec763b7d,0x8edb673458ec774b,0xc9835d96138984e2,0x6130984c26630996,0xcb62311995c2684f,0x9c4de664f09c4d0,0x664709c4c261349c,0x4d08ef32da0c2663,0x3196d4623518e3d2,0x68349aac37f9b39e,0x6ce79b398edb6733,0x9d2f560cf6596cb6,0x5b2dd8de6f379bcc,0xeee5b89aacc7e637,0x2d98bcb67a779bcc,0xeee77755bcec653f,0x7992bde67772da13,0xd565b3d39e9cf4e3,0x773d3a01f167a781,0x86bd56837313987c,0x763b1dbec76db39a,0x2e97ab1d8ec18ecb] := by decide +kernel
theorem a3 : R 24 2 (p [0x2675709c4d26807,0x9c4cb674f2d9ddc,0x4675f09c4c271389,0x84c27133184cb65b,0x1188ce5e1309a4c2,0x65b2d88c26633196,0xc9fe23098f3d2683,0x49aac3df9b1de6c7,0x79bc18edb67345d2,0xf561176584e26138,0x984d09e1389bcce8,0xe1389c0cebe13898,0x4c261309a4e26847,0xb196ce6e83119c9c,0x26134984de65b418,0x4cc6632da8c46a38,0x5a4d069381879f36,0x3bcd8ef36fb1db6d,0xfef27a5eac21ecb]) = true := by decide +kernel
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
theorem a0 : R 0 1 (p [0x467867c6b,0xa73c6f863b7f85fa,0x1385b85785384f84,0xb84784383f83b837,0x83382f82b8278238,0x1f81b81781380f80,0xb8078ec763b7d8ed,0xb67345d2f5600ecb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 14]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (1528258993311474272 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127826__k14

open PEqualNP.Outside.V_meta_127826__k14 in
theorem PEqualNP.Outside.V_meta_127826__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1528258993311474272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1528258993311474272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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
