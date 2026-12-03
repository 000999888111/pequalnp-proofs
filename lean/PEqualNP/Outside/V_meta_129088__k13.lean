import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129088__k13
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
def target : Nat := 12367917020337111040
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
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 8 u).words 46 (rootState 8 u).bin = true := by
      change Matrix.binateCliqueM roots 46 8 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 16) (xs := [24, 56, 58]) run (by decide +kernel)
    have two : successiveDrops target 16 [24, 56, 58] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0x23) (L 0x75d650) (L 0x27aeaa0) (L 0x2aa1840) Z Z Z Z) (N (L 0x63) (L 0x91) (L 0x165c73c) (L 0x1a3) Z Z Z Z) (N (L 0xbaeaa0) (L 0xc534c0) (L 0xe1) (L 0x13d7440) Z Z Z Z) (N (L 0xa3) (L 0x45) (L 0x33c3450) (L 0x2aa2cb4) Z Z Z Z) (N (L 0x3b) (L 0x35) (L 0x33c74c0) (L 0x55) Z Z Z Z) (N (L 0x133) (L 0x127) (L 0x8a0040) (L 0x109) Z Z Z Z) (N (L 0x37) (L 0x33c7440) (L 0x33c20a0) (L 0xe3c75c) Z Z Z Z) (N (L 0x25d7440) (L 0xd3c75c) (L 0x13441a4) (L 0x20a0840) Z Z Z Z)) (N (N (L 0x13) (L 0x6b) (L 0x2aa0040) (L 0x33acb3c) Z Z Z Z) (N (L 0x203) (L 0x33c61a4) (L 0x33d7450) (L 0x75d340) Z Z Z Z) (N (L 0x27) (L 0x233) (L 0x303) (L 0x165d340) Z Z Z Z) (N (L 0x51) (L 0x1b7dd54) (L 0x8f) (L 0x2aaf3c4) Z Z Z Z) (N (L 0x8b) (L 0x1c5165c) (L 0x3cf5d54) (L 0x59) Z Z Z Z) (N (L 0x403) (L 0x3aeaa0) (L 0x94535c) (L 0x121) Z Z Z Z) (N (L 0x223) (L 0x69) (L 0xcb) (L 0xe3c944) Z Z Z Z) (N (L 0x207) (L 0xc1) (L 0x165d3c4) (L 0x32a0840) Z Z Z Z)) (N (N (L 0x43) (L 0x16534c0) (L 0x33d74c0) (L 0x34c20a0) Z Z Z Z) (N (L 0x103) (L 0x213) (L 0x4f) (L 0x9a6ca0) Z Z Z Z) (N (L 0x93) (L 0x8a20c0) (L 0x7aeaa0) (L 0x1befae0) Z Z Z Z) (N (L 0x283) (L 0x183) (L 0xb3cd54) (L 0x2ca0040) Z Z Z Z) (N (L 0x107) (L 0x97) (L 0x1d) (L 0x77) Z Z Z Z) (N (L 0x49) (L 0x57) (L 0xbad240) (L 0x137) Z Z Z Z) (N (L 0x31) (L 0x1e7dd54) (L 0xe7) (L 0x165d944) Z Z Z Z) (N (L 0x29) (L 0xc7) (L 0x1bef2c0) (L 0x33aca40) Z Z Z Z)) (N (N (L 0xb) (L 0x9b) (L 0x365d344) (L 0x34d73c4) Z Z Z Z) (N (L 0x3ae1840) (L 0x32c20a0) (L 0xab) (L 0xc5165c) Z Z Z Z) (N (L 0x123) (L 0x194535c) (L 0xb3cea0) (L 0x1d57440) Z Z Z Z) (N (L 0x23aeaa0) (L 0x12b) (L 0x1ae1840) (L 0x2ce0c40) Z Z Z Z) (N (L 0x33aeaa0) (L 0x33d7440) (L 0x13b) (L 0x85) Z Z Z Z) (N (L 0x25b6ca0) (L 0x263) (L 0x12400a0) (L 0x18b) Z Z Z Z) (N (L 0x163) (L 0x2ca2aac) (L 0x167) (L 0x18434c0) Z Z Z Z) (N (L 0xdb6ca0) (L 0x147) (L 0x1bef3c0) (L 0x345165c) Z Z Z Z)) (N (N (L 0x7) (L 0xb3) (L 0x293) (L 0x3aef3c4) Z Z Z Z) (N (L 0x53) (L 0x5b) (L 0x10f) (L 0xe3cba4) Z Z Z Z) (N (L 0x143) (L 0xe3) (L 0xbaf3c4) (L 0x1e7d944) Z Z Z Z) (N (L 0x135d650) (L 0xd3cbac) (L 0x1baeaa0) (L 0x32c1840) Z Z Z Z) (N (L 0x2aa0840) (L 0xd3) (L 0x141) (L 0xa5) Z Z Z Z) (N (L 0x2ca0840) (L 0x4534c0) (L 0x13d7450) (L 0x1e3) Z Z Z Z) (N (L 0x39) (L 0x36df3c4) (L 0x1c3) (L 0x1be5944) Z Z Z Z) (N (L 0x67) (L 0x173) (L 0x1c51340) (L 0x345d344) Z Z Z Z)) (N (N (L 0x83) (L 0x117) (L 0x2c3) (L 0x65) Z Z Z Z) (N (L 0x2b) (L 0x14b) (L 0x2a3) (L 0x12534c0) Z Z Z Z) (N (L 0x3ce1840) (L 0x10b) (L 0x1ee1840) (L 0x25d7450) Z Z Z Z) (N (L 0x243) (L 0x15) (L 0x2aa4944) (L 0x32c34d4) Z Z Z Z) (N (L 0x75d240) (L 0x20b) (L 0x16b) (L 0xb7) Z Z Z Z) (N (L 0xf) (L 0xbb) (L 0x13efae0) (L 0x557440) Z Z Z Z) (N (L 0x61) (L 0x3ce5944) (L 0x451240) (L 0x1c532c0) Z Z Z Z) (N (L 0x32c3450) (L 0x25aeaa0) (L 0x1d55344) (L 0x34c1840) Z Z Z Z)) (N (N (L 0x33) (L 0x1c534c0) (L 0x73cea0) (L 0x99) Z Z Z Z) (N (L 0x17) (L 0x3ae5944) (L 0x2ce1840) (L 0x12c20a0) Z Z Z Z) (N (L 0x165d344) (L 0x25d74c0) (L 0x2aacb3c) (L 0x2aa0c50) Z Z Z Z) (N (L 0xc3) (L 0x1bef3c4) (L 0x2ca1840) (L 0x3ae1850) Z Z Z Z) (N (L 0x87) (L 0x19) (L 0x253) (L 0xdb) Z Z Z Z) (N (L 0x113) (L 0x12c3450) (L 0x1b5d650) (L 0xb5d650) Z Z Z Z) (N (L 0xbaf2c0) (L 0x89) (L 0xb3c75c) (L 0x1cd74c0) Z Z Z Z) (N (L 0x71) (L 0x2f) (L 0x20c3450) (L 0x3ae0c40) Z Z Z Z)) (N (N (L 0x1b) (L 0x135c73c) (L 0xb3cdb4) (L 0x193) Z Z Z Z) (N (L 0x4b) (L 0x153) (L 0xd) (L 0x12c3454) Z Z Z Z) (N (L 0x47) (L 0x33efae0) (L 0x2ca4944) (L 0x2aa20c0) Z Z Z Z) (N (L 0x73) (L 0x3ae1c50) (L 0x335d650) (L 0x2d) Z Z Z Z) (N (L 0xa1) (L 0x25b4d3c) (L 0x3acb3c) (L 0xf3) Z Z Z Z) (N (L 0x25) (L 0x1651240) (L 0x1c51240) (L 0xbaeca0) Z Z Z Z) (N (L 0x11b) (L 0xa7) (L 0xe3cbac) (L 0x1d57450) Z Z Z Z) (N (L 0x75d344) (L 0x13aeaa0) (L 0x21a6ca0) Z Z Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xff00ff00ff00ff) (L 0xfcfcfcfc00000000) (L 0xf0f0f0f0c0f0c0f0) (L 0xf0f0f0f0c0f0c0c0) (L 0xfafafafaffffffff) Z Z Z) (N (L 0xff00ff0000000000) (L 0xfff0fff000000000) (L 0xffffffffffff) (L 0xffffffffcccccc00) (L 0xfffcfffccccccccc) Z Z Z) (N (L 0xcc00cc00cc00cc00) (L 0xaaaaaaaaffffffff) (L 0xf0f0c0c0c0c0c0c0) (L 0xf0f33333f3f) (L 0xffffffffff000000) Z Z Z) (N (L 0xff00ff00c000c000) (L 0xccccccccffffffff) (L 0xfcfcfcfcf0f0f0f0) (L 0xff0000ffffff00) Z Z Z Z) (N (L 0xf0f0f0f0ffffffff) (L 0xf0f0f0f00000000) (L 0x77777777) (L 0x303030303ff03ff) Z Z Z Z) (N (L 0xaaaaaaaabbbbbbbb) (L 0xa3a3a3a3b3b3b3b3) (L 0xf000f0f0f0f0f) (L 0xababababafafafaf) Z Z Z Z) (N (L 0xff00ffffff00ffff) (L 0xfff0fff0fff0fff0) (L 0x8800880088008800) (L 0xcc00cc00ffffffff) Z Z Z Z) (N (L 0xffff000000000000) (L 0x5757575777777777) (L 0xcc00cc00ff00ff00) (L 0xf0f0f000c0c0c000) Z Z Z Z)) (N (N (L 0xfcfcfcfccccccccc) (L 0xffffff0000000000) (L 0xf0ff0000c0ff0000) (L 0xfcfffcfcccffcccc) (L 0xfc00fc00fc00fc00) Z Z Z) (N (L 0xffffffff00ff00ff) (L 0xfff0fff0ffc0ffc0) (L 0xff0000ffff0000) (L 0x330033) (L 0xffff0000ff000000) Z Z Z) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xccffcc00ccffcc00) (L 0xf0f0f0f0c000c000) (L 0x333333333333) (L 0xffffffffffccffcc) Z Z Z) (N (L 0xff00ff00) (L 0xccff0000ccff0000) (L 0xfefefefefefefefe) (L 0xff00ff0fff0fff) Z Z Z Z) (N (L 0xff000000ff000000) (L 0xc0ffc0ffc0ffc0ff) (L 0xcccccccc) (L 0x30303030f0f0f0f) Z Z Z Z) (N (L 0xabababababababab) (L 0xaa00aa00aa00aa00) (L 0xf000fffffffff) (L 0xabafabafabafabaf) Z Z Z Z) (N (L 0xfff0fff0ff00ff00) (L 0xfffff000fffff000) (L 0x8888888888ff88ff) (L 0xccccccccccffcccc) Z Z Z Z) (N (L 0xffff000000ff0000) (L 0x88ff88ff88ff88ff) (L 0xcccccccc00cc00cc) (L 0xf0f0f0f000f000f0) Z Z Z Z)) (N (N (L 0xff000000ff0000) (L 0xcccccc00cccccc00) (L 0xf8f8f8f888888888) (L 0xff00ff00ff33ff33) (L 0xfcfcfcfcccfcccfc) Z Z Z) (N (L 0xffffffffcccccccc) (L 0x3f3f3f3f) (L 0x303030300330033) (L 0xff0000) (L 0xffff0000ffffff00) Z Z Z) (N (L 0xccffccffccffccff) (L 0xf0fff0fff0fff0ff) (L 0xf0f0f0f0f0fff0ff) (L 0xffff00ffffff) Z Z Z Z) (N (L 0xff00ff00cc00cc00) (L 0xcfcfcfcfcfcfcfcf) (L 0xff00ff00aa00aa00) (L 0xff00ff55ff55ff) Z Z Z Z) (N (L 0xff00ffffffffff) (L 0xccffccccccffcccc) (L 0xffffff00) (L 0x3ff03ff03ff03ff) Z Z Z Z) (N (L 0xfcfffcffccffccff) (L 0xaaaaaa00aaaaaa00) (L 0x3f003f3f3f3f3f) (L 0xc0c0c0c0c0f0c0f0) Z Z Z Z) (N (L 0xffffffff00ff0000) (L 0xfffff0f0fffff0f0) (L 0xa8aaa8a888aa8888) (L 0xccccccffccffccff) Z Z Z Z) (N (L 0xffffffffaaaaaaaa) (L 0xa8a8a8a8a8a8a8a8) (L 0xcccccccccc00cc00) (L 0xf0f0f0f0ff00ff00) Z Z Z Z)) (N (N (L 0x303030333333333) (L 0xf0ff000000ff0000) (L 0xfcfffc00ccffcc00) (L 0xfffcfffcffccffcc) (L 0xfcfcfcfcfc00fc00) Z Z Z) (N (L 0xa8a8a8a888888888) (L 0xff00ff00000000) (L 0x3030303ff33ff33) (L 0xffffff) (L 0xfffff000ffffc000) Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xfcfcfcfcecececec) (L 0xf0f0f0f0f5f5f5f5) (L 0x3000300330033) Z Z Z Z) (N (L 0xff00ff) (L 0xf0fff0ffc0ffc0ff) (L 0xffccffcccccccccc) (L 0xff00ffccffccff) Z Z Z Z) (N (L 0xffccffccffccffcc) (L 0xfcf0fcf0cc00cc00) (L 0x3333333333) (L 0xc0f0c0fccffccff) Z Z Z Z) (N (L 0xf0f0f0f3f3f3f3f) (L 0xaaaaaaaabfbfbfbf) (L 0xff000000000000) (L 0xc0c0c0c0c0ffc0ff) Z Z Z Z) (N (L 0x3300330033003300) (L 0xffffff00ffff0000) (L 0xaaaaaaaaafafafaf) (L 0xccffcccccccccccc) Z Z Z Z) (N (L 0x300030033003300) (L 0xa8aaa8aa88aa88aa) (L 0xccccccccdddddddd) (L 0xf0f3f0f3c0f3c0f3) Z Z Z Z)) (N (N (L 0xf0f0f0f0c0c0c0c0) (L 0xf0fff0ff00ff00ff) (L 0xfefefefecccccccc) (L 0xffffcc00ffffcc00) (L 0xfcfcfcfcffffffff) Z Z Z) (N (L 0x3333333333333333) (L 0xff00ff33ff33ff) (L 0x3ff03ff33ff33ff) (L 0x30303030) (L 0xfffff0f0ccccc0c0) Z Z Z) (N (L 0x33333333) (L 0xf000f003f003f) (L 0xf0f0f0f0fff0fff0) (L 0x3000333333333) Z Z Z Z) (N (L 0xf3f3f3f3f3f3f3f3) (L 0xfff0fff0c0c0c0c0) (L 0xffffff0000ff0000) (L 0x101010101010101) Z Z Z Z) (N (L 0x5555555555555555) (L 0xfcfcfcfcfcccfccc) (L 0xff00ff00ff) (L 0x5454545454545454) Z Z Z Z) (N (L 0xa0a0a0a080808080) (L 0xfafafafaaaaaaaaa) (L 0x3030303ffffffff) (L 0xc0c0c0c0d5d5d5d5) Z Z Z Z) (N (L 0xf000f00ff00ff) (L 0x55555555) (L 0xc0c0c0c0ffffffff) (L 0xccffccff00000000) Z Z Z Z) (N (L 0xc0f0c0f0c0f0c0f0) (L 0xc0f0c0c0c0f0c0c0) (L 0xcccfcccfccffccff) (L 0xf0fff0f0f0fff0f0) Z Z Z Z)) (N (N (L 0xffffff00ffffff00) (L 0xfffffffff0f0f0f0) (L 0xf0f0f0f) (L 0xffffff00cccccc00) (L 0xff00ff0033003300) Z Z Z) (N (L 0xffffffff) (L 0x303030313131313) (L 0xaa00aa00ff00ff00) (L 0x33003300) (L 0xfffff0f0ffffc0c0) Z Z Z) (N (L 0xffffffffff00ff00) (L 0x3f003f003f003f) (L 0xfafafafac8c8c8c8) (L 0xf000f333f333f) Z Z Z Z) (N (L 0x303030303030303) (L 0xffffcccccccccccc) (L 0xffffff00ff00ff00) (L 0x101010133333333) Z Z Z Z) (N (L 0xffff0000ffff) (L 0xffc0ffc0c0c0c0c0) (L 0xff333333ff) (L 0xa3a3a3a3a3a3a3a3) Z Z Z Z) (N (L 0xfafafafafafafafa) (L 0xfcf0fcf0fcf0fcf0) (L 0x30f030f030f030f) (L 0xc0f0c0c0c0c0c0c0) Z Z Z Z) (N (L 0xf0f0f0f080808080) (L 0xffff0000) (L 0xc0f0c0f0c0c0c0c0) (L 0xccffccff00ff00ff) Z Z Z Z) (N (L 0xf0f0f0f0f000f000) (L 0xcccccccc00000000) (L 0xf000f000ff00ff00) (L 0xf0fff0ffffffffff) Z Z Z Z)) (N (N (L 0xf0f0f0f000000000) (L 0xf000f000f000f000) (L 0x33ff33ff) (L 0xffffffcccccccccc) (L 0xff03ff03ff33ff33) Z Z Z) (N (L 0xffffffffc0c0c0c0) (L 0x3030303030303030) (L 0xc0c0c0c080808080) (L 0x33333300) (L 0xffffffff33333333) Z Z Z) (N (L 0xaaaaaaaa88888888) (L 0x3f3f3f3f3f3f3f3f) (L 0xfafafafaeaeaeaea) (L 0x33003333333333) Z Z Z Z) (N (L 0xababababbbbbbbbb) (L 0xffffffffcc00cc00) (L 0xffffff00ffffcc00) (L 0x202020222222222) Z Z Z Z) (N (L 0xfc00fc00cc00cc00) (L 0xffffffff88888888) (L 0xffffffffff) (L 0xab00ab00ab00ab00) Z Z Z Z) (N (L 0xffffff00ffffff) (L 0xff00ff00ffffffff) (L 0x30f030f33ff33ff) (L 0xcc00cc00ccffccff) Z Z Z Z) (N (L 0x33003300330033) (L 0xff00ff3fff3fff) (L 0xc0f3c0f3c0f3c0f3) (L 0xee00ee00ee00ee00) Z Z Z Z) (N (L 0xf0f0f0f0f3f3f3f3) (L 0xeeeeeeeeeeeeeeee) (L 0xf0f0f0c0c0c0c0c0) (L 0xf3f0f3f033003300) Z Z Z Z)) (N (N (L 0xc0c0c0c0c0c0c0c0) (L 0xff00ff00f000f000) (L 0xff000000ff) (L 0xffffffff00330033) (L 0xfff0fff0ccc0ccc0) Z Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0x8080808080808080) (L 0xccffccffcccccccc) (L 0xffccffcc) (L 0xffffffffccffccff) Z Z Z) (N (L 0x8888888888888888) (L 0xccccccccffccffcc) (L 0xfcfcfcfc00cc00cc) (L 0xcc00cccccccccc) Z Z Z Z) (N (L 0xf0f0f0f0a0a0a0a0) (L 0x303030303330333) (L 0x333333ff) (L 0x303030300000000) Z Z Z Z) (N (L 0xf0f0f0fffffffff) (L 0xc0c0c0c0c0c0c0c) (L 0xf000f000f000f) (L 0xababababaaaaaaaa) Z Z Z Z) (N (L 0xccccccccccffccff) (L 0xfff0fff0f0f0f0f0) (L 0x33ff33ff33ff33ff) (L 0xcc00cc00dd55dd55) Z Z Z Z) (N (L 0xffc0ffc0ffc0ffc0) (L 0x3333333333003300) (L 0xc0ff0000c0ff0000) (L 0xf000f000c000c000) Z Z Z Z) (N (L 0xfafafafa00000000) (L 0xf0f0f000f0f0f000) (L 0xf0f0f0f0c0c0c000) (L 0xf3f3f3f333333333) Z Z Z Z)))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 18 15 (N (L (p [0x1ff65fec6bda,0x3fb23f687ecefd1c,0xfa9af40fe81dd29f,0xa53b46fe8df54bf2])) (L 0x9fdadfb) Z Z Z Z Z Z)
def p9u3d2 := pageBank E 10 114 25 (N (L (p [0xe0d,0xf50606da868d3d43,0x49fea3a0df50d077,0xa46807d23429e912,0x25f91612fc83897e,0x42c4bf20c25b9111,0x2fc84097e4404bf2])) (L (p [0x2c0d,0xfd0706fe85837d41,0x81b7a220df5001a7,0xe84037d4401bea00,0x4ffd000efe8683bf,0x23403f91a14fc8d0,0xa7644837d4581bea])) (L (p [0x61,0xfd080a7688053b40,0xd1fa005bfd14077,0xe4a007f22429da2c,0x14ed0b0a768a187b,0x418295a2214ed143,0x476ad853b4241bfa])) (L (p [0x1001,0xfd1000fe8004ff40,0x41df90e01dd0b00e,0xe80933742803ba02,0x39d0800ee880077,0x44c03ba0001fc960,0xa7e83853b42c29fa])) (L (p [0x2c26,0xbd07135e8589af44,0x44d7a0031bd08135,0xe8809af42403ba2c,0x1dd0700fe85807f,0x40099fa000afd060,0xce8000ef44403ba])) (L (p [0x160e,0x7d06075e8883bf40,0x35fa006ffd08077,0xe80087f4181c7a22,0xe7d0e0d3eb7839f,0x4201cfa200e7d210,0x73e8003bf2244d7a])) (L (p [0x2,0xfd80017ac00a3f40,0xbfb0005ed8b04b,0xec0057f42c0d7b00,0x88bd00587e83823b,0x600affa001efd090,0x73e8b039f41c1cfa])) (L 0x8ff40039fa))
def p9u3d3 := pageBank E 9 183 32 (N (N (L (p [0x68d003a9693c03e9,0xe83403e9b03429e9,0x34c3e968d029e9,0xe83429c900343de9,0x84bf200084be2,0x144bf200144bd2,0x58244af258184b72,0x38204bd20001cbf2])) (L (p [0xc4217a000803fa,0x803ea00a003f9,0x1403fa001403da,0x582402ba00042bf9,0x280efa000035f9,0x5818033a001c077a,0x2c077a382003da,0x20077a015c03f9])) Z Z Z Z Z Z) (N (L (p [0x3439e9003451e9,0x383469ea004c1be9,0x16c1be930341d69,0x68d01de9003435e9,0x693c1de900841be9,0x342be9483403a9,0x383403e900281be9,0x3034032900340769])) (L (p [0x1c34fa38201cda,0x15c1df900781cf9,0x181d7900441df9,0x201df900084d7a,0x84d6a00144d7a,0x144d5a58244c7a,0xc40f7a002c637a,0x38204d5a00c4117a])) Z Z Z Z Z Z) (N (L (p [0x7403f9b03429f9,0x383429d9583429e9,0xd029f9403429c9,0x803429c9007429d9,0x3df9483429d9,0xb03429d9583429c9,0x303429596850d1c9,0x3447e90034f1ea])) (L (p [0x1459da000059da,0x2c46fa00242afa,0x180b5b00182b7a,0x2d117a002051da,0x1cafda000055f2,0x81cfa00081cea,0x141cfa00141cda,0x58181c7a02c01df9])) Z Z Z Z Z Z) (N (L (p [0x88341de900d01df9,0x3435f940341de9,0x13c1df900002bf9,0x483403b9383403f9,0x583403e900281bf9,0x3034033900340779,0xd003b9403403e9,0x803403e9013c03f9])) (L (p [0x61fa,0x9fa000819e3,0x809ea000009ea,0x59fa00080bcb])) Z Z Z Z Z Z) (L (p [0x5818295a003447f9,0xf1fa003439f9,0x81bea003451f9,0x141bea00141bca,0x58241aea58181b6a,0x1c69fa000027f9,0x38201bca38341cf9,0x58341ce930341d79])) (L (p [0x1429da00502bf9,0x43f901841cf9,0x5035f940501dd9,0x16c1df9585003f9,0x18403f9002829f9,0x50077901a003f9,0x16c03f9004c29f9,0x582428da00502bd9])) (L (p [0x5804073a3820039a,0x4004073a8004073a,0x7803b9384c03ba,0x2403b9001c03f9,0x2c03f9000015f9,0x779002003f9,0x4003f9005039f9,0x829da000829ca])) (L (p [0x40077a007803f9,0x1c27fa000c1d79,0x40041df9008403f9,0x4c1df9000039f9,0x47f9000803ba,0x803aa001403ba,0x14039a01bc03b9,0x501c02ba3804073a])))
def p9u3d4 := pageBank E 8 141 40 (N (N (L (p [0x9e90068d0,0x51e900384c1be900,0x30342b6900501c1a,0xe900383407697068,0xd003a900693c0769,0xe83407690069e0,0x29e90000a81be100,0x9409f100109409,0xe10010144bc20030,0x144b5200000055f1])) (L (p [0x8f3e200003009,0xe200000809e90000,0x1409ca00000859ca,0x18595a000015,0x115a0000101cf900,0x10301ce20010101c,0xe90010141cca0030,0x141c5a00000834fa])) Z Z Z Z Z Z) (L (p [0x38340779005834,0x7690038d003b970,0x403403c900403407,0x6900803407690001,0x3c07790000740779,0x1e029f9006850,0x39f800103429c900,0x283429c9b0483428,0xc9b0303429490000,0xc01be900003409e9])) (L (p [0x1c27f9004034,0x51c90010341ce900,0x28341ce90028341c,0xc9b030341c690038,0x3434f97040341cc9,0x182b79001034,0x3e90068a003f800,0x283403e900283403,0xc9b0483402a90050,0x1c1af9b030340329])) (L (p [0x103029c2001050,0x9c900285003d900,0x5850077900018407,0x790001a007790001,0x6c07790048502ad9,0x30502b59000000,0x61f900000009f900,0x3459e900283459,0xc900583446e90030,0x141b4a0000d051f9])) (L (p [0x2804071a704004,0x71a00f004073900,0x803f900000803,0xe900001403f90000,0x1403d900582402b9,0x280ef900001c,0x77900002c077900,0x382003d900002007,0x7900004007790000,0xc029f900005009d9])) (L (p [0x15c0779000078,0x7790000a803f100,0x4c51f900400c1d,0x7900008407790000,0x1003b900103003a2,0x101003a9000010,0x3a9001014038a00,0x500802ba00500802,0xaa001004073a0010,0x4072a002804073a])) (L (p [0x28b003d90000b0,0x3d90048042ab900,0x2804fa00002804,0xea00002850f90030,0x14031a000008077a,0x8076a0000a0,0x779000014077a00,0x14075a00000c2b,0x790040a003d90038,0x20075a00395c03d9])) (L (p [0x834ea000010,0x4d790010304d6200,0x10104d690010144d,0x4a0000c4057a0000,0xc4056a0000c40b7a,0xc40b5a01881c,0x115a00001003f900,0x103003e200101003,0xe900001003e90000,0xb003f900101403ca])))
def p9u3d5 := pageBank E 7 71 40 (N (L (p [0x6028341c49001034,0x34e900001003f850,0x68b003c80050081a,0xe900503450f86028,0x3403090010340769,0x68a00778002834,0x769002834074980,0x68a003c870403407,0x4900983451e80180,0x3429e800289409c1])) (L (p [0x2020040729002004,0x729202804070a00,0x103003e100101003,0xe800101403c90000,0x2804f900002804e9,0x80779000008,0x769000014077900,0x14075900382007,0x5900605009c10028,0x50075900001409c9])) (L (p [0x1007690000b0,0x779001014074a00,0x28b007590000b007,0x590040a007590039,0x5c07590000a80771,0x601003a1002810,0x38900501002b9a0,0x103002a2a0101002,0xa900501002a90020,0x407392060040722])) (L (p [0x28104d490000c4,0x979018808196201,0x880809690188080b,0x4a0011e403e10060,0x1003e100281003c9,0x10b003c9000028,0x8f900500818e200,0x500808e900002808,0xe900001007790010,0x3007620010100769])) (L (p [0x30,0x9e10060101ce100,0x28101cc900001034,0xf900103034e20010,0x1034e90060104d61])) Z Z Z)
def p9u3d6 := pageBank E 6 23 40 (N (L (p [0x281007490010b0,0x749a0601002a1c0,0x2004072150200407,0x900601003e00050,0x818e100500808e8,0x10300761001010,0x768001014074900,0x281003c800002808,0xf800001007785068,0xb007488068a00748])) (L (p [0x6010,0x34e1018830096101,0x88140949005008f2,0xe100503008e10011,0xe407610060100761])) Z Z Z Z Z Z)
def p9u3d7 := pageBank E 5 3 31 (L (p [0x140c0238,0x300803b028100748]))
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 25 16 (N (L (p [0xdfa0d7ae7fa8ffa,0xe3fa23fa49fad5fa,0x11fa21fa25fa5dfa,0x31fafffa1df903f9])) (L (p [0x73fa,0x13fa2dfa0ffa8dfa,0xfdfa17fa77fa45fa])) Z Z Z Z Z Z)
def p10u2d2 := pageBank E 10 191 26 (N (N (L (p [0x600de40,0x7f90101de40007,0x794700fe44403f90,0x800fe44003f91200,0xfe4b803f95300fe4,0xa7f91800fe5fc0,0x3f91300fe40027f9])) (L (p [0x2203fe82,0xc45fa0017fe41873,0x7a0b037e818857a0,0x6211e818137a1603,0x5e8180f7a46035e8,0x18fd7a0b035e8ec0,0xd7a064056818877a])) Z Z Z Z Z Z) (N (L (p [0x18077e43,0x945f9002cfe400a3,0xf93900fe42403f90,0x900ee45803f90700,0xfe51803f97e00fe4,0x2c03f93b00fe4049,0x9f90a00fe40015f9])) (L (p [0x2fe80,0xbda0b0bfc8002f,0xf20b04fe82c12fa0,0xb03fe91816fa0b0a,0xfe4002bf9004dfe8,0x41fa0010768ec1,0x2fa003afe40223fa])) Z Z Z Z Z Z) (N (L (p [0x73077e40,0xedf947077e5c41d,0xf911077e4901df96,0xa077e43835f9000d,0x7e5bc1df908077e4,0x401df912077e4b81,0xdf921077e40043f9])) (L (p [0x903be85,0x80ffa3203fe80065,0xfa0203fe8080fea0,0x17e80005ea0036,0xfe80091fa00437e4,0x133fa0b0dfe8003,0x7fa0b02fe82c0bda])) Z Z Z Z Z Z) (N (L (p [0x70c7e80,0xcffa060c5e80163,0xfa120c7c800a1fa0,0x63fde801effa004d,0x7e8241df916077e4,0x1c1df90b077e4881,0xdf906077e4181d79])) (L (p [0x13dfa002f7e80113,0xf93904be9d0137a0,0x387ea7013fa0911,0xfe40047f900857e8,0x587dfa001f7e8597,0x7fa160e7e40039f9])) Z Z Z Z Z Z) (L (p [0x24087e84,0xf7f210047a84011,0xda100f7e4003df91,0x6097e81c25da0b09,0x7e84025da16177e8,0x81fa0b177e8b81,0x1da090c7e85831fa])) (L (p [0xf047e80,0x1ffa0f043e8001e,0xfa3b047e88811fa0,0x6045e89011fa3804,0x7e85821fa0020fe8,0x2c21fa0b087a8882,0x1fa06085e80205fa])) (L (p [0x3b08fe81,0x8237ac508de800dd,0xfa00897e8900ffa4,0x6127e82c49fa001b,0xfe42cd5fa39047e8,0x2411fa16047e81c1,0x1fa07047682c11fa])) (L (p [0x621da81,0x8d7720b39fe82c8f,0xfa00395e80093fa0,0x24be82ce3fa0054,0x7e4e423fa0908fe8,0x5823fa0708fe82c2,0x3fa5f08fe800bffa])))
def p10u2d3 := pageBank E 9 546 35 (N (N (L (p [0xb04ff2000,0x709fe4008c13fc80,0x4debf90000443f2,0xb09fe4007613f,0xc800182779000996,0xaf200002d5e4008e,0x13fc8004c7bf9000,0x9823f2001009fe40,0x2612fc800b827f9])) (L (p [0xd80772160,0x500fe42c0a01ec80,0x1403f90002807b2,0x161700fc4002e01f,0x88582403b90b0480,0x5f2160900ae42c0e,0x1fca302c02f9004,0xd80772002000fe40,0x4001ec9d82402b9])) (L (p [0xabf2002,0xa0f7c400002af880,0x4839f9000104bb4,0x209728000a12e,0xd000482bf9000907,0xbb2002e0e7e40000,0x85fd000012dfa001,0x7017b4000b203e80,0x5c15fc8010011da])) (L (p [0xb031aee4000,0x86fe800e605ed00,0x1cc2bf9000291fb4,0x470afe4001672b,0xd0000155f9008492,0x5f40049553e40001,0x8fd001c40bda000,0x5925f400710afe40,0x16a8fc8027823ba])) (L (p [0xb0c3f2000,0x65fe400de1cdc80,0x24c39f90018073f2,0x187e4000e1cf,0xc8001c6bf900000d,0x7f20032017e8000e,0xcf90001c09f9001,0x900bd4040503f280,0x80e0cf10101c09e9])) Z Z Z) (N (L (p [0x5063f2001,0x801de4483001f880,0x14003f900001ebf2,0x7f01de4013401f,0xc8484c03b9070980,0x7f20013267e40014,0x13fc8004c0779001,0xe807f2005309fe40,0x7213fc8002427f9])) (L (p [0x390480572e80,0x900ce6701201dc80,0xf803f90903805f2,0x120700ae4080e01f,0xc8101c03e9000100,0x7f2000200fa400da,0x1fc801140ff9002,0x400772009900fe40,0xf6fc8586c03b9])) (L (p [0x7841d42c1,0x4768008208ed12,0x4011ca003d87be2,0x10157c4002c1ef,0xc8002c3df9000587,0xbd20000707e40044,0x1efc800183d79001,0x207bf200080f7a40,0x3a1eec8016c3de9])) (L (p [0x331af4160,0x602d68000c05bd00,0x180b5a0b0305ee4,0x60bdc82c0c423,0xd05818127a0b0305,0x6f200060ade4000c,0x20ad00018eb790b0,0x3202b4160621da80,0x19206bd64818876a])) (L (p [0x34bf2005,0xe04be80000a9fc80,0x25aff9003a08ef2,0x9455e4013823f,0xc8008d157900003f,0xbf200236c7e40000,0xd3fc80058cbfa000,0x197f4003e0e7e40,0x1761cfc8005927f9])) Z Z Z) (N (L (p [0x103d807e20e1,0x200f642c2401fc80,0x2825f9000900ef2,0x201200f64008001f,0xc858b803f900050b,0xbf2002e01de400a6,0x3bc8002ca7f9000,0x314ef2121800ee41,0xc3001fc8019c03f9])) (L (p [0x23967f2000,0x5cfe400b211fc80,0x90b3f90000417f2,0x59047e4000c51b,0xc80044a3f9000023,0xbf2000828fe40001,0x1fc8014425f1002,0x8863e2005e00fe40,0xe001fc8000015f9])) (L (p [0x8073f2000,0x56fe4000002fd00,0x400bda0005905f4,0x100afe42c3610f,0x50002c05ea000000,0xbd4161002f282c20,0x17f1058402be9000,0x8057d2001017fe40,0xe3fc800406ff9])) (L (p [0x317af4000,0x637e8000c05ed00,0x182bf9006381af4,0x653de71c0c423,0xd031094e7900031c,0x2f4000611de4000c,0x1cbc830240e7a000,0x30ca740006015e80,0xc02b5000190d79])) (L 0xa5fc8000123fa) Z Z Z) (N (L (p [0xa04007f2000,0xa047e4181001bc80,0x2007f9080080ef2,0x801de400c408f,0xc80000c5f9002080,0x7f2161000fe42c20,0x1f48002821f9060,0x8006f2001001fe44,0x203bc800400779])) (L (p [0xb087f2000,0xb10fe4004421fc80,0x1843790010afbf2,0x5f7e4004821f,0xc8008411d9001084,0xbb20c18075e40162,0xefc8006035f9120,0xc03be20050077e41,0x81ca2bc80018b379])) (L (p [0x10023b4000,0x83afe4880e08ed00,0x205ff90604822f4,0x2c06045e8180e08a,0xd0003c0d7a000781,0x8f44807047680010,0x37fc9c01c11da000,0x78e3f4000f1c3e80,0x1056fc8000209fa])) (L (p [0xa7e2000,0x6dfe4000054fd00,0x811fda002a083b4,0x4a7e4000094e,0xc8000179f9000033,0x3f20022017e80044,0x2f5000880bfa001,0x1017b400220afe40,0xe2ffc8002c5ff9])) Z Z Z Z) (N (L (p [0x880ef2006,0xe00fe4000013fc9c,0x82003f90904007f2,0x120800ee4581001f,0xc8382003f9070400,0x7b2160800fe43c10,0x1fc8003c03f90f0,0x4005f2000f00be4e,0xc1001fc8400499f9])) (L (p [0xf04039f2000,0xf073e488100efc83,0x201d7900041dbf2,0x4808077e4e0100ef,0xc8002035f9005a82,0x3f20041073e40020,0x1afc8004835f9002,0x39f2002e0d7e40,0x421afc908201dd9])) (L (p [0x2823b41e0,0x70436800104bfc80,0x33fa0000017f4,0x2f68001e097,0xd0003c0efa000012,0xff21e19043e83c0a,0x86d0782096f9000,0x7865f4000f02be80,0x1e056d0003c96f9])) (L (p [0x2857f2000,0x50af64002e15f885,0x8242af900058fff2,0xb1ff64001629f,0x8800242bf9000385,0x7f20000677e40186,0x15fc800fc2bf9000,0xfff2003f0af640,0x3fec800a42bf1])) Z Z Z Z) (N (L (p [0xb00ef2000,0x701de4008c03bc80,0x1f80779000580ef2,0x3b01de40006acb,0xc800cc0779007e80,0xef2006301de4008e,0x3bc8484403b9070,0x8807f2005f00fe40,0x1411fc830440339])) (L (p [0x60883af38a1,0x1075e4002276fc80,0x3c423f90000343f2,0x58077e400121ad,0xc8001c35f9000306,0xaf2010b0d5e40022,0x1afc8025435f9000,0x257f200580d7e40,0x58fc838201dd9])) (L (p [0x4f023f4000,0x844fe4000066fd00,0x2047f9001f023b4,0x80e7e4006408f,0xd0000811ea090382,0x1b4640704768080e,0x8e50000811da000,0x281fb4006d047680,0x1015fc8006411fa])) (L (p [0x4b817b4000,0x50bfc8000a17e900,0x240bda000485fe4,0xb11fe42c12056,0xd000240afa000481,0x5b416090bbc82ce8,0x93d0582446f9000,0xd81ff400070bfc80,0x16487d0006c2bf9])) Z Z Z Z) (N (L (p [0x604806720c0,0x700de42c0c01bc80,0x280d79000000ef2,0x3901de4000e03f,0xc8002c07f900000c,0xff2000031fe42402,0x39c8380407790b0,0x80ef2004c01de40,0x1403bc800240779])) (L (p [0x87f2001,0xb077e4000a0efc80,0x141dd9000b83be2,0x1609073e418840e3,0xc858181d79064003,0xab20c43075e41886,0xeb4831ac1d71000,0x328ef200063b5e40,0xe40ebc801241cf9])) (L (p [0x2f81af4000,0x6375e80000aefc80,0x195f9001200bd4,0x24246e8004886f,0xc800900bfa001201,0x7b400240afe4000e,0x37fc801186ff9000,0x58dff20000647e40,0xa6aed001a82bf9])) (L (p [0x38bf2000,0xb04be800169fbd00,0x2c9bf90000137f2,0x1b02fe8003605e,0xd058080bca002501,0x7f4000202fa8021c,0x5ed00015f1da002,0x5017b4000202f680,0x405e5000145bda])) Z Z Z Z) (N (L (p [0x90093172009,0xfe4001201dc85,0x1c02f90b05005f2,0xa1d5e400003ab,0xc80029f5f900052e,0xbf2000a1cbe40014,0x9dc8005814f9000,0x501ff2000a03be40,0x160a7c800ec14f9])) (L (p [0xc08ff2001,0x80e7e4000418f500,0x107fa00000dbf4,0x1b76800ce097,0xd0000143f9003381,0xaf42c120c7c81c24,0x18e90001ca1da000,0x377f200000d7e40,0x40efc800081de9])) (L (p [0x8a27f2001,0x111fe400221cfc84,0x81c22fa0001047d4,0x327e8000a11e,0xd000442bf90008a1,0xff20000497e800be,0x97d000010ff9001,0x47b400113afe45,0x80c119d0301c237a])) (L (p [0x3813d2000,0x9013e8002c02fd00,0x819f20001013f2,0x27e40012027,0x50005805ea000109,0xfd400c4017a80004,0xcf50000819e2000,0x1013d20000027a40,0xdafc8000169f1])) Z Z Z Z))
def p10u2d4 := pageBank E 8 578 40 (N (N (L (p [0x12027b9000014,0x27f900001427d900,0x8027f900008027,0xd900302427390030,0x1c2779000000a579,0x384cb57900001c,0xb57900384c7bd900,0x1687b7900384c11,0xd900016811790000,0x40b57900384c25d9])) (L (p [0x1981c06790058cc,0x67900398c077900,0x1f4077990384402,0xb900104403e90001,0x9003f900024803f9,0x2f82402b900501c,0x22f9603844033900,0x5018233900484407,0x3900384407790001,0x7c07790031b80339])) (L (p [0x19403f9003830,0x3f100381003f820,0x281c03c920383003,0xe10158080fe92038,0x1003e800480802f9,0x480802b9001030,0x3f100101003f800,0x1003f800480802,0xe900480802a90010,0x9c03e900103003e9])) (L (p [0x1980eda003820,0x6bd901900811ca00,0x382009c900002009,0xd900002053f10000,0x20eff900c81c10da,0x20d9f1000000,0xeff900003c46f900,0x640efa007820ee,0xf900c81410da0078,0x20d8f100003ceef9])) (L (p [0x2408e9000058,0x9e900043c09e900,0x1079e900041c09,0xe90000119be90000,0x7409c9000011bfe9,0x7c09e1000001,0xd3f10000149bf900,0x27c0b5a0000149b,0xd900d8080bca0058,0x1409c9000014abf9])) Z Z Z) (N (L (p [0x394003d9000140,0x77900001cf5f900,0x48f5f100026807,0x7990384c02b90010,0x4c03e900501c26f9,0x384c07790038f4,0x3d90000f4077900,0xf827f900481c26,0xf90000ac0ff90010,0x1c27e900000827e9])) (L (p [0x264077900586c,0x73900006c073900,0x5814077900581407,0x5900001407790000,0x14075900585c0771,0x5c0771005824,0x67900581c077902,0x302c067900026c07,0x3900008007790000,0x8007590003d00779])) (L (p [0x10034f9000084,0xb1f9000001f7f900,0x6c43f90000840b,0xd90000842ff10000,0x3c42d900906035f1,0x197339012164,0x11e90000191d3900,0x23825f100314431,0x71000144a1f10002,0x4403f902f02402b9])) (L (p [0x190f79000019,0x5d79000001d5f100,0x61f900009009,0xe90000086fe90001,0x206fb90000146ff9,0x146fd9000320,0xef90000214bf900,0x157f90000c011,0xf9000001d9f90000,0x206bf900002009e9])) (L (p [0x91be9000009,0xa9e900480818e200,0xb00819e20010305b,0xc200480808e900b0,0x809e900009c09e9,0x31009e9000008,0x79e900103009e100,0x3009e900003009,0xe100107409c90010,0x7c09e10000083fe1])) Z Z Z) (N (L (p [0x2880f9000100,0x7790058b8077900,0x14c0bd900014c2f,0xf100106003e90002,0xc03f90000d803f9,0xd803d9033824,0x2b900501c30f900,0x3860077900019c07,0x7970906003d10050,0x4831f10090600771])) (L (p [0x28040779002804,0x759b04804063900,0x240077900501c06,0x7900582806790001,0xc007790000013b79,0xf8077900481c,0x67900101c077900,0x101c076900000807,0x7900000807690001,0xb407790001200739])) (L (p [0x10141dc9004814,0x1cd90030141d5900,0x305c1d7100010946,0x7900000835f90000,0x835e90030443539,0x254b1f900001c,0xb1f90078181c7900,0x78e01cf900302035,0x7900016011e90000,0x3d6af900010434f9])) (L (p [0x1a3f90001c8,0xb5a0001c82b7900,0x125aaf9000001ad,0xf90001240ada0001,0x242af9000001dff9,0x480822ea000044,0x9e90000015ff900,0x4453f1000001e1,0xf900304439390030,0x8236a000018c97a])) (L (p [0x101c79e900281c,0x9c900383009e100,0xc809e900381079,0xe900040009e90000,0x839f900003009f1,0x83ff1000024,0x8f900005809f900,0x7409d900007c09,0xf10000003ff10000,0x839e90048084eea])) Z Z Z) (N (L (p [0x400779000104,0x779005840077900,0x584007690081ec07,0x7100104803d90010,0x4803c900284803d9,0x501c24d9003848,0x759005848077900,0x8048075900021403,0xf900025803f90170,0x1403d900590002f9])) (L (p [0x30140379003014,0x359b03024023900,0x50180e790058280c,0x7900001c07790000,0x2c07790001780779,0x807f9000008,0x7e900001407f900,0x1407d900001cc7,0xf990380406390010,0x407790010040769])) (L (p [0x103025c2000008,0x5bca00104809c900,0x4809c9000001cd,0xd9000001bdf90001,0x2af900000165f9,0x6009e9000008,0x6dca0000186d5a00,0x19437900906039,0xf100104831c20000,0x55f10010301de1])) (L (p [0x30fc2b59000018,0x7f590030a42b7100,0x18537100001929,0x5900001979790000,0x19f35a0032002b59,0x3014874a00310c,0x2b69000019815a00,0x19417900330087,0x4a00310d41690030,0x14d7520031ac2b71])) (L (p [0xc1f9000194,0x39f90000f861f900,0x1e5f900024c61,0xf90000c1d7f90000,0x1c61f900001d7bf9,0x17bf9000008,0x6bf90000c809f900,0x1c79f90000086b,0xe90190080bca0190,0x819e201900809e9])) Z Z Z) (N (L (p [0x198200779003988,0x11d90002e0117900,0x1cc5f900000803,0xf900801403d90059,0x402f9b0d84003a9,0x580803e9000008,0x3e9b0801403c9b0,0x805c03e10000e821,0x7900002882f90058,0x2820f900582820e9])) (L (p [0x2805e90050e8,0xe7900501d74f900,0x50080ef90050080e,0xe900002804f90000,0x2804e9000028daf9,0x280af9000028,0xad900002840f900,0x2840d90031c003,0x3960481c02390030,0x803790030080369])) (L (p [0x80206fc9000014,0x3dd900586c3de900,0x58143dc900585c3d,0xe1000001d1f10000,0x3c3ce900007455d1,0x5855f100002c,0x55f100008855f100,0x18557100009055,0xf10000a9cff10000,0xc025f900004809d9])) (L (p [0x30080969000018,0x969000019697100,0x194d790031280b,0x1a0030080b4a0030,0x142f520031080a5a,0x30240a7a003024,0xa5a0030142b5900,0x305c2b710058187f,0x5900581853710031,0x82a790000199f79])) (L 0x1e7f9000058c1f9) Z Z Z) (N (L (p [0x382007d9904004,0x739704004075900,0x4130077900502007,0x79004820077900b0,0x2007790038200779,0x38200759005820,0x779007820077900,0x3c077900782006,0x7900003c067901d8,0x20077900400d5979])) (L (p [0x15003f901023c,0x3d902a08003d900,0x4a4002b90002d803,0xf900500802f90050,0x802e900501402f9,0x501402d9005824,0x2b90000280ef900,0x2a07f9000028bc,0xf90000287cf90000,0xe80f7900002805f9])) (L (p [0x6c05ea00002c,0x9e900000819e200,0x809e900000009,0xe90000080bca0000,0x82fe200d8402be9,0x82be9008014,0x2bc900805c2be100,0x584053e10618402b,0xe90080a42be10078,0x6420ea0000215bd9])) (L (p [0x85fe9000014,0x5ff90000145fd900,0x14df90000197f,0x5a00001949790031,0x97e5a0031094879,0x195379000001,0xb379000018617900,0x3024047a00001809,0x79003024046a0030,0x84f6a0030081962])) Z Z Z Z) (N (L (p [0x782402b900781c,0x2f9f0c82002b9f0,0x282002d900786402,0xb900781402f90078,0x1402d901002003d9,0xa0382002d90000e8,0x117900501c10d960,0x4820033960382003,0x5900501811790000,0x20077901c8200779])) (L (p [0x4b81403d9000170,0xbd900285c03f100,0x285c03d100481403,0x9900485c03b10048,0x1402f900481402d9,0xb048140299004814,0x2b90048140299b0,0x485c02b1b3a02402,0x3900d81c03b90038,0x5c03f100592002b9])) (L (p [0x78189679003820,0x6fd90000016ff900,0x78e00eda0000e097,0xf90078e032ba0078,0xe00ada0078e096f9,0x3820add900003c,0xadf900003cacf900,0x1c3f900000009,0xf90001042af90000,0x4053f10058409be9])) (L (p [0x10142bc9004814,0x2ad90000fc0bd900,0x58247ed900006c53,0xf100001453f10000,0x1453d100582452f1,0x9df9000080,0x9dd900008809f901,0x100819e201100809,0xe900008809e90110,0x80bca0000085ff9])) Z Z Z Z) (N (L (p [0x1b8077900001c,0x27f900019803f901,0xf02003d900102003,0xe990382002d99038,0x20029920382003c9,0x281c03d902281c,0x11d900c82003b900,0x282003d9f0382002,0xd900006403b90000,0x1403f900001403d9])) (L (p [0x103003e1015808,0x3e90000ac05e900,0x101003e80001100f,0x790000088bf90000,0x88be900d81403b9,0xd8140399b01014,0x3c900101403e900,0x1700bf9000000b9,0xf900101403d90010,0x1403c90028b403d9])) (L (p [0x640afa00003c,0x94fa00003c04ea00,0x640ada0079280a,0xda0078080aca0000,0x3cd8f1000001dbf9,0x38205fd9000018,0xcd7a003020477900,0x3020397960481c10,0x5a0000180b5a0000,0x1897790078180a5a])) (L (p [0x1409e9000430,0xb5a000014abd900,0x1409d90250080b,0xca00101419c20010,0x1409c900001409c9,0x10142fc2000014,0x47d900005c47f100,0x1740ada0048080a,0xca00582514790000,0x1c9bf900027c2b79])) Z Z Z Z))
def p10u2d5 := pageBank E 7 348 49 (N (N (L (p [0x38,0x483003a880000e50,0x1d6400007091eba,0x20090104c02a9000,0x4c0801f40000140,0x209ba4000020980e,0xd2000010f403c900,0x1c7a03ac80000e,0x13027a0000090104,0xdd20000004c09e80,0x30240e131c80000,0xc0209da400000049,0x4a720000001ca579])) (L (p [0x10,0x1c1803b080080e04,0x1da0000090100cf,0x2000010300771000,0x80803bc0000000,0x401de0000090100c,0xd20000109c076900,0x81803b4800004,0xc01d84000c20100,0xed20000101007680,0x6c0a039c80003,0x60501c6401602028,0xe92000010140769])) (L (p [0x44df48000001b,0x27a40000006013c,0x20000001409c9000,0x2e04f080001e1,0x90f3a400000028ab,0xa20000604809c100,0x5a04e4800000,0x234f24000003481,0x392000000d809c90,0x24b2f880002,0x4180270400002060,0x6bc20000018003f8])) Z Z Z Z Z) (N (L (p [0x82403a480000a12,0x1d640000005215f,0x2000002140779000,0x12c03bc80005c0,0x501d640000b2000c,0xf20000c01003e800,0x86c01e4800014,0x20c3a4000000520,0xdf20000106007690,0x10603bc80000,0x3601de4000001b0,0xeb20020906003c1])) (L (p [0x48,0x802031480081801,0x1d840002b0100ed,0x2002020040768001,0x140203a480240a0,0x1018e4012050080c,0x32000002d8077900,0x2804033c800014,0x2019a40000a0280,0xcf20000501406590,0xca03bc80000,0xe0c01dc400007020,0xef00020281c0749])) (L (p [0xc81004e480000008,0xff440000007955f,0x20000006404ea000,0x1e047480001e0,0x52ab640001901015,0x940000792804ca00,0x3c0a0464800000,0x655de40000f031b,0xe20000001d6fd90,0x3c706c7880001,0xe072b3640000f0c9,0x597200007814acd9])) Z Z Z Z Z) (N (L (p [0x14027480000002,0x1de4000100280eb,0x2000059040679005,0x86c2003948000160,0x201da4000000100e,0xd200b08014074900,0x58402e03b0800024,0x400f600040c0900,0x782000010b403c90,0x10480801e400001,0x402093640000a010,0x4992000010480759])) (L (p [0x185602b480180404,0xda000c02028069,0x2006048140239003,0x240a010c8000140,0x6011e40000a03008,0xd2000050180a7900,0x280c052c800000,0x9101de4000000200,0xff00000103007e10,0x80803f400000,0x40501f2401202008,0xc72000020040778])) (L (p [0x30,0x24040c3100181202,0x21a40000613812d,0x2000030087969000,0x181804b080000c0,0x9021a400006020f2,0xd200003014094900,0x18ba052d001812,0x20292800006028a,0x6a20000484408e90,0x182204b480000,0x657de4000007e0,0x17b2000010206bc9])) Z Z Z Z Z) (N (L (p [0x78,0x1410032c80001e19,0x18e40000f0280cf,0x2000078140659000,0x801003ac80cc0e0,0x801964000075c022,0xb200000008c5e900,0x801fc000036,0x200ea40000b0200,0x7d00000103003e10,0x80801f400000,0x40500f24000020b8,0x7c20000002804f9])) (L (p [0x14047c0000143a,0x11a40000a01261d,0x2000050084ee9000,0x28040c748000140,0x2063840000a01011,0xd0000050080ad900,0x28040564800000,0xa2a3e40000a2a08,0x1b20060480802390,0x180801bc00181,0x202008a400c02138,0x652006010300361])) (L (p [0x80a1fe080009405,0x2724000050f8138,0x20000285c09c1000,0xba02650000120,0x50232400002028a7,0x820000481452d100,0x881804f0800044,0x50272400000020b,0xff0000010305fe10,0x8082ff400000,0x40517f2400006048,0x10f2000030091b69])) Z Z Z Z Z) (N (L (p [0x50,0x1c10032c80000066,0x1de4000004e822f,0x20001f0200759000,0x81003b480240e0,0x801964004070400e,0x920000281c075900,0x6410039c80000a,0x801d6401e070400,0xcb20000006407390,0xa03bc80000,0x501d640000f038,0xcf200f0c8200639])) (L (p [0x50,0x81801708000142b,0x13a40140202005d,0xa0101402c9000,0x14657c8000000,0xa027e00000a01033,0xc20000500809e800,0x280e0c78800014,0x7023e0014020383,0x1c200a0101c08e80,0x2874023c80000,0xa4c3e40000a010,0x31e20000500808f8])) (L (p [0x8081cf400001227,0x23a400009010f1d,0x20000483008e1000,0x581804f08000182,0xd027040001d06013,0x82000010743fc100,0x20c04f4800012,0x41e3a40001d0f81,0x382000010149bc90,0x6c0a04e480000,0x50ff4400002029,0x57920000283009c1])) Z Z Z Z Z) (N (L (p [0x12403bc80001004,0xfa000e08020079,0x2201c115900c,0x81c10014c8000320,0x700ae40320504005,0x320000c81402b900,0x3c040174800032,0x500a6401e020280,0x5920000319803396,0x481c10010c80280,0xc070416400007040,0xeb3207040040619])) (L (p [0x140801f400000082,0x2de40000001173d,0x20000281003d8001,0x141801e080080a0,0x400f200000502007,0x90000002080b5900,0x8b805e480080a,0x1700f040005d0280,0x5b20090101402c90,0x48080a014480000,0x4e00fe000020270,0x7b00000501002f8])) (L (p [0xc01cfc0000000,0x41afe000002028d7,0x92000010306be100,0x80835f4000064,0x502724000320601,0x3c2000003fc09e90,0x81cfc00000,0x1d0ff4400009012,0x35d20000103039e1])) Z Z Z Z Z) (N (L (p [0xcc04033480006605,0x19e4000330280cb,0x20000118c0769000,0x1cfa03ac8024041,0x100aa40001102007,0xd00000500822e900,0x14647c801804,0x1100ca4000063200,0x67200a0301c22390,0x13a119c80240,0xe11018e400002088,0xed2000001900779])) (L (p [0x9c0801f400081804,0xf800000c02007d,0x601003e0000,0xac0801f40000002,0xb027a00041d02007,0x900020f81003e000,0x444bc800000,0x45027e0000000111,0x2d2000011140bc90,0x88a0cf080000,0x445027a003602028,0x71200b0281003c8])) Z Z Z Z Z Z) (N (L (p [0x80a03ac80000405,0x1d24000051680eb,0x20004b8140759000,0x142e03b880000a1,0x701d44000090280c,0xf200004814065900,0x6c0e039c80000e,0x1701dc40000b2400,0xc720000015007790,0x811e03ac8000a,0x82001d6400000770,0xef2000198080679])) (L (p [0x28,0x1c0801e4001c1804,0xf800002b03813d,0x601003f0000,0x2408017c00003a0,0x400f600001f02007,0xe00090109c02a900,0x4808180170802404,0xc00a840040c1680,0x7820091580802a90,0x90201e480000,0x47c00f8400009158,0x9d20090101002e8])) Z Z Z Z Z Z))
def p10u2d6 := pageBank E 6 196 49 (N (N (L (p [0x10,0x480803a400006c04,0xf200000a0c011d,0xc0100768000,0x86c03a48048300,0x400f00004120c00e,0x820000504c08e800,0x4c0803b400007a,0x400f20000021e80,0xe920000484c08e80,0x302404131480000,0xc13025a000009039,0x487200000008a569])) (L (p [0x28048c7400287402,0x61840000a4c031c,0x200a010305ac1005,0xe80404340000140,0x245ba00000a13811,0xd000a0103008e000,0x28180474000014,0xc02380014020e81,0x19000a0107c08e00,0x280a046c00280,0x4050630401402028,0x11900000501408c8])) Z Z Z Z Z Z) (N (L (p [0x803bc00003602,0x1ca40000b0200ed,0x10300761000,0x80803b40000040,0x501d24000020b80e,0xc200c0901003c000,0xb40801e4000004,0x6900f200000a0901,0x1b000a0103024c10,0x500824046400002,0x40401d600040c090,0xe82000010b40749])) (L (p [0x90405a48000b805,0x272000a17020078,0x90281002c8005,0x300801700000142,0xb023a00140502005,0x9000000028c0f800,0x281804f000280e,0xc02380000000523,0x1f00000503008f00,0x2874043c00000,0xa45be00000a0e8,0x11b00000507c08f0])) Z Z Z Z Z Z) (N (L (p [0x38,0x200803a400640e08,0x1864000190380c7,0x2019028200619000,0x640a031c80001e0,0x2019a4000190280c,0x3200f01014064900,0xc404f4000036,0x400ea00000c0200,0x7c00000281003c80,0x5c0801f000000,0xa023e00000a010,0x31c20000500808e8])) (L (p [0x60,0xb40801e000010204,0xf200007c02007c,0x48ac08e800e,0x8300801e000083a1,0xf00f000000022012,0xf0000011100b4900,0x8880cb0800004,0x44025a0000450281,0x3900002283009e00,0xd8140801c400000,0x5c027a000a0c020,0x7800050f81003c0])) Z Z Z Z Z Z) (N (L (p [0x198,0x818033080cc0404,0x19a0066020280c9,0x2000318100768000,0x8fa03a48024220,0x400aa00000a08811,0xd000608810032800,0x5018041114802404,0x11018a4000110200,0xed00000c80802a90,0x3c08017400640,0x40500a2401e05020,0x590000040100768])) (L (p [0x8dcf400000a04,0x2af20000002e8119,0x2000060105fe0000,0x14082fe40018120,0x21e0a400c0906010,0xc200604810782900,0x30240a0424800000,0x19023a40000f0115,0x5920000c81408c90,0x3c94046480003,0xa1f00f4001227020,0x5500090601002e0])) Z Z Z Z Z Z) (N (L (p [0x3,0x80803b400083a04,0x1d200041f0200ec,0x1b010140709005,0x8140803a400000a0,0x401da0000050200e,0xb000202830074100,0x10140803a400000a,0x401d20004050b80,0xe820002e81406590,0x48080a032480000,0x4e01de000020270,0xeb0000198100678])) (L (p [0x140835e400001,0x8041af8000000720,0x13d00000601039e0])) Z Z Z Z Z Z) (L (p [0x38,0x300803b000001804,0x1dc0000090200cf,0xe8100758000,0x7c0803b80024042,0x7018a4000004200a,0xd200901030066100,0x10305a03a0800004,0xc101d24000025980,0xec20090101006680,0x9c0803b400081,0x80401d800000c020,0xed0000060100760])) (L (p [0x50,0x1804052480001804,0x1f80000050200f9,0x1202060040621000,0x90203a48000047,0xc01d84018040080e,0xc000015810076800,0x28100203a448080a,0x1018240000a0200,0xcf000a0103006610,0x500808033400280,0x4050192400000300,0xef0005038100748])) (L (p [0x144e7c00001420,0x2736000c09020047,0xc09010300221003,0x24560214b024040,0x4008a000c2702006,0x5000606010036000,0x185604b400180a,0x400d2000c5d0280,0x432c090101402090,0x280c043c00280,0xc02138a401406010,0x30c200a030080868])))
def p10u2d7 := pageBank E 5 64 48 (N (L (p [0x503008e00000,0xd810072800006010,0x760000028100748,0xb810076000a0,0x604808c000005008,0xd2c800c090100740,0x1681007480000,0x11a407480001b010,0x7480120c0100740,0x1e81007480060,0x484c082800004808,0xa429000001480968])) (L (p [0x1b0281007080050,0x601007400050f810,0x7400050b8100740,0x90281006480330,0x6010066003302810,0x6480003e8100748,0xa0304408280090,0x881006280000c810,0x2a8019028100288,0xc80806290000,0x7810066801901014,0x60900f028100648])) (L (p [0xa03030086000a0,0x3014084800040810,0x7480003e0100760,0xa06010066000a0,0x281006480000e87c,0x75000004a100429,0x91381006280000,0x210096800906010,0x66000c168100740,0x6081007480005,0x9810076001d06010,0x7400020e87c0740])) (L (p [0x2201409480002,0x2030096000041014,0x948000050743ed0,0x503118e000a1,0xd030086000005031,0x16e000a060b408c0,0xa0e83008c000a0,0x10743ec000a02830,0x8c000a0287c08c0,0xc090601002200060,0x48ac0828c0902810,0x20800a0309c0828])) Z Z Z Z)
def p10u2d8 := pageBank E 4 4 41 (L (p [0x2508041,0x4003204018a32050,0x200c100049480828]))
namespace Cp9u3d7
def R := chunk B p9u3d7 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe noNext ok
theorem a0 : R 0 3 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk B p9u3d6 p9u3d7 3 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem a0 : Q 0 [0xf,0xe03c03b6c03807] := by decide +kernel
theorem a1 : Q 8 [0xb80f,0xe05c078176d817] := by decide +kernel
theorem a2 : R 16 7 0x5c07807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk B p9u3d5 p9u3d6 23 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem a0 : Q 0 [0x702e100102807a,0xcc03800f0b800c08] := by decide +kernel
theorem a1 : Q 8 [0x48003e05,0xe16b301e09d25981,0xf041008208301400] := by decide +kernel
theorem a2 : Q 16 [0xb841020bc1,0xf806e0001020bc48,0x604680400604027] := by decide +kernel
theorem a3 : Q 24 [0xbe19e406e92496,0x217f37ab05e8b042,0x7820fc2b84706e09,0xc2b8ac179820bc13,0xa03e92c9e613d047] := by decide +kernel
theorem a4 : Q 32 [0x86f,0xce08208215c152e,0x17c10410413a03e5,0x9dc386f6aeddc27a,0x970de0047c0adb00,0x2f8867cda5f07e8b] := by decide +kernel
theorem a5 : Q 40 [0x6d81076c0df11d,0x87f0ee1345e81dc0,0xfcb020a00e30228] := by decide +kernel
theorem a6 : Q 48 [0xb,0xcc10efb144e59c4b,0x90c4fb6c4ba40820,0x8208208211d623b1,0xe4311e8b0fe21c0] := by decide +kernel
theorem a7 : Q 56 [0x2c14f16980bf,0xcc1fa2c57d8ecf8a,0x715e9037f982f458,0xa779f5b044f8223c,0x112e088705b6087f] := by decide +kernel
theorem a8 : R 64 7 (p [0x110001042bc16,0xf24da2ce2d2203ed,0x7cb38b721bd709eb,0x316e0047140af936]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 71 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x36,0xc2ec083b652ed94d,0xa00f041041041041,0xc010750410418082,0x820b201d4180eb0,0x1141042501056808,0xd2030680cc0a1091,0x410808082140456a,0x400e0c0759208489,0x1d8001147cad84f5,0x7003c89f1d492490,0x10fc56c04e687115,0xc20f6db6416da5da,0x65b68cad047913a6] := by decide +kernel
theorem a1 : Q 8 [0x4104360820d20838,0x20ea08208381041,0x4185820ea0c0758,0xebb42c0205c180a,0x405c004104140800,0x201040229008a41,0x41041041041070d,0xb6d81076d9404ac0,0x8201084d01672994] := by decide +kernel
theorem a2 : Q 16 [0x44a6,0x8da780f170204808,0x21020a5f501d7051,0x304120b819ac88a,0x8082102085325903,0x2410104104104104,0x1041074041041041,0x49820820a6582082,0x820c04104005200,0x82803a020158078a,0x823280838185820,0x19019a8064040335] := by decide +kernel
theorem a3 : Q 24 [0x1f5823800fc011,0xe00dc17e10478240,0x80040b2082db040,0x297c103e01381fc1,0x911cd016594ce594,0xd85d81076976656d,0xb0114059ccad0089,0x2652c0a642409492] := by decide +kernel
theorem a4 : Q 32 [0x820828,0x1000c30230370210,0x3410be08470736c1,0x320205707e09c0b,0x86f0425f041b8208,0x3905902350020a7c,0x2027880bd020106,0x2820000ce0820ea,0x820828180820a00,0xa5fc17d057041041,0x9e0820a4c104140,0x1041041008208301] := by decide +kernel
theorem a5 : Q 40 [0x344856,0x28326916d24809c5,0xc0c00e4d80ee28a8,0x82283ae8b0228b05,0x460b0582c181801c,0xd3c514542c310b08,0x3920720400ff0410,0x410410464e051451,0x6182c324920041c0,0x50fe08075c10c000,0x240034f41dc0ad3c,0x515114514022ad05] := by decide +kernel
theorem a6 : Q 48 [0xd81041041076,0xd81c08208381d4e9,0x9061241643698614,0x1042501056808d20,0x306901c085250de2,0xc041d94041c08208,0x6480cd4680c9ac1,0x6033582a2a020840,0x8214924d649043c0,0xcfb015118210400c,0x4024924b00fe1860,0x27c9ce22b841a402] := by decide +kernel
theorem a7 : Q 56 [0x120,0x2632c643cdc12f2,0x27c745040a040410,0xa02b3520970603a8,0x9042448e83a0ac11,0x1e0e041181003223,0xf320665964664240,0xb3160c8000642090,0x2004000012845016,0x596533109b604104,0x107020820ea45c1b] := by decide +kernel
theorem a8 : Q 64 [0x1b,0x6db615a033c63e49,0x24b0227c082fc5b8,0x41002340578a7420,0x8d00009020590456,0x89f027c06447140,0x532cb2844994b028,0x12824c889401e282,0x100c041c0c07030,0x180eb10330848935] := by decide +kernel
theorem a9 : Q 72 [0x920ef1,0x711de6c55d8bab82,0x9e22e623b5de6f56,0x27d16cc119144664,0x928fc920233c117e,0xa0400901586f046,0xa1040638046a20b7,0x4080410411ae39c2,0xcc0000df042cc115,0xe0820a082408d400,0x840c020f620a7408,0x40208d708000104,0x1d41040301041401] := by decide +kernel
theorem a10 : Q 80 [0x104104123e082082,0x3fc1049b820824fc,0x1cdb07020ea0820e,0xb011be082082cb04,0x1041d88b82082082,0xa1ee082cb0702cb,0xc0820b2f028105b6,0x3bc1076392b824dc,0x1cd83ab1aee85cf4,0x1c97cd75dd5f19e0,0x18db24e22e7941c8,0xf917935e55f031e4,0xc487e6d77ab17e8b,0x120ef20f05c47f8f,0x717362eae0b788b9,0x311d8ed77ab15e3b] := by decide +kernel
theorem a11 : Q 88 [0x29e34,0xa2280e6596590990,0x232104810cc41900,0x28e0029640aa502,0x8f810416402c85a3,0x29283002f8831981,0x24994b0310413201,0x4104125e0820824,0x3c10410702082082,0xe4be0820d2010de,0x92720e083b1c95c,0x127e0e6c17be39dd] := by decide +kernel
theorem a12 : Q 96 [0x82,0x4b798f13183b30e,0x5fe10e04c22c6c10,0x90255e0534a8000,0x1f8188ec4797706e,0x1374e004096f98c1,0xd9672bf017c09845,0xc0410418011a2848,0x3142503042440616,0x95704e311d95703,0xe53c268b0456094f] := by decide +kernel
theorem a13 : Q 104 [0x1d056096,0x707404dfe040019c,0x1ccbcb0394fe075a,0x7c8af820e04140ac,0xe070385c0820880,0xe076041075396323,0x5ce6de7f85f09a4b,0x2799af4310e9c2e7,0x34e67c10c04d240a,0x96858581c82b820,0x804104180ad8e3d8,0x369c109e084c20c0,0xc47665c8611c268b] := by decide +kernel
theorem a14 : Q 112 [0x923be3e60538,0x45ba7a9e2462b6be,0x627d168b91d4fad8,0x26dc132e0e80e85a,0x40135e098fc51673,0xc8675c134e098707,0x36c138e73f0ac010,0x1ccbdb038cfe0732,0xf22fe0820820a5f0,0x76c0ec0e837c1158,0x25dc106038140179,0x825bf1459c737e13] := by decide +kernel
theorem a15 : Q 120 [0x85a17024df8b9d07,0xa7f843813031d9da,0x2e88fb8a2e1621,0x45cb2d00b0802a3d,0xf20bf345a5715038,0xb6315d8eb3a0905c,0x9b079c514ffe1454,0xf9614582a22c151,0x905877e417e68b4a,0xe29ff15d16b71d4b,0xe62fd167dec723ad,0xa58ef9ef43e605b8,0x459e76be2c62b697,0xcc578eec6e9e475b] := by decide +kernel
theorem a16 : Q 128 [0x107020820e,0xd13c83d69c19ce0e,0x878830004200224f,0x87b15071872b6106,0x2ec01170290f8a2e,0x16022822e585c081,0x6182217920bf3c71,0x15178b88b55e3a2e,0xd00b9361078a2a27,0xc28a8bf0b85160a8,0x8a2c15116485c905,0xf9e388a89c5c4551,0xf1d000022893e622,0xc4e07f90fc20c4df,0x5ce87e7f877098cf] := by decide +kernel
theorem a17 : R 136 5 (p [0x980584aaf1d3aef7,0xe2a7913e3b100010,0x622f881ce793f825,0xe2a78e8a08404041,0xa022b5208706446,0xe0c821304246fc00,0x604444f0ff9c726f,0x3f7003c764016131,0x8e9bfcdcfdc89f1d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 141 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x2e4809b04b4521,0x3a29548a082a5f8b,0x5b09eac50271525c,0x557715d49428008d,0x922420828820a00,0xba04c009452fd1ad,0x84f5603e9ae8a4ba,0x2e8b12ca1302d821,0xa69249095054bf16,0xb613d58aabe2f4c5,0x56715d4942a22420,0x9200f08208208290,0x5e40114bf46b613,0xd5f4e23d156745dd,0x90b0a46a40281e5c,0x56c307882f1611c2,0xb3875659400fc91a,0x92482490112e19bc,0x56c04e34f8687083,0x15492484c82a5f8b,0x5b09eac5098aace2,0xb3f8aeedb6c82db4,0xbb4cb6d195a08f2d,0x2a90bd3c302f0aee,0x9f0a4b80d35e1007] := by decide +kernel
theorem a1 : Q 8 [0x2404f82c160b4,0xc8c7160b0582db05,0x8632c06b7e2a4fc5,0x555551436ab2c582,0x8a286c5658a8ee28,0xb08a7314e673052d,0xd01566a82a9cd655,0x50478082082a8301,0xde04e6ae428b30a,0x2aa28aa5167a0edb,0x3381c0e65ed2ec80,0xfc1da5c0b2c10410,0x55076ca50753b2c0,0xe055176dad0732f6,0x37d95a0ea76c0e0,0x7020e0410703b0af,0x607247edb635e65e,0xc8d736b76d9652ea,0x76d95ca5d4eb70ba,0xdd4b2c5ca5c1b568,0xa8fec14b3542a083,0x9656d801076d02aa,0xaaa8a086f2b68b95,0x5555629551407b6d,0x997997b282356eda,0xdccb35b0fe65ec2e,0x5b32f32f6562dadc,0xcb56c228ab06d5a2,0xdbb6db6ca08d5ba9,0xdaddb61729753b6c,0xac52ea75b85b75b8,0x3768a2a9706ed02f] := by decide +kernel
theorem a2 : Q 16 [0x282ce8d9041159,0x533c804362ac2c9,0xb4705c8516614514,0x516222ab41041041,0xda4c149834820e4,0x9c0410d83a834820,0x820e041d41a41041,0x55041d410d8a030,0x69043608a086c504,0x1930280dc0d89a8,0xd413a800cf041049,0x45304104f45228a2,0x8a1b888a1b45c724,0x466a8b8c165820b2,0xc104165834838dd4,0x82cb0596cb5bf041,0x4104150e05960b2,0xc16582cb069075d4,0xca0820828104140a,0x80e65edb03817f03,0x997b640ae0820e05,0x97b4a08209e0ed81,0xd9404e5283a9c0e1,0x41a694df069069a4,0x10d83483a8348f51,0x20d20834834820be,0x820d3a540834820,0x820e041041040208,0x2b30402cb61f65b2,0xd96cb65d29386565,0xb4bb2d96d2ecb39b,0x4bb2e16974ef65b2,0xce6cb36539b2e165,0xc20396505796d961,0x11c32db2db280e59,0x537da5d1dd1dc11c,0xfe194076c36c203] := by decide +kernel
theorem a3 : Q 24 [0x1b6,0x65cbb6d90d4cbb4b,0xb6cb29753b6d36a5,0x97b68f29706e652e,0xd54b11db1af6ccb0,0xdeca2b4d7b5bb6cb,0x29753b6c0ef94ba9,0xd6e175aa5345ca5c,0x1b1421c360ffb504,0x159257ac7827fec1,0xdd35c160de0000de,0x26a3982003d826a0,0x358714c109104f7d,0x9e880dd55018a555,0x5556233584cb2482,0xa478b050dc24582c,0x5600c582eb29160b,0x582fb29162b0501,0x80c5018a28b686c5,0x4450d8b0da28ba5c,0xcbd2e971af06f32f,0x4aa11ae976974972,0x9753b6d329753b0b,0x94b83732976b019f,0x6b01912bc1060a0a,0x43622abccb4960d,0xb413456692493d8a,0x5d2eccbd2e4afdb4,0xaa11a9976976d965,0x2ea6571edb4db68f,0x29706e652ed67b11] := by decide +kernel
theorem a4 : Q 32 [0x12,0x49213d08428d4a14,0x85410251a90aa840,0x9468b080d0452b61,0x1451407082443080,0x382082082084f820,0x83a82082082086c1,0x410410410410596,0x83a820820ea083a,0xe808285041028208,0x2086c10596082082,0x43041a4504104104,0x1041041041041041,0x414b304110b0596,0xb2c13982cb0750d,0xac382cb075a66b0a,0xdf83a8208213e082,0x1b041d41d600c104,0x1097041041c08208,0x20e0410649ec0526,0x82082cb0425c104,0x1d41498a08273059,0x609cc104e60d229c,0xc104e60b2c104139,0x834e0413982cb161,0x140609cc1d451454,0x4501a4924208c428,0x1a99694290a8206a,0x65c2b7e92b0206a6,0x58a285688532c422,0xc2280e1d2eda5971,0xaf6d2a842961da5d,0xb6594b0daf53b6d3,0x2969d85cadd4cca5,0xdac476a164360410,0xc040312be02e283,0x81bfee26bc05c08f] := by decide +kernel
theorem a5 : Q 40 [0x149255640aa52252,0x18f922503482082,0xa820a542409c8d49,0x2c2aa90a08b82fd0,0xa167a16b247a1585,0xbb3a082814107608,0x1045c43581658a28,0x5782281511410d80,0x45c2ab45140a0515,0xdd95d050a70732e0,0xa03d1456a848b019,0xa8b241406a020840,0x8214924f6493d843,0x40ad50a820e0958,0x60041db40aaaaaa2,0x821b4ac2b2aa8a15,0x560255140720ab31,0x5973501ac38b0582,0x80e2b0062b2e32c5,0x82c160a1b55962c5,0x60b05018acb161b4,0x50180c5145140628,0xd1176db5b997b28,0x235b6b732f32f617,0x2d997997b2b16d6b,0x2d6ff5a2da0356c2,0x28aadc8501da924a,0x95489e84214942a9,0xe547d522a08254aa,0x4554208584061154,0x885114502da1b021] := by decide +kernel
theorem a6 : Q 48 [0xd80f469409,0x388fe13dc1052a1c,0x82045c08004133c0,0x2041c40f74082083,0x154200003d000a0,0x4450e6013d409000,0x8782826785094010,0x56008c91e08af004,0x20526082082cb044,0x1c1041d41498b013,0x98209cc165827304,0x1398348a7349f04e,0x60b2c104139834e8,0x9cc1658b08a0304,0xe60ea2822a2280e4,0xff82db03dc582a3,0x462c160a03928b0,0x501c267a735437d5,0xd75555433d50c71,0x60a0316d16114062,0x80c544514544501c,0x81df0582c175899e,0x2c160b6c160a8ca4,0x6e31527e2aaaaa8,0xa1b569160a2c2651,0x51ded1450d8ba8a8,0xee28a733982c8e1c,0xf82be8a91ea82a9c,0xf65550df8083010d,0xe565041541555428,0xaae58552ab3d1455,0x45076cce0703997b,0x641ae0e04e781658,0x20820aa0ed2ecae5,0x283a9db60702a8a0,0xb6c01456a82a9cc2,0x5550cf80820aa083,0x10da04e6ae54515,0x6155805145048b3d] := by decide +kernel
theorem a7 : Q 56 [0x4064641c086c,0x4441828336928832,0x82682ccb488cdac9,0x2406479f04180c00,0x86c4a9cc14260db4,0x114556920924f602,0x603053f08aaf00a8,0x8126c141119a257f,0xc9b5059a4464f609,0x24f6444505957f15,0x91470702cb02a208,0xac822ec2c995fe0a,0x2a14514062e58588,0x8bb5145145141653,0x6c8208a08a191180,0x4362842c893705c2,0x8a2ac28b00a28b11,0x144200c981406e6a,0x1b1036013a8027f0,0x4104241b04104f41,0xa28a1b145888b6a2,0x63924bac4612898c,0x1041041117041075,0x700410436082082,0x2820820b2c107504,0x1041d41075101041,0x4105404110110f0,0x43fc180e0ef0439d,0x6137020c0de8512f] := by decide +kernel
theorem a8 : Q 64 [0x20a16140ac,0x900a0c9891811703,0x2e284f85670ea050,0x2a0c7828720ac920,0x9248006702ae1860,0x41e04b8687083d85,0x693cfa2c3bc8630e,0xb098bf8000bf892,0x8e60800f609280d8,0x9c1b0910413df67a,0xd9e854060d55555,0x588c964154921324,0x9811451c505873ae,0xc517717f62ab38ae,0xb2283b040c673cfa,0x14f659147ccb299e,0x4518165b2c8b782c,0x86446c83a8059cce,0x643204a19635128a,0x88b38af8d6221ba1,0x896230c46d0055e0,0x8208208208aae051,0x4514070501c91192,0x228c064641c086c4,0x15706015100eb269,0x14134500b855059a,0x4f66d6092413f809] := by decide +kernel
theorem a9 : Q 72 [0x208208,0x20a4c10452082082,0x8301041186ff10f,0x58f10c109705a7e2,0xe48ce1065e01511,0x59b05052989a280,0x8b854289a4466d60,0x9244602424802b02,0x34d810a4ee22e2ec,0x2fc8701702706dc1,0x980024d828268802,0xaff936a0b3452c81,0x1f04901322216e28,0x290101042408ad48,0x48301208d2084c02,0x8b78a0b1375d8a10,0xe28578aaee2bac82,0xe820b85d82805c3,0xea0145177c28a85,0x8661741511706c51,0x51451af80912f16,0x240a84c08104200c,0x9349603b0228b38a,0xb1275d8a14e28d3,0x8aace2ba92854448,0x412431e104104105,0x24928088afa20b11,0xf5d8cffed156745d] := by decide +kernel
theorem a10 : Q 80 [0x40ca8401,0x1a8420efa0410402,0x8075409562c1054,0x2a000012012934d2,0x49420aa45642421c,0x8d49244304569646,0xa04158105685a092,0xcd20010c4b079e08,0x3be09804a2554411,0x1048875569608700,0x63d9089551075d51,0xcf8acf67b2446220,0x80a8410046a10244,0x1d740820aa08201d,0x5024008042aa0000,0x120120a5ba02acd5,0x5539a4aaa39f010,0x6027340d20aa082a,0xaaaa54516214122c,0x44554514860a6550,0xa820a55a68400822,0xc8a402aa0340d2aa,0xaaaa2a5443054555,0x5554104104104104,0x1074c38f94ff29fe,0x53f0427c184715dd,0xb0e3eccb65eccbc2,0xa4f6d597b0dfedb2,0xca5d4edb2c91df53,0xb0a1b1752cb14556,0xed6d71a9454c7b5d] := by decide +kernel
theorem a11 : Q 88 [0xa819ac88a808210,0x20852426240c04c9,0x5c45b18f78ec54c,0x71429c555f15d645,0xc086c10411414988,0x8bb4016d02a8504,0x50d8a28aad42c228,0x21b150228a281611,0x9145776db5a6bc6,0xbc6a8035b6b74b8d,0xd965b4b8dd85cb0a,0x8eb513ad14079438,0x5c08293041041041,0x750698082082082,0x829306980149820,0xa4c104361b893b41,0x4104360a4f0e41d,0x4149c90d62300800,0x879360204a036082,0x10ec12cb88029508,0x468c554000024084,0x5059597045c0b2f0,0xb68228a0a4c51761,0x66cb2f20a28a2e14,0x5155a2ed45145145,0x15d1416746c82814,0x9815104504515216,0x45a3828a2a145162,0x16222ab451451550,0x3df9500320e54560,0x8f3820820ab81540] := by decide +kernel
theorem a12 : Q 96 [0x480f,0x422412b927a13d40,0x1287208247004810,0x818041ec422f4082,0x8041542000c69b7,0xbc6e34dd6e3422b9,0x44e371bb1b8dc47f,0x9281ac6ec6ecb2db,0xcb0af2c312491b9,0x28917a24a24c2480,0xc944926f69be43e4,0x2feb4d124070a203,0x45105b644e02be8a,0x2b54154e612aa90f,0xc0410558086d2a48,0x20a555145155550a,0x9567a28a0a49559,0x2a9490217c8139a,0x690410550414094,0x81391a950b0aaa40,0x8182406c105b0481,0x59710052a108d182,0xf0000090210b715,0x20480821020c501,0xd5400c101320b88b,0x6321e6c5207142bc,0x549715d494280082,0x2922420828820a0f,0xfa04804847146c64,0x3cd8fbfed149745d] := by decide +kernel
theorem a13 : Q 104 [0x428727f,0x105298911924828b,0x23228ec5c4779b15,0x762eae117c45820b,0x6c9dc1041075041d,0x8e48704760aec1cd,0x83ab227749de464a,0x619659105828ef15,0x476aaed51dabab54,0x87d51d80c8888820,0xcc98c26f99b5541,0xe6ac10b845820820,0x8209cc1041d41a70,0x410410410750698,0x4de083a9cc104360,0x834eb8104104e7ae,0x541d41d7574fc0e9,0x4139a0410dbc521f,0x363b0ef5deac5fc1,0xa410690410491c10,0x69d2a341a41a6971,0x8208208208450348,0x3483a83a83a834a3,0x4904104100820880,0x10552925911fa055,0x292046f8105034a4,0x482810489c2c2133,0x92f8481391a85fd2] := by decide +kernel
theorem a14 : Q 112 [0x112922495ca0,0x3108904a29129041,0x2512da35288204e,0xa2a08428d8a22a50,0x482410410412a704,0x1041297041d41041,0xd41c010410410736,0xf63921c12cf07360,0xaec1d5933ba08208,0x20834820e053e082,0x820830a3c104abc,0x104b1c1c96e0ea0e,0x7036e36a4395f95,0xb86f361bd592fba0,0x82082083aa5b8208,0x2094382082083810,0x41075041c363921c,0x11d823b05760eac9,0x5dd041041d410410,0x704cf04104104184,0xfe0820957820e008,0x3a606dc6d4871de6,0xc36bb0deac93dd04,0x1069a41041041072,0x3690690690410410,0x4108a06906904360,0xd20ea0d229441041,0x402082200502836,0xc42a729f5828b873,0x70e0e145d76a0e1e,0x3d11f80013bc8294,0xb947c10413199b83,0xb5da83cd5823708b] := by decide +kernel
theorem a15 : Q 120 [0x932960,0x5025049903103b05,0xee086a86b809a458,0x215082008d4210bd,0xd02082a820807540,0x9cc2b1009502aa00,0x2ef0002402744857,0x8a2c76432e705837,0x84c22111884624e6,0x3036118530880288,0x132c44125be2082,0x220b5c5105140621,0x92231188c472cf10,0x6329bc5bf82cc154,0x4813628292495590,0x2a94902d7c94281a,0x4104140831048139,0x1aa8592a94064c41,0x42c201d4180c8858,0x508248a402a8ac52,0x54e2964912549292,0x24692912904102,0x51a944123694da08,0x12ad881306dc1209] := by decide +kernel
theorem a16 : Q 128 [0x1b,0x6db615a06ce6bf96,0x2975d28ba21a3571,0xf05f41344a54a25,0x6280a9844a349489,0x48208128d24c6944,0x126d040956c5119e,0x8241208208269e08,0x20a4c10010410410,0x8208301c7bd8e3d,0x82430441c109841a,0x49258130f021a399,0xf8410c40ec10c19b,0x87f82b809a458023,0x40cbcc9d08234000,0x240816618fcc60ec,0x79c8703de04c22c1,0x158261e314598b87,0x398384cc3c064471,0x40532cb2842dfc55,0x1dab4b5437d52ff5,0x426ac8c16d9838d2,0x81456a82a9cc2555,0x2ff80820aa083150,0x1a069caaaaaa28a1,0xaaaa05155048b11] := by decide +kernel
theorem a17 : Q 136 [0x1b33b6,0xd91bb3297cd10ba4,0x5ab1ab1aab1eab60,0x9b38268e0a040090,0x15e28b3af2189b84,0xc11a841035f008d4,0x433f408041041387,0x3a70b300013188b3,0x9f397843813046a3,0x608206ae011a8421,0x9ba04104020888a0,0x69317810534a8173,0x8000048048978216,0x6099782082820962,0x8b1ef38f12709823,0x500210300834f10c,0x9d0201008270e100,0x4c622cdfcdde08f,0xc0982083a8208060,0x20828038dbf48c1c,0x4153f0445c160f0e,0xe86df01041060953,0xcd0f70531f016d,0xa6d0501a84830450,0x991032410910993d] := by decide +kernel
theorem a18 : Q 144 [0x2,0x312404c100a20820,0x3cf14f7c0a7de208,0x8c92429fcd1690e7,0xceb1e53b194eb68b,0xac8a0202a304478e,0x2a14516014515115,0x4cfcd1690ecd8d9,0x75905b35b15d0230,0x284608208208203b,0xf1453df145824924,0x29fcd1690eeba530,0x594eb68ba8322309,0x292216297c91c85f,0x654fe48e56c3bb6d,0xb6c76e903d73cf59,0x7cd11ba45ab1a45c,0x8d63d56d64b9c8f1,0xceff21ce49201908,0xfe11fc117845d8ec,0x62462b6c814edc51,0x4515114567e68b48,0x765d6416cbacd6c5,0x74edd2679186ccb2,0xce47f52f5487d51d,0xaaf7eac8d591ab5b] := by decide +kernel
theorem a19 : Q 152 [0x24926c6880e,0x7feb20e1e145c10c,0x6229e95e02688fc5,0x4d8a28a2a2280458,0x2b3f3c716716451d,0x9c594bf15d141653,0x62b388208a08a194,0x403a8a10b224dcc2,0x8a28a28a280c2145,0x140a28b111412082,0x9304104104107506,0x980820820820821b,0x6980149a4c10526,0x829349c04104149,0xa4f24c03a829349b,0xd3e9ad82344aa512,0x895ca0d80d8898d5,0x128950940940946a,0x510409468a8204ab,0x629ea94120980c8c,0x820c0086c4441910,0x50981082282c9148,0x8c04c8282ca6c567,0x10411403a8151045,0x14216449b8851451,0x45018a28a85888a0,0x91456501204283d7,0x145450b11410a281,0x459233f345a43b27,0xeecd8d905b35b15d] := by decide +kernel
theorem a20 : Q 160 [0x28,0xaa49225a0b88ae98,0x3e6c5745fd8acfe2,0xbbb6db20b6d2ed32,0xdb4656823c89d342,0xf4f0c0b977ba7c24,0x301817c30ae2a060,0x50a101c51510450,0x7558114502c160b1,0x9f9e38b285ece2c8,0xb7b297e2ba023041,0x402882087fe0541,0x702a13814446488c,0x853f9e38a0fa5794,0xf129a5fa2e8b0206,0x568c5428a2c42c,0x208a2a20ac8167e7,0x8e2ce2ce2c8b3b29,0x7e2ba0207c104104,0x10412a6051505c51,0x60b0c924853f9e38,0xe3894c57ca697e8b,0xa010501503c100ea,0x860001200244e23f,0xcc4521c1578cde10,0x70191904180c02a2,0x1d6602a2a0c2680,0x55050a4824911809] := by decide +kernel
theorem a21 : Q 168 [0x16033582a2a,0x2084082149111e4,0x909920b88ae9bf8e,0xc519f17a6082086c,0x1041041968208287,0xe08208381041041c,0x820c96496e36ba6,0xef9b0dfec3711eeb,0xa901510841003101,0x3190bf31154fe0cb,0xc82f0e80b0208280,0x20605036297c36f9,0x8b238f3271e5c3a9,0x24920103c21b834f,0x887e063c00780082,0x8281000c3023037,0x2103644e23fc3d8,0xa37f019e44b84184,0x54374208d000090,0x2100111fe23fc3d8,0xb638c395b0831419,0x34926905c4574c5c,0x7628bb8ae8a1315d] := by decide +kernel
theorem a22 : R 176 7 (p [0x1241643698693b,0x88ff17641e4380b8,0x11f026282084a020,0xad011a4060d20381,0xa4a2a178a7ee75e,0x59e29038a10e2813,0x8aecc00884f0fbce,0x9cb1e22fc1ff88ce,0x28210101042808ad,0x4889e0c88be0c821,0x30424541f14f9ce7,0xcafc51f71407c104,0x10d820834820e008,0x3a820820e0410410,0x616083a8301d603a,0xda95f6ac79cb95b8,0x6ff61b4d74577458,0x82b28082b0208d0,0x1920cb6885c4574e,0x3c762a638a34e2f4,0xc576000441787be7,0xe55f113e223c017]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 183 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0xc6ec69b8d7,0x9201f44ed8dc6e34,0xd31ecb2db0cb6974,0xa8944a271a2e5902,0x5afc9ad92ebe484f,0x95e76c762725dc6e,0x375b8d08e35138dd,0xb1a6ec92db1bb2cb,0x6c32c2bcb20484c9,0x9935b2426d5ebce,0xd8ec4e4bbb635ec6,0xcaa2db5bb6971ab2,0xdb6971a2e58500fc,0xb5a8915103f03750,0xe350bcb07f35b09e,0xaf95e7e426d8ec4f,0xcba8d46a69a36120,0x5e04e8d04926344a,0x4807d44482510894,0x805c20820820a4f6,0x40116bf4583d1ad8,0x4f56d5ebce8b5ba2,0xe9bc334d36d34901,0x724db6f66fb7b349,0xbd9b29be9a49a03b,0x61b49f426f7ea3ad,0xa8c27db7ef7d7977,0x51a0c00051042413,0x1ec12510906fa6,0x3820069300a2c445,0xb4516484cf426d7e,0x4bad92f563382725,0xb1392c264b05c828,0xac500f82c1498480,0xf062c5600c582c14,0x9868b0582aa2a2a9,0xa2c16d018a031451,0x4524501c9fb078ce,0xb613d58ce09c66d6,0xe33e98cdddb6d6e3,0x7653d5b6b71b8dd8,0x5cb6371bb0aaacad,0x8401f1a2da035ad1,0x45e583f9ad84f57c,0xb57f2bce33627e5d] := by decide +kernel
theorem a1 : Q 8 [0x820a,0x4c1069d410740410,0xd82083a834820e04,0x1041d41a41043bc1,0x43608a086c1d410,0xdeb45461318a09ad,0x7fcd6dbe13ecae6b,0xfd9ac3dd26c4e0b7,0x6966fa69a4374eb4,0xcbc86d8be9d58be9,0xf58be9d69d69f690,0xd86c061bf750d7f1,0xafbb0d7dc23f970c,0xecbf2eec34180007,0x7882092861f03d82,0x9a8928a7d71c10e,0x60527355555588aa,0x1b9223350cf5ff25,0xc8c960fe0affb25d,0x7b92c164b0e79055,0x98b0582c16d84ab0,0x62c160b0596522c,0x162b054652280c51,0x43768a28a88a1b0b,0xf5ff1982c1dd95c6,0x7fb19b138cdd1986,0xf820820834834821,0xb0410741182086c1,0xa526cde0d2082082,0x2820d20d2082082a,0xc04360d20821b143,0x768a29ad7fcd60b0,0x6f6573582cd609e9,0x36271982e5b5cae1,0xf2e4e55ff35affcb,0x6bb5dbe5b5c2c7e8,0xd0e59435ed96d961,0x961b5cae3b65b650,0xcf9610c794166b35,0x85f9ae1b59ac2dca,0x76c36bb686530afb,0x6872cb2853cacae1,0x3f2db2c3ec20b942,0x5e55f795dfd7dc23,0xed96d9619615f7ed,0x843cb8bb5dfe577f,0xb5dfe570f2583fca,0xbeec8ec8e0ee0df0,0xafbcadee4bb615f7,0xb6870afb92c176da,0x6b06735feed70f35,0xdbc80f905fb5c6c8,0xf6f2cd6edf6bbf9a,0xede6de6d76e2cd7c,0xbb5dfcd7682bb23f,0x3cbb7166be59af96,0x33fd9ac13c666be7,0x966b6f7e411c660b] := by decide +kernel
theorem a2 : Q 16 [0x4828,0xac582c160b0c2558,0x3160b0582930d16,0xaa8b05461a280c5,0xd8a03145145b436,0x2a22c23bf88cdd18,0x71d8cdd1982c6613,0x19bbb6d8dc6eb729,0xeadb5b8d35f0f1bb,0xb96c6e376155585,0xb406a1c68b6eb56b,0x451799df20b17f5d,0xf20be451c660be66,0xfe14e06e64e4ed92,0x1789316d49b77c44,0xa641e2a4e14c5457,0xbd6fe221ba1c840e,0x2c16d928b0546122,0x94e222c147fe4a2c,0x147de1228f7c05b2,0x3cec9ad96591df67,0x914a6c8cc5298b68,0xa5329bec529db431,0x4a62a2294c5298a5,0x3298eb8a5344b724,0x1cf8bb1c782db06f,0xc582a33d141706de,0x12e4ac9635e2c16d,0x928b054612292c66,0x34f1d62cae4ac525,0xcad772525afb8b2b,0x81b14963319f84ca,0xd46ab197558c7aad,0x56ab187558bf8a4b,0x83314962da292e15,0xf714964b0e714962,0xa2292c5298a4b454,0x6292c960b145645d,0xd916f1436c9ac516,0x76456446280d9198,0xa8aac519b2931656,0xc9ac5b59159118b0,0xb25315d6c8cc595b,0x23355b23b22aac57,0xc5d9b23315d6c8cc,0x662aec9ac6629ec8,0xcd919b23319bacf2,0x331476466c9ad919,0xf20b6466330df646,0x6c88d919b2336466,0x2313f64663374361,0xb13712f49bb786c4,0x9d261b49d0c36dae,0x330dcae5623e9376,0xf0db87a4c3693a18,0x6dc66b95caff72b7,0x7f9586e564395e2c,0x672b49b7ba4ddbc6,0x622e33fda4dbdd27,0x43198cc664319d2c,0x1a41069a41498208,0x34e95020d20d20d3,0x4b8c104107020820,0x8201075075075069,0xd2a24104504032e4,0xe56df9429e510f35,0xfef562705ba0d20d,0x2086c1a41d41a408,0x3834820834d20820,0x839020d208208381,0x4104100820acc10,0xca1ff2affca0b95,0x95c19ff7ab1382dd] := by decide +kernel
theorem a3 : Q 24 [0x2,0x811104530084df81,0xa002920082b00465,0xdf04578021426793,0xb80b8bb17712f8d8,0xec800c5058010568,0x5048bf0a290f822,0x8b85b419a8a292fc,0x150b08a211411532,0x42ec82c71d76c8b7,0xb24aecb63aa5529a,0x6a984927923aa412,0x8e0d5209952447ea,0x2242281289488dc2,0x820820a493d0110,0xaf4483d1058dfaec,0x59c49d16b745d023,0xa26a08de0848e,0x45f44f4533d13d06,0xc13d14c13d068a03,0x143628a280c5b67b,0x359ec2481fc64b61,0x92c6bc6623e4b7d7,0x144d41304007b,0x4d453eb8e084882,0x87306c4450d8a28,0xa2cf66a0da641ff9,0xd92c164b5d8cff64,0xb0592d89c960b000,0x22f10410910303d8,0x26a2084837d31c10,0xe6298730aaaaab11,0x56d901b4c46123ef,0x7325a2c9633e2be4,0x32582c961325913c,0x82aef8a43f05d612,0x3c18b058ac018b0,0x5d6522c160b05455,0xa458ac145018a031,0x6d14062ea2da1b14,0x51e79d8cc1632ebb,0x198ab8cc16336b71,0x9ba082082086c1a4,0x10410741182086c1,0xa41a41041045041a,0x41a410410558086f,0x571821b143603043,0x608a1b043628a6b5,0xff3582c63d95cd60,0x8e6b14f49b138cdd] := by decide +kernel
theorem a4 : Q 32 [0x1a41a410d83,0x483a8348441a4104,0x1a6904104100820d,0x208208381041041c,0x82081581290e521,0xcb63948625ffbd57,0x9dd741a41a413983,0x483a86db5c1a66a8,0xb8c1d4104128f041,0xd436086c18030410,0x49fc104107020820,0x83810419ec92d287,0xb71b6c643cd86c49,0xc36bceeba001200e,0x14ca02304104945,0x228820928a451111,0x64a280e2324b1129,0xbab94ec643cd8cff,0x6535e711ba2321d2,0xcdf4d34ea4ffad28,0xd27362fa7562fa51,0x62fa4e74eb4cb49c,0xe944068a24321afb,0xd8d7dc8623f0cecb,0xefdfdb4182082082,0x83a83a8208a0820,0x9cc1a4107506939b,0x8c107020d3a820e0,0x4104514139834e94,0x5018a290c86c8f63,0x64721caff72b21ca,0xe09c660b00093d82,0x2224a29011144104,0x94528b8c5560824a,0x29145161b6446233,0x529bab94ec643cd8,0xcc45ca6d5e230588,0xc51e414562c33516,0xb058ac018b4ca45,0x82c160a73948aa8b,0x58286c584514586,0xd1406290dd5c6738,0xe43cd8cdd19fec67,0x4e337400c82811f,0x850940008820ac01,0x1a4066a8130284a0,0x48a08b80214c9c91,0xc1cf84eec89bc6c7] := by decide +kernel
theorem a5 : Q 40 [0x4925caa4401,0x8494290410251a90,0xa8204a34501a08a4,0x6d22a048a0304884,0x465ce234595f8ec4,0x6431982f88c27c97,0x7c82c2c582eb3501,0xb6b8b0501c5600c5,0x82eb29160b055450,0xdab48b05828a2a22,0x80c5018b48a03018,0xa280cb5f119c87d2,0xc763315719d2c670,0x4e337524942a913d,0x824a154aa454104,0xa9548aa841087571,0xa844288a28845844,0x2046eae23b190f36,0x23218cc53c46bcfc,0xba924a1427a10251,0xa94290a8204a3613,0x1a42aa10251a2c2a,0x10a156c228a21048,0x8e762305953aec46,0x431982c4737fc82e,0x415662c16d848b05,0x8ac018b05961a2c1,0x60b05f61a2aa2c14,0x60314062da280c5,0x15116d1452cfc467,0x38e53e3b1990c66e,0x8cc37c66130231a8,0xf462047ee22549da,0xe1cc5c606c08e08c,0xe65ce091196c0118,0x944b0411104c1188,0x44a2564411104c2d,0xf10b25ae0470a604,0x70470dac722321b2,0x208d92cf64663982,0x382382382382344b,0x7046237401a81d82,0x1896163c10afc130,0x460adc3ac6aeb65f,0x1289608222098eb2,0x59578844bab2f897,0x565f55cac3ae06c6,0xb110db2f8275c5aa,0xe960870961d70470,0xafb8e65edaac42a7,0x5594fc75aaca5e3a,0xe3ae08e08e08d151,0xc11a3db069041a69,0x4128f041a403482,0xd20d20d34b8c104,0x1070208208381075,0x75075069d2a2410,0x40a04a4396c72e6e,0x52189bfef55e7e5d] := by decide +kernel
theorem a6 : Q 48 [0x1c3a25337,0xf29a25344a689b79,0xb380fd29a253457b,0xc46535ef29af794c,0xa653298ef11de6d7,0x6caf17fab7d997be,0xd1608209bb820820,0xea0ea736d7041cdb,0x410410750690415,0x4dbc1069398209cf,0x20839504e60d3a5,0x5407811de2c8ebaf,0x2b1dcad772b1dcaf,0x5664ee8208348348,0x208209cc10720690,0x6904104104106ce0,0x834eae3069cb8e0d,0x20d2730750702083,0x95c0cb8cabafa9af,0xeb9b95b2bebab31f,0x76435782d30462c1,0x60b0582c2bdec7f2,0x915182c157be2a73,0x94aaaaaa8b050d8b,0x48a28b0da2fa28ee,0x76335d71de6c6633,0xe335d8cf564b2272,0x4924d3c91d9a3928,0x99fa24a2e9266e4a,0x8c9c5a8cf7092892,0x8928a8df665e4c6e,0x1c5938b25aec951a,0x2cbe4b8cc9cc7dd7,0xb345464f2c970a2a,0x325913a2a344b692,0x5082a9150484391a,0x920564082b020ad0,0xb41259a40c5c622c,0x60762ee0ce1abd25,0xca10202346a50aa5,0x5210412a5522a082,0x1a8a89879838d542,0x8da4542114420478,0x88ec643cd88c862d,0xffb11af3f2ea4aa8,0x297f82a98280d410,0xa848b019ac145828,0xd4041081042927b,0x249ec9052f717116,0xc658e3b1459c56af] := by decide +kernel
theorem a7 : Q 56 [0xb6d05c057d1456,0xa82a9cc255540f80,0x820ab010da549041,0x4aaa28a2aaaa1412,0xacf4514f7f155c8d,0x574b558cbaad01d5,0x6130524aac8154a4,0x81ffe409cd034820,0x82a820a04a409c8d,0x4a85855521884583,0xf7043558c7809800,0x1f78928e60800f60,0x9280dddc1b091041,0x3df67a0d9e854060,0xd55555588c9643cf,0x9d92d164b1d94b90,0xc960b2587392c261,0x11a8951b98451c46,0x21189398c0d84622,0x53c4128dcc222544,0xf60410444a67ce09,0x888244a251576119,0x689622531d826539,0x73df10444131107a,0xe28888a79e292c43,0x1188c46231144f1e,0x2289df820834d208,0x208391c782083483,0x4820820838704137,0x7041d41c083a821b,0x3b73af075069d2a2,0x41071abe065c655d,0x7d737a8ed76cafae,0xacd1dd0690690753,0xa739f0690750db6b,0x834c4408c1041075,0x750d821b07061f0,0x4104104186fe0820,0x9cc10702083a606d,0x1ddb8dabae3bcd86,0xd761bd599fbbb6db,0x6c09976db68530a5,0xd4edb4ca5d4ed055,0x2e0dcca5dac38c28,0xbb736bb657b5d7d1,0x76539744938354aa,0x5530360463554a25,0x238f4030f8448265,0x48208229b6820a21,0x447688ed15d71d,0xe6d76cae8eac9337] := by decide +kernel
theorem a8 : Q 64 [0x8954aa553036,0x891aaa4132a49001,0x2512904104536d0,0x414420088ed1c514,0x58ec86bb65744264,0xba0aa524b243f40a,0xa524109f020a0694,0x8905020a0b858447,0x746f090272351f7a,0x43108b04308ce38e,0x13e026901e844845,0xf457427a80250e41,0x89e009021030084,0x2f1107d020820105,0x508002223cc622cb,0x1c8706fe04d244a2,0x5200248948208128,0xd4a2091a48a8204a,0x36204c4412094714,0x5d4476232182c168,0x84c9771a6def1b8d,0x375b8d08ae5138dc,0x6ec6e3721fe4a06b,0x1bb1bb2cb6c32c2b,0xcb0c4a1b93732516,0x48ecadc8636e12e4,0x84e966fa69a7542f,0xd69449a58be939b1,0x7d3ab17d28b17adf,0x9ce9d6994939d288,0xd1d4f78afb9ed97,0xc8635e11ecbe1351,0xa0c92509c94507d1,0x25126124064a2493,0x7b62f40f3fff5a68,0x920385101a289f3e,0x2fb1d95790c69c21,0xdf61351a2c104104,0x1041d41d41045808,0x209cc107506939b8,0xc10455ef8082086c,0x1a410702083971c5,0xf41398348be80f02,0xbb9db23a2e564395,0xaee56bb95eac960b] := by decide +kernel
theorem a9 : Q 72 [0x5ca2614d1211,0x4484512892520020,0x9288208d4da08288,0x20115cf47e68a2ec,0x7630582d1ad92ea6,0x9a44c20508249428,0x96504124fb291e80,0x8d041164a698e97e,0x115c84512ca080f7,0xe68b5d7f6c7eba0b,0x6dff6b7cba3d048a,0x8a5ba5782622535b,0xf04c4412129c0a11,0x8894e14c41041040,0x92e28a0314582492,0x429ae794d73d16ba,0xf63b194c1653ada2,0xec8cc160a8c44582,0xc164251160b3d659,0x14a6cf2cb22c1451,0x45845018b08a88a0,0x344b628ab9ecfe33,0x45bd3d8c660b1982,0xc675b2582cd34d35,0x27cd2525c936537d,0x34936537d3493521,0xd1fda6b8fecab9ec,0xfea332f51a2ec763,0x91b6fa8eb6ca6d94,0x8f159159445457bd,0x6fd9159159159559,0x29aa4b22b2aa43b3,0xcaf7b2caf7b2cb2c,0xb2cb2bdecc2ca2ca,0x2cb2b9ecff235d77,0xa790f7a705bd3baf,0x4f5b19ba92e51290,0x14061048944a4caa,0x1048fe3944b6b908,0xa259e57bc08d04cb,0x21903df9a2d75fdb,0x1fb637a705fb5be5,0xd069041a4104144f,0x41a74a8d069069a,0x5c60820820821140,0xd20d20ea0ea0ea0d,0x28d2410410402082,0x20065b9ca8bd477a,0xe6c73c29f575f25d] := by decide +kernel
theorem a10 : Q 80 [0x410d82083,0x4820ea0d21b71820,0x8a0820834ea0822c,0x4104360a4c10450,0x41070a086c10deb4,0x5470a9367f49cece,0x64349ced273b49b5,0xfa6b82c044082088,0x8928a51718028801,0x3ac1f8822224a126,0x2814422da286e446,0x4b0365367f298ef1,0x21cee76536bf450d,0xd1b9a25529129041,0x4a154c0da246a89,0x4a20813a8a820a28,0x804573d1c51c446e,0xaf3b5ff45afc9741,0x5260820820ea0d2,0x82c82082082086c,0x1a41060fc5052693,0x4149b20a4c10732,0xa4c1a75acf2898f,0x327367fc7139e273,0x9d9cf139b07a67ba,0x829306906904104,0x10410083a8348208,0x20820840a4f57182,0x9308829305269305,0x26080410724d6073,0xf9e389cd39ce6eae,0x735ff39b07f2e820,0xa4c1a41a41041041,0x4020c20d2082082,0x821021b05260ea0,0xa4c149820a4c1093,0x9410723580739d7c,0x476732e739e2735f,0xf39c9ff25de496c9,0x719373271e7124b6,0x8b77a38a34324b64,0x929bf09289289289,0x6c931c24a6b92892,0x8a1b92ea67f223e5,0x12df25de5384a6fb,0x86d6896d12da2494,0xd340253844844a51,0x411aa1508442211,0x448451a498d94105,0x104022cfe8a2d145,0xfb6391b6fa35b25d] := by decide +kernel
theorem a11 : Q 88 [0x914,0x8d4122a2a3ea2e35,0x8886e860988da028,0x7c10410410412a60,0x5140628b0501c911,0x88c4614f129ae7e3,0x8e3894c83ca6c1e8,0xba8954a2512b941b,0x1b0a1e3544a2542,0x50250251a9441025,0x1a2a0812ad8a7aa5,0x482515cf44f6232,0x190386ba21380c8c,0x820c0086c4441910,0x50981082282c9148,0x8c04c82ae78abb64,0x8628ff8aa0e284d1,0x29528949fe80a984,0x4a34948948208128,0xd24c6944126d0409,0x56c5119e824128dc,0xd145a23b2df218f7,0x863a21324cdf6c69,0xb8dc6ec92d8dc6ec,0x6ecb2da5c68471a8,0x9c6ec32d32c31389,0x2b9e4ba49cbc2430,0x582c9098a0b29b15,0x94f70411403a8151,0x4514216449b8851,0x45145018a28a8588,0x8a091456573cf7c7,0x6c96bb23ceca77b3,0x27fb6dad35e35e35,0x401adb5ba5c6ecb2,0xda5c6ec2e585475a,0x89d68a03ca1c2ee7,0x1e675cf5c77cbbc9,0xc6616fc84e971d2,0x1b71d3ab8e945c74,0xd3486e9d6944949a,0x4f5a514986c376c3,0x2a34367fa1e2dae4,0x3f1f8e86f7e9be83] := by decide +kernel
theorem a12 : Q 96 [0x493c92,0x8aa7a24a24e0e124,0x64a24937bc1af7f,0x223e51e706038510,0x1e0d14706b9ecfef,0xb3dcafd8d86c37dd,0x6d46830001441042,0x41207b04d4410901,0x96c1b04149304f4e,0x628a28a280c1b242,0x659ec2541e764b05,0x92d76332192c164b,0x992c162a9249099,0x54f71523d05cddc,0x55471487c553f140,0x3e414562a9fc160b,0x52526e384ab0062,0xc160b05261a2c155,0x162bec3451436031,0x45018a03018a28b0,0xda280c5253bf119b,0xa80e3b19d2c660b1,0x9f4c66ea492427a1,0x851a94290a8204a,0x35215508128d1610,0x1a08a56c228a280e,0x104886153711a738,0x8ec67ee6be23218c,0xc11c46d5fcba912a,0x95492e3482081292,0x8821aa3552836036,0x351aad51a4b28204,0xa8a294025167f46e,0x68e3e90f279345af,0xc97512a95caa606d,0x1235448251489482,0x824a20812894da0,0x828a2011c51f9a38,0xe2439daffa21325d,0x4b94942a90820925,0x4a2594104ff4ca7b,0xa02341146b1ab253,0x52f5271aae51ad26,0xca6501efcf1c7dc7,0xdc485d7ffd60fe5d] := by decide +kernel
theorem a13 : Q 104 [0xb92,0x26c12d1484e809d,0x22900aa5e2a63a3b,0x9db8ab5e29878a4b,0xe281fa4a14004684,0x912104144105161d,0x45a740908a93a297,0xe8de75eb3eb2e898,0x3a206e92e525486c,0x408426b4a1482081,0x28d485410251a2aa,0x3a08a04ca2a1510d,0xb8d5a091088f111b,0xa8ce3b1190c95c3d,0xc4613e5d16259426,0x5b0434d24921330,0xaa3e2a5ba2f9d38a,0x5fe2ac78a49e2817,0xa4a1511210492af8,0x4104104148b0f200,0x8a8ba295e8ae73ea,0xfeaee8923a204fb2,0x1615920040ace129,0xc227856f14a3c11f,0x801f002b381406e6,0xa1b1036013a80aaf,0x4104241b04104f4,0x1a28a1b145888b6a,0x263924bac4612898,0xca7894d73d11c765,0xee50e530af29b5fa,0x2eacb28abf90e724,0x900920155c287854,0xf085f09fc11b8017] := by decide +kernel
theorem a14 : R 112 2 (p [0x4,0x4a48925728056f08,0x904a291290410251,0x2da35288204ea2a0,0x8428d8a22a504825,0x1c5145a23b1190c9,0xdc43d10992ea4a92,0x5240048d25225208,0x204a35288246d29b,0x410255b10262db82,0x4128e28ae7a23b31,0x72193387fa21325d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 114 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0xa1c,0x9fc9dcb672e4de72,0xe5b3972db97a8c99,0xd46fb2dbed464be4,0xae49ee6ee5efbc1b,0x4ba0b9cba0b9cb9c,0xb9d3a2ba2cebec76,0x30582e15eb69aee9,0x249248e491f91b92,0x8917a24a244e490f,0x92a32716a3217849,0x4494494546fb20f2,0x6370e2c9c592c81c,0x951a286e4b8c7fc7,0xddd7b345464f2c97,0xa2a3258f7a2a344,0xb63cf8a27a2c53c8,0x614e09e89e1371b8,0xc77dc7431d7a1b8c,0x73c71d11f174371d,0xdc6fb1bfc58db8d,0x7a1be2cf3f1699e8,0x8efb1a73cfa18ef1,0x61f3af1de6d7685e,0xd1fab19f76187919,0x7e463e17188c61c4,0x7088c5fe131ece1e,0xdf288f0e2c47088e,0x11196e18df3db871,0x633d988e111f6e18,0xd8cc5df916f11bef,0x9ed8cf9118b38cc5,0x7c47db11f6c55f15,0x5fb18a78ec27c11d,0x57d21dc6e314713f,0xa189bd0dc625ee3c,0x5e2c49e86e3a1b8e,0xd78b11fc5a1bb8df,0x78b4cf44711710f7,0xdbec86a5ec3f6321,0xe6c25ff6d1e77eeb,0xa8a220e1fe1ee894,0xe86887794d12996d,0x1c1badd61ce53759,0x4e868b8ca6894cb6,0x898c66eb2586fbaf,0x164b44961aeeb8d8,0xcc33c6618e33198c,0xc2fc6616e537d94e,0x86537d94cb615f3b,0x51f05853aec27c25,0xd47d27dc6e308f08,0x707f71d0dc76bc1e,0x2f160ef43c5d0dc7,0x6b71a67e2d0ddc60,0xdf8b4cf4cf06705f,0x7dd0c15cf5d87c16,0x9e85e08ffb68f3f,0xf05ba633181f81b8,0x1798cb604e5b31c6,0xe3603f6b8d96cc65,0xb31f2e3602f1b2dc,0x6c03c01fb7cb2dbe,0xc267ce9af5b09ead,0x21cefd27cffd35dd] := by decide +kernel
theorem a1 : Q 8 [0x1b,0x635ec6caa2db5bb6,0x971ab2db6971a2e5,0x8532fca1c8915137,0xf37744eb45dc983f,0x24ee46e3bfc8c7f2,0x6de1ee0ffc817a35,0x1a9a68d849b39afa,0x34128e0d1a923575,0x1120944229234708,0x208208293d90044d,0x3d12ff449bc8bc75,0xc61c4dd10ef4409c,0xde19a69b69a49a39,0x26db7b37dbd9a4de,0xcd94df4d24d01db0,0xdbeca5ee58ea333f,0x5190bf6c49c39c1d,0xd4603e0002882120,0x9800f6092884837d,0x31c1003498051622,0x2da28b24f64a5de5,0x7e4b267259038cc4,0x7c961be4b3372580,0xbc828ac532f82c14,0x98480f062c5600c5,0x82c149868b0582aa,0x2a2a9a2c16d018a2,0x80c5145018b296b9,0x538cc95c7fc6dc66,0x2ee330cf199938cc,0x3f6db5b8dd94f56,0xdadc6e376172d8dc,0x6ec2aab2b4931eb4,0x5b406a1c28bc94ff,0x249e3ee35fc98ff2,0x2de330c7e401c92d,0x92e324c5c930fe4c,0x1c92da298e897fa3,0x4324b64925ef0928,0x92892896c931c249,0x77928928973925be,0x5afc88f944b7c967,0x94e129bee1b5a25b,0x44b672e74e3ce3b1,0x572185782b9cb84d,0xc6e32c744771d0dc,0x743719cbb8d01dc6,0x57ee3a1b8cadcabc,0xa9ca7d2bd01ce5ca,0x5d31d31d9fd05ed6,0x72ed0e8af8e38a97,0xcecf5da1cf9ca3dd] := by decide +kernel
theorem a2 : R 16 2 (p [0x18dd8d371af,0x246aeb1bb1b8dc69,0xa63d965b6196d2e9,0x5128944e345cb0c4,0x98b9250e49239271,0xfc8a38838479207f,0x8dc6eb71a11c6a27,0x1bb634dd925b6376,0x596d865857961893,0x8724c3c927f248fc,0x65c4fc3fc21c9037]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 18 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x18cc623c438,0x7f3196c3b96cc71b,0x8d86fb5c6cb6632d,0x98f971b0cf1b5198,0xc2f857edf2df76b0,0x9e11ceb83f06e0bc,0x1381f02e03ceb807]) = true := by decide +kernel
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
theorem a0 : R 0 4 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 4 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : Q 0 [0xb716e01c03807] := by decide +kernel
theorem a1 : Q 8 [0x7fcff8b7] := by decide +kernel
theorem a2 : Q 16 [0x3cde601c,0xb80f02e05c0780f] := by decide +kernel
theorem a3 : Q 24 [0x166f3] := by decide +kernel
theorem a4 : Q 32 [0x3cc0f81f798b7] := by decide +kernel
theorem a5 : Q 40 [0xf37981f] := by decide +kernel
theorem a6 : Q 48 [0x7e66f3] := by decide +kernel
theorem a7 : Q 56 [0x1ff] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 64 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0xfb6c0f81f02e03c,0xb81700e03c07807] := by decide +kernel
theorem a1 : Q 8 [0x8e0,0xfc1bb6c17bcc1382,0xf7982752ef304edb] := by decide +kernel
theorem a2 : Q 16 [0x1b60fc2783,0x752edb79b6c2b857,0x6d84f04ec5c2383f] := by decide +kernel
theorem a3 : Q 24 [0x1dc,0x3b8670be1bc3386f,0xce17c2b84799a97] := by decide +kernel
theorem a4 : Q 32 [0x1b6db0ee1fc37b6,0xc33b6c2f87f6d87f] := by decide +kernel
theorem a5 : Q 40 [0x19c09f13,0xe27c4ba023c47887] := by decide +kernel
theorem a6 : Q 48 [0x52,0xe2fd4b80f16e2dc0,0x389f15e2bdb625c4,0x78229c53b6c43897] := by decide +kernel
theorem a7 : Q 56 [0xd719e35c,0x678c718e2dc5f8bf] := by decide +kernel
theorem a8 : Q 64 [0x7b8df10e33c1f,0x8ef1ce0562b998df] := by decide +kernel
theorem a9 : Q 72 [0x11f2,0x2e19c879071de1bc,0x838ff1fe39c4b8f7] := by decide +kernel
theorem a10 : Q 80 [0x9391f22e4fc,0x5637c9793f26e3dc,0x2383f25e35c9390f] := by decide +kernel
theorem a11 : Q 88 [0x2de1653ca7a97,0x28e4fca39379992f] := by decide +kernel
theorem a12 : Q 96 [0x157,0x85a4f2be55caf957] := by decide +kernel
theorem a13 : Q 104 [0x9997779b6d,0x2796f2ce57cb7967] := by decide +kernel
theorem a14 : Q 112 [0x19726e63cbb86779,0xa7998f858bf52e61,0xe665fc5661cbb97f] := by decide +kernel
theorem a15 : Q 120 [0x5ccf94732e63c,0xcf99730e67cbf86f] := by decide +kernel
theorem a16 : Q 128 [0x576d9d,0x739e5fce39bf6d9b,0xf36e69c3f9b735e6,0xbdb6db6d9776d9a7] := by decide +kernel
theorem a17 : Q 136 [0x36cef9d73be71,0xdb675db673cc39af] := by decide +kernel
theorem a18 : Q 144 [0x79bccf39e7] := by decide +kernel
theorem a19 : Q 152 [0x1,0xef6d9ef6d8e731e3,0x7d66db2bedb6d957] := by decide +kernel
theorem a20 : Q 160 [0x7dcff9f,0x76d9ff0fe7ddb63f,0xdb66bc7b9a71def3] := by decide +kernel
theorem a21 : Q 168 [0x71c93cc,0xd4bb6cb7b6cb3997,0x37e43cdb907999ff] := by decide +kernel
theorem a22 : Q 176 [0x36,0xcc78af050a7491e7,0x29ef327e67c9787f] := by decide +kernel
theorem a23 : Q 184 [0xdb6,0xda4b30de19ccf997] := by decide +kernel
theorem a24 : R 192 4 0x36c3f87f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24))))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 196 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x5e05603e34027027,0x6d80bba78ad670b8,0x5807801f01f007c0,0x5c03e00b000f007] := by decide +kernel
theorem a1 : Q 8 [0x13c4ce02082,0x381f81b8cf304740,0x5e07e0bcc102f037] := by decide +kernel
theorem a2 : Q 16 [0x5e,0x6082f83bccc1bd20,0x4f06700000008105,0xf066608278333057] := by decide +kernel
theorem a3 : Q 24 [0x3008108f08700fe1,0x200080de0ce0af0b] := by decide +kernel
theorem a4 : Q 32 [0x19e15e12e,0xaeb3ac70429c108,0xf05b618e0bcc1087,0x405f84f83f86385,0xfacc2de6615e9240,0xa414ef309f04f097] := by decide +kernel
theorem a5 : Q 40 [0x496,0x4f310f420e007f88,0x1ee1ee1ae19e1de1,0x4086b87380df0d7] := by decide +kernel
theorem a6 : Q 48 [0x45c3fe16,0xbcc10f713713712,0x711f6db6c3bc110f,0x439c4bc41c37c49,0xc4bc560bcc10d712,0x705e6086788fa117] := by decide +kernel
theorem a7 : Q 56 [0x16702be29e008,0x837f8af8ab8029e0,0x20451c201e78013f] := by decide +kernel
theorem a8 : Q 64 [0xb,0xb802ee00b7811000,0x810d716f157167] := by decide +kernel
theorem a9 : Q 72 [0xd1859a42ae3,0xfa35980d717f0d7] := by decide +kernel
theorem a10 : Q 80 [0xd3bcc1157040,0xcf81053c14065d01,0x97798228ef6e063c,0x1158ac2cd04db37c] := by decide +kernel
theorem a11 : Q 88 [0x33ec8e30e27ec8e,0x2fe24e85dc102de0,0x8d38b382057c11a7] := by decide +kernel
theorem a12 : Q 96 [0x10df8e380,0x56637e02cc000059,0x8db8078db8038d78] := by decide +kernel
theorem a13 : Q 104 [0x2407bc7fc0,0xfb800203de877c79,0xc77c01b71d71d71c,0xf1c71af858dfa1cf] := by decide +kernel
theorem a14 : Q 112 [0xf70cf00040,0x8a910b8441e10207] := by decide +kernel
theorem a15 : Q 120 [0x93c87c51c7bc0,0x248e10e47e46e021,0xc00cf002048be0ae,0x9e2488113a15321f] := by decide +kernel
theorem a16 : Q 128 [0x47843947963a,0x1ff0092395f94b94,0x395b95793f953877,0x8fb94f91f92b91b9,0x4b94794393f83f93,0xb937801ee0481026,0x726722f25f157257] := by decide +kernel
theorem a17 : Q 136 [0x17f98397,0xf8db8ac17782f724,0xf2f72ef0ef2071af,0x1870972e70671e72,0xdf2d79104108190f,0x96382a72d72cf29f] := by decide +kernel
theorem a18 : Q 144 [0x65e0240c5,0xcc9c18f800040c5d,0x230f0e717f0df307] := by decide +kernel
theorem a19 : Q 152 [0x208234399b9b3c92,0x1b39938269e6be6a,0xe68e63e67e69e68e,0x66e62e099f8b53f2,0x5d8824d799bc102] := by decide +kernel
theorem a20 : Q 160 [0x4aa692,0x492401bf850b85cc,0xc1377159b79bb8ae,0x6609b7b6e032f03f] := by decide +kernel
theorem a21 : Q 168 [0xf7cb3c03bf3d73,0x870df3cf3b73c73b,0xf3a737f0d73b7800,0x21d7a074e80ac6f,0xd1cfa5034b248e5d,0x37f38f470ee9eb2] := by decide +kernel
theorem a22 : Q 176 [0x798b1e6f33,0x7f41779a07a03e3f,0xfc7ee007cfbcfbce,0x7c3fc71c05c00220,0x81d39f39ef83d739,0x73cf3e738f0e73c7] := by decide +kernel
theorem a23 : Q 184 [0x127db6,0x92e73e39ec8e15e9,0x1e0de90e964f3477,0x48bef346f47f3974,0x89e14ef343f47716,0x237e38f417467447,0x43745f6da2b9c3a2,0x7a07b23a03a23a1f,0xa1b84fa17a13a41f] := by decide +kernel
theorem a24 : Q 192 [0x21e,0xc8e20e96ec8e96e9,0x27d257a4a741f4a7] := by decide +kernel
theorem a25 : Q 200 [0x2efe64e9be9,0xe6f34d731f4cf4df,0x4d705dfcc5d33f26,0x3c2db70b6dccc0a9,0x7e2b6d8adb6db4bf] := by decide +kernel
theorem a26 : Q 208 [0x1e693f,0xd3dc1798245e9de7,0x5e44e1022b874e43,0xe2b79a738266e082,0xf6e2b6c104ffc85e,0x167ee41f0b32f047] := by decide +kernel
theorem a27 : Q 216 [0xcfb2392ba8ba0f34,0x28ba0f927c2c141,0x70491d43d03c8fd4,0x3c569ce31edb4cf4,0x73b736f33f2370b,0xf4f750785a4924ff] := by decide +kernel
theorem a28 : Q 224 [0x1254f1,0x1754f15819254753,0xf0a6e9e6951d4bd0,0x87a53f5271075371,0x5a97a9382f30499d,0x47d47d3bdb6db25f] := by decide +kernel
theorem a29 : Q 232 [0x2,0xc7a279e794f8ad11,0xca5d43c5687e51e1,0x8e17f0b5874bf4df,0x4373c737734f2875,0x7f55f85c2d35cd1d,0x5dd5bd59db677fa3,0x158ad662b15a1793,0xb893aaf8ad55d09c,0x9bd41c4bc56aae2b] := by decide +kernel
theorem a30 : Q 240 [0x7c,0xe58e21eb0e09b382,0x8ad9e0820a33825,0x7e0b6d5fc02082f3,0x4d7d5dc179826ae,0xade7bea45673d72a,0x758f1074e7587567] := by decide +kernel
theorem a31 : Q 248 [0x323983a97,0xa5b97fa93a5397bc,0x2cfbcbbc75c45c09,0xd23cb9e16b2e90e5,0xbeb2f0b8582d758f] := by decide +kernel
theorem a32 : Q 256 [0x8000000bf88,0x800112e02016f02,0x104cc1004000c080,0x778082002044b820,0x82b8226698e61f0b] := by decide +kernel
theorem a33 : Q 264 [0x41137880008,0x225f00181024f100,0x111f0900035b802,0x38000e0408970c7] := by decide +kernel
theorem a34 : Q 272 [0x2d380,0x167c00063d9bd24b,0x2481133180201081] := by decide +kernel
theorem a35 : Q 280 [0x1,0x40235b820029d1a,0x7c56dc86135b7008,0x10000cf840ad7a4,0xe8cbe2b4ee84d250,0x3f05eb5ef6eb3e13] := by decide +kernel
theorem a36 : Q 288 [0x13341e,0x275e836184e66833,0xa7c56fd061349649,0x204023ae38e94cc1] := by decide +kernel
theorem a37 : Q 296 [0x833e7c573,0xc86830575d6fd73d,0x23d73cf5d7482e7a,0x8278e0820ae,0x382082082b8e0827,0x7e16fc0000c083b7] := by decide +kernel
theorem a38 : Q 304 [0x5e75,0xdf0ff0e75e70df5d,0xf5e70d75df071f7c] := by decide +kernel
theorem a39 : Q 312 [0x82011ad,0xc100059f017de082,0xc800a0f000004ef,0x99a420bc40f8aded,0xc2f7809adfc017be,0x606273c180090234] := by decide +kernel
theorem a40 : Q 320 [0x201057fd71c1041,0x567910933cc48147,0xe08046b7040016be,0x66085f780000050f] := by decide +kernel
theorem a41 : Q 328 [0x83acd,0x81c560ac7aeba497,0x3e012020ac3b03c0,0x89757f82001,0x57e2824008000557] := by decide +kernel
theorem a42 : Q 336 [0x20,0xec3ec2e2b0187c06,0x170730788bc2e282,0x4008002cb810f607] := by decide +kernel
theorem a43 : R 344 4 (p [0x263c2c45e,0x16f30587c43c1617]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (s a34)) (A (s a35) (A (s a36) (s a37)))) (A (A (s a38) (A (s a39) (s a40))) (A (s a41) (A (s a42) (s a43)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 348 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x68d04d,0xedb6da34b289ba9a,0xda3cb31a34349b32,0xca8cc6768c68d064,0x4726ccb2a33b6676,0xdb652ecca4160e24] := by decide +kernel
theorem a1 : Q 8 [0x80d,0x25430c305fbc510a,0xc00808bcf4000844,0x2b034d30ac640692,0xe400c26158c003f1,0x400780cc53400,0xf801c44802e001e0,0xe2082082036036,0x6432cb2cc11c924] := by decide +kernel
theorem a2 : Q 16 [0x3f0,0x9e08ac101f8204,0x71807e028a02cb29,0x98ca134185601fc0,0x5402fd22ce681660,0x37017a13300be09b,0xa9ada242b80d598a,0xe2cdd4b078136027] := by decide +kernel
theorem a3 : Q 24 [0x4,0x56081dc01dd90191,0x1c5016591101be0a,0xd2037a6590666733,0x1249604264280820,0x67033815cf7009e8,0x14808e05fc2b4057] := by decide +kernel
theorem a4 : Q 32 [0x8d4001,0x818041ec4047a04,0x2010417e1000020,0x83a820820180820a,0xb31582dc15e07f0,0x3b829e004f802340,0x12e08f5008234001,0x40810566081fc10,0x4381bd990259e03f,0xc0cc0594cc644259] := by decide +kernel
theorem a5 : Q 40 [0x36d803b6,0xc0efc2bc92067e49,0x605200e70825e3a0,0xc837d035d9067a49,0x24942b05820a2492,0x8520920820416e08,0x29c1008702b06382,0xaf0413e0a002408,0x5982097041050412] := by decide +kernel
theorem a6 : Q 48 [0x9240a4022e,0x10fcb235662b0160,0x103020e0ff410240,0xfe0770c83dd96532,0x190190102032c804,0x1de0839c14004802,0xb3041be0a0120502,0xd70410a00419e0a] := by decide +kernel
theorem a7 : Q 56 [0x12,0x652c0a04a0932126,0x42ce92c0a4205dc2,0x9e104b5f0c85dd05,0xbd90b3b202be1570,0x14f0a3a09fb2cb22,0xb2c8059652652c08,0x49900845c1083820,0x10438583c09b8235,0x304021e011a880f,0xf40800ea082084bc,0x24e160e0024008f8,0x22b041ee08208500] := by decide +kernel
theorem a8 : Q 64 [0x36e032e18,0xf13305e60855c35e,0x8d420805fc02351,0x29e810082082197,0xd385980000cfacb,0xc32ee82f30428eb2,0xf0c7ba0bcc109fec,0xcedb6c8dd995b6c3,0x6d8061c2ff96bea0,0x61d4883cde682fef,0x3cf36458cc119659] := by decide +kernel
theorem a9 : Q 72 [0x196400eb,0x815a0e780e780c88,0xe28b32c88ca59e50,0x38e902187042ee0a,0x400901586fc1408,0x5bc10565e0290021,0x670506dc1798215f] := by decide +kernel
theorem a10 : Q 80 [0x4ae045e,0x1d780893d6be2471,0x1b885d78e0776446,0xec811f88dd9117c0,0x44e8087c42ea010,0x468000083c410408,0x16440e1ff6633016,0x596598cc01f701ef,0xf388208c4119820,0x1ca4d96577ecb2c8,0x9249190efb284044] := by decide +kernel
theorem a11 : Q 88 [0x1,0x6608143c8c473d81,0x4389fc1905119640,0x13f812b8804ee26f,0x133c4041e25f021f] := by decide +kernel
theorem a12 : Q 96 [0x587e27f02b499e,0x62436659670ad914,0x562b14bc2dd8eb31,0x5c0c562b14f80454,0xe053e2971478137c,0x890a5d614780c88e,0x280a659650801019] := by decide +kernel
theorem a13 : Q 104 [0x2083a820820104,0x149c041041041401,0x16bacc1107820882,0xbf0859e0881c1040,0xb3c56087fc166bc0,0xb1c56e00881042,0x4c40fb820820820a,0xbbf02c759821ef0,0x41057710afe20056,0xe0042060107b103c,0xe815d82010455f10,0x20560877c1490] := by decide +kernel
theorem a14 : Q 112 [0x2b30448e,0x80cb8505705ce81,0x16f80447e0820102,0xb0446e08005be2b0,0x445ec77100208d45,0xae044082291044e0,0x8208208280042cc1,0x10f8208282090235,0x21030083d88217,0x40804020865c2000] := by decide +kernel
theorem a15 : Q 120 [0x4,0x924b28902504c85a,0x242b00e8e0a9c4ee,0x12408ac113382902,0x2bf858225f041100,0x71c5ee29f12be8c5,0x60114382082c7765,0xb6082083a8301061,0x60893d85e19782ef] := by decide +kernel
theorem a16 : Q 128 [0x820838180,0x820a0327c34719f8,0xc9c66e08cbc0031f,0x100327080006031,0x7824154104620c7e,0x92003c62e30f030,0x7003802342ff5044,0x2408148159029,0x242028120e059099] := by decide +kernel
theorem a17 : Q 136 [0x24b,0x20eb883871bfa011,0x2101bb8dbc200012,0x20c8d7c01b38d7c0,0x5140596533194221,0x8b82357046ae3471,0x9b81878285634f04,0x67e32f1838281090,0x42cc117f820a012] := by decide +kernel
theorem a18 : Q 144 [0x76e208208208,0x729365965982492,0x4080f3c78e109220,0xcc8854d91df891c7,0x6e157004600ebc41,0x460001022a49001,0x494412369650414,0x420092492492c087,0x7d041323a708244a,0x48004a0894a2091b,0x48e7c72e10510804,0x4048900471e94420] := by decide +kernel
theorem a19 : Q 152 [0x4,0x932ca4b03121ca09,0x900107c82e041188,0x120402be00efc4,0x104104100e446cb2,0xcb304924841f03df,0x28e1570082e041,0xeb880012040903c7,0x9e2470100f788c6e,0xf0450111ba0b783d,0xc1af0324070bb853,0xd94001e3812380f3,0xc104036f8208020c,0xf62371ff8fdc7de3,0xe7824924004600f7,0xc7ae20004810213f] := by decide +kernel
theorem a20 : Q 160 [0x1,0x2492496044ce0424,0xf84124862e324922,0x725e7895c4237913,0xd0123925c49f091f,0x9000490e47f924,0x8477237a02055c70,0xe10c3c4047fe21f1,0xba233c11a004beb,0x5f0107053c836722,0xf915c113c40abc04,0xc100dfc88e208013,0xa901c7ee087e4371,0x85f01ff249084e9,0x2492c0a44a8825e3,0xa09285003af0824a,0x2091b4b2820a2100] := by decide +kernel
theorem a21 : Q 168 [0x26bc2578,0xb0500c1009099f24,0x1094f0582c16087b,0x26fc124909ae4cf8,0x24463228a208e6f6,0x60910120a8542804,0x98e94420492c84fe,0x212fc96e80448409,0x5e4a708000488329,0x1292652253290e50,0x490c9258ddb1b979,0xf92a9ac6ec6ec12d,0xb018fe44e137e586] := by decide +kernel
theorem a22 : Q 176 [0x2b05280048,0xaca5e0041081804,0x6b0410204a2e5270,0xb3000051f0b30604,0x8209000042060107,0xb820810251708003,0x448560008a083d1c,0x50f00a50f27f88a0,0x50f25fc1bb80c80,0x4027941e427fc104,0x25bcddc160b04d49,0xbe4f784ef92484e7] := by decide +kernel
theorem a23 : Q 184 [0x2b38,0x2a3887c100a08240,0x2af801029f80041,0xb82208095bc2000,0xace55f0820008c,0xc8832365e7edb6db,0x6c68c9d0a5d02ab9,0x53f2c6a59151ca7e,0xb255349201248065,0x2492c08a3c081770,0xa784100234043e21,0x74208d0000902059,0x4000114dd4402045] := by decide +kernel
theorem a24 : Q 192 [0x2cd91,0x4259668a8e160b0a,0xf215a85861c2ff94,0xd2e6159a81881a0,0x9229f8410410410a,0xcb8e5bf15acc0db6,0xdb6db6d857962dbe,0xc6ec69bb048ddb1b,0xb2cb6c32c2b2d7ac,0x3248905267205248,0x320a1c8381493292,0x482491390a7c42d3,0x965d0c01f2d3955c,0x2ee10cdc009000b9,0x67c00597082054f0,0x814f2c7804404a,0xde587057f0000577] := by decide +kernel
theorem a25 : Q 200 [0x25,0x349499841249728,0x3cc2093ccc9e8c8f,0xb6db0ad030f97df0,0xac185d6663f85831,0xb80100828598bc00,0x62730fb22985d079,0x955f05868e8b8eb3,0x81983f42dd8e822e,0xb706072ffa2fba5,0xcc25ef7984684915,0x3c20822f3a082859,0x6fd177cbae8043c1,0x73f6db6db6370af2] := by decide +kernel
theorem a26 : Q 208 [0x6a0,0x187e2129d41040,0x667080001041d410,0x40301041401db6db,0xad00c385ff3394c,0xf34b2496cb3c90bb,0x6db6db0ad197f6db,0x6db615a405703585,0x71499b39079a4657] := by decide +kernel
theorem a27 : Q 216 [0x25b,0x70474e0820a4b0ac,0xd2e08158239f0520,0x96bc11cb8208296,0x159a3c1041141040,0x208208c0880931c1,0x564802c3f25fa6c,0xf808015cd0e00d50,0x187e212dd367c41,0x199ccfe0cee0000,0xcde0b0fc95f02082] := by decide +kernel
theorem a28 : Q 224 [0x41041d,0x4180180820a00820,0x820935c10410410d,0xb2b2f04104106020,0x83a8201075041041,0x4184cf0082bb041,0x411cad1c104d3e0,0x830020c901041075,0x80c041050041041d,0x4104030104140105,0x6608efc10436e815,0x9823b704063c2000,0x4041d78208281650] := by decide +kernel
theorem a29 : Q 232 [0x2b3047ce08,0x2124940d247b48d8,0xe9001008235f8216,0x608f7c104101063c,0x2046a0042060107b,0x107ae81008041adc,0x2000041041041041,0xc8720820eb010410,0x4105004104107204,0x1075808208208281,0x59c79f0104559841,0xabe041e3a8208,0x9abd0819a9c2000] := by decide +kernel
theorem a30 : Q 240 [0x23,0x50448840c1041ec4,0x20b820820820a070,0xf40e1eb2f35bbb33,0x5e60903ce0e08af,0xe160901c10411203,0x779bfd66a1bdc088,0xddf92423c8dc8008,0x284e08604b8e08ff,0xc100acbc050566e7,0x4d4e69f6d8abe3c,0xccce5bf1d8256f3d,0x945c9be3f700acbc,0x16178209b7e2cc24,0xf0d7f21b5cd9e081,0x5823ef0410127100] := by decide +kernel
theorem a31 : Q 248 [0x4f7e7b71da8,0x64f33f975c760961,0xcf652727b90dc02b,0x2f0410565e6df8b3,0x3d7c90567773b39e,0x9ccee7b04ef041e7,0xcf2e0ebe78f533c5,0x7f4bf77a7a124516,0x71d4b38ea59acd60,0xfa33ab9e1c35e647,0x337973caee51f273,0x909cefe6d737f9b3,0xceee76f3b3e8cebe,0x75708f9d3ce8e9bd,0xb6db6d85ce9439f9,0xcbd60187073f5924,0x1667374090805ff2,0x48872f480002cce,0x4e71f00007170405,0x98241f0410410dba] := by decide +kernel
theorem a32 : Q 256 [0x20820943c10410,0x416571e083a82080,0x41041041c06704c1,0xe0919c100acbc050,0x567e7303917cdce7,0xe74da6cfbe1af32b,0x9a1cbfe59f297941,0xc8ae34f17b84dcfa,0xe0c7607817c04e7c,0xf607800b2e04227a,0x3e3880c050402fe6,0xa73df83c780003c3,0x820ea08208208309,0xfe01041069d41047,0x2b8f04d3e0827b70,0x61e9c1d4180c04f8,0xe5e72c7822382166,0x77f04bbe090fc104,0x1012f093c805676f] := by decide +kernel
theorem a33 : Q 264 [0x265f,0x493e0a052585680,0x704c7e0925c101a7,0x8c6e48f177867ce,0x6e03706160921c16,0x17c3939ffc131782,0x47f0585f0e3e7f71,0x21fbcc4e4773ff9f,0xdcfde7172d391bc1,0x1ab80c384005e7df] := by decide +kernel
theorem a34 : Q 272 [0x6376db,0x4b6376372372c92,0xd22c326590690410,0x41041042069041a4,0x1069041071a0e581,0x900392c8d5965944,0x48003480591284,0xc9010b304a6e0829,0x248104104020c401] := by decide +kernel
theorem a35 : Q 280 [0x124962b24d,0xa1a26560857b6db6,0x59adb6db015ac2b5,0x301a24b3828aa122,0x902084124916705,0x1549020841244928,0x4c21025242388208,0x82924034723282] := by decide +kernel
theorem a36 : Q 288 [0x32b042b4,0x2b42b15804202c4c,0x10400754300020a0,0x80460011200c0196,0xcb851908569981b2,0x332cb2b050547611,0x456a910124909904,0x924a638ac96be34] := by decide +kernel
theorem a37 : Q 296 [0x120b0b160b059208,0x5892492400044200,0xeaa4820405080000,0x51040000805040,0x802804020001,0x42000254a40048d,0xa5288208d1504145,0x1000a12170002b82,0xb0011a890b820400,0x40985a03e2cc0004,0x6cbc12092452480d] := by decide +kernel
theorem a38 : Q 304 [0x506022020c,0x6440bc80c066a08,0x20c780002631d05f,0x8ee209e3b204e924,0x924044c20c1ee20c,0x30c34bc004100a04,0x30c30356084410,0x3f320005318e821c,0x77102f161f1ddb6d,0x905b6976996da32b,0x411e44e9a4171160,0xb059204078924924] := by decide +kernel
theorem a39 : Q 312 [0x2204,0x298c7425e3b88,0x478ec587c0001318,0xe849c77107f3a71d,0x14113010104280c5,0x9a9108e0c883f904,0x264883708f820821,0xb041d4104165e008,0x3a820820e041d410,0x41158301d64417a4,0x901c825049131041,0x46408d0504724009,0x14105280ac08d018,0x349810a4a2830104,0x100c045985370285,0x658482c3207e6002] := by decide +kernel
theorem a40 : Q 320 [0x36da65b65,0x9341d6cce1109f84,0x11e804802ddc0036,0xd96c995995a5db6c,0x82da5d25ca5db32c,0xad047913a6d96eec,0xe659d2e58265965a,0xecb296492ca5059,0xc0b282d229301411,0x110106032440b83,0x2028110991ece137] := by decide +kernel
theorem a41 : Q 328 [0x56cb2c82080,0x596632cb2208a409,0xe614924904884f80,0x36c01040000006d8,0x8041000001b6db20,0xb6d2ed32db465682,0x3c89d3008576dc10,0x46206408e08c4104,0x1cc1049046239047,0xb6db21cadb4badd3,0x2db46569288d13a4] := by decide +kernel
theorem a42 : Q 336 [0x141,0x160a240856a03103,0x2084c10916030100,0xc8ec926060b01808,0x6476492491c4e21,0x220904100008a08b,0x5120ae4064813fb,0xdbdebbf5dfa15da7,0xee2f1419348f3924] := by decide +kernel
theorem a43 : Q 344 [0x4b14586dd0fe87,0x72184c1050ee0888,0x6704442f82341000,0x1af9801318e86,0x9c7710df0871d141,0x808082140456a44,0x3383221bc1904260,0x84867c10410d8208,0x34820e0083a82082,0xe0410410616083a,0x8301d603ac00098c,0x7432e3b88678ec09,0xcc001318e863c771,0xbf0871cbe082e27] := by decide +kernel
theorem a44 : Q 352 [0x897158210652,0x44bc40a23d10ecc4,0xb29365020820165,0x96428204164b2d02,0xca24282084a020ad,0x11a4060d203810a,0x4a1bf14180822820,0x180cc29b81145d86,0x9b6d223749221fc4] := by decide +kernel
theorem a45 : Q 360 [0x800,0x589820800ea00010,0x50402300008af158,0xac229d14e9329927,0x61933333033300cd,0xf677a25d8eecef05,0x84c066fc1b643272,0x3447b35e960b0984,0x3191a21d9aee82c2,0x7064f10600eb289f] := by decide +kernel
theorem a46 : Q 368 [0xa3,0xc259ef1c8d16e2a7,0xa5b0c27881544144,0x166a4629fc506c34,0x184d24924044c20c,0x1ee20c30c04c0200,0x1410402102001860,0x460b040d49248011,0x308307b8830c3013] := by decide +kernel
theorem a47 : Q 376 [0x8e7745,0x8f8acfdd0584c043,0x1751debb59f82c26,0x8e718008002631d1,0x5f8ee237e34fe04d,0x2490467891815b8c,0x5d7402c04c20118f,0x8ba8d75dba0b09a3,0x3c008c702631d157,0x8ee22fe3b02692c9,0xa84a08132a48af88,0x208008291b7f2002,0xc4b68b0d2686c826] := by decide +kernel
theorem a48 : Q 384 [0x162509d161,0xa493003101440284,0xe420cb0490151010,0x80411a00c8800123,0x9dd16be243741613,0xc4566bc0848c59f8,0xba0b742793934882,0x27e4900006388004,0x411a022efe2000] := by decide +kernel
theorem a49 : Q 392 [0x59800,0x4677c66fe8d8ef19,0xdf01702608ac1483,0x803145a41d85e8ff,0x7426289223fe4433,0xc926060bbc59248f,0x3924909911ee2c4a,0x13a2c34926c40a92,0xa462dfc5d05ba13] := by decide +kernel
theorem a50 : Q 400 [0x840c040105022,0xb090f0001b6db0ad,0x15c0f0510920acd,0xf910a916eb0c0c83,0x2d108120161a6006,0xa02c041111bf20,0x20880cd2038182f7] := by decide +kernel
theorem a51 : Q 408 [0x104140,0x8006186582481592,0x4b0296646054494b,0xb6db20b6d2ed32db,0x4656823c89d30490,0x590da61810750410,0x4104104104104185,0x820820820bcc2084,0xc048105022b1585,0x9a0002404da19240,0x8381c10598ac4099] := by decide +kernel
theorem a52 : Q 416 [0x48,0xb1abe29272182c26,0x927041091f0419aa,0xd01920381834f141,0x5248b82b0234832,0xd8209619606e5061,0x825865b218600680,0x49245248e7789a2c,0x66e91f21b0c27944,0xd1632f48b90d8613] := by decide +kernel
theorem a53 : Q 424 [0x105200ac30230,0x2b0492480c43c7c0,0xee40dc3c7c04c020,0x820a04018604606e,0x4206858020820a0,0x40c08c0d07021034,0x208290216046046,0x56081a9001d1885,0xdc7402c04c2c0104,0x1408c08c0dc0840d,0x900e77cb6186006] := by decide +kernel
theorem a54 : Q 432 [0x12492022,0x61060f7106186026,0x20820a04018604,0x606e04206a492480,0x8984183dc4186180,0x98008208281000c3,0x23035604206a492,0x4044c20c1ee20c30,0xc04c004104140803,0xc08c0dc0840d492,0x49202261060f7106,0x1860260020820a04,0x30c08c0dc0840d] := by decide +kernel
theorem a55 : Q 440 [0x2083102001860,0x70210371bb6d925b,0x1b81b91bb6196996,0x18000c880006c341,0x81b81c6ec6ed9246,0xec6e06e46ed8654e,0x9161b1bb6d925b1b,0x81b91bb619699618,0x496030036986c92,0x49202261060f7106,0x1860260020820a04,0x30c08c0dc0840d] := by decide +kernel
theorem a56 : Q 448 [0x2241959,0xf177ba0d86134924,0x93f49b89182af8c5,0x6830c3013000910,0x402901a000125,0xe000082810004141,0x720006acb288343,0x9c92402482cb2892,0xfc87292402481000,0x18020820a0460460,0x6e04206800820828,0x1000c08c0dc0840d] := by decide +kernel
theorem a57 : Q 456 [0x44bb82,0x101019224b782967,0x52251c1912be0c82,0x130424aee0ea0829,0x57041069041c01d4,0x1075066a0820820a,0x53c10750603ac075,0xc6edb6496c6e06e4,0x6ed865a658600020,0x820a408000830230,0x35604206a4124901,0x1308307b8830c30f,0xcf093700000489c4,0x195bcf7128f10702,0x69249202261060f7,0x1061861069249008,0x311307b8830c3013] := by decide +kernel
theorem a58 : Q 464 [0x4926,0x564925814b258141,0x246a54aa501a85a8,0x952510411a2a0828,0xa2000092030004d3,0x49864a465a7c531e,0xda76184e263c1042,0x52032648f823480c,0x1a407021494b3e92,0x5924dd2fe820c165,0xc629774ab821809c,0x4d1658f4b7a61c86,0x13097fc000244e20,0xcb0e7b895f843883] := by decide +kernel
theorem a59 : Q 472 [0x41020,0x40a78c9974d38400,0x133e043e1058008,0x102085c64cb84000,0x20820a408014c3,0x23035604206a492,0x4808984183dc4186,0x1809800820829020,0x18604606e04206a,0x4924020c44c1ee20,0xc30c04c003004104,0x1408c08c0dc0840d] := by decide +kernel
theorem a60 : Q 480 [0x50b45,0xa2d245a4912929a5,0xc51168b45a492491,0x2929a3c1056c9afc,0x5163b4d3a6fc86e8,0x20849b74dfa499f0,0x41041041041041c0,0x820838a2c769974d,0xbba130bb80b009af] := by decide +kernel
theorem a61 : Q 488 [0x2c16,0xa248056ec92484c,0x9139e00414910145,0x138e2c4b284a,0x2c0b60869a49242,0x66d90b0ac920044b,0x2352012d91b80c10,0xce271629942740b6,0x869249242664927,0x1d44484254924bc2,0x820820a44e7c806,0xcb21538f90481004] := by decide +kernel
theorem a62 : Q 496 [0x20004c63a6b71dc4,0xf3c76397c0000a20,0x8040222803220000,0xa0080445006200,0x49fa0004ef88ecc,0x4d5ebb8ec05c09a4,0xde009df90574d4e6,0x9f171153ae2ba284,0xd064461052440541,0xfe9000820828100,0x30c08c0dc0840d] := by decide +kernel
theorem a63 : Q 504 [0x2c1011,0x11bf20041820324d,0x2580e061bfd24901,0x8865b81dc7432dc0,0x4c235c2103041ec2,0x410502a0f408000,0x2459045200a3cc29,0x249249048a173738,0x463818baa0f617a7,0xddd09c004c63a6df,0x1dc503c763a2c120,0x90411e62b12281e4,0x9099227fcdae044e,0xbb6e045fc1026dc2,0x51e082089f782162,0x20fe4975913de6cf] := by decide +kernel
theorem a64 : Q 512 [0x82086c10,0x41a410d838020ea0,0x82086c18082082cb,0x61601d419145fb6,0xdb20b6d2ed32db46,0x56823c89d3002a09,0xfeb249249202261,0xc8e0f71c8e1a6e02,0x60090200088a0045,0x13840010628b387a,0x89d43ee84c050fb6,0xc44f381208000003,0x83a3bd6608208414] := by decide +kernel
theorem a65 : Q 520 [0x8,0x29570410d820820e,0x410410546e0820e,0xba820e8086c11410,0xd8a086c104104106,0x1608208208208208,0x2a3f060301808c00,0x146e336d29e0e06,0x17a820822b85c061,0x7ac2e030bd536757,0x41d410410410410,0x41041041040b04a6,0x6060301d20335041,0x4360820820e0083,0xa821b04107020820,0x830b041d419145e2,0x8c26060324066a0e] := by decide +kernel
theorem a66 : Q 528 [0x20ea082082082,0x83a82083a820c2c,0x104104179a9bd099,0xa59c108564820822,0xb15a056700ac9805,0x648b02824104798a,0xc48a0792480b9093,0xbb8a200448010608,0xc88479220fc1901,0x9a8209dbc08a6752,0xfc04c1026fc257e0,0x820823ce162295e4,0x8a4f9aea76714100,0x4041142808ad4886,0x79149f249148e74f,0x1410850240458a3c,0xf0ac489ef9221be4,0x9148e74749428008,0xd08a48988208a933,0x86aa27fe4775048] := by decide +kernel
theorem a67 : Q 536 [0x2a3d0,0x987040a8a040ac1,0x9069040104206020,0x8281158ad660000,0x900129b4bfc02415,0xd3df9edc5c455338,0xa4315d543e28b1da,0x97c86ec00098c74f,0x5e3b8a578ec752ee,0x282084a77054de81,0x920828a9d7045154,0xce08a28161140b09,0xe1e022b4db52fa4a,0x7f53b82125bc1066,0xa0150180a064877f] := by decide +kernel
theorem a68 : Q 544 [0x2e08,0x164d10b1e72660c,0x8a1792132490263c,0x5041492707404188,0x5141140a2838142d,0xa7df80b3b2a7c504,0x282820c064901c0c,0x8a973eb8a0102a12,0x22cd1e7a1624924,0x8a9780e04f9fb6b7,0x6c82876d2ed32876,0xd1e6a9d11ef113a6,0xb810900bf809030b,0x543859800053fa45,0x9f1f153baa3c8613] := by decide +kernel
theorem a69 : Q 552 [0x5814490,0x455bc40c924b0ffe,0x281208aaf9249250,0x413fb820ea082082,0x820820ea0820830,0xb041041041041052,0xa9c13f78a08008d0,0x10561582b480eb01,0x8944212187013205,0x6a9f1441148028f3,0xa4904924924a7e7] := by decide +kernel
theorem a70 : Q 560 [0x321b21b09860c38,0x20809241c0ad5af2,0x4046c8ffcad7d856,0xb02120805fc11a84,0x820a0559eac70b3,0xabf03145ab3d,0x85eab774260628b5,0x63b0bd55e4376480,0x8ad44ab7557a4abf] := by decide +kernel
theorem a71 : Q 568 [0xa168b45a48b4922,0x525403997d25856a,0xdf830ac2482c86d3,0xc308244c8ae242b] := by decide +kernel
theorem a72 : R 576 2 (p [0x6482,0x990186130d16cadf]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35))))))) (A (A (A (A (A (s a36) (s a37)) (A (s a38) (s a39))) (A (A (s a40) (s a41)) (A (s a42) (A (s a43) (s a44))))) (A (A (A (s a45) (s a46)) (A (s a47) (s a48))) (A (A (s a49) (s a50)) (A (s a51) (A (s a52) (s a53)))))) (A (A (A (A (s a54) (s a55)) (A (s a56) (s a57))) (A (A (s a58) (s a59)) (A (s a60) (A (s a61) (s a62))))) (A (A (A (s a63) (s a64)) (A (s a65) (A (s a66) (s a67)))) (A (A (s a68) (s a69)) (A (s a70) (A (s a71) (s a72))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 578 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x4803f82db04,0x62c160b058280e48,0xe2cf45923c245923,0xc5404f25162aaaaa,0x8a0316d151145145,0x1659406f2db2c32f,0xf865b65865bd80e5,0x86586500b803da72,0x1f84070da03b6418,0x4104f70b6e424030,0x1700f488e06c01a7,0x4c02f1598155550,0x13c560c2c8ac115d,0x6aaa8a2ab15801f1,0x59815f5555500bc5,0x60164560828aaaaa,0x8a2ab1363322b540,0xca803f2a134c0a02,0xa0588e06ab3d5455,0x40795555172a0074,0xcab02a9569a100b2,0x2567b00a95555545,0x1a54501c52aaac5,0x7d4d8ccaa065643f,0x904d3028180b11c0,0xd8a8aa80f2aaaa2e] := by decide +kernel
theorem a1 : Q 8 [0x538101704006434,0x97212682bc3027c0,0xcb3027c1807e037c,0xa0140c05017bb803,0xe00750904b869c04,0x7a6c10f1362e0000,0x3f813dc0d804f401,0x901a4b9003098681,0x132616dd0482c028,0x145d04d248b936f6,0x8d5cb4d9e4078346,0x8e51c1a352496682,0x92e420820820996,0x59640000f4003b81,0xbc088a1c89e80044,0x5090092ff4000844,0x2b00003d000ce05f,0x22381b00c861a4b,0x90030986023000ae,0x9e24a3982057d1,0x3d01811e7a27a20f,0x67a0380306c01854,0x60d5555559ec964] := by decide +kernel
theorem a2 : Q 16 [0xd70639ed02fc580a,0x5b800cf81488497,0x4742c28402c14542,0x882a82292403d002,0xa34950e444440000,0x63e92a00692e424d,0x57869017f058608,0xc582c160b0501c91,0xc5923c245923c9e8,0xd5057c255555545,0x8280c58451454451,0x4505b60b700515aa,0xaa730955415f102,0x7354156021b4ad20,0x82aaa2aa806ac155,0x550a09567a28a064,0x1ec0f40d25ca480,0x1a09ee0689e8815,0xc03c300321a4b901,0x692a0d382000613,0xc0004fe92a00002,0xb803dd25ca09348a,0xa84a1cc41a700b86] := by decide +kernel
theorem a3 : Q 24 [0x3d000,0xa044408885094390,0x4bc00908185860,0x878af0064093c160,0xa0382a3023e2c160,0xb058280e133d39aa,0xaaa10755507baad3,0x160a03b451451454,0x4501823b08bc0284,0x3d505539aaa841e0,0x2082a820aa09cd55,0x52a28b1515510914,0x5155541ce0b6c1fe,0xa80afa28ad505539,0x84aaa0f780820aa0,0x83010da549555145,0x1551451412acf400,0x1de2082123903d8,0x20821203c1836087,0x310e627b21f55554,0x1ceaaa0306c9119e,0xc4612924a1448810,0x49285122c094b4a6,0x9a06faaa84104542,0x280ed145001492c8,0x154a48037f204e68,0x1a41041541050272,0x3550b0aaa501ae08,0xb4890512401a1610,0x40a0554117510462,0x89e8b040418082b4] := by decide +kernel
theorem a4 : Q 32 [0xda4,0x3fb6dadd8dd85656,0xdb6c17fd967b6db0,0xc2bc92417744a402,0xde1048944a4aa095,0xb4aa0340df08a255,0x97ba0d3f42550540,0x49128948008250c2,0xa144c41148d2600d,0x121144aa821aa884,0x36592756350a167,0xc8057f2491290092,0x85209208298ddb1b,0x8dc6ec92d8d369ff,0x8dc0dc8dda5974b8,0xd1a43eb0f71a89c6,0xab96181041041041,0x426f8020821b041,0x1410410410410750,0x41d4404104104404,0x25e0849c180a08b8,0x3fc2af0053e040ef,0x480f4224051c27ea,0x13d40128720809b,0x81040840c020f620,0x47d0208201042000] := by decide +kernel
theorem a5 : Q 40 [0x29255,0x640aa52403bf9027,0x340d20820aa08281,0x391a950b0aaa408d,0x4058201bf008d440,0xdba0402003a82083,0x3ae1cf41024208b,0x83fc001c01080a80,0xe3aaaa0c82a81582,0x1af04105510049a6,0x924a142b28429027,0x23524906fc5692c8,0xd4b2596410f15800,0x6dc40d7cf444413,0xa89e88882443a,0xaa034e1a7ec0a841,0xc2a0f754071593d8,0x8c441015010046a2,0x69d02082a804e60,0x8208012aa8aa8021,0x154a4187cb20bf,0xa0552920177c81a5,0x22410414082900cf,0x8481391b2f741649,0xb4954197418f5532,0x861d66085bc1042] := by decide +kernel
theorem a6 : Q 48 [0x154a4a893d6,0x421740aa52403ef9,0x34a4482082db041,0x48412f88dc2409c8,0xd94785854da4ab6c,0x4be84aeabac8224f,0x5441e087bc104192,0xf80a0ac48f25f11f,0x811b88bd089dd998,0x2a9cd95556558aaa,0x20754154e6aaa1e7,0x82082082ac8ac9,0x26c21fdb6c03d8dd,0x85656db6c217d951,0x7881f6db6c8dda5,0x1e92492ab2492403,0xfe91281a414aaa01,0x409481391a950b2a,0xaa4924aac8154a44,0xa44a4aa092c0a04a,0x409c8d4a85855520,0x54201101101556,0x429111022281300,0x5604aaa02483ee89,0x4807bc3ce1048944,0xa4aaa12b6901df47,0x681be1144ab2ef9,0x4780d3a095555540] := by decide +kernel
theorem a7 : Q 56 [0x2a0,0xaaa80db19f814f62,0xdf89015aa3378a8a,0x2b1407056280d942,0x9285703160ad5158,0xaf4632f15a42b818,0xac62eb0da51e2b15,0xe6464e7b18f80afa,0x8318baaaaa955551,0x8782aaaac04e6952,0x55052aa8aaaaaaa8,0x504ab3d545183b22,0xff015f4515aa0aa7,0x35555550aa295255,0x56280a5551451555,0x50a09567a28a2f71,0xd8bbe454062e716f,0xaaaaaa8aac91c2a8,0xaaaaaa9cc2aaaaaa,0xaaaa1588aa280e0a,0xaaa2d71678b1c57e,0xcaa2b75511578a9c,0x53e2975451e28713,0xfaaaaaaaa0354955,0x5540673565df28f5,0x5597baaaaaaaaaaa,0xf75615515406aaa,0x277145702bea55a6,0xaaa26f8a84851042,0xa855514554554515,0x580002671042440e,0x243fe9ed510424,0x78306c1243eac90,0xf888c31a61555501,0x8355567b3d927b25] := by decide +kernel
theorem a8 : Q 64 [0x8f,0x5c79edb039f14563,0x3f1978ec118f9ec5,0xfe2ef15fc057608e,0xc19bb8208f1e51e3,0xbf1d38e1e5ee28ed,0xc500f83fc513b8a2,0xaadb1d3aaeb20815,0x822b704003af6d8e,0x9d574560b6c73f05,0x15822af066ef0240,0xe5c2240e3c70ea0,0x13d4012840c0040d,0xfc093b81bb882011,0xd42060107b1054e8,0x10410082ac400036,0xf6d8d9d57456a82a,0x9cd50aaa29f80820,0xab010daaad01c105,0x5555145155560aa8,0xd59e8a28006be24,0xee3571a78827a23a,0x2063d073f4f6a882,0x9e80c52e1a70e6a,0x9ce1cc7b0e60e6aa,0xb2ef555540600724,0xf67b3d9eaa08d1d5,0x4ec040ac11478290,0xd053d8b9c50db104] := by decide +kernel
theorem a9 : Q 72 [0x841f8,0x41782c151840f160,0xb05909018b27a035,0x551406a8ffd55458,0x28a2a228a0316114,0x6030238a282924b,0x24880e9203ffc813,0x9a069409cc105504,0x189025204e46aa16,0x528aaa40003f7125,0x1cc1001ec12501cf,0x3c1b0910413df67a,0xd9e854060d55555,0x588c964040ac1183,0x827b00554148023d,0x70c8c9d516bc407d,0xe2b4010411e78208,0x208dfc1ca8208273,0x4117b820820820e,0xa08337704155b608,0x20820883e7885040,0xacf62cf890046efa,0x30458e0820aec142,0x8a3df038f1554267] := by decide +kernel
theorem a10 : Q 80 [0x92251,0x2900104a144a44c4,0x123498034484512a,0xa0834f5884024237,0xc161823160b0582c,0x14070916122c9e80,0xd5233c2555555450,0x1c14062c228a280d,0x114062a8524a1448,0x810489698a8252d2,0xaa086a8501cf4228,0x952934ff15014084,0x5f808843f8280640,0x1a054260a41f0410,0x44d4107513d04112,0x22406422f90dc85,0xe882e0c048ae089f,0x21fba407a112447,0x5044012872010fc0,0x9021030083d8840f,0x408208041080000f,0x4002813d0a128730,0x86e1210300109,0xf2c0dc061a14e10b,0xe0b05461ec582c21,0x3aa038280e0a0382,0x80e48eaaa29cd520,0x3aaa8b0514544501,0x8a03169140603145] := by decide +kernel
theorem a11 : Q 88 [0x8a7e89803,0x44845121144a2494,0x8008225288246922,0xcf41051080229ba4,0x4c2095e10447f494,0x28920ba095b48b1c,0x57e806dd04112979,0x49ca3e51708a2878,0x4512127408de0224,0x9283a2600d120947,0x68908a25244c201,0x29c209288246d2ca,0x82884000027a038,0x2000591104c009d5,0x511104ff820140a2,0xc44431110c809efe,0x93bc124e726f935c,0x99e0984c70192fc1,0x31102304b704af04,0xa79e80e00c404778,0x208020cf62b70f78,0x79c35e16f8249244,0x49249f44a2492e48,0xf44c01a24228944a,0x4800492112944123,0x69147a0828840022,0x92004a200a2004,0xa20945c628710411,0x1048a20b111490f2,0x446228944a69a260,0xc08c2289489447f,0x4011dc224128a510,0x48d244fe820a2100] := by decide +kernel
theorem a12 : Q 96 [0x63,0x4dbde371b8dd6e34,0x22b944e371a6ed8d,0xd2ffc940d6376376,0x596d865857961800,0xb3e24a3982003d8,0x312501cf3c1b090,0x18803104f41b01b0,0x2a0306aaaaaac464,0xb202cb890adf0230,0xa60985300461770a,0x70070a61104a2094,0x4f62f71044440288,0x88b0588c9002cb80,0x2055f000023011d,0xd8810a45df028296,0x3cb0f0088a04c001,0x7e04803811857f2b,0xb88280c488882392,0x42b7c90516085578,0x2c160b043dab0492,0x442204904088118,0x1576214c025104a2,0x2e7104441300a222,0x2959e0b1188c9118,0x8a2494d344c01811,0x845128944a2afa00,0xaae1121149441234,0x916fa08288401124,0xa29ba0096e112114,0xa15083e82291a4a8,0x5153c223d08a251a,0x4951c5ae820a2100] := by decide +kernel
theorem a13 : Q 104 [0x44a46174017bc,0x224228d44a84a04a,0x4a2a9461f088398,0x45528d2464e820a2,0x100ae0248c2e9259,0x179d249205d70520,0x69489217a008c7c2,0xc2183cc0e1204e46,0xa027a4101e84482f,0xf97dd09ea0094390,0x17bc012040bbe00,0x10b9e088202a8400,0x18d34a8f8d375b8d,0x1eae5138dc6ec6e3,0x7179f245df58dc6e,0x6e46ed8d0427c89,0xc317cb0c4925d725,0x12e7a24a24c2480c,0x944926f728718787,0xffd69a2480e14406,0x8a28949001046928,0x95492e350a24220b,0x8e11448451a4ded2,0x88246d2307410510,0x802492594bfd02a9,0x492852242092c08b,0xfc2c216fcb6e1204,0xe46a2cfa41121120,0x7a816bcb4e84f500,0x4a1c800090210300,0x83dc104081542000] := by decide +kernel
theorem a14 : Q 112 [0x7a0014204c00,0x337a103581a02c1,0x615ac16c6e371a6e,0xc12db1bb2cb6c6e9,0x72469f58dd865857,0x961b1bb6096c6ed2,0x1fc940d637637659,0x6d92595cb0d8d34c,0x78dd8d2f86356371,0xbb1a6ec12db1bb2c,0xb6c32c2bcb0db1a3,0xf6db0ab35b6da43f,0xb64b35b6db0ad206,0x8733fad8cefb487c,0xd7b4a66f59adb179,0xf6d2e596db63486f,0x96d18cbf20dfe466,0x732f995cc9eb191c,0x25f912698d235281,0xa35670331f98dd08,0x1a3540d281bab344,0x881a2822922ef841,0x410410ac41e2071,0x5acc0c69a63d8dd8,0xdc6e34c5e627c31b,0x8dd8d376091a6ed8,0xdd965b619615e586] := by decide +kernel
theorem a15 : Q 120 [0x6d2edb6d0a614bb,0x6db604cba995c7b6,0xd32976d0558dcf32,0xda830dcf10104460,0x30f69082959c020c,0x14e6a122a848a09b,0x7d282280993d8099,0x2034820d208209ad,0xc1069d2a341a41a6,0x9718208208208450,0x3483483a83a83a83,0x4a34904104100820,0x8801495292536f48,0x157f24922699e821,0x9f85a1b5cd9e9027,0x2063a41128044836,0x39afc200940035b8,0x120026de2155d410,0x40a840018d37487f,0x1a3d5ca271b8dd8d,0xc6e33be4a06b1bb1,0xbb24b6c32c2bcb0c,0x69a69a68f3498192,0x69a6dee534969926,0xca6fa69268cdc43e,0xd390ffb2ed21fdb6,0xc68acadb6db6357e,0x59edb6d85691a9d6] := by decide +kernel
theorem a16 : Q 128 [0x805483a79d,0x1c20094002f78109,0x6ea030405591081a,0xa10000248209cfce,0x6e72f041393834c4,0x40209c7c10410410,0x615bc0209cc10d82,0x86c110393b8209c,0xc106020832404e2e,0x877e70f4b3056609,0x2bc1023f080f4038,0x382209e840900001,0x424c4253a04104,0x20b3100024a954a,0x400411aa95493287,0x48208128927d2a55,0x30e6b51aaa51b4aa,0x820a213d00905529,0x2492c8c5e8154a49,0x20497c81a5034a06,0x940d20a0411a3a09,0x27235537f848139,0x1a80ce924a925c68,0x948004a04a349313,0xa255249ed208204a,0x248f46aa55317689,0x1aaa4dee6ef08128,0xd881300be0904834,0x820d34b8c1041a42,0x20820d2082082082,0x1140820820d20a34,0x9041041008208801] := by decide +kernel
theorem a17 : Q 136 [0x148d4e,0x2e20820818a453ec,0xa1e08209e80c9de2,0x1cc530e635873148,0xe446aaaaab04927b,0x21f1e4be0edeeacc,0x101660939c104102,0x2f0847e10001efc0,0x93b88767023a840c,0x1073f00481081804,0x1ec426fa04020104,0xf6e10000274f39bc,0x97c77e020357f455,0x99b1cc7e3b04bfe7,0xb8122d795fc9af20,0x23b00aee02734bb2,0x411d8208e9d095c3,0x8e18f163a280b3aa,0x7af12f88dd542824,0xf4e0f3e281dc5140,0x75f3a39cbc49dc7,0x7e069f0411d10335,0xf98dc0ec1ecbee7b,0x82082169caee4cf0,0xec1d85dc5d81dcdd,0x8d474e7973c79e1c,0xeff1d0777923b00d,0xf1d888007a049dc1,0xdbcece04750e4107,0x27004810818041ec,0x4263a0410402044e,0x1000000eae24ee70,0xf10411d1031e839f,0xa7b820827a0325f8,0x69c398f61cc7b0e6,0x3d5555559e80afc9,0x3d9ecf67a0820827,0x5f04104eae080082,0x820820839081820,0x83ac041041041401] := by decide +kernel
theorem a18 : Q 144 [0x142,0x3a0fc7680823f14d,0xe6d732b8ec13079,0xed280b7e58f28fc0,0x9cd36c904122b83,0xbb0db1d8209e5c71,0xe38748379ea1413a,0x30d31efca3c075c5,0x142af058ea6c19e0,0x87145417a09c01aa,0x7d02e077047f013,0x44419fcd9e64f03,0xb1a981cf7041042d,0xb961ca2e09407eec,0xee06c6b036353d7,0x9e3c201cffe23a7f,0x73f7c0e7c88c4623,0x113f382a94925919,0x1d02a9490287e40d,0x281a410414082912,0xa2409c8d97ba0b24,0xda5b5bb6357edb5b,0xb1f7f6db6da5cb64,0x975876e943eb9f3,0xd64952a950a00e0e,0x1046aa5524ca1d20,0x8204a25074a954c3,0x9ad46aa946d2aa08,0x2362100fe002924a,0xaab2055292409ff9,0x27340d20a069055,0x4189069a409c8d5,0x42003c2aa96d8ddb,0x6971a87ab6d2eda5,0xb679f8d996d9124c,0xf42872271aae5a23,0x3d44e966001f1cf7,0xe04f44439041adc1,0x2442060820f6213,0xdc10410410501238] := by decide +kernel
theorem a19 : Q 152 [0x41a69041041041,0x8a041a697183482,0x82887041a74a8d0,0x4104104146920820,0x820104110020d208,0x348208271f041a74,0xa8d04104104108a0,0x6906907507507506,0x9469208208201041,0x10020820826b7041,0x41c81041041d602,0x82080082083a820,0xa008212a52496469,0x740aa524814ff029,0x1281a5224140823e,0x70813a21fc2409c8,0xd40a749246174902,0x9be408295245f401,0x4922723578f5c2d1,0x8e81f48139027d2,0x41a41041a410410,0x41059740834d2083,0x4d32c7041041521f,0x95f823cf041d4100,0x82086d07e817041a,0x74aad04100d70082,0x66704a5e0a05760c,0x1dfa1dd025c78f05,0x3ebc047a1bc181b8,0x410cbf0181b820a,0x52700c0418086c49,0xaf820a19d0bf10af,0x249244643e7c884f] := by decide +kernel
theorem a20 : Q 160 [0x24a94900,0x10251a9524a2bd20,0x8204a34931a54c44,0x84cb550453a04ab6,0x29ecf41209645005,0x4454a0a10b225621,0x45145018a28a28a2,0x8a03154a28a8975b,0x6dad35eca2db5b8d,0xc6ecb2d8dc6ec2e5,0x85475a280f2b61c2,0xe497294284109211,0xa94290410490a822,0x9d042a842b611406,0x8544b8a00b981441,0x1186024044fc1041,0x4104100a28ae8a2,0xa25c591140108870,0x2069f4810730894,0x47a880250698041e,0xc085c74082080416,0x4200048940a49559,0x249187d02a7e4890,0x552aa41a69027235,0x2a41050052594a95,0x4b1a6def1b8d375b,0x8d08ae5138dc6ec6,0xe371abf250358dd8,0xdd965b619615e586] := by decide +kernel
theorem a21 : Q 168 [0x36db5a9,0x20b6db4ab6cb2c91,0x3b1b02cb248d4900,0x9468491a4a2fd28,0x8128d24c61250121,0x2a812ad0a7b3d881,0x2a58248148449045,0xa4b00828b3493612,0x8080080c16d84f76,0x356109c244aa2dd0,0x1b6dad35eca7ab6d,0x6e371bb0b96c6e37,0x6155595a498f5a28,0xf2870b99140b244,0x5460a2c1565622d,0xe614514078514514,0x5c89489490009241,0x28d44a84a04a3412,0x928813aa2bd1a10a,0x842ad10a9ea96227,0xd40224220a130210,0x4428a2c924f62962] := by decide +kernel
theorem a22 : Q 176 [0x2492,0x879100621411a942,0x90410490a8428215,0x4215b08a034280c5,0x80c8c820c8086e00,0x751227248a08a014,0x55059a492227e4f6,0x260323208301801,0xd4446050980402c5,0x592491180980cc6,0x4804a98902822312,0x31d36a0b3493d922,0x3223012282ce22b3,0x88208b010d8a01d4,0x514582a31e0a8514,0x5140705145109145,0x888a288450594d8a,0xce208228a0a4c500,0xea054450859126e0,0xa28a28a031451451,0x512e2c44504cd233,0x81c1b9a091392411,0x411424182c501d64,0x834bb4bb6b5130a8,0x434d43b4b9138d92,0xe52ed9126a2ff1b0,0x2ca1d68b9644e966] := by decide +kernel
theorem a23 : Q 184 [0x6db23,0xbf6172db6db2cd6d,0xb619615ad91cfa0a,0xec151bfa0a8d7d20,0xab3828aa1305018b,0x2041093d1249b6db,0x2bb6db6d2ec6ecb2,0xc32caad6edb5a6bc,0x6bc6a8035b5b8dd6,0xe16dcadda5c6ecae,0x585f75a89d68a03c,0xa1c2edb63b6caedb,0x6d6ec6e996d9542a,0xab6d8ddb1da5c6a1,0x8adb4bb6971b2ded,0x65b63665b4bad572,0xd110d344e366db6d,0x95db6db4bb1bb5b9,0x6db2415595520a2b,0x15d118b0062c2406,0x8cf162b0062c160b,0x58ac155155160a2,0x80c5140628a280c5] := by decide +kernel
theorem a24 : Q 192 [0x15329b159c52145,0x13054878145160,0x49b916145145018a,0x28a28a2a4b944aa5,0x265041249a252653,0x610483a5ca4980db,0x253c711aae51ad26,0xcce1d011a08d6ca6,0x5268d60205249074,0x95c7159249656a48,0x1290272b54a3c2c2,0xaa9004018a6c0081,0x2800821080820108,0x518e9b82aa008402,0x40252e512a948208,0x254a252650411fe9,0x72a91ab388d5728d,0x693668ee87223411,0xad94ca3581ca0524,0x8ff4b46b2492cad4,0xa2409cad4da0b0aa,0xa4814962968d6492,0x595a944126c2c2a3,0xdd214165362b3882,0x282054591451626e,0xa28a28a2c445145] := by decide +kernel
theorem a25 : Q 200 [0xa0e4d362b38,0x8208a28293145c28,0xa059124e9b828a28,0xa28a03145160b111,0x454878a2824522e6,0x9151c7101b81b08,0xc44374304c46d012,0x5e28820888264820,0x9530e8a280c51622,0x280d1467c91188c4,0x6220a6f10404a8aa,0x84283e3898acc4c1,0x4500ea054978228,0xa28a85164429291f,0x41a145145140628a,0x2a167a2824514505,0x9140151808a144ab,0xa85145145018a28a,0x85048a0914515378,0x82084dc15aa8b708,0x54de20a49c54dc0a,0xaa9360a6d376bfc5,0x36026ea69b15a6d2,0x3e12b13603894a3d,0x3628a9b018aaa6d2,0x2e9b42c453609145] := by decide +kernel
theorem a26 : Q 208 [0x44a44a25,0x531d014c70894692,0x895094094913128e,0x822923e8204ab629,0xecf4120944a44a25,0x6280a9844a349489,0x4a20928824da0812,0xad8a233d04826498,0xc0254e092251d050,0x9827aa4505922314,0x88c04c881496292d,0x1ac924b2b5251049,0xb08122a4fd2db6d6,0x9af1b8d78d5006b6,0xd6e971bb2cb6971b,0xa5c2e585475a89d6,0x8a03ca1c2e926214,0x244a9c120504f428,0x126e24fc29223200,0x24dc4241b040e00,0x3d82120d82082120,0xd888815855b5548b,0xaaaab0992cf60a2b,0x29b645640a8b228a,0x2c4dc14514544514,0x5018a28a2c445145] := by decide +kernel
theorem a27 : Q 216 [0x203,0x249dc4c106004362,0x44c192481082a51c,0x451592293d809920,0x32320830021b1110,0x6490210450592291,0x180992030000c414,0x25082282c91404c0,0x4c9128008409200a,0x12041058a492244a,0x48958a82a61128d2,0x5225208204a35288,0x204a35369b0812ad,0x8a233d0482603263,0xa1b509144a98b2,0x500520093711ee1,0x404c52c92a724069,0x41a41041a9820d2,0x8da4106904104104,0x1089041041041469,0x26304104100820c8,0x148154a4868c2c9,0x24b2b524d85844ab,0xa53c2c91de2a4dd2] := by decide +kernel
theorem a28 : Q 224 [0x44aa512895ca,0xd80d8898d513094,0x48250251a9441025,0x1a2a0812ad8a7aa5,0x4826032320a0436,0x244c021b12260c8a,0x48228a0150aa0b14,0x9ec52c527b013222,0x5528944ae506c06c,0x44c6a8944a04a04a,0x35288204a3454102,0x55b14f54a0904a25,0x528944ae506c06c4,0x4c6a8944a84a2412,0x8d4a208128d15040,0x956c53d528241289,0x252bea944a257283,0x60362263544a3694,0x4a84a04a4a208128,0xd15040956c53d528,0x24128924b6912920,0x246d28950940949,0x4410251a2a0812ad,0x8812a50482512a94,0x4a2572836036311a,0xa2522512a208128d,0x4a208128d1504095,0x6c53d52824128954,0xa44a41040946a251,0x2b941b01b088d512,0x8da5288204a34541,0x855b1429a941209] := by decide +kernel
theorem a29 : Q 232 [0x1b6dad35e35e,0x35401adb5ba5c6ec,0xb2da5c6ec2e58547,0x5a89d68a03ca1c2e,0x802a6812023888,0x20012048484a9a8a,0x88445234239c000,0x5159d18ace205453,0x3c81516456451604,0x859045a382a14514,0x5888a2a37c514544,0x542c445568a28a28,0x442212ee2a62e211,0x85308c2984404b7c,0x10411104c10412a6,0x1d1454bf8a2c4454,0x6fc91188c4622111,0xa8b98a98b884606c,0x2303611012cf0410,0x4441304104a98745,0x14516222a35e488c,0x4623114820ca5dd0,0x97342000221006a6,0xa482040502801a60,0x22542502502514af,0xa3512895ca0d80d8,0x898d5128da528820,0x4a345410255b1411,0xa94120908202a5bd,0x8967427a0002813,0xd8000105040034c0] := by decide +kernel
theorem a30 : Q 240 [0x1,0x65944d7e090e7248,0x209209a711308307,0xb8430c3145f8264c,0xfe2e8ee960b75d17,0x29244cbc92217115,0xd08b8ec5745058b2,0x3f15d16292492122,0xe22ba0ff1d8ae8a0,0xb17a62ba92490810,0x851a94290a8204a3,0x5215508128d14068,0x2295b08a8501c221,0x8531e894a944ac50,0x1530894692912904,0x10251a498d28824d,0xa0812ad8a233d048,0x245159c533c81516,0x458c94e0b8b228a9,0x402c0850957828a8,0xa162285888aad145,0x28a28b0515d1622,0x28a11088118c614e,0x630a61185308808c,0x104111048a208225,0x3c122a5fc0a98702,0xba2188c88c462311] := by decide +kernel
theorem a31 : Q 248 [0x248cc90098c1605,0x52988a0228a8513,0x492488c048320024,0xa0880299f4da82c,0xd249118099138e2a,0x8040a29019132f20,0x17115d0abeec54df,0x8a4317a62ba2e4a4,0xd96909c242602749,0xb88ae853f762ba,0x290c5058bd316259,0x42640b6086924921,0x330b88ae851c762c,0x9bc5745058bd3494,0x2a224204a4935e10,0x4104105226de4011,0xc517427e3b75d441,0x68ce3f642c296480,0x2e6246026e31169,0x6016271e00b98140,0x6e06c44436013a80,0x9a782082120d8208,0x27a0d145145888b6,0xa26392132588c251] := by decide +kernel
theorem a32 : Q 256 [0x127,0xb11104440088a208,0x201558031040280c,0x5140628a03464451,0xa1bc4514ef8292c9,0x24b2581890272b53,0x682c93690b921360,0xb2909d013a0905c4,0x57433e3b153ae290,0xc5058a131725365a,0x42709013a2905c45,0x7432fbb15d148628,0x2c509a8a44921249,0x5c457431fbb164d,0xe2ba282c50989a03,0x140048054e78b44f,0xc3d79c5a278a431,0x416284d91594e780,0x41041808a02c02ba,0xa2c470b68a08a28,0xb85b7022a16d1440,0x64920b47715d97bd,0x5bc5745058ae8a13] := by decide +kernel
theorem a33 : Q 264 [0x1249210,0x428d10a952852150,0x251a2152a42aa094,0x6801a94501a10a28,0xd10a3437568a8ab4,0x501ab5249213d084,0x2a54a1485410854a,0x90aa84215e8b080d,0x452b615238a28a0,0x386596d51fdb2c2a,0x37865517caa27b65,0x1cb0cb6ca0350fa,0x85e501d0ded8686f,0x680ed04001200208,0x4810804214cfa6e,0x507802100900915,0x1018145229244cb,0x8900b6ef14161d7a,0xc38aa0714162cc7c,0x505a4a140025054a,0x448410510250513f,0xea27de238a2e873c,0x769ef4f3a3d34647,0xe2a90210281484c5,0x22364005c457438e,0x3b15d14162f4c575,0x914104114149c02a,0x301160085815408a,0x1b145150b08a2c15,0x1408a05845888161] := by decide +kernel
theorem a34 : Q 272 [0xa6f,0x6dc533c22297c4f4,0x7a0401b3008e00c4,0xf47aa8f608208208,0x27b27bec9ea49242,0x7a1250a42a08128d,0x48554204a34501a0,0x8a56c22a14070824,0x430a95d255649659,0x20a8481391a95192,0xa924a2f50a49213d,0x8428d50a1614214,0x2146a4aaa10251a2,0xc2034114ad845145,0x1c20910c2a2750b,0x79ab954aaca8b0a1,0x27436014614d55,0x59dfaaaaaaaaaa55,0x550fa492427a0352,0x7841250a850a8209,0x224554208256c228,0xa280e131810a4924,0x27a1085250ae50a8,0x2092155082161018,0x450a28b686c08615,0x23a492427a104942,0x90a82092160410b0,0x80c2295a1b145021] := by decide +kernel
theorem a35 : Q 280 [0x2,0xa3de704104619023,0x8208c41041cc1047,0x24a77e203a8fcbbc,0x760352780e8de03a,0xafc9c3cec16bb9df,0x82c1613144926724,0x82ce1c505ca3d762,0xaa1c5058a0b14273,0x36596648cb2c8aeb,0xbeac8d553faa3b56,0x77eaca3d509a4924,0x27a10851a94290a8,0x204a35215508128d,0x16101a08a56c228a,0x280e110c298fdb6d,0x6e97653d5b6b75ba,0x5d85cb601e976155,0x595b098c5b406a1c,0x28a9242c2c2421c8,0xd499592cb29df8c9,0x66924a3f89585c15,0x4eea0a039042a122,0xc8280c58a13200a3,0xcc29249249048a37] := by decide +kernel
theorem a36 : Q 288 [0x24a140046,0x8491210414410515,0xaea2bbd024238a2e,0x88dc76ae756fa243,0x442626622b5c4104,0x455bcc63a22f1d,0xc533c7604c4cc456,0x789041001155f318,0xe889c7714bf0872b,0x1f015638ae0aabf0,0x60aab7060aaaf82c,0x160a27b2015bb249,0xec927b2455382082,0x930410da4c10410d,0x82930608c360821b,0x410410411410410,0x410414daa7c10d82,0x286c10d821b0450d,0x821b14554ba4aac0,0xa4900ffa4b204a40,0x9c8d4a8585c92492,0x40040946a44a5104,0x944b68d4a980908,0x127315040946c509,0x88824129b42b42b5,0x5257004e68504180,0xaa0954504e06aaaa,0x9fd5172b6aaaaa85] := by decide +kernel
theorem a37 : Q 296 [0x1492b9,0x24964b0281290272,0xb54e1c2c2a6d2497,0x2920d89ed13c2109,0xad285215040946a4,0x2c2c204a345543a0,0x8a04a34542a21b56,0x824422e4809b04b4,0x5213a02748a402e2,0x2ba25f1d8ab1f148,0x6282c509a8a08944,0xa670132482e22ba2,0x571d8aa7715d1416,0x284c4d22820100ab,0x171689e24faf38b4,0x4f1486282c5b8bb2,0x2b2b1700820a4e03,0x1140141170028ad,0x5745888a2c470b68,0xa28a2e16d145c08a,0x28ab0f57fc0ac7c5,0x16247583a9bc8613,0x495fe8456ba1159e,0xa08200008abf98c7,0x447e3b8af7843813] := by decide +kernel
theorem a38 : Q 304 [0xa,0x14945c3a0872a728,0x72872832105208e4,0x16ffe3f507e9ec0,0x74bf587e84e4cd63,0x235bb8edd05ba135,0xbbaa02be8a2b5425,0x62a0c40c055554fe,0xa8a2aaaaaaa5555b,0x78a2c5b3c58c8d67,0xf3777416e84c6c99,0x496ce16be92791ac,0xde6ef4b0584c25ab,0xad3d965064470451,0x49196595a3e2ac8d,0x5597ab4075696a82,0xd509acfc2cdd5597,0x8a2b0553984ac041,0x541d503015555451,0x455554aabe8a2ed8,0x6db6d845a258a45a,0x1da593a218a0b413] := by decide +kernel
theorem a39 : Q 312 [0xb128488b0d24d0d9,0x30b88ae8d1c762ba,0x282c5745e9b22802,0xa22830114216442b,0xa85145145018a28a,0x85048a2af1c51562,0x8b1daefdd05ba135,0xdf80afa2b208a12a,0xa8c3e21725551451,0x55550a09541228ab,0x9f592edfc723193a,0xebe96c34184e0cb2,0xe9e26833dd2d8683,0x9c5cfa924924922,0xe5e416262a0c63e7,0xb15062b0c5418a13,0x5965172f82439c92,0x4a20824900b8f092,0xf08307b94b0c3013] := by decide +kernel
theorem a40 : Q 320 [0x446a326,0x2a62a3880dc0d846,0x6c2209d405c78a2,0x82120d9208254c1,0xa28a1b145888b6a3,0x24264b1184a26360,0xbc5ab8193918dbd8,0x3f4b05ba1360bc91,0x5a7c92017115d1b,0x38ec5745058ae8bd,0x3141c9a6c5671041,0x145052628a281645,0xa3a6dd1451451450,0x18a28b051521e28a,0x2b03d2497febe749,0x2492e500104a8f19,0x3123035f0c077696,0x16026bff4a48a20,0x2fde4924917df20,0xb88ae8d5c762c9bc,0x5745058bd3492f9d,0x409492e1e20820b,0xdf082917af2008e2,0x8ba34f1dbaea20b4,0x426111a8c98a98a8,0xe3880dc0d846221b,0xa184405bf8a20822,0x2099208254c3a28b,0x4ef145888a034519,0xf2446231188a2bcf] := by decide +kernel
theorem a41 : Q 328 [0x2c81,0x426041492017115d,0x1d38ec5745058ae8,0xa13623c916cf2484,0xc82e22ba39f1d8ae,0x8a0b15d1426282ca,0x6c56710411450436,0x5441160228a0591,0x6be9b74514514514,0x628a2c145245145,0x61fa4b244b09d24b,0x646e182185cc22c0,0xe5c30ddd21805809,0x8b12ca1302d821a6,0x924909985c457471,0xe3b164de2ba282c5,0x9a4a1511210492e,0x5c20820820a456bc,0x80238a2e8e1c76eb,0xa882d109ec85852c,0x925c80105064c48c,0xdfc30bc5a580580,0x9b09e69204029209,0x17de20b88ae8ddc7,0x62d1bc5745058a13] := by decide +kernel
theorem a42 : Q 336 [0xb9f14,0x4918fe28a28b08a2,0xb3231eb8f3d9c597,0x5905b2eb2138231b,0xd628b63baedd05ba,0x13144918df2456bc,0x82e22ba3c71d8ac6,0x715d15d14262c924,0x99c920b387141728,0xf5d8ac5f1416282c,0x5098aa4082920915,0xae20b88ae8efc762,0xba2ba282c5098b20,0x92482d71c5765ef5,0x6f15d14162ba2bac,0x8a08a0c02a20c045,0x805902ae8a28a28a,0x280c5145828b08a2,0x8ac578c475301939,0x18ebd89f4b05ba13] := by decide +kernel
theorem a43 : Q 344 [0x114836c595e,0xe9ee960b7426282c,0x8a00a88b85085662,0x562145145145150b,0x11141228a3204811,0x8fe06cbb75a68a60,0x4c9c91c6538fbe6,0xef2970170262b228,0xace22802b0bc5159,0x5d7842b32479126c,0x1428a28a28a2a145,0x18a091451629169,0x3436417115d1f38e,0xc5745058ae8a1305,0x94d809ba98ad36ba,0x709372280a9c3a6c,0x51536031593e9b42,0x82537192e28b1483,0x62eb23d7726f05ba,0x13162022fbe40845,0x34900b88ae8f7c76,0x2b21c59df8ae8a13] := by decide +kernel
theorem a44 : Q 352 [0x244a4924a,0x20901334311230cb,0xf03b75d00b013011,0x1008281002c288,0x4f7034483034563,0x3400103524b265b,0xa49649020e056ee1,0x656889b66b848139,0x34c7ee92492667a5,0x1a69069a409c8d48,0x2c96408381582492,0x94198ecbf427a8,0x250e40120420602,0x8281158800031b,0x8dc6e375b8d04ae5,0x138dc6ed8dccb7c1,0x40d6376376596d86,0x58562b5860020020,0x480819040013318e,0xcdd8aec05c09c760,0x20820c0436003241,0x110a0d1022c16284,0xc91140c109911109] := by decide +kernel
theorem a45 : Q 360 [0x5969821,0x924024833fc44c22,0xc1ee10c30c04f6db,0x6db6db61b2373297,0x8d20d101d33dd5b9,0xd561a09a49254881,0x851a933dd215040,0x946aa50aa8409468,0xa0341148da454091,0x4060910c2cef4912,0x9280246929129041,0x251a944123494da,0x6c204ab4931c519c,0xe482412498d2252c,0x92d0d4820b013399,0xa18874335c0ec56c,0xdf043013d96db24a,0x76a46999e8768860,0x16ae0e92432492c9,0x481391a80591b92,0x8d491b14534cd62,0xeb31c7726f741613] := by decide +kernel
theorem a46 : Q 368 [0x80,0x83010d8040324111,0x800820b059249099,0x54b284c1b21a412,0x1230b88ae911c762,0x90c5745058a13d85,0x592000b9845821f8,0xc4521805809802e6,0x501b81b1036013a,0x80cff82082120d82,0x827a0d145145888,0xb6c90992c4612120,0x32c0dca0c349dc05,0xc5d8b23f80b80b93,0x8f80404031050981,0x82282cf648a0264,0x68fc810400c2345e,0x4ee5cdee7e438c38,0xc38130d0f4d0789a,0x2c85e4341b0d8613] := by decide +kernel
theorem a47 : Q 376 [0x2,0x3009a20a1305420,0x2731141245223013,0x24931804c6416441,0x4260a030a4162144,0x9ec8a44629649001,0x2468ba0a13028245,0x592291a8f260d3f,0x151645fc486e82c1,0x61369fa01a1f8284,0xe920900b88a8b22b,0xeec569b8a4314162,0x84c5c92683ec1653,0x9091a4171151644,0xfdd8ad2f1486282c,0x5098010010250820,0x13180b8bb15d80b8,0xb81380c06021b00,0x8064822300900b05,0x82cf649242648d27] := by decide +kernel
theorem a48 : Q 384 [0x6c,0x9651aaf908720804,0x1074359c62177086,0x160268954a44a41,0x40946a2512b941b,0x93188d512944102,0x51a2a0842ad8a14d,0x4a0904e46a400d92,0xca1382409c80c43a,0x1abe17729ce01602,0x69355d2092090252,0x310e8b3385dc740,0x2c04f65946abe421,0xc900006a78746217,0x70860160260353c0,0x410414080168044,0x4088e06803023037,0x210352080b66742,0x7a80250244120409,0x1020a0620400012,0x20b21849dc5dcb2,0xbb243975f9657813] := by decide +kernel
theorem a49 : Q 392 [0x165946,0xc7e439c924024806,0xc388984183dc2186,0x1809e492d96509c1,0xc901886bf89bf81,0xdc21805809a49241,0x4b0188743a0771d,0xb01300020820a0,0x40820111c0d022c3,0x230370210340080,0xc106bbe0263604a5,0xa631d83b15d8ec0,0x5c09c06088820820,0x18208d6f5809819a,0x4b00860911d25c0c,0x52559651aef90e72,0x4804806b78c44f9c,0xee10c4f9c04d12a,0x944a257283612631,0x1aa24132a44a4104,0x946a510409468a8,0x204a36288a941209] := by decide +kernel
theorem a50 : Q 400 [0xae2f0,0x2389c00048834c00,0x105040e1f01a6007,0xb870781e30280dc,0xd436206c0e7515b8,0xe236dc46c388e070,0x6c10413d068a286c,0x51620c5b5bfedf79,0x24bacf612def6f3e,0x376376c923763703,0x72376c32d22c3131,0x3250649ee1a23b0d,0x864d17d129129200,0x13aa46d289509409,0x40946a510409468a,0x8204ab496efc4098,0xdd70492b2ca373f2,0x1ce49201240371c4,0x4c20c1ee10c30c04,0xd65946dfe439c924,0x24036dc44c20c1e,0xe10c30c04d65946d,0x7e40d48739248049,0xda711308307b84,0x30c301359651b3f9,0xe724900900d9711,0x308307b8430c3013] := by decide +kernel
theorem a51 : Q 408 [0x4b235248049,0x25946e7e40d48738,0x89841873383dc21,0x861809a4920e4f49,0x24024900e2f11308,0x307b8830c30138e3,0xf8965398a69021a1,0xb3492484cc2c4c54,0x197fcf62d89c5418,0xac314269c8e938dd,0x44b870828dcf41b7,0xe8363d04e5f08291,0xcaf20096f89a0d06,0x5f73da0d06c361a0,0xc26924a393d24900,0x9201c4e2261060f7,0x86186106a149441,0x539439439410414,0x9200967f1fa83f4f,0x60321fac3f506b2c,0xa391f210e4924800,0x1c1e1062260f7086,0x186026964e3f71ba,0xc924c80c8f189182,0xf78c5072e70c3013] := by decide +kernel
theorem a52 : Q 416 [0x6d8ddb66,0x76db6ccec8d7b6d9,0x78d20d3afd187d20,0xd561a09a2524492b,0x14062112094512a1,0x28128128badd2889,0x8128aebd042146c,0x53d5282412894892,0x5240048d2512a128,0x128128d4898d1741,0x148d2574e8204ab6,0x204c75782413b6db,0x6db63573e83a9dd2,0xf920d185d6288690,0x6c361a09e376376c,0x92d8dd8dc0dc8ddb,0xcb4cb0c4c4c9419,0x27b8486c36192138,0xea7c901348a2cd0f,0x522e5f41ce914805,0x898a833079ec574f,0x8a431586284d1293,0xa5d0011a14250250,0x253a3d041472ba8e,0x8740908c4d141981,0xcf6e7f73ba243442,0x6894922614000c24,0x6928950940940946,0xa510409468a82569,0x310267a090492e6f] := by decide +kernel
theorem a53 : Q 424 [0xb249,0x6492d30c04ec30c3,0xc1ee10c30c04f23,0x52490196356509c8,0x1a90272480c43b9c,0x3a0f708601602691,0x29249425204a4094,0x90410480c43a1d07,0xb8e8058098088000,0x20820a040a881110,0x2220447034082081,0x427034604606e042,0x6e46a4920165947,0x6fe439c9202261da,0xe1060f7086186026,0x8944d28944ae506c,0x6c44c6a8904ca89,0x5094094094528820,0x4a345410255b14f5,0x4a0904acb28ecfc8,0x4392492000763841,0x88983dc21861809a,0x2542502502514afa,0x2512b941b01b1131,0xaa25288204a34541,0x255b1411a941209] := by decide +kernel
theorem a54 : Q 432 [0x44a44a4800,0x91b4a44a41040946,0xa51040946a6d0409,0x56c4095282413b04,0x9628b1dbc1de5e43,0x584d259208209e1,0xef2743108b03b0ef,0xf78fbc5c10c04d05,0xb2c66fe3b77bc9bd,0xd0584d249208209e,0x1e3108b03b0eef75,0xd00b01300020820a,0x4058606c1040a13,0x81a08c0dc0840d49,0x2c0a4902eba4b2ef,0xc2c23c1ddfe1204e,0x46ac92407a83bddd,0xde84f5004a468024,0x8102173c6542000] := by decide +kernel
theorem a55 : Q 440 [0x1a69b9336d34,0x9249319a69ade794,0xd24d24d94d6939a4,0x9ac57587c36a32a4,0x91290010251a8944,0xa41040944b68d4a2,0x242a4132aa8204a3,0x6204c44120917613,0x6da4c6e88dd2482e,0x22ba6ff1d8af3f14,0x86282c5098b1284c,0x8b0d24985c4574de,0xe3b15d14162ba2f4,0xc5d849b6d2237492,0xb88ae9bbc762bcd,0xc591f8a0b1671fb6,0xdadc6eb71aa2db5b,0xa5c6e971ab2da5c6,0xe971a2e58501eb54,0x3ad1407ad50eb45c,0x69a69b69a49249a6,0x9addf94d24d24d94,0xdf4d24d01db0da8c,0xa00b981442413013,0x2d00375e08483612,0x20827a0d80d80574,0x5b45145162325925] := by decide +kernel
theorem a56 : Q 448 [0x19,0x282cb3051605a0d,0x1e141145c2db0515,0x57f0514501e04542,0xda001a31040207e8,0x1ec10410906fa638,0x208155555622adbe,0x98e49efb1184fa63,0x326000244000168,0x2080084aa7c60680,0x103591403a8a010d,0x820b301160816820,0x570a08a1b1451411,0x43628a2c27022a16,0xddb6d6e375b8d516,0xdadd2e374b8d596d,0x2e374b8d172c280f,0x5aa1d68a03d6a875,0xa2e005c3c0a03703,0x69310a60121b01bf,0xf04104241b04104f,0x41a28a1b145925a1,0xb88c251319a69a6d,0xa6c249269a6b7de5,0x34934936537d3493,0x4076c36a32802e4e,0x508cd4a6214c025,0x101bdf04104241b0,0x4104a983451552e2,0x8b1116d44c724975] := by decide +kernel
theorem a57 : Q 456 [0x19140a88,0xa05445659828b040,0x2c820d1ba28a2aad,0xc5145888a2bdbc51,0x4555f8a28a2da28a,0x28a2bd5c00f77028,0x46225310a6012880,0xe2f8208222098208,0x254c3a28af7f1451,0x5ede898e488a3118,0x8a2f4f0064c0a118,0x886c40d804ea0389,0xe08208882608209e,0x87451555e28b1114,0x68e0e488a31144c,0x6000197bb8132600,0x829220e8a050f67,0x1a6007a3ecae82b,0xb057b7ac6c140785,0x8a1314260a2c0820,0x82927b2493d911a8,0xd4d346c25edee825,0x1c1a3524f6751120,0x944229270f841041,0x4149ec802351a9e,0xbe8d84bd5de9e8d0,0x4a383493d1d44482,0x5108a49c2e104104,0x10522a9e40000190,0xc10200008ac3490,0x4083a08c0dc0840d] := by decide +kernel
theorem a58 : Q 464 [0x938dd28420820,0x820847d38410a2be,0x7c514011c8ce8e72,0xf11e2eba230588c2,0x6921614801064c48,0xc1c9c622cb9c02c5,0x4ff642c2b2400832,0x62460e3e28ae2cb9,0xc519c04d20c88c21,0x1d000a2b88f97401,0xa9c904028a800365,0x92bff1459c5df1e4,0x3741613150810520,0x9159e20b88ae9c3c,0x76290c5745058aea,0x492492400644ec48,0xc1c1c62acb9c02c0,0x4c00326009100000,0xf870809ea8208103,0x558e150d30000f5f] := by decide +kernel
theorem a59 : Q 472 [0x58a4492124905c,0x4574effbb15d15d1,0x416284c58a450981,0x4105249248acf90,0x5c4574ede3b164de,0x2ba282c575250a88,0x908249c9e1041041,0x523efe4011c5174,0xece3b75d44168cc5,0xd248541049244801,0x5025dc22c1d7c3e,0xdc57402c04d242a4,0x9244801042e61160,0xeae1f5e290c02c4c,0x5d2080afb7423ebd,0x8e8000140900804,0x4500644000924842,0x920040f77123073f,0x188ae805809b8fc5,0xb058452222e42a1,0x458732e9d3ce6ece,0x2cc9bd975905b213] := by decide +kernel
theorem a60 : Q 480 [0x8bf791,0x41962ec01d7726f7,0x416131608045f7c8,0x28229a4900b88ae,0x9ebc762bffc59378,0xae8a134924820920,0xc43a1d03b8e805,0x8098010242083fdd,0x81294298c760ec5,0x763b0170269355d2,0x5efa49397c240948,0x7ef8c43a1fde176,0xeba0160262c52089,0x409499c04c92482e,0x22ba7971d8afe715,0xd1416284c08f9f79,0xc102f5e0787872bc,0x10412671fbf047eb,0xc89f7897fc5d74f1,0xe3b7e7bf1dd75d09,0x8b240a130281489f,0x792410917115d3c3,0x8ec5745058bd315d] := by decide +kernel
theorem a61 : Q 488 [0x12494284f4061,0x851a94283685410,0x251a9122aa10251a,0x280d045236915024,0x501884430c0df642,0xc2b240083262460d,0x6e31165ce016026b,0x2ca409f21ce49201,0x24900f8711315770,0x7b84314670130000,0x48817c07c09e8109,0x9020480222808,0xb07080000024eef8,0xf104109048f47b04,0x10424065b06c1013,0x4f406aaaaab3d06,0xc90992cf6122a530,0x412bff174f8f02f9,0x37ba0b09a4942900,0x924a04e904105017,0x1884583df880fbae,0x805809810179988f,0xbf10410011eff318,0xe9edc77201f1d813] := by decide +kernel
theorem a62 : Q 496 [0x1107033a3d,0x50942482282e22a,0x2d01fbb1618e2c3f,0xc5218a134894b249,0x25204a404ce6686,0x21d10f703b15c2fc,0x10c04c55001200a0,0x8a40644ffc913ee0,0x5c457500fbb1614e,0x290c5e98ae8121df,0xe78209607938743,0xc10412670499c7eb,0xc90df8987c5d74ff,0xe3b857c27dd21bae,0xc82c35e19e286e2b,0xdc5908b05463af1f,0x8e7f143735160b05,0x46122c31c570bf16,0xb1370b78e8afcf7,0xffbf1c50d8b0af85,0x3c27c50d8a9ef145,0x7454612e0b15d151,0x847c21cfcfaea1b8,0x3fc1dc37ab8c37ad,0xb06f78beae770dea,0x1bd6dd437a86f583,0x3c17c369e70dc15c,0x3704f82386e07e92,0x44a85018840946a2,0x512904102512da35,0x2a621d8409955410,0x251b1069c4412093,0x4d34db4d24924d34,0xd737ca6926926ca6,0xfa692680ed86d465] := by decide +kernel
theorem a63 : Q 504 [0x820a4c1,0x75d410740410d82,0x821b075041c0820,0x821b062ce08315f0,0x410d822821b04360,0x86c5462ae631410d,0xba9c5c1669fa5008,0x28b08b85150a2866,0x4684741fb38b3137,0x669aec82d909cd12,0x514fc5163b89790c,0x16131625044a04a4,0xce426492482e22ba,0x8371d8b147148628,0x2c5759160160b051,0x60b0582c2c515a6e,0xa2bf9c51458a38a,0x28a28a28a282c514,0x51511451627e82f9,0x589bc4bc581b143,0x715ee2c16184bcbe,0x3a7c58286e6a2c14,0x9868b0569bc2d9be,0x2c99ffb0d1590ec5,0xf14362a81c515116,0xd8938a9bf14362da,0x1b15116188fc45d0,0x4e93a5d284208288,0x3a0821029490857c,0xfa161de842046ea0,0x7d02e23c61af07f1,0x190c46134a20824b,0x279c39d08878c422,0xc0ee19f077043013] := by decide +kernel
theorem a64 : Q 512 [0x92a,0x49490010251a4a54,0x927b48208128d54a,0x886a91b4b23d0409,0x46c40991bf048264,0x9a24931bf145c6dd,0x771af2182c262a10,0x20a4122bbc482e22,0xba8771d8a4315d14,0x162bacc80c505160,0x20ac2c6bc50634f8,0x5158ce08a2e16d04,0x50d8a2ab9c514516,0x1141c08a85b50de9,0x1292d924898820a2,0x11978c7a1884588c,0xf89afc61e2ce0860,0x2628920919792417,0x115d4338ec58bb8a,0xe8ae8a131429048c,0x7c920b88aea17c76,0x2c5bc5218ae8aeb2,0xc824141045900a0,0x8b1878bf81458bb8,0x228b16f045160a88,0xa28a282c582a284f] := by decide +kernel
theorem a65 : Q 520 [0x11e,0xf022330360012416,0x43615e1912912920,0x246929129041251,0x48d25368204ab62,0x4c8f3824120820d,0x34820820820a3690,0x4104104104108104,0x1041041041040208,0x220041492c924964,0x9606209361025477,0xd2900025ce042089,0x89b523bf1404c80,0x1188e78848e6081,0xc003abe084836122,0x827a0d80d823aee,0xa6ed64fa6d41e9b8,0x8c964052591abd24,0xb25814d85848a7c4,0x3c2ca43ea39e902a,0x949646af055292c0,0xa06940e058ee1612,0x36f19f0b235471d2] := by decide +kernel
theorem a66 : Q 528 [0x1b6d8d3,0x71af24035b6371a6,0xf0f1bb2cb694dd86,0x58238d44e345cb0d,0x24641920a04c6414,0xa602901881140a81,0x80eb240912894900,0x10251a9129041025,0x14a208128d4da081,0x28d8812a50482769,0xb47df1458ee40e43,0x584c5d84db6931b,0xa2374920b88aea1f,0xc762c7fc5218a0b1,0x426924b234ba492c,0x92c936102748fb85,0x95aa3de948001200,0xa051091416026452,0x339e4db6b76c68b9,0x6db6db6db619615a] := by decide +kernel
theorem a67 : Q 536 [0x3260513510424120,0x30e09a882120d820,0x827a0d1450d8a2c4,0x45b6492eb1184ec8,0x5c9283262c8e110e,0x2762cb9c02c04d24,0x943ca100610251b0,0xa4ebf48208128d54,0xa150409468aa10a1,0x46d22a108a888413,0x98c00c820284a00,0x45603480cd44081,0x208c0e04244a4892,0x57280a2b84482514,0x894a20812896d288,0x204ea2a08428d8a7,0xaa504825124a69a0,0x1f2e112114944104,0x6a8542111e845128,0xd24c6ca082882002,0x3100500089013d4,0x10aa211100191000,0x120008a23d126302,0x31129c2980051044,0x437012c88208c130,0xa0529886088c464] := by decide +kernel
theorem a68 : R 544 2 (p [0x91,0x2a92524004094692,0x8944a410409451a9,0x5317686a91b4b2bd,0x40956c409920f04,0x8245994262d80da4,0x911b30b88aea23c7,0x62c9bc5745058a13]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))) (A (A (A (s a25) (s a26)) (A (s a27) (s a28))) (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33))))))) (A (A (A (A (A (s a34) (s a35)) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41)))) (A (A (A (s a42) (s a43)) (A (s a44) (s a45))) (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))))) (A (A (A (A (s a51) (s a52)) (A (s a53) (s a54))) (A (A (s a55) (s a56)) (A (s a57) (A (s a58) (s a59))))) (A (A (A (s a60) (s a61)) (A (s a62) (s a63))) (A (A (s a64) (s a65)) (A (s a66) (A (s a67) (s a68))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 546 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x6a,0x7602ee205be3ac4,0x441304602ce1d635,0x75c6dc0820888263,0xac9615f108d46aab,0x95875c7586e36e35,0x8886e8609d716ab0,0x1571b375c118e556,0xef0ab073aac971d,0x6ab007c11c11bafb,0x70468a8e08d151a4,0xa95bb414f44a4028,0xe10e504fd6cd53b3,0xc5a251290410d9ba,0xc26ead44d38b44d2,0xe354aa5572b5b31a,0xaa5564b40cf1ca2a,0x346b2786ab8fba1b,0x3758e51ad5686cd5,0x60071c8e5254a251,0x28948008128d44a2,0x493da24951a25128,0x20812884bd1aa187,0x16a144d38b92b5b3,0x8aa612d121144aa,0xd04367aa8e21b380,0x9704824d34d34d74,0xd319acde424e49a6,0x9a11f37875cfad39,0xb1b35c53cdd99a49,0xb2f2e372c6ed8d8c,0xe33e49a3374de192,0xa337863335f26b19,0x9ae481178bb087c1,0x60a4b82a3020e2bb,0x1ff0972564b3d8b,0x582c151848a4b19,0x83de3ac595c958b2,0xb84b1657036292e5,0x6bb8492d46ab55aa,0xc1deab55839d57b3,0x1497066292ed1496,0x292c5258a5314968,0xa8c52592c1be92a5,0x429285122042152a,0x855309ed250a2454,0x1084460d752aa552,0xa195eed134b8c595,0xc25895aa56cd033d,0x56ab08728d621454,0x6ad86d6292ed1496,0x292c422192031e0e,0xc17f05867a2c160a,0xb780af84b84b259,0xec582c233edc2454,0x60b05258cc14f1d6,0x28ee12c5258cd762,0x8ce124b518a3384b,0x55827e12ab55aad5,0x6292e025c5258b08,0xa28a4b4546292c52,0x5823fd04381fc0ee,0x6f033dafd02f92c,0xae4b027badd6047,0x25bac9714f01f80d,0xdd66325a8dd64b75,0x80bdd64b05aec96b,0xb75c6c97bb75809d,0xd75f0c03e0170078,0x1c96fb25dac964b] := by decide +kernel
theorem a1 : Q 8 [0x13832491bf927b1,0xbb9288dbd1251419,0x2367d9a8c925a8c9,0x45464a2a37d8d7e1,0xc592a3258a1c951a,0x2fb27161ef0cfbaf,0x668a8c908f92e145,0x464b023a2a345464,0x8d5c9c19248d3c94,0x468e892896c919f9,0x2a32716a33dc3db2,0x5468bec951a2fb25,0x470924b2512498de,0x2c3ce19775ecd12d,0x93cb25c2896c9633,0x744b6896d1197a23,0xb193a25318f94d12,0x98c5d118794d1118,0xed17d8cd768beca7,0x41745f68a8df67b0,0xef863c96eb29bed1,0x9794d11988ca6fb,0x19829ca63329beca,0x6fb2994c60e2ff17,0xb8bbc5ce2df7d8b5,0xc59e2c7157a8c4fe,0xa37da8d46833d875,0xc30e15f09bbec57e,0xf706bbec56efb7d,0xa4a150a4a1448810,0x854aa154c38b44a5,0xa26151841084462,0xaf52a27678b1656b,0x663554aad0439d54,0x6a514971d61144a9,0x49e58a86cc501788,0x44324153c5d8a7e0,0xb05460a5c58282e0,0xa3e12e12c9628716,0xb0c1518492d462c,0x14963313fc758b2b,0x92b8492e36e2cae4,0xad56ab1496ab13ba,0xad56292e0cc51452,0x5a2a31496292c584,0x52592c4de292c525,0x899d512f895c49e3,0xb12388fd55588dd5,0x6888bc44e21f10ba,0xac41e207743fe1f7,0x558ed572b0f79ed5,0x6ab55aad568aac95,0x5aad561e70ef875d,0x564b55cad572b55c,0xad563b5592e5724f,0x559327751aae56ab,0x95aae3df18f55aae,0x3eeab19aac66ab55,0xaac66ab00faac1ce,0xab8556334546ab0e,0x792c38eab19aac66,0x92a50ed06fd12900,0xdb86bc21ca0d3a1d,0xaa433e7b44a25255,0xa08065c31e18756a,0x2657bb44d2e352b5,0x4aae56ab1d895aa4,0x5fd151a067819a2,0xa346b2786ab8f7c6,0x3c055d019a35aad5,0x6ab19aac02e06639] := by decide +kernel
theorem a2 : Q 16 [0x24,0xa926f935d0ed1308,0x2178439439f1f38e,0x5d0ed523773da4a1,0x4484101a78c9c5ee,0xad54aa5434c71d12,0xbb5d8a7f76876355,0x4891c47e805dd0e5,0x1ac224cf26392fc9,0x6e1144af1ca25b44,0xa7263610f41d05f8,0x1dc723944a251249,0x27d524b8e12d1209,0x45468904a2a34692,0x6349528944c20109,0xc204a3512a924f69,0x410251177a3552a,0x987343b1aaa55410,0x851b1001c0378241,0x200d422047592e08,0x8824223544f600a2,0x2209822253173824,0x4ac6a2cae12e221b,0xa1825151c958d556,0x222092f04198e450,0x292c525c44431144,0xb6218491f1188824,0x12090eeb23f88bb9,0x23b23b91bc8ce45f,0x4c22b92c89e098e,0xa2e881fa05f00111,0xc87e437117721782,0x13c7592e12c47440,0xc7be38f03b07b1b7,0x9ee0820834718f8b,0x7c3b076177176077,0x3763511b86dc35e1,0x6f0a3c74049e48ec,0x2bc76228944a249,0x20faa4971a2482e4,0xf44c25a24128ba8,0xd24c692a49203a25,0x2001248251a48e1d,0x12a924f690410251,0x16ba3552a98bb448,0xd55220f410251b10,0x26013c1209004a88,0xffc22049002512d8,0x442289ec08208894,0xc62e098882408c4a,0x2aec230a62504a23,0xb103882220988824,0x51111416f11147ef,0x1188c46228925468,0x944923ef5b344c25,0x8f4228944a44a249,0x1da1f3a007be1120,0x944b68944927b482,0x81288c3d1aa144c,0x5da2422890ffa081,0x28d8813015e09049,0xa3d78d8f3cd319a3,0xaf7478fcb34c63bf,0x7dc0c0be496cd319,0xa3b734d1d79a3a71,0xcf8e5cd260638f24,0xd1c39a68d9e53493,0x493653451e692687,0xdc34e16709f83fe5] := by decide +kernel
theorem a3 : Q 24 [0x429c0dcb,0x9c9db38c498a9385,0x314a693923c298a8,0xa4e871129e3216dc,0x582c160a8c24529c,0x44582c160a5af848,0xa5a78eb2cb259f65,0x92cbb3c8a5364662,0x94ed14a6294c5298,0xa5329947c52994df,0x6294d12dc29cb664,0xe4bdd9c61ac50d9a,0xe48f0a629ae14e22,0x53c642c78b0582c1,0x4a711151848b0582,0xc165ef1d14a70965,0x949b2c8a53646629,0x4d9e451452986e86,0x294c5298a5315196,0x596e729aed9dc25b,0x8cbc319745470c65,0xe59652c39ae584b7,0x298ca72c3295fed8,0x4aef298cade56786,0x5e5d35957caae6be,0x4d7096edb594ed24,0x926e64f24a28a25b,0x2da25b24c649254f,0x84944944b6498d12,0x6124a8e4a253f24c,0x6892537e446ef252,0xf11949f929bee1b5,0x94ca3f0a24954924,0xff44a40040946923,0xb744aa493da41040,0x9446ae8d5492e344,0x927b50a24220a2e1,0x14482512da3498da,0xa553176891aaa44c,0xe8204a36204c0478,0x24128948925c689b,0xe8021f8448251751,0xa89449237f44a249,0x51a4104094460e8d,0x50aa60a9d121154a,0x85143c221d61144a,0x349283897d040946,0xc409808704826927,0xfd34935e9d488e43,0x7d69203ca3ff2475,0xf4b8e97193deb3f4,0xd28d3ad288cbc9a6,0x38f4aef5a193be36,0xfad0e971923af1d8,0x95e9d6946908bd28,0x831d1d5128944e74,0x4c25a24228904a2e,0xa48925c690010251,0xa48e9d128924f690,0x41025117fa354289,0x8bb448451224f410,0x251b102601fc1209] := by decide +kernel
theorem a4 : Q 32 [0x271249367,0x9389b1f1251a9e28,0x93892ee24926bf84,0x94494494546498cd,0x6f1df84935792892,0x647317989cc2e896,0xcd4e69f2d3c32f77,0xd9a5cd1e896d12da,0x25128926e6894493,0x8ae5121118845128,0x944a44a41040946a,0x85130a68908a2528,0x8204eaa315040956,0xc51d52824122e22a,0x4d9c9a6f164d0f8e,0x22a4d9398b8b289c,0xe862a267f33bb273,0x1713378a66764564,0x565114964564cbe2,0x92d915932bb25332,0x792c8b3973238aeb,0x3cca1d9666eecbac,0x8ccc0e5c76596466,0xc955d92cbb30b233,0x29bed931fa25b646,0x6c94dd729269a6b1,0x5cb4cc6e8949d0d3,0x4d24c1cc525e3883,0x9ae52e5128949941,0xe55a8944a4ca6c2,0x62f568e512dae47,0x2896d1af92afb3cc,0xa1c08d0e51ad9659,0x19a4dd46b1c8e408,0xc6a3d18811fb8849,0xc398b8c1186e45e0,0x47110dd0c12232d8,0x230208222098231,0x80c882311104c31,0x388590231c88e08c,0x72232dfb259f0c96,0x5d929b2331cc11c1,0x188ca4f046896e08,0xd12dae5529a6b15c,0xb4cc3e8949d0d34d,0x24c1cc5c46ab94b9,0x44a2520821cab512,0x8949941030bab592,0x9ae472896d1af929,0x7b3377439118e51a,0xd94c8cd1ac72395c,0xa49a69ac572d3c53,0x4d12932d8398b88f,0x572972a144a41043,0x956a851293282060,0xf56b2535c84572c9,0x81d011a1ca25b653,0x23346b1c8e6db4d6,0x5ff35bb89af1b4c7,0xc97df1e6d2f7da5e,0x735daed319aede6d,0xe6d2ef975ed8d9ae,0xd19973f9b466fb35,0x957f92d9aca5e332,0xe39af92df9ac666b] := by decide +kernel
theorem a5 : Q 40 [0x8924b689a5c68954,0xa2512b941b01b188,0xd5128944c29a2422,0x8904a25b46926348,0x944c21040946a510,0x409468a8204ab628,0xeb5282412496c971,0x9373279251451249,0x31b8c924e2f09289,0x28930926ef251251,0x5192e997f911f289,0x6f9e594e144b70da,0xd12da25b50aa542a,0x14d350a8698e3a26,0x12d839cc46aa14a1,0x44a50a2613878410,0x854a89245410854a,0xca08428d6294e08c,0x228910a25b56c36b,0x150a33457f108851,0x2a9449270744d2e3,0x44a2572836126311,0xaa25128948948208,0x128d8534482512da,0x2412896d1a4c6d12,0x4c410251a2a0842a,0xd8a12d5a0904c9dc,0xdcb9c9db38c498a,0x93988a8a4e48f11c,0x71152727721bfc58,0x2c30546126f72d8b,0x5377c758b21288b,0x5357c05b2c8a536,0x796591416c8cc514,0x5258a56f14b5e2c2,0x292ca6fb14dce896,0xc5258a54744aa512,0x496d124e28944ac5,0x4ee06c620368944a,0x25225208204a3572,0x8908a241289b7d1a,0x498d284a21140946,0x995d361075173e48,0xeb85670482422350,0x88447a1189398c0d,0x846221ba182512d8,0x881044444412896,0xe220900508826588,0x8259104622239888,0xe450296bc5298a4b,0x10c46231144b7114,0x4b611088d51b9844,0x621185392f785308,0x8251c40440820888,0x26220944b600a200,0x4eaa39cb882220c1,0xf111c8a0597b8845,0x298a6d788c462311] := by decide +kernel
theorem a6 : Q 48 [0x6db6b71bb28b6d6,0xe371bb0b96c6e376,0x15558501e50e1773,0x8f2e833c77c9e7f9,0x218cc17c84d12894,0x492e34d3448441d5,0xc228948944a2492d,0xa41040946a510409,0xd4d9e8d50a842211,0x8a251a4baca0812,0x8d714754a0904a25,0x12b944c29a242289,0x4a279744a25124b,0x8d6289088a984512,0x91290410251a9441,0x251a4ba9b410251,0x7fe29535282412b9,0x5ca69ac513cc71c7,0xa2e23d5ca5ca4a14,0x48410e55a928512c,0xa081b1d5ac9a1d01,0x1a1ca25b46b08b25,0x33c79e1c22b946be,0x4efeca65d46b1c8e,0x412090777048a89d,0xbcece098894cebe0,0x98894df6110883ab,0x8a98b884622537dc,0x2984403a3c104111,0x4c10412a61d1452,0x58a2c4452fbc9118,0x8a2a388c4512a944,0xa25134b8d124cd5d,0x628901b188d51289,0x25208204a3528820,0x4a35428908a24228,0x904a2a34693c3337,0xa08128bdf1475a94,0x120944925b44d2e3,0x44938a26971a2512,0xb941b01b188d5128,0x9e4b6898494cb689,0x4a25b4482512da3,0x4931a24950a24228,0x908a241289c5d1a4,0xc6d288204a345410,0x255b1475a9412092,0x4e9e4b8c9f19313e,0x6264f8d1f19d1e26,0x8d0c989f273f24e6,0xe72f2513939289c7,0xc98dc249bfc94494,0x4d7e4a0cccfc88f9,0x4507c979cb6f0963,0xd070961d151a254f] := by decide +kernel
theorem a7 : Q 56 [0x6401541605a0170,0xa28a7af1453d3e82,0x8a7ef16222a848a2,0x9f9c5059c597421f,0xbb6486cbac82d9e9,0xb2ea351a9a68d849,0xf7cfae8d08a24128,0xe0d1a923e7a88908,0xa04a2923df841041,0x414920089f1d1c5,0x17420e3b7486882d,0x19478118005104f4,0x4241efc5f44f44f4,0x4f41b04104f41a28,0xa280c514062db3dd,0x4b6fe325a0c967b1,0x9d2c96c325cd7c96,0x8300014410424120,0x7b04104241be98e0,0x809805145018b111,0x6d90b5f3b25ba4b5,0xd8cc864b0592c264,0xb76414f6e29ebe0b,0x5460b0c5600c582,0xc160b0582aa2c140,0x6a8a280c516d018a,0x2a20314585131967,0xf119ba0ef1d8ce96,0x33058cdd19bb20a2,0xb14f4f058280e0a4,0xc2407835600c582c,0x160a4c34582aa2c1,0x5154d145018a280c,0x514b2f88cdd0738e,0xc674b1982c67d319,0xbba5db6da5c6a0b6,0x976971b25ca5db69,0x71b02dadd68a2ad3,0xdd61f1c2c384f7c9,0xe16192d87084f6d,0xb6d2e3505b6976d2,0xe36531ccb6d04ab3,0x2f4bad172d3d88a2,0x74b3437384170eec,0x664384164b05c213] := by decide +kernel
theorem a8 : Q 64 [0x125541509ea0a035,0x501a468b24160a0,0x30a13028149ec920,0x848a84717115d0b7,0x8ec5a58a0b17a62b,0xa924a1427a214125,0xa42a0824855400d,0x421508a03145018,0xa23a6f88c16157a4,0x388d07e330588e43,0xe2305edb5bb1bb0b,0x96db6db6c30af248,0x3758a756ed3a8860,0xb05a09ed8d7b6354,0x40bac1bdadc6e376,0x596c6e376172dadd,0x6a245417a275a2a0,0x1f2b61c2ee4c3fcb,0xa14fddf2ef243058,0x2f909ecae82a09d6,0x360a81fd0501e160,0xa817520a2c492124,0x9054078b88ae851f,0x762ba290c5058a13,0x905158a80782c160,0xc58ac018b0582c1,0x60b05545545828a0,0x314514062cdde98e,0x33763ef46f19d2c6,0x60b19ba330980190,0x240f9e0008ac349,0x40a1281228b8032,0xe7247022f0ffecd2,0xe02e74e3a00a2011,0x1022381a00482c31,0xedc578030fef2771,0xd8bb74870173a71d] := by decide +kernel
theorem a9 : Q 72 [0x18562bd3,0x3572bb2161d8d545,0xb7288537442aa8d5,0x55551ceaaa9bc557,0x2355a41d563b55a2,0x7d56435582d5613d,0xb6d6e37653d5b6b7,0x1b8dd85cb6371bb0,0xaaac2da0350e145e,0x71e5d0bf8ef946ff,0x2431982f9903edb6,0xdb29e80d1feb6d6e,0xdadc2e5b6da51555,0x95b96145e71e683f,0x1ef1df2897e657e3,0x39f7f345f90547b8,0xa8ef82c1600c58ac,0x18b0501c160b058,0x2aa8e7155160a031,0x40628a280c5943ce,0xc660b8c7aec672bf,0x1982c660b1984d24,0x972a1480a4b0872a,0xd4b95ca852650439,0x56a19a852655610e,0x512c722346fae59e,0x46604691af905b2c,0xb233e5d1c8e7946b,0xc30f28cfe6111a31,0xd17e2384468b784c,0x68af8514fcc23384,0x47088cb7098c6708,0xcd13e3384465b25c,0x6c6689795ff22341,0xff3c82d11e33198c,0xdd44388cb62343fa,0x1dd0de9250a15210,0xa409c8d492592c96,0x591edc560219c621,0xd03b14b0582c74c3,0xa92e50821411b4a5,0xa41041242a10a08,0xa8a17d0ae15b085,0x6c26314f5e853d38,0xa23c446e85dc7623,0x74160b11f4c4713f] := by decide +kernel
theorem a10 : Q 80 [0x82,0xb4d3a4cfaa997564,0x5406b0b05545828a,0xa8a48aaaaaab8c9f,0x8aae46ab4c7aae4e,0xeaba5aac16ab7556,0x13db64c3ec6ec28a,0xd6db6676db646ec8,0xf7492feb148b43b4,0x8cf4430582d04f6c,0x6bdb5aa7a95f5b6b,0x71b8dd85cb6371bb,0xa2b5b5bad448a8a,0x5bd27e89d68a8efc,0xa1c2ee4c6fca2c37,0xe3be52efc90c160b,0xe42732a2b82a5bd6,0x360a967d0501c160,0xa95f520a03162502,0x526701324920a957,0x17115d0db8ec5463,0x8a431416284c04a7,0xcce251e149f88937,0xb4449780200d99e8,0xc40238030a8f608,0x20820827b27b124e,0x91f25e24b7435e3b,0x25a2fc96432584f6,0xd95db6db63763764,0xaad91bb2a9629168,0x76922e915e886ab0,0x5a09eb76dadc6eca,0x7ab6b71badc2db95,0xbb1b8dd955565693,0x7bd68b680d438517,0x9f1f2830cf9ef945,0x3f24319b0f909edb,0x6371bb24b6c6e371,0xa6def6196d8d08d5,0xb4bad1ea85138d17,0x2c3137325164eec9,0x4878cc86eb059213] := by decide +kernel
theorem a11 : Q 88 [0x2,0x45438ae0aa7f82c8,0x280e4828ae0aa778,0x2c82a22c9104cfc9,0x20154de299fc5744,0x5e3b1696282c5745,0x9a351a94ce8d84a,0x97d4ae8d08a24128,0xe0d1a8944a527a81,0xc2548e8908a24228,0x94938f1041001052,0x7b2008a8fd133ba2,0xe889c76ed2d105a2,0x139146e2b1545f05,0x8280e2b0062c160a,0x3848b0582aa2a2a,0xa65c58280c0628a0,0x314514062a2a27c4,0x66e887c7633a58cc,0x16337467d324950f,0xc0d42ea0f251251c,0x192d369a6fc06d34,0x4944901fbeb4fd69,0x80c068ff0180d145,0x40f8bedd10b8edda,0x5bec16fb09c8ac82,0xa7fe0b20a03d0d16,0x25099a2c36926153,0xee2e22ba20f1d8b4,0xb14162ba2f4c515a,0x7bd255a705586160,0xaaa149ca9a2ccaaa,0xae337e2ab91aac76,0xab4f3aae96ab05aa,0xdd5584e14e277d3a,0xe2a73e0b0526271c,0x69bf160a038280e,0xa03868a0382aaaa,0xa2faa9a03bdab05b,0x40628a0314514062,0xca667f18cd061ef3,0xd8ce9633618cd063,0x309c15a6dd549569,0xab1558582c545185,0x555473aaaab8caf8,0xaae46ab4d7aac76a,0xba5aac16ab755613] := by decide +kernel
theorem a12 : Q 96 [0x492492b2f5939,0x2d63e892896c958b,0x924a8e1251251251,0x519263d9924b51be,0xc945f64931b51a6b,0xd20eebd9a25bd9f2,0xc964b2589bd46896,0xd12da4101561e84f,0x509ea46802411140,0x409081904001316,0xf318ecdd8a4380b,0x8138ec82c4a13161,0x55fe2c1621495091,0x60da4985c4593f8a,0xaf71338ec5a58a0b,0x15d14262b228acaa,0xfc54855278a9df16,0xa03586160b10a4c,0x8aef166145173393,0x664625f12bb2ae76,0x696c82d9759098ae,0xac556fc145605f7,0xacd163228ad215c,0xd3aeb0d91ee2b15,0xe4dab5d378a6dd12,0x78ed374b0582d36e,0xa6c26cc0a0aa4714,0x582c58582ab3c5d8,0x51451451558e8524,0x5154be28a2e67165,0xd1238ed98b7b2eb2,0xb65d642720aabf1,0x58b0584a9dc589ef,0x89cf160b0582c155,0x6e2a6dc54d38b051,0x555eaa714554fa9f,0xd4ae28aa9714514f,0x4e29a1f175d11f8e,0xdd74160b75d74272,0x2a2b82a9fe414070,0x5920a14245810524,0x8055478b88ae88dc,0x762d2c5058ae8a13] := by decide +kernel
theorem a13 : Q 104 [0x1573e2,0x13dc0d090c32c0d,0xc861a2e5e4ee02e2,0xec521c05c05c9478,0x1180171eb8710424,0x2dfe057d13d13d10,0x349815567aaaddd,0x55649ec94dffe325,0xb0c962874190c96c,0x325b0c9613000144,0x10904c007a289e88,0x20069300a2c445b4,0x51649ec94def3b25,0x82c96bb1990c960b,0x2582c9613db6d6e3,0x763545b65bbe371b,0xb0b96c6e374b8555,0x6151d6ab4931eb45,0x1e50e17738f2e89,0xdf77cadbf99f38cc,0x17c84f1b8dc6da63,0xc6a34931e376c6ed,0x825b6376596d8658,0x562b586256ce4e24,0xba48edd2182c1648,0x4f6b76db6db6d6ed,0xa5d8d5b6c926dd20,0x2b5afacb14ea597a,0x1da21a74160b413d,0xb69763765abec223,0xfb288fedb65b6d96,0xc925a7a9da91a593,0xa1daa5805a09ec91,0x2b1a91b92d1d67f9,0x69e489492012510,0x48099a0b37188918,0x58f81dba4300b013] := by decide +kernel
theorem a14 : Q 112 [0x924927,0x98446c0f44945464,0x98d471df24951c24,0xa24a24a25b24c7b3,0x51e2c925928924c6,0xf1633e447cf3cb51,0x92f944b64b7da25b,0x44b6a38ef8012196,0x680180f040a1281,0x306430d27711717f,0xf176290e02e02e04,0xc00be70905d78000,0x1ee581b849102542,0x5069c030d2e71170,0x54f17eee90e02e02,0xe04c01441000900b,0x8fcb03701868bef9,0x3b88b8bb74870170,0x17026be70145c3c1,0x9616d832145c2c14,0x55efa848a2af5e0a,0x2e671651629fddb2,0x4365d6416c82d909,0x80001579e04f4002,0x88a800409420804,0x5e3cc602e2ec521c,0x5c05c098000a208,0x82230008129080,0x45dfcc622e2ec521,0xc05c05c09a351a9a,0x68d8bb7468451211,0x46a4975ea2242282,0x2925bf8410410414,0x92008ae9d1c51458,0xa5c76e90d105a213] := by decide +kernel
theorem a15 : Q 120 [0x6f0c,0xd34db4d2590e49b6,0xdecd26f66ca6fa69,0x2680ed86df65397f,0x8d4683519efb6436,0x1b0d4613378669a6,0xda692c7f24db6f66,0xfb7b36f729be9a49,0xa03b61b7d94e4fe3,0x51a0d467bed90d86,0xc35184d263bac6ec,0xb28c6fc834f24920,0x120824800c671887,0x43a077086016027b,0xc0562fe1006b1a2,0xf0010244810418,0x9e94094a1462bcc6,0x3b076290e3b01702,0x669a69b69a4b13c9,0x34d36f76decdf4d2,0x4d94df4d24d01db0,0xdbeca70fc5472e75,0x18efb643973cb9d4,0x613c6e371b8dd6e3,0x512983e89c6e371b,0xb1bb2cb6371badd2,0xa251289c6ec32d32,0xc31270725164b11c,0x95dc2430582c9099,0xa69a6f0e53493493,0x4d36d94961f9269a,0xcd119a49a53b61b4,0x472e0dd61be3835d,0xc65c860b05e0c27b,0x24c2f58d594613e4,0x1a79260fa4100920,0x9025240305c621d0,0xc0f0bb93e700b013] := by decide +kernel
theorem a16 : Q 128 [0x31b,0x8dd6e347b8d44e37,0x1bb1a6ec92d8dc0d,0xc8ddb1a171f91393,0xaf96189697931325,0x1649ed064361b0c9,0x9eb76693ec6caa2,0xdaddadc68b6e56ed,0xb4b8db5a3eb87cb0,0xa9cfca1c8915168b,0xb43d13ad177313e5,0x63773df243e506c,0x361f213c6e371b8d,0x1ee351a4def1b8dd,0xb63654846b637037,0x2376c32d32c312d0,0x727c64a0c93dc34b,0x1b0c909a2524906,0x9fa12254950251a0,0x949400946842a04a,0xb428812a547c68b0,0xd13d88c864b61a2c,0x3442699fe8d4d346,0xc67bb3bd9ce8d0cd,0xff59ae8d4ccf4998,0xea211869fa3d5193,0xe8325d063fa0820a,0x4f640197ecb73a3c,0x4d06831b79ed0643,0x61b0d0613c6e371b,0x8dc6dacafc68f71b,0x8dd8ddb248d371b8,0x1b91bb6196996189,0x6539313250649ee1,0x21b0d864cd7cde19,0xa69b69a4b27c937d,0xbd9b7b26f66ca6fa,0x692680ed86df6539,0xff8d4683519efb64,0x361b0d4613023000,0xa24a192f090c8f80,0x5f4037d9e8827a0d,0x9e836014062da280,0xc5b45167b259ec94,0xe6fe325b0c967b19,0x90c96c325b0c9613] := by decide +kernel
theorem a17 : Q 136 [0xdb6db6db6db,0x4bb1ab2c9ef4836d,0xdb5eb2c522d0ed36,0x3d10d3a0b05a09ec,0x934f2c6ac6a6d3b6,0x7f20d3c924804820,0x8254365c62116076,0x1b0ee90c02c04c92,0x4925b1e4a2d87449,0x44b64dec92716a38,0x494494494546fb1a,0xfc2492c944945471,0x4f4f3a45dd7b3454,0x64f0c970a2a38629,0xe896d12de371b8dd,0xb24b637037237637,0x1ba5c6a2535fd138,0xdd865a6586271250,0x64a0c93dc24361b0,0xc909a4d7758d58d5,0x8d5946b7e41a7922,0x5249201425204a40,0x949041040359c621,0xd0e83dc21805809e,0x34dc6e375b8d44a6,0x67a271b8dc0dc8dd,0x8dc6eb71a894d5f4,0x4e3761969961893a,0x7928b25aae49ee12,0x1b0d86484ede19a2,0x3e19a4f0cd34db4d,0x25a9e49b29a23349,0x34a76c3688e5c1a0,0xda8fe3c19ee32e43,0x61b0f0613c6ec69b,0x9a4f92663ac6e370,0x372376c31ab69734,0xfd129a689c6a77f2,0xc313e3251648dfc9,0x69ba0c86c3619213] := by decide +kernel
theorem a18 : Q 144 [0x22110e871531517,0x3fb9dc231129b9bc,0x2200733814231129,0xc29804a2a30197f0,0x4104441304104a98,0x7451524e28b1115c,0xbe8b95e488a2a388,0xc451727a28b91f27,0x5371fa33b29d0e48,0xe894e48e8a383a1b,0x65dacecb729b19ca,0x6894d12996d131b1,0x5d82ebc759bac1d1,0x97bb8ddc5eeaa3d2,0xae91f423a03ca6eb,0x89dc3ee1770794ca,0x653b5d0ca6fb2996,0xdc0edffdb6371b8d,0xd925b1b8dc6e34db,0xdecb2db0c6ac6e97,0x1a3dc6a271aae586,0x26e64a2c920f92df,0x77486eb059213db1,0xaf6b71badc6a8add,0xb5ba5c6e971ab2da,0x5c6e971a2e5854ff,0xeb543ad14062b7bd,0x43ad17738f2e905c,0x77cc5bf974160be7,0xa669a6f0cdb4d249,0x24c669a6b2be5349,0x3493653573e6926b,0x79dbbf0da8ca5bc4,0xb6e903c76ec4fc16,0xb2dca3f1bb6371a,0x6be1e18dd8dd8dd9,0x65b6196d9246e172,0xc3137326bbe4901c,0x9c79b17d43ea1e4c,0xa3c9249b993c928a,0x2896e86492637192,0x4b29e12512512512,0xd92638495cb92892,0x896c9753efc88f94,0x4b7cb75cb6dcf29c,0x2896ca6dc744b65b,0xc6e371b8dd6e3513,0x8d44e371bb1bb649,0x6d8dd965b619615e,0x58625b7e4cd5c945,0x923b74860b059213] := by decide +kernel
theorem a19 : Q 152 [0x905763acc,0x554fc26116d84a85,0xf062c16369e33bc5,0x4631bc5961a2c160,0xac5f8c271406f3f3,0x455a38b0553f8b6a,0x59c54278a81f1406,0x2bcdd2de93f14062,0xda28a76fc5d748ce,0x3b762deeba0b05ba,0x13249773bafe06a9,0xf2541e892892d9f6,0xb7b39d1797a24a24,0xbc9de3ebcf59fac3,0xc953fbc5de1ef077,0x7fa289d9f175d22f,0x8edd74160b742689,0x44a69a81c25deeee,0xf44a49d6ea224128,0x84524cdf08208208,0x29125f2008b9bd1c,0x51748ae3b7486882,0xd190b924bb7e06e9,0x725125125a6d366b,0xa2d344944901b4fd,0x69fad30180c06034,0x513afe2fb7489e3b,0x7486fb05bee42fb2,0xc85773e41dbf9248,0x5480492448010503,0x91c1d5c22c111c3b,0x5c521805809a3524,0x68aecf763bafd075,0xba352663a4eaf082,0x8208213d08a08a1,0x45018a280e67c9bb,0x2321f90ddd4f8bb1,0xe70582dd09ece9fd,0x554fe82ba5f0aa4,0x14581052412251c4,0x15c7e2e22ba42f1d,0x8a4315d1416284d1,0x24e0d249d1e8128a,0x4a3834925098502,0x5242388208008290,0x472008e28ced1748,0x4e3b01d2d105a213] := by decide +kernel
theorem a20 : Q 160 [0x36c6,0xbdadc6eca2b76d6e,0x371bb2cb6371bb0b,0x96d6da63d68a8eb4,0x554be56c385dce3c,0xba4afddf2ef24305,0x82f9776d8dc6e374,0xb92747ad8dc6e371,0xa6def6596d8d196a,0xeb6974a3dc6a271a,0xae58626e64a2c924,0xf92f8f74860b0592,0x13249249e4b71972,0x4468e2892498cb64,0x92d07e4911928928,0x96c931c308cd69e8,0x92896c98d8cf911f,0x3c9dfcb653e512d9,0x4df6896d12d96df0,0xfb6dadc6eb729e80,0xd6dadc6e375b85cb,0x6371bb4a2aab0a8e,0xb55b0cb3f5a280f2,0x870bb99df2e925c7,0x7cbdff99b78cc17c,0x84d248d4f577a7a4,0x1a69249eee920124,0x93dbd0410494f0e8,0x718845824387b3ba,0x4300b01349281a35,0x12e9f41049a69a68,0xd46b4ef610410411,0xa1001a347a891ea3,0x555555403bbdcdd6,0x8b7591fdd6f5f748,0x6eb05bac2723d5d6,0x6a130577bc16284c,0x509828b020820a48,0x937924894790573f,0x8b88ae91dc762c5b,0xc5745058a1344a25,0x3d3d40c128bbbd12,0x92767a88904a2114,0x933dc20820820a47,0xa3c8022e7747145d,0x2378edd75105a213] := by decide +kernel
theorem a21 : Q 168 [0x36693ec6bdb4,0xb965b6d8d357cf96,0xdadb7636de1a1566,0x557f973932237fbb,0xf3d635b39a6e937c,0x9aed3c5a64369ba0,0xb05b4c27b6c2e5b6,0xdb6db0ad20fef7e3,0xaca09eb148b43b44,0x34e82c16827b5bb6,0x376db6b76d85cb6d,0xa54ab74840de03eb,0x2c522d411d2ed10d,0x3a0b05a09ed8d378,0x78dc69bb6496c6e3,0x7634d68fecb2dadc,0x68f71a89c6e970c8,0x9cacfcb0c4e24a2c,0x981f92bb74860b05,0x9213674824176164,0x2e1606e2814554f,0xe145817e14555781,0x60a88a28b19c5974,0x99e3b6604ec90d97,0x5905b2130008c480,0x9260011820888260,0x144111101f80580b,0x81601e2232231129,0xe2537498e3b803bf,0xfca64329ba5309c8,0x2bfddfde2db09164,0x22a3128e2c6dbc68,0xb8a6c34582a30916,0xad3159a2c157be2,0xb5af8b0578ba97d4,0xae2da2bf9d1c18b6,0x8aac75538b08a85f,0x1453f78a89e3f175,0xd25f8edfbefd7748,0x60b05ba1324985f9,0xefc74528e8926344,0x96d792d0f4494494,0x497dfbedd125125e,0x6ef0f85f5efa7851,0x42ba2787c5d7496e,0x3b7cfbe5dd21ba13] := by decide +kernel
theorem a22 : Q 176 [0x1129,0x124a69a01d4e1120,0x945d48944a24986f,0xa410409461ae8d4a,0x20813a9b3d42a108,0x886784512ca08728,0xd8a3aa5048249c49,0x249c196f9c4945da,0xf8a24e28bb8924b4,0xde12512512512dc3,0x1eb5e498e1257ee4,0xa24a27971dab9f91,0x1f223ed930bf3ffc,0x30b77dc36b44b689,0x6f6371b8dc6ed925,0xb6376596c6e374b8,0xd44e35138dd86585,0x796189c4945930af,0x2476e90c160b2427,0xb6c68b96db6db6db,0x615a10a759425d62,0x9168768869d0582d,0x4f6c6bdb1badc6a,0x8b6d6e976971ab2d,0xb1ba5c68b96155bf,0x94385f4584fa275a,0x2ee71e5d2738ef92,0x1f2e82c17c84c014,0x606c0024825b0c30,0xd211f277117176e9,0xe02e02e04d12895,0x9744c847a242289,0x49124a40048d2474,0xe91290410251a944,0x1234975368204a84,0x3c409907f0482492,0x4951e0c9827928d4,0xd1249283dcc925a5,0xf0928928928c1dc9,0x31c24afbc944925d,0x837ab5d2fe86741b,0xa25b833f2cfef0a2,0x5b82fc15d12da25b] := by decide +kernel
theorem a23 : R 184 7 (p [0x18d34,0xc78dd8dc69bb6496,0xc6e34dbdeb71a11c,0x6a271b8dc6ecb2db,0x1a180f91395ff961,0x89c49887928b24f6,0xe90c160b24268d44,0xa4a1eea204a091a8,0xd4d346c883a34228,0xd49afe1025041041,0x482390046768c3fd,0x1aa3945d76e90d10,0x5a2132492db8c9b9,0x93c928a2892896ed,0x6492838494494494,0x4b71178495ff9289,0x28a8c931abdf911f,0x28ba4f0ca7094df7,0xdad12da25bd8dd8,0xd376596d8d37634d,0x31e97250f758dd86,0x5b6496172c3128b2,0x6e6493fc9c792182,0xc16484f1bb1a6e35,0xe49d5eb1bb1bb0cb,0x6c32da5d2a251289,0xc68b96189b9928b2,0x49ee4c37f921cd9e,0x6ce484f6c6cbc3c6,0xeda5b721ead8dc6e,0xcd3fd965b1b8d803,0xc6a961967e374ba6,0x5a695696686770bb,0xc3bca1ebb85d258,0x2e109ac93ddd2152,0x5b24912b0b864020,0x48510c9891887382,0x7788678a4300b013]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 191 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0xcb,0xc0664e63e62e61e0,0x3199838ccb65fe5e,0xe5de5ce332df2d72,0x59678cc9633258cc,0xb64b318cc9633258,0xccb1c66fb2bf8d8c,0xc963326f267198cc,0x85c6633198eb8ced,0x625f8bae8278edda,0x582c16ebae84edb4,0xd656e6b2afb4c66b,0xb792a729fe6d297b,0x4a3cd7c3b4c66bb4,0x676f368cca1ed318,0xced1993f8cede49d,0xcb6d8e6b1bf19937,0x933f246e6b198cc4,0x9f175d0471d92f92,0xbba430582dd09c30,0xf249fc923c22323f,0x11f6e11196e131ec,0xe1edf3088e111c22,0x32dc263e6119ecc4,0x7db84465b863633e,0x48df9e5f6c663bfc,0x8cc75c66fb11fc5f,0x1dd03f1dbe3d2c16,0xb7c7e9be3bb6da6,0xb22f35913da6335d,0xbc90ff36b43dbcb3,0x5f0ed319aede6de6,0xd35c6ed319aed19b,0x43f368cdf66b1bf1,0x990b9af9e5f6c666,0xb117c5dfdd037ddb,0xbfbaefe430582ddf,0xc268a241e40e3fe8,0x94d129bed12996d1,0x1f775bac7bca6eb2,0x9a25344a65b44c63,0x37592dd64b44963c,0xeeb8d8cc66331df1,0x98cc75c67cb29bee,0x861ff3b7877407d7,0x6ed2de1c16f0fd37,0x8776596594d76db6,0xb94c70a30cb2ca39,0xe6b96db5ca6329cb,0xca6bb6d1c794c64,0xb75c329af966b1bf,0x198cf93594df7436,0x7fc9b3f82c05e5bd,0xd21b3f82de1c16cf,0xe132de25ba6f1b7b,0x98d7e234f896e76b,0xff3b19fc57fe3bcb,0x788cb8c78c3b3f8b,0xfaff96d7fcb6bfe2,0xee5b87716f16715f,0x15714f2d8a389f89,0xbba25e24e23e22eb,0xfee88788387fb3f8,0x7bbacfe1debfee7e,0xbfe1ce1bea30d70c,0xf0c71d85f85b8578,0x53b5b84f84bba11e,0x10feb1dfacf60fe7,0xb88ff5b5bfadadfd,0x6d6e0ee0de0cfeb7,0x417c77eb5d82baef,0xd63b6b7ddfaeabc1,0x3c11c0fc0ddaddd0,0x2f02701f0176b774,0x3c01daddd6b773f] := by decide +kernel
theorem a1 : Q 8 [0x698ef6d8e698cd,0x46736f669b69a4a2,0xf926db1be5b639a6,0x375c6df6d8e698c9,0x8d96db1cd319b1b8,0xdcac6e6c6c9519b1,0xb25466c6e535d669,0x2692ed86d75ca31f,0x8faddf5bbeb3dc47,0x90c160bf584d15d1,0x3ef688e87e86e85e,0x84e83ea3417e5a07,0xc6d01cffe36a33f7,0x8df2e366ef1b51c6,0xcb3ca3fb7cb1ef1c,0xf187f1a0d060fe7b,0x4190d86c34184cd3,0x19a6334d34db4d24,0xfbc934d8d9a6375b,0xecd31925b34c669b,0x1bb6376b84d24d94,0xd759a49a4bb61b5d,0x728bfe3eb77d6efa,0xc7711e430582fd61,0x396596535cb6dae5,0x318ccf9e19659796,0x6b8dcb6dae58df2c,0xf7f672c32b43c6e3,0x633687865198cf93,0x58cdf633edc25b97,0x8633358b7e2efee8,0x2f8eddfc86efee82,0xc16efe1334d34f5f,0x8679e698cd36d961,0x3c724d34c6698cd3,0x63729a49a49aeb7d,0x9a6326365b6c734c,0x6d0f1b8dbacd24d2,0x5db0daebb459f1f5,0xbbeb3bff5aee23e3,0x3c160bf584cedfd3,0xaf3a739f0192ce5c,0x965b38f387259bfb,0xadd66ee4b7592d8d,0xdd64b2dbacc66ded,0x8e4b758cdd6eb8da,0x8c96eb198cc96fb1,0x99b38cc664b2592c,0x79c976b15f9d82c1,0x60aebb74860b0582,0xc160b099a69a6334,0xd7cd34d5cd3dd668,0xe49a6c6cd319a6c6,0xe534934935a1f966,0x98c92d9a6368735d,0x71b5192a334b1c9f,0xf66d0eeb758abe3e,0xb91faccffd63b748,0x60b05fac26492493,0xc92899ba24a25b24,0xc6492a3849449454,0x64a25b24c6a36c78,0x492592a324c6e319,0x8cc47dbe512df3cb,0x25c24b1e725bec53,0xee6d6eeb5beedf1c,0x860b05b5b84daddd] := by decide +kernel
theorem a2 : Q 16 [0xd5df34dbdf0cd6af,0xe6929be9ae49a92e,0x69a88e6f0cd31aeb,0xb63ca6926926ca69,0xd79a49b2daed5cf2,0x4b6b8ea324b6698c,0xc9cd7c9ac83e51b7,0xb9ba8b0d70cf5bf5,0xb774860b05ba1335,0x6bcd31ad3acf9a63,0x5977d9a6be496cd3,0x19a69b7be1abb9a4,0xc0c934d350fe5349,0x34936534e9cd24d3,0x1f2b724f22f20795,0x63d61c6bf1751618,0xe3b74860b05ba13b,0x6d35abfabbda63b5,0xf299fcda8ff6a1b9,0xaed35daed31f36f3,0x69aed35dad5bd59c,0xe7cd5f9b4c5cc3cd,0x7c9239af92daafaa,0xbaa7aa3f25b35a9f,0x8ff9ac69f175d0bf,0x1dba4375d0582dd0,0x99a6334c66a9b9a6,0x345f6698c93196db,0x1cd319a69a6da63b,0x5c24a639269a6a17,0xda6c26926cb280cd,0x3c934076c36a3696,0xd4bcb73b2dba16e3,0xb76960b0596c2649,0x2493cc28a8df6892,0x49284fc92532512d,0x926344919c24b75a,0x25b263689233e512,0xdf2a4e23e4a70a25,0xb86d6bff3b5ff058,0x57aedd21bc382d7f,0xc16bfe1324c6498d,0x47d45e066bea1ea0,0xe9fe9ee498d14ef7,0xda7392632494df4d,0x781a679298e8a8df,0x68bec947745f41f4,0x4fbd125124f9cf1c,0xe5cd1ccdc93072a7,0x29f23f21f4514bf4,0xb719fc5d7429c76e,0x90c160b7426698cd,0x319a95e698ed31a5,0x3a4f9a6345f6698c,0xd34d49736d349249,0x3198cd3505e53493,0x4936534dfcd24d2d,0xfb61b5194b691e5b,0xc4b6e84f8edd2182,0xc165b77734d34d37,0x866a43a3f9a4a3b9,0x269b1b8dca692692,0x6ca6bacd24d96d66,0xc6c92d9b1b24b669,0x8cb5ca5f66d0eeb9,0x465f1f5a2fd63bf5,0xa37ba430582fd613] := by decide +kernel
theorem a3 : R 24 1 (p [0x1a63319ab,0xbe6da69249269a6a,0x33ca69269269bc33,0x57de5b59ac6e496c,0x95ef24b6698e534e,0xdcd24d32fb61b519,0x4b7896d165b5e70d,0xf1dba430582cb613]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 25 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x6399717e2dc57,0x8a713e25d0788f10,0xe1fc3bb570de83da,0x3a0f68e19c2f8570,0x9e11da383f06e0bc,0x1381f02e03f175d0,0xe3b74860b05ba13]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12367917020337111040 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_129088__k13

open PEqualNP.Outside.V_meta_129088__k13 in
theorem PEqualNP.Outside.V_meta_129088__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12367917020337111040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12367917020337111040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
