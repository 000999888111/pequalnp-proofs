import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127271__k14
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
def target : Nat := 13835908215071769911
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
    have cert : Matrix.binateCliqueM (rootState 9 u).words 62 (rootState 9 u).bin = true := by
      change Matrix.binateCliqueM roots 62 9 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [6, 22, 23]) run (by decide +kernel)
    have two : successiveDrops target 0 [6, 22, 23] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0x13) (L 0x9b) (L 0x483) (L 0x111) (L 0x189) (L 0x34c3208) (L 0x175b410) (L 0x3659544)) (N (L 0x33) (L 0x1a3) (L 0x238a690) (L 0x1a7) (L 0x3cfa688) (L 0x3f) (L 0x1c79208) Z) (N (L 0x4b) (L 0xa7) (L 0x1e3) (L 0x49) (L 0x393) (L 0x353) (L 0x2688904) Z) (N (L 0x403) (L 0xf3) (L 0x141) (L 0x1f78c10) (L 0x328a384) (L 0x1504308) (L 0x37fd758) Z) (N (L 0x10b) (L 0x161) (L 0xc1) (L 0x45) (L 0x185) (L 0x32c3410) (L 0x609204) Z) (N (L 0x243) (L 0x503) (L 0x175ac80) (L 0x3659400) (L 0x175ac90) (L 0x1f3) (L 0xe58610) Z) (N (L 0x1759200) (L 0x147) (L 0x2c1) (L 0x2688304) (L 0x22b) (L 0xc21840) (L 0x17fb2c0) Z) (N (L 0x5b) (L 0x175b2c0) (L 0x1208610) (L 0xe9) (L 0x175b400) (L 0x1758300) (L 0x2baac80) Z)) (N (N (L 0x23) (L 0x921840) (L 0x610c20) (L 0x121) (L 0x227) (L 0x34c3288) (L 0x175b440) (L 0x36fb880)) (N (L 0x1b) (L 0x1208304) (L 0x238b2c0) (L 0x1f79820) (L 0x4d) (L 0x59) (L 0x1cf9758) Z) (N (L 0xc3) (L 0x1c1) (L 0x23869a0) (L 0x8f) (L 0x1410c28) (L 0x3c3) (L 0x2690c20) Z) (N (L 0x1758600) (L 0x18b) (L 0x1f78c00) (L 0xb7) (L 0x32c3490) (L 0x1759820) (L 0x37fdf78610c20) Z) (N (L 0x223) (L 0x1241410) (L 0x423) (L 0x8d) (L 0x1e7) (L 0x34c38a0) (L 0x904608) Z) (N (L 0x213) (L 0x175b480) (L 0xc11440) (L 0x29) (L 0x175b8a0) (L 0x221) (L 0xff9758) Z) (N (L 0x6b) (L 0x1759208) (L 0x71) (L 0x26934c0) (L 0x3069a0) (L 0xc21944) (L 0x17fb490) Z) (N (L 0xe3) (L 0x31) (L 0x36faca0) (L 0x241) (L 0x1c78608) (L 0x1758c08) (L 0x2bab880) Z)) (N (N (L 0xb) (L 0x1759400) (L 0x61) (L 0x137) (L 0x308c10) (L 0x3658300) (L 0x175b880) (L 0x3cfb600)) (N (L 0x53) (L 0x12b) (L 0xe7) (L 0x1ab) (L 0x149) (L 0x65) (L 0x1f58600) Z) (N (L 0x113) (L 0x1759440) (L 0x268a384) (L 0x145) (L 0x1758308) (L 0x659240) (L 0x2baa680) Z) (N (L 0x3b) (L 0xb1) (L 0xc5) (L 0x16b) (L 0x3492ca0) (L 0x175b200) (L 0x37fdf79241820) Z) (N (L 0x308610) (L 0x127) (L 0x381) (L 0x1b3) (L 0x261) (L 0x36f8c20) (L 0x905208) Z) (N (L 0x1758608) (L 0x2efb658) (L 0x175b490) (L 0xfb) (L 0x1f79840) (L 0x2e3) (L 0x1208604) Z) (N (L 0xd3) (L 0x2a3) (L 0x1758680) (L 0x2ffb658) (L 0x620904) (L 0x1220904) (L 0x1808304) Z) (N (L 0xc20904) (L 0x343) (L 0x175b288) (L 0x1758c20) (L 0x1f78c08) (L 0x1758e28) (L 0x2ef8c00) Z)) (N (N (L 0x43) (L 0x3cfb658) (L 0x151) (L 0x19b) (L 0x309840) (L 0x3658904) (L 0x17fb480) Z) (N (L 0x93) (L 0x611440) (L 0x1f78600) (L 0x30a690) (L 0x1410c08) (L 0x6f) (L 0x1f58c00) Z) (N (L 0x8b) (L 0xe1) (L 0x2986388) (L 0x1759280) (L 0x1758c80) (L 0xb28608) (L 0x2bab280) Z) (N (L 0x47) (L 0x2c3) (L 0x13b) (L 0x24b) (L 0x3df9758) (L 0x17fa680) (L 0x9f) Z) (N (L 0x608304) (L 0x1759410) (L 0x3658304) (L 0x21b) (L 0xb28600) (L 0x36f9820) (L 0x920610) Z) (N (L 0xb3) (L 0x11b) (L 0x3afb658) (L 0x197) (L 0x36fac80) (L 0x363) (L 0x1544308) Z) (N (L 0x153) (L 0x603) (L 0x1cfb658) (L 0x3492688) (L 0x920c90) (L 0x1344920) (L 0x1bf9758) Z) (N (L 0xcb) (L 0x2f) (L 0xa9) (L 0x175aca0) (L 0x1f79a28) (L 0x1759490) (L 0x3288304) Z)) (N (N (L 0x7) (L 0x57) (L 0x413) (L 0x287) (L 0x1f78610) (L 0x38c3490) (L 0x17fb4c0) Z) (N (L 0x63) (L 0x207) (L 0x1d3) (L 0x30b2c0) (L 0x1820c10) (L 0xaf) (L 0x1f78920) Z) (N (L 0x17) (L 0x97) (L 0x173) (L 0x29a2c90) (L 0x1759480) (L 0xb28c00) (L 0x3208304) Z) (N (L 0x87) (L 0x175b280) (L 0xdb) (L 0x1841208) (L 0x19) (L 0x1f79800) (L 0x205) Z) (N (L 0x309240) (L 0x383) (L 0x3658608) (L 0x301) (L 0xb29200) (L 0x38a2984) (L 0x921240) Z) (N (L 0x163) (L 0x51) (L 0x91) (L 0x1c7) (L 0x15) (L 0x3a3) (L 0x1759880) Z) (N (L 0xf) (L 0x263) (L 0xd7) (L 0x3658610) (L 0x9218c0) (L 0x1412ca0) (L 0x1c78c20) Z) (N (L 0x20b) (L 0x77) (L 0x181) (L 0x1f79440) (L 0x1ffa680) (L 0x17594c0) (L 0x3490c20) Z)) (N (N (L 0x83) (L 0x67) (L 0x1c78e28) (L 0xd15544) (L 0x1f79240) (L 0x3cf8608) (L 0x1820d14) Z) (N (L 0x2b) (L 0xd1) (L 0x341) (L 0x1afb658) (L 0x26fb658) (L 0xf1) (L 0x1ffac80) Z) (N (L 0x143) (L 0x14b) (L 0x443) (L 0x28b) (L 0x1f78608) (L 0xb29208) (L 0x32c1820) Z) (N (L 0x283) (L 0x1758c00) (L 0x175b4c0) (L 0x273) (L 0x85) (L 0x1f79c58) (L 0x2d3) Z) (N (L 0x73) (L 0x1441208) (L 0x1241820) (L 0xc08304) (L 0xd15440) (L 0x38fb658) (L 0xb28c20) Z) (N (L 0x1758610) (L 0x323) (L 0x131) (L 0x247) (L 0x10f) (L 0x3869a0) (L 0x17fa690) Z) (N (L 0x133) (L 0x293) (L 0x1841410) (L 0x3659240) (L 0xc20984) (L 0x1441808) (L 0x1c79820) Z) (N (L 0x1f78c20) (L 0x117) (L 0x2a1) (L 0x5f) (L 0x2c934c0) (L 0x1759840) (L 0x3658c10) Z)) (N (N (L 0x103) (L 0x7b) (L 0x253) (L 0x1945514) (L 0x2384920) (L 0x3cf9208) (L 0x1c58608) Z) (N (L 0xa3) (L 0x1c3) (L 0x313) (L 0x3659200) (L 0x2cfb658) (L 0x105) (L 0x2304920) Z) (N (L 0x183) (L 0xc7) (L 0x25) (L 0x609344) (L 0x1f79208) (L 0xb29800) (L 0x3659440) Z) (N (L 0x904308) (L 0x175a688) (L 0xa5) (L 0x30b) (L 0x89) (L 0x2693440) (L 0x333) Z) (N (L 0x303) (L 0x187) (L 0x1441820) (L 0x29a38c0) (L 0x1759800) (L 0xd) (L 0xb29820) Z) (N (L 0x1759240) (L 0x715544) (L 0x233) (L 0x906388) (L 0x157) (L 0x714920) (L 0x17fac80) Z) (N (L 0x920c10) (L 0x1f) (L 0x191) (L 0x3bfb658) (L 0x1410628) (L 0x1441a28) (L 0x1cfa600) Z) (N (L 0xab) (L 0x1758c10) (L 0x307) (L 0x69) (L 0x32fb658) (L 0x1759a28) (L 0x3659410) Z)) (N (N (L 0x203) (L 0x1a1) (L 0x3658600) (L 0x4f) (L 0x3658c00) (L 0x3dfdf78) (L 0x1c78e08) Z) (N (L 0x123) (L 0x1410c20) (L 0x1820904) (L 0x3cf9758) (L 0x167) (L 0x109) (L 0x2608304) Z) (N (L 0x27) (L 0x1410608) (L 0x1f78e28) (L 0x1208714) (L 0x1ffaca0) (L 0x1258610) (L 0x36faea8) Z) (N (L 0x304920) (L 0xa1) (L 0xbb) (L 0x1458608) (L 0xc9) (L 0x2ca0904) (L 0x604920) Z) (N (L 0x107) (L 0xc10608) (L 0x609240) (L 0x2ca2984) (L 0x175a600) (L 0xcf) (L 0xd14308) Z) (N (L 0x37) (L 0x1345514) (L 0x1cb) (L 0x1410e28) (L 0x15b) (L 0x986388) (L 0x17fac90) Z) (N (L 0x175a680) (L 0x175a690) (L 0xefb658) (L 0x99) (L 0x175a380) (L 0x1504920) (L 0x1cfb200) Z) (N (L 0x193) (L 0xeb) (L 0x37fdf78) (L 0x129) (L 0x3492608) (L 0x175a388) (L 0x3659514) Z)))⟩
def E : T8 := (N (N (N (L 0xffccffccffccffcc) (L 0xeaeaeaeaaaaaaaaa) (L 0xfff0fff0ff00ff00) (L 0xccc0ccc0ccc0ccc0) (L 0xff333333ff333333) (L 0xcccc0c0ccccc0c0c) (L 0xfff0fff0f0f0f0f0) Z) (N (L 0xffff000000000000) (L 0xf000000000000000) (L 0x3300330033003300) (L 0xf0f0f0f0f000f000) (L 0x3fffff003fffff) (L 0xcfcfdfdf0f0f5f5f) (L 0xffffc0c0ffff0000) Z) (N (L 0xcc00cc00cc00cc00) (L 0xf000f000f000f0) (L 0xcfcf0000cfcf0000) (L 0xff330000ff330000) (L 0xc0c0c0ccccccccc) (L 0xf000f0c0f000f0c0) Z Z) (N (L 0xf0f0000000000000) (L 0xffffccccffffcccc) (L 0xff0fffffff0fffff) (L 0xffff0000ff000000) (L 0xf3fffff0f3fffff) (L 0xf0f0c0c0c0c0c0c0) Z Z) (N (L 0xfff0ff00fff0ff00) (L 0xccccffff0000ffff) (L 0x30303030f0f0f0f0) (L 0xc000c000c000c0) (L 0x333333333333ffff) (L 0xfafafafababababa) Z Z) (N (L 0x3f3fffff3f3fffff) (L 0xff00ff0055555555) (L 0xeaeaaaaaaaaaaaaa) (L 0xfff00000fff0000) (L 0x3737ffff3737ffff) (L 0xfcfcfcfccccccccc) Z Z) (N (L 0xffccffcc00000000) (L 0xeeeeeeeeeeeeeeee) (L 0xffccff00ff00ff00) (L 0xccff0000ccff0000) (L 0x8a8aaaaa8a8aaaaa) (L 0xffc00000ffc00000) Z Z) (N (L 0xfcfcccccfcfccccc) (L 0xf00ff000f00ff00) (L 0xf0f5f5f0f0f5f5f) (L 0xf0f0c0c0f0f00000) (L 0xc0c0ccccc0c0cccc) (L 0xffccffcc3f0c3f0c) Z Z)) (N (N (L 0xf0f00000f0f00000) (L 0xeeeeaaaaaaaaaaaa) (L 0xffff0f0f0f0f0f0f) (L 0xcccccc00cccccc00) (L 0xcccccccccccc) (L 0xccccc000ccccc000) (L 0xfffcff00fffcff00) Z) (N (L 0x3333ffff3333ffff) (L 0xf0f0f0f030303030) (L 0x3300ff003300ff00) (L 0xf0f0f0f0f0f00000) (L 0xcccccc00cccccc) (L 0xcfcff0f00f0ff0f0) (L 0xffffcc00ffffcc00) Z) (N (L 0xff00ff00ff00ff) (L 0xff000000ff0000) (L 0xcfcfffffcfcfffff) (L 0xff33ffffff33ffff) (L 0xccc0ccc0ccc0ccc) (L 0xf030f0f0f030f0f0) Z Z) (N (L 0xffffffff3333ffff) (L 0xaa00aa00aa00aa00) (L 0xffccccccffcccccc) (L 0xffff333333333333) (L 0x1111ffff1111ffff) (L 0xf0f0f000f0f00000) Z Z) (N (L 0xffffaaaaffffaaaa) (L 0xcfcf00000f0f0000) (L 0x3333000033330000) (L 0xcc000000cc0000) (L 0x333333333f3f3f3f) (L 0xfafafafababafafa) Z Z) (N (L 0xc0c0000000000000) (L 0xfff00000fff00000) (L 0xf000f000f0f0f0f0) (L 0xc0000000c0000000) (L 0x3f3f0000ffff0000) (L 0xff0000003f000000) Z Z) (N (L 0xfff0fff0fff0fff0) (L 0xff33ff3333333333) (L 0xffccffccff0cffcc) (L 0xcf0fcf0fcf0fcf0f) (L 0x8f8fffff8f8fffff) (L 0xffc0ffc000000000) Z Z) (N (L 0xff0fffff0f0fffff) (L 0xf0f0f0fffffffff) (L 0x3333777733337777) (L 0xf300ff00f300ff00) (L 0xc8c80000c8c80000) (L 0xffccffccff00ffcc) Z Z)) (N (N (L 0xf0fffff0f0fffff) (L 0xff00ffffff00ffff) (L 0xffff3f3f3f3f3f3f) (L 0xcccccccccc00cc00) (L 0xffff3333ffff) (L 0xcccfffff000fffff) (L 0xffff0000cccc0000) Z) (N (L 0x3f3f3f3f3f3f3f3f) (L 0xf0f0f0f03030f0f0) (L 0x3f003f003f003f00) (L 0xf3f3000033330000) (L 0xf000f0f0f0f0f0) (L 0xcfcfffff0303ffff) (L 0xffffcccccccccccc) Z) (N (L 0xffffffff) (L 0x33333333ffffffff) (L 0xeeeeeeeeaaaaaaaa) (L 0xff3fff3fff3fff3f) (L 0xf0f0f0f3f3f3f3f) (L 0xf0c00000f0c00000) Z Z) (N (L 0xffffffff3f3f3f3f) (L 0xcccccccc0000cccc) (L 0xffffffffcccccccc) (L 0xffffccccffff0000) (L 0x1f1f1f1f1f1f1f1f) (L 0xf0f0f0f0c0c0c0c0) Z Z) (N (L 0x5555555555555555) (L 0xcfcfcfcf0f0f0f0f) (L 0x33330000ffff0000) (L 0xf0000000f00000) (L 0x33333fff33333fff) (L 0xfccc0000fccc0000) Z Z) (N (L 0x33ffff0033ffff) (L 0xfffffffff0f0f0f0) (L 0xf000fffff000ffff) (L 0xc0c0f0c0c0c0f0c0) (L 0x3f3f3f3f3f3fffff) (L 0xff0c0000ff0c0000) Z Z) (N (L 0xffff00000f0f0000) (L 0xffffffff33333333) (L 0xfff0ff00ff00ff00) (L 0xcfcc0000cfcc0000) (L 0xa2a2aaaaa2a2aaaa) (L 0xffc8ffc8ffc8ffc8) Z Z) (N (L 0xffaaffaaffaaffaa) (L 0xcf00ff000f00ff00) (L 0x33ff33ff33ff33ff) (L 0xf333f333f333f333) (L 0xcc00cc000c00cc00) (L 0xffccffccff0cff0c) Z Z)) (N (N (L 0xcccccccc00000000) (L 0xff0fff0fff0fff0f) (L 0xffffc0c0ffffc0c0) (L 0xcf00ff00cf00ff00) (L 0xf00ff000f00ff) (L 0xcdcdffff0505ffff) (L 0xffff3f3f00000000) Z) (N (L 0xffff0000ffff) (L 0xff00ff003300ff00) (L 0xc0c0f0f0c0c0f0f0) (L 0xf3f3f3f333333333) (L 0xff0000ffff0000) (L 0xcfcfffff0f0f3f3f) (L 0xffffff00ffff0000) Z) (N (L 0xfffff0f0fffff0f0) (L 0xc000c000c000c000) (L 0xf000f0f0f000f0f0) (L 0xffaa0000ffaa0000) (L 0xf0f0fff0f0fffff) (L 0xf0c0c0c0f0c0c0c0) Z Z) (N (L 0xcfcfffff0f0fffff) (L 0xcccccccc0c0c0c0c) (L 0xffffff00ffffff) (L 0xfffff000fffff000) (L 0x30300000f0f00000) (L 0xf0f30033f0f30033) Z Z) (N (L 0xf0c0f0c0f0c0f0c0) (L 0xffccffcc0f0cffcc) (L 0x3333333377777777) (L 0xf0f0f000f0f0f0) (L 0x3333ffff3f3fffff) (L 0xfcf00000fcf00000) Z Z) (N (L 0xf3f0f3f0f3f0f3f) (L 0xffffffffffff0000) (L 0xf0c0f0c000000000) (L 0xc0c0ffff0000ffff) (L 0x3f3f3f3fffffffff) (L 0xff0cffcc00000000) Z Z) (N (L 0xffffff00ffffff00) (L 0xffffffff3f3fffff) (L 0xffffffff0033ffff) (L 0xcfcf0f0f0f0f0f0f) (L 0xaaaa2a2aaaaa2a2a) (L 0xffcc00000f0c0000) Z Z) (N (L 0xaaaaaaaa00000000) (L 0xf0f0ffff0000ffff) (L 0x3737373737373737) (L 0xf3f33333f3f33333) (L 0xcc0ccccc0c0ccccc) (L 0xffccffccffc0ffc0) Z Z)) (N (N (L 0xff00ff0000000000) (L 0xffffffff0000ffff) (L 0xffffff00ff00ff00) (L 0xf030f030f030f030) (L 0xfffff0f0fffff) (L 0xcf0fffffcf0fffff) (L 0xffff3f3fffff3f3f) Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xff00ff003f003f00) (L 0xc8c8c8c8c8c8c8c8) (L 0xfafa0000fafa0000) (L 0x30333330f0fffff) (L 0xe0e0e0e0e0e0e0e0) Z Z) (N (L 0xc0c00000c0c00000) (L 0xcc000000cc000000) (L 0xf0f0c0c0f0f0c0c0) (L 0xffccffcccccccccc) (L 0xf0f3f3f3f3f3f3f) (L 0xf0c0f000f0c0f000) Z Z) (N (L 0xfafafafaaaaaaaaa) (L 0xfffcffccfffcffcc) (L 0xf0cffcc0f0cffcc) (L 0xfffff0f0f0f0f0f0) (L 0x3030303070707070) (L 0xf3f30000f3f30000) Z Z) (N (L 0xffc0ffc0ffc0ffc0) (L 0x3030f0f03030f0f0) (L 0xc0c0ffffc0c0ffff) (L 0x303ffff0f0fffff) (L 0x3333ffffffffffff) (L 0xfcf0fcf0fcf0fcf0) Z Z) (N (L 0x55555555) (L 0xfffff000fffff) (L 0xff000000ffff0000) (L 0xc0f0c0f0c0f0c0f0) (L 0x3f3f3fff3f3f3fff) (L 0xff0cffcc0c0ccccc) Z Z) (N (L 0xaa88aa88aa88aa88) (L 0xf0f0f0f0) (L 0xffffffff0f3f0f3f) (L 0xcfcfffff00000000) (L 0xaf0fffffaf0fffff) (L 0xffccf0c0ffccf0c0) Z Z) (N (L 0xf0000000f0000000) (L 0xf3f3ffff3333ffff) (L 0x8888888800000000) (L 0xfcfc0000f0f00000) (L 0xcc0ccccccc0ccccc) (L 0xffccffccffccff00) Z Z)) (N (N (L 0xc0c0c0c0c0c0c0c0) (L 0xffffffff0f0f0f0f) (L 0x303ffff0303ffff) (L 0xf0a0f0a0f0a0f0a0) (L 0x3300ff003300ff) (L 0xcfccffcc00000000) (L 0xffffaaaaafafaaaa) Z) (N (L 0xf000f000f000f000) (L 0xff00ff00ffffffff) (L 0xcccc8888cccc8888) (L 0xfcfcfcfcf0f0f0f0) (L 0x303ffff3333ffff) (L 0xeeee0000eeee0000) Z Z) (N (L 0xffffffff0f0fffff) (L 0xcccccccc0c0ccccc) (L 0xfcccfcccfcccfccc) (L 0xffccffcccfccffcc) (L 0xf0f3fff0f0f3fff) (L 0xf0c0f0c00000f0c0) Z Z) (N (L 0xffffaaaaaaaaaaaa) (L 0xa0a0a0a0a0a0a0a0) (L 0xfff0fff0fff0fff) (L 0xfffff0f0ffff0000) (L 0x3030f0f0f0f0f0f0) (L 0xf3f3ffff00000000) Z Z) (N (L 0xffcc0000ffcc0000) (L 0x3f3f00003f3f0000) (L 0xccccffffccccffff) (L 0xf0f0000ffff0000) (L 0x333f3f3f333f3f3f) (L 0xfcfc0000cccc0000) Z Z) (N (L 0xfafaaaaaaaaaaaaa) (L 0xff00ff00000000) (L 0xff0f0f0fff0f0f0f) (L 0xcc00ffffcc00ffff) (L 0x3f3f7f7f3f3f7f7f) (L 0xff33ffff3333ffff) Z Z) (N (L 0xf000f00000000000) (L 0xffff0000) (L 0xcccccccc) (L 0xeaeafafaaaaafafa) (L 0xc0c08080c0c08080) (L 0xffccff0000000000) Z Z) (N (L 0xffccffccff00ff00) (L 0xfcfcf0f0fcfcf0f0) (L 0xcc00cccccc00cccc) (L 0xff00000055550000) (L 0xccc00000ccc00000) (L 0xfff00000f0f00000) Z Z)) (N (N (L 0xcccc0000cccc0000) (L 0xcc00cc0000000000) (L 0xc0ccccc0c0ccccc) (L 0xf0f0303030303030) (L 0x330f3f00330f3f) (L 0xcfccffcc0f00ff00) (L 0xffffaaaabbbbaaaa) Z) (N (L 0xff000000ff000000) (L 0xffff000033330000) (L 0xcccccccc88888888) (L 0xff00ffff0000ffff) (L 0x30fffff030fffff) (L 0xefeffafaafaffafa) Z Z) (N (L 0xc0c0c0c000000000) (L 0xfcfcfcfcfcfcfcfc) (L 0xfcfc0000fcfc0000) (L 0xfff0f0f0fff0f0f0) (L 0xf3f0fff0f3f0fff) (L 0xf0f03030f0f03030) Z Z) (N (L 0x33003300330033) (L 0xaaaa0000aaaa0000) (L 0x1111111155555555) (L 0xf0f0f0f0f0f0) (L 0x30f030f030f030f0) (L 0xf3f3fffff3f3ffff) Z Z) (N (L 0xffccff00ffccff00) (L 0xcc00cc0044444444) (L 0xcfcf0f0fcfcf0f0f) (L 0xf0f0f0f0f0fffff) (L 0x333fffff333fffff) (L 0xfcfcccccf0f00000) Z Z) (N (L 0xffffffffff00ff00) (L 0xf0f0fff0f0f0fff) (L 0xffc0ffc0ff00ff00) (L 0xccccccccc0c0c0c0) (L 0x3f3ff0f03f3ff0f0) (L 0xff3f0000ff3f0000) Z Z) (N (L 0xff00000000000000) (L 0xffffffffffff) (L 0xcc00cccccccccc) (L 0xefefaaaaafafaaaa) (L 0xc0c0c000c0c0c000) (L 0xffccff88ffccff88) Z Z) (N (L 0xcc00cc00cc00cc) (L 0xff0cffccff0cffcc) (L 0xcc0ccc0ccc0ccc0c) (L 0xff003f00ff003f00) (L 0xccc0c0c0ccc0c0c0) (L 0xfff0ff0000000000) Z Z)) (N (N (L 0xf0f0f0f000000000) (L 0xcc00cc00cccccccc) (L 0xf0f3f3f0f0f3f3f) (L 0xf0f0a0a0f0f0a0a0) (L 0x3f003f003f003f) (L 0xcfcfcfff0f0f0fff) (L 0xffffaaaabfbfaaaa) Z) (N (L 0x3333333333333333) (L 0xffff00003f3f0000) (L 0xccffccffccffccff) (L 0xff0fff0f0f0f0f0f) (L 0x333ffff0333ffff) (L 0xf000f0003000f000) Z Z) (N (L 0xcccc000000000000) (L 0xff33ff33ff33ff33) (L 0xff0f0000ff0f0000) (L 0xffff0000f0f00000) (L 0xf3f3f3f0f3f3f3f) (L 0xf0f0c000f0f0c000) Z Z) (N (L 0xfafafafafafafafa) (L 0xc0c0f0f00000f0f0) (L 0x3030303030303030) (L 0xffff0f0fffff) (L 0x3333000077770000) (L 0xfafafafaaaaafafa) Z Z) (N (L 0xffffffffaaaaaaaa) (L 0xf0f0f000f0f0f000) (L 0xcfcfcfcfcfcfcfcf) (L 0xf0f3f3f0f0fffff) (L 0x33ff000033ff0000) (L 0xfcfcf0f0f0f0f0f0) Z Z) (N (L 0xf0f0f0f00000f0f0) (L 0x8888888888888888) (L 0xffcc000000000000) (L 0xcccccccccccc0000) (L 0x8a88aa888a88aa88) (L 0xff3fff3f3f3f3f3f) Z Z) (N (L 0xff00ff000f00ff00) (L 0xff00ffffffffff) (L 0x505ffff0505ffff) (L 0xf000f00050505050) (L 0xc0c0c0c0c0c00000) (L 0xffccffcc3300ffcc) Z Z) (N (L 0xcfccffcccfccffcc) (L 0xffc0ff00ffc0ff00) (L 0xcc88cc88cc88cc88) (L 0xff0fffff00000000) (L 0xcccc0000c0c00000) (L 0xfff0ffc0fff0ffc0) Z Z)))
def p10u3d0 := pageBank E 13 1 9 (L 0x1fb)
def p10u3d1 := pageBank E 12 23 15 (N (L (p [0x1ff677ed1fd8,0x3fb1bf69fe937d19,0xfa32f497e92dd1bf,0xa37b487e90f547f2])) (L (p [0x4bec5fd90f,0xb13f623ecffd85fb])) Z Z Z Z Z Z)
def p10u3d2 := pageBank E 11 178 26 (N (N (L (p [0xe087a84,0x113ea58087a84141,0xea0911bc81447f20,0x811bc81047f20411,0xbc83c47f20211fc8,0x1c47f20e11fc8444,0x7f20111fc81847f2])) (L (p [0x1037ac0,0x4bfb0005fe81426,0xfa0409be80827fa0,0x709fe80427fa0027,0x7e81827fa0f09be8,0x826fa0709be800e,0xcfa0e09be84426fa])) Z Z Z Z Z Z) (N (L (p [0xe087e84,0x421ea01087a80113,0xfa002c7e81821ea0,0x507e84019f91006,0xfe42420ea05087a8,0x2020ea73083a83c2,0x1ea02087a84145ea])) (L (p [0x208fec0,0x177fa0900bec040b,0xbb01043ec004dfb0,0x107eec0405fb0103,0xfac0049fb01076ec,0x3ffa09033ec002,0xefb0f037ec002bfb])) Z Z Z Z Z Z) (N (L (p [0xf06f681,0xc1bda1106f68041b,0xda4406f6aa01bda0,0x9083e81421fa0808,0x3e81021ea04083a8,0xe6fa0f087e8082,0x1fa07087a80145fa])) (L (p [0x3d3e80,0xa7fa0429be800a6,0xfa004e7e81405fb0,0x2027ec0808fb0010,0xfec0007fa0803bec,0x30fb0013fec001,0x5fa0e03fec013dfa])) Z Z Z Z Z Z) (N (L (p [0x233e83,0xc1bfa0206f681c1b,0xfa0e06f68441bfa0,0x106fe80089fa0606,0xf680151fa0d067e4,0x241ada0506f68101,0xbda0406b69181ada])) (L 0x3bbe800f1fa) Z Z Z Z Z Z) (L (p [0x8092e81,0x25ba04092e848dd,0xba02096e81c25ba1,0x2296e81825ba1228,0xee8487fba90096e8,0x241afa0506fe8201,0xada0406fe8101afa])) (L (p [0x5096e82,0x24fa04093e800dd,0xfa0f096e80825fa0,0x7097e800a5fa0e09,0x6e84425ba01096e8,0x1825fa0028fe8007,0xffa00487e82424ba])) (L (p [0x1067e80,0x87fa06067e8014d,0xfa05065e820187a0,0x4065e810187a4506,0x1e838197a11065e8,0x4197a43065e8181,0x97aa6065e82424fa])) (L (p [0x109be93,0x826fa0609be800ea,0xfa005b3e824187a0,0x5067e82018fa0406,0x7e81018fa0022be8,0x3c197a02065e81c1,0x97a0e067e84419fa])))
def p10u3d3 := pageBank E 10 424 34 (N (N (L (p [0x41111fc,0x8480446f2020511e,0xc8082046f2002611,0xfc8083c47b202021,0x1fc8081c47e20024,0x11fc8083847b2120,0x611bc8005c46f21e,0x611fc8005447f20,0x20611f88009447f2])) (L (p [0x44023e,0x8000131fa004403f,0xe800017ffa000122,0x6e848181ada00170,0x6b6878181bda0015,0x6f6808181bca002,0x506f68002550fa00,0x48fe8283419f90,0x80d067e4203418f9])) (L (p [0x52fe,0x8002c19f90008533,0xe8000119fa00cf06,0x5e801f0187a00610,0x65eb0810187a0061,0x61e800c0187a005,0xb061e802ac197a00,0xee065e80814193a0,0x208061ea2804187a])) (L (p [0x401be,0x8000133fa000043f,0xe8001cf4fa000092,0xbe800020dfa00080,0x53e80001a5fa0000,0x32fe8003815fa000,0x74f7e80001d3fa00,0x897e8004407fa0,0x25dfe8000251fa])) Z Z Z Z) (N (L (p [0xfb087a,0x8104113ea1258083,0xaac02020ea00d108,0x7aac00821ea00c50,0x87a8484140ea0a02,0x11fc8101047f2040,0x411bc8008447f210,0x711bc8006046f20,0x2711fc8701c47f2])) (L (p [0x53fe,0x800281bf91c0706f,0x6810441bda000079,0x7e848041afa02050,0x6ee808201ada0046,0xbe8083c1bba020,0x206f68081c1bea00,0x2406f6808381b9a0,0xd0ffe4002488fa])) (L (p [0x202065e,0x8081c196a020e066,0xe8007c19f9004304,0x3e8010c08fa00004,0xa7e800017dfa0001,0x21ee84818187a001,0x7063e801140cfa1e,0x6065e80054197a0,0x206067a8010c0dfa])) (L (p [0x50fe,0x8001146fa000450b,0xe8014d46fa000051,0xbe8014d42fa00005,0xbe80001c9fa0000,0x857e80008f1fa000,0x229fe81010a6fa00,0x229be8000209fa0,0x501fe8001007fa])) Z Z Z Z) (N (L (p [0xa1006fe,0x401cc1af90046083,0xe478401bf9000005,0xfe4036820ea00720,0x87a8033020ea004f,0x83a8012820ea010,0x1087a8280821eae6,0x2083a8008421ea0,0xfc087a8404144ea])) (L (p [0xed096e,0x8000104fa0000687,0xe80000c7fa006302,0x3e80000c6fa00001,0x9be80000b8fa0000,0x577e828081bda040,0x406f6810101ada00,0x2106f68401c1ada0,0x1806be801180efa])) (L (p [0x404065e,0x81010187a0021065,0xe8401c187a001806,0x1e8009c197a1c070,0x65e8000157fa0411,0x65e80001ddfa120,0x1061e8081419ba02,0x8063e8011402fa0,0x26065e8083c193a])) (L (p [0x6fbe8000204fa000,0x867e8000217fa00,0x5bfe80001ccfa0,0x88be8000147fa])) Z Z Z Z) (N (L (p [0x5803fa,0x800018bfa1206083,0xa8005c20ea1e0608,0x7a8005421ea00250,0x87a801600dea0009,0x503e8284019f9101,0x63e401cc18f900,0x45083e4704019f90,0x57e448401af9])) (L (p [0x17092e,0x8005425ba0c12296,0xe84848a2ba081228,0xae83848a3ba00127,0x1ee848487eba1012,0x1fae810487fba0e1,0x21fea80049c5ba0c,0x121fea80049c3ba0,0x490096e803c425ba])) (L (p [0x1509be,0x80018ecfa020609b,0xa8009426fa000b09,0xbe4001ceafa00013,0xabe800096cfa0000,0x67fe80000f8fa000,0x30fe8018408fa00,0x30be8000060fa0,0x2dbe82808197a])) Z Z Z Z Z) (N (L (p [0x1c07087a,0x80001f7fa0411087,0xa8480420ea020508,0x6a8082020ea00260,0x87a8083c21aa0202,0x87a8009021ea020,0xe086a8000913fa00,0x92c3e8016010fa0,0x68fe8016005fa])) (L (p [0x21ffe,0x8001c7fea0000717,0xe800187fea000070,0xfe8000921fa00007,0x8fe80001dbfa0404,0x96e8101024ba041,0x2376e8401c24ba00,0x18092e84048a4ba0,0x812292e8481824ba])) (L (p [0xa09be,0x4701c26fa041109b,0xe8009826fa020f09,0xae8080826fa02070,0x9ba80004ecfa0024,0x9be8083826ba00a,0xd09bea700826fa00,0xaa09be8012026fa0,0x24e09ae8781826fa])) Z Z Z Z Z) (N (L (p [0x6d3e,0x80000e5fa0000663,0xe800009efa000025,0x3e8000203fa0a020,0x87e8101021ea0404,0x83a801cc04fa000,0x7e7e8004007f910,0x7083a8006020ea0,0x27087a8002144fa])) (L (p [0x207096a,0x80004a5ba0024096,0xe8481824fa1e0609,0x6e80018a5fa02060,0x96a8009425ba000b,0x97e40024a2fa000,0x428be8001ca3fa00,0x71fe80004a3ba0,0x91fbe800207efa])) (L (p [0x40409be,0x8000c27f9000a09f,0xe4081426ba020209,0xfe8081c27ea00005,0x6fe8013805fa0000,0x557e8000091fa000,0x1276e8081827ea00,0xb09fe4008426fa0,0x309be4009c26fa])) Z Z Z Z Z) (N (L (p [0xa706f6,0x803c81bda120106b,0x6808141b9a8c0106,0xb6800981bda020f0,0x6e68081c1bca1244,0x6b6a20101ada009,0x806f6a201c1bda00,0xbf06f6809101b9a1,0x2a806b6802441bda])) (L (p [0x404093e,0x80008ddfa0021096,0xe8000c25f9100709,0x3e8009c25ba000a0,0x97e40020a4fa0004,0x293e8701c25ba041,0x1096e8480424ba02,0x8092e80004ddba0,0x26096e8080825ba])) (L (p [0x20ffe,0x8001c3fea000e0fe,0xe80018eefa000096,0x3e8001939fa00001,0x4fe848040ceb0006,0xffa8000211fa000,0x905be8003c17fa00,0x337e8000417ea0,0x69fe8280826fa])) Z Z Z Z Z) (N (L (p [0x46063e,0x401141af9220d067,0xe4083419f9000001,0xfe402081ada00d00,0x6f68018c1bdac604,0x6b68018c1ada003,0x306b6801701ada00,0xae06f6800601ada8,0xc0706b68009c1bda])) (L (p [0x24065e,0x80838193a8608061,0xea1810187a009406,0x5e802f8197a02430,0x64e8005c187a8a06,0x61e80818196a002,0x5065ea1818197a00,0xa5065e84298187a0,0x8c065e8280825ba])) (L (p [0x8ffe,0x80004eefa00013c6,0xe80004f4fa000015,0xfe8000539ba02050,0x16ec000407fa0208,0x3bac000415ea000,0x167e800053dba00,0x90fbe800143fba0,0x80fbe8003c3fba])) Z Z Z Z Z))
def p10u3d4 := pageBank E 9 190 43 (N (N (L (p [0x2d841d20,0x8053e400001c,0xafc80003681af90,0x41041f2000072,0x6fe40000940d6c8,0x17020e9000004,0x82df200000f05fe4,0x18e1075000032,0xc20ea007201043d4,0x40a0211ec808200,0xe2371090081846e2])) (L (p [0x1584df20,0x20309be4000414,0x137480000b026f90,0x4e0184df2000448,0x9be800055a135d0,0x12700826ba000155,0x4d7400024809aa8,0x52137c800081,0x8ecea000f0584df2,0xb3b3e400041,0x613748000028eaf9])) Z Z Z Z Z Z) (N (L (p [0x153837940,0x29806e6809100e,0xdc500000018efa0,0x32df4000072,0x17e800142003fc8,0x1cc06f9000000,0xa7f2040a02086a8,0x11203fc800016,0x7f9000039033f2,0xcc063e40000f,0x8107c800013c1879])) (L (p [0x90082dd40,0x1337a8001406,0x137c800200c26f90,0x2050104d74000203,0x9fe400041413f48,0x13807f9000001,0x123f400000156ee8,0x49c02dd000000,0x555ba00000092354,0x20b09fa400381,0x4137c800880c26f9])) Z Z Z Z Z Z) (N (L (p [0x19830f20,0x3006b6408141a,0xcdc802300418f90,0x4500835f2000005,0x1fe400000803fc8,0x1006f9000008,0x80ff200000101fe4,0xc40d6d00003d,0x1ada008200835b4,0x660106b6800055,0xc0dcd460081c1aca])) (L (p [0x1011e3740,0x20501ee8000000,0x9dfd000081cf4ea0,0x104029d4000001,0x32fa8000002e9dd0,0x28083fba000000,0x573f40000030ffe4,0x200e1f75000000,0x254fa0001031ddd4,0x12060fba800001,0x6777c800002d39f9])) Z Z Z Z Z Z) (N (L (p [0x70687fd20,0x1c0d0fe64000000,0x2cfc800011015f90,0xa6374000244,0x3ea848040c0d650,0x30343fc9000068,0x33f20000cf06fe4,0xc60cfc800018,0x41bf9006302031f2,0x63063e401840,0x80d7c80001841af9])) (L (p [0x4,0xb7fd000000238fa0,0x19e3f2000053,0x1fe40000001c7d0,0x214c06f9000029,0x80df20000008f3e8,0x147a7c800002,0x93df900005d80ff2,0x16fbe800000,0x2e67d0000005c9ba])) Z Z Z Z Z Z) (L (p [0x189f40,0x7a3e800008c,0xa7c800020802fa0,0x19805f4000001,0x576e80814040dcd0,0x10401c1aca004600,0x81dd400000153fa8,0x241a1f7c800283,0x43fb900080687db2,0x460fbe4003c1,0xa1fdc80010343fd9])) (L (p [0x8a0103030d40,0x48606064a800054a,0xcb5000200c24f90,0x19bbf200100a,0x93e40004046edd0,0x10401c24aa120103,0x4954000206296a8,0x2416127c800002,0xca5f9000005147f2,0x20728ea800000,0x63ffc800024007f9])) (L (p [0xaff20,0x14a6e8000000,0xec7d0900818186a0,0x4500819d4000c1f,0x67a400048606d50,0x54bea000022,0x82df200004305fe4,0xc00c3d00009f,0x187a000118030f4,0x2ab064e800052,0x80c9d00003b0187a])) (L (p [0x1039d5d40,0x35b3e4000000,0x607d0000004f8fa0,0x8c1f4040a02,0x64e808200e0c350,0x557ba00090f,0x830f2000a1f066e4,0x203e0c7c800011,0x43ef9000f0f83272,0x41f065e4001c3,0xe0cb4800707c19b9])))
def p10u3d5 := pageBank E 8 31 40 (N (L (p [0x50107c193980387c,0x186990307c186900,0x2083ef95010343f,0x998038343ec99030,0x343ec90001881879,0x1801ad9019804,0x18790008c01ad900,0x38f900081407,0xb90001c807f90003,0x2c187900031c1ad9])) (L (p [0xd,0x6ff900080cf1b900,0x828f4e900280c3f,0xb900082ceee91028,0xc26b900012007f9,0x93807b9000808,0x91aa02400c26f912,0x700c26b910112026,0xaa00082cece90008,0x28eae90001f03ef9])) Z Z Z Z Z Z)
def p10u3d6 := pageBank E 7 2 37 (L (p [0x1,0x2400f532400c26a9]))
def p11u2d0 := pageBank E 13 1 9 (L 0x1fa)
def p11u2d1 := pageBank E 12 33 17 (N (L (p [0x7fd,0x2cfe97ff445fa0ef,0xd197e847f403fa5a,0xfd1dfe81bf4affa5,0xefd107e9c3f4e3fa])) (L (p [0x97d,0x367e817f45ffa08f,0xd043e9aff409fa04,0x7d4dfe8f3f451fa0,0xffd1a7e80bf429fa])) (L 0x13fa) Z Z Z Z Z)
def p11u2d2 := pageBank E 11 295 27 (N (N (L (p [0x1000bb42003f,0xe8405ff908023fa0,0x883f40046fe8047,0xfd088e1f2101c3e,0x40938be810717d03,0xce3fa011c7f400a7,0x7e81c71fd0029bfa])) (L (p [0x25bf409197,0xe812327d0c80bfa1,0x9013f432023e8006,0xafd0c81ffa1a0cbf,0x43203fe8b232fd00,0x183fa1903bb40908,0xbe810117d01022fa])) (L (p [0x6f021f4081b3,0xe902087d0202efab,0x4821f41d043c800d,0x8fd001dffa35825f,0x409023e8d8047d01,0x408fa17811f40802,0x3e8d6047d36c09fa])) Z Z Z Z Z) (N (L (p [0x795ff4342bf,0xe80097fd15c0ffa2,0xb81bb4042f3e80e5,0xefd088bdf20097bf,0x409103e80a20fd08,0x9fa10011f42810,0x7c81e20fd0019bfa])) (L (p [0x1408be400647,0xe8008efd088057a0,0x4839f408073e8003,0x6fd03808fa1a03bf,0x402077e8003dfd37,0x1dfa0701ff45907,0x7e8440efd2581dfa])) (L (p [0xf025e400657,0xe800f0fd0240afac,0x6017f58102fe9aa0,0x5fd001b3fa00327f,0x40061fe85e097d1b,0x10fa02821f42f04,0x3e80081fd0003bf2])) Z Z Z Z Z) (N (L (p [0x701bf411037,0xe80206fd0040dea0,0x3153f4002a7e84a0,0x6fd0004bfa0316bf,0x43b037e80c0bfc80,0x17f90495df4052b,0xfe8ae04fd15c08fa])) (L (p [0x9ff4070af,0xe8fc07fd01c15f90,0x2bf25902fe8b20,0x87d16409fa2c811f,0x4004afe8b207bd01,0xbefa11017f42204,0x3e84404fd08808fa])) (L (p [0x42fe8001ef902,0x46efa42825f4dd04,0xbe812187d62c12fa])) Z Z Z Z Z) (N (L (p [0x305ff4000bf,0xe80c177d0002efa0,0x30f3f428037e81e0,0x6fd0d00dfa0101bf,0x407037e8b206fd01,0x82bfa00057f48403,0x7e80c5ffd0880dfa])) (L (p [0x1781ff40803f,0xe810077d1ac0ffa0,0x201ff40403be80e1,0x8fd00031fa03861f,0x4000c3e80e3cfd0a,0xffa0781ff40203,0xfe80e55fd09c0ffa])) Z Z Z Z Z Z) (N (L (p [0x1d821f43b023,0xe800d4fd0ec05fa1,0xd81ff400637e800c,0xfd0240dfa04819f,0x46c037e80a06fd0b,0xc0dfa0401bf40803,0x3e80806fd0100cfa])) (L (p [0x780bf4021ef,0xe84202fd00043fa0,0x1057f439017e8003,0x9fd00807f90000ff,0x21402fe82804fd05,0x8fa0a00ab40903,0xfe812077d0140ffa])) Z Z Z Z Z Z) (N (L (p [0x81ff40103f,0xa8025ffd08803fa0,0x893f400127e8023,0x5f90041dfa0083b7,0x43200fe80211f500,0x423ba02169f4022d,0x7e80e5afd02476fa])) (L (p [0x30bf43407d,0xe81202fd02404fa0,0x280bf42f017e8100,0x2fd02004fa01067f,0x4020cbe800197d00,0x809fa01011f49b01,0x7e8043cfd0a005fa])) Z Z Z Z Z Z) (N (L (p [0x817742f00f,0xe80208fd00410fa3,0x5807f401027e8020,0x47d00479fa14007f,0x401137e80026fd00,0x41ffa0083f743400,0xfe80202fd05003fa])) (L (p [0x14015f428023,0xe8002dfc8241efa0,0xdff40f043e81e0,0x47d35c1ffa4d03ff,0x4004d7e86805fd0d,0x11fa1a021f43402,0x7e868047d000d1fa])) Z Z Z Z Z Z) (N (L (p [0x11ff43408f,0xe80411fd05023fa0,0x3847f4002afeb141,0x1fd08823fa19047f,0x56508fe81201fd02,0x402fa36007f40118,0xfe802317d0040bfa])) (L (p [0xfbf4ce027,0xe808187d36c08fa0,0x211df43e023e8081,0x77d33808fa022f5f,0x493023e80183fd00,0x2b7fa4d825f49b04,0x3e8083c7d0011ffa])) Z Z Z Z Z Z))
def p11u2d3 := pageBank E 10 663 35 (N (N (L (p [0xb37f4022,0x1768044007f500,0x880bff20007a37f4,0x746fa800013af,0xd000051bea00005c,0xff400005e7e400e0,0x3fc91008e172200,0x11c3a4007101fe40,0x11afc8000237f9])) (L (p [0x20701bb4009,0x6037a82402067d00,0x8100dea0102019d4,0x10bbe8041e06d,0xd0081c0dea000085,0x7f40211036a82402,0x6f5048040cea6c0,0x81bd40231037a80,0x4620675008140dea])) (L (p [0x2811007e4000,0x1647e800028ef511,0x4057a0900891f4,0x31123e8040a24d,0xd0000558fa010789,0x3740202127680003,0x53fd008900fea000,0x83b740001167e40,0x12247d0001449fa])) (L (p [0x35011f4000,0x36fe4000021fd00,0xc830fa003501ef4,0x32057e4001ec1f,0xd000027dfa320701,0xfb4006808fe82404,0x117d0400822fa020,0xc845f4040408be80,0x447fd1080823ba])) (L (p [0x4c80ff2000,0x343fe4012403fc8a,0x14055a1401066b4,0x28020c968500404a,0xd0a008085a14010f,0x6b42821015685004,0x15ad0a0e4055a140,0x100eb2001e03fc87,0x8120779003240ffa])) (L (p [0xf015e4000,0x5ad7e802fc05fd00,0x143af2006f05df4,0x166043e8003a367,0x9000742ef2000038,0x3f20000be7e80001,0x22fc8007808f2006,0x5011f4001d023c80,0x1b0047d003e409fa])) Z Z) (N (L (p [0x2049811e4002,0x47fc8a00a207914,0x8008f200100b7e2,0xcd023e80000b8f,0xc9000808da001006,0x1f40020057e48008,0x5f791000823da090,0x881f40205106e8a,0x220f90083c41ba])) (L (p [0x30a9f4008,0x37e8000c29fc80,0x242afa0004055f4,0x40abe8002a2a7,0xd0000054fa000a8a,0x7f2000014fe40108,0x177d002102b7a001,0x105df4008e037a80,0x136fd048380cfa])) (L (p [0x2f0081fd4020,0x803fa80410077535,0x8040fea0103863d4,0x2070c3a8040e3cf,0x5140040fea010781,0xf54020203fa8040e,0x55d50081c2bea013,0xf01fd40207057a48,0x80205dd1100410fa])) (L (p [0x80701df41c0,0x403be8380e187d6e,0x380f7a270701f74,0x27076e8380e0af,0xc8003815f9004a83,0xbb4000e477e802c6,0xefd4b0380fea004,0xb021f43c09193c80,0xd405fd001a809fa])) (L (p [0x480ff2000,0x901be4000a03fc80,0xbc07f9000400ff2,0x801be4000803f,0xc8001006f9004d80,0xff2003c01fe40050,0x3fc8005807f9000,0xb00df200000b3e40,0x1e03fc8000cf3f9])) (L (p [0xdd0c3e80013,0x597d000786ef2000,0xf061e4000073fe40,0x17dfd0000243f9])) Z Z) (N (L (p [0x2d02ff2003,0xb05fe400168bfc80,0x34c17f90002a5ff4,0x97027e8012e047,0xd0003d2f7a000060,0xbf40000437e400ae,0x187d0015c15f9002,0xf02bf244042f3c80,0x40e5ef511004bdf2])) (L (p [0x4dff4680,0xf035e8140406fd00,0x640cfa000105ff4,0x20bbe8004206f,0xd000e40dea000300,0xff20018033e8000e,0x177d0009c0dfa000,0x57f40006057e40,0xb2177d0005c2afa])) (L (p [0x10100ff2000,0x101fe4500205dd00,0x2ebfa140080ab4,0x20803be8040807f,0x5008100eea000086,0x1f40001057e42402,0x7f5048040eea011,0x881fd4023103ba80,0x40a07f5008140faa])) (L (p [0x1123fe4502,0x202bc8a044047900,0x885bf10064011f4,0x5cfe4000177f,0xd0000175f9220101,0xf4000e617e80004,0x36fd0103808fa001,0x83b74000e01fe40,0x1d42fd048380efa])) (L (p [0x51c80bf4003,0x90cbe8007215f500,0x2472fa001c821f4,0xa0201fe4003203f,0xc8006406f9020200,0xff2040401be4002c,0x2fc8005804f9001,0xe80ff2002101fe40,0x2a03fc800e407f9])) Z Z Z) (N (L (p [0x1402ff2001,0xb05fe400360b7c80,0x36f9000782ff2,0x3405fe400040bf,0xc8001c17f9002c82,0xff2005f05fe40044,0xbfc8002ccdf900c,0x282ff2000e05fe40,0x220bfc8000417f9])) (L (p [0x5df400a,0xf037e8008206f957,0x8182efa410305de4,0x1890bbe80082177,0x9000185bf9090781,0x9f41e08033e83c08,0x67d078182efad70,0x781bb5340f037a80,0x68177d001a00dda])) (L (p [0x2f0080bf4020,0x8017e80410027d00,0x80833fa0101065f4,0x10cbe8040404f,0xd0080808fa01010f,0x3f45001017e8044c,0x2bd00098057a010,0x780b74005d017e80,0x4043ddd008082bea])) (L (p [0x1402bf2001,0xa057e400340a7c80,0x34f9000782bf2,0x2057e400148af,0xc8034815f9000519,0x7f2015f057e4000a,0x95fd0025409fa004,0xa811f40000c07e80,0x88fc9124c08f2])) (L (p [0x10865f4420,0x2023e800423ddd00,0x2442fa0010dfdf4,0x2102ee80042087,0xd0008408fa001083,0xf740a020afe80032,0x157d0000855fa000,0x10a9f400210afe80,0x10002fd0000853f9])) Z Z Z) (N (L (p [0xf0302ff2001,0x505fe401080bfc80,0x81817e9002a02ff2,0x2505fe400120bf,0xc8002416f9003602,0xff2000505fe4005e,0xbfc8002017f9000,0x402df2000405fe40,0x80b7c800f017f9])) (L (p [0x1d80ff2760,0x803be800760afc80,0x3180ffa0001303f4,0x85037e8003c06f,0x9428240cfa1e0481,0x9e400009c7e801b2,0x6fd178240cfa000,0xe81be43a08033c80,0x7c06fd1f0100cfa])) (L (p [0xaff2120,0x107ae804620f5d00,0x46fba010782174,0x20f022eb5c020fd,0xd000004ffa00009a,0x3f40001617a82402,0x2fd0480404fa011,0x880bf40231013e80,0x40a02fd0081405ba])) (L (p [0xd01ff2001,0xa03be400aa0afc80,0x9c15f9000a82bf2,0x7e057e400120af,0xc8002414f9000282,0xbf2002f057e40010,0xafc8002014f9003,0x582bf20004057e40,0x80a7c800f015f9])) (L (p [0x3e01011f4040,0x40bbe808082a7d00,0x59c08fa02022f5f4,0x493023e808083c7,0xd000091ffa280280,0x9f45002023e80004,0x2dfc800dc05fa0f0,0x1011f4000224fe80,0x87a047d1081405ba])) Z Z Z) (N (L (p [0x12821f4002,0x5023e8000171fd00,0x941fba001280bf4,0x2503fe8000024f,0xd000941dba001284,0x774123b033e801a8,0x6fd0481816f9000,0xb82ff2001705be40,0x3606fc8006c0cf9])) (L (p [0x35007f4640,0x107ee8c80207f500,0x4bfa0000b07d4,0x20208fa82402115,0xd0082022ba000091,0xf74020208ee8040e,0x11d500004abba020,0x2169f4005a01fe40,0xb40afc9d80808fa])) (L (p [0x280081574000,0x116fe40062267d00,0x560fa011301774,0x226043e800020fd,0xd000040fea00008a,0xff20009133e8004c,0xb07d000980bfa001,0x3021f40026027e80,0x4c047d0009857f9])) (L (p [0x13821f4002,0x7023e8000026fd00,0x9c1fba001380bf4,0xaafe80030157,0xd0001c54fa001385,0x7f4008003fe8000e,0x29fc801f830fa003,0xf057b41007053e40,0x300afc8006014f9])) (L (p [0x1d04009e40a0,0x20cbe8016602fd00,0xb805f2020c925f5,0x66020cbe808322a7,0xd1700832f2090101,0x1f40a02023e8bc04,0x47d0400808fa020,0xc811f4003e017e80,0x808187d010108efa])) Z Z Z) (N (L (p [0x10317fd4440,0x1037a8040c35f100,0x8380daa010315354,0x22a7e8000254d,0xd048940cfa001285,0xdf44a0f036e8004a,0x15fd000040dea001,0x295374000912be80,0x4b727d000940bba])) (L (p [0x1303bf4680,0x1076e8041c07f504,0x8041cba011883974,0x208072e8000236d,0xd0083808ba011303,0xb740202076e80002,0x3ddd6e0041dba010,0x701f74020e03ea88,0x8020edd008386bb2])) (L (p [0xb2bf4000,0x1787a8000205dd04,0x8040aba011881574,0xd801043e8040a085,0xd000043bf2de0082,0x1f402081b2e8043a,0x8790036003fa000,0xbbfd4d60900be80,0x40a045d008108eba])) (L (p [0xf0401df4009,0xa03fa8140407fd00,0x640efa0001063f4,0x20c3e83c0407b,0xd000840ffa001c81,0xfd4000701fe49c10,0x77d0009c30fa001,0x395774000913be80,0x4f767d0009c0bba])) (L (p [0x340e821e4000,0x5347e800d004fd00,0x1a008fa00001bff2,0x1e017c8246e027,0xd0480830fa1e0480,0x9e41205013eb540a,0x2fd0000987fa050,0x4009f4001d017c82,0x4367d040082efa])) Z Z Z) (N (L (p [0x10281b545e0,0x1037a8041006f500,0x8200cea010305fd4,0x2060bba8040c3cf,0x5140040dea011301,0xbd4020f037a8041e,0x6d51a0040dea010,0x101bd402060afa80,0x215f5420040dea])) (L (p [0x4091f4002,0x4563e8004804fd00,0x9008fa0007893f4,0x21276800482cf,0xc8000059f909008d,0x5e402051aec80410,0x3579000986bf2010,0x78d76402021afc80,0x40e35f1000906bf2])) (L (p [0x1084774000,0x2757e8082203fc80,0x4407f91401046b4,0x2708ee800220af,0xc80008abfa00ac04,0x7f4440208de800d4,0x11fd0059023fa000,0xf007e412011baeb7,0x412017d0f02402f2])) (L (p [0x2f0401df4008,0x103fe8003a07f940,0x8200efa1d0401de4,0xa07e8007c07f,0xd1f0100efa000006,0x1f400b103fe80084,0x7f95881c30fa420,0x3861e401680c3e80,0x8418790001c5bf9])) (L (p [0x7e813f4004,0x2023c801f2047d00,0x36c2efa0020811e4,0xfd023e8019c187,0xd000113ef9000040,0xff2000089fe40000,0xa4fc800145af9000,0x20b5f2000f9ffe80,0x1f54fd0002534fa])) Z Z Z))
def p11u2d4 := pageBank E 9 613 42 (N (N (L (p [0x443,0x7e40000110cf9000,0xf435e40100113e,0xf1000020527c4002,0x8805af100400416b,0xc400001170f9a002,0x5102c80008805bf,0x10000015c7e40002,0x3415e900000094fe,0x400003d79f900000,0x75e7a400000265f9])) (L (p [0x7414,0xbe400001975e9000,0x977e400701807,0xd9000218033a8000,0x81c2eea000206057,0xa400000453f9003c,0x103789e048040ce,0x200021d0378810e8,0x200ce20002410378,0x81208182ee200020,0x616fa4000ac00cea])) (L (p [0x40a020a,0xea80001742bea040,0xa0201ee400086407,0xf900021901be400b,0x405f9002c01013,0xe400017407f90002,0x3d01ee400085407e,0x900120101fe40048,0x406f900023101fe,0x40008c406f900020,0x501fe400081407b9])) (L (p [0x7c0405,0x3e400013c1579000,0x4c057e400013015,0xb900004b057e4000,0x16c15e900344f051,0xe400013c14790034,0x4c053e400d13014b,0x900344b053e40001,0x2c14f900345b053a,0x400016c14e9001e0,0x8053e40000681ef9])) (L (p [0xc301,0xfe400282006f9000,0x1d01fc40040d806,0xf900101701be400e,0x82006f100120401b,0xe400281006f9005e,0x401be400401006f,0x900003e01fe40000,0x7007f90000000e7e,0x400206006f900084,0x701be401f01006f9])) Z Z Z) (N (L (p [0x20405,0xfa400081016e9000,0x1b00be400083c17,0xb900020705fa4000,0x84417a900123b05b,0xe400035017f90012,0xb45be400006d16f,0x9001e0b45ee40000,0x6da6f900016f05fe,0x400031417d90000b,0xf05fa40000150df9])) (L (p [0x96,0xfe40011042ef2000,0xa0601fe400005c07,0xf900001701be4000,0x580cf900000014f,0xe400005c14f90000,0x1a033e400005c52f,0x9000074033e40000,0xa852f90000740abe,0x400002452f900000,0x814be400001052f9])) (L (p [0x410021b,0x2e810e82004f2040,0xa020cae80008b805,0xf204041924ae8117,0x832f2040a02022,0xe81010108ebaa002,0x5012e80008085bf,0x9044c05014e80008,0x8577900000215de,0x40008dc05ba00ba0,0x5016e800080893ba])) (L (p [0x1a13,0xbe40000a814f9000,0x1a0abe400020015,0xf900001e057c400f,0x2414f1000000b77,0xe400032415f9005e,0x8053e400020415f,0x900001d057c40408,0x2014f9003a08053c,0x40001f414f900000,0x3ebe40000f815f9])) (L (p [0x1610,0xbe400285407f9000,0x2a01fe40000a806,0xf90000160abe4000,0x20007f9000a3901f,0xe400005872f90000,0x1e01fc40048dc06f,0x900121801be400f0,0x2406f100120501be,0x406a81407f900003,0xa01fe400000075f9])) Z Z Z) (N (L (p [0x1b03,0xbe400009c17f9000,0x8e05fa400006ccd,0xf900001b333e4000,0x61016f90000ff05f,0xe40003fc17b90001,0x5705f6400050417e,0x900013405fc40048,0x3816f900001b073e,0x400103817d900001,0xb08be400480416f9])) (L (p [0x20e15,0xee40008086dba000,0x20e01ee400083815,0xb900000136fe4000,0x8088fba00021101e,0xe400084415a90008,0x5a01be40000026bf,0x900760401be401d8,0x2014f90000c6057e,0x400030007f900000,0x95fe4000018dfd9])) (L (p [0xb413,0x3e400002456f9000,0x515fe400002056,0xf900000415fe4000,0x1056f90000b415b,0xe4000004dff9003c,0x1017c89008dc04b,0xa781201013c80008,0x1405ba240205012e,0x811881404ba040a0,0x8012e800087405f2])) (L (p [0x1814,0xbe40001d00ef9000,0x2714fe40001f40e,0xf90000b1057e4000,0x10815f1016218053,0xe402106014f10034,0x4f039e400d1300ef,0x900344c03ae400d1,0x2c0ef900345b03ba,0x400006830f900001,0xa2abe401382014f9])) (L (p [0x82a01,0xbe400107008f9000,0x20e3e400b01404,0xf9002c02023e400b,0xcc0479002c38013,0xe400b0e004b9002c,0x300136400005832f,0x9002c022b3e40001,0x2407f9007a0401be,0x40000587af900420,0x501ee401081006f9])) Z Z Z) (N (L (p [0x364d05,0xbe400d93416b9003,0x64a05b6400012816,0xd900365c05ba4000,0x17016e900120f05b,0xe400782016f9001e,0x405be400d83c16f,0x900006805f640028,0x817f900001905be,0x400006c04f900002,0x105fe400006016f9])) (L (p [0xac16,0x3e40002d448f9000,0x9163e400001459,0xf9000008163e4000,0x1059f9000004163,0xe40002d458f90000,0xf167e400000859d,0x900003515fc41028,0x86bb200023501fc,0x410401c6ae200003,0x5167c400003857f9])) (L (p [0x118b,0x7e4000044dbf9000,0x1187fe400f0046e,0xb200000173fe400f,0x40ab20002050ea,0xc80008746cb20000,0x1707e40008145ab,0x900020803ba80000,0xc456f900020515ee,0x400082056f90000b,0x400be40002c056f9])) (L (p [0x281901,0x9654010100759500,0x4040196400b05004,0x5900283d01d6400a,0x540759000000927,0xe400110830f2000a,0x701fe400006007f,0x900001801be40000,0x580ef9001e0701de,0x400000057f900002,0x701fe40000022ff9])) (L (p [0x42050a,0xee800280853f9000,0x1914be40001d004,0xf900002114fe4002,0x8e42bea00003a017,0xe400286406f90000,0xb301fe40000b807f,0x100324901be40598,0x6406f900322a01be,0x401706406f100320,0x401be400000839f9])) Z Z Z) (N (L (p [0x8305,0xbe400000106f9000,0xb87e400036417,0xf9005e0905be4000,0x7417f1003a0805b,0xc40000f817f9007c,0x405be400014017f,0x900004d05fe40001,0x3417b900004a05f6,0x400017017e900365,0x5be400014016f9])) (L (p [0xa0440102,0xac80110045bf1000,0x15cfe410280849,0x9a00022401f64000,0x633f9040a2403e,0xa8000ab00eea0012,0x1163e40000c458f,0x9000205166e40002,0xd402f900020f166e,0x400080859d900020,0x7167a400009007d9])) (L (p [0x1137,0xfe400c84406f9002,0xc0208be401084407,0xb90000ea01fe4004,0x84406f900101101b,0xe400204406f90000,0x4701fe400b04406f,0x90022033cee40005,0x1407f950420208c6,0x9401044075900001,0xa08be400015407f9])) (L (p [0x9101,0xde400031007f9000,0xc401ee400023007,0xd900013101fc5417,0x83252504205014,0x69410808085a500a,0x20ad6800a008545,0xa0028210ad6800a0,0x85359500a390156,0x800a0e42b4a500a0,0x201d6400a0640759])) (L (p [0x3a020b,0xbc80028b804f2005,0xc0224bc801700854,0xf2003c02023c800e,0x80808f2005c02023,0xc800110808f20004,0x41023c80012a408f,0x200000486be40010,0x113ef9000002527e,0x40028085af900040,0x416be40012a454f2])) Z Z Z) (N (L (p [0x8005,0xfe490081816e9000,0x21705fa400085c16,0xe9003601037a400d,0x8040ce900021505f,0xa400006ca8f90002,0x5405ea400489416f,0x900001b12be40128,0x3c17b900008505fe,0x400007817f1010a0,0x905be400f02416f1])) (L (p [0x484070c,0x38800081c5be9041,0xe0803aa81028080f,0xaa00021903ba8000,0x81c07e9000207153,0xa800081c53e90002,0x7e0af2810401c14e,0x9000218057a40008,0x6014e900340103fa,0x400d0040ee900025,0x5056a400085415e9])) (L (p [0x340e03,0xbe401383815b9001,0x20e053e400403814,0xf9001c04053e400d,0x3814f9001c0a456,0xe400003911d90000,0xe5d7e400003a21f,0x900000536fe40000,0x10dbf900000436be,0x400001cdb7900006,0xa055e40000024ff9])) (L (p [0x4001,0xfe400010007e9000,0x10001fe404c81006,0xf90000164cbe4000,0x260077900009401f,0x640004f407f9000a,0x343fe40000590ef,0x900007f01fe40001,0xfc07b9000a9201fe,0x40003d407f90000f,0x501be400005924f9])) (L (p [0x472,0xfe4000011d0f9000,0x472be400000241,0xf90000008efe4000,0xd2f900000f937,0xe400003e31f90000,0x537fe4000010dff,0x900000437be400f0,0xdc04f2003c020c3c,0x800f01404f2000a1,0xd013c800e8086cf2])) Z Z Z) (N (L (p [0x16,0x7e400020c0cf9000,0xaf05fe400010417,0xf1015e1705be4020,0x85c16f1003650033,0xe400d9340cf90036,0x4d032e400d9280cd,0x900365c033a40000,0x6c2ef9001e1705be,0x400d83c0cf900002,0xa05be400006c2af9])) (L (p [0x83,0xfe5400814051a500,0x2020c96800a17405,0x5a5002021ec69400,0x8082b4a50020201d,0x6400082014f90002,0x4057a400081014e,0x900001a00be400f0,0x40fe278120103b8,0x80008740fe2043a0,0x803b880009080fe2])) (L (p [0xfa05,0x6e40004e415e9000,0x133057c400001511,0xf9000004447e4000,0x1110f90044044fb,0xc400008949f10044,0x516bc40110105af,0x10000045cbe40000,0xd807f9001c0401be,0x40000581cf900000,0xe91fe400706014f9])) (L (p [0x2c0501,0xbe400b01006f9002,0xc33019e40000cc06,0x79002c3801be400b,0xe006b9002c3001b,0x640000c006d9002c,0x5601be400015806f,0x900003701fe40078,0x1006f900001607be,0x400280cf3b900080,0x33cbe4000058f2f9])) (L (p [0x262af90000058a7e,0x40000160bf900000,0x8873e4000011d1f9])) Z Z Z) (N (L (p [0x44c0503,0x6a800081857e9040,0xa02036a80008640c,0xea00020601fa4000,0x81854ea00020614f,0xa40420042b6a2402,0x61ab889008380ca,0xa00005401fe40000,0x9453f9001201033a,0x800000213f900002,0x501fe400009415f9])) (L (p [0x5e0101,0xfe400082007f9000,0x20801be400081007,0xf900020401be4000,0x8f007f900500101f,0xe400b00407f9002c,0x101be400005802f,0x900022601de40000,0x98077900020f01ee,0x400000d3bf900029,0x901ee4000a4807e9])) (L (p [0xa0205,0x7e400006414f9000,0x1a013e400780815,0x79000021057e4004,0x2914f900001a453,0xe4000069a4f90000,0xd1055e400054815f,0x90000be057a40000,0x68cbf900001a32be,0x400057814f900015,0xd055e40003e815f9])) (L (p [0x81701,0xbe40022f406f9012,0x60401be400e01006,0xf900001c023e4000,0x7006f90000000e3,0xe40020f006f90000,0x8f01fe401401406f,0x900500401be40000,0xcc077900003801fe,0x40000e007b900003,0x1f6400015807f9])) Z Z Z Z))
def p11u2d5 := pageBank E 8 250 50 (N (N (L (p [0x9a4a,0x5a64000b092816d,0x10000a05c05ba400,0x2697016a9000036,0x4d332e40000d928c,0xcd90000365c333a4,0x20c1cf90000,0x21805ba40000d80,0x40ee90000360108a,0xa40000020d16f900,0xa5be400000,0x1a440f100000000a,0x23e4001028805ab1])) (L (p [0x985b,0x52a40002596c14e,0x90000000f3ebe400,0x1f514f9000034,0x4f329e40000d130c,0xab90000345b32ba4,0x298f90000,0x2234bc40000000,0x292f90000000e0e3,0xe40000000286f900,0x801101ea40160a,0x82259000000013,0x4ae401e008dc04b2])) Z Z Z Z Z Z) (N (L (p [0xe801,0x33a40000ddec0ce,0x900010601033a400,0x12085c16e1006ca0,0x1033a40000dde40,0xce9006c024d032a4,0x1b009280cc90000,0x36010bba4000008a,0x816e9000036012a2,0xa4000285a816f900,0x3105005bc400028,0x13416f90000a04d0,0x5ae40002812816d9])) (L (p [0x505c19,0x19440000a008395,0x90050041c0216400,0xa008385900500a,0x1501d640000a0a80,0x6590000841801bc4,0x7030f90000,0x357a03ba4000c393,0xc147100009e4c050,0xe40002792c147900,0x984b053e400026,0x12c14b9000097500,0x53e4000b112c14f1])) Z Z Z Z Z Z) (N (L (p [0x40a35,0x1ec4000008d807b,0x900002c01072e400,0x91c07b9000034,0x108aa40002085c0,0x6f10000001c0bbe4,0x38f90000,0x50149e40000012,0xc52d900000217053,0xa40000d0040ce900,0x40a0615ea40005a,0x40ce900040a060,0x1ea40000b0040ce9])) (L (p [0x80eb,0x1f24000204c007e,0x10000003a43fe400,0x5b407f90000fe,0x501ee40003fdb00,0x7b90000ff6b01ce4,0x3fd4407990000,0xa9101de40002031,0x7a900000a8c01f,0x64014108142b1a00,0x500a0214d6400000,0xa5f5900500a390,0xad280000a0e80559])) Z Z Z Z Z Z) (N (L (p [0x2c01,0x3ba40003a0040ee,0x90000027d03ba400,0x12106014e100689e,0x1039a40000d5e00,0xee90068024c03aa4,0x1a0092c0ee90000,0x34010c3a40000d00,0x4aaa90000022a053,0xa4022008145ab100,0x40a2401e6400102,0x808599900040a071,0x66a40005a8040ee9])) (L (p [0x2c030,0x1b4400019958067,0x90000705601be400,0x1c15806b9000060,0x5601b640000b2c80,0x6f90000ad3b01be4,0x5915806f90000,0xf0e3e40000007,0xf2f90000014701b,0xe40000290007b900,0x800401ba400002,0x90007a9000081460,0x1ba4000203cc0769])) Z Z Z Z Z Z) (N (L (p [0x2c01,0x7ae40000280d3bb,0x9000000164ebe400,0xc0007b900040a,0x9201ea400000a440,0x7690000028c01f24,0x142e814051aa004,0xa020ac280000a17,0x42b4aa0040a0201c,0x6401400864065900,0x5828010116401400,0x8f40719005002150,0x1d240010281c07a9])) (L (p [0x3860,0x1b640000018006d,0x90000001c313e400,0x70c479000000,0x1c3dae400000070c,0xf90000001c30364,0x6b0e007b90000,0xb201fe40000295,0x806f90000700401a,0xe4000c30cc067100,0x6638018e40166b,0xe006b9000066300,0x19640001c0c00699])) Z Z Z Z Z Z) (N (L (p [0x43a08,0x1bc40010281006b,0x90004084701ae402,0x80081406b9000000,0x6401fe4000008e00,0x7b90058020501ae4,0x161980406790000,0x6601019e40000b19,0x6f90000006401b,0xe4016008e006b900,0x58023001b6400000,0x8c006d900044c050,0x1ce4000008dc07b9])) (L (p [0x9,0x1d3e40000287406f,0x10000003a043e400,0xe8d806f100003a,0x1701bc40000f0100,0x6f100003a0401bc4,0x1ec07b90000,0x90e3e40000002,0x38f90000840401b,0xc40002081006f100,0xf60401ae40000e,0x1880679000000620,0x19e40000e1ec06b9])) Z Z Z Z Z Z) (N (L (p [0x580238,0x12e4016008c004d,0x900002c010cbe400,0x2e81407b9000002,0x4901ee4001028540,0x7a900003c0101fc4,0x9008dc06b90078,0x120101bc40000081,0x407b90024020501a,0xe40011881406b900,0x23a01ee400102,0x82006b90000021d0,0x1fc4001040d806b9])) (L (p [0x5c04,0x1bc40000006438f,0x90001520401bc400,0x1070c479000004,0x1c3dae400001070c,0xd90059ac38012e4,0xb2c804f90000,0x3d0e3e4000000e,0x82bf90001522a01b,0xc40000007054f900,0x3c3701bc40000f,0x6006f100003c050,0x1bc4000004f007f9])) Z Z Z Z Z Z) (N (L (p [0x780205,0x12c80010287404b,0x200043a021b2c800,0x1028b804b200045c,0x224ac8001028085,0xab900040a0215ce4,0x2e8142baa0000,0x23a016e40010286,0x406b90000022e01f,0xc40010c92406b900,0x45c1901bc401600,0x81404b9005866010,0x11e40000b19004f9])) (L (p [0x7f3e4,0x1f0f90000,0x33be40000000,0x290f900000069013,0xe40001081453b900,0xa2e01bc400000,0xe832f900005c490,0x1bc4000170a806f1])) Z Z Z Z Z Z))
def p11u2d6 := pageBank E 7 36 50 (N (L (p [0x780237,0x1ac401e0081406b,0x100040a1d01ac400,0x10e8d806b1000066,0x64019e4000325d00,0x6790000c95601b64,0x320e006b900cc,0x23001964000320c,0x6d90050ba050ac,0x28014008e80519a0,0x40a1501c2400011,0x4d2b1000000203,0x3bc4000009a440b1])) (L (p [0xf7,0xe3c4000003d838f,0x1001480f301ca400,0x5203ac0789000004,0x1ca516401401070f,0x6190000283a0ad64,0x88cef10000,0x17f2e40000000,0x5f0b90000000133a,0xa4000009a404b900,0x40a2e01ac400000,0x8e832b900045c490,0x1ac4000008e82ba9])) (L (p [0x233be400001,0x3dc3871000004f60,0xe344000311800659])) Z Z Z Z Z)
def p11u2d7 := pageBank E 6 5 41 (L (p [0x1,0x53c3851000404675,0x4d0023a0ac240220,0x99d42000880cea1]))
namespace Cp10u3d6
def R := chunk B p10u3d6 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d6 i n := chunkSafe noNext ok
theorem a0 : R 0 2 0x121710f9d2 = true := by decide +kernel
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
theorem a0 : Q 0 [0x4104104360820,0xa0d8208208208300,0x21b04105004101af,0x487102080c104104,0x10082082080c1401,0x414082810410410,0x410406082080c140,0x104140820152493d,0x9541249ac00418fa,0xa09b102000122700,0x8510041041041,0x418082030410d82,0x82031280c104105,0x41c1b062941041,0x182082082802082,0x820c0410d820824,0x30a80c10710c18bd] := by decide +kernel
theorem a1 : Q 8 [0x10,0xc539138a4822adb,0x2db0801d01041041,0x1410410410410410,0x4905248089549082,0x8382144808095824,0x53913c80c0640648,0xa4c08305149428a2,0x8228a28a20045808,0x20820820830021b0,0x410410500c104360,0x820c0c4a3b0415a2] := by decide +kernel
theorem a2 : Q 16 [0x1044,0xe01e02004fe13ed7,0xdb89807ace67001d,0xa7ee0e07447ee00,0xe924861d0dfa878d,0xb803d1790382f820,0x8208208208209208,0x20c0410410410410,0x4104140c492426c0,0xe090116384808095] := by decide +kernel
theorem a3 : R 24 7 (p [0x54c905,0xfdd204104104104,0x104104140820a884,0x4902082082082082,0x8209208209321fb,0x829208100f1889c2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk B p10u3d4 p10u3d5 31 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem a0 : Q 0 [0x1385c2,0xe170bae54dc2d385,0x770ba9151caea332,0x7124dec5c4a24aa2,0x8a3b218a28b4fa28,0xa2b388a88a8924e4,0x4255d8d8493cb04,0xa3092752493a9170,0x15184aa082a08002,0x820821b04105020,0x82082082802080d0,0x18208ed26603e94,0xc1662fe94fd2990c,0xb5e9158208208208,0x6d001820820820a0,0x86c10411da0c820,0xa0603e94ed317f4a,0x7e94c8632f48ac14,0x104005ee535998b,0x94ca632eb34021bf,0x8079e7edccea1e67,0x331478000b042043,0x9e845d1ed0ebe3da,0x3da158a2e244160a,0x281491cf375648c3,0x93ab2475c9d592e3] := by decide +kernel
theorem a1 : Q 8 [0xd86dd0d8efc61b1,0xd86e14586c76c8ec,0x363b0de288efc6e8,0xedd85d1d8ee119b6,0xf1852c85a564030d,0xe5a9c7217657bcb3,0x28c7965a94a8aea1,0x75399ded33bdb232,0xe6733b6404d2e5a1,0x41d125bf605661b,0x324ce432317a2001,0x90190086e8038018,0xacba82642ac8cc00,0xc8018ac841321504,0x304324941521d175,0x148683600680ba8b,0x4a4522a1490b0d38,0x86ecad00f2cea561,0x19a42c2b42807968,0x52a4ec43511f9675,0x28f8ba8a3bc85d45,0xc706f06f23913402,0x59c09a9b04535d25,0x25d0226098f9209,0xc920821820062a4,0x1264054104525024,0x934f04104944ba92,0x6c869b0ff67521a6,0xd9a594da6d369b4d,0xa6cc69b4df8d369b,0x4dced919b6d369ba,0x5169b31d28b4db2e,0x90d37e36536cd2ca,0x6d369b4da6d3663e,0x537e34da6d374a2d,0x369b4dc2336d98e9] := by decide +kernel
theorem a2 : Q 16 [0x6d711,0x3e169c2bb85c2a39,0x5058ccdc2e170b85,0x584cdc69bcb171a,0x89aa8a28a28a0b05,0x8a28a0b058a88a8a,0x1014fb5acd6713b,0xdccc51d24904ca09,0x140821b050516150,0x488282868a6e4924,0x9148164808206ba0,0x20a6cd049800a90,0x42d202a29a8da41a,0xa86a35d48141b04,0x48acb22904e8043,0x60101820dac15a2b,0xc104141140248248,0x81ea48137a2524ea,0x40360361d0d80780,0x18e400f02d06d06c,0xc3200c90568e43,0xa33aea09d1ebb3b1,0x5d082747a86a7529,0xd4ea5a9b45b56a50,0xf2d4a572cb06d44,0x3e5914c7fa9d836e,0xcad10f2c8af699d8,0xbaa0dedb5d2e0de2,0x1e473a1b0d8ef068,0x8ef161b1d86c6688,0xcdb63b0d8ec363b0,0xde21b0986c768c2e,0x8ec770a2c778c28b] := by decide +kernel
theorem a3 : Q 24 [0x5c6be092,0x4114124904924943,0xf29f34e66cc39a73,0x3661cd1d73596082,0x820820820820822,0x8313fe44e427c898,0x3130523c91470410,0x4104104104104985,0x3f0e7213e32c1398,0x291e6b2e4924b141,0x24910117a0457620,0x41d88ea0c165b740,0x1dd177a4a6e9ee49,0x14a04964910124b1,0x62041de8208e807d,0xa5b77e6e9ce929ba,0x7b8a090022714fb5,0x8afb71301729cce0,0x40ded69900be42ae,0x91138640640740ac,0xba82642ac8cc0000,0x6036d8a1001a6650,0xd3504887450800d,0x232a0282c5a52291] := by decide +kernel
theorem a4 : Q 32 [0x92410488208,0x6d005414d5a10802,0xa1b9049102948902,0xb2007d040d741ac8,0x34105366824c3432,0xd4c834db980a9a2,0x9a81ae9a0a86a35d,0x4810410410500182,0x820820a0410d820,0x83ea0e820a062d4e,0x7696ed39ea53b475,0xf915801d18209d00,0x24824421da41248a,0x4b54c7b5976b2f54,0xc7b475f965820820,0x3041041041041041,0x18280208a2c1778,0x98f131e0bb8298e0,0x8eb922ee08208208,0x2080c10410410410,0x1828104104187387,0x3898f0e60c4c11d7,0x26e62e040a092282,0x28b81145253fcd89,0x9309e49279313252,0x3c924f0410410410,0x410412625bc39c4c,0x787304e608eb9acb] := by decide +kernel
theorem a5 : Q 40 [0x60301e0c06,0x1bc5a21b018cd119,0xb6c06030d81b86c0,0x72a2130186c070a2,0xc061b661d6584060,0x301e0c07a80c3603,0x8516030180c3605e,0x1b01ca886fc6e86c,0x73b6466db0dbb0e,0xb2c20c4483130633,0xc15112e9f0944a01,0xf0501b8212212410,0x4e84c80436810d82,0x682b4a7820820248,0x8491025356413a6a,0x2524ea4492056412,0xa02f04204ba01a6,0x82692090c820864a,0x6412990150492182,0x292812e924caf820,0x824a25d480010102,0xa002080c11007c24,0x600b2012303a0882,0xae80412400c92742,0x4410436802a20820,0xa82e412440a5200,0x180f0686742043,0x4eca021920a116a1,0x9d0810d332a09d18,0xe49d40ba409d3a9d] := by decide +kernel
theorem a6 : Q 48 [0x1003040088011404,0x1e80406010d82080,0x7020820008201230,0x3a108204000e8019,0x80182808150000,0x440010030410d040,0x2460741049109041,0x420010030400c00,0x1100320228201730,0x7a082010080c021b,0x1410410044008b20,0x1230523000220004,0xc1003039019410,0x9982500a0040414,0x44086c024314104,0x142a012305230008,0x2814086c023b2414,0x86c023b04149043,0x84210c32499081,0x685412e4005a4006,0x762d0031480c11c,0xef02c06d06c10c0,0x1241722d4ec3b50,0x82a418d3a905c805,0xd204e92a752b954a,0x70084210041c904,0x3023b00a6c905021,0xb00a6c1070c92742,0x5a1504990016900,0x290034ec38161054,0x89400c26d04904c8,0xb53a1b03f09bda80,0xda0d821a75209900,0xba409d254a6532a9] := by decide +kernel
theorem a7 : Q 56 [0x4c67cc0af1646,0xc2b9a69b0d421aac,0xf01372360bcd34d3,0x559cd901a69a68f3,0x8076371b0c727b21,0x8e48050989ecf645,0x67921304903f6484,0xd3ec21fb2133d803,0x818244f44a486400,0x1d09d082442ac8cc,0xc81420990a8043,0x24941221514521a0,0x9195015916548a45,0x24808bd4810545b2,0xc867625520af633b,0xd82000010000208,0x5473e9ebd76d3d79,0x3134b35330008000,0x1044a2174ceea0bd,0x1939a7357b4b0e28,0xb89028a2a0451602,0x4a0cd1672413c916,0x72459c91d725c648,0x278a4ab38a4da292,0x292284c914264ab3,0x8a6ab39a48a49a49,0xa4c0c26492492484,0xc90984c924977d25,0xd2192492484c9c49] := by decide +kernel
theorem a8 : Q 64 [0x24009089,0x4f2ea53d42ba659a,0x7357b55ae2e35f10,0x924120924124924a,0x1f90b9a833479cd4,0xa734e66b8cdd5924,0xc249481b318e2272,0x2419d02598498e02,0x4e44da49249209f2,0x442504b24e26900e,0xc912cacca259361a,0x6386939134825924,0x17e46792a13ec272,0x2692492495679202,0x49c4d201d89c4c31,0xc8639015e482c063,0x8038639206639208,0x6389b31c31c90c64,0xd3e89626cc6f3905,0x863803818144b036,0x630ff0631694b34a,0x944d36ee565994ad,0x23354a3568575966,0x52a484d60deab24e,0xd2484d6599271db4,0xa1bc8e46919924cc,0x638b226924d86928,0x427d24127124a539,0x24924ab3c90124e2,0x6900ec4e24905f98,0xc711a81ac9a6e152,0x6b30df60269a69a,0x69aacf2451094d34,0x5dcd00e48d652359] := by decide +kernel
theorem a9 : Q 72 [0x124562,0x824920020c62820c,0x40843029047e4b7c,0x9cf969d253e4f724,0x664f628245648008,0x31454304188100a5,0x7c96f965f2e3a4a,0x7cead4292161a73a,0xb2cea56119a42ac8,0x61bcb4389ab2bde,0x5915e8ab214162e3,0xb6465c8e4440ac00,0x49001200ac142154,0xfa41a06742ee48b,0xba88f5ab900102b0,0x92401582842a037,0x54ce966a9649cd2c,0xd1ec5c0404920515,0x2c8514f9c979f36d,0x64a539327e4c4c9a,0x9f24b5c104155f7f,0x78982fc4e2713a87,0x1470410410410410,0x410402a1ce02bc39,0x8296e09cc11d742b] := by decide +kernel
theorem a10 : Q 80 [0xa2e4052411,0x4514515128336964,0xf6c91672515c9d59,0x2e317202e2451451,0x512f6e6b4c96b725,0x9bc94572561c9699,0x209209c683912812,0x89b8904924945704,0x144c209464c09150,0x24915f2521452522,0x4a449c9025127020,0x9a092515d1308c0c,0x98122a048a90a28a,0x912523b2433b9498,0x64082b22ba169081,0x3421b25b648e48a4,0x82492252cf6f99df,0x5039acbc8af961d3,0x2c9cb2369424319b,0x908026e375469a6,0xcc10371b4ec90ba1,0x5910001480209402,0x80c004409214412,0xa0088805cc129b80] := by decide +kernel
theorem a11 : Q 88 [0x41041041041041,0x2625f8282e0a0c14,0x182830473cd69820,0x820820820820824c,0x2a705b1c16982830,0x5060a439ad31455d,0x241249241249051,0x263e54e6b679a833,0x5066b679a39e6b4d,0x324aa2082072170,0x20ada840b5104104,0x1240bc9249205a50,0xa40ad9048c92c410,0xb1f5a100188206bf,0x90a9249229097e07,0x498642824822ac8a,0xe08285a46e70c964,0x3722e436f5e4b6cb,0x9c99c9137a427b5f,0x6e2763eb3998a382,0x924b24164b6ef76f,0x1cc5a5e457c7b42b] := by decide +kernel
theorem a12 : Q 96 [0x1,0xb5d49c2d385770b8,0x5472ba8ccdc2e170,0xb8505e549c4937b1,0x712892a8a28ec862,0x8a2d3e8a28ace22a,0x22a249390109549d,0xb1b09c4e17015184,0xaa4937b04a301054,0x1000410410410414,0x820820a00304360,0x820a04105959d8b5,0x2dda83b4a7aa0ed1,0xcf75c60820304104,0x104060a008208281,0x41050282e0fcc1f,0x98282e0a0b8239eb,0xe608208203041040,0x60a0410410410410,0x410410505c141828,0x305060dac11cf573,0xd81181d812760761,0x563c56c736d62fcc,0x5b58a90fbe608208,0x2082082082083818,0xb1e0b63836b06d60,0xdac1487d73000c90,0x488433a104c8c3b0,0x82446496ad3b505e,0xd417d5a768e7bad3] := by decide +kernel
theorem a13 : Q 104 [0x190007426420,0x910ab23300361d19,0x6d04cca06482447,0xa284132314323a54,0x8a4524a209242a58,0x69f5af1c792a3f94,0x7f0f3e2d78ac9ec9,0x8c58a2249220208b,0x1822c60883ad384b,0x6e9cdd29c22b74f6,0x8208208a0820820,0x820920a5f820de0a,0xc14182830473c97,0x18a2e144249828a0,0x5264bcd41930be4b,0x4c995f26f64d7f82,0x4837829bf91a48a6,0xc2f9a0b538268269,0xad4e68208269b0d3,0x4d249360bc1a4886,0x9a6accd24924d170,0xa26151228a281492,0x1f35064c179264e4,0xb37937b2561c5c37,0xe212492492292482,0x452455c87cd419ab,0x3369669ccd159a7b] := by decide +kernel
theorem a14 : Q 112 [0x8ec10,0x4860824304104360,0x86c10d8ed17a91d8,0x2430418190c10410,0x4363b808ec106f04,0x10411d8203141041,0x407031411d821b0,0x4363b6dc16622d20,0xe1d8228b86472d4e,0x476083f83856a70,0x41041c28ab65a94d,0xfc489b6a76db6048,0x608a0e04860e141d,0xc10414086c644526,0xab6581790c96433,0xbb6087136d6a599d,0xb247275534aa561e,0x7599596452b48cd5,0xa8d5ad596652bb55,0x837aac93b4930beb,0x2c8938eda50de472,0x348cc11d82090c10,0x48608208208ee605,0x82430418190c1041,0x4363bd08ec16a70,0x4104104504104101,0xc0c504760823b82c,0x94507f141c430520,0x6ba69a09a43061a6,0x9a69b9035d151a6b,0x5382082810d9a6fc,0xd0221a91aee46a77,0x353e141df0b4e170,0xb8162e058aacf858,0x184f0bb5a0b1702c,0xd6a7345c29a29a28,0xa2b388ac8ec51416,0x28a2e2282290c114,0x5428b85d4d045048,0x628a4ab38208208a,0x68149828a28a28b4,0xb105145d45145145] := by decide +kernel
theorem a15 : Q 120 [0x20820820820a0410,0x653c1857065dc14b,0x70423c1ad74cb041,0x4181c0d25c10410,0x486090c078860820,0x820820830836e548,0x2082090c11d80f10,0xc1041048608ec121,0x8243da7bbda57724,0x5648b18249220208,0x22c60884aea0e12d,0xba07ee94e165bbab,0x9000008ac9005624,0x10897cd043af9a81,0xfc73510e8f720004,0x822b00562c108120,0xd0f3a4a7405fa97d,0xf3ad58208261eff,0xe0ff6b89daed73ce,0x28e92c2839209407,0x3bedde398bbbdbb,0xc39e85692511292c,0x7ce92252c68fad7a,0x966c4f193e827d33] := by decide +kernel
theorem a16 : Q 128 [0x1,0xaf9af92492492482,0x493fb27124d3fac7,0x9b2ce6c3f9a49e6b,0x4f9b2fe4bc7a413e,0xb7ed65a944ad4ad4,0xa27f6b2d4adb53b5,0x3af7ca9c16bef78e,0x53e0bb1705977d22,0x8e08208208208209,0xd36490c1041041c,0xd820830828924de0,0x82082090c86490c1,0x410486432486082,0x4304864933d27d85,0x7608208208208248,0x208297e0c2f832de,0xcaf8212e0d7f92d,0x3041041041073608,0x308208208ec10411,0xd82082090c105124,0xd041041041041041,0x9122082082082082,0x90c10182082084b,0x820830828926820c,0xe0608208ec06490,0xc104104360324860,0x824304864933d27d,0x85760820e6c10410,0x41063609a12e0820,0xc0c14d820a6d366a,0x6c105360820829b0,0x53669b9b04104360,0x3353608209a6c34c,0x6082082083038182,0x8243018a4304104,0x10423c1041841e45,0xc082082090c10182,0x821b018a4304121,0x82431459e8bedabb] := by decide +kernel
theorem a17 : Q 136 [0x411d8,0x29b041060608208e,0xc078760820820820,0x821b043790208208,0x2430407886082082,0x1b04778760821b04,0x77b4c7630b6c1048,0x6082083030410410,0x410486082086c104,0x11a70410d8388608,0x20820820da14e082,0x820820821b04106,0x4d6820c0c10d8208,0x2082086c07836082,0x821b0410d8ef06c,0x107d60820821b043,0x7966c104113f0704,0x782083b4d2820824,0x3041041041218203,0xc430410476082082,0x86c14de40830304,0x1047603c43041041,0xd823bc430410d82,0x43da7bbd87068192,0x588240857820a408,0x6c24429d68429104,0x6bf9249248ec13e1,0x13783812a72e729f,0xaf2f7599778ad20,0x5246beb7ed215749,0x6847ce5fbe77ae9f,0xf9a7f2cba147411a,0xf84f8aba2a79ff42,0x729f0a769f2ef147] := by decide +kernel
theorem a18 : Q 144 [0xd,0x120b78089e46ed65,0xb8986397bace6602,0x200490009bc23e71,0xbf579ea11d76d7cc,0x93e26966a668404d,0xe16e37f26f6bed8a,0x3c4c2fd673324904,0xa28924926f26f145,0x14514f9c9a77a47b,0x59271e4c3f9249e4,0x8f3925ae1d01d0a9,0xa90a90005b847ce,0x10142640a7ce104a,0x9937f9dae9ed927c,0x4e959d3333413412,0x4dcd926826920924,0x8ab922c24504924a,0x249249e5a0492492,0x49208208ec104104,0x1041041f5820d208,0x2082082086c10410,0x476083c8a2820820,0x8322641060608208,0x2082082083a82082,0x820820820820820,0x86c10417b020c9a1] := by decide +kernel
theorem a19 : Q 152 [0x28b89028a,0x8ba0a05109419a1,0xae48c3928ae48b39,0x3ab25c62e1bf0492,0x4924e2412091578d,0x9ad9e6accdbff34e,0x669ecd69a0649620,0x833d6846081c0e05,0x21b0ad0a208c7f2,0x492491931c0cc30c,0xb2cb0330c0914906,0x91960436902c03b6,0xcb3bb42903855d3f,0xff6d09dfdc33c53e,0x1c51d0219e0a512,0x31f0820bf4920502,0x966d607205448209,0x432482e5a1fa092,0x4000024205400410,0x18220018e1009981,0x50bf09180884de80] := by decide +kernel
theorem a20 : Q 160 [0x2913c4ac10,0x9909848249909d04,0x2519c53cdf99bdb3,0x6e668bb9a22e69bf,0x921bf9646d281ac9,0xb218cd84840d64d0,0x4dc8da4d34d98206,0xb26e36900ec91ac9,0xba946b294c283824,0x1280ac0efbb7815c,0x5117c22f845d0ac1,0x182090c10476082,0x820820820a00820,0x828760820e1d8297,0xad384b7e9cfd2990,0xcf70b4c104104104,0x10410490412625f8,0x230e0d2c11670435,0xc1d59ae314525014,0x5141145164045241,0xbcd18727b6482792,0x30e48c392e304104,0x10410410486080c9,0x21a6c10410435c10,0x4184144934106070,0x3041047603248608,0x20821b0192430412,0x1824324264cf49f6,0x15d939204a24e041,0x34120924fed13081,0x64981249978a8124,0xfec5485145489291] := by decide +kernel
theorem a21 : Q 168 [0xc9137a427b5,0xf6e261deb3998a38,0x4c3c00cfb586f87,0x7c4ef73314714c3d,0x109549244249009,0x44913225500c7c69,0xcdf99b73345dcdbd,0x9a7b356608208208,0x208281041054ddc1,0x1794b896e0873827,0xbc2b040100116000,0xb76845d22ba39e0,0xe747b42b171af824,0x924124824124a1f8,0x9f9a833479cdc073,0x661cdd59acb49048,0x95a2bd225259edf7,0xcf76cd89e827d33d,0xf3d1630f227ed83f,0xf6c17c37d67db147] := by decide +kernel
theorem a22 : Q 176 [0x2492070349792,0x421ef60f55924932,0x10cb649087bd8315,0x642486e8f60ef61e,0xc218f743eaec1041,0x1d82082082876082,0x304104105004760,0x8208208a3b052f50,0x7696fd6590ca643d,0x5f2cb04104104181,0xc0c10412180c5218,0x20820821ce0820c2,0xf22e04104104860,0x80c92190c1064aa8,0xa430412182431751,0x67a2fb0aef648647,0x2930c2997a0415bf,0x685846868c0a1b7e,0xf25b64ce48a49041,0x220821b050505356,0x5a100a0a1a09b924,0x9265244104104104,0x1041040608287608,0x20828104141823ce,0xcbb822ee08f383a,0xb42ee08208208208,0x2080c1050ec10410,0x5020833e716725bc,0x13982b304f6be62e,0x41124a145428b15e,0xb138ce6dac938f24,0x93c9a9f24b5c924f] := by decide +kernel
theorem a23 : R 184 6 (p [0xc0a461e046ed6,0x5b8987bace66b304,0x1041041041041041,0x41429041041041c,0x3b052f5060b2dfa7,0x32194c867b05813a,0x52c9048ad24b104,0x3bd684291040d7f,0x7b8492499491512,0x534992087a122082,0x1b05051040141440,0x8b92492652464927,0xb2a824935800831f,0x541362040294182c,0xb749cc162ba4a749,0xec10477a03869965,0x9680e1a120d248b9,0x61ea40bdb6c9dda1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23))))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk B p10u3d3 p10u3d4 190 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem a0 : Q 0 [0x9,0x8c927b24bec8e2a3,0xd8249319318a8b04,0x91d92c549244145f,0x4417515908c54475,0x82ee9b1d27ab74d9,0xeeeac9667f75c6ad,0x4ad5ad1752b18d64,0x91ab52b7ed644a57,0x528909a256869596,0xc0b73bb39cd8e0b4,0x43a4d30e0b3e782c,0xf9e0bb99385c2e17,0x5ca8b8dc2d385770,0xa8fabbca8ba92712,0x4801c9449545c2e3,0xe8a28a28a88b284d,0x2fe4b99eaf561336,0x784e66139984dc68,0xe3ee3ee30aef1771,0x31e26331c28f263f,0x7d77d77d859a99ec,0xd8ec33dd6cd9f5b3,0x47b0cf75b15924e4,0x4466c6c249e5884,0xaa493a9249d48251,0x995174821aa8f11a,0x5fcdd59b3334d9e6,0xcccd999ae3dae38f,0xe169c2bb8547d5de,0x545c6e170b85c6e3,0x4de59a89aa8b8514,0x514514544594cae7,0xe7259b1ccae7b259,0xb3c9668f259ec962,0xb2400e2920b149e5,0x8a4f22926314914d,0x149e58a68a6f2cd2,0x452499490992484c,0x9259099249249249,0x3ab60b9ecd8e9333,0xfa4f5693367a4f56,0x9371c56455519c56,0x2b24b018e09158ac,0x5648a093192a843a,0x118aca62a4084810,0x44582e89b1d1d5a3,0xab499b3ed33fa2e3] := by decide +kernel
theorem a1 : Q 8 [0xc8020088,0x880148a6888d4123,0x628088fce940e8f,0x6941e8f623347a3d,0xa158942a1d0484e8,0x402ac8cc2a390ad0,0xa5087a4e2254ea23,0x30aab42669409003,0x8412b4d8e6b3dda8,0x77b4f7ab367db33b,0x6e6390390aab42b4,0x2b4001d00170b961,0x242742a42a4204f,0x2c2095acff99a5fe,0xdeddb333e7a61ed9,0x9da63f188545a10d,0x68400f082f42bb9c,0x646315cb3530aab4,0x605a5cda82e4218c,0x632e523d9b1cd687,0x7359ecd66cf519ec,0xd73335dce4b22b28,0xce2b24c609609223,0x31882a24567b3192,0xa843a118ac8809a0,0x82327e764d8ec9ec,0xd67b64d9e6b347b2,0x2b0e80c80e856852,0x840054d0b9081213,0xa1524a6690813cb0,0x8256aa3cd697fb7b,0x76ccddce6cfb6676,0x98fc982e3002e90b,0x4486e30d039351b3,0x186cc41ae9a3186a,0x369029a6a34de584,0xf67e711a81c4687,0x7119ec46a0f119ec,0x4733118ac3a03207,0x2c20078528400547,0x20d081a17217ec26,0x6d081bcb35048f67,0xe7359b1cd660f359,0xef566cf359ecd62b] := by decide +kernel
theorem a2 : Q 16 [0x1,0x24924b0092454491,0xd00bc924b24a3080,0xe3e0407e70a0707b,0x7b0a0f07b999a3c,0xac4004019131910,0x111100208854123,0x62808951e940e8f,0x6941e8f649a3d1ed,0xae492caeb117b07,0x3248ccb44404117b,0x3b03b255ec2bb9e,0x8767a221ca81cf67,0xbe541fc9ef93479e,0xcf7c8ae7b22b88ce,0x2b1d91582d824962,0xb0c72450498c9542,0x1d08c5618e0a4084,0xc104b4fceab503aa,0xcf6ab3daad41f69a,0x3d562b4b21694959,0x72c85d9003f328c7,0x965a94ae42fa8567,0xd5daf45d4ed99d88,0x2cd8e7b3d82d30e1,0x33d82cd1e0b3d82c,0x572cbecb8caccace,0x2ccb0a2ccaecb0ae,0xfd77d671859a9bcc,0xd8ec33deacd9ef33,0x47b0cf6f315c31c8,0xa98c67159ec86382,0x5824962b1d922024,0xc64aa10e8462b3d8,0xa90213041393f39a,0xcd8fc9ef93df26cf,0xb4c1fc8af6c808cc,0xcb43224b7ec4de9b,0x324c8c8c58e420a7,0xe714d8e29ec46987,0x14f62983c53d8a2b] := by decide +kernel
theorem a3 : Q 24 [0x720000,0x30035c8a820e801d,0x334209d0006eb6,0xc3a894123e854923,0xb41b00344a7494ad,0x32394ca76bd1ed59,0xa4ca76a1ded59c92,0x4c61b0183b924b20,0x324c669203263609,0x4189b8083f782984,0x7829829c34788c5,0x70c1e1d003009082,0x7400180180ad087a,0x83aad00341b00341,0x48ca827494ad299,0xad676aced5994ca7,0x6a1ded598b400c04,0x35a105c856801e1d,0xa1da0d80da1920b9,0xc505c8cb94b948a6,0x5335accd6b33594d,0x46b335a1dcd6b305,0xd04101820304106d,0x410602e820a2082,0x823b4006080c121,0x821b0406086c101a,0x843a082082a50082,0x8180da7ef3594ed2,0x9daf272994ed347d,0xa2b2410521683410,0x40e41a082810d8c8,0x820a06bba0350353,0xa694cfde232988d6,0x6235988ca6232988,0xcd1e235983682082,0xda0821b04060830,0x1a410410410d8203,0x41c0820a2086c10,0x1820ef502080f124,0x30436080f529d808,0x2cfde532982de8e9,0x32982ca60b3e782c,0x5690bb2cb5280696,0xa764ee54e9500e96,0xde5964ee9500f0a2,0x8ef1db4b8374b6c1,0x6535194c1680f099,0x4c167cf058ac1653] := by decide +kernel
theorem a4 : Q 32 [0xc063b0186,0xc06db8406db0180c,0x77e30186c0670784,0x6db0d86c3603a5d,0xd80e91dca1b7594,0xdd65359a03ca653c,0x59a3e562b4d8ec86,0x3b21f8c76431dd23,0xb4d8ed363b218eed,0xe48643c1d243c190,0xc86607a486607f48,0x65329acd01e61f29,0x987ca66873e7e8c5,0x61d000600602b420,0x83a1d00300d08274,0x7406db0eaa400d0,0x6c00d0412328413a,0x4a56991cd653b567,0x6bc9ca653b50ef6a,0xcc10410410436082,0x82082080c104105,0xd80820821b0410d8,0x20c00f82082916f1,0xd9f0a70eff0a70a7,0xa609a3d662b0476,0x823b041218208ec,0x87e3040608208208,0xc06db041018a082,0x821b05d04134d04,0x1018a0821b04062d,0x2282e03eab1fd29a,0xcd01fe94fd2990cd,0x1e4b598243041018,0xedb6080c17410406,0x820c05d0436080c,0x14d8208208281047,0x6086c10d82035484,0x414d8208303a0828,0x180da7efa194e867,0x7fa19dfe8653e19a,0x3ed15ed722df0a03,0xa7078062bb85c2e0,0x59b851de018b85c2,0xeb8d01dadbc89b85,0xc69a28ec51d8a1b1,0x40628a2b228a2e6c,0xfde4b29983cefe4b,0xbd92ca64b34792d6,0x69642d2b2403c721,0x765973b149bcb2d4,0xa018ba9da9d8e21d,0x2607db638774e2c1,0x65351a03c1653099,0x4c1668f058ac1653] := by decide +kernel
theorem a5 : Q 40 [0x46292088f860,0xc11d0e1a81bce46d,0xa68b13054ef0d06a,0x41869b7b46da6e4,0x9a9b0454dc34c66,0x8a0b24544da69a05,0x7c4ea8db4d358af0,0x14d8209a0a6c1bcc,0x86831e36d4b6cb93,0x4dcdb2cb67979b2e,0xbceb604f65b61379,0xd6e966979b23379e,0x4f965d89b2db25b3,0x4b34bcd919f25f76,0x5769349d2cd2bbe5,0x80e13e9ba687a716,0xee0e97697984f474,0xa2e945c2b386d842,0x72bd1eb2bad811e1,0x6deb0eb2b84672bc,0x9db092e1d4a70b6f,0x587565c23349da0b,0xf1dad87d6105aeed,0x50b84fa76981f5a4,0x17d309cef5c5eb8b,0xd517aa2cd3450770,0xc18a8710379c8db4,0x51446088e1a0d408,0x30d36f68db4dc813,0x53668a0b8698cd14,0x1648a89b4d3542f8,0x9059a6b01cd34a70,0x14d8209a0a6c1bcc,0x86831e36d4b6cb93,0x4d01b82c07fae6f5,0x9e8f509d6f509ea,0x135dea33e9e4c06e,0xa325ea4b5184f525,0x8ad46334982d2693,0xbd84c16935da4d03,0xe1309981cd0e1309,0x84f4661f0984c26f,0x39d84d16134580db,0x60301b6c063b0178,0xc36030180c76030,0xd80e16d80e974360,0x3a5d0d80e9d650db,0xad66eb477acd01e5,0x3477e2d0ef2b598e,0x4001801badb01156,0x841d4c8743a00600,0x7c209d01d01b6c3,0xaa900341b0034104,0x8ca104e9295a6472,0x994ed59da80f2994,0xed43bdab3e5d2180,0x9c76431d90c774b2,0x9bf18ed363b218ee,0xde4866072190c864,0x321da60721fa4329,0xa3bd6680f30faccc,0x3e8ef343a1df46b3] := by decide +kernel
theorem a6 : Q 48 [0x90bb2cb52954b,0x53b32b2772295a46,0x7964ee5914a8aea1,0xde176588ef2391a4,0x660b41a8ce2e0b2d,0x84d15e0b2982cf60,0xb337838760ec2c17,0x1990c8e5ad041c08,0xef023bb583854f3c,0x436083811d8c8c5,0xaf68585642e82e2b,0x422e42c2b027f0ba,0xad6a05e618d93097,0x6b52db2476cde21e,0x218a4bc3b24169b3,0x43e4d8a0b2594f4a,0x3ba98a9bc9b14164,0x3353e4416bb17122,0x8beebd8b85a72cdc,0x505e518a0bd28b85,0x5e44505eb49f6d2,0x9e3192282c5a45e4,0x160971416282c160,0x8f17d14c6282d9a9,0x8a0b0594c5a45b45,0x58a0b14170aec50,0x582c0ee8a2d16087,0x45b68a2d175a68ea,0x8b79c28c28b44668,0xbc9a2db4516edad1,0xc1ebd344ccf0e2d1,0xc1b2ca8cd70a30a2,0xd15ff92dd8518516,0xecee166145eac385,0x170a2e195caed842,0x66df87595bcc0ff0,0xb6f587595c23395e,0x4cd7092e1d5870b6,0xf587561c23305da0,0xbf1dad7fd6105aee,0xd59b84ca76981f5a,0x416d309cef5c5eb8,0xbd517aa2c1148608,0xa2e8bd880ac8b850,0x582088c114121e17,0x514929c047608228,0x24302b3b4c2ded13,0x4e1708e0a05360b8,0xed48b90b0ecb3714,0x5d45157ff20a3114,0x505a428a2a645140,0xdf0cae1cdc3a81de,0x1d5e70eb0eabb846,0x6c3c99ae125c3ac2,0xdb333eb0eac32ff8,0x1bd46a335def5854,0x6bb359ebc966bd69,0x25b8c973bd75d516,0xebd517aa2cd14909,0x8a3b24262e248a48,0x4c5649098b088c52,0x4860b3438a3b2687,0x694c5c49141649ac,0x5642606727516109,0x817cde18bc336866,0xdec914d359aa1725,0x4669ac90984ca64f,0xa9b9d92432486484,0xd368af25d09bcc9f,0x49f4909bb3b24161,0x32993493493a93a9,0x20ba5e6484c2603f] := by decide +kernel
theorem a7 : Q 56 [0x1d00008cae14a,0x100a854034208264,0x2a820991ca06989c,0xd41232b9fbcd6533,0x58acd660f2994cd6,0x53359a3e5b2496c9,0x2c5418e09249258a,0xe82488c962b95221,0x3ea115c8ac423151,0x171b69a0c165b49,0xa85c1666f0594c16,0x7b270b85d700c5c2,0xe370b4e1436ef8f0,0xc5d48bb527121b2,0x4062e24945f8a28b,0x48b88a1b14362e23,0xb1450994c965333f,0xaf7c26530994c273,0x309b8c361b74363b,0xf186c761ba4363b4,0xd8ec363b0de3c8ed,0x374a6c763bf1d33b,0x303e3494ca65ff3b,0xfe8ca66d7299b5cd,0x1f5b15924e4080d8,0x24ec682082480c92,0x4927520921b0700c,0x5c2924989d404180,0x9a7ef1194cd5ef9a,0x5334a6694cd999ae,0x3dae403e169c286d,0xdf1e018b85c0b370,0xb85c2e371a1b3406,0x2e34d3138a28a28a,0x1b1436282c1628ab,0xa73f792ca6ba7567,0x92ca64b2992cd1e4,0xb1582030410180db,0x6080c10182086c10,0x418080c101820304,0x60820820a0411d8,0x21b0436080d4a006,0xd20820a0e820a26,0x32b57e529ca67f9,0x4cfe932986ccff6b,0x8c945f8a48a48a4f,0x2292631491491491,0x4d14d3139a48a4fa,0x4ca4b24ca4924924,0xb2484c924924924c,0xae7ef2994d26e349,0xf6d26534994d2733] := by decide +kernel
theorem a8 : Q 64 [0x1,0x208a3b0416e90b41,0xa09a3b04d039069a,0x8ec13411d835d34,0x11d822c351b4814d,0x6a06a74d59991c4,0x76b11acc4677f11c,0x4c477b11ccc462b0,0x476082082430410d,0x90f06080c106023b,0x4104760823b0406,0x82282082e821b04,0x60824920822d228,0x21b04062ca28ee03,0xe9fbfd29a4de0fe9,0x4fd2990ccfe4b71a,0xb52b56b45d4acb2a,0x52356a565a944a01,0xea56871c4ea49cb4,0x29dd816647bddac1,0x6b349a3fc16b3059,0xf3c17730000c8020,0xc400881000c84281,0xd48048c06334501,0x46d20d203d1cd02b,0xc465347b02b0e854,0x2427420150a80ad,0xa5087aad0aa6514,0x885504c87502517e,0x104adb59ad676dce,0xdeda85e276aced99,0x8b42a021ad08cae1,0x5685762b15cb291,0x12a192e47282e421,0x8c632e5259bdacd7,0x7335f6cd71351acc,0xd6b335cce3b22b15,0x925b04b04911914a,0x4c62b3d92c55221,0x508c56441d109820,0x96c6cd6b37b7e769,0x6d9673b4a769ec99,0x121689201c9a2452,0x5191140881ae8a69,0xa0d34c4e1059991c,0x476b118ac47db11c,0x4c460a71194c4733] := by decide +kernel
theorem a9 : Q 72 [0xdb2040ec1d9685,0x44810710c546820e,0xd82877964b96083,0x114fde294c56838,0x8ca6294c5298a60f,0x145639000542ab91,0x518c2000742a685c,0xb08055d198751291,0xea0a927148a2910,0xa92130894ad323ac,0xded76f6edb9a4e27,0x6aced998208208ec,0x1041341043608208,0x20834c1410410410,0xd8208ec1071a0822,0x9b0fdf0a70c1f0a7,0xa6094c134788c56,0x360061d048413a0,0xd96d8018e42b42,0x1ea0e923b01b4e86,0xdb600699955a104c,0x87504e9295b6b35a,0xced59da77fbdc4ed,0x99db731c81c801ab,0x420ea0e801d00b70,0x82741213a1332aa4,0x2083a827494ad323,0xdeed76aced59dee2,0x76cced31f81d8018,0xb421ad082e422180,0x1ee4778303b5c86f,0x6036b9c55a302d2,0xb91ca0b91972972,0x95eed66b599acefe,0x6b89a8d666b999ae,0xe6086c104061b6d8,0x20304104760820c0,0x4360828823b04105,0x5201018243047608,0x6c10d82035280182,0x820a00828180e27,0xefc4a7894cd6acfc,0x4a63b3479ac561d0,0x1901d0ad0820e800,0x334209d0484e84cc,0xaa92504c87504e92,0x95a64735a27ed59d,0xab3bdc4ed99da63f] := by decide +kernel
theorem a10 : Q 80 [0x20821b0da2,0xc174104175020820,0x8ec1b4104106005d,0x4105d4082e8efc6,0xba08ec10da843a0,0x822e23b8ad29983c,0xeff694ed2994d58f,0x69a3f915cc64c64f,0x64c7da9c545c7d12,0x48aaa331608ac925,0x8e9a6882c1151416,0x2ba118a88eb23ddb,0x5acdf8eec4dd0639,0x2ca6eccf6b916f85,0x56991e545770bee1,0x71b85c72a2e14178,0x5c6ab68cf226e34d,0x170b88b88a0b058a,0x88aa8a0b14514517,0x3664725dad67db25,0xdcc97132594c9733,0x14262833c5241629,0x253b4a62e248a492,0xc564960c72751612,0x5cac4629228ec866,0xd724962e248a4324,0x962b2484cc623144,0x65311dec914460af,0x11829c460b11da49,0x2c9f492486492c97,0x49d7d27d27d24964,0xbbd920b25e8c9a49,0xa49d49d490592f46,0x492c960bf4b21695,0x96852b90bb0ed26f,0x2c8cafa9403cb214,0x76ef8d10c5d4ed4e,0x1de1da5407b02ca6,0x60f56782ca613298,0x2ca60b34782c561b,0xdba1b1d86e10d8e,0xd363b0d8ec378a23,0xbf1a6c769b85363b,0x1df8e119b6f18656,0x532ff9dfca65336b,0x94cdae68f798ac14,0xd82080d36db04060,0x90c105360820c048,0x6086c10182e82082,0x828023b0436086c,0x101a9400c1218208,0x283a082818098d5d,0xe6b2998cc1e63307,0x98ca69b307da2b4b,0x2169599403cb2176,0x5ce599463cb2d4a5,0x45750ba9ccef699d,0xec9501e67334bac1,0x66a75196c1673099,0xc3c1653059ec17f3] := by decide +kernel
theorem a11 : Q 88 [0x1519aaa8cd5c41ce,0xac23375a2aaaae2a,0xc233551569769751,0x5757515519517734,0x5dad67db033c4e56,0xb345ccc7202a1574,0x66022ad099b64610,0x743a15001ae1189c,0x201d54661d548553,0x28a442a82643a812,0x62708256991c13f6,0xbb6e76f6c0af13b5,0x676ccf977d06fe3e,0xe34b2ee263a9e263,0xc6de5dc7d9dfb4ce,0xe76efbacefd77d77,0xd04bdad67dbaddce,0xb713d1aceb733555,0xc558656aa2a8cd55,0x71a9ab0bad545538,0x3cb2d2ea2aeb8a2a,0xa32a2c10e8bf98ac,0xb6cb39caca68b3d9,0x8f1f71f6a78d38bb,0x898f131e36f2ee34,0xcafd77d9182e77eb,0xbe981ddf5a683159,0x6eb604fad99bf465,0x3ad9ec3a02a15015,0xa14a100e8540342e,0x4201d54661d54855,0x328a442a82643a81,0x262708256991cd76,0xbb6e76f6d42f13b5,0x676ccf031205b8c8,0x1c01ae8070916e64,0x7b5f6d6713067ccc,0x1041041041047608,0x21b041905c410436,0x820820820820820,0x821b0411d820e141,0x6030a70a70eff0a,0x70a6094c1347922b] := by decide +kernel
theorem a12 : Q 96 [0x2e820,0x3041041041401018,0x2030410536082090,0xe07414d820304360,0x80c1053608293728,0x20a062b4e74365d0,0xd974365f0ca7c336,0x7f2cb06d04060820,0x820a6c10414014d8,0x20304760a6c10d82,0x1b0414d820a6c105,0x26f104140820c053,0x711cce74365d0d97,0xc329f0d97c3367aa,0xd960ba0820304060,0x820da0820c05d041,0x1d820820a0030406,0x90c10d820304360,0x80d421d04107b820,0xa041050315a79735,0x9ced39da5b8994ed,0x367f22b041041041,0x4d82082082082082,0x86c104060820820,0xef04104860c04146,0xc3cbc39c65c2d825,0x304e60a61c46cb05,0x360820829b0410d8,0x2030418090c10410,0x410d8203041c0820,0x90c86086c10190db,0x608381041c090c10,0xd8203d082438098d,0x3ef138998d969b89,0xa6e269b4c3da2b05,0x360829b04121820a,0x6c10418090c10410,0x7b82083bc104124d,0x486436d82090c12,0x487082090c860820,0x82092090e12634fb,0xc4e26636a398ccde,0x9b89a6d30e933378,0x2082430406082082,0x2e04104061b2fb82,0x30406082090e6d4,0x101820304121820c,0x412186db6080c10,0x4521e305319ce867,0x33196d368af4d94d,0x366cf0999bc12182,0x82080c365f70406,0x80c10418082c104,0x360821b041170ec1,0x182030414d820c0,0x411d82430436080c,0x5845058208a0c14e,0x6797a19ce865be19,0xcf8653e19b3c962b] := by decide +kernel
theorem a13 : Q 104 [0x1b5c957c280,0xe92fbe018aee170b,0x8166e15378062e17,0xbae340780669a0f,0xf170a68a3b148628,0x2c36db140628a2b2,0x28a29ccf2e4b399c,0xcb64b45792ca64b3,0x6792d960a6c10410,0x406080c14d820830,0x12182082e8203041,0x414010182430412,0x190c10510c104860,0x90c10d8203041443,0x62319c3ce67331b,0x2d36cb4d94d366cf,0xe596090c10182430,0x412182082482080c,0x76db04060a6c1040,0x6082090e0211f048,0x61b6d82032610406,0x8ec86083014d820,0x92090e026339d0ce,0x66345798ce69b89a,0x6cd9e66fb9829b04,0x14d8203053608209,0xe02430410486082,0x8270410490412182,0x482090c10418090c,0x104904870131b3be,0x271331a2bcc7134d,0xc4d369873a398fc1,0x8b82090d365f704,0x6090c1053608208,0x2882030486082107,0x410490412186db6,0x80c984121823b21,0x82092090c1049048,0x70131a6bce69bf31,0xa6fcc666f4da6fd3,0x66cf4999bc121820,0x80c76db040608208,0xc104180a20821b0,0x4101820a0406080c,0x121823b0486086c1,0x1a8422082083010,0x4140c0613cbd0ce7,0x4339d0cb7c329f0c,0xd9ec8ac1218208ec,0x1048608203041060,0x24304101829b0410,0x49041218248208ec,0x860820c2421e0824,0x82438098d3ef4389,0x98d15e6389a6e269,0xb3679d1cc7e090c1,0x476082827041018,0x20830108382080c1,0x4d820826820a6c13,0x4104769b04106020,0xef04134d07fc04e6,0x797a19ce868afa19,0xcf8673e19b3d962b] := by decide +kernel
theorem a14 : Q 112 [0x2083682,0x304106d04860839,0x21b05360820a6c1,0x4d820e0412182030,0x476090c10726c105,0x360a6f26cc731cce,0x74365f0d97c329f0,0xd97c33679ad97c90,0xf909790f521a6e1b,0x614da6d369b4da6e,0xd4da6cc0e9b4da6d,0x369bb5169b31da73,0x4dfb2d96cb65f4d3,0x7fd3367e8d960301,0x8ec061b01c2036d8,0xc063bf180c36033,0x83c2036d86c22e1b,0x1c2e86c070eb286,0xdd673759cce65b89,0x94f166cf798ad363,0xb218ec87e31d90c7,0x748ed369b4da6c86,0x3ba5364321d29bc1,0x90c874a6e57e90e2,0x71365b2cd0f13343,0xc4cd0e987ad8ac3a,0xc00c056841074,0x3a00601a104e8003,0x4344300341b0034,0x4843d0488413a4a5,0x69c3cd673b5976b2,0xe2653b4d9fcb2c06,0x30180c3603a4061,0xb018ec361b01e29b,0xd80e9018ec365f7,0xc6d093e243a99ccb,0xfe5bf194cdae73f1,0x9b3d962b04760820,0x82430411d90fc608,0xc10410410180c10,0x450410420e086c12,0x18208a08208a0821,0xb04062c2282e03ea,0x6bfd399ccb643299,0xce6434c392d9609,0xc104063b6d82030,0x4860820304106024,0x30536080c1218208,0x2082810476090c10,0xd820350820304860,0x820c048608281809,0x8cf2f433998ce663,0x39a6ca69b367f22b] := by decide +kernel
theorem a15 : Q 120 [0x228b4585fd16da2,0x8ba8b5debf346146,0x145a23345e4d16da,0x28b76b68e0f5b5a2,0x8b87168e0d56cc21,0x6785185168addc96,0xec28c28b76770b30,0xa2f565c28b8516cb,0xcde7cb2ebcd76177,0x65b613337b34b34b,0xcd919bcf26ab65d7,0xdb2db25b34b34bcd,0x919f25f765776857,0xe96695df2b7f09c4,0xdd79d38b77074bb4,0xbcc26d3a5174a2c1,0xc3b066c66cb2d0e5,0xad041d8e7011d88c,0x1c08ed034820e047,0x6b4321223cb211cd,0x31529930c56b70b8,0xdcb68525bfed4ecb,0x77db6da1d827e09a,0x8305134a0b7cc738,0xb211859cd244615f,0x423a503c31182830,0x4462339c07862311,0xdac10411183c3423,0x3588d53150c47a94,0x23d4a4888f526a66,0x8ce70911e423653,0x9a688d42e2311c4e,0x482314334469311e,0x119ac46688d27b1a,0x69b8d6231184dd97,0x9b215765d5db214f,0xa3b34b34a2d919b,0xef26ab65d65b7835,0xf92d9a59c1d2f3a,0x9aad909f84de964d,0x6bb559ebc96ed2ee,0xe945bae97497732,0x5e8e945d28b01b6c,0x603018ecc0e030d,0x80c06031d80c3603,0x85b603a423e1b01c,0x2e86c070eb286dd6,0xcb75a6fd96cb89a6,0xff166cf79b2c1e41,0x406080c86db0412,0x1829b04104868860,0x90c1741018208208,0x20a0080c12182430,0x406086c10182090c,0x10510c104140c463,0x3879cce6636598d9,0x69b29a6cd9fcb2c1,0xe4121829b0486080,0xd365f70406436d82,0x9b04860a6c121a21,0x98c12182082e8203,0x410414010182430,0x4104140823b04860,0x86c101820a218311,0x8d14e733998d969b,0x65a6ca69b367f2cb] := by decide +kernel
theorem a16 : Q 128 [0x1b,0x5c807c2d3850dbbe,0x3c03170b8166e170,0xb85c69a827343668,0xc5c29a28a28a286,0xc5018a0b058a2ae9,0xcf2e4b39ae9cb64b,0x2992ce64b36792c5,0x64873c5241629282,0x7149e45245245099,0xa29282714d4139a4,0x8a49a484c9261249,0x1d84c92492490992,0x493e90c924cbec1f,0x89a0d261c749997d,0x2665f499b3d26e30,0x4060820301b6c101,0x82030410d8208301,0x182030406080c10,0x4104140823b04860,0x86c101a941018243,0x410502430412418,0xcac1f95072997e5,0x32fa6ca61b367a4d,0xc690bb5295cb24b5,0x3b4acd4d2bb1593b,0x96952b93b90bafa2,0xfab1c2ea5119e976,0x5a0d4666f0596c2,0x673058ac1653059e,0xd5292d4ad2b3534a,0xec564922284f648e,0x596952b97390a0bc,0xa8ab0ba1d4e474bb,0xae36a369a8cb64b,0x39a8da6a329a8cf6,0xa0d829452cc9048,0xa0b90414086d034a,0x4738086e06e0820a,0x436123205bd0422,0x962870b92d0841bf,0x5a90836edcf92212,0x85cac8d492491482,0xae0e1d82937b4d8c,0x5ea42edad5b5dad5,0x826083b1ce023b34,0x1c08ed034820e047,0x6b432659644cd315,0x29930c56b70b89cb,0x68520d7ed4a41a7d,0xb6da1d829e876ad5,0x69ace6a50df8f28d,0x6c5b4868356e21a,0x4deb4766674cdaf3,0x58aa721765ad4b7f,0xd6a5bbe05a945b7d,0x39ab77a8c7ad66a6,0xb9b6b796b53bad5c,0x8bb5b833e0b0cbeb,0x7063c16187d6eb75,0xbadd6d2f3d6da147] := by decide +kernel
theorem a17 : Q 136 [0x13992c9208b9,0x8243198c7325508e,0x4330c70c73110c68,0x722088c7041105bf,0xa0d56e35596d56cb,0x5594cd6cb55cce7b,0x22b15922b0730493,0xd8ac5048acf64b15,0x8c5423159000ef8,0x84c104e636ab5bff,0x2d3e4b7c9cd6653e,0x4f692404e62522d9,0xc8c4ae49041d711,0x7a6c131c3f5af0af,0x16c4673c53c1e7d3,0x31c8007217292215,0x4000324885500127,0x6948855d19a04fa1,0x223141648896d8df,0xcf7769d7ed8982d8,0xf69b7ed998e40e4,0x742e4231840001d,0xf068a83ae100efa3,0x304ba254e825da53,0xb4840909844a56a2,0x9d94f6bb6976a07d,0x2713b5f1f6ccc9c2,0xe175c03170b8dc2d,0x3850dbbe3c031752,0x2ed492439e486c90,0x18b85245145845f4,0x50d8a0317d218a28,0x4d064b89997cb613,0x2984e261336784dc,0x61b0d90c363bf186,0xc761ba4363b4d8ec,0x363b0de29b1d90e9,0x4d8ec365f7b5772b,0xc69399ccbfe5b343,0x94cdae7336b9b3eb,0x62b249c8101b049d,0x8d0492504e082480,0xc927520921b0700c,0x5c2924fed4041809,0xa9f711a0cd2d9b13,0x34a66c4cd3679ae3] := by decide +kernel
theorem a18 : Q 144 [0x12f812f3630a87,0x412ef28c61012854,0x3a0d0847e1027112,0xa7511985490984cd,0x28121308256b45c2,0xce83b442f699bd26,0x66fb5b0f6eac9149,0x526c10812e83413,0x4904824920124864,0x8a4a24912b924a09,0xc10412512ea46b25,0xc46833441e69d1cd,0xbd9aee7240ac8127,0x8293608341ac834d,0x581a1904d219a990,0x6a6402690c114d34,0xd3504e0820804d47,0x33cb88ce62310388,0xce6233988e262350,0x788c5648a9370509,0x1c1081a23f069a09,0xa0d04d34026a09c1,0x14d40d0eb9a6a09c,0xd04134d3446e932c,0xe1e23b588c3fe236,0x588ef623d5864000,0x6ee0c00d3a10419,0x32006284132000,0xc00c925041d17514,0x768360061501a028,0xb4a54b07e941a4cb,0x74997c9653a4d9ee,0xb8c14d820a6c1048,0x60829b041060a130,0x4104860828270410,0x4904121824c20823,0xb21820824ba43041,0x24121c24c6d7739d,0xacc61f74da3fd368,0xff4da61d27733445,0xe49a22724d31a8c4,0x3e4fa69ac9349341,0x64d29310b9b492ca,0x4de66883c911881c,0x9a188c3fe49a49a9,0x3119acda446c9a63,0x4987dcd319a9b499,0xa69a682cdb5274b3,0x526933526930e39a,0x6334c66a4cda7930,0xf9aea4de669a6a4c,0xd05a4f466f29b341,0x66a4cda4da526f33,0x6905bccda5261ef9,0xec564914122b1592,0x2b0730421cc651cc,0x54231598c940e442,0x6082728355b2f971,0xf25be5966b29f333] := by decide +kernel
theorem a19 : Q 152 [0x1b5cdcfc,0x2d38595da9e545f7,0xb8dc282f0b6e545,0xc2e371b2e54d3446,0xe2e14160b141628a,0x28b08b48a0b44662,0xca28acb38792d06c,0xb2d92ce64b7192ca,0x64bd58a13154ee29,0x243059cc51d9368a,0x48a4da2b24b7993a,0x8b092c4de2314925,0x8a3b245c68648a49,0x2d56492c58446731,0x5462311dec914476,0x88f92496230f3924,0xb2786490c921924b,0x25a2bc97496f3249,0x2697492592a32692,0x6927527524974bcc,0x92592c17e0820820,0x821b04d041047608,0x2082827041048710,0x20823b0410d8208e,0xc105020828d87978,0x7385b04e6094c139,0x82987118ad028360,0xa4120b004144314d,0x3414086c02430410,0xa082c797c73c5bc,0x731194f1cf283d0a,0xe18e490c724b1506,0x3424924f62ba0915,0x9259e84ed22047d2,0x7d820775211928dc,0x9c3d6fe83e4b7cb2,0xf97182ca7ceac024,0x9049240159068293,0x608250244ce48641,0x432532094c80a82,0x4a6c1149409e4924,0x39e0820928975235,0x6233379a22f34cd,0xe6decdd59a6804d4,0xd82692812e9224f0,0x526e482412490092,0x430494097492504e,0x82092897523514e,0x16fb59a22734e8e6,0xdecd3e782c820305,0x360829b041123820,0x8381053603c1829b,0x5361bc18203d082,0x30536082434d820,0xc05360a6c10414d9,0x2e90c107029b98e6,0x73a1887e8673e1a6,0xbf8713e19b3cd773] := by decide +kernel
theorem a20 : Q 160 [0x9e,0xc8ac5648ac1cc127,0xb159218e1b048acf,0x66328762a118acc6,0x244ae213fb8209c,0x9c3d5683e5c7c96f,0x965b01ca7ceac000,0x8018280002808208,0x624f0400c1043590,0x4100e0820c0423cb,0xa39a2da39a39c4ca,0x6941e0568240a0d8,0x2036064920b00414,0x505021b0090c104,0x2820b27df1cf16f,0x1cc929e39e507a15,0x80867420eaa44a03,0x6136864820a9003c,0xe8efc61368760362,0x501a086495293b69,0xcce65bb4e7694ce6,0x73b541fc8ac14d82,0x80d36db0406090c,0x105360820c04860a,0x2080c12182082082,0x8023b0486086c101,0xa941018243041050,0x24304140c4633cb9,0xace6633998ce69b2,0x9a6d41eab1582082,0x430410180c104504,0x10410448e086c14d,0x820c0412182086c8,0x7e30486082431611,0xd8208a0821b04062,0xc22eb05319cce65b,0x4da6bd36534d9cd3,0x6987058ac00e8018,0x82744a036136864,0x827472a9003ce8ef,0xc61d43b043413a31,0xcb94eae7913ba753,0xb6a0d465bb4a6a36,0x5dbab50a485869ce,0xacefabb4ae490a92,0xb2e46ac847f915ee,0x42a14162e396d91d,0x2eac8fd6d6cb2d92,0xce7a94f5137ea7cf] := by decide +kernel
theorem a21 : Q 168 [0x2430411d8,0x2086c10476032fb8,0x203041c082080c10,0x414d8203041c0820,0xa6c10407926c1218,0x29b0412486810d82,0x3d4e86020b3efd0,0xcb7c32df0da5fc32,0xdf0f576b8d519aaa,0xab88ce46ecad5455,0x555c466ac2aa2afb,0x2ba267455d714554,0x6545b8d16836596d,0xe6cb02f94d17ab86,0x39158afa33925989,0x8e4707304f67b159,0x245048acf6632876,0x2a118acc600e884c,0x104e4e1e1bf41f2e,0x3e4b7cb2ed29f3ab,0x8639ec31cf62a63b,0x1cf64a63a9c57d19,0x8e57a399ec924f62,0xba0924964a10811f,0x45f6081dd48464a3,0x728a70d7a0f92df2,0xcbe5c60b29f3ab00,0x1c89450b90ca000,0x6472b2e418d05098,0xc93185c98d760c68,0x2b45c5423942ae41,0x8c33e833596cd6cb,0x35b8c965335b2cd7,0xab31b2efa6313fb3,0x4b3cb2633198cc7c,0xf3c98f99daee9959,0x8f931f33b77931f2,0xe865d06cb2de8d96,0xcb71e8ca7a3d5aaa,0xe33b561551555571,0x91abcaed5455383f,0xb2a225f455d71455,0x4654585fd16d3159,0x6de6735994d167be,0x71f71771b5778bb8,0x98f1e4c76f3c98dd,0x79fb6cefd77d77db,0x79f9eec5675fadc4,0xeb6047e99b7eb733] := by decide +kernel
theorem a22 : Q 176 [0xb8909e,0x156af85c2e16dc03,0x141785c2e169c032,0x6dc48a0b24526914,0x628a2ba43145165,0x14365b2d92cb693e,0xd92cefe4beda8ee6,0xa3ed9228b8279207,0x6059b9026e409a6a,0x9f0b85375285841,0xc9b00c04b67df119,0x6c465b1196c4677f,0x119d7c462b11f6f6,0xb855abe169c2e170,0xb8dc2e170b80709a,0x827345c2e170a28a,0x2b23b1451deadb14,0x51454839f7c965b2,0xd96c965b259ed462,0xb51983d5a95ab52b,0x2cb4280690bb2c89,0x5965a1403c85159d,0xb4b8360b3ef92cb6,0xb2d84cefe0b3dda,0x2bb4b64ae9c52416,0x29368a48a48a48a6,0x8a6a09cd24524524,0x524924924901d249,0x2492e8ec92487ab6,0xc92492520e7df2d9,0x6d265b4996d27ab4,0x9b8d27db50a54ad6,0xacb2d0a01a42acb2,0xd0a0193b2cb21456,0x76d2e0dea7dfd4b6,0x932d84ceffaeae17,0x1c25b00074020360,0x800320820020800a,0x4d8089b900990082,0x147df45b45b45b4,0x80f11a03d1ec0ac1,0x218208ec104761bc,0x5820304060820a04,0x104360829b0410da,0x9b0536080c10410,0x50208ec14d821b04,0x6a10c8208a3b101,0xa4fbf432df0cb7c3,0x2df0d01fc33db22b] := by decide +kernel
theorem a23 : Q 184 [0xc06030190cc0e03,0xd80f50180c061b0,0x1da030d80ede4864,0x3303ebafa9b2d96c,0xcce5b3339dfcd0e5,0xb3339ed862b04860,0x823b0410d8208ec0,0x66070406082c4704,0x104104104d041041,0x4d04104d4139a08,0x6c1019b09b0c056a,0xe7dfa196f865be1a,0xb3f865be19eccae2,0xb245d96a8904d408,0x29120924920e589d,0x93a10726e0269f7,0xc465b34b66b4bcd2,0xd9a7b3456696d215,0x6596a500d42b02d6,0x4ee5a14032564806,0x1bc855ce8510f6d2,0xe0d82cb6a32d82cb,0x64b3bf82f576b8ed,0x2da590a0b5965826,0x80790b6ac900c779,0x65ceb500c5c2eb45,0xd75bb6f710cb65b5,0x196d4677f2596d47,0xab35b8cd65b145d9,0x2d0a0a42826a041,0x145141cb0a9d1742,0xa4dc0493ef925b1,0x196c9407925b24f6,0x28ac52daa5285609,0xacb2d0a01a42acb2,0x25659642a67422a6,0xf6d2e0d84cfbea32,0xda8cb6133bfa8cf6,0x6b159acb64e175c2,0xe170b6e018a13c2d,0x385d48b858700c95,0xd3e170b858700c51,0x45647628a2ca286c,0x265b25f6cb65b099,0xdfc27db05dcc17db] := by decide +kernel
theorem a24 : Q 192 [0x82082,0x824304101820820,0xe041047608208208,0x20820823b0410182,0xe40828475fc2d82,0x5b04b609dfc12d82,0x7b42b040603c1820,0x8203041040681041,0x406082080d02086,0xc101820321981c10,0x1821b04068262104,0x140107280ca5b0d9,0x6c365b0d9dfcb65b,0xd9ec562b492a56c,0xc4a1481481623ec,0xb048ad0828061030,0x1ccdfc5bc5bc5bed,0x9dff1ed0ad16c104,0x11d82080c3608228,0x208208ec1018208a,0x82030412180cc0e,0x80c104764820822,0xad5c50436080c5b4,0x57603e96c865b4d9,0x6c86acf2196c867b,0x158ac06030180c36,0x3a4061b0190cc0e,0x30d80c16030d80e,0x9748643303eb4fa4,0x3a996cb65bf19dfc,0xd0e5bf19ed862b49,0x42855920186c5596,0x5a1403daac99cb52,0x80790a9dd6a1deda,0x5c1bd4b7a96c165b,0x499dff53dc22b84b,0x69642d2b24031de4,0x2eab2cb04d00f2c9,0xdd4a018b85d48bae,0xa76dee2182cb65b2,0xd82cefe132d82cf7,0x48ae92d820820824,0x3040608248208ec1,0x4360823b01981c1,0x182090cd0410186,0xc10490410495d392,0x86c101930930c04,0xc65ba196d365b4da,0xf7d365b4deadc6e3] := by decide +kernel
theorem a25 : Q 200 [0x2764,0xb4044ad350991b4,0x8269a69a8434d423,0xac864454e802b8d8,0x8ed6232d88e26231,0x4788d66239988d66,0xa9496f5accacb248,0xd5964aa3960dab72,0x5cda6a11cdcb2db6,0x86919edeb8da8f76,0xa32db2ce6a36c7a8,0xcf66b298e4003909,0x9082442a00192006,0x54a03d7490824462,0x8245236c6d47bbb4,0xb769cc1653b4f7c9,0xebc932b8a48a4da2,0x93c8a48a48a48a68,0xa6a11cd245245249,0x2436484c92490984,0xc924927174924927,0x5a466493eb31bb4d,0x6932da4e26936c7,0xa4e6693298440019,0xb9082442a001820,0x910a819528055125,0x20824523098de141,0xc25b49c4c1653866,0x68a07e4926324764,0x924b249263000289,0x5c8a9a841046c,0x20c16c1cc0a1c0ac,0x4660f07b92c92632,0x4b8d4e2a31424564,0x8ae8a892c8118a84,0xc88017151609a192,0x8464a3331b65a6c9,0x6c967365a6a329b2,0x7b1c8007213b923e,0xcec2a80002a2840b,0xaa015089d522254,0x50aa188ba8f50a9,0x112da63725a0ed2d,0xdacb2594ed65db33] := by decide +kernel
theorem a26 : Q 208 [0xd157926a7,0x9c9219aa324d3592,0x6926c24a2935d9be,0xb27534b64f0c4648,0x8c9349118ac4689a,0x2a725466a4cd4d9a,0x933526934a79a9b3,0x5366c293959a8a4c,0xb669a63319a69a0b,0xe4d499a1334d36de,0x4d49a4db1e6a4cd8,0x4d84d099a1335270,0xd2cd49c2bb000c10,0x4e854008856843d4,0x885400c00d2b5012,0x80c908209106348a,0x46d419ace2f696ed,0x65a8ca76ccf96580,0x21ad0820589406c,0xd0e72b501880d0,0xdc84105c8c72d0ae,0x532b969a0cd65b35,0xb2cd65351a49cd73,0x355b2f6485a32032,0x415852e86750268,0xd90c91c3dd858d8b,0x6b14b623658a5314,0x53e2ccf32c3a0008,0x840b082442a00182,0x254a00c7c92104,0x123a948a44171b35,0xa0cd65b359cc1653,0x359ed567af56a56a,0xd6adcacb5292345c,0x297596a5134a01ea,0x56a500c909ac4eda,0x9d4ec0b657b29ed6,0xb443a4ccde0b7c7,0x82e67699bd2256a5,0x65b94aa5816b32b2,0x772295cb06d53927,0x6924caeb2c8ac76c,0x8e44176b51a0fc17,0xdb337c4c16b305cc,0xed59a590a0b5bd6b,0x2dca5721761dab72,0x5cdbad596652a2f2,0x85d68acef76c8e67,0xe76b51f6d471325a,0x29d46b351cccd6b3] := by decide +kernel
theorem a27 : Q 216 [0xa9,0x4a15858eb32b2dfb,0x4900cd596b51ab5a,0xb5a0b37f66e5852e,0xb6d6e876a5a47d47,0xbb51f6d967351a53,0xd467b358ad52942b,0x2d66565a94a1403,0x356b5644ad4ad4a0,0x1922b7596a56da9d,0xec0b657a8fe60be,0xda85e260b68f82e6,0x76fcc10182080c10,0x406036d820304060,0x820a0410182080c1,0x1820820a0410536,0x82b50090c10d821,0xb0406a1003041249,0x80ca7df94b61b2d8,0x6cb7c378386f5693,0x719209209c683921,0x824dc48249248af,0xd130825104100914,0x924cae4a04a44948,0x8a29a83119c5cd32,0xf9a67f3455e6eac9,0x241c90841a01c492,0x90c924121a26100,0x80c107020124a089,0x489a7df1196cd2d9,0xa5b357be696cdd59,0xae327242104e0413,0x41248add0251c080,0x48a48a8129115222,0x8a6c6c46d334b66c,0x4cd299a2a736666b,0x4c915f8a482c526d,0x149e4524527f629a,0x29a29bfb34914915,0xb8a4920324264921,0x3099249213249249,0x9930924d2d23ed3,0x41a4fb69332fa4d2,0x9e93d5a4dc611000,0x68b6c00c32172104,0x8800300303041220,0xc00f0ed5283600,0x691849482a421a9c,0x94291f8507096d26,0x65f0599fe1d5a2e3] := by decide +kernel
theorem a28 : Q 224 [0x36,0x60219908008339,0x4280940686842081,0x63d413231cb42994,0xca66969d25b659ce,0x929ea647a4f6cb4c,0x5145052148141147,0x601a0142e0436858,0x40203041408a2a08,0x518927df24b6232d,0x925b25a0e496c93d,0x8a2b492a5240a50a,0x52051b96841403c,0xb0488201040c7dfc,0x5bc5bc5b11983f16,0xf1ed0ad00d00c95a,0x9596a5201c2db403,0xc0b599593bad4480,0xd00f521b6da01ea7,0x52457eb2d6adb53a,0x1d8168351d2c17db,0x3379cc1677f059ee,0xdb9a01a01e4282d6,0x163acb02d601a018,0xb680db6807ad0db6,0xd00f5a0bd6acb5a8,0x5e50bad1417b6d6e,0xb76f9a0d47db519c,0xc974b519dfd467b3,0x5dcd5a95a807816b,0x2d605a4859eb7ed,0x65a944ad4ad4a019,0x3fb596a49db53a9d,0x81691ff9dac17db3,0xa3c4c16b305cced3,0x1f82030410180db6,0x80c10182080c104,0x1408203041053608,0x2b50080c101823b0,0x486086c101aa400c,0x10410502083b4065,0x3efca5b94b61b2df,0xd59e1b3d9ac5648,0x2280c1d902d01678,0x2680c14ad351a682,0x304d04068da4d04,0x609a69a8d34dfda,0xc8dd4a345a5a47c4,0x68311f6c467311a5,0x3c4677f119ec462b] := by decide +kernel
theorem a29 : Q 232 [0x406401002,0x52002d0c8104011,0x1a108040b811110,0x120d1cd0b9d183f,0x191d1ec00400c848,0x440800a459f0102,0x1d9d201230620501,0xad20d16d1cd0b7d,0x665347b02b0e8003,0x65b6006110816105,0x4800300303041720,0xc00f0ed5283600,0x6b9b49082e421a90,0x902d23e6b419acb6,0x6b3982cefe6b3daa,0xc56ad48b6836a158,0x5ceb2d0a44d6bbc2,0xdf4ca35a0da52cbb,0x311aca5d6b38d699,0x46b41bc5b11a53f0,0xed06f42a395a559a,0xcb623594ba1671ad,0x3b908ee6230588c5,0x1e850fa1d0ea7538,0xd66ba5e35c2bbc0e,0x32141241156163a,0x1691b9041c320842,0x30bb6f5e432e70c7,0x6177629cc93878a6,0xf145ae29ec72000,0xf96d8018e4264209,0xd000600606482a40,0x1801e1daa506c00,0xd3b492104e843539,0x2b523ea3ddda5bb4,0xe60b307da7be4578,0x17b279f0ec516be1,0x69c2e161c8a8d762,0xfaf4394787623c2e,0x971170a0b74551e8,0x452dee18a4bc6b51,0xa53c521e1d8b092e,0x57b95196c4785c23,0x7188f91453f89628,0xa2c2c8aa351b63c5,0x518b08b08ba8ba8a,0xa3b6962a8e15d801,0x8018011182000090,0x2d00a80f04122155,0x84254c89505c8c5,0x229185a7096e139d,0x270f2594e13da2d3] := by decide +kernel
theorem a30 : Q 240 [0x820a6c105,0x360823b4de2c1018,0x208208208bfc10d8,0x21b0412410406030,0x4124104124104360,0x80c984909c04c69b,0x74196d36834d94d3,0x6834da5fc96d3048,0x60828470410d8208,0xc1041808bfc1040,0x60a6c13410536082,0x1b4d820830117b82,0x9a08209a68bbe02,0x833cff0cd4fc341f,0xd07c341f0cd8ed3,0x7182030db6c10182,0x1b0410d82080c104,0x18086c14d8203047,0x6086c10d82035082,0x304760823b04106,0x21b04104140820a,0x60389e7c76831da,0xf86831d94c766c7,0x45c60820820823b0,0x410410410410d820,0x80c1041045ee0820,0x86c180820828d879,0xf05a6096c1418253,0x5060a5fc46d33b3,0x8a482c526d1490df,0x25f7140648a48a13,0x34534d1779a1b140,0x648a49a4924a6c90,0x192493a92490c91d,0x92493492484c36db,0x2406492833cfa0cb,0x69341a4ca693353a,0x4cd8e4b698208208,0x21b04060821b0418,0x823b04060820822,0xe0436032fb820304,0x608208ee0a0b047,0x61bc182030411477,0xec14865b219cd368,0x3219a9c8653219b1,0xc17f304104760821,0xb0410d80cbee080c,0x106021304101820a,0x6c10d82030418082,0x80c10492486090c,0x11d820920821b040,0x64c2484e12833cff,0xcb7c341f0ca7c34,0x1f0cd8e4b7180032,0x1050020220020320,0x101a041060214ae9,0x502b116d16d16d1,0x6d16fb677f47b02b] := by decide +kernel
theorem a31 : Q 248 [0x2,0x823b0410186db60,0x80c1018208301741,0x436080c10d82082,0xc04104060828101,0x82430436086c101a,0x843a0828180da79f,0xe196f8683e1a0f86,0x53e19b1dd71823b0,0x411d8208ec104060,0x820c047608203047,0x608a0829b0410450,0x411d8ec1041828c5,0xc1045047701f550e,0x43353f0ed643b590,0xed643363fcee60b2,0x80c101820304860,0x80c10d8203041041,0x411d820a1dca082,0x828023b04104370,0x22082818886d321b,0x4e14190da6432990,0xcd8e8b4c1a410182,0x43040608ec11d821,0xb04360820823b041,0x1d820a1de208208e,0xc104140105020830,0x11dc4436990da683,0x4190ca6436990cd8,0xecb4c10416410406,0x80c1a4104180b20,0x821b0406086c1046,0x1e08281041041400,0x6086c101821b0406,0xa10c820a062a4f3f,0x496cd683a5076b29,0xd26c765c6082090c,0x104860821b040608,0x3011d82082086c76,0x86c1018edb60838,0x10410436080c1070,0x2083811d821b0407,0xa1047701f550e436,0x9dae2643b590ed64,0x34bfc2e304360821,0xb0411d8208ec1041,0x8086c10d86db6082,0x821b0706e104118,0x782086c760820822,0xf7041071a083810d,0xcd8aa1c76bbf1dfc,0xed7131ddac7697f3,0x5fcc06030180c761,0xb0d80f11d80c061b,0x1da030d80ed018e,0xc3783c75183e29b3,0x396ccce7333394c,0xc0e833339b1da62b] := by decide +kernel
theorem a32 : Q 256 [0x3a3b218ec,0x863b218ee91dd232,0xf1d82c7643b69b48,0x66072190c864321d,0x28b21fb4b4da6834,0x87b4da7d3487f4cd,0x8f2b6980c0603018,0x6c63e1b01c28a6c0,0x61b01c2036da6f16,0x30d80d3bf080cbe,0xe1b01c20b9436832,0xd999d0666741daca,0x6667363aedc6431d,0x90c76431d90c7748,0xed363b21e2c76434,0xdd29b2190e921e0c,0x8643a4872bf536d3,0x69dae26687b59a1e,0xd66874bfbcdc6006,0x4001801aa4208320,0x180dac31741220,0x3200668413210ec0,0xd06c00d04c8a952,0x717a5a66b41d2d3b,0x594e9363b2d30410,0x486082430410d820,0x3041808ec1041043,0x63b0436086c1070e,0xc104106104060839,0x23b047608387608,0x21b040737a71721b,0x4d06832194c86d32,0x19b1e169821b0406,0x8ec10476082086e,0x21b04104360e041,0x1d8208ec10418086,0xc14238208381041c,0x86e038b3dc766a7,0x1ddaed7131ddac76,0x97ff998fc11d8203,0x436036d82030436,0x1b6d8203d0820304,0x76082430410d8ec1,0x6023b04360820e0,0x4101820821b808c9,0xc107021b808ecd4e,0x3b418ece643418ee,0xd63b363fcee6086c,0x36db0406086c1046,0x3e0823b041041741,0x1821b0db6c101e8,0x410d823b0410d8ec,0x107021b045fe0820,0xe04107021b80e29b,0x71da43c77f341a43,0xc7690f1d9b1cd7f3] := by decide +kernel
theorem a33 : Q 264 [0x1b5c71fc2d38577,0xa8fb3bca8b8dc28,0x4f0a13c282c262e3,0x71a68d1cd472a2e1,0x4514162e228a2ea2,0xc228a282d1198b2b,0x4ce2e4b41b4cb64b,0x3992ca64b1592cf6,0x290c268314868171,0x49058a4da2922930,0x8a892d16484c5d49,0x633f11a0c5259293,0x14864a4c5e1929b1,0x486492d266a71512,0x5a2c46288c477b24,0x511c2234492588c6,0x6e493ed0c924951a,0xac92592132492697,0x4925924b26126124,0x26484c925c28b249,0x64b05fa590b4ad4e,0x3b14ae590bb32b1c,0xb9cb5295cb2159f6,0x76bd17d42ea752cb,0xaf63b02d06a32d82,0xce613f982c560b29,0x82cf7b5c4e169c2b,0xb8547d9de545c4e1,0x41785c282f2a2e27,0x7a49213251ca8b85,0x17d1451751611451,0x511657198dc96834,0x996c96cb2594c96c,0xb25eac10182030db,0x6c104360b20823b0,0x410436836086c101,0x821b059040608ec1,0x1821b0406082082,0x1b04141b04104105,0x4140c589c5c76d,0x31db4d06831d94c7,0x66c745a6030180c0,0x708c9c3603851019,0x7dc069b30380c360,0x34d80c360384bee0,0x30d80e105ca1b69b,0x4ccced3333a43ed6,0x90f3339b1d76d304,0x7608ec17411d8203,0x21e0c1018edb6090,0xc11d82430476877e,0x823b0410436086c1,0x4105020c2080c10,0x41050047608ec10d,0x820304143b062f50,0x7e4369a0d0643699,0xca643363b2d3041,0x47608ec10412182,0x3b041c083a820304,0x1069047608390243,0x40608ec121820e2,0x182090c121e21fb3,0x26da68341a6da69b,0x29a6da69b363d2d3] := by decide +kernel
theorem a34 : Q 272 [0x7406,0x40742b429420190a,0x8751342e4201d546,0x60909d086ee13348,0x4091a78412b507e6,0xbb5db4bb503ea178,0x9dad1fb6660820a6,0xc105360821b4de2c,0x10d8208ec5d48608,0x20823670436086c1,0x602080c06082482,0x82482086c101930,0x921384a6d36e832d,0xa6d069b29a6d069b,0x4bf84dc603607639,0x31c801e74778b0,0xea1d821800648274,0x220209d1ea09d1ee,0x4ca7742e8dbd3a9d,0xd4b769ced29ead3b,0x4f7b5d49c2d38577,0xa8fabbca8b8dc2e,0x170a0bca8b89c492,0x35f251255170b8fa,0x28a28a2a22ca1371,0x392d06d32d84e261,0x32984c67e1399820,0x82082086c1341050,0x8e082086e6041047,0x608208ec10436082,0x3b041c0820820a36,0x1e7c12d828305060,0x94c1418297f11b8d,0xe2920b149b4524,0x37ce2c5019229228,0x4cd14d3508e686cd,0x192292692492492,0x4924924921b24064,0x84c26492c4f3cfa0,0x9cb69339a4ca6934,0x1a4cd8e4b158248d,0x9c114c9e81229a35,0xf341341423826826,0x9a847341041a6926,0xa34924d1a79a49a6,0x9a347249699c5c46,0x35711b4c471311de,0xc467b249c8088c27,0x6c6c27138128cca8,0xb892469e212ac821,0xa71711a0cd159a5b,0x3626694cd19b9b33] := by decide +kernel
theorem a35 : Q 280 [0x12e81ebe050ec1,0x69a1d0687413436,0x6a741a9d068268ec,0x124d34d581a6a11c,0x1041009a90679f11,0x8e5c4683119cc468,0x311dac46a07118ad,0x529211d61e7accac,0xb2b4d5ad5a15904e,0xb06c16b2cad3508e,0x6e58ddb4a1bdb76a,0xdf518e3d47bbb59c,0xd47bb519b1cd62b0,0x70ec1db0cb538134,0x1c08ef61504e0820,0x8d91b89db6c3c7db,0x53b0a83f1470e233,0x98bf316f62b39f0e,0xc163bfc3bc3b7c28,0xebf0b4e170b0e454,0x68b1417a9518e9f2,0x8c7639fc3b118e5f,0x70c55192c71f8762,0x90f28c5a4866d7c8,0xa8d1628e1f0b892f,0xbb1ad46282f5aa3,0xa588c6af85c2c223,0x7455188d2628a2b3,0x88aa31416a3d18b0,0x8b0a8d16282c5518,0xa0b85162a8e91bfc,0x5558ac5648ac5049,0x2c5663250ccc4231,0x592402d114102304,0x1888b4d115a25b4,0x4e6cb4d465344f72,0x5964b2590452c123,0x3310cc9542110cc9,0x6412541110448c10,0x441969b22b64b6b7,0x739b25385a6c9ee4,0xb2492c92c5433049,0x24b24b15d0493192,0xc5421bb884c10233,0x108c54464c6eca0d,0x92daad6eecb2cdbe,0x5367561100064265,0x2442a80006442442,0xa8009334a442a88c,0xd0252446282c9112,0xc263786d70a1fccd,0xf1305affe159c333] := by decide +kernel
theorem a36 : Q 288 [0x40a0d829,0x408287649a82c0d,0x5021b0086c10402,0x824b1e7f16f1cf20,0xc4653c83ca0742b0,0x8800321329221540,0x2a00cc848e280093,0x34a442a812122314,0x123a159222584e2f,0xb4e12daddce60b2,0x9c22b84f6080c36d,0xb0436086c1047608,0x23b04104069d0d82,0xe820304361b6d820,0x3d0820304760821b,0x1d820c043608d9c1,0x41c0820e043730e,0xd36e3b1df8ed0683,0x398eed63b363db73,0x506c14364827502,0x810d823d70564238,0x208290d904e993d1,0x292752c83fc3b7df,0x30b7c4f5ef4cc274,0x21b408ec1c0a047,0x60ac3cf041040411,0x92212440c70ab20,0xad4804921f3a4b94,0xb0ebf7cf1cc5f9eb,0xde3d875d0ab2330a,0x87421ef8528404a1,0x51c8342e4204e225,0x4ea2330aaa426694,0x91af8412b5a2e6b,0xf9da3a7b7e615f39,0xdad7fb4f6006cb6c,0xc00e84c8410640,0xc00c3a007b541b4,0x1b0031280c0c9041,0xd142091086d4a54a,0xb7e9dda8cb749cd4,0x653a4d8ec8ac10d8,0x2086c104760823b0,0x41062b410410d83a,0x10411d82086c7608,0x20a44360a11c1041,0xc0820e0437362d3f,0x1d8e7c7689f41c4c,0x7689f1da5fcd663f] := by decide +kernel
theorem a37 : Q 296 [0x9200a0d,0x820360649020a082,0xc0905021b0086c10,0x402820b2a1f16f1c,0xf20cd29e41e503a1,0x5800360768648208,0x6e421caa44aad003,0xdc8ef16076876036,0x2501a086495a9728,0x32d9ace66b419aca,0x683419ad40fc8ac1,0x186db6080c10d82,0x8ec104760820c04,0x360ba080c11d821b,0x436080d4a080c11,0xd8208ec10414086c,0x104105004140c589,0xe7c76831da0cd673,0x1d94c76a07558ac5,0xc48a2e1e78a1bc03,0x170b85c282f00c5c,0x2e279c486f9c5e01,0x92282c5141628a2c,0x22e2286c5018b88e,0xc517765b259cd27b,0xb2594c97bb259b1c,0x162b0d86c763b1d8,0x6c761bc4769b0d8e,0xf161b1d86e90d8ec,0x87490c761bc1d28b,0x95e34981cb683399,0xa1ca660741981cd8,0xef315820301b6c10,0x182030410182086c,0x10418080c1018203,0x476086c10d82035,0x2820304060823b04,0x105021b041041408,0x20e06032ab7c37bb,0xdeec36731d94c36,0x6c7358ac51720406,0xc1176c2a09c10450,0x19a08bb5208a1b07,0xc5c28a2fed4041,0x8092adf24b623399,0x3bb24a64eec93638,0xa2b92c924b24b150,0xcc122b218e4965df,0xb8249258a843c712,0x4b31360811988462,0xa23271765a6c96d5,0x6736456bff29b27b] := by decide +kernel
theorem a38 : Q 304 [0x115564722b155,0x46722b25811822b1,0x5562b245048ac564,0xb2508c9423159007,0x44260822271745a6,0x88ad12d86dce7694,0xd13daaacb23b1e36,0x3569551565565951,0x1f3a2acb2395195f,0xa8abaca8ca8fabb6,0x9b4cb6bb15bcce60,0x8f29aecf71594672,0x592c96632592e353,0x8aca330ca9433259,0x2408e3b18248118a,0x842046622c1023a1,0x8c9466507ecb4d9,0x2d869ce6c8af529b,0x27b00050fa2fa133,0xea2c4a800a108ac9,0x912a0a11e921321d,0x41422e2a10ca1532,0x31a5a7496c31e73a,0x4561329d2d3a4f72,0xcaecacbad170cae5,0x665c596656516656,0x47deed28b2eb2eb6,0x59c596656d36996c,0x30e73698ae565395,0x9ed556575ab8c8d5,0xa55455955c65647b,0xe8ab4aa8aacaefd6,0x65303b3eaed06e32,0xdaec2ef5b659b7ca,0x6bbd5cb2fb2b28b9,0x6175caccace2ccb0,0xa2ccaecb0aefd77d,0x67185979dadc687f,0x337c4de607fe9acd,0xe73300020060a001,0x406c7ae00200608,0xda1504028807041,0x60211e7d16d20d1,0xcd20ed6534a0702b] := by decide +kernel
theorem a39 : Q 312 [0x10,0x4104104104921820,0x820839b061051041,0x24ece082082490c1,0x412486082430486,0x490e14582432494d,0x9e7d1ae7df4d9e5d,0x367ef4d90bd367e7,0x32b8ac1041041041,0x2182030410410412,0x1383082882092682,0x301820924304104,0x92182090c1219243,0x8516090c925369b7,0x71396d37134d94d3,0x64174dccc26d3041,0x7360820839b0410,0x4d21382082030536,0x9a9b0414d820a6d,0x3608209a6e6c104d,0x4d820826a6c134d3,0x8b9e7f86d5fe1a47,0xf86c1fe1903f86c1,0x771b8c11d8203051,0x410410410522082,0x430406090c10d821,0xb04769370981c101,0x829b0414d8208282,0x20820829360820a4,0xd8294279fe1b03f8,0x691fe1b07f86d5fe,0x1b05d171907c869b,0x21a6c869b21a6e36,0x436da4c82e43e190,0xf87c3207f0f87c36,0x1f0df7e9346ba6d3,0x69df65fa6d369b36,0xb9cfd266874da6d3,0x69bf197dd266874d,0xa6cd0e9b343a4d26,0x6330fa4cc3ec3158,0x208208203018208a,0x43041041047fe0c2,0xf20822e04104860,0x80c1041045218209,0xc1218a438516090,0xc515376b64796d36,0x9af4d94d364074d9,0xf3f565823b04060d,0xa0820823ff041075,0xa0824304060a6c37,0x8304779370981c10,0x1829b0414da6c107,0x2b414d8208208393,0x60ecf5f41f0cdbfc,0x3737f0d35fc336ff,0xf57699bc10410d8,0x6f16082082434430,0x41041641b4104105,0x741041048688608,0x2430436090c121a2,0x1c28b0486082926e,0xd6c8f7e3a6e269b1,0xfba6d58e9b99bab3] := by decide +kernel
theorem a40 : Q 320 [0x82090c104860,0x80c10410510c1041,0x1d82030536082082,0x802086c10510c104,0x86086c10d8243443,0x84c0e080c10510c1,0x493679fe19f7d36c,0x1f4d919d367ef4db,0x5dd71820820820b,0x41f582082282c10,0x4101829b0454d820,0xa6c104135360829b,0x4d8208228a0b0411,0x53608a2a0fd50fc3,0x72ff0daefc334ff0,0xcc8fc373b82ee602,0x2060824400c00c22,0x2444f412201dbc0,0xf195c00d06c2291,0x85b61140b8412210,0x48848a84f3f09f7e,0x1699c3cf2e6473f7,0xc27e744560101100,0x201dbc020322b82,0x8005a4471003b3a,0x40244008f3e85699,0xbe8f2e88be6473f7,0xa3f381580003b780,0x1a9dc20b90032006,0x114690fd04e83420,0xb900334cae006836,0x115cc3830ca0b90b,0x947173cf9acfbe6b,0x3cb9ad966473f79a,0xcfcfcb8f622be170,0xa657c03170a0bc2e,0x175a0b21b8a3bc88,0x2d162e175c6e34ca,0xf8062e1417851450,0x58a3b14762b2282e,0x1c58b08a0b14e2e7,0x9f259f7ce1e79725,0x9fbc96b3259f9c17,0x7349113d111d6cda,0xcb5a95a8a2d1ab5a,0xb5b0a3487eb5a0b2,0x1bac8dcdacb5ab6d,0x6ed6e7bb9e7d46ef,0x751a47e1be79751a,0xe5d467e7b4c7e082,0x820820e6c104144,0x10411d820823b041,0x841047608249a082,0x820820a44104f3e,0x9f7c131b829f704,0xfde0907c15479ae3] := by decide +kernel
theorem a41 : Q 328 [0x3b1da6c76431d9,0xcbd31e431d90cc0e,0x5f709981c7648f21,0x90c7646f218ec86c,0x31db4dc268d74d8e,0xd369b4d98dd365f7,0x9901d36432190f1,0x78309981c8643303,0x90cc0e1309fb3b09,0xced862b041047608,0x20820820fac1041e,0x4104104104360830,0x82086c1045141041,0x532082adf04fbe0,0x9e5c18d827ef0491,0xe09f9c5158208ec1,0x410410410582082,0x820820820c20820,0x3041074208208290,0x279f04fbe09e5c12,0x43827ef063609f9d,0xac10436090c1041,0xd820a0d82080c10,0xd8243040608ec10d,0x821b04368370e2c1,0x1820820820a0082,0x828760820a0d829,0xed5be3b23f8ecfb,0xe433cb8ecfde3b3f,0x3b22b04101820821,0xb0410706c1041043,0x60e0d82082c10436,0x3b041072b41cd820,0x83ad0410706c1d87,0x6d3f1db09c768976,0x4ba7dc766471daa3,0xed31f82090c10410,0x436082082090c104,0x12182086c1040608,0x28860820820b0410,0x488e0820820e6c10,0x41075a08209e7c13,0x238291f04f2e091d,0xc1323827e7158ac1,0x406086c1041041c,0x1b0410410d838360,0x83eb0410d8ec1041,0xcb360e6c1041c3ff,0x410706c1d876adf,0x1dabbc7691f3879e,0x5c7646f1d9f9c562,0xb0436080c10d8208,0x2086c10410486080,0xc10d86db6086f06e,0x1c5820304160821b,0x1d820e5682427041,0x75a0820e0d83b0e,0xd36e3b598edccef5,0x7398ed663b3ddbf3] := by decide +kernel
theorem a42 : Q 336 [0x431,0xc86391531d8e494c,0x7151cc1cc924892f,0x8aa4de0924b258a8,0x2494e2130424c4f3,0x108c544e636d341f,0x25be597cb2cdbe53,0xe756ad4ad5816b4a,0xba9ac882d2b8169,0x225facb189d2b965,0x93b4927f2295a467,0x91289313ac72db23,0xa505c6fe76b05f6c,0xcdf1305acc16b305,0xccc72072150ef2ad,0xad0ad00025b8257,0x85cb080755198242,0x74124a709da493e1,0x2796104ad7b7fce,0xd76f6ed31f9d1e27,0x6aced999a09a0926,0xe6c934134134924c,0x9e48a09249251249,0x24f2c924924925a6,0x8334cfe6d2cd32f9,0xa4973756292c5219,0xa7bf14264a4c5219,0x29314864a4c50993,0xa6cd0e2a213459a,0x2922922922922b15,0x124262ea68a69a49,0x7245361351242669,0x95c927d31924920b,0xe490992132492697,0x4909921326126124,0x26484c909c28b242,0x70aec10182030406,0x820820820a01820,0x80c1018243043608,0x6c101a01c3830406,0x80c104160820a16,0x820820a0182082ad,0x520d9e7c36c0f0d,0xa47c36797519fbc3,0x67e7b4561b0d86c3,0x672f397b6bd361b1,0xd86fc63bf1e0c17e,0x30d86c3648723b8e,0xc363b6186da6e0b2,0x2fa6c363b0df8c77,0x8bc182fc61b4da6d,0x3669f4d9b5c163f7,0x4d8efc63bf182c17,0x8d4c175395985c10,0xd820304360820820,0x820a0d82090c1018,0x23b0436086c10da0,0xdc38b04060f20823,0xb041050e41041057,0x20820a0d8290ed5b,0xe3b6078ed23e6b3c,0xb8ed5de3b3f3f22b] := by decide +kernel
theorem a43 : Q 344 [0x942,0x814a24820814a139,0x6841403c96862f49,0x5d884052ca87ceb,0xfc9f7c4e734a78c8,0xf951e856a941b44e,0xf54ab506f139d10f,0x2d53a11df8d234a,0x2d24a595d64aca5d,0x4b3a94ca589af968,0x55ba944c725652e8,0x59d4a77227d6482f,0x52897a1d0ea753a9,0x8517a98517b5c3bc,0x7bfda8a13c431427,0x876284f6a2c24330,0x3e47545ec4e174b8,0x8b85d5d175d08b85,0xc4cf170b0ee45d71,0x95c9c2e25c64ba2e,0xba9145161645d45d,0x45845845d45d45d6,0x1458bac2bb495a89,0xbeb66d65ad46ad6a,0xd6c2db5816b02d64,0xb9b4dcdacb5ab6d6,0xedad41fb3dd47db5,0x1a47d14ecef51991,0xd46cffb4c7e0126f,0xe0420101312bcc9e,0x920d674b39935d66,0x7b40a052cdac0e07,0x20904865905cb327,0xa0925b778c1fa96c,0xb39e267e3dc55519,0xc8ac8aab1592c08c,0x8c915914122b159,0x25b89125f15462,0x78a8462a64f82088,0xc6d169a25b45a6cb,0x39acca689ee49249,0x25804922b249125f,0x22a4bf82491d257c,0x38f81046c20c0ac1,0x6c1cc131d665307b] := by decide +kernel
theorem a44 : Q 352 [0x4945c52508,0xe29368a4f2292292,0x284c94238a68a6a1,0x1cd24524d2426492,0x1b0992492484c264,0x92493892493e90c9,0x242667f6af8d5cd4,0xe93eda4c38e9333f,0xa4ccfe9371844044,0x642e420910aa233,0x880304122151a8d,0xaa402a8929048855,0xc8e9522918581f0,0xa0e12da4ccbe0b33,0xfc3ab45c64e170b8,0x5c2eb95370b4e15d,0xc2ea45472ba8cc9c,0x4924ff1712892a8a,0x28ec8628a2d3e8a2,0x8ace22a22a213419,0x2ca1e2af2d84e261,0x32984e661371924e,0x404255d8d8493cb0,0x4a3092752493a917,0x15184aa082a0801,0xa41f11a0cd2d9a50,0x73626694cd999ae3,0xdae38fe169c2bb85,0xc2a395058ccdc284,0xf0a13c2e371a693d,0xc5c2a26aa28a28a2,0xd395145159ca8a88,0xa882c662b8d92cd4,0xe2b2d92ce64b2992,0xcf64b69924ff1490,0x58a4f2c527914914,0x9142668a4f2c5345,0x245349ee692486c9,0x9924ebe92132492,0x496490992492efa4,0x92497207ded06933,0x3fa4d29e9332fa4f,0x569371c564562b24,0x96031c122b159245,0x48ad29574231591,0x7442408222fbf45,0x68b8d12da4e2769,0x4d1998040440005a,0x4df50020320101a0,0x5030007674804880,0x11e7d16d46d1e5d1,0x3bcc8eecf47e702b] := by decide +kernel
theorem a45 : Q 360 [0x24a8fb205a021b8,0x9a95a6a10dc4dc6e,0xa8134d34d421b89a,0x6a11d6432269a53f,0x80806e2b332388c7,0x2e23ed88c40e2329,0xb88d662343b88c56,0xa94908eb14bd6656,0x595aad46acb25720,0x9d60d82d64b9b4d4,0x239b96376d286f6b,0x4c1eaef518e3d47d,0xb0ffa2bd4660f519,0x83cd62bc0bc282c5,0x175c2f385c2ed4dc,0x2eb85413e170b890,0x9e1491495451deb8,0x5c2eba8a28b88ec5,0x17509b97c70e6a74,0x987dc2688709acc2,0x688705dcc1041041,0x412182030412486,0x9b04104128f83082,0x8820926820301820,0x9243041049218209,0xc12192438516090,0xc90992634db9c5cb,0x69b89a6ca69b287a,0x6e664b71a23b218e,0xc863b218ee12938e,0xd363b4da6d369b85,0x12190c8643b4c0fe,0x32190f5303f8e15d,0xc2d341b0cb661f39,0x987ca66873db0c56,0x4e484209c0826824,0x1249fda04a22c009,0x2504e2924fec5409,0x488a9114534c6e23,0x419a5b3626694cd2,0x839b3335c7b5c71f,0xc2d385770b85472a,0xb199b85c2e170a0,0xb099b8d37962e351,0x35514514514160b1,0x4514160b15115132,0xb90bc968332b96c9,0x6732594c967b258a,0xc5171220b05140a4,0x8d9cd28f92517245,0x7e4873c927f92007] := by decide +kernel
theorem a46 : Q 368 [0x40005821021e7a,0x297a163a123e2b3a,0x2afa0078740640e5,0x8455f0821c80031c,0x834209d94d0b9099,0x957ec20991ca0695,0x5cd4899e46f35eec,0xd660f35a53ef6733,0x59ecd62b0c8003a1,0x3a10488559198019,0x284132150086492,0x82442a28a4341232,0xa02b22ca9148d246,0x7a506932dd265f25,0x94e9d5bae356a56a,0xd68bb9596a5246ad,0xfb5962a7a2500f52,0xb53a921358926921,0xeda9d0ec0b34ffce,0xd60b443a4d1fe0b5,0x982cf9e0bb9aa512,0xb52b2cca555ab02d,0x66564ee452b48cf0,0x2d60deab24ed2494,0x5d6591271db4a1bc,0x8e4691982c77ea35,0x982fb622f45782d6,0x60b43bdb7356ac0b,0x5816b2a7256919aa,0x5151d6423acb2daa,0xdaac93b492847596,0x276d286f6a417db1,0xdb9a9c17db113a2b,0xc16b305f6ed31fa0,0x5ac8505ac52f5967,0x52b8168509ec3b05,0xac9736eb565994a8,0xbca175b91dedb3bd,0xb623bc8e66da98eb,0xcd4ea3eda8c43e4b,0x59a8d66a343b9aee,0x6a94a95816b32b2c,0xa9356b56592bb527,0x6f55927692508eb,0x2c4eda50ded482d8,0x4ea31cf82fb620f4,0x5782d660bedda63f] := by decide +kernel
theorem a47 : Q 376 [0x39000e42e520,0x910a8006082a42a0,0x61276941222525d,0x82d9118a4523698,0xdda683b4b76b2c16,0x53b757cb2c10d820,0x304360820821b041,0x706c76090c10182,0x1b0db6c10de0dc38,0xb0406082c104363b,0x41cad04a3e0820e,0x2cb820838360eb76,0x29b71dacc774b337,0x9cc76b31d9ecd773,0x56a56a01e05ac0b5,0x953a905a457f5bf6,0xb2d4a256a56a7527,0xf6b2d4adb53b605a,0x47fe76b05f6ce8f1,0x305acc1733b4c7e0,0x8ec1018368208209,0x59c1041c58f04121,0x820305361bc1823b,0xc9ba4c0e080c14d8,0x20a6d3608395a0a6,0xc104135369b041c9,0xb075bbe683a1ace8,0x74ba1a6bf86b3e19,0xed47730c8003a132,0x1048855919801b0e,0x8c83682665032412,0x23d14209918a191d,0x2a4523491fe9dda8,0xcb749cd4653a4f6c,0x8ad52942b02d6656,0x5a94900cd5ad596a,0x4764ad4ad4ea4fed,0x644961d6da9d0ec0,0xb44ba8d13e0bed9d,0x1e260b5982e67698,0xfd008d6e4df1eb95,0x1cafe24f2bb82dc0,0x2e48159057741035,0xd06b20d0414d9a09,0x30d0c835320d34ad,0xe02a68a6a06ba682,0xa1a8d75226b91dc4,0x6831194dc4694f11,0x9cc477b119ec462b] := by decide +kernel
theorem a48 : Q 384 [0x3,0x6b92af85a70aee17,0xa8e541633370a0b,0xc2e170b4e54dc69a,0x557170a89aa8a0b1,0x45145145445c4544,0x54416337198dc968,0x37196c968af2594c,0x97ab25b2f6c809a5,0xcb42083a24b7ec0a,0xcc366499c86462f4,0x40052478bbb14b62,0x3398a5a714a629ec,0x515ec90846406150,0x4e81056fda19dd0d,0x181dbf790c9dc25d,0x858d8bbb14b62339,0x8a5314b4e29ec515,0x84400110a1082442,0xa0060723209c2002,0x454f4122153420b9,0xaa09d12a45230c6,0xe169c25b359cd665,0x384f6cb4d5a92d68,0xbb9596452a91ab7e,0xd659d4ae2706d539,0x6453b49213589251,0x58ed91c882cd3ff3,0xb582fb6938982d66,0xb99dab349208244,0x10436802a0a6ad08,0x40150dc8248814a5,0x890f9078b78e6232,0x9e2cfe3da1580032,0x802204005229a1,0x10d48054c0a9a08,0xa369068b68e68b3,0xe2329a3da1584400,0x19099482442a0060,0xcc8400499a50488,0x549082a42ab6742a,0x9148c31b85a7096d,0x96730594e13dc2d3] := by decide +kernel
theorem a49 : Q 392 [0xc0783,0x433a1021a765010c,0x90508b50ce840869,0x99504e8c724ea05d,0x25cf4ea76d418b9c,0xb769ced29971cb7f,0x69ef915cf64562b2,0x4560b6093df64914,0x12632aa62a118ac8,0x3a2130412d69baa,0xd06ab15aacb6ab39,0xda53559ef6b8c9f8,0x5a70aee170a8e541,0x633370b8505e170a,0xce54dc69a2e15135,0xd05a2c5058a28a2a,0x22e228a2a22a3eb3,0x4f92ed773ed92e26,0x4bbd92e664b59820,0x8208203018208a43,0x4104104ace0c20f,0x20822e0410486080,0xc10492190c104521,0x82090c1218a43a5e,0x6090c5d4531eece1,0xe5b31a6bd36534d9,0x6bd367b098ac361b,0x2186c761b1d86e1c,0x5e2d91d8ec363b0d,0xc2890c364321da5b,0x7218ec77ae2fc70a,0xee19da0d865b659c,0xe76533039ed862b1,0xc80e81c84c841221,0x5746629006482642,0xa1d1b5480f5d2420,0x9118a191d2a45236,0xb03d47bbb4b769cc,0x1660fb4f7c8ad2c8,0x5a564030de5a9c72,0x176455fcb328c796,0x5a94a8aea175399d,0xed33bdb232e67320,0xbdd8b5cb60b3984c,0xb5e0b2982cf60b15,0xc31c8ac564863825,0x8247719244049ec5,0x57a88462b220e884,0xc104e5a6e6bddf22,0xbe4b7c9ced29f27b] := by decide +kernel
theorem a50 : Q 400 [0x54a4b,0x2d66565914aa46a,0xd6acb3a95cb06d53,0x96453b493fb59645,0x63b647220b34fa8e,0xd60bed99be260b59,0x82e676acc02000c8,0x4020110200292bf8,0x8043b3a402a6054b,0xdf0051b48345b473,0x45df5994d1ec0ac0,0x20004064023b4082,0x80802204004020a9,0xa981500808c8e9,0x68b68e68bae494d,0x1ed0ad2850294490,0x410294272d082887,0x92c0b8bd2417504b,0x20f16f1cf171cd29,0xe3d820821b0de2c1,0x410486886082082,0xc836820820a00820,0x824344304121821b,0x486090d10c165e7,0x486082490fd48c6,0x8332396cc6733196,0xfcc6ac74d9ec562b,0xe814808840b0824,0x42bc8cc7200c104c,0x8547216a90063e49,0x82442a868752914,0x882d81e6b419acb6,0x6b3982cefe6b3daa,0xc560008081500104,0x6088577091802c8,0x48c0e822193d008,0x9de9068b68bbe8e6,0xcf29a3d815a0920,0x6493a1220821b40,0x1510410054172092,0x205296273e41e2de,0x399253c5d7c7b42b] := by decide +kernel
theorem a51 : Q 408 [0xe40ec72,0x1d003e4bee076ad4,0x3b5687523e854760,0x1820a90a8092091,0x1e8ae8416c88c522,0x91b636d341da5bb5,0x960b29dbabe59692,0x42bab423bc5a0de4,0x96da148e5a14892b,0x428879605af70a2e,0xaa5d0a654a1bd0e8,0x7569ea5b659cc265,0x3d4c8fa9ee969a49,0xab5a8779605a952,0xdb5ab9cb42b92795,0xad1df8d10f2c28ba,0xa975ab95e90f43ad,0x69a0d465b51b2c96,0x5351991d47ab35b2,0xd2485a5648361b4b,0x6cb4291d0a449596,0x5a21e05a21e145d,0x4762ea837a1d0e87,0x43ab4f52db2ce613,0x563ea7bd4574b4c3,0x61b2186c766070d8,0xec36c8ec761b1d86,0xe144861b2190c165,0xe7218ec77ae2c370,0xc33b698acb6cb399,0x81ca66073db4da69,0x242acb02d0ef02d0,0x6d2db2d6ae742b92,0x6d5922186f0a282d,0x362ea837add6e875,0xad341a8cb6a36592,0xd58ea3d5a8dc66b6,0x5f23b218ec863b21,0x8ec165e71da6c769,0xb4da6d376f243303,0x90c86432190c1660,0x721db6b4d06e32d9,0x87d96687299a1f56,0xcb6587400110ad08,0x2442a00e41a105c8,0x5400c224b0e82444,0xa4a09c2082447a91,0x48da63735a0ed2dd,0xacb36f94edd5f2cb] := by decide +kernel
theorem a52 : Q 416 [0x180c,0x7830190c061b01c,0x3830180c076965c3,0x6038512180c36032,0x190e14590e187c68,0x37196fc6cb36f94f,0xc7ab45b2c361b218,0x6c778b0d8ec370e2,0xc360b1d8ec363b0d,0xc28a2c861b2190e1,0x4590c763b861303d,0xaee7db337c4cc0eb,0x3303ccd16b300345,0xb600443214210452,0x3085400c01820025,0x4a0910a921054855,0x4e895229186370b,0x4e12db2ce60b29c2,0x7b45a6390032007c,0xb6c2b420ea46d0a8,0x6082a42a00612a,0x504889490820911e,0xa4523698dda683b4,0xb76b2c1653b757cb,0x2d5a928702d60d82,0xdb6b2a7220b4aa45,0xef5bf6b2cea572c1,0xb54e5914ed24fed6,0x59158ed91c882cd3,0xff3b582fb666f898,0x2d660b99dab30180,0xc065f70190c061b0,0x180c070963c36038,0x512180c3603a7060,0x32190e97990e186a,0x6d31596fc6735994,0xfc67b5db4ed1d90c,0x76431d90c774bcc7,0x69b1da6d369b4dd3,0xcbcc866072190c87,0x4981c864321d34fc,0xed773ed9a1e26687,0x599a1e675b59801a,0x2db01b0884432076,0xa141b50845238854,0x3600199080092091,0xa8a10548556c885,0x5229186370b4e12d,0xb2ce7a94e13db2d3] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25)))))) (A (A (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (A (s a33) (s a34))) (A (A (s a35) (s a36)) (A (s a37) (s a38))))) (A (A (A (s a39) (A (s a40) (s a41))) (A (A (s a42) (s a43)) (A (s a44) (s a45)))) (A (A (s a46) (A (s a47) (s a48))) (A (A (s a49) (s a50)) (A (s a51) (s a52)))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk B p10u3d2 p10u3d3 424 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem a0 : Q 0 [0x216eb057b,0xade6eb61825dd6f3,0x75beda9efbd9b0e1,0x6fbd9d6f66c3013b,0x5beb6d6f79ced86f,0xb3db85cf67bd5b87,0xde0eddf3d9ede0e2,0xb56c6aaaaab63546,0x72ecd54616aa2aaa,0x3391d0d535aa8ab2,0x98d1e40ae8ab2d4c,0xc7534577cd6d145a,0xa3300f98d1551961,0x6f3780bb85e167b8,0x59ef56e1f99b77e1,0x62bc677882ff1f6a,0x78faebb1ba7f1198,0x2dc15f8bb8d0f1c4,0x67237cf92f175778,0xd0f1a1d4e860a703,0xf813ddc497eba8bf,0x49601725d6dd45fb,0x2377d3dbcddc9f15,0x73d9edc9f15f7279,0xee66ddf7278ae195,0xc39b87504fc3abce,0x1d5773b04bc233d6,0x135c24b86119ecf5,0x8410ea3519ac08ea,0x35d9ac11fac24b35,0x92c02e4b9deb4eba,0xea8bd5d67b79bb5f,0xdc2e7b3dbc7e1aed,0x7f6efb5fcf6d7f15,0xcbb3965971d9fb8d,0x4e519b2fb9599659,0x6872e35394660879,0x5994c753b1b3680d,0xd9952663e6565776,0xbed945cb23e717db,0xcdcf6e177d9ede2e,0xe1f7d9ede3ed5f7d,0x8ad185a28a2cbed1,0x85f74c2bb44670a2,0x8a207f45468c2bb4,0x4670a2cf36bcf470,0xa293e615df33bb51,0x5b30a2d975b0de6,0xe7b70bb0cf7ab70f,0xb9ddbbec33db0c57,0xc81ddde466fbc9ba,0x33e40deeda06776d,0xd9bb6baab02fba33,0xe40aee813d566b02,0x3ba6b752603fe6a7,0x6d6d1793e467680d,0xf9b5e7a3b7949803,0xf949f36da7b79b9e,0xdc2ee0f7e3b83cf7,0xab70fb83e66e0fb9,0x82c05fae6f509e8f,0x509d6f509aedade0,0x27d46613d403ea32,0x5ea4b5192c02ea31,0x984f54982d269300,0x7a4d769300384c16,0x139db5bc26130984,0xc268b09bae671df9,0x9c33f57ab6e3b87d,0xb8f336e3ccdb8ee3] := by decide +kernel
theorem a1 : Q 8 [0x1b6db86,0xc361b1db6dc863bf,0x186db63b0de21bf1,0x86c37c30d8efc61b,0x6d8ec360b0da6fc6,0xd471d86f19dda3b4,0xd82d363bc586f078,0xd4ed07fe29b6a7bc,0xfca6536a7d15e32e,0x536a794dc4ed5f59,0x8ae5d9cb2d4e5c5a,0x9f2e32b34e8d9a9c,0xadba9ba1e5a9ca0f,0x797194172b35395b,0x78cecc78cb6aeea7,0x898c166366a6636a,0xbb20b65d78e2df72,0x3f29b7ddf6f5f29b,0xffda9ed5f73b8ada,0x9ed5fe41deef2d47,0x75b7cbb6839ddb5d,0xb5dadf20df75b7cb,0xa0d755daabb6b6ab,0xb419fcb6edc5f2db,0xb79b79b57753b527,0x6d6d276dab36cb94,0xca6e0f59b83d6653,0x29b83df8ee0f59da,0xc7a6da417a3a417,0x482e9d182ea74b6f,0x46e87b6925ea0b35,0x82cd60bd19adb60b,0xb417682edad82ea7,0x6d6c161309b55e76,0xb0582dd60bc5e8d,0xd0e5379f94ca6e77,0x7afb71ca6e7778fb,0x9dc56e7729d8c673,0xb19cac668b19b7fc,0x66eb74f8ce160971,0x9a2c6728fd9d4e16,0x77458cc05f3b45c,0x8d16eb6b3b85de8e,0x7b3d9ef56e1f99b7,0x7dace2b55bfeaaa3,0x391cbb355185aa8c,0x2d555556c6a8cc17,0xeae6d545594c68f2,0x6f45596a663a9a2,0xbbe5768a2d519e6c,0xc68aa8cb0b79b9ed,0xc2f0b3dc2cf7ab70,0xfccdbbf0b15ece47,0x5391cedd3f2304fc,0x8d7723d9c8da9fb3,0x7d819e16dffd1d8d,0x77637d809dadef3a,0x9c11eb73b3db85cf,0x67b8dbb87de0e7b9,0x9b77e36e2b46168b,0xad185a2bb65f6ece,0xe119bae161a2bb45,0x105ba3aa30aed119,0xc28b3cc36c2bb46c,0x70a213e615df33bb,0x51d598516cbad871,0xdf3db85d867bd5b8,0x7fa6ddf619ed862b] := by decide +kernel
theorem a2 : Q 16 [0x4b0c384c2fe,0x1349b75dcef1309b,0x55d265370794c273,0xb4984d26dc709bcd,0xb8e17749f4c272b6,0xe385bc2ceea76f3c,0x4c2720f6f394dd4f,0x17f4984dbcecb753,0xbb5d26dc7753b91d,0xc7f04f25b9ddc7e5,0x371fded264b71fb2,0xdc7f16749b71dc7f,0x35749b71db8e5349,0xb5be12f01f49b75d,0x26dc749b71e12eff,0xf49d6db8ef0749b5,0xbd26d6f49b71eb70,0x1f49b9ddb8e5349e,0x8d27a349f4d26dc7,0x49b9df46f0749b71,0xdb8e15f6a3b6daae,0xdbc5b6e56db747b6,0xf16ef76de2db728f,0xd9b6c2aedb7f1e2d,0xb7b3077e2f060c76,0xabbaf16e9f29c5dc,0xa6d5f76794ca6ef7,0x6efacc560374780c,0x6dbc186db6e030d,0x80da8f280da8e030,0x180da8e036d849c0,0x61b01da030da6c36,0x396a7c86fc69bf1,0x86f16036dcb53e42,0x9e1b01da9b9437b3,0x91f94ca7b3767ecc,0xa65329b6ddbbeb31,0x5b6df07e3c1b55dd,0xef83f1e0c20f836d,0xbe0dc4edb76dbba3,0xda9e0e7f1b51f46d,0x476abf8e08ed4f6e,0xb851e76dd72994da,0xbeecf87b94e03e53,0x873b77d662b6d84f,0xdb6d47743b6daae1,0x376de2db6d476d84,0x7db78b6db0db7e3f,0x1e2db7a3ade2f07a,0x36abbaf16e9f90b9,0x4e07eb37af94e07e,0xef77e3bc9d66036a,0x380c060301b51c06,0xdb0db6dc061b01ca,0x36a380db783e180,0xc3603b4061b4d86c,0x72d4f90df8d37e3,0xde2c06db96a7c84,0xbc3603b537286f66,0xf3fa1394f6721fd9,0x94ca6536dbb77d66,0x2b1db55c761271d9,0xfc63b21e2da8eef,0x71db6c863b258ec2,0x3fc31d8edb7838b7,0x90c7783258ef863b,0xe1f8f86117218ec1,0xee0d72190f064b21,0x90f1643c192f464b,0x87fa4329bcfe29e,0x536afbb3e29e538a,0x794e18eddf598ae1,0x95c36c3a841e1d61,0xd6161eb5385b6c37,0x43db092e1d6185b6,0xeb05dbac20bb6b60,0xba9db5bd690592c1,0x7a325b55f5d7575e,0xb8b61ba1ca6f3f6b,0xf94dceef5f2994da,0xfeddf6bf8adafe53] := by decide +kernel
theorem a3 : Q 24 [0x651,0xed855192282f4228,0xed56e27c1b170ace,0x941753d8478505e8,0x4513fe0d8b8505e9,0x4db6d1477ad0588b,0xc5c2b21379eb4d49,0xe4d8a68a0b34c628,0xec17e3d6d2fb175d,0x48aceabbd6da2771,0x4762a6c5645e496d,0x970cbdac96fd771f,0xc13c96b325bc7c36,0xdb70d86c363b7138,0x6c77e30db6c761bc,0x69d186c3626f0d8e,0xfc61b6d8ec360b0d,0x8ed363b0de33bb5e,0x63bf1a6daae3b4d8,0x2d363bc58ef176bc,0xeb7882da9ef3f299,0x4da9ed5f2994dc4e,0x53713b77dcee2be4,0x4ceef2db7dba1dd6,0xdf225f76d12bbb6b,0xb6bb5b55893dd6df,0x22477447eabb5576,0xd6d569311bf3e3b6,0xb78b743f2dbb5e75,0x3b445fcdbcdaf3e6,0xb76a4edada4edb56,0x6d97bddadc1eb370,0x7bb3ef713707ccdc,0x1f7346168a2bb459,0x7da30bee98518576,0x88cd779345768889,0xd151a30a30aed119,0xb2f3e6195daf3851,0x49f30f30aef99dc2,0xbb6b6f385170a2d,0x871b69a0d86f5f65,0x9cdceed5f619edf6,0x2be443eef3637467,0xcbb6885ddb766eda,0xef220f7467cba207,0x559ac3feedaabb43,0xefc8ced79aeed45f,0x233b79b5e7cd6ede,0x5261c7e6d49db6ac,0xdb2f287b5b83ee6e,0xfedc59e26e0f59b,0x83e660b0f7eb9bd4,0x27a3d427e3ad879f,0x56d84f509ebd30ef,0xa8c97a92c3aea36d,0x84f525a8d260b49f,0x8d261cf0982d2693,0xe384c2613d184e7,0x613c584f16139db5,0x5c261329bcfca653,0x6e7ccbdb8e536e39,0x4db8f336e3b8ed0d,0xfd36d20bd1d20b7d,0xd20ba416bba467a3,0xc9db492f551d20b3,0x582f466b1982ed05,0xdb5b05da0b5ddb5b,0x9d6ed6ab82c260b,0x5db3b6ab82d160b,0x45e8f262b8db4d06,0xe772db71dffee772,0x9b9dcf6e776dfead,0x57e9daf56ab86df5,0x986bf50994f4653,0xd5d613d426d7fd51,0x6d7f0d384fa7acad,0xafe19f7a7bfbf56b,0xfb79ed7ac31c26d7,0xf6e394f575c83e2e,0xe136ebead7f09b5f,0xe18edf7d516d7f7a,0x3865dd4eea729bd3,0xef613d5d4ed37a7c,0xa1c26d7f7a7cd3db,0xce537a7c53c260b7,0x53b4dbcee4f09b5f,0xdbcedc709cec273b,0x9b5fde717709b5f,0xdafe5309cac272b0,0x9f4c26d7f09b5fe5,0x6f4709b5fdafe18f] := by decide +kernel
theorem a4 : Q 32 [0x28e905d,0x213e9d20b14fd383,0x5d20b143d32351d,0x24b51a8dc4e6b12b,0xa8cd6a37d9ac42e0,0xbd1dad4705da0bd1,0xdb6309b89eb61e7b,0x5bae1305e8c16fb0,0x5b5bf462ef05b55c,0x16dd705bcc175b0d,0x7dad67db73bc4db8,0xeb373bccc36db70d,0xa2c36db70df8c76e,0x2721bcc76e270df8,0xf16a7c23395e4c36,0x1b16386c77e30db6,0xc761bd4363b4d8ef,0xc61b6a38ec378da3,0xbf1a6daae3b4d82d,0x363bc58ef1708cdb,0x78ead4f2994ca6d4,0xf76794ca6e2729b8,0x9dbbfd315b6dd162,0xbf45b89c52e8b713,0xa2e568b713bedc4e,0xdb7713b6dda9f0b7,0x13879eb6e27adb0e,0xb6e27713caf26e87,0x6a7caca6536afbb3,0xca65329c85de4edd,0xf7838ac662e719d8,0xf26339d8b7c672bc,0x9ba7d1633b18cc56,0xe33618cd1633a9d4,0xf475b458cfa73b45,0xc8d16eb6b3dcc34f,0x6b59f6c2ef13793a,0xcdacf3356a495aa1,0xca35836cb6dd00f2,0xc8a56db1a86111ac,0x6b403cb5a95cb06d,0x736891f2c882d76b,0x9c0b34178360bf1a,0xe6daded5439105ae,0xd7368b5cd0efa4de,0x5ad34c783783791c,0x8a8db2ef4f7f7a8f,0xb6a359859e26a399,0x8a131459e2920b14,0x9d6de98b0922c7e4,0x57e28ec9149258b8,0x92c56e2314586961,0x924b147648b4924b,0x171118a230588ed1,0x189bc4623f245118,0x89c462072496490c,0x926924964fa492c9,0x61d724976d6c9d49,0xa492582f46492c96,0x2af2486490c97497,0x566d976f3dad67db,0x6f3c4dbce2a76f3c,0xce195c39b87514fc,0x3af8de629785b7ac,0x3ac2c335c24b8758,0x7561c23313fa8d47,0xe3358a3f585466b0,0xff92c3ae4b6abeb4,0xa8c97ae2f5c5c233,0x6deba94de7ed7f29,0xb57e43e5329b5fca,0x6d7f6efb5fc570ca,0xe1b61d450f0eaf38,0x758755dc23361e4e,0xd84970eafb85b7ac,0x20bb4176d6f58416,0xbbb6b64bb75a417a,0x325cef5d6119b6f5,0x45ea8b61e4c571b6,0xbfb7ddcee5b659cd,0xafe536bf9edafff3] := by decide +kernel
theorem a5 : Q 40 [0xda8e030180c06d47,0x1b6c36db70186c0,0x7280da8e036de0f8,0x6030d80ed0186d36,0x34f0d80e5e437e34,0xdb75c378b01b6e5a,0x9f239f0d80ed4dca,0x1bd9bb9e84e73d99,0x6f66738994db6ee1,0xf658ac76d571dce9,0xc7643f18ec87e36a,0x38e5c76db218efd1,0xd8e3f863b1db6dd1,0xe431d92c77c3e18d,0x1f87e3e18e1c863b,0x258c9c864325f0c8,0x78b21e0c972b258d,0xffd219cddcf14f39,0x9ccb70c729c31ce7,0xc786bb2c561b6db,0x86c361b1db6dc863,0xbf186db63b0de21b,0xf186c37c30d8efc6,0x1b6d8ec360b0da6d,0xaaedd71d86f14d8e,0xd360b4d8ef161bc1,0xe2eb4d8ddf105b53,0xddce7339b53cb709,0x729b89ce6e2770fb,0x2c569b1b790d36db,0x713ba1c86db4d8d9,0xc869b74790d36433,0x190c6bfc31ab90db,0x69b1a790f8634721,0xa6f8693e1a6dbaf8,0xb743a6db69395a6d,0xbae9b6abb75d369b,0x31a6c62e9b4da4d3,0x6dd731a4ce6ee739,0x9ce32efff8cb9ce1,0x2f1384bb87db7f73,0x4d8cfc869b6a390d,0xb69b21a6c66e434d,0x90cc643adf232f21,0xb6f9218c9c869b76,0xd55a6c63e9b6eba6,0xf169b6da6d363174,0xda6ed5dd4d369bb5,0x3663b596e5f399cd,0xc1ecb707b2e26537,0x7b87de2ecb4d8c3,0xc869b21a6da8edb7,0x77b90db69b74790d,0x36433190fa69b21f,0xc60e436df0c869b,0xe184d469b6a3a6db,0xae9b4db75d369b31,0xa6d36dd7c5ba1d37,0x834da6c26dd79d98,0xc26737739cce7197,0x2dc25dfff09729c2,0x5dc3edc76dfdb084,0xe1d6570b6f587595,0xc23335c3af4e1d5b,0x6ef314bc2dbd615d,0xeb0b84672b17fa8c,0xd60b6dbda267d610,0x5c2ed10f84c3df6b,0x55f5a4161bf09cef,0x5c5eb8bd517aa2fa,0x76b6bfacd67db0c3,0xc4fa73346b4a1a72,0x8d60da8db6e80795,0xb914adb63495aa11,0x67ad9b403cb5a95c,0xb06d736897f2c882,0xd76b9c0b56e0d82f,0xc6b98577b550e475,0x5dae6d17b9b9b49b,0xcb5a698f06f06f23,0x9151b65c36f6b51f,0x6d46b30bfc4d4733] := by decide +kernel
theorem a6 : Q 48 [0x2c8a,0xface9f509e8f509f,0x8eb644fd5b613d42,0x7af4c88ea325a8c9,0x643f51b6c27a84d4,0x6934990dd27e3499,0xbc260b09a4c2613,0x9cac26d6f09e2c2,0x78309b5bdbae1309,0xc4e28f1341b6bcb6,0xdc729b71e26dc770,0xfb71dc76909e9b69,0x5e8e905d4df6d67,0xa4660b6a7d20ba6d,0xa497aa8c83f48cd4,0x7482cd60bb41753b,0x6b60bb6b60bb427d,0x36b784dadf6cec16,0x1305e8d179305bac,0x160b6dfbfdda6837,0x3b96db8e7373b8ad,0xcee5373b9ee9f1e8,0xd074f8c82f4db536,0x19ce975903c80f48,0x2e905cae945b8dc7,0xfe0bd1d2f371b8fd,0xdf5e83a5c6f6b8dd,0xc1e73a5d7e398fb7,0x9ed74b8dc16e27a7,0xc60b71bb89e1cf4a,0x2dc6ef477d79ce97,0x238fbc7ce0ba416e,0x377d7cb3c16e377d,0x7cb1dbcf13b5c6e0,0xb9ddb5305b8dde71,0x77b6b6e3778382ed,0x5b8ddbced305b8d,0xdbcecb05cac172b0,0x5e8c17a305e8e56f,0x4705b8ddc6e3df6a,0x3b6daaedbc5b6e56,0xdb747b6db6e3976d,0xe2db728f75b6c7ae,0xdb71b7e2db7b319f,0xe2f072b187baf16e,0x9f39c5dce6732dc4,0xca6ef770fb2c5603,0x74780c06dbc186db,0x6e030d80da8f280d,0xa8e030180da8e036,0xdce9c061b01da030,0xda6c6ce1b01ca9b0,0xdf8d37e30de2c06d,0xb95d69b1e786c076,0xa6e50decddce7339,0xeccb7b339c4ca6db,0x770fb2c561b6db86,0xf061b6db86fc63b6,0xde0c76e270df8f16,0xa78edaae1b0d90c3,0x63bf186db63b0d82,0xc363b4d8efc61b6a,0x38ec378a6c764305,0xa6c778b0de0f175a,0x6c78f890da9f1473,0x99cda9e5b6eb94dc,0x4e73713b87d962b6,0xdbe0fc7837138e5f,0x7e3c1e8f06db774,0x7b89db6edb7747b5,0x3c66fe36a3e8dd1e,0xe276dbb53c77e3b7,0x6a7e8ce6733996e1,0xce53399ce1cee1f6,0x58adb63af6db51db,0x6d571d3b6f16db6a,0x3b6c71edbc5b6e56,0xdbf18d7f16db95d6,0xf178395f4dd78b74,0xfc3fce710f65b2e2,0x710f77bb87de0ecb] := by decide +kernel
theorem a7 : Q 56 [0x19953,0xc676319cef26f879,0x5951c668b19d8c66,0xd4f19941c668b19b,0x5bea6bb25fa2c67d,0x39da2e468b75b59d,0xc63ff41b2cb6f076,0x585bca6d67d58e40,0x390c801a2e8f003,0x46b082442bcd8c32,0xe85580188c20b90a,0x8018e51a4b741220,0xc6007cb51c72caed,0x5a682d521948d2bb,0x63e4a7e6911c26d,0x6c00d05c9b6a452,0x26b72fbebd066b2d,0x9ad96167299af56c,0xbcd929bb2ee0d770,0x4765b652f293b34b,0x34b2fb55b24b6696,0x5174cad919aada8e,0xab28f939c95f4b34,0xaac9643f25b75e9c,0x5bb836466dba5da4,0x974d28b39bb9dc6e,0x733996dc6e738994,0xdc6f15f7278ac509,0x8b1c71492182ca2e,0x28ec9b4526de4a1e,0x2b248a4ea2c24b28,0x388c5249628ec565,0x5648a492c584464e,0xf15462311929c476,0x88f9245249623237,0x924b2786492c9643,0xf25d25bcc9219243,0x24924964a8c9a497,0x4925d2f324964b27,0xf93a93ab2dcbede7,0xb5b2cb6de729b79c,0x9eede778f80dd1e0,0x30180c06d4701b6c,0x36db70186c072bb5,0xb0180c06d4701b6c,0x9de030d80ed0186d,0x364970d80e5a9f33,0xb0df8d36e270de2c,0x783e6775b0da6ed,0x4dcb6ecddce7339e,0xccb6db739c13ca6d,0xb770fbc5c568d692,0x41b35b6dd06f1ac9,0xd6a672d0a46d5da4,0x89ce836235ad4ce5,0xad48a0da4d9a1349,0xe5a15c9a9349bd68,0xefc69d4dbcf0ed5b,0x8dd69a0bd4a77434,0xa2d73c937f43ad51,0xb97c7de835196dc7,0xe5351b2d47ab349a,0xe49ac92de64b2693,0x3c935366b2639243,0x355649a49b692ea4,0xc97e2364964d25b9,0x22325793c311929c,0x9349352623559a93,0x7493e6a6d96eb9a9,0x3a5e66b26a4e9799,0xbcb35b35369324b9,0xa9b34269334d36d3,0x7949917cd49a4c86,0xe6a6cd4d9a9334d3,0x5266da93ad9b69a9,0x36dfbfdc7ce8371f,0x923dc7edbf71fded,0xc7fab31921fd31d8,0xfd1998fd31b7ffde,0x48ffef3e98c8ef43,0x1998e8743f48df43,0xe7d31ceea7c919f9,0xadf28b318ccc73b3,0x1d4f9e48bfc98d26,0x63e4c7c98d96e5f9,0x67a0de2ee378b96d,0xe2ecb9ab94de2f33] := by decide +kernel
theorem a8 : Q 64 [0x5a5e7a6d61d20,0xb2efd20ba417482e,0x574b6cd74975cd60,0xba5474a8cb9f4b6d,0x27682edb5a8fe305,0xda13b6eee132cbdb,0xd30582c16eb05e2c,0xb6f2f2d96dcee5b7,0xafbb3dcefab707b8,0xdc1e5b05971f5099,0x6ff509e8f509ea13,0xd4272bd5b65b7519,0x2cb5fa84d4613d42,0x65a7d5b6932cf82c,0x26930982c2659705,0xb51c261309bcdaae,0x130984dd613c5f6e,0x6ee5b2d96cb6dc77,0x67b71fb6e77b9b9d,0xfb6cbed976b6cbad,0x57adbbdd96dd35bd,0x6966979b258f65d2,0xc3b2db25b34b34dd,0xbd9b4afecb51d27c,0xd3cdb777669c5bb8,0x3a4261379b55e9a7,0x46f2f2d96cb65bd1,0xbd7db8ef5fd19edf,0x62be5975e6cb6c26,0xcd2cd2f36466ab65,0xdc1aee08ecb6cd65,0xf66966a74a2d919,0xbccaefcba3d95d9a,0xc9af4b34c2f92438,0x4c8aeebce9c5bb83,0xa5da5e613213d28b,0xa517a341b8dd96cb,0x2d861ca7a3d58558,0xcba006ab747801a,0x358439488579b180,0x390c829b801c71c2,0xb90a80184da3499,0xe824418c00f96a38,0x4db2bb569a0b5486,0x5234a2c18f92b79b,0x3a709b41b0034172,0x6da91489adcbe417,0x419acb66b6585fca,0x66bd5ba3d16d4782,0x3e0ca2f83f1e0e56,0x8b747ba3db6e4c7f,0x1ba3f670b6db913d,0xbafe36a3d77de793,0x743f8dbaf2be9d4e,0x5673399ccb70e787,0xfc4ca70e770fc6dc,0x568d69d46b56a0d9,0xadb6e876eb55c565,0xdca356e86dada76d,0x95a48a5e8364ad6a,0x672d6a4506d26f1b,0xad5ce5a15c921349,0xbd68efc69d4dbcf0,0xed10f13ad2417a94,0xee86945ae792b3e8,0x75aa37fb903d06a3,0x2da4ca6a365a8f56,0x6b779293bb83b5d5,0x1943ddb5db6b6eba,0xd56db775f66b55a8,0xcd66b55db5b5591f,0xedd1f2e8f51d6dc4,0xe44fe6b76b89f9ad,0xdbcdb5be5a9ea335,0xdb5b35957f46557b,0x6b76d6c80e836596,0xdc1e5365b2dc1fab] := by decide +kernel
theorem a9 : Q 72 [0xc1b6d,0xa8f0476d989db78b,0x6d985db6e276de2d,0xb6c36db75cbfee8f,0xf1e0ea0fa3747f8d,0xd1e5bfadd4db6e5b,0x2dcc7cb70e72df6d,0xd9f31f3d8ac563b7,0x138ef06436eb8eda,0x8e3b6de0c86dd71d,0xb55f5e98edaae63f,0x1d90c76436ab8edb,0x6431dea3b4da6c86,0xd574db51c863b05a,0x6c864309d243c590,0xf07acae979fa436b,0x7cddcb65b2d96dba,0xeecf6eb96dbae7b6,0x18acc6f83f1e0dba,0xe61fc1f8f0660fc1,0xb6ddd1edd72ffba3,0xdb6ee8f2efba3fc6,0xd47d1d6dbaedd7e9,0xe8dadedd72d96cb6,0x5b873bb3cb65b873,0x9ec562b85870d3a3,0x875e9c3af4e185b6,0xeb317c32a7875875,0x87595c2db953dbac,0x20b87595dad47d69,0x9d2f3d656136abe,0xbaeaebd717d3a179,0x6cb65b2df6dd9fd3,0x3db0c56c32d80da8,0xe0301e0c0603c1b6,0xe08e036d98fcc6e0,0x30d80cc5e0301b6d,0xb716fe180c36036d,0x9ac07c30186c06db,0x3580f865f7e1e8c3,0x78b01b6cd65cf55a,0xec36032db963e50d,0x96de5f4272dcabcb,0x72af2df6dd9f2af3,0xd8ac563b6ab8ec86,0x6271d90fc63b21b5,0x5da8e61f1db6c863,0xb9538ef863b1db6f,0x16431d92c77c3e1f,0xcbefc36a390c765,0xd7e190c864b2d792,0xc878b21e0c965a72,0x5bcfd2196de5f14f,0x2d96cb70c790fc31,0xcb70c73d8ac570ca,0xe1a4c2f0ea60f875,0x87587595c2db35c2,0x4b8758616de2cbde,0x6bd6151c2a32e7c2,0xd47d6909d376f099,0x69e9e9ebaeaebd71,0x65b797b5fcb65b2d,0xbd7dd9ed7f3db91c,0x56e472da6cc0e434,0xdb89c869b6db90d3,0x6d5774797fc86db4,0xd90e54e43e190f87,0xc3e197df86db4d90,0xcbdfc34db51fc69b,0x4da4d369b4da4cb3,0xe934de2d37834996,0x5d272b31a6cb6f2f,0x2d96e12e5b84bccb,0xe12e5b84beadc6e3] := by decide +kernel
theorem a10 : Q 80 [0x65f6cba,0xfb75d79b2dba746c,0xd2cd2caad975e6cb,0x6ce6ecd2cd2ca4f9,0xa79b7c6cd8e99582,0xdb6f4e2d96db3636,0xa3d3c84dd9dd34e8,0xde5e5b2db83cb7a3,0x2dbf5e8afa33dbec,0x570b0e1a7470eba3,0xd7595c2dbd61d613,0x97c24b87595c2dbd,0x61d6149dbacaed6a,0x3eb682e1d426136a,0xbd2f3d7174e0e979,0xbcf5d7a6f2f2d96c,0xb65b6e3b57fa65be,0x99ed862bb4e4f4da,0xdb61ba1e96d82ce3,0xf482df7482e9059c,0x5e9359c3e96d9c1c,0xd6a337fd20b3582c,0xdef4a4cddf6b51c1,0x7a3c5ba1ed6d82f4,0x7d3499b3ed05a4c1,0x6697b4160b05e8c1,0x72b0582e9706ff9a,0xdcefdb6df9cdcee,0xecf73b9edc1f7334,0xdce49b13724866a8,0xc934d649b0aad864,0xa26926fac9d4d36f,0x93c31192232446da,0x711a269269b5c951,0x9a9335366a4cd49a,0x4cd9e6c293959a8a,0x4cd8e6a6cd4d9bcf,0x269a6a4cd099a69a,0x9349999cd499b09a,0xc9a9384cbe6a4e15,0xd9a133426e36c3b4,0xd06e3f6d7b8fdb9e,0xe3f35fb8ff57c9ad,0xdde5de616eda6af7,0x6d76d5dba33e556a,0xb74d4eabb5d359a7,0xdd19f2d47e5a8f6d,0xa697b79e6a6d4749,0xf36f36f20b32ff3a,0x3b5176a2dc6d8769,0xa0dc1e5b707b2dc5,0xe53707ccde2ecbb4,0xd1f4db482cd0f482,0xdf7482e905aee919,0xdb499fcd6a333bd2,0xb3582ccdf48cc17,0x682fc76e8c176db5,0xbd1a4cccf682d260,0xb32fdb3b0582c168,0xb05a2ee6deff9dad,0xcefdb6dfc4dceeb3,0x73bccdc1eb397672,0xcb539716a7cb8d4d,0xa9ed679466cb53e9,0x66596a72995e5c4c,0x9f28cd472b32e33b,0x31b2bb79b2f3b5e6,0xccbc991e5b1a4cc6,0xc98d945e2eb6416f,0xb8db4d06fb2db2ce,0x6fb15b9ddabefb3d,0xb51db6d576de2db7,0x2b6de0e08edb7139,0x87db78b6dca3d86d,0xb303b51f16db2f3b,0x51f17832e3bedd78,0xb74f96e2ee5b2d96,0xfb6ecf77b9ec562b] := by decide +kernel
theorem a11 : Q 88 [0x8c2d165f,0x68c2c346145770b0,0xd119a2bb45b67874,0x626e8c28c28b2f3e,0x5a8f0caedf1c38b4,0x5b688cdb7137e614,0x6d4616416cd4e185,0x865b2d96d865b2d9,0x6fb6ecf619ee162b,0x45f68b6d945d7da2,0x75f4614613a3a323,0x65f68b6ddadb2e8f,0xa7466b38fc3e345d,0x1ea346146185a363,0xa586aba59d9d2fb6,0x7674aad4668775a9,0xf0c2e185b4d06e47,0x39b8ddcbeb36afb9,0x1cf6cb0d9c19dfd9,0xa59d586cd2cd273f,0x65d6abd1aadd1f4e,0x8d97debd385874b7,0x5d97139ad9d586ab,0x35aacd66af55b5be,0x97697dbad4fd69d5,0x874bee97dd2fb69a,0xd967371bb57dafe,0xd9771b9ed185a28c,0x2d16db2fb46161a3,0xb0d14513bba3eb4,0x614615da23367986,0xd38bc28a2336dfaf,0x98518577ccee1661,0x5d82e570a2e145b0,0xc56d341b0cb6cb39,0xacca6c33dc2c568a,0xed145768b6d97da3,0xb0d185185155a2a,0x3461461c5a23365e,0x7cb51e195dadd787,0x168b6d119b6cdbfc,0xc28da8c2c82d9a9c,0x30b0de5ee472db0c,0xb65b2df6e43ec33d,0xc2c563900f0e0061,0x901945f611477f08,0x23bb8c42ac00c228,0xc2c4610452ac6215,0x60061955bcc2ad56,0x76f472f119c1d06c,0xc4610452ac7a23,0x6d388ed508452acd,0x669f14346c6808cc,0xfe0cae9d4e8ae36f,0xaf41bebce6faf3b3,0xacdabefaf3de05ed,0x137c3b14ebf85a70,0xb0bac3c88b85f5e8,0x728f0ec47b22c8b8,0x551e84539bee18a4,0xbc6b519bfc584972,0xbdca8ceae290f0ec,0x47846da711f22e14,0xd4f89628a2a8d466,0x7715462c22b22a8e,0xd3378aa366a62ea2,0xea2b8dba9f76cb39,0xba9dabeea73a7ba9,0xcf68aed145164e8e,0x8c273f4614615da2,0x3345b68b6d568a8d,0x185165570da6f785,0x14466db36baae144,0xd669f46770b20b33,0x7b3a385170a2c571,0xb723b4dc8e5b659c,0xd66537239ee02ed3] := by decide +kernel
theorem a12 : Q 96 [0xdb6db,0x51d06edb6aba0bdb,0x78b6de0f078b403e,0x2db72b859efda8f8,0xb6a3cada8f8bc1ca,0xfa6ebf1ba7e20ed3,0x69a0e0bf6b82fbbd,0xdc2ef476980c0603,0xc180c078301b6c37,0xe30186c07280f060,0x3c1b6c363b3fb86c,0x72b3c30186c0748,0xc378b1db6dc378b,0x1b6e575ba8270d8,0xe921ca1ba9bbbfc,0x65b9579cfc683b59,0x4fc6e17698ac361b,0xdf8c363bf18ec77,0x8b0db6c761bc4378,0xb0d86c77e37138ec,0x3788ef861b1de2c3,0x6d471d86f50d8ec8,0x7a90c778b0de0f17,0x590d03f8eb3b777b,0x55cb68339c31ca6d,0x5741b55dc2ed3158,0x6db7e374386db61b,0x40b86c7680f0d8ef,0x61b1d86f10da01f,0x867ff0de0c76db7c,0x5ba1c36db51cac36,0xdb71d9fdc363bf1b,0x89c761bc4367cfe1,0x9edc363be1a8f863,0xb1da8c76db7c5468,0x3777c83dbef20f41,0xa0ce720fb5c83dc2,0xff3b986db61b6d86,0xc363b3f786c767e7,0xd8ec37886e16c9f,0x7c37831d9f5c36db,0x71de2c36db64363b,0xd9f3c761b8516eb,0x3d386c768c2ab1d8,0xee11de30b4dccee4,0x769b91da68341dac,0xa6e4770bc05da713,0x721a6dc4e434db6d,0xc869bc5ba3cf8e43,0x6da6c8663219eff8,0x643e1f0cf6fc3c5f,0xcf5e9b21a4cf4e9,0xb6a3ba3d369b49a6,0xd369b49f0d378b4d,0xe0d272b499e7cc69,0xb41bbbd065b84ba0,0xe12e5384ba0e12f0,0xcf69b8c763b219e5,0xc7643c1f8ddee3b6,0xd90da8e3b218efd1,0xdf4c863b21e2c76d,0xb7218edb6e431dfa,0x3be19e3c76d47e18,0xec87c309a4c86e27,0xc5ba1c87832190c2,0x6e279dfa1341bbbe,0x18e5b419ce18edf7,0x86394e18ee176bff,0xcd15da2dbe5105a3,0xa30aed119a30b45,0xb6cbed185868c28d,0x8e185a23365f7cb5,0x1e161da72787168b,0x6cdcfcc28da6b745,0xbff0b20b347b3b38,0x5170a2d8683723b9,0x9d967359b57d867b] := by decide +kernel
theorem a13 : Q 104 [0x41bb525e83691a5,0x169149275923eb32,0xb2d6a74d69174c9a,0xd21e910db6dd1ac3,0x690741b11a3fd70f,0x1ad468f741bc3b46,0xb11ba99c6b851691,0xc6b8516b966b791d,0xeb52a3cb5ab935a2,0xfc4688f5963588d2,0x7b635eb4d75bd6e3,0x5fcdf1ef4f473bd3,0xfe63e739bd3ef6f4,0xf3dab63555b1aa33,0x555951beaa28d755,0x1555b1d8d5b1aa33,0xa1aa6b551565467d,0xea68a31f9ada28b,0x54672d0d1e517e8a,0xa887a1a2aa32b4dc,0xcf01769c05c57017,0x2dcb1ce734f29c05,0xcf6290c268b71486,0xf67149058a4da293,0xf28af1512452426,0x2ea4b45388d13e29,0x2c9498a4325262f0,0xc925a4d12e2a24b4,0x5929b14862314462,0x344788e111a248a4,0x92c4688725d55924,0x924b2426492492c9,0x2593092c924b8516,0x492c9687f2426484,0xda6e676996dbcf13,0x6f394dbce8776f3c,0xce195c36c3aa1be1,0xd6a6f36b3c233d67,0x70eb0db092e1d586,0xd4fd5a9f08cf5841,0x7682d776d6c176d6,0xf58496867b6764bb,0x75a7561a2f27abaf,0x5d7e6f8f6bfa0dce,0xe5b659cdafe2b6bf,0x94dafe7b01b6db60,0x3c180c378b0186c0,0x6db9406db0180c36,0x1b40b86c07286c07,0x8301e0c378b0de2c,0x378b01b6e57586d0,0xbf1370186c07080c,0x36038477286dd6ee,0xfc596f1683419ced,0x653c5b85da62bc1b,0x6da8f83f1a03f16d,0xba99fbdc4edbc5b6,0xd86dbf19f1dd1fe3,0xc1d41ea6e8f42bf8,0xdd1ec33cbd4db6e8,0x32dcc7ce70e741da,0xca731f70bb4c561b,0xc586f161bf186da8,0xe3b6de0c76d570de,0x2f19d8edaae1b0d8,0xec763bc586db63b0,0xde23b4d86c778b0d,0xb51c761bd4363b21,0xea431de2c3783c5d,0x643427e29b9dc75d,0xaae5b419cdbae536,0xaba0daaee17698af,0xc6d47f1e0daaf8bf,0x1e0e767e76dbe0da,0xae7c7747b6ddd1fa,0x3747f8da8fa36a3b,0x55fc73b423a0fe77,0xa34196d067387394,0xd0683873b85da62b] := by decide +kernel
theorem a14 : Q 112 [0x20dc38b43b65aaea,0x150aa53b91676aa1,0xd0d2f348c32b41b4,0x3b497f41b1426877,0xa11de2d223b45e1d,0xa21a5b6852396852,0x24ad0a772d0ae70b,0xa1175d0a67430a2d,0x32ca6bf43a1d5f1f,0xa96c81e730994f56,0x9ea7b6716cbcf94b,0xbb2d47a746ce0f57,0x9b55d2becbce96ab,0xb2f3a5da59d61a59,0xa5e6ca35ed675457,0xf36f34bcf96b7d2e,0xd2f37677ad34bce9,0x4d3cad33f4bce979,0xb4cb640739e8ca6d,0x369e8cf633c9e4ec,0x6339da65c672b4c7,0x8cd16336ff8cda9e,0x33618cd1633a9d4d,0x76917458cd14f3b4,0x5c8d16eb6b38ade8,0xed36996c7ee730cf,0x94dace7b0180c06d,0xb01b6c07830186f1,0x6030d80e54616030,0x186c369070d80e57,0x5a36301e0c07830d,0xe2c36db70de2c06d,0xb46c70b44f80c360,0x384061b1dc23b961,0x75bbbf165bc5a0d0,0x6737f794f16e1780,0xb8ad30eef2fb779c,0x1c2e08eeb6d2fe97,0x776d76d76b6ab755,0x78355a5bd27e8ffb,0x5db55693e6de5776,0xcaf9b1a4d12e936d,0xbdb8be5b7cd8da8f,0x6f36a4edb5768377,0x7a0cb6e0f39b83d0,0x76b29b83e2aee4f1,0x5c4df509a59f509e,0x8f509e2eb695fd5b,0x613d427af4d29e4b,0x25a8d1ee4bc5a8d2,0xae13d426a349a8d2,0x689749b51c260b09,0xa4c261309cac26d4,0xf09e2c278309b53d,0xc4e1309eee45fbb2,0xddace6dc729b71f7,0x6dc770bb5fc56006,0xce0c00c00c80c845,0x52104c8959a98018,0x642ac00c3203c184,0x59458a94f03b41b0,0x30ca2b23bd04c89,0x446104c831a8752a,0x108a661458c594a3,0xa0991416994cd2e6,0x7a4b6faf39d2d30c,0xb94e93da0dc38b41,0xb4952b53b4291cb4,0x2918576836876927,0xe836292d0ef423bc,0x5a44768bc3b50a5a,0x951e5a14888d6853,0xb96857385d08a0bd,0xa67430a2f430a4d,0xf43a1d5ccfa96c7d,0xe7375394f569ea7b] := by decide +kernel
theorem a15 : Q 120 [0x6d4ce1b,0x6d86d4be1b52b86c,0x76a4f0d8ec36a352,0x386f86a3f0de0c76,0xdb7c5ba1c378b51b,0x6de56ef70db6f86a,0x37e18edb6ee271d8,0x6d466b507f0d3de1,0xbe1f0d469cfe18ec,0x76a36db8ed46a37c,0x7bbbe41ed97907c1,0xbdfeeee7907b65e4,0x1ef37b9dcd1517a2,0xdb451513a3027461,0x46185a2ab50fa2db,0x51a85d16dc38b451,0x6caae135a83e1461,0x45bae04eab851861,0x68c2cc30b66185c2,0xe67777b91c56e47a,0x17b97ddced9791fb,0x91de6f0b15a81c86,0x9b21a6c869b4ff90,0xdb69b21a4d3ee43e,0x190f87c34f7f0d87,0xc34f3f0f8693813a,0x6da8ee8f4da6d26d,0xd74da6d36936eba6,0xd36dd74db75d26dd,0x795b59d36dd749a4,0xdcceeef6c3bcbe12,0xf14784bbcfe12e9d,0xf84bc77dc6e385e0,0xda8f834ebe0fc783,0x95b59f06e8fc1b0d,0x39edb7747cae16dd,0x76a3f8da8edd76eb,0xcadacedd795cada6,0x837196e1cf0ff717,0x94e1cfab6b3b2e17,0x8b4e3e2daaf8b6ab,0xe2e56d67c5bedc4e,0xe276dbb89db6f2b8,0x5b59dbaedb76ebb7,0x5e56d676ebb55daa,0xf2b95fced773edb6,0xfe2720790bc81e66,0xd6759b6db783823e,0xf1695fc5e2db74e,0x745e4dd0f837de2d,0x25f8b6dbae168b76,0xa3e2da8f2bade2da,0xaf2be9bae56ef788,0x3a0cb68339daca6e,0xf770bb59c560068b,0x6c00c22886428420,0x8a442a8d8c00c06c,0x22036d844368b098,0x7003d13701b41b00,0x3012493a0910a864,0x32a150a842291851,0x6154537ef6708244,0x18d048eb5229185c,0xcf096e169905ce61,0xb729c27b47068aed,0x97da2db7576d4782,0x3a2d4705a59d15dc,0x3e345a8eca2eb34a,0x47e14615da28df05,0xa30a30aed1b1d28a,0xfe6966a70aed9a9a,0xed36f4f30aec1686,0xf85770aeda65b619,0xcf46d30d794d867b] := by decide +kernel
theorem a16 : Q 128 [0x156ffaaad,0x8dbfeab7fd519cbb,0x355185aa8c2d5555,0x9ea8cd55558eab69,0xd545531aafd519da,0xab754668a2d519ca,0x63479557a2ab69cc,0x68aa8cb0b8db4d07,0xb15c2cb6cb39acc,0xa70b3d8a4b14866b,0xc3c509929314864a,0x4c521930a4d862a2,0x436ab9293142668a,0x48a48a4b69c54491,0x49098ba9a29a6aa9,0xcd84d449149099ad,0xa725de4924909921,0x32492426484c9849,0x64909c28b24270ae,0xc909921369a0dc65,0xb49c4d265349aa7d,0x273301b6db603018,0xec061b01c2db0180,0xc063b0da97c36038,0x5101bec07831db0c,0x36db70de2c06db86,0x568c2d40e030d80e,0x18580c763b86163b,0x861c5bbbf16f2fc5,0xc6dcbeee76cbbcff,0x16f37858ac060301,0xb6db6e874d80c360,0x36a3dad470180c06,0x37d80d52ea6f52b,0x86c076a89d36030d,0x80da8f6b51c069b4,0xffa6db6e1bf180da,0x8f6b51e56d6701b5,0x1d369bb538e9bb6d,0x6dbbbbe36f2f6dbb,0xb9db6ea8f6cbbcfd,0xb6ef37158ac763b4,0xd8ec76dbc190c761,0x36ab8ed4ee43218e,0xd49e43618ed50e43,0x1d84e04e9b1da6d3,0xfe9b6a3a6d36134e,0xba6c864309b55c86,0x436ab90daae136ab,0xcadace436ab84c26,0xdd7917c6de5ee5f7,0x73b75de7edd753fb,0x75de6e2b15b6db6d,0x476db55db78b6dbe,0xf06c3523e2db72b8,0x5a7dda8fe36a3cad,0xaced476abb55e56d,0x676abcae56ef7883,0x8acb6cb39acca6ef,0x73db59da6030180c,0x6037d80db6a7701,0x86c074bec0603747,0xb6f87c351b86c074,0xb3c30186c066b747,0x80f86c3e1f8c36db,0x701b6e995bafbe1f,0xe97df0e9a5cceee,0xf957bcbe55eee795,0x7c6db2ef3f957bcd,0xdf62b1d8ed4de3b2,0x18ec86c31db6c863,0xbd5863be1f0c76db,0x771390c77ac3c31d,0xf0d87c36a3f0f87a,0xb0f86432192dc4e4,0x321b89c8783d657a,0xb0f5d5cceeef863b,0xcbdcbeee7863bcfe,0x18f1b863bcdd862b] := by decide +kernel
theorem a17 : Q 136 [0x12b47149058,0xa4f2c5279149318a,0x48a68a4f2c534537,0x966922924ca484c9,0x2426492c84c92492,0x49249553a7bd11e7,0xb749acfd266cf499,0xdd26b1749803e2b,0x22aa8ce2b1592580,0xc7048ac562b24504,0x98c95421d08c5653,0x1520424082229e74,0x4f5e8acdd1363a4c,0x85f6873d100382d6,0x5fae6f509e8f509d,0x6f509ea135dea33e,0x9e4d64ea325ea4b5,0x184f525ac7d46334,0x982d269358b84c16,0x935da4d61e1309b5,0x5dbae130984f46d6,0xf0984c26f39d84d1,0x61345aa7d3be8774,0x19afcb6dc789b71c,0xa6dc799b71dc68a2,0x8c2d16dac1d1787a,0x30a30c2d1655709a,0xd5cf0a30cad16ffb,0x2fb55e0e1619af17,0xcad16da2dff85bc,0x3d570a30c2d18598,0x616cc30c2dcceeef,0x72396dc8f1b72fbb,0x9db2f23f723bcde1,0x62b86157fc213875,0x61c2dbd61d7a70ba,0xe935eaa3d5870c2f,0x587561c30b499af5,0x619ada8fa9ad47d3,0x85adfa84c27d3713,0xb59e99deb2ba5e74,0xcedaafab0f561be3,0xe3aed7f9bbbfde28,0xedc729b5fdb2ed7f,0x8efb0c561d0030b0,0x70e8e400c33cbcc2,0x203c1a57f821ab43,0xa00451459210453a,0x3100322d4adf413a,0x158e484114e8f496,0xd3936a84229d8516,0x3d65d6827412d3a9,0xdb5062b2dda73b55,0xeeb329da7bdae1de,0x787ed4509e218a13,0xc3b16109b0f223bc,0x58a13daec4ec8b22,0xe175d08b85cad716,0x1dc8b85d7369c9c4,0xb69c9745c2eba914,0x5175175161159175,0x85162eb0aec5d45d,0x427bb1596d967309,0x94c26aef099ed1ad,0x6d226b45a44378b,0x569ad5ceadca349b,0xca341bca356a6522,0xad4adf595aeb2d6a,0x74d7533ad851691d,0x6c28b5ca233c0b5a,0x905e5ad5cdaaaf35,0x54eb2d6ae76d6eb7,0x5badf9a0d46b351d,0x2db7e7351acd467b] := by decide +kernel
theorem a18 : Q 144 [0x3a032072c25df8,0x52840054720d081a,0x17217ec266d081bc,0xb350495aea4f35a3,0xdcd6b77359bfc94e,0x34735aedcd604798,0xc927b24bec8e2a3d,0x8249319318a8b049,0x1d92c549244145f4,0x417515908c544754,0x7ee9ffd266ef7493,0xeeaebc962377407e,0xad4ad5ad1752b18d,0x6491ab52b7ed644a,0x57528909ac4e8695,0x96c0b51ba3bcfee0,0xb5b7a4c92e0b5d38,0x2c45e0b01bdab9fa,0x6d5cbd20b5c7d20b,0x7dd20ba4168ba467,0xa3c9dab87a56fe6b,0x51adde9059ac17a3,0x358cc16b6fb417e3,0xe9da0bb6dade8d26,0xb3fb4169305e8d27,0x3b0582c1753f182d,0x160b45e8f26b36cb,0xa39dbeee77ed923d,0xffee7759b9ddf8ee,0xfb99385c2e175ca,0x8b8dc2d385770a8f,0xabbca8ba927124ad,0x1c9449545c2e3e8a,0x28a28a88b284d16e,0x4b5b39b9cc0e1322,0xb84c3de1359784c0,0x5e8e3ee3ee30aef1,0x77131e26331c28f2,0x63f7d77d77d859a9,0xa2bcf8ec32ffd6c8,0x9f5b0f3b0d6bf5b0,0x13924e404466c6c2,0x49e5884aa493a924,0x9d48251995174821,0xaa0711a27cd36f9a,0xb573488e6877cd59,0x39a01fdae737e169,0xc2bb8547d5de545c,0x6e170b85c6e34de5,0x9a89aa8b85145145,0x14544595b4e9ff25,0xa25db4e5f72590fc,0x961d725ad3c96017] := by decide +kernel
theorem a19 : Q 152 [0xc802008,0x8800148a6880d412,0x306280894de927e8,0xe5e89ce982e23137,0xa607a03fa30b4514,0x597da30bee985185,0x7688cd14581e8a8d,0x18518580e88cd9e6,0x1b5e7a385185772b,0x49f30f36affd191c,0x20b05e8fc70a2e14,0x5b0e36d341b0cb6c,0xb39b9dca6c33db0c,0x56250a8741213a10,0xab2330a8e42b429,0x421e9388953a88cc,0x2aad099a502568e1,0x4ad4979ad7ef6ae,0x7ed393935c6df689,0x9ed03b8e40e42aad,0xad083a00742f3c2,0xe5840909d0a90a90,0x813cb08256ab9d24,0xe817b572f6afbc99,0xe367b44bf681bc62,0x15168435a12efc20,0xbd0aee71918c5728,0xc8c4aad18169736a,0xb9086318cb94923,0xe80f35ae3cd671f3,0x5931d46be735895c,0xd606792c8aca338a,0xc93182582488cc62,0xa89159ecc64aa10,0xe8462b220268208c,0xa99d9487b2bdf359,0xc3d91ab9ac49ec81,0x7c3a03203a15a14a,0x10015342e420484e,0x8549299a4204f2c2,0x95aa5f35a41ed5c,0x3dabd725b8d3ed12,0x3da057260b8c5e7a,0x42d121b8c340e4d0,0x6cc61b3106ba68c6,0x1a8da40a69a0d379,0x61056fa95c468ff1,0x1adfc467071192bc,0x46bc71188fc4604f] := by decide +kernel
theorem a20 : Q 160 [0x4,0xf6457119c563b22b,0x5b0492c5618e48a,0x93192a843a118ac,0x31c14810982096aa,0x5d5696f55b25d567,0x6f55947ed08baac1,0x4ecbcd9647b2eaed,0x9643b1fd9a59a516,0xc8cdf79355b2eb2d,0xbc1c5bc96cd2ce0e,0x979d4d56cb05d78f,0x4b26b5daad8ee4b7,0x6977074a2dd74ba4,0xb63792f474a2e945,0xabdd51ee37419d9c,0xb6e37398a9ca6e37,0x3db93c569642d292,0xb2e590bb25dfe651,0x8f2cb5295c85f50a,0xcfabb5e8ba9db33b,0x105a59cebe627059,0x45c26c67058a7c16,0xc4f05827e597d971,0x959959c599614599,0x5d9615dfaeface30,0xb35379a57d8661f2,0x878e5de629761b17,0xde6097863915318c,0xe2b3d90c704b0492,0xc563b2440498c954,0x21d08c567b152042,0x608272a8735a55f9,0x62bf2757e470f68a,0x3f9047c32b87370e,0xac4f87579c3ac3aa,0xee119b0f266b8497,0xeb0b6db6fac3ab0,0xda9ec3751a8cd6bb,0x7d6151aecd6c4725,0x9af5a496c3f25cef,0x5d7545baf545ea8b,0x577a9fdaffbb3a79,0x6c9ee736bf94dafe,0x7b6bf8af6c808ccc,0xb43224b7ec4de9b3,0x24c8c8c58e420aa7,0x71529e29cdc464ef,0x1585e289fc561b8a,0x8746168a28b30b7,0x6161a30a30aed119,0xa28aad1617a30a30,0xb09d119b3caeda8f,0xdaba78518577534,0x9f30f36d6fc70f20,0xb60fb35385170a2d,0x871b69a0d865b707,0x9cd6653619edf62b] := by decide +kernel
theorem a21 : Q 168 [0x10bc1b51f06c67c,0x1f8f072b68be0dd1,0xf8361af9db6ee8f6,0x1c2dbaed47f1b51f,0x4704777bb75dbafa,0x3687b75e56d6795b,0x4d06e5f2dc3de1fe,0xb329c39cf6f0715a,0x30b47168c2d15db2,0xfb75aaf0b0e16de2,0xe161a2bb85773b45,0x1657a3aa30a30b41,0xd119b3cc36c28c2b,0xb46c613e61e6d67f,0xa323875d517e3851,0x70a2d86d9769a0d8,0x65b659cfa653619e,0xd862b861653c2138,0x7561c38bd61d59ef,0xbae935eaa3d5870,0xc2f587561c30b499,0xaf5619adbafa9ad4,0x6cef85adfa84c27d,0x3713b59f561d2fbd,0x587ab0da6836bf96,0xd96736e394dafe7b,0x85e2d93f8b6abe2d,0xaaf8b673b37f16fb,0x713b89db6ee276db,0xb0e16dd76dbb75db,0xaecd7667b75daaed,0x57e9bbddd3ec361b,0x4d06d972db2ce701,0xf90bc81cf62b15a2,0xbb4514597da30b0d,0x1851857688cd145b,0x68b55a2a34614618,0x5e2d9e61b57af0a3,0xa2dd6b57e6146d6,0x63a36385905b2fd9,0xa9c28b8516c38db9,0x1d06c32db2ce6b32,0x9b0cf70b15c92492,0xc1249159247579f2,0x492c928c24737810,0x2c1c261c1e1c32dc,0x14dc323c59e12700,0xbf100100644c6440,0x44400082015048c,0x18a02257fa4bfa31,0xfa297a643922c74c,0xaf40b7924b2bac45,0xec13d92332d11010,0x45ec13d0ec957b0a,0xee7a1d9e88872977,0x3bf98df9293f2c7f,0xe457eca764ff20af] := by decide +kernel
theorem a22 : R 176 2 (p [0x36db6d476d,0xb55db78b6dcadd0e,0xef77de0d86bf7c5b,0x6e570b5b3b51fc6d,0x4795b4fda8ed576a,0xbcada6ed5795b59e,0x56e9f883b99cb6cb,0x39acca6ef73dbd1c,0x568c2d14516da2d9,0x7da30b0d18515dc2,0xbb61a28b2dd1f5a3,0xa30b4bd119b3cc3,0x6afbe146145bafd7,0xcc28dad2746470b2,0xb68fb35385170a2,0xd871b69a0d865b65,0x9cd6653619ee162b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22))))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk B p10u3d1 p10u3d2 178 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem a0 : Q 0 [0x6be6d744b,0x8d5cdae34f1a39b5,0xce8e6d73779b5c67,0xe3376338cbc64e74,0x736b9ddc63e31752,0x79d1d49e7775279d,0x1d12e7771879bbce,0xee8339fa0cb68339,0xdaca6bff333b4c57,0xb183aee162ff5d9,0xb5df62f75db0c5de,0xbb61aed862e75de4,0xe162df433a41c5ae,0x867167a19d868673,0x4b8b1d767cf7d8af,0xcecea4f618adccbe,0x2af619d1e169bf15,0x39d9d8676732f8a7,0xe1686f61becd8e29,0x77d8a3d865b76196,0xdc571b69a0d96735,0x996bdc9e7b4df8a1,0xcdae89713f9b5c4e,0xe26f36b9d1cdae26,0x736b897d20e25748,0x39d1d20e24f48389,0x1d49e74752788fd4,0x9e74744b88dc45e6,0xef3a396cefe5b2d9,0x6cb7db38faffcf62,0xb15bec44ef310fbc,0xeb6897503885de66,0xd7107881de7a379e,0x8cb6ef3c99d5c3fe,0x1f73939a7c3def34,0x83879ce4fa379e8c,0xeae7273e79d9c3be,0xfb503875c39fa37d,0xe8ceae7670e3985c,0x37f5b3abe8ce8f5b,0x3abe8eb7a33ab985,0xc36fa32dbe8ceaec,0xb35786bd06cb2d82,0xfca6e57d5a6fc34e,0x6d70cf9b5c32e18f,0x36b9d1cdae6ef36b,0x861c2fe9070bba41,0xce8e9073bba41c2d,0xe1673a3a6fceee15,0xf3a3a25ceee15737,0x79ddce6737399cce,0x65b8994d7fe66f65,0x8ad8614f95851e57,0xd309fcafa61373ab,0x84be566d7e9cafa6,0x77795e4ceee12708,0xf9a5c22e6972e784,0x3cd2e907e99a5cb9,0xe10734b9f3c1fe6c,0x736383dccbe0efe9,0xb0cd8e0e732f837c,0xc2e0d732fa95fa66,0x17363833cc2e86fe,0x99d1fa6747e996df,0xa65b759979c18f6b,0x59f6c17f136bfccd,0x37e0b736b82bcdae,0x7470539b5ce8e6d7,0x3bb9b5c13e097483,0x823d20e747483821,0xd20e07f49b9d1d37,0xe0770379d1d4ae06,0x752b9bbce8e533c7,0x94ca65af38f94ca6,0xbff317acc567ef02,0xfe4c0af93377813f,0x2604701fe4cb6f93,0x1b9f3c05e7cf013,0x9f3cf2f9300fa51c,0x2e00f2db9fbc00e,0x86f3ab9f5cb6e6ef,0x3d9e1cf66673d9ef,0x5666f9998bdc6e2b] := by decide +kernel
theorem a1 : Q 8 [0x432b87370ea,0x52f87579c3aaee76,0x5278467ac26b8497,0xc233d9eb0943d46,0xa33592fd46bb3594,0x7f584966b25921c9,0x73bd69d75d517aba,0xc89e41f2e78e5c59,0xe2570f385dcb9e10,0xf2e7945cb9e02797,0x672cb2e3b3f71a9c,0xa3365f72b32cb2d0,0xe5c6a728cca1f2b3,0x298ea76366d257b3,0x2a4cc6c98d95ddaf,0xb65172c8d931bec8,0x1e38f19bbec57e76,0x70efbeca0e0ff03f,0xbec03e8c2d145165,0xf68c2fba615da233,0x85145127fa2a3461,0x5da233851679b5e7,0xa385149f30aef99d,0xc3cc20b8516cbad8,0x64071c38cbd862b7,0xeb85bcd8e0f7619,0x3dd86017e49deef2,0x337de4dd19f24e77,0x6d26fbb6ecddb5d5,0x5935dd19f24cf749,0x8eab3592fddb5569,0x325bf353b6b68bc9,0xf233b495fcdaf3d1,0xdbca4c8ffcda93b6,0xd2238ffc6fe32732,0xf929ccbe2af0e785,0x9ccbe0ef32f803c1,0x649fd737a84f47a8,0x4eb7a84d765bf24b,0xea3309ea48f5192f,0x525a8c96487518cc,0x27aa4c16934991fd,0x26bb4991dc260b09,0xcecb7e130984c261,0x34584dd64371f78d,0xbc62e2a7123985c3,0x7e61706b985c8de6,0x17003a2cf2e8b36b,0xc2c8ce8b2dbbccea,0xe8b44bb0c8be8b3a,0x3caceee8b2dbc2d1,0x645745913d172b45,0xcacb6e8bc9bedf6c,0x3223cad172b2dbc2,0xc87e437adcad772b,0x2dbaecfaf2b79cac,0xb6efb3bbcacb6f2b,0x2dbb4d062b2db2ce,0x6b3299ddcf642f36,0xb909cdae41f36b9d,0x1cdae77720b9b5c8,0x1ec672038ffd6de9,0x73bb8fdc7dea4f4,0x9ba93ceee3e7527a,0x95d4ae7771efa95c,0xeee77735b9cfe367,0x7f3579cdcbce78f5,0xff9e1c562b459b5c,0xb6e3d7459b5c79e8,0xb798f1d163bf1dba,0x2e568b9596dd1793,0x3cb8ebd0ce3a7459,0xe5cd3e39f45b19cb,0x9e397459e5e56747,0x459e5c71e7271c38,0xdfe568b959e5d0ce,0x3771b79a7e56bb95,0x9e5cd3e86f95bce5,0x67972e78d9e565b7,0x959e5da66b76996c,0x35e7306394dc8e7b] := by decide +kernel
theorem a2 : R 16 7 (p [0x58c67,0x3b19cac668b19993,0xc66eb3778ce16527,0x19a2c66adfd9d4e1,0x64ef458cc93f3b45,0xc8d16eb2db8f5cf2,0xe58f1838a1c44e1a,0x70a782dcb6e05f54,0xc9eaaa3391cbb355,0x185aa8ab6355556c,0x6a8ccaaeae6d5455,0x94c68f24e745596a,0x663a9a2bbe5768a2,0xd519e6cc68aa8cb0,0xb2338f3c6bf0b17f,0xc2cb0e21f0cf851c,0x15f0b02bece47539,0x1cecddf23297c8d7,0x723d9c8cb3fb37d9,0x37e1664fd1d8d776,0x37d925cb7ef3a9a2,0x5de65bf1e38d5c5e,0xe27f503885ceae57,0xf09f829d40e04f46,0x168bad185a2bb65f,0x6ecee119bae161a2,0xbb4512a7a3aa30ae,0xd119c28b3cc36c2b,0xb46c70a213e615df,0x33b8798758516cba,0xd8645f1df8d3d862,0x77107865fa613761,0x95dd8604785baca8,0xeeb79bad8652775b,0xcdd6fb2cfbef66c3,0x85bef675bd9b0c92,0xe5bfad96fde73b61,0xbec76e34717789bc,0x40e18f3ab84bcade,0x5673ab80fd5b1aaa,0xaaad8d519cbb3551,0x85aa8aaa8ce47435,0x4d6aa2aca6347926,0x7a2acb5331d4d15d,0xf35b4516a8cc91e6,0x34554658590bd0ce,0x3a7858b7e1655f0f,0xb85fc23e0978580d,0xf19de2557c7da9e3,0xebaec66efc46654f,0x2a3e2ee343c7119c,0x8cfde4bc5dc64743,0xc68753a194fc9fe4,0xc777125faefb2325,0x921c975b7517ec8d,0xdf48ae42734f8e7c,0x5ae25f34f87bcd3e,0x53708b823cd3e02f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk B p10u3d0 p10u3d1 23 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem a0 : R 0 1 (p [0x62e,0x16f930afc990b853,0xe4c27c25f261bf93,0x8f2f70872f707f2,0xf70df2f707746f06,0xf0670df31705f397,0xdf3970df2170570,0x4f04703f03702f02,0x701f01700f95f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d7
def R := chunk B p11u2d7 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe noNext ok
theorem a0 : R 0 5 (p [0x410410d832605,0x82097c9248a4926]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d7
namespace Cp11u2d6
def R := chunk B p11u2d6 p11u2d7 5 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem a0 : Q 0 [0x4100100,0x104180c6ce6b315a,0xff9ec0002e02f249,0x249a000fc008001c,0x16492482c000f05] := by decide +kernel
theorem a1 : Q 8 [0xb,0x77c80b77c80b77c8,0x91fc00820822022,0x208041808208300] := by decide +kernel
theorem a2 : Q 16 [0x800cf8462f03be0c,0xf8cfe14514514531,0x714001f08c5c2001,0xe284c814c5c2000e,0x908067c07e077c05,0xbbe41a0247f000ba] := by decide +kernel
theorem a3 : Q 24 [0x1041041c0821,0xb808281041041043,0x60c9a20419263001,0x5c0406013c98c00,0x25040170008003c6] := by decide +kernel
theorem a4 : R 32 4 (p [0x41,0xf802ae010410d8,0x3206c19050502082,0x1b04104360c9a204,0x101806072400c0e4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk B p11u2d5 p11u2d6 36 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem a0 : Q 0 [0x4080900010902,0x801d000024009099,0x240ac065d1597532,0x10009099080a1320,0x5d42090a28a8502e,0x828a280a00281249,0x3d9541249ac00418,0xc504d28100041060,0x60820c0c18182010,0x410410419001c181,0x82090c1001e08049,0x64924b2a8249200,0x20c62820c4080000,0x12a0007001200] := by decide +kernel
theorem a1 : Q 8 [0x1041041041045c08,0x20824304184aa082,0x304121cca8208a4,0x3c60be8208208243,0x410500410410412,0x1c041060818208ee,0x681a21aa2ed01041,0x141070284aa65418,0x82a480820820820,0x822e04104121820c,0x255041018208a43c,0x41066560bb0b85c2,0x8a3cfa28201955b0,0xa851e7d328201951,0x861451e7d14100ca,0xc924924924160a04] := by decide +kernel
theorem a2 : Q 16 [0x1e714516,0x4a2a145160a28a2a,0x78a002040480212,0x28a093c5785d6917,0x574540fc2e271385,0x40f245c28a2ea28a,0x28a2c160f3927a4b,0x44903b20540c5d90,0x2a0759eece082089,0x24c2c41f24f828b3,0xa2ed32b85156874,0xcaa0f927c0415040,0x30ba6541041c2820,0xa48e995041074820] := by decide +kernel
theorem a3 : Q 24 [0x5145d731450e,0x8b09260a28a2a07c,0x16622c1495450051,0xe7828a28a2ea28bb,0x11450a8b05240a28,0xa2a079248bf8248b,0x924927f68950514,0x582b83ce3ce28b89,0x3e6167b8527d1408,0x28f38a2c14514517,0x5158a4fa293e8a4c,0xa28a3cf051451503,0xe0149f459ec14002,0x8f3c145145d45145] := by decide +kernel
theorem a4 : Q 32 [0x49f85c,0x2e17422e549c493c,0xb171248a28a28bae,0xa28a2b388a2a290a,0xb2cb43a8f3acb979,0x642a1533b2bb6465,0xd910400201060020,0xa28b85143a2124,0xc14502b228ab0f85,0x145c28a1d8493051,0x40a28266e2814517,0x5cc5144249828b85] := by decide +kernel
theorem a5 : Q 40 [0x266,0xe00a0ac38428a2eb,0x98a85849305170a8,0x15874832c865115c,0x61321000909d080a,0x1321321048104060,0x8020100820b84948,0x40190224058809,0x299249ecaa0924d6,0x20c7d504d88100] := by decide +kernel
theorem a6 : Q 48 [0x8aa338802090,0x3c00eb21d44e1dc6,0x120784002420484e,0x8481e4a090204020,0xc004000000000004,0xa00171400400419b,0x8003a00024009089] := by decide +kernel
theorem a7 : Q 56 [0xb98024,0x908901d02e6001,0x20048481e48002a0,0x2a020b960440a512,0x9b2dfb4923380005,0x4456400010010209,0xd1e7015115100024,0x827479c05405,0x5c612a2008240f1e,0x791c68ce8e1c79c4] := by decide +kernel
theorem a8 : Q 64 [0x17c6ce627e2b,0x1fbd9ef202f828a,0x28a28ae3649cc959,0x934b25bdc93d8210,0xebdcc102701f1582,0x80c1041041c0820,0x304104060e00820a,0x4100a01d02e7001,0x20560021202b0908,0x9041041241041049,0x4904144922e01f0,0x4924924924924824,0x92496f924804cdc0] := by decide +kernel
theorem a9 : Q 72 [0xb980,0x240090893371d733,0x7c66e05fc517f17f,0x4092442490094491,0x32255000266e006f,0x700cdc0000000502,0x8150411200000010,0x44014506300bdc7e,0x26cae2de3aeaff33] := by decide +kernel
theorem a10 : Q 80 [0x82030410410082,0x304104060920104,0x12410418482f8238,0x1b80402600015c06,0x2820a1f8a08b011c,0x13c00c0a04a28a28,0x15914150542b2902,0x8e0804017f8001f,0x81b8040200bfc008,0x4101820820820c0,0x4101820820307004,0x105021020004cdc0] := by decide +kernel
theorem a11 : Q 88 [0x2032448f0419c40,0xac3a48176fdb004,0x1337008003bba008,0x20126000004017f8,0x2eee08266e002f,0x8040fc020802ff00] := by decide +kernel
theorem a12 : Q 96 [0x480c0,0x7f90f9c1900266e0,0x20ee0cdc004cdc0,0x16efc66e080561,0xc906f0a037c80c87,0xce0c80bb78338a4e] := by decide +kernel
theorem a13 : Q 104 [0x2e,0x614120852e3cf73b,0x9c104821220f3a47,0xc5048214bc03ae66,0xe014b82b0e10f380,0xf99b843880ef2406,0xf3832020fe0cdc0] := by decide +kernel
theorem a14 : Q 112 [0x9700,0x4f80410e0ac384b8,0x4f85027e40643e70,0x6405dbc23ca5c25f,0x4064891e08478803,0xb784014b8f3dce0b,0x9c02482123cf73b9,0xdcd23e09202971e7] := by decide +kernel
theorem a15 : Q 120 [0x1205cf99dafb6cbf,0x1307759c8141ed7d,0xb7cf99c4c1bd6600,0x1e7b5f6e67130671,0x6f59c8141ed7db65,0xf99c4c27d6600f3d,0xafb733898478b7ac,0xd05829c0bf840817,0xc6d06b3159cef67b] := by decide +kernel
theorem a16 : Q 128 [0x820c0c1,0x418180410418182,0xc0c100820820c80,0x2e08ec1018e08a0c,0x924f62824920020c,0x7d50418810092492,0x41028200249249ec,0xab18248118008318,0xa09b102009248244,0x104364a0542502a2,0x2724914804400041,0x84100017e029c,0x2e584005c3a0909d,0x485b84ed215e102,0x796100074a40b9f3,0x3b5f6c5be260feb3] := by decide +kernel
theorem a17 : Q 136 [0x8208208203041c,0x1bc4104104060831,0x2a08208228a08312,0xb30b810411602083,0x128082811462a2c6,0x4924920924404922,0x480516c120a0000d,0xb0b92870ea6100ca,0xec2e17650e1d4c20,0x195db01944875040,0x32b2493d8a0924d6,0x20c7d504d88100] := by decide +kernel
theorem a18 : Q 144 [0x15115120020,0x104e8f382082082,0xc10304104360820,0xc0e081820820c0e0,0x2083b201aa082082,0x820304101c4a820,0x82080c1062f41041,0x451410706e59a54,0xa041d2020822a82,0xe3810454c8b16220,0x41f4878829041702,0x8b1241f48782a16,0xb8e15322c588802,0x4674878a00a0a282,0x8b1567c7f820514,0x1428220685040ee4] := by decide +kernel
theorem a19 : Q 152 [0x410418,0x1820881ba0820c0c,0x104190106404060c,0x81c0c51649245649,0x2c8a882492c924b0,0xcb0803220003204,0x4850919a20249190,0xdf19a8233159035e,0x20c51508105c40,0x800203e0a0410cf0,0x410410410da0dd20,0x820820830020a008,0x20348c3102080c08,0x404010417092900,0x19022826880929] := by decide +kernel
theorem a20 : Q 160 [0x149241220821b250,0x2a128151139248a4,0x8100be36732d8ac,0xa63ae7b8875ef612,0x1075d216959d5965,0x924e592f9642a64,0x55b2bb65b2308cc0,0xbc46ce65b1594c75,0xcf7248ac91512456,0x48ac9141240270cf] := by decide +kernel
theorem a21 : Q 168 [0xa1ce812,0x4920820304584826,0x124a80c800020540,0x2080c90204205490,0x21280d315f0001da,0x200133740004cdd0,0x812482280410d83,0x120a88914124820,0x86c904580e00c089] := by decide +kernel
theorem a22 : Q 176 [0x124,0x9148249001248004,0x4002008202008520,0x41018044010815,0x88008194004814,0x8cdc200820300110,0xc20450044020029,0x4040a80410187,0x782204205439c110,0xbfa0002080d0044,0xb0811401100800a,0x400efc8124920984,0x9208203074254064] := by decide +kernel
theorem a23 : Q 184 [0x41041,0x8183030606082206,0xa820830304106404,0x19010183240e0628,0xa0823b008c08ee20,0x4142a041d0004102,0xe0a8268e85094041,0x1d8a811600473474,0x2a07402e16102e14,0xec0823b150208b01,0x50040a08ee20010,0x46c1504504020980,0x2edf80c28228492] := by decide +kernel
theorem a24 : Q 192 [0x82093,0x561f04a02086d,0x2a0082054170405,0x29020820c0c10640,0x606083030606080c,0x1920703041041901,0x440d5d810410406,0x82083030192fc0a,0x820820820c188208,0x2080d00e50411458,0x8104704004017f98,0x180db682128,0xc97d4a150101fa0,0x8208620325f52855,0x145a52041041018,0x2082080d00e50410,0x4104181504104181,0x80c97e0541045162] := by decide +kernel
theorem a25 : Q 200 [0x121070,0xa14b028361414020,0x58060fa400208208,0x2080c10406837282,0x820820c00820828,0x2080e2f62924160,0x927b241111301020,0xc0ff9263240040a,0xca228220200200c0,0x927b8c8a0819f445,0x450813102ea2000,0xa88200c8105800,0xb1008481ef244659,0x10127b2450490450,0x401500004017f980] := by decide +kernel
theorem a26 : Q 208 [0x1249,0x24924b22a2006332,0x4b0448492492498c,0x2018c8a88018e8a,0x8404101820080404,0x804170929041018,0x2040202008041709,0x290410da05440a98,0x2190406a90200604,0x4841c084044a0441,0x79e1120004104104,0x1041801040608208,0x2034039410410607,0x4a083944021f800,0x301241b016084400] := by decide +kernel
theorem a27 : Q 216 [0x4924915900,0x3319159228208082,0xc0e406f81506482,0x33d060321f38924,0x9259249152609098,0x19e820830392406,0x78250640641019e8,0xbfa0410406008040,0x2082a123a0820404,0x1018020100990919,0x410406040202040,0x415091d00202094,0x1040608808884400] := by decide +kernel
theorem a28 : Q 224 [0x122b24820820024,0xc033f1278810f010,0x4060402010417494,0x8088000640890162,0x24a6030104181c8,0xff02a0c82033190,0x79c0044041018804,0x4c848c830180c8,0x8303901de054182,0x3319079c040ecb4] := by decide +kernel
theorem a29 : Q 232 [0x82080c08040,0x4080415091d91592,0x4926300806322a30,0xc7454202080c10,0x20101020105c24a6,0x4931805ce4660024,0x6490212040608bc8,0x1af263006600c888,0x8a002e703204019,0x890b140c882c5241,0xf1730a4120852f8,0x79c0a141202971e7] := by decide +kernel
theorem a30 : Q 240 [0x4847,0xd65855d6418f964e,0xd215f95391289157,0x59007edb4924f628,0x24925800831f57b0,0x4d88100922a0c81c,0x91d0a79222fc11f0,0x640c93c00640e0eb,0xded480820c0e409f,0x8150641019e83019,0xf9c4922b2496492,0x454e1e09204bc00c,0xf6020c0e408f8250,0x6406400cf45fd004,0x101880402082a91d] := by decide +kernel
theorem a31 : R 248 2 (p [0x122b,0x228240e49000bf12,0x22fc42af04818bfc,0x12062492445f88cf,0x41dc92c8090b710,0x98210c91578210c4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (s a31))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk B p11u2d4 p11u2d5 250 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem a0 : Q 0 [0x2493d804924,0x8288280038b58533,0x873384939292708b,0xf102b00003806a82,0x4000022b24015809,0x800090020910904,0x13a1321028150049,0x1092202a6ac8274d,0x4124ea4a1490b4ac,0xeacb28521564030d,0xe5a1c4d5900f2cbd,0x145150a2e3b6952b,0xb22a1490b4aceacb,0x2295846690ab2cb4,0x3a9ab2e5e5914a8a,0x854282c5576c8cb9,0x1c8a490112a92502,0x7464613b054e4323,0x12a0a80880285242,0xd2b3ab2ca1485596,0x852a6ac887964a8a,0x28ec5428bb06f4a9,0x5d832000e84e8412,0x215000c1095323b0,0x1241222514218a44,0x86b6875291646691] := by decide +kernel
theorem a1 : Q 8 [0x104900324990a1,0x4105004060a8820,0x820b20922052900d,0x80006800f3207681,0xd3328086482644a,0x867420991ea09918,0xe49940b8403e994c,0x82082082030410d8,0x20830720820821b0,0x41928f4104060821,0xb04101c947a08208,0x281041c0c400088a,0x460b90a9000092e4,0x21b50b9842e42248,0x5c85c86752018cc7,0xc7218e431c86383,0x91031207ec922b19,0x8a066492002283d8,0x2c1ec4a90e48ac91,0x58ac502b24900003,0x891590c7072240d5,0xba8158a9b02b15,0xac0004452305c85,0x48000497210c1721,0x7211242e42e433a9,0xb9e400006867420,0x434eca0219209908,0xa19d082647a82746,0x3926532c803d329d] := by decide +kernel
theorem a2 : Q 16 [0x49,0x205c6e44a2490138,0xb8905924924928c9,0x80b9014926f68914,0x547f8ac52500e292,0x13b4909f248a4a01,0xc534534524527535,0x5242649213242649,0x24924924c24ca492,0x4b24ba1325125124,0x9c90a4a01c934604,0x924925124a2493ac,0x9820493cb44c5645,0x62b15915e52a6312,0x2b159245048a84d2,0xb48462b220e88481,0x4245272021aa8a6,0x9a29b0d549249c4e,0x171a282e12a9a6de,0xcd3518082a080029,0xb0410410414d8208,0x3050982082082082,0x9a682082090c878,0x30419e92a82090c8,0x60833d2550412487,0xec27d05360820829,0xb041041060a13041,0x4104104134d0410,0x412190f160833d25,0x50411d80c104921f,0xa083312558480020,0x2054100104111048,0xc012402460744080] := by decide +kernel
theorem a3 : Q 24 [0x341b8126e,0x6c9341a4a04ba492,0x2a0bc124584924fe,0xc94492482a124920,0x5400cd800d01f841,0xac009b5c85c98c7,0x20df59a82e4726f2,0x68246534d44ba1,0x34b902b01de6c61d,0x4bbca74c680942a,0x1d06840370813889,0x53a88cc2a484c276,0x9017a0484c209122,0x928919b15025dc68,0xa6824925d249249f,0xd92812e92482a124,0x924a448a82f44801,0xf8a81a037c69a68a,0xc2345059a69a49bf,0xb2503796692684d4,0x24934906a44a0dc5,0x241629368a4fec52,0x45245642602f3453,0x4527f629229a2b34,0x924909924ebe9213,0x24864924d3e92492,0x4ba13249a76d3641,0x995170b80a8cca9,0x3a08082a0806d901,0x32ba684e170b85c0,0x5466549101054100] := by decide +kernel
theorem a4 : Q 32 [0xdae4,0x17e169c2bb85c2e0,0x59b85c2e170bae54,0xdc69b7b171a68a2a,0x6c8628a2fb951451,0x59c45151dae417e1,0x69c2bb85c2e059b8,0x5c2e170b4e54dc69,0xa43171a6aa28a3b1,0xd8a28b0e228a2e39,0x5145dae270b4e15d,0xc2e151caea33270b,0x85c2e14179527124,0xdec5c4a24aa28a3b,0x218a28b4fa28a2b3,0x88a88a8924e26637,0x2442408e4a249bd,0x82598083a1248ba8,0xa2815184aa201057,0x27b27a639ec549f4,0xc624924f62a6c124,0xaa92484c42608484,0xc9642315109c0dda,0x1c2c2510c1403d05,0x2416082439011451,0x60810ad2a5134dba,0x9e75295c923565a9,0x4ae44a4ed202fc89,0x4484d6396d91d2ec,0x49229230bae351a0,0x7e292812e8b8917,0x5c493c9249283740,0x9e49241509249252] := by decide +kernel
theorem a5 : Q 40 [0x5,0xc32b4a142c34e85,0xdd0fabb4ae490a92,0xb2e46ac806fa95ee,0x42a14162e396d91d,0x29385d7128084fbb,0x1229b05c292484c5,0xc492ecca92492a12,0xe820a808806d7138,0x5a70aee170bb5370,0xb85c2e172a4e2492,0x18b892551451d8ec,0x5145a7d145171ca8,0xa2a3b647f8af6170,0xa2ed91ff85c2e176,0x15199514544be8a0,0x806576b91fe05fc2,0x815e91409ee8b8dc,0x284f0a13c2e371a6,0xcb9c5c2ea6aa28a2,0x8a2d395145159ca8,0xa88a882c67b5c4e1,0x69c2bb85c2a395d4,0x664e170b85c282f2,0xa4e249bd8b894495,0x45147643145169f4,0x5145671151151249,0xc4e40425527138d8,0x4e24926f62e04a30,0x9549c492484c5c09,0x4612a820a8201b5c,0x4e169c2bb85c2a39,0x5d4664e170b85c28,0x2f2a4e249bd8b894,0x4954514764314516,0x9f45145671151151] := by decide +kernel
theorem a6 : Q 48 [0x2019b3428600,0x19403268a804ec08,0x8208044102255009,0x249c4a4d92137b1b,0x927964928078493,0xa9249d48b8917584,0xaa082a0806d71385,0xa70aee170b8166e1,0x70b85c2e54924924,0x862e249545148643,0x14517dca8a28ace2,0x28a89b10ac9bd827,0x61095124b2cb5295,0xc8d372bde59952e4,0x34de5a93192ea74,0x9242799171d467b6,0x465cce766388ae4c,0x64c7d98fb538a8b8,0xfa2491554662c115,0x927b1d34d105822a,0x282c5742315109c2,0xeb8940425dd8934d,0x848a0bc292484c5c,0x4934cca92490c924,0x425d041254100000,0x104e89404007e69,0xa828422826c064ba,0x1d41332a09d31924,0x84d3a2c3a8cd3a9d] := by decide +kernel
theorem a7 : Q 56 [0x97,0xc4926a6c93536493,0x89c8ff84e2492559,0xe2e249403c255271,0x2492131712484e12,0xa820a8201811f85d,0x42607f17509819c5,0xda9385c2e170a05f,0xca93892559e2e250,0xe4aa28a3b218a28,0xb4fa28a2b388a88a,0x8e043e849d53607f,0xc43175099f9c54de,0x849c2e170b8502be,0x549c492acf171213,0x2551451d90c51751,0x69f4514567115115,0x14d90d370ea434dc,0x3ac29b4da6d367d7,0x4da6cc69b4da6f06,0x9b4d81dcc7a8cd36,0x9bd516eb31ea8bc0,0x6fcc93aa6c0cf991,0x75099f9c54de649c,0x2e170b85027e549c,0x492acf1712132551,0x451d90c5145a7d14,0x5159c454454536cb,0xa434db29b6696536,0x9b4da6d369b31f29,0xb4de0d369ba516eb,0x4da6cc7a8ccc74ec,0x4cc6e40910954925,0x29e0946124ea4927,0x522e02a309541054,0x1004928166c66664,0xa1345c13390ccc52,0x820a801344255100] := by decide +kernel
theorem a8 : Q 64 [0x28,0x34d4a38241268e50,0xa9720544d34d34d4,0xd44104d07450d48,0x9556db6daedaa0bf,0xb85c2ec2a332a28,0xbb4ca9385c2e1568,0x70a0b995bda3fe02,0xa8200693892713a,0x9a692212a9389c8f,0xf84e24926f62e04a,0x309549c492484c5c,0x94612a820a82018,0x1789da8a13c284f0,0xbb5151caea33270b,0x85c2e14579527124,0xdec5c4a24aa28a3b,0x218a28b4fa28a2b3,0x88a88a8829b06105,0x36090c14d8243053,0x6090c14d8243863c,0xaea3304104104104,0x11702082090c1060,0x2082032182090e7b,0x9504114878c17d05,0x360b20a6c121829b,0x4860a6c121829b0,0x4870c795d4660820,0x820820822e041041,0x21820c2410476030,0x4114878820cc72b0,0x5db025c11fb0a087,0xc281bc5c28bb4ca9,0x385c2e156870a0b9,0x95567a3fe020a820,0x4e14278509e176a,0x2eb95d4660a7c2d3,0x85770b813e2eb95d,0x4664e2495678b891,0x592a8a28ed914517,0x5d45145671151151] := by decide +kernel
theorem a9 : Q 72 [0x36b89d70bad32b1,0x7575e62e270b85c2,0xe14179527124ab3c,0x5c4809c954515964,0x5145d75145175d45,0x44545519aaa8cd5c,0x4662b84672b45555,0x5c55855455023bb4,0xba8abaea8aa8cb15,0x9158aaa339158837,0x8ad822b158ac9228,0x2455519c562b4a55,0xd08c56441d109020,0x9b6dae145145132b,0xb4270b85c2e02a33,0x2a488082a0806c2e,0x170b80a8ccae828a,0x28a84ca922020a82,0x181789573e14278,0x509e1427855740f5,0x4879385c2e170a2b,0xd032713892575e4a,0xa4c0c51451455740,0xc514764315df45c7,0x1345245245242629,0x22922b140668a68a,0x6e6c534d5d79b29a,0x324924926514764,0x92434d93698c9099,0x2432651477aa43c9,0xf7d371bae24d34d1,0x4d109576251ff05c,0x292484c5c0946654,0x9249109541054100] := by decide +kernel
theorem a10 : Q 80 [0x12837149058a4da,0x293fb1491491557e,0x130579a29a293fb3,0x4914d159a492484c,0x9275f49249a7d249,0x24261324909ec493,0x30bae35024425517,0xa4937b17124a249,0x2493095402a12481,0x15915564715915e5,0x2a63122b158ac914,0x1263255087423158,0x138a902120410914,0x9404255c6c249e59,0x24a24924924c2550,0xa849206daed8514,0x5144caec2e170b80,0xa8ccaed051010541,0x50a54a1796b6ab,0x6ab2aa070a39d215,0x65965540c5596585,0x6a062a1455d78aa8,0xb03d8363bcce3a59,0x76170b85c0546657,0x6985145150995244,0x415040122565965,0x540c95965856a064,0xf2d6d56d565540e1,0x47392892575e4aa4,0xc0f60d90f3bee965] := by decide +kernel
theorem a11 : Q 88 [0x9c2eb89404,0x255d89360b852490,0x98b8925199524924,0x984aa082a0801248,0xa48a29a8d00b7149,0x249241de89249e49,0x24941b924924a53c,0x925d249249341a09,0x373649a0d250a482,0xfc924d4178248b09,0x249fd92895092497,0x78a29200cd800d0,0x5b8410ac009b5c85,0xc98c720df59a82e4,0x7282e4c669a0e724,0x17e134b9158a293e,0x8a4b8c5149f45249,0x1491491452796292,0x28a482fc52451512,0xf051451557e0df15,0x8a4835c173b2419e,0x2920c7e6c6482fcc,0x648a68a4f2c53453,0x7966922924ca484c,0x92426492130982bc,0x9249249249245417,0xa2402dc53512e6f2,0xcd34d5139a8d34d3,0x4937f649a69bcb34,0xd24934d34d47f8ac,0x52500e29213b4909,0xf24a01c554914914,0xd14d1494039aa922,0x92492484c260af24,0x9249249249251265] := by decide +kernel
theorem a12 : Q 96 [0x615e1,0x75098ac5d4262b17,0x509aec5da9385c2e,0x1500f95171389241,0x9e4a01c9545c2e3e,0x8a28a28a88b2e15e,0x849d4c62bde8ba84,0xe762ebc8bce849c2,0xe170a807ca8b89c4,0x920c724264aa2e14,0x5c7d175171d46628,0xba8a28a88b2e15e6,0x49d4c62bcc8ba84e,0x762ebc8bce649c2e,0x170a807ca8b89c49,0x20f724264aa2e145,0xc7d145175161d466,0x28a2a22cb857b127,0x5457791175058bad,0xa2c3b5270b85c2eb,0x951713892417e4a0,0x1c9545c28b8fa28a,0x28a2a22eb2b6c000,0x403366850c003200,0x64d15009d8110411,0x4349255009249c4,0xa31920c64c476361,0x24f2c984aa493a92,0x49d4924a01e6545d,0x2080000209d18800,0x2dcd3505084404d,0xa6d04e98d04e98c9,0x24262eba8cd3a9dc,0x807d45791fe807c2,0xa01e91500ee8bafa,0xbbca8b8dc2e170b8,0xdc69bcb3500e6aa2,0xe145145145151165] := by decide +kernel
theorem a13 : Q 104 [0x190007427420910,0xab23300320508264,0x2a010c9250488545,0x1486824654056459,0x52291dae275c2eb4,0xcac5d5d798bafabb,0x171385c2e1417951,0x71389241de4fec95,0x45c2b2c8a28a28a8,0x8b29b8dd71269a69,0xa212aec4a3fe0b85,0x249098b8128cca92,0x492212a820a82018,0x1789cde14278509e,0x1427859700f56d93,0x85c2e170a2bc0327,0x138925c1e4ca480c,0x5145147643169f45,0x1459700c5c71141a,0x6a51c12093472854,0xb902a269a69a6a06,0xa2083a2869a492aa,0x34d1491491491490,0x98a48ac594d14d14,0xd341ce6facd35936,0x52492494da6c9059,0x8c9249645d49e4c6,0x2ebab6f6c2b15ec2,0x8af0a2bc28ac5c28,0xb85403cc4e170bb0,0xbacca8ab420df47f,0xc90415e24934c649,0xa6324d449271391f,0xf09c4924833c9250,0xf09545c4e249242,0x649280784aa2e904] := by decide +kernel
theorem a14 : Q 112 [0x4145171220b05,0x28a4a0cd47b9285,0xf26964a0fc9bd92b,0xa7828b9130590542,0x9283351ee4a17c94,0x1f92e326f64ead24,0x8209d0410da09905,0x414d5a1094372092,0x205291385d720bd0,0x10d57634d345c29a,0x6f2c5c69a89a69a4,0xc355069a69a00a2e,0x244160a28149419a,0x8f7250be4d2c941f,0x937b275611000642,0x7420910aa2330036,0x608246503241221,0x51420990aa1a1d2a,0x4522006400040a80,0x104060880320535,0x9181501081d044,0x3500928524044aa4,0x810541560b9c9646,0x25760a2741b01100] := by decide +kernel
theorem a15 : Q 120 [0x914544ba1fd4f,0xed8f08fa07da8f7b,0x62f922847d024534,0x22e68268269a6930,0x1a9934d351a4926f,0x2cd35c649a49ba92,0x492051512e81741b,0x63d03ed47087ded8,0xbe0400224284a41a,0x42faa5a41f9ae357,0xb5ab245087a048a6,0x841cd34d053669a0,0x930d069a6dcc906a,0x229a4926a7fcd34d,0x34935d2499248013,0x9083085f14b083f,0xb735c635648a82,0xf482f19b24914d07,0xf9a69a6a21cd351a,0x69b7334d37f66924,0x9bcb34d719a69a69,0x248b912e21209249,0x59fa05cd419a85f3,0x6966a0fcd4439bab] := by decide +kernel
theorem a16 : Q 128 [0x1851,0x70ad2714517663f8,0x3a61579e2eada683,0x150be2d2c541f8ab,0xaf245158fe28a2b4,0x9c5141160a4eada6,0x8325c64a17c9a592,0x83f2575e492292e2,0xf2492455db8a08a2,0xc14940bb4d064a17,0xc9a593ab2507e4ae,0xbc92552e48248249,0x2493cb0492d3419a,0x85f36966eacd41f9,0xae33575e492293cb,0x24924544b8228a28,0x14940bb4d064a17c,0x9a59283f27564b83,0xc941793092494492,0x4fec969a0cd42f9b,0x4b3507e6eacd0739,0xae334d24dcd9a692,0x68a49282f1491412,0x4924a249249e5924,0x924924924ed31214,0x270c2a0c542f9ae3,0x16962a0fc5bd8bab] := by decide +kernel
theorem a17 : Q 136 [0x6403ea13f47fa0,0x1f0a807a426e2a01,0xdd7cf8b8dc2e170b,0x850584cdc69bcb17,0x1a80735514514514,0x160b14514160b151,0x151dae270b4e15dc,0x2e176a6e170b8062,0xe17138924062e249,0xf45145845c451436,0x2ca2e228bb5c4e16,0x9c2bb85c2a395d46,0x66e170b85c282f2a,0x4e249e58b8944954,0x5145145d75145159,0xc4544544940dc08e,0xc104060930644614,0x9028159145254120,0x10024282426241a4,0x2faa5a41f9ae3403,0xf5ab924924c24886,0xec1fbc52c1cc04bf,0xac1ec91505e9009,0x782453424f8d341b,0xc9311a282cd34d46,0xfec1249bcb34d719,0x291a89349249c2eb,0x905e905e3364a06b,0xbb1a69a69a2e3450,0x5e34db99a69bfb40,0xd74d34d34d34d352] := by decide +kernel
theorem a18 : Q 144 [0x36ba93,0xae175a65785d5d16,0x1f57795171b85c2e,0x1417951713892424,0xe4d24aa2e171f451,0x4514544594000025,0xd0ea09db400336a3,0x74a3a0a108808276,0x9413b4924a53d3a2,0xea0b19a753bb5d49,0xd70bad32b17576e6,0x2ebeaec5c6e170b8,0x505e545c4e24907f,0x92807255170b8fa2,0x8a28a2a22ca00002,0x9db400336a374a3,0xa0a1088082769413,0xb4924a53c540382c,0x669d4ee403ea2b47,0xfa01f0a807a5c62a,0x1dd7cf8a807f576,0x2e370b85c2e371a6,0xf2cd4039aa8b8514,0x5145145445949c2e,0x170b85d4268ffc2d,0x385770b99de2a395,0x58cc9c49294f171,0x2892a8a28a28baea,0x28a2eba8a88a8a59,0x134acb2d482f254b,0x8b966f2cca972cb5,0x3a92ea249697e645,0xc41633db534e673a,0x812e8413b6808,0x66d46e9474142114,0x974209da504ed24,0x929d161058cd3a9d] := by decide +kernel
theorem a19 : Q 152 [0xdae270b4e15dc,0x2e151caea33370b8,0x5c2e14179527124f,0x2c5c4a24aa28a28a,0x2d3e8a28baea2a22,0xa324b24924905504,0xb020c16c1cc055c1,0xec929815a241010f,0x4e4052505e12092,0x186493a13a0821b4,0x1320a88209417203,0x1491029480003603,0xc1819d0ea0434eca,0x1920a1168083a9,0xdc504e8f720aba75,0x53e90a3a753bb5d,0x49d70bad22eaedcf,0xbafabbca8b8dc2e,0x170a0bca8b89c492,0x10725d255170b8fa,0x28a28a2a22cbb5c8,0xffc2d385770b8547,0x2a0b199b85c2e170,0xa0b099b8d37962e3,0x5135514514514160,0xb14514160b151151,0x360315d0ea0,0x9d9400025e2e4142,0x390104e8f504ee22,0x8baa77534ced3a9d] := by decide +kernel
theorem a20 : Q 160 [0x8,0x21b40a09d5044102,0x82754482750c9240,0xb492752058640011,0x816122154000304,0xce2800924418d014,0x2448686844a82452,0x2002080c02200864,0x13b0222080110400,0x5a02481054c85d90,0xccc5285045021162,0x201b6404d2e4083a,0x2c90905996432316,0x2200924104882086,0xd0054c8241005482,0xe412440a52dae270,0xb4e15dc2e151caea,0x33370b85c2e14179,0x527124f2c5c4a24a,0xa28a28a2d3e8a28a,0xce22a22a3b5c4e16,0x9c2bb85c2e059b85,0xc2e018b85c492e92,0x480c5c49228a2d22,0xfa28a0316517d145] := by decide +kernel
theorem a21 : Q 168 [0x6db0cb5381376c0e,0x832470a69a4edb6a,0x76d0ed9249478a3d,0xafb7130bba07d673,0x3245c177185342de,0x6820a6cd34d04986,0x834d36e68dc89ba0,0xa6e24d74dc6d389d,0xb6c3d6b2d4ed903a,0x2d8564d4693b7ed6,0x49ddb6d904c84820,0x9d09908105644151,0x6424c85a1015cb2,0x9d350493a964928,0xe94ef6bedc4c2ceb,0x340fccc9172242cf,0x91b49a0829b34d04,0x9869a69aa07469a0,0xe869b8da76369d95,0x2942b7ad6fdacb26,0x6d0afa46ad6a0de5,0xa9c4d5ad5a1c77ed,0x646b8cddb2779da9] := by decide +kernel
theorem a22 : Q 176 [0x815000808,0x2505000893900918,0x150441000c8003a1,0x3a104190050822a1,0xa804334d4101452,0x1a0a50aa028a9221,0x90007426420910ab,0x23300361d1906d06,0x53328446482447a2,0xb2104c8c56c8e952,0x29940244bb73ed7d,0xb40fc4c2feb36b79,0x2056405fd040d741,0xac8341053669a4c3,0x4320d36e602a68a6,0xa06ba69aa1a8d752,0x800816080816ed1f,0xbd52d1cf23bd5ed2,0x5bc32000e84e8412,0x21564661901902b2,0x104c854021924a09,0x10a8a290d065232a,0x1456459522910000,0x209402000c822019,0x504c9009183d100] := by decide +kernel
theorem a23 : Q 184 [0xe80e8c104e,0x85404d819209112e,0x49b41332a7521e8c,0x5919a191d8a453b3,0x1931931f5d731f64,0x62fb049263263151,0x60923b3d8a924882,0x8be882ea2b2118a8,0x800640a104c85400,0xe84e842548855919,0x809b249412215145,0x21a0919501591654,0x8a440010102a0010,0x10485002086b2012,0x302a088200007407,0x46082742a026c0c9,0x4889724da099953,0xa90f522316466864,0x762914ea09200649,0x3a14290401410050,0x486a208248812a4,0x74219d082744a0,0x26d0c904e831a003,0xce84da0999504e8c,0x724ead69a9a753a1,0x901901975162ba10,0x3205082642a010,0xc92504c854514868,0x267d405645852291] := by decide +kernel
theorem a24 : Q 192 [0x124,0x924802b20d409409,0x7402490c94c82496,0x4904925027924150,0x944b290640019028,0x413215003a1369dc,0x82442ac8cc04d922,0xa0910a8a290d048c,0xa80ac8b2a452269a,0xd3494097490cb86,0x3d05e01249249241,0x25025d24150944b2,0x901580ef3630e825,0xde518c20250a8741,0xa1061c204e2254ea,0x2330a921309da502,0x4261048914941025,0xd069a68049253249,0x2492492812e920a8,0x4a25948902b2032e,0x81a0d641a6ac0026,0x90cd4c834d64d04d,0x34d34180d448a18f,0x4103430e0d34d345,0x60134d4c9a69a092,0x6a06f2cd354351ac,0xa419000742742083,0x20000301b6c50800,0xd3328069a820e8a2,0xa003528550145a52] := by decide +kernel
theorem a25 : Q 200 [0x498c90092,0x492018069c7cc397,0xc76c207c58985980,0x2056001a74a08258,0x240001200ac41,0x140240ac8250409,0x7403413490486412,0x9904a64054914940,0x97490542512ea400,0x43fdad4ce81f0cf8,0x65d6733240ac80cf,0xa06835906820a6cd,0x4986a641a02a69a,0x6835d341811ae920,0x56420bd040d74034,0xd34d00d4c834db99,0xa69a81ae9a69a6a3,0x59490489743fb53e,0x1bf7356f863ef72c,0x78000b04205bb47e,0xf54b473c2b57b47b] := by decide +kernel
theorem a26 : Q 208 [0xb,0x912e2224924959fc,0x6cddd9a7ef369669,0xccd5479a7b492c8a,0x4b33855bd61059b4,0x10c035e12483de92,0x4820966d61920837,0xe0a512996fd8491a,0xb1749383c04006c2,0x200412388091091c,0x47ac6f5a412211c1,0xaf082718d83ce837,0xfca4880a80a802b0,0xe30120000072c201,0x6fc2100412afd12,0xe03beed8c075d991,0x80e780e3b8c20dfc,0xa800a8e41a10342e,0x42fd85cda1b7081b,0xcb3504952942b7ad,0x6fdacb255fda1b74,0x8d596a71356b5687,0x1dfb37235c66ecb9,0xe76b491505e900d7,0x83512e6f2f1a69a6,0x9a69a8dfd834d379,0x669aa0735234d34d] := by decide +kernel
theorem a27 : Q 216 [0x4,0x4b6596fda0bd2dbb,0xc7efd4b659cf1ef0,0x79f0ad24b37b2c10,0x4104865905cb4178,0x4124949000b04205,0xbb47ef42b473c8ef,0x57b47b40244bc6da,0x9e7ef159cc40f7b3,0xdc000582102dda3f,0x7aa5a39e15abda3d,0x922881d040d0ff9a,0xd0c826a6cd34d34,0xd34db98345350353,0x1e69a0a86a35d4a4,0x924d221bb07ef14b,0x7301afc2b07b245,0x417a4178cd9281a1,0xf7c69a68acd34db9,0x9a69bfb350379669,0xa6aa3cd34d34d352] := by decide +kernel
theorem a28 : Q 224 [0x1048259b586,0x4827414802a2532d,0xfb0920b174900800,0xd844019100341232,0x8091091c47ac6f5a,0x412211c12f082718,0xd927794910eba1d6,0x6461d04b8c276540,0x4a151c8342e4204e,0x2254ea2330aaa427,0x690afa04849c2094,0x92469381203040c7,0xf11b07b1bb07ef14,0xb659cc2ebe406406,0x4693802063f83d8d,0xd81583f78a5b2ce6,0x175f248e2f800324,0x102edc2b1c6ec1fb,0xc52c1ed96730baf0,0x400020b9612a5c2d,0xda3f7aa5a3db2ce6,0x856975e001cb4902,0x241225d46d6ed1f,0xbd52d967347b4e0f] := by decide +kernel
theorem a29 : Q 232 [0xc8003a1321048,0x8559198019751632,0x41321503241221d1,0x45412231c323a548,0xa440890000123848,0x47e90fea26bb6903,0xe22f443a59a99c12,0xc004022a00562c10,0x811cd2cd52d089f5,0xcd2cd1ec59958247,0x12132c2492490ac2,0x4924911b8ae3669c,0xcd599b4b3510e6b0,0xbcd3da4944912894,0xb29df44f76cd10be,0x40fe59e998b847e2,0x1249249223724924,0x122b8d9a7334fde6,0xd2cd1079b7b34f64,0x8159022f05089c10,0x81a21f06b20d34d3,0x4db99a1934d4439a,0x99069b73344a09a2,0x17345351a6a7fcd3,0x441e68209a69a2b4,0x92490054c90b4a5a,0x94b33855bd682b50,0x4300978492e52492] := by decide +kernel
theorem a30 : Q 240 [0x58e48afc56e2,0x8abc0a9c53e852e0,0x1ac8341055de6824,0xc34320d4c834d137,0x8129a29a6835d341,0x50d46ba9076e61de,0x6e6150e825db9ab4,0x20250a813f83420f,0xf8409c44a9d44661,0x5242de1334a04841,0xc2090259028a3d03,0x4d0c835320d02534,0x1053668301a69a0d,0x64d05446b2190007,0x4274208320000301,0xb6c5c800d4a2500d,0x35041d14200348ca,0x80a2d291228a1d04,0xd13f9a01053668a,0xc9a4c34d34db9834,0xd14d40d74d054351,0xaea4489df23505e6,0x89bd035934d3510e,0x69a69a8d941a69a6,0x9aa27469a0b34d34,0xd46ca0d34d5138a6,0x9bc9a6a448a26741,0x35d34d341669ad9,0xf34d34d34d059a69,0xa6a89c1a6da29a69,0xa69a6a35d489144b,0xe8206ba69a69ada7,0x34d12b9a69a69a6f,0x269a6a89c1a29a81,0xae9a6893cd34d352] := by decide +kernel
theorem a31 : Q 248 [0x6400008082f980,0x62e8900820009f,0x78177430f4104e84,0x821b40a054c1d08,0x2212442d73025c30,0x759056a4a017fa24,0xd7525ca480bdc240,0xa49f7016749201d0,0x10406802200e809,0xd015ce094242ef10,0x5a80220104a32b40,0x49020a4827dc2052,0x401a801738008202,0xbe0040045be05ae,0x802cf4010105f00] := by decide +kernel
theorem a32 : Q 256 [0x9170d7c6,0x4a39bfb3410442e6,0x9a4c34d34d503a34,0xdd0534d35d371b4e,0x349146ae81a89737,0x9669a69a20f34d34,0xd34d3544e69a29a6,0x9a6a63cd34d34d74,0xd340197a0010050e,0x8d3d00167f0006b,0x209041219249300a,0xc81a3a040cfd035d,0x2432094c8249b980,0xa92292813c920a84,0xa25d480c9d00080b,0x3f833740004b2051,0x4104762822c14320,0x54c8149b980a8c9d,0x409e45145405e45,0x54150aca4000405,0x9fc410032f193818,0xb8bdc5ce80b3dd14,0x78a1c10510e20704,0x9819f0bfacfc4eea,0x2701770b3a031f74,0x21e0a882f425f752] := by decide +kernel
theorem a33 : Q 264 [0x105e23f1e,0x3a51e36833f78ace,0x6357bd9ec5c3c710,0x92492446e4924924,0x922b8d9a8335666d,0x2cd399b7b34f63b7,0x1cb88bd0d9ee635f,0x1dfa1ab8ac01dba1,0xb780403427de0d7d,0xebc209d0810444e,0x92983a104524885a,0xe604b874eb20ad49,0x4039f1b79aea4ad4,0x85ce0ac29072e36f,0x10482251d12e38f2,0x6e638716e706fe37,0x75731b78b6437186,0x8021f341b3186cc4,0x1ae9a31869a6fec0,0xa69a0d379610240a,0xc81b3a081ae83590,0x69a6a21cd34d34d0,0xc835320d36e669a8,0x1ae9a69a69a8d752] := by decide +kernel
theorem a34 : Q 272 [0x1081444bc1ebc2,0xdfb6d6f6cb8b9e2c,0xf1b703d7c1001013,0x463c20bc240043ff,0x6c79e81f898a3d67,0x3304ba079f9034d0,0xe8009a1b353a0d35,0xd34d04d34d356068,0x301a801c81c85c84,0x10740003669a8204,0x8411508549243682,0x942a8124a48a0122,0x5d4ef6beda07e262,0x8759ccd091d0f1db,0x9f6b683a07e26367,0x617ccf2494753bda,0xfb7131afa07d6733] := by decide +kernel
theorem a35 : Q 280 [0x5b0fbf28ded,0x7db89a07c60e81f5,0x9ccc1808208207de,0x82a5d06b3a59ece6,0x2b17facd2c82f1f3,0xdafb6d0f898edd03,0xeb399823e700c041,0x605dbc6d06b3a59,0xece63af59eca371e,0xfdafb7131d3a07d0,0x3eb399820104100a,0x1efaa5d06b3a59ec,0xe639f15acd2c82f5,0x6bedb43e262f759a,0x7e67b28df6b5f6e,0x262ef59a07d03f33] := by decide +kernel
theorem a36 : Q 288 [0x47fe0106020c0c,0x7f8d9ed06b3a59cc,0x69eb30880e1225ed,0x681feda07e263475,0x9ccc106024070083,0x31fcf68315ace96,0x7319facd00912edc,0xfb5f6d03f1319bac,0xe6610ffc244bdad0,0x3fdb687c4c65eb39,0x98092a5ed7db40fa,0x7e2632759ccc2c8,0x7ee82fb5f6dcff13,0x40f8c5d6733047ee,0x180820c0bb740ba,0xd674b3d9cc61eb3] := by decide +kernel
theorem a37 : Q 296 [0x12596,0xa7259467259318a5,0x82488cc620a89159,0xecc64aa10e8462b2,0x20268208006c3a32,0xda0999400e84ca4,0x2548855919819209,0x106314209918a191,0xd2a4522000808150,0x80086c02220a009,0x2012307a2080003b,0x1c80e8c836827650,0xc9048831e08274,0x2a9d087a911ebb3b,0x4323b148a6504900,0x324990a105028021,0xb510410410412440,0x9520076390800f32,0x7682665010c904c,0x8950ce8413a3d413,0x231c9328170d4d32,0x990cb2f30c80e8cc,0x84000d874641b413,0x3881920911e8a104,0xc8c50c8ea5229124,0xac8250409740ac8,0x2413490486412990,0x493a80a9208a4a04,0xba492e82a1289752] := by decide +kernel
theorem a38 : Q 304 [0x40848848,0x209d09908140a802,0x488491015356413a,0x6a092752495a87ae,0xb66d641a7d6a356b,0x56b5605ac0b592e6,0xd2079b9b59001f5a,0xb6d6ed6db0001608,0x40b768fdea968e79,0x1deaf68f61901b00,0x361d1906d04cca00,0x74265209112b2330,0x3241220c62841323,0x14323a548a4521b2,0x413a81408f3d02a2,0x5b6413a11f58b929,0x26520810da07240a,0x8020e849d0b23855,0x9056a402497292e5,0x20eba1d64661d04b,0x8c29420250a8e41a,0x1721027112a75119,0x8555213b4a04845c,0x209001b0e8c83682,0x665003a13290944a,0xc8cc0c90488318a1,0x4c8c50c8e952291] := by decide +kernel
theorem a39 : Q 312 [0x49208244141014,0x95a1080203054272,0x922052924904122,0x810454010d82a2cb,0x410d904914a9492,0x48209105004060a8,0xb2d08410d9049102,0x94a49ec1049080f0,0x349e0b03228660ad,0x278eccfe76b77b6e,0xa07d24f137566481,0x5904a04204ba01a0,0x9a482432094c8253,0x202a48a4a04ba482,0xa1289752927b2630,0x412498c1ffc0d278,0x2c0cc0cc15a4f1d9,0x9fced6ef6dd687a4,0x9e26eace49ec907e,0xf038be4f61327b03,0xa487608212e2f9f3,0xb5f3dbe5cffcccd2,0x4f13e5660003ef09,0xd0b9603a09089409,0xe584e8f9daededdb,0x33493c4ed40fdab3] := by decide +kernel
theorem a40 : Q 320 [0x496,0x4824410436802a05,0x9d684200a8a37c82,0x48814a4906d241b4,0x8020abbd005414d5,0x940e100543720932,0x5296db65940fa4c,0x76c36c0d14dc41fc,0x93295bb000010520,0x221c0018080b40a6,0x84cc48360234540d,0xc0000000924251b4,0x7345b488734a693d,0xe8f68141b0520822,0xba0968414910e29,0xab420d35021b0990,0x4134d4124404c7a4,0xa9a5528971ad4b3a,0x94ae491ab2d6a572,0xc93b4857f2256a56,0x396d91d2a4904122,0x821b4a0a6ad0841,0x320a86e412440a52] := by decide +kernel
theorem a41 : Q 328 [0x4920824414100,0x50a4ac094011d82a,0x1390491029481043,0x682512cb52104a04,0x80091d9049100169,0x88011019020041,0x710002914d101a82,0x403c18a022492415,0x29221d258d5a1496,0x3720294924820900,0xe0821b4a0a6ad084,0xa1b9002948104368,0x2510290082445256,0x84200a84e412440b,0x520410da05005459,0x6a420940804123b2,0x922002d20410da4,0x1512cb6a0200a88,0x6c9205a093a002d2] := by decide +kernel
theorem a42 : Q 336 [0x36c809a5c81,0xd125a902b3092664,0x99c86462f4110000,0x209400c8220182,0x660992012307a200,0x808150080086c,0x1c0888280248048c,0xe88900824801924,0xc8488208a802a208,0x2086c8248814a400,0xec001ab467420434,0xeca0219209916a19,0xd082647a82746392,0x6502e9213a653bb0,0xa0bc2db85e70b85c,0x13370b911700c5c2,0xe2712480c5249245,0x145845c4514062ca,0x2e228ab5496a5675,0x65902d21764030de,0x5b1529ab201e597a,0x2ac28a2e3b6671d9,0x950a4b52b3ab2c8a,0x56119a42acb2d0e2,0x6acb9796452a2ac8,0x5058aaeda1872391] := by decide +kernel
theorem a43 : Q 344 [0xdb1db2c31d19cb43,0x224b7ef4de9b324c,0xec8078b1c84db602,0x6f7640e896fde159,0x3665a2f76032d082,0xe9b200a134a92c8,0x3702b30999267219,0x188c6201b2d4820e,0x8925bd605766828a,0x3098c79277219988,0xc620000641040220,0x7ac50a98044022,0x2e402660e441b4a0,0x6c3bdb2c07796841,0x74496fde17970d9,0x92672da18bd10014,0x5152c2f2c5145905,0x68408b96c8ed0a1,0xb7ed0a080c104104,0x104360820c1c8208,0x2080c10410502082,0x43041928c4104760,0x8203928c41049062] := by decide +kernel
theorem a44 : Q 352 [0x1245648aa8,0x158ac9159158a056,0x2b2001a7124b0222,0x40d521f9302b02b0,0x11c12212211005,0x2304884884404922,0x1014244284684245,0x100001a19d082744,0xa0219209d1ca19d0,0x810d332a09d18e49,0xd5cf24374ea74008,0x83d041018019044,0xbb84cc022154188,0x48c0ea8df0008203,0x3a01100082a620,0x4432402660b4400,0x10bc09efb3d93d96,0x7b1526e704924863,0x8a9b0492aa090b78,0x84c103a4b2118a89,0xb6404d2e40e892d4,0x815984cc93390c8c,0x5e88000190411000,0x3d62854c00440222,0xe402660e44176940] := by decide +kernel
theorem a45 : Q 360 [0x14,0x292d4eceacb22958,0x46690ab20186f2d0,0xe3b657bcb22bd156,0xc282f4bb6465c8e4,0x76b905f85a70aee1,0x70b8166e170b8063,0xb170bafa6e34d018,0xb8d37d1451451611,0x7114516517114550,0xa4b52b3ab2c8a561,0x19a42ac8061bcb43,0x8e595ef2c8af4558,0x514162e3b6465c8e,0x640010102a002202,0x4848c01640246074,0x1044080412400c92,0x7428414100504014,0x10182a2c8248814,0xa400003433a104e8,0x9406c21920b90634,0x79d09b40869995,0x4e8c724ea05d244,0x74ea740011da848c,0x2122110052304884,0x8844049221014244,0x28468409658ac8ac,0x8ac92c0888189035,0x64915502b248cc50,0x2b24004d04312a03] := by decide +kernel
theorem a46 : Q 368 [0x10410411d,0x8208ec10418ad041,0x410410186c10662,0xb10410410186db60,0x8331588208209a68,0x20e0dcb34a4e5901,0xdf4dc810498b234,0xdbd9a6bb0d46c37d,0xcb234505c5e88002,0x1b0410411d820820,0x8315a08208208203,0x1820e0de2082082,0x30db6c10662bd04,0x104134d04192af66,0xdb2cddc785d85176,0xcb37c2e170b90a8c,0xcae5146ea6100cae,0x22feab3722be169c,0x2913dd171b8505e1,0x70b85a72a6e34d97,0x78b8584df45058a2,0x8a28a2a22e22a22a,0x20b19a4a942ac806,0x1bcb538a59657bcb,0x228c7a9d9d596457,0xb4cec55b0bae976c,0x8cb91c8a51c52416,0x29368a4f22922922,0x84cd14d14d36f648,0xa69a49248a9b0d92,0x493893292492493a,0x93292492efa492ca,0x4924044aa49020a9,0x960af790c8c4ae17,0x5ce432317a6c100] := by decide +kernel
theorem a47 : Q 376 [0x6895ec6584,0x7185124b2018ef2d,0x4fb90bb2bde59946,0x3cb2d4a545753a2e,0xa733bda677b6465c,0xce66638cc64c7d71,0xc98fb538a8b8fa24,0x91554662c115924b,0x1d34d105822a282c,0x574231513206a143,0x608a3b2621614282,0xc1145262d0104072,0x81250a48089d481,0x6920d9a082941560,0xb9c96a6257602274,0xd8201b498642922a,0x599c32596c467db6,0xa864af6b6cada520,0x1d2cddc6b5ace4ad,0x46acb2d4a5772d60,0x5ae723565a1371db,0x229de723919ebb3d,0x8acf6431c5eca24e,0x719244049ec957b4,0x8462b220e884c104] := by decide +kernel
theorem a48 : Q 384 [0x120,0xda449f5836924810,0x54cb04acfc96403c,0x5ee582e725ad8bd5,0x9bc10050c24af149,0x2eb43a91ff285215,0x64030de5a1c72c95,0x9f96403af45590a4,0x57171db232e47222,0x8a4a71493e497152,0x14923b9228b90208,0xb32567acde0a8582,0xe396153228a0b8b1,0x1004b6a89a5643b7,0x72d482f22478b92b,0x3f2ce3463daaca9d,0x4af699192ea24924,0x3ea49f699ded9df7,0x3b9d50c38b5086c8,0xfe99148ee99c3b4c,0xa42ac8061bcb438e,0x592b3f2d6af72c85,0x2278b8ed91972391,0xd86dd0d8ec36db1,0xd86e145bac76c8ec,0x363b0de288edd1db,0xb4ba3b1de308cf18,0x52c810540af63333,0x2176099c8666231a,0x810888de20115562,0xb22b158e38959448,0xaab2282488722496,0x4aad0e8462a6c104] := by decide +kernel
theorem a49 : Q 392 [0x6,0x1810703a0a054115,0x92646745156150dc,0xe83f85324bd5810d,0x821b0436086c11d8,0x30823b043608ec10,0xdcc52b08cc104104,0x104061b04101cc52,0xa082082030418082,0x8208a2820e0dcb3,0x4a92492876422552,0x481054cb057bc864,0x62572c17390c8c5e,0xacde080285250ed5,0x6d5650e452b08cd2,0x1564030de5a1c72c,0xaf796457a2ac8571,0x8b8ed91972391153,0x15c5252c4d285849,0x448a2e760b88b902,0x8b32bdacde0a858,0x2e396153228a0b8b,0x11000436086c10d8,0x21b04760b208ec10,0xd823b0437314ac23,0x30410410410180c1,0x706f10410410182,0xc408208228a0832,0x54acca10d92bd06c,0x5253a8743ae2f0ed,0x42965900c37923a1,0xc72c959f96b57a2a,0xc8522f8b8ed91972,0x3910d86c7708ec36,0xdb1d86c96f8c2331,0xd86c761b3eb8ec37,0x886c261b1dd21309,0x8ec77aa2dd78ea8b] := by decide +kernel
theorem a50 : Q 400 [0x190a855,0xb0cccd2e041d3210,0x59b2116220092852,0x5b6112a9020a9965,0x90c8c52a02682001,0x9015ce03a1521521,0x2a206ca43c000508,0x40c06999404105d7,0xa5410d0412a20628,0x15c628ed2aae5810,0x74150ab61999b159,0x21059b2116220092,0x44ad4ac8061bd4e2,0x965b36b25d7e9526,0xf13969500c944b8c,0x921ea569510dd3f3,0xe96549536cac5593,0x28e5a905a856592b,0x3f2c467463269da9,0x751790ab6175deed,0xa9a73b9d237bbe8a,0xea7ee34b2ee263a9,0xe263c6de5dc7d9df,0xb4cee56efbafaefa,0xefa928525b0c22f5,0x24082a6582e72191,0x895d808bd59bc100] := by decide +kernel
theorem a51 : Q 408 [0x9ebb3d31c,0x8e7b218e2f65124b,0x159cc91012632550,0x87423159ec548109,0x8208000006c76827,0x7d0000d78b90508e,0x40413a3d413b88a2,0xeba9a6769d4ee403,0xea8ff403e1500f4b,0x8f0a80774587d5de,0x545c6e170b85c6e3,0x4de59a807355170a,0x28a28a28a88b2a4a,0x1490112a92041505,0x582e72591895d828,0xbd360800440440e5,0x85085084a881a28e,0x70004104a8818182,0x10301a4654105d7a,0x540ef0ce3c1b4aaa,0x8209510303042,0x60348ca39614214,0x220695103451ce82,0xbaf4a821e19c783,0x695562a7e4562be8,0xce4f618e2b609ec7,0x719244049eaa339e,0xcf62abd442315910,0x744260826c2ac2d2,0x85144d2e4083a2c9,0x82ccb21918b1100] := by decide +kernel
theorem a52 : Q 416 [0x286515a94571,0xa8743abaf42ce654,0x296592b2e852b08c,0xf2472c83bfad5ee4,0x2a1500e2e396d91d,0x2a52a4e35a559149,0x25265820e7ac8078,0xbdcb2c172b201e2f,0x7247fc114308ac57,0x1ad0eae3d0eabbca,0x1485495972cb20e7,0xe403af72150a8071,0x71cb6c8e94515c62,0xb8dc62a4292e3149,0x719228b9499071d6,0x6f05145403c590ba,0x182e3854c88a185d,0x6a195c69915c699d,0xb3994ca42ac9597,0x2cb225feb57b9642,0xa01c5c72d0e86119,0xed91d2a86150a2bb,0x4e8ae358e861d0a8,0x521564acb965906f,0xf201d7b90ab422e3,0x96d91d0cadb56d29,0xe966ee35ad6720,0x1d2b9246acb2cb2e,0x6d0dbe46ac807371,0xcb6c8e9524802a64,0x85a560af792cce17,0x5118d4084463480] := by decide +kernel
theorem a53 : Q 424 [0x41,0x3b680866d46e9474,0x14211409743a8276,0x9413b4924a53d3a2,0xc20b19a753aa1865,0x6a142c34e85db9e8,0x7d5de490a92b2e46,0xac83ef900ebdc854,0x282c5c72db23a527,0xbae417a021beec6,0x8a69a2e14d37962e,0x34d74d34d50df4d3,0x4d34049536cac549,0x947250acb20f7ecd,0xa31e44d3b53ebaf5,0x3eaef2150baef76d,0xb3bbd494292db08b,0xd49020a9960b9c86,0x462576022f566f04,0x142966d6d56d56d,0x569500e16da42acb,0x20186f438e5964e0,0xfd2a21e42a15c628,0xef6d2a01e965c302,0xe82815045649919,0xd1455854373a0fe1,0x4d92f56d89c2e170,0x6c762ebe8b85c2e0,0xf38bebc2b38c62e2,0x70ba924b8c9318a2,0x8ace845671d0c2db] := by decide +kernel
theorem a54 : Q 432 [0x9022071b21,0x9041784824861924,0xe84882086d288208,0x2641505c80c52440,0xa520000186f06020,0xea771010c90508b5,0xce875021a665413,0xa31c899e9d44c7a4,0x28e9d4ea86150a16,0x1a742edcd687d5da,0x5724854959723564,0x1ffc8af72150a0b1,0x71cb6c8e97206815,0x902928114760502b,0x22928104060e8a09,0x32000e84c841221,0x56466006c3a320da,0x99940c90488f450,0x82646286474a9148,0x8019000107a03200,0x41018220029a804,0xec0a842074110d40,0x64001d09d082442,0xac8cc0005082642a,0x6c925048854508,0x2465405d45952291] := by decide +kernel
theorem a55 : Q 440 [0xc07a80c360345c28,0xb9580c061b11386c,0x72a21b26bd21b01,0x93fd919b6c36eeba,0xcb0a0902836081d8,0x1924e850a0968414,0x82028a810d84c820,0x8a2a0922013dd201,0xce841d4edb7301b,0x8874324142131ea,0x90ee74764d70ea1d,0x821a09d1ee49d44e,0xfa49ce9d4eaa3319,0xe4d519ab88ce470d,0xcd54555558554551,0x998cc641710fa2a8,0x2c168aa8ca080c10,0x410406080c10d820,0x8307208208208203,0x403b410442e08325,0x18821b0476086c10,0x18c7904134d8b6b8,0x9bf85a70a1b749af,0x8062e1702cdc2e17,0x2c50584cd3441e6,0x86cd018b8d3531e2,0x8a282c5058a1b140,0x6282c1628aa1490b,0x4aceacb229584669,0xab2cb4389ab2e5e,0x5914a8ab214162ab,0xb6465c8e46496492,0x4920aa09604182d8,0x39826783d925302b] := by decide +kernel
theorem a56 : Q 448 [0x52711,0xfc484287c6ce65b1,0x5937ca651f3dc920,0x98c922024820884a,0xe9ce12dba4d774a7,0x8add3d8b8a4e222,0x4924911b92482457,0x1b34e66d2cda59a7,0xef3510e69ef6b8a3,0xf85a70aee170a8e5,0x41633370b85c0b14,0x161328b9a6a21cd3,0x6f62e35135514505,0x82d10e28a282c162,0x8a282c162a22a304,0x8f1143e37132d8ad,0x66887617ccd428a1,0xeb32b62b22565952,0x492237249cb6d857,0x1b059cc565b0594c,0x16887059ec000801,0x8280815000488202,0x21c45e1230100301,0x159009180a0e4df4,0x43820dcc56002030,0x406080c101821b05,0x90436080e4a15646,0x608208208203403a,0x4101820304104180,0x10d823b04360c0c0,0x690f0a80c1045162] := by decide +kernel
theorem a57 : Q 456 [0x53f149058a4da29,0x3c8a48a48a133453,0x4534d12b9229a6a2,0x48a031db6c924924,0x864ebe92492480c9,0x949649249b496492,0x4000002094004101,0x800880214d402660,0x95004448de500918,0x2937002902100265,0x209912daeb000603,0xf1818201b4eca860,0x806d332a34a6e826,0x46a96b572994ced7,0x14bf0b4e15dc2e17,0x2cdc2e1700c76db,0x170ec5d7d34d1279,0xb85c69be8a28a28b,0x68be8a280c5945f4,0x51432000e84e8412,0x21564660000301b6,0xc508329994046a09,0x10e8a1065232a145,0x58b4a4532082082,0x340820820820306,0x41808a2c544a73,0x94b729efd27fca2b,0x5994e49049048f01,0x49c46c1cc16c0ac2,0x21d665307b924824,0x52c12408407314b1,0x4b0887053482707b] := by decide +kernel
theorem a58 : Q 464 [0x82,0xf08875db957c52b7,0xa2b3adfbd567ffbc,0x2fee915dc2e370b8,0x505e170ace54dc69,0xa2e15935d05a2c50,0x58a28a2a22e228a2,0xa22a248055fc8206,0xba0d01837020a21c,0xd04986801834d40d,0x36e6018cdc69a2e3,0x4da41ae9a0a86a35,0xd4b6b8aaf85a70ae,0xe170b0e44168b34a,0x9f85c1b1db67c505,0xe170ec5d7d34a8f8,0xd345c6dccd745058,0xa28a3b161c451450,0x58b482d162c22c21,0x221ca7e04bf80d91,0x4bc2000010402660,0x9410406002200220,0x8885402460a45c0,0xc078b148c10,0x21ae650004904c8b,0x53a30408699953a9,0x4c805d21474b529,0x94ca6553aaa50b4d,0x3a97428e95d4faeb,0x59242ec0b672c895,0xa5e5d6a5c9dc8505,0xfa2ac2ea5119e976] := by decide +kernel
theorem a59 : Q 472 [0x4969f0548,0x40b3e32369341053,0x629a130680498683,0x6d351a41f3723691,0x4d0583403a1a9906,0x9b73c2d281a6d38d,0xa760e8059701108b,0x1e10488579918e40,0x3019f5cd2c3840,0x69d9472114dcd41,0x220c7cc8cd2bf840,0x6919515dc1b7336,0x948a440080815001,0x406088000820123,0x3a2670918088947,0x40001b0110e00400,0x6d0c900828400840,0x5a0477d8ec563b2,0x3aaab6090c663924,0x50486331aa64a118,0xac803a2130410104,0x10410182086c1041,0x8390410410180db6,0x8208203928f4104,0x10416083251e8208,0x2080d00e504134d8,0x810182082082086c,0x1041839041041018,0xdb6082082034039,0x4104106d041928c4,0x1041040725188209,0xa6c44e410c8da410,0x510e6a00930d351a,0x682cd37546a00e80,0xdc6d281a282f0a76] := by decide +kernel
theorem a60 : Q 480 [0x1452fb8a5ef2,0xf38a2925df009141,0x4762a008b1175d3,0xee85401d00b85a50,0x14505e14ec0003b2,0x1abbd52097420434,0xe98c040b9e5c7415,0xcc5aa904ba1021a7,0x7d41d4e8f5d75924,0xa74905d21474ea74,0x80815041018105,0xe1230008aca0942,0x4607411105e80001,0x406801020a18006,0x50c9009d82d00882,0xb7e045558ac8a,0xc562aaab9c122aac,0x8a0920027f1218e4,0xa110e8462a6c1044,0xb241289c2524a905,0x904884ca4176f8b4,0xe8b2e92931490416,0x142852410410459f,0x4916dd245af4921c,0xba100e0728a7dee6,0x101c800d082642a3,0x90940e6a06841222,0x541326d3cc8d2291] := by decide +kernel
theorem a61 : Q 488 [0x18000,0xcc6e00041018220,0xb3c2513c01640246,0x7411105e8048369,0x18bd241b24640823,0xb401510410054172,0x92205290640661f,0xc865d3078a5f70c,0xa0d86400006036da,0x84a03487a665010,0xb1d05c87450800d2,0x32a02fec5a522910,0x180c06036d86d90d,0x80cc4f2b2330180c,0x362bf0d80e5e4260,0x30d80f074a2dd61b,0x7426139690006000,0x32f780000410182,0x200854e80480781d,0x11a805cc0e8222c,0xfd001964c3e1974c,0xe2979c20c80000c,0x6db1420034cca02,0x30ba0900e1d14200,0x348ca80bfb16948a,0x4432c983c3203303,0x86452ef86506c320,0x301b6c50800d3,0x3280853e82e43a82,0x1880d21e9195017f,0x62d2914880c06030,0x1b6f50186c06db85,0x16eb0180c362970d,0x80e54436e86c065f,0xf9591986ddd75961] := by decide +kernel
theorem a62 : Q 496 [0x2,0x4b059d1904882086,0xd0008ed441040023,0xb520b90491029491,0x4004205402080e03,0x3105ce123024207,0x603031105e805420,0x121824e84882086d,0x476a24100476a0,0xb920294914080c10,0x182030406080c101,0x821b0590436080e4,0xa156466082082030,0x1b6c104106060348,0x7c942a0820820830,0x2082080d00e5041,0x1458800000c84040,0xa80002080c110042,0xd740246054046a01,0x2303a088b3f40064,0xc8742317841948,0x85591980000c06db,0x1420034cca02323a,0x910e8a1001a4654,0x5fd8b4a4522080c,0x10182030406080c1,0x1821b0590436080,0xe4a1564660820820,0x301b6c1041040680,0x72820820820c0082,0x830301a43e4a150,0x4114588506371490,0x48089740ac9228a9,0xd42c20823b150045,0x88c7e9f742a00e80,0x5c2c280a282f0a76] := by decide +kernel
theorem a63 : Q 504 [0x411de18,0x6741d32cb21b6848,0xb964ea414fc91a9f,0x265205ec0823bc0e,0x19dd16196070cee8,0x48a964817b64eec0,0xb0410da080243502,0x48208024353049d0,0x99448a9200169329,0x2443a41b412c91a7,0xd2086c3b412c48c8,0x91504a94800072c8,0xa1131c328001909b,0xcc5ab2058b505098,0xc90829e1d405d45c,0x5421942a05805800,0x434abbc52697347e,0x852a905800d0e12,0x4116dc5a9d33f99d,0xf042954ea4ba904b,0x529d54aa4b7ecbac,0x99bc56667a59a592,0x17b20b32fda0bb41,0x76995dc664fa5da5,0xd05cadd0582e9741,0x47781c0121e8b0c,0xb0380243d30448a9,0x6491c902f6c9dda1] := by decide +kernel
theorem a64 : Q 512 [0x8218249,0x3a1220821b40a890,0x40a82e480a520410,0xda0090d005449041,0x494c02ce84ce08d,0x9e93212248a82488,0x6b74800c8002420,0x540008203044011a,0x8048c12842074111,0x67e80000000a4065,0x402a60a40443800,0x301006c702241b01,0xa2a02e021afe332,0xd94c35bc664a0ba9,0xc56919805a6402e5,0x32493d97412492ea,0xeb92842047d1609a,0x1d48464a30208ec6,0xda659658619d0742,0x45cb2752263e48d5,0xf93a902f60411dec,0x1d05deb61755b00,0x7458b8ab240bc327,0x5205ec820410da05,0x4430492842b56590,0x56a05467fe480b52] := by decide +kernel
theorem a65 : Q 520 [0x24b059d1,0x904882086d0054c8,0x20802a0b90491029,0x4800410180411001,0x8b84cc0000194900,0x9180dde04501bdc4,0xaa7df013190def2,0x7b27b2060d9f02b2,0x78a43e49207240e,0x690f160c5592403,0xf0acf6481881590,0x316055517962ba08,0x2030080110440060,0xe13b008a0373883d,0x4940a848c06ef58b,0x8a002086d0048682,0x4415124104a01823,0x6fa4e84e922a03d4,0x9100d6e949240e48,0x1c0d6df3d903260f,0x5592486e7805fe25,0x9cc9e882583b2609,0x5506df82583bc521,0xe4e6c9b410436824,0xa248103bc02ce84c,0xe08dae93a1228208,0x2a0b9049100d7e9,0x200821b40a82f709,0x6842180c133824e8,0x56a0544fbe080b52] := by decide +kernel
theorem a66 : Q 528 [0x12592590,0x3870f93180daf02b,0x2072a39e481c9240,0xc40ac81c9240e068,0xe7d04aac8069e159,0x8e815572aff32082,0x3020001501c7c40,0xa8d1c24600115941,0x2848c06ff044417a,0x10436944902076,0x608e2e93a122820,0x82641505c80c5244,0x35fa524b2490310,0x2b2072490381a39f,0x412ab0e3f2632060,0xe2f02b2072a39e40,0x33f0acf740aab900,0xf9d0002080c08000,0x1900a80e1e205465,0xe1230059009180df,0xe08882f40000119b,0xa0be21500000c808,0x81d00060221c040,0x3200019c1c2031f0,0x918022b7a021bfe4,0x562ae8ce4961bbe0,0xb608ecf7d9245048,0xeaa3386398caa98a,0x8462b200e884c104] := by decide +kernel
theorem a67 : Q 536 [0x8efb1dc647,0x1d91d555b0492c56,0x18e48a093192a843,0xa118ac31c1481098,0x20891fe4df1ab861,0xbe40539ba79d2092,0x186493a1201c1043,0x6944104a0b901881,0x4a40001b0d935c04,0x1d4ee2001920a116,0x8083a9dc504e8f72,0x397a393d21474ea7,0x7201f547fa01f0a8,0x7a45403baf9fc2a,0x1fd5de545c6e170,0xb85c6e34de59a807,0x355170a28a28a28a,0x88b28019000102a0,0x41018220029a80,0x48c0a842074110d4,0x8871b3a190417,0x80eea1d01de5e62b,0xaeaf42000c42a2e4,0xb080543a4841017,0x118a442a282c2152] := by decide +kernel
theorem a68 : Q 544 [0x13,0x1c6e73155c73198c,0xa2dce621198c922a,0xa8cc5822b2431c74,0xddc498cc7119882,0xed54878a80715d0,0x8c54498e33195d73,0x198e22fae4a1998c,0x922aa8cc5822b245,0x87c740dbc41608a8,0x4038ae8460ed5487,0x8828b7316e773145,0x26e6293eb9091528,0x451128dd03a38a22,0x145403a02a01c54e,0xe504002020587820,0x80c0835f09980442,0xa83181d51be00104,0x360081054c004432,0x420b44001cfc0863,0xf62c3e431cb161f1,0x551bfae092486c12,0x406fec43608100e6,0xb2118a880008081d,0x221c0436709108,0x40e80903e8000008,0x8700201019d08050,0x8584168010800b40] := by decide +kernel
theorem a69 : Q 552 [0x104,0x7786d32cb2c36848,0xb964ea4727c91dbd,0x205ec013bc064400,0x2b022508812849,0xc11c9e0750262024,0x919749cf1d3b38ad,0x411d921cfe5b0ebf,0x107a75771a823a,0x3d393aed521d14c7,0x49f408048ac922b2,0x4b739248ac923a39,0x7924587c928c2447,0xf810044015801101,0x9262004220004100,0xa82403c18a024c55,0x15cc663edce6328b,0x739884663248aaa3,0x398c5711988206d5,0x487c90c71d038f10,0x5822a2a01c574231,0x5124564915925b9c,0x9249159248b0f91d,0x37f1249161f218c,0x1a2447f8126388ae,0x63eb8e63ebac5b9c,0x131922aa8cc5822b,0x24587c741d3c4160,0x8a8a80715d08c544] := by decide +kernel
theorem a70 : Q 560 [0x190004840,0xe800104060880235,0x918150840e8222,0xcfd013190f3f27b2,0x7b01dfe05640f148,0x7c9240e481c0d21e,0x2c18ab248075e159,0xec903102b2062c0a,0xaa2f2c5741040604,0x74e13b008a03c7,0xc0b0f4940ac07975,0x8b8a000010406040,0x12402460c4008416,0x8112903acffc0020,0x86d2892082505182,0x3c384807245407a0,0x1ddd2924f6481c0c,0x9fe4c1eab2490f1f,0xe7c4b3993d104b,0x764c12aa0f0e4c1,0xde290f27364da082,0x1b412892082094c2,0x859d099c11dfc244,0x915049100eee9492,0x4921dde4664764c4,0x412427bc92c92415,0xc01180222a105144] := by decide +kernel
theorem a71 : Q 568 [0x5271e388,0xda0cb62b3994cf4e,0x7b44bc28f8acf4f7,0xb0897d8471ded249,0x6596a41792a5d12f,0x966f2cca972cb53a,0x92ea74925a5f9917,0x1058cf6d4d399cec,0xc7115cc64c7d71cc,0x7da98b8fa2491554,0x662c115922c3e3a6,0x9a20b04545058ae8,0x462a21385d71e9d0,0x10d77634d3510e69,0xa68b8534dbd8b8d3,0x6934d34435d34d34,0xd3402878f1d46d06,0x5b1594ce77b3dc92,0x632487978248ac85,0x792632496496e70,0x4923a3bf87370200,0x820302003b70998,0x1949009180f2e,0x4501e7e0553ef80] := by decide +kernel
theorem a72 : Q 576 [0x124b24924920aa09,0x6408305b07306a70,0x7b24a6160f24b249,0x24905504b204182d,0x83983b783d925308,0x27000433a104e894,0x43241322d433a10,0x4c8f504e8c7240ba,0x428e994ea50a0a95,0x124020a9509cb42b,0x48ad0c5ea262402,0x4000190814200118,0x1910012064415281,0x50a9815040200011,0x815000b47af000c8,0x4a03d7c0a84a3a50,0x2a12200094282a54,0x490082a54272d0ac,0x122b4317a4c49252,0x4b249241504182d8,0x39839783d925302b] := by decide +kernel
theorem a73 : Q 584 [0x922b249,0x2482881581060b60,0xf60e60dbe494c0ac,0x104106060820fa3e,0x7041041018301041,0x70bc88385b82b87b,0x873879f5994c1041,0x182082e8f7c1041,0x63f891070b70f70e,0x70f1f056b329c915,0x92490501060b60f6,0xe60f0e494c0ae49,0x248ac9249840ac07,0xb08305b07306d714,0xa6104f2456492492,0x41440ac08305b07b,0x7306cf24a6160f2,0x4564924920a20560,0x4182d83d83983bf9,0x2530827925924924,0x905504b204182d83,0x9835783d92530827] := by decide +kernel
theorem a74 : Q 592 [0x2020,0x5400440412140080,0xdac8048c0e920884,0xa01049003249d091,0x504014101500541,0x720922052900000d,0xce8413a25007686,0x482745aa919d0810,0xd332a09d18e49d40,0xba4f6e9d4e820820,0x820c0c1041c480e0,0x820820306385e43d,0xc41c2dc15c39c38f,0xacca724922b24930,0x81580f61060b60e6,0xe2e294c0ac10410,0x4104104181820838,0x8ffc104101831c2f,0x21ee20e16e0ae1ce,0x1c3d665304104181,0x82083e8fdc104104,0x101830104170bc88,0x385b82b87b87386f,0x75994c1041018208,0x2082e8fbc1041041,0x182c7f1220e16e1,0xee1ce1b9e0ad6653] := by decide +kernel
theorem a75 : Q 600 [0x824801,0x924c848828020305,0x4410410d90491029,0x48000068674209d1,0x28086482e45a8674,0xd021a665413a31,0xc93a8174851d3a9d,0x1a19d0034086,0x9d94043241322d43,0x3a104c8f504e8c72,0x4ca05d21474ca740,0xd16d80880c850a5,0x8488551000cc841,0x50124122151420ca,0xa42ab6442a9148a2,0x390390007c9f5c2b,0x52b42442ae800608,0x42a90a80920911e8,0xae843d5b223148a4,0x5d55554f9ea9ebd5,0xcdaa8aa43f55594c,0x68f240f455319f1d,0x5b4f7eaa2ae6cc68,0xaa01746549202255,0x25027464613b054e,0x432312a0a8200000,0x40a802121230008,0x9390091815044100] := by decide +kernel
theorem a76 : R 608 5 (p [0x5,0x82642a007400c57,0x4212a442ac8cc024,0x941221514501a091,0x95015916548a4400,0x10102a0022121230,0x2036b2012303a08,0x84a000010102a002,0x1b04111048c01240,0x24607444800000e8,0x1e403413b280064,0x824418f0413a1515,0xd087a911ebb3b432,0x3b148a6504900324,0x9d09105041041004,0x60a82e412440a52]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18)))))) (A (A (A (A (s a19) (s a20)) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27))))) (A (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (s a34)) (A (s a35) (A (s a36) (s a37))))))) (A (A (A (A (A (s a38) (s a39)) (A (s a40) (s a41))) (A (A (s a42) (s a43)) (A (s a44) (A (s a45) (s a46))))) (A (A (A (s a47) (s a48)) (A (s a49) (A (s a50) (s a51)))) (A (A (s a52) (s a53)) (A (s a54) (A (s a55) (s a56)))))) (A (A (A (A (s a57) (s a58)) (A (s a59) (A (s a60) (s a61)))) (A (A (s a62) (s a63)) (A (s a64) (A (s a65) (s a66))))) (A (A (A (s a67) (s a68)) (A (s a69) (A (s a70) (s a71)))) (A (A (s a72) (s a73)) (A (s a74) (A (s a75) (s a76))))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk B p11u2d3 p11u2d4 613 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem a0 : Q 0 [0x22,0xb22aa8ce2b159258,0xc7048ac562b244a,0xc126325508742a88,0xce2b298a90212040,0x919b7a28346968d2,0xd27397b676e8cce1,0x61c36c213d1c3ad6,0xe1d61d57708ce579,0x300bc24b875007c3,0xac3a8ae119a4ed05,0xdb7bd6105aeedaab,0x84c2733f09d213d1,0x84e47aeb8bd516eb,0xd517aa2d529256ad,0x6acb5299d0a46945,0xa4906c378b2564c9,0xf03fa94cd2fbd4e,0x29611ea56a52af42,0xad2564e90f07fa94,0xed2fbd0e24bbe924,0xb2417a1a517a9d0d,0x28bd4d200798c927,0xb27b07b0481c922a,0xa8cd492400450633,0x11450ac7636ef63c,0x574977626ee07e9e,0xcfbb4c798c927b27,0xb07b0481c922aa8c,0xd418cc6490011414,0x50ac7636ed71c57d,0x8777bbeee0fe9ecb,0xbb4c70e8007203bc,0xaec324f2104e895d,0x7580000c07830e86,0x490800d3b2801561,0x91188d040b168743,0xa48400699953b4be,0xc62ebac977d24964,0x82d3a9945168a28b,0x2f347579a30a30a2,0xd119a2f268a2ea3a,0xa2db851c1c28b75b,0x2ca8cd70a30a2d1b,0x192dda518516ecef,0x566145eaeb85170a,0x2d97db3cb2ed6d90,0x9d6d9a59a516c8cd,0xe793e5975925b34b,0x34bcd919f2ca4d27,0x6b34aef9b184dd99,0x7d2ee0e945bac26e,0xd2f309bae945d28b] := by decide +kernel
theorem a1 : Q 8 [0x2056001102418c0,0x1151159005600e,0x83423405cb081aa3,0x6906966a96805e23,0x39a59a3d88158009,0x205600390008ac86,0x80ac06840d00851b,0x55c74b354b564f11,0xe0fd2cd569c00022,0x49000008a800720,0xd082e583402146d6,0xed4d1d5b5d32c46c,0xb57b55a7102b0012,0x4800022b24015809,0x812010b48e906b2,0x3eb9deb566ce9d64,0x7d7a3d248092c492,0x813a22549d82a464,0x6257284c044d36fd,0x5d7ddbce33627a76,0xf802fa66a1490b4a,0xceadeac921564aa3,0x91ab2f72572145c4,0x51455b4308cf64de,0xdac6f5dd8acb64b8,0x9ea027d401faccd4,0x29216959d591f5d6,0x95c92156591ab2e5,0xe452b90a85058b88,0xab6c8e9758dea839,0xc796c9673d4a7a80,0x7f53d8e40e407413,0xc8463080940741a1,0x72c2048953a20648,0x4c26690812132490,0x95b36f69a0ed9dbd,0xb4b49ce5edbddb33] := by decide +kernel
theorem a2 : Q 16 [0x124f64,0xb3d920f649663208,0x8081d92af6175cf4,0x45ec1e90c7b1031f,0x28335d6df965f2cb,0xe6ede6b71f35a754,0xa49536cad424dab7,0x2b2677295a64692a,0x5424d2b201f0f52b,0x534346b5088c5caf,0x796e518f53a809d5,0x3a9d58695a646492,0x4d3e924b27dd4ec8,0xcb9dc8d323924967,0xb045ec9241101045,0xec117b07a4383d88,0x18f9419acb7ceaf9,0x65f25335f21f9d4f,0x8000900444000420,0x8010228daae3aa4b,0xab27ac1fe9e3a15a,0xad3c8000040ac002,0x204822a22b200ac0,0x1d04841720900848,0x3544f541756d753a,0x73674ea82eab4e04,0x3906a8007e00000,0x7412a04e82402,0x177bd5ad56fd66fd,0x51fcda3faa0bad53,0xc0640c1927b0080c,0x8183200fe424020c,0x92406060820c1608,0x2801b8718418a0b8,0xb6b89d3933a71417,0x88124000022a,0xe824209d04804,0x2ae7aaebaeda9bba,0xa3f9b47f54175aa7] := by decide +kernel
theorem a3 : Q 24 [0x4924,0xb2990c7340639249,0x2040c7218f1a9cda,0xc06366496584c063,0x839c0b41aaeb6eab,0x65aad96ab03382ee,0xdeab71c31c86390c,0x7218e0e440c73207,0x248ac66283d92480,0x8a0f60b02b39b93,0xd36be6b6fcd41f96,0x5d376fe40be0c0c1,0x41060703b8b820c,0xc060c31820820c0,0xc104181830304020,0x82083200fc181820,0x90c19ec00920aa05,0x75506ad6dd571aac,0xb31b2e82f76f8639,0x2454c763925960e4,0x4922b198a0f64920,0x3d8a0f60b07b390,0x27d283e6b6fcb2f9,0x65d376fe5c6ac8d5,0x540aeaab23b1abec,0xd5d5e409eaab4679,0x1aaaaaa8cfd91ab4,0xaa8c8d555531e3c8,0xdd156955191ab23,0x9fa8c8fd91a3233,0x1c926222f609ec96,0x632088093d9e8764,0xabd85d73d0ccf445,0xec10443941c25be4,0x8fc9cf929c337fe,0x4f68a2d145175768,0xc204746146145a23,0x345e4d145d4707aa,0x30a3838516eb55b3,0x80be146145a34e7,0x25bb4a30a2dd91d2,0xcc28bd5870a2e145,0xc924b2bac45ec1ec,0xf64904404117b045,0xec1e90e0f6214f35,0xc715d25f9b27f383,0xfe678e0b9bff35a7] := by decide +kernel
theorem a4 : Q 32 [0x27b22b88ce2b,0x1d91582582494c6e,0xb8ac31fb2440498c,0x95421d08c5618e0a,0x4084c104b636abb5,0xaae96aba5aace769,0x4d567b65e6c821d9,0x7576c81fc0eecd2c,0xd28b6466fbc9aac0,0xdeab759c1a8cd6db,0xa59c1d2f3a9aad95,0x19ae964d6bb55d39,0xc96ed2ed28b76774,0xbaa345a8f474a2e9,0x45c92592c9209259,0x2c822020664a0c6a,0xaf6082206366d6c9,0x6d959f2736678e6b,0x15b350756a49530c,0xad43ad599596e562,0x6b9da48d6a1245c9,0x561ba3be5adc51ad,0x1af2c95796e518f6,0xaa9c6b51b8c9a557,0x8924964fbb6359af,0x3b9ddaed8505e16d,0xc2e175d08b0e4754,0x5ec4e1706c762e84,0x5d7422ebe8b85d7b,0x170bae358b0ee49c,0x4d3e924b25d14517,0x5175161c45875458,0xb48b0ea8b169d5e7,0x249888b1924f608b,0x183121c904404116,0x30631095d3dbad38,0x4b6e9cdd29c3c877,0x753e92410082090c,0xb20680525a37b77a,0x68fa962339ebde3d,0xea638102b0092096,0x24000064015882,0x142d23a3daf9ac8f,0xae779273591f5e87] := by decide +kernel
theorem a5 : Q 40 [0x149629a292a,0x3149358a48a484c5,0xd4984544268b3452,0x4524524524262a8c,0x9158a89a29a6a4cd,0x598cd84d4492486,0x9b2492426484c27d,0x3241663242649213,0x242613e9934fa4c2,0x4c24c2134593084e,0x57819fb02f6a6e14,0xd78555e170a8e541,0x633c0c7da9b85c2e,0x170b4c7ca8a13c0b,0x14278162a2135de5,0x41633371a6a4cd05,0x98cd44d54514769b,0x14516d318a28ace2,0x2a22a2682fc936e3,0xe49aa324d3592692,0x6c24cd7d260b7342,0x64ea93e99a0af244,0x6488c9349118ac46,0x89a1311a8cd499a6,0xa4cd499a69a9349a,0xecd34c66334d3417,0xc9a4b341669a6dbc,0x9a13352693bd9b09,0xa933426684cdccf9,0x26ce3c9d4d24d359,0x26aac93493512554,0x9829c4609f275349,0x11922324d2447557,0x11aa6a4d26097352,0x6930479a13341669,0xa69a9349decd34d4,0x9a4d7669bca6cd34,0xdb4c669a6a4d266a,0x26a3249159049249,0x248e891592590012,0x440411b16b05b02b,0x8707345307b100,0x111251244000205,0x4002019048c18a02,0x8ac3ead68b680fe,0x8e78a68568f72592,0x6224aa592892c964,0xb2088093d9e8664a,0xa585d7250cc9445e,0xc104419b5b25b640,0xefc9cd9298ae6fec,0x9ee4924b22b04b04,0x93d31c8022249ee2,0xeb92501112591013,0x41046636c96d915a,0xac0dec9ce129b27b] := by decide +kernel
theorem a6 : Q 48 [0x6d417d,0x3daed71385a70aee,0x170a8e5546332527,0x946292f6a284f6a2,0xa8c962b270b85d55,0x62e1547952712492,0xc5c4a24aa28aa321,0xd03c5145a7d14515,0x46a3151151142629,0xa2920b149b452452,0x4262ea4c22a21345,0x9a29229228bafa49,0x2c544d14d36f648a,0x484c5499b09a8924,0x90d3649213242648,0x4c90598c92490992,0x13269f4984268b26,0x126109a2c984268b,0xdaebd3daed71385a,0x70aee17422a395d4,0x664a4f6a284f6a2e,0xa130b7ed45d427d3,0xcaea3311e169c2e1,0x75f4551e549c4937,0xb1712892a8a28ef8,0x62ea28a6ba18ba8a,0x2b388a88a8ea3314,0x262d53c524162936,0x8a48a492c50b392c,0x2be484c5d497d311,0x8a4a4c5252629228,0xaa325a2c46288c47,0x7b245118ac475572,0x4262349924d34924,0x924b25924b175249,0x24964b24262a8c92,0x5924b2426484c97d,0x3da82c2afb5dae9c,0x3e169c2bb85c2a39,0x5518cc46a30a7851,0xf6a2a8c9613f1546,0x4b09b8aa30984bf6,0xa23c2e170b855192,0xd1623c2311dec5c2,0x34446a8a2b2c8a28,0xaa3518a28aa3518a,0x88a89a12724d24d5,0x1926fac9d4d55926,0x926b24fa9308f9a4,0x88c22e49beb11a8c,0x4649a488c562394d,0x49da69a9349decd3,0x4d6526f3352669a9,0xb4d9a69a0b319a93,0x35264bbd9a133426,0x6b24b5d9a9349d55,0xcd34de4c66b26f26,0xd83c9349354649a6,0xb24df593a9a49b09,0x34a4c21e69223244,0x649beb2546692231,0x588d134d35269306,0xb9a69b0a4e566da6,0x9a9b4d9a9334269b,0x799a69a0b319a69b,0x698cd099a1336109,0xa2cdb52755736134,0x166841c934164be9,0x93a9b9b24d359268,0x3fd560f724266926,0xda4ba9307788d464,0xa8cd073922324460,0xdf2496692231588d,0x56692cd059a9309f,0x4cd059a93498acd4,0x99a6a4d260d734d3,0x6d37949d55cd499a,0x934d9a69b698cd49,0x9a9335269336d36d] := by decide +kernel
theorem a7 : Q 56 [0xc0bda9293da8a1,0x3da8a13da8a884d7,0x795d46781789cde1,0x4278509e175098a8,0xe575199385c2e174,0x228af2a4e249bd8b,0x8944954514764314,0x5d45a7d145159c45,0x475198a8e11bed49,0xd445e227da8ba84c,0x43e2ea1310b8a13d,0xae05ed49cded4509,0xed4509ed4509ed45,0xd4268b270b85c2e1,0x42cf9527124dec5c,0x4cd7c95451476431,0x45169f4514567115,0x1151107881f50ff8,0x7df50987bf461e70,0x9877eb61d709ea1b,0x75192f525a8c27a9,0x2c2bea319a4c1693,0x49d89c260b4982dd,0x260a70984e67ef30,0x984c27d3e984c261,0x379cec268b09a2c6,0x62b19d8f26339de4,0xc572bc98ad1633b1,0x8cc32e330bf8cd16,0x3308fd4c21e0ef45,0x8cfa73b45c8d16eb,0x3439e69a49b9b275,0x3438e49a1bf24d24,0xd4495436f6311a8f,0x35e23244649a2311,0x8ac46a9a69a6dec1,0xcf7b34d351057aec,0xd54df59b5e705e8c,0xdf59b7b05e8cd099,0xa0b35109aecd5671,0xf55734d4da6cd34d,0xb4c669a6f2633513,0x51da82fa7b5dae27,0xb4e15dc2e151caa,0x8c662a8c961afda8,0xa13ca31427b51546,0x4b15e5751988d479,0xaf170b85c2a8f2a4,0x924937b1712892a8,0xa2f0c8628a2d3e8a,0x28aaba18a88a88a1,0x31434e2920b14909,0xda19f17527914914,0x9258b892c32e2314,0x551d2c3245245a49,0x25a4c562e22308b8,0xa23f588c31e2311d,0xec914462b11d55c9,0x2486e92492c92592,0xc925924b25dec909,0x921324964bd18b8a,0x8c664924bbe92e92,0xe8a1316a9e2920b1,0x49b452427c861c5d,0x49149d45849617f1,0x18a48a2eaab24524,0x9693158b088c5118,0x8c1be23f588c2ee4,0x8a231588e71e4934,0xf0c925921325f4c9,0x24951d0c92592492,0xc96484c909924b09,0xbcc5854633275275] := by decide +kernel
theorem a8 : Q 64 [0x2527b5142,0x7b51427b51427b51,0x7509f4f2ba8cf6ba,0x9385a70aee170a8e,0x575199b85c2e170a,0xbca938926f62e25,0x12551451d90c5145,0xa7d145159c454454,0x4db3b924ea13369e,0xe49b4f724d27366a,0x24ab9bb19a49b9b2,0x5461a726a9e49a4d,0x53c5738754d34d36,0xf79bbd9a69a8dc7d,0x766aa6facd059beb,0x3694e0bd19a13341,0x66a2135d9aace3c4,0xde69a9b4d9a69b69,0x8cd34de4c66a26a3,0x84cfb51427b51427,0xb51427b515109aef,0x2ba8cf097f13a84c,0x509e14278509e151,0xcaea33270b85c2e1,0x4579527124dec5c4,0xa24aa28a3b218a28,0xb4fa28a2b388a88a,0x88a4b169369ee284,0xc5d6925262d24a4c,0x50992c82df62e213,0x9d9a292292131752,0x4524524562ca68a6,0xfac5059a6dec914d,0x64d94924869b2492,0x416632426490c273,0x3f2426484c262572,0x5909aec5c7519924,0x92efa4b24ba1c7a4,0x174a4c33f482e905,0xd20b15d32351d359,0xf25a8cd77b519ad4,0x6fb35d55c176ccbe,0xb60bb417a3e9a4eb,0x76cefd269312782d,0xf6139df4f260b058,0x2d775305bcc175b1,0x4962ba6d3dc50992,0x9315d175749498a1,0x3261b6b62c213959,0xa292292292131546,0x48a48ac544d14d34,0x1fe6facd1239229b,0x9a8924a6d36484c,0x909a6de6492482cc,0x64924da632426484,0xc984268b161d4664,0xc24ea1bf77976d75,0x2618776d76d15bae,0xb55ba6b5583deb3e,0x23f35aacd6c355d5,0x5ede6b747749d6f9,0xaddbcdafbd9dbcdb,0x5bd1a4d276d6c272,0xbe9e4edaddb5b149,0x629a284c9498a4a4,0xc5175099308a884d,0x1668a48a48a48a48,0x4c5d49158a89a29a,0x6dec9149098a0b36,0x135124921a6c9249,0x992132416632492,0x426484c9a7d26126,0x126109a2c984268b] := by decide +kernel
theorem a9 : Q 72 [0x1a68b,0x91a063e49a49a317,0x1451188c462334dc,0xd9a69a2a734d719a,0x69a282cd345059a6,0xfacd141648a69213,0x34d9c7a469bc9a6f,0x269a69a284c5aa78,0xa482c526d14909f2,0x30f17524524962cd,0x7c96307118a48a48,0xa48a492d262b1546,0x2314462316788fd6,0x2317f92288e71e23,0x9c7924d34924924b,0x25924924b2592132,0x4262a8d463324964,0x92f6a0be9ed76ba7,0xf85a70aee170a8e,0x55463311a4f28c52,0x5ed4509e518a13da,0x8aa3258ac478525e,0x149785c2a8f2aa31,0x988f08c477b1708d,0x111aa28acb228a2a,0x8d4628a2a8d462a2,0x2a268bdc9349649b,0x9b24d359268bbd56,0x2e724266926a4c91,0x6fa4c5ae2324dcd9,0x22324462cf11decd,0x24462b11b8cd3613,0x52669a93498acd49,0x9a6a4d262bf35266,0x9a6a4cd49a4eaae6,0x9a6a4d275b35266a,0x4cd499a9336c1e49,0xa49aa324d35926fa,0xc9d4d24d8499afa4,0xc58e69223244649b,0xeb11a8cd24462b11,0xa269a69a93498afc,0xd34d85272b352669,0xa9b4d9a69a0b319a,0x69b698cd099a1335,0x2693aab9b09a9334,0x56e49a0b25f4c9d4,0xdcd9269ac9355649,0xa49a892aa4c55e23,0x5192a33454e488c9,0x1192692231588d53,0x496682cd099a9349,0xdecd099a0b352693,0x5d9a9334d499a933,0x4d35266aa93aab9a,0x6f29b34d36d319a6,0x9a93499a89a8ed75,0x36cef84be292f6a2,0x92f6a292f02c5442,0x70bca82c666e170b,0x85c28af2a6e6f0a7,0xc509ed4509ed4509,0xea7514b8a884d779,0x5d4666e34dbd8b8d,0x44d54514769b1451,0x6d318a28ace22a22,0xa21cfd427a84f509,0xea1315ea33b3b8a3,0xc9619fd496187d49,0x60b14384e160b198,0x9fc4ee12705d83c2,0xf7b25833c17f0bc,0xcfd55c261399fbec,0x2613098aebce1309,0x84de73b09a2c268b] := by decide +kernel
theorem a10 : Q 80 [0x1,0x681681685ca48840,0x30548400ca9409,0x491082c802eb9ed3,0x4182cb6938982ca6,0xbaa382e67b69b20,0x22310b85c0546654,0x913032082a0c5a27,0x8b4b34b62ce5c59d,0xb8a0cf1667b64044,0x66d01270b85c0546,0x6545c4892082cdbc,0x5418b6ff34b62c4c,0x5298a0c7166668a4,0x8a48a484c5d49149,0x98ba88c52416293,0x68a492f91878ba92,0x282c9098a0b098dd,0xcd14d345ee6d83cd,0x15b9229ae33733e4,0xd349249213098ac9,0x2490984de6484c90,0x992132426292c574,0xda7b8a1325262ba4,0xa4c5749498a13261,0xb6b62ea131939a29,0x229229213154648a,0x48ac544d14d345de,0x6facd1b79229b09a,0x8924a6d36492482c,0xc64924da63242648,0x4c26367175d4664c,0x2484c63eef2ef2ea,0x4c61eedaeda2b75c,0x6ab7556ab173d67c,0x6be6b559ad86abaa,0xbf3cd6eb76f36d6f,0x476f36d6f4693498,0xd5c26327e9e4edad,0xdb5bc2bda93ab8dc,0x7b5175098ac5d426,0x2b17509aec509ed7,0x2f6a4e6f6a284f6,0xa284f6a2ea13193e,0x575198a13da9385c,0x2e166bf951713892,0x45be4cd7c9545c2e,0x3e8a28a28a88b28d,0x3c57a8d1c67fa84c,0x66fa31584c65f5b1,0x584c64f3571584f5,0x18ba8c97a92d464b,0x183a8c6613d5260b,0x49a4c5ae93163a4c,0x55e130584e76f309,0x84c261309a2c26eb] := by decide +kernel
theorem a11 : Q 88 [0x24b15,0x92c924b14127b159,0x2e32392aa4721192,0xcb64c62b4088080c,0x6040188ca0d9a5b3,0x4b35ce5d9aef9ae7,0x6eceae632588c904,0x48c127b310ec9518,0xe175c31866630c70,0x73142041118e0822,0x10a0d574b55d2d57,0x39755cede1b2faaf,0x5715915546715924,0xb06304915914122b,0x1598c95421d08c56,0x4404d041118da283,0x4472e896d939a8ca,0x689ee2b22b22b24b,0x230491591412441,0xd125315204240822,0x35cf4506896d19bb,0xd1fe27694d199c93,0x192492c924915926,0x324c64318a689249,0x4c10d0209b78418a,0x58a588981c788ca6,0x356928524044624a,0x41560b95a189dcb6,0xb5301b009a7afb7,0x7a97a962389e29e1,0xc3e3dcc6493d925f,0x647151ec12498c98,0xc5458248ec962a49,0x220a2fa20ba8ac84,0x62a23b36f7506932,0xdbb397746fe4b29b,0xbab96c96c96c92c0,0x63824924a668248a,0xe54884a132284101,0x736f69a0c165b49c,0xe5c16e30594c17ab] := by decide +kernel
theorem a12 : Q 96 [0x131,0x98c46492246093d9,0x8cf618c3b3186390,0xc714204904110961,0x41aae96aba5aae72,0xeab9dbc2e355eac9,0x14940446636124f2,0xc924924925182086,0xd73c468334b66cdd,0xcd899a533454e6cc,0xc9c2eba70e8088cd,0x8d170a69bcb171a6,0x9a49a8c02615e6de,0x234188e9623a588e,0x72e239db88c74e23,0xd59239f149058a4f,0x2c5279149318a48a,0x68a4f2c534537966,0x922924ca484c9242,0x6492c84c92492492,0x4971cdbda68349ce,0xdd274b49ce5d277b,0x49eac22022032172,0x92210000c1221003,0x2a502520b210d73e,0x141c25b49c4c1653,0x866ef0cce2b158ac,0x914122aa8ce2b159,0x258118240e632550,0x874231596c568109,0x2088a0d1a27a34b,0x46973a79cb9ae76e,0x8eae2b158ac8ac91,0x4126325508642315,0x8ac92c063024b62b,0x4082810445068d2d,0x171a34b25ce5cd73,0xb74757159158ac96,0x4608ac915922824,0x883a249604408481,0x4466de8a0d12da3,0x377a3fc4ed29a333] := by decide +kernel
theorem a13 : Q 104 [0x4,0x8a4a048a49a28209,0x2492512492492492,0x4926cdbc46833676,0xe6d2cd9cb9b7b375,0x66dbfc5142628b85,0x1342651452426292,0x28a4f2c5341a2830,0x5140a28a4c6c9698,0x8da64cedc9a59339,0x726f64d69c91df8a,0x482c52796293c8a4,0x98c5245365149e58,0xa68a6f2cd24d2499,0x4909924b21324924,0x92426492e39b7b4d,0x6939dba4e96939c,0xba4ef693b7f923b7,0x149058a4da293fb1,0x49318a48a68a6aa2,0x93fb34dfd9a48a49,0x2aaa484c92492610,0x992492492e39b7b4,0xd06939dba4e72e93,0x71a4ef693d59338f,0x149058a4da293c8b,0xa93fb14914d14d14,0xdfd9a4fecd245249,0x2426492492484c92,0x7d75cf69a0d278e7,0x49e27d262bf49cdd,0xd277b70006401004,0x44188005229a0d41,0x23062808a369068b,0x68e6875e2329a15a,0x3dab52b56b45dca6,0x752b248d5bf6b52b,0x2256a51213589da9,0xd8175cff9dac17db,0x49c4c16b305cddc1,0x733d89266175c6a0,0x22309170a49239f1,0x71249249288821a8,0x311d13cda59b4b36,0x72e6cedcd15b9bab] := by decide +kernel
theorem a14 : Q 112 [0x48a4e2038a3,0xff10dc6e34d361a2,0x5349e59269a484cd,0x379649249a0db9cf,0x5c47bb11ed3c463f,0x711d2c471311dec4,0x67b2452452451054,0x6c2492412c924924,0x92484c12c924926c,0xdbc46833676e6e17,0xcd719b39736f66ea,0xc9a53924d8fc5279,0x62939b149cd8a48a,0x68a68a6f2cd24d24,0x92796493fb27f64b,0x3fb2492492492737,0x5cf69a0f8af8e7cd,0xcdde8ff89fcddef3,0x77b7145098a2e144,0x24584fa28a4f2c52,0x45c2a360a281498d,0x92d311f6bc99db93,0x4b2672e4dec93d92,0x28fbd1207ce2c34d,0x347269a0d8692684,0xcd86aa49bfb24534,0xd34de592492e39b7,0x88d06239db88e962,0x38988c7be23bd88f,0x5648b387538719b2,0x4983d714d34d1e3a,0x34d34dfd9a49bfb2,0x4d349270af36f11a,0xc473b711d2c4739,0x7118b3c463cf11ea,0xe7df4a726bdf63f2,0x6bdfcb9f7ce1f364,0xce1f364ce1e7de69,0xa6f2cd34d34d34d3,0x79669bfb34d67f66,0x9a69a69a6e6e36d3,0x41ace68f9ba5b2ce,0x79bbde6cf6292131,0x45d3ef10914d2426,0x29229229a69a69a3,0xc7069a0d71cdbc46,0xd311ec7c473b711d,0x2c471311dec477b7] := by decide +kernel
theorem a15 : Q 120 [0x4d29c526,0xc7e2939b149cd8a4,0x8bcb1ff8a4f2c51f,0x78b387e5cfbc9149,0x249e5924fec927f6,0x4924924924e6e6de,0xd341f15f1cf9b9bb,0xd1ff13f9bbde6ef6,0xe48a48a48a096452,0x452491492492459f,0x7c14502a24b8c971,0xb4d064cedc971933,0x9726f64eacd06824,0xdcd9228341a49248,0xb387849325249249,0xfd92892492492485,0xe6cdbda6833676e6,0xd2cd9cb9ae336f66,0xeac019b081a3e70b,0x361041537918ae42,0xb41beb3573684103,0x4c60d3484e934d06,0x6b9db9ae966b9cbb,0x8ebbe6bbd9af566c,0x36126e6c9360b0d2,0x499c392682494492,0x4fec924924920f9b,0x36f69a0cd9db9b4b,0x3672e68bbcd719ba,0xb9266e483370d1eb,0xc124c418e431c1cf,0x30df59a208218cd3,0x482ed341aae76eab,0xa5aae72eab173b8d,0xc6abd59a69249a68,0xa493387245049249,0x289249249249366d,0xed3419b3b736966c,0xe5cdbd9bab35c648,0xa48a292131491491,0x4924527964922922,0xcfbf4145028a2924,0xf25c6d341933b72,0x6964ce5c9bd93e67] := by decide +kernel
theorem a16 : Q 128 [0x270bae9c3,0xa9c38cd92a5a3634,0xd345c68a0bc69a6f,0xed1b4834d34d4b0a,0xf3d711a0c46b311d,0x2c467311acc46447,0x119ec99c78a482c5,0x26d149fd8a498c56,0x4914d14d149fd8a6,0xfecd245249242649,0x21327d24924264d2,0x4924934faeb9ed34,0x1a4f1ce93c4fa4f4,0xce9306ba4ef6e28a,0x68a49b4a724d14d1,0x4d2499f7922924f2,0xc52452452451487f,0x924126dc9da6833,0x5c66cedcda59b397,0x36f66eac9149a538,0xa48a4d29c5245348,0xe29b4a724d1f38a,0x68f5c534921b924c,0xa48efc92476e492c,0xce3c924924924969,0xa0dc744fa0bceddc,0x74b9d3ce5c5ef7bb,0x7feac91452426292,0x28a4f2c5245145c2,0x8849305140a4b4c9,0x9b79ad32676e4d2c,0x989937b24f66e171,0x26d8fc9371b8d249,0x149af7c249279649,0x249249249209367a,0xed3419b3b735c66d,0x2cd9cb9b7b37562e,0x3480f85b1fe170b6,0x3fc2e174a282f1b6,0x3f34de71a63c69a2,0x82f0ae82c5145145,0x14569a0c973b771d,0x97c974b25ce5c977,0xb25eacd34524d349,0x245245af7c249241,0x249249249249249b,0x36f69a0cd9db9b4b,0x35c66ce5cdbd9bab] := by decide +kernel
theorem a17 : Q 136 [0x9c26d0cd2e257b1,0x2b10a482e4f6132c,0x160b88b0571b11a0,0xc465b11919c462b1,0x194c46117119ef6b,0x89c2d385770bee17,0x1385c2e141785c49,0x213249251245c28b,0x88a28a28a2b8e6de,0x4b41a4cb64b2992e,0x72e4bbd92f57b124,0x8a48c2eb8d46822f,0x8aa5a0917122eb89,0x2499c7a26d04c249,0x48d4188eaee6d05c,0xda59b133682e6841,0xcd999a0dc0937364,0x9a0d00d2492459c3,0xc249249fd9289249,0x84a25d24946cf5da,0x6833676e6d2cd9cb,0x9ae3341fe6eac019,0xb001a45f0b361000,0xc6b903906facd5cd,0xa1034c61540d3183,0x19a6a06369a0cd73,0xb735d2cd739771d9,0x7cd60f735eae6331,0x96c92115e6b6093d,0x98831bb3b98c31c8,0x6331e05a1218e082,0x18f6b7e68355acd5,0x74b559cd56b351dc,0xd567b24525123362,0xa968c68a68249249,0x27f64a26904c2494,0x8dae788ebae6f6cd,0x9bb9b133682e6839,0xcd99922ce1d1208b,0xe2a845718d341bca,0x345059a49bfb251b,0xfb0692684cd37968,0x9749252c2bcf5c47,0xbb11ed3c474b11c4,0xc4644f11837c467b] := by decide +kernel
theorem a18 : Q 144 [0xa131693e2920b1,0x49b452671fc929c5,0x5922924b166be4b,0x24f88c5245245245,0x2496931588c51188,0xf36239c788ebee48,0xa239c788ebee4924,0x92492c96e3249249,0x64bb9924b2496492,0xc925d7dc92e0bafb,0xcd7e94e48f05ce3c,0x90e0b9c7cd7c96bb,0x9af8cc8ff93afba8,0xc96a325a8c96a325,0x8ae7bf4a751ce3c8,0x8f7b9c7d7de71ebb,0xafbd8c964b2592c9,0x6e3af392c964bb9d,0xec968b25a2e18e63,0x3d98cf6621d98c93,0xd93d8b1824922024,0x820884aeb4ddd8fc,0x25b7626e94e115bb,0x33dae9c3e169c2bb,0x85f70b8dc2e170b8,0xdc69a3c734d170a2,0xb2c8a28a28a2fae6,0xde4b41b8cb64b899,0x2ca64b9ef92e670c,0x7319ecc67b3158c3,0x3b98c93d922c60c4,0x8724880920c60c62,0x12bad375a70d25dd,0x39bb3c78456ed69f,0x6b89c2d385770bee,0x171b85c2e172a2e2,0x7124fa492a8b8517,0x1c45145161d46628,0xa28a9b09c6c97bb1,0x596c27130991dc26,0x16f09ccf6b89c2d3,0x85770a8fb3bca8b8,0xdc2e170a0bca8b89,0xc493cb251255170a,0x28a28a28a88b284e,0x364b41ce3cb61339,0x84ca61323784cf64,0x938998dc0466124a,0x2491db884db21248,0xba825182e228a21a,0x8311d13cd2d9b397,0x35c6694cd0939bab] := by decide +kernel
theorem a19 : Q 152 [0x124924f662249,0x20f5c431134d127b,0xe8820767a49213e5,0x6e32df313e4a7c8,0xc3d26e3e6664e175,0xc4a02233624d82e1,0x49242648bac25517,0x124924928c904366,0xde23419b4b36966c,0xe5cd9db9a2ff3756,0x284c5aa78a482c52,0x6d1499c7f24b7141,0x648a484c5d4964af,0x118a48a48a492c55,0x192e7be48a492d26,0x231446231e788e71,0xe231d392288dc623,0x9c7934d2492492c9,0x6e324924964bb992,0x4b2496492c968b24,0x26484c9c2e170ba8,0xaf85a70aee151f57,0x79517611c9c4934a,0x7251255170a28a28,0xa28a88b284d0799f,0xa27e67cb6133984c,0xa61324b84cf69644,0xd2b2cb2af78b966f,0x32a5cb2c897512cf,0xabb5e924e21f6cce,0xf41683b3b96c1673,0xb3bd11c165305923,0xc167b00040974200,0x219bac7d27d42114,0x1025d08204c3eaec,0x7a4929d1eda83b07,0x96ed39da53b07cdf,0xed243da7b9249049,0x24cd8862358fa4f8,0x920820767a4934a7,0xe50760f2df273e4a,0x7c929ec1e2be4f68,0xe3ee3ee2ee2ce30d,0xb0a30a3efaefaefb,0xb35369a0d865b65,0x9cfa653618ad867b] := by decide +kernel
theorem a20 : Q 160 [0x5,0x98a4ef149058a4d,0xa2924e7e49be2b24,0x8a484c5d4964d711,0x8a48aa321d03c914,0x9258ac92df648a43,0x24266311919c5118,0x8c7be231d788c71e,0x48a237188eaae4bb,0x492492c92592c924,0x92592ee6492c9a49,0x74925d28b24964bd,0x1921324260000274,0x4a8008117cd35421,0x14018d527d0ea081,0x30fabb1e92484d3a,0x3db506e32ddb13b4,0xa69371da187b6672,0x4931545f67a24921,0x15e4339170920767,0xa2082fb0aee7a1d9,0xe8a2ebceec565be4,0xe7c94f926384c57c,0x9ec9c2eb89404e66,0xc48a6c170a492132,0x45d612e8b8924944,0xd324021b3d711eec,0xda59b4b3626694cd,0xbb9a7bdaea2be16,0x9c2bb8547d5de545,0xc6e170b85c6e34de,0x59a89aa8b8514514,0x51454459671f1b25,0xa0e71e5b259cc965,0x325933c967b14262,0xd53c5241629368a4,0xebc931c584914909,0x8ba92c97e2314914,0x9175e1924b16125b,0xc914925d0c46288,0xc4644f11fac46387,0x24511b8c4738f269,0x55924924b25b8c90,0x9924b2492592c9d4,0x9d4925ea8b24264b,0x9d921324270c7319,0xecc43b3192498aab,0x1824922024820884,0xaeacdd41f25b7626,0xecede115bb330000,0x9f43a800066eb1f,0x49f5084500104098,0x7d5d8f492694e9d1,0xeda83b0796ed39da,0x53b078aed25bda7b] := by decide +kernel
theorem a21 : Q 168 [0xdae2,0x70b4e15dc2a3ecef,0x2a2e370b85c282f2,0xa2e27124f2c94495,0x45c28a28a28a2a22,0xca138d92d0738f2d,0x84ce6132984c9fe1,0x33de404466d10990,0x92082f49c5418bc2,0x72735e2ce5c5d9b8,0xb9af1756685091f7,0xc276109a2bc9b7a0,0xcb6e38993bca61a7,0x99a4965a94ae591a,0x6e43e7cca9724a98,0xf227d4e92cfabb5e,0x92484f6ccef41683,0x7196c171349b8c16,0x5305867c17331001,0x644c5440044418,0x800402a091831404,0x83b536f48345b473,0x44e724a68568f724,0xc6575c8bd9e89ec9,0x1996c8809209e876,0x7abd85773d0ecf44,0x409efca0c565be4e,0x7c937f9298ac57c9,0xec9c2eb89404b66c,0x49a6c24505e14924,0x2648bac24c62e249,0xf4924134c90910d9,0xb788d066d2cda59b,0x1334a66863cdd5ed,0x71385a70aee17dc2,0xe270b85d68a0bc2e,0x2490993ee249170a,0x2fb88a28a282c515,0xc736f25a0d265b25,0x94c971325dec9733] := by decide +kernel
theorem a22 : Q 176 [0x3626,0x6372022309249a53,0x884aa493a9249d48,0x251995174821a831,0x1d13cd2d9ae33626,0x694cd0e79b334928,0x166c452e4a1345c1,0x3233314b9492088c,0x344c83c5bce3d131,0x1d77f14f071f4cc0,0x2019b3440880194,0x3268a1430628492,0x288c1120d16d38d4,0x4d14c4765f41bf53,0x3904924cd8911364,0x98c9310219313451,0x2410d08305b0e311,0x3053031f11b8c4cc,0x9149420b8d90927f,0x6092494e8259591b,0x36f11a0cd899a5b3,0x5c6694cdaf39b332,0x4525082a34927972,0x249253a0965646c,0xdbc468334a6696cd,0x719b1336f66cce7b,0x319ecc5630cee621,0xd98cc5192458c124,0x91012410442575a6,0xedae1adbba7374a7,0x8add3ded71385a7,0xaee17dc2e370b85,0xc2e545c492493e92,0x4aa2e145f7d145c4,0x1633145145145945,0x71b25a0c565b2594,0x1c96532586bc967b] := by decide +kernel
theorem a23 : Q 184 [0x238f,0xb8fb8c2bbc5dc4c7,0x898cc70a3c98fdf5,0xdf5df6166a6d341b,0xcb75b39d6ca6c31,0x5d6cf66e375c49a6,0x9a0d461bb1345782,0xe1492426054612a8,0xb8924904a32410d9,0xb7b4d066b8cd719b,0x3973676e68dbcdd5,0xe05e27378509e142,0x78509e16509d4f00,0xc9c2e170b85b33e0,0x19389c49241f2652,0x40628a28ec8628a2,0xca286c2736f69a0d,0xc65b09c4c2733099,0x4c26367161b49f06,0x93093618d1308863,0x29a69a8d841a680,0x8d34d69a0c46e311,0xb8c4739711cedc46,0x35f11b8c47ab3452,0x452452452694e2ca,0x484c534534534d20,0xb9ac9b29beb34924,0x93198c924964909b,0x4d06e32da4e26939,0x9a4ca6931aba4dc7,0xc7319ecc67b310e,0xcc62327b27b16308,0x92488092082212ba,0xd375a7096dd39ba5,0x38456e9ee5949ef2,0xe32eb2b35397131e,0x32b36b3539713184,0xcc6cead341becb6c,0xb39becf7d329bec5,0x6292c5369ee29293,0x149498a4c293618a,0x89213498a2ea1334,0x52452452671e2a24,0x8ba921317534534d,0x2079b09a89229213,0x3671e4bbc92484c9,0x992132492426484,0xc984909b2eb24270,0xa2c909c2bb242613] := by decide +kernel
theorem a24 : Q 192 [0x4895965955,0x3256596c23a8193,0xcb5b55b5595d646a,0x64a24921b92a930,0x3c1b2182e66d3418,0x2dc6e32d82e260b2,0x982c50fb5c4e169c,0x2bb8547d9de545c6,0xe170b8505e545c4e,0x249e592892a8b851,0x4514514544594273,0x6f25a0e71e5b099c,0xc265309943c267bd,0xb6d70a28a05460bb,0x4270b85c05466545,0xc4892082dc9c5418,0xae334b62c4c5298a,0x2671667b0b85c054,0x66545da0a28a0546,0xa89124105b938a8,0x315c66e2fc59cb8b,0x3b7144be2eaf02f1,0x363fc284f0a13c28,0x4f0aa84ec7a064e1,0x70b85c2e11f40c9c,0x4e24921792a93031,0x45145155160628ec,0x86139b7b4d06e32d,0x84e66138984ca613,0x12b9a29229229213,0x149149c438a03345,0x345373629a6909cd,0x94d0192492493292,0x4324869b2426490c,0x99427632486d341b,0x8cb69399a4e26937,0x1a4ca6931279b8dd,0x71269a68a0d461bb,0x1345782e14924260,0x54612a8b8924904a,0x32410d9ebb4d066b,0x8cd719b3973676e6,0x891cdd58a0d3693e,0x9049a3944c2018d,0xa69a69a6a361121,0xb11a8e35669a0c46,0xe311b8c4739711ce,0xdc46e31188fc47ab] := by decide +kernel
theorem a25 : Q 200 [0x320321900221,0x14bc20910ab2330c,0x86400006036d8a10,0x1a6650e865145c3,0x291a576156466021,0x1a665488a18a1001,0xa465405be78b6a45,0x2292932176433314,0xa0440a904462136e,0xf52f16f1cc5a23e9,0xa3e293e99a852854,0x296293accacb2295,0x8466a150a42ac806,0x1bcb438e28fa876a,0xa1c8eabb4ac233cb,0x255e871c8a318ab2,0x16dfe2e3b6465c8e,0x476c808ccca45921,0x580e43231639082,0xc6c5dd8a5b24e62d,0x31c5298a51f14f60,0xc8020088800c20,0x100a82460c500445,0x1b55c75497513451,0x72678eaa8ea67b6b,0xb6145140a8c17617,0xb80a8cca8bb6828,0x92082dc9c5718a83,0x27a6e2ce5c59db8a,0x29f1756a14a942f2,0xd6d56d5657591a81,0xa42acb2caa818ab2,0xcb6b5d40c5428a43,0xf15516078363bd6e,0x4faccda6837196f5,0x89ea53d452fb0b85,0xc05466545db4c28a,0x2815182a24490415,0xc62a0c5719bd3716,0x72e2cedc51478bab] := by decide +kernel
theorem a26 : Q 208 [0x2b52b56,0x5ac0b4ce54a4557,0x5bf6b52b2256a513,0xfb5a9596d4ec0bae,0x7fced60bedd1fe26,0xb5982e6ee0b9992,0x2ec816812557352b,0x4d351a6a36934d35,0x1a6fed1ba9591b37,0x7ae788ed623ed88e,0x26232a788d6623aa,0x388e66a94a15bd6b,0x3299dfb59246ad6a,0x472356b51bfb377e,0xd65add4ed4edeb8d,0xa8f14ea39a3b2ce6,0xa32a3a8ea8ea33da,0xa5285605acca6752,0xb248d5ad5912b528,0x9fdad49396d4ec0b,0xae7a8ed60bedd1fe,0x260b5982e6ee0b99,0x80c8020f40808020,0xf501a108050c1e81,0x7a8241aa4ba39a2,0x9fa9e3e9bfa3da15,0xaa524a158a7eb2d4,0xa674291a5169241b,0xde2c95906f5299a,0x5f7a9c52c234ccba,0x14ab25641bd4a769,0x7de871d4ad4924b2,0x7d6482f43a1d0d28,0xbd4d2537daed8509,0xe169c2e175d08b0e,0x47545ec4e1706c76,0x2e175d0eac3175f4,0x5c2e35e871161dc9,0x385c2ea492c97192,0xe8ba8a2ea2ebab0c,0x5871161161161d51,0x62dbacae49259249,0x1993111092032091,0x230415c714b05b16,0x4f052f053537f133] := by decide +kernel
theorem a27 : Q 216 [0x1d104b,0x904b001425440a,0x80e80e83490b9610,0x125804b1046a8da4,0x1a2afa59aa588ce6,0x9668f60074002010,0x40a809d08081044a,0xae7a41aa3faeda9b,0xb9b135417533003a,0x1045440005cb08,0x1046a8dadda65a,0x9a3aa588fb4eaf68,0xf7159155467158ac,0x92c063824562b159,0x22824c64aa10e846,0x2b298a9021204111,0x9b7a28346968d2d2,0x7397b676e8eac720,0x7203a172118c2000,0x741a172c2048553a,0x9a4266908121308,0x256cdbda683b676f,0x6d2d27397b696f6e,0xac5172429068a032,0x2834d028a85840a2,0x815321026364a0c4,0x7347270be49cc9db,0xb922b24f6912b52b,0x52b250ac0b5994ce,0xb564e92b52899c7a,0xd6acb6a7605dad47,0x57705f6e8ff1305a,0xcc1754705ccd2c85,0x5adeb5816b2c85b,0x56b56b56b564298d,0x72282f0baddaddbe,0x76b51f6d471325e7,0x3d46b351d51d4733] := by decide +kernel
theorem a28 : Q 224 [0x124ad494,0x48d492882a692b52,0x96fdac8d4b4f5f6e,0xf711f15fc4673d73,0xcb3da1f245d902c5,0x2bbc352b4d34d46c,0x351b49a6a54d3752,0x49a6fed62453737f,0xc9f11dac475bf119,0xcc4656f11e6fc46b,0x311d41d5a95ab02c,0x5d4ac0b59246adfb,0x5912b5289fdac4e8,0x69596c0bae7fced6,0xbedd1fe260b9bb8,0x2d660b99a54a4928,0x91296a5648d596fd,0xc46a5a37be7be7ab,0x7e2339e15e59ed0f,0xedb61eb5a02d6ca2,0xc6a349dbf6b6a56d,0xb0b3d716d62d6fc4,0x763716e62acc52b3,0x8b507538f4b36b7a,0xc9dfb5bd6b248d5b,0xf6bf791ab7ed1bfb,0x371ba1fdacb6f5c6,0xfe78a759cd1d9673,0xf58afd77bf59ed2a,0x52494112a894b529,0x6a52490310a925a3,0x7be7be7ab7e4d8df,0xaf2cf6a9d5a95ab,0x5a2ea5631ac92a8d,0x5a95bf6b2252a484,0xd6269d0d2b2d8173,0xd7f9dac175bf49d8,0xdc177305acc177cf] := by decide +kernel
theorem a29 : Q 232 [0x249,0x2c924924925924f6,0x4925925c84910404,0x11b1bb058705b073,0x2bc5307b4a94925,0x22f51296a5651251,0xa968def9eb5eadf,0x9273c2bcb3c7b492,0x4848920b9412d0ac,0x8d4990868dedde9a,0x3edab88ce7857af7,0x8f6912b5ab4e3d64,0xad58162eb5605ac9,0xd252bad448edd627,0x436acb6f9dad4757,0x751d6fe74f63751d,0xcd46b351d41d256a,0x156b56cdac854aeb,0x56b76b5631ac8505,0xac2ea6d596df3b5a,0x8eb7ea3ceb92ec6e,0xa3b9a8d66a3a83a5,0x90a0b5816b7ad659,0x2a2da95d6ad6ac85,0x58a298d0badd6da,0xb2dbe76b51d6fd47,0x63725d77d477351a,0xcd4750756a56ac0b,0x1702d654a45775a9,0x5bf6b2256a513fb5,0x89d4ac9dd8173d7f,0x9dac17dba3fc4c17,0x37705acc17339248,0xb83d70505c12494,0x18e0e60a63820e79,0x8282f08218c517e7,0x6b55d6fd5763755d,0xcd56b325dcd57507] := by decide +kernel
theorem a30 : Q 240 [0x942a1d0484e841d0,0xab2330a8e42b4294,0x21e9388955a1334a,0x48efc2252b5066b,0xabbdab3b6973a739,0xdab3b6f9e390390a,0xab42b420e801d05a,0x70b9610242a42a42,0x4f2c2252b67aff3,0xb5dbdbb66ef47f89,0xdab3b718e310a8b4,0x21ad08b2e105e857,0x738c8c62ad181697,0x36a0b908738c632e,0x52f9a0cd6b335d2c,0xd67351d77cd6b335,0xdf3e4b22b28ce2b2,0x4c60960923331883,0x224b159ecc64aa10,0xe8464b158809a582,0x4cc6d9ddb25af35,0xd25d9399ae78ecd3,0x1c3a03203a15a14a,0x10015342e420e938,0x8549299a4204f2c2,0x252b6b9e6baebdbd,0xbb66ef47f89dab3b,0x718e4c17185a7485,0xa243718681c9a69b,0x3186cc41ae9a8da4,0xa69a69a6f2c202b,0x8d88d06235988e96,0x233988cb3e235988,0xe98e1d0190396116,0x5c2942002a390684,0x393710bf61336840,0xde59a8d48571b35e,0xecd734735d2d9673,0x35decd74c798c927,0xb24bec8e2a3d824c,0x64c64c62a2e30491,0xd92c549244145744,0xc45d4564231502bb,0x36f750693adbbb39,0x774b1e4b9dbbb6ff] := by decide +kernel
theorem a31 : Q 248 [0x24,0x9ec9ec9ec574124e,0x6492c97213231893,0x1f6473d1ea1087a9,0x4e8467a272835196,0xf99cbf35dfe4bbe0,0xb29f3ab927b27b15,0x9ec50491992c9644,0x440c622a43a119e,0x8f40843139419acb,0x7cce5f92fff2e3b4,0xa7ceac4004019131,0x9100008001008311,0x5048c0aa0229eba4,0x1a2da9cba2eb9253,0x4e35ab927b27b251,0x17b0493186386311,0x104957b3d103b25,0x5ec33b9e8767a221,0xca0d565be672fc97,0x3f929b8ecbfceae4,0x9245649249249152,0x4492592591527090,0x90209b784182d871,0x89cb82df9a531ab9,0x8c927b27b07b0492,0x4565198b04964764,0x34d124c71198a2ba,0x20a288a88ec6dd41,0x8acb6e981dd2db92,0xca6e9ec3a001c80e,0xf25ff0cae4209d18,0xba5f7003a03a1924,0x209d18800b093093,0x34d4124c24c92794,0x13b4e8c925924b54,0x87502496492d3a9d,0x64bdec979d974bbe,0xc975cb9ecd2cd28b,0x64665c7c996fd974,0xb6ec92d9a59a456c,0x8cd2693d1a4d274b,0x2935da4eaae4b25c,0xefe9769d1cd5e974,0x96f325d4e945d28b] := by decide +kernel
theorem a32 : Q 256 [0x48a4a42d121a6,0x8341248c49251348,0x24924124f2c206cf,0x5c46833788e6dccd,0x9cb9a61f3682e6cc,0xc982e30cce8486e3,0xd0b935406ba68c6,0x1a0d34d34974d068,0xb9cf5c468311acc4,0x74b11997c4661711,0xacc467b260b8c9c3,0xa42d12434d90d18c,0x351b4834d34d3796,0x10c2bcf5c468311a,0xcc474b119cc46657,0x11acc467b245327a,0x40c8e2434d341bc8,0x34d189a11bfb049a,0x69a69bcb085ce7ae,0x23dd88f69e23b6b8,0x8e72e2330788ef62,0x33dab52b56b45d4a,0xc6359246ad4adfb5,0x91295d4a2426b13a,0x1a565b02e7aff3b5,0x82eb7e93b1b82ee6,0xb5982ea0e698fc9,0x3592598dc964d317,0x9269ac9355649a49,0xb692ea4cc4e23649,0x64d30f922330b922,0x330792692231588d,0x566ba6a6d273bf35,0x274963cd64d49a4d,0xe66a4cd4d9a93499,0xa69b69bca4eaae6a,0x4cd4d9a69b698cd3,0x4d499b6a4de66da6,0xa4e498c98c545824,0x93d925f647151ec1,0x37273258a924882,0x8a63105d45642315,0x11d41bb44f7196dd,0x9cbba5ef0994ddd5,0xc92492c124924924,0x549924b24b22a309,0x90209b784182d87,0x189cb82f39a531ab] := by decide +kernel
theorem a33 : Q 264 [0x24c6406,0x40c1804901903064,0x33f800c018324041,0x92020883033b8158,0xf98f98598a58a730,0xb3260b8c2521c892,0x1a0d06933184cc44,0x94918c2513481492,0x4124f2c206c6c468,0x335666d2cd399a66,0xf356669ec3a03203,0xa15a14a100151c83,0x42e4204e213a206a,0x9099a4204f2c9412,0xb6366bdddb347b69,0x6cb39db7bb666205,0x60024815800e4292,0xc8680ac468400340,0x2146d571d2cd52d5,0x93c4781f4b355a79,0x924904c17186a42,0xd10904ca48c61211,0x368249241248e7c2,0x6a0c475773682e6,0xdb5cd9cb9a63f368,0x2e6eae632498c98c,0x54582493d92c97d9,0x1c547b8493992c54,0x914414531882ea2b,0x2118a88ea0ddb2fa,0x4cb6ece5dd31b84c,0xa6eeacd361a8db41,0xa4926679c3832782,0x4924226904920927,0x9610367aff3b59b5,0xbf36e66d8dcd3179,0xb41736a0e310a8b4,0x1ad08c8e101e855,0x728c8c4aad181697,0x36a0b9086318cb94,0xbe68335accd74b35,0x9cd477335accd67b] := by decide +kernel
theorem a34 : Q 272 [0x740640e5846ef,0xa50800aaa6e2103,0x42e42fd9a99b4206,0xf2cd41215c6cd7bb,0x35cd1cd62b659ccd,0x77b359ec914dce90,0x36f886c36620de4d,0x34d06f269a8dfd81,0x4d34d069bcb080ae,0x3623b588e68e23a5,0x88ce62336b88ef62,0x33daa52856f5acca,0x777ed6491ab2356b,0x51bfb377ecdcb6b7,0x6f5c6d478a751cd1,0xd9673519a3d462b5,0x19ec91670ea70e33,0x64a86cf18d34d34d,0xfd9a8dfd834d35f9,0xa6a58578d88f7623,0x9a388e96233988cd,0xe2336388cf648b6,0x6f09102634034034,0xd06f20d14d40d34d,0x7e2b8d88f76239a3,0x88edae236588f68e,0x23bd88cf6ad4a94b,0x36b1add6357b26a7,0x5ce58d68d3e6b34b,0xa50a35a11acb1ad4,0x70b11ac6b58d6a37,0x1ef5ac6b519a3d2a,0xf2c6b4ab35d39c46,0x68711def211b8c46,0x2bc6bc6bc6bc6b01,0xd0044a033f8003a0,0x9013a00001094140,0x59275f359b75db53,0x772626966b54f063,0x2a072101b9015a2,0x400000c822b00562,0xc101005f35f34b35,0x4b473d4474b355a7] := by decide +kernel
theorem a35 : Q 280 [0x201221000049,0x401048cfbd0ad0ad,0x6ed4d1d0ad967357,0xb47b4104b3680c32,0x8904165bf6169c3a,0x8038beb0fedde9a,0x3ea5b2ce7857af78,0xf602a0dde10c6df0,0x8218c8e1165c2f58,0xdeb4a9f584166c21,0x8d9e32387a5f3dda,0xce68e2ba5b2ce62b,0xa239adef74c73d80,0x1c80b961000012,0x4844a65a8dadda,0x9a3ab6b9acb57b47,0xb5144b36b4132096,0x596fd89c3a35248e,0xfa37b77a68fa96c,0xb39e357e15e3dc92,0xc96482482593d702,0x2ccdeb420cdcc6cf,0x82092ec6ff6776cc,0xd1d9a5b2ce6c9a9c,0x562b64f6925b0412,0x90cb21387412d1b,0xdbbd347d4b659cf5,0xef1ef0ac0000e420,0x800072d20a081053,0xef811bdd0ad6ed4d,0x1d52d967357b580f] := by decide +kernel
theorem a36 : Q 288 [0x92c964b2492,0xc127b2512b2eb92c,0x5c08b381684045f,0x9ad82092ed6b2836,0x566cd2e74e736566,0xa3b9b27b56a50d32,0xb50acdac74758e7e,0xc9cdd7396b53a6b3,0x97a35a851ad08d63,0x5a5586f2d6e22325,0xa35e35eac350e35a,0x8dc78aceb1ad4654,0x7cb5ab935d55c464,0x4f4abc846e311a4f,0x1af1af1acd7add68,0x14a7082084020,0x540e58410501c9c2,0xa7dea36b76856a6,0x8ea96cb39abda3d8,0xa87412100c85452,0x9c236f852840e3e4,0x84e8538f099a4204,0xd29c9412b7762bab,0xbdb347b696cb39db,0x7bb4f6000058fc20,0x82100000e5841041,0x55ef53d75bb5347,0x42b54b659cd5ed1e,0xc0543203205080a1,0x32058fc232385284,0x166c2661080b63f1,0x504a9ddd334715cd,0xfe9a5b2ce74dee93,0xd800242000040208,0x208215ef51b5bb53,0x4754b42b659cd5ed,0x1ec529c0b1f859b0,0xb3610e5803960dce,0x1032785cb0bf617e,0xc21387e5d9bd04b3,0x71bf9e29d67347cd,0x8ad9673cddef367b] := by decide +kernel
theorem a37 : Q 296 [0xd04ba1,0xdf90ce90be6811a,0x15c4684f0237408c,0x46233a788c462311,0x9ac461d0230e88c4,0x684711a7408c4773,0x118c4462311a0fc4,0x6488c462311d55c4,0x6231188cd62311a0,0xdc46231188c46231,0x588c4682f4139a81,0xf6502ef3359407a0,0x1cffe7f73f79a7e7,0x3ef9a7d73e788ed3,0xe3ba7bf3db88d93d,0x79e9c46c88cf3e23,0x1188f87c39ef88cd,0xae231188f03e2349,0xd0c4665f74c0e236,0x44659fa5f6236447,0x733cbdcc47cb3631,0x195bc4623dbb953c,0x462311da23e4f1f5,0x57118f7c462311e0,0xfc466ba188c4623b,0x988ed3c3d6c47688,0xed01d004480003a0,0x27420003bb8090aa,0x7aea8feabaebb6a6,0xee4d8dd2cd4ce4b2,0x2b28ce2b24c60960,0x9258ac925c467101,0x22b1d98c95421d08,0xc564404d845199eb,0xb3bb64efe6b2db33,0x973594d93d874055,0x9198541ddc23b785,0x28404bc8cc2a390b,0x908726e269d9d728,0x8cc2a8ebe6a66d40,0xd3ab9a825739eb9a,0xce66b599ae9674f9,0xef9ad666b3da4909,0x921694b52b0ab7ad,0x6058410d08ae34b4,0x2492dbbcb3d4bc73,0x16bbf9678e8f8f68,0x2412cdac30194484,0x596fd85909c3a49d,0x4969ebedde9a3ea5,0xb2ce78578e7f8f60,0x4a11006942a80091,0x3d637ad24610862,0x2b859b086944bb21,0x2c3bb8668f0d2d96,0x7315cdfe139bc27b] := by decide +kernel
theorem a38 : Q 304 [0x18200202,0x6138742368359d2c,0xe67d7599ec5721a8,0x445fa82482293ef8,0x8b715d71d674bb27,0x9f3d6780f84e3054,0x57a10d98c80d64d1,0x8c340e41ae9a0d34,0x1a69a0d1739eb88d,0x662345388e962339,0x88cf5e235988cf73,0x1924f64f60f60924,0x8aaa33925c5d62e1,0x1592464d3441608a,0x8a2ba208ec6dd44f,0x8acb6e9cdd3d392c,0xa6e9ec91512e90b4,0x43601c9a2e269a68,0x35d34d351b4814d3,0x41a6f2c21377ae78,0x8d0623ed88e6ee23,0x8988cf3e235988e6,0x64c171888f485a24,0x371869a69d9cd34d,0x98c34630d46d20d3,0x4d34d43b840571b1,0x1a0c46b311d2c467,0x311a11c47787119e,0xc917640b2510f0d4,0x8ebe69a69a8da4d3,0x4d34dfdac68a6cdd,0xeb9e23b588fb6238,0x988d07e239bb88d6,0x62399922a1fd4e1c,0x66c9869a69a75734,0xd34d350ee69a69bf,0xb34534d34d15c6c4,0x68311cd1c474b119,0xcc4683711dec467b] := by decide +kernel
theorem a39 : Q 312 [0x24434504822d3ef1,0x58ad06b3159ccffe,0xb33dc890fc201248,0xa15df22520f3879b,0x7a0d674b398acfee,0xb33dc5ec4022021a,0x7b045629e85ca12c,0xc8ff5816164b0b44,0x47ba59b08641e59e,0xa5e398ae88f8fdf9,0x678f7223bc452286,0xcc8879c3a39e3683,0x59d2ce686715accf,0x707b00076f014f62,0x9e81688a80158920,0x5846f840059b0844,0x6ba41a59aa5a39a4,0x2f8ac569668f6310,0xa8b4008dbe105e85,0x75b8c8c5aad46462,0x540b18169520b410,0xf9c21ad197297cd0,0x6a359a8e973a739a,0x8ee6a359a8cf6223,0x3f408043155e70e8,0x4f5d06b3a59ccfce,0xb3159ee4f6492512,0x49ec93d92583d924,0x5c0118e24033726,0xb609020c2cc52c1c,0xc1f7c2cc5737f07b] := by decide +kernel
theorem a40 : Q 320 [0x4c17,0x184a439120b8c241,0xa0d26630998825d2,0x46309089a40a4924,0xfa09279610363623,0x419ab336dae69ccd,0x4a39ab334f61d019,0x1d0ad0a50800a87,0x41a17210242742a4,0x26690813cb08256c,0x6cd7bbb668f6d2d9,0x673b696f69ee448f,0xa10488970824fe41,0x14fbe368315ace96,0x73417accf70dc612,0x3a49305c624dc04,0x2d1125e4cc613310,0x4ba48c61289b40a4,0x92092694e1035062,0xba279ab3369669cc,0xd4139ab334f7122e,0x8412089274157be7,0xae83598ae967340f,0xaccf709c60a280c8,0xa0598c1662056451,0x8c48b842d10542da,0x5145028b63f0812,0x8325662b9bf934b2,0x4e64a05c959927b8,0xa0904410af7c6d06,0xb3a58ace680f599e,0xd23e917890f48efb,0x4233d17e8af44b80,0x7773738333ce1c22,0x3dd2d395dd221e90,0x5571f7843fce1f96,0x109bbe49f8ef6bc2,0xff6e6ef377a3fc4d,0xde80759acf18f33] := by decide +kernel
theorem a41 : Q 328 [0x194bbb296f65d4b,0x3b295f4abb34b34a,0x2d919a53f266b35b,0xdd44fb2a335ce7e,0x9669d1ccdcb0eca8,0xcd74b2a3459ae9ce,0x4b76976971bb3ba5,0xd51a2d4753a5174a,0x2c054909d080642a,0x390ad0a5087a484e,0x8569299a4204d29c,0x2095b5d735d5dede,0xddb377a3fc4ed59d,0xb330150c81426420,0x284c81c856852841,0x5b93308405b1f841,0x2a6baf4f6cd7867a,0x66ef47f89d2b3a66,0x6390390ad0ad083a,0x225c2e5840909d0,0xa9255210f49e5841,0x2b6b9ff3b5dbdbb6,0x6ef47f89dab3b666,0x2a86b423778410d,0x6856840b18169520,0xb082cd8435a32e52,0xf9d75d47db51cdde,0x8ff1351e73d46b35,0x1cce496408cd2c12,0x412c80b81166605a,0x1066e6b60824bb33,0x5d767b6ccdde8ff1,0x36566a39bbb33324,0xae8c4880434d009,0x4e84092452712493,0xfb36b9e23419b47f,0x37b66cddcda3f9b4,0x1736670c722a6319,0xc567b218e0960925,0x8ac76488093192a8,0x43a118acf62a4084,0xc104e6366bddf34b,0xe697c9ced9a3f27b] := by decide +kernel
theorem a42 : Q 336 [0x2b526694d3a65267,0xd64cbaccacb5a9d3,0x5a63d328d61b9cfa,0x35a0d88d14eb1ad0,0x6f2d6e22375338d7,0x496bd338d6a345e2,0xbfac6b51e5ad5c9a,0xeaae231fbac846e3,0x11a4f6c6bd69ade7,0xadc6b91198c41512,0x2b28ce2b24c60940,0x8038ac31cc64aa10,0xe8462b220268208c,0xeed9abbb2977b4b6,0xc9ced29b27b91198,0xc415122b0c73192a,0x8432118ac9318250,0x200e4404d04119dd,0xb29876457496d939,0xd25364f724564904,0x92492c924f645649,0x644041200208d8dd,0x84b782d815839a29,0x83dc8ccf64c62128,0x9158639ec56638c8,0xe62a90c8464b2488,0x8a0831820ec4777,0x6ea59c565b74e6ed,0x11e929ba7b100444,0x9401244000205400,0x3209182540410453,0xd75bb495f45b473c,0x5342b47b9259ec12,0x552c94492c967b31,0xcc954b0bae4a199,0x2c8220208b182088,0x33bb652aec96dd39,0xb25315cdfd93d864,0x6594c386400e84c,0x8413225652fe0421,0xd192282669d18358,0x35874339468d6a90,0xc819208d61562841,0x3231431af1ad3299] := by decide +kernel
theorem a43 : Q 344 [0x1c,0x81c8568568003a11,0x7e172c2067f24274,0x2a42a4204f2c2003,0xf4ad4dbf4febaf6f,0x6edc63f9df1df6f2,0xfede87a35a489ad1,0x691569ad36eb28d6,0x51ad6a8d276d4ca4,0x55a916eb1bdd6467,0x7d6a74d7533ad851,0x691d6c28b5ca233c,0xb5a905e5ad5cdbc,0xe73481eb201beb57,0x3b6b75badb64b259,0x1198c415122b28ce,0x4b24c60940915863,0x98c95421d08c5644,0x4d04119ddb337f6,0x534f696d939da536,0x4f6250a8640a1321,0x17112a651198547,0x215b94a1031ab426,0x614052038412a507,0x4accd773a6973a73,0x9d2b3a4f60403909,0x4578000744e1,0xc90b9610487fea7a,0xeabaebb6933ea6ef,0x47f89a59a9981280,0x8012098c031805a1,0x1ad0126bc20b042,0x5bb4b3499754b47,0x3d5df4b347b0e80c,0x80e856852840054d,0xb9081213a1524a6,0x690813cb08256d73,0xcd75d7b7b76cdde8,0xff13b5676ccc3a03,0x2072c24d78528400,0x54720d081a17217e,0xc266d081bcb35048,0x571b35eecd734735,0xd2d967335decd67b] := by decide +kernel
theorem a44 : Q 352 [0x831815,0x390005684240001,0x208ac0158b04205f,0x35f34b354b473d5d,0xf4b347bd91ff8505,0xe141785f5e171b85,0x5e54505e37d7853,0x4505e175b6a71c50,0x5e175a28bf3b592f,0xb747f8992ebbe4b9,0xbb92d664b9981d80,0x18e4008f70b908e1,0xe07203c18019a430,0x3b5c86f06076390a,0xd0b9b538e13b6a35,0x3484e1723e68335,0xaccd74b359ee74e7,0x335dccd6b3000744,0xac02412c0008158,0x1501d0680b961090,0x561a11aa3690693,0x7e966a962339a59a,0x3d8e40e42a1d04f2,0x118c2000741a172c,0x2048553a090984cd,0x2102426104ad9ebb,0x4d076cededa5a4e7,0x2f6e33edd58102b0,0x2a03a02e42120102,0xb0092401582842ac,0x97a41aabbaa0bab6,0xb933a754175ab495,0xa919eb66d6b5646a,0xd6ac0b581695c0b5,0xce46e6d6b565b4bb,0x5bf3b5a8fb6a3c33,0xd1fe26a359a8e6ee,0xa399ec8c7c2faf0a,0xbc282f0b8dc282f,0x1bebc282f0a0bc2e,0x145058a282c517e7,0x6b25f6e8ff1325ac,0xc9737725cddc9733] := by decide +kernel
theorem a45 : Q 360 [0x4,0xc171848087224868,0x341a4cc613311252,0x4630944d20524904,0x93cb081b36f11a0c,0xd599b4b34e66a77c,0xd599a7b0e80c8543,0xa15a14a100151c83,0x42e420484e85484c,0xd2102796104ad9eb,0x9af776cd1eda5b2c,0xe76e33ed3d8e40e4,0x2aad0ad083a00742,0x49c2e5840909d0a9,0xa90813cb08256cf,0x5fe76bb7b76cdde8,0xff13b5676ccc01c8,0x4523e1529c20390a,0x8e43aad0ad087aea,0x75cd0b90ad0ad081,0xb4a70825f3b59aea,0xee6bed9af0cf47f8,0x99ad666b99803903,0x909170ac7e10342e,0x42b42b421cab42b4,0x206d8fc2097ced66,0xbed9ae6ee6b9bbd1,0xfe266b599ae67063,0x2a072000ad08480,0x9045600ac582102,0xc97af9a59aa5a39e,0xaefa59a3da4ad490,0xf5ad5b36b2356b52,0xbad58166a3816b9c,0xb591b9b58dd6acb,0x9e539fb7ced6a3ed,0xa8f3af47f89a8ebb,0xea359a8e670c7240,0xcc74679039e98d39,0xf218e0e60e640dc8,0x1cf64890780e2f27,0xb03a33c81923b81b,0x9ec0ec18ba208490,0xbe7392ff9a0f959f,0x34be4f73a739f2b3] := by decide +kernel
theorem a46 : Q 368 [0x640100020029,0x149102a094123062,0x808a369068b68e69,0x3fe694d0ad1ec000,0x4802220084004008,0x1146d571d525d593,0xd607f4f1d0ad569c,0x88004006104a00,0x14819048c12a0108,0x228da41a4fba2da3,0x9e29a15a3d801100,0x8040a8005210190,0x48c18a0208a36906,0x8b693de8e78a6856,0x8f73193d9207ed0f,0xe40e63ea75e07607,0x649207ed0fe40e63,0x41200e40e63127f,0x1c9e0a1b8030cc1,0x2b2290fe3b92f74f,0x7f341bab376973a7,0x39bab30126e1529c,0x20390aab42b421eb,0xa9e7342e42b4d568,0x40c66d29c2097ced,0x66babb9afb66b9bb,0xd1fe266b599ae660,0x40ac0a80e80b9084,0x8008158009240158,0x2842a9d3a41aabba,0xa0bab6b933a75417,0x5ab9240cc743f903,0x9ec1048039039ec4,0x97c071f9207ed0fe,0x40e7bea79e076076,0x121b8030ec12ba49,0xde727bf9a0f9b9f,0x2b3e6973a739f2b3] := by decide +kernel
theorem a47 : Q 376 [0x2d02d0,0x16102d2a4200018,0x2a4200654a048548,0x41640171b69a0c16,0x5b659cc165305d51,0xc167b00064010044,0x2914d06a40451b,0x48345b4734a5f119,0x4d0ad1ed2494ee92,0x82537a4a17412d0,0xa494ce488d615841,0x2d088c46b297c277,0x21188d049d029ce9,0x252ba49293d65239,0xb947e99cb429151b,0xaed248361b9ef88d,0x6503a672c0feb714,0x847b772a7e5a1517,0xcad5a235875e9dcb,0x7fa1c708c47eb11,0x82f529dd0d28b40b,0x513d39f43a108800,0x3213292215400c12,0x2154110143e99b50,0x34d488c505922258,0x63709ce12da85e7b,0xea329c22b84f6290,0x21001613293a1000,0xc93a10032a50242,0xa420b200b8da8f76,0xb2db2ce60b2982e,0xa8e0b3de05ed85ac,0xfe169c2faf422e16,0x1d4a8d41fb08f0b8,0x363b1547a11da2c5,0xc282fd17635a8ca8,0xe2e16125caf5a23c,0x2faf12c5c237188f,0x9145161c45d45d45,0x87545eb4d74e7161,0x1416000c80200880,0x5229a20c41a8246,0xc501146d20d16d1,0xcd281c465342b47b] := by decide +kernel
theorem a48 : Q 384 [0x90119,0x8b48a0100826e8fe,0xdde39edff8b9a7db,0x27d9a7c7b0006401,0x20000a4524910,0x62094123062808a3,0x69068b68e694fe69,0x4d0ad1ec04440000,0xc8024005a2922025,0x48c18a02241aa27,0xa2da39a52b9a5342,0xb47b01100400005a,0xc200191049904cc0,0xaa02241a2da39aa2,0x3a5278a5342b47b0,0x1910000160210641,0x3302a840241120d1,0x6d1cd29dd0af14d0,0xad1ec064080000b0,0x14102134202860f5,0x48448345b4734a4,0x7453d37f42b47b00,0xc8400444000a4a,0xae20a4fa09183140,0x451b48345b4734a3,0xf5994d0ad1ec0000,0x2c000287c0340350,0x5484146d20d16d1c,0xd299c4653554747b] := by decide +kernel
theorem a49 : Q 392 [0x9319310ec58c131,0x92cb67b310ec9563,0xbae621998c82202,0x8b1820883a83755,0x3e2b2dba7374a62b,0x9bfba7b65e6caabd,0x97576caa9d53ecd2,0xcd28b6466fbc9aad,0x578b759c192d52ea,0xba59c1d2f3a9aad9,0x4fb957e964d68b55,0xd39c96ed2ed28b76,0xc74ba4bb992f474a,0x2e945cf6457119c5,0x63b22b05b0492c56,0x18e48a093192a843,0xa118ac31c1481098,0x2096c6d568355d2d,0x574b559ced29aacf,0x73192c924820764a,0xb185d7310ccc6332,0x8880822c60822063,0x7506eb2cd7497762,0x6e94cd6e37756b54,0x96a56756f56490bb,0x2565ca5b5d791ab2,0x572f72150a2e385d,0xb6c4571b25aa5c56,0x5b259cc965325aa3,0xc967b40b4a1d656a,0x14b52b3ab2dca954,0x7534a351aa3d4290,0xbb2e186f2d6e3b54,0x6bdaa8728d46e352,0xc23311e69cd795ef,0x2dca318ab0a2a8c5,0xc76caba1e6732924,0x49624a04e889527,0x609d191895ca1304,0xd36fc83c5bce3362,0x78a7aa8fa66a1496,0xa5675647d75a5724,0x8559646acb97914a,0xe42a14162e396d91,0xd2eb1bd50738f2d9,0x2ce7a94f5543ea7b] := by decide +kernel
theorem a50 : Q 400 [0x24b2492c9018e,0x924922ba0926263,0x9d124c651992840,0x991151198db28364,0xb6ab563b22b0594d,0x93ded9010c7329a2,0x4b5226f492664991,0x918bdc811058d8bb,0xb16b7e6d8dc5158b,0x3471557e2d41e492,0xc9249263249ec8a4,0x925931c8440411b1,0xbb05b0ab707302bc,0x5307b49212441329,0x7ec248d4910868de,0xdde2de2988ce7857,0xaf78f600f42a8674,0x27420151ca192e42,0xbd0ae771918f522,0x254e8437a32e52b6,0xd66badfdab3b6c6e,0xa3aefdab3b6a0e08,0x20c0c181820820c0,0x4101830304104100,0x830301d0fc181824,0x30410d833d042208,0xc101c0e440cbab9,0x5072b8e56598e92f,0x2c4f929c91592412,0x4924b14923b22b24,0xb220209001046c20,0xc2abc16c0ac1cd14,0xc1ec401113100491,0x30800032091825,0x404104561f4834aa,0x745b473c5342b47b] := by decide +kernel
theorem a51 : Q 408 [0x6cb53224,0x96f5898c7a0a2c11,0x99b24e8ccc5ee420,0xbbb14b629cc9a238,0xa2b14a62ab9c53d8,0x19924000f58a20e,0x60880445c14304a8,0x28cc116ed16d1cd0,0xad14c99bfa56fa3d,0xc93192493d624e45,0x124124a04324a2e1,0x4146ec16c1cc0ac,0x14c2c1c91583ded9,0x926cb7ec63724c8,0xc8ac858d8bbb14b6,0x23398a2b14a62cf7,0xc53dedb01399b289,0x6fd9b32d9d820b1b,0x1776296c46731456,0x294c557b8a7b8639,0xc7218e4f60e6092,0x4929990922b95221,0x304d4a104e637f3d,0xdf25be4e7c8ac165,0x3e4f628a2e428583,0xe170aaff170bae42,0x92eed85f58b8557b,0x8a48af08c4623118,0xbb5228bebda9170a,0x2ebb66c515914514,0x5caefdb0aae7345f,0x5e84556fe170ace9,0x55af53d84785f5e8,0x67bec31706c762e1,0x417e88f34e6b175e,0xcacf7b170acab3de,0x78c623c288c46e31,0x198c5f5ebdd2fb17,0x5d48aceabbc63cdd,0x39c5145671159159] := by decide +kernel
theorem a52 : Q 416 [0x9249657,0x588bd9248220208b,0xd83d9e88bd83d21c,0x1ec429e6b8e2ba4b,0xf364fe703fccf1c1,0x737fe6b4fb640431,0xcca6892d489bd266,0x4991918b1c841636,0x2eec52d9a7314562,0x94c5d338a7b92498,0xc12496498c925257,0x7924b2633ef42014,0x30762361060b60e,0x6164e056b32983dc,0x98c93d9249202e01,0x248cc9e891330411,0x1020c16c1cc2c7c,0xac14d4dfc1ee7b2,0x6324b253002e0924,0x90c734124572a442,0x7d8218c528410171,0xb55a0d565b559cd5,0x62b0594d567b1c80,0x3202c9c32963e10,0x4c8f556b17000018,0xe8ee1561955bec4,0x61001ae650ca2846,0x56f41326b798a188,0xc8ce1055a66543af,0x1192d521d4cd28b1,0x4355d39d011dcc46,0xb4cae76c8086399,0x4d125a9137a4cc93,0x23231639082c6c5d,0xd8a5b34e628ac529,0x8ab0f14f796864d9,0x48233124b4e3c4c6,0x32664991918b1c84,0x17762d5dc52d9a73,0x1456294c55778a7b] := by decide +kernel
theorem a53 : Q 424 [0x8ac8ac8a,0xc92c0888184640e4,0x915502b248cc502b,0x24004d02b11b0fa3,0x334736e8d25f589c,0x33c74568e0c0e076,0xc704181c0c104104,0x60c541041060608,0x20c0c020820c0c10,0x6060804106433f82,0x3062b0505559faa,0xd355a6ad25d515fa,0x7359cf1e2aac8e45,0x55924960444922aa,0x5649198a0564800,0x56681588acdd169a,0x2d34692fa9ce19e3,0xa22b54663355519a,0xaaacfd595d6aa2b3,0x7555a1f8cd557154,0x670aa88cd519aaae,0x32356155119aa339,0x6544cee8abae288c,0xd544672c924b3d92,0x88bd82490c731110,0x1045ec13d0ec957b,0xcee7a1d9e888728,0x33596f939f2b2fe4,0xa66b9bff27b65e6c,0xf2cbabb66d597b34,0xb34a2d919bcf26ab,0x65d65b64b6696697,0x9b233e59b4cdf4b3,0x4aef9a7384dda5dc,0x1d28b75d2ed2f309,0xe8e945d28b863915,0x318ce2b3d90c704b,0x492c563b2440498,0xc95421d1ea2338ac,0xf62a4084fb040b98,0xd9af77cd2f9a5f27,0x3b668fccce195c36,0xc3af4e1d5e70eb0e,0xabb84672bc99ae12,0x5c3ac2dbd61d5870,0x8cd57f682edbdeb0,0x82d776d39c264773,0x5eb484dc6139deba,0xe2f545baf545ea8b] := by decide +kernel
theorem a54 : Q 432 [0x14262deb,0xc5241629368a48a4,0x92c55d392d73e4ea,0x2c24b6188c524962,0x922eb4922924b499,0x2a3161118a2311de,0xc91446e311edbc9d,0x4466b24964924924,0xb25bcc92492592c9,0xd4935924b24964ea,0x4ea4b618a1316d2e,0x293482d72e2c24da,0x293c8a48a4f22e24,0xb9d88c52496935c7,0x922922eae922924b,0x4988d70ea35bf8b0,0x88c51188ef648a23,0xe4466324964b5bb9,0x24bd56de4d249249,0x2492c96f32492496,0x4b25d25d92492582,0x4924924749924964,0x946124240826de10,0x60b61c622616ce69,0x4c4cc40040191319,0x1000080010081502,0xa091831404572748,0x345b5134b5f24a69,0xc6a672492cf64a22,0xf6090c7218e18c44,0x41255ecf44f43b2,0x55ec33b9e8767a22,0x1ca0d565be627cad,0x5f929b8ecbfccce7,0xb22b88ce2b1d9158,0xc70492c5618e48a,0x90c788ce4aa10e8,0x462b3131c1481090,0x2096cdbd568355d2,0xd574b55c4ed29aaf,0x56cbcd95b3b2eaed,0x95afad5d9a59a516,0xc8cdf79355b2eb2d,0xb25b34b34bcd919a,0xad58eab49a4e964d,0x6bb55d55c964b997,0xd2ee0e945bae9749,0x6f325e8e945d28b9,0x24964b8d4e6d6095,0x9924a649659a0964,0x92042592582c12c0,0x8e65a6cb4d9a4b84,0xce6cad3f59e3b22b] := by decide +kernel
theorem a55 : Q 440 [0x50a851ad4,0x3b550ed54391d576,0x958466a14b36b6ab,0x6ab43ae452b08cd2,0x1564030de48e871c,0xb2bde5915e8ab264,0x5718b8ed91972308,0xcf22a1858eea1637,0xb19d422b17d43a1d,0x58afb550a8542b36,0xa1daa876aa1daa87,0x43aa2d21564030de,0x5a1c72caf7969afa,0xf45590aba7171db2,0x32e47230b13e56c4,0x761fb0de1617b09e,0x1d583ef360beb09a,0xe125c3ac2db45eb0,0xeac3e9ab5d46a335,0xd89f58546bcf35af,0x1c966bd6925ae7c9,0x73bd75d516ebd517,0xaa2c679315d8f263,0x39db8c672bc9b8d1,0x6336038cd7de3361,0x8cd1633a9d4d41e7,0x2f458cc97f3b45c8,0xd16eb56a4966d439,0x81eb32b2c8a54d6c,0x7509ac46be75900,0xc3796b71cb2559ae,0xf7964546bb4abdeb,0x11a8f28d2acd77bd,0xaa8722a35da559ae,0x9ce235908dc62331,0xed9197239114262a,0xffc52416293adabf,0x7161279149149258,0xb892d7de235f38a2,0xc24b619228edd245,0x25924b4988c511fa,0xc46bdf1188ef648a,0x231588e9ce492493,0x4924b25b8c9f4925,0x924b35dec9d49a49,0x25a8f464fa4b9d92,0x492efa4ba4bb817b,0x5c7f0abd7c2d385c,0x2c3a6bea35e78bae,0x8546c3ca3c23c2e9,0x71170a0b74551e84,0x5567e14978d62ec6,0xb51aec4785c23718,0x8f91751192c51458,0x59175c6b35dec584,0x5518ba8baab529c7,0xa852d60f599596e5,0x7a6b5e3a359ad77e,0x908d64e86f2d6e22,0x35dba871ad46bafd,0xaa872c9566bbde58,0xd6a35d88d6423db7,0x88cc7b6359af73b9] := by decide +kernel
theorem a56 : Q 448 [0x567,0x74a1a753dd6a7bac,0xb37914ae6ec692cd,0xa857feb20186f2d6,0xe39657bcddef2c8d,0xc7d768c7bd6947bd,0x6a94f0c2f6aa1c8e,0xabb4639c7b33ea9e,0xb2bd7b8ed2e63db2,0x32e4722a150e663a,0x876aa1daa8723aae,0xd2b08cd429434e65,0xfadaadaac8a56119,0xa42ac8061bcb438e,0x595ef2c8af45590a,0xe3171db232e4723b,0x5d4ea7be65f8b0d2,0x284f52284f6a2b20,0xb7dec7575ec4e175,0xd08b8363b170bafa,0x2e17d7996e2ebd8b,0x856718c9c2924b8c,0x9f45d7522eba9a59,0x5e2b3aaef7b4cec5,0x145671159159607d,0x20ba426bf7a4174e,0xde60ba4162b9efa,0xb9e9acfb29eb3e74,0x7bd84ca4ebd77dd8,0x3e9ce0bb417682dc,0x76d8c264c7b4260b,0x64f82df60b9abb25,0xd91e0b0582d77530,0x5bcc16f350a851ad,0x43b550ed543a1d58,0x6958466a1490b0d3,0x9d596752b08cd215,0x64030de5a1c4d595,0xef2c8af45590a0b1,0x71db232e4723b5cc,0xea7bed4509e7742c,0x8a13da8b0d2f3d0e,0xb2bd89c2e0d8ec5d,0x7423b458b85d7d17,0xb8e7e2faf321c5c,0x2c3b9270bae258b8,0x97193c8a28b0e22e,0xa2ea2c3aa2f4308c,0xc5845d5967966965,0x178309bcd979d2cd,0x2f3a9ab7dda5939b,0xd67d8ff4b34b0d9a,0x73dac84c98fcdbcd,0xae3e66af4bb4bce5,0x61309d2f3d656c3c,0x9d2f3a5e7b5db6a2,0x84f0a13da1d45872,0x3aa2f6270b8363b1,0x70bae845d7d170ba,0xf62e175d08b0ee49,0xc2e175d492e325d1,0x45175175161c4584,0x5845875458b0ea8b] := by decide +kernel
theorem a57 : Q 456 [0xa18456a,0x1158ad422b8d43a1,0xd5c7a1d577b550a8,0x542b36a1daa876aa,0x1d0ead174ac233da,0xa852152565cb2c8d,0x3fa6bebdc8542cd7,0xc5c72db23a585a7f,0x2b15b4dda5f0b49d,0xc70ead1f79b8f568,0xbcec57ac26b84970,0xc23345eb0abfd46a,0x3359a5d46d0f35b3,0xff584966b25b3bc9,0x73bd69d75d517aba,0xf02f6c2d67f0b4e1,0x7d7a1170b0e9afa8,0xda1fb08f0b8363b1,0x70a0bf45c2e35a8c,0xd1e2e16125caf1ac,0x4785f588c962e11b,0x8c47c8a28b0e22ea,0x2eb8d66ba738b08a,0xa356a50d32b50acd,0xacd07599596e57a6,0xb67fa35a851ad08d,0x64e86f2d6e22325a,0x35ed52acd77bdaa8,0x71ad46bbcaf75946,0x9579635a319ae9ce,0x235908dc62331ed8,0xd66bdcee45098b54,0xf149058a4da293af,0x2cf716124524962c,0xd7c96cef118a48a4,0x8bad248a492d2623,0x14462334388fd623,0x67392288e71e239c,0x7924924924b25b8c,0x925924924b2593a9,0x3a924b25cec92592,0x4b14262debc52690,0x5cac5849b4527914,0x9149e45c4973b118,0xa49ac5849258a48b,0xaba48a492d262335,0x8a6b118a2311dec9,0x1447c88cc64ea49a,0xc9d49a492592dc64,0x92c924924964fa4b,0x9d924924b2592e92,0xea861567750ed543,0xb550ed54391d6169,0x5846690ab20186f2,0xd0e2b36a1daa876a,0x8070b6f6a91859bf,0x91d5769584679657,0xbcb228c62ac85718,0xb8ed91972391b610,0x9c3ac2db45eb0eb2,0xbe9d9de1d57ef0ea,0xf385b7ac2cd7d617,0x8cd879357782c17,0x6def584170bb69ce,0x13b75a426e309cef,0x5d7545baf545ea8b] := by decide +kernel
theorem a58 : Q 464 [0x270ba,0xe9c3a02733634517,0xa69bcb171a69a8d,0x76098578d88f7623,0xa588e96233988e68,0xe236b788cf692852,0x4044624a41560b95,0xa18bdcb60b230d82,0x68deddea5ea588ce,0x7a68f99cf8f6284c,0x5aa78a482c526d14,0x99c7f2d7f141648a,0x4ea2c24b6bb88c52,0x45175a4914925a4c,0x562314462336388e,0x71e236b792288c56,0x239c7924924b2496,0x4baf3924924b2592,0x4924b25dcc925924,0xb24964b7993a93ac,0x92592cf64824964b,0x20880931928664a1,0xd8bd8208818f9b59,0xacb7cb2f9da3f253,0x358af9a83ed74e1f,0xb4e15dc2fb85c6e,0x170ba1645c6e34d3,0x5f9a68b851451451,0x4517d71b25eec565,0xb259cc965325d79c,0x967bd85c482f6a69,0x170a0b258ac5c48a,0x2e35b8b59fcd0717,0xa2bd60f170a0bd6,0x8b8505eb49e71213,0xe59efad245058a0b,0x14160b6b38a28a0b,0x5aec5058a0b1416,0x282f6b99d4f7da8a,0x13ce8a13cc8a13da,0x8b0d2f3d0ead17d8,0x9c2e0d8ec5c2ebe8,0xb85c6af17d79abe2,0xe161dc9385d49258,0xb897193c8a28b0e2,0x2ea2ebab55f4308c,0xc5845d5967965d65,0x16f3a59a5e7a3583,0xbb4b26a7acfb53e9,0x66961b34e7b5909b,0x3df9b79b5c7c8ae9,0x76979cac26136a3e,0xad1761e4e979d2f3] := by decide +kernel
theorem a59 : Q 472 [0x4c62b2d92,0x431c4049ec5618f1,0x91cc5523908c9618,0xe431c40b022820e6,0x89b13e7bb55d2d5,0x74b559cd5744751c,0xd1d567b92c964b24,0x114b049ec9433255,0x2c2eb928664b3981,0x98ad0208b9820883,0x3bb6696cd2cd6736,0x668e6b9bfb27b92c,0x8aca338ac9318258,0x2488cc620a89159e,0xcc64aa10e8462b22,0x268208cc6d9ddb2,0xd973596d9399aca6,0xc9ee3b23327b25b0,0x4b0491591012441d,0x125313a04260825b,0x1b35eeed2dda2b65,0x9ced29da7b926324,0x90c72498c9245649,0x263218c534492530,0x434082362d629629,0x60e61b1e232983dc,0xc6493d925f647151,0xec12492631516092,0x4b258a924882c105,0xd4564231511d8dba,0x83e4b6e9cdd6c392,0xca6e9ec000040043,0x3758fa4fa8422820,0x4fa1d410261f5763,0xd249a53a747b6a0e,0xc1e5bb4e7694ec1e,0x2bb5aff69ee49263,0xe892486cf90ce45c,0x2493d9e8820767a2,0x8baf3bb1596f939f,0x253e59ee1315f27b] := by decide +kernel
theorem a60 : Q 480 [0xe8002213a14a100,0xa8015545c0b43903,0x9410405080a0b150,0xa90ae366bb59acb6,0x6b2992ce66bbd9ac,0xf6284c56df8a482c,0x526d1496dbf2daf1,0x5924527516125b69,0xc46d9f14914764ba,0x78acd248a4b2496,0x93118a23119b5c46,0xa0711b63c914462b,0x11d39c92492592e9,0x2df649243275f492,0x492592ee64a8c9a4,0x974925d2f325464b,0xd193a93aa4909921,0x695824d7e585c16e,0x548273109b77a97a,0x978e62d11f4d1f34,0x1f1ee4b2592c9241,0x27b2598c9433259c,0xc0cc5681045cc104,0x40c6ceed9a5b34b3,0x59cd99a39ac56c9e,0xc7207207213293a1,0xc90032a50242,0x7420b216c6d47bbb,0x4b769cc1653b4576,0x9ee4b158ec910122,0xa6319c5618e431c1,0x2810873192a843a1,0x18ac31c548109820,0x96eed5757755d2d5,0x74b559ced9a3aacf,0x7258ac31c8cc9101,0x2632550864231586,0x390c704a048638a1,0x20b04129ddaae96,0xab15aae96ab39d33,0x47559ee18e431c56,0x18e0e609ec93d922,0x24883a24f607408,0x4c104e637f3ddf25,0xbe457c9ced29f27b] := by decide +kernel
theorem a61 : Q 488 [0x2594811bbc456e4,0x2ec1323331639290,0x4462136ef16f0af1,0xcc5a23e29e607e3d,0x87406400990a5080,0xa81820073820826,0x421adc8242b8d9af,0x766b299acb6a3399,0xaef66b3de091b9e6,0x584828af2376b2d8,0xace6dbf29affcf69,0x2495c72c85d91b7f,0x328c7965a94ae42f,0xa9d159f576bd1753,0xb667620bdd8acb60,0xb3984c560b2982d7,0xee0b3d8800803226,0x2a20022001041881,0x5048c18a0241da8d,0xa41a2da39a6db925,0x342b47b924bebae4,0x13d92332d1101045,0xecf44f43b255ec2b,0xb9e8767a220dc7e5,0x62b2df273e5b5fc,0x94c562be4f790885,0x960b8c150b0a1417,0x582e22c4aa9158a,0x582b8d88cb623158,0x8ce6236cf88ca623,0x5f388cf692852404,0xb6240b494a6c8855,0x82e5686231e5b01a,0x986c1346f5af52f5,0x2c4673c53cbdfc7b] := by decide +kernel
theorem a62 : Q 496 [0x965f65c65665671,0x6658516657658577,0xebbeb38c2cd4de68,0x36196d96737994d8,0x62b799ed250a4b61,0x91992526582e4646,0x2f72d80c8ca2bc13,0x46f6ef0af0ad9673,0xd347cd5fc7b50a59,0xb5b55b55b55a5d6a,0x680690ab24030de5,0x964707d2a21e42a1,0x6cce28ef6d2e0deb,0x1bd7762b2db2ce7a,0x9ef529ead57d3002,0xc154950b08928c28,0xa90b08c2d27c65b6,0x177628ac515b2ce6,0x2cd1c56a78a2b14f,0x7b1385da5c45c2e1,0x71bfc56718c5f5e1,0x71389a5392631752,0x45145645d427bb15,0x96d9673099ec2653,0x9b51c262b927b25,0x9ec90492cc633044,0x49ec94333d0ec5e,0xc2208818f9419acb,0x7cb2f965f25335b8,0xf9d5cb2b71e5c65d,0x65c4c78cacdacd4e,0x5c4c61331b35331b,0x3ab4d06fb2db2ce6,0xfb3df4ca6fb15ed7,0x6a7be14278509e16,0x109b0f222ea13da1,0xd7627645917422eb,0xa1170b8dee2c3b91,0x70bae9c793899c79,0x2e8ba9175d48a28b,0xa8ba8b08bab2eb17,0x585162eb0aec5d75] := by decide +kernel
theorem a63 : Q 504 [0x19,0xa85405662976d26,0x420b30c8cc8416c3,0xe2eec5c5f9273145,0x62cd1c565f8a7b49,0x4292d864664a4cb2,0x1918a5c901341358,0x7f6ef0af745c539e,0x9a3e65be3d8640b1,0xf80e85485484ad36,0x31030001408180c0,0x41038ba5410d0412,0xa206281708e28ee9,0xb0fd3bb1596e93db,0x2ce7494e9657e5a4,0x150a80acc58ecb24,0x20b30c8cc8417762,0x8ac5e8b927314562,0xcd1c56538a7b4922,0x56a520186d2cb66d,0x6470fd2a4de272d2,0xa019289c439243d4,0xad2d36344305eec5,0x65b059ed9673058a,0xc165305b27d42921,0x6959d591f5d695c9,0x2156591ab2e5e452,0xb90a85058b8e5b64,0x74bac6f541ce3cb6,0x4b39ea53d5b9fa9e,0xd250a4b60323324a,0x4cb05c8c8c5ee5b0,0x19194578269ebedd,0xe15e15b2ce7a68f9,0x90f8f786934140a8,0x2285840956145585,0x42c23527c2c8ecb0,0xbbb145628ad96731,0x668e28ac563f8a7b] := by decide +kernel
theorem a64 : Q 512 [0x92c924b24b,0x150cc124d0496626,0x308ebe21a688114c,0x8462a2331b64e6c9,0x6d56ddf6456b329b,0x27b9ec8ae2338ac7,0x27c8ac0e47824962,0xb0c70d8218cd84d3,0xb38462b3131850f9,0xa21ae2f34410571b,0x559cd574b55d2d57,0x3df5994d567bdae7,0x1fe169c2bb8547d7,0x1be545c6e170b816,0x69ae2f34d3ab9a89,0xaa8b850582dc2e28,0xa28a2a22ca2b8d92,0xce62b2d92dbae4b2,0x992dc4e4b3ded738,0x7f0aad233ca8aee1,0x7dc2e370b8e54505,0xe1702cd54d3b39a6,0x9a68b85445545058,0x2dc2e28a28a2b8d9,0x2e262b2d92d664b9,0xef92ef0e4b99b2f3,0x65c1ecbae075db7f,0xd96db7ddbdecd2cd,0x2fb6466fb6f3aad9,0x25b34b2fba5f7a3b,0x9aadbbeab9efa85c,0xe9f4b26b15aae9ce,0x4b6eb92e7bf4e2dd,0xc1d2e92ee64b15d2,0x8ba5161101103961,0x4214212b0c8c40c0,0x10412a206060206,0x3410393a540ef0d,0xad7c1b863709ee1d,0xd8acb6cb39c25385,0x9be0008209510303,0x103018e58508508,0x81a56191881a081c,0x7d2a08786c23e0dc,0x27b877708ac565b6,0x59ce129c2cd7d855,0x85a50a05660b948b,0x2420b321918b1c84,0x16c3e2eec52d9273,0x1456294c56638a7b] := by decide +kernel
theorem a65 : Q 520 [0x7203,0xbbc3200442773841,0x2ac3aab76f855aad,0xdae000ab55cf7c46,0x1055a559ac2ad56e,0xcf11bb1c32a90c80,0x84678f412acd6bb1,0x1841569566b40475,0x5711da956956284c,0x575f8a482c526d14,0x9149258bfb25badc,0x9a456496fb118a48,0xaa325cf7c9258a48,0xa4b2496932691591,0x18a231192288ee62,0x3aab93488dd5e4b7,0x53924b2492496492,0xc964d24ba492492c,0x972b2496492c9a49,0xa45098ae9f149058,0xa4ba5ed7478ac93c,0x8a48a482c5a496e8,0x7118a48aa325cf7c,0x925a4dcfe48a48a4,0xb249693118a2373b,0x9adcde2b223119e1,0xc914460b11da492c,0x96e6724924925924,0xb25924ba5cbe4ba4,0x92492c972b241648,0x2e2b22aac9604608,0xac9158aa822b2393,0xc03bb89259284422,0x118ab8fdc3e2088c,0x6d139a25b4456e0f,0x9efacca689ee4b15,0x92c962aa86662199,0x2c9a092c9258a842,0xa288114c84600d5,0xa3388cc6d939b25b,0x75c0ec8ad665364f,0x6aab4aa8ab23955c,0x6564ede8ab4ba8aa,0xcb8ddd66572bb3ea,0xece62b2daedbfe2b,0x15acca6bb3d8444a,0x1108864629595421,0x1030488550440492,0x2154051522314164,0x889619ebc27384b6,0xdf79efea53845709,0xee595996175cacca,0xeb65c8eccb0a2cca,0xefb0b8dfd77d6718,0x59799cc565b6f7cf,0x7de65315cdfde67b] := by decide +kernel
theorem a66 : Q 528 [0x190c8558643a,0x1954865334bec2ac,0x8cc32000e8159750,0x4c85591980000c06,0xdb1420034cca01a6,0xa0910e8a1001a465,0x405058b4a4522a94,0x952ad59f8e9334e8,0x5234a2d248361bc5,0x92b20dea5321bc1e,0xa714b1f5f2d4a674,0x2ad25641bd4a7437,0x83d0e396a53a4fac,0x905e8743a1a517a1,0xa516190c8558643a,0x194fbf0ca4694585,0x591986407db80e84,0xfaf099a522156466,0x301b6c5084a0,0x3a33a665011f3d04,0x88745086203a33a4,0x65405fd8b4a45919,0xa4432cbe9c32f9f7,0xcb86432ebe3c57c3,0x86552190c8643dfc,0x321d0ca7bb865521,0x94cd28b0000180db,0x62840069994047c7,0x414d7c3a28400691,0x95017f62d29148b2,0xf6f79bd9debef576,0x5d7a7aede8ef3f79,0xbb34b2ab65d65b78,0x3b2392d9a59c1d2f,0x3a9aad951b9efe96,0x4d6f0755bb7c96ed,0x2ee0e945bae97496,0xeb725ba1e945d28b,0x19e4c5763c98ce77,0x9371caee633458cd,0xe3e3399b8cdb4e33,0x458cd62f535d9edd,0x163326bced172345,0xbac72000f2f0c844,0x2793841221555bc7,0xc32e800301d1dc46,0xd9f082ad73280846,0x79f41226b5d8a185,0x5855b30b4a0711a8,0xd521948d2bb14355,0xd39c461001a46540,0x477311da9148ab52,0x78ba50acf0f59685,0x4d7cd6f07d4a64d6,0xfb46b494b2cf7c46,0xb235eb59d4a651ad,0x651788f24ab35aec,0x46b235e859d4a672,0x11dcc460bd488ddf,0xe6b77be871af53a9] := by decide +kernel
theorem a67 : Q 536 [0x659109f0c87432,0xa09e1954865234a2,0xc2ac8cc00006036d,0x8a10653328797864,0x3a006cb6d36dc32a,0x912b30bf48d28b0a,0xb2330120bd0488e4,0x50800d232a02ce3c,0x5b52291e597596db,0xce8de1366965e74b,0xcf470b765d5db2db,0x857b6bd9a59853d2,0x8b6466fbc9f2ca95,0xd04f4b36c2f9a738,0x4dda5dc1d28b75d2,0xe84ee61315d28ba5,0x16213e032e883b85,0x47083edd22157bf,0xd8c00f2f0c800301,0xcf7db7e1001ae650,0x1203d00e8245e2eb,0xb1c859386528fe12,0xea354865234a2c73,0x8f84393bc200348,0xca83aff36e9fb522,0x910c8643a19507f0,0xcaa43291a5761564,0x6619019743a140fc,0x2a42442ac8cc0000,0x6036d8a1001a6650,0x11ffd04887450800,0xd232a02fec5a5229,0x10e84441dc3a1945,0x40dc3aad0ea6615d,0x8c5d9d80000c0783,0xe86407832420034,0xeca005938651fdd0,0x4c8b49083a999513,0x9c3aa91ebb06f4cd,0x28b18b233409f592,0xb4ca7514594516d,0xba37f2bb4665e0b4,0x614665f0aedd6ca3,0x677549e7ef85185,0xf68d39c168c28aee,0x15dcae0be4dfe6de,0x60af0aedd9dbef27,0x6f20bb982c570aee,0x15da827a75411d40,0xfd40dd3a2b2ee7e3,0xa7d7e86d61a85eee,0xbb4920d86e7be4ac,0xdb74ce443d6e2963,0xf3e51fa817e5a156,0x92b139d3b910f438,0xe249f5920bd4a774,0x34a2d02e04f01fd0,0xe85e4eef2ee0e65f,0x3dfb5d80bb6bddb5,0xdc0fdb5bd9ac7dd5,0x239f7e01f00729f9,0x4bde1ec3773d39ed,0xe5ffe4dfe6de707f,0x6bcea76f36dcf999,0xbbfddfdf6b0dfcef,0xdf7ebbf3ed61dac3] := by decide +kernel
theorem a68 : Q 544 [0x10,0x4904a31e83a06497,0x21457d26fba09685,0x2410412d0924ad0e,0xf09dc8925049d023,0xe9001de5bde86e4,0x21cae4d6fb00447c,0x441d0c9042b14e74,0x37210e5736bcd5a3,0x9dcc5fe1ce39568e,0x505c831e4b95177b,0x62deb95ccc7115cc,0x4562b98cc7d71cc7,0xd758b73988766331,0x98c8b3cc67b3198f,0xb1378ae233115f98,0x8766324555198b04,0x56496678e842b882,0xc115166be2ba118a,0x898c55e762b8a7c5,0x1f1f627f5371fb13,0x7b1d21e25f73c5dc,0x6878e23391b79c97,0x8bb8c8e878d0e22f,0x4387fa9bd09eee24,0xbf5df6464b86f92e,0x18eea2fd91bbe8e4,0x190224e19511f0,0x8264599d57117000,0x180dbbe23082ad7,0x328084683f41326b,0x798a188c20ab4cca,0x94be2325aa43a286,0xaba73a023f588c16,0x994ab1c80cbaf30c,0x8887808851070825,0x5875570ff0c8642a,0xc00ab55cf7c46105,0x5a559ac3a191192c,0x46847548652acd6b,0xb0ab094ce23412ac,0x50d574e711841569,0x566b40477311da95,0x6956284c587b8a48,0x2c526d149877f30e,0x715924524962cd7c,0x970df118a48aa325,0xb75c91491496492d,0x262314462341b88d,0x4be2386b92288e71,0xe23a7392492492c9,0x2592c92492592ee6,0x492c9a497492592f,0x46492c9258a13161,0x9e292e82de62b24d,0xa293c8a48a4da2ba,0x4b86388c525d1592,0x455192e7be492c52,0x4525924b4988d562,0x342388c51188c914,0x47688f925d25d269,0x25d24964bb9924b2,0x492496492c964924,0x92c9b4975b26d26d] := by decide +kernel
theorem a69 : Q 552 [0x89c3e88f13211,0xd78ddacb62b59c4e,0x19f7879980150a80,0x9d083a1516a19208,0x542a910aa7420ee,0xf465ca56dad465bb,0x5676c4d462bb6f0f,0x6ccf6ba3af85a70a,0xee17dc2e370b85d6,0x82dc2e2e059a6a1d,0xcdc69a2e14514514,0x5058a28ae364b418,0xacb64b2992ce64bb,0xd92cf600c42a2e4e,0x841d002a88cc2a9d,0xca5087a150ea0820,0x2e231488545d4215,0x2b6d66ba27da5bb5,0x661389db787b6660,0x542a86742742015,0x1ca192082942b9dc,0x64615488553a1077,0x7a32e52b6d66b2dd,0xab3b626a3a23db78,0x7b6660000471c202,0x8b3800383c04880,0x221e86f085700022,0x4e032854027608e7,0x809187bc33d0b98a,0xc00e844471c3a390,0x8a8c78755a1d4cc2,0xbb18bb1370000180,0xdc0e4841d4eca008,0x9388dfa433a09916,0x921075332a877924,0xb548f5d8db8c5919,0xa04fac905a653a8a,0x28a28b5db7fc168c,0x28aee15db0d94635,0xf1a753ba17e14617,0xda34e705a30a2bb8,0x5772b8cfc39edb79,0x8cbbb1377de4ede4,0x1773058ae15dc2bb] := by decide +kernel
theorem a70 : Q 560 [0x4f64c6,0x4764560b60922b22,0x9608639107448638,0x2902130412d8daad,0x6ab2daac56ab39d,0xa53559ee7de1c7f1,0xff43fc9f7ec2475e,0x36832d8ace70f729,0xc7dcf6925965957b,0xe7df966f32a5cb2c,0x89f53a4b3eaed7a4,0x93887db33bd05a0e,0xcee5b059cecee2b0,0x594c171ef059ec40,0x401913151001100,0x8054809076a3690,0x68b68e6a1de494d0,0xad1ee498fae37904,0xf648ccb64404904f,0x67b3d0ecf444240f,0xca0c565be4e7cc39,0xf9298ac57c9ec9c2,0xeba3fe8096cd8d34,0xd7179a2e14d350ee,0x2e34d341b4c34415,0xc6c468311d2c474b,0x119cc465311c77c4,0x67b9263249259249,0x22b2493190c629a2,0x4925821a0411b083,0x14b14b07310d7119,0x4c1ec5098b1f7149,0x58a4d29ed8f78a0,0xb279149149258b89,0x2e3ce231455192dc,0x4e48a48a4b249693,0x1588c511d29c471d,0xf1188ef648a23158,0x8e9ce4924924b249,0x64b71924b24964bb,0xd924b2496492c97a,0x324924964b25d25d] := by decide +kernel
theorem a71 : Q 568 [0x22b158ac,0x9141158ac55522d0,0x8c564b202e005811,0x411516813911141a,0x34b469689cd462b5,0x194d13dc924723c9,0x20917b049202c290,0x48ad820418a58a58,0x398883829a9bf83d,0xcf64c64964a6005c,0x12493410c7265488,0x4c10c62942080b8d,0xaad06ab2daace6ab,0x1582ca6ab3dc962b,0x3d922827b15c4671,0x59cc8ac16c13d98c,0x95421d08c567b05a,0x426082728335d13,0xf9a5f34be4e66b29,0xf27b92c566326324,0x50498c95421908c5,0x67322b05a0498c16,0x81058208ea0dda59,0xac56ed2dd399aca6,0xe9ee732731596c16,0xc11d923b24504910,0x74494c1481098209,0x6c6da683b4b768ad,0x9673b4a769ee2b15,0x8ac922b14124b158,0xae3238aaa472118a,0xc96405c00b022822,0xa2d8272222834696,0x8d2d139a8e88ea32,0x9a27b98c965b2411,0x5b049ecc43b2556c,0x2eb9686663017002,0xe205810456c10441,0xa68351d2d474b659,0xcd465351cdfd467b] := by decide +kernel
theorem a72 : Q 576 [0x4924960922a0c,0x81c91d45fc925800,0x3207457001903121,0x715c7149714c7164,0xf0fb7ad7cf1c603c,0x4804019131500444,0xc80040c8a824428,0x150a41eab8ea92ea,0xc9e9f5e4cf1d0ad6,0xe1c3a0485c0e4067,0x979845483c276d03,0x174008a28b24218a,0x3234e8c400c8b522,0xdd04e8e6f9210f51,0x91a747a4ce3c9b54,0x23d46469d85163d6,0x5d6827412d3aec92,0x4960922b248ea25e,0x492c92c928c0181b,0x94570208d84182d8,0x158398797acca60f,0x72492892496c124c,0x64664c4440490489,0x18204182d8158398,0x793829a9bf83dc92,0x4c60924b2494a21e,0x4fbd080500c1d88d,0x84182d8398893815,0xacca60f72332480b,0x8241226608220204,0x182d839888f81582,0x9a9bf83dc92496c1,0x248e4f888f925304,0x8ff81046c20c16c0,0xac1cc443d665307b] := by decide +kernel
theorem a73 : Q 584 [0x20011004,0x1912d5000032104,0x527d048840241a1,0x5a15a39a803acca6,0x8568f6942a28bd49,0x2084489cb4317ab4,0x317b9208091fe41e,0x2de39e7ff9a53d65,0xfc2bc7b4a1512482,0xa22745ee4820246,0xf9078b78e7a2fe69,0x4f4dff0af1ee49ec,0x964117b0492cb641,0x10127b3d9ec94333,0xd117b04110e506a3,0x2df322fe4e7c94d4,0x62be4f6942928bd4,0x828928bd272d0ac9,0x6862f40c83c5bc73,0xcff734a7a6ff8f78,0x5603220829020020,0x82901983d2704c85,0x4aa001571d525d5,0x93d3fbd489cd9e3a,0x15ac07a50a4a2f52,0xa24a2f49cb42b25,0xa18bd5000805720f,0x16f1cf3f1cd29e9b,0xfe3de15800064281,0x7b10088903200824,0xc8a82460c540a82,0x22b0faae3aa4ba89,0xa7df933c7521f533] := by decide +kernel
theorem a74 : Q 592 [0x222000,0x1310191315205ec,0x18a824be00820150,0x48c18a02241a15a2,0xda39a8279253537f,0x47b100440005a8cf,0x8040191315228315,0xa4fa0910844834,0x5b42b47350475994,0xd4dfd1ec4100644c,0x5400044000002a09,0x1080561f48358bf4,0x73503f24a68568f6,0x2220f4400002080,0xc89ea902f60c54,0x12572704cc0aa022,0x41a2da39a15a81b9,0xa53565f47b019100,0x8202704cc0aa0,0x85817b062a092788,0x9068b68e6a31e856,0x694d4dfd1ee498c9,0x2492c024922b2492,0x590c60d12492c128,0xae04161f08302b02,0xb073102f5994c1ed,0x28624920828a2f51,0x396862f56862f724,0x101247c83c5bc73d,0x1734a7a6ff8578f,0x69429449205a31c2,0x4a2ac7e5a14b4317,0xb905320f16f1cf40,0x3d6653d37fc2bc7b] := by decide +kernel
theorem a75 : Q 600 [0x20820c0c181c,0xed8e090c1819208,0x20820832870410d8,0x3cc47b82090c10d8,0x24380920821b21e0,0xc121c93f824e21c9,0xe4c6831596cc67b3,0x19ccc62b31c15d66,0x5392496492d911df,0x2498c8ac93100493,0xef4200649dc20c16,0xc0ac1cc471c0ad66,0x5307b926324924b0,0x9248ac924964318,0x344924b04a2b8104,0x6c20c0ac0ac1cc46,0xfd665307b0476083,0x2770412182090c10,0x40643c18303924f0,0x4104106060c0e074,0x6714104104104060,0xfb11ce0830304060,0xc0e022822e11c5f7,0xd8dfa831596fd3df,0xa73f636eb329c98c,0x9202e446fcaf7e10,0x324de000640c20c,0x16c1cc46bc0ac0ad,0x665307b92492c924,0xc6454012498c9049,0xf7a1000420c0ac0a,0xc1cc469c0ad66530,0x7b01900002027202,0xc50499c484348345,0xb473519f42b34a68,0x568f608208243040,0x60372b9208208208,0x21b079064de0c46b,0x82090c10d8243809,0x2093887279926724,0xc6831596cc67b319,0xccc7197318ad6653] := by decide +kernel
theorem a76 : Q 608 [0x410,0xd820820c0c101830,0x380820830381d0ff,0x20ca9c104760c0c,0x1018edb60c0e4a7c,0x104104060fb125f8,0x1d847dee27bc5078,0x8ac565bc4e78c29d,0x66539248ac92498c,0x924b003252f24e52,0x3f2492c928c24a2b,0x81020c513c16c0ac,0x1cc427d665307b8a,0x493c010167df1bb,0x5accb62b89c25d67,0x330000c8502f6201,0x1100184100a82460,0xc5011587d20d16d1,0xcd41fc929a15a3dc,0x922b2492496a43e4,0x924c64c645421249,0x2c00c947cfbd0810,0x60b60560e6288e20,0xeeb32983d823b041,0x94782090c104860c,0xc10190f060c0e49,0x5c10410418183038,0x1d19c50410410410,0x183ec483820c0c10,0x18303808a08b8471,0x7df66dfea0c565bf,0x4f7e9cfd837acca7,0x24b2492592490168,0xff9263003250f263,0x24b5efc204018030,0x8305b07314471067,0x2b5994c1ec04441,0xe882500002001913,0xd914127f2704cc12,0xa02421a41a2da39a,0x15a82f9a5342b47b] := by decide +kernel
theorem a77 : Q 616 [0x1018203048608,0xc10186f06080d52,0x80c10180c104104,0x1018281041041040,0x60c0083011418a83,0x2b4e5b5cb5b794f7,0xe9ce515da5392492,0x58249249248e9324,0x9649649461098481,0x46c20c16c0ac1cc,0x4afcd2983d880080,0x3226322000100020,0xa2015048c18a022b,0xfa41a2da39a95b9,0x25342b47b924967b,0x25117b0493186396,0x888081d8bd827a1d,0x92af619dcf43b3d1,0x10e5062b2df273e6,0x55fc94c5737fe4f6,0xcbcd995fb2eaed99,0x5bcabd9a59a516c8,0xcdf79355b2eb2db2,0x5b34b34bcd919aad,0x57e353fa51e964d6,0xbb55d39c9650755d,0x2ee0e945bae97497,0x7325e8e945d28b04,0x360821b06060ca5c,0x10476082031db6c1,0x81c92f8208303041,0x418182030607010,0x41060703a1fe0410,0x4101838c49fe076b,0x5f638c6f13de2831,0x596f139e30bf5994,0xe456492492c00c95,0x3c93949bc9259259,0x25180303728ae040,0x83144f05b02b0731,0xb75994c1ec04400,0x4c40644c64504a7,0xc010418815048c18,0xa0241da41a15a2da,0x39a857925342b47b] := by decide +kernel
theorem a78 : Q 624 [0x45168b6d1,0x45d79a3abcd18518,0x51688cd179345175,0x1d516dc28c28b75b,0x2ca8cd70a30a2d1b,0x192dd8518516ecee,0x166145eb5385170a,0x2d97db3cb2ed6d96,0xd84eb6cd2cd28b64,0x66f3c9f2cbac92d9,0xa59a5e6c8cf96526,0x93a59a577cd8c26e,0xccbe976945bae976,0x97984ea74a2e945a,0x30b45185a2cbedd8,0x5870b6e161a30aed,0x119aed14643e8ea8,0xc28ad1e1973a2336,0x7986d85185768d8c,0x27cc3c817ed96fa3,0x23875a33ea8bf1c2,0x8b85168a28c2d190,0xba34f74614567f0c,0x2d1655709ad36f0a,0x30a33e765f6ab858,0x66b86568a33e785c,0xb5e9eeab85102bc3,0xb46166185b30c2e,0x170c320f84270eac,0x38758566faf4e175,0xd26bd547ab0e1d61,0xd5e70c2d266bd586,0x6bd4d604f51f4e19,0xabea1309f4e99deb,0x2ba7561b0f561b0d,0x248092c49409d112,0xa4ec15232312b942,0x609a6df9078b79c6,0x6c4f14f4b3f4ce49,0x24564924922a4c92,0x5925915270909020,0x9b784182d8718898,0x9639a53133128540,0xc13a100ab2330a80,0x990a5087a150eec4,0x4a910aa099086a42,0x95b5d735d5ded59,0xdbdb05c4ed59db33] := by decide +kernel
theorem a79 : Q 632 [0x8000889889220,0x40a800403209183,0x140411587d20d16d,0x4bfd1cf14d0ad1ee,0x59648f2e32eb2b35,0x397131e32b36b353,0x9713184cc6cd4cc6,0xceacd4f169a0df65,0xb659cdf67be994df,0x737f924967b25117,0xb049218e5a220208,0xbd9289e8764abd86,0x773d0ecf44439418,0xacb7c9cf997bf253,0x15d97f93dc31cc67,0xb319ecc43b319249,0xec58c12491012410,0x442575a6eb4e12db,0xa7374a708add3dcb,0x2c8fe5c65d6566a7,0x2e263c6566d66a72,0xe2630998d9a998d9,0xd59a9e2d341becb6,0xcb39becf7d329bee,0xcbf249888bd9289e,0xc965b2088093d9e8,0x764abd85d73d0ccf,0x445ec104439418ac,0xb7ccbbf939f25315,0xcdff93dc93d92c92,0x92598c822024f64,0xa199e8762f608220,0x63e5066b2df2cbe5,0x97c94cd6e3e7570c,0x322784270eac3875,0x8569faf4e175d26b,0xd547ab0e1d61d5e7,0xc2d266bd5866bd4,0xd606751f4e19abea,0xc30984fa74cef561,0xb0e9a5f6fbd586c3] := by decide +kernel
theorem a80 : Q 640 [0x8a2d16da2,0x8babb475e37a30a3,0xa2d119a2f268a2e,0xa383d51851c1c28b,0x75aad98537f0a30a,0x2d1a7392dd851851,0x6ec8e166145eac38,0x5170a2e2b22aa8ce,0x2b1592580c6048ac,0x562b2450498c9542,0x1d08c56531520424,0x82233d745068d2d,0x1a5a4e72f6cedd1d,0x5c2c386d8427a387,0x5adc2dbd61d57708,0xce5793b6125c3ac3,0xac3a8ae119a4ed05,0xdb8cfd6105aeedaa,0xb84edc1eb482f461,0x391ebaea8b75ea8b,0xd516aaaaab2e28a2,0x8c8d555592fab0aa,0x8c8d597d45d4646a,0xebea323f5767b69a,0xd765b659ce56535,0xdcdfe49259ec9445,0xec12486398888082,0x2f64a27a1d92af61,0x9dcf43b3d110e506,0x6b2df273e78cfc94,0xcd765fe4f6aaaaab,0x257569551b1aaaab,0x298d1e51b1ab298d,0x1751b1aa1331a363,0x31b4d070b2dc2cf6,0xcb39e8ca70bb2fc9,0x26222c64a2632598,0xcf6621d92ac6175c,0xc433319044041163,0x41107506ef1be12,0xdba7374a70cdfdd3,0xd880080322632200,0x1001040a815048c,0x18a022b0fa41a2da,0x39a983925342b47b] := by decide +kernel
theorem a81 : Q 648 [0x103,0x81c0e0703b63c0c0,0x70356070381c0ed8,0xf0394bc0f9703019,0xd5f53ae03c190d5,0x91fbcb21d8cf6d34,0x1d8cb76315b2ce6b,0x329c92492c124924,0x91d26492c92c928c,0x2424082361060b60,0x560e6263e694c1ee,0x48ac920924964923,0xb22b24b220209001,0x46c20c4c5c16c0a,0xc1cd14c1ee070381,0xdc5e070381ca3e07,0x63f81c0e06034daa,0x634e7c0ee2f0301c,0xcbd36ad8cc60381a,0xb03b1fa6da6839f3,0x96e7ce2b9f39ed96,0x735994e18e633d98,0xcf6621d98c93d922,0xc609248809208221,0x2bad375a7096dd39,0xba538456e9ee4927,0xb15425122b0c7248,0x8093d8acf7191cf5,0x521d08c954137b04,0x2189ceec565be661,0xfc9cf9a23da53e4f,0x6030180c07287018,0x6e65e03cd80c0603,0xda6e5e538e1b4dc,0xa9bcda6e5b1f2d34,0x1eccb7b33db2ce7b,0x315acca6aaaaab27,0xf569551b1aaaab29,0x8d1e51b1ab298d17,0x4266369a0e165b85,0x9ed9673d194e162b] := by decide +kernel
theorem a82 : R 656 7 (p [0x2632592cc67,0xb250ccc6498c9049,0x4404116304110f5,0xd65ba83b4b6eb2dd,0x29dae37757249318,0xa8b04927b1592fb2,0x38a8bec103724962,0xa49220a2aa20ba8a,0xc8462a23a837689e,0xe32dbb137664e132,0x9bb3381c0e070301,0xc0d581c0e072a781,0xf2e060321abea79c,0x78321ab23f79643,0xb19eda683b196ec6,0x2b659cd665355555,0x597145155594fab0,0xab2fa8ba8c8d5d7d,0x4647eaecf6d341ae,0xcb6cb39caca6bb15,0xb2f367965d5db2db,0x9f19d9a59a516c8,0xcde79355b2eb2db2,0x5b34b34bcd919f2c,0xda9dfa59a577cd39,0xc26ed2ee0e945bae,0x97697984f474a2e9,0x45c31c8a98c67159,0xec863825024962b1,0xd922024c64aa10e8,0x462b3d8a90213041,0x399eb9af77cd2f9a,0x5f273b668fc9ee19,0x5c36c3af4e1d5e70,0xb6f58755dc23395e,0x4cd7092e1d616deb,0xeac384660bb4176,0xe33f58416bbb69ce,0x13b75a416e309cef,0x5d7545baf545ea8b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40))))))) (A (A (A (A (A (s a41) (s a42)) (A (s a43) (A (s a44) (s a45)))) (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50))))) (A (A (A (s a51) (s a52)) (A (s a53) (A (s a54) (s a55)))) (A (A (s a56) (A (s a57) (s a58))) (A (s a59) (A (s a60) (s a61)))))) (A (A (A (A (s a62) (s a63)) (A (s a64) (A (s a65) (s a66)))) (A (A (s a67) (s a68)) (A (s a69) (A (s a70) (s a71))))) (A (A (A (s a72) (s a73)) (A (s a74) (A (s a75) (s a76)))) (A (A (s a77) (A (s a78) (s a79))) (A (s a80) (A (s a81) (s a82))))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk B p11u2d2 p11u2d3 663 11
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem a0 : Q 0 [0x31531f131e3ea9cf,0x8faa73e3ca9cf8bb,0x8abee63c7dc467e8,0x3f8d38bb3bc4c76,0x3c4c78f29374c74f,0xb2309faec8fdada9,0xfed3b5b8d747adad,0x2f5b65aa7ec7fd6d,0x88f965f65c5d728c,0xf595996597de9cb8,0xbae77939467acee5,0x6656da8f1c6a728c,0xc176b32faa63cb23,0x9faecbabaf16f35,0xd9de6b83dcfb6a9b,0xb4fef359f4ca6f33,0xda8fd31fa63e9fa6,0x39dfb2305fbcfb43,0xf687ed0f67eecd46,0x6b55fa63539cc763,0x598f93198e76a73,0xadfe63539c26a739,0x8f931aa9e0b9daa9,0xff35d9ee7db5a3da,0x7f5a3d76f5a3d66a,0xf794d68f3dc96492,0x592c51c92e2338ae,0xc6092596492c5741,0x2492c572b4480b98,0xc971a9c56519e05a,0xb433258638a9b04d,0x286d9559d95d9d9e,0xdb37354dce6cacd4,0x65364f73d92431c9,0xe98fa7259e98ec73,0x124c704924b2bae7,0xb3126092c90172d9,0x439888c4624f67a4,0xc1259efacefcf659,0x1924b26d0ec949f4,0x87cc6f9767c565be,0x5a7fe4017e566aaf,0x94f93dcaeb965971,0x9dcb8bae77939467,0xacee5665965f65d6,0x519b32c8f1c71a9c,0xa33519ad997d677e,0x59192fd765d5878b,0xad945e2ebd7179c6,0xde7bb1596d967379,0x801ea7b94de67b8a,0x3924a1c86392cc68,0x6abbc945a1c12492,0x2e4b31928b04863,0x96630c62e05890c7,0x2536093131d4e18e,0x5918a0bd48e64a2e,0x29b55aacff341aad,0x74f55af8eabb9aad,0x664b29aacf78a98f,0x898f1f54e7c7d75a,0x9ceb7fe23309a9cf,0x8bb898f1f71f59df,0xc4664bc5dc4c7898,0xea78d8d2693e7109,0xfb6377d9184fa7ec,0xedd45faeb09fb5b5,0x3fda6837196eb713,0xad800ea9f94eb733] := by decide +kernel
theorem a1 : Q 8 [0x2b23555555b,0x1abed8d5a40c7551,0x555f755555519c8d,0x717a554646ac8d55,0x68743029c077455a,0x552592dd91e0d574,0x1f95771b5daeae2,0xb589d76befab8ece,0x7acd5575dae6ea94,0x92a6d95a849b56e5,0x6e4c605fa5726525,0x4a849a525687a948,0xd6a1118b900dfb94,0x63cb53a80aea9d4e,0xa027a56991924924,0xb27d26921ea76a5d,0x9de94171b05eec56,0x5b05b2d55f6582ca,0x60b02dc16b9bab23,0x555555b1abed8d5e,0x40af551555f75555,0x5519fb2356955554,0xc78f2033a2ad2a84,0xfd76478355d9dcab,0xb6f5d7683777cb6b,0xbd5d6d96d5794d76,0xe1785580022ab858,0x442ac255a5c8550f,0x4008844014e305c8,0x5572022390104d26,0x8605845730aec2bc,0xc8cd0b91ea4655ce,0x4e894d6a7fb4d066,0xb5d1cd6cb35b2d5b,0x763fcd6e335ae6e0,0x9f01525c8c2a009,0x703935c2c3a6aac2,0xa184008f18854010,0xe000fe1562301dc2,0x1bc2019c049fb23,0x1caa3337d3714937,0x676151ca4eb63935,0x266a09a4d0493b40,0x471c9a9334d49da9,0x269c6a7fb4d06adb,0xab4eadbb0ceadbaa,0x6eadbaa6eadbab4e,0xadbae6f0b0e1b610,0x9e8e1d6b70eabb53,0x9d6178467ac202fc,0x24b875015e1d404f,0x8467ac293b417680,0x8e0b5dda01feb084,0xc273b09f4c273b09,0xd3aeaa67ea8bd5d7,0xd353fda76b71ae8e,0xa9fc4fa6aa3f4c03,0x7e9ccc3a001c80cf,0x2f308ae4209d1880,0x1145164843174027,0x4e8c5d531c00c8b5,0x8d3a13a2864843d,0x7401f4e8f5d531c9,0x25936a847aec8d3b,0xa2c7aea98e4fa43,0xb6376aeaeb2bac4f,0x6c4ed00bd55f555e,0xd99dab2baa335551,0x9aaaab2bad545d6a,0xa2aab9ead8d5c551,0x9c2a8cd5571009d5,0x8554466acb2a2ab4,0x55d7144678a2e368,0xb99a2db4715ac4ec,0xb89ab7eaaba2d657] := by decide +kernel
theorem a2 : Q 16 [0x46b49135a2d,0x22ad58d6b2ad65ad,0x4ea6522ad4235810,0xf59020fad4ab35d4,0xceb6145a675b0a2d,0x72cd4f02d6a41796,0xb5726a4d1a93b76d,0x6eb546ab3bd9e835,0x1ae7ea3a5ab6e735,0x1ae7ea33da8d95f5,0x555646a8cfd91ab4,0xaa8c8d5555564763,0xc9aa33f6c6aaac0b,0xf551555f756c6a8c,0xcc78aac09f455a58,0x6ac8c27ebb23c1ba,0xa63cabb41aed5df7,0x1ae8ebb65d6d96ad,0x3b1febb5cde2b22a,0xac55555de2b28702,0xae0903540ef922b1,0x58ac562b140ac8ac,0x56400097122aad8e,0x2aa8ce18e62390c8,0x4640d557dd5b1536,0x54060c71153fd14,0x1a2ba3a2e34596ab,0x65ab4ec7fa2b9b85,0x58f42ac721155c2c,0x3becec2ac7a95f51,0xac7bc81ce0044222,0x9182e42ab9011088,0x92e42a86d422b98,0x57615e646485c8f5,0x22435ce4e831cb83,0x35b16e0b419ad747,0x35b2cd6cb05b1fe6,0xb719ad73755fa630,0x35fd7598c0c7f79f,0x4d605ffbc815fed0,0xf67ea98f43f55743,0x35aad5743e6b663a,0x99ad4e761ac2e635,0x39f9319ad4e731f2,0xa73d6f9539cc66b5,0x581fed341b8d7475,0xa3d96b47b2d68f63,0xfdc6bf7ad1eb9bc0,0xd5f781c0e070357d,0xd85771de063b57dd,0x4cf81fa07bc0e06a,0xfbc0e06077c0e06a,0xfbb0af031da99f03,0xf40e781c0e070381,0xab9e3b57de06cc0e,0x7032186fd023d98,0x1ea3b9181bf2371c,0x8d06e35d1e46cb9d,0xb2d5a763fe2b248a,0xc562aa8ce2b15815,0x70481c5558ac562b,0x140ac8aab638ac80,0x10e24555b1c5551,0x9c31cc472016118a,0xa017e2a6c0a80c18,0xe22a7fa28344b68b,0x8d165aad96ad394d,0x15cdd591aaaaaac8,0xec7935467ed8d544,0xd755155557d5647,0x4aa8ab2356c6a8ce,0x878a203fa2afaa63,0xab23a404f56468a2,0xd59192fd7557655d,0xc6d76831596d7606,0x7ab8e735994d767b] := by decide +kernel
theorem a3 : Q 24 [0x2,0x18e490c7318aca33,0x8ac5609609286639,0x43941478ac880915,0x863900e448a98ec7,0xc78d4e18e62391c,0x87662118a9a63318,0x822ae36b1fa0d565,0xb558ad56b3559ccd,0x6aabaacf73131cee,0x633d92456519c562,0xb04b04943a1a98f1,0x5c46728731568743,0xb3194331ca1c5644,0x48aca1c8008118a,0x8b43f4412d8dac7e,0xd358fed6b1fae8eb,0x1facd63f39daaaba,0xc7e7bc677882bf8f,0xb23a9e4f119fb63c,0x4157053f1771a182,0x8f43f71759ad5633,0x77175d0ec74304fe,0x8789ad56ee3ea98f,0xececd6c355d6dd45,0xfb2325faefaefa2b,0x8dab8f6b1596d5c7,0x4dd5c739acca6ae,0x39ed5a9254c32b50,0xeb56656e7104bd63,0x9248d6a12454ab95,0x577c91ad1af2c957,0xb9463cb6aa9269a1,0x924b27dc4ed9dde8,0xae36b63dad6c72da,0xd8eb3557ce6b63aa,0xaeb63824eb63ad2e,0x637dfa63f4c7b3f4,0xc6abbfbca9cfef3e,0x98fda1fb43f54c7a,0x59e686633198cc7c,0x98f931f263e4c7cb,0xba37f7dcbfb5ad1e,0xfa3ad1f135a3df57,0xd1b97eb47cce1779,0x76d77561bb6ba08b,0xdac375d6ab74d6ab,0xd6135aacd6c355ec,0xede75adf3ca9cf5b,0xb79b6b7ccef5a756,0x1d2fb671d06a7b96,0xd58739ab0e5353dd,0x50f561cf6ac3acaf,0xb5db0a0bc2db8587,0x961e445c2eba1d89,0xd91645d08bae845c,0x2e043c587722e175,0xc6b27124b25d2692,0x18a28ba8ba8b08ba,0xbaeb17585162eaec,0xec271b09eed6572d,0xaabe730994c2608f,0x84cf613595d519aa,0xa8cd55559646aa20,0x8baa8aaae7aaae2a,0x8ce155557191ab0a,0xa88cf06acb2a2083,0xa2aeb8a233c516de,0xba2cf68b69bbbe5b,0x799cdaaf29a2dc2f] := by decide +kernel
theorem a4 : Q 32 [0x292c5345254,0x62926b1498556c31,0x5124524262ea68a4,0x8a48a4aa3e2a248a,0x484c5519a29a6a4c,0xd84d44d05a6c9779,0x2492426484c27d32,0x42649213242613e9,0x93092c9213851648,0x4d975a4d4ff69a0d,0x5b75d1d26a93a4d5,0x474982fe93d5a4dc,0x782b7d817b5370a6,0xbc2aaf0a8d0e1795,0x1760abf6a6e170b8,0x55e1f2a2e1427816,0x284f02c54426bbca,0x82c666e34d499a89,0xaa9a0b4d8b898c51,0x451454459496a7fb,0x38e8325d2d5b72d9,0x2d52725aa8e4b05d,0xc973325854e135a1,0xc269357bc2693561,0xc26930a7d68f0a5c,0x27d34984d26a9f84,0xc28f54fc28709fd6,0x1f557c26aafac3ea,0xaf84eeb0f84de930,0x9aabe2b587dc6adb,0x92d5b756dc26756d,0xc25f56dc2574992d,0x5b771ab6eb73a4f4,0x7a349a4d26a9faa7,0xe2b49a4d26a9faa7,0xeb3fa4d53f49aa7e,0x9354fd26a9f849e1,0x23847e11b845e113,0x843fd3085c20fe98,0x40e0ffaa7e2b07df,0x260f783ce0ef83ae,0xe7a9ee0e3837e0d,0xb835e0d38ac19f5b,0xdc19757bc18f061e,0xf60bf82ee0b78ac1,0x675b9d53f54fd97f,0x72fd53f54fd53f15,0xaeeea9faa7ea9fac,0xfebcbaa7ea6faa7e,0xa6f98fdf67788cfd,0xc6d75dc68663f647,0x53c9e233f6c78aac,0x12f75dc7c663b1e3,0x5331e2abe5dc5d45,0xfb2309cedf6efaef,0xb5bb5ab8eaef8acb,0x75b59d6ce6b3555e,0xb6b4bca1c98fb15a,0x1aaef15943815704,0x31c90c73180afc56,0x44048ac31c807224,0x54c763863c6a70c7,0x311c8e43b3108c54,0xd3198c411571b69d,0xad565b558ad56b35,0x59ccd6aabaad6970,0xab128558e422ab85,0x8765758558f5632a,0x358e4000ab8440c9,0x72314022390125c8,0x31a0a108926331ae,0x47a82c9d1e9ad567,0x69dacd65b35accd6,0x7351aaae6b159ad6,0x979659414f95d663,0xf5994d6097caccb2,0xece5d9d0fd66535a,0xad995979cb53e6b6,0xabb9ad4e731f2636,0x7135aada76b593cb,0x6b27acd68f39ac9e,0xaab8ad50f593d697] := by decide +kernel
theorem a5 : Q 40 [0x1a24,0x3926926a8c937d64,0xea6aac9359a1bec9,0xf4d24d244623f926,0xfac46a311922358d,0xc4729a49a93b4d35,0x26930d9cd64d49a4,0xc2c734d34c66334d,0x35266a4c9623b9ac,0xa4d766a4c961679a,0x13342669a6b2698d,0xc6a7fb4d06adb96d,0x5b7549d5b771ab6e,0x5356dc19756df566,0xaf3e49a49aa324d3,0x5926fac9d4d8686c,0x3269349349119223,0x24df592a311aa3e2,0x344d24d34d49a4c4,0x3736136d49857e69,0xa698cc66a4cd0998,0xde669a69a6c2935d,0x9a0b09cacd099a13,0x3613416b97a9fed3,0x41ab6e5b56de26ad,0xb94d5b771ab6e0c7,0xab6f333446f24d05,0x92fa64ea6e6c934d,0x649a233aac45f242,0x66db43115c974d24,0x46a325466889e488,0xc911888e492c4621,0xf88d56692692cd05,0x9a9309f4cd059a93,0x34d49a4c43736d49,0x869e6f269a6a4cc6,0x69a6a4cd499b69b6,0xdcd567f9a0d5b756,0x9d5b7a5ab6f1356d,0xd5a756dc18756de6,0x6217884e20f882e2,0x784c4070ffc3f70,0xfbc3e70987be1eb8,0x4c3cf0f1c3bf2587,0x6e1d7874e1cf92c3,0x970e3c3870dfc377,0x49a4ea6930dbd269,0x30d9d26937986be9,0x349a4d269349a4dc,0x6a7fb4d06ad3aa8e,0xe3a5aa6ea9384cf7,0xb623f566af3e49a4,0x9aa324d35926c2ab,0x61921337d64ea692,0x692232446488d51f,0x11a26fac46a33493,0x4d34d49a4c35f352,0x6930c7cd34de7934,0xd34d3613526684cd,0x9ae5ea7fb4d06ad,0xb96d5b789ab6e535,0x6dc25f56ddc6adbc,0xcd185a28a2cbedd8,0x5874c2bb44670a28,0xa21aba3eb4615da2,0x3385167986d79869,0xf0a293e61e6105c2,0x8b65d6c38db4d06c,0x32db2ce6b329b0c5,0x6c33d9a1a392682c,0x97d3275373649a6b,0x24d55926a3430cfc,0x954d2446a3254668,0x66e488c91192230c,0xbc46a9a49a4b3416,0x684cd49a4c327342,0x6682cd499a6a4cd4,0x99a9349863e69a6f,0x26334d34d3513657,0x1a9fed341ab6f4b5,0x6de96adbaa4eadba,0xa8eadb84aeadbead,0x50c5d55466187e4d,0x519aa183ab285fea,0xa217baa8aaa85dea,0x8cd50b9d50b7d50b,0x5d545549859fcd4e,0xd95f35b4516a8cd2,0x6163f36857fca2aa,0x4f945546571a9fed,0x341d2e96e3a5aa6e,0xa93ab4eaa3b11fab] := by decide +kernel
theorem a6 : Q 48 [0x1,0x42628ade2920b149,0x9da2b38ba93c8a4,0x8abe63155c5c4914,0x4628aa3a58648a49,0x2c5c496a63922d22,0x311fc511fac462a7,0x88c461cf88c35711,0x85be48a4fae92492,0xc925924b258a8e49,0x2c9628f93e92d4c7,0x2426484c9249749f,0x5c6a7faabe837196,0xd55f89aabe29faab,0xe53557c1cf557e66,0x284c55b7c5241629,0x368a484f914dc5d4,0x9d4c62978b092288,0xc524517555924b16,0x125b0c91446288c4,0x622388fd623149c4,0x7eb1185ae48a4d34,0x32496484c97d3249,0x24964924b258a3e4,0xea1395921324264e,0xa4eab97aaceaafda,0xee65b557e26aaf94,0xd55f145d55f071d5,0x5f99ed417d3daed7,0x1385a70aee151f45,0xfca8b8949e518a4,0xbda8a13da9385c2e,0xaab1547951713892,0x4964a24aa2e1547e,0xa98e28a28a2a22ca,0xe353fd61f569d61f,0x41aabe5b587e26b0,0xfaa8eb0f837eb0fc,0xcc5098ab6f8a482c,0x526d149547f9141c,0x50592133189fe2ea,0x48a2314914914551,0x92c4a7245118a231,0x1872e23547c46197,0x88fd62313dc9149a,0x692492492496492c,0x90992135cbd4ff55,0x7d06e32daabf1355,0x7ca6aaf84eeaaf89,0xdeaafccd787139c1,0x6bc3a9deb1b89be0,0xb547c4d705aa3ebb,0x133c4c7058cd51f5,0x3bd7875192d464b5,0x192d46b1ba8d51f1,0xfc38f547d76bc3d,0x8d51f5e1c964b259,0x2c964b25a2c96eb1,0x5c6da6831596d967,0x35994c4bf12dd657,0x3ded417d3daed72a,0x2f85a70aee151f44,0xafca8b84693ca314,0x97b51427946284f6,0xa23c292f0a4bc2a8,0xc962538b84784623,0xe1c46888d5170ac,0xb228a28a2a22cae3,0x53fd61f69ac3ee57,0xb8cb6b0fc4d61f29,0xac3e137ac3f33142,0x629a2920b149b452,0x61e5862a248a484c,0x5d4d149149149258,0xa88ba90cd14d3437,0xf36135124524262a,0x4c97792490992132,0x426492484c909930,0x921365d6484e1459,0x21365d69353fd55f,0x41b11e5b49c4d265,0x349836e9399a4d88,0xfdaebd3daed71385,0xa70aee151f449fca,0x8ba12527b51427b5,0x17509892fb517509,0x891f95d46623c2d3,0x85c2a8f2a2ea4327,0x12486ee4a24aa2e1,0x71a18ba8a2ea28ba,0xa23316509c6c26d3,0x587db471596c2713,0x994c260d784d737] := by decide +kernel
theorem a7 : Q 56 [0x52,0x58be9ab438a13252,0x62fa4a4c5f45d7d9,0xd9293142668a48a4,0x8a4aa3e2a2484c55,0x19229a29a687be6c,0x26a26facd17dc914,0x9e79249249261242,0x6484c90984c5ef49,0xa9fed341b8cb6938,0x9a4ca6930a7d26e3,0x49ccd185a2bb4616,0x8aed97dbb3b85870,0xcee161a2bb451157,0xd1d51857688ce145,0x9e61b615da363851,0x9f30f30eb0a2d9a,0x9bad5ff61a9fed34,0x1b0cb6cb39f4ca6c,0x315b0cf62d3fa63f,0x4c7ef2283fa257a4,0xc4fff79f687ed0e8,0x61ebaad87430cfd7,0x2f179d574331a9ce,0xa73f263e4c7cd6cc,0x6a73a4d262efb4d0,0x6e32dad1f135a3ca,0x6b47852ee371ad1f,0x33858b1e2abcec52,0xf143d862638baec3,0x127df6a63b0c4576,0x1c2d870b539d4e7a,0xda9cf5b539d86fb1,0x73da6831596d9673,0x5994c562b595cf62,0x92c5345099293149,0x498a4c293618a88b,0xa84cd14914914954,0x7c5449149098ba9a,0x29a6879e6c26a248,0xa484c50592ef2492,0x484c909924921324,0x264c24b2484e1459,0x21365d69353fda68,0x37196d27134994d2,0x6103a4e669371e05,0xed4949ed4509ed45,0x9ed454426bbcaea,0x33c0bc4e6f0a13c2,0x84f0a884d7795175,0x99385c2e154efca,0x8ba127124878e4a2,0x4aa2e171f4517514,0x515117595b613171,0xc26e369aecee35d1,0xc26a9384d5470983,0xfe13745cd16fcd34,0x937364ea68b6e49a,0x2d7926a22d3c2c95,0x4d2446a315dc4648,0x8c911af0e2354d11,0x9a69a6876e227875,0xe6a26aa19b85ce69,0xa6facd167c17a337,0xd668b2e0bd19a8fa,0xd766aa0bd19a1334,0x16698cc669a69a6a,0x26cae353fda68371,0x96dc6e354de26ad3,0x94c27f077d88f99e,0xd417d3daed71385a,0x70aee151f458fca8,0xb855192c587da8a1,0x3ca315461315ff2a,0xa3198a13da88d462,0xbb8b85c2a8f2a2e2,0x492490e9c9449545,0xc2d0fd1451451511,0x6515c6d61f69ac3f,0x6b15ae8eb0fc4d61,0xf29ac3e0ebac3e7b] := by decide +kernel
theorem a8 : Q 64 [0x16ff509ea13d42,0x6273ea3309eac038,0xc8e4b159f5258a6f,0xa92e1627f898fa8c,0xc960b18fc48705af,0x3e237884ebcfc2c3,0x470c5c9615b84e76,0xfb0984c261309a2c,0x26eb69a0dc6aefb8,0xcb6a9bc4d5a72985,0x4e123b11f332527b,0x51427b51427b5175,0x98c6f95d466284f,0x6bb5d49c2d385770,0xa8fabbca8b8dc2e1,0x70a0bca8b89c4922,0xf92892a8b85c7d1,0x4514515116509b4c,0x26a7f92da62b2d84,0xe26132984c23f09c,0xccd601c9275099ab,0x43926ad0e49a8ad0,0xf0b255349cd9a49b,0x9b25462b792b6f92,0xb6faf0ea8baa6926,0x9a69a203e6c3ff35,0x1355cd860e69a6fa,0xcd059beb3563705e,0x8cd47d6bb355058c,0xcd099a0b34c66334,0xd34d3513655a1d4f,0xf69a0dc65b5a1dc6,0xa9bc4d68729ad0e1,0x1bad0f33c317ed45,0x9ed4509ed454426,0xbbcaea331427b5c3,0x13e275098a13c284,0xf0a884d779514278,0x9c2e170aa77e545c,0x4e2490fdc9449545,0xc2e3e8a28a28a88b,0x284dc61371b4d06e,0x3693c26a9384d547,0x9845e13d58a4b16,0x93568714262eb492,0x9316925949bec5c6,0x9759293142668a48,0xa484c5d4914958dc,0x594914d14df58a0b,0x34d0fbcd64d94914,0x9f4c6492484c9f42,0x73b25909aec9f427,0x3b2426484c2630f9,0x2492c93ea4d4ff69,0xa0dc65b49c4d26e3,0x4994d26113a4e662,0xdbd20ba5262b3d20,0xba41626fd32305d2,0xa3a572f25a8cd61f,0x3a8df66b0bfd466b,0xb6c75b05da93539e,0xd539d26fb539c5ff,0xb54e749a4c617058,0x2c16f305a9ced341,0xb8cb6af7c4dc6bb7,0xabde5357bc21f57b,0xe66292c574d5a1c5,0x9929315d1757498,0x526c316176764a4c,0x5099a29229229213,0x15464aa3e2a248a6,0x8a69a2339beb3460,0xf36135124524c663,0x2426484cc6f32492,0x4926109aec9d4272,0xb2426484c9849d52,0x6ab3b4d06e32da4e,0x269329a4dc693085,0xd273316bdde5db5d,0x498a6eeda26bbaeb,0xb5d55ba6b5588beb,0x978c0e6b61aac2f7,0x35aaf9adaaee9353,0x9f9addbcdbca4d86,0xa738bffca9ce9349,0xdb5be54e769a0dc6,0x5b561e26ac394dc6,0xbf7ab0e107ab0f33] := by decide +kernel
theorem a9 : Q 72 [0x55,0xd6ac8d5565571d9a,0xa33baa8ab2ecd591,0xe33b9766cbee5d9c,0xaae32b2ab4557758,0x1cd6aa2ab30bf599,0x560767d671d7575e,0x3e96bc796d78f5f7,0xd64f575d73f535d7,0x8f99cb0b95d72ca3,0x43caccb0c2e5665a,0x1bee86a63b2fb95d,0x70b0d185d0e86ccb,0xa2cecd59f55cb0c,0x2e86aba1b38c2cb3,0x8ebabac9f4b593cb,0x6cdfafbeb27a9aea,0xdfaa1eb27ccd519a,0xaa8cd519aaacaeb5,0x5185aa8aaaaa33c5,0x58554556e1d5b1aa,0x3395d6a8cd15daa3,0x34516a8ce5951e51,0x542afc5155195171,0xb45a0d16b2bc2cb6,0xcdf9cd73f29a2cf7,0x3193198c92592557,0x67150343c1263319,0x22aa8cc5822b3d98,0xc97d75c571198197,0xe63249650c08c620,0x31608a8abc38bc84,0x62a23b1b75757769,0x6b1f96dd5f7dd19f,0xd73f29bb3350a50a,0x852c33baccac8e30,0xb4ae4a150a42a4ac,0xb96199d43b550e47,0x55da56119e592af2,0x28c7a11d8a855e1c,0x5c72db23a5d637ae,0xef5a5ad8e5b66fce,0x7aa9afa8cdfacce5,0xd9cb2cb8ecf1c5d7,0x28cd97dcaccb2cbe,0xcb8bae5198ccf2b3,0x2e38d4f1a9cb6366,0xd66509facfadc3b2,0xbbf676ca2e591b3e,0xbee36ce3a0df65ba,0xd9cdf6b2bae7e537,0xd9ed185a28a2cbed,0x185f70c2bb44670a,0x28a232fa3aa30aed,0x119c28b3cc36aee1,0x5da3638576884f98,0x577ccee1e61d7c70,0xa2d975b0e36ce3ae,0xaec3589d9bf89f4d,0x55761adaec399ed7,0x535807c3138a4bda,0x8a4bda8a892e1795,0xd466292f02cdc2e1,0x70abc3e545c6e6f0,0xcae284f6a284f6a2,0xa2135de575198a13,0xd4ea3279b8d3442f,0x351355170b898c51,0x451454459496c5bb,0x4d064b71b8cb64b8,0x992ca64b093c9733] := by decide +kernel
theorem a10 : Q 80 [0x168ecf4,0xda3afd20b1d5c260,0xb1d3e9058e8f482e,0x91cfe91cdc960b1c,0xbc7271c7c717a416,0x387a4edb182c707b,0x5261b3da0b4982e5,0x61a7da0bb4160bb9,0xaacff3b5b9ceba7a,0xa6ebe3dcee6b359b,0x2beb4b85581caaeb,0x61d12aadd6251c84,0xab0a8610037f8744,0xa28606f7023250dd,0xe101cf23738979a9,0xae6d1b7c72ad1c9b,0xca4f46255cb35312,0x9bcdab9b50352611,0xa91ad4ff69a0cd6a,0x9b9ad5a735d2d5b7,0x899ad5a735ead97d,0xb2ebedd75945d3a3,0x6696696556cbaf36,0x46d766979b34b293,0xe6979f34caf9a5d7,0x9d2f3e6909d34e8e,0x36d341ab0ea6be8d,0x9ef659cf462bd19e,0xed1b3e9b587482c6,0xc7a416fba5e60b1a,0xfe905d26ba46b735,0xa8c6afa416353d20,0xb35a4ed05e8ed498,0x86f682c34fb41693,0x582f460b05aa0eb,0xaffced6af7f6d60f,0x89abdeb357bd6d75,0x7be66cb234fb34b3,0xab0d9a59a586cbad,0x56aba59d616766ac,0xf9ad9d586ab35aac,0xd6c355a9cf4bedda,0x5f6ecedf6b0beb4e,0xac3a5f6d341ab5eb,0x13b2ce6ad7aaaea7,0xbaa1ead79ed5af15,0x874001901945e611,0x434f8413a3100228,0xa2c908229d18baa6,0x380190ab4231880c,0x908229d1ebaa6392,0xa8f936a84229d851,0x63d754c74e84e924,0xbb6376a0d727589e,0xd39da34bacd557b4,0xf768af6bb6142785,0xa70b0bac3c88b85d,0x743b13b22c8b85d7,0x43ab0c5c2e358b0e,0xe7423b2712a8f92e,0x8b85d49258ba8a2e,0xa2ebab0c5845645d,0x61458baf33b09c6c,0x27bb587d627659cc,0x26aab84c68f099ec,0x262b5466a8cd5571,0x56155155519aa335,0x559766aa30b55155,0x5cf9766a8cd185aa,0x339654794466db0a,0xdf145546545aeae8,0xb577d174b8596d9b,0xf5f7d73f535d1733] := by decide +kernel
theorem a11 : Q 88 [0xad4a1,0xa656a159b5895758,0x94f649475ceb7124,0xfd3b9235a851ad08,0xd255cb908c968d78,0xd7ab0d43871f58d6,0xa31abf5aa31a9d73,0x908c4474ab11887e,0x2349e58d78d7add6,0xdcd5675b1f76b63a,0xcd6c7a5aa6e735b1,0xd66b63926eb639ec,0x92f249f9247c917e,0x490f241c8ff23dc8,0xef239c8df235f923,0x3c8c755aac66ab22,0xfd5645baacd6ab20,0x9d566b1e3d563b78,0xe2e3779ade6457aa,0xcd6ab229c38f227c,0x10f01bcd66b15c6f,0xe7bb59a9ae2ba5b2,0xce644bded6573dab,0x5246945a455ab28d,0x66565ad4ea6522ad,0x42358d692aed35d4,0xceb6145a475b0a2d,0x7288cf02d6a41796,0xb572686feb2019f5,0xa927b6b75aa3559d,0x6c741a8d73f51d2e,0xf39a8d73f519ed,0x46caf8779ad8743a,0x2ac8cc2a088f088,0x870a50810fe2555d,0x4c2ae8cc2af9ad87,0x4921dc2ad2aed21b,0xc3a250a85581190c,0xe12ac255da4e2254,0xab446615438784c9,0xad02437708107095,0x68571b5c9fe6b93f,0xcd72759ae4f4b659,0xcd72759ae4eb9b9a,0x42f926e24b215c9c,0x4d213c934d649b6a,0xac84725d368649a4,0x88f12713483f2446,0x41b922320bc46ab1,0x1904e49a49bca4ea,0x66a4dd1e1cdc4d49,0x9bc9b6a4c81f3793,0x5269334d35266f26,0x9a6a4d261939bc9b,0x69a9334db9aacff3,0x41ab6ead3ab6ec33,0xab6ea93ab6e40bab,0x6ead3ab6fabc480f,0xc4807c7d1fff1f5d,0x63fbadff88cc7ef1,0xf9f17711f7f1f47d,0x7c7d677f11992f17,0x7149a4f4693a9a4c,0x6e749a4ddc4964ba,0xdbbe92fa64b7dba8,0xbf646efae353fda6,0x837196d537549c7c,0xf1f1d5a729b11fab,0xe47bf77919bef26e,0x8cf91edddb47af76,0xdd9bb6baab1e9dd1,0x9f23cfba3cbaacd6,0x3c7bb6aad263c3f3,0x53b4707e6d79e8ed,0xe5261b7f36a4edb6,0xe6ab3fcd06ac3acd,0x587a5aa6e73561d6,0x6ac3b2be8d694a6b,0xd9a955aa9c6b275a,0x9dd435921dfd4aad,0x43bb88d6b52af0ed,0xeb235268c7ad66a6,0x8c66f36ea4172bc0,0xb569a9358dd4daf3,0x5ceb573b28d567f9,0xa0d46b351b9ceadb,0x9cd477351acd467b] := by decide +kernel
theorem a12 : Q 96 [0x7,0x21d0af2330aba330,0xef35b0eab43aad0e,0x8e40579198543bc9,0x5fe15a15a13b6894,0x2a1d04db84463840,0x87f27112a7511985,0x5521334a04878e10,0x23d2b4af7b6e7f3,0xdddab3b696a9baa4,0xf6aced667c7204ae,0x95de251cb2573874,0x15be115ae14a100a,0xb64661561911935e,0x12ac32808f112a55,0xb23d38942af92b3c,0x722320bc46934ab3,0x5958e3956855a1cf,0xc2559ad011877e10,0x4ae6ab3ae4fbb5c9,0xd66b93957eb93d2d,0x53739ae4eb35c9cf,0x72956f2ca332abf2,0x728ccaa79712a7e5,0x2a5ca8f9599556ab,0x85e24d3ca6b55bed,0x995576355948f8b3,0xbf2d4cd6c355d6d9,0x45ca331dfe535aad,0x995478b38b388ae3,0x7f3dd950e53f8acb,0x6cb39acca6b2b9ec,0x7202aed8c2a390e8,0xe43a8d614a100ab0,0xa87511184ab081a3,0xef831ae51b18555a,0x6f74edaf3568e55,0xa6a4d3b6bcc72ad1,0xc9a1db841235aace,0xb93a0cd6b335b3de,0x6bb9aa6e7335accd,0x67be4a77e7929bdd,0xe4a6776d297ddb4a,0x5776d7556e8cc99f,0x559ac8bf76d55907,0xfcda3cff368e5e52,0x7daf31a9f9b79113,0xc3afe6d021edb550,0x75d7fe6bb3b3dfdb,0x541d507583e26b35,0x9b4af330ebb5b0e8,0x740559198543a15a,0x14a100ef2523855d,0x199251f8753b6946,0xe1d568742ad98585,0x43a888c2558409c4,0x50d3a88cc2a87770,0x99a50243a708256c,0x6edf9ae4f6bb5676,0xd2d9673b56769eca,0x2f289cd287f1285e,0x766e2507940e4ff9,0x3ee4f79a4f3da4ef,0x93ae6ba4e7938e69,0x37e4db88f126bc9a,0x711e223267c46235,0x5aac95f11916e231,0x188c86711906fe8f,0xae23c446417facef,0x88f9265eb6231e5d,0xd531c47888c73711,0x88ed263c72f11f22,0x31b5c6b71188c461,0xcf88c462301dc464,0xc3887e1c788f911d,0xa23e4462315c6da6,0x8359acc574b659cc,0x97f25dd66b3595cf,0x61de6b61d0e80ab2,0x330a825bc2e42942,0x255592ce1574661,0x57cd6c3a9576d6c3,0xaad0ab128542ac08,0xd56ab257d2ac204e,0x24ca95688cc2a896,0x4a64d68124b2504a,0xe6ab3ae4ea9bae4f,0xbb5c9d66b93d2d55,0xf549d72759ae4e7b] := by decide +kernel
theorem a13 : Q 104 [0x725b,0x3bbc96bee8ced2d3,0xddb4b0f76d74aff2,0xb7dde4a6774a0725,0xbf36483bb6911e42,0x7f368f6fcda3a7f3,0x68d7fcdbce6c3ffe,0x6d025edb5507559f,0xe76b67bfb6a83aa0,0xeb07c4d66b3695e6,0x6390e8579b1855d1,0x9ab43a99b5761d56,0x8747202bcd8c2a1d,0xe55a15a15a04a150,0xe827fc223fc204e2,0x254ea2330aaa4266,0x945a0487ee104adb,0x9db73f9a0ed59db7,0x354dce76aced3da3,0x5a2d5d4a6b75ac79,0xa9ab4d65a7ab4977,0x9ca35ce51ab562a5,0x56a27dd6b52af11e,0xeb237d58eb7175ae,0x71a9eb5975a9702d,0x6b4163a7ae7520bc,0x8d0fbd6375ab9d6a,0xe792d1f651b57ff3,0x41a8d66a3a5aa6e7,0x351dcd46b3519eca,0xd72a7f9919aca5fb,0x49efe5464eb967e4,0xab91dfca8c887358,0xffeab91a8c8479da,0xdfeab531cd63d7ae,0xd6ff55eccd63abaa,0xd4659b9acd7a31b1,0xcd6ab3587ceab35a,0xad4622baad466b2c,0xbcd66bf9a0d66b3b,0x9d2d53739dcd76f5,0x9acd95f3d82c9c3a,0x25e4661574661de6,0xb61d4eda58f8755a,0x1d058b812f3630a8,0x7412ef28c6101285,0x43a0d088e7081388,0x953a88cc2a484c26,0x69409098412b5537,0xb556769a0ed569ed,0x619d26a9bdaad3db,0xab46b52a44d70b50,0xcaeb569acb0f56e5,0x1a31a765ca356a2a,0x5d22ad44e7ac4a7a,0xd6a772347ef5ceb6,0x15da4702d6a417ad,0x58d7eb9c8d119d6,0xb57396d6eb75aa35,0x59fe68351acd474b,0x54dce6a359a8ee6a,0x33dca547caeb94a5,0x7949c7959251e551,0x927f2b32d0c7e797,0x66cecde6b0bcaeba,0x18e8f436616fb519,0x60e6b6655588bf2a,0x8c457a1aae86ce3b,0x351a8fe683593d66,0xb27d2d53739ac9eb,0x3b9dcd64f3da35a4,0x89ad169156ab728d,0x651a4eda9948ab51,0x37eb119eb2d6a559,0xaea675b0a2d23ad8,0x516b94467816b520,0xbcb5ab9343cf596b,0x524f6d6eb546ab3f,0xcd06a359a8e96a9b,0x9cd46b3519ed4773] := by decide +kernel
theorem a14 : Q 112 [0x156022ab8,0x584400ab09569722,0x540175e110290305,0xc8950c0b1ca84721,0xde5736a0685c8c50,0x59323135a9fed341,0x9ad966b589cd7135,0x194cd6e335eac2ac,0x1155c2c2215612,0xad2e4628000ba708,0x8182e46280447219,0xb9b50c0b1ca8472,0x698c2e4c68b4164e,0x8f4d6a7fb4d066b2,0xd9ad966b65a8ca66,0xb719af561d742aab,0x19855d198e5565b3,0x8e51ac162e8d61d4,0x6b1c8942a3905178,0x44978402bc8cc2ae,0x8cc73c94ce1d5682,0x5ab43aad1eba5cf9,0xb88957288cc2aad0,0x99b503442f08246b,0x6affe68335dccd6b,0x335d2d537399ad66,0x6b3df255bba33e4a,0x7774a2776d249ddb,0x5d558ccae7c9ba33,0x55972fc9ac9d72e3,0xcd649fba6be4b872,0x17c80fe6a768f7e8,0xbc9f233358eceabb,0x5f6367dbc88de213,0xf26b027edb7e683b,0x9ae0eb359dce96a9,0xb9cd66b3657cf625,0xe6a61574661de6b6,0x1d24b7f0ea76d2dd,0xc3aad0e875d0ab23,0x30a87422d5c29420,0x250a8e41a1721027,0x112a751198555213,0x34a04883e104adf9,0xdaab39afe76aceda,0x5b2ce76aced3d855,0x8643ac8cc72ab2d7,0xc728d63946b0ca35,0x8e44a151c874720a,0x1f0891f081b88957,0x288cc2a39e4b6f1c,0xab472ad1cab472ad,0x9db503441708246,0xb559fe68335accd7,0x7335d2d537399ad6,0x66b3dba577b23355,0x95cecba537b250bb,0x34922ecd2c92c857,0x65d74bed17936466,0xab2d7d566b211d56,0x6bd9b26b559ac75f,0x55d2fb61d2e92c40,0xf74d64ba69f9a0d5,0xaf59dcee6ad7d2d5,0x3739ab5eb356bcf6,0x15602aab55dc2a1d,0xe51ac23584390553,0x854721d1c874a0f0,0x890f081a403831ae,0x51b18555a394edaa,0xd1cab472ad1cab47,0x26880e1048d6ab3f,0xcd066b599ae966bb,0x9aa6e7335accd67b] := by decide +kernel
theorem a15 : Q 120 [0x8c2d145145b2fb46,0x161d30a2bb451303,0xd1f5a30aed119c28,0xb3cc368d7f0a3ebe,0x615df33b87984170,0xa2d975b0e36d341b,0xcb6cb39acca6c31,0x5b0cf61145761108,0x8003213292215401,0x86e11c0b08a84221,0x1440c12215400a53,0x34a048488c505922,0x2586370b4e1b5c2b,0xa3b2ce60b29c22b8,0x4f60c2f000309c06,0x4c1f7d845182e6a3,0x3c628001144bdf1,0x1845e38c502edc00,0xc8b4c072ffc4636b,0x8d6e808c20d5c7a8,0x14e23547c476a2f,0xde15d8f6d531d421,0x14234e8f4571b69a,0xc565b659ccbef2f,0x9d6653158ad6573d,0x84515d84422000c8,0x4ca4885500884702,0xc22918576154466a,0x108801144bdfc122,0x154004c9ad024244,0x6282c9112c31b859,0x70eee12ddaa93ad8,0xe53845709ef02f6c,0x2ae5f85a70b0bac3,0xd48bebd08bb611ec,0x8b22a8f42ca2c5c2,0xec6b518d5e2c3ad5,0x197ae2e11e11aa3e,0x23e45f5e258b8514,0x551c2bb17505cac5,0x845058ba8baae5f1,0xb587f76b0f96d967,0x3587ca6b0f979eb0,0xf8ad61f3da30b451,0x4597da30b0e98576,0x88ce145144bc7454,0x68c28b3cc36bcc6a,0x7851f5f30aef99dc,0x3cc20b8516cbad87,0x1b69a0d865b659cd,0x6653618ad867b08a,0x2bb0884400190994,0x910aa0110882efc2,0x381611508442200c,0xc848e28b4004cd28,0x1212231416488961,0x8dc2d385a7096d96,0x730594e115c27b08,0xa2bb088440019099,0x4910aa0a84422390,0x8e05845230aec2a8,0x8cc005db8c122154,0x8ca0264d68121223,0x148848e4889618dc,0x2d385a70ac4ecb39,0xad8eaabc22b85737] := by decide +kernel
theorem a16 : Q 128 [0x4,0x94c75392cf645711,0x9c563b22b05b0494,0x3a198df159467287,0x43d9c955b2861992,0xca1d0f671594331c,0x8a08a194308c5663,0x4314810982096c6d,0x63f69ac7f6b58fd9,0x6b1fd2d63f89da53,0x58fcf6816943acad,0x4296a56756e7d319,0xd4b9251a8cc5f50a,0x42e543972daa35e5,0x1ea623a94d753daa,0x844661f9af21bbf7,0x28c790a85518b8e1,0x76ccec4571b587f7,0x6b0fb2c56b13ac3f,0x13587ca6b0f98aeb,0xf9ee4a63a9c967b,0x22b88ce2b24560c6,0x928743d9c56519c,0x31ca1ca1c9433259,0x438ac922a1ca2284,0x3a118acc68600980,0x825aa7fac7ead3ac,0x7e8358fd96b1fac4,0xeb1fc4ed551d63f9,0x9c2c386d875d1c3a,0xd6e1d576a73ac2f0,0x8cf584c4f84970eb,0xea623c233d6149d,0xa0bb46df05aeed1b,0x9f584276c8c27d3b,0x677ad3aebaa2f575,0xf4d4ff69a0dc65b5,0x4fe27d329f4d6d7e,0x9cce5d9cb2ece5c6,0x5c6565f72b32cb2e,0x38e32987f8b32db2,0xb32bbcbbeb3cb38b,0xa637dbd5ed341bec,0xe75b763df6d9bb96,0xee5bbecf68a2617a,0x20b46185a2338514,0x5165f7cc2c3a6185,0xa233851b1b2abb5f,0x6367c28af3eab861,0x6ab9dc2ab84170a2,0xd975b4d06adfabbe,0xadf96d96735994d5,0xbf15ab7e7b659309,0xd975f6cae5ecd2fb,0x66474b2eaadd64d7,0xa31b1e96546aba5f,0x6abb1d2aba5866ba,0x5f6cd4e967674a8e,0x979bbb369a0d5af2,0xdb2ce6ad7abaeb32,0x9ab5e2b56bcf6cb2,0x60bb34b3ab0d9a58,0x6cbae96556ab6616,0xfbd6161d2c9ad9d5,0x86ab35b0d56a739a,0xd574bbab0f561eb4,0xd2fb754c769a0d5a,0xf2db2ce6ad794d4f,0x7543d5af15ab5e7b] := by decide +kernel
theorem a17 : Q 136 [0x65e6cf,0x2cbb235de4d919da,0x64fb34d4d9a59e59,0x75f6c8cc96cd2fb6,0x69679b1f35bb79b5,0x77cd2c92c2cfe677,0x4a2dd9192c477e69,0x769a6e6ab3ab5f6b,0x561d74f56bd66a9b,0xaf8ead7acd5af5a5,0xe4b2c56519c56519,0xca1c9663250ab928,0x664b258ac9228245,0x6519c56519c31cf6,0x63251cc74330072e,0xd432508c564aa80,0x268208cb16eca0d9,0x71b2cb55ac4ecc4c,0xd65367572d4e5199,0x8fdc6505faccb28c,0xdd79394674331e32,0x39556633f2cca64b,0x9ad872d4d945ca33,0x31ecec6ab55b3282,0xf16716717da0dc6a,0xefbed96e3589df71,0x3569ca6fbd5ca1c8,0xad0d5778ac971943,0x81570431c323e2b2,0x3b0c725914115b0c,0x6118acc650391218,0xe4a391c8664a6c10,0x455a9fed341aad96,0xab589d56e355c4cd,0x65355eac2ac62115,0x5c2c3b8cec2ac721,0x563152e28d639064,0x384400305c8950da,0x8e5730aec4bcd4d4,0x2110cb292e418d01,0x42e46282c99189ad,0x8b769a0cd6cb35ac,0x4e6b89a8ca66b719,0xaf57898ff8bad576,0xfb8bb89acc67c5dc,0x5dade3b335a98ec3,0x585f1531dd79e2a6,0x3d0df7b355d0cd6a,0xb55d0ddf4d6a63fa,0xefaefa6b55b4d06a,0xe3b2dc6b13ab8f13,0x571ca6e35fbd5c7d,0x5cb5396519baf272,0x8ccc8f97191ca643,0x98ff2b32d0e87b3c,0x6575a8cc5fa1b32b,0xae8763a198df8a98,0xf2d4d466239aeb6c,0xa2e519d0e52ebc6f,0xf66551e2ce2ce22b,0x8dac9e83593cc771,0x596d64f39acca6b2,0x79ee18e457db1c56,0x486392c56055c125,0xe2b286639141118,0x9f0c6118acc65006,0xf71218e4a391c866,0x4a6c10455a9feb1f,0xa0d56cb55ac4eab7,0x1aae26ad394d57ab] := by decide +kernel
theorem a18 : Q 144 [0x4965a9,0xc964b2492c92c543,0x30494392e34de4a1,0x992c965924b15d04,0x98d0c21ddc426081,0x14c8462a2331b65a,0x6cdad95d1d63f39b,0x22b5994d93dc31c9,0x2632632a98f3d869,0x7cc41a4f04924b2e,0xce50e6343531c470,0x49662acc650e8668,0xf8118e6e208c47f8,0x250e50f1a9cf686a,0x6388d63711da1986,0x301ab88c961d9e88,0x2b8dac7e8358fcb6,0xb1f9cd63f345d63f,0x15acca6b1f9ee5d9,0xcb2cb8a98fee3539,0x466cbee5665965a1,0xcbeb95997131b368,0xe5eccbeb31b26365,0x776bcd945cb23641,0x6fb8db4d06fb2db2,0xce6fb15acca6fb3d,0xc965a9c964b2492c,0x92c54330492c9650,0xe4b8d0f928664b25,0x928724b8d4f19cf0,0x492ca10e4e208e08,0x114c8462a2331b65,0xa6cb4d92dac7e736,0x456b329b27bc683e,0xd8533fcd17d7a114,0xcf7c2b2677bef4a2,0xed84785f5e84ce76,0x1e9711708cc3f358,0xb876f1c7c717159c,0x63337ccd71708f08,0xd6371198c5118beb,0xc653d2fb159f5aef,0x18e97d8baea45145,0x645c4571bf9eec56,0x5b659cc562b5994c,0xccf331d6573dc965,0xa9c964b2492c92c5,0x418e092592c96866,0x5fc964b8d4e2b28c,0xc332592492c574b8,0x8931a1854884a102,0x29908c5446636cac,0xd941b25b58fce6c8,0xac16aa3b27b92cb5,0x392c9649259258a8,0x66080392cb5392c3,0x1c964b8d4e2b28cf,0x196f25924b24b15d,0x4a0392aa10e1e21,0x304b0229908c544b,0x198db2d365a6c96f,0x939b22b5994d95cd,0xd1ad24a535ecd4b8,0xd64eb533a86b2491,0x95ea511ad6a67194,0xeb252ab6d207cde6,0xdd0ab7235268c799,0x4633526b1ba1b577,0xa94eeca3559fe76b,0x51ae9ea359ab6ebe,0x3a8ee6a359a8d697] := by decide +kernel
theorem a19 : Q 152 [0x81ab9eae7b8,0xbf0381ab9eae7c0e,0x70301b6e06a9aff,0x381ab9eae7c0e06,0xae7c0e066bbc0c06,0xdb81aa6b7c0e0703,0xdc0d5cf46070381,0x86d5f781a3030180,0xd521fe10d8ccd671,0x98ac66d319b4c56b,0x13bace6b3555f19d,0xe263c7da9e3ebaec,0x6b7fe233e4d5fc5d,0xc6878fb88cfd531f,0x11992f177131e263,0xa9e353e487777109,0xfaefb2309891fece,0xdd45fb2377dadc6d,0x5c7418acb75b39d6,0xcd575994eb67b865,0x70db0ebd387579c3,0xaaee76b0bc233d61,0x35c24b8758467ab0,0xe119eb0996f682ed,0x21bc16bbb4d4fd61,0x9892e6b09891e13,0x9deb4ebae2f545ea,0xebe9c6d4f7dd8ad6,0x2765c4fa6aabf4cd,0x47e9ccd591aaaaaa,0xd8d5f6c6ad269faa,0x8aaafbaaaaaa8ce4,0x6b8bd2acaad0e865,0xdb90ce8ab4aa8c8d,0x59192c96ec8f06ab,0xa013cabb8daed757,0x15ac4ebb5f7d5c76,0x6bd66aabaed73796,0x531cb8ece5199a0f,0x2b32cb2e2a63fb8e,0xce519b2fbb59954b,0xf31ecec6c9ac7676,0x65121cc6c98d9859,0xade6ca2e591b2a36,0x9a0d64f577d64f2d,0xb2ce6b278ad66535,0x93cf72cb8cbea98f,0x2e2a63cb2333fe56,0x65976633f7155ddd,0x358eaeccaa395997,0xd531fd531dd7dd0d,0xdc552f75f66b327d,0x985caabbbb4369a0,0xd64f2dac9e73571d,0x5d7593c56b329ac9,0xe7b97672cb2baf15,0x31fd65f72b32d4e5,0x94d2f971a9ca33f5,0xcaccb898d9b474f6,0x65f598d931b2bbb5,0xe6ca2e552fe46e3b,0xb2637dc6da6837d9,0x6d96737d8ad66537,0xd9ed964d2731bafb,0x65d667b98e97db34,0xb3437decd57431d1,0xe965f6aba1aae874,0xbee86aba1aad8743,0xa9d2c36616ab61d0,0xf66aba1d2eb4d06a,0xd796d967356bc56b,0x329ab5ea87ab5e7b] := by decide +kernel
theorem a20 : Q 160 [0x25d9caebf,0x4d9f95d6cbce575c,0xb2fb2b28b91c2eb9,0x5994c78b32c28b32,0xbb2c2287faeface3,0xb2f359bcd06fb2d,0xb2e26f3551c56a87,0xbce678cef136bf1f,0x6a78faebb1adff88,0xccda7367f1771a1e,0x3ee233f54c7c4664,0xbc5dc68665fd0e87,0x53a19b2e9349bb89,0x2c976377d9192fa6,0x4badba8bf646efae,0x353fd5c741b8cb6a,0xe3c4d5c7363d5a72,0x9ab8f3396a72cb2e,0x2f397191caccee56,0x65965a1caccb8cac,0xcaccaccaab95577a,0x5d6686ce2cb32b7f,0x9d64fb5ac9efa7b9,0x9f13593df7795b99,0xeb27ccd967966967,0x579b2cbade74bb4b,0x3ac34b34b0d9d9da,0xceac3e6de40afb58,0x7ca9cf4bb4bcdd9d,0xeb4eac3a5f7a341a,0x9ee5b66fce7a329a,0x9eea87e8cf7a3595,0xe2aad8e2b1591556,0x4b0230481aa6bbc5,0x62b1556c71554670,0xc71556c5648ac562,0xb140a80e40088f12,0x4b250884423206aa,0xb9e4c0ac0ac46368,0xb4d169a2b13a22be,0x4e6b3555d15cdd55,0x5dd591cb5356478c,0x8e76b7fab23a7a6a,0xc8d5565b1ab8c8d5,0xa554646a5fcaae32,0xb2443a2ad2aa3235,0x59127fd665c1b2eb,0xf576d35db4c56b13,0xaece6f3575d66aab,0xaed73708a2bb08ca,0xeb0889422110c8c5,0x2b2a842a89ade110,0x88e423b508a4615d,0x8551198029182442,0xa91218092442a80a,0x1223148848e48896,0x56dc2bd7c2d385a7,0xac4e1339eaaabc2,0x2b8573797672bafd,0x357e575b2f395d70,0xbad86b0bcaeb965f,0x4d3f95996175cacb,0xade6ce2ccb0a2cca,0xecb0893feba08bfa,0xcbaf1859361de6d3,0x79b4c56b13b2ce6f,0x3555c56a87bcd737] := by decide +kernel
theorem a21 : Q 168 [0x18cf17f4c6333c,0x3f27e8ccc6783fa6,0x33bffde4ef7f79f5,0x56777ba33559dcee,0x9dbfe9adde7d319d,0xae63a9db2be6b7ca,0x2cc6333199ae63b4,0xbd7e79318a4e63e4,0xc7c98c571bf9eee9,0x74b15d2d967359a9,0xaeb2b9ec5098ab6f,0x8a482c526d149547,0xf93b3c50593a98ce,0xc7161245118a48a2,0xeb492288c51188c8,0xa711aa3e233afc47,0xeb119d6e48a49249,0x2c9674f924924924,0xb24964ea4eab97c6,0xd55fdd8acb6aaf9c,0xd55f29aabe72faab,0xe757aabe7b14262b,0x27e293482e562c24,0xda293c8a4f2633a9,0xc5c4914462926b16,0x1249628baba48a23,0x358a6b118a231191,0x3e23e44663245275,0x24d64ea4d2492c92,0x4964b3a7c9249249,0x749f4571b557ed62,0xb2daabecb557dcd7,0x557ca6aaf9caeaaf,0xad2faf4f55a1f509,0x9d2fa84f47a84ce8,0xfad9d0fab0c27a84,0xd4f7d4e7f53dce77,0x5b1f5557f5d6572b,0x9ea1353dd53f159,0x99eb0fac3eb63912,0xeb0f9cdeb639cce1,0x3d561f15ad8eb3ba,0xabeb63aabe72faab,0xe72b84c16aafb8d5,0x5f1584c261353dd4,0xf75afc26a7b84d4f,0x709a9ee1353dce4f,0x391d8671f9c6e717,0x9c4e70f9c2e707b0,0xce0737fd4f7159be,0xf9337bcde7377d5b,0xf375d5bf53dd5bf6,0xbdccf53dd5bf53d,0xc56ab7998e62b979,0xe49bdec68f19bcdc,0xf159b8eb3b8a2e09,0x3823e05b9b7ee336,0xdd79753dd4f753dd,0x6bf63bd4f7537d4f,0x7537e2aad8e2b159,0x15564b02304562b1,0x58aab638aaa3386d,0x7c542315922b1591,0x2b289200e8925928,0x4422118a92041118,0xda2b34506896d115,0xb2e276aa8e8ccd55,0x5dd591cb5356478c,0x8e76b7fab234576a,0xc8d556557191ab4c,0x8de68ab2ab8cacf2,0x8ab4ba8aac8a1eeb,0x32e0d9f576b35da0,0xc565b5dc4de6aeba,0xcd5475dccc228aec,0x232bac2225088443,0x2314acaa10884422,0xda708a8422001a5,0xc522154004922154,0x549118a0b2444b0,0xaacf0ace141c25b6,0x5c4f5551e115c333] := by decide +kernel
theorem a22 : Q 176 [0x31c4c,0x78e2eb9dbb899dfe,0xbb891aeeb0f13c9d,0x72f3e9ddc79c793b,0x3cc675384cec731f,0x26377d75e7ecec26,0x133e7eb7bb1596d9,0x673ad94eb67438ac,0x575b3dc2dd67abba,0xe76eb79badf6633b,0xc93f61c2d870b14,0xdc12f61898e7cbb0,0xc0bf79ced86fb3e3,0xda6831596d967359,0x94c562b595cf7b5d,0xb6a284f0a13c2c21,0x361e4743aec4ec8b,0x22e175d08b85c467,0x8b0ee45c2eba1271,0x2a8f92e8b85d7522,0x8a2ea2ea2c22b22e,0xb0a2c5d597584e36,0x13dd8acb6cb3984c,0xa613381c267b098a,0xd42a146b50ed543b,0x550e4755da56119a,0x852cdadaadaac8ea,0xbb4ae87548549597,0x2472c88c7c8af721,0x50aa778b8e4ced91,0xd0cadbd4f87d457a,0xeec56b13b2da7fd5,0x557d4dffd599f56a,0x4966d438f7f59959,0x1c61695c9426b119,0xe9e92b2e5964ab35,0x917f914ab359dcf9,0x6f588d479469566b,0x3ddf22a35da559ac,0xeefdaa8446846bc3,0x88cc796d91d28ae3,0x6b63eed6c72dad8e,0x2b659cd6c729ad8e,0x6efad8e7b142629e,0xde2920b149d6d3d9,0xc5849e4524f5f319,0xeae2e248a233d3c5,0x16125b0c5c5d2452,0x588c511fac467a38,0x8c4645b88cbc7119,0xdbe48a492492c9f4,0x96a63924d2492c92,0x59acf3f24964b147,0xc9f4d6a6393a9349,0x2492e93e8ae36aaf,0xdac565b557ce6aaf,0x9e6eaaf94d55f375,0xd55f3de05ed855cb,0xf0b4e1617587ad17,0xd7a1176c23d91645,0xc2e171ad46457e35,0xa8cf1f1708f08d51,0xf11f22fac464b170,0xa28b08aa31751755,0xcbe36b0feed61f2d,0xb2ce6b0f94d61f39,0xbd61f15ac3e7b56a,0x50d32b50acdac797,0xaccadce2793af724,0x6b50a35a11a4ecb9,0x8c968d7b54ab359,0x58fb550e337d651a,0x55e35a8cf1fc8468,0x4675f88cc796db9c,0x6315c6d6c7ddad8f,0x4b5b1e96cb39ad8e,0xa6bad8e733ad8e7b] := by decide +kernel
theorem a23 : Q 184 [0xa150e401d4,0x3b550e4755da5611,0x9ed542a14a1a71ff,0xeb6ab23aaed2bb54,0x90a92b2e596447fe,0x457b90a8553bc5c7,0x2db23a5d457a8af5,0xdd8ada4f659cf553,0x5f538df53ded7539,0x687c7ff8b0d2284f,0x522b2137dec69758,0xa13daec4e175d0e9,0x71170b85f5e3fdc5,0xc47b8ace318b89c4,0xac6e4fa2922eba91,0x59d577bda6762eba,0x9a4fef1451591710,0x9af5e13dd8acb6cb,0x3984c56132984ce2,0xf099ecf7fa417484,0xcf67a6991bcc1749,0x9ff4ae5e7f3ae5e4,0xab91deb97becf2f3,0xbfc2633b82ed0589,0xbf6d8c17684c52fb,0x426fb3b1c4c7b54e,0x70982cfdf0582c16,0xf305cefe7bb1596d,0x967315abaeb3299d,0x2e713acae7b50a85,0x1ad43b550e8753f5,0xd2b08cf6aa150a48,0x5869ceacefabb4ae,0x490a92b2e46ac88e,0x7c8af72150a0b171,0xcb6c8e97565eb1bd,0x6d62b2d92d97a94f,0x5387f55a5f6b99cb,0x43ed4509e7742c8b,0x84d87a165d6284f,0x6bb13b4b88bae871,0x458b85c2e253c5f5,0xe3f3c587722e270b,0xae2592a8f93c8b85,0x1458755d8baeb2b1,0x7517516117509aac,0xe13dd8acb6cb3984,0xca6131584ce17099,0xed967965945c8c27,0x3b65e74b267bbb4b,0x24a3ae5e7e3d2c36,0x4ef7a59b59098a5f,0xcda26bf2a73dbcd2,0xe84d873b3efdd9d8,0x4c274bcdd9de8f76,0x2b2db2ce7a3298ad,0x50fd19c1fa33ded7,0x639687da8a13de8a,0x13d8e871758a13da,0xec4ec8b22e170b88,0xdf161dc8bebc7db8,0xb89c4aa3e4f22ea4,0x92c5c28a2c22ea2e,0xa2eba9f5e138d84f,0x762b2db2ce613298,0x4ce8f098ac267b46,0x168bad185a2bb65f,0x6eaee161c2eb8586,0x8aed144f5f475461,0x459e61b615da3638,0x5109f30aef99dc3c,0xc3ac28b66a6eb57f,0xd871b69a0d865b65,0x9cfa653618ad867b] := by decide +kernel
theorem a24 : Q 192 [0x87fa1ee,0xfb43bd0e7437d0d7,0x7da19e863a17e85b,0xa15ead7a9be853e4,0xd09f425d08f593d5,0xc7593d82f6e3d56f,0x3cdd64f56bd64f66,0xbd5af59fd86f345d,0x64f2f9c9771a5c67,0xf421c5683facee29,0xfab8ead7ab8ece7a,0xb5eb5fb1de017802,0xe83bdcd06f15ab5e,0xa6fab5ea6fc555b1,0xc562b22aac960460,0x8ac562b1556c7155,0x466ad8a8462b2456,0x2b15550675049002,0x5bc492c94221108c,0x54982088c6d165a3,0xbb44b688af9549d6,0x65344f6114576119,0x5d61112844221918,0xa565508442211da8,0x45230aec2a88cd42,0x1100228a09f82442,0xa80092442a80a122,0x31416488961559e1,0x65c3bb84b76aa4fa,0x94e115c27b97672b,0xad979caeb85d6c35,0x85e575b2f395d72c,0xbebaea6823b32c2e,0xb95994c78b32c28b,0x32bbec33bf5df59c,0x6165e6cb79eec565,0xbadaa4ef3298ad50,0xf799ec679319a0ce,0x33417d05719a09e8,0x238cd163355dc66c,0x319a2c66b8ba07e8,0x1b97be4afa2c6681,0x7a04e8b91a2dd62b,0x8dad7e731596d01f,0x55bd66535afcf6a1,0x85300ea1daa876aa,0x1c8eb0b4ac233daa,0x852152565c966d43,0xb550ed52b08cf23a,0xaed2b08cf6a91850,0x17cb224bf228c790,0xa855e1c5c72db23a,0x5d637aeef5158acb,0x6cb39ea53d4e4fd4,0xf76c21386119a2f5,0x858078753d9e1d67,0x708cf585cecfbf84,0x67ac28079a0e0b05,0xda49382e1769e2fa,0xc213b42627384e77,0xad3aebaa2f575f4f,0x762b5c1c565b659c,0xfa653e99c8fd33da,0x601d2869cb43acb4,0x3ac8ad0f0b4ae59b,0x4966d427b7a4acb9,0x659121f9b241f228,0xc79b3c1f2deb4a3d,0xeb4b1bc30bc8fad7,0x68c70d4f6aa15b7d,0x2dbebc3b27e63cb6,0xc8e956878dfcf762,0xb2dad0e2b659cd68,0x729ad0e71fad0e7b] := by decide +kernel
theorem a25 : Q 200 [0x218e4912,0x2798c964955d9c54,0x243f0498fb155557,0x7119e9f04a1c9259,0x43a1a37e0464cf89,0x2872878ece4b43a9,0xca1e3b305e388d46,0x1d9888e08a88d787,0x11f2118a882b8dac,0x7e8358fcb6b1f8ad,0x63f39ac7e847acca,0x6b1f9ee18e493193,0x1954c7863890bcc4,0x241f04924b2a07e2,0x38250e4943a1a3de,0x464c788238250c4,0x6b1b88ed0cca182f,0xdc464b0ecf4415c6,0xd63f41ac7e5b58fc,0xe6b1fa23eb1f8ad6,0x65358fcf70c7263e,0xcee63120792592d5,0x51ff86308fbc1263,0x3194392874340dc4,0x704a1cf662232588,0xc9970ecc650e4a1d,0xd1ef060388c411c,0x128623465c47c855,0xca1882b8dac7e835,0x8fe96b1fd2d63f39,0xac7e88bacca6b1f9,0xef9479cc7c8cd1df,0xc998c67ca3aeeda8,0xe798ed471ddb5da1,0xece8633a1a37f43a,0x1d0cf47a1aae8743,0x531e8753b657cd6d,0x568ba18ce8668fd0,0xed2fff955d0c54fa,0x1aae876da2b8db4d,0x74ba58ae96cb39a,0xcca6b2b9ec5098a8,0xdb8a482c525637b5,0x1af14164f22928d3,0x98d19f171245118a,0x2a8c968179229229,0x2c46288d63711a32,0xe2311930e232fdc4,0x68c792292492492c,0x92592d16f2496492,0xc9249749f4571b55,0x7d062b2daabe7355,0x7d10f557ca6aafa3,0xeaaf9ec5098a8bf,0x8a4fa0b9d8b89368,0xa4dbca2ee2ba498c,0x5245118a4fa2e22a,0x8c96813924b14914,0x9623a188c997118a,0x23b447c88c4648a4,0xfa4fa4ba4fa492c9,0x24925924b25a2de4,0xda4f24922b8daabf,0x6b1596d55f59aabf,0x13557d107557d917,0x557e67ca2ceef2ef,0x32385e4dd19da8af,0xbb6ecddb5de5d55a,0x98ee8cc96a3359e7,0xeedaabe6c7cd6ede,0x6de6de496a63f33b,0xb517cc8c962a3f36,0x92edb4571b69dad5,0x872dab0eb365c4d5,0x87645d58799bb5b7,0x51577797dbbca29f,0xb451dd7da27e89b,0xbb6bb6ab8eea25ea,0xe3a24eb1fbaeac9e,0xae3a03eaafbb6baa,0xe3daae3ab0ec97ac,0x7eeac7e88fac7e88,0xb97de4bfdaeae4e2,0xb58fd677557f9b79,0x571ed571d5af5afd,0x55f443d55f441ed5,0x6bf9571ede555fb9,0xaabe2bb55c7b55c7] := by decide +kernel
theorem a26 : Q 208 [0x9ec5625ef3d86,0x38acc559184a7e7a,0x399ec9259505f260,0x9ec93196c485e25d,0xe09e7109827a4ac6,0xe4da199e8469c925,0x87610fd4b9c4e637,0xca0c565be4e7ca29,0xfc8ad6653e4f6aaa,0xac8ec682bdaaa2ad,0x8e5565531d547fd2,0xdf4b5cc1f277d156,0xd55156c76a35fca2,0xee8aed5b1a59e8cf,0xf3c98d2c7e4c70b4,0x18acb70b39c2d147,0x158ad6653859ef67,0x23b1c8cf6791aee4,0x6a63c8d4c7d9bec9,0xd779ecc567b1aeec,0x6fb131f46f3a9af7,0xef3e9b4d062b2db2,0xce6b3f8ad665359f,0xcf612bf1e84adc25,0x5e12a71e86529f7d,0x887d5d8b8fa924f0,0x91b80114504f2423,0xd7c6285200645a89,0xcf460784a5d02421,0x57c7a8524aa3e4da,0x91a785763db54c75,0x845129d1e8ad7af,0x69a0c565b659cd13,0xf433d6653158ad65,0x73da43fefaeba9a0,0x8fcfa9479eafef3e,0x9a7e693fa907bed1,0xf7471cc17271d287,0x49fc69f1a1f931a4,0xee2ab98f931818fc,0x89ae63d9a4de8cfb,0xc4c731a4cfcb0cc,0x70be4c692fa4aed3,0x418acb6cb39a26e8,0x63acca62b543d657,0x3dcc663287319ecc,0x663eb3bf15c4661d,0x98cc6493d931f5d7,0x15171f44922aa8cc,0x5822b24963a69a20,0xb04545058ae8462a,0x23ab37636edac565,0xb7626ea17e4b59bb,0x330e801d1c80cf2f,0x308a493c0c5d0022,0x8a2c908229d18a32,0x300322d44dfa09d1,0x89210453a3d46464,0xaa3e4daa108a7614,0x58f5191a09d1edb1,0xbb5062b2dda73b50,0xb75994ed3dda2b98,0xcc650e633d98c97d,0x75c571198491e633,0x19123f93d925f5d7,0x15091bc18bb24555,0x198b040daaafbc92,0x58e826dc416083b5,0x55f7154ef15d08c1,0xdaaafb88ea45ee8a,0xdd5d5c56b13babef,0xba857acd5577599f] := by decide +kernel
theorem a27 : Q 216 [0x432b86d875e9c3,0xabce1d5773b585e1,0x19eb09ae125c3ac2,0x33d58708cf584d37,0xb4176946e0b5dda5,0x23eb084ed098aff6,0xcef5a75d7545eaeb,0xe9c6d4f7dd8acb6c,0xb39f4ca7d35b5fa6,0x7b5646aaaaaaacb5,0x35515daa8abeab0a,0xa8ab298d1451565c,0x514515457731a2aa,0x32aedeb75da0e16e,0xdbaedb3f7d7ce6e6,0x3b98ebb3dcc71899,0xbcc67b3192faeb8a,0xe233095fcc43b319,0x22aa8cc582631227,0x98cf62b88ce4beba,0xe2b88cc1ebf310ec,0xde29abc9259c828,0xbc41608a8abc38bc,0x8462a23b1b7506e8,0xac565b74e6ea1feb,0x329ba7b31e388ce7,0x79309e2ee33b4d3f,0x1f6c788cfd75d8d6,0x17c4669a39eaf8bb,0x8a67e63c4c7b331a,0x3ce617944eee213f,0x5df64613139c268b,0x3ba8bf646efb5b41,0x8ad5df1596eb673a,0xda1eeb329d6cf713,0x37931f6263f24a97,0xbece2a12b782247f,0x24489e6315550673,0xdbe08ac9259ca40e,0x8eb8283ca07121a5,0xf3192a42f539ce3b,0x30607a65ea30ecc4,0x56f822a8dbaf0e8b,0xff2118a882b8db4d,0x62b2d8ac56cb39a,0x2ae877acca6b2b9e,0xe63319ecc64bebae,0x2b88cc264f310ecc,0x663263ecf6497da9,0xc54255f03b248aaa,0x331608ac9258e827,0xfc41608a8aa778ae,0x8462a23a2b7456ea,0xc56d27ba73750e7,0x5994dd3dcf64b131,0xf9ecc659898e7731,0x964612a79e8e67b2,0x455591cf662ac8c9,0x822b2434be633196,0x827dc42609ecc7d7,0x5cf7d9d8157e7a1d,0x843f53172563726d,0xccf44e54ffe5062,0xb2df273e457ca1be,0xb329f27b96595d63,0x3c998ec72d8c172b,0x32d8f19530ff7153,0x1e5473cc2727bd99,0x4172b32d4cc73bb1,0xac2f2d8d307155cc,0x7c98d2ff0589bf6a,0x2becaee5b1f2637d,0xa0c565b7d9cc56ae,0xbbed0d75994df67b] := by decide +kernel
theorem a28 : Q 224 [0xe4055db185401c87,0x51ac29420156150e,0xa2230956100a8e79,0x2b3cd4e3c18d2215,0x413a39415a6da9db,0x5e6ad1c9a2cb8412,0x35aaceb93aece6b5,0x99afb66bb9aa6f13,0x35accd733e538777,0x919bef26e8cf976d,0x7dbb6ecddb5d559d,0xdee8cf97546ab359,0xeeeedaabe6c7cd6c,0x17d3e6a76a2f919d,0xbcdaf3e6de417a3e,0x6d05db6dcd567f9a,0xeceac3acd587edab,0xdf13561d66ac3cce,0x2aad8e2b15915564,0xb023045626ef1556,0xc5423158aab158ac,0x8a0923a03a24964a,0x11088462a4c10446,0x368b4d1b5a2ba3a2,0x2b659ced29a27b92,0xcaeb92ab2392c564,0xb258aaa19988664b,0x3d92c97175c56519,0xed64a1992c965924,0xb15d04924b150841,0x608118c84600d557,0xdc4657af65a6cdad,0x95d1dd39b22b0594,0xd93dcb5356478c8e,0x76b7fab23a7a6ac8,0xd15dab2356475395,0x5c646ad2aa2acaae,0x32b36a2ad2aa2ab2,0x2c7bacca9bfb3eae,0xda6bbb58ad7475d9,0xcc56aebacca6bb3d,0x84515d8465758444,0xa110886462959542,0x1109b78476a1148c,0x2bb0aa2335084422,0x88182442a8009244,0x2a80a12231416488,0x9615ebe169c36b85,0x747659cf529c22b8,0x4f7ea6cf2bad979c,0xaeb85d6c3585e575,0xb2f395d72bad77ec,0xaccb0bae566566d6,0x658516657658458f,0xf5df59c6165e6d37,0x9dac56ba3b2ce6f3,0x298ad50f799ef19d,0xe29bbe3ed4f1f5d7,0x635bff119a6de9b3,0xe2ee343c7dc467ea,0x98f88cc978bb8d0e,0x87b3a1d4e8663798,0x6e51fbb892c587a1,0xbbec8c962bf92eb6,0xea2fd91bbe8ae36a,0xe3a0c565b571ce6a,0xe3a6beb329ab8e7b] := by decide +kernel
theorem a29 : Q 232 [0xaaaeeaaaac8e5d9,0xaa8c2d555556c6aa,0x47eae6d545535de5,0x31a3c95fe8ab2d4c,0xc68aef94516ae6cc,0x68aa077a32c2d3a7,0x671d75785ac4f0b5,0x95d9bf5f7d73f555,0xe16ccfa30b45d68e,0xcd15db2fb76770b0,0xe175a28a46e8ea8c,0x2bb46144d6f67986,0xd85768c2884f9857,0x7cc3c81cf0eb0a2d,0x961a73ed35d5d86b,0x13b2d7dfe9aaaec3,0x15b0dd1745ad7e8b,0x85a74e8b79acfe8b,0x61a73e8b95a9beb4,0xfa2d1793537e168b,0x48bd167c3a2e568b,0x359e56a6fa2f26fb,0x7db0caf795a2e56a,0x6fc2de6f171eb72b,0x5d81bf2b537d76b7,0xfcade72b537df6b4,0xfcad4df537d519c8,0xcc6adaaa2aaaa8cd,0x555dd519cbb35518,0x5aa8aac53ca63479,0x29dd1565d998ea68,0xc2f94e1d145aa331,0x6fcc68aa8cb0b41a,0xf1eaefc2cb70b15b,0x2ce6b329c2cf6aaa,0xeeaaaac8e5d9aa8c,0x2d5455b1aaaa44ea,0xe6d545594c68f253,0x3a2acb5331d4d15d,0xf2bb4516ab14e336,0x81f366345546585c,0x6da6838596e162b6,0x59cd6653859ed591,0xd4e5571d9aa7bfaa,0x8ab2ab8cac9aca5f,0x455954c756478a98,0xf2ecd97d9adf68bc,0xd555dc5b75515598,0x59ad9956076546d3,0x41ac9e5b593c56cb,0x39ac9eaebacca6b2,0x79ee575aed21f959,0x96185caccacaad99,0x4a5785185b32b2fb,0x55a98ecb0e5d9c2c,0x34616cb0e5d98b5f,0x2c30b55c2ab67185,0x969a0d5bf2dab7e2,0xb659cd665356fd50,0xf56fcf70c722bed8,0xe2b2431c962b02ae,0x9287159ee328704,0x7048ac319a9cbc31,0x8462b3d80d293c49,0xe98e763936d0cc94,0xd167e0822ad4ff58,0xfd06ab65aacb6ab7,0x1aad96ad394d57ab] := by decide +kernel
theorem a30 : Q 240 [0x10,0xc292fc21387561c3,0xac3ab0e175d26bd5,0x47ac30bd61d5870e,0xcd266bd5866bd4d7,0xab0cd6a73ea13a5f,0x6fb69a0d4f72db2c,0xe6a9f94d4f7543d4,0xf73da9ee2b659495,0xd975f6cbac26cd2f,0xb66964d877556ea9,0x8ecc2e951d2fb669,0x65d7daad4e749aae,0x97daae95581ff4b0,0xc273ba5f613a5f6f,0xb69aeaead7ac4ecb,0x5f7d5af4f1d53f55,0x5d5af15ab5eccfaa,0x335466a8cc679354,0x66aab8bad585d6aa,0x2aaaae2ac2a8cd15,0x55b1aa33c59df546,0x70b0d519a28b5467,0x2ca6b55a2aa8f145,0x546545c6d17bb45a,0x77e2b2db2ce6adf9,0x4d167bc54c7c4c78,0xfaa73e233f5d6a73,0xadff88cc26a73e2e,0xe263c7dc7d677f11,0x992f177131e263a9,0xe36349a4ddc427ed,0x8ddf427d3f676ea2,0xfd91bbed6d4ff69a,0xdc65badc4eb69db,0xaa7e53adccd519aa,0x3356c6a8cf1531d5,0x19a28b5466aab8ab,0xaa8aaaab8bad585,0xd6aa2aab9f2cb4ba,0x8abae28aa8ca8b5e,0xbd176b45dcee7db5,0x4de272b59a2e678b,0xaf19198d577c6a7e,0xa9cf8c8dd5de2eb3,0x1e3ee3ebaf1a7177,0x131e263c6de5dc69,0xf5df759dfaefaa67,0xbbed6d7aff9daee7,0xdbadc4eb773d1ace,0xb733861493e109c3,0xab0e1d61d5870bae,0x935eaa3d6185eb0e,0xac387669335eac33,0x5ea6bd5866b539f5,0x9eac309cede7ad2,0xfb79eac3a5f6f3c9,0xb4d06a7b96d96735,0x4fca6a7baa1ea7b9,0xed4f715a30b45185,0xa2cbedd858708ce1,0x5db0d61744670b0d,0x1451491d1d518576,0x88ce144d7f67986d,0x85768d8e14427cc2,0xbbe6770f207bc3aa,0xbef0a2d975b0d567,0x69aeaec3589d9713,0xe9aaaec34ebd8733] := by decide +kernel
theorem a31 : Q 248 [0x1555dd55466abb,0xe4d519ab6355dd59,0x767ea30b75185aaa,0xd8d519ab63552975,0x4fcf551565a998ea,0x68aef9ada28b5467,0x2d4cc68aef945518,0x3cc68aa8cb0b559d,0xa683858ae162b659,0xcd66a6bc2cf61563,0xd0ab1c845570b0ef,0xb3b0caadf63d58fa,0x8d6390027fe11030,0x5c8c50088e404972,0xc686d472a11c926,0x30b931a2d0593a3d,0x35b16ed3419acb66,0xb659ad96a3299adc,0x66bd5c30a51f084e,0x185d6c3d61a4d7aa,0x8f561c30bd5870c2,0xf585266bd5866b4f,0x3f5619ad4e7d4d7a,0x84f561d2fbd5874b,0xedf69fbb4d06a7b9,0x6d967354fca6a7ba,0xa1ea7b8ad4f73dcb,0xb395d7ea7df2baf1,0x9dcaeb65e72bae59,0x7d95979cb0bad86c,0xcace2ccb0a2ccaec,0xb0a7cfebbeb38c2c,0xbcda6f3698acb6cb,0x39bcca62b15bccf7,0xc2943c2b97c3ab0,0xe1d5870baf586935,0xeaa32c1e185b0f58,0x572f35eac335eac3,0x35a9cfa9af525eb4,0xbef561d2a63b4d06,0xa7b96d96735994d4,0xf7543d4f715a9ee7,0xb46168bad185a293,0xfa27e3a30c2d1851,0x65f6ab531e1619af,0x670bcd185b2fb55c,0x2c335c30b61c288c,0xeab8616ab85570a,0x8e185b2d341ab7e2,0xb56fc56cb39acd4d,0x756fc56adf9ee185,0x27784270eac3853e,0x7d5870baf586935e,0xaa3d5870c2f561c3,0xbd61499acd6a73b,0xf535ea13d5874be,0xf561d2fb7da7bed3,0x41a9ee5b659cd53f,0x29a9eebf7a9ee2b5,0x3dcf6abf4c69ebfa,0xeb31fbcfa6b4f3fd,0xe7da1ecfd531e87e,0xaae866b55aae8663,0x539cc7b3e5e66353,0x9f9ad98cd6a73b0f,0x931f26335aada683,0x7196d68f65ad1ecb,0x5a3ca6e371ad1fab] := by decide +kernel
theorem a32 : Q 256 [0x1519a,0xa3356c6a8ce161aa,0x334516a8cd557156,0x155155557191abca,0xed5455573fd9512c,0x5d1575c515519516,0xbd7a2d068b71b8cb,0x6f365ab4e5345ead,0x1452bf47546185a2,0x3385c28a30b4576c,0xbef99dc2c38466eb,0x8616c33efd119aef,0x270b0d1b1aed4276,0x55709ae185a2abbc,0x2892d570c2d573b8,0x5570eb0a2d975b4d,0x6adfae0eadf96d9,0x67353dca6adfaa1e,0xadf9ee5d9caebf54,0x1f95d78cee575b2f,0x395d72cbecaccb0b,0xae56656716658516,0x657658577ebbeb38,0xc2cbcd8b779b4c56,0x5b659cde653e98ad,0xe67b45146168bad2,0xb74568746185a30a,0x2caae135961f0a2a,0xbbc2e14597daad4c,0x785866b55ddd70b0,0xd155de179385868e,0xcd68755c30b55c2a,0xb85470b3b369a0d5,0xbf2dab7e2b659cd6,0x65356fd50f56fcf6,0x8c2d175b2fb76770,0xb0e175c2f345768a,0x2957a3aa30aed185,0x167986d85168c288,0x4f98577cc3cc3ac2,0x8b6586ab3b4d06c3,0x7ffd9673e9a9aec3,0x15b0cf6cb2953b2e,0xbed97584d9a5f6cc,0x8e965d55bafb6617,0x4a8e97db3b3a5949,0xaae97daaec6fba55,0x74b0c16a73d4e97d,0xb0c5ff66a70bc9d2,0xc367670b505e909d,0x2f37676d341ab5e5,0xb659cd5af5dbd53f,0x29ab5ebf7ab5e7bc,0x540fc5d663d9e33b,0xf54e7c5d6ebcf19d,0xf38fb8bb8dabbc5d,0xc4c78f263b79e4c6,0xefb6cefd77d77db7,0x9adaf5ed341b8cb7,0x5b65d6ca7d371d6f,0x561145761195d611,0x4616250884432314,0xacaa108844221407,0x8ed422a1088006c,0x4247145a0024910a,0xa028488c50592225,0x857af85a70b4e12d,0xb2ce7a94e115c27b] := by decide +kernel
theorem a33 : Q 264 [0x2aabbab235,0x6c6ac8e9e9ab2345,0x76ac8d5565b1ab8c,0x8ec74aa8ab2ab8ca,0xc967e8ab4aa8aaca,0x8bfeb32e0d9f576d,0x35db4c565b5d9cde,0x62b5994d767bc714,0xc3f1f54c7c7d531f,0x191ae5f8bb8fb43c,0x766abbbaa32cdddc,0x572fa1bb4375f743,0x77154bf66a27bafb,0x51d6dd79e2a97aae,0xebdfbb4369a0d5c7,0x2db2ce6ae3abaeae,0x38ad6653571cf72e,0xce591cb2fb2e3b39,0x4fe7959971531f19,0x1b2fbc54c765772e,0xcf155df1c766abbb,0x26b66525facfacc2,0xfd66172ac0ecfad3,0x41ac9e2b593c56ae,0x39cd64f15acd4d75,0x93cf6cb2983b2ebe,0xd9517c26cd2fb664,0x74b2eaadd7db30ba,0x5474bed9d9d2ca4d,0x574aac16a73a9cf4,0xb0d9d9c2d447a427,0x4bcdd531e76b37b4,0xd06ad796d967356b,0xd76f54fca6ad78ad,0x5af3d9add31a8afe,0xc8cc7e98f47edaef,0x3ed0d577f54c7a1f,0xb43f4d6abe7d31a9,0xce63b1f2bb31a9cf,0x6a9ce63e4c60b539,0xd4e7e4c6aa7f263f,0x9daee7db5a3d66b4,0x7c4d68fb9ab0eb35,0xa3e66b03a6fea5fe,0xd2ff533fc6bdfe0,0xcfdfc1ac0eb03aa5,0xeacfaa5ea27ac0fb,0x32cbfc6aa7ecd54f,0x185d54fd9a88eaa7,0xb4d062b2db0de7b6,0x59cd86f15acca6a8,0xcd519aa3319e4d51,0x9aaae323561503d5,0x455555c5519c2aa2,0xa8cd5b1aa33c54c7,0x546709faea8cd145,0xaa33a1ca8964e8aa,0xa3c5155195171b45,0xa0d16a1f8acb6b27,0x9cd6653459ee161c,0x36c213d1c3aa9cf0,0x8cf55da9ceb0bc23,0x3d61b6125c3ac3a9,0xfaf08cf58527682e,0xd2c7c16bbb5437d6,0x109db2309f4ed9de,0xb4ebaea8bd5d7d35,0x59da6837196d53f8,0x9f4ca7d350bfa733] := by decide +kernel
theorem a34 : Q 272 [0x12ece59767,0x2e2a63e233c5d6a6,0x3adff28cd97de2cb,0xee5965f65c5d728c,0xd007959971c6a78d,0x4e5b1b36b3284fd6,0x7d6577eced945cb2,0x367d7da9fed341be,0xcb75b39bec56b329,0xbecf68c2d146168b,0x2fb76161c2338576,0xc3585d119c2c3451,0x453274754615da23,0x385167986d5dc2bb,0x46c70a213e615df3,0x3b8798758516cbad,0x86ab3b4d06c32db2,0xce7d329b0c56c33d,0xaa3354672ecd519a,0x30b54668a2d519aa,0xae2ac2aa2aab2356,0x5a9aa8aed54516aa,0xb9f2ca8f28aa313e,0x28aa8ca8b8da2d06,0x8b15c2da4f659cd6,0x6a6ba2cf6aaaeeac,0x8d5b1ab23a7a6ac8,0xd15dab23555955c6,0x46ad2aa2acaae32b,0x25aba2ad2aa2ab2b,0xbf599706cfabb62d,0xd76d31596d767379,0x8ad66535d9ee5965,0xd9cb234c7e5c7672,0xad0f2b32e343c655,0x5dd57764d65a7b32,0xe2a63d0d57791e2a,0x63caabbbaf26cbec,0xd6fb65e72aaeeb43,0xd0d9a1b30ba1b32a,0xc0eabba8cecd0da6,0x83593cb6b278ad96,0x73593d5d75994d64,0xf3dcbb396478a98f,0x8c8d97de35365772,0xd4e597d971a9ca7f,0xfcaccb8e38bae566,0xd66509facfacaefd,0x65172a97ecfafb53,0xfda6837db49f5b39,0xbec56b3535df67b5,0x557755519aaef935,0x466ad8d577565d9c,0xa8c2e54616aab635,0x466aab8aa7fbaa8a,0xb2d4e5a9a2bb96a6,0x8a2d519cb63951e5,0x154178a2aa32c2d4,0xff69a0e162b858ad,0xf67359a9af0b3dab,0xeee3fabeec53a8ce,0xafbb0aeeababef83,0x5efd5f7b1a82eafb,0xb14eafbb0aeafba6,0x2eafb9fdeafbb14e,0xafba97fe3b1968f8,0x3615ec6c2b8c3ea6,0x7adfea7fb4d062b2,0xdadfe7b659cd6653] := by decide +kernel
theorem a35 : Q 280 [0x2b9ea,0xe7b14eae7b6d5cfb,0x1ab9ec53ab9e99fa,0xb9e807ab9ec53a94,0xeae7b6d5ff573ec6,0xa4fab9ea5f992f63,0x2e1c63ff1ae2e7b6,0x9a0d717158acb6cb,0x39acca78cef131e3,0xed8f119faebb1adf,0xf88cc26a0fe2ee34,0x3c7dc467ea98f88c,0xc978bb898f131d4f,0x1a9f25bfbb884fd7,0x7d9184c637f676ea,0x2fd91bbed6d4ff57,0x1d062b2dd6ce75b5,0x25d6653ad9ee195c,0x36c3af4e1d67708c,0xf55dced6178467ac,0x26b84970eb08cf56,0x1c233d6105da0bb4,0xb7705aeed523f584,0x27684c637b677ad3,0xaebaa2f575f4d567,0x53df762b2db2ce7d,0x329f4d487e99ed55,0x5555dd519d8d3375,0x5807551555546723,0x55577546763c9cbb,0x355185aa8aac53d8,0xd47f96868aacb674,0x55976743a9a30b55,0xaed145aa33601e86,0x8aa8cad341af1eae,0xfaf1e5b5e3c56cb3,0x9acca6bc79ee2aad,0x8e2b1556c722aac9,0x604608ac562b1477,0x8aab62a118ac5645,0x5591c8a09200e892,0x59284422118a9304,0x1118da2d345a6896,0xd115b2ce7694d13d,0xca1c8ad0d5778ac9,0x719ed0d577815704,0x31c51be2b2431c96,0x45048ac31ab618c2,0x3159ec039127a637,0x58e47219929b0411,0x56a7fb4d06ab65aa,0xcb6ab71aad966b29,0xaaf5615602aab55d,0xc2a1d651ac274d6a,0xbb84390b1b85401c,0x84532f0963708054,0x73c96de6e6c18d22,0x15413a39415a394e,0xdaf350844d58dc20,0x91ad567f9dacd6b3,0x35f6cd77354de266,0xb599ae66a8cd519a,0xa3319e4d519ab235,0x65d9aa8c2d54516a,0xaaa8cf1561551555,0xb1aa3395d6a8cd15,0xdaa334516a8ce595,0x1e515462fc515519,0x5171b45a0d162b85,0x96d96735994d167b] := by decide +kernel
theorem a36 : R 288 7 (p [0x15198,0xcf26a8cd519aaa8c,0xe46acb535515daa8,0xa2d55466a8ce5a9a,0xa334576a8cd145aa,0x335466ae2ac2aa2a,0xcbea2ea2a8cafea2,0xaa32a2e368b15a2d,0x6bb15b2ce6b3535,0xd167b573dc5f573d,0x5cf681d5cf615d47,0xf573db6affab9f23,0x509d5cf573d5cf61,0x5d5cf6dab9f23573,0xd857573d357573d0,0x17573f078391973e,0x327e2f271bc99eda,0x6831596d96735994,0xd55534f558075515,0x5519c8e5d9aa8c2d,0x5455629ec6a53cb4,0x345565cba2acbb3a,0x1d4d185aad768a2d,0x56e1c66f7bb00f43,0x45546569a0d78f57,0x7d78f2daf1e2b659,0xcd66535e3cf6a8cd,0x519cbb354668c2d5,0x19a28b5466a8cd5c,0x5585545554672396,0xa6aa2bb55145aaae,0x7ca63479455191cc,0x68aa8ca8b15a2d06,0x8b15c2c56cb39acd,0x4d7459ed519aa335,0x6c6a8ce161aa3345,0x16a8cd557119ab0a,0xa8aaaab88ce47ca9,0x6eaa2aab9fecbc97,0x1e8abae28aa8ca8b,0x65a2d068b71b8cb6,0xf365ab4e5345ead1,0x4534747546145185,0xa2bb65f7ca96f08c,0xdd70b0d1b1aed49f,0x655709ae185a2abb,0xc2892d570c2d573b,0x85570eb0a2d9d9ba,0xd8e769a0d5bf5c1d,0x5bf2db2ce6a7b94d,0x5bf15ab7e7b5466a,0x8cd5b1aa33c54af5,0x4668a2d519aaae2a,0xc23355155557195a,0xb08cdd68aaae7dbc,0xd2ea2aeaea2aa32a,0x2d668bb5a2ee773e,0xdaa6f1395acd1733]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk B p11u2d1 p11u2d2 295 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem a0 : Q 0 [0x116b3f45c2d,0x16f357fa2d8629f4,0x5cad172b4afa2f27,0xb458a5d1628f45c,0xad172b4afa2d6eef,0xb7db0d40f0b5cbb5,0x9c27f5b95d6e5695,0xfadb05e5695f7dca,0xd2bfd358fac7e36d,0x341c7dd54ecb39ac,0xd3aeb1f3dac7c563,0x31438cc66b9719e4,0xd3ee33d989fc670b,0x13b8cd16331989bc,0x67934fb8cc4ce331,0x2f8cd1633d9895c6,0x6b9785893c66b97d,0x9ece16b0f85ae5da,0xce1374a3c2e470b7,0x5acfe36e475ebacf,0xe9738f2db8fd8beb,0xbf4abacfe6624711,0xf88dc45e22710f88,0x5fa620f103f4c3fe,0x1f70f7879fa7930e,0xf875c39e1c70dfa5,0xdc36e1af0d3867c3,0x2eb770c7861c2fea,0x6f0bb85bc2ce15f0,0xab853c28e13f09ba,0x6fd82e0df4dfa6fd,0x37e9bf4dfa57d37e,0xa9771a5fda683719,0x6d36f1351394c25e,0x127687ccd28e11f9,0xd845e769675bfb3b,0xdbdf3bc9a59d96f3,0xb087841e775b9d83,0xfc1eed47077cef26,0xd479d839d48f5b9d,0xb63d96e947677b63,0xd28ea07587d6d28f,0x5b4afa59d6fe9bf6,0xb837eb6967ada59,0xc571b69dac565b78,0xfacde3e7359a75de,0x3eb1745acfd170b4,0x5bcdb5e8b61835d1,0x72b45cad2be8bc9c,0x2d16a4745833d172,0xb45831e5695f45ad,0xddf6fb6182fe570b,0x95a57e16cb74dfd6,0xeb6c174afcaeb72b,0x4afd6d63eb1f8db9,0x1d06ad72dc7fce6b,0xbf29ac7cf6b1f56b,0xc8c16f23057c8ec6,0xb7f677b7be47934b,0x3b2de460a704fc8d,0x772304b823e47630,0x43c8d6eed4703fc8,0xc0ef235d81be46d8,0xf65bc8d72ed8f4a3,0x819c0bf5b91a6fc0,0xaf635bfa6fd2cf5b,0x60ba57eb603fa9b8,0xd2fed341b8d78ef1,0xf65bc7d96a276bfb,0xc7d76e8b59fa2e16,0x8b79abfd16c357fa,0x2e568b95a57d1793,0x85a2c09e8b4bba2e,0x568b023cad2be8b5,0xbbbedf6c3503cad2,0xbf0b95a57e16cb74,0xdfd6e575b01fcad2,0xbf5b60bf4d52eaef,0x58fc6dc8ebd756ba,0xa9dc7f13893a75d6,0x3f3358fab5dd6037,0x75ecdd6967017bae,0x76a9760bb7bdd793,0xe9b05dd6f375809d,0xd601f75cec02eebc,0x9a5ddd6f375803d2,0x8e947677bad72ea6,0xf503bedd6967003d,0x4d6fe9bf4b3d6ea7,0xd354babbd5fe9e7f,0x9af9ee7db4dbbbfd,0x5feb389394d5fe7b] := by decide +kernel
theorem a1 : Q 8 [0x30b983d8,0x66072ff97dcbde5e,0x72ef975d865cf2e3,0x96fcb6ec3c996bcb,0x4e59f51f965d47ea,0x3f5bb94bd2eea3f2,0x4f90dc7be2ff17b9,0x63c7ae5872bf8a3c,0x4be1b707395dc33e,0x56f60b833c0ee977,0x4bba5dd2be97754b,0x8ae37f3dd8acb6cb,0x39acca65672afab5,0xcf633c9ae5dbde33,0xc98cf26332ab8cdd,0x654f19951ca7e334,0x58cdb6ecb719addd,0xaee53719e4d1695f,0x19e4db6e336bb8cd,0x47eb77297a2c6649,0x7217a8bd48e8b198,0x6bd48e8b91a2dd62,0xb8db61d66d87418a,0xcb6cb89acd38ed87,0x99a2d2be8b85a2de,0x6aff45b0ca4e8b95,0xa2e5695f45e4e168,0xb523a2d2ee8b45ad,0xdd2befb7db0c5df2,0xb45cad2be8b65b86,0x3eb72b5d81be5695,0xf5db05e56f395a57,0xde6b1f58fc6e3de8,0x356b96dc7e735df9,0x4d63e7b58fab5c67,0x935cbb7bc679319e,0x4c6651f19baca2e3,0x3287941c668b1993,0xfdb6ecb719e4e764,0xf719addd47e4ef19,0xe4db6e336bb939c6,0x6a3f19a2d6ee95f2,0x47d4c78e2e7458cc,0x30f3b45831e468b0,0x23bac571b6c3b4db,0xed315aa9d967359,0xa75db0ebb7d9937e,0xa7b3a9a51c9ae967,0x4a3933ea7937d931,0xea6fba9ecc97e4b7,0x6a3a51c95e4a75bb,0x927c92efb247b63c,0x83ecb77d8b1c57ef,0xbd985fdb1efb6c7b,0xec2ae48723fbed2b,0xfb35bfbec01e2b8d,0xb4d062b2db2ce62b,0x15acca6ad73d91dc,0x8df53d9ae5dadede,0xfa9e4c8cf534a3c0,0x5ea645f22bd4df75,0x380f913ea7932239,0xfdaef5321b90bdf,0x753537909f66cef7,0xda57f66b976c7907,0xd96e3bf15bbef66a,0x6f4a3bed28efb4a3,0xb8d2fed341c47d96,0xe3553c47e26a2729,0xc47f570b20baee16,0xbb7d903d76c3203e,0x8d863ff5de4d86bb,0x858fdc7de3e71efa,0x8bd863d71e7addd8,0x63c77d8efd40e2af,0x153b0e16177503b0,0xc2ae3b760bb0c0ce,0xc3537b0d2befb54b,0x8ae36d3418acb6cb,0x39acca62b15ab5cf,0x63af1d38e7c72eb9,0x71c7b7beb7931c38,0xdfc6ee36f1b38d7c,0x6ae34fad8d1c67e3,0x37197a91d6ee3271,0x8f8c5c61e30717f8,0xbdd48e2ef1738b7c,0x5aeb0f677a81c59e,0x95f6f7ac3d72e2c7,0x15f8add40e2af153,0xa81d61e16f0b3ac3,0xc17e05f503a81ee6,0x9e7f9a0d66b3b9d2,0xd36e7359acdbbe7b] := by decide +kernel
theorem a2 : Q 16 [0x3a79c3cd3,0xe6272eb94fcfde5b,0x73f3949ca0e4c722,0xb901c69e7df3eb8a,0x7c4ee2070839f3c3,0xce7c706b827d5fec,0x173df9edda683159,0x6d96735994c5698f,0x56b9ec667af19e4e,0xc6cb719e4e767a71,0x9e4d1695f19e4c66,0x79f19d8c673b3cb8,0xce579354ba2c6763,0x199a5c66c319a2c6,0x753a9e8eb68b19f4,0xe768b91a2dd695f5,0x9a57ee7f3b5dcfb6,0x9b789ac7d6695f99,0xa2d67e8b85a2d2be,0xf357fa2d8678f45a,0x2f2695f85a2cd1e8,0xb2d7a2e568b95a57,0xd16b777dbed86347,0x95a2e5695f45ae5c,0x3bf5b95aee5695f5,0xdb05e56f395a57de,0x6a9758fc6da68315,0x96d96735994d63e7,0xb58f8ac66b9719e4,0xec6cb719e4dd6a97,0x19e4d7678719e4c6,0x6b9719d8cefe3375,0xaa5c66bb3bb8cd17,0x934afd8c66687199,0x69c668b1993fea75,0x35d8cfd16330ebce,0xd172304ba2dd695f,0x3b7a57c56d35eb8a,0xd54ecb62facd3ae9,0x5f70fa7dcece9f74,0xfbd8d3ee75fb1e4f,0x66757b1c2ce9f638,0x5d8db6eb7737b99f,0xdb6e59f6dbc2db6f,0xb3223c2c64e31f85,0xa7df664af3a3b3be,0x163d739f9cde1695,0xf4fbae5c39e0ff85,0x823e1602715c6da6,0x831596c562b659cd,0x665356b9ec67935c,0xbb7bc679319e4c66,0x72f199c9ce3e3338,0xb9c3c668b19b5dce,0xe33c9a8fcdfe335,0xbba2d2be33c9b6dd,0x6ee6f76bb8cd47e3,0x3458cc97e43f1fb8,0xc5d16330e383dd17,0x2345bac571b6c3b4,0xdb0f6b15af1d9673,0x5994db0e7b3779b9,0xd28e6df36b9b3cd8,0xe94735faa5cd6e6a,0xf4a3e4cd4e69f34b,0x9a3cd0e67f6bbb5d,0xd6ef01730f965dae,0xea476bb939c96ed7,0x733b92bccde6671f,0x78c3c52e2670dfb5,0x1d48ed4703f997c3,0x3e657327a91d2bed,0x475bf813c03e2b8d,0xb4d062b2db2ce664,0x731facca6ad73d8c,0xf26b976f78cf2633,0xc98ccc6e339dadfc,0x6662f3138cd16336,0xdbb2dc679351fac7,0xc679345a57c66b77,0x6db8cdaeeb7780b9,0x87d47e33458cda8f,0x531f38c1d16334bb,0xced172345bac571b,0x6c3b2db0fbb1596e,0x70e9a75994db0e7b] := by decide +kernel
theorem a3 : Q 24 [0x1,0xd9f266e7c9983f26,0x95fc9a49d23ed6f3,0x57a45d21e5b7483a,0xcfd72e8ff26f91bc,0x82e3a759f8a1c47e,0x11f59f82dd67e037,0x69a0c56a5f1596d9,0x6735994d5ae7bb1b,0x2dc67939da3dc679,0x395a3bc679345a57,0xc679319e4f276319,0xbad14e3395a0bc66,0x8b19a7dc6694719b,0xc668b19d4ea6bb1,0xcfa2c662379da2e4,0x68b75a57da695f15,0xacfda62b2db2ce6b,0x329a57cf69f7473d,0x8ec7935bfecd13f6,0x385a09ec70bb19df,0xd3ee72f4fb9d7d1b,0xeb7736f98dcc0e55,0x785947f66467858e,0x1c6ff0b4fbecc99e,0x8d7677c2c7fe8cf6,0xd7c2d2be9f75cb88,0xbc22f0b057c2f662,0xb8db4d062b2d8ac5,0x6cb39acca6ad73d8,0xcd18e33c9d4d17e3,0x3c9aed16e33c9a2d,0x2be33c98cd15e33b,0x1e4d6ff5344b8cd7,0x681f19a2d2be33b1,0x8ccdae332ff8cd16,0x33a9d4d76377458c,0xc44f3b45c8d16eb4,0xaf8ad2be2b69a0c5,0x62b659cd669574af,0x9edd6d6f75a29f66,0x89fa9a25e77935bf,0xbed02f3b3cbbcd5f,0xeeb54becce4e6cf9,0xdced52eeb5bb97dd,0xd6f375a51d28e947,0x267ecd11efb1b7bc,0xf6621f4b3bcd2cef,0xb0fba59d5fef34af,0xd4d87eb7f443bcd2,0xceaff4bfb4d062b2,0xdb2ce6aff15acca6,0xaff3d9d5ce3e6c75,0xbfb05cd5e87f2f79,0x53d5fe51726bc05d,0xee86f2078d9d5fe,0x27f10bb2ddb5ecb7,0x433879d0beaff677,0xa15d5fe02f69a0c5,0x65b659cc56a57599,0x4d5ae7b19a13c679,0x3b1b2dc679395a11,0xc679345a57c67931,0x9a0fc676319cef26,0xb7f95a03c668b19d,0x8c6694719979c668,0xb19a59ea6bb1afa2,0xc67d39da2e468b75,0xa57d9695f71b4d06,0xe32dabfd96a2729a,0x57f570b41bcad05f,0xb413aed03efb40b,0xcad01f2bc9aa5d86,0x78f5d9dde1671735,0x398bcbbe54761971,0xd00eb7761943df64,0x5f618d5d863ff859,0xffd870b107843d86,0x1f73fbb05d860a76,0x1f4d8695f7daa5c5,0x69e769a0c565b659,0xcd6653158ad5ae7b] := by decide +kernel
theorem a4 : R 32 1 (p [0xcf27934fba39,0xc668af75b5bc6683,0xf85a0dc6679f45ac,0xfc66b974fb8ccdde,0x3330b8cd16334fb9,0xd7c6693775aa5c66,0xd6f85971c66b3f45,0xa57c66e87c9a4bf6,0x6477858ebd163312,0x3a51d172345bad67,0xf1b69a0d67e2b159,0x6d96735994d67e7b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk B p11u2d0 p11u2d1 33 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem a0 : R 0 1 (p [0x8387f87b877873,0x86f86b86786385f8,0x5b85785384f84b84,0x784383f83b837833,0x82f82b82782381f8,0x1b81781380f80b80,0x78038ae36d3418ac,0xb6cb39acca654e7b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [9]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835908215071769911 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127271__k14

open PEqualNP.Outside.V_meta_127271__k14 in
theorem PEqualNP.Outside.V_meta_127271__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835908215071769911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835908215071769911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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
