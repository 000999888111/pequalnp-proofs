import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130120__k13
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
def target : Nat := 18446655015575194881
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
    have cert : Matrix.binateCliqueM (rootState 7 u).words 35 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 35 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [2, 10, 14]) run (by decide +kernel)
    have two : successiveDrops target 0 [2, 10, 14] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0x7) (L 0x100228) (L 0xab) (L 0x74d140) (L 0x1ef2ca4) (L 0x2ca20c8) Z Z) (N (L 0xf) (L 0x9b) (L 0xd3eca0) (L 0x20c9240) (L 0x65) Z Z Z) (N (L 0x4b) (L 0x12c20a0) (L 0xd2ce28) (L 0x34d6d0) (L 0x32d140) Z Z Z) (N (L 0xd3ce28) (L 0x12b) (L 0xd3c75c) (L 0x114d2c0) (L 0x9b6ca0) Z Z Z) (N (L 0x92ce28) (L 0x1ef2ca0) (L 0x92d228) (L 0x212cc20) (L 0x1961cd0) Z Z Z) (N (L 0xdb6ca0) (L 0x97) (L 0xda6ca0) (L 0x1002c0) (L 0x115) Z Z Z) (N (L 0x2ca20c0) (L 0x21a6ca0) (L 0x228e3c) (L 0x53c400) (L 0x32d228) Z Z Z) (N (L 0x24d1440) (L 0x73eca0) (L 0x1a28e3c) (L 0x114d6d0) (L 0x164d140) Z Z Z)) (N (N (L 0xb) (L 0x25) (L 0xb3) (L 0x93ce28) (L 0x1ef2cb4) Z Z Z) (N (L 0x1b) (L 0xe28240) (L 0xe28100) (L 0x22c1240) (L 0x6b) Z Z Z) (N (L 0x203) (L 0x29) (L 0x22b) (L 0x5b6ca0) (L 0x32eca0) Z Z Z) (N (L 0x183) (L 0x1f) (L 0x1aa2000) (L 0x114d2c8) (L 0xcf2ca0) Z Z Z) (N (L 0x20c1240) (L 0x14412c0) (L 0xe29a60) (L 0x25b4c20) (L 0x1aeaea8) Z Z Z) (N (L 0x123) (L 0x37) (L 0x1441a28) (L 0x1020e0) (L 0x119) Z Z Z) (N (L 0x229a60) (L 0x2020c0) (L 0x34d2c0) (L 0x73cdb4) (L 0x40012c) Z Z Z) (N (L 0x21c5140) (L 0x8d) (L 0x212c920) (L 0x114d6d8) (L 0x1ce2ca0) Z Z Z)) (N (N (L 0x13) (L 0x32ce28) (L 0x2cf1c60) (L 0x9a2000) (L 0x20a0920) Z Z Z) (N (L 0x1a28200) (L 0x21b) (L 0x144124c) (L 0x22c9200) (L 0xe3) Z Z Z) (N (L 0x8b) (L 0x18b) (L 0xdbeea8) (L 0x92c3c0) (L 0x34d440) Z Z Z) (N (L 0x2ca2000) (L 0x105) (L 0x2ca61c4) (L 0x16daea8) (L 0x11414c0) Z Z Z) (N (L 0x1961a28) (L 0x25b6ca0) (L 0x20c1200) (L 0x2c28200) (L 0x1c60928) Z Z Z) (N (L 0xc3) (L 0xc28200) (L 0x20c1440) (L 0x2020e0) (L 0x149) Z Z Z) (N (L 0x8f) (L 0x11412c0) (L 0xe3c75c) (L 0x75d5d0) (L 0x40014c) Z Z Z) (N (L 0x73ce28) (L 0xcb) (L 0x1d) (L 0x12c61a4) (L 0x21c1440) Z Z Z)) (N (N (L 0x43) (L 0x15) (L 0x51) (L 0x12c0200) (L 0x21c1140) Z Z Z) (N (L 0x17) (L 0x49) (L 0x2eaa2c8) (L 0x61) (L 0x10d) Z Z Z) (N (L 0x113) (L 0x1441228) (L 0x2ca0200) (L 0x92da28) (L 0x3a4920) Z Z Z) (N (L 0x63) (L 0x187) (L 0x91) (L 0x1eeaea8) (L 0x12414c0) Z Z Z) (N (L 0x32cc20) (L 0x1020a0) (L 0x147) (L 0x2cb4d3c) (L 0x1c61aa8) Z Z Z) (N (L 0x20b) (L 0x233) (L 0x2d) (L 0x34d1c0) (L 0x1a1) Z Z Z) (N (L 0x143) (L 0x283) (L 0x1141a28) (L 0x75d6d0) (L 0x4002c0) Z Z Z) (N (L 0x92c34c) (L 0x193) (L 0x209) (L 0x155d6d0) (L 0x21c4100) Z Z Z)) (N (N (L 0x23) (L 0xc2092c) (L 0x67) (L 0x144114c) (L 0x2c2c34c) Z Z Z) (N (L 0x10b) (L 0x403) (L 0x127) (L 0xa5) (L 0x1a3) Z Z Z) (N (L 0x2b) (L 0xc209a4) (L 0xd) (L 0xc209ac) (L 0x3c1220) Z Z Z) (N (L 0x1c61a28) (L 0x1141228) (L 0x12ce28) (L 0x20a0c20) (L 0x124d1c4) Z Z Z) (N (L 0x93) (L 0x928200) (L 0x163) (L 0x19) (L 0x2000228) Z Z Z) (N (L 0x34d240) (L 0x73cc20) (L 0x2f) (L 0x34d2c8) (L 0x1012c0) Z Z Z) (N (L 0xa3) (L 0x1020c0) (L 0x114c32c) (L 0x9a6cc0) (L 0x53eca0) Z Z Z) (N (L 0xe29240) (L 0x11412c8) (L 0x313) (L 0x155d6d8) (L 0x21c5440) Z Z Z)) (N (N (L 0x83) (L 0x400228) (L 0xc7) (L 0x1a28100) (L 0x2cb65d4) Z Z Z) (N (L 0x33) (L 0x207) (L 0x229240) (L 0x111) (L 0x28b) Z Z Z) (N (L 0x47) (L 0x11414d0) (L 0x4f) (L 0xe282c0) (L 0x4012c0) Z Z Z) (N (L 0x213) (L 0x185) (L 0x32c9a4) (L 0x20a2c3c) (L 0x1461a28) Z Z Z) (N (L 0x303) (L 0x21a4c20) (L 0x191) (L 0x3b) (L 0x22c924c) Z Z Z) (N (L 0x223) (L 0x53ce28) (L 0xa1) (L 0x3c5140) (L 0x12c34c) Z Z Z) (N (L 0xc5) (L 0x24c1440) (L 0x12ca2a8) (L 0xd3e4d0) (L 0x74d240) Z Z Z) (N (L 0x124c32c) (L 0x2c1240) (L 0x229a20) (L 0x1c61228) (L 0x21d1440) Z Z Z)) (N (N (L 0xe28200) (L 0x117) (L 0x14b) (L 0x1db6ca0) (L 0x4d) Z Z Z) (N (L 0x32c920) (L 0x45) (L 0x32c100) (L 0x228920) (L 0x309) Z Z Z) (N (L 0x87) (L 0x2020a0) (L 0x109) (L 0xe29a40) (L 0x92eca0) Z Z Z) (N (L 0x34d140) (L 0x243) (L 0x72c920) (L 0x20a2cb4) (L 0x15d1440) Z Z Z) (N (L 0x53) (L 0x12414d0) (L 0x34d1c4) (L 0xd3) (L 0x2ca0100) Z Z Z) (N (L 0x22c9240) (L 0x14412c8) (L 0xd1) (L 0x4020a0) (L 0x32c400) Z Z Z) (N (L 0x9a6ca0) (L 0x85) (L 0x16d2ca0) (L 0xdb6cc0) (L 0xd3eea8) Z Z Z) (N (L 0x164c32c) (L 0xe2c34c) (L 0x2e1a60) (L 0x1ef0e28) (L 0x24d0400) Z Z Z)) (N (N (L 0x103) (L 0x189) (L 0x3c1240) (L 0x20c1140) (L 0x59) Z Z Z) (N (L 0x27) (L 0xc9) (L 0x72cc20) (L 0x229a40) (L 0x311) Z Z Z) (N (L 0x107) (L 0x89) (L 0x9aeea8) (L 0xe3cdb4) (L 0x96da28) Z Z Z) (N (L 0x11b) (L 0x1cf2ca0) (L 0x921a28) (L 0x20c124c) (L 0x1960c28) Z Z Z) (N (L 0x10f) (L 0xa7) (L 0xc21a28) (L 0x153) (L 0x95) Z Z Z) (N (L 0x1228200) (L 0x1efaea8) (L 0x228e2c) (L 0x4020c0) (L 0x32d220) Z Z Z) (N (L 0x21a4920) (L 0x30b) (L 0x1a28e2c) (L 0xe2c9a4) (L 0x14d2ca0) Z Z Z) (N (L 0x133) (L 0x196da28) (L 0x34c100) (L 0x1ef2c3c) (L 0x2ca2040) Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xffffffffcccccccc) (L 0x555555555555) (L 0xffaaffaaffaaffaa) (L 0xffffffff0a0a0a0a) (L 0xaaaaaaaaa8a8a8a8) (L 0xeeeeeeeeeeeeaaaa) Z Z) (N (L 0xffffaaaaaaaaaaaa) (L 0x303030303030303) (L 0xaaaaaaaa) (L 0xffffffffffffff00) (L 0xbbbbbbbbaaaaaaaa) (L 0xfafafafafbfbfbfb) Z Z) (N (L 0xff00ff00ff33ff33) (L 0xabababababababab) (L 0xcccc8888cccc8888) (L 0xaaaaaaaaaaaabbbb) (L 0xfafaf0f0fafaf2f2) (L 0xffaaffaa00000000) Z Z) (N (L 0xcccc0000cccc0000) (L 0xffff0000eeee0000) (L 0x330033) (L 0xf0fff0fff0fcf0fc) (L 0xfffafffafffafffa) (L 0xffffeeeecccccccc) Z Z) (N (L 0xfffffffffafafafa) (L 0xcccccccc00000000) (L 0xff00ff00000000) (L 0xff00ff00ff00cc00) (L 0xfffffafa00000000) (L 0xffffffffeaeaeaea) Z Z) (N (L 0xffffffff0000ffff) (L 0x3030303) (L 0xf0f0f0f0ffffffff) (L 0xffff0000ffff0055) (L 0xfffffffff000f000) (L 0xffffffffff88ff88) Z Z) (N (L 0xf0f00000f0f) (L 0x55005500550055) (L 0xff00ff00aa00aa00) (L 0xf0f0f0f) (L 0x55555151) Z Z Z) (N (L 0xfffffffffcfcfcfc) (L 0xdddddddddddddddd) (L 0xffffaaaa00000000) (L 0x5500550055555555) (L 0xaaaaaaaaa0a0a0a0) Z Z Z)) (N (N (L 0xfafafafafafafafa) (L 0xff00ff33ff33ff) (L 0xffccffccffccffcc) (L 0xffffffff11111111) (L 0xaaaaaaaaaa88aa88) (L 0xf0f0f0f0f0fff0ff) Z Z) (N (L 0xffff0000ffff) (L 0x5555555500000000) (L 0xffff0000cccc) (L 0x1010101) (L 0xcccccccccccc0000) (L 0xfafffafffafefafe) Z Z) (N (L 0xaaaaaaaabbbbbbbb) (L 0xffffff0000000000) (L 0xccccccccffffffff) (L 0xaaaaaaaaaabbaabb) (L 0xfafafafaffffffff) (L 0xffeeffeecccccccc) Z Z) (N (L 0xffffaaaaffffaaaa) (L 0xffffaaaabbbbbbbb) (L 0x550055) (L 0xf2f2f2f2f2f2f2f2) (L 0xffff000011111111) (L 0xfffffafaf0f0f0f0) Z Z) (N (L 0xfffff0f0fcfcf0f0) (L 0xf000f000f000f000) (L 0x505050500000000) (L 0xffaaffaaeeaaeeaa) (L 0xfffffafaaaaaaaaa) (L 0xffffffffeeee0000) Z Z) (N (L 0xaa00aa00aa00aa00) (L 0x3333333300000000) (L 0xf0fff0fff0f0f0f0) (L 0xfffff0f0fafaf0f0) (L 0xfffffffff0f00000) (L 0xfffffffffff0fff0) Z Z) (N (L 0xababafafababafaf) (L 0x101050501010505) (L 0xff00ff00ff00ff33) (L 0x33ff33ff) (L 0xf0f0f0f0f0f) Z Z Z) (N (L 0xff00ff) (L 0xf0f00000f0f00000) (L 0xffffaaaaffff8888) (L 0x7777777777777777) (L 0xaaaaaaaaaa00aa00) Z Z Z)) (N (N (L 0xffffffffaaaaaaaa) (L 0xffccff00ffccff00) (L 0xfff0ff00fff0ff00) (L 0xffffffffa0a0a0a0) (L 0xaaaaaaaaaaaa8888) (L 0xf0f0f0f0f1f1f1f1) Z Z) (N (L 0xaaaaaaaa88888888) (L 0xaaffaaffaaffaaff) (L 0x2222222222222222) (L 0xf0f0f0f00000000) (L 0xcfcfcfcfcccccccc) (L 0xfcfcf8f8fcfcf8f8) Z Z) (N (L 0xffff000000000000) (L 0xffffff00ffffff33) (L 0xf0f0f0f0fafafafa) (L 0xaaffaaffaaeeaaee) (L 0xfcfc0000fcfc0000) (L 0xffff0000fafa0000) Z Z) (N (L 0xfffffafafafafafa) (L 0xffffffffaaaa0000) (L 0x5050505) (L 0xfaaafaaafaaafaaa) (L 0xffff000088880000) (L 0xffffffffa8a8a8a8) Z Z) (N (L 0xfffffffff0f0f0f0) (L 0xf0f0f0f000000000) (L 0xa0a0a0a0a0a0a0a) (L 0xffccffcccccccccc) (L 0xffffff00ffaaff00) (L 0xffffffffeeeeaaaa) Z Z) (N (L 0xffffff00cccccc00) (L 0x5555555544444444) (L 0xf5f5f5f5f5f5f5f5) (L 0xffffff00ffffcc00) (L 0xffffffffff000000) (L 0xfffffffffffffafa) Z Z) (N (L 0xffff0000aaaa0000) (L 0xaaaaaaaaffffffff) (L 0xff00ff00ff03ff03) (L 0xbbbbbbbb) (L 0x303070703030707) Z Z Z) (N (L 0xff00ff00cc00cc) (L 0xfa00fa00fa00fa00) (L 0xffffaaffeeeeaaee) (L 0x88888888bbbbbbbb) (L 0xaaaaaaaaaaaa0000) Z Z Z)) (N (N (L 0x33333333) (L 0xffff0000ffff1111) (L 0xfff0fff0fff0fff0) (L 0xffffffffaa00aa00) (L 0xaaaaaaaaaaaaafaf) (L 0xf0f0f0f0f5f5f5f5) Z Z) (N (L 0xffff0000ffff3333) (L 0xffff) (L 0x4444444444444444) (L 0x1111555511115555) (L 0xeaeaeaeaeaeaeaea) (L 0xfefe0000fefe0000) Z Z) (N (L 0x3333333333333333) (L 0xffff0000) (L 0xffff0000ffff00ff) (L 0xc8c8c8c8c8c8c8c8) (L 0xfefef0f0fefef0f0) (L 0xffff0000fefe0000) Z Z) (N (L 0x8888888888888888) (L 0xff003333ff33) (L 0x77777777) (L 0xfafafafaaaaaaaaa) (L 0xffff0000bbbb0000) (L 0xffffffffaa22aa22) Z Z) (N (L 0xfcfcf0f0fcfcf0f0) (L 0xf0f0f0f0f2f2f2f2) (L 0x3333ffff3333ffff) (L 0xffff0000bbbb3333) (L 0xffffffcccccccccc) (L 0xfffffffff8f8f8f8) Z Z) (N (L 0xfffff0f0f0f0f0f0) (L 0xaaaaafafababafaf) (L 0xfaf0faf0faf0faf0) (L 0xffffffff88888c8c) (L 0xffffffffffff8888) Z Z Z) (N (L 0xaaaaaa00aaaaaa00) (L 0xafafafafafafafaf) (L 0xffff000033333333) (L 0x5000500050005) (L 0xd0d0d0d0d0d0d0d) Z Z Z) (N (L 0x5050505050505050) (L 0xfafafafaf0f0f0f0) (L 0xffffcccc00000000) (L 0xa8a8a0a0a8a8a0a0) (L 0xab00af00ab00af00) Z Z Z)) (N (N (L 0xff00ff00ff00ff) (L 0xaaaa0000aaaa0000) (L 0xffffaaaaffffbbbb) (L 0xffffffffcccc0000) (L 0xaaaaaaaaaaffaaff) (L 0xfa00fa00fa32fa32) Z Z) (N (L 0xff00ff00cc00cc00) (L 0x22222222) (L 0x5555555577777777) (L 0xa8a8a8a8a8a8a8a8) (L 0xeeaaeeaaeeaaeeaa) (L 0xfefeaaaafefeaaaa) Z Z) (N (L 0xeeeeeeeeeeeeeeee) (L 0x1111111111111111) (L 0xfffffafafffffafa) (L 0xeeeeeeeeaaaaaaaa) (L 0xfefefefecccccccc) (L 0xffff0000ffff0077) Z Z) (N (L 0xff000000ff00) (L 0x101010101010101) (L 0x50500000505) (L 0xfafffafffafffaff) (L 0xffff0000f0f00000) (L 0xffffffffaa88aa88) Z Z) (N (L 0xfffff0f0fffff0f0) (L 0xf0fff0fff0fff0ff) (L 0xccccffffcccccccc) (L 0xffff0000dddd1111) (L 0xffffffff44444444) (L 0xfffffffffa00fa00) Z Z) (N (L 0xff000000ff000000) (L 0xffffffffbbbbbbbb) (L 0xfafaaaaafafaaaaa) (L 0xffffffffc0c0c0c0) (L 0xfffffffffffff0f0) Z Z Z) (N (L 0xffffaa00ffffaa00) (L 0xbbbbbbbbbbbbbbbb) (L 0xffff0000aaaa2222) (L 0x55005511551155) (L 0xf0f0f0f0d0d0d0d) Z Z Z) (N (L 0xffffffff33333333) (L 0xfefefafafefefafa) (L 0xfffff0f000000000) (L 0xaa00aa00bb33bb33) (L 0xccccc0c0ccccc0c0) Z Z Z)) (N (N (L 0x5555555555555555) (L 0xffffaaaacccc8888) (L 0xffffccccffffcccc) (L 0xffffffffcccc8888) (L 0xaaaaafaf88888c8c) (L 0xfaf0faf0faf2faf2) Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xfefefefefefefefe) (L 0xaa88aa88aa88aa88) (L 0xaa00aa00aa22aa22) (L 0xeeee0000eeee2222) (L 0xfefefefe00000000) Z Z) (N (L 0xffffffff88888888) (L 0xafafafafaaaaaaaa) (L 0xffffffff55555555) (L 0xf000f000f030f030) (L 0xff00ff00ffffffff) (L 0xffff0000ffff0101) Z Z) (N (L 0x11111111) (L 0xa0a0a0a0a0a0a0a0) (L 0x50501010505) (L 0xfcfcfcfccccccccc) (L 0xffff0000ffaa0000) (L 0xffffffffaaaa2222) Z Z) (N (L 0xeeeeaaaaeeeeaaaa) (L 0xffffaaaa88888888) (L 0xccffccffcccccccc) (L 0xffff0000eeee2222) (L 0xffffffffaaaa8888) (L 0xfffffffffaaafaaa) Z Z) (N (L 0xffffffffff00ff00) (L 0xffff3333ffff) (L 0xfafaf0f0fafaf0f0) (L 0xffffffffcc00cc00) (L 0x505) Z Z Z) (N (L 0xffffff00ff00ff00) (L 0xc0c0c0c0c0c0c0c0) (L 0xffff0000ffff0033) (L 0x1010f0f01010f0f) (L 0x1111111133333333) Z Z Z) (N (L 0xeeeeeeeecccccccc) (L 0xff00ff0000000000) (L 0xfffff0fffcfcf0fc) (L 0xaaaa0000aaaa2222) (L 0xcccccccccccc8888) Z Z Z)) (N (N (L 0xffffff00ffffff00) (L 0xcccccccc) (L 0xffffffffffffaaaa) (L 0xffffffffffaaffaa) (L 0xaaaaffffaaaaaaaa) (L 0xfafafafac8c8c8c8) Z Z) (N (L 0x505050505050505) (L 0xffffcccccccccccc) (L 0xaaaaaaaaabababab) (L 0xaaaaa0a0aaaaa0a0) (L 0xfaaafaaafabafaba) (L 0xff00ff00fe00fe00) Z Z) (N (L 0xffffffffffff0000) (L 0xf8f8f8f8f8f8f8f8) (L 0xffffffffffffcccc) (L 0xf0f0f0f0a0a0a0a0) (L 0xffaaffaaaaaaaaaa) (L 0xffffaaaafafaaaaa) Z Z) (N (L 0xffff00ffffff00ff) (L 0xaaffaaffaaaaaaaa) (L 0xffff00000000) (L 0xff00ff00dd11dd11) (L 0xffffeeeeaaaaaaaa) (L 0xffffffffaaaaaeae) Z Z) (N (L 0x55555555) (L 0xffffff00ffccff00) (L 0xeeee0000eeee0000) (L 0xffff0000fcfc0000) (L 0xffffffffaaaaaa00) (L 0xfffffffffafa0000) Z Z) (N (L 0x3030f0f03030f0f) (L 0xf000f000f000f) (L 0xfafafafa00000000) (L 0xfffffffffefefefe) (L 0xf000f) Z Z Z) (N (L 0xaaaaaaaa00000000) (L 0xcccccccc88888888) (L 0xffff0000ffff0303) (L 0xf0f0f0f0a0a0a0a) (L 0x55555555ffffffff) Z Z Z) (N (L 0xf0f03030f0f) (L 0xff00ff00ee00ee00) (L 0xfffffafafefefafa) (L 0xaaaa0000bbbb3333) (L 0xeeeeeaeaeeeeeaea) Z Z Z)) (N (N (L 0xffff0000cccc0000) (L 0x50505050505) (L 0x3333) (L 0xffffffffffccffcc) (L 0xaaffaaff88cc88cc) (L 0xfafafafaeaeaeaea) Z Z) (N (L 0xffffffff) (L 0xaaaaaaffaaaaaaff) (L 0xaabbaabbaabbaabb) (L 0xaaaaaaaaaaaaaaff) (L 0xfafa0000fafa0000) (L 0xff00ff00ff01ff01) Z Z) (N (L 0xffffffffeeeeeeee) (L 0xff00ff00ff11ff11) (L 0xff) (L 0xf0f0f0f0c0c0c0c0) (L 0xfffaff00fffaff00) (L 0xffffaf00ffffaf00) Z Z) (N (L 0xffffaaaaeeeeaaaa) (L 0xcc00cc00cc00cc00) (L 0xffffffffffff) (L 0xff00ff00fc00fc00) (L 0xffffeeeeeeeeeeee) (L 0xffffffffc8c8c8c8) Z Z) (N (L 0xff000000ff) (L 0xffffffff22222222) (L 0xf0f0f0f0f3f3f3f3) (L 0xffff0000ffcc0000) (L 0xffffffffdddddddd) (L 0xfffffffffafaaaaa) Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0x33003300330033) (L 0xfafafafaf8f8f8f8) (L 0xf0f) (L 0x770077) Z Z Z) (N (L 0xffff00ffcccc00cc) (L 0xddddddddcccccccc) (L 0xffff0000ffffffff) (L 0x5454505054545050) (L 0x88888c8c88888c8c) Z Z Z) (N (L 0xaaaaafafaaaaafaf) (L 0xffaaff00ffaaff00) (L 0xffffffaaaaaaaaaa) (L 0xaaaa8888aaaa8888) (L 0xeeeeeeee00000000) Z Z Z)))
def p8u4d0 := pageBank E 12 1 9 (L 0x1fc)
def p8u4d1 := pageBank E 11 11 14 (L (p [0x3ec1ff,0x5dc87ee0fb55ecb,0xbb776e9eb37ecdf3]))
def p8u4d2 := pageBank E 10 52 23 (N (L (p [0x101ba66087e8,0xc107d18157a30177,0x4607768c14f5040d,0xe33043e46083c8c0,0xab9180bb2303ba46,0xa788006fd0001fa])) (L (p [0x282a7410772c,0x60eedb821da7041b,0x4e05569c05cd0c29,0xeb1053974087aa81,0x7550156aa017554,0x7728206f58c0df3])) (L (p [0x3fb61083ac,0x6107d8821db1041b,0x60087e820ab58c15,0x7b102ab6a085e941,0x3d040bab1817762,0x2e6ca10dd1420ba])) (L (p [0x13d61,0x1bb0027fd8405cc])) Z Z Z Z)
def p8u4d3 := pageBank E 9 90 30 (N (L (p [0xc1407724,0x1809e2206083880,0x184ff2c1013bc881,0x8156220602e88818,0x1dc200607f480040,0xdea003037c80080d,0xd200602ee400003e,0xa00001fe800005da])) (L (p [0x13fe9,0x1820d201013be88,0x18156a606055c901,0x8155220602ea9818,0xbb240602e4b0142,0x1b9206077298181d,0xd200007f6b0380b9,0x96060a78901829c2])) (L (p [0x614083a9,0x5021ca000027a90,0x5020ca010023a985,0x156a41405529850,0xbaa41402e298501,0xdca006027a880c0c,0xe32020370c81820e,0xa606083c901821d2])) (L (p [0x40508669,0x14209a205054a98,0x14153a4050546803,0x809ca2030732c038,0x4fda20e083298382,0xda20e0552983815,0x5a20e02e298380b9,0xa01413fa80501fca])) (L (p [0xa025a8,0x80c146b00a13de88,0x8154b00f0556882,0x8206a60a081e9028,0x215a40a081680140,0x9aa20302aac0144f,0xba20202e2c03c0b9,0xa205082a981420ba])) (L (p [0x3023ac004,0x4eeb0020272c0041,0xfcb2020832c03c21,0xda00f0836800420e,0xa003083e800821da])) Z Z)
def p8u4d4 := pageBank E 8 51 37 (N (L (p [0x80c0,0xc05514040602e080,0x60701393018181cc,0x2000020fe540c0e0,0x2e24000781732000,0x501fc90040c27710,0x20607f080101819,0xc4008080dc20040c,0x5d48060602ec400,0x80dd40000405ca])) (L (p [0x41,0xc27654060e051280,0xe0509eb3018380a8,0xa0380a27cc8280f0,0x87240001811d4000,0x809ca0082004650,0x280e13f240303011,0xc40101809c28080c,0x10610000113baa03,0x3028c5010181542])) (L (p [0x40,0x410650060a021a80,0x10509cd401028094,0xa0041e0aa54040a0,0x81280f05042b2018,0x1408aa0040a27550,0x405026280107817,0x1501014208a03c0a,0x10ccc0605050aa02,0x282a140183808ca])) (L (p [0x27023a800,0x7813940083c20ca])) Z Z Z Z)
def p8u4d5 := pageBank E 7 6 38 (L (p [0x1c270232,0x5070284e49c0c0e0,0x23040003c09c9002,0xf02e25018180aa1]))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 26 15 (N (L (p [0xbf6176dcfda,0xbfb43f483e8afd15,0x7a17f42ee8efd1dd,0xa53f4a7a86fd0df2])) (L (p [0x13fdaf,0xfbbbf71fec1fd83e,0xbdff61fec7ddb3fb])) Z Z Z Z Z Z)
def p9u3d2 := pageBank E 10 222 27 (N (N (L (p [0x30177213037,0xc82e06f90b80df21,0x181be401037c8020,0x6f101895f24b01be,0x407036c83206f901,0x879d25581be40646,0x7c8f206f90180bf1])) (L (p [0x8b041f402083,0xe804106d2a420fa0,0xe041f415083e8204,0x77524820fa08225f,0x473083e8260abd05,0xc157a0082bf40105,0x7a8060afd0013ffa])) Z Z Z Z Z Z) (N (L (p [0x312bf400257,0xe80096fd01c0dba0,0xc81bf402037c8040,0x6ed0080dd2030f3b,0x4001e76800abfd07,0xdf20a81be40046,0x7e80079fd0180bf9])) (L (p [0x45bf402087,0xe80410ed00153fa0,0xe043f415087e8204,0x7f50008fea0024bf,0x41044fe80089fd00,0xe7fa03841741908,0x3e820547d2e020fa])) Z Z Z Z Z Z) (N (L (p [0xa1abd4001ef,0xa80e14d500829ea0,0x1053941445fa8ea1,0x4f504c0dfa0b81bf,0x42e037e84606fd00,0x40dfa0081bd43703,0x7c80606fd00c0df2])) (L (p [0xb857f6010af,0xac0055fd04c20fa0,0xb841f42e083e8461,0x7d00421ea00841f,0x401083a86e107d00,0xc21fa01841f40708,0x6e80054fd00171fa])) Z Z Z Z Z Z) (N (L (p [0x1853f400357,0xe83214f500829da0,0xe053d4150a7a8008,0xbfd000ebfa0a043f,0x214077642614f505,0xc29ea17053d4230a,0x7a86e14f500c29ea])) (L (p [0x80bd60007f,0xe82602ed85c05db1,0x80bb6010176c020,0x2e580c05db0380b3,0x6020cf6c040fed00,0x1fda00873d6000b,0x7ec00167d801f5fa])) Z Z Z Z Z Z) (N (L (p [0x1703bb401077,0x68020ee50dc1dda0,0x183bb40e65f680e0,0xecd0641dda0e03bb,0x415077681ca3ed00,0xe9da0702bb20e02,0xf642e14fd00429ea])) (L (p [0x13d4001f7,0xac0137fd00407eb0,0x80df60101bac062,0x7fd0004ffa0081f5,0x60303eec0028dd00,0x49db0009bf60052,0x7e80021fd88c05db])) Z Z Z Z Z Z) (N (L (p [0x2a87741902e,0xe8001fdd0080bba0,0x1017341c02ee82a0,0x5dd0000bf91183bb,0x401077a8060efd00,0x197fa0103bb40051,0xfe8260eed05c1dda])) (L (p [0x2ced80013fb0,0x27e600507e8004,0xcfd00075fa003c7f,0x400027e80208b580,0x41bab0082fd61800,0xfac02137580409ea])) Z Z Z Z Z Z) (L (p [0x102ab41c055,0xe82a0abd0b80bba0,0x817d40302fe800a,0x1fd0080bda02843f,0x21302ee82e05dd08,0xc0bba00817740102,0xea86e05dd00c0bba])) (L (p [0xa7f407054,0xe8320abd0003bba0,0x102bb415057e85c0,0xabd08c157a0082af,0x401055a86e0abd00,0xc157a0527ef42905,0x5e8141d9d008157a])))
def p9u3d3 := pageBank E 9 478 36 (N (N (L (p [0x81809e10081894,0xe2001e00de200a58,0xde20081c0da2000,0x1851b1000900dd20,0x81879c20025879d,0x200aac0de2008191,0x9e2004940df20b9e,0x40df2009e40de217,0x180bb1008180be1])) (L (p [0x501fd90005829,0xea0005828ea0b854,0x29ea0005d17fa000,0x517ea00000d1fa0,0x1b5da00004ebe,0xa0105021d9001d42,0x1f90000009f90b85,0x1dd9008501dc901,0x8501dd90c8501dc9])) (L (p [0x10293f5a1480815,0x5a010283b1a00870,0x156a00058157a000,0x58147a00854156a0,0xa8283b3a0080c0ae,0xa000144ff9000015,0x5da000014dea0000,0xbffa00000bff200,0x8080bca0003c0bd9])) (L (p [0x3d45da0001c1f,0x9a000641fda00070,0x9ea0000139fa000,0x42ceb0005938fa0,0x138fa00005f5e,0xa0005499fa000540,0x9ea0005cabfa0000,0x4abea000b020da00,0x2420fa0002420f2])) Z Z Z Z) (N (L (p [0x31280bb90301543,0xb90c8180bb90007c,0xdb9010180b99030,0xf00b990e0180bb10,0xb00dd20001875f,0x100018d7f2000180,0x9f1008200d620083,0x40da200818d7e294,0x40de20084c0ce2])) (L (p [0x383b990a83815,0xd9008380bc901838,0xbd90005099f9008,0xc28ea000504ff90,0xcd4fa0000003e,0xa0000213fa000902,0x9ca0009829ea0b80,0x829da0080829ca00,0x8d5da0106429ca])) (L (p [0x80c156a0080c14,0x7a0080c146a00294,0x156a0041c157a008,0xa4146a008283b3a0,0x8283b2a018283b3,0xa00084157a118081,0x55a00808156a1080,0x8155a00808155a00,0x808154a01808155a])) (L (p [0x84c04cb0080809,0xca0000809ca0080c,0x4cb000084fda008,0x1c058b00008519a0,0x949da000841fd,0xa008081fca000094,0x5da0004c1fda0005,0xc1fda000041fda00,0x41fca0000c1fda])) Z Z Z Z) (N (L (p [0x8540de20000519,0xea000024bfa0005c,0xf3fa00004f3ea170,0x180bb9008180be90,0x18180bf1010180bd,0x1098180bb90b8180,0xbb9118180bb90081,0x80bb9008180ba901,0x8180bb9018180bb1])) (L (p [0x8701dca000581d,0xda000581cda0b854,0x1dda008541dca001,0x541dd90083947ca0,0x3041dda00004e9c,0xa0000ce9da0000ce,0x9d20083815d90083,0x815c90183815d900,0xa41dd9038381519])) (L (p [0x80815ca000093f,0xda000a405da03808,0x151a01064155a000,0x83b9a0003c15d90,0xb854157a0085415e,0xa000543bba000011,0x57a00834152a0082,0xc156a0c004156a00,0x5156a000f8156a])) (L (p [0x5fda0000199,0xfa0000137fa00009,0xe3da0000809ea000,0x8c1fda000041fea0,0x37db0002405d,0x30000941da000089,0x9da0000937da0000,0x809da00820054b00,0x834058b0080817c3])) Z Z Z Z) (N (L (p [0x8080dc20101895,0xd2038080d9201064,0xdd20081879ca018,0x1879d2000080dd20,0x479ca0000c79d,0xa0000c79d2000000,0x5da0000557ea0087,0xde2000580df200,0x580cf20b8540df2])) (L (p [0x82c1dca0c0041d,0xca0084c1cca00838,0x9c9000f81dca000,0x39efda0080c1dca0,0x80c1cda0080c1cc,0xa0042c1dca001581,0xdda001581dd20081,0xc1d8a0181c1d9a00,0x981dda002901dd9])) (L (p [0x82809e90080c14,0xfa0080c14ea00001,0x4bea000020ffa000,0x452ea0081c152a0,0x181c153a00090155,0xa00098157a000043,0xbba000043baa0000,0xc3bba09808155a0b,0x808155a0080815da])) (L (p [0xc09ea0000c08,0xfa0080c106b0080c,0x1aab0080c08ea000,0xc08ea0080c4eea0,0x44fea000044ef,0xa000044eea000028,0x9fa0001c09aa0080,0xc0eab0001c4fba00,0x451aa0000c51ba])) Z Z Z Z) (N (L (p [0x52dea0081c0d,0xaa0181c0db200018,0x51b9000900dda000,0x980df2000840df21,0x18080dd2008080de,0x2008080dca018080,0xdd20000895da0980,0x80dd20b8080dd210,0x8080dd2008080dd2])) (L (p [0x80c1cea0000217,0xea00000adfa00000,0xadf2000841dda008,0x81dca0000997da0,0x547ea0000183f,0xa000241dda000241,0xdd20003899d90003,0x875d90003809d900,0x8201d4a008341d8a])) (L (p [0x1040a8da5c00820,0xda8900820da012a4,0x20da038408eaa010,0x408eca0124820da0,0x24c20da011cc20d,0xa000b0155a000241,0x57a0002415720002,0x809f90082c15ea0c,0x415ea0084c146a])) (L (p [0x540ea0002009,0x6a0003409aa0002c,0x9ea0006009ea000,0x4196a0000423aa0,0x49bea0000425e,0xa0004c08ea000300,0x96a0004409aa0001,0x9bea0004809ea00,0x409e9000026dea])) Z Z Z Z) (N (L (p [0xc0040de200004d7,0xea004a003ea0084c,0xcea0081809e9000,0xf80de20080c0cea0,0x80c0de20080c0cf,0x20080c0ce2008189,0x4ea001e00dea0000,0xc0df20000494ea00,0xf1ea0000007fa])) (L (p [0x8080b8a018080b,0x9a010640b9a0007c,0x59a0103c0b99000,0x3c0b99008700baa0,0x580bba000580ab,0xa0b8540bba008540,0xbaa0007c2bba0000,0x40be90000c0bf900,0x80bd900001effa])) (L (p [0xc8fea0001c8f,0xaa000088fca0000d,0x24fa0000925da008,0x4112ea0000c20fa0,0x24c21da0000513e,0xa0000127da00004e,0x6ea00008e7da0009,0x20da0009820fa03,0x808209a0106420da])) (L (p [0x265da00000,0x83fa0006c13d3000,0x2483f20000083f20,0x197a0000023b,0xa0000025fa00004d,0xd6a0000485aa0000,0x51bea000043dea00,0x412eb0000412e3])) Z Z Z Z) (N (L (p [0x1050d5ca000f405,0xca03808298a01050,0x1fc9000501fc90b8,0x5117ea001a029ea0,0x36829ca000b00dd,0xa000240df2000187,0x5f900000d7fa0001,0x809f9008200d6a00,0x8340daa0082c0de2])) (L (p [0x2980baa0017c0b,0xba0017c0bb200090,0xb9a000980bba000,0x43fba000043faa0,0xc3fba000840bb,0xa118080b9a008080,0xbaa0003c0bb90980,0x80b9a0b8080b9a10,0x8080b9a008080b9a])) (L (p [0x80820da0080820,0xca0180820da03808,0x219a00008a9da002,0xe005da0044805da0,0x953da0087020e,0xa0005820fa0b8542,0xfa0085420ea0015,0x421f9018408eea00,0x420ea010408fca])) Z Z Z Z Z) (N (L (p [0x1d41dd9000b029,0xca0002429ea00024,0x29e201850d4ea004,0x2429ea0000c7bea0,0x181c29aa000f40fa,0xa0008429ea118082,0x9ca000501fe90980,0x829ca0b80829ca10,0x80829ca0180829ca])) (L (p [0x101421d90000075,0xf9000b00b9a00024,0xbba000240bb2000,0x77ba008200b2a0,0x82c0baa0c0040ba,0xa0000477aa0084c0,0xaaa000f80baa0080,0xc0baa0080c0aba00,0x80c0aaa002a80b9a])) (L (p [0x820206a0083420,0xaa0082c20ea0c004,0x20ea000f820ea008,0xc20ea0081c20aa0,0x181c20ba00004a8e,0xa0008420fa118082,0xda0080820ea0980,0x820da0b80820da10,0x80820da0080821ca])) Z Z Z Z Z))
def p9u3d4 := pageBank E 8 345 41 (N (N (L (p [0x818,0x7805c48c0c3c02e4,0x421c030174200b01,0x80bb100580c05588,0x12037c4000060,0x1ae20000440db100,0x42406f080020c03,0x5840010881b42000,0x8183de100040c28d,0x8000067c7480000,0x30bfa2000019e7f1])) (L (p [0x4,0x240ee480060e0236,0x4203040389410183,0x41c8a080c1c04648,0x4060707228000660,0x3bb20000005fd900,0x42c0e65002a0e26,0x7640172a83bb2000,0x9541dc90005820e6,0x50002033a3280010,0x19d18410583815c9])) (L (p [0x24,0x410690410020812,0x820d010411410102,0xc20c2081c0410450,0x2022a328001010,0x41940038088f8a00,0x526106500000149,0xf28001011cd94701,0x408e8a006c120aa,0x9000012057e40010,0x507bd2000824146a])) Z Z Z Z Z) (N (L (p [0x80c,0xc055484060602e8,0x4203030156210181,0x80aa108189405548,0xf00602ea4003030,0x17620550180b9902,0x980c05d480be0602,0xec40240301732000,0x87c0db900043e06d,0x480061f036c42020,0x3017123010180b91])) (L (p [0x4,0x405e48000212b74,0x80000115ba400000,0x582ea0000180eac8,0x1107664000090,0x3bb2000838dd4900,0x41c42c480020e0f,0x7240010483994000,0x8241cc200201c04a,0x4801a0e026240010,0x603a920008441d89])) (L (p [0x4,0x160fe100021307b2,0x8001078139200003,0xc09c90004060f650,0x5607f48001038,0x3f1400003c519900,0x1480fec80001602,0x3a800000a71d4000,0x15499f9006c12106,0x900020b2a3a80180,0x951d400006c20da])) Z Z Z Z Z) (N (L (p [0x4,0x63c650002031e30,0x80000080b9400085,0x80ce200540c04f08,0x8c027a4000003,0xcff21018180ae108,0x80c05e080580602,0xe640090301762000,0x1877b908200c059,0x484160602e840010,0x30ef521098180aa9])) (L (p [0x80c,0x4054500021f0166,0x80010f80b1401083,0xc0b9908081e05c48,0x260f02e64017078,0x173200083c0b9900,0x41e05c480060f02,0xe6400f510173200c,0x83c0b9900003e0fc,0xc80021602aa80010,0xf8575400080c0ae9])) (L (p [0x4,0x412e10026020232,0x800c010129400880,0x8098a00082404e10,0x20202724003010,0x11940008084eca00,0x1c0404c500020214,0x6280020781392000,0x241fd200001e4ce,0xc80000f027640010,0x403e940008341f8a])) Z Z Z Z Z) (N (L (p [0x80c,0x406610002022532,0x8000011e39400006,0xc0dd200080c04e88,0x410020350820d010,0x1b04000808d7c208,0x4c04066104040602,0x7042020312984001,0x1e00dc2081c0406c,0x1000406146442030,0x30f1840008080dc2])) (L (p [0x17d,0xf205d88000cc02ee,0x4000000e37400000,0x471aa00043e0bd50,0x30010fea8001018,0x7d7400080c3eaa00,0x8c1e05cc80020f02,0xea40000d81734004,0x8080b92082004058,0x504040b02e080010,0x10ef141098080a8a])) (L (p [0x4,0x628550000001976,0x800007813d200000,0x91da00000441e90,0xc01568001011,0xba94000808858a00,0x4048de100020901,0x30c0010128194004,0x8094a00340404c,0x500040b027080010,0x600a94000844058a])) Z Z Z Z Z) (N (L (p [0x60,0xc04f080006b027a,0x40010601ad200084,0x40da90000021ef48,0x606023c4203040,0x18c41018340ca208,0xc0c047080020303,0x3880000080dd4101,0x81c0ca200040c28d,0x4800606146c40000,0x3e3b40000185fd9])) (L (p [0x8a4,0x40a2504040a0ec6,0x8202050761400085,0x8146a0854141d950,0x20f02f24000029,0x77200d8240b9200,0x240a41d880028d02,0xea40000084752000,0x8240aaa000412055,0x1040608028a80010,0x18ed540003e40bb9])) (L (p [0xd004750000640272,0x8000068135200080,0xcdc6a00040642550,0x608021a8003068,0x115400080c186a00,0x406115500060c02,0x1a80030881154000,0x80c08e9000410273,0x500020d13aa80030,0x38115400081c4eaa])) Z Z Z Z Z) (N (L (p [0x4c,0x280fe4802e1407f2,0x40030a03f9200a1a,0x81fc900007a0fe48,0x280f517240070a0,0x3f1200005269c900,0x12fc80000c03,0x5e40000881b72000,0x81885a900000212f,0x4800209033880080,0x3012d200681809a9])) (L (p [0x4,0x2a1dd5000001065a,0x4203068285400080,0xd146a08a4160a356,0x229051a820b050,0x76558008283b2a08,0xc141d1d04060a0e,0x8a80000122ab4106,0x808150a0808160aa,0x1000202455282030,0x102894001294154a])) (L (p [0x2491d200,0x3641e900000120,0xba80010d82586000,0x82482e2000002417,0x1000001327280000,0x4811d400002408e2])) Z Z Z Z Z) (N (L (p [0x64,0x280fe4800001343a,0x800000b6b9400000,0x197900000011dc8,0x2027642030a0,0x39920009d41dc900,0x6c1214e10000144d,0xfa40230a03f92000,0x6c29ca00240414e,0x10004144df2403d0,0x380b140108501fc9])) (L (p [0x8,0x1404ec84040b0570,0x8213010289410102,0x809c9000004a5e50,0x22901328207010,0x2a140008083b9a00,0x4041dc500260f05,0x5640010782bb2000,0x83c15c90000520fe,0xc800e0f054640190,0x782ab200003c3b99])) Z Z Z Z Z Z) (N (L (p [0xc004,0x1c0ae484060e0536,0x420307029920008a,0x41cc9081c1c0a848,0xc0e0e05464001070,0x77320008383b8900,0xc1c1dcc842a0e05,0x7240150707732101,0x8380ac90000282fe,0x4800414267640170,0xa03fb20008501fc9])) (L (p [0x4,0x120a3100160a027a,0x40010902bd210182,0x808e90004520b750,0x300114ba8001148,0x11d210181c142a00,0x3a04dc80020b0e,0xea80180087754000,0x87409a90004061d5,0xd0002030eaa80000,0xd82ab40048081552])) Z Z Z Z Z Z))
def p9u3d5 := pageBank E 7 134 46 (N (N (L (p [0x418020,0x350401088080d810,0x404061460401048,0x180aa180c1006028,0x84010181876a1004,0x60602a8400000e0,0xdb90000238036a4,0x10f82c0da100406,0x1f032c4010187c0c,0xa180c040602a0603,0x30f00a810042c06,0x2a8400000c80dd1])) (L (p [0x2,0x924308000086c82,0xc200036090230800,0x4d409c9000060d,0x22a4000080882c2])) Z Z Z Z Z Z) (L (p [0x142,0x472400048501fc10,0xac1407f04001e8,0x1c1f890040606212,0x840304018086100c,0x1a06022840101830,0xc61004061103284,0x10181850a100000,0x1976400060080d,0x5100002020970408,0x101809410340406,0x260400011ac09c1])) (L (p [0x4060c0,0x712401018441c890,0xaa0e2676001070,0x283dc8004520b073,0x2418008a41cc980c,0xe0e050240105838,0x3b89060020e0ee24,0x1018383a9900406,0xe0ea24010a8383b,0x8900000320a72400,0xa03c99d8000000c,0x1564000485091c1])) (L (p [0x412020,0x2a0800008e0058a0,0x43e0205e0800048,0x3c0b91004100f02c,0x24010583c0b81000,0x20f1de24010983c,0xa89004060f02a24,0x2b03c0b9100002,0x1f07e64000087c1f,0x89004060e3712401,0x1838848900c100e,0x212403068380889])) (L (p [0x2030,0x61a4000083005498,0xa4040b0510a02058,0x283b020001205246,0x44000081482a9004,0x360902a080104814,0x82a1000020308aa4,0xb9b900000,0x12e6a400000e017,0xaa000021f46ea400,0x80c70aa0000005,0x2466400008440589])) (L (p [0x8160a0,0x2704010104815c10,0x4520205b0801148,0x808c9000041d026,0x64010102c3b82004,0x41d02624000483c,0x15510001e0a02760,0x10583c15c100426,0xf05124010782809,0xc8000022907b2401,0x383c1509000020f,0xee64000083c3b89])) (L (p [0x60f0,0x2324000383c09890,0x20f1462401010,0x2ca8c2000120a245,0x44010d8241442000,0x2290f3a4001482c,0x8e90000229093a4,0x483bb900002,0x1d0f6a4000587409,0xa900002120eea401,0x187408a9000000a,0x2456401048081442])) (L (p [0x12020,0x2308000680809890,0xc07d6400008,0x3cdd49000020f216,0x2400008241ec2000,0x100f02524000683c,0x989000160f02704,0x8301f4900002,0x1107e2400008481f,0xc1000260f0232400,0x603c0949000220f,0x2624000903c09c1])))
def p9u3d6 := pageBank E 6 28 42 (N (L (p [0x1e1d02,0x66010583c3b81041,0xe1d0262010481490,0x8100000b2e6a4000,0xe11ba90002032e2,0xa4000808b9890070,0x205e0810483c0a8,0x100023807e2410f8,0x2c1f8104520e0f32,0x1070743d8800700,0xb036841018e00ca1])) (L (p [0x124802304004,0x83c08c104120a241,0x690102c08c10452,0x209304205874098,0x10404120ee041048,0x3c14412c1e0a0270,0x10903c15c004520,0xb07b0411483c08c8])) Z Z Z Z Z Z)
def p9u3d7 := pageBank E 5 7 42 (L (p [0x290583c08c,0x4521207b00b078,0x74098004240f0ee0,0x102cb98100020,0xf2e62001c02c1f81]))
def p9u3d8 := pageBank E 4 1 31 (L 0x583cb980)
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 34 17 (N (L (p [0x45fd,0xd7e98bf509fa60f,0xd417e8abf503fa76,0xfd187e97bf405fa0,0x2ed0e7e857f40bf9])) (L (p [0x7efd,0x177e98ff447fa61f,0xd00fe807d46ffa03,0xfd16fe81ff40fba7,0xafd12fe867f50dfa])) (L 0x4ff42ffa) Z Z Z Z Z)
def p10u2d2 := pageBank E 10 306 27 (N (N (L (p [0x11817f20102f,0xe40205f48dc0bf90,0x1817f20550fe40e0,0x5dc8640bf90007ff,0x22a02ee40405fc80,0x80bd900197f21c02,0xfe42a05fc80097f9])) (L (p [0xa13d403427,0xe8006ffc804c1ea0,0x3bbf403307e8010,0xdfd00191fa00a0bd,0x403417e8008efd00,0xe1f9008abf40115,0x7a8062afd00c55f2])) (L (p [0x84df41700f,0xe80261f500409f90,0x13f201047a8020,0x8b525c03ea00837d,0x40106ea99001f500,0x5b1ea1c807d40105,0xfa83001f500427ea])) Z Z Z Z Z) (N (L (p [0x857d4030af,0xe85a15fd01c2bba1,0x2857f41553fe800a,0x7fd05433fa0d057f,0x400277e80415ed05,0x439f20a873d41302,0xfe42e05fc8b80bf9])) (L (p [0x2037400577,0x6800b9fd0010ffa0,0x86bf4010d7a8061,0xafd00c35f200247f,0x4070d4e84662ed00,0x253fa0098bd40331,0x7e800dbfd002d5fa])) (L (p [0x37bd4006e7,0xe8011dfd00273fa1,0x88ff42331f6800d,0x5fd00411fa00822f,0x400047e80008bd00,0x41bba00037740105,0xfe8000bfd06003fa])) Z Z Z Z Z) (N (L (p [0xb071f4000b3,0xe80e1cdd06839fa1,0x8073d4020e768ae1,0xced000afda09857f,0x4170afe85c15fd08,0xc2bfa00503f4180a,0xfe80018fd0042bfa])) (L (p [0x21867740021e,0xe80024fd09033da0,0x93b4260cfe8002,0x6fd00179fa0025ff,0x401437a80686fd00,0x201fa00917f40122,0xfa80645fd000b7fa])) (L (p [0x1604fb400167,0xe8002ced13c27ea0,0x13fd40909fe8121,0x3f900013fa00027e,0x400857e8013bfd00,0x1c7ea0045ff4009d,0x7e85c3afc80075f9])) Z Z Z Z Z) (N (L (p [0x11efb519017,0x680460ed20805da0,0x10abb4810176804d,0x4ed13805da0b873f,0x42e0e7e8461cfd00,0x439fa00873d4030e,0x7e82c1cfd0002dfa])) (L (p [0x2b7f4005ef,0xe8012dfd08c4bda0,0x897f40112fa8062,0x5fd0027bfa0033ff,0x40018fe42619bd00,0x433fa00867d40062,0xfe80619fd01c33ba])) (L 0x6c13dd0006dba) Z Z Z Z Z) (N (L (p [0x12bfb421017,0x680461ed00405da0,0x80b94021bf68060,0x2ed0b405da0380bb,0x407016680510ed25,0x405da01067b48601,0x7680445ed06805da])) (L (p [0x394b74c903e,0xe80e13dd05c0fba1,0x181f740730ee8020,0x7dd0040faa038df7,0x40303ee80e34dd01,0xc51b9004abf4013d,0x7a8067afd00107ba])) Z Z Z Z Z Z) (N (L (p [0x80bf401017,0xa80602fd01c05ba0,0x11ebb42501768041,0x9fd008c5da4200bb,0x4023b7686002ed00,0x8bdda0980bb41701,0x768fc02ed0b805da])) (L (p [0x80df40101b,0xa80637fd00c6ff20,0x18ddf40095fe8022,0xdfd0045bea018b7f,0x400297e800c9fd0b,0x80fba0081fd40303,0xfe80034fd00051f9])) Z Z Z Z Z Z) (N (L (p [0x44ff425187,0x6800cdfd00093f90,0x97bd4032f7e8065,0xef900187fa0980bf,0x417017e800affd08,0x405fa00087f40231,0xf684602fd08c05da])) (L (p [0x1ac7f4c701f,0xe806d7fd08407fa0,0x19dff4003bfe8300,0x3fd00c27fa0b80ff,0x4033f7e85c03fd00,0xcc7fa1180ff40330,0xfe80203fd00407ea])) Z Z Z Z Z Z) (N (L (p [0x313f4001ad,0xe800aced002a3fa0,0x31ff40140fa8068,0x1fd000e3f9009dbd,0x40076fe80676fd00,0x219fa0b8c3f4001c,0xfe80230f500c61fa])) (L (p [0x84dd41700f,0xa8027ef50b803ea0,0x98fd42300fa8020,0x4f48046fea3e0dfb,0x4003e768003efd0f,0x86fea000fbd40319,0xfe80033fd21c07fa])) Z Z Z Z Z Z))
def p10u2d3 := pageBank E 9 742 35 (N (N (L (p [0x6e80bb2002,0x332f64000265f480,0xccbf90001197b2,0x21c02fa4002c05f,0xc800580af9170a81,0x7f2021502fa4003e,0x15fc8000497f9000,0x92fd2000325fe40,0x64bf88000897d9])) (L (p [0x104072d4020,0xd0e6a8043804f480,0x80c38ea0000873d4,0xfa8000003f,0xd0005c2cfa001705,0x9f400230b3e80002,0x16f50085838ea009,0x6059f401690b3e80,0x2c8167d000042cfa])) (L (p [0x4f0980b94004,0xf01728242602e900,0x2405da000480ba4,0x28576801c602e,0x50000875d9008a80,0xb940153017680042,0xafed0082005da010,0x400ab40008017680,0x1002ad00834059a])) (L (p [0x10d013d2000,0x4fe804061a7d00,0x80c34ea0001827e4,0x4fc80c3477f,0x90c00c35f2010186,0x9e402030d3880002,0x91f5000018dfa000,0x1a47f40000a5f680,0x40e1a9d0081c352a])) (L (p [0x19f3b4000,0x31f7a800063e7500,0xb409f9011682fd4,0x300116fa8045a04f,0x48080c5afa01018b,0x5d40000927a80000,0xc0fd0000131f9000,0x38eb720001293a80,0x6527d0080c0eea])) (L (p [0x9a7d2020,0x805fa804100bb500,0x83417aa001c82fd4,0x21605ba805740bf,0x500ac017ca0000ac,0x39430012cfa86002,0x59b500004b36a180,0x9ff5400013fea86,0x208f50c004116a])) Z Z) (N (L (p [0x31501762003,0x502ce4004205fc91,0x8080bd90101017d2,0x260202f645c0405e,0xc908080bd9010101,0x7b2020202f240c04,0x5ec838080b99020,0xc817b2001f017640,0x8f605cc810a80b99])) (L (p [0x6200bb4003,0x501568018e02ed00,0xa0405ca00011c7b2,0x2e026a7680404d4e,0x50058005da172700,0xbb4014e01768049c,0x2e50053005da004,0xa93bb400022ef640,0x383afc8007009f9])) (L (p [0x10118b94028,0x40172800046fec80,0x808edca007680bb4,0x2e3001768046002e,0x50044c05da000112,0x7b202022f7280186,0x2ed1b04c059a001,0xb00b34001b09f680,0x3602ed0000037da])) (L (p [0x101915d4000,0x12dbe800025b7500,0x501aa0001a0374,0x1577280006aee,0xd00002b5da000056,0x7d40000237e80034,0x4fc800048dea010,0xd022d4021a05fa86,0x21af50000572ea])) (L (p [0x10183555900,0x101ba80406d8751c,0x80406ea010182dd4,0x20305b886002037,0x50080c66ea00008c,0xdd50e0101ba80406,0xb1756380406ea010,0x1b5dd4420101ba80,0x40604748080c6eea])) (L (p [0xc0fd4000,0x1447a40002e2f500,0x485e9010403754,0x20806ca80002ebd,0x500b881baa010690,0xb520001745a80003,0x2f50000533e9000,0xd23d4000173da80,0x2e0d50000603ea])) Z Z) (N (L (p [0x55017b200a,0x602fa400be05fc80,0x17c0bf1010381752,0x60702ee4006805d,0xc800900bd9001301,0x7f200010ffe40002,0x1ff48000c3ff9000,0x387e72022a02ee40,0x45405d4818a80bb9])) (L (p [0x10d00bb4021,0xa017280c3402e903,0x868051a00109efb4,0x1650176804047be,0x500c6405ca00013d,0x3b202023072801dc,0x2ed00a0805ca000,0x123ba40002387640,0x4042ae50180855d2])) (L (p [0x101013d2000,0x10fe80406027500,0x840fba230380b34,0x207016a8025402e,0xd00808f5ca004180,0xb3400bd01768025a,0x2ed000844bda011,0x280b94000218f640,0x4262ed004a405da])) (L (p [0x1209bb4000,0xb1fe8000226fd00,0x44dea000189be4,0x7136e800fa26e,0xd000023ffa000022,0x3f200015e3a80406,0x86750000601ea000,0x49bf40045027e40,0x41a45d50091409e9])) (L (p [0x10198dd4460,0x101ba8040604f480,0x2cfa0101821f4,0x203041e804060d5,0xd0080c66fa870080,0xdf402033bba80406,0x47c8080c2cea010,0x1821d40203041aa5,0xc0203750080c1aea])) (L (p [0x32f2000,0x8fe4002204dc80,0x23b900002a3f2,0x426fe4002404f,0xc8000025f9000084,0xdd4000133ea80002,0x22e50000441ea013,0x3822540222045280,0x44008b500005c3aa])) Z Z) (N (L (p [0xb055d4002,0xc02f64001205fc80,0x240bf100000eff2,0x20802da4041a05d,0x48082c0be9180081,0x7d200011dfa40426,0x574800f80be9035,0x881772020302fa40,0x406057c8080c0ae9])) (L (p [0x1010679400c,0x5017681c0419cd21,0x808339a002180b34,0x7d0cf6800007de,0xd000084dda005e00,0xbb4009701768050c,0x2e5008088bca002,0xd80bb40080016680,0x17202ed0021c05da])) (L (p [0x480be4000,0x8afa8004263ed00,0x37805ca008e80bb4,0x2027e4041002b,0x50083405aa007780,0x7d402026c728e402,0x2e50080817e2010,0x9809d4002100fa80,0x40463e51180405ca])) (L (p [0x101865f4020,0x30cba8018a037d00,0x487aa000190f74,0x17fe4008624c,0xd000645fd9000089,0x3b40001127280006,0x24ed0001c499a001,0x23f3b4002417f640,0x2fec8010c4dba])) (L (p [0x1b7bd4000,0xb7e8000608bd00,0xc1bba000182fe4,0x13bfa85c02037,0xd0080cc2ea000181,0x3f20203045a80406,0xdd50080c17e2010,0x184dd42e0101ba80,0x4067e751700406ea])) (L (p [0xb82ff4000,0x16afa8001004fc80,0x200979000681372,0xb027e4003004f,0xc8000419f9000083,0x2f2000108ee40002,0x12fc8005c09f9000,0x813d2000c027e40,0xcfc800300979])) Z Z) (N (L (p [0x10a867d400c,0x50afe8004815ed00,0x6035fa010d057d4,0x61a0afc8000026f,0xd0005c9dfa000093,0xbd40025277680000,0x5dfc8b8082bda010,0x105794000253f680,0x301cf5000582bea])) (L (p [0x70118734020,0x701668040e02c501,0x81c059a07010d324,0xe021466402ce02e,0xd0080a21ca008c00,0xb3401210176802d6,0x2ed000852bda014,0xa80b9400024ef644,0xc0419ad0080833da])) (L (p [0x3128c3b4000,0x12768006031ec80,0x59bea0001b37e4,0xadfe8002e49f,0xc8000493e9000192,0x7f2002524f640000,0x51fc8080cbcea010,0x1979c4000161ba80,0x1bfd000b005da])) (L (p [0x101895f4020,0x312ba800013ffd00,0x59fea0001b3fe4,0x2318f64000231f,0xc8000463e900018c,0x7f20000207e40032,0x4fc8083433aa010,0xc82fd430010cfa80,0x42619350086409e9])) (L (p [0x1babb4000,0x7576800073efd00,0xe3d7a0001a6bf2,0x216bf68000659b,0xd0000cffba000c0c,0xff400183bfa80006,0x1efc8000c6dba000,0x18b3b4000327fa80,0x6e3f50000c75f9])) (L (p [0x111022b4022,0x45e8000022ed00,0x41fa0000822d4,0x2204568004008b,0xd000201bba000403,0x674000106ea80002,0xbf5000601bba000,0xc02fe400010f7e40,0x2097d0000412f2])) Z Z) (N (L (p [0x10685754000,0x1f7a8042a0bf100,0x84c2aea1700857d4,0x1800fa8042a04f,0x48080c2aea011685,0x7d42e070aee8040e,0x15d50005463f900b,0x1057f4021553fa80,0x22815ed0000229da])) (L (p [0x101809b4020,0x301328025602ed00,0x8b405da011680b94,0x5201768019202e,0xd1701c059a010380,0xb9400021a7480004,0x28ec83948059ac90,0x380b340e13016685,0xc0e02cd1081c059a])) (L (p [0xab394000,0x356768000152f500,0x135f90101a05d4,0x138fa4000671f,0xc8080cecea007680,0xdf40000b0fe80003,0xcf500000d3f9010,0x18c1d40000a6fe80,0x7225ed0089461ca])) (L (p [0x1a0a372000,0x7286e404067a7500,0x507aa0001a0f74,0xb47e80002adf,0x50000d5bf2000048,0xbf40000787e40000,0x2ced0009409f9390,0x89794022505fa80,0x2bd750089409e9])) (L (p [0x1700813d2023,0xd023a4041804f480,0x419e90106012d2,0x1065a4000211f,0x48084409a9000084,0x7520001547a40408,0x4df48084809e9000,0x84bd200013e7280,0xf83ee50000e47ba])) (L (p [0x1b0484fa4003,0x604ec8005809e900,0x13c13e2000d827b4,0x1b04fc8003609e,0x90048013f2000050,0x7f400004a7e40001,0x42fc800020bf9000,0x55ff400236e7680,0x222ed0000441fa])) Z Z) (N (L (p [0x1a01073a4025,0x70e728002c57ed00,0x58aeda000095f94,0x32bf68000002e,0xd000b02bda000485,0x7e400151d7e4002a,0x1efc8005c31fa000,0x7bf20015027e40,0x41015f5008202b6a])) (L (p [0x10102f94020,0x205f08600202e500,0x84c05ca010980994,0x2e010172804fc02e,0x51700405ca01012b,0xf944201017280404,0x4e4808086fca000,0x10fb940033017680,0x4202ed0080c05ca])) (L (p [0x101a09d4000,0x1477a800068ef900,0x2bbfa00009c3d2,0x3387e4000090f,0xc800a809f901040a,0xad4022a027a40406,0x2a750080c54e2000,0xb11d400011ada80,0x635bd0000c6b72])) (L (p [0x10382254020,0x705ea8600207d500,0x81ca4aa010384d54,0x207026a4000e3ed,0x50181ca4ba010181,0xf54020303ae80406,0x7550081c69aa030,0x38d364012703ee80,0x40e28d48181c51b9])) (L (p [0x10484dc4000,0x104ba8000209710b,0x80417ea170c007d4,0x18bfa800023af,0x480005b9ea010401,0x3d20208025a4041a,0x4d48003409e9000,0x681352020b027a46,0x204f48084c08e9])) (L (p [0x6c,0x2ccd0006c59da001,0x613f94003604ee80,0x5809ed0013c13ea])) Z Z) (N (L (p [0x859d4000,0x30b3e8040e1cd500,0x580fba000b01d74,0x21a0e7a80c341cf,0x90005835fa000b06,0x9f400390e7a8002c,0x30f50005860ea170,0x1073b402020e7280,0x2c02ed0005804da])) (L (p [0x680b34020,0x205f4800040be900,0x84c04da170080bb4,0x20230f28040404e,0xc8000809d9010400,0xb9402080152a5c02,0x2e50083405ca010,0x680b159001017280,0x40547e57780405ca])) (L (p [0x30386a74060,0x70d4c80406627500,0x2cdfa0011b6fb4,0x16dfa800012ff,0xc8080d08ea00009b,0xfd2000337fe400c0,0x4f480001e5f9010,0x1981d400ee01be80,0x30df50000133f9])) (L (p [0x8d3d4000,0x31a7c8000127fd00,0x451e900018a3f2,0x287e4024807d,0x5003000fba0003a6,0x372000716668000e,0x9dd0001c13b2000,0x3b5774000015ee80,0xe04dc8000457aa])) (L (p [0x180083754300,0x105f8800300bf50c,0x43de9000087bd2,0x11b6a800022ce,0x50000413ea000082,0x7c40208099a80426,0xd550084c16ea180,0x84dd4023609aa80,0x45813650082426ea])) Z Z Z))
def p10u2d4 := pageBank E 8 717 44 (N (N (L (p [0x3010a80b91001a8,0x80b190000085bbd,0x90000b7405c90000,0x80ccae90000084cb,0xd90000808cbc9000,0x8580ae9000087c2,0xbe9000000211f900,0x82097690000006,0x11e9000080c96e90,0x80c96e1000080,0x897c9000180897d1])) (L (p [0x10186804d201018,0x6804c20103868050,0xa030386805120000,0x809e9c9000118009,0xc90000009e5d9000,0x8091dc20000808e,0x1c9000000921d101,0x180854c20000b10,0x4ca00008d4054a0,0x18d40552000000,0x935d90000808e3c9])) (L (p [0x3005d900060,0x809590000030055,0x9000880809990000,0x440599000000825,0xd9000104809d1000,0x825d1000084c0,0x4ca000099c058a00,0x57fca0133820,0x50a0000afc114a0,0xb84058a000080,0xa07c2000080911c9])) (L (p [0xc5fd900000,0x1c5f9900000c85fd,0x9000000065d90000,0x985fd9000009809,0xf9000089817e2000,0x89809e9000080c4,0xcf2000080c4ce200,0x98e5d90000000,0x1979000000165b90,0x1a3f9000000,0x63eea00000064cea])) (L (p [0x80c44ca00008,0xc40e2010199c102,0xa0101888104a0101,0x8801062000080dc2,0xaa000080d10e9000,0x80c84e901018201,0xaaa01018201a2a00,0x80dd6aa0101834,0x84a9000080dd06a0,0x80d32e9000080,0xdce6a000080dc0aa])) (L (p [0x85960ca000c0,0x201baa000c0201b2,0xa000c03417a20000,0x9643de900009643d,0x6900009fc3da9000,0xc00489e9000c0048,0x969000c004b1a900,0x8203de90000820,0x3d6900008343da90,0x82c3de10000b0,0x83ce900009103de9])) Z Z) (N (L (p [0x6c0bd900048,0x80bd101040080b4,0x901068080b890101,0x2c0bc1000080877,0xc901098080ac9010,0x18080ac901038080,0xb8900010d00b9100,0x87c05d9000087c,0x5c9000387c05190,0x109ec0b9901011e,0xc0b8901010a80b89])) (L (p [0x10cfb9a00000,0x64e5d90000004fbc,0xa000001cfb9a0000,0xe5d9000000911,0xd90000af004ca000,0x96c04ca0000a000,0x58a000000037da00,0xd00809d90000918,0x5ca010d00817c20,0xae404ca010d00,0x809c9000002405d2])) (L (p [0x820054a00002,0xfc115a0000834058,0xa000082404d2000b,0x80817d2000400809,0xd900040080959000,0x68080999000102c0,0x9d1000083005d900,0x83005590000844,0x599000080825d10,0xb80809d9000080,0x809c9000600809d9])) (L (p [0x84433a900008,0x6425e9010186408e,0x9000080c86aa0000,0x65f9000010c5f,0x99000006465d9000,0x9009d900008901,0x7ca000089009c900,0x80c48da000080c,0x48ca00003f05fd90,0x9065d9000000,0x45fd900000045fc9])) (L (p [0x80c58ca00008,0xc74e9000183409a,0x9170080c08e90000,0x80c1969000080c23,0xa9000080c25e1000,0x80c44da000080c4,0xf20101888105a01,0x188010720001834,0x8b9000080c18f90,0x80c1879000080,0xc22b9000080cceaa])) (L (p [0x5a3e900000,0x5ebe901110201b0,0xa01100201b2a0000,0x835eba900000056d,0x690000005a5e9000,0x56f6900000056,0x7a900000051fe900,0x88817ca0000880,0x17e20111020174a0,0x11002017620000c6,0xc16ea000085974ea])) Z Z) (N (L (p [0x71f900000,0x471e9000087c17e,0x9000c0043fe90000,0x80c3ef9000080c3e,0xe9000081c3f29000,0x181c3f3900000a87,0x7b901040a80b2900,0x8a877a901018a8,0xaa901018a80aa10,0x8d40b2900018d,0x40b3900018d40b31])) (L (p [0x103808698201038,0x8518900010d0519,0x10003808a1910000,0xc60058a000000a5d,0xd90000c8404ca000,0x853bd900008093,0xbc9000000881d100,0x106409d90106808,0x338a010106417c20,0x109808324a010106,0x409c9000090c058a])) (L (p [0x9e1d90000a,0xf404ca000008463d,0x9000080863c90000,0x808dfc9000b80893,0xd9000080893c9000,0xb0c04ca00000d83,0x79a000006c9fca00,0x1b02405920027824,0x5c2000006c13d20,0x25005d9000000,0xa0bd900000017fda])) (L (p [0x1c80463c900008,0x2c63e9000080c62f,0x9000080c62e90000,0x8c81d9000000481,0xf9000000481e9000,0xc81f100000303,0x379000004433b900,0x6425f9000c034,0x33aa00008643de90,0x686409a9000c82,0xc09e900008303369])) (L (p [0xc00425e100008,0x4c24e9000b80425e,0x900009b424e90000,0xa1425e9000000dd3,0x7900000cc3df9000,0xc8979000000cb,0x1b9000080c106a00,0x80c1aaa000080c,0x8e9000000c19790,0xc23b9000000,0xc25f1000080c6caa])) (L (p [0x30233900000,0x45ad9900000459db,0x900000309bf90000,0x309b7900000449b,0xb9000019009d9000,0x3025f900000302,0x579000004425b900,0x5c25f90000214,0x25f900000047fc90,0x8207f49000099,0xc412a000000565a9])) Z Z) (N (L (p [0x602cea000d8,0x240bd10000001b3d,0x90000001a7f90000,0x3477a90000005b3,0xc90000005a7e9000,0x8240ae900008240,0xae101018200a6901,0x18340aa9000080c,0x76e90101ac40aa90,0x10181c0aa900008d,0xba900018d00bb1])) (L (p [0x3808759900009,0x4804ca000080869c,0x2000080851c90000,0x8a1d1000380931,0x99000001c379a000,0x3824059200038080,0x99900008ac058a01,0x3820050a0103808,0x17820103948048a0,0x10384c048a010380,0x80989010181c048a])) (L (p [0xca3f100000,0x94a3d90000030057,0x9000000595e90000,0xb9c054a0000b8005,0x8a000080a03c2000,0x808d3c9001c8081,0x7c2000082404e200,0x680809a90000830,0x569000084405a90,0x80951c9000080,0x825e10000a0c058a])) (L (p [0x10181c08a901018,0x1c50a900008d051a,0x900018d051b10000,0x81ca1a9000181ca1,0xb1000080d06aa000,0x80d5ae200000020,0x9f9000009425f900,0x894d3c9001c894,0x17ca000000644ea0,0x89425e9390080,0xc4aca010189408e9])) (L (p [0x845ad8900008,0x459da900068109ba,0x900009a008e90000,0x8309be900008309b,0x6900008449ba9000,0x99009c900068480,0x9a900008f424e900,0x83025e90000830,0x2569000084425a90,0x82025e9000082,0x2569000083425a9])) (L (p [0x11020095900100,0x200979000003017f,0x9000006019f90000,0x30117900000301b,0x3900000301779000,0x60197900000202,0x3b90000020233900,0x4417b90000020,0x25f9000002025790,0x3425b9000014,0xc19390000031fd79])) Z Z) (N (L (p [0x685409a9000a8,0x2c09e100008302be,0x900008302b690000,0x8442ba9000085425,0xe1000005481f1000,0x55edd90000001e,0xdd900000545fd900,0x683df90101868,0x2ae2000013863d90,0x5cbbf9000000,0x4bbe90000094bbd9])) (L (p [0x84405c901088,0x809890000844058,0x90000d2405c90000,0x80825c9010104809,0xc1000080825c1010,0x1820044a01018340,0x48a010180816c200,0x8cc04ca0101808,0x8c9001680809d90,0x11680817c2011680,0x809c9000000931d9])) (L (p [0x80ce2e900000,0x16f79000000167b,0x900000011ff90000,0x94d3d9010189460,0xca00000005fd9000,0xe463d900008c06,0x3c900018c063d900,0xc081d9000080c,0x92e9000089493c90,0x189493d9000005,0xca3f90000004a3e9])) (L (p [0x81c412a00000,0x6057aa000081c3da,0x90000b000eaa0000,0x8ac26aa010384c16,0xaa180081c26aa000,0x81c12aa000081c1,0x2a200000ac09a901,0x384c08a90000004,0xa7a9000081c19290,0x81c25a9000080,0xc56aa010181c102a])) (L (p [0x830116900008,0x301b290000830176,0x9000c00419690000,0x8302669000094c19,0x290000831fd69000,0x3409a900008f42,0x2a90000830232900,0x82023a90000820,0x232900000441ba90,0x84417a9000c00,0x423a9000084c22a9])) (L (p [0x1b06c1392000d,0x93c13c200000047f,0xd900008207f59000,0x7fd900000207,0xf5900110201b1a00,0x343db9000002c,0x3df1000086c12d20,0xc8012e2000008,0x809d9000008009f9])) Z Z) (N (L (p [0x80caeca00000,0x405ca00002502bf,0x900001102bf90000,0x1102b7900001602b,0xb9000005c3df9000,0x89790000000b,0x1b9000000025f900,0x302bf90000030,0x2b7900000442bb90,0x5425f1000082,0x42ae200000043de9])) (L (p [0x82404c217008,0x817c2000080875c,0x9010400809c90104,0x80949010680809,0x89000680809c9000,0x68080989010102c0,0x9c1010980808c917,0x80809c9011e808,0x8c9010600809c90,0x83005c9010600,0x8094900008300549])) (L (p [0x10181c342200008,0xcdee900000016d7,0x9000000023b90000,0x1a5f9000080ce0,0xe9000000521e9000,0xd21f100000445,0x5b90000001fbf900,0x84455a90000005,0xfbe9000080c6a6a0,0x80c6a62000080,0xd58ca0000001d379])) (L (p [0x80cf8ca00000,0xb425f900008b43de,0x900008b425e90101,0x8b408e90000001a1,0xf9000000580ea000,0x80c50e90000004a,0x1e9000000ca1f100,0x1d2939000001d,0xa1b9000386c13920,0xa7b9000001,0xc1939000001c25b9])) (L (p [0x7103409a900040,0x2c09e9000402c096,0x9000682c09a90000,0x425e9000c03409,0xa9000c02c09e1000,0x983408a900008240,0x8e9000082408e100,0x568e900008f4,0x18e9000083017e90,0xc00419e9000603,0x4092900008f41869])) Z Z Z) (N (L (p [0x5808f900008,0x58106a00008581aa,0xa000085808e90000,0x406ea00008580e,0xaa000085834ea000,0x185834f200000e42,0xcea000b85804da00,0x9605804da0000858,0x4ca010d00839c20,0xb06805d2000b06,0x804d20000858aeca])) (L (p [0x10b00816c2015d0,0x817c20000964054,0xa00009fc058a000c,0x817c200008083d,0xc900008d8058a000,0x437ca00008240,0x5c2010404c044a01,0x9834048a0109808,0x16c2011b04c048a0,0x86c26ca010484,0xc04c2000082404ca])) (L (p [0x10186808e900018,0x683df1010185834e,0x2180080c34e20101,0x8681062000080c12,0xe2000000412e2010,0x186808e100002440,0x9e9000031806fa00,0x267d90003868,0x93900008ac352a0,0x81c8d2a010386,0x80929010181c342a])) (L (p [0x183408e900018,0x3408a901018cc08e,0x900008cc08e98700,0x80c08e900009b408,0xe9010183008e9000,0x80c18e901018300,0x869000080c186900,0x80c22e90101844,0x8a9000080c22a90,0x80d50e9000080,0xc24e9000080c24e1])) (L (p [0x86c12ca00008,0x24cce2000c00412e,0x2000082410620000,0x8241aa2000086c12,0xe2000086c12c2000,0xb8043de900008880,0x9c9000088009e901,0x1102009490110020,0x969000000419690,0x403409a9000403,0x40929000000423a9])) Z Z Z) (N (L (p [0x1393bd9000b8,0x8bbd90000808bbc,0x90000254bbd90000,0x8a3d1000003039,0x79000004439b9000,0x1f7f900040700,0x969000687009a900,0x83039690000844,0x39a90000005f7e90,0x42cea000005,0x874f9000005a60f9])) (L (p [0x80885c901040,0x34058a0104034050,0xa0000bac058a0106,0x80885890000ba005,0x4a000080a05c2000,0x80933c900008081,0x7c20000d50054a00,0xd3c058a0000809,0x95c9010400817c20,0x1040081742010680,0x81782007780817c2])) (L (p [0x308b7900000,0x1fff9000691409a,0x900008308b690000,0x5ffe9000096c1a,0xaa000096c08e9000,0x80d00aa000080d5,0xcca000006825f900,0xc06817e20000868,0x3de9000011809e90,0x86825e9000080,0xc8cea000000412ea])) (L (p [0x80cd2e900008,0xd60ca000080cb26,0xa000080cfeaa0000,0x80c3ce9000080e46,0xaa000080dd4ca000,0x8cc1aaa00008cc1,0x6ea000c00466ea00,0xb1806ea000080e,0x3c6a000080d34e90,0x10182008e9010182,0x869010183408a9])) (L (p [0x9103d6900000,0x4896900009603da,0x90000004b1a90000,0x687e900008483d,0xe1000086c13c2000,0x84c3ce900008d81,0x2aa00008b012ca01,0xd82426c200008d8,0x12a200008b012c20,0x4ccea000082,0x4106a00008241aaa])) Z Z Z))
def p10u2d5 := pageBank E 7 369 46 (N (N (L (p [0x380,0x5fa4000080c70e90,0x406070f8a401018,0xd40a290040635028,0x8400068087789000,0x1a57240104808,0xac1004043402e04,0x8e005c90043e,0x205f04010387c05,0x980c042a02a0401,0x1a8080b0900c6a02,0x2c44010180896c1])) (L (p [0x2084,0xf5240000ac805890,0x20268f040000a,0xd805490000202697,0x40000d580549000,0x350016240000809,0x1fc1000040b65704,0x18d80816c20042c,0xba01308000091005,0x4900002580162401,0x1b02404820000266,0x130801048200442])) (L (p [0x2035,0xb1a4000080d6e690,0x20359aa400008,0xc886900002032c2,0xa400008cc3ce9000,0x203749a40101888,0x8c9004062002386,0x311020084980c40,0x802184000080c18,0x6900c100d022a403,0x403408290000203,0x8aa4000080dc8e9])) Z Z Z Z Z) (N (L (p [0x2160,0x8aa4010b06804c20,0xc875e400060,0x5417e1000181505d,0x8400008321d69000,0x197640000138,0x81d1004360902b04,0x183476a900002,0x36cb24000080da6,0xe100000005f76400,0x177f90000001,0x5f724000000577e9])) (L (p [0x2b30,0x162400000013dd90,0x84f56400060,0x817d10001808015,0x6400060340519000,0x180205d440008808,0x17910001a0209644,0x29830051900018,0x1101464000600825,0xd100018020954400,0xb80825d10010a02,0x974400000053dc9])) (L (p [0x440080,0x9584000403425a90,0x100d094a400000,0x4b4e90000209093,0x840000c7024e9000,0x26d42ba4000080c,0x7ed900406081f964,0x8316a7900002,0x31fb2401018207e,0x4900406671008800,0x80d64a980c4408,0x682a03100201a22])) Z Z Z Z Z) (N (L (p [0x434020,0x9704010191804c20,0x2090130a030d0,0x808c180c0e1a010,0x8000080921c1004,0x63501108000b808,0xa3d1000020228f04,0x4044392900000,0x16aa9e4000005818,0x79000001608ae400,0xb02008690002c0d,0x22a400008581869])) (L (p [0x25b0,0x61a4000011825e90,0x646023a401018,0x683ce10000091097,0xa400158680929000,0xe46024a40000095,0x1fd9004063018b24,0xe481d900002,0x302072400018c081,0xd1004062524b2400,0x894a3c90000625,0x28f440000adc0549])) (L (p [0x10110,0x5ea4000404417290,0x20908aa400008,0x2422a1000021187e,0x240000d7022a9000,0x211a36240034034,0x8a90000268061a4,0x9a022a90001a,0x64026240000830c9,0x4900002113262400,0x88825c90000220,0x978401110202549])) Z Z Z Z Z) (N (L (p [0x40e022,0x8604000000a09d10,0x212074400008,0x881c100018020cd,0x640d010640989008,0x320b027040106008,0x334900422020ce24,0x10106425c100000,0x43396640000004e5,0xc900000073966400,0x3005590003402,0x9744002300809c9])) (L (p [0x2031,0x7b24000000465d90,0x11972400000,0xc65d10000007196,0x6400000ca7999000,0x329c7240000030,0x4d790000011136e4,0x9825f10004c,0xb0278400008304d,0x690000211136a400,0x89825e10040626,0x2384002d83408a9])) (L (p [0x436090,0x2304000096812e10,0x300c05f8400008,0x8819490000220065,0xa400060201769000,0x20c735a4000c030,0x17610000209061a4,0x824186100003,0x5e061a4000083223,0x49000022208e2400,0x88023a90044408,0x8c2401100202329])) Z Z Z Z Z) (N (L (p [0x45a020,0x97040000808a1c10,0xe940146400038,0x9a1910000053016,0x6400038300519000,0xe0209644011584c,0x48a81c260205a08,0x103824048200056,0x202626070980808,0x8900002530162401,0x383005090040e02,0x960401010d05181])) (L (p [0x1a190,0xf6a4000886417a90,0x1a19096a401018,0x30326900406110ca,0xa4000010c6599000,0xc125640000044,0x4999000002409764,0x1202c09c900002,0xc12524000084449,0x8900002240972401,0x189008c9000020b,0x17f24000080c5ed9])) (L (p [0x2c22,0x21a40000b08b0a90,0x18d3a4011b0,0x6c128200002090f3,0x84000086cccc2004,0x360904108010d824,0x1a82088100d02424,0x2004034092900044,0xb02724001002c09,0xe1088100b0252420,0x402c0961000120d,0x22a4000483408a1])) Z Z Z Z Z) (N (L (p [0x47a020,0x9304010600825c10,0x418020950401088,0x825810041002097,0x401040082541004,0x1a02096040109808,0x24c105c020209704,0x13680824c10050a,0x209704030680808,0x8900466020232401,0x183004490040611,0x1224010180824c1])) (L (p [0x40e090,0x22a4010382408a10,0x2075a2a400000,0xac25a90040e13092,0xa4010181c4022000,0x62b022a4000080c,0xa6a90040607060a4,0x8951fc900406,0x2534b24001c82c63,0xc90e4020318b2400,0x20df90007201,0x2072400000060de9])) (L (p [0xc8,0x8d6400000461f990,0xc3256400000,0x4d9c90000208365,0x2401040347f09000,0x20b1ff24010402c,0x7f4900002442cda4,0xb94116900000,0x172da400040343d,0xa9000100d0f4a400,0x5bfa90001a0b,0xf6840000b0888e9])) Z Z Z Z Z) (N (L (p [0x47a0c0,0x1124010602005490,0x4180d0142401060,0x817410041813011,0x2401298300509000,0x1a0202624011e844,0x489004181101424,0x104044058900410,0x1101424000883405,0x89004220205e0401,0x984404890000211,0xa2e240d010480981])) (L (p [0x406080,0x88a400018441aa90,0x406116b22401018,0x459ca10000233093,0xa401018cc24e1000,0x2b0f6a4000c0ac,0x26aa0040e130f2a4,0x8ac12aa00002,0x7332a800008ac12,0xa20040e093328818,0x81c12a20040e1b,0x4a08001584c08a9])) (L (p [0x2083,0x65640000000d9d90,0x83656400040,0x347f1900000006fe,0xe400000881959000,0x20065e40000031,0xcd79000002208e64,0x8023b900044,0x808c64001002023,0x3900000220976400,0x8025f10004408,0x956400100202571])) Z Z Z Z Z) (N (L (p [0x4120d0,0x1208000086c12c20,0x20c0152408068,0x809890201a02024,0x2400008440589020,0x40b02704080102c,0x941034040b02604,0x80825c104c1a,0x202224010480808,0xc100002b40132401,0x1e83004c90041802,0x5f040c068080909])) (L (p [0x660d0,0x22a40000005c8e90,0x18c03023a40000a,0xd408e9000020c199,0xa403060340829004,0x18b5021a400009b4,0x1869004060c041a4,0x1018301a2900002,0xc5a9a4010194c18,0x29000060d022a400,0x9b422a9004060c,0x88a4010182022a9])) (L 0x4d9d9) Z Z Z Z Z))
def p10u2d6 := pageBank E 6 71 47 (N (L (p [0x22b0480904,0x40e66012081584,0xc040444a07048080,0x881002075a009128,0x1c26020920408808,0x320bc08002300825,0xc100646010118200,0x2c08088a4000017,0xc0be4800002ec17e,0x10000101af992000,0x2035db84000e004,0xbe0a031a8080a01])) (L (p [0xac0ca32,0xec193240004,0x44c0bd0801018304,0xc610020308899420,0x241a020220406020,0x40ba08010483004,0x41010110102f0202,0x220205c04008242,0x202408000096804c,0x10031c0104982004,0xda850130400005c8,0x2648011980824c1])) (L (p [0x406200404442,0x56130f2a40000,0x40f1a548000c0ac1,0x2a20020704879420,0x4561b04a080081c,0x3666410001582408,0xa90002b048114281,0xc3609022040081cb,0x409508001584c24a,0x9000010396952000,0x222405e240080c18,0x2424801018444889])) (L (p [0x21b0483082,0x441105e240008,0x220bd0822040441,0x709040080882e420,0x4360908a0411020,0x1a12848200403425,0x2140608068fc1388,0x8100d02027100201,0xa041080101888184,0x90020310030c2004,0x62208a240080c40,0x1150a03110202209])) (L (p [0x4100d36424003941,0xd9480000021bf2,0x9036090681102000,0x21b2d3040008018,0xbb0800063981761])) Z Z Z)
def p10u2d7 := pageBank E 5 7 42 (L (p [0x158243ca,0x1ac3609022040159,0x6812a1040e1b2d20,0x40afbb064c1ac120,0x2022041039680481]))
def p10u2d8 := pageBank E 4 1 35 (L 0x760ca62c0)
namespace Cp8u4d5
def R := chunk B p8u4d5 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d5 i n := chunkSafe noNext ok
theorem a0 : R 0 6 (p [0x2202050480a82,0x2000400000000000,0x40000c0820e04549,0x208281905041941]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d5
namespace Cp8u4d4
def R := chunk B p8u4d4 p8u4d5 6 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe Cp8u4d5.safe ok
theorem a0 : Q 0 [0xd82042035a2e0c,0xdb6e2d2c5b1e2938,0x904107699a7eb2e6,0x987cc3f338900820,0x805480820cb88789,0x34d7803e67120820,0xed12c43c49a6bd53,0xcce27607038540e0,0xf0549829446adaa,0x734ba29125169220,0x700791280a0e0041,0x44c0820e21e24d3,0x5ea7338904107033,0x18f1269af1ef3389] := by decide +kernel
theorem a1 : Q 8 [0x8104140c82820,0xca0ec5ea59aebd1f,0xf5389041076164d8,0xbde335d7987e3de2,0x40000f8168c00000,0x44514002e0,0x5150208281920208,0x380feb1e69af47fc,0xce241041c0c03017,0xcc9a6bc03f3389d8,0x1c0e1603a3f8228e,0xc190186ed0060cd8,0x782082083b00fc0,0xe070381c0e070283,0x145145c0e0180f6d,0x924929877125ca51,0x4494510a2a451145] := by decide +kernel
theorem a2 : Q 16 [0x2813,0xe3c62ab813e0c629,0x20039082211208a0,0x2832000000000160,0x60c4ec62c01f043c,0x480080001809f13b,0x18b0d3c18f13b6c0,0x1164c289f35c62f8,0xc5b2e29389d82042,0x30029d735c62957,0x159149c48000080a,0x5b94ed5b70eb06b,0x6b349000145014e,0xd38c3ac18706b349] := by decide +kernel
theorem a3 : Q 24 [0x3610110616a,0x282f34138be316c,0x78a4e640020140b5,0x2a7e813875835835,0x9aca409c0000a820,0x8220040106020833,0xa083283ac7bc66b,0xaf47fd4e670be300,0x100106022e168830,0x2082208203802c11,0x22892885005d4800,0x303ae1c63160,0xe608789001000c04,0xf8718b9802e08789] := by decide +kernel
theorem a4 : Q 32 [0x30d00b06080a,0x55cd758be3169629,0x3a900100603c62e6,0x19b8c5831e3d8208,0x381152ccdf78cd75,0xe61f8f799db6028b,0x85f19aeb17c62f8c,0x5271ec6185f18c28,0x140381142cc1936d,0xb60008004962d3ac,0x3ac3ac1acda40005,0x4ae69d61d61d60d6,0x69ec00000002f005,0xe29f8b1803e08799] := by decide +kernel
theorem a5 : Q 40 [0xd,0xb6008b8513e6b8c5,0xf18ac8a4e2400000,0x10027c62c53f13b0,0x4346b41202840090,0x4fa75a04eadb9a4a,0x35800008013e2e62,0x762760c68d600028,0xa029da82e1d60c38,0x359aca490140827d,0x3ad4174e334946b0,0x82505c2420150439,0x920860000001802,0xae3162c6316087a9] := by decide +kernel
theorem a6 : R 48 3 (p [0x2804f82ae0178c1,0x8218a48008000185,0x5713b0cdc34f063c,0xcedb00454b0b55cd,0x82e2f8c5b2e29399]) = true := by decide +kernel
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
theorem a0 : Q 0 [0x9240701b8301922,0xc180c06030180c1,0x4514565add565dea,0xb47715a5baad9f49,0xdb0381140380bd0b,0x88208080080d809d,0x601e1486293a9ac5,0x1f159000086481c,0x5e92094e6130994,0x3802f19148709492,0x4a6027892e528a24,0xa2885162aa8a2924,0xfad3f6a7eb22b21f,0xa4820820e1407f00,0xc1017d28283c0820,0xe0700c1574a0ab81,0xf71b8060faaba9e9,0x5f660e0fb8136134,0x566fa68af03a5c03,0xd2e945a05a00c080,0x580004080780e808,0x82c00f888f1261,0x29e34e2c92480004,0x303803d241250984,0xc61ca632290e1292,0x494c00f125ca5144,0x94510a28a29313f5,0xa7e9efd645663f49] := by decide +kernel
theorem a1 : Q 8 [0x24925530,0xba01ae60ab389285,0x2a954034ac512552,0xa806958a234566fb,0x3d41b55e668acd55,0xc87d047403350440,0x742b510110004,0x110004110e848515,0xd19f7676ee0dd4bf,0x2188f12562962921,0x74c5d48069453949,0x4514498b10a07e90,0x633fe9e7a0db3d06,0xe0e4938938503f01,0x81008005d490a08,0xcf8279e0d2c164dc,0x1824c241090486b5,0x4511a0642fc7cf96,0xdf559fca30490490,0x880008880000e84b,0x900088301d0940ac,0xed53cf75d6ea479a,0xca709280692c0c01,0xa58a4a24c18928a2,0x9c9745124f06936,0xcff5d69347f01fa7,0x12500d201ac0c4b1,0x4944983124ac5145,0x160374934bf49b83,0xfa91e9347f659c49] := by decide +kernel
theorem a2 : Q 16 [0x12480e0770603,0x240603019c8a2832,0xca0c14506020d4c6,0xbd56eb55a3b8af16,0xab3dfa48c3014df1,0xc00b071f38228ec1,0x168a2406038180ea,0x98228ec1c0c34134,0xd02b0419b2af4018,0x20ec41f81976db03,0x811503819e0a9304,0x14a24a2d95bb02fc,0x141bc5675358a0ae,0x292924b480a07033,0xc914901641641727,0x57bc561705984c9,0x203817c180c91060,0xc06030180c060a28,0xa282ebac917aada6,0xab04f15823aad9f4,0x9d851415c549e5ef,0x1477a062e170b854,0x9e9451de945c2e55,0x9be9a2b355668acd,0xc2e15f62bed265fe,0x28ec5498afb7d827,0x8a3b147628ec5140,0x54020400004,0xd60d10d4ed62d30b,0x8218a48000002c3b,0x260008000201d7,0x4514514864df0cee,0x1c5c296e1b318ac9] := by decide +kernel
theorem a3 : Q 24 [0x30a12,0xe021020101124280,0xa8c1718241e0b26,0x90c1261203a00002,0x80000280075d5005,0xcc045a50f68d7dad,0x6e1b26fb62649208,0x4824015144680867,0x1e51e22fd4e3f0cf,0x824824800000008f,0x1d068001a000870,0x1d0940a769c61d60,0xd7a9200000110011,0xe0004009c479e90b,0xc3ac39389d861c24,0x87014000001,0x818005aea8002010,0xe32870dbac365de1,0xb9d86da7e93b0381,0xc2a0703fc15260a5,0x11ab60779a5d1482,0xe2c5f1eaeb1415c5,0x2525169220703fc8,0x94050701a5827ce0,0xbac15ef17160d309] := by decide +kernel
theorem a4 : Q 32 [0x92494c3b8924a,0x2882628b10a2c515,0xcd29fdb9fa93f0e2,0xc567b84c69242c89,0x280a48209c0b7873,0x877f2c6985c56510,0xc0002bc074600000,0x5380e8145,0x145040e27631601b,0xc524020820152020,0x832e0afc07e6847e,0x7fc0cf803c1041d,0xa25829f04f9a10f8,0x1df01be007145170,0xb8519288d4a2428a,0x13f05498a28a8162,0x8a12f0d207d5c66f,0x8cd64524208402c9,0x145202830800467c,0x142f04f9c164d218,0x24c24410418509f0,0x448a2922142cd480,0xb8c1a982c9a43049] := by decide +kernel
theorem a5 : Q 40 [0x4104684924,0x924280cf871f0d5e,0x62e1cd10cd2510c2,0x820a600b4820820,0x280c710d5e5ce06b,0xa219a48440000019,0xead4404400104400,0x104400c748515d28,0xf7676ed8dd3990f0,0x7892022000024000,0x24024024685f874,0x9bdd4a775b1d126f,0xdc4cc66301d0000,0xe841d0000107400b,0xf01401134db521ed,0xf1dadae40e33ee88,0xd064800011000080,0x253b46ae3160efc4,0xec30d10c00000016,0x9000011060048049,0x235726f0ddcc373b,0xdcec36d384c6924,0x2c89280a09298b98,0xb98b96358b169443] := by decide +kernel
theorem a6 : Q 48 [0x449c,0x89382e060293b649,0x4180c05070180c06,0xb311662083036d7,0x55b4bc0e965c1d06,0x4a4d910402e00a06,0x22020a0c107117e,0x68fcd0e69cf32092,0xb21d00000ba0000,0x3dc051060000c0c0,0x8a808019df80da5,0xed759ad23dd29fac,0x800000c003dc0180,0x9a41de9a3c3ac1d,0xf87270c305992cc0,0x830196449c0410e7,0x6030180c0673a00,0xc180823bb18ee955,0xbac15d1fd274a4d9,0x926d0180e0e70419,0x105060e0dfcd0f9,0xd62d8f2f783482c8,0x1300820100900059,0xe3e4ee62e05bac1,0x9a4a21a492530ee2,0x4b94a28928a21454,0x8a228a1aed8fecef,0xd49f852dc56cc263] := by decide +kernel
theorem a7 : Q 56 [0x100,0x8c2893807080c060,0xa16701041073af08,0xf9b73d5304900000,0x7502000810005c8,0x202d802d93c1635e,0x1b4a7058d7db1327,0xf3d80007402e8000,0x117014418021e028,0x289504076301bae,0xd75badd6e94fda40,0x60022e000124,0xeb4eb0eb18b0eb0c,0x306900010f000408,0x20400300165ce7,0x5b2786dd61bb986d,0xd61b69aacf61d000,0x20e0401ba03a000,0x83a00083a02228a0,0x8b5b5ed3bfb6c60d,0xe97ee88d26ca0410,0x54c0820cb841f07f,0x9a1ef839f033e00f,0xc287f81002221141,0x410ea00cc45f83bf,0x6f9a16f99049059] := by decide +kernel
theorem a8 : Q 64 [0x2c240009,0x255009608b27a,0x245e8937a250f6c4,0xdc6d30e800014702,0xdd00001141d004,0xdc050014541db7c7,0x6d8edb1e2f06e88d,0x274a041056141041,0xc28f84fcd117c1cf,0x81ff007e144fc080,0x488032414212651e,0x75e0df3717a96092,0xd20820e045c26f8,0x49cd10fc25f81df0,0x3820ec25f81c0e0,0x70381c0e050628a2,0x8b81c0301edb08f8,0xd7bedd62b49f7da3,0xbaacf6ab6624e482,0xe05270149db20301,0x9c8283808a24e0c0,0x6030598820c0fc6a,0xb75c0e9f1b67a0c9,0x49d220040a080548,0x822020839479d79,0xa1cdc5e3e7049069] := by decide +kernel
theorem a9 : Q 72 [0x17701d48,0xa20002d083a00b38,0x901120eda90f6d8,0xed3bf9dcedd11aa5,0x300040501217742d,0xe045c07b808f3403,0xd216f00019009040,0x12471a75a0ef53b,0x479e09298600028a,0x859d0ab810f02be0,0x21cd00700015f000,0x4080001966000300,0x8a2b6029e45e1b75,0x86e761b2ef0db4d5,0x6ca5524902aa8ada,0x9240c0d4490abc91,0x491220a76548701b,0xac06d2ee33cff495,0x4a61041021259202,0x251c69d69a3d1aba,0x42f0494c3082090a,0xb850641043908021,0x3ad0a7a3574e3049] := by decide +kernel
theorem a10 : Q 80 [0x1000c02,0xfc0b38137031e029,0xf003820838180618,0xfc30e68afe12fc06,0xf801f6d8022e142f,0xcd1571449c518714,0x27f0038040230a30,0xe01c010603050b38,0x9020820e14fc23e6,0x86be641240b40000,0x4080000810005c82,0x11456c01645e0b1a,0xf0db6382daded89b,0x2cac52c5242e98ba,0x900d28a72928a282,0x8bfc42a05a0ca3fd,0x29a0e941b2493892,0x104201628a481480,0xa8c17182a3059348,0x609309104106145f,0xc4914510a166a405,0xc6093f82c9a63049] := by decide +kernel
theorem a11 : R 88 2 (p [0x180cb8177028,0xe041c057e00fd820,0x42030028cb9a2de2,0x89f8a1fe281fe00f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 90 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x48a5522954,0x8a5522b1e41be4b1,0xd4954928a2a91492,0x8a2a914a4b22a918,0x6ce5d40748820ce9,0xd9541e5a5cacfb83,0x2494512ff4514517,0x5155545145175155,0x545174dfdd555743,0x6ae8d505fb4dfd59,0xcdfd47cdfdbbf26d,0xae4a8c9251451451,0x4415dd09aaaa28a2,0x886d1950fd145174,0xddc36aaa1b0dca8c,0xa1b507567c9baf26,0xb8f939db4ca65b25,0x555554078827ca83,0x95555501ab2ab2aa,0xf301f32a1ffb2abe,0x8ae556501d2d47eb,0x6ebadadba07e0c07,0xe92d92aaaaaa03c4,0x11e541caaaaae8c0,0x6acaacaa80d59559,0x55f45683555607e0,0x365bbeb6b8f5b5b7,0x40f5f76592d928a2,0x8a28a2e84d5c515d,0x145e68a2ea2aa28a,0x2ea2aa2e9bb86d5e,0x4570e0db5cb73b2d,0xe0cb6bee4311fcc9,0x924901140dc17601,0x782ace64f640602e,0xc441562320301762,0x20ab1104d05d90fa,0x4e0aaabd1c84d0d,0x9a2b3613456492cb,0x69b2c07d96ca2c86,0x8a28a28a2e82c05d,0x500f45179a28ba8a,0xa8a28ba8aa8ba135,0x6100784564a8cb65,0x32dd25b67e623249] := by decide +kernel
theorem a1 : Q 8 [0x9249,0x4c23f125ca514494,0x510a2c5551451070,0xf7f435fd0bff40fc,0x5610fe8038040201,0x29a22e85b0110f9,0xa581d05288189440,0xc5011079a580c46c,0x34d02b8083e829d0,0x410ff062b9c782df,0x33a90c0b40002211,0xe84502000110887,0x4228100221db43dc,0x3a0b37f0ea042203,0x61d01b5082807807,0x83bc5a0b3bf05973,0x82cd9f9674e49200,0x7384406f87404,0xd020000361101b08,0xe7d800220361b0d7,0xe86cddc06d02036,0x36036037828700f,0x4a036e33bfe5baf9,0x6d3e5ced96482082,0xe1433f00c10c7d2,0x8283c0820e0700c1,0x574a0ab81f71b806,0xfaab0bfd2bed0fc,0x1f7026c268acdf4d,0x15e074b807a5d285,0xb973993bacc9c25d,0x178b659208208385,0xafc030429f4a0a0,0xf02082abc0e0182a,0xe941570381c03055,0xd282ae04d84d159b,0xe9a2b341cabcab01,0x9bbe55aac27f4ac9,0xb3993b4cc9c25d16,0xfecb24000008808,0xf0e809a1566006c0,0x88443a114000884,0x43a1140220361b08,0x70e86cddc06d1a68,0xacd84d159be90ce9,0xd773b5de2d760fe8,0xb245a05a00c08058,0x588203a020020,0x807b1077c41be105,0x7c413f1047037017] := by decide +kernel
theorem a2 : Q 16 [0x2c3b0,0x2600080002028a2,0x8a2ee2cf08a7c227,0xf08c386c21c5600e,0x9d4aa452a914aa45,0xbfc9662ea6fa4aa,0x49451548a4945154,0x8a42ef2455226c90,0xa44141ba2de9d952,0x3e5b1ca7321e0fd2,0x5144bfd145146d44,0x6aa28a28ba8aaaa,0x288b3baeaaa86dd5,0x55558afda6fef2e6,0xfebbe6ff02e74eda,0xf935188c46ebaebb,0x68abdaea6f80d575,0xd0dbb6bb2a1fbb68,0x6c53ed7406a86c37,0xaa0301a47bcba4b,0xd8d25d3de773bc99,0x4cb623555555018a,0x3ca9387f95555501,0xab2ab2aaf301c227,0xf2a0e55457ecaaca,0x3b1aefd6ec75bb1,0xe2f0681f496c46aa,0xaaaa0313795270ff,0x2aaaaba301ab2ab2,0xaa035655655457ef,0xaabce060339c0bd6,0xd3deb76307f5f740,0xf64b623db0381140,0x3849d0b882080800,0x80d847d601e144bc,0x5117d439c50cf142,0xbc000219207093a4,0x8253980cf043e06f,0xc0c7814e2847c00f] := by decide +kernel
theorem a3 : Q 24 [0x3aebae8f7da3c,0xf6ba0395d76d0d8e,0xfdae80e50d86ed74,0x76eda1b852603d18,0xedd6efe92eeb497b,0x1badd79329d6e940,0x34806b0312c52501,0x1cf8925628a28b2b,0x5263ae931bff46bd,0x2633e15e08f880ba,0x492c0a070e7c9149,0x390471c11b70469c,0x1197144dc10a7801,0xf1d92c764b1d8934,0x18df820b046dc11d,0xc764964060301962,0xb2030180cb1504d0,0x60283b5d9e2ba00f,0x2ae00c1941947653,0x1dd2ab39b2cca4ba,0xe9bfbaedaedae80e,0x575db5db5d01cb68,0x6ed740686f282dd5,0x97c5263bb515cb7d,0x15cd3d25e05cd9db,0xbcdfd46cb2ebaeba,0x35f68d3dae80e575,0xd0dbb6ba3b887743,0x61bb5d1dba1b75e7,0xa4c77694cb7d25d,0xd692e9eed35c7c99,0x4eb6ccb2a4d2633e,0x3b1971dca3b95272,0x8ee51dca3b9746ab,0x15c0e51dcafb49a1,0xb8ed263b1dd269ea,0xaeeb897b184badbd,0x6e9adb200000a804,0x8000431e85fd0ab,0xa147426e023c500f] := by decide +kernel
theorem a4 : Q 32 [0x13380a0,0xc0c00a00084,0x92391f86c77c364,0xbe1b14f0d86bfa00,0xe914aa452a914aaa,0x4ae91449f258ea49,0x2408ed4552292448,0xf245522902a2b6e8,0xd232485220ca9d01,0xbac065301a47b8d4,0x1e525145145146d4,0x57455551451448fd,0xd75555146d45575f,0x55d75554776acbbb,0xfacb96facbbcb9df,0xab39bfa8ca653403,0x4960600d2c525012,0x2f8928a209cc43f1,0x449323749907fa3d,0xe9319f0cf04fc405,0xd2516881c45f2252,0x40489c12070479c1,0x1971451c10c7801f,0x2480e21f06032406,0x3019c8a28305141,0x80823fe3eeab1df5,0x590b8ac4fd5617fe,0x803c764b1d92c762,0x4d0641e082c12070,0x4771d92406031506,0x58ac80823fe0c065,0x8a826830141daecf,0x1506655c01832832,0x8edd63ba557630b7,0xa5ca4baebaedaeda,0xe97f80e575db6d1f,0x7b5d01cb686ed740,0x686f2daee2931dda,0x8aeefe8ae69e92eb,0xbe5cea3e6fea3a69] := by decide +kernel
theorem a5 : Q 40 [0x924071,0x5b83019220c180c0,0x6030180c14514505,0xd74a9ca7d564beab,0x217158c3aac0ffd0,0x758a58a485d3175,0x201a514e52514505,0x2af88540b418affa,0x4ae8320f418df88b,0x837e202e10420162,0x8a4814808778249e,0x9038236e68bf822,0x1f003c41041852af,0x12451442859a9012,0x47047fc12a7345dc,0x110701d000014000,0x140140173103691,0xfda3ef694f86c59e,0xd0f728700748a552,0x29548a5522b1e4a5,0xe5b0a3d25524a28a,0xa4524a28aa45290a,0x1e2a9186ce5d4074,0x883ea76529cb4cac,0xfa23249088000888,0x9dd2e400220,0xc004ce924a93faa4,0xaee8f7ba35e1ce0a,0xf080b800011004ee,0x40489bd12781e,0x7034e055c06fc00f] := by decide +kernel
theorem a6 : R 48 4 (p [0x4400000,0x59ead44044001044,0x104402bf48515d,0x15f749fdd2377475,0xc4bc1df101700820,0x8981041c59f8b1cd,0x277c45f873f093e1,0x4b1c042040202248,0x50010ef049bc1227,0x471cd18f0419e00,0x7820838198aff157,0x9a4cf887f15be11f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 52 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : Q 0 [0x914aa452a914,0xaa4563c8bbcb60b7,0xa4aa49451548a494,0x51548a520b3c5523,0xd9cba5ae9107d4e,0xca26f2887ca1cfe8,0x5b83b81fa288e7a2,0x8a28ba8aaaa28a28,0xba8aaaa28bae8afa,0xaaba1b5746a80c06,0x49e25e49e20e49e1,0xbf930af06f037157,0x745145145114f7,0x451d555145144368,0xca61e8a28ba1b13f,0x5550d86e54610189,0xb897e4c3ff261af9,0x30a706702f2d803a,0xaaaaa80f11279447,0xe55555406acaacaa,0xbcc07ccbe88bcaaf,0xa2b955940621e20f,0x5b0ffad86796f84f,0x82f81396c01d5555,0x5407887bca1df2aa,0xaaba301ab2ab2aa0,0x356556557d15a0d5,0x5580c91c39c37eb6,0x1af5b0cf2df09705,0x701f2d803a28a28a,0x28ba18eae264e8a2,0xf345175155145175,0x1551743617eaf22b,0x842dc2bcb614e5b0,0x9f2d84b82780bfcc,0x1e492404508f05d,0x810e0ab3993d9018,0xbb1105588c80c05,0xd8882ac441341764,0x3e83f82aaaf47213,0x43668acd84d1583b,0x837b2c19d960becb,0x5745827a28a28a2,0x8ba0b04757945179,0xa28ba8aa8a28ba8a,0xa8ba1357470c22b0,0x3f0372d81796c09c,0xb603ff301700f007] := by decide +kernel
theorem a1 : R 8 3 (p [0x16816,0x8030201600010232,0xe03a020020b0c3e2,0x33f88bbc229f8893,0xe21ee11e08e00010,0xc0e19749049418f8,0x2df051e08fc0ef14,0x31e043a492530c3c,0x497294512514428a,0x28a2ce2bfe89ffa2,0x2fe8bf8ac2ffd07f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d1
namespace Cp8u4d0
def R := chunk B p8u4d0 p8u4d1 11 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem a0 : R 0 1 (p [0x8a28a28,0xa2e82c2baa13d145,0xe68a2ea2aa28a2ea,0x2aa2e84d58423c22,0xb07e0dcb60bcb609,0xcb607fe605c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d8
def R := chunk B p9u3d8 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d8 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d8
namespace Cp9u3d7
def R := chunk B p9u3d7 p9u3d8 1 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe Cp9u3d8.safe ok
theorem a0 : R 0 7 0xe01c03807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk B p9u3d6 p9u3d7 7 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem a0 : Q 0 [0xf181735807a9,0xc91600e03c038001] := by decide +kernel
theorem a1 : Q 8 [0x27,0x74ee09c1381f01f2,0x443202f53480b80f] := by decide +kernel
theorem a2 : Q 16 [0x5,0xe05c1381f000c0dc,0x1382f03e0dc1b82f] := by decide +kernel
theorem a3 : R 24 4 0x100004009203037 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk B p9u3d5 p9u3d6 28 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem a0 : Q 0 [0x7dac01d54,0xd0078006000e2e02,0x805e5b6147608208,0x2283a0a083282082,0xc04114107414104,0x14b250022a80a164] := by decide +kernel
theorem a1 : Q 8 [0x4,0x1041da2408301da0,0x29020822e050a0c8,0x82083015019b0a0,0x8328208281050305,0x82820ca0a04140c8,0x2820ca0828104140,0xc82820ca08fba1d3] := by decide +kernel
theorem a2 : Q 16 [0x418080548,0x820832a04105031,0x282820832822a808,0x150292408381d818,0x8008001180c0020,0x800c28a0e0761b6] := by decide +kernel
theorem a3 : Q 24 [0x140280204040,0x4802041042064141,0x650400000081800,0x5800000080005800,0x82082282a4041065] := by decide +kernel
theorem a4 : Q 32 [0x240179,0x34170a2c49cd00b8,0x77a0c00150292802] := by decide +kernel
theorem a5 : Q 40 [0x10208208b30,0x20832a04180a9810,0x4106501f01741240,0x3e0002002816a9a2] := by decide +kernel
theorem a6 : Q 48 [0x410411451,0x410650418a241ff0,0x502f1409c5145000,0x402816a1602082,0x2614106504000020,0x600178000080005e] := by decide +kernel
theorem a7 : Q 56 [0x124581b9835315d,0x6081b82481f993f8,0xc11cd605f5303fb1,0xf8c935813d4e0206,0xe92041c0c1520703,0x81027041041c08a9,0x3b6141040dc1052] := by decide +kernel
theorem a8 : Q 64 [0x1,0x602260410414000,0xff91200be9204f40,0x23c007fe305f359,0x5b80782b82be5534,0xd79038279acadc,0x1c188020c070301] := by decide +kernel
theorem a9 : Q 72 [0x104104598,0x1041041041c0c587,0x250dc8bc8bc971b8,0xcd66b24d70106741,0x600ec00b06d53c02,0x92d2e7019e54c57,0x5c24104104180080,0xd4c0176041941041] := by decide +kernel
theorem a10 : Q 80 [0x1fd2bc04780770,0x9f0000029c614500,0x27c21c1bc25c5145,0x8fd851450021c00,0xa00a04045041fc,0x507714514581206f] := by decide +kernel
theorem a11 : Q 88 [0x2,0xc7416e13e02fc05,0x784b8639245f4847,0x92000c7145142fc2,0x1e07f87f83f85b92,0x6b077269016e0514,0x2bc11c1bc00a7001] := by decide +kernel
theorem a12 : Q 96 [0x5f87f8a90,0xb8816e017d60af8,0x885c09eb000019,0x26baa187580a7149] := by decide +kernel
theorem a13 : Q 104 [0xbc0080000004,0x1041141041141481,0x1d726945f2494833,0xc0040194ed067aa1,0x8758a480007c0638] := by decide +kernel
theorem a14 : Q 112 [0xb8100ed,0xb6d827c104107030,0x4180e060200208,0x381c0c012e000035,0xc614002800e000c0,0x380006170381d86] := by decide +kernel
theorem a15 : Q 120 [0x200029e135c5cc06,0xb8248008020d0190,0x28a00a08208,0xc08a949160435c16,0x450a7040dc124004,0x8c06001004006] := by decide +kernel
theorem a16 : R 128 6 (p [0x4910,0xc086f82c8a19e083,0x3c26491604860b22,0xd0c1a9c2600006f8,0x2189d8b9c2400400,0x2003020839,0x614f1687aa799049]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16))))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 134 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x6d85040a060,0x98a08200006db0b6,0xd168030201600016,0x2080e8068010403c,0x2d02d740c0805800,0x588203a0202d182,0x1edb6070a283a06,0xa1ad435b9640349,0x60600d2e5251060c,0x4034a20d20980e20,0xf4530aa4160286e0,0xc8c1a59b83049040,0x1d2492e648925528,0xa24a28a1b103db04,0x50048202a094028] := by decide +kernel
theorem a1 : Q 8 [0x1b0381d8580e0,0x170451d83a1b0dda,0xa60c041c0c170208,0x208301c02e0c0506,0x8326c08208290a9,0x24803e2412403d34,0x49249201cd124924,0x803c5d105a249240,0x1e2e8924a6882697,0x22acc58a20c58a0b,0x80d8000014502840,0x5142200000b52011,0x22200004004aa4,0x28000005a9008800,0x2011011100095485] := by decide +kernel
theorem a2 : Q 16 [0x1949128,0xa280f6e6962160a0,0xc5265244a28a03db,0x9a588582c91486a9,0x225140603db07531,0x1b0d8a404786aa3d,0x22817aa9a14b49ee,0x7e681bd2e94f734,0xd069a04e8de4d010,0x10069b5346f2680,0x822020a8e91a05e0,0x4e900a73b0381c2e,0x700fe14f60e34d0,0x4dda5db692417404,0x1901c03f2250141c] := by decide +kernel
theorem a3 : Q 24 [0x1b607038dc2,0xa4f1a6826ed807f6,0xa76db20410414902,0xc8b0b81070ec1c0,0xc34105260adcedb2,0xc81d0d04102fdb61,0xdedb60403c13417c,0x1c0e1d83815c1379,0x170387693c0e34d0,0x5278d027c3b017a7,0x6db0ec5170b85901,0x829b0516a608a3b1,0x7604f06020e5244a,0x28a03539a582e145,0x8a44945a4881c09f,0x2250141cca489451,0x407b734b10b058a4] := by decide +kernel
theorem a4 : Q 32 [0xd81d81170,0x22e04d071bb6d26d,0xb02a48a03539a589,0x45169a291407033c,0x49292a6b49144a02,0x935b49949128a280,0xf6e6960285828301,0x80e07038540e05f8,0x2a4c1351b01356d5,0x39a5d149b0a0e152,0xc01e282901ba5807,0xb020c5b038115038,0x15e0a9305288d5b5,0x4e69769a6145c2e1,0x5288dcb606782a4f,0x6428b5382a4c58a4] := by decide +kernel
theorem a5 : Q 40 [0x10410,0x6022c07020820838,0x878934d7a9c4e664,0xd2c06580c9450418,0xcd0060e04194767,0x32495994c7748ed9,0x410703318f1269a,0xf1ef338900608028,0x868946b401e99c48,0x31b86005005028b,0x20a2814502809080,0x4020a10b24802140,0x48202a1141055b03,0xb02b03a604d041c6,0xedb0ef6c3bdb6c3b] := by decide +kernel
theorem a6 : Q 48 [0x1b614,0x1070290a43368629,0x22d4c56452700971,0x804781761421f0a2,0x83a060e3703fed81,0xde4db6c4ed81d20a,0x4334d62d4c564524,0x524149684c35ca9c,0x64521c2649050604,0x81fd824820de6920,0xb6c1264901c0de0c,0x6480c079939418a,0x2832ca0c14504504,0x141820820c045064,0xd01041c43c49a6bc,0x2f89cc82083b44b,0x10f1269af54f3389] := by decide +kernel
theorem a7 : Q 56 [0x208208a0,0xe9010419710f1269,0xaf00fe6713b60702,0x8a6334d629ec564,0x52452415a130d70f,0x71914c70989284c6,0x629fca9e21c24018,0xdc30110a14e0442c,0x2c5141828a28a80a,0x28ab3041da0a9609,0x7c49a4ea9e671208,0x3b44b047e24d35ea,0x9e6712083b68b043,0xe26d5ca7a9cce09f] := by decide +kernel
theorem a8 : Q 64 [0x2c,0x43d806b8c033c0d8,0x559e5a60504c1071,0xb831f6d82ff61ded,0xb61d80410402a404,0x1065c43c49a6bc09,0xf99c48041044c082,0xe21e24d35ea7338,0x912402281480307f,0x6092085b9a482db0,0x49d81c0e350382de,0xa830725b989068d,0xcb606f9907a69925,0x169220705bc91252,0x28382a905890248,0x2530693466092085,0x79aa480a51251236,0x1a0820803820f6c1] := by decide +kernel
theorem a9 : Q 72 [0x182230440d85c28,0xa28381db6c6e1566,0xd756170028028a2,0x84385b4428bb6c0e,0x4500e0c742e2083,0x81a00406c0feb00f,0x6c0e0702280705fa,0x171041010d860360,0x775807b6c28385c0,0xe818286b50d6e5b6,0x6160a301850051,0x40a28ab3142028a0,0x10402a0b01041970,0x6be24d2702fe6712,0x10402a4041065c1,0x9f8934d7837f3389] := by decide +kernel
theorem a10 : Q 80 [0x321b2082,0x28b0b4281459824,0xa48200100a053a05,0x540542e092802124,0x100521681550150b,0xb0381c0540e0df82,0xa4c14a2356d539a5,0xd969b61450454304,0xc1c3b050410d827c,0x104106080a176041,0x41941c43c49b43c,0xcf99c480006b80e,0x8c00000c00005000,0x4b80e81451450000,0xcf01d18000000000,0x80004780e8145145] := by decide +kernel
theorem a11 : Q 88 [0x4,0x964925ca483de6d0,0x38104c04928a2485,0x402490ba24a02924,0x104d4ca45144845b,0x6070381c2e070381,0x1410e7c28a0edb6b,0x6dc848a24940ef82,0xc59a4925010e7897,0x2b2892e628b648a3,0xb2492530ee24b94a,0x28928a2145891145] := by decide +kernel
theorem a12 : Q 96 [0x104c9e84,0x1d10d4ed5cc12560,0x12412010400b1248,0x25328814904040a1,0xbd07fa53f573043c,0x488004c9e886a76a,0xe683df1286012412,0x104e8a2c8092098,0xc1b98a630439c1fd,0xa490b94052410413] := by decide +kernel
theorem a13 : Q 104 [0x490aa449729,0x450209800104100c,0x710f126b0f27be6,0x7120820e06039e7f,0x126b0f27be671211,0x5a900880111,0x2002421e8500,0xb52011000402,0x20222001285a1401,0x85c30110a21e0442,0xc2c5145145150145,0x1617320f6c2e9303,0x39045c6edb6d877b,0x2490a925ce492516] := by decide +kernel
theorem a14 : Q 112 [0x325919bf406,0x1a26e25e08320041,0x418301a201278a33,0x7893c981b0180826,0xcd81d81981c09a08,0xb8dd877b6d877b61,0xdec9249498c492a9,0x491252446c8847c1,0x484822e903045f25,0x9acb958559ed05c2,0xec0e81838ddb6436] := by decide +kernel
theorem a15 : Q 120 [0x1,0x4880ab813f16791,0x340a26e6e174341,0xa29a09b10629a6ce,0x4d340a7814d599a0,0x534d12fc68ab3c28,0xecd372e52e52e50a,0xf8abc4b1c572a2e6,0x24b98a28a23504c3,0xa00001740740029e,0x31060000bb0303,0x9539041000001800,0x14f000c020d49258,0x6b37832032c9209b,0xc9100449c180c510,0x7051c4fc180a0e44,0x1c04d12f06031060,0xc06455d36720c041] := by decide +kernel
theorem a16 : Q 128 [0x24a205030e71986,0xb94e651310b7c42d,0xfb6160385d01d030,0x62892da204105030,0xc73cc9a6bd4e671,0x20820a060b01c082,0xe39e64d35ea7139,0x9934b0196020b828,0x20c066803d019411,0xd9cd96566531dd23,0xb240b057c0828ea2] := by decide +kernel
theorem a17 : Q 136 [0x36c28a08b16e41,0xc3b0628a2d801851,0x80345005140a2880,0x5156628a81054160,0x20832e18fcc9a33f,0xa9cce25020a98104,0x1970c3e64d35e197,0xcce26639ec063c60,0x30e30a13c289819c,0x822e370bfedb0bbe,0xc3bdb0ef65244a68,0x390060a3b82db06,0x93453c16d8249b24,0x5451282a40820f6,0xe24925cc9124aa51,0x44945143620410af] := by decide +kernel
theorem a18 : Q 144 [0x12598106032,0xdb127010465c180c,0x603019ce803d010,0x76c28385c0e81831,0x601c5807b6d059c1,0x410628282082082,0x832e39e64d5cfd4,0xe67132696032c066,0x4180c570293d010,0x476736595994c774,0x8ec90e800018f020,0xdd01d0004600dd0,0x624c044514101,0xd000030e0401ba03,0xa00008740022ae80,0x88a282100c06806b,0x312c5250117f892,0x5728a28b2b500d20,0x1ab81896292808bb,0xc492b1459401acad] := by decide +kernel
theorem a19 : Q 152 [0x3607,0x6045c0ec09a0e376,0xdb6da28cc2648e1e,0xf18e121029284c91,0xc3dc64531c240208,0x20180838478934d7,0xa9cce252a9248072,0x4492a9540a8928a2,0x82c40a75249201c9,0x124aa51449540a8a,0xa82c40a7745b4514,0x150a2c428a1d0000,0xbb68000cf80a20c,0x1818011501418] := by decide +kernel
theorem a20 : Q 160 [0x68ef83875c1c,0xe1cf070e38b811b,0xfc0e071a6838d1a7,0xc0301edb0208bb03,0x81070df820832020,0xa0c1c0ac08385ce0,0xf26c36fb026e0410,0x41c0e04141e04141,0xa524808d78d38301,0x86c06030180c061a,0x69a682eba9248100,0xcb1c5578eb94e00f,0x44899d24d34cce96,0xb607605607026822,0xe376d877b6db6c3b] := by decide +kernel
theorem a21 : Q 168 [0x208208a28a0ec5,0xea1f35d786ff00fe,0x2551d0b7351725a6,0x35f73a98fb8a3de2,0x8a2dcee66f8cd24d,0x359a34e6d4c1045c,0xec0820832020a0c,0x1d81d81c2e076071,0xa6826edb4bb020e1,0x471c19b681e808f3,0xe80a0f4050696070,0x381c08208b12c0ac,0xc1c2acf0bb670704,0x5c2e3411afdb6d92] := by decide +kernel
theorem a22 : Q 176 [0x107658198,0x1c083015129b03a0,0x385c0e80e362356d,0xb6c94910288e0907,0x82ebd7306a709808,0xffa42223ca9c75c1,0xe7d7344820e04517,0x5cf78cd3de1dfd53,0xc482083811efd63d,0xe3a5d7875f54f120,0x8381141ccefbc66c,0x7e1cfd53c40fb61,0x410411ff045b99ae,0xb14f628e38b53149] := by decide +kernel
theorem a23 : Q 184 [0xca489451407b734,0xb10b058a43648a28,0xcd2c5054a400001,0x51d281f446ea85d3,0x3a4ff047a58044e,0x10b8007dd27fa60,0x7445ea85d30381fd,0x2c89f01ef163f192,0x6ba40dc87c099cce,0x9269a696028d29c9,0x8dc6e6605e085c5c,0x500bdb0b33c59aa,0xae69269acda4d027] := by decide +kernel
theorem a24 : Q 192 [0x101c48f10024a,0x98c028a02935b49b,0x3b0b85070ee0a93,0x5110fed539a55b48,0x2d02d740c0805800,0x4091f80e8080b46,0xb10382083015010,0x45041047fc10762f,0x12b9aebd4e067c4c,0x9a580c0659810612,0x783010761d8208ee,0xc648f4b59bac7748,0xec94082851450410,0x762f2ab9b4ea702f,0xe25020ac2820820e,0x6dfcaae6c07e607c,0xaf88ff292251450,0x1edcd2c42c1528a4] := by decide +kernel
theorem a25 : Q 200 [0x5149bc5145160fec,0xbcd24d787355fcd5,0x7f34914105c6e369,0xc8da64b4c99c5145,0x14571b8cd719a6b3,0x4d669269ac000281,0x38d38c3ac1ac1ad1,0x31c6e329c8da64d3,0xb03b022e07604d07,0x1bb6c96db61495c4,0x90091080d4e69601,0x60a02122849e2223,0xc25f9538eb06e689] := by decide +kernel
theorem a26 : Q 208 [0x238dc72b95b,0x4c98dcc28a2c985d,0x9c6e335c669acd35,0x9a49a6b10109c61d,0xfc3f38b870fcf043,0xc0028a9c69c60d60,0xd60d66920004de4c,0xe9c69c61d60d60d6,0x492001454e34e30e,0xfe1a9c3539a4ee00,0x2815271a7187583,0x58359a488010138c,0x3ac3eb8b970faf09] := by decide +kernel
theorem a27 : Q 216 [0x846494c49,0xc664d22db45a00c0,0x80580004093f80e8,0x180082c4ee004050,0x1271a71835835835,0x9a480050280938d3,0x8c3bf86a70d4e693,0xfa26f51ae4bc3abf,0xabfabf929283f83f,0x25e1d5fd5fc9d099,0xe38dc66b359ac935,0xc8e39d94ca66b269] := by decide +kernel
theorem a28 : Q 224 [0xa5ae28a28b0,0x16798cd24d359a50,0xe69269ec02af1000,0x130004c0058e0009,0xc070001009a0c068,0x341479b8afcd0695,0xb9a0834abc5371a6,0x94f9a68297069a0d,0x34a1f258d37153c9,0x220e030180c90d34,0xa7e0000052e00181,0x4c01826b3000c,0x4c26b20f634020,0xe182628801c0809c,0x9020e28f287c0e0,0x70381c0e0414184c,0xd34d371b80603db6] := by decide +kernel
theorem a29 : Q 232 [0x20142df,0x80323c857e0bbc16,0xb97f93495b920000,0x307c28aa761861d,0x60abc50cd24005fe,0x22e735234b3cd2f,0x7c6953a0529a131f,0x5e1ee32298e1228a,0x2977ec28a297398c,0xd24d57f34f6694f9,0xa4800014015231a2,0x52ff8297049a4c16,0x16f92d328f19927b] := by decide +kernel
theorem a30 : Q 240 [0x228e,0x20025145442df881,0x118881a66f24237c,0x8b5d193926b14724,0x9a5232f11925313f,0x26981d0219388e07,0x643178a72945392c,0xf88931f92117a4a3,0x265626e33263685c,0x28ab15a0c2e31711,0x9a49a6b344bcd24d,0xa4029868c3c3ac29,0xf853f848060e044c,0x35430eb058e27689] := by decide +kernel
theorem a31 : Q 248 [0x168035a0000d5f0,0x2061de5b19dd0d61,0xc16eb0594d664a10,0xd1d0064e5fe00085,0x33f0118f97ba1000,0x892151a62e6e17,0x1a0bbc1a392aff48,0xaf924800d3c464ab,0xfd22ae4a08841108,0x220234711a492082,0x6904134104cb9d02,0x4cfc000200501242,0x344a5ff029e09349] := by decide +kernel
theorem a32 : Q 256 [0x6db0045db0a,0x93e6b8c5f18ac8a4,0xe241041c0c041c63,0xc49a6bc7bcce276c,0xb0228a93e6b8c5f1,0x8ac8a48a480111c4,0x9b86d824128c601a,0xbc4c346bea861d62,0x76890119bb23a08d,0x3cd49197a4859c00,0x400a00307d9413,0xaa187585cf143349] := by decide +kernel
theorem a33 : Q 264 [0x90c3088e1,0x90c9e89db0045170,0xa92e6b8c5f18ac8a,0x4e276c01170a93e6,0xb8c5f18ac8a4e276,0xd9026cf8552725c6,0x2f8c564527120820,0x8201041141ce8f9d,0x1cd2736f1209228a,0x6ce28a28b30e6334,0x934f66bd79a49a4e,0xdb0045c2a4f9ae31,0x7c62b22938980802,0x260f6090db048263] := by decide +kernel
theorem a34 : Q 272 [0x46830148180e81c,0x4020a0083db0400,0x125868a4f1c72c70,0xe6290d1292492584,0x5278e38aaf191494,0x4a42de000c82430c,0x223864f449b3a0a4,0xe4d2f5e4924a4a61,0xc464d2f5e49200a6,0xf0c3088e21bc1309] := by decide +kernel
theorem a35 : Q 280 [0x20,0xec0c041c77f992b7,0x35e1d7cce276c282,0x827ae08029cf9a5,0x5e2b228e38ac8a4e,0x79e303c71853bfc,0x2e1703a060e371db,0xed8ebd2db1d3ec54,0xe0e7c0001bf81876,0xb00ddc001039700,0x40e3c2288a29c38,0xa28208208b050410,0x65c6ff9934d786ff,0x3389050800298e0b,0x4c11b7143bc16613,0x2482c90004ddc16d,0x826de694b82db049,0x41d8dbf0381c0e0,0x70303c08283818a2,0x8a2e1700c07b40f6] := by decide +kernel
theorem a36 : Q 288 [0x40000087,0x4717306306ee3f60,0x9208208a08208a08,0x3ae79d1cd5ffc6df,0x81bc1240000c0000,0x28a03a28a2c,0x4f5c05198cc2c78,0x3cf83dd1201b0030,0x3018902082088b8,0x30b86001829f780,0xc17b628a28b0242,0x8a2f6c514afc1070,0x32018f3f3269f3e1,0xdfcce241070300c7,0x8f9934d78f7f3389] := by decide +kernel
theorem a37 : Q 296 [0x8381d8180e,0x31e4972f729ea71d,0x3e2400003ffc2814,0x4ec24f8b9839f043,0x149001c06147e1c6,0x2e60e5c367e27700,0x1c00c125c38c33b8,0x38f0dbf881c5c0e0,0x7618549731b8c5b9,0x8a70e2843e09fc0c,0x6303f702ec29cf0b,0x81d03071b89df6c4,0xfb6d827c0000185,0x238718c5837f043c,0x4edb0228bb61691c,0xd718b43e2b229389] := by decide +kernel
theorem a38 : Q 304 [0x41041db4041c73c,0x4926bd53cce2648b,0x27fe0a038a60e08,0xff827afb6c05146d,0xb0a93e6b0c53d8ac,0x8a48a480080011b0,0x4970e3173079e025,0xf120020083049f0e,0x3173078e023f122e,0x403b6d855272ff7,0x18b6314efc539e24,0x104107033367e497,0x35a9f5cf1dbe07f0,0x4180e060399df24b,0x9b08fac1f1d7e077] := by decide +kernel
theorem a39 : Q 312 [0x810414b0328a0820,0x83b17955cd5ffd4e,0xb7049154040a0a1,0xf82530693447c124,0x1007000030000000,0x428028b018,0x34de09878241e2,0x87f82cc241c80e92,0x84ca1ca9c64521a2,0x50294a5f8fcf2e70,0xfbc56cf814e00005,0x15271a7183d83e70,0x49a4820823022eb9,0xef19a6bc7bfaa789] := by decide +kernel
theorem a40 : Q 320 [0x4180898104107,0x36fe4973611f303e,0x177c17e100001851,0xf87186cf0d1e1b3f,0x13f8400000c2cdc3,0x8c36f872f0dbf88f,0xd639ec0463040f03,0x61427960504c1171,0xb89ff6d88ff6db6c,0x3bc10228a80c00ab,0xae6b8c5557159149,0xc4e081080c00a93e,0x6b8c5557159149c4,0x8000001600042eb8,0xc581184771fb0490,0x4108200ba802065d,0x7caae6939b789049] := by decide +kernel
theorem a41 : Q 328 [0x28c38c62c1cc2f,0x3e240040000093e1,0xc6316105c2f3e242,0x20000040f56a2022,0x10220009d4403f,0x7485140002028092,0x71a718a40cf824d2,0x50208216141041d8,0xbcaae69af0cbe0df,0xc48000040c060bae,0x1c6316063c06be24,0x800c127c38c6,0x2c0c380cfc480410,0x4116604107367e49,0x735a9f4cf0bfe0c7] := by decide +kernel
theorem a42 : Q 336 [0x80a1,0x3a4a1319943953c4,0x344ec01c280801b2,0x3e00549f3686292,0xb8ac8a4e2525a20f,0xc42f884e29abc24f,0x4104106000080a1,0x38bb020820ca0e21,0x9b43c48f99168168,0x302002c04004100,0xf638309ac382e960,0xb649241041c0c073,0xcfe24d61e4f7cce2,0x40c00000001ffec1,0x27c4138c5839821e,0x24000041fc081680,0x802c04016b10f061,0x39d84ec613398ec9] := by decide +kernel
theorem a43 : R 344 1 (p [0x20285e028c,0xc661afc25fc20e89]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (s a34)) (A (s a35) (A (s a36) (s a37)))) (A (A (s a38) (A (s a39) (s a40))) (A (s a41) (A (s a42) (s a43)))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 345 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x492c0a,0x49405271258c5145,0x1633628327d2506d,0x341d2d678341b3b0,0x70a050582282000,0x90b83149d5e4e2d2,0xc524564525248550,0x2410c84c1c2634e5,0x2e32292866000000,0x2d150010c1001d12,0x9a6a969958314900,0x124934b64963f93b,0x602a20e428141608,0xa08000d6ec2b1fc5,0x249358b4b1591491,0x494aa552a954034a,0xc952b1595249201c,0x9154aa4945122949,0x645058a258a58a01,0xa42e98ab57296280,0x69441e98ab542806,0x9453141b58ac67ab,0x189316628173141b] := by decide +kernel
theorem a1 : Q 8 [0xb147069158a2,0xe4f48a45622e0f31,0xfd72924a20f2b715,0xb3a4034a298a0de2,0x374a298a05e202f,0x89316628162809c5,0x2562962921725ca5,0x14c5251451262c48,0x3c1fa6b41d2d06c9,0x24f248000005a900,0x8800200008009542,0x8aaab3d535ab4b55,0x9e70649201041040,0x1168381d202082,0x93d83c4e275793ea,0x5e67121d01d00030,0x3a004c00b9800200,0x5c85c8203c180c90,0x1807e12406db2495,0x5555501e201f9507,0x2aaaaa0356561baa,0xabcf4603e6561bfb,0x2abe8ae5e6555800,0x4d2011000400,0x1002005d2355567,0xab235696a803e1c1,0x924a01a403581880,0x6b1494498293892e,0x4d5145100d278349,0x93e9ad274b249c59] := by decide +kernel
theorem a2 : Q 16 [0x24954524963,0x224514954928a2a9,0x14928922aa525915,0x48c362a918aa7764,0x32080a2a09202a26,0xab3c9699b4b35937,0x66926815d229249,0x228ac67a2a05a296,0x2924523145523c81,0x3d248a4628aa4790,0x23a45731066c5504,0xe60cd63fa4513736,0x68ac5a00c0805800,0x588203a004d0202,0x807b1c1e24c2f27,0xc6978b24922d0060,0x402c0002c4101d01,0x16403d8b93f126,0x135e34bc59249d81,0x428a0a17100a086c,0x80b8314924d62d2c,0x564524501f822d00,0x8b4022d041041056,0xd01c4e63fe24935e,0xa5e6712016002c00,0x2e002602005a05ab,0x1c3b010588bce0e1,0x60ff24f34be59249] := by decide +kernel
theorem a3 : Q 24 [0x14d06fc58820,0xa01c80cc08301d53,0x451d838134d34dc,0x6e06b820833c1808,0x3b0b0104104480c0,0x70301cd570451d83,0x81c0c786826ec6e0,0x5f833032ec0b7041,0xc0cbb2ac1d702818,0x820a510381c0af4,0xea9c15260ad66ab,0xc1069734a083ee,0x41f629249240414,0xe09f05d80970559c,0xc9ac05d8882ac464,0x602ec44156220ea,0xbb21f6a60aaabd1,0xc8750deb4bd61d57,0x1e08208385047e55,0x82087c7b05078104,0x1c0e5583ee5583ee,0x7d34dcab7db0df0,0x268acd159a2b3457,0x81cabcabcabcabd8,0x5140fe2a4f01dc51,0xde818b85c2e15f7a,0x515f7a5170b95668,0xacd159a2b345629a,0xfb17655aaea628ec,0x5498a3b147628afb,0x492480de80680cf0,0x817cd1624924034a,0xc1620da50a01a561,0xd19a2b3629e9aab8,0x8d558ae4a8070d00,0x752000012a80,0x4404004165559eab,0x2aaf5d5a5e383249] := by decide +kernel
theorem a4 : Q 32 [0x927b,0x3b7202284fc180e6,0xe733d9ec80c0603e,0xc867b3d05573d055,0x73d34d065941f642,0x69a0fb2107d07d04,0x114d083a92029450,0x104109be1457dac0,0x38084be69603ee80,0xfaa03539a588d86c,0x52020e05601a0559,0xa540ab8104135491,0x28a280d4e6962a5c,0x5c7c52020e15601c,0x6a734b0141e0410,0x7292029451406a73,0x4b0142c162905045,0x608228a68af0bdb1,0x4da70ab317049c13,0x45356141df0d41ed,0x7251029c5150a2d4,0xe0a93150a06f145a,0x5c1691455c78a2c5,0x26a11fc2e1422fa9,0x62d3971e2843f0a1,0x7345c2e381ee0ff,0x738a9306fd39e6e,0x2e175161d61d7dd0,0x8ba827c5c45a9823,0xea62a4c0ff48ab8f,0x14515262c22a4c5f,0x4104104d141d2e07,0xa0ff0700c180fa0,0xc064060208707530,0x5145141041062b15,0x8aca98b0eed83eca,0xcb159240703dc1d,0xe0e707d9e8324060,0x32106025c1141f40,0xef4c060a2830107d] := by decide +kernel
theorem a5 : Q 40 [0x6c05441,0xd850282282000364,0x850af8a492d31696,0x2b228cc525215650,0x2410c86502af0985,0x394c645250cc0000,0x5ab0030c9053d1,0x28a6a94ca198a480,0x92495c7b2490c9d,0xb0151076140a0b07,0x200035bb24290c5,0x249618ab8f159149,0x149041041c0ac034,0xab34a81541d9490,0x10528a280f6e6962,0x160b14828b85c2e1,0x71a2e5850a3c3507,0x85dae4a217514542,0xc285c60bea171428,0xa13f82a4c5145166,0x22a0d8b311642944,0xac4aa88592455246,0x4c2851e48a451480,0xc80fb203ec514921] := by decide +kernel
theorem a6 : Q 48 [0x89217480e0,0xbfc0648a29b44812,0x41241618348a4304,0x9059492c0c5ca494,0x5263b0bbc5ca5cc,0x5145173372493e93,0xe94fda5f673f5949,0x24a60b7c49729451,0x2514428a28a4c4fd,0x69fa7bf591598fd2,0x7600e140a0b07020,0x114c288c5275358,0xab8f149159149000,0xa00016740000016e,0x5910d128d680de99,0x48a48000000b560,0x1671701922,0x512a8680ce994431,0x490000000b38b800,0x98002c0002800262,0xacc55c8a4ab3e169,0xc205f85984862b24,0x24991d2d9198cc9] := by decide +kernel
theorem a7 : Q 56 [0xd0eb83839e,0xe07071c1c1bf170,0x381c1af04d0433f8,0xd341db6c030186dc,0x8649249ac27f5365,0x92491850d7a1228a,0x488582c0d3824834,0x306a60b2690c1241,0x25249280867e24b2,0x9ca4a28135b4555d,0x8927d0cbfa4fadb7,0xdfefd251b144a29c,0xc52171440920c8c1,0xa982cea33049049d,0xb0381c2a07063e0a,0x93041c8d4945b60c,0x38a43149d4d6281f,0xc5662485d2480e0c,0x7c5399228a6d0124,0x1241a18207714860,0x920b292494c18789,0x2e528a24a2885162,0xaa8a2924fad3f6a7,0xeb22b21fa4a01a40,0x35818806b1494052,0x617f0bbc49739451,0x4403c16f01a4ce69,0x327d29a4e9249c59] := by decide +kernel
theorem a8 : Q 64 [0x3600e070,0xa01c08a0818d0368,0xa601e14862b3a9ac,0x5a98ac8ac8aced81,0xc08b81c1ffc287dc,0x1071a683b6db00c5,0x218a4ea6b1411e2b,0x292490b9440e0ffa,0x48253984c2650e02,0x1e32290e1230a1f7,0xa451442c1607bd2,0x49058609ec164d3,0x1824824a5850dfa4,0x92e5241e79b40e04,0x134a13287099538c,0x9a4384a49451242a,0x4a130984ca9c6466,0x4384a490b9455205,0x24a73198cc69ca9c,0x64521c67259acb94,0x2ec2c2f0b8514134,0x1db68b6143be2924,0xb4c5a98ac8a33149] := by decide +kernel
theorem a9 : Q 72 [0x41041000045a,0x82b020c141041c4,0x3c4e27535e79be67,0x120820c060268808,0x89d6e60201000213,0x4390010433e81e41,0xdfbc4e10fea4e6d8,0x4014940444e92,0x14e61309821784c,0x6defdc241041070a,0x21fc030442fa5050,0x781041c0e0182aaa,0xf47a58586e0aa0fa,0xabc6e0183eaac32f,0xa57db0dc1f7026c2,0x68acdf4d15e374b9,0x57a5cab3424a0080,0x84521701107a06a,0x34124191820af044,0xfa8cc2342010012,0x85c02a5213247297,0x1984ea33848000c9,0x20524a73198cc69c,0xa9c64521c6524824,0x54ca2a8205009466,0x331a72a719148719] := by decide +kernel
theorem a10 : Q 80 [0x304f6d8,0x600e409a083b6db6,0x1dec2895c5249698,0xa0ef159146629208,0x59c13449e0e12383,0x81c3b04d098b81c0,0xe1de2682227c69a0,0xa4f6c3bd87618f0b,0xbe11f90c92493585,0x1c1cecb249228a2e,0x1764a2152890a286,0xbe0a9317611b9a43,0xd4d66837cd64d270,0x4940100100a069d0,0x2aa170a2824826b0,0x41ae0b2690c00021,0x920708dd24129cc2,0x613287019f191487,0x958a58a485c9729,0x4531494514143ef1,0x61178ed0623f4a68,0x3a506c924f248000,0x5a900880020000,0x800907bc5ca92a94,0xd5a5567911924800,0x4303845e9209284,0xc2630e5319148709] := by decide +kernel
theorem a11 : Q 88 [0x45a01168,0x838104107680e0,0x13e13fe24935ea5e,0x6713b0a08a0e1da1,0x7100a086c1c74010,0x4513b8a492531691,0x591491453e08b402,0x2d008b4107020820,0x838180e2710f124b,0xf2e3f3389145170,0xb8d010d86c29742e,0x380400a286fd0b88,0xa690f5a19a49a107,0x359140a3c0a050e0,0xa29a43c289fc534,0x4ef85219ab0a23f8,0x6a0f615f792885d4,0x5137a510a28a2674,0x28a1b782a4c51451,0x452451407e28a25f,0x14524000002d4ea0,0x11000400010012a8,0x5ca92ab4d5a5aacf,0x383f49db607026e1,0x71071a683b6db60f,0xfec17fc290c52753,0x58a0ff1590082082,0x105617038107,0xec190104149e21e,0x2713ad0f03df3389] := by decide +kernel
theorem a12 : Q 96 [0x2124140f3a0555,0x40040658124164,0x15eb821371486103,0x852e80000483ce32,0x490414c46d0984ca,0x1c097c64521c2410,0x2a92400a5103128a,0x2a039b9a580c46c,0x34180c5414e83150,0x62bb219040516168,0xa2a02a3b1a49253,0x369359346669268a,0xfc002a14d12bcd7d,0x14502809440c3456,0xe0251030d1578351,0xa6877e1a83341351,0xa4334d0afc342ae6,0x9a4380d345669a05,0x734dcd9a68af6070,0x22807093d0b88209,0xa0d408080d83aeb0,0xf0a28f149d49142,0x3e2b3b0381140384,0x8e85c41040406586,0xc1cf5807851438a4,0xea6b1454e2b3b614,0x1140c16714104000,0xd6ec082290c5249,0x358a117159149149] := by decide +kernel
theorem a13 : Q 104 [0x58,0x24104108b9f8c879,0x7382e7443349463d,0xb0381c0e170381c0,0x8a08c3f0b85db659,0x92633198e46b3b9a,0xcc5beb3218000002,0x461e00098c00002,0x686db18ddff0dce1,0x31c22cf0dfedf64a,0x492850c1d282ace1,0x8d04d28542a14a29,0xa0da85429452141,0xb345668acd3506e1,0x5b79a2b34562ff17,0xbc2d9f845de2e759,0x8b7c5afcc308b3e1,0x84570fb0c30fb0fb,0x8ac570bcde62b15,0xa0046b9f91e2ce6c,0x7f248600000a0505,0x5b1020ec05218a43,0x11cec5c58a73158f,0xe292000000b0ec00,0x9800200008001314,0x514571bae7e191c3,0x8b8458e1b63f8ac9] := by decide +kernel
theorem a14 : Q 112 [0x10000028002004,0x268118780c90188,0xc0763e44603587fe,0xf060002a00800043,0x374ba753b5634730,0x4315900001100058,0x4008e6974ea76a,0xc6865e0862b2924a,0x1432f4a0ab38aa09,0xa50a85429451548a,0x85429451548a4615,0xcf4d15a0dc269a9,0x144d159a83006000,0x13000c9c0031f5b,0x40d339d4ed18d5cd,0xbfc10cd24000040,0x14231a31a31ab9a,0x17b8218cc9000170,0x8010c5d2e9d48d,0x5cd0c1c10c564000,0x170010200443443,0x52358b42ef043149] := by decide +kernel
theorem a15 : Q 120 [0x4924868e806b,0x93458928524034ac,0xd624900d2a6a8a7b,0xecf4d55c51068066,0x9a2b00000049d000,0x64e90088080086,0x4abc1d539ab3b56c,0x643c1e2480000400,0x327150000000c,0x7f6514744353b58b,0x4730431490000004,0x130650000067f810,0x2d0100105b965f90,0xf07ccef9b1f27359,0x9202492523bf190f,0x3170e68866928860,0xc000000001524b9,0xf4c8758b47304304,0x3349040000041074,0x141041c43c4e219b,0x3bd8bc73c4300003,0x20028000980bf6bf,0x6b16846961e3f789] := by decide +kernel
theorem a16 : Q 128 [0x500009e000,0x64234ba745354a,0x1a3a245198593834,0x1a806c53574e0d07,0x5245013152066a2a,0x40c34d34d34d34d3,0x4d34d159a8c669a6,0x9a69a35734115841,0x4125d3a40341106,0xa49049048d42480a,0x9085029e13a69a91,0x49249145630551a0,0x5a29629245231455,0x23c8d9d248a4628a,0xa4791afa45730d1a,0xbc5504e1ccd11a45,0x1345668afe451551,0x50640655150648a4,0x5128928816138299,0x4a489355ebf15893,0x57471514579b3e0a,0x4e50607158839203,0x869e0a4e00d26c2f,0x6492830149c8418,0xc052731060acc1a,0x38b3105260a4e490,0x59ee15b3e29ad57d,0x39362c28d3c50413,0x59d92d41890a0c14,0x5150a28a2bec5052,0xa924aa5529398925,0x5292c5624aa555d1,0xa40c8900d309e2aa,0xc9522abcf591220a] := by decide +kernel
theorem a17 : Q 136 [0x68e3cd14d158a387,0x345359156668ba8a,0xfbd46fe2c26ea68a,0xf5f7514d84d84d34,0xd559be9a69a2b345,0x668acd159a2b3456,0x6f213345668ac000,0x1420924929a0413,0x58087387392b9638,0x73148689492485d1,0x2d2e5286c490aa2,0x14559c4131504ce6,0xc0ff657ed8fd398a,0xc87092008c472399,0xb09c463325044924,0xae3d911924edb640,0xe172070ddc1410cb,0x61b78a4314925862,0xae3c564524524000,0x200e150386ee81db,0xa48a492c31571e2,0xb2290c5252492986,0xdf125ca514494510,0xa2c5c8a29313f587,0xeae3fd6456e37f49] := by decide +kernel
theorem a18 : Q 144 [0xb40b4018,0x100b00008111780e,0x8080082c16fc4478,0x93094f1a71649270,0x4a00004128b0a092,0xb4c1a4164d21824,0x824800000240b011,0x48001203b691a,0x9589bab2b56c6a8e,0x7c6783849000a000,0x3b605113bdd48,0xd62d309d0cc0cf52,0x408872eb2791dcc7,0x1e33c16630098176,0x1567b21760740c1c,0x6edb6c298c55d38c,0xe462dcc51c38a331,0x49034914516c16f9,0x124169827b05934,0xc609309000a12000,0x4c01db0104ce7523,0x573437f063033d49] := by decide +kernel
theorem a19 : Q 152 [0x965498f3c7,0x8e3b1df8ee51dca9,0x3947728ee59746b6,0xf558ebd5728efd7d,0xa4d85e3b498ec762,0x571d2e3b734dd750,0x1b9acb03ba81aea2,0x4d751d79bacd4194,0xd8a820ea6ea6eba9,0xb127224e4a2e0602,0x9380388391272507,0xe9c180a4e00e7b2,0x506030149c84155c,0x49823b89316620a4,0xe420a4c149c80c94,0x192c174041964541,0x70a3a704106020c,0x66041cab07020c0,0x41f41041f4104052,0x2422512094512839,0x78a2044722a9224a,0x8a4564556e76c2e4,0xb0282608b8ddb6db,0x6c290c55d38ce562,0xccc51a78a3314942,0x9aba7001d4914502,0xa401912401912341,0xa09b0d34d86fa69b,0x9b34d40d37370d84,0x8a49b08bd02482d,0x3069059348609309] := by decide +kernel
theorem a20 : Q 160 [0x2d02d0111,0x8100b00008149905,0xc81e004c0c05a10c,0x4e78b3094f1a7125,0x9660005c0807105c,0x180c881886c0b20b,0x20b0c1a453982482,0xca496063a924a029,0x31d903e2a92e628a,0x288358269967d67d,0x29fb4bece7e9324a,0x23b24b3574b83203,0x2a8a88ec907ef148,0x640ec9ec0e880892,0x23cf408edc1901f,0x54c54524f63b3d84,0x71ff8301f600e3b,0xe94e20e40751f783,0x149c87d1f3cf67a,0xe8f7c155cf4155c7,0x4180c07d558f1e63,0xac841f6420fa0a4c,0x1928325923a5f404,0x19645403a8fdc7de,0x820c04103d7c040,0x7dc01070efe03010,0x7d041f410414aaa9,0x55746954034ac952,0xb254aa552a9250c2,0x3e79224954a28928,0xa286c40a75d75d74,0x7be1b1ebdae8ee57,0x5d0dbb6ba3b5b7c1,0xfc361bb5d1dba1b0,0xdb0be149b0bc763b] := by decide +kernel
theorem a21 : Q 168 [0x2480cd14,0x21fc8a2d24018273,0x5904d60d22b20b3,0x94924900c591249,0x24887f34494d198c,0xc29ca61cc5651292,0x4910fc5d125ca50d,0x892154505e620d0a,0x2acd956bfb2bf637,0xe9cc56cc24a44375,0x6bcae9217b09d927,0x642aa0e145428381,0x492cb0ac271591db,0x94c5a452138ac8a4,0x9a42f3453452139a,0x29b28ab3345d457d,0xea29ba9b2eaaea29,0xa69a69b29aa9a69b,0xaacd34562b34d36,0x184d345668acd976,0xd0117407107c18a2,0x405398acea6b1691,0x5914915949258180,0xa07107e28002c82c,0x82c306914e60b309] := by decide +kernel
theorem a22 : Q 176 [0x243f04,0xd2378388ce0e1d83,0x8137917038134122,0xbe3566683877b6d8,0x82e3b207917ce6cb,0x23ef358e9e965964,0x9492480724492a94,0x5125145058814eca,0xad794a72d28339b2,0xcaa4e52480a51251,0x4160a0829d0414ee,0x5afe61ea4d39e673,0x2092924900e48914,0x954a28928a282c40,0xa76556bca5396941,0x9cd9655252a92a81,0x912552e548457881,0x5145cc40a09cab0f,0x95b72d3e8f7db6db,0x192924810548091,0x5e48a732720b6c16,0xd834823d7cb0f05b,0x70950d5128921414,0x910602ad704a60d2,0x913f561382cc262,0xb2493d0410658a83,0x2496455506032ca0,0xc90180ca3b61bc54,0x180ea0cb68332ae0,0xf401832ca447065] := by decide +kernel
theorem a23 : Q 184 [0x36070a283877,0x1621f83145b4cad1,0x4e62b2407358b48a,0xc8ac8a4828068140,0x35902083b0301c4b,0x7cc27cc8ffca7a9c,0xce256296285d125c,0xc51240398764af25,0x3c56c510a8168339,0xfa5341b283a59679,0x2624dd24fc7624dd,0x24bc74539e613830,0x38ec41c901c45f06,0x401a4d85f24a0c06,0x29390a4c91e0c06,0x29398a4c90e2cc4,0x564523f829305269,0x24900e45624954a2,0x8928a21458814eca,0xad794a72d28339aa,0xd9549d240628a0a8,0x2082ae5afe61ea4,0xd39e641241650208,0x20a496585c083b03,0x504105278e799cc,0xeac3d4e6712b73b6,0x15640826822edb6d,0xb61d8a4771591fbc,0xac58d8a34f159149] := by decide +kernel
theorem a24 : Q 192 [0x434481c4e749,0x284c2630e5319144,0x709501c4af892496,0x52464516d24c416,0x41641618348a7305,0x984a49250194764a,0x78924b0315a900e2,0x8a28b241b2cb2832,0x9a0e9599cf9263ae,0xc924f41041915764,0x964060322aec80c0,0x6032c54121b83019,0x62ba00c19600c194,0x196492bb24498208,0x322aec92c80c0603,0x2c564060322b2826,0x8301962ba00c1960,0xc1941963b248ebb,0x12608a477064c5d9,0x1271d8e830180cb1,0x541937e3b1d06030,0x1962a8326b827335,0x84e0c0e3b1574d9c,0x9a2b3499e0a0c195,0xd606258a4a0246,0xf892561b13b14595,0xa9324fa4d9f498e9,0x3a596712500d6062,0x58a4a02467892562,0x8a68b2b52649749b,0x3e94d264bf659c49] := by decide +kernel
theorem a25 : Q 200 [0x16,0xd81d81581c0838d1,0x4d076db6c3bdb61d,0x8a73159d4d62d22b,0x20000016a4022000,0x8000200250b42aa4,0xaa53569559e44649,0x3304940100104a25,0x9de854282483230,0x6905934860920920,0x2205a90088002,0x800913dd0aa9,0x2a94d5a556791192,0x4a492d01064524e4,0x1641641618348a73,0x598cec81d811503,0xb020a468296db6d0,0x629cc5675358b48,0xac8ac8ac89a45145,0x20b2172427782483,0x2304f60b2698c126,0x13b6408b90389ce0,0xa080db05bc5118a4,0xea6b169159149149] := by decide +kernel
theorem a26 : Q 208 [0x9249145c5,0xd1249436209a5c8a,0x2ace282f3141567e,0xb47f5d7ec6fdb18a,0xc0bf092952b2761f,0xd33399d2c9c85541,0xc2e150a0e48a1eb6,0x885998b4d2eb1691,0x6662d2c5242f7ca1,0xe0000d352a5f3fa8,0xcf591eb4eb33d667,0xad2d6296280690ba,0x62ad5ca58a01a531,0x41e62ad50a01a514,0xc506d62b19eac60a,0x4ff98a05cc506d28,0x95895510b22a9232,0x614a0f245228a406,0x407d924514921927,0xb3b7202293fc180e,0x6e733d9ec80c0603,0xec867b3d05573d05,0x573d34d07d909a68,0x3ec841f41f664a20,0x808a216488824832,0x3069059344609309] := by decide +kernel
theorem a27 : Q 216 [0x6967c1c0e2cb83,0x8b1e0e2c38b81c09,0x5ff038dc6e34adfb,0x6d73b99efc67b759,0x57ca7e08fa993fc9,0x92417032038aff22,0x5015d7831305d609,0x4dc5c58208784c34,0x19240603db060327,0x395bf987f8a4fadc,0xf1ef54c125249285,0x772b7c491aa24a28,0x8d34d3575eadff49,0xf5a7e947ee773f6a,0x60820aac12b3e14a,0xbf81c7b050781055,0x60aaf0381cab07dc,0xfa68acd15e7d82a,0xb34d345668af0395,0x6ab61bed95795655,0x72a78aca8e53f7d9,0x4dca5f038c3c0ca4,0xeab7daadf6ab7daa,0xca3e2b158ac56fb5,0x5bed85ec2f7dbedf,0x6fb9249a28517896,0x8a00e406c60f8c17,0x58348a06f0637094,0x924900c591249248,0xa2f344165167f167,0xf1d729963140ce89] := by decide +kernel
theorem a28 : Q 224 [0x92d140629202,0xb3f05460bac1a45b,0x183538cc8a2b01d0,0x180c5014902baf05,0xade0bac12df8b630,0x6a719c81c0ec2a07,0x392c69b103b616c,0x62f8f5758a5b7169,0x16a62b20820aac12,0xdfe14b6f81d28283,0xc082ab055781c0e9,0x415703ee7d9a2bc0,0x37d82ab07d55e7d8,0x2ab34d350668af03,0x80603db4ba5930a5,0x878a485af0768182,0xa169c1539055be0b,0xac13d8255736e60d,0x4e132030180c9054,0xaebc159382c3f04,0xa9f73b9835384c82,0xe06480c5015d7831,0x305d60959c5b9835,0x38ce8b382ec2acf6,0x7b705c2e3412bbe,0xdb6c2dcc55d79edd,0x62951c5b98b53149] := by decide +kernel
theorem a29 : Q 232 [0x12492,0x1c9124945122949,0xdb8a0b15514aa395,0xd72d283b182fe96a,0x93949128a480f6e4,0x7b70582c516593e,0x75ea4dc5e303e05b,0x824a492403922492,0x8a245293b7141628,0xa551caeb96941d8c,0xbff4b5494924b992,0x24928a24520676e2,0x86c514ab479587f2,0xd3ed8c15f4b54950,0xd4944a4edc42c408,0x2adf0587e0d2097d,0xf5c5834b84805ef0,0x2200357be0005cf,0xaee8a1ea669,0x67e8954aa54cc14f,0x4b05e70026002ef9,0x75c04c0098011a5c,0x70100104695be676,0x386984986986904f,0xd2c04110105ef9a5,0xcf2e3a4025167f14,0x70994ca6678b8097] := by decide +kernel
theorem a30 : Q 240 [0xa01a4083006,0x810703812eb83a67,0xa67a9a5d7a9d4bc4,0xa01a4b02b149404c,0x1f1251441398b1f1,0xe649ae5d26c9ff,0x5d4e9364f843e978,0x98bd6292174c5251,0x4413480730ecc4e6,0x1f8ad82961e28907,0x63f5d683a5074841,0xe97c92924900e456,0x24928a2452910710,0xa2c514ab4795d72d,0x283b1aae96a92810,0x4105240c585c083b,0x229a0820ec5e59f,0xea7575ea703df12b,0x73b0b96409a08a5c,0xfdb6db6c2a8c559f,0xc6dd62c6c5998a0e,0xf14904a2e09a6170,0x7038760e307826f2,0x2e07038dc6acf1a5,0xc7c3bc57fdb61dcc,0xf16bef5f7d2eba69,0x7f839ca0e4a4924,0x39224928a245293,0xb7141628a551caeb,0x96941d8c18f4b549] := by decide +kernel
theorem a31 : Q 248 [0x1045a08316700,0x814d5978041d16f8,0x1d04106030107038,0x1072ae039b060301,0x86815c041041041c,0xd820fa9255149258,0xc8914525524a28aa,0x4524a248aa9499b8,0xaa461b1548c553a9,0x2492b244925216be,0x24a28919a28a55a3,0xcb4caeb49d8c26f4,0xb549501c62789252,0x16bd68a25142d3ed,0x202adf04c9e0bac1,0xa45c58212f84a492,0x501947661f89248c,0x8f818928a205cd14,0x4835a398fe968375,0xa0e959d8f9252492,0x1c9124945122949,0xdb89582c4ac06575,0xbcaea79593e835cb,0x849e96a8d7d2c0c0,0x1a58a4a02617892e,0x61b104e62cfc5124,0xec693a7da5274847,0xe97893b03b0a0e1d,0xc58a2f1177f62cbc,0x580710b6317c74ba,0xc5a4508b8a637149] := by decide +kernel
theorem a32 : Q 256 [0xb607605607,0x26822e376d877b6,0xdb6c3b14862acbf5,0x69b8a3a71428e082,0x29ab2f0019002080,0x644083811ad06695,0x2a8041920321a08,0x21d4202ac0550000,0xb5201100040001,0x1285a15551aa53,0x569559e446492000,0x16a40220008001,0xd0800942d0aaa8d5,0x29ab4aacf223249c,0x1250041041290b4a,0x42d0a8504905860d,0x20b2690c12412400,0x2d48044001000,0x4004a16855546a9,0x4d5a5567911924ec,0xec08b81d81341c6,0xedb6db0a631565fa,0xb4dc532b8a13f041,0x5560b67f0a657c0,0xe07355c14182ab05,0x5781c0e072ac1f73,0xec155e7d82abcfb0,0x55669a69b9560fb8,0x603cabcabcabcab] := by decide +kernel
theorem a33 : Q 264 [0xa0c82,0x1046874238d3ad3,0x4d4ed50c12530e44,0x18101021a699fe00,0x412415db82eb05a6,0x6c8c169c2410719d,0xccdf81c0e04d3703,0x8134dc0e376d9c6b,0xb77db4e47237db4d,0x564aada600000066,0x780020008a89c69c,0x61d60d60d60d7090,0x220440000033,0x3809400271a71875,0x8298958a1a240000,0x3338110000110600,0x9801348009c0938,0xd79e1b7586e561b9,0x586da70920044000,0xd00cbe008138d,0x38c3ac14c48c34c9,0x26341ccbf0d34180,0xc04171be9f529eb2,0x3d647ac8f519eb23] := by decide +kernel
theorem a34 : Q 272 [0x406341c106580c,0x34d7e6b704104104,0x1ce3ce3cc395cef5,0xc1241a400220002,0x24e34e30eb0c313,0xb0d38c8002200002,0x80000a4e34e30eb0,0xd313b0d38c800000,0x1a0006a402354,0xed30c3ac1ac1ac1a,0xf564000180000a4e,0x34e30eb0d31230d3,0x8c80130000130013,0x578001a019dc000d,0x9c69c61d61a6246,0x1a64920d4e00069f,0x69a5c0000068f46,0x99fc000d337846a3,0x5c6e361b8da6eeb3,0x59acd66b24900000,0x1800347800149c69,0xc61d61a624628709] := by decide +kernel
theorem a35 : Q 280 [0x4,0x400002341a0253b5,0x434c30eb0c3143d4,0x900260000040035f,0x800006849c69c61d,0x62562561a64920cc,0xe01bbc000160d373,0x800034de4000b069,0xadc0058347a35626,0xb8dc74371b4ddd66,0xb359acd649200002,0x2024a80110049400,0x1a1d202221255f0,0xeebadd29bb3b737b,0x9bd5240000180000,0x8927187586189d8a,0x18a1824ae52e5246,0xdf36bce52e525172,0x945106a1a67f8a27,0x6bbdbfd27d70ffac,0x1760bb05e126435a,0xf01964065921afe,0x490cee0997c180c0,0x5c60b8c129832b69,0xb4e132990d9e6c70,0x5070141c90134d6e,0xc418310609a66f0,0x6030180c71ced565,0x35594cd66bf49f69] := by decide +kernel
theorem a36 : Q 288 [0x81a1,0x37fa0232691db8c,0xc94ae737fa58234d,0x8a42547ac8f51d7e,0xa33d467a8cf5a400,0x440495000024a0,0xd5e9010228155,0xc6eb85dd713bb207,0x73fb9fd51b380044,0x4000006ef4b90008,0x83001a9d249571aa,0x5374a6e94cd66b84,0x90000002c0066736,0xf806cf00d3e00452,0x4e34e30eb06b06b0,0x6b24901100088800,0x6d736384e353b4,0x530eb05306b24908,0x800000000dce9720,0x11060034ba48d55,0xc6ab89dd70bbae27,0x69fb4fe137b80000,0x8808a40000494000,0x4d20204955e7bae,0xb74a6ecec36d3549] := by decide +kernel
theorem a37 : Q 296 [0x1a0d3,0xbb9a0834ede29b8d,0x34eae69a0e9e0d06,0x9a69cff6371a7673,0x1ea4ea7bd4e4fa92,0x269148a282c3afc8,0x920b0c13d82c9a6,0x304984a4972928a2,0x48d34eaea132271a,0x70f70e3e698e1200,0x1d3c0060000098,0x427030018002103,0xc92fcf8592e1b38b,0x86cc61b27d24d120,0x20109e1015fb8422,0x1976f987f8e1fac8,0xf48f48c12649013a,0x39cfc180c90180c9,0xc84cd341869a09a0,0x824c4d56d3559c1c,0x66635593e9ec139b,0x82d3041c72f393e0,0x7039904e3e0aac15,0x586ce2f8e1e086f0,0x6c155e7d821bc0e0,0x703956fb38383eeb,0xaebae55822bc0301,0xe55e55e55e55a123,0x71b0fe572391c8c9] := by decide +kernel
theorem a38 : Q 304 [0x12492,0xe648924a292a4818,0xbf78a1b1452af3e5,0x61fcb2bf6572391a,0xa4886a401122fde2,0x803015db82c3f04,0xa60c8f591832384a,0x4aa48d573a8aa491,0xe7d2402474786ff8,0xa1efe130a7079f06,0x6492a95ca48f6e7a,0xf9ca5ca4a1a7978b,0x94a24ea30d39fc51,0x1e9c47e93e94fd1e,0x3924c34c4aa512b9,0xe234f3e797912124,0x49049058608efc6,0x623049948076f080,0x13001e3c0013001,0xe1d4042618618758,0x39b89d8a1c260101,0x2442c8082d305c6,0xb0fc169c8cc6093,0x9821b10341a0e8e,0x6e3bf927b3978cc9] := by decide +kernel
theorem a39 : Q 312 [0x81d41d81d02,0x1fdc4703a822a2b0,0xfcf143e7a90c8955,0x14915521809e9d45,0x213b3c514449fbe4,0xc6485200d029e7cd,0xd9464c6c7ee33251,0xa0d14d04d5c8a69a,0x82669a0f8e0d029a,0xb314d34f2f85371b,0x851d9a7e711ea4eb,0x4ea3efd490880000,0x2d4804400884000e,0x840048ebe28aa92a,0x94d5a5567911924e,0x94402092510a092,0xb0c1a4164d21824,0x8248098013002600,0x3ef9f5c02c160260,0x4026004c0400411,0xa7573e788e126160,0xbc34c23e72490880,0x8880880003e3c5,0xc8004450601d3e24,0x826a88d525564bba,0x3df2498490000220,0x1f1c000101244a2,0x5325c0f5c08c1309] := by decide +kernel
theorem a40 : Q 320 [0x22082408270d1203,0x9c795bf96bfaae7f,0x1389049000011012,0xf1e90004940,0x1024a94d529baeb7,0x676bd75ebaa48002,0x1c0000078f01200,0x1001e1c09130d50c,0x3ac30c4ec50e1200,0x1682cffe90002,0x7c08800224d0094,0x1c94e86c1f09bac2,0x65309cef92507601,0x14710450912aa08e,0x84ea922aa2a0404f,0x7ea28a8877f8a204,0x4703a822845aa05e,0x4564540a8fbe023d,0xb9ddd207f7269203,0x924a09007d707af4,0x788c9a47fe48440,0x444008808800b4,0x39ffd02f9000883,0x401dbd28959dba53,0x75d6e94e86c1f849] := by decide +kernel
theorem a41 : Q 328 [0x1408275011,0x412edd2b7d2d7d3,0x39d12092a2620903,0xb0492000920b6dc1,0x5d782b5f3573e093,0x98209004e44015d,0xb82adf049056bfaa,0xe7c1261304104764,0x5004e41002bb7055,0xbe0ad7c12755cf82,0x4c24000080001d01,0x104e0248456ad1,0xed7efdaad72559ee,0x92a88c0413800008,0x801121144d7,0x6f0ab7e15afc2492,0x4f26382410412080,0xb8c15d782b5f049d,0x573e0930901d0000,0x14000014003a1d50,0x5cc40dabb7b55bf,0x6ad7c36b9fb49249] := by decide +kernel
theorem a42 : Q 336 [0x6d90228c0e,0x1178210080cb641b,0x8a43149d4d62d22b,0x2293894924a641bc,0x497294512514428b,0x395c8a2930eff5a7,0xe9efd645663f4900,0xb00160000b445c00,0x4c05c8400410410a,0x82fe577f094f9a79,0x6792492561505f24,0x5228a2142cd0a0c4,0xc171827b05934c60,0x9209202200002400,0x24000bf74804ea,0x49d5e7bab47755ae,0xec4dc9567aa48000,0x5fb80120105db,0x856f856b8243bdc1,0x3090000e80600000,0xea802802413c40da,0xadfb5f9f6b6c26ef,0xfb49249004003a00,0x5fb80102176e15be,0x16be19ce22609049] := by decide +kernel
theorem a43 : Q 344 [0x4c003845,0xe000322412186290,0xc82710c0000013a0,0x3000800011400423,0xa533aa376974975b,0x6492031180000060,0xb7acc04238002000,0x80a28a293132646,0x2b3d8ad91592b331,0x890209291471a714,0x719849a4384a9264,0xa28a28a44e34e2eb,0xe330934c70914514,0x553606c42202c145,0x41f8a0d59beae337,0xc66b269229229210,0x4201628a481480a8,0xc17182a305934860,0x93091041061507e2,0x48a2922142cd480b,0x8c159f82c9a63049] := by decide +kernel
theorem a44 : Q 352 [0x4924522910b,0x14c549310577e0b8,0xc1f182c9a4824c24,0x2082096222490410,0xa82539028b1471c7,0x167f198733494484,0xb2771ac9d5aeb271,0x19248a2a0ee140ab,0x246a485145156685,0x35dde4b8cda4d64d,0x5d39a48a48593834,0x1a053574e0d9aca2,0x8098b16a2c469a6c,0x34d350269a69a2b3,0x5234d34dcd9b1500,0x128280004054a3,0xe30a30c82412290,0xd6296292174c5d48,0x694539494514150,0x9f10a816835dffa5,0x341d283649271240,0x30a84f000002,0x1c6175e19048a63] := by decide +kernel
theorem a45 : Q 360 [0xa027050ec028,0xa02628ab1b8d1451,0x45145145598a29b1,0x325c66aebcd64d5d,0x39a48a49a877c2a1,0xbf0b85433e1567c9,0xb90be29a29a6a15f,0xa28a28a28a28a2a,0xbd65eb3725c6b2f,0xf1b2c92492488208,0x58a29029018982e,0x306260b2690c1261,0x32082007217c4914,0x8a2c108ea40575e0,0x920b6c5318248869,0xa8575245398a2901,0x89824827b059d4c6,0x9309492052490bc,0xa89291384c61c5d7,0xc64531c2524b2492,0x42acd489c91c3dc2,0x632698e129259249,0x25ca42acd28a43be,0x48e1ee330934c709] := by decide +kernel
theorem a46 : Q 368 [0xb94b9492,0x25d11f3949729449,0x451730d42bc5104e,0x3e23f49f69f5c8e,0x493092104058a492,0x400a8c17182a3059,0x3574e0b319104411,0x8058245128802d6f,0x5c60b5bc164d5d3,0x82cc645156170a28,0xc90a69a90a28a811,0x451453577fab0cdf,0x19ac9ac9ac8ac801,0x1d00221c000b00,0x21fd40830c44c2b7,0xc3219ce098488208,0x2452400ac9c17182,0xb27056beb2731824,0xc244100b1492400c,0x4c17183130593574,0xe0b319db60b31451,0x70b85c09a0edb6c2,0x98f5618a7b159149] := by decide +kernel
theorem a47 : Q 376 [0xb1490ba,0x62ea4034b986ce52,0x51450543bc42a05a,0xd65feb6dd074a0d,0x9249c4958a485d31,0x75201a514e525058,0xa0a86f88540b41ae,0xffd29a0fc6836492,0x71245145c28ab448,0x97885150cf10b88a,0x2c1502cd5df92e33,0x7c66b26926922939,0x62b2c52d8559ed85,0xc28288fd855978ae,0xef24a62d22b22938,0x901d000022000012,0x752013a9276d5,0xe7dab47b55ae1b60,0x7da4aa4adb6c1249,0x6c28229a0edb6db6,0xc3b1486293ab0c5a,0x456452712806900d,0x2581803752ca00d2,0x51733953217e2c82,0x6936efa4e9f4949b,0x6c92406484108345,0x229cc81480a8c151,0x82482db17f609309] := by decide +kernel
theorem a48 : Q 384 [0x12494594,0xc42410ca00c610e7,0x986b91b8c8a4c25,0x593c8e921ba29c4,0x649200c2e1801401,0x40a28a2814535dde,0x23719b333584e688,0xcd0af8a4a08a7593,0xc8e6642f118cc9db,0xa81c2e40e818282,0x196005118aba719c,0x8c5998a427146629,0x2000000887480440,0x120004804ea49d8,0x7fba537568eebc1c,0x9567aa480000110e,0x2400000087f0029,0x1218615be191147,0x4c24000044f8110,0xb0004800120124,0x134132559e1b2986,0xd68e1b6436cbfe49] := by decide +kernel
theorem a49 : Q 392 [0xd0020c,0x602283db481051a,0xf96bf9a78a5e68b5,0xf320920b32480828,0xcf06033405070180,0xc0620c19b6c0baeb,0x6db6ab463aace2ef,0xb167aadb7e930d06,0x320301418301939,0x32d7f1c3f149f51,0xbfe45fe6412400a2,0x2dd0804020a04450,0xb202bbf05c60d8c1,0x399a4304e7090820,0x8248af028090410a,0x82500a228e38e2cf,0xe330e66928900000,0x80522dd22bd199d1,0x45d10ff059c20820,0x922bc0a90410a825,0x39028b1c7167f198,0x7334901100001200,0x1201100269008a,0x55235d5e7bab4775,0x5aeeb03c36acf249] := by decide +kernel
theorem a50 : Q 400 [0x4920ba020c91,0x493905905905a609,0x59c518382cc676c0,0xec08b81d81071a68,0x3b6db00c54978ace,0xa6b14abe2b226914,0x4a41642e42778248,0x32304f60b2698c12,0x61326151ef249106,0xed0305449382a72,0x2c8273705904aa,0xe68bfc1661320301,0x80c905800291f056,0xbe0b4c12a78e3c5e,0xe0b309d1673441cc,0x2acf0b85c2e04d07,0x6db600548b8ac9cb,0xda62951c51c38ac8,0xa49a90f07241c1c8,0xff070391ee2e0702,0x8dfc09a0a33f1a68,0x3b6dadb51de8e765,0x93939accae53f659,0x649924170301c8df,0x924524e416416416,0x982537145de0b309] := by decide +kernel
theorem a51 : Q 408 [0x36c282082,0xa6dc54bb9a76f15,0x35e2961c547b8a1b,0xfc134e304cf81761,0x532f85c0e81838dc,0x98fdb261f6db25fc,0x55979d9dc62dcc54,0x778a1b7097700000,0x253f0ec16024fc00,0x104b780020967145,0x1454af98d66e6371,0x98ee692f47390c86,0x9572410410458283,0x929f928e69a3f15f,0xf237f07fc61528f0,0x2114522885164062,0x60b8c15d782c9a43,0x4984c920b240527,0xe0a17c149b9a74f0,0x519e0867e4901c93,0x7060324060310739,0x418a283051411410,0x506baf56faad92ea,0xb4638aee6ab0cbfa,0x4836280450141a80,0xa0d4120313064609,0xec145fea63049049] := by decide +kernel
theorem a52 : Q 416 [0x80a6dc0090fe93,0xbe8f0e8b4e924f86,0x3f261535f0490405,0x6a028342859a939,0x80c4c161827b0593,0x4c60930900d42211,0x451480ac9c16982b,0xaf0523e39731824c,0x260c849148941459,0x1506260b8c15d782,0xc9a3170598c8030b,0x86022153ae0442c2,0xc514514515014516,0x166c4cefee336e66,0xa45cd319a1df1490,0x41c0c17269f21dcd,0x4e7e2cfe487e0eb8,0x20e0664cfe4379a6,0xa7c9c7c907c1cf04,0x107033265f219cee,0xe69fc597c8ffc9bf] := by decide +kernel
theorem a53 : Q 424 [0x24925cc9124a,0xa514494514362041,0x4fbcaad796572d3e,0x8e7c40e00f549352,0x50208440aa821400,0x490646097dc1227e,0xa3304984cc848844,0x4510a002a305c60,0xacfc164d19b82cc6,0x50c845128a242a92,0x2a0b5bc17182baf0,0x5934e60b31900003,0xa80428,0xa177e2762c613de0,0xe60862b32480e00c,0x40c05481000b20b2,0xb4c12df8a32f059,0x8ced81c811703902,0xe350d901b6c00a9,0xef159d4d6296dc56,0x45645662888789e7,0x878f85afc32781e7] := by decide +kernel
theorem a54 : Q 432 [0xa28086370428a0,0x5140a28a85e4500d,0x5192e33567e6b26a,0xe9cd24524d50fe15,0x42f85c282f0bce37,0x281c534534266f26,0x8a28a0b145145058,0xa94714514160b597,0xb1bc971acbd7decb,0x249249212c800024,0x825147247171f098,0xc9a2384844044000,0x283d3a8800408800,0x22822024fd2d9d6e,0xfbb637446eac3ff7,0x83019224804d0072,0x2a0f0540e0a7fcd,0x3e3824570444f01c,0xa0701088088a0224,0xb000a8c159f82482,0xdb17f60930940349,0x60600d2e525014ff,0xc4034a2e504c0732,0x4de299276349d3eb,0x25d274887c03e032,0x52516881c9ff9229,0xca9240567e0a8c16,0x4b8348b8b0442f09] := by decide +kernel
theorem a55 : Q 440 [0xa,0x80000001c00000c0,0x860862763160e608,0x78900614600d1401,0x45028a2815014535,0x46a3719aa3348ee6,0x90cd12b8a4804110,0x5141041ca57ca1f3,0x54cf8c2f88df849e,0x1044c0820e527e5,0xb9a6efca5fc467c,0x2475916fb052b8c1,0x49e06c284f2c0a09,0x822e37291f6d947f,0xb6db61d8ab2f3f3b,0x8c5998a45f1447e1,0x100002e440507800,0x4d051b800261051,0x780984a7a1451566,0xc6f63788dc643c59,0xcce64321a89c9db6,0xd81345170b8134d3,0x76db6db0ec5637eb,0x43157de2b2293b64,0x8a28b85c05c0e04,0x2010196005218a4e,0xb431567e2b229389] := by decide +kernel
theorem a56 : Q 448 [0xdb0a2822a18260e,0x1d8282086c97f144,0x62acbcfde5316914,0x8fe292280fc04400,0x1044044044009aa3,0xd50e817c80020880,0x97748d35d9dbabbf,0x76c6e9cc8783e490,0x880000146eadc404,0x400000104404b7a4,0x28aec63dd71bb337,0x5a4ed678dfe26f70,0x880000145eadc404,0x40020442200012ce,0x90a2bab2f7632eea,0xe5dd6e3b5de36f89,0x8bcd172c2a9ff0a8,0xa88a80a88a2a02a,0x9dd23566e23719b8,0xb34e66b1fc524521,0x9a10a8e156785c00,0xa00a10a2a57d2356,0x5e23719b6334e668,0x9dcdc18a29f58a22,0x348ac51537a4522b,0x114e7846b9492532,0x89d5b8ad9d201a51,0x4c506f137ba514c5,0x2f1317c152af314,0xb1491453e000000,0x8a56808800200008,0x13485155607ab3,0xb56c6a9cc3783e49] := by decide +kernel
theorem a57 : Q 456 [0xb14b1490,0xba62ea5ca514e5d4,0xa28935054d7c49a1,0x416816835dffa534,0x1d28364927924220,0x52bab5101101,0x1015a8800458809a,0x748515d597bb3b76,0xc6e927c51f83c490,0x880000149ead4404,0x40020440013a8809,0x9f48515d5dfbae37,0x6c6e925c50ee4fc4,0x9370a1308545be18,0x1401451532e00a8,0x8a28a28a6aefcfee,0xe336c669ccd219a7,0x3149c11182206c28,0xb81c0edb614462bb,0xbc473b16662b09c5,0x13fe245b68b40181,0xb00008152380e8,0x180082c98fc5a4f8,0xacbe1713e333c491,0xe26f01b8b40b5d03,0x2016000102a3f01,0xd010168c164c3e2b,0x97c565f0bb7f164f,0xe248713380bf6db0,0x385c0e1bb8286b50,0xd6e5b2a5c5218a49,0x2c31571e2b229389] := by decide +kernel
theorem a58 : Q 464 [0x2,0xd480440010088088,0x8004a168555d6eab,0xb7d564faa4d7e572,0xe2af023e43641040,0x5161685028a6a8d0,0x2e533693499e688c,0xd24d02b844000445,0xd000014ce9720011,0x6004e7a5524aced,0x56dbbb4ba4c725e4,0xf09280692c0c01ba,0xb1494054bf125144,0x139938f16493b1a4,0xfc7e94d264bf153d,0x2f1276c0ec28a0e1,0xda17100a086c9bf5,0x8063614e629249ac,0x531b8ac8a48a4ed8,0x5070b81d03050d6a,0x1adcb6c288c5597a,0x3dc62ccc525b8a0,0x27c4820820c10504,0x10410410536f951f,0x956e6a01f189f12b,0xf0a5e4d2c06580cc,0x83018aafc0a4c10,0x410476a87553aa7d,0x667ff1d987c764a7] := by decide +kernel
theorem a59 : R 472 6 (p [0x2492403922,0x4954a28928a282c4,0xa76587fca539694,0x19cd9655270aab70,0x928020020144efa0,0x5540542800920d0c,0x132782c9a4304984,0xa8aaf0913e958e95,0x7e903e8c8e08cfc2,0x72a9d0000092afc,0x64820a623684ca1c,0x31fc645218000005,0xa0b54fa402200080,0x2002552155567b,0xac1f7696eb213c19,0x24844000016a4022,0x44400008009275,0xd0aac3dd5713ab33,0x549bfcb49c56e04f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (s a15) (A (s a16) (s a17))) (A (A (s a18) (s a19)) (A (s a20) (s a21)))) (A (A (A (s a22) (s a23)) (A (s a24) (s a25))) (A (A (s a26) (s a27)) (A (s a28) (s a29)))))) (A (A (A (A (s a30) (A (s a31) (s a32))) (A (A (s a33) (s a34)) (A (s a35) (s a36)))) (A (A (A (s a37) (s a38)) (A (s a39) (s a40))) (A (A (s a41) (s a42)) (A (s a43) (s a44))))) (A (A (A (s a45) (A (s a46) (s a47))) (A (A (s a48) (s a49)) (A (s a50) (s a51)))) (A (A (A (s a52) (s a53)) (A (s a54) (s a55))) (A (A (s a56) (s a57)) (A (s a58) (s a59)))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 478 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x4,0x8a4522915ca2f35c,0x8a1bcb34924a6033,0xce5d4b94a2882694,0x5395059ca0c07e85,0x17d24927dabffb4b,0xf5915e0fd2514514,0x5145db40beaf28a2,0xb47d45145d455d1,0xa2e82d5d1c30bec9,0x77b96c0ae5b24b6d,0xb843e0c924220000,0xd87422a00e8011,0x4500000e845d79a0,0x7422e813d00e2d,0x52b2101bbdc07230,0x1d2c06caef060324,0x925555554078811e,0x54180fe555557460,0x35556acaa80d5955,0x955d18ac572f3a32,0x5def5b69d6e9702f,0xc1924bc5d949248a,0xe528280de24a148a,0x4528a248a4528a23,0x426a186c55534d25,0xdee4babf92e964b2,0x496ca2f064b25249,0x24805e68b1540274,0xa149282c55229246,0xa8aa45234566c550,0x4cde7925dee4b919,0x2e964b649783458c,0xd76333403e68a68a,0x6a22accd1402e68b,0xa8afb375d51151d4,0x5d4534d35135134d,0x34d35115bccd84d3,0x45668acd379e4977,0xb92d345d2d16ca2c,0x945c29d164aaaaa5,0xb5401eaaa03e400f,0x2fb292abcd52daa5,0xb55501ab2ab296d5,0x4daa5b54b60378ba,0xa5b96b6a96c070cb,0x5b25ca5b55364b45,0xca5b5537296c0793] := by decide +kernel
theorem a1 : Q 8 [0x9b84b,0xd9612745847c22ef,0x47a5843c20e0ffa5,0x5735f07baad96cb0,0x77b2de8ef176596d,0xe8f5b6596de8ecb0,0x73bd1d16f4778bb2,0xea60dfa9bd1eb60d,0x7a596fb77a3b2d16,0xcf45d2d174a2df6,0xef4765bd1eb6f477,0x8bbd1eb6f47ad845,0x1000001613043a40,0x220044201108a2f3,0x8845106387402c1,0x6f8f4aa09c307f00,0x4004aa46aaef756,0x8ea92ad2d5661c1,0x9248442211088742,0x2950884510000026,0x9008800200008009,0x54803ea92a92a92a,0xd2d5646783249088,0x4422110e8452a110,0x2288005a9008800,0x2000080095485541,0x7eabbdd569aa00f5,0x59e64ee492110884,0x4221d00b4aae4000,0x228816a402202202,0x110020025521556,0x5565569ab4b559e7,0x6cb20168c1fc220,0x168bcc221100b141,0x6f966026000002c2,0x6b9c05a000d8b500,0x2c02d000b00b58,0x8a805e2805f9057f,0x2492d3e697cb3c8c,0xc924360a7b41609f,0xb4176825c11e0b04,0x384c17682edc40ee,0x670dda05f0586e1,0xd82c17082f10238,0xdc0ff8324924d60,0x7a5b2c924a49249,0x63c81de72ea4aa49,0x451548a49451548a,0x525915489a6c5504,0xd5037caef79608f2,0xd2e567dc192480c9] := by decide +kernel
theorem a2 : Q 16 [0x1041070a1d,0xfc03043afa505078,0x104155e072ac1572,0xac1570381c03055d,0x282ae055668acd15,0x9a2b34578d5583ef,0xa1cf2497a3b4de8e,0xd74590de8ecaaaa,0xaa80f10e3ca1bf0d,0xbcaaaaae8c06aaad,0x595501ab2ab2aba3,0x158ae5e747e86bf4,0x64935b29d6e98179,0xcc925e2eca492457,0x2941434f1250a452,0x294512452294511a,0x1350c01ab0d80350,0x9a692a325b4c96fb,0x725924b651623259,0x200000019f0e80cb,0x86c31e68a006c000,0x3a11428000742268,0x361d0886de668a,0xcd509be9be8ac977,0xbaeda6bb067aed95,0xd90f964a2c93430e,0x68a68a6a22c2cd14,0x2fe68ba8afb375d5,0x1151d45d4534d351,0x35134d34d3513456,0x69a68acd37d84df4,0xd159353719c8d174,0xb45b28b19a2c668b,0x19a4924905dcd162,0xa82de942925358aa,0x45248d51548a469a,0x2b8aa09cf4df4d15,0xfa4a8c965325d24b,0x649633458cd76333,0x42ce68a68a6a22ac,0xcd142be68ba8afb3,0x75d51151d4537534,0xd35135134d34d351,0x15bccd84d345669a,0x2b37d84df4d15924,0x92c345bedd16ca2c,0x94590d16482082cb,0x42ae0838d0a7e01,0x82147d283ee241f4,0x16582cb041c0e018,0x2ae9415732c12582,0xcb05979e8e0b2f00,0xde8ef170556596f4,0xaf47ad82ab2cb7b5,0xc030496cb09fe95e,0x8f5b0497996092f5,0x5dea8bd497aa2f32,0xc125e65ca5bccb01,0xe4f32e52de65ca5b] := by decide +kernel
theorem a3 : Q 24 [0xa,0x68abd0b640e82944,0xc4a20628087de69,0x6030d34d34134115,0x3c829fc4ea1e07fe,0x67521e2524924b1e,0x452f2d90a4aa4945,0x1548a49451548a52,0x89e2a9134d8aa09,0xaa28f82878652652,0x9cb4cacfa2324901,0x929148a4522b945e,0x6b91437967395524,0x92984ff3950a5ca5,0x144134a29ca82ce5,0x7228be92493eb4fd,0x9affac8ac87e9324,0x920384ee0bb04de0,0xab3990580fb1107d,0x88c80c05d88faf30,0x550de8e2208a0bb2,0x1f43de0aaabd1c84,0x50d8afb16115f649,0x2cb133b2c965b6df,0xdffb9a8304501900,0x40180fa0200c044b,0xe2021e7580706ab5,0xbb2095d02ac90e,0x2748f03bf33c319e,0x2524922849ea1424,0x78288fe24a148a45,0x42a18a248a4542a1,0x8a2342668ae00d59,0xe9a2b803f746a134,0xd65925b4c975325b,0x24b65164325b3249,0x202288dc1f608bc1,0x113ce64f640603ec,0x841f64320301f642,0xfb2134d07d55e8c,0xd159a2b345668ac9,0x2596d365837d96ca,0x2c8621f10bc30b84,0x41e2b10387fc3efc,0xc3087be1843cf0fb,0xc30fb0fb08ac57e,0xe8f462b1592492d3,0x9fd4d9646643249] := by decide +kernel
theorem a4 : Q 32 [0x2490,0x18017444502a888c,0x8684940100100a08,0x5d02aa0187416704,0x90490490425e0b23,0x321c9203002e888a,0x551119304940100,0x100a42d02aa02a14,0x119782482d3042ae,0xb2690e49011402e,0xa824f40aaa732609,0x29004200805048e8,0x1550150a0b20b20b,0x4c109382c9a43160,0xae0b3d90514d15e1,0x61629a327c2accd1,0x4d18515fa379db5c,0x2028a02028a0514,0x40e85c4502867c51,0x42fe850bb8a2857c,0xd18f9a492d33423e,0x6b268cf518be1461,0xf85c28c1f0bfc517,0xbe1778a2e7345c2e,0x1417858e2cf15b8b,0x88abc52f84ffae13,0xb8ba8a1bd437ac38,0x3628a286c5058b08,0xa0b1416288fc46e1,0xff1710ef871c50d3,0x8b7c8649249ac29e,0x11765900000005ab,0x67203a0001d08a00,0x1d08a0007422eb,0xcd00e07404dd16b9,0xa6ce790192036980,0xe9603661c1da4b2c,0x992490d1602ae145,0x9f0176290c8a28a2,0x8a08be021bf428a2,0x8a0920920d0c1087,0x82c9a4348a452291,0x48a1278a1bd0b90a,0xa92494c2c715f8ad,0xe42a1484de945106,0xd28a42a0b210eb86,0xdd0a292492493430,0xa3841d9646643249] := by decide +kernel
theorem a5 : Q 40 [0x275249243df98ba,0x92a9251455229251,0x4552290dfe48aa44,0xd91543d79606f2ce,0xe5b1ca7321e0fd25,0x51182c160bb4176a,0xcc160b0982ed05db,0x88f3c2768efc1613,0xe4360b05f20bc566,0x37781392231188e7,0x7027b1c09ce643c1,0xa28a28a28ba3c754,0x63bf4510da29345,0x145d45e6aa2e86c6,0xdeae2fb84473272d,0xd8cb6232dbcdff78,0x3843920001103b70,0x1b03af010ab30036,0x110880d80d808044,0x2203603602068acd,0xe45a1b509a2b34d1,0x1c0dd773b5dd5dd7,0x63a75d9cf964345b,0x239f1cb86fb61b1c,0x786c70e37f598ddc,0x361b1b786c361b0d,0x8ac361b0d86c3708,0x6c562b158acc6fc7,0x31c8cc7731b38d7c,0x8643199268d5cd14,0xd14d14d15666aa28,0xd3f515f66ea6ea6e,0xa6abaa269a69a69a,0x6aa6a269a2b34d15,0x9aa9a1b158d1cde4,0x36437e38ce468bc5,0xa2ce68b853a2c945,0x90d249248ae4d162,0x9a50a49148cd624,0x922913544915c9a6,0x8ae23790d88df9e4,0xb85792ec64b3992c,0x668bc1aec6720a68,0xb9c24a4010927b24,0x19f8228afb00baa0,0xcdd02aa908080504,0x3e81550351a0920d,0xc124109b82cea43] := by decide +kernel
theorem a6 : Q 48 [0x8ec7a7c767b1d9ec,0x55dc9c41fafcf079,0x66a8c195964ce5d7,0x9c883922b1506032,0xc54125ce648ac541,0x80cb1507d90c567a,0xea4370659083ec8,0x4139ea2307d55c0b,0xe42a88f52610bf54,0x5c841f7d21383ecb,0xf3f483fea0fd817a,0xc82eab207aad941,0xc09d568325a0e71e,0x4b203a0cb6cb25aa,0xe05e4b2db2d07e96,0xfd2db2fd55d6fd2d,0xaafd659cd1704f55,0xd2dfd2da2d9258ff,0xd17efcd5702f55d6,0xc228800009d40b01,0x1000411088451798,0x442288fdc3a0263e,0xf1f3a5502f17c780,0x2000e7d2352b0e7,0x5676a88d5b1aa732,0x1e0e124221108844,0x3a114a8442288000,0x904c04400100004,0x1cba43574a88d5,0x11aa2356c6a9cc87,0x8319921108844221,0xd08a542200451000,0x4ad0110004000100,0x3b690a9511aafcf5,0x676a88d53990e4ef,0xc921108844221d03,0xb74aac4000228809,0x5a02202202011002,0xebd2152a7354e,0x6aced5b1aa7321e0,0xf9640000013754c4,0x740003a11400003,0xa114000d87422ebc,0xd434d4ac5797980e,0x6e039d80ec60339,0xf2f07688fd242211,0x884422076e2c5ff,0x720000009ba87bf8,0x79e00f1c00036800,0x361001b0387428a,0x290c86432188e764,0x3c59cce643218cc9] := by decide +kernel
theorem a7 : Q 56 [0x924,0x85154385ed8a6e6f,0x2098c2935c590d26,0x3ec06b1002c40514,0x5828a28a29a4cf35,0x4633959b333481e6,0x8cd22924922b1909,0x8e92a92514552292,0x514552294848f8aa,0x461a817892fe2a09,0x2de526529cb4cacf,0xa232495490880000,0x8844048260220009,0x548801108a2f3022,0x884512578048748,0x3a094e914754ac39,0xd595ab635480ee88,0xc67835d926927cd1,0x4d14d158a4973453,0x491e2acf515f66eb,0xa921c50d9ba9a2bd,0x6134d3436686cd34,0xdf4d84d159a2b345,0x668acd159a2b3456,0x68ac86f1319c8d17,0x734591fd16339249,0xd1417611dfd2378,0x33993d901d417622,0xc90d80bb11061a6,0x8ac17623ebcc1909,0xa1b90c86139c0dd9,0x72b65d8d96734590,0xd967325926919cd1,0x4d14d445ed9a29a2,0xacf515f66ebaa22a,0x26ea6ea69a6a26a2,0x69a69a6a268acd34,0x5669a68ac5668acd,0xf44731f19c8d1733,0x45c13d1623458cd1,0x633348be68a68a68,0xa4573453551489fa,0x8afb375d45375355,0xd5134d34d34d3553,0x5134d159a68acd54,0xd8456447343668ac,0xd158ac924961a2df,0x6e8b65164345928b,0x2400000087e1d013,0x34500360001d08ad,0x40003a1134001d01,0x334d15a861509be9,0xbd46bb29aee95d8,0xffd76235d8cd1633] := by decide +kernel
theorem a8 : Q 64 [0x12,0x49215fcd1419615d,0xfd2b78324f640750,0x658a832436032c54,0x186fbe82ab869a2b,0x6507d9746cbbfd9,0x72b65c6d967345b2,0xcb649649a5673453,0x5517b668a55f3453,0x45d457deaa8aaea2,0x9baea29aa9aa9a69,0xa69a69a2b35537df,0x4d34d3456cbbfc9e,0xe5345d28b2aba2e0,0x9e8b651633041041,0xc2953f0381d28254,0x704155e070381d28,0x2ae070381d282a9a,0x69a0e94d15e01dac,0xbe1de8ed37a3d28b,0x39bd1d96592cb65d,0x75d76d0594fed740,0x6537297baebe5ed7,0x6d7556edaedaf8f7,0x406ef2f374562b65,0xdfef1729bc5e9f99,0xcde2e4b2cca53965,0x72ca93293947c765,0x171dca3b665287cb,0x5b96b793283a4e57,0x2e4c7717796b63b8,0xbbcb9349ca3b9477,0x28eeb717727fca5b,0x6593dd9728eeb72f,0xcde8e9378b8eeb69,0x378b8eeb63badcb2,0xcb5b9636934193bc,0x764e71dca3b665d1,0xcb5b96b693947728,0xee51dd6e52da4e71,0xf2d6c7717796b63b,0x8bbcb5b65a2d5728,0xeeb7296de8e9378b,0x8eeb69378b8eeb63,0xbada49048848c4a2,0xa122904820100100,0x893e84233917c426,0xfc7a7c95c99c20f8,0xcc66b14604e9158a,0x2f348a456228af76,0xe62aae52494c4d79,0x8ab717c7a4034a29,0x8a0da514c502e0a4,0x9798a058a457443f,0x4188d06fcf19cad0,0x73341905c6633e49] := by decide +kernel
theorem a9 : Q 72 [0x2552a8069592a,0x564a95492aaa4039,0x224954a28928a282,0xc40a76530fcb5579,0x4a72c6d067365954,0x958ab0274aac55d1,0xa54515eedc41a557,0x29258f33171e2480,0x6a14038a258ac628,0xa15fc52afc49ac45,0x40b41985d06c949c,0xa683a506417659e4,0x984c1e03c4c0e032,0xff97dd2603c4bdfc,0xe20349973cb7e930,0x1c2032cffb0fa03f,0x7149e254fc4a7e5e,0x739b2c947ca64efa,0x5965926492449828,0x3941924b20301962,0xa0c90180cb15061a,0x6832ce652ef83340,0x1832c0180df2e3b7,0x7f8eca63ba556737,0xa3b23b665262b158,0xac5458776c12ebc5,0x64901c5cf2e396fc,0x141ca0c90b2e0c06,0x420c0603ec060a28,0xb0104a6fe94bd965,0x964a2ec3273d240f,0x39b2cb24c9248930,0x418abb24b2030180,0xcb1590180c0658a8,0x2683019673296df4,0x1832e2d7ca5a71d,0xbbfc76531dd2ab39,0xb2cca4cacaaaaaa8,0xc0659f94b2f2ab8,0xaaab5655406acaae,0x8e557d7da4d55580,0xdf2edb77fd6e9ad9,0x41e71ef376db6cb6,0x4a55249428069580,0xc4900d2aac512480,0x69501e8e28a6b149,0x412c7c953aabcf2b,0x526eff49cad27492,0xc80e932c3b2c80c9] := by decide +kernel
theorem a10 : Q 80 [0x2552a954aa0,0x1ac64b0cbf159524,0x9201c9154aa4aa51,0x448a514554162053,0xb2b32b3294e5a506,0x7365955958a58a58,0xa018ba62ad5ca496,0x2807319fe62ad480,0x6b150c52156ac563,0x14c502e24c532b8a,0x64740b419cd06c92,0xca683a596524a256,0x432fa16026874919,0x30a67f9229228a49,0x1022c07d82a92420,0xb20b20b0c1a4d398,0x2ca492452a963224,0xaa49451548a49451,0x548a52193d22ac36,0x2a826a99de2a099b,0xd5333ca4ca539699,0x59f446492a932491,0x5865f04532b83013,0x27ce64f62b150603,0x1f643158a830180,0xfb2137934560faab,0x34d34572107d07d9,0x746cb2cb69b2e965,0xb28b39b2d925b324,0x92022991c180ab0c,0x7f27b2030180ab11,0x90180c0558882682,0xecf643e86bcd3415,0x4d1592a365b4d974,0xb2d94588d96492c9,0x4aaa9258f25ef922,0x4954aa8a24aa555d,0x1a01ac7182bc9672,0x637317c9522abcd2,0x8a286c40a7656652,0x9caccb4fa7365954,0x94aa5500d2b254ac,0x952a955524b99224,0x954a28928a285678,0x814eca62795dff2c,0xae5a483e73659549] := by decide +kernel
theorem a11 : Q 88 [0x2492449820c55d,0x9240603150658ac8,0x8317f06032c5653,0xc3826832c0659cca,0x77f06032e3bbca76,0xf1da8c76eb1dd2ab,0xb183de972932d295,0x49250a01a5603124,0x9556289d4900d2a0,0x33b3c04ddf14d629,0x28275f92a75579c4,0x937b7a4e0ce93a49,0x76349d20efa580c9,0x45145145174eae74,0xf54e8e8a21b45545,0x145d45545d0dab09,0xb9e1353d2f6f2d92,0x5ba4b74ccec60e7a,0x5c915873f9ec39b8,0x229cbc180c8ac567,0xb3d060301909bc9a,0x2b0658a82ab34560,0xa4d560aae7a69a0c,0x41a5e0ecb75b2ce,0x4ecba51757765d4c,0x96c9c7ce2fe9c3c5,0x670737faacdef17f,0x41fbe9bbfd55faab,0xf4dce2b15aafd158,0xad57eaad56fd7783,0x9edd66df36bdcee6,0xdfa99a3c992490d,0x9e68a0cb0d8fe9af,0xc192480ea0cb1506,0x4327a69a2b0658af,0xba3061befa0c04d0,0x650657b3bdbd96eb,0x65c6d976345833d9,0x71b259269adcd14d,0x545ed9a29abcd14d,0x14dd7554557514dd,0x4dd4d4e6aa68acd3,0x4d345669a6ca6aa6,0xfbe9a69a6d33c7a6,0xce8ba5173345ccd,0x174b458cd55552da,0xb1b55501f269f94d,0x2f292abcd52daa5b,0x55501ab2ab296d54,0xdaa5b54b60378baa,0x5b96b6a96c070ca4,0xb347ca5b55364b45,0xca5b5537296c0793] := by decide +kernel
theorem a12 : Q 96 [0x23b2592baf,0x9f92caa38ec963b1,0x7ebd5c10582a306,0x51da8e2aebc7e4b2,0x592406032c541962,0xb2592c49c9411dc9,0x4194775b8acb4c80,0x827ff0658a832c54,0x1d41962a0fb6c0be,0x2a0cb0079970060c,0xb29fdc19652da555,0x492c793d7c912495,0x51448a552aa9fbd0,0xd638c15e4b393f3,0x9f7e4a9155e69487,0x1f8a1b1452bdbe57,0x5cb4cb4fb6309bd2,0xd5252a954034ac95,0x2b254aa555492e64,0x8924a28914a438bc,0x50d6f1452d32d32d,0x32d333b184be96a9,0x2954aa01ac64b0e7,0xf254aa49555201c9,0x124aa51448a521cd,0xe2560b1452d32d32,0xbae5a50763093d2d,0x56562ac09d2a9558,0x8a2bddb98ca7d74a,0xae524b1e663cbc49,0x28500e288eaeb158,0xc14e0f143678a6af,0x89358c48399a0dec,0xf4bad074a0e6611f,0xa5f24c27cf01e203,0x3e39efd267b701e2,0x7afe7101a4cf3e78,0xf4980f187d852709,0xd3d2672f37fa4f14,0x9c333b1d34d2eba6,0x908bd2cd3e4c9248,0x9305072832490180,0xcb15062b2020aac1,0x962b2e8c1869a0cb,0x3994f4e0c06032c0,0x18edede3b758ee95,0x5d8de8f4b1dd3293,0x158ac561cfc58776,0xc1962b2480e3cf9e,0x5cf1e0a0e506480c,0x6420c3a382283ec,0x37b83051418083eb,0xd9decf4a8e975d34,0xccf1610f0839a5c9] := by decide +kernel
theorem a13 : Q 104 [0x6e03e1b44f86d12e,0x88f0da21d0fe8770,0xd86c361b0d86d568,0x6f0d86c370fa1b0d,0xaac370aadc6fdf8a,0xfbada6d391c8da6d,0x3249000010ce0074,0x217c368575000000,0xe84415580036006c,0x3a110dbcd401b0d8,0x2144a832b8dfefcb,0x75f2e57cb95f2da7,0xcb9592c900008880,0xf8084f011a004422,0x1aa11c04406c00,0x36b5d650880d86f,0x50b571cf3f97067e,0x594f9723e5c8f972,0x3198cd2a954aa550,0xd2b254ac5654924,0x80724552a9251448,0xa5276e282c514b1b,0x9547294e58da0c46,0x157007aa4ac52c50,0xd2174c55ab94b14,0x34a641fcc55aa14,0x34a298a0dac5633,0xd58c1501f3140b98,0xa0da0c46837ab92c,0xa683277853c00e94,0x4ac4aa8859154919,0x30a83f9229145203,0x203ec9228a490828,0x3705460c57c12739,0xa430428e92452a92,0x58c892a925145522,0x9201a8922aa5266e,0x2a915505f0d8aa09,0xaa8278a8281f5502,0xf2a8e529cb4cacfa,0x23249549927b3b72,0x22a03c180e6e733,0xd9ec80c0603ec867,0xb3d05573d05573d3,0x4d07d909a683ec84,0x1f41f4fff1365c57,0xd968074598d9613f] := by decide +kernel
theorem a14 : Q 112 [0x8a2f308844220,0x36203f119525e110,0x8a2023dd28400,0x8844088cf0110880,0x89748219c213e7a1,0x149571aae375d6e9,0x4dd95b4da64928a4,0x9d145148fa45fd48,0x7a28a28a2ea3fd1d,0xeac28d7451f51f51,0x8e8ba8a7447ab0fb,0xb8e76532994dd65,0x3299acd649200003,0xa026ea8000007422,0x8ec00006c3a1175,0xe6a001d08ba90704,0x289580301bfded75,0xda53b677cb69da53,0x9490884422116e03,0x6203e0cb15000011,0xfe8f7477809baa00,0xf4028bf0000d84,0x43a800217a0d0dc6,0xc371c57dd6c361ca,0xe7743a1924a4924a,0xa515752492047722,0xa9149243fc91548a,0x40baa2a91551ce0c,0x8aa46fcb3af01bac,0x65301cee8704794,0x954a69557469148a,0x5500d23036954924,0xa1851af2455d4928,0xa4a92910ef143628,0xa52657fbcaeb94a7,0xeceda6d354996549,0xa33d18e3b45f8ee5,0x1dca93f476ab4378,0xee51dcaab4238ee5,0x1dfa3b498ed26537,0xfbc5dca72b9db4da,0x75b26b74801108b7,0x1b08af0114e0281,0x10880d80d80002ab,0x1101b50c5406c06,0xc02c36a19e800840,0xb0dfbfcb75f2da7c,0xb69f2e77cb6992d9] := by decide +kernel
theorem a15 : Q 120 [0x45108a,0x2f308844221d08a5,0x4221108800001b0d,0xa75d201100040001,0x124b7a35525551,0xaa5356954a1f088c,0x92514514514539e1,0xb4e3caaa28a2886d,0x195e705f4510d86d,0x2cf2aa1b0dca8c20,0x37cb934072dc2ff2,0x6507c988c924b64a,0x49250a452b018aa4,0x924034880de71449,0xa49229501a6fe029,0x5f8a6b1d48c0d829,0xb748a3124dfee938,0x33a4e564b95a4e57,0x239180c955555501,0xa6bd34f2a67e5555,0x5406acaaaaf37980,0xe197d4abcaafa937,0x96194064a8eb653a,0xd93fc66232492dd3,0x132f131f2480a61d,0x2fe0c052ef12df3d,0x9e86d2cf0373d052,0xbf036086e7b20301,0x80faab4abc875d41,0xf643aea0fb0560fa,0xfa4c4d967b65a53,0xc66636592128ea20,0xe93f34dd7501b1aa,0xd55411d40d52d754,0x9b9ab5d4dd758a9a,0x9193534dd4951f0e,0x9e193df8633e18cf,0x863308844221101b,0x8c9422114400110,0x12000024a000203e,0x901024a94d529ba5,0x374a6eceda6d3549,0x884422110e845ba,0x552a004510110120,0x88000928000457a5,0x501024a94d529bae,0xb74a6eceda6d3559] := by decide +kernel
theorem a16 : Q 128 [0x900d249277031,0x548a492b54062a91,0x495a807018aa7406,0xa474a7a0c5506f00,0xedc5fbf8bc1f17c3,0xaedf8f8924920325,0x201a494752b14492,0x51d4ac51251d4ac0,0x547f147557cba575,0xd63a9dc03b526e34,0x9bdbd26eff25c0dd,0x26492ef701920000,0x228a81c04ea44221,0x145e61108a2a3708,0x84517987404d45ea,0x2748aa0000495000,0x265d202222254a6e,0x94dd75ba53767743,0x823aa4a5522914aa,0x1a4606d2b155524,0x92e648aa5524a292,0xa4a44c7c5128f145,0x2cae571cb4cb2b95,0x88c9255252542452,0x5525ac41d4542442,0x45249f74106d2088,0x4942822124a26bc2,0x49874224fd484205,0xa1143f0994c293c1,0x9924a8522a149285,0xd41f2156a461503a,0xe524a6a9ef98a0dc,0x29d750a8514e7a45,0x433d50a51487d4d3,0xa05cd52ff3141b90,0xa0da7fc464b24974,0x92ca3e49312b12a9,0x28a20f22a92226a9,0xf74f7c9148138e20,0x20290c80a67d4914,0x524301241241a412,0x8b8cc46092914aa4,0x9258c892a9255449,0x15524a28aa452912,0xef1548c362a826aa,0x79e2a0a77e526529,0xcb4cacfa23249549] := by decide +kernel
theorem a17 : Q 136 [0x2452a92a9251449,0x545e3e954aa2f1f4,0xa82adaf1f4aa4806,0xa28aca9494af8a6b,0x1d40a95fef2a8e55,0x1caeff25c0dc977b,0xaa480e844221d0e8,0x2811088743a000,0xa04406d00e2a2d01,0xb0eda80714ce0286,0x206d7efdaf07b59b,0x59e5c0ded65965d7,0x551eebaa8776d754,0xfea7775db5db5d01,0xd2bc361b01a9bc36,0x1b854aea4f01a8fe,0x26fdf89bc1d97c3c,0x4df8e49249292a91,0x4aa494512452a925,0x1449545e695055b5,0xe3e954a4533c5559,0xac7502a57fbcaf6f,0x94995dfe4b81b92e,0xf754901d000003a1,0x15000000e845401d,0x361d08baf1f503,0xaea01c5aa5415657,0x8fdaff7b5edf6bbf,0xed81bf2ddef6a8c9,0x2400980110880023,0x40088440016a1101,0xb0000dad543aaa1d,0x7543aad5473cfe5c,0xf1f96effe5bd3f97,0x31fe5d4dc919baea,0x97dd76d76d7406eb,0xaedaedae80ddb615,0x2bdae80d5f5d9615,0x1bfdde2ef6f78bbb,0xfc977b924e8c4692,0xa92452a945154924,0x52a94512452a948a,0x4f881b52b358aba0,0xa76571caf6795dff,0x2924b81b92ef7549] := by decide +kernel
theorem a18 : Q 144 [0x2200003ae8,0x7402d2573808801d,0x8808001d0880807,0x422024adf9e8451a,0xaa8d529ab4aacaa4,0xc22324904140a050,0xa6ab5c2b4180ab3c,0x100c880322008324,0x558e6a15c86821d,0xce3cf67ccea43c48,0x24c924808aabf05d,0x9ec143fb27b20301,0x8882ac4640602ec0,0x558882682ecf4156,0x43eaadcd34d84d15,0x924b2da6cba596ca,0x2c86cb27d2400000,0x1613557a5406807,0x2101d0004a845000,0x4a8450012a11515,0x4eb94604e1134d01,0xa8c065301d203661,0x1180c9249451451b,0x5195545145175178,0xfaaaa28baeaa3d55,0x5d09aaa5f5406037,0xcfbdbdf3f4077cfb,0xbfdf2f32725dee49,0x2022004510125400,0x221145e3e024004,0x4228aa7c0543a402,0x750742a5d2a80693,0xaff775edeebbfdd8,0x73baa325dee03252,0x5524928aba924903,0x22a9155e3e924a7f,0x922a914a5b158aa4,0x748aa0180dfee037,0xb780ddfe0387392e,0xf79495546914aa45,0x2a9545e3e9506d4a,0xa4aa49551455d492,0x8a24a453bc50d8ea,0x54a4cb3af95ecf2,0xbbffd81b92ef7549] := by decide +kernel
theorem a19 : Q 152 [0x11,0x44221100005a4110,0x8808800201145e61,0x10884de61188faf3,0x8801d080093cfd1,0xaaa8d529aa4ab4aa,0xcc22324910441d91,0x76f03b22ebc0a6ae,0x9c489491252448d8,0xfa92209b0180faa,0x2d1cd02b5202c306,0x9059059d4460b317,0x3f172f1d901f8ec5,0xc7821b1570eb7f5b,0xb836c5b7c8b67901,0x80c056bf16af2030,0x180fb1e7e69a0fb1,0x69e69a68ad60eaef,0x8adf07d0554e4b8c,0xffefd765921b98c9,0x2400022884422002,0xd201108844001008,0x84400100884e0fe1,0x188faf3088092d1d,0x1aaa8d529ab4aa4a,0xacc2232491041048,0xb3f06c0ea8b37914,0x51450d8a2b14901f,0x51a6c90c8a82e305,0xece0b209cf524124,0x2cbc1a0d403629b0,0x1f029ab27068a96a,0x2a469a8d34d34d34,0x566a46434d159a69,0xa4b8f5a7567558fe,0xa23d490e8743a1d0,0xe8745a162f3141ac,0x3c0740003a114000,0x3a1140058387422,0xa215844136d29db4,0xdac924a0c468a28a,0x28a2eabff125fc09,0xd1455ee8a2ea2aa2,0x8a2ea2aa2e8ad5de,0xaf3e8ac951925381,0x7d302f6492604e23] := by decide +kernel
theorem a20 : Q 160 [0x5c,0xa2f34aae5178fa55,0x22b934362c07e72a,0xa58a4a158c521492,0xe573144b95cc356f,0xf1459f9ab279ca0e,0x4eb93504fd5192e,0x3f5ecfeb3ebf3c92,0x792615ffe3cafdf1,0xe715f7af9d07027d,0x1c38af3f987d87d5,0xdfe3cf3ef283e506,0xba75bba0f956bf2a,0xaf7abbf9c929bd5e,0x965924924902d000,0x3a1106000001d0,0x8a80016874236bc7,0xd4003a0376af7d5b,0x15b0070060305bfd,0xc16f6f05bbff9703,0x705920b265252494,0x42c07d924901c2af,0x5e02ec5148a48850,0xaff5248412416183,0x482c9a4304988c56,0x231588c5db9a88b0,0x1f07d01c8bc79018,0xc841920301f6030,0x1341f62dbc1869a6,0xac5e2b9c1f41f546,0xa325c6a351b2ca8c,0x86492492954aa452,0xa914aa4500f15e7c,0xb62f1d248151548a,0x4944ac5522948b67,0x8aa460b31755ee91,0x7d4ecb4ca4cadb4,0x188c92522954924a,0x18577f2245549549,0x28924a28aa45579a,0x522d7e2a919ac552,0x3154ecaa39499699,0x592588c925524228,0x8442200005a90442,0x2110884426f308cf,0x4220220044200008,0x92d5d0aaa8d525,0x529ab4aacf223249] := by decide +kernel
theorem a21 : Q 168 [0xc37597a51,0xcd6e567613919c30,0xfb0151070a28141c,0x8000d856178ab27,0x49fa13c53578a55f,0x1583e285fcd6139a,0x29a29a2b07cd14d5,0x4559ea2becdd7514,0xdd4d57544d34d34d,0x34d54d44d34d3456,0x6aa68acd0dfa69a2,0xb159a1b0dac7de9e,0x3391a2e668b2aba2,0xc468b19a2c660220,0x44009d48844228b,0xc7c22114582e1108,0xa30ff0e80db03d80,0xe915400008800173,0xe9009d48829d29ba,0xa375edeeb2ec39c9,0x77baa4a452a914aa,0x452b2d4ac5554954,0x928a2a954928a24a,0x45cbc5165f1d40a9,0x5e9f2b8e5a6577fb,0xd3c46492a92914aa,0x452a914acb52b155,0x525524a28924a28a,0xa5529203f14363a8,0x152a8e529caa396a,0xafebf3c977baa4a4,0x52a914aa45732d8b,0xb78aaa92a92a9451,0x25525144948baf8a,0xa561b1d40a954729,0x4e5a6567d39b2caa,0xcac52c5242e98bb0,0x275cae572b15cac6,0x20f2f5d201a51485,0x5a9453140b82ae1e,0x628162aafd02d062,0x32594d074a0d9249] := by decide +kernel
theorem a22 : Q 176 [0x92494059af12594e,0x525145cedb2d9d51,0xfeb33fd4b3fac777,0xd8dbfd0f7a362894,0x5398a42e20550e0a,0x57c137782c6fd490,0xe0b31c10f3c924f6,0x32fc11596e0c0595,0xf3993d9ecf4180c0,0x7d90cf67a0c0603e,0xc84d159a2b34d345,0x668ac1f7dd1b2cb2,0xda6cb36fa2c6cecb,0x6594ec9ff7b62b64,0xbb23d56c8763fa0f,0xdf58eec6ff557eaa,0xfd55faabf557e8ac,0x562b15aadf2ef976,0x5f0e94f69a01cdae,0x47f1afb2cb24a492,0xc8262ba410c82b63,0x19e2cfe219e1b3e1,0x5fc50cfc61f80000,0xb45400000018ae,0xb018262fa59ba42f,0xa363a2bba23b8a19,0x700000062b8b8009,0x80023400050004c5,0x15668509b13d88f0,0xa15e135fc256f848,0xde2b0c7a4924930f,0xcd162aebc7d04d28,0x524a6b1548a491aa,0x2a914a134d15c57d,0xd1a461b0c321f4d1,0x586c95192e564b8d,0x92d9259cd16492c9] := by decide +kernel
theorem a23 : Q 184 [0x1b007038500e,0x70206340da615ab,0xe2ae9f54538a72f1,0x5a9e2995c511fc92,0x4f6355c115a9e0c0,0x559cc9ecf67a0c06,0x2ac467b3d060301,0x56220aacd1582eaa,0xe7b21f4d34de4d15,0x82ebacb2cb69b2ce,0x4ecb65163a765b24,0xb652c2b3fd249729,0x26a3cda070269fc5,0xcfc4cbc69bc38fc6,0x539a39f821f4928a,0x248551a5f172f131,0xf0e2f193e49f1cbc,0x10ba490b9205251a,0x4f171f113f0e1f19,0x7e28e3e083f259ac,0xb942ec2acf0b85c0,0x9a0edb6c2b47c55b,0xfa61d12e29c1c564,0xb8a4971440e6b45c,0x1cd0f07039a0e0e6,0x7f8b81c0e059ce68,0x2cd7c6e376d99eec,0xef5c3addd2fe88f4,0x79bfd96ec8f11b8,0x7fd249217207339d,0x241466fc5b7c443c,0x37bc6438a387822f] := by decide +kernel
theorem a24 : Q 192 [0x74074000c0e80,0x130028d9f0010020,0x1340b35c06da701a,0xf3c06d8f8539e032,0xcf89dc0be0001005,0x405b3e920826946c,0xbc5e3c6c3c4e3c2c,0xbe1e3c137aaaaaa8,0xf16c7cad8795555,0x501ab2aba355e7a3,0x1f32faccf955f45,0x72f32aae97b7d6e1,0x7f5ba605f6313381,0x5cb6480000004d20,0x1100040001002285,0xa35554faa9bf54ec,0xeab5fe1257897c09,0xe11a100800942d01,0x6454bc4dbc3afc2c,0x7c6bbea4a7825748,0xa4924a1922a91495,0x4924518a2aaa4945,0x159746914a4663c5,0x65d1a466b15741f5,0x3b2a8e595cb4ca58,0x72588c9240648000,0xc8149251adf176f1,0x16f0e7f0cbe28ede,0x93d2482454ca208,0x14046b3c5d7c457c,0x39bc6ab8a3af8247] := by decide +kernel
theorem a25 : Q 200 [0x45c6e8a28a28b,0xadff6ebe307787fa,0x28b69d145d45545c,0x5e8a2ea2aa2e2775,0xabecef57970fb85c,0x46fe711cec476339,0x9cc8783707920000,0x16a488088002000,0x80097228aaaf7d5,0x483aa7a754bbfcb8,0x1fd16ba492496327,0x2ac56d4954928a2a,0x914928a2a914a4f6,0x2b2e8d2269b3975e,0x69107d76526529cb,0x4cacfa2365932920,0x1041040000385c0e,0x41d050410737ff3,0x71f2f5f547fe3cfe,0x2e7e1638c13db0a3,0x41341176db6db0,0xadf715b7e9f747b8,0xa79714b8e2935c51,0x5f82c5704d6f7839,0xbce0e070ec134262,0xe0702682d9fc6e35,0x67b61dec3bcce76e,0xfb75db9edb74f7a3,0xbd07e78f33f96fc5,0x9e2b792490d170ad,0xcf9148628a452442,0x8b2420a8c1a182f6,0x7059348609324920,0x22b71db7edb705db,0x64e5d91b2f203018,0x882ac4640602ec05,0x58882682ec66f82a,0xc6d79a69b09af3f0,0x5d7495192e341bbd,0x9d96499e43249249] := by decide +kernel
theorem a26 : Q 208 [0x9249545258c8914,0x525525528a2a914a,0xa4a28aa45291ace9,0x1561b394883ea765,0x51ca53969959f4e6,0xcb2ab29149249145,0x63056fba05a29629,0x24523145523cbb1d,0x248a4628aa47975f,0xa45730d68fc5504e,0x319cd617a4513456,0x6badfd51a87dc7ec,0xcfd30bfa2318f82b,0xf9245a00c0805800,0x40b7bc074009a34,0x41668be2e77c57f,0xf0babf13e7e260f1,0x8b829c5a00c08058,0x40b79c0740400,0x596687e2e6fc57ef,0xa49f1753e260718,0x7827f6c0e141c3b4,0x3315c1410d9a0e86,0xb457338abef50ba4,0x7c53e38a5ff1460e,0x2ba7c1168045a002,0x820ec0c073a5f39,0x7f2f9d41e917c7bf,0xc5f7c2ff00b00160,0x17001301002d02d,0x5876e8f743808215,0x9ffcb8de1503f2e7,0xfe4f5fc97bc5ce08,0x758a2e7748ac5173,0x7a4522b115ccf9cb,0xeb949253377d5b8b,0xe3d201a514c506f1,0x72ba514c502f1727,0xc159ef3140b15c8e,0x2b8fd06f574ffb8d,0x73341979c5be07f] := by decide +kernel
theorem a27 : R 216 6 (p [0x3a900000,0x9351c04404004165,0x582eabbbd551baa7,0xefc47ee33f063840,0xe747a0000126a38c,0x904104d3fda303e3,0xb9e28be1f9e18dc5,0x1f7c19b800000206,0x51dba1c000076fe0,0x40b40400416e580e,0xed7767f2a27e4fbf,0xc98bd663e7495552,0x492c7973fc915752,0x5524aa8a2aea4945,0x159746914a469bc5,0x65d1a461b397604e,0x9107d75e69d95472,0x94e5a6567d11924a,0xa4a4514924943224,0x5149549289228a49,0x451548a5234be2a9,0x18c378aa462a9d95,0xe9f2cae5a6531393,0x7c46492a92925514,0x9258c8914525524a,0x28aa4524a248aa94,0x99b8aa461b1548c5,0x53b2a8e529cb1b94,0xc3fe88c65e0bf549]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 222 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x55554b6a,0x9b3aaa80f935f94d,0x5e534f55e6a96d52,0xdaaa80d595594b6a,0xa6d52daa5b01b8ba,0xa5b96b6a96c070ca,0x4b34794b6aa6c968,0xb94b6aa6e52d80f2,0x667ea37af29bd790,0xbd1b88c21c01ccdc,0xcbcb664ff331f317,0x30f3072ffd196cb6,0x5ee5bad96eb65b2e,0xf717f9d6cb9cb7eb,0x65b2d72cfad96eb6,0xe2f4bb7d2eba6999,0xd8c1fe9658e4aaaa,0xaaaa5b54afc07c95,0xbca55f2953aaf355,0x52daa5b54b603565,0x5652daa9b54b6a96,0xc06acaaca5b55360,0x371787e72d6c9653,0xe4b45fbf35536cb2,0x9701e4d965ebca6f,0x5f4d1b9cd964a3ca,0x1cb64fff327726f2,0x6725f257d196cb64,0x9e48e5bad96eb65b,0x7172dd6cb75b2d91,0xf91bc1796c8bdc5c,0x89d96ff21f2990bd,0x236e736596498483,0xe1e61e61f9f240fe,0x8fffa3efcc3faef9,0x8878576bb1efe536,0x4b5dfbf35da6e186,0x14dc29b25c3e96e1,0x4dc29b87e7ea2c79,0xfd2dc2e5e4b1df45,0x8eba2c73d7638e37,0xea319cae8de6746e,0x36e33198d78d3a6c,0x67d3632e31e30e2f,0xf04e2ee9b4d8b7a6,0xd37934dc17a6d369,0xbc9a6cb69bc98b38,0xaf96fe62ae29e238,0x3711cec4763399cc,0x8783199228e27e4b,0x13725897a2c49c47,0xd9622e21e20e1fe1,0xefe87792c961ce4b,0x2586f92d979325a6,0xd965b25a6c964b65,0x92d979325a6d965b,0x25a6d968b65e4c96,0x1ae19e18ecb2d85f,0x85b92c2bd1614e8b,0x9f4584ba2c23c92,0x496984383fb2c8cc,0x860ee0de9b0674d8,0x2fb9782b82782381,0xfa6d3606e9b4d817,0xa6cb69b4da6f269b,0x2da6f26e5e5b0270,0x1f01700f25bdc969,0x803d2d9646783249] := by decide +kernel
theorem a1 : Q 8 [0x249245307a85,0x303c157fe24a148a,0x4542a18a248a4542,0xa18a2342668ae7a6,0x8ae00fd34d4f7477,0x259c392cb9c96bee,0x4b29f458b392c35d,0x7bd79e185c2bbe2b,0x5d75cff571e1856f,0xe1856de1f61861f6,0x1f61158ac562b4ef,0x46f3df37f3472df5,0xaf5a71e715f0cf0c,0x749249259f3458aa,0x5978563d28524a6b,0x1548a491aa2a914a,0x134d15c55230bccd,0x8614df45f259bb92,0xcb5c9647e4b1df45,0x85392d61cd57f345,0x345351161668aaee,0x68ba8afb375d5115,0x1d4537534d351351,0x34d34d351345669a,0x69a2b3618535d15c,0xf5cdbd1659e8b237,0x45ab7a2c75d1613e,0xaab3aaabeab8faaa,0xaeab8faaa9e034df,0x2a8ea7ea6f2a97a9,0x3a8faaaa8baaa80d,0x59559543d5507555,0x1ab2ab296d54ff0,0x1c32a7ba77ca5b55,0x39d37d35fdf9a67a,0x63aa97e96e95e034,0xa724a667f4b2c8df,0x88c925c7dc7d27dc,0x7dc7d25dc7de7dc7,0xd23d21dc7dc7e6dd,0xc7de7dc7edfd1fe6,0xdd36f3e8ee8df6fe,0x8ce8be8ae5b44f44,0x743f43751bfba8dd,0xbd96ff51c1b92dee,0x492aa17aa84eaaaa,0xaa0341f4179503e5,0x40754ffd52daa5b4,0xd9fbaa9b54b6033e,0xf55372d6d52daaa8,0xd595594b75b3e75,0x536035dca4b3df94,0xb6aa6c967af296d5,0x72f94b603c992a37,0xafa5ebc87c662324,0x94d9e7a6cf1d3677,0xe76e75e74e73e72e,0x9b4da6d375b4dd6c,0xe3d369b4de4ce1cd,0xfcb65b37736fada6,0xeb6e2e537f729bac,0xa65395ceda6d3249] := by decide +kernel
theorem a2 : Q 16 [0x1108844,0x221d08a542200451,0xb520110004000,0x1001285a1556c755,0x55d53cf54d9d527f,0xe467c4dc19c22110,0x88443a016954c1e0,0x11440b52011011,0x100880100126074,0x2aad7eaaa7aa78ea,0x993aa57fc8cb8978,0x2f805a30fe1100b4,0x5e611088058a2bd0,0xb013000001613599,0x7c0b4001b16a0000,0x5805a0016016855d,0x74b3e2abbf2d6fca,0x9fa0f9dff263fc93,0xbf240e24e0ae1b6a,0xfb416d4f682ed69f,0x69705b4784c17682,0xedc599d95c376b1f,0x82c37086c160b841,0x78affae7b43b3faa,0x3a9ba0b9db9af98b,0x95b93788f827a492,0x4963395525524a28,0xaa4524a28aa45293,0xd8aa455799a6c550,0x4d5677954be53af9,0x4c3e5267f463d962,0x2f2b37a45229148a,0x453078a1bd0b4924,0xa666765f6579caa9,0x31ba51441b4a290a,0x82c852e38a2b27b2,0x3a93a8fa079d39ab,0x98395792f8ff8c38,0x87883a28a28a28bb,0x6b1faac6e8a20b47,0xd45145d45545e6e8,0x2d5856fe17da8ba4,0xf96d8bcb67ee5b24,0xf88716f0e7037088,0x361d08a803a,0x451400003a1175,0xe68001d08bac4ea2,0xdbad52b187c0692e,0x33ef0197b80c91d,0x763de036170df02f] := by decide +kernel
theorem a3 : R 24 2 (p [0x11440,0x584da3d20110,0x221008845179844,0x228b7787402c16f1,0xe954136e76df0004,0x497bd1aaab3aa8,0x5eab6baa66ea947c,0x235e28e0ee110884,0x4221d08a54221144,0x9a402200080,0x20024bce95fd56,0xcf5557d542754cbd,0x528720f1a713f06f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 26 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x19e18e9b0b,0xf4d85b8878578538,0x4f84ba6d3611e9b4,0xd843a6cb69b4da6f,0x269b2da6f2621e5b,0x7f07706f06705f0,0x5704f04703f03702,0xf02701f01700f007]) = true := by decide +kernel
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
theorem a0 : R 0 7 (p [0x148,0xf0a47c8f00f7b57b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 7 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0xc04100100117b06,0xf7000418af7249b4] := by decide +kernel
theorem a1 : Q 8 [0x3ee64e,0xadb61fe92496d820,0x3f768fc0787f1803,0xeddc00e8fc03ab5c] := by decide +kernel
theorem a2 : Q 16 [0x1a5ef032f60c9,0x12d2490100f22064] := by decide +kernel
theorem a3 : Q 24 [0x6486d80bec2,0xd600040425ee4916] := by decide +kernel
theorem a4 : Q 32 [0x1104,0x5e09e02080c105e,0x1fc603f813a03e37,0x60a3fdd80716b180] := by decide +kernel
theorem a5 : Q 40 [0xc401be,0xef760dc8393ab6d8,0x379017dcdb64eac3,0xfd2db249ddc803c1] := by decide +kernel
theorem a6 : Q 48 [0x40,0xac0c830322001880] := by decide +kernel
theorem a7 : Q 56 [0x92585ec1bdc17b,0x6f712426c8fd1fc] := by decide +kernel
theorem a8 : R 64 7 (p [0x17b,0x64bde065ec10600,0x2492407c1bdc97b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 71 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x8208,0xa0822820e00f041b,0xdc00f064920b20b2,0x208208a28200e28,0x20820820e8080382,0x2820a59280803800,0x8208228060a01041] := by decide +kernel
theorem a1 : Q 8 [0x1781380500,0x78c00203e02f3092,0x400b1059a00e4041,0x602283850410401,0xc1041065934b0180,0xcb0504180c070387,0x6083280202082082,0xe06020820830180,0xc80c145145041041] := by decide +kernel
theorem a2 : Q 16 [0x922,0x8a28a28851451400,0x820020804104033,0x208328208041040,0x66041041005ac24,0x5ac038002f0007c,0xbd84009c00b8bdc] := by decide +kernel
theorem a3 : Q 24 [0x3,0x700000800188e649,0x249ed91d30282283,0x813b7d81dba16b15,0x4040b6bb58a05145] := by decide +kernel
theorem a4 : Q 32 [0x20e07,0x60602101ba5824b2,0x180000d800001,0x80002582080df0c8,0x90586000040201] := by decide +kernel
theorem a5 : Q 40 [0x11c11419101f9,0x24eacf6cc91604c6,0x9229eb827b05939,0x81f8008a2c145492,0xca7ee1320fc52636,0xc1041c0c06499404,0x8609229ac1007059] := by decide +kernel
theorem a6 : Q 48 [0x27a06d77b40dae0,0xb24828beb1451451,0x453b782c92440a5a,0xf681007e06076047] := by decide +kernel
theorem a7 : Q 56 [0x24905820320a92,0xb5aca0a2deed62e1,0x450282ba71617b87,0x6f813f768edd036b] := by decide +kernel
theorem a8 : Q 64 [0x7727fa4925b6,0x483f83bedb606731,0x8a7b14914915b608,0x3783010403003819,0x410414f706f04fe2,0x8a0ce0be0af24905,0x9249259241649248,0x9ef0180c05792404,0x1045041045041041] := by decide +kernel
theorem a9 : Q 72 [0x208381,0x8102a24944928924,0x9449248180a04140,0x83f837dcf564b6c9] := by decide +kernel
theorem a10 : Q 80 [0x20a,0x7b820e0504fc0970,0x410470425e000010,0x600014108f1421c1,0x41041160a082083,0x1160a0820829ee0,0x8381410e08305041] := by decide +kernel
theorem a11 : Q 88 [0x1041,0x702b030131ed202,0x630703b0301041d8,0x1d81808287fb497b,0x72b7e076065ec10,0x50fd5bf03b0301d8,0x5c282b820820853e] := by decide +kernel
theorem a12 : Q 96 [0x820c0703,0x10bfda4bd83b038,0x2df032f60c924042,0xfc2dc1c0e0603b4c,0x2820820857e04180,0xe060045c0e076d86] := by decide +kernel
theorem a13 : Q 104 [0x1041c,0xe0703010cfda4bd,0x820838180867820e,0x66db0a08208218f,0x24b2482c92000802,0xc0820820e070301] := by decide +kernel
theorem a14 : Q 112 [0x170201db,0x6d810703b0301000,0x35f0b00a082730,0x410630080d718180,0xc0429c19c11410c7,0x41042bc107023bd,0xb0bb605f0410429f,0x6d2067ed2000e106] := by decide +kernel
theorem a15 : Q 120 [0x48b021,0xae09229eb8373059,0x4968638cc24561c3,0xd820820e060a0020,0x843f170381f58236,0xdb2b7820c0703011,0x450433c1f585f8b8,0x1c0fac33f6c16fb6] := by decide +kernel
theorem a16 : Q 128 [0x17038,0x1f5edb6d95be1ce8,0x64d2c9311cc9249a,0x59041070301041c0,0xc05258431c3dc245,0x61c664881dc13982,0x4927ae0d20b322d8,0x1318248a4827b059] := by decide +kernel
theorem a17 : Q 136 [0xf5fac514516014,0x53b7041070301041,0xc0c041041c0c0410,0x7030104107030104,0x1c0c0410703b0301] := by decide +kernel
theorem a18 : Q 144 [0x2820def6,0x5928924902924282,0xe1410765b5ec114,0x5f58a28a281453b7] := by decide +kernel
theorem a19 : Q 152 [0x208381808b04,0x82cc84828209dba0,0x55ad0281481141c0,0x9dbec2838104fdb6] := by decide +kernel
theorem a20 : Q 160 [0x12d6b5bbcad76,0xbc2a430d81041c0c] := by decide +kernel
theorem a21 : Q 168 [0x8040208f90000,0x3b01f8c0e9b5ed28,0xa4c24005682014a,0x20b0904ea000201] := by decide +kernel
theorem a22 : Q 176 [0x74c2e98,0x476e1dfbb076e1cf,0x6b01de1bf6b16b08,0x39c37f0000000] := by decide +kernel
theorem a23 : Q 184 [0x2145c,0x2ac50bb0b87725af,0x5ac5155ec5145147,0x628aad705c3b4a08,0x2a064028b24043fc,0x140a287b802f4c2] := by decide +kernel
theorem a24 : Q 192 [0xe98476e22fbb,0x76e00878b580,0x45c010702d635ad,0x1010f107d90a96] := by decide +kernel
theorem a25 : Q 200 [0x8328045c1,0x3c3bc4d7b028221e,0x1ce00220e1bf0550,0x1028000e9a000e9a] := by decide +kernel
theorem a26 : Q 208 [0x492c,0x900b24d00720c90c,0x854810b77d31d317,0xbf58297aed632b58] := by decide +kernel
theorem a27 : Q 216 [0x51c9f,0xc0118a23f0506724,0x104113f04fe23045,0xa0020c052704dc91,0x2f80820a4c10407c,0xf01d00000011f05f,0x449c03014982200,0x6d04020a7b893811,0xf0415d24b2d127e1,0x3291498db4a20403,0xa0a4f032820820,0x82931249049a00e4] := by decide +kernel
theorem a28 : Q 224 [0x17,0x70057c5bc59d03f8,0xa3ccc9d5b6c980ee,0x4ff4924b6c91678a,0x48855d0227e0ccc9,0x241d582db14f489f,0xe924925b720b38af,0x88e92496d8ab8a7e,0xdb09b98c53d8adb1,0x4914940048205ac2,0x8e27e13e78378127] := by decide +kernel
theorem a29 : Q 232 [0x81b8381c20c38,0xbf82082085249002,0xc044c0820804180,0x8981941041040208,0x438064808bb83010,0x4180820174104104,0x59c5dcc1f564b6c9] := by decide +kernel
theorem a30 : Q 240 [0x10491341a719f,0x8208b3020824e0,0x28228a2c14514506,0x504114492c920b26,0x803900000800c000,0x100820c04598,0x104104013419718f] := by decide +kernel
theorem a31 : Q 248 [0x5a00016800,0x847a000a2e,0x118005040a080000,0x18194508010018,0x4680040a08000001] := by decide +kernel
theorem a32 : Q 256 [0x3000107419f18f,0x436e101a7187d80d,0x7820e833e2fe0104,0x1045981041480a08,0x200a81408db8d782,0x36db6d8760106022,0x6041041008a01064] := by decide +kernel
theorem a33 : Q 264 [0x41044c082080,0x4104598104100820,0x898104104020822c,0xc08208041044c082,0x822820004104033,0x208280080d38cbe] := by decide +kernel
theorem a34 : Q 272 [0x85580,0xa0a145c2ac50b861,0x70ed0dfe15628516,0xc2e1da4965a24fc,0x26522931b6010411,0x30208206dc91bf26,0x664c435e4924ccd9] := by decide +kernel
theorem a35 : Q 280 [0x38e0dec41,0x4500a1f8a3038760,0x8e781c7186cade08,0x2083008f82085382,0x820a80c04104104,0x1040213e08812e96] := by decide +kernel
theorem a36 : Q 288 [0x820,0x8381808041808060,0x2080080200010410,0x7030104180e06020,0x8d7b06f620e78d7b] := by decide +kernel
theorem a37 : Q 296 [0x5008fb8f,0x780bf141c301b823,0xce3be365b05be041,0x603041410410410,0x41042be4d2c065c4,0x19810603075f0293,0x410650410603818,0xa00830100c04104,0x180e060208000800] := by decide +kernel
theorem a38 : Q 304 [0x410410,0x60b0504104104104,0x31e4d2a4c1960305,0x4180c1ffc0a4c10,0x41040208208a0c80,0x820820820e060208,0x7dc019702f600f,0x7818f17b800f3803,0xe2f600ef817fbdc] := by decide +kernel
theorem a39 : Q 312 [0x2490e72,0x3188087c4514217,0x13782c1ff920ebc9,0x2498106031421712,0xfd00017dc01a717b,0x83c0cf837b8080,0x57dc83c0678040f8,0x417b0481c1070301] := by decide +kernel
theorem a40 : Q 320 [0x121b70bd610410,0xe7a1aff580471c2f,0x585f71f7deb0483c,0x7bc2f585f71e7deb,0x483c77c0c000040,0xd7d8000021fc0,0x81681802c0d882d6] := by decide +kernel
theorem a41 : Q 328 [0x2,0x838404020820404,0x1c36185bc1041c00,0xc8c68f699448ac30,0x4104180c808af838,0x1941041941052429,0xf0e71984925394a5,0xb431c66122930f69,0x6843f19848ac3973] := by decide +kernel
theorem a42 : Q 336 [0xbd9178c2,0x5ec020e060228041,0x170381f5917ed889,0xf6d810489c038100,0x822e0403b6d80c24] := by decide +kernel
theorem a43 : Q 344 [0x205248,0x149240a485155ec5,0x145147628a46eaf6,0x28a28a3b140a2fae,0x21bf480237c85c85] := by decide +kernel
theorem a44 : Q 352 [0x2d6020,0x2d601c05ac0085ac,0x3ad76b00daed601] := by decide +kernel
theorem a45 : Q 360 [0x5b5eb58aa0,0x205154c1020542a4,0x2160a8109200016,0xb01056b00e008b58] := by decide +kernel
theorem a46 : R 368 1 0x496bd6b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (A (s a24) (s a25))) (A (s a26) (A (s a27) (s a28)))) (A (A (s a29) (A (s a30) (s a31))) (A (s a32) (A (s a33) (s a34))))) (A (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40)))) (A (A (s a41) (A (s a42) (s a43))) (A (s a44) (A (s a45) (s a46)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 369 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0xc00200006140,0x241040222a0110,0x2c00220000e1d800,0x2482180440440000,0x387600482405bb6d,0xb607026ec0838dc2,0xedb0ef6db6003820,0x8a3b070ec1c0e1d8,0x26ecb30703890450,0x52785c2acf6c3b1d,0xe1dedb0385c08380,0xe0e376db6d90485,0x521681c0074900a2] := by decide +kernel
theorem a1 : Q 8 [0x120a0c07007e28,0xf4a492407005c1,0x800f06486c050701,0x9c8a283391566283,0x105069250bc9029,0x2536c08385c08381,0x34ddb6c36c08386c,0x8209a68bb6db0ef,0x61ded90411c81492,0x896c0e070a0e0702,0x69b86db0b74d9249,0x2092c82482596416] := by decide +kernel
theorem a2 : Q 16 [0x20,0x820830104f609a08,0x33020e01f820e041,0x341013820820c920,0x3807e0c06480c062,0xc19c8a283391450,0x6020a0d77e9246ee,0x98209a680dc134d1,0x405e09a48a69a29a,0x69b8dc69a6820273,0x4d34d4924a020278,0x973ca594e5246a8b,0x9db6c0c0628a4c0e,0x76141c0ec69bb6d,0xb6db038507007f03,0x9fdfb1b802e6edb6] := by decide +kernel
theorem a3 : Q 24 [0x9018a48a48818,0xc8a4481c0474124,0x904904a2410c0ec0,0x8b81d81341371bb6,0xdb6db60057045c0e,0xc09a0e376d81076d,0xb6076045c0ec0d20,0xe017edb6db6c00ae,0xe1703b026838ddb,0x6041db013f6145c2,0x8b8d34d345db6023,0x8b85145145145176,0xc0ec09b81c09a09b,0x8ddb600fedb6c007] := by decide +kernel
theorem a4 : Q 32 [0x12451455031,0x455456280a51480e,0x1dc5007228035a28,0x341252280e1dc50,0x71401ad1401a9ce,0x4b6c0e071b85c6e0,0x339bb600fed9acfb,0x6c3bd810451d8381,0xc3b070ec13760703,0x85c2acc7605fc2ac,0xf0ef0ef61de1d8ed,0xd25818034b1494,0x52606702fc49651,0x4e600bc56c41389,0x4174501c06780c4a,0x2800f5b4939492c0,0xc4b149405263b02f,0xc491aa209cd104e2] := by decide +kernel
theorem a5 : Q 40 [0x1100000004f802d,0x4097005a00001610,0x5dfa00005803f816,0x80001dc0b4000000,0x11e810e007404006,0xe07fc284014005e0,0x30003304504d,0x345007704d345141,0x1314d01334534dc,0x6e14d599a68206f1,0x4d345356668a6874,0x74000c0e8013002,0x806f0e84c0040080,0x4d02027402600080,0x2a0206f4924104d2] := by decide +kernel
theorem a6 : Q 48 [0x8228ec1c3b065,0xc0e1d8328bb2cc18,0x1e0417f9660c0c55,0x9e81ec2acc559e1d,0xe1de1de1dac0ec0a,0xc0e04d04d371bb6c,0x3bdb6db61dadb005,0xb82b0381341171bb,0x6c3bc083b6db61da,0xd802dc1cb0381341,0x171bb6c3bc083b6d,0x815fb6053ad81d90,0xa0e345376d877810,0x76db2cd020820830,0x15c8281981070ec1,0x70a0a4c13410378,0x208208208293c0e5,0x8d070ee2dcad1601,0x9bb00fe2c03d34c9,0x4d01c3b914e548a4] := by decide +kernel
theorem a7 : Q 56 [0x2014,0x434c0f46b54a607e,0x2528082fd0490490,0x490890000000b520,0x110004022004a801,0x285a1704a0090201,0x9485c42a0880110,0x5ba4e80001000,0x2b4060015d201cc,0x2d02d0060402c000,0x20415e03a0202d0b,0x90b013f600e14020,0xe05382025860b602,0x7edb0381c0ac0838,0x134dd8d376d877b2,0xcf6c047db659ec3b] := by decide +kernel
theorem a8 : Q 64 [0x9249,0x7324492a94912514,0x50d8810419eb77bb,0x35248d521a6c2d24,0x3002e04582324929,0xd2c8cf77bb350c0d,0x35434d3418e80cf6,0xd8540e1720740c1f,0x5a190db6debb59a6,0x9a6a34d42c34d34d] := by decide +kernel
theorem a9 : Q 72 [0xc2e1801450,0x28a28145145028a0,0x6170c0e7141be28a,0x28a28a28a288c039,0xc514134020611e02,0xa20e141be28141c0,0x835c0036d8502a20,0xe145028381036036,0xd85070a28a0e076d,0x6f4fa7d334d069a6,0x831cd34d88c356ef,0x766a352354869b0b] := by decide +kernel
theorem a10 : Q 80 [0xb52011000402200,0x8004a1685c86c820,0x80a2c2d0a0514dc8,0x6005346d81de0500,0xa2c146d80145180,0xa2a436c28a2a2902,0x820c80e82e10104,0x10734bf0ccd29ea7,0x36df0cf6c28385c0,0xe818286b50d6e5b6] := by decide +kernel
theorem a11 : Q 88 [0x10411302,0x838878934d7a379,0x9c4820838198c789,0x34d78f799c481860,0x32efc0db2efc0005,0x1521b60051401454,0x9000000002d48044,0x200004004a1685] := by decide +kernel
theorem a12 : Q 96 [0xa39a61fa35aa53,0x3987e892493db243,0x2712492c17648648,0x20820822820c07b8,0x38878924d78f799c,0x4820f787324924f6,0xc92083de1249249e,0xd9398381ee2e1414,0x9e149899a49a49ac,0x1735934660000100,0xa39a251ad46d3389] := by decide +kernel
theorem a13 : Q 104 [0x104280924104,0x9d241047d2150828,0x428a000010010504,0x5d128954a6712002,0x100a087a251ad4c,0xd33894822e92087a,0x485cb0413482083a,0x81ff90d80208226,0x410710f1269af53,0x99c480001244bcf4,0x4aa5129b60920823,0x407b9cc9249a5924,0x10742492498db273] := by decide +kernel
theorem a14 : Q 112 [0xa045d090509,0x481409b8a04450b2,0x4014087a12081282,0x811142c892596410,0x41d2086415a904dd,0x24964103fd209219,0x56a42a8b2082690,0x4321b000004028e6,0x8946b54a67128240,0x240242a09042a080,0x4820978485412085] := by decide +kernel
theorem a15 : Q 120 [0xddeecd8,0x3034d869a69a6831,0xe219851f6c2e1567,0x81c2ec0e8183ebc6,0xedb6d827febb59a6,0x9b0d360a69a69a68,0xa147170b85c13f17,0x1ba0629a6e14d145,0x145145156628bc8a,0x2acc549041274904,0x10a82460a90411f4,0x9049208541229008,0x5402410150894105] := by decide +kernel
theorem a16 : Q 128 [0x361b020,0x5d81d03071bb6db6,0xaba49253055e24b,0x948d51242a885167,0x2851410410458282,0x14f0710f1269af00,0x7f3389041041c0cc,0x43c49a6bcfefcce2,0x41041d010a7c0410,0x710f1269af005f33,0x890301010a780894,0x4a61a007a6710f21,0x2290b8a4505936d8,0x1176041c6edb6db6] := by decide +kernel
theorem a17 : Q 136 [0x28a0c8992492c176,0x4660f70bb8a2c142,0xde08a2822c0af821,0x67319a49a49a49a7,0xb3599241540afc80,0xfec12413d9a482db,0x49000200502be11,0x28947b44a6d83fbd,0xb6045d81071bb6db,0x6d80600030000428,0xec00101440344244,0x229140a404107033,0x18f1269af1ef3389] := by decide +kernel
theorem a18 : Q 144 [0x41045,0x600718f1269af1e,0xf33898a44e33192f,0xf78c7091626ba70,0x2ac91cc31e085dc1,0x1418187249d59ed9,0x24107bc39924927b,0x6490410748085bc5,0xc63c49ac3c7bcce2,0x430e0039e0b39b8d,0x4d342ff010b7801,0x44d129868f699c63] := by decide +kernel
theorem a19 : Q 152 [0x215,0x291392387b81af34,0xc70904d060381060,0x21af0649c8208a2d,0xac51451776633493,0x62fe69ecd0d39a4a,0x15252270f709819f,0x34c70992407761a7,0x603240cf8268301,0x809a0c061a69a682,0xcfed8c840a065e2,0x90b8909242c1041c,0xcc63c49af37c7bc,0xce24104104506407,0x18f1269af1ef3389] := by decide +kernel
theorem a20 : Q 160 [0x69,0xbebdd9a09a29b8d3,0x5ffe69a0106e34d3,0x4d0f3a49241ef9d3,0xf3c497291514494,0x51068d3418f3946a,0x77c55dfae9e2e,0xfd022875c9d5dcd9,0x24940dac39e4eae9,0x6492524b01458638,0x4c3dc64d261203ae,0x1cf86871f06ff766,0x86dc104114106038,0xc78937578f79b789] := by decide +kernel
theorem a21 : Q 168 [0x124,0x82c9013182482207,0x34905b6092082082,0xc0413d826820c05,0xb0f8107081c104d0,0x404e082082087fe4,0x901c207060324060,0x310739418a283391,0x450450506834924a,0x21ff8904d653941,0xa5145ced39590208,0x2283010718f1269a,0xf1ef33893548a44a,0x41640fb82083a033,0x18f126b0f1ef3389,0x937720b2442481ef] := by decide +kernel
theorem a22 : Q 176 [0x6000381186cb09,0x7c0d1612bedb6c86,0xd849f2492091e492,0x222f04906e64eac,0x16d824c905905809,0x8c12413d9a482db0,0x4992411fc9015e78,0x2483492482db0499,0x2416404c609ec124,0xd2416d824891c511,0xf8a28a28a288dc44,0xe6334f66926926b6,0xcd2410445e010631,0x81072f3c10444e0c,0x4660830110f8209,0xa0885c1041041107,0xc924160b02be0fec,0x12413d9a482db049] := by decide +kernel
theorem a23 : Q 184 [0x901,0x424524504df14520,0x2083a03318f126b0,0xf1ef338904104506,0x20838c78934d780,0x7f99c4ec0ec09b81,0xd81d03c0838ddb6d,0xb6db613ba4925309,0xde24b94a28902d45,0x31428b3942a90152,0x2914137c534904ce,0x9291387b8db84826,0x384814511b80004a,0x268f68944a6d9a63] := by decide +kernel
theorem a24 : Q 192 [0x1041160a0e15,0x3e24d35eb9e67120,0x8208b050710f1269,0xaf1ef33891451451,0x45145145145042de,0x28a7cc66d0cd24d3,0xd9ac9a4ec43d818c,0x602a702ec290f0a7,0xf03a060859f1b852,0xfb6c28fdb6c28748,0x8977e7324d7492c,0x920007334d371a27,0xf9948a291416490b] := by decide +kernel
theorem a25 : Q 200 [0xd,0xa68327070b81c0e3,0x41341d89db6db66e,0x7b73c61469e2ec2b,0xa1f0b81c347071b8,0x67fb6db0b9c66e32,0xf0712327c0e18f83,0x862e2e0703811479,0xa0887f1b8dc30fdb,0x6d85141c29cc5c08,0x381c6edb0b85c29c,0xc11703a0781c2870,0x71b82ffb6db63198,0xf61460f85d85398b,0x81c2ff070bdf0bbf,0x6c2e7db0b7c5ae0e,0x16783a25e0e24e78,0x58e2bfc0e07022b7,0x13f8220fd6bc2afd,0xb6c4e041045828a0,0xe31e24d271ef3389] := by decide +kernel
theorem a26 : Q 208 [0xc3cf1e3ec28eff,0xb85c0e8183871f8,0x6cfb618fedb0edc5,0x630281d7834514d,0x398a22714d146bfb,0x6c3a71451cf8a28a,0x3171451451458e06,0x140398cc51457fb1,0x8f031ec01785d802,0xf0b81c397c37fdb0,0xd1f6db0bfc18c039,0x8a28e5c1071a2f73,0x411bb826304d1c7e,0x349171a35f14d34d,0x443f8dc69a68221,0x7c6e3718cc780e1c,0xbb0ade7c2e070df,0xc1db0cff6db0bbc6,0xee498f0dbc1c0e1b,0x38386be2e0703811,0x4b9a08d5f1b8ddb6] := by decide +kernel
theorem a27 : Q 216 [0x4207c1480f011,0xffc060a2830183f7,0x14511b8a28208e9c,0xc64924b49c08e7b6,0x5924e64934b24edb,0x22ed81c0e376db6,0x3e71e78a29a0e1b,0xb83eb3466e2dfc28,0xf7f0bb0a3c7c2e07,0xcc1f58ddf0fbf6c,0x32fdb6c2d7c3e71e,0xf81761477f85c0e8,0x1838dc36fd87afb6,0xd859e00006000000,0x141464e00100a07,0x5e00000153e1d82c,0xfd8000a070e0002,0x8c9db9e28a28a307] := by decide +kernel
theorem a28 : Q 224 [0x92480,0xc060301428263049,0x49358609ec16761,0x450410412038a633,0x4914914f62b2293b,0xa0820823ff1475e,0x6b0c5245b98ac8a4,0xed847e08208240f1,0x4e6494c5245a4564,0x52410411648417c6,0x3c7b358789cce241,0x4116483f7c63cc9,0xac3c4e3de241041d,0x506420b8320fdf1,0x8f126b0f138f7990,0x4104182c14114107,0x10f126d0f1ef3389] := by decide +kernel
theorem a29 : Q 232 [0x820,0x90de10bc1c73c492,0x6bd4e6712090be1c,0xc9249a59241041c0,0xc1718f126938f799,0xc4820838198c7893,0x4d7ae799c4820838,0x19887981ec0f35e3,0xde67303f6170a430,0x70b81d03071b884f,0xb620fedb0ede4901,0x90131824827b3586,0xb20932480c4098c,0x124164d61827b049] := by decide +kernel
theorem a30 : Q 240 [0x410,0x70331cf1249af539,0x9c4820838182e31e,0x24d271ef33890410,0x703318f1269af5cf,0x3389db0b8521f838,0x5c0e8183ebc6e22b,0xedb113f6d888fb49,0x7b1e793ab2696490,0x4107032f7878f892,0x49d4e67120838198,0x77f8924d7ae799c4,0x820e065ec1c43fcc,0xf6079af5399cc0f] := by decide +kernel
theorem a31 : Q 248 [0x1b023602e,0x7604d071bb6db6d,0xb6d20a3e727564dc,0xd9241041c0cbde1e,0xfe249275cf338992,0x416480fec1241b99,0xa482db049db002b8,0xb81d81341c6edb6d,0xb020838198c78934,0x9c7bcce241041c0c,0xc63c49a6bc7bcce2,0x7618102e0740c1c6,0xe233ec3d7db6c45f] := by decide +kernel
theorem a32 : Q 256 [0xdb0a08208216f1,0x4c66b0c52453d8ac,0x8a4c920b24901318,0x24827b37560b6c12,0x4516f628a28a2fac,0xc66926921cd8bf9a,0x7b349920b20b0131,0x824827b34905b609,0x37bbd8a28a2facc6,0x692691fcd24d3d9a,0x4820838198878934,0xd7ae799c48208381,0x98878934d7a9cce2,0x70d8102e0740c137,0xfbf6c477db6c46f] := by decide +kernel
theorem a33 : Q 264 [0x924b946,0xa484be928a249095,0xd241df31a88d06e1,0x70b8c6008852578a,0x28a28a2a028a2927,0xd72924a61f7c4912,0xdd20ef98d4494510,0xa28a29a0dc2e1737,0x3c0a852578a28145,0x14514540514585a4,0x92530f5e2484be92,0xefd44a16851da885,0x145174c2ed10a18f,0x885145828a2a1458,0x938a68a6e170b8c7,0x852538a49f145145,0x161628a28a28a28a,0x28a497170b85c3b7,0x172eff093c5e9aef,0xf0a48f1451451451,0x625e28bc8a2c49c5] := by decide +kernel
theorem a34 : Q 272 [0x68a3,0xb860e7e149ce293,0x3c51451452638a28,0xa28a28a28a2c2d13,0x7d22738a28268208,0x71c1c4df59e44d74,0x2ec2933f0b85c087,0x1c1db6db2efe16b0,0xbc8bb0a4c7c2e170,0x21bf076db6d977f0,0xbd8525fe17615662,0xe17021b7076db6c0,0x449125f0318c069e,0x5d8539e1703a060,0xe370fbf6c3d7db6c,0x3b706e0318c444a7] := by decide +kernel
theorem a35 : Q 280 [0x838,0x182e31e24d271ef3,0x389150322709df09,0x87b34c709041c0cc,0x34fc49a6bd73cce2,0x4104180c14580820,0x83a278666cb3f305,0xf36df0cc9249a593,0x9920602137f6ec64,0xbbf5df8030b86dd8,0xc4df1432e28a28a2,0xc2c5145145150145,0x161668185c3075c0,0xa8526b8145161628,0xa28a28a80a28a4bf] := by decide +kernel
theorem a36 : Q 288 [0x9489c3dc6630c131,0xc26440c4c164131e,0x61827b0490a105c0,0x144d1ed12986990,0x4c7205be405020c4,0xc1318248ac304f60,0xb2a0fdc289a65129,0x868f6098d248d492,0x46a892137a9344a4,0x522510a851529138,0x4f78c9787b34c709] := by decide +kernel
theorem a37 : Q 296 [0x6a1108,0xa2514903ee0820e8,0xcc63c49ac3c7bcc,0xe262ddc42c884903,0xde69bebdd9a09a29,0xb8d35ffe6a008376,0x35634d0f3edb022e,0xc0838d5b6db2da00,0xe20a3ec85c2acf02,0x5d81d03056356db,0x2db04fc104107033,0x18f1269af1ef3389] := by decide +kernel
theorem a38 : Q 304 [0x41070331cf30fd,0x87e6bd4e6730fc10,0x4106030180c14104,0x11410410708f326b,0x49f5399cc8000180,0x81500851,0x76c01c0e140381c0,0xe18d0369b6040381,0xc28070381031b86d,0x36c283a614e62838,0x1c0e376d89d36d85,0x70385141c0e075a,0xf6dad9b02083818b,0x18f1269af1ef3389] := by decide +kernel
theorem a39 : Q 312 [0x36c85441c3b48,0x12878cb2d8a2e0a1,0xe69b0d34d06834d4,0x1259209201202c15,0x4db6141c2e0740c1,0xf5a1adc86b76db02,0x838182e31e24d27,0x1ef3389041070333,0x5bf1269af5cf3389,0x410703335bf1269,0xaf5399c4ec85c29c,0xc102e0740c158dc5,0x75b627fecb6c447] := by decide +kernel
theorem a40 : Q 320 [0x4923524914fd,0x24005bb48a5eb768,0xa7e52729b94bca4e,0x6c011bc9b0d3418e,0x8de4d356e76d85c0,0xac0a098251f171bb,0x6db6db61da091a02,0x451f08269249228b,0xa40a3e50f0028fb6,0xc28141140c13070e,0xc128b8180436c13f] := by decide +kernel
theorem a41 : Q 328 [0xb6d815b0208b,0x8ddb6db6d8760000,0x16a402200100002,0x250b428000005a,0x9008800201100400,0x250b42e4362a3a02,0xa080a28b0b428145,0x804124925002a38,0x288c929f931b28f,0x9292497324492a94,0x51251450d8810419,0xe92dda4920144537] := by decide +kernel
theorem a42 : Q 336 [0x1241,0x2091492882450590,0x4824504824454054,0x84152482070ed056,0xa415a92c82b52088,0xa92070ed056a415a,0x920adc86c0820830,0x580e041041041042,0x9f8878934d780cf9,0x9c4c9a580cb01828,0x20c06680307020ca,0x3b7c3924acca63b0,0x2f8ed90082089810,0x41c43c49a6bcd67c,0xce24000002d48044,0x100004004a1685] := by decide +kernel
theorem a43 : Q 344 [0x4900d601a8,0x92a85c418b00d45b,0x24dbde49293a5664,0xa4db6b6d815b0208,0xb8ddb61dedb6db61,0xd8000005a9008800,0x20000800942d0a00,0x16a4022000804,0x4044400250b42e41,0x441008290b4055b6,0xc0ac0a09822e376d,0xb6db61ded8022818,0x260e1d8202010d82,0xae16511070ed2412] := by decide +kernel
theorem a44 : Q 352 [0x200200244009,0x10122ba7100055f0,0x924eae36c8cc949,0x24b99224954a2892,0x8a286c40820cf480,0x40e8180904824504,0x1221643603600401,0x401888aae89526f5,0xab4db04900001401,0x81222a7a2552894d,0xb04948aae122a780,0xb0294052610cd241,0x4d0413050041924,0x505914902be0fec1,0x2418c79a482db049] := by decide +kernel
theorem a45 : Q 360 [0x3,0x995bc0004791b8d0,0x4d342ce48b852b39,0xa010019014732492,0x49a591760622b388,0xc924a74b3b406507,0x3a00f0a23349175,0x62922d22b3249340,0x6033020a14121824,0x8249ac3069059934,0xb0196033020c060f,0xdf02930410411d88,0xc92566531dd23b64,0xe62314d0981408c0,0xa02600a0e1de0491,0x98b85145598a0a4c,0x5145598a28ab3145] := by decide +kernel
theorem a46 : Q 368 [0x208220,0xa0820e21e24d35ea,0x7338914abf06418f,0x647fd81e494e960,0x7b03d47ff159cd40,0x100245234ade1309,0x440010445002454,0xf8102c205861c15d,0xcaef8d1700505fc1,0x8a08b02ee56f24,0x9d5d2c9208208304,0x1410410410410b7e,0x21e24d693ea73389] := by decide +kernel
theorem a47 : Q 376 [0x9209,0x241231048a012082,0x412282445422420a,0xb0e800000114,0x11912482c822b,0xfa482b720ad41142,0xa4b20826920ad415,0xb90d8000880a2c3a,0x251ad4cd33894114,0x822102c38085cb20,0x826814115fd0413c,0x86c0104113020820,0xe21e24d35ea73389] := by decide +kernel
theorem a48 : Q 384 [0x1251932b,0x8db248cc0a2e0011,0x45d8114b1e233493,0x4a66d26b269321aa,0x492434d511364858,0x44000016a4022004,0x4400008009065d0a,0x16a40220008,0x200250b42e414,0x40208290b4050082,0x8981041c43c49af,0x37d4e67120000804,0x144344a35aa53389] := by decide +kernel
theorem a49 : Q 392 [0x895492dd828d3039,0x7fe48a485e7492a9,0x2e648920544944ac,0x4ac3620412ef9a94,0x6029031601a0644,0xaa34d8083248097d,0xcbde0c06179e42ef,0x8268301809a0975e,0x30d2e7c34d85a86,0xa894491a0a488324,0x2c051971cb7eba74,0x28a216dc5acb5e49,0x4e964924058b5e58,0xf34b4e59fdde0597] := by decide +kernel
theorem a50 : Q 400 [0xc2,0xd60c6e4eae930792,0x4a08a4114118df76,0x9185c209a4118bd0,0x4627dda1bb30f80a,0x326571b3038cc902,0x8b8500b02ed8530b,0x88cd24d82b9b49a5,0xff34936440c511b1,0x20820833e434052,0x402400ba0136020a,0x90b41106a4aa4954,0x6eee249181d24929,0xbb88beeb94b9460f,0xf5c4b949434bff17,0x297314514469a5ef] := by decide +kernel
theorem a51 : Q 408 [0x19dc04400,0x65f00016800c4e1b,0xf459f337c02e30f8,0x6dd02cba0020667c,0x65f30b963cd14020,0x8204c0820e86be24,0xd82bea736f1321a0,0x292012005d009a81,0x101521680352a924,0xb99224954a289205,0x450d88104cae09a0,0xc80e04180995f034,0x1111064858002518,0x8241193c241191c,0x25d3a1174e01a63f] := by decide +kernel
theorem a52 : Q 416 [0x88000327877d0,0xa8b8e00000000088,0xc8ebbf48b7e298,0xfd77e816dd0267f2,0x756c5764924cff0d,0x186ecd4950100104,0x884b108048875c40,0x19bc109cae299dc,0xc6e1cf05af080011,0x395f008800cce0,0x16800c5e1c745a7] := by decide +kernel
theorem a53 : Q 424 [0x125,0xeb492353a48d3e90,0x8d1e6a7153fff76,0x91a9029f9b85469a,0x69f14d04d5c8b8d4,0x1334d028205370a6,0x9a6e34559c29b88a,0x7bc50a008157a72,0x14dcd2e3a605452f,0xe9a1d334d3479a1c,0x5acd140342669ab3,0x34d402379081a69a,0x1e74120f7f4d4451,0xa2acd24829c949d2] := by decide +kernel
theorem a54 : Q 432 [0xd414402084503ee8,0x327e05d34128f380,0x91abc209a492491a,0xdc479d87e6a761fd,0x2c3f61f804104498,0x1041c43c49ad27d4,0xe671380b82b58a01,0xabc4649a7c9a4940,0x23090d8d34d345] := by decide +kernel
theorem a55 : Q 440 [0x815e782,0x826cf0081180083,0x8260a40c41304180,0x9b1c5052609a09af,0xc104104104149a04,0x10410602b9050310,0x4f020e1d82282933,0x4103782082082082,0x93c0e58d070ee2dc,0xe5b98b726ed840f1,0x6e74db29a0387724,0x5395245202082202,0x680084e029307608,0x2130084d00410ff,0x80102a22a0293494,0x826802082260410,0x7475f1269af5399c,0x4a04105022e00820,0xe11e24d35ea71399] := by decide +kernel
theorem a56 : Q 448 [0x8727871f38b8293,0x80c160301988229c,0x3c1989bdc4703a49,0x26064c0db680691c,0x1d2501367a740680,0x6914b029d45288aa,0xf102c06c379845f1,0x5bb1b9d238384110,0x12f3c468209a4820,0x9ac6ff37b846ef11,0x3a049b7c3ae87400,0xc0e801300286c70,0xe805d00201340887,0xc3aeb0dc075d0018,0x1d00260050d7e1d0,0xe800800101340885,0xc104dce083b404db,0xe8021380a4c10802,0x1305004110789249,0x92680390136782,0x4833327560b6c124,0x480414586d790111,0x8248349a482db049] := by decide +kernel
theorem a57 : Q 456 [0x10482a,0x86d710580b7bc124,0x1a4d2416d824c121,0xd1e4920274f04905,0x8ae4eac16d824820,0x9d3c107404139f83,0x11982802e82802e,0x8281041124026803,0x901fd8248349a482,0xdb049001d1c00002,0x737393891d1c1d4c,0xd6ad129b64920139,0x788fc2f3e92496d9,0x248074738b9cfc47,0x4924b6c939b9cbc5,0x4e2e28300a28a0c,0x1710451446e6fffd,0x9b49a49a49adb349] := by decide +kernel
theorem a58 : Q 464 [0x1b6008a06098,0x38760a0161821b09,0xdc00b28883876920,0xa208800001d48220,0x20000411012137,0xad0141401088888a,0xa099d0c0514e1e0,0x4a268f69b689449,0xa6308800001d4822,0x222220001044048,0x4beb0440440003a9,0x442200444000444,0x8809095d6c0a00e,0x810c8e436127ac36] := by decide +kernel
theorem a59 : Q 472 [0x8208981041c43c,0x49a6bd4e671282ef,0xcd01002a027f4000,0x1034d171a2e41440,0x2010521680a01041,0x13020838878935a4,0xfa9cce256c0ec0ac,0xe0504f0208b8766,0xedb61dedb6db6c3b] := by decide +kernel
theorem a60 : Q 480 [0x2cde,0x7d84623c0fae06c2,0x84f1f3f028f8e08b,0xb6c78fdb6db0ec10,0x83827bf24478f6e0,0xe070ec134f5e2e07,0x26827a7c6e3567b,0x61dec3bc2971b4d0,0xeee0e181c09a09a0,0x8bb13b6276db0ef6,0xcb3a1f662bb15c61,0x4f3e36142796051e,0x5c1171b8f1fb6db6,0xd876083fc13c39df,0xc1c49ddf0387609a,0x13170381341363e3,0x71ab3c76fd8ecfb0,0xef0a3c639ed81041,0xc28c0820e345db6c,0x4edb639ed85c2f20,0x9d7c1c13071b85db,0x6db6c28705c8e08a,0x3b070ec1c0e1df27,0x57d81c0e24114149,0xe170ab3db0ef61de] := by decide +kernel
theorem a61 : Q 488 [0x985053bb8,0x4c4000a0ffe00,0x5c881fb000098a,0xfae0009814eeee3,0x701302a7428a2acd,0x8c0c01231a0820e,0x4039a75741108229,0x3ff808862349029,0x47df485c3b411fd,0xd041314fa049d7cf,0xde30a80005172473,0x411482282192411f,0x1d04797c86c808c0,0x7e7401141171a28,0x3413df822304d14d,0x34914d07df14d341,0x363e370a6accd341,0x35fe370a6acc514d] := by decide +kernel
theorem a62 : Q 496 [0x208a08743269,0x649240885711d0c9,0xa59240209fbc9275,0x74b2480410409810,0x41c43c49a4ea7338,0x95b6c0ad81c08b8d,0xc84fdb6db6c3b410,0x3e12008b8f7e0a11,0xd07e69e1c55822fb,0xa817c3614279605,0x4c141ba0bcf7f90,0x4fb6c77fdb6db0ed,0x6087ec81f40b81b0,0xa13cb0282608b8dc,0x7b7db203f6db6c3b] := by decide +kernel
theorem a63 : Q 504 [0x1639ed,0x861410b0282609ab,0xc5c6e43bedb6437e,0xdb6d876010411302,0x838878934d78f79,0x9c48041044145041,0x708f12693a9cce2,0x402082260410708f,0x1269af4cf3389d88,0x7b6141c8570704c1,0x2b3e37219f6d90bf,0xb6db0ec490092680,0x3901218248349b43,0x5904912402442c0,0x4860920b26d0c1a4,0x1240004006065151,0xffd50d12a6699349] := by decide +kernel
theorem a64 : Q 512 [0x13414540f93ab2,0x666c920104104444,0x7a21c1041c817c49,0x24e99e671224804d,0x7203fb04906666,0x920b6c1256d802dd,0x607026822e376d87,0x7b6db6c3b0082089,0x81041c43c49a4ea7,0x33895b0c08581413,0x45c6e43fed901fb,0x6db61d8041044145,0x410708f12693a9c,0xce24020822604107,0x8f1269af4cf3389] := by decide +kernel
theorem a65 : Q 520 [0xa2e0,0x28058b8517642388,0xcd24d4579bab3693,0x49070a2c165070bb,0x228b0dae83f119a,0x49a49a5336935912,0x10516227e404460,0x920d26920b6c1242,0x23f01402f0a28b90,0x6e233493514e6926,0xd26920e443c16507,0x604516227c541788,0xcd24d24d24da4d64,0x2082260410710f1,0x269af4cf3389586c,0x858141304537209,0xf6d912fb6db61dad,0x811b0581c09a08b8,0xddb61dedb6db6c3b] := by decide +kernel
theorem a66 : Q 528 [0x6062,0x8c92620f1b646605,0xa32517e4c6c664e,0x1418a32492636c8c,0xc0185180345140a2,0x8a28145140a80a28,0x519a013411413338,0x228c127ca3d8545b,0xe0082667045db6db,0x6c3047f6170a3004,0x132f822edb6db6c2,0x480493401c80c35c,0x1241a4dd582db049] := by decide +kernel
theorem a67 : Q 536 [0x2,0x48048b404860920b,0x26b0c1a41256db02,0xb2c0a045c6edb6db,0x6c3b000005400000,0xe000800c02c2a0,0x145c0104104134,0x1c2e07020e828,0x2082010418081800,0x70b81c083a0a0820,0x820820820e041d6e,0xd81c083818282080,0xa32518ec978d8cc9] := by decide +kernel
theorem a68 : Q 544 [0x1008607217d2,0x412480208828a082,0xe11e24d275399c4,0x804113020838f3f8,0x934d7a6799c4ac73,0xd808c6079f036142,0x7960504c1171b904,0xfb6c80fdb6db0ed0,0x21903904e92412,0x402010c81c80f490,0x4925b642a20e1da4,0x84b092012690121,0x8248349ac3059049] := by decide +kernel
theorem a69 : Q 552 [0x41041d68208,0x3b030514534dc6df,0x4365b239f646fa08,0xa28b1c01857fb1c,0xf6d2028d705233f0,0xc3615b95df233c50,0x50abc0411010c0e4,0x27a482490aeb6c02,0x430390ce92092] := by decide +kernel
theorem a70 : Q 560 [0x342151c2acf0b,0x8014508514508514,0x60e96db6901150c1,0x3d8141043617f88c,0x5140a0a181405ef8,0x47b0a2822a18f8e0,0xe1d8286410d85dfb,0xb85141150c79707,0xec1432190d85ce8,0xf714502828029174,0x121e2dfc2a3bf0a2,0x822a18260e1d8290,0x7411fe821b0b5f23,0xdd1df85141150c13,0x70ec1410c86c2cf] := by decide +kernel
theorem a71 : Q 568 [0x1,0x6816ba060402c000,0x204ede03a02182c9,0x5fd81c81141c7674,0xe4ab8210d6ec165,0xb253cd172c2a51f0,0xb00a88a28a2b15c5,0x1501525e92c8ec04,0x6304a381b0a13cb6,0x55a0e3724ff6c93,0x7db6d87623145341,0x5006e11edb0385c,0xe49f8286b72d924,0xfa0df06fc2ed81c2,0xe0724dc1435bb2d9,0x23f83bdc6092f02e,0xc29cf0b81d03071b,0x924fb648fedb6d03] := by decide +kernel
theorem a72 : Q 576 [0x2db45a,0x5b6818100b00018,0x1e5c0740405a3058,0x68e2db45ae818100,0xb0000813c780e818,0xb460b0cfc0012fe,0x2c000b0787003a,0x2000740099f4997,0x3371682c0c97704,0x2c000204efe03a0,0x263d261c5a305865,0xe1d003a03a028777,0x100e80400814,0x8c9f25fd2ef85c0,0xe141c3b4303fc143,0x643618fa1ad045a0,0x1c480410703b0301,0x402c005ba00b800,0x9808016816ac3b4b,0x7a59c02c0a10a317] := by decide +kernel
theorem a73 : Q 584 [0x168013ae230016,0x583df801d0300,0x3a004f3a4ef8ddc,0x5b6818100b000081,0x3db80e81800b2c36,0xfc9d7d81c9c7141c,0x3b43041c1c821b0d,0x9d0d6829cf241168,0x8223041c9c7c0c,0x402c16016001700,0x1300d005a05ab0ed,0x37e9b7010428d7c3,0xaeb0dc3ae800c0e8,0x1300287a70e805d,0x2026811abedb2,0x4dc81c9af042486,0xb565b269c2200000,0x3cfab51011000811,0x4ea200d3d2145] := by decide +kernel
theorem a74 : Q 592 [0x6c73d808,0xc60a0f03614260e1,0x1a070391ce6ffdb1,0xb937fb6d92dfb61d,0x3edb13b237c13982,0x2314761311820bc3,0xb09a81c105e09823,0xb17607029ffc4829,0xf7171bdf6c3b1566,0x3b4dbed8778763b4,0xb3e1de1d805dad0f,0x160b00b000b802,0xc02c037780801680,0x2e47380821473e00,0x2c00016000580,0x740c000e8080e5,0xd3ae9ef145140390,0x501c783400234f7,0xed2044000007d756,0xe20220000009d440,0x1c3a428a2db45a0b,0x1680302016000303,0xe380e8180082c37f] := by decide +kernel
theorem a75 : Q 600 [0x300000054002,0x2814d342c0275f28,0xbd44e125fc79e0dc,0x284c21422f85ca1f,0x50b849d71601454b,0xb8a28f1c01511451,0x4514dc284c21421f,0x868051421451451d,0xf802a228a28a2ed8,0x5141150c13070ec1,0x4104361dbe0881b0,0xa2e0703b6db6db61,0x45c0e053df938fb6,0xdb00880040880880,0x88013507a81d02f9,0x4ea200ebd234d] := by decide +kernel
theorem a76 : Q 608 [0x482290452,0x8bfd69211c209af5,0xa09049e741267fd6,0x917580513a41f9ab,0xd78029df4cba43c2,0x4947e943feb4906e,0x104fd682093ce824,0xc7fad20eb28dd42e,0x905e6faf0053be98,0x747f8b6d16803020,0x1600010282701d03,0x10587de9728245,0x207c2492294502b4,0x2403082300010f9c,0x23dd72924a640bab,0x714806928fe28dd5,0xa8a50540bc60a3df,0x881628a8ef16816b,0xa060402c00020501,0xe03a0202d182c3d7] := by decide +kernel
theorem a77 : Q 616 [0x24910a2c1640486,0xb20926d0c13d824,0xc924514af810602a,0x24ce3e09cc124124,0x92983482ccd2c80c,0xb0192488e2e0a97c,0x1118249253069059,0x901960330a0c0629,0x3f0293041498208e,0xc46492b3247748ed,0x9934b01981060314,0x8f81498208208ed4,0xe492b3298ee663b,0x6649245810640458,0x2c8088c164164d61,0x83482ca494ae8552,0x7a8a47428b10a2c4,0x28a70f4ff98d9649,0x2496182fcf680cc0] := by decide +kernel
theorem a78 : Q 624 [0x492202c410324841,0x704860d20926b0c1,0x6412649109141fb8,0x1649012182c8249a,0xc3069049920b1253,0x3826305904935860,0x9209ed2a92055512,0x40c49c40c894cf24,0xa239692498194e56,0x5248155455243f79,0x2206440cc6511cac,0x924c0ca72d20820c,0x4480ca72f041207,0xe39e249693ea7338,0x9041060828a08a08,0x20820901f08f1269,0x3a9cce241041820a,0x8208208208fff28,0x3f126b49f4cf3389] := by decide +kernel
theorem a79 : Q 632 [0x36c28385c0e53f82,0x86b72db0b40b4018,0x100b00008143380e,0x8180082c427db0a0,0xe170394ee0a1add9,0x6d85a05a00c08058,0x40a17c0740405,0xa305883fb0041c28,0xa01070200086db0a,0x81703a060ed9249,0x251442c31c263309,0x35870f628a29b853,0x9fa0282f6d94be28,0xaa6f405058a85145] := by decide +kernel
theorem a80 : Q 640 [0x2abfb,0x411680082083b030,0x1045a01d68041041,0xd818082aa7145341,0x401f59a30aa9fc28,0x385c0e1983eb55be,0x557a1adcb6d954ea,0x9fc2aa3c1c2e0740,0xc1435bb2a5f2db6d,0x85547e070b81d030,0x76db681e1b600817,0x3950f94ffb653be,0xdb6818a2aa1c1050] := by decide +kernel
theorem a81 : Q 648 [0x4028e68946,0xb54a6713a2a9c9d5,0x92c5764907032f60,0xe54fe24927315f33,0x89041c0c072a3f34,0xdda6e53d33cf17cd,0x371453414abf07d6,0x6d85070b81d0307,0xd6abfd6a1adcb6db,0x6141c2e0740c1435,0xbb5b96d82afc0da4] := by decide +kernel
theorem a82 : Q 656 [0x5a05a,0xc0805800040a1b,0xc0740405a30589ff,0xb6c28141150c1307,0xec135ba190436c4,0x47c2f6145e4ab3f5,0x74924837b8a27249,0x29d2c9385ec287c9,0x563934924837b8a1,0x7249269649008243,0x7073a1934b249208,0xd085e73249269649] := by decide +kernel
theorem a83 : Q 664 [0x6d802,0x2a18260e1d828041,0xd88dfb6408b9020,0xa0221b2c00bd8088,0xfbd84a3f44a56ba2,0x54cc92410887bdc5,0x1b9249333649d902,0x2e4082809b658016,0x8168030201600010,0x287f01d010010588,0xcfb6008a86098387,0x60a08043622f8b40,0xb4018100b0000814,0x3b80e8180082c507] := by decide +kernel
theorem a84 : Q 672 [0xdc86c2a02,0xa080a2927d0a0517,0x21b202e405405161,0x685028a0125c52af,0xe448f5ca5ca567fa,0xe25ca4a1a8af8b94,0xb98a246288d355ce,0x95ae958feb897292,0x86a29e2e52e61a9d,0x46288d355bf0482a,0x889f10580b7bc124,0x1a4d2416d8248b40,0xb4018100b0000814,0x4b80e8080082c477] := by decide +kernel
theorem a85 : Q 680 [0x44000016a4022,0x44401101110009,0x12bd0a0000016a40,0x22000804440024af,0x742e494084464814,0x4a42d214dd9cae80,0x46e170b9cae80a88,0xa2a42abbc5145370,0xb85d06f405445145,0x1521596e28a28030,0xb86022155de0442b,0x2dc5145145145405,0x145c4dc84c2a04a7] := by decide +kernel
theorem a86 : Q 688 [0x5a00,0x1000220059f802d,0x4b370177e8000002,0xd580b40597816a59,0x3805800b028010b0,0xb413714dd8540508,0xfe33ba028a2a028a,0x2931d01511454054,0x721963f9058baeff,0x21b2c3f20b071504,0x5161685028a6e43,0x6337a02a02a028a4,0xbf42814508808800,0x752088088888002,0x2204404896eb4c94,0x8124222a2515fe85] := by decide +kernel
theorem a87 : Q 696 [0x25,0x18016ed04104b574,0x904b2f9bb00d587a,0x51eed61465a7ac9c,0x55839a30a8672ba0,0x4e700e708002820e,0x880028c01680,0x280022005ab80,0x8816a5a7800137d0,0x8c2200000b520110,0x2220000b5201226,0xba14dd85405093e7,0x2b8a82028a2933d0,0x15114506fa02a396,0x8eb3c11030a083b6] := by decide +kernel
theorem a88 : Q 704 [0x92497324,0x492a963224514a28,0xa1b1020adbc0a050,0xa894b6744a99a1,0x99a49bb0c67f4054,0x451455af8a851451,0x45170b86c28a28a2,0x8a28a28a2e3248a2,0x14552031305b6e08,0xccd95f82c1704672,0x492696030188505a,0x5e08cc1199a53069,0x5b6e000946020b7,0x6820904b570904b3,0xf9bb00d58fa51add,0xac28cb4f59b8ab17] := by decide +kernel
theorem a89 : R 712 5 (p [0x94ce0289a3d,0xa65129870c690fdd,0x292271986384e61c,0x3da4aa49546eee24,0x9231d2482537712e,0x1d25b3a377712491,0x7e92402537712dfd,0x2492e648925528a2,0x4528a286c4082b77]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (A (s a34) (s a35))) (A (s a36) (A (s a37) (s a38)))) (A (A (s a39) (A (s a40) (s a41))) (A (s a42) (A (s a43) (s a44))))))) (A (A (A (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49)))) (A (A (s a50) (A (s a51) (s a52))) (A (s a53) (A (s a54) (s a55))))) (A (A (A (s a56) (s a57)) (A (s a58) (A (s a59) (s a60)))) (A (A (s a61) (A (s a62) (s a63))) (A (s a64) (A (s a65) (s a66)))))) (A (A (A (A (s a67) (s a68)) (A (s a69) (A (s a70) (s a71)))) (A (A (s a72) (A (s a73) (s a74))) (A (s a75) (A (s a76) (s a77))))) (A (A (A (s a78) (A (s a79) (s a80))) (A (s a81) (A (s a82) (s a83)))) (A (A (s a84) (A (s a85) (s a86))) (A (s a87) (A (s a88) (s a89))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 717 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0xd,0x4548d35240517235,0x5c29a2e345c8dc28,0xba9c90a03f14542e,0x285c45150a28a28b,0x311502c51453758d,0x8b4f80ff5d4dd46a,0x1b02a3a8a6ebaea2,0xbec0d751aa235475,0xd75d46baa400ac00,0xe800001b8089a280,0xc2acc000009200,0x202a58800b145002,0xf0036000027168b8,0x6c0000058b56158,0x7c02e006c001b01,0xb1400a18542282d6,0x201685007c103b04,0x34580928238500fc,0x5d50191450180fa,0xa28a001c5428a928,0x52290ba12e929249,0x29856b300bce5549,0x42945106d28a43ec,0x1642855249202280,0x3c126720c003c9ec,0x80c07d9083ec9ec0,0x603eaac155c84d34,0x1f64268ae4268acd] := by decide +kernel
theorem a1 : Q 8 [0x124912b9480df0,0x5033c4942a150a51,0x44a18542a18a7a8d,0x15a84d345669a004,0x422114490002d202,0xb8000451005a9008,0x8088080451012a00,0x41142805800b0016,0x2d02d1700980002c,0x5a05ab017c0b406c,0x6c04002c1601601,0x6a10a100b42813c0,0x41108228221202b8,0x15258502fa492092,0x4a431290a1524924,0x80ae895cc1409f12,0x50a4a150c5128522,0xa18629ea50a2f350,0x9a68ae7aa1803f54,0x269b24922920b140,0x23c52451482c80a4,0xd4c458a6314164c6,0x4c52495495492589,0xb145424524a14a36,0x924808f055090836,0x9209242a42a09042,0xa4a151b4920239a2,0xc2504d42a14929ac,0x8506d42a150a84d1,0x5a85284d34572141,0xb86c32141b909a2b] := by decide +kernel
theorem a2 : Q 16 [0xb057059ee9d,0xb34514d158a2839b,0xd39345c29a28b8f7,0xb5c282bc514516de,0xe28a7b1451451451,0x45145198a29228ba,0x83bf0a0e7c7b170a,0xdfc2835f122833c,0xd14f7b59e2e17031,0xc527619f53de05f8,0xba8ba8a4ea0a7141,0x1e29ec50438a7b14,0x9140ce2922803e49,0x3d90f721a2c04953,0x99261418f245228a,0x4064040ff228a480,0x787b96f79240702,0xfc18093399ecf451,0x5cf41f5560b79e83,0xeaae406033d07d90,0xfa09f14507d908a2,0x83ec841f41f6020e,0xa0c06020c80c041d,0x75072ae03ee04180,0xe6c19aea0c041f64,0x8410512b94942ade,0xe94057829e250c2a,0x150eb6b750cf542a,0x150c209f4a28942a,0x19ea867aa1d75d75,0x92404bcf65bdc114,0x11e0c06493d9e830,0x180c84d34560aae4,0x20aacd1582ab9ec8,0x7d34d06020fa0820,0x8385043e040ff956,0xdbdf0208381cab0,0x72ac1f556077c0fa,0x69b81f4d159b9566,0x8af03957957956ab] := by decide +kernel
theorem a3 : Q 24 [0x92417036c924070a,0xd6611f0507019203,0x190fa107064208a,0xfb3d064208a0c07,0xdf5555554078845e,0x5087841e55555615,0x556acaabcc07ccbe,0x81de555e62b15caa,0xca03b87a512b12a8,0x59154919268a4914,0x94c0603248a015e2,0x92493d93b6a2b011,0x6032039b539914d1,0x48a251580c064491,0x8a4145cb0b85171a,0x2e585c28bb5c90ba,0x8baa17142e228b48,0xa2e11c5145988a81,0x608a28a48a2813c5,0x1649053419f14922,0x93d93d9203fc1145,0x7d82a03de03ea90c,0x80c064514927b25b,0xde406032024a9cc9,0x21b1491480c06451,0x49249ec9db34580e,0x6d4e649345248a40,0x4bc060322806f8a4] := by decide +kernel
theorem a4 : Q 32 [0x24535514,0x8948a45155150750,0x6293372246c8aa48,0x83aa9000bf808808,0x8011011035b4f800,0xb000002be00000cc,0xb50005a000006c0,0xda0002bd00fc05d,0xc5a036006c04c00b,0x7859c5a1b2404c06,0xc00d80980b50ab80,0xd86c02c06d420360,0x360376853c04006c,0x6d42036b5053a08,0xa08a088411411085,0xa7d24b50af855d24,0x9219a8106d241470,0x944a429245145145,0x176d0a7aa14745e6,0xf345105a3ea28a21,0xb45545e6e82d5841,0x3f0bee415c90d160,0x32a98c0427f24985,0x59c53192298a9058,0xa628516029353106,0x49409bc905c0fb0,0x6084be4f6480e15,0x849c23e0a4e00fdc,0xcb832416029390fa,0x117064208a087052,0x731f708e0c8450dc,0x864308320268ba61,0x424e0e0603018084,0x3e030103f8301c23,0xc14504504107d041] := by decide +kernel
theorem a5 : Q 40 [0x92552a925,0x8c91548a552a9251,0x45522954aa01a564,0xa954a4cdc55230d8,0xaa462a9d492a9549,0x2c648aa452a95492,0x8a2a914aa5500d2b,0x254aa5266e2a9186,0xc5523154e8208aa4,0x80c0414a206020e0,0x669502acd2a05590,0x1cdc80e6c190d868,0x3018a829d062a0a7,0x524aa5524b1922a9,0x14aa5524a28aa452,0xa954034ac952a949,0x9b8aa461b1548c55,0x3a80680680692c0c,0x1a7500c074a01a8,0x525010cbc01a7562,0x807831e807006934,0xa28600d06c0614f9,0x817f006ad80341b8,0xa18954945a455246,0x4a603832f24520b2,0x21879015218a051,0xe48a292420820838,0x50c7e0430fa50637,0x81041c0e05555e94,0x15557a3c0fb8dc0f,0xaab05be9415557a3,0xc0fa69a2b37d379c,0xe972af4b9560349,0x2a954928648aa452,0xa954928a2a914aa5,0x500d43254aa40ccd,0xc55233590a462a9d] := by decide +kernel
theorem a6 : Q 48 [0x1962b,0x2c414035b4c4156e,0xc0e17022e0760690,0x7059f6db6db2c52c,0x510efa01a42e5ca5,0x8a01a53069e62ad5,0xa01a514c506d62b,0x1812f58ab4070506,0xbcc502f10ebcc450,0xe7ae52e56291a2ce,0x502d42a14a290a0d,0xae5629630559871c,0x37f3940b5cae67aa,0x186833e728272141,0xb492a95492c64562,0xa914aa5524a28aa4,0x52a954034ac952a9,0x49ec552269b1548c,0x553a92885052464c,0x2867e452252022c0,0x7d8a48a490adb03b,0x2965882806b6988,0x2ad14dc2d20eccb8,0xbb0b85241d867d41,0x376bb6c2bdb6db61,0x5a161145c29a2e42,0xe1561746f6b8d142,0xbe28a28bc67145a4,0x5156628a28a28a28,0xa28a28cc51491451,0x567808fb50dbe143,0x5fa9170ab3c2869f,0x13ac268a19fd48b8,0x527619f5a7065c5d,0x45d456293a855c5a,0x45c5f8ab3093847c,0x5a45598a0c714914,0xbe2922807d66017] := by decide +kernel
theorem a7 : Q 56 [0x7fc5c0,0x4c0011ab3000142,0x600098a2aceddf6e,0xf85a70d30dbbe121,0x8ac94924aa55201c,0x91548a4954aa5203,0xfe2a914aa5528a2a,0x914034ac952b058a,0xa462a9d524c2871e,0x28928958955203fd,0xb22a9232451480c,0x80a0d4e6280f7885,0x1629399394925cac,0x529876b30dfce502,0xd25cac520fb8ba72,0x816b958a514e504d,0x72b98835cc167282,0x739413492a95492c,0x648aa452a954928a,0x2a914aa5523ce1dd,0x2b027e9548aa9499,0xb8aa4550f7c362a8,0x26a9315043ceb140,0x3485d3156ae52c50,0xd29836f3156a850,0xd2866b3141b58ac,0x604dd6305077cc50,0x2e62805eb1490ba6,0x2e877d5ab94b1403,0x4a60d7cc55aa1403,0x4a298a0dac5633d1,0x695680e0a0e798a0,0x5cc506c5170b8517,0x1a2ec2ace21408e2,0xea744285bc514516,0xbea17114506fc42,0xe228a28a2cc4541b] := by decide +kernel
theorem a8 : Q 64 [0x6c05741d,0x85140a0e040b581b,0xa2314924a62d228,0x83c564526d76b341,0xa89a69a68155a1d4,0x7a887f591eb4ea20,0x7d447a926885cd14,0xd14d1441e68a6aa2,0x8cf515f66ea207d4,0x5375355d51345669,0xa69a69aa9a89a2b3,0x4d345668ac566fa6,0x9a2b159a2b15a449,0x3233db2333193b0b,0x85e41c2acc5c2838,0x1341db614c62924b,0x4c53d8ac8a331494,0x91a9049729285c16,0x291392387b8cc275,0x31c2524107fd6594,0x21cb77c35ca65bbc,0x5265bbc014000000,0x7fd6180caddeadd,0xe986a956ef443149] := by decide +kernel
theorem a9 : Q 72 [0x1,0xa101774c464c8e96,0x46649228d8124c8e,0x96466232474fa668,0x34d352c3fdb1f,0x591eb4ea237d467a,0x8cf519a00000e117,0x92494e964664806e,0x1139a0102324929d,0x2c8cc9c051138049,0x24929d2c8cc6611a,0x100800942d016426,0x48e531984ea33848,0x9249a442ec88c9] := by decide +kernel
theorem a10 : Q 80 [0x1,0x19253a4964664804,0x93492db1988c9041,0x818232301c09a340,0x4004004020e11e27,0x524939b786789b43,0xab43da1cd375d424,0x284b5356ba887f5d,0x75d758a9a9193534,0xdd751278a3024991,0xd2c8cc4648405dd3,0x119323a59199248e,0x9f4cd06800d34d4b,0xff6c7d647ad3a89,0x1f519ea33d466000,0x1348044001200,0x4008a168d5546ac,0x8d5a5511fc223249] := by decide +kernel
theorem a11 : Q 88 [0x635660,0x5441c2acc5028381,0x61b0a27f14924a,0x62ccc5645198a480,0x5a9220220008,0x20025c8a2aa4a,0xa53569559e447e93,0xb6156785045141c0,0xec289dc5c0be05ca,0x62e8fc5cfb8a3317,0x2e28a30a68488d8,0xbb6147800514dc0,0x7ea5334666d26e25,0xcd199a3300122324,0x9a59199208b4022d,0x10410760603850,0xf8478924a7a9cce2,0x451188c514d13f8a,0x68a8de70a2314d13,0xb8a6a370b857de48,0x51378a2674851451,0x2fa1451451452454,0xb145144afb04f6c,0x2a20e14dc28209a0,0x889f6db6c288c524,0x9698b48ac8a33149] := by decide +kernel
theorem a12 : Q 96 [0x20e1478,0x205441c8d080030a,0xa31467a94c5a4564,0x5198a33342145140,0xa91a2ef48d351a69,0xa69b15352321a69a,0x69a03628a281734e,0x29a2e7345be69a69,0xa68b5cd34d34d34d,0x46434d24d3452e00,0x48b3c9269644649,0xa2cf345345345143,0x9a28ab309e69c5e8,0xf9b687cd38a688bc,0xd5734e8e6c58e69a,0x69a69a6aa6a39b15,0xf9a69a6e6cd54db5,0xb9a4334db5be6cd1,0x5be6c201b14d01b1,0x4d140a908c53455e,0x68a9d234d34d3453,0xe8d34d34d34d3456,0x6a44134d34d34d14,0xb9a05141001b5804,0x464eac9a59199385,0x598151070a28141c,0xdac0200d85118a4,0x9248b48ac8a33149] := by decide +kernel
theorem a13 : Q 104 [0x6,0x18f8c5cd1879a2e3,0x740c5469313d49d4,0x9d6defab3a8cf525,0x2496410c1d208687,0x384c35c8dc645261,0x20000002d1500000,0x183ac0608944aa,0x1a8da651cc524000,0x60e2e00260008,0xd00014001314559a,0x14264a8e195c31b8,0x5984e62b245a05a0,0xc08098000408bfc,0x98080086c2f7c7,0x9f89309af1a7164,0x9240002181c2ff49,0x494261328723719,0x1487094924a617bc,0x497294512514428a,0x28a4c4fd69fa7bf5,0x91598fd240208070,0x200090bd97159d6e,0xee2d228cc5198a33] := by decide +kernel
theorem a14 : Q 112 [0x6,0x68d3c68e6814006,0xe818a29a69a30f34,0xd59924ea4ea4eb1b,0xd59d467a92920867,0xe92c9439cb8fc35c,0xa6322dc7e5c7c002,0x80000067e02c0019,0x5c7d5c7d14d528e6,0x9916e3e00000cfc0,0x17001300009a3400,0x13028145098a2ace,0xe3f71f86570c6e13,0x9c2c8aee3e2c4337,0x24924f6c90c9276d,0xb0bb6070c9c118fe,0x376c290c5249358a,0x7b15914914949215,0xa0e17be15668519,0xb8b85c283864f85c,0x8c5f6c2922924d0,0xc53d8ac8a4314934,0x65e2e170b864e2ac,0xf1ba0629a6e14d18,0x78a28a28ab314515,0x6628ab326264b4c5,0x76f715b22b218ac9] := by decide +kernel
theorem a15 : Q 120 [0xddc01b7,0x80067f810ff80980,0xc08d7c01ab8086,0x9e061b0c9c6ce732,0x4924d6047a596492,0x4000600e0ff8386b,0xf850468fb6d85245,0x249a18b1b1591486,0x292924902821aba0,0xa09d05041396af8,0x4ca6131b78984800,0x772000000035,0x740820108944aa51,0x29b6ad5f89000000,0x1abe04003000046c,0xc009ed0358264a8,0xe18dc24c2db86d5e,0xfb2761469e08c7c1,0xcc9249a59249d851,0xa382092492636c9c,0xc9c00000d3c68e08,0xc5f124924d2c9cc9] := by decide +kernel
theorem a16 : Q 128 [0x22000,0x140000c10e3d28,0xd14d46d328e62920,0x2200000033f17000,0x304ca6514d5299,0x4731590000000302,0x204028e68944,0xa29aa53389492592,0x86410c1e1ce130d,0x7237191498480000,0x28000032f08944a2,0x546d328e6492004c,0xa000060870e9,0x46a56a3699473149,0xcfc5c00000,0xc1329952b51b4ca3,0x98ac80130004c002,0xe006000006590dfd,0x12a56a3699433149] := by decide +kernel
theorem a17 : Q 136 [0x924b2086ee964,0x10c82b60efe13099,0x4c64526129659043,0x6f48219056c1dbc2,0x61ae4ce322930990,0x77f241dbc90d160b,0x141b3a90c8a283af,0x8a283a716298c428,0xb20e7d6d9022e376,0xdb6d85fe290c5275,0x358b1b1591491494,0x9259043974821905,0x6c39c261ae531914,0x9848b40b4018100b,0x811af80e8080,0x82c2f7c44789309,0x4f1a716492400021,0x81c35f4904942613,0x187298c8a4384808,0x8000010000033708,0x944a255299473249] := by decide +kernel
theorem a18 : Q 144 [0x49,0x124927b1fbb26325,0x2585492492808a83,0x8a131870f7098c9a,0x6384ed85418385c2,0xacc5c28381341b5e,0xd85318a492d314f6,0x28fbc564525246a5,0x349249729285c16,0x29139ab87b84c675,0x31c26d76b351b0b3,0x4d350a6da1e27a8f,0xff591ea7bd47cfa9,0x8f524d1fb9a29a29,0xa28fbcd14dcd8a33,0xd457d9ba8f9f514d,0xd4d15eb09a2b34d3,0x4d34df4d84d158ac,0xd34562b345669a2b,0x159a2b158f7e0914,0x1c7a1228a2521b14,0x56292286c8ac8a88,0x21b141bfa1248a28,0x3d79228a0f3e4362,0x9cc409aa1a6c83c7] := by decide +kernel
theorem a19 : Q 152 [0x124929a2481,0xc4274a13098c396f,0x78c8a4384a492531,0x7e220ba5ca46a9c,0xa4b98a2e45145598,0xa493eb4fd03bfac8,0xac87e92972921502,0x94207c89c69c3dc6,0x4531c27607617038,0xd041db6c298c5275,0x358a40714f62b229,0x32492022901c180e,0x6e7327b2030180fb,0x219ec0603eaae487,0xd34d07d909a683e9,0xa2b07df62249699e,0xd921b24edb617038,0x1c6edb0a4315924d,0x629ec56456456524,0x85428385ef8559a1,0x45141c0ec2b22b24,0xb4c53d8ac8a43159] := by decide +kernel
theorem a20 : Q 160 [0x4924808a4,0x5f06039b9cc9ec80,0xc0603ec867bec060,0x2ab921f4d3643e9a,0x683e9a2b07df747b,0x2c2ec0e04d076d85,0x22b8a4ea6b16dee2,0xb22e19c52524b949,0x4070bde249405290,0x89f098c396f78c8a,0x3384ec0c0c1d30b8,0x5071a083b6c447c2,0x98c5275698a43f14,0xf62b229292494c44,0x7892e528a2485510,0xa28a29313f657e9e,0xfd645663f4992490,0x11487e0c07371672,0x7b26b0180fb2190d,0xdc0e03243e9a683,0xec84d34d84360fa0,0xfbe90df6d81141c4,0x2fc0e21383b1b883,0xfb61486293a9ac50,0x438ac8a48a4a4854,0xe217a41105d4261,0x318700ff19148709] := by decide +kernel
theorem a21 : Q 168 [0xd49,0x1b88ffd304118f92,0xbc92493db2332494,0xe09a6927c13492e2,0x9a69a477341c69a0,0x91bf02891e63d49d,0x49d49d4f7ab3a920,0x121c006800d23f91,0xdc0008ce1128944a,0x251ed323331a4925,0x1237c44675ca4b2,0x9ca48d5b681e249f,0x4f7e93eb6df7fbf4,0x95902905198ccc8f,0xc04bc64531c65249,0x29a24815198cc61c,0xb7bc64531c676070,0x385070381c6edb61,0x4c62b3a9ac50478a,0xc8ac8acec0ec2e07,0x1a083b614c6293a9,0xac522f8a7b159149] := by decide +kernel
theorem a22 : Q 176 [0x40e267a492501d03,0x89291384c61c3dc6,0x4531c252e524a729,0x29426bc2634e1ee,0x32290e1208303041,0x410410499e0e070,0x381c0cc43c4e19eb,0xa17c7bcce276d813,0x7607131c1056db12,0xfc5318a4ea6b14f6,0x2b229229292494d1,0x240e263a41426132,0x870f71914c709492,0x4a625fc497294510,0x4d2154e50a28a293,0x13f5a7e9efd64566,0x3f494903892e1249,0x24896f01d0381121,0xd684c2630e1ee322,0x98e129246a154261,0x30987b8cda1cc709] := by decide +kernel
theorem a23 : Q 184 [0xd452728fa34a2f8,0xd34d34dc6941f1a6,0x93bf1a50f31ea4eb,0xabd4f7ab3a93a929,0x2cd2494370bde24a,0x1a9030984cd5c3dc,0x64666384c3629129,0x14273c40c4c13d82,0x482dbd4c60920930,0xd8a252284ff88189,0x832304f60b6f5318,0x24824a49253141e2,0x4b94a2892154e50a,0x28a29313f647e9ef,0xd6d8acc7e930d8a6,0x91427fc40c4c1918,0x27b049efa98c1241,0x2524929d3277c491,0x39d286c49436234d,0x34d26264c8f367bc,0xd937f366324948d0,0x924924a1668a6c26,0x48e1ee3309d46709] := by decide +kernel
theorem a24 : Q 192 [0x1249298ab,0xf125ca5145ca42a9,0xca1451452627eb4f,0xd3dfac8acc7e9292,0x40e2a7a4924912de,0x3a071284c2630e1,0xee32298e1291a855,0xaaf2271a70f719b,0x4398e12912dd2b5a,0x42a5199138547977,0x787bdd98e136b04d,0x36f76b04d2a78a68,0xa69a09a6edd98f52,0x7529feac3d4f7ab3,0xa932492151c1b439,0x4fc180e6e0ce4f67,0xa1b80c0648437203,0x180fb21d751ffc8,0x7dd7507dd4560fbe,0x94dd228ba4924a2c,0xc492270987b8cc31,0x824c261a6a345dd3,0x29793233db233249] := by decide +kernel
theorem a25 : Q 200 [0x1d148,0xa451031304f60920,0xb6c531824824820c,0xd02a06b020e8182,0x9a0e041809b0104,0x1041c5bfc4e3d924,0xe6de19e2616de1a5,0xaf80c04b4f2167e1,0xa59714180c2c3830,0x12bfc34d04d23796,0x3cc64925773d924b,0x6db6492924960528,0x961d241119e1309,0x87b84c6defdc2524,0x928095fe24b9c928,0xa2e76d8989fa56ff,0x49f5b6fb31fa4c3d,0xcb7bc92038aee0c0,0x498339ecf4515cf4,0x1f55656f9ec80c06,0x7b21f413e28a0fb2,0x114507d15f60fa0f,0xbe959d24929a2481,0x4a130994387b8c8a,0x6384ed81c6e071a6,0xedb62afec298c527,0x5358a7b159149149] := by decide +kernel
theorem a26 : Q 208 [0x10410,0x6020825f704d0603,0x810717bc10602082,0x838c789c5e7d49c,0xbfcce25249298bd,0xf125ca5145ca5cc5,0x17228a28a4c4fded,0xbfa0b7f591598fd2,0x649ecb7bc808a5e7,0x6039b8339efb3d9,0x180cf643ecf67a0,0xaae7a0aae7b21f4d,0x341f64269a0fa68a,0xc1f41f7d2efa4940,0x4b3eb249290141c4,0xa130f70984c6de31,0xc252c94e5251285d,0x791396f784c6de31,0xc25234d2cba51248,0xb9f3028381171e44,0xe1ee13098dbd4c70,0x94928a2490a9284c,0x261ee131b63331c2,0x524b029289251b71,0xb70f7098dbc638db] := by decide +kernel
theorem a27 : Q 216 [0x1b2cf6170,0xa6e14104d048ffb6,0xdb616262924b4c5b,0x7b8ac8a331490464,0xe09a6470718fc1c0,0xe31b82698bc5c0e0,0x4d04b0f8dc691df6,0xc42fc62721924926,0xb0639ed964925249,0x28a248550984c61c,0x3dc66d0e6384a491,0xa6e30f92d33d92c8,0xcc934d34130b9b85,0x34198dc6983cc7a9,0x3a9af53dea4eacea,0x4a49038bee924972,0x940740e25213098c,0x387b8c8a6384a42a,0x53948150c0f2271a,0x72def1914c7094b9,0x4924a28928942ffc,0x89cb7bc26338c709] := by decide +kernel
theorem a28 : Q 224 [0xdb0a0ec,0xe376d85318a4ea6,0xb14f62b229229208,0x268b81041041c0e0,0x60a0e6718f3269af,0x1ef33993739b7cc6,0x63c4314dae6cf363,0xe318a43c6314d7e4,0x339e318a6b73578b,0x85c2e313e199a9c6,0x660fc58f17762923,0xc524d3e6973479a1,0xc514514524533f99,0xdccde2922999c524,0x532f995cc9fb6141,0xc0e37614c6293a9a,0xc53d8ac8a48a4a49,0x2530bde2452e528a,0x24a2885145598a49,0x3eb4fd3dfac8acc7,0xe929234d317a4a04,0x92e5244b79a04487,0x52272870987b8cea,0x6384a490b9205251,0x98cc69c3dc64531c,0x641041041345c0e0,0x70b81c083a1a0e21,0xe2713ad0f1ef3389] := by decide +kernel
theorem a29 : Q 232 [0x1,0xb6071d7c5c0e31be,0x70c9c1c49fc6edb,0xa4314924d629ec5,0x64524524f3e79707,0x1e3c1c09e1f1c9cd,0xef81c0e04efe6170,0x4b4fad78eefb6c6b,0xf39924926b06fd2c,0xb249209a76f041c7,0x67070208381c75fc,0xcc757c63c4926bc,0x7bcce276db0b85c2,0xe370209d3f0209d1,0xf0209cfc5318a4ea,0xc314914f62b22926,0x9cdf0a72fc2e14e4,0xf8d34b2e69a69a2e,0x38f8b8e2e2e3879c,0x1cdfe28a28a6b731,0x92c32490679ed964,0x924d04d070b85145,0x37bec28a6926af31,0x9a49a49a7b359349,0xdb0a08381c6edb0a,0x63149d4d629ec524,0x564524104d070381,0x41070208331bbf1,0x8f126b0f6b3f3389] := by decide +kernel
theorem a30 : Q 240 [0x209fdcf3,0xf8d39b8b8d41f9a6,0x9a6825afc6e34d34,0x141be34d417e34dc,0xe63d49d757a93a9e,0xf5675271fbc1c0e3,0xcb838e6e6e070381,0x3239a0a09f1a81fc,0x6edb1b7cc6492492,0xef3db2c92483902,0xe0e041c80f041041,0x7033201f10f1269,0xaf1ef3389c0cc2e0,0x7038d04d076db6d8,0x53678a4ea6b141ce,0x29ffc564524fee7e,0xf07038f1e0e3978b,0x81c0e04c7e6827e7,0xc6e376d8dae6c724,0x924d67dfb9b2c924,0x8269f5c1c0838f9e,0x820c070331f1f18,0xf1269af1ef3389d8,0x1db0a0e07038ddb6,0x3dfe14862b249ac5,0x3d8ac8ac8ac8269e,0xdc1071ebc1041070,0x38f0f8197b071e9f,0x18f1249af1ef3389] := by decide +kernel
theorem a31 : Q 248 [0x92494c8ef,0x892e523544941607,0x10a28a2924fad3f6,0xe7eb22b19fa4e356,0x7b0ab3c2e170b812,0x8f83b6db0a8bf149,0x25a62d22b228cc52,0x4546f8b85c2e3df8,0xb9666e818a69b853,0x4514514514515662,0x8ab324925a62ba45,0x6c8ace62b245428a,0x69a8a2fb6145db23,0x9c514514514d89eb,0xdc734666dbdcdc4b,0x9a33346691a0a48d,0xf2512e4927b64664,0xed85c0e376db614c,0x6293a9ac53d8ac8a,0x48a48a8d74678a29,0xa8c714d1453517e2,0x9a29a2e15f78a1f8,0x545b8a8af1451451,0x514e28a28a28a28a,0x48a28a89f3626897,0x34534534c61b1511,0xe68b1315661330f8,0xa5bf36d0e52f318a,0x433495e68ad10e87,0xf43ba1bcd34d22b9,0xa6334d37d36d6e86,0x742f9a4334c668ac,0xdb5b9a4334c66926,0x334566a15d09e847] := by decide +kernel
theorem a32 : Q 256 [0x24901c2f706031,0x7220c180c060301,0x80c14515662924aa,0xda6ab3d8acc6ab65,0x564a48d4928925ca,0x4896f34522728709,0x87b8cea638482125,0x146613323f355f09,0x14c709469a28a09a,0x836b34146b93ab2,0x4f6c8cc9c2acf0bb,0xab3c2e17036b341,0xdb6d854678a49248,0xa7b1591466292924,0x6a4a0694054492e5,0x2490782e81c52273,0x570987b8cea6384a,0x4925323fe24a0692,0x3de681c490a2c428,0xa28a4c4c924567b1,0x5b22b318ac9c6acd,0xbb0ab3c2e170252,0x7076db61518e2924,0xb4c5b98ac8a33149] := by decide +kernel
theorem a33 : Q 264 [0x6c83,0xfdb6c08283c08293,0x7c0829271626298c,0xd618a48a7b159149,0x4117bed81c0e045,0x818381c0e0450507,0xb6176d8989becc62,0xbd0bbecf6fb65f64,0x800e38780000125e,0x48fa041493a89a,0x2530d128f69914c6,0x9038e0e824924896,0xe2e4821b42613287,0xf71914870900000,0x409cfd1ce6ff000,0x13091fc0805c701,0x10d898992492c3,0x7b9ed964666346c,0x5145145103130646,0x9ec167531824824,0x820ec2f7c0e07038,0x1c0a0f0381d03045,0x145598b81d8925f6,0xd31598df67b7db2f,0xb2649ebb24045377,0x83272ec85ff90180,0xc07d891790180c96,0xb7cd9a683ecb5b9a,0x683ecb5b83e8290f] := by decide +kernel
theorem a34 : Q 272 [0x6a55cd,0x14d14d1529e68a6e,0x6c559ea2becdd61d,0x453753457ac26f26,0x9a69a69be9b09a2b,0xe4d37d3457c9a2b3,0x4d84366fa68ac563,0xdfdb6045d81c9470,0x71bb0a63149d4d62,0x9ec5645245252492,0x9a240e4a3a50984c,0x61c3dc64531c2520,0x71c7d24924fe020a,0xe0492f91387b8c3,0x84c64531c2524928,0x9d3e24b94a28928,0xa2db62627e9efd61,0xfacbecc7e929038e,0x2e924927f010526f,0x248fc89c6630e13,0xf6298e129240a49,0xb92496d198cc91c,0x3dc64531c6524928,0x9d1e2492c0a45cf,0x8a28a2d8989b2c93,0x77707f9ec6663249] := by decide +kernel
theorem a35 : Q 280 [0x1b03,0x81c28381c0e346c2,0x88c5675358b48ac8,0xac8acec0ec2e071a,0x8235b96c3614c62,0x93a9ac54af8b8471,0x59149924901152be,0xc07373993d90180,0xc07d90c57d80c055,0x7243e9a683ec8553,0x4d07d9083e83ecba,0x3db0b81c0e376d85,0x218acea6b14f62b2,0x2b22b292494070bd,0xd44940528cc6630e,0x1ee32290e3290249,0x2694abb384f276c2,0xa0c102e15662e141,0xc09a08d80d6edb0b,0x84f14925a62d22a5,0x3c564525246a5030,0x925ca4a17058a44e,0x6ae1ee1319d4c709] := by decide +kernel
theorem a36 : Q 288 [0x249253261e24b9,0x4a28928a2a851451,0x4989fad3f4f7eb22,0xb31fa4a40e4bba49,0x24896f01d0389426,0x131870f71914c709,0x4824544a21544bfc,0xc87c69ca63368711,0xc250450b5a1524a3,0x314712df2eef29dd,0x88e1268269b7bb58,0x26a5dc534534d046,0xb4d371a68dbb11ea,0x4ea967d7aefad3ab,0x3a93249225bc1b43,0xa59c180e6e0ce4f6,0x2a1b80c064843720,0x30180fb21d7510f8,0x3ec855d7507d82b0,0x7d07df4a6e320525,0x198ccc8fca632288,0xe3292494d1240a8c,0xc6630e5319144719] := by decide +kernel
theorem a37 : Q 296 [0x2811,0x81426bc2379c288c,0x5043c2e13c534e62,0x9ab0b85c2bef242e,0xec5d454d3a428a28,0xa2a67c51491502c1,0x1451491454cb8a28,0xa98f0001902924a3,0x3198c394c64511c6,0x76d81c0e37038107,0x1b8d376db6c290c5,0x675358b48ac8ac8a,0xc80000528924946d,0xc6dca6131b78471b,0x6924122a02a24140,0x828db8db94c2636f,0x8e36c1044060209,0xa20301001808069a,0xc0708f36f53a939,0xb79b79b692494d12,0x40a10984c61c3dc6,0x4531c276c0e17038,0xd1b64c3ec298c527,0x5358a7b159149149] := by decide +kernel
theorem a38 : Q 304 [0x22d008b4020820,0xec0cbd820e4f3e11,0xe24929ea73389d81,0xc28381c0e3769b0a,0x43159d4d629ec564,0x5645641353be0839,0x3ae08d6820e4e782,0x82303937f818064,0xe3ec27e24935ea73,0x389d81d81c9bf141,0xc0e075af69b0a731,0x5924d62d22b22b22,0xb228a30b8534014d,0xc30bb64db8028b05,0x3447ab0cd64da4d6,0x4d64d64020000820,0x8381c0c141041cce,0x11e64d61ea73399d,0xb0a0ec0e376d8531,0x8a4ea6b14f62b229,0x229208385c08d682,0xb0208201c30300cc,0xe11e64d61ea73399] := by decide +kernel
theorem a39 : Q 312 [0x3936e,0x3a0000000003659,0x32994c354a653228,0x8c0000b4051d01d0,0x40001000515028,0x30192032980e9e44,0x6036556482928a33,0x9991f9aaf848a63,0x84c920385ee0c064,0x88306030180c0603,0x5145598a492ab69,0xaacf62b31aad9559,0x292c8249729225bc,0xd1489c61c261ee32,0x698e1210a68a00a6,0x8a0548db438111a9,0xef48d34088db5b9a,0xb934d119a68acd41,0x30690cd3709f8d86,0xfa69b6b734d40d34,0xdb5be00e070a01c0,0xe041b8d036985118,0xacea48b48ac8ac8a,0xce00e070a01c0e04,0xc68db4c2a6bc567,0x5358b33159159159] := by decide +kernel
theorem a40 : Q 320 [0x2492145508b,0xde8be413c2a89c5,0x93650beb10a2c405,0x145145150828a9ff,0x49249250fc50bc41,0x350a48c2b550c554,0x29429451550a5145,0x3dd5228ebaa7dcd5,0x79a29a29a2a81cd,0x745099a2a7ff515f,0x66ea9f7d4535dd51,0x375345669a69ae9a,0x89a69a2b34d54d09,0x8acd34562b1ef9b0,0x8acd44d159a2bdb6,0x70268385c6edb6c,0x290c5275358b48ac,0x8a48a48208a3b070,0xec1c0e1d826ec0e0,0x45052785c2acf6c3,0xbcb3399248aca6b3,0xa566cacc91681681,0x6803020160001023,0x5f01d0100105928f,0x89cf126129e34e2c,0x9248490200032492,0x9945198cc61ca632,0x288e329040a49048,0xa44b79944800068c,0xc6630e5319144719] := by decide +kernel
theorem a41 : Q 328 [0xb,0x5852ba24951b931b,0x50b88c900000009a,0x4022000800020045,0xb46aaa35656ad2a,0xa93e111924a4924a,0x474947f146f1250a,0x5436928902d14928,0xa42b5d443f214acf,0x7590a01cd545fb03,0x80a0e1da18260a08,0x6c86b45398a4ea6b,0x169159149149581c,0x3b4824a13099a079,0xbdf8c8a738480000,0x440009a09128945,0x354a651ce1292494,0x4a2a122924124120,0x1255c2804507ac52,0xc52c51428af4c55a,0x8ae52494ca2798ab,0x71b83a4034943f14,0xc506d62a298a05c1,0x529e81788a48aa07] := by decide +kernel
theorem a42 : Q 336 [0x91070d7,0xd40020a25198cc61,0xca632290e3200010,0xc0a4a33198c394c6,0x4521c67600e14038,0x10001b0bdd614862,0xb3a9ac5a45645645,0x6524924b182a05a2,0x9629297d28a2a91e,0x54eeb949451548f2,0xa6f48a86e6d04f98,0x73352289be9aa671,0x827b607614600826,0x82a57176db61ded8,0x5118a4932b16362a,0x89c5645242342503,0x1200250b02a0613,0xa72984c67519c24,0x44016b00001252f,0xa51a523abbbaa508,0xc9240000340014ae,0x98005ad08d129,0x47eb39ea94a1f249] := by decide +kernel
theorem a43 : Q 344 [0x1681,0x680302026000102a,0x8f01d010016585ef,0x898f126129e3847c,0x59249002086072a3,0xd241250984c61cc2,0x3c64521c24002d00,0x40da000e8080b40,0x28a020b40f12712,0x9f223c69c597d929,0x249258c891752552,0x4a28aa455543a490,0x2ea48aa94840f8aa,0x461b1541305d746c,0xec3038d041176db,0x61486293a9ac553f,0x8b48ac8a4ac52c52,0x42e98ab542924a65,0x3fcc55a900d28a62,0x83690a1b49a40bc6,0xa40798a058a1b0d,0xa522a9442c8aa88e,0x154ff245218a280a,0x9245059211b61810,0x71a2edb6d85218ac,0xea6b169159159159] := by decide +kernel
theorem a44 : Q 352 [0x9040e1da0ad,0x49056a0b20ad8238,0x4c2604de32293098,0x4620740868b03aa,0x6330ab38a62a4322,0x98c5218a45155e2c,0x531885164c64553e,0xdb0381341c2e372a,0x7f6db6217ed951e2,0x90c5275358a12715,0x914914904114760e,0x1d8381c3b04dd81c,0x8a0a4f0b85598ed,0x52fb0ef0ef0ed664,0x32491594d6611f59,0xb2b3245a05a05a00,0xc08098000408d7c0,0x740400596213e243,0xc4984a78e65f1649,0x245a05a00c080580,0x40a4d53ea97002,0x606005a85ab107f1,0xd33e24c253c422f8,0xb249280010b90395,0x3ea24120904417da,0x13098c3810f8c8a4,0x384800018100b000,0x81498ed52e004c0,0x3400134162498498,0x4a70841e165f7a67] := by decide +kernel
theorem a45 : Q 360 [0xd81d86009a082,0x2edb0ef6d85218a4,0xeb2b155ae2d22b22,0x93b0380a0e1da182,0x60a010d888e86b45,0x218a4ea6b1691591,0x491490b038769049,0x42613340f298c8a4,0x384800000440009a,0x9128945354a6510,0xe12b14b145242e98,0xab515ca492995af3,0x156e370748069453,0x141b4a240bc60a43,0xf98a05cc45567a49,0x288591548278556b,0xc914510062924484,0x9158f2492022ab3c,0x17604c18ac793d93,0x580bb1106486c055,0x88831104d0558883,0x21f486e6c26a269a,0x2b00414d15c53942,0x114e628ac0148a2,0xafc43629cc469b03,0xaa7281a6c8ac8ab7] := by decide +kernel
theorem a46 : Q 368 [0x162,0x96292174c55ab949,0x2532bde62ad48069,0x453141b58e2a7a90,0x2f182a57d02f198a,0xda512a9442c8aa4,0x8e155ef245145240,0x7d52452292421101,0x10004422028d02d1,0x110022110204400,0x12479bf784422011,0x5d20e811a45134d4,0x8a4aa29248ac6451,0xa4514954928a2a91,0x4924628aa4554a42,0x27c55230d8aba910,0x7d4e8db0d8104d04,0x5db6db0aa3149d4d,0x62f19c5645c338a4,0x848a070d7d408042,0x24a28e1318723719,0x146709d8038500e0,0x40010d85118a4ea6,0xb169159170ce2929,0x249258c891452552,0x4a28aa455577a491,0x512455573a5266e2,0xa9186a4518a82adf] := by decide +kernel
theorem a47 : Q 376 [0x4100b02940560e,0xa2410446704184c2,0x6751e131b7bf7090,0xe80e8001802605a0,0x51669357f809800,0x1001a1024930930d,0x30930b6c678cf1b0,0x381c01c0838d176d,0xb6c3bc29cc567535,0x8b48ac8ac8ac8000,0x4302925198cc61ca,0x632288e3282c9005,0xa3319991f94c64,0x511c676008385008,0x381000d06c2f7985,0x118acea6b1691591,0x59159492492c6448,0xa292a92514552295,0x4944915529336915,0x61b1548c553a3607,0x6181c68208bb0ef6,0xdb0ef61486293a9a,0xc557b8b8bf159149] := by decide +kernel
theorem a48 : Q 384 [0xd1c5345141c,0x3bc08ab67170a28a,0xa4c514514514d51,0x9249a49bbe736366,0xb268cd6deb671567,0x855afe156785c6ad,0x5e06b4fc68ed0785,0xc28a2acc5147628a,0x2acd26aff1451455,0xa388c9245648aca6,0x2ba456c800000006,0x80000004fa68d4b3,0xf44a29aa53289249,0x11000000b454005,0x9b80074c225128a6,0xa94ca199248011ab,0x3740927571b64664,0x9200000013480440,0x100004008a168d5,0x546acad58daab2f8,0x709e492040c01030,0x604002029300000,0x41052c9d12a944,0xa6da19e242c7c058,0xb80018026004c00a,0x2cd60eaff0130002,0x13002048deb0fc67,0xc24c34c24c2db249] := by decide +kernel
theorem a49 : Q 392 [0x125cfa08a0230,0x822023988d2c5235,0x6feb470866924a62,0x106d2587a8820da0,0x83648f4095cb840e,0x5c3a00001225b8c9,0x4104487da13098c,0x394c64521c24d370,0x341048fe2889d464,0x924c6d9199234f5c,0x78269a2ad9c13570,0xe29a684cd071a682,0xb07370a28a69a477,0x5bf90f5275275275,0xa75675240000c081,0x15ab800044a2512,0x986a94ce21800000,0x20651dad3c000048,0xfe040b40400416e5,0x46493c94f9a79656,0x623d851a38249249,0x31b64e648001cb67,0x8b7724924a74b223] := by decide +kernel
theorem a50 : Q 400 [0x2d00001020b1,0x68000c080e808008,0x2d03c49c447c94f1,0xa7165f64800d3404,0x40000440168a8081,0x8401a1128945354a,0x650cf5252e50016a,0xa3518092492cfc24,0x54e4245259380a20,0x9101048844af40e6,0x230355db8000005a,0xab8f5981680000,0x13c680b1744a74b9,0xf44a2514d5299249,0x168029ab5f000,0x2611a846895ab4,0x4aa533a92bafc28d,0x3c1449f073249269,0x64924d0005d782b6,0x78ba71192494e964,0x9168168030201600,0x1d40a4d70eb4f00,0x26020020b125f111,0xe24c253c69c59249] := by decide +kernel
theorem a51 : Q 408 [0x5b6,0xc0a04ddb6cbc7db6,0xcbbf1486293a9ac5,0xa456452452404400,0x2800600020019659,0xff44a95aa5328662,0x92026004c05eb803,0x202600010235f00,0x26023526061b131d,0x79e2384984d70d30,0xb24922d02d006040,0x4c00020578e03a02,0x130305897f888f1,0x26135e34e2c92480,0x432072f1d24124,0xa130994394c64521,0xc245a05a00c08098,0x40aefc009808d,0x10d85ef888f1261,0x35e34e2c92484004,0x303977e9209284c2,0x650e531914870900,0x75200001225b,0x8088080082cae43d,0x565529ab4e223249] := by decide +kernel
theorem a52 : Q 416 [0x9149,0x2496322451495492,0x2a248aac274928a2,0xa915583e9484d78a,0xa461a91462a0b05c,0x5a05a00c08058000,0x40b03c0740400416,0x267e223c4984a78d,0x38b2492010410410,0x404c1181c0e060a0,0x820e51e270cf5d0b,0xe8de6712920b2098,0xe82086415b08709,0x86b94c6452612000,0x1100180e804894,0x4a61aa5328870900,0x436299ff4200a451,0x7fe045398a2a21b1,0x4e6204d81d53940d,0x3645645fba416412,0xf5d0482b720ad8be,0xf84c35c99c645261,0x303a205f7810d160,0x754c60b145e7a90c,0x5228be78a6314845,0x8a6310a2c98c8bdf] := by decide +kernel
theorem a53 : Q 424 [0x234201001285a4,0xd90992394c62fc2,0x7519c250440010c2,0xa50984c29ca63368,0x711c25218d06b0ff,0xa63262b9323a5924,0x6649a680589e6834,0x534d61b9a02001a6,0x93bcd62388f52752,0x9eb4eacea4ea4800,0x23003587ec370000,0x8944a29aa5328919,0x88d0468012012292,0x9139d0d2132984c,0x6dc27519c2523424,0x92469a6c2648e1ee,0x30be13a8ce121039,0x81e8000219049684,0xc2630e5319148709] := by decide +kernel
theorem a54 : Q 432 [0x88011001bd3,0x657800003a6ba,0x6998e8952b54a647,0xa199248098013003,0x2fed60260001308d,0x653801301001034d,0x277b2dc470930e73,0xe1a61643924a0880,0x21d33595eca7490,0x4942613357298c7f,0x1988e12004400004,0xd200080220041102,0x2273a35551ab4aa4,0xaac7784464926a42,0x208286a00920cac1,0xa4164fea33049049,0x4924aa5528648aa4,0x52552a954a28aa45,0x2a954a28aa4500d4,0x20b27e66e6b21488,0x39b0592eaaaaaa03,0x647b21e563fcaaaa,0xab1dc070cb0caa80,0xe1955955f446feab,0x8f7637b19d046840,0x24020913fd016426,0x48e531b709d46709] := by decide +kernel
theorem a55 : Q 440 [0xccaf61fa8c9,0x95c6d919924834d1,0x4d013c05345371ac,0xe7171a6b29c5371a,0x6b0dd9de23d49d76,0x6fad3ab3a93a9212,0x28dc35f490081092,0x84c266ae53191988,0xe122d02d0060404c,0xb4008167380e808,0x182c507c4478930,0xeaf1a716d9248000,0x430399ce9209284c,0x266ae531b62eede1,0x2924954aa50c9154,0x8a4aa552a9451548,0xa552a9451548a01a,0x864b33691566b154,0x883e82cdf0880000,0x269008800200010,0x1113fd1aaa8d595,0xab4aacd784464928,0x6924a14034ac062,0x4806b101c5124806,0x9501b35e28a6b149,0x4162fa75579ecccf] := by decide +kernel
theorem a56 : Q 448 [0x225524a44b7ab4,0x3c8aa48cd5aded67,0x9229024244a37914,0x8a48d4792491abe0,0xb55da9e0bb110635,0x1e4f67b0180ab110,0x623203015557a388,0x8301d545e0ab11f4,0x190fa537d6188eba,0x893d044045208a51,0x80924134fd249728,0x269b849266394bd0,0x82302315c2775697,0x801a4e0220034002,0xd0004ca4e8d4d174,0x4ad5a99a65124930,0x51997e51f0c4f41a,0x1e4eae964924901a,0x4e81b5b47c464eae,0x9649242200880440,0x44005a40b00009a0,0x4d228ba35511aa,0x4ab4aacc24924a08,0xa49a2e8268788d25,0x524cef0836904d07,0x49628267fa4996e5,0xf42311c20d92cf7] := by decide +kernel
theorem a57 : Q 456 [0xd07295d464b5be,0x471b64664834134d,0x6c78a08098a68098,0xa6822e1d9a69b851,0x4535b0e43d49d5ac,0xfa93ad3ab3a9211a,0x8000250b350164b6,0x3c91ca633067a8ce,0xcf6070141c3b430,0x4c10821b21ad1486,0x293a9ac5a4564524,0x5242c0e1da412509,0x84ca1ca632290e12,0x9155249291e44b7c,0x552a92497324552a,0x92a944914528a2aa,0x5a1e280b57d25524,0xaa49291f5b43a8a8,0x48a4935bd041b482,0x4024824947f6870a,0x5a1d484205a6aba8,0x528524d7f6bbeee4,0x2ad50a492e66ad67,0x98a0dc3adf4a150a,0x2a256a29452140b9,0xaa59d06e198ead4f] := by decide +kernel
theorem a58 : Q 464 [0x120,0x7367d00004896e32,0x9284c2630e53191,0x4870949249286448,0xa292a92512451492,0x8a2a914a44bfa455,0x987f8aa462a0b6fc,0x1d480000489,0x6e022020020b2aa3,0x55954a6ad3888c92,0x5045040251809048,0x8489a94542452402,0x910104884847687,0x51512d0e06adb700,0x2600bd800369c06c,0x780136bd08d129af,0xeb39ea92496d3e14,0x616b07325aee4d2c,0x9248b40b4018100b,0xea05b3e03a02,0x20b25df111e24c,0x253c69c592494114,0x1141108220242339,0xeed2c524d8708369,0xa94c420da49041b,0x4106f76a42376d97] := by decide +kernel
theorem a59 : Q 472 [0x41041c2b,0x7bf02de7d2831bc0,0x820e0702aaaf47a5,0x5555e8c1f5578dc,0xfaab2b7e9415557,0xa3c0fa69a2b37d37,0x9c6e972af2ad5724,0x92039bbe0bb0260c,0x6ebc82c07d5582ab,0x88c80c05588faf30,0x623ebcc114156220,0xc87d2b38b0c44515,0xf636c0e18134dc2e,0xd9b9fb6db371c511,0x8a4ea6b169159149,0x1491681680302016,0x102dcf01d0100,0x105930f888f12612,0x9e34e2c924800043,0x39b9e9209284c26,0x30e53191796f0900,0x860524a13098c3,0x94c64511c27600e1,0x4020e6e39a01b001,0xb0bde61446293a9a,0xc5a452456452400e,0x804007371c000044,0xa2530d52894c8a23] := by decide +kernel
theorem a60 : Q 480 [0x2490000490d1,0x4190182c59c80fec,0x1241241a752416d8,0x248042608303041c,0x220301360a0a4c,0x10410410728f13a3,0x64939b7867898357,0x91c1f0d703c06029,0x390270d098a0c060,0x293869a09ab3583a,0xbfc149825876fffe,0xc925bef4924b6db6,0x49208301009b0149,0xa0084c1008042680,0x2130412bfa0084f7,0xef139bdfa939b789,0xc4808150149a4820,0x9a50984c6f3c2636,0xf7ee120000011000,0x26827522512a3689,0x4db5fb84a01a01a0,0x1a4b030069d40301,0xd2806a149405bef0,0x69d01e19d628079,0xbde8069450a0d80c,0x29f315de00d5b007,0x9bbf14312a928b48,0xaa41392980e6fbc9,0x1419c82c80b79e29,0xa81479229a48dd7] := by decide +kernel
theorem a61 : Q 488 [0x3a0006074009801,0x4703800800268d73,0xfa04b5e031180c90,0x1d3092036d924820,0x830105caf0149a00,0x8d5c100a0084c104,0xb4e80213d6afc4ea,0x492736f138981d10,0x3a0491cef2031c9f,0x2480b9bc11182483,0x492482db0490e80e,0x80018002004c00a3,0x99c04026812cf80c,0x4603a4064c2480db,0x64921cbe004c00e5,0x772780680026804c,0x9a3606e4771fa3,0x4b2ee2f11c34c24c,0x24c2db24940301b8,0xdd22806888d22914,0x3d6af0446806938,0xbd25016ffa740633,0x4b28034e80dc4e94,0x4b0f80341b01b87e,0x62c7c01ab7139c2e,0xea48800400,0x822025ceca92ad,0x2a92ab6f111fa480,0x81ca028348209a50,0x994c26131b7bf709] := by decide +kernel
theorem a62 : Q 496 [0x95552492403912,0x2aa4902922aa4944,0xaa455757a52175e2,0xa9182c5502e2a0ba,0x9c00000114800200,0x48b9e0208a0555,0x1ab4aadb5490188c,0x9242469ae4741040,0x208848b9e015104e,0xa08b8f8d84ca6130,0x98dbd7f70900001d,0x1028381b8fc0030,0x1d01d3f8d01d403,0xb62a3c69249c49c,0x5b6fb11840e40200,0x244248690994c263,0x6e122fee12000000,0xea06062d088003b8,0x100075081816ad03,0x5a078938ccc9d5e2,0xdbc466fb25629229,0x248a2807328d5a8a,0x4b1488aa6291c5d2,0xe92452312c9e2a91,0xc5d1e9158c14b7f1,0x540b96af14469144,0x57d8ae870e874074,0x18e770e80e5f0028,0xe0f0e8740060082c,0x7d025b701b8dc064,0x80e664eac06db249] := by decide +kernel
theorem a63 : Q 504 [0xd81c0d,0x70ed0c13046435b,0x86435bb17bd0d68a,0x43149d4d62863c56,0x45245240581c3b49,0x41349250984ca1c,0xc3c64521c240000,0x2200268048944aa,0x1a8da6510e12b14b,0x1403485d3156a852,0xc500d299d8f3156e,0x37075880d00d28a1,0x41bc562b19eac502,0xf182979e62817311,0x5d7e944ac4aa8859,0x1548272615d8f245,0x672452152406407,0xd8a49141648eb792,0x490115d7e0bb0260,0xc75bc9ec80c05588,0x831190180aaab888,0x2ab8882682ac4419,0xfa5df361889a68a,0xc074000051061d01,0xd0003000400802d0,0x2830192031180e9e,0x4901b6d564850173,0x3a00008028205a50,0x984ca6131b7bf709] := by decide +kernel
theorem a64 : Q 512 [0xd34d04534,0x4f0a0c145c6e14d,0x598a6bb7c47a93a9,0xaf5a75275675240b,0x4000040c0c5a05a0,0xc080e8080082d03,0xc49c447c94f1a716,0x5f64840e767a0000,0x8641250984c61ca6,0x32290e1292552496,0x3224554954928922,0xaa49449155290c0f,0x1548c362a8271505,0xdae9555249240391,0x228a4902a2a91552,0x4a2562a9155d5e94,0x85ff8aa460b1548c,0x553a2d02d0060402,0xc00e808176780e80,0x80082c5f7c447893,0x94f1a7164924059,0x3a069211250984c,0x61ca632290e12010,0x4106020809820198,0x1070ec1060a0a4c1,0x4105260820e21e2,0x73b1f527065f3389] := by decide +kernel
theorem a65 : Q 520 [0x86,0xe77fa4824a1309,0x8c394c64521c2400,0x218000000e1afa4,0x824b42613187298c,0x8a43848000000088,0x2400100102228a,0xa92af2fd5a55ceff,0x39dff49090094602,0x40209101048a4122,0x123128a8488461f4,0x208c0d5dee2840c2,0xe0e649ae92592490,0x77788c929d24b2,0x4a08841108228221,0x1cc469276f841b49,0x41b4106d2894c42,0xd983d025dce01b8,0x551932b8d92c8cc9] := by decide +kernel
theorem a66 : Q 528 [0x4c0,0x980fc7003efdf6e,0x26026004d1a8309,0x801300268d59ae1d,0x69e01a0d34c5ef67,0x11c3438498698592,0x497d78268385028b,0x85145db0a692f5f2,0x19a49a49b49ac9a4,0x8db038020838d176,0xdb6c3bdb0a43149d,0x4d62867c52456452,0x4104135f4e0e0402,0x8201066041073e7,0xf10f1269af5399c4,0x8db0380381c68bb6,0xdb61de1486293a9a,0xc5a4564524524104,0xd170208208208a0e,0x828a08208399c43c,0xc9a6bd4e673386ce,0x4339e11be5df1e23,0x11e218af877bfbdd,0xf10c521e118ab321,0x9cf08dedef677af8,0xb85c293866f5719b,0xb7f37fc56c38ab7f,0x5a38a4bd3de8ef3f,0x79b8a28ab3145245,0x797bc9de3e2acc53,0x138a48af1714915e,0x1eb3783adb2045c6,0xedb6db3bfc5218a4,0xea6b169159149149] := by decide +kernel
theorem a67 : Q 536 [0x1,0x1b78303f81b8381c,0x3b04d7e38b81c09a,0xc0bf1b8d59ed877,0xb0ef18fdf0ef7724,0x924d702799b2c924,0x804260826c07c1c0,0x8387608041808981,0x41d017c43c49a6b,0xd4e67123607600e0,0x41c68bb6db61de14,0x862b3a9ac5a45645,0x6456402130413601,0xe083a00e08387608,0x467e0820e0708d8,0xfc0820839fff8478,0x924d7a9cce276db0,0x39f7e0e171bb6db6,0x31bed9fee290c524,0x9358b48ac8a48a48,0x208a3b070ec1c09b,0xb038114149e170ab,0x3db0ef61de1dacce,0x64922bd03acf7beb,0x365664826bfbc107,0x3f9c1c082087fc10,0x41cfb78b67041073,0xf7f08f1249af5399,0xc487db9a68269a28,0xa0014d34d34d1de3,0x417ebe3417e7e341,0x5ab9a69af6f21ea4,0xeb43d49d69d59d49] := by decide +kernel
theorem a68 : Q 544 [0xb3734104a8c,0x92636c8cc91b600e,0x345db6db6c290c52,0x75358b1b15914914,0x9428dfc51546a314,0x53614e29a28a68ac,0x542ac2e41bccefc6,0x8b09f1612e28a28a,0x28b08f1451451451,0x4514524514559820,0x87fc104104100000,0x9a2e07020e1dc5b7,0x8208388789c49343,0xd4e6712010607e29,0xa02629a02629a682,0xe07c6e14d5af9a68,0x3087c69b07fc69b0,0x7714535f2e23d49d,0x757a93ad3ab3a920,0x8ddc1d0370703876,0x9a1317038134183,0x7e360cf8d82fed87,0x7b0ef191df1e2324,0x92490dbd2cb24920,0x1603820e82b83810,0x70ec100820822604,0x107413f10f1269af,0x5399c48c0cc30381,0x341341176d877b6d,0x877b615efe293a9a,0xc50d78b047159149] := by decide +kernel
theorem a69 : Q 552 [0x1b600e,0x71a2edb6db0a431,0x49d4d62d22b22922,0x9208201b41c2e041,0xc3b0402082080441,0x7020820e671cf326,0xb0f5399ccac73d84,0x7808c610ef03614e,0x792496c2920a198b,0xe7170bb0a0e1982,0x6ed7437f6da1afb6,0xdb68678000000e5c,0x5c004c0011a00028,0x2628ab34284c95,0x1c32b86370b309cc,0x564834004d045061,0x8e6830bf5193ab26,0x36c8cc918278559e,0x14600830b7341857,0xedb6db6154629249,0x22c6c5645198a48c,0x13c6acf0a3004134,0x1176db6db0b0a714,0x926562db7c564519,0x8a480fb737020e04,0x15193432636c8cc9] := by decide +kernel
theorem a70 : Q 560 [0x12490a2a39e1,0x44629a2bc8266e7f,0xcd14d141a43c2c49,0xc5370b80d621623e,0xb10b117028a2c1,0x451501451621e010,0x41028001c6e07020,0xe869a0820e11e271,0x3a93a9cce2402082,0x40385c0e041d0,0x50410743bf1389d5,0x87a6799c48208208,0x20ed81c083818282,0x838e789c49253d4,0xe671236d80006345,0xc083107c0830ffc0,0x82b57db0a43149d5,0x862922d22b229268,0x201098a68385d850,0x28b8502ed8534987,0x388cd24d24da4d64,0xd246d80071a2edb6,0xdb0a43149d4d62d2,0x2922b229208201b4,0x1341c08387608041,0x402260410743df1,0xf126b0f665f3389] := by decide +kernel
theorem a71 : Q 568 [0xc2,0x386bf228a690124,0x1241618348a43059,0x49000000168a800,0xe5d603044a2,0x514d529947314908,0x86481d13749204,0x24a130984ca63228,0x8e1200410c903a25,0xe9200a4a13098c39,0x338c8a3384e07038,0x76b02165b0a48a49,0x3a07177be2b229cc,0x52400000072f8000,0x19647344a35aa53,0x28914940d04139ff,0x249a59199236c01c,0x68bb6db6d85218a4,0xea6b169159149149] := by decide +kernel
theorem a72 : Q 576 [0xfb7,0x410629ea3a1934b,0x2232400007fc6192,0x21ab77a35aa55bbd,0x5bbc52629f687345,0x34514d218b8509e1,0x5fbe2cc2bef2dde2,0x1628e2c42c4fc516,0xa28a28a2c43c000,0x200a80c41d248250,0x984ca630e3388709,0x8000030187fa492,0xa13098cc61ca710,0xe1201000008208d7,0xc1c0a06604107138,0x9c431587a9cce240,0x18000820e1afc054,0x80e041071389cc31,0x487a9cce2528954a,0x2164552464c2c3de,0x45228a2924514921] := by decide +kernel
theorem a73 : Q 584 [0x2080,0xc05f9e9248284c,0x263328729c438480,0x3a900001112d,0xc04404804165546a,0xb2adddd5a7111924,0x8011ab37249d5c6d,0x919924800043039f,0x4e9209284c261329,0x8c8a4384a522a944,0x2a88e15f3f2290c5,0x148abc5248a0b242,0x814928cc26647e6a,0xbe12298e1210010c,0xe7f7a4904942613,0x994c64511c24008,0x2181cfe749049426,0x1318726719144709] := by decide +kernel
theorem a74 : Q 592 [0x4,0x8be44f682c990f82,0xed90bc83c1720709,0x82ed05db8c35de3e,0x1bb5c4e0b0dc21b0,0x5c7fc171f705e299,0xf337805800b00176,0x8b45a29cf0098000,0x2c5a05ab3c5c0b40,0x2c06c04002c02c04,0x52402d0a9971446,0x23145363de29a28a,0x69cc5c288cd170af,0xbc2c79f0b1df163a,0xf10b88a28b1cf885,0xc45145828b1c7145,0x7d8a23118a29b1bf,0x14d14534e66e1446,0x6c42bd5f0ab3c2c6,0xdf442c6bc58d3c42,0x8a2c67e214532b8a,0x28a2bee32f18fc2c,0x61f0b8524e629cf4,0x5fc58bbc5bc5c2e1,0x71c338b38cc5d0cf,0x787bc1ddcf9c2e2b,0x65c5862be1b1572e,0x28a2c2282c5145c4,0x5058a2a63ccbe64f,0x1681680302016000,0x102eff01d0100105,0x85ef888f126129e3,0x4e2c9248000005a9,0x2202200080002002,0x5c8a2aa4aa535695,0x59e447e920001005,0x405fae9248209a50,0x984ca650e3388709] := by decide +kernel
theorem a75 : Q 600 [0x1221229251298,0x8413411082202398,0x8d2873843348209a,0x8266af4098b7ac7,0x111ac5111ac5628e,0x1dd6291588a13c23,0x5ca492153d5d201a,0x514c54a9f1943a51,0x4c502f191fc14d4f,0x3140b15f62c6dd24,0x5211a08a08808e62,0x34b949729e9e14a9,0xd240348549201a51,0x298a083669f423bf,0x1af01bb449fed118,0xb406c0129f94b805,0x86c901300b0dc97c,0x4c0016af4701b01,0xbb5c4e016037a920,0x360360376b87c02c,0x6d2f9c06c0416a6,0x975888c46b14651e,0x9148ac45c63ee43a,0xe52494cf3f56e328,0x7480690a928a6281,0x78c8de0a68f98a05,0x8b1d71634f27f244,0x60b93bda0bb64df2,0x6705c97c260bb417,0x6e30df79b86ed92b,0x82c3724f0d82c170,0x82f14d39a1c02c00,0x5ba016ec87c5a00b,0x804c0058b402c5a0,0x2cf2f01b1680d8b4,0x4002c1648058a48,0x5805805a557805a,0x14cfeb1b9bdcdd22,0xb1e648e91588b967,0xd7375ca49299e4ea,0xdc647e900d28a628,0x378c8dd628550533,0xbcc502c58e78b19f] := by decide +kernel
theorem a76 : Q 608 [0x92,0x294c5d052f711a5c,0xa4b94f9708369201,0xa512988527f4900d,0x2533f93370836829,0x179b9d02632eb1e6,0x61eb148ac45977e1,0x1ae52494cf8f56e2,0x33480694cbe4c9d4,0x9ff198fa514c502f,0x1913c14dbf3140b1,0x491631eb198bcc3d,0x2291588b2e7d2d75,0xca49299f0eadc6e0,0xe900d28a628378c9,0xdd282a05e3307829,0xb5e628162922c61c,0x220221108844001e,0xfe81688442211088,0x408844221d1ca5,0x53bcc87c22110e81,0x1a75100d9e91a6a3,0x2c745145145d877b,0xddf1bf7e1dd146d5,0xe8a2bef45068ca3d,0x145d97ff321fb9bb,0xa9af363abcc7be37,0xe2cbde5de28a6cb9,0xc5345c2cb3cdc2ac,0xe2146cf857de8859,0x4f8b26f88514590b,0x8a29afe217114514,0x524514596fe58acb,0x14b6149c2311ec2c,0xb5f0bb0b2cf17038,0x660e94be933eda41,0xfb6db45fd72888d2,0x2b94658e9148ae4d,0x398a2349c5e94539,0x41be64be96296305,0x59cafe56e827ccab,0xd28a72827cc81e1a,0x6b79ca099a49b177] := by decide +kernel
theorem a77 : Q 616 [0x8228ec1c3b070,0x22ec0e0675e2e81e,0xd8760cb2ce9f0ec1,0x9659cfecb3119248,0xaca6b325674acd90,0x672e09b38f074e1c,0x1c0e598336f34266,0xe070337f34d723e3,0x4d1d9b03db0ef2cf,0xef26dce0e6ff95f,0x90c9249c03871e96,0x592499bbcdbd6736,0x7947735f94772ace,0x6b3818ee6af34f5,0x9c0dc7e3b818ec77,0x2b71192492530dfd,0x2cb28606f7049cc9,0x2696492400099a38,0x8c9269649c01d850,0xe1afc07000c0060,0x41c290c5275358a4,0x8b48ac8a4ac52c52,0x42e98ab5729638a4,0xa687bab714806945,0x3141b4a240bc60a6,0xef98a05cc506f600,0xe140386be0e98101,0x106c2f7985218a4,0xea6b169149159149] := by decide +kernel
theorem a78 : Q 624 [0x24d2c06580c8,0x938b5704760ca08e,0xe4a08ee4b8106032,0x79f81418208208ec,0x463b24925f6531dd,0x23b6402c002e0026,0x4d1a05a05ab0ee,0x71f367010429cdf9,0x11c24f24f34f2c92,0x48058005c004c040,0xb40b561dce1e6be,0x2150a72fe658f09,0x4f927999f2c9248a,0x28b8572ba1b6cb35,0xb4e5d0145393a028,0x4cd3992533493693,0x59349349c0163005,0x81b6c2b93c104106,0x6df859e38a2324a6,0x2922d22b22922d02,0xd006040098080080,0xea0659dfce9d638,0xfe223c6984a78938,0xb249200b40b46040,0x1027170026800ea,0x659dbce7d0c4478,0xb3094f1271a49276,0xdb0200001c717345,0xd810677f810676fb,0xef6db1c3c5218a4,0xeac3149169159149] := by decide +kernel
theorem a79 : Q 632 [0x8b4004,0x1a3bd1bc1d467c0c,0x7507f4b5f12494f,0x4cf3389041041041,0xd467070301d417d2,0xcfd817c0b94f68ff,0x67df605f6c283860,0xff82bafdb1d7f0a4,0x316ddf6ef358b48b,0x6ef14916ddfa8bf4,0x57d85a27e176d850,0x7122e070cc1d447d,0x43fdb50df6db45fe,0x85f427c2d07f0b85,0xa0b90f624862cf1e,0x68e2e170b9fbf867,0x40f19bbbf39bc5dd,0x8aba7171a0386e7f,0xf3f7145145171141,0x73ef9f38a29d5c5c,0x459ef8b2df9eb874,0x74000c0e8168014,0x88380e808008204e,0x9e031180c901d309,0x4c06c924801d01d0,0xc0e816801487f80,0x287470114100188,0xc06480d984a603a4,0x9241041041801b41,0x46bf81c0e041c3b,0x80ad5c000404e8e6,0x8208208208273fc4,0x3c4e27561ea73389] := by decide +kernel
theorem a80 : Q 640 [0x5a05a00c08098,0x40bfdc0098080,0x86c2f7c709f8930,0x9af1a71649240da4,0xbdd17c464eac9a59,0x2411680082083b03,0x2f60ea2be11e2492,0x75399c48b40b4018,0x100b0000817f780e,0x8013468082c76fc4,0x478930938d38b249,0x208b40041041d818,0xea27e11e24929e9,0x9e67122d02d00604,0x2c000205fce03a0,0x2002cb1d9f111e24,0xc253c6678b249200,0xa3bed25ee85e2327,0x564d2c9208b40041,0xd46f076065ec1d42,0x7c23c4924ea73389] := by decide +kernel
theorem a81 : Q 648 [0x16,0x29629628a14e795a,0x8ae52494cfff56e3,0x7074806936be298a,0xde34c758a8a6281,0x78d2fe0a9c740bc4,0x5245a5b8a28a0140,0x1a57d29d03cf897b,0x93ab269649276c0e,0x141c3b430ddc1a4f,0xd25d04363cba1ad1,0x65de2924922d22b2,0x292293b03a8ce283,0x876861b782864363,0xc7a1ad165ce29249,0xac5998ac8a48a4ec,0xe141c30cfc16d3e,0xd937eb0a7316e3f7,0x1f358b48ac8b71f1,0x6e3fb607523c1c3b,0x5521f0d8eff86a3,0xf8a7314924d62d22,0xb229229385a43828,0xeee0e64924d2c924,0xed81c28387686a3f,0x82821b1efc5398a4,0x926b169159149149] := by decide +kernel
theorem a82 : Q 656 [0xb14,0x90ba62e877d72962,0x80694d02798ab542,0x8069453141b58ac6,0x7a2cce0a7df98a05,0x8a4a0d8b40b40181,0xb00008180f80e8,0x80082c7d7c44789,0x30938d38b2493b03,0x80a0e1da18260a01,0xd8f9e86b45218a4,0xea6b169159149149,0x58a58a292172b515,0xca4929a02eadc6e0,0xe900d28a628378d3,0x5d28902f1983c14f,0x8f3140b988b4cfd8,0x20e14020e040006,0xc2f7985218acea6b,0x1691591591591681,0x6803020160001030,0xf01d00268d01059,0x3bf888f1261271a7,0x1649245a05a00c08,0x5800040c01c0740,0x4005964ebe223c49,0x84a78ccf16492760,0x70141c3b4304c141,0xd939e86b45398a4,0xea6b169159149149] := by decide +kernel
theorem a83 : Q 664 [0x1b0380a0e1da,0x1980e08410d901e8,0x6b45218a4ea6b169,0x15914914958a2962,0x92172b515ca4929a,0x9eadc6e0e900d28,0x906f198fa514c502,0xf1a83c1500f3140b,0x988b4ffc01d8500e,0x1c2d034585118a,0x4ea6b169ee2d22b2,0x292b14b140345217,0x4c5d5ca58a01a534,0x11e62ad50a01a514,0xc506d62b19eac662,0x93829ffe62816292,0x83600a3b800b0002,0xc40fc00e808001d0,0x4d1a7f7531744a,0xd5a254cd3249205b,0x81a37805800040c0,0xdc0740a77aa7380b,0x2c7efc661f892493,0x8ccf1649243a03a0,0x60740098014817,0x800801009a04fce0,0x3b5780c901cce124,0x6db249c01c28070,0x8d16165fe293a9,0xac5a6f8b33159149] := by decide +kernel
theorem a84 : Q 672 [0xb00160017001301,0x2d02d5876b875a,0x780821507fc88e12,0x9f24f34f2c924874,0x74000c0e8013002,0x90870e8740040080,0x4d028370188c0648,0xe98756036d92480,0x26004c52bef6026,0x4c008d83f80980,0xd3505e004d04267,0xe2384986a3f0e73e,0x1a49240269b4a706,0xda29a69b077345a0,0x69a82f34173f82,0x8d99b88f52752752,0x9eb4eacea4874000,0xc0e8013002906f00,0x10004d1b50f40a09,0xc0623019203a6124,0x6db2490053bc527,0xef6026004c008d83,0x38069a81f00268d4,0x265e2384986a2f09,0x30d249201a73d25c,0x1b68a69a6c17c006,0x9a81f341a879a0a3,0x664e23d49d49d49d,0x69d59d4916816803,0x201600010305701,0xd0100105902f89cf,0x126129e333c59249] := by decide +kernel
theorem a85 : Q 680 [0x22f3,0x45145145d05cc7d5,0x88fa28d63d145a7e,0x2346b0e8a28ba8aa,0x8ba13553de86f1eb,0x8a9c008844221100,0x5a411088442200,0x804517984422e84,0x67a11088442213bf,0x78452afc220256b7,0x46a85249246158c1,0x74ae817ca58a4ae6,0xe918a7291e6afeb9,0x4b9489a922b986a1,0x9e2a82732ce6dcdd,0x2289b55736a6e8a2,0x8a28a2e82e60eac4,0x5d145d2e8a2d3745,0x5451abba213bf7a3,0x56f45d09ab6b742f,0x8f3c53e0001100b0,0x16002d0a002c221,0x1000402211000405,0xae844df404c5a026,0x8db5ba399ba9a853,0x45429aa3144629b5,0x6736abf11bc9a69a,0x69b55788de4d34d3,0x4d869b54f34d34d3,0x4d119a6a0f537516,0x235114d158a68a23,0x16236a8e6d4fcd36,0x234d36a6e69b11a6,0xa13cd361a7346a26,0x9a688cd34d35066d,0x4bcd14d14d165be6,0xaa284cd1621eef71,0x5d0e6b6dda5e29aa,0xd49d13576e69a69a,0x6aa6a269a69a6aa6,0x84cd36d6e8574239,0xb09ccd44d399a297] := by decide +kernel
theorem a86 : Q 688 [0x175,0xdfbfb805a35d7088,0x4402c5ae7eae3809,0x800000b09ad09702,0xd00341c5a280002c,0x2d000b00b42a2bd,0xebc5133805d6feb,0x6e1100b09bcc2201,0x62d6bf42c04c0000,0x584d68478168019,0xfe2d4002c0058058,0xa002c02d0a8a743a,0x7144be2d69eb3e28,0xa6d65c534514d159,0xb85859a29a80a1bc,0x2acf33df2028a80a,0x2a028a89f4292050,0x58a28a2574920910,0x918945424520967f,0xc240209101048848,0x974208c026a5eb14,0x4469158a324748a4,0x56229cf08d72924a,0x6893ab71b83a4034,0xa298a0de331f4a29,0x8a05e330782a23e6,0x28162922cb7d2452,0x50a0928c24962924,0x88489a9258a4908c,0x2462515010488488,0x74208c0ab3d51c22,0x8844228bcc220000,0x6d208845174b844,0x221174233d088442,0x28ba3c221108b4fc,0x46114bff08800200,0x2487f42af50a4924,0x8c2b182a8d02f94b,0x14908d226a492291,0x8a2a91e6afe915cc,0x350ef1541398c737,0x90e9144daaf9b53f] := by decide +kernel
theorem a87 : Q 696 [0x1008,0xdf009249a5939924,0xec01c28070d7d604,0x21961486293a9,0xac5a456452452504,0x5208a0128c049629,0x48a48c4a2a1577d,0x258a4ac1e1229632,0xc0e122920ab7e123,0x5d0823035ad3a452,0x49245158c1546816,0x8a58a55ff48ac657,0xdd577f9613a4b95c,0xc539413e6b6e915c,0xc3519f1541383bf3,0x4469144d159b59f5,0xa49248a2b182c29,0xd02d14b149345d23,0x14e523cd75d248ae,0x61a827cab9d22b98,0x6a31e2a827076e68,0x9fd2289a2b36b2fa,0x9a0514d15c468dfc,0x502b43c588daf79b,0x5cf34d88d34dad79,0xa69a6a2fe237934d,0x34d344ef0d39a379,0x34d34d159a69a2b7,0x1572855ca428a68a,0xcd14dc2e1708f0b5,0xe716b8e28a28a2c2,0xc514514514514514,0x516160220577c044,0x44015efaf380130,0x4c0109f005a000,0x1b02d14002d00068,0x3816a00008b7426f] := by decide +kernel
theorem a88 : Q 704 [0xb565981681637,0x2d4680002d0a002,0xd0ab342acf924927,0x999f2cf23315922d,0x60402c00020625,0xe03a02002cb23bf1,0x923e24c253c6678b,0x2493b6070a0e1da1,0x872e0a086c7bf435,0xa29cc5249358b48a,0xc8a48a4e08818504,0x1693ed85b178a492,0x5316662b228cc527,0x6c0e041db616c4e2,0xe05f02fa071747e2,0xe7dc5e7f8b817173,0x4f9b14536c5e29a2,0x8a6d89c5c2accd14,0xd170afbcd1fc80a0,0xb145405058a28a85,0x145145245176d810,0xe009a683b6db6db,0x6473ec3bd851e2a8,0xc519eb2b16362e25,0xc5198a3304114760,0xe1d8381176070361,0xfc3b06c2e2e81ec2,0xacc1976c3bc3bc3b,0xc3b59a8c663315ef,0x9d671b59e25d6633] := by decide +kernel
theorem a89 : Q 712 [0x58dc1b6b00085b8,0x16b0000ad6abfe89,0x564f44aa50cc9246,0x34d10afb58041d5f,0x7249269646648000,0x4d20880008920,0xe0220200208d5546,0xad91d5bbbab4c223,0x24908d0822000924,0x1c64a06921613098,0x5394c67519c245a0,0xc0805800040c4dc,0x74009a34041647f,0xe223c49849c69c59,0x24900000009a4001,0x123dc0440b520104,0x6aaa356c7ea92ad3,0x88c924234001247,0xb8c940d0a9216130,0x984ca633a8ce1200,0xd002200010005a,0x44016a401a6a25,0x6ad12a6699433d49] := by decide +kernel
theorem a90 : Q 720 [0x2350000480b,0x213247298cc27519,0xc242211011088000,0xda41108a2110880,0xd8452a1101145d5e,0x74254000200249,0x1742ef0000884404,0x4005a40221108800,0x2011088088080742,0x2950880134ad6e8d,0xda5422a42,0x3a0009508820001,0x2a11511012a11512,0x1eb9089a68408000,0x912dc64925a1309,0x8c394c64519c2424,0x802900146613323f,0x355f091487090004,0x4008836d60010c70,0x5ac0002b5ab07a2,0x5595d5ddd5286649,0x23246885f8b58041,0xd60724929d2c8cc9] := by decide +kernel
theorem a91 : Q 728 [0x2033af0001667525,0x97d44d32894c344a,0x3de3180000e80a2b,0x2ce9c002d010000b,0x33830056840e2a3c,0x69249c4a78b23b11,0x80000028acb39f01,0x23e000a000030075,0x43151e2c924e253,0xc691d88e49655a7c,0x8083283019269603,0x198106032cbf819,0x410410476a31d88c,0x92566531dd23b652,0x80cdfd0492c0a410,0x4184c66132870f7,0x8870900080cd5c00,0x3020000040a65329,0x94c354a6708c0000,0x149e7d87e69e000,0xc0000600e9f4102,0x626cb24924b0c3ee,0x7b1998c0301b0b82,0x160000c051b9478,0x67867a94f5399c33] := by decide +kernel
theorem a92 : R 736 6 (p [0x229,0x22020000924fc,0x4102aa8d5a55655,0x2980c46492125000,0x29250151466331,0x98c394e11c64001d,0x5000005126e1d,0x28022820035180,0xd90188f12980e924,0x90940677e8009000,0x2493f00a410492f0,0x4184ca61318719c4,0x38485019dba01225,0xba0923e000014820,0x83098cc2630e538,0x87090415c3804106,0x4106000080a4df,0x2082082082927c4,0xe21e24d61ea73389]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27)))) (A (A (s a28) (A (s a29) (s a30))) (A (s a31) (A (s a32) (s a33))))) (A (A (A (s a34) (A (s a35) (s a36))) (A (s a37) (A (s a38) (s a39)))) (A (A (s a40) (A (s a41) (s a42))) (A (s a43) (A (s a44) (s a45))))))) (A (A (A (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))) (A (A (s a51) (A (s a52) (s a53))) (A (s a54) (A (s a55) (s a56))))) (A (A (A (s a57) (A (s a58) (s a59))) (A (s a60) (A (s a61) (s a62)))) (A (A (s a63) (A (s a64) (s a65))) (A (s a66) (A (s a67) (s a68)))))) (A (A (A (A (s a69) (A (s a70) (s a71))) (A (s a72) (A (s a73) (s a74)))) (A (A (s a75) (A (s a76) (s a77))) (A (s a78) (A (s a79) (s a80))))) (A (A (A (s a81) (A (s a82) (s a83))) (A (s a84) (A (s a85) (s a86)))) (A (A (s a87) (A (s a88) (s a89))) (A (s a90) (A (s a91) (s a92))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 742 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x8,0x928bcd14514da31b,0x4517426e12f5424e,0x8a6d368a6d14df2c,0x668a6d52da29b453,0x68a6d3611f451751,0x55145368a6ddc9a2,0x9b54b68a6dde5aab,0xb04baec05f2cb2ca,0x9308b843c7610707,0xf8eeb72c6c772cb2,0x92e5bc3ca3badca5,0xbad83dc77296d264,0xb1db2c10e3badca5,0xbade43c77296d168,0xb1dd6c97f365cb78,0x7c7ba4eeae93babd,0xd5e484b99b8ac077,0xc25c073826837c18,0xf41e43097097158,0xac25c2583018092e,0x2ee2a4b2dc54965b,0x84b25d30964bc878,0x2cb84b0597097ac3,0xaa2c125ca5b8bb55,0x360b2f5458293658,0x24b65931764b02fe,0xba824b8bb0496092,0xc1ae0cf259ef377b,0xf25831d160bf05bb,0x2c15fd0f27d1992c,0xf64b05392c9609f2,0x5b2c96cb24960972,0x5823c967b65defc9,0x67b65821c967b45a,0x2d96492c0fe8b45b,0x2c664b25964b2c00,0xe8a28a28928bcd14,0x40eee84c0dea819d,0x145368a6d14da28b,0xa8aa8a29b4da29b4,0x536ea2a96d177268,0xa6d52da29b743776,0xf557605f5da2e484,0xb91b92402bea6832,0xc02792c08e093218,0x4b84b92407860cb1,0x5049717709709709,0x7097aa2e12c19597,0x5b8a92cb7212f5d5,0x160cb152596c125c,0x5dea4b25824b8bb0,0x497aa2c125ca5b04,0x97296f501fea8b36,0x37a9baaa6e6f5340,0x6fa9ba9268af8749,0xb82fd787c354d578,0x66ebc3d517c3017e,0xa8bd517aaa8b2dea,0xaa2cb7aa2f545ea8,0xbd517aabaa2f5d75,0xd517aa2f545ea8b9,0x4b7aa2d54dea4b25,0xea8bd517aa2f545b,0xaebaebaeda02700f,0xda4baf301805c01e,0xebb9375de5bb6e4d,0xd4db2dd75db79603,0x2ddd5c0775725a6e,0xde580cb6ea6c064b,0x3aefe6ea6d168b] := by decide +kernel
theorem a1 : Q 8 [0x12a954aaa5b4aa,0xb1b4035cc9603be2,0xb2929155e692552a,0x95552c648aa452a9,0x54954a28aa452aad,0x2954034ac952a948,0xe78aa45503bc362,0xa918aa7572afcd2a,0xb954b6b15694aae4,0xd458b9b9cca1df40,0xb55e6a14b958a4b9,0x860a18f9ca05aa56,0x2925dac629ca09ba,0xe572b9e636b9e698,0x1175cae5730d05fc,0xe504e015cd01bce5,0x633413e499ca013,0xaec3af8f21cfc69e,0x710e386fd061b7c4,0x9e435f0f34e3a5fe,0x7141865c30e83271,0xc97aee9c42bfcaec,0x96bb4192bb097f34,0xf398725843f9a506,0xdf05ba0c9e40de8,0x3257601f924b2592,0x44183eca0cb1592c,0x96490180cb150658,0xac964b1272504772,0x50651dd6e2b296e4,0x4165832c5652d83,0x2c575d4196432869,0xc1962a0cb0060cb2,0x96e00c07938ac560,0x67d52dca55a62b01,0xde6aec5cd824ca4c,0x19aaf39253237202,0x2865c31e18707d94,0x1260ce5302af2030,0x18bb049812794ccc,0x3831b94824b08383,0xfe5209a092e02bc1,0x26019cd34119c241,0x24100b92c01f2495,0xdbefc96491060831,0x576ebf2592c92030,0x1962a0cb1592c962,0x4e4a08ee4b159637,0x2020f43c1962a0cb,0x15942fe0ea0cb150,0x6590ca1770658030,0x65c16f942cead2ac,0x6d555554078857e5,0xabca4aaf354b6a9,0x6f9f9aa5b65853d5,0x2dca5badaaa80d59,0x552dca5b55365b08,0xf80f994960a794b6,0xaa6c9782f94b6aa6,0xe52d80f269548068,0x6924bb4034ac060,0xd3a806806925558,0xa00d3a8068069769,0x768078dd5d2a032d,0xc25a01a480695018,0x51e0209f8034ece1,0xc5dae5c94109fc01,0xca5b4eaa9b8035cb] := by decide +kernel
theorem a2 : Q 16 [0x2e11c099,0xc4be257d453755a8,0x93c0a8eba86c5d45,0x7dad5102a006baeb,0xa8ac9278633e18cf,0x874f0d9e18cf8633,0xe18ccd1239a29a88,0xb0b34534511f9a2e,0xa2bef544544dd446,0xfa8a6ea6a26a268a,0xcd34d34d345669a6,0x8acd84d2546494d1,0x74a2c45e8b651623,0x45926889cd14d14d,0x158b0b34510f9a2e,0xa2becdd7510b8b0e,0xa29ba9a69b09b09a,0x69a69b09a2b34566,0x9a2b159378f19c8d,0x167b45b28b19a2c6,0x68b19a4924903228,0x528524a486249206,0x151240c8a1c6fa8c,0x972b25ec1c97abf2,0x58cd9633258cd249,0x24841e68b1081e10,0xffa50a494d457124,0x91b0a89284d34571,0x437b7bdb92da64ba,0x4977b72590d16492,0xef6e95552a95492e,0x610d7c91548a552a,0x9255451548a5552d,0xa5552da552aa87dd,0xd73ce31e4b210f,0x7879e2b296d22aa6,0xd2a954034ac952a9,0x480d78aa466b1548,0xc553a9554b695563,0x6954aa01a564a958,0xaca4a45579a5554a,0xa5524a1922a914aa,0x5524a28aa452a954,0x34ac952a9480cf8,0xaa4600fe2a918aa7,0x52a954aa5500d2b2,0x54ac5652524aab75,0xf492c648aa4554da,0x552a925145522954,0xaa01a564a954a4cd,0xc55230d8aa462a9d] := by decide +kernel
theorem a3 : Q 24 [0x30f183e145ff85c2,0x82c562f7c2d7145d,0xe2bc28b9c5be2e17,0xa0b15e16b8b858e,0x2bfc2af17a62970d,0xeb4512f8a28a0b14,0x1628a282c511f8a2,0x887c59e2324924a6,0x37a59646633249d,0x708e68a68a8d15e1,0x61629a2b151a13d8,0x51638a6e484ae90a,0x8514514534934926,0x466d26b268ccd199,0xa49b847176715f8b,0x8000dd46a88351d4,0xd3751aea912a3e1c,0x8f874f0c67c36786,0x33e18cf8633db515,0xb8b85476bdc5c2af,0x170b8547222bef0a,0xfbdaebaa391d70ba,0xbec54457d8a28a2b,0xec586127c9f82fa4,0x6633c17b6f05e33c,0x178cf05e331708fd,0x31d3e9ea28d5102a,0x3a8ba9a2bd75d4d0,0x1aea237d754b28,0xf78fe18a9f8723e1,0xd3c3678633e18cf8,0x63382ece68a7c52f,0xaeb119a81a9ba8ac,0x6a6eba8a3f5d4d37,0x5489bc7f0e47c3a7,0x86cf0c67c319f0c6,0x7c31984400004422,0x6d201100045244,0x88451798080442,0x288a1c04842e1d01,0x34aa127ad5551ab2,0x35695595495d88c9,0x250bb389fcd13bea,0xa80d75375158d4,0xdd75137eb11ba937,0x8fe1c8f874f0d9e1,0x8cf8633e18cf8633] := by decide +kernel
theorem a4 : Q 32 [0x1a68145345c,0xfa8888468a2becd1,0x451a383511457d9a,0x28afb3451467e003,0x4d4b551f0ca7a8cf,0x5a7567519ea33d46,0x7a8a6e11c6a88151,0xd453708e69a064e2,0xdf15b8000123889d,0x2249249264603fa5,0x96466331988c9275,0x14d141a881513453,0x451451b6000028a9,0x1a33736f1e33299b,0x1b359346668ccd19,0x9b84734506a38585,0x9a29a28a68db74c0,0x140028a91ac9ac8c,0xca66d26b268ccdc4,0x79ac80000002c269,0x4c0440088440400,0x884404022110121,0x58743a1317ba550a,0xcd35525529ab4aac,0xaa4c22345922ea2b,0x145345629a28a6a3,0xb5d9f0a28a28a91a,0x32f354633919b49a,0xc9a33346668ceecf,0xb4717f9116168bc,0xf222a3a1628c9c5c,0x2e170b5c5d767daf,0x717a7767c2899c51,0x4514514514516162,0x883c5cd8c7c95192,0x53cdd39b67362324,0x9175158a29a2b14d,0x141a13c2c2c53456,0x29a0d09e14d158b8,0x13fe005140a28a2,0xc14d18b9a48ce466,0xd26b268ccd199a33] := by decide +kernel
theorem a5 : Q 40 [0x92492442,0x73454a14929ac850,0x6d248d52141b4a13,0x4d15c8506e11b39b,0xc24a8c972b25c6c,0x96c92ce68b249648,0x6c83e1b20b86c81e,0x1b2038ffc563f70d,0x86c7be1b0d86c370,0x8efc361b0d86c561,0xb0d86c74e2b158e1,0xe11587fc951932b0,0x23c6d96466732494,0x924921f78ba2a87c,0xf08f7d248552148a,0x494d5f71548c2f34,0xa11457dc55230bcc,0x586125464b8d92c9,0x25b6c97777c17924,0xb24543d71e7a1e3e,0xa3bfd51a90ba8afb,0x34d810d75d46fe86,0xa8eba8ac927864f0,0xc9e1c6f86cf0c67c,0x327864a49243b748,0xd1621d7c23a74a14,0x92866b124a146a88,0xd36134d15c01a86f,0xcf7e725cac971b25,0x9cc96ca2efce4bbf,0x39a39f3453453451,0xcb9a2b14df451c78,0xac70fa8afb375d45,0x3751bf9beeb09a69,0xa69a2b34df4d84d3,0x45668ac564c4c969,0xa2ef7e8b65164345,0x928b252492486ee6,0x8b15436f846ce942,0x925358aa45248d51,0x548a509a68acd861,0x25464b9592e364b6,0x4967345924b25145,0x145145d058d7d51a,0xba28bcd145d45545,0x145d455442613f61,0x1a7c22b25465b959,0x6e365b67e7917249] := by decide +kernel
theorem a6 : Q 48 [0x2492,0x46a5150914920888,0xe90410e7d048a509,0x84c2653198732498,0x4a49246a51509149,0x20887e90410a8245,0x2848f8a385391b8c,0xc399a4c25249243b,0x7345515091492088,0x6e9209042a0914a3,0x31985394c661ccd6,0x63294292852468a9,0x2150440749209209,0xa8205c16121e132,0x572371983334984a,0x23fa4477490edc5c,0x20f50a49217119e6,0x2885e4271ffa43ef,0x4a0f5e4283690aa6,0x281628a39798a058,0xddc6be46f3992492,0x6b02bd2cb2492492,0x92485585107e148c,0xe29b30a3f7c3cf88,0x58851458851ab8a2,0x9a49a4934336366b,0x2690cd24d2524924,0x9117cd1524924910,0x9cd1548520821504,0x36f4a130994391b8,0xcc399a4c24221108,0x844221101b042f05,0x915c515e22780d82,0x2380d821f80d821b,0x80d8217901c7fe28,0xaf0fdc01f380021e,0x38000a001d78a28e,0x3d0a20724924924a,0x604fa59646673249] := by decide +kernel
theorem a7 : Q 56 [0x9249157d428aaf05,0x2a7c494292854314,0x4a18628a134d15cf,0x4d15cf54269acb24,0xb6992c11e4b6496c,0xa2cc64b65250a85a,0x49414a8f12854294,0x294511a2b50a8618,0xa7a8d34d3498992d,0xa64b29f92cf64b65,0x1663259324f64808,0xa53707d852f0649e,0xc9ac07d908324361,0x41830d341f64269a,0xfb212626cb69b2e,0xf7ecb651633658cd,0x9633490ad42d24a0,0xa5278942a14a14b5,0x512854321f4a3ea1,0x48d850711a69a693,0x1325c8c96517259e,0xc96ca2cc64b26492,0x4045287830a0e0fb,0x9ff27b20301f603,0xec87d27bc9e83243,0xe9a69a2b341f4d15,0x924b2da6cb043b2d,0x94590d964b2c9494,0x289de92505273c4a,0x150a50a5144a1509,0xa2b50a854521f4d3,0x4d3498992da64b26,0xf92cf64b65166325,0x926935cd14d14d14,0x99e6fa2931cd1751,0x5f66eba8a6fbac26,0xea69a69a6fa6c269,0xa68ac5669a2b3456,0x6c2cc4c66d345def,0xd16ca2c868b6516c,0x9a4bf3453496e2c2,0xcd14d1495e68ba8a,0xfbd494e2c26ea49f,0xd453753613613456,0x69a69a69a2b159a2,0xb3498992d3459ed1,0x649745b28b31a2c9] := by decide +kernel
theorem a8 : Q 64 [0x46d,0x746cf49428d8e94c,0x6bf8942a11456a19,0xfa6b750a8614a28,0xa150a867aa19ea84,0x51451498992cd5e4,0xb24960a725b382f3,0x192c93539a7cd2e6,0x8f84d0e67f33b99b,0xfd333c30bee1f4cb,0xf0c3097be1f612b3,0xbedf6fb7d931332b,0x9ec925b6db1998c9,0x25249250a327c14c,0x8f1250a8618a2852,0x50a86131fc511a6c,0xf4d15cf54269a4c4,0xc96d3259ec96c92c,0x94598c964a31ba31,0x7a49246279d330fc,0x4a150eb77f50a50a,0x8618a24a28b5d493,0xfaea4c4c9661725c,0x8c967b25b2333192,0xc9860f92480981cb,0xfe08ae17dc19217b,0xe4d61841926ba83e,0xc84bce5df066ba83,0xecbbf975cb9faea0,0xfb0b8e4c4c991827,0xcf6cb23331924924,0xa2dfa2dba4925316,0xbe250a8542a19ea8,0x52852d618624a288,0x51451498992c664b,0x6992ef7e4b6705e3,0x3258ce49240452d3,0x8301f6167e4f6406,0x486190180fb01f64,0x3e965cd34d341f4d,0x15931365b4d967b6,0x5b28b31b2c965928,0xb1e8b0e924942bf9,0x5de22b7a8542a150,0xeb77f50a50c25675,0xa8a430a5145aeba,0x8dff524925924b24,0x967b25b2331992c9] := by decide +kernel
theorem a9 : Q 72 [0x924905,0xf0c14e7f14294292,0x8543144928543144,0x69b3d35562b41fcf,0x54269a4924b6992c,0xf64b64964a2cc64b,0x2520dd18bd42a162,0x8af42d24920be198,0xe6f12468748c4f14,0x48abea2885145159,0x65964969831cf6cb,0x23331b2cc924829f,0x5c560c90cff20301,0x15c841920301f642,0xc34d07d82b34d07,0xd82b26264c8d167b,0x45b28b31a2c94592,0x82740fa05d01f8b6,0xe2a01e13ffe858a2,0xbd0b14fee2b3f7e8,0x58a7e73ef8b85c29,0xf5c562e37f9b9f19,0xdc5e9981cbff8b5e,0x295fc514529b8a52,0x71451499e292bc51,0xcb8a21f3e79f1c92,0x496982fcf6cb2331,0x99249efcf6e7af3d,0x39e7cf2e78f3c39d,0xfceee76f3b39d7ce,0xae74f3a39cfce6e7,0x273839bdcdbe6bf3,0x37991cc3e5a72bb9,0x53ca8e50f2739cbc,0xc649249ac16e7b65,0x924992490114e4f3,0x9564f64060301f64,0x32030180fb2134d3,0x456683e9a2bf4e3e,0x492cb69b2cf6cb65,0x16636592cb251c5d,0x161d4289dea1470f,0x1457a16924a1531c,0x1cdfe6f79caa9199,0xd28a22b7a514283a,0x1451452492492686,0xaf3db2c8cc86492,0x924a146ef4a1b9cd,0xbf128614a28928a2,0x50a867aa19ea875d,0x75d498992da64b3d,0x92c925b2333192c9] := by decide +kernel
theorem a10 : Q 80 [0x92,0x8542d24a0a8f7894,0x2a14a14a289230bc,0xd433d50c57d50a46,0x1514f51a69a69313,0x25b4c968ef25e43c,0x96ca2cc64b264924,0x4547383ec46f832,0x4f640603ec841920,0x301f6420c34d159a,0x683ec85989b2da6c,0xb3db2d94590d96cb,0x2d9351ae68a68ac5,0x859a29a2a33cd175,0x15f7aa31c584dd43,0x7a8a6ea6c26c2684,0xcd34d34d34270bcc,0xd159a2bf4d159a2b,0x99a68acd25464ca,0xd171b45a2fd16ca2,0xf22e8b2649240454,0x5b8301f622be4f64,0x60301f643203018,0xfb2134d34d07d34,0x564c4d96d3659ed9,0x6ca2cc6cb25964ae,0x79492829d9cfce75,0xf89234ba50c1ea25,0xa453c289f50a44b,0xa23d10f0562a1fdf,0x68779ea437a19d0b,0xe94511a69a693132,0x5864920d73db2c8c,0xcc6492a146cf50a3,0x17c42ba2dbcf5161,0xd73ca4943ef9d5e2,0x48d1e9451251444d,0x725f8e7c44e49249,0x24920cf3db2c8ccc,0x649292e714a0a74f,0x8928542a14a28929,0xea8942a19e9afb15,0xa13e7aa134d34d24,0x925b4c967b25924b,0x6516632592a146cf,0x50a85c15a85cf513,0xbd25ce294c747892,0x363a514494510a28,0xa2e6d08e4c4c961e,0x6ef7f9b673663249] := by decide +kernel
theorem a11 : Q 88 [0x542b,0x42a850342785858a,0xa1c2c2c5345629a3,0xb85345c00bd3d70,0x28a28a28058a288,0xfc5151ce28a8cf04,0x5145353ae6b24b4c,0xda4d64d64d199ace,0xa9cfc2a71f0a0bc9,0xbf1536f935e2a69f,0xa99f345c282f265,0xc54c7e4c38b92dfa,0xe4ab8a1bd4362a51,0xf548f8ba8a0b1416,0x2a3fc547b8a28a93,0x45ba5fc46cb249ac,0x1bf4b2cb2cb2ca49,0x250a49774a148e1e,0x68a904d25854b7a4,0x9248249214582a91,0x98cc69ca63319348,0x71949248a4b3a852,0x57e64abc49148a85,0x422a90a48a4542a1,0x8a28450d8afb9e8a,0xfb803f4515b6db25,0xd24b2496db25b6f0,0x5e2325b6d249250a,0x4a7c1528f1250a48,0xc5124a150c293f8a,0x234d9e9a2b9ea84d,0x3498992da64b3d92,0xd925928b3192c949,0x37492f4924924f3a,0x691f8942a148c2f3,0x50cbbfa8643ea852,0x85230a8a24a28b5d,0x446faea4a8c96917,0x25c8c97492d91988,0xc964a124d6280489,0x1245211ac0ea977,0xf07580faa5dfe031,0x2a306560d20b20b,0x3c311824824a4924,0x90f50a483c151ff1,0x250a4a150c51248c,0x511a68ae7a68ae7a,0xa134d65925b4c974,0x92d925b28b1192d9] := by decide +kernel
theorem a12 : Q 96 [0x120921,0x4d4cfa0124928424,0x52507a50a4a07828,0xafb8127fc0481b0d,0x52331871994c6633,0xa88e329048848a50,0xa492f8a248248d40,0x24024048f11aea42,0x6131a7298cc64662,0x384800008a2002d2,0x980884422000804,0x4220008044228bcc,0x3a2d09a7dd2aa101,0x2851aa92a94d5a55,0x2556611192c94923,0x454914b249249214,0x582a9198cc69ca63,0x31934471948a4522,0x911427a1692493de,0xa64cbc49259d2493,0xc512487a8a282c85,0x1c3c515965964961,0x83be96591988d965,0x24924f7c1531f125,0xa4a150c5124a150,0xc511a6cf4d558ad3,0xcf3d509a692492da,0x64b3d92d925928b3,0x192c9492091492ef,0x550068245259009,0x90160aa4663318,0x7298cc64d39c6527,0x7d24bd42a169185e,0x68e1f057a1715f51,0xc3d249230a9930f1,0x2495f4918a248a8a,0x2145145659659258,0x60e7a59646623659] := by decide +kernel
theorem a13 : Q 104 [0x2200088440003,0x69008a37cf011440,0x4500884517980020,0x1108a2a770e809a5,0x52a5c04918eb5554,0x6acad5a552556576,0x2324900000054780,0xa874a7f01b0110da,0x9dc074363501b003,0x6110d8010000435d,0x446ea1d4951aed4d,0xebb91aee36bb51ba,0xec464932492022a9,0x9c18a5f0558a5793,0xd90180c05588c80c,0x602ac44d34190fa,0xab11f5e669a2b36,0x13426492cb95b2e3,0x6cb6516736592cb2,0x61527c3cc3cc3ca9,0x1fd51ffa4f38bf5d,0xf38c78576a375df2,0x4b5dfbf35da6e1f9,0xc30c24b87d2dc29b,0x8537f387d45a2fe1,0xbb7fcc967345c29b,0x4da2c945a8bd6296,0x292174c55ab94925,0x340d44ea1f98ab71,0x50ba50a42a98a0da,0x514c502c549a2dd0,0x67341924b29a0e94,0x1b24928326249434,0x5c2a89e03148a28a,0x2505160a0920920b,0xc1a4164d2182482,0x4a492508b924929a,0x6b350fce5250a51,0x441b4a290a82c149,0x2496492ca64ba496,0xce0bce64b2422110,0x884422110e805a55,0x113c0002200b416a,0x174aa01100040001,0x12457a15525525,0x529ab4aacf273249] := by decide +kernel
theorem a14 : Q 112 [0x16,0x2c000b17009800,0xb16acac702d00,0x2c06d00002c02d0,0x42a39d622aabf939,0xf2caeca7cd3cb3cb,0x2cb2110884422110,0x88745a0b22ba552a,0xdc22000880e8b525,0x5f80880020000800,0xea48df42aacaacaa,0x53569559e4e6cb20,0x2016075455be15,0x58f1455fc5225140,0x4592205905905860,0xd20b2690c1641652,0x49248a55bc1555f1,0x250a49148c512491,0x48c512454308d3e1,0xa2b8aa84d099a2b3,0x7d3596496d325d24,0xb6496ca2c864b640,0x110110004000000,0x2091c046ba44a,0x254ad52949e99423,0x24900b4717e1100b,0x45e61117dd0b0000,0xb5602d0151e020,0x16004002c216168,0x76e2f2aa7e546494,0xf9a7967911924805,0x800b001613beb8b4,0x2ed028af0098000,0x2c262d01654f8168,0xd8b40543a001601,0x601610154ce288fd,0xa8cfe447c92494f,0x9a79523f2c924800,0x201bc2c2c0a280d8,0xab61553e2ac929ff,0x54851458a5f14114,0x514534934926566c,0x6cd51f9ac9a23349] := by decide +kernel
theorem a15 : Q 120 [0x22,0x110884422110e805,0xa55113c0088000b4,0x16b1f4aa01100040,0x1201227fa15525,0x525529ab1b559e48,0x64928a28a28a2e82,0xd62eaac3d60e8a2f,0x34510da3ea28a2f3,0x75155179ba135612,0x7b8ac564925b2996,0xc1ee5b67e7b2f249,0x4514514517416aff,0x555ee8a2f3451751,0x5514517426ac2e84,0xd58469f08ac98996,0xca65bc8796d9f998,0xc924001100005a41,0x3088440440010088,0x4422110e80584d5d,0xe9550800200250a3,0x5525529aa4ab4aac,0xc22325921145e611,0x884404c22000001,0x6a40220008000444,0x913bd0aaab9d55,0x1aac3569559e4464,0x92016002c5a01600,0x1700d800b168002c,0xadf01b1681680800,0x580580282f142939,0xf911f24aecd7cab5,0xf9a796492404a141,0x149101015209ac2a,0xb7d24904854a2509,0x84c69c567ca63269,0xe12aaaaaaaaa03e,0x55af2ab3e525519a,0xaa96d55406acaaca,0x5b5536aab0aacbc9,0xd6d555365b01c329,0x2c9bf296d54d92d1,0x7296e1bb7b2f2793] := by decide +kernel
theorem a16 : Q 128 [0xb00,0x176df3c5a016e800,0x5c026002c262d000,0x596fe0362d02d010,0xb00b156ee01602,0x85293f223e495d9,0x4f95aff34f2c9248,0x806d0440080a961,0x56fe924824a2dbd2,0x89284c264ae2d5e5,0x3193487099249011,0x56ee0c5b782ac5b3,0xc9ec80c0602ac464,0x3603110558882683,0x21f4a3e0ab11f5e6,0x69a2b3613426492c,0xb95b2e965b28b21b,0x2c96592aaaaaaaaa,0x3e56bf2ad5e5255,0xc5faaa96d55576ac,0xaaca5b5536aab0a6,0xf12ea92d555365b0,0x1c3292ca2f296d54,0xd92d170a6d37296d,0x96b4f48569255246,0x8aa2a102d258559a,0x816924102d24124,0x2a081628aa62102e,0x2d1e130a7022f198,0x3334984a59fa50a4,0x85d2156a852494c2,0xb597ac9e62ad8563,0xe94290aa628370ac,0x5d284505e305287c,0xc502e157facdc864,0xb24965325843c96c,0x92492c989450d170,0xab2f80c5228a2c3e,0x2914283c515ee28b,0x504904905860841,0xc164d21824824a49,0x2290b924929856b3,0x593ce5250a51441b,0x8560e943141642a1,0x8292492c92594c96,0xff25b3dc72192c9] := by decide +kernel
theorem a17 : Q 136 [0xb00162d,0xb000b804c0058b,0x400165e380d8b40b,0x4041420160160b50,0x842a3df911f24aec,0xa7caeff9cc3f2c92,0x4808228228220202,0xa5855e3a49211290,0xa49485284c2630e2,0xede661e32690e12a,0xaaaaaaaa03e577f2,0xaede525579aaa96d,0x55406acaaca5b553,0x6a96cb6a80d596b6,0xaaa9b2d80e194968,0xef55365b25a2e52d,0xaa9b94b603c98058,0xb08802e0130016,0xb16acb9f02d0,0x6c5a8008005805,0xa14a6eb11571fcae,0xbf9257653e637cb3,0xce4bc924221108a2,0xf308844221d1682c,0x8ae9550b08808a20,0xe8b525cb808800,0x20000ea002452f42,0xaaba754954a6ac6d,0x5679199248103a04,0x2c0ea90b9855cfc,0x5172f14892922922,0x4905460b0c18d82,0xc9a3304660929249,0x24542e0ab8f89285,0x248a46289248a461,0xb1549150c36284d0,0x99a2b355349bc792,0xda64ba496c92c668,0xb1992c661145e611,0x88467a11000000b,0x5201100040008840,0x4a16855570eaa8d,0x529ab4aacf223249] := by decide +kernel
theorem a18 : Q 144 [0x30bc3a184e983e0,0x6c00110e8450000,0x443a114000d87422,0x1b60bad6efeb50da,0x87512792a35dcad7,0x71b5db2bb19aec92,0x494514514517581e,0xc07557febf745e68,0xa2886d1f5e68a288,0x6d17436ac25677db,0xec924b7496c92db6,0xc679972490004400,0x5a490f00008802d4,0x8044044040040049,0x7be8555955954a6a,0xd2ab3c9cd9642211,0x884422110e805a5,0x52f9c008808802d4,0x8044001000040049,0x20e8555955954a6a,0xd2ab3c9cd96402c0,0x5802d00b168b804,0xc0005a0162d597de,0x5a000580da00160,0xb410a8ff588abd7e,0x4e7cb2bb29f34f2c,0xf2cb2c80004921e8,0x2292f9c0a92c2afb,0xd2490490a9415485,0x46633187298cc64d,0x39c652492297ce92,0xf7e0abd789285229,0x14a28922914a18a0,0xd2454308d3cd0d9,0xa2b868ae00d4269a,0xcb24b6992e925b24,0xb65162325b211088,0x742295088000005a,0x9008800201100200,0x250b42aabcf5546a,0x94d58daacf223249] := by decide +kernel
theorem a19 : Q 152 [0x8a28a28,0xa2e82d9ceab37d14,0x5e68a2ea2aa2f345,0x109a3ea2e84d584b,0x2f08ac95196da65b,0xa4b6cfcc464928a2,0x8a28a2e82d9aeab3,0x3d145e68a2e82d58,0x5145d45545d09fb0,0x8d3e11592a32db4c,0xb7496d9f988c9240,0x440440440b416c87,0x4826884422110884,0x4228b31c3a2d05b2,0xfd2a826c7762b808,0x800200008009163c,0x515525525529ab4a,0xacf2232490884422,0x1101b0880000004d,0x2011000800010012,0x2c3ac23aa4aa4aa5,0x35695591988c9240,0x65b808801b002200,0xd44ce002c000d637,0xb0fc000061781680,0xc0f0020002bf8f5c,0x4be995e8944a29aa,0x532866492194e2d0,0xc9f00360064bb23c,0x5a1b64380980d800,0x5a8ad8cec3701b1,0x680580d801b0db01,0xc0d43708082d4aee,0xc7f11aec95d92bb2,0x9aee95db2492931d,0xd0452440016a2674,0x915ab1bd8cea2493,0x7d24bff5104115b,0xc79e25784c261309,0x94c64664384862f8,0x2d8ae006ed0000c4,0xf62380984c000008,0xd15b0fd86e036006,0xc6a000d86d7ee020,0x20b52495d92bb25,0x76535dd2bb646623] := by decide +kernel
theorem a20 : Q 160 [0x4517,0x984422119e844220,0xb52011002210,0x40048b6e8555a,0x7ea92a94d5a55679,0x399248b6dbe78b45,0xb6816803022db5a6,0xe2d00b0000816978,0x58b402c5a9a4e2d,0x1d01001058b5f89,0xcf127119aeca78d3,0x8b2492806d044000,0x21920734bd249289,0x24125098a38338c3,0x91b8c8a4384a4924,0x9349c19154d1f4a1,0x4929118aa4524815,0x1548a40cf62a9185,0xe70de6428264a8c9,0x6d325c6c96c92c86,0xcb24964a4aa4bd49,0x1a2a8a840b490a82,0x67ba48249040b485,0x4102e0aa42102e34,0x5e131a7298cc199a,0x4c25429343d242e9,0xab542924a667fcc,0x506e1677a50a5a86,0xe148553140b859ce,0x28a5a798a05c2cd7,0x68388c96492cd64b,0xa496c92492c95125,0x10b8567fc9145245,0x19bf245199f05049,0x4906860d20b2690,0xc124124221108844,0x22110e805a55113c,0x22000000db3dd9de,0x95402200095a0010,0x11167d0aa92a92a,0xd0d5a55646623249] := by decide +kernel
theorem a21 : Q 168 [0xe80000036,0x1d08a803a0045140,0x10007422eb73d,0x42f3ad52b1b0e035,0x180e5603a406db5d,0x88c064924a28a28a,0x28ba0b6f3aaddf45,0x179a28ba8aa8a288,0x4d1f517426ac25df,0x84564a8cb72b2dd2,0x5b6dfcc464920001,0x10884422006d2011,0x884422110100884,0x422110100e809cf5,0x5dfc3a03695577f5,0xaaaa35656ad2ab75,0xd56576232490e800,0x361d08a803a00,0x5ba800007422eb7,0x3d000185d75aa563,0x5fc06a301cac0748,0xdb8ebb1180c9249,0x45145145175b7edb,0x755b5e8a2da74517,0x436a86d145d0daa8,0xba1b6cfddfcb9f08,0x9bc951932b0a3d2d,0x976c78cc4649304d,0x625001640228d871,0x2175e28d7f835064,0x5412419183482c82,0x4f0c660920929249,0x24535de35bdacf13,0x57d26aba49148cd6,0x2a9248a466b12455,0xdfda9e5cf9ac45c7,0xd437a8af5f752492,0x64613fa596492466,0x3324901100002d05,0xb4dd208844221108,0x8443a2d05df3d2a9,0xa8e0220044200008,0x916fd0aaa8d525,0x529ab4aacf223249] := by decide +kernel
theorem a22 : Q 176 [0x92490115cce0c,0x72f82ac464f64060,0x31105588c80c0602,0xac44134190fa0ab1,0x1f5e669a2b055342,0x6492cb69b2e965b2,0x8b21b2c96592aaaa,0xaaaaae5701b93dc8,0xf2b8fe525519aaa9,0x6d52da6d501ab2aa,0xaa6d36aaa0356556,0x52daa9b01aed4df2,0x92d22eaa6cb64b15,0x3ca5b56edf296d96,0xe3700001145c1e02,0x28a4022022022880,0x8bb8bf482600003a,0x80003a9183d25155,0x1aa4ab4aacaa2301,0x9249203a000d8035,0xbb3808801b00261b,0xfe0000000b0000db,0xf303a13fa6b7a717,0xa254ad5299433449,0x2480d844389c00e1,0xf70b84436e0f0000,0x161b01b5ab7dc00,0xd808000360161b6f,0x3a00160361b6dbad,0x4bfea1d5acee0711,0xaec95dead774aed9,0x5d92492114717e11,0x884422110e80d82,0xc8ae954d7708a200,0x3a036937bc0440,0x2d4000100122fba,0x13baa4aa4abab569,0x5591988c92607400,0x20bb3c0ea8d775ab,0x7fdbef146f7c5125,0x146efc8a36be4893,0x57c1241241d58348,0x2c8cc46092092007,0x400006c3a1150000,0x101d0114500d801d,0x8bada750bdeb54a,0xc6ab80d4603a4064,0x80db6bb1180c9249] := by decide +kernel
theorem a23 : Q 184 [0x49248a76,0xba505767c4ec74a1,0x48a4528628034914,0x8a51449150c234f3,0x42668ae1b006a135,0x56692492da64ba49,0x6492d9458cc96480,0x880022881682dd1e,0x9044221108844228,0xbabc3a2d05df3d2a,0x9d7e022000800020,0x2493742aa4aa4aa,0x53569559e4464921,0x108874233d088000,0x4d20110004000,0x10012497ac23aaeb,0x75546acad5a55646,0x62324908a2eaf011,0x440002a3d2493845,0x10000004d2088020,0x4404404004174d56,0x5551aae575707ead,0x2331192480880880,0x88011000547ebd30,0x160001cfe0001b0,0x2d1400000000a87e,0x9ae9a753a25393d4,0x8d529943324901b1,0x680d801b003a7dd2,0xf6b1686dd1e02603,0x6000026b573b80d8,0xb7573380d801b01b,0x5a0020b548fba1c,0x46bb2576e475dea5,0xd774aed924941141,0x14110004924e3a69,0x2d5cfee774928947,0x2fa4904a7f4a1309,0x8e3f84ca6323321c,0x24000000361d08a8,0x3a0008874228000,0x7422801686c3a11,0x754eea5dfd6a958e,0x6f01a8c072b01d20,0x3657633018cc6633] := by decide +kernel
theorem a24 : Q 192 [0x2492,0x4943395524815154,0x8a4944ac5522abcd,0x293d8aa455798a2c,0x5502d57a7ca4cb4c,0xa4cadbc1788d964c,0xa4a0da45229148a4,0xb3e0d83af74f4749,0x250179fbcdde5f39,0x552ca3c7d251441b,0x5ffafde690a333ec,0x492492f07a4925b6,0xdb19fec926492407,0x3c9c18f1f0558f17,0x93d16447d90180c4,0x7d7982ac47d79822,0x8321f4cbe0ab11f5,0xe628afb161141649,0x2cb77fb2c965b6f0,0x5ffb6592cb255a55,0x8daaaaaa80f1787c,0xaf079495466a96d5,0x2df3f354b6cb77fa,0xa5b55501ab2aa5b5,0x5365b08f80f99496,0x65794b6aa6c9782f,0x94b7ce6be52db2dd,0xee11088442211088,0x7402d2a9dae11000,0x44016a4022022020,0x8009253d0aa92,0xa92a94d5a5567911,0x924805800b000058,0xb45c026000002c5a,0xb3bbc00d80d82d00,0x2c02c16ee7410a,0x947588aecfe447c9,0x2bb29f34f2cf2492,0x48000482293b5c0a,0x9615dde9248249db,0xe9282c09d8f0984c,0x61ca633093447094,0x514514517416ee75,0x5dbe8a2f34517515,0x514517515517426a,0xc293f84564a8cb65,0x32dd25b67e623249] := by decide +kernel
theorem a25 : Q 200 [0x11440440,0x44076d7b3a4f4700,0x2c401108844221d,0xedafcf4aa7e3800,0x2088091a9d654956,0x954954955b7888c9,0x24221100b08cf422,0x1144000075200080,0x1044048d3eb2af,0xbf5546ac6d52556d,0xe223249002288000,0x6c36f5f480020011,0xe84110884517db8,0x7402edbeba5502df,0x5efa701234bad555,0x1ab4aa4aa4aadb5d,0x88c9242211088443,0xa114a84422022880,0x4d200080220041,0x1012347a15baa4aa,0x4ab4aa4aadb1988c,0x9242211088443a2d,0x4aa4b38440011440,0x7520880200110104,0x40492beb2adb55b6,0xad2a92ab6f1bbbb6,0xdb600000b416a000,0x7422080000e8450,0x7400e845433fa152,0xb1f3e035180e9019,0x2036df2230192492,0x2db5f2e1116a37cf,0x88445b9f60ebdc5,0xa006c002d05a05e6,0xe00b43b8000361d4,0x181e2d16ac67743e,0xfc2afc5f1f8938d2,0x4938b6f119924baf,0x877436f7f76d75ee,0xef6f75ecee86debe,0x13b5d85e7ef2fb5d,0x793ba1b0dc21b603,0xc2957337bd5c4649,0x2f0fa4925b6db249] := by decide +kernel
theorem a26 : Q 208 [0x10440082282210,0xbb3a5ac11e07e924,0x1251408369426131,0x872984c646623848,0x8808a202205a0b8,0xba500f088442211,0x45e611088745a0b8,0x1ba5540bc0440010,0x3a1001236ba155,0x25525529ab4aacf2,0x232490884404c233,0xd08801100016a402,0x20008000200246cf,0x42ab0275546acad5,0x8daacf22324908a2,0xf308845108844221,0xd08a542211440000,0xea4001000020880,0x91b1d65603eaa8d5,0x8daa4aace2232491,0x68b45a05a1d03022,0xdb602e2d01b02d0e,0x80818038058b73ff,0xc5a2d74040362d16,0xa845ab1aff111e24,0xe2fe75d938857f16,0x492500da08808228,0x2210c9403d240e80,0x3a490a947fba4820,0xda51290a4a13098f,0xdf84c0abc64521c2,0x649240457ff831fe,0xe0ab1fdf27b20301,0x88fa0ab11f5e727a,0xc0623e82ac47d79,0x8268321f4d6e0ab1,0x1f5e669a2b361342,0x6492cb69b2c29ecb,0x6516436592cb2555,0x552dab1b55501f2f,0xe795fbf292a8cd52,0xd96d52daaa80d595,0x52daa9b2daa5b54b,0x603babaa5b96b6a9,0x6d54d96c070ca4b3,0x57ca5b55364b45ca,0x5b86edf296d96fd7] := by decide +kernel
theorem a27 : Q 216 [0x62038fde,0x2cfa2bf157c2c53f,0xb85598af451c371,0x3f170b8589b86f43,0x3e08f9e6e2b9fdbf,0xedf7cd2f158dec3f,0x1451573e2adfc559,0x8a2ab1c554f8ab31,0x4dfe2919c5163c4b,0xd464924cac31f1b6,0x59198cc92624e3ff,0x867c47e22f10f883,0xc3fe1ef0ef873c37,0xe1af0cf863c2fe16,0xf0af853c27e12f03,0xf803bcbdddee7767,0xfb19d86ebef5e3ac,0xbd64eadf513a87d2,0xde6f784790c92493,0x5861e96592494925,0xd1548a2070b0879,0x14514514e62907f1,0x4582c83b82482482,0xc306905934860920,0x9292490b924929a0,0x6972945104d28a72,0xa0b395cc179f4925,0x93e94fda7d645623,0xf494924924954929,0x2249205449029589,0x534d8826ac1be526,0x5ec3cb4cbaa7f754,0xecb265d538442211,0x8844221d08a5422,0x1101100001348044,0x1000040048ddeb,0x8ea92a92a94d5a5,0x5646623249011002,0x200440440d6ece00,0x208e000000006c0,0x5a001b9d0afd419,0xd128a6a944a650cc,0x92406c00d801b168,0x105f82b80d80002c,0x4c05ac0fc5ae808,0x800580dac406d6,0xa6df82788d764aec,0xa6bba5764aed9249] := by decide +kernel
theorem a28 : Q 224 [0x122122925,0x129ca4110004064e,0x91b1cf8cba8824a1,0x30984c2653191988,0xe12000101525858c,0x7a892112530b20f5,0x3949426131872984,0xc64d21c242442452,0x4a25214020880864,0x81d187490494903c,0x2613187237191487,0x90000927bc0a961,0x62fea2482492808b,0x1ff53950984c61ca,0x6330934870909149,0x2ee9253290a00041,0x143240e8bba49049,0x28cc6633187298c8,0xa738c8000805c2c7,0x1e03225148a48812,0x412416183482c9a4,0x30490491a3efb42f,0x28f7aca3ce96c2c7,0x7f0000d8475c1c2d,0x71639e2e1761638f,0x8507504ddb6db6c2,0xc6fc5245249298b4,0x8ac8a331490485e0,0x8b5f58db83a35e0e,0x7469c1d436684f0,0x2c1b702c14cbe8cf,0x9b197d18f0630fa2,0xfe0c5df40e10fa82,0xf3fdaed457b615ed,0x3c7078b790c9249,0x24961865e9659249] := by decide +kernel
theorem a29 : Q 232 [0x92210152585,0x857a4920a2494154,0x85250984c61c0cfc,0x2632690e129499d2,0x42a012442181d0a7,0x49049492fc261318,0x7298c8a438480025,0x25702a4b0b09f492,0x4124941548542613,0x187298cc24d21c25,0x2485c9249495c5c8,0x1d0974920925198c,0xc6630e5319148719,0x2e1646f8589b,0xcc28fdc55a2627c4,0x28b10a28a2a34934,0x926866c6cd64d219,0xa49a4800000475c3,0x61d11f70dc59cd14,0xd80007422b5000,0xe844d0006c3a113,0x4d15a3456a134564,0xa8d772b5dc6d76ca,0xece6bb25164e524f,0x59491d2d23fe98b8,0x5d8591b83a19f902,0xc47db61645e29229,0x24b0c5a45645118a,0x480004054961633e,0x92412522749487e6,0xd21781317d250984,0xc61c265319348709] := by decide +kernel
theorem a30 : Q 240 [0x1249,0x24b19caa92a92514,0x5522925145522949,0xe9a6c5504d5947ca,0x4ca53969959f446c,0xb26525145145145d,0x5ca5d583fa28bcd,0x145d45545145d455,0x45d09ab08d3e1159,0x39d72d94cb7496d9,0xf988c92400000880,0x587402d0a1300160,0x44221d08a000442,0x21d08a0110130e80,0x9a345668acd159a2,0xb34570de3c672386,0x9859846708cd1633,0x492492c672aa4aa4,0x9451548a49451548,0xa527b1548ab28f34,0xd94994a72d32b3e8,0x8d964ca4a28a28a2,0x8ba0b22bab077837,0xa28bd3d145d45545,0x145d45545d09ab09,0xc7c562b24924a61a,0x7a59646623249491,0x2123f496b14786,0x3a4928106d252874,0x949fe681317d2509,0x84ca1c2653191990,0xe120221108800001,0xb0dc2fd208844044,0x3a12b51088451798,0x44228c9dc3a01695,0x41363bb15c002002,0x238bad5551ab4354,0x95695595d88c9252,0x4a4de924400874cd,0x89fc2dd241250984,0xc2613298c8cc8709] := by decide +kernel
theorem a31 : Q 248 [0xdcedc,0x16139d782c260b9d,0x3ce7c361b7af84c3,0x7086c260b9cb84c1,0x738fe670f37f9bbc,0xdbc26138437ca67c,0xebf3071192532490,0xd7d2cb24920362d0,0x1b16805809a8404c,0x4c0098026cf35f0,0xb0580023632e004,0xc0400411a7578499,0x7f88e1261261a616,0x492402c0058005c0,0x2605b680b463c0b4,0x2c06c04004002c0,0x2d622cd5d0a74fe4,0x47c92bb29f34f24f,0x2c9248b45a0362d0,0xb16a845a2d02d00,0x60402c0b6d010318,0x701d01001058e8f8,0xcd3f111e24c253c7,0x4bf8b2492016002c,0x2e013000b416b4,0x5fc0b4000b01b400,0xb00b410a98f588,0xb347e447c92bb29f,0x34f2cf249248b45a,0x160260162d58829,0x97168168168c0805,0x8005a0b40c5dc074,0x9a02d082c987c5,0x9c4e78b3094f1a71,0x6596667f3371188f,0x139f332f993cc7f1,0x11f273c44731739c,0xc3c47ccc1e5ffce3,0xce2838b7c23f119c,0xbdc6704fc5eafcba,0x1da0ec7f41932ef9,0x73cb7e5afcf2b37e,0x5064f32cf963cafd,0x697f397a0c9e656,0xf2af2654f29f58a5,0x8a485cb94925a070,0x874a14a298a0da51,0x4c502e0a72798a05,0xe32974188d06492c,0xa683a506c924a0c9] := by decide +kernel
theorem a32 : Q 256 [0x5816ba00b80,0x4c0058b402c5a02d,0x10701b1680d8b404,0x2c02d420160160,0x16a1169de853d3f3,0x327e495d94f90e7f,0x34e7e59249a6fd35,0xed05db4679ff82e7,0x5e1305da0bb718d7,0xc3fc376d33c161b6,0x8786c160b8698f8a,0x71cf3f32f98f9249,0x253a5fccd9649245,0xa1ba5b8b402c5ba9,0x5e2d16816ba06040,0x2c0002061ee03a02,0x20b1e5f1a53e22,0x3c4984a78d38b249,0x2016002c0b4162e0,0x13000168058b5687,0x7816800160368000,0x16016821536eb116,0x93fc9cf9657653e6,0x9e59e596591686e9,0x2e2d1682e91e2dd4,0x870537e2d02d02d0,0x5ea2f82016000103,0xe701d01d3e80b42,0xb26bf1a3fe223c4,0x924a78d38b249347,0x7a37e168cf85d45f,0xd3f79f78b3a79b38,0xb85c2e8d3c37e1ae,0x2e3885f4571ffc17,0xf3ddc574b8ac9716,0x1a2786c514514584,0x5058a2a69cefe777,0x1711417447a1fcc5,0xce649249ac38f4b2,0xc924924d0de85e1b,0xa13836ea0f82e82e,0xdb8160a6fe81f40,0x7074ffc1c0e9fbcf,0xbf4e7e6bf81c0e06,0x19f05705edfad799,0x1fb6db1dbe7cf3df,0x98788c92492986fe,0x965924900b001600,0x1700582c04c02c04,0xc02d73a33e006c04,0x2c5b6cf5c02c5b,0x6cf3d638773c79df,0x808214ecfc88f925,0x7653e49e69e59249] := by decide +kernel
theorem a33 : Q 264 [0x1308809800d1,0x400d800368b83c02,0xd00016002c04c260,0x168559d83ec0e000,0x9809a00260268d3f,0x3a84d173c2a35d94,0xe119c31b872bf08c,0xc663301101100000,0x3605a80088011005,0x7fc64e0011cf0000,0x1f7d0b7d12ab4e8,0x944aa53286649201,0x6002c002e0130000,0xb471c0b4000b01b4,0xb00b4002c02d,0xa7d7588b5f7e447,0xc92bb29f34f2cf24,0x924ae6bdf5e75cae,0x61aefae542b936ba,0xe2d73d429249730c,0x1625e817ce6bd2c5,0x24e0758c53955c7e,0x6b7e92e57314e504,0xf9adbae5730d3e7c,0xe504e11bcd167a09,0xf249a49b5af85475,0xa787987984469be6,0xb3fec6fd47ce2fde,0x7067e5f1f0ba9dc5,0xe23e4e6d17657fbf,0x3acbd63eb0f57f86,0x18575f088d68f0fa,0x5b86aef56fab3c27,0x38447ea75cf8fe96,0xe1aaf921ce631711,0xc2488eaae4d53ea8,0xe2db4537c01477a0,0x780586e76e026016,0x1ba9f80d8002d623,0xe0360376bdfc02c0,0x6d42193e0360376d,0x4dc02c06c3752f50,0xeb5270105a9efe67,0xe235d92bbd5aec95,0xdd2bb64924174d7b,0x4176d1be80e0b9db,0x86c17682edc636f1,0x170ddb51f0586ea2,0xf0d43c160b59f82f,0x14e79ede66e23249,0x2490ebd2cb24922d,0x5d41c5a0162dd4f,0xf168b6d168030201,0x600010310f01d010,0x1058f5f8d3df139,0xe24c253c69c59249] := by decide +kernel
theorem a34 : Q 272 [0x1613b1f8,0x584402c515e8580,0x9800000b09ad1570,0x2d02cfe0362d5677,0x2c02d000b00b4,0x2a07d11fc5183f35,0xe7e49249e69e59e4,0x6649211088442200,0x6d2088451be78,0x44221d16a29501b0,0x8845179844228d9b,0xc3a0260bbe7a5559,0x9c001001240bad55,0x51abab5495695595,0xd88c925145145145,0xd05d97d58f7a28df,0x3d146caee82ef9ea,0xd93d144261315a2e,0x84d515a03e11592a,0x3249f9d3f367e623,0x24900bb23d8fc221,0x100b1457ac4e0260,0x2c26b453c0b4,0xe2716a00005805,0xa1402c02d0a80744,0x77145ffcd77f9249,0x29f333e59e466492,0x8a28a28a2e82ec6e,0xac79d145e68a21b4,0x7d45145d09df3d58,0x5d09ab09ffe11592,0x496ca65b9996d9f9,0x8cc9245d45628a68,0xac5345c2d87cd14d,0xc2acd01480f9c3f9,0x14540514514fee8,0xa0b145145de8522,0xf814166d75cd2496,0x99b49ac9a3334934,0x936bfe68a68a68b6,0x2f3458ef8acd5458,0xfb8ae2cfa8afb375,0xd45375355d5134d3,0x4d34d35535134d15,0x9a68ac567ef35535,0x115bccd34562b361,0x34262b17b92492d3,0x45d28b6516734592,0x8b270058c01606d7,0x6785ec2d89f0bb0b,0x61f170b8170b83b6,0xdb616c2e2d73c524,0x9298b48ac8a33149] := by decide +kernel
theorem a35 : Q 280 [0x75d75db,0x416457b5d01c7fdd,0x76faf6bb6ba0376d,0x76d7406eda13158a,0xc06ab4f3924dd5ca,0x7757a7e623babb24,0x9292491444f4ad2f,0x59a3c01a4a148a4,0x528a27522914a280,0x349150c234f34366,0x8ae1b006a134d249,0x25b4c97492c925b2,0x8b2192c901108844,0x5a402202288,0x44201108a2f30884,0x5175787402d2aad3,0xe0008009277d1aaa,0x8d529aa4ab4aacc2,0x23249492492c6486,0x2a91495492054552,0x292514552294803f,0x62a9155e669b1541,0x394994a72d32b3e9,0xcd964ca48000c925,0x3290a40a4928cc66,0x33187298c8a738c8,0x927bc0000b52,0x110110100880100,0x1d4ad2e855595495,0x4a6ad2a93c88c925,0x249248a227c16bee,0x2b8aa49f3e924523,0x1448a49148c51549,0x142b86c550acd0d9,0xa2b37d34924991a2,0xe945b28b25164345,0x920220591c01add9,0xc00980026008af80,0x2d0000d816a000b4,0x168f003605aad0e,0x827430f55ef44,0xad5a255299433249] := by decide +kernel
theorem a36 : Q 288 [0x4d8be,0x130584c161305f23,0xb9dfd81e6de13058,0x4c1613b6bdb3c576,0xc70982df4e1305f2,0xb0984f909f2b325,0x46492494c3cf4b2c,0x8cc46110000006c3,0xa115007400110e84,0x500000e8450003a1,0x1510aeb54acb5f80,0xd46039580e901b2b,0xb1180c9249492492,0x864e62a914954929,0x118aa45248151548,0xa40cf62a9155e669,0xb1541394995a72d3,0x2b28b11b2c9949b6,0xd0582c8ae0bb4176,0xe320f05da0bb6fae,0xbb71b4177cfb416,0x13158ac176e20bc5,0xf684f249c6394fe6,0x23c63d38c7649252,0x48a227a494166af3,0x149148a50a51456a,0x452291509a1b3456,0x9453150d98a84d34,0x92496d325924ba49,0x6ca2c864b2524924,0xa19218aa45255248,0x151548a49488c552,0x2949ec5522abccd3,0x62a827293294e58d,0xcaca2c86cb265252,0xa954aa5500d2b254,0xaa4955524b19122a,0xa6d25524a28aa452,0x4a248aa4a5266e2a,0x9186c5523154eaaa,0xaa5bbafaaaaa03e6,0x69f2c81d579dd7d5,0x5603eaaa03565565,0x2dab6b755501ab2a,0xaa93480e197a0e84,0x794b6adabc91e337,0x94b6a93296c076a7] := by decide +kernel
theorem a37 : Q 296 [0x1144002d0,0x5ce3d200001244b8,0x8844201108a372f,0xe8b6db8fa5502ee,0x1f6ef01042aaa355,0x954a6a92ad3c88c9,0x242211000088440b,0x520884422110e805,0xa55283c044221101,0x88440403a01695,0x4a0742aacaacaa53,0x569559e4e6cb28a2,0x8a28a2edb3cf5643,0xe8a28a2edaadc9d1,0xe8a2fb775155175,0x15518468e4a8d964,0x92987de91988c924,0x582ea7e0160b00,0x5802c0002c002c0,0x4002c5b6df5c02c5,0xb6dc7d63877707b7,0x38082150ffca8f91,0x1c253e49e69e5924,0x9b6d22b82c160bb4,0x176e321709df3ed0,0x5da0bb615584edbe,0xb82c17c84c160be4,0x178bed0ee4a8f18e,0x23f994f18f4e31d9,0x249092c2ce1d0000,0x9225c0a92092b8b,0xa4ae1f36b83a9ca0,0x824378a2c2613187,0x994c64d21c24000,0xb058002c3b59cdfc,0xb7f8b8005808,0x26004c02c176f701,0x300b05dbbd738763,0xbb73808216151924,0xc253849869859158,0x8d22889e92494d3c,0x7b07cdde7298be91,0x48a45229156df507,0xa21c50de7da4faf4,0xa29ca05a514e504e,0xb3949ff433a17c5,0x158a33f249249258,0x61efa59646643249] := by decide +kernel
theorem a38 : R 304 2 (p [0x8a2001682e7,0x2e90088002000442,0x1108a372f0e8b6d,0xbeba5502ee2f6f70,0x12453a15551ab4aa,0x53549559e4464928,0xa28a28a2edb3d756,0x44e8a2f345175155,0x14517515517416ac,0x289f85f64a8cb749,0x6ca65b6718e23249]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18)))))) (A (A (A (A (s a19) (s a20)) (A (s a21) (A (s a22) (s a23)))) (A (A (s a24) (s a25)) (A (s a26) (A (s a27) (s a28))))) (A (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33)))) (A (A (s a34) (s a35)) (A (s a36) (A (s a37) (s a38)))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 306 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x1d75d75d76,0xd098efedc9ba3b70,0x18ebdd7726ebb6bb,0x6e4dd4d80dd75db5,0xdb726ea6c06e86d6,0xae9cf0192c56ebb4,0x580cb64b1d3b2a35,0xbf94d6ff4adfd955,0x79cd6fecb2c86c73,0xe1b0986d39e131cb,0x86c261b098e3e11c,0x3f2c26c0fe58dfc2,0x69b0df2c6efcb09a,0xef961b4d86d361b4,0xe786c361b5d86d16,0x36f4582dc36b574e,0x7c28b157aec2be8b,0x25464cad55f1b557,0x8d9d55ecaabc4649,0x2aaaaaaaaa03e46b,0xf28d5c69f296d51a,0x3aaa96d55406ab2d,0x594b6aa6d55406ac,0xaaca5b5536038496,0x9b7153a2d17296e1,0x4e7924a93ca6a4fa,0x549ecb35ce6492a4,0xf2467e3375da77d7,0x632f1938c7d76317,0x1878c1d162ff17b9,0x2c5debb5d8b9d769,0xb5da6d762df5d8b5,0xc59ebb25aed769b5,0xda6d762c75d8afc9,0x6bb25aed169cf458,0x2dc962b7458abc96,0x9b7153a2d16cb24b,0x4c05f4b2cb2c8cc4,0x6cb229f14b8a3c50,0xe27f13b89bc4ce25,0xf12b893c48e23f11,0xb88bc44e21f10b88,0x3c40e1ff0fb87bc3,0xce1df0eb873c38e1,0x57057931325a6027,0x3db2c8ccc6492bb0,0xdfaec36ebb0d7aec,0x34e19f45865c965b,0xc7861c2fe1775da,0xec2debb5daed764b,0xb392cb6bb4daed7,0x6bb5da2d764b2dae,0xd36bb5d857d168b0,0xab92cb6bb4d853c2,0x8e8b053827c95193,0x2b00bc6d96466732,0x4924909f84dd1612,0xf45849d1611f08b8,0x43d1610707fa2c1e,0xe0ef547839d160df,0x6b833d51e9b063a,0xa3d160bf45a2d169,0xb45a6d168b45a2d1,0x69b4582dd168b45a,0x2c15e8b053827c94,0xf78ce4600fa59646,0x633198cc663304b8,0x23f674821e37b303,0xfaabc0ee06f03381,0x7c0ae496c67b3a76,0x604fd9ecc08fb352,0x7ecd49e4ecc07fb3,0xa766be75bfc6f674,0xa93c06fb3a56feaa,0xf52780bc04ea4f27,0x6601f00b803d49e3,0x3d992a4f256fe007] := by decide +kernel
theorem a1 : Q 8 [0xaaaaaaaaa0,0x328f945e5287ca5b,0x54a0eaaa5b55501a,0xec969b2daaaaed56,0x5ab296d54d96c9fe,0x35db2c9620f94b6,0xaa6cb64f725a2e52,0xdaed39e4a8d49ed3,0x527d2a4f64662324,0x952792893bd1273a,0x28a28a28ba4df26b,0xaa4cf263a29b4536,0x8a6d14df2c97e8a6,0xd145369b25ba28f2,0xd125a6cb68a2ea2a,0xa2ef2d55d881c2ce,0xbf249d993b329ec,0xe9d9b23319924a28,0xa28a2892bd14da24,0xa7742649f5492e8a,0x29b45145368a6dd4,0x554514da6dd45545,0xd0da73d55d8b1ddc,0x986d39ea96d7648f,0x5da2d9676653d9d3,0xb36766caabce6cb2,0x8a28a6d1243a28a2,0x8ba1323faa477453,0x68a6d145368a2ea2,0xaa2ee4d14daa5b45,0x368a6d36ea2a96d1,0x7436aaec57ebb459,0x2a3d994f6646fd9a,0xf9f66caabc46492e,0xbaee4dd75db42646,0x7b726e917c064577,0x5dc9baef2ddb726e,0xa6d76ebae86d36a3,0x70186ed0ddb93753,0x6032587bd768b019,0x6c9644f2546b7f29,0xadfe36b7f6555e33,0x5bf8cc6633451453,0x9e8911d145145d09,0x90fd521ba29b4536,0x8a29b451e5a2aa28,0xa6d14d92c85e8a6d,0x144369b51baed174,0x36aaec3cebb4592a,0x3d9caf66427d9d3b,0x36555e2324955555,0x555501907c82f290,0x3c80f296d51ffaaa,0x96d55576ab2d594b,0x6aa6cb63f75552d8,0xd764b4d96c06bb9,0x4961df94b6aa6cb6,0x3ef45a2e52daed39,0xe492a4f29a93c06e,0xa4f6466432495279,0x28a288f9d11efa28,0xa28ba131ebaa3cf4,0x5368a6d145368a2e,0xa2aa28a6d14d86d3,0x9e8a6d14436892d3,0x65b7436aaec3aebb,0x4592a3d9b4f663c7,0xd9d3b36555e23249] := by decide +kernel
theorem a2 : Q 16 [0x7973c79,0xe1c9ce77f4d9ddc7,0xbe76f4d9d9c63e75,0xf3ab9d3c21e74739,0xf9cdce5e72738f9c,0x5ce1e70737f9bdcd,0xde6e736f9afcd2e6,0x37307973cb1e52f2,0x87933c98e49723b9,0x15c86e40f2038f3c,0x75e3871ab8d3c5de,0x24f0cb83dc924924,0x961817e96591990c,0x92514514514da26d,0x745174d9e6c754d7,0xe8a6d368a2ea2aa2,0x8a2ea2aa28a6d14d,0xbb934536a96d14db,0xbcb55762475d83bc,0x951ecca7b3a7664e,0xcd91988c925135ba,0x26af451453689a9d,0x145d059a7d534ba2,0x9b4536134e7a29b2,0x59a3d14da29b4da2,0x8ba8aa8a6d14da29,0xb77268a6d52da29b,0x7426aaec47ebb547,0x92a3d99a1f664ecc,0x9fb365ebe232493,0x3f99dccde6674d99,0x7ccae64f32398fcc,0x6e9b4db03d3662f4,0xda6d365874d96d36,0x4b7c9b03cb62e711,0xb85bc1ce4a8cc4f4,0x924b6db63311924a,0x28a28a28a29b44c3,0xee84cc2ea983d145,0x368a6d36ea2aa28a,0x28a6d14da6cc0eea,0x2aa2e86d55d8b7dd,0xc986d39ea96d765f,0xf5da2c951ecca7b3,0xa766cecc955788c9,0x2512fba25ef45145,0x14512f3ba5df2eba,0xa5cf45368a6dd2e3,0xa29b2596fd14da28,0xa6d14da6dd455451,0x45d45545de58ddd5,0x5d8b5d760df2547b,0x32dbece47b3a766c,0x8cc46492e96bdd75,0xd75db4b4e59fb539,0xee965c0658f75d2c,0x3baef2d369b01f2d,0xd7797cbb726ea6ca,0xfe5775dbb6f2edc9,0xba56f2b3957c062c,0xf10faec18e032d95,0x5ca9e4a8c995811e,0x96591988c9249251,0x2a3a253f45145145,0x1741653754a5e8a6,0xd14da29b4536bb29,0x3a29b4514da28f2d,0x369b5da28a2ea2aa,0x2e84d55d885d76a8,0xf2547b319ecca7b3,0x8decd97af8cc6633] := by decide +kernel
theorem a3 : Q 24 [0x11451,0x79ae7d145d099fbd,0x539ba28a6d14da29,0xb451751551451772,0x68aa8a29b4536ee4,0xc36c0f4e7a49d52d,0xaed23ee86d55d8a3,0xd768b249d994f674,0xecc9d9b2aaf11924,0xa29b44d5e8a6d124,0x3ba9cf4488eaa45d,0x11efa28a2f35cfa2,0x8ba0b3f3aa72f451,0x353a28ba8aa8a28b,0xa8aa8ba13553be28,0x70db84bd21e90725,0x46494c10f1b65919,0x88c925145145146b,0xa6dd099f7d5393a2,0x8a6d14514da29b75,0x155145145368a6dd,0x45545d0daabb18bb,0xb930dad5d39e8ff5,0x4b6bb47baed16493,0xb329ece9d9b3b325,0x55e23249451de897,0xbd14da24877539e0,0xb1cbaa8e746f8c7d,0x145145146ba6dd05,0x9f5d538fa28997d1,0x44bceea2aa2892bd,0x17515517426a8c3c,0x60e1af093b2cb2c9,0x25303fd2cb23339b,0x2cbaebaebae84d0d,0xe9cf019c5dd74cae,0xebb6bb6a73dd4d80,0xdd75db5db726ea6c,0x6eda1bb726ea73c,0x68b137aed16032d,0xa2d19e4a8c929aab,0xe9557b2aaf11aabc,0x9249463a2fd16e8a,0xf0594fc268a74da2,0x7c1644709a6c1639,0x744ba23d10e10f09,0xa1fd0ee130584c16,0x13437a73f93879bf,0xcd9e0b32784cbbe5,0xa72cf82ca6e51f26,0xf84c261323384c87,0xe41f0984c77e131c,0x7f22ff133869c33e,0x10707fa19d0be492,0x494c0ef4b2c8cc66,0x492857427a11d07e,0x837417a09d03e817,0x407a01cffe7f73f7,0x9f9cfbe7d73e39c1,0xcdee6c734f991cc2,0xe5d728b935c93e47,0xf20b8f5c6be2f712,0xf9f3c46492494c0d,0xf4b2c924aaaaaaaa,0xa80f93e39bbcdce6,0xdf55531faaa80d59,0x5594b6aa6d55406a,0xcaaca5b553603865,0x25895e52daa9b3df,0x9edd168b94b709eb,0xcf4e79f24924a606,0x7a59646623249249] := by decide +kernel
theorem a4 : R 32 2 (p [0x22f3,0x79a28a28ba13403a,0x1fcffea9d1d144cd,0xe8a2e96bd1551453,0x68a63d3698745368,0xa5fd2ee96f7539e1,0x34b3b03d2bea96d2,0xae94f4a3a4fd145d,0x45545d0daa33f14f,0xaec27e4a8c929924,0x825e96591988c925,0x14da26af4536897b,0xdd49ba253f5525e8,0x939d179bcd145145,0xd43b9fdd539fa289,0x99d145d45545145d,0x45545d1cfaa33714,0xb86fc26e49249249,0x208fa59646623249]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 34 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x43c41c3fc,0x3dc3bc39c37c35c3,0x3c31c2fc2dc2bc29,0xc27c25c23c21c1fc,0x1dc1bc19c17c15c1,0x3c11c0fc0dc0bc09,0xc07c05c03c951925,0x3007a59646623249]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655015575194881 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_130120__k13

open PEqualNP.Outside.V_meta_130120__k13 in
theorem PEqualNP.Outside.V_meta_130120__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655015575194881 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655015575194881 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
