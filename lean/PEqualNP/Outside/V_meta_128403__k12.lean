import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128403__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
set_option maxRecDepth 32768 in
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
set_option maxRecDepth 32768 in
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def f0_T : Nat := 8599191751763588950
def f0_R : List Nat := [0,1,2,3]
def f0_E : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 0, 2),(2, 0, 4),(3, 0, 8)]
set_option maxRecDepth 32768 in
theorem f0_B : baseOK f0_T f0_R f0_E = true := by decide +kernel
def f0_t : Tabs := ([],[],[[]],[1,2,4,6,8,9,10,12,13,14],[0,3,5,7,11,15])
set_option maxRecDepth 32768 in
theorem f0_tp : TabsP true f0_R f0_T f0_t := mkTabsP (by simp [f0_t,Tabs.cuts]) (by decide +kernel)
def f0_pm : List Nat := [2,4,16,64,256,512,1024,4096,8192,16384]
def f0_qm : List Nat := [1,8,32,128,2048,32768]
set_option maxRecDepth 32768 in
theorem f0_cfg : DagCfg true f0_R f0_T f0_E f0_t 0 0 63 10 6 64 18300341342965825 1152921504606846975 f0_pm f0_qm (toC16 f0_t.cuts) (toC16 (f0_t.kws.map mkKwM)) := mkDagCfg f0_B f0_tp (by decide +kernel)
def f0_d1 : List (List Nat) := [[12297829382473034410,15995904054638992892],[9847833801217706154,18445899635894321148],[13522827173100698538,14770906264011328764]]
set_option maxRecDepth 32768 in
theorem f0_l1 : LevelN true f0_T 1 f0_d1 := levelStep_fast (nl := 0) (nx := []) (decHints [] 0 []) f0_cfg (LevelN_nil true f0_T 0) rfl rfl (by decide +kernel)
def f0_d2 : List (List Nat) := [[8574984534393648896,12297829382473034410,18229723555195321596],[12297829382473034410,15923845361072659708,18374966859414961920],[6192543978356758000,12297829382473034410,14757395258967641292],[12297829382473034410,14770906264011328764,18422818335611355050],[67555025218437360,12297829382473034410,15982393049595305420],[6124988953138320640,12297829382473034410,14770906264011328764],[3674993371882992384,12297829382473034410,18229723555195321596],[9847833801217706154,18229723555195321596,18374966859414961920],[12297829382473034410,14770906264011328764,18374966859414961920],[3674993371882992384,12297829382473034410,18445899635894321148],[3674993371882992384,13522827173100698538,18229723555195321596],[3674993371882992384,9847833801217706154,18229723555195321596],[3674993371882992384,12297829382473034410,14770906264011328764],[9847833801217706154,17361641481138401520,18432388630850633676],[3688504376926679856,12297829382473034410,18432388630850633676],[12297829382473034410,14770906264011328764,18432388630850633676],[67555025218437360,13522827173100698538,14757395258967641292],[9847833801217706154,14757395258967641292,18442521884633399280],[13522827173100698538,13902824189954408688,14757395258967641292],[9847833801217706154,14757395258967641292,17577817561837401072],[12297829382473034410,14770906264011328764,18442521884633399280],[12297829382473034410,14770906264011328764,18445899635894321148]]
set_option maxRecDepth 32768 in
theorem f0_l2 : LevelN true f0_T 2 f0_d2 := levelStep_fast (nl := 3) (nx := (toC16 f0_d1)) (decHints [] 13 [17294067760429531359,16077865998465568781,1004585150195822848,62804164056506144,1]) f0_cfg f0_l1 rfl rfl (by decide +kernel)
def f0_d3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17940362863843014904,18374966859414961920],[8102099357864587376,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18413248040372076424],[8574984534393648896,12297829382473034410,14757395258967641292,17361641481138401520],[9838263505978427528,12297829382473034410,18229723555195321596,18374966859414961920],[9838263505978427528,12297829382473034410,17361641481138401520,18432388630850633676],[2459565876494606882,12297829382473034410,18229723555195321596,18374966859414961920],[2459565876494606882,12297829382473034410,17361641481138401520,18432388630850633676],[12297829382473034410,14757395258967641292,17651002172490708212,18374966859414961920],[12297829382473034410,12731870419501494448,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18394107449893519172],[12297829382473034410,13474975696904305408,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17361641481138401520,18377781652132396810],[12297829382473034410,14757395258967641292,17361641481138401520,17654379923751630080],[12297829382473034410,15914838024376868060,17361641481138401520,18374966859414961920],[10127624197330734220,12297829382473034410,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18397485201154441040],[12297829382473034410,12610271374108307200,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,18082228416801733360,18374966859414961920],[5832250510525092080,12297829382473034410,14757395258967641292,18374966859414961920],[12249977906276641280,12297829382473034410,14757395258967641292,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,18422818335611355050],[47851476196393130,12297829382473034410,14757395258967641292,18442521884633399280],[12297829382473034410,15982393049595305420,17361641481138401520,18374966859414961920],[9857404096456984780,12297829382473034410,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17721934948970067440,18374966859414961920],[11596945995831746800,12297829382473034410,14757395258967641292,18374966859414961920],[67555025218437360,6124988953138320640,12297829382473034410,14757395258967641292],[3472328296227680304,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18429010879589711808],[4539697694678990592,12297829382473034410,14757395258967641292,17361641481138401520],[3472328296227680304,12297829382473034410,18229723555195321596,18374966859414961920],[3674993371882992384,12297829382473034410,17361641481138401520,18229723555195321596],[12297829382473034410,14699973487531969536,18229723555195321596,18374966859414961920],[12297829382473034410,14757395258967641292,18229723555195321596,18432388630850633676],[3674993371882992384,12297829382473034410,14757395258967641292,18229723555195321596],[3674993371882992384,12297829382473034410,18229723555195321596,18374966859414961920],[3674993371882992384,12297829382473034410,18229723555195321596],[12297829382473034410,14757395258967641292,18374966859414961920,18445899635894321148],[70932776479359228,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,18229723555195321596,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18378344610675883788],[12297829382473034410,14757395258967641292,17361641481138401520,17510262536618963712],[868082074056920076,3674993371882992384,12297829382473034410,17361641481138401520],[12297829382473034410,14757395258967641292,18374966859414961920,18388477864458649392],[13511005043687472,12297829382473034410,14757395258967641292,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,18432388630850633676],[3472328296227680304,3674993371882992384,12297829382473034410,14757395258967641292],[12297829382473034410,14757395258967641292,18226345803934399728,18374966859414961920],[3526372316402430192,12297829382473034410,14757395258967641292,18374966859414961920],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520],[3674993371882992384,12297829382473034410,17361641481138401520,18432388630850633676],[12297829382473034410,14757395258967641292,18432388630850633676,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,18432388630850633676],[12297829382473034410,14757395258967641292,18432388630850633676,18445899635894321148],[13511005043687472,12297829382473034410,14757395258967641292,18432388630850633676],[12297829382473034410,14757395258967641292,17365019232399323388,18374966859414961920],[12297829382473034410,14757395258967641292,17307597460963651632,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18432388630850633676],[13522827173100698538,14757395258967641292,17361641481138401520,18374966859414961920],[9847833801217706154,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17577817561837401072,18374966859414961920],[12297829382473034410,13902824189954408688,14757395258967641292,18374966859414961920],[3674993371882992384,12297829382473034410,14757395258967641292,18442521884633399280],[67555025218437360,3674993371882992384,12297829382473034410,14757395258967641292],[3674993371882992384,13522827173100698538,14757395258967641292,17361641481138401520],[3674993371882992384,9847833801217706154,14757395258967641292,17361641481138401520],[3674993371882992384,12297829382473034410,14757395258967641292,17577817561837401072],[3674993371882992384,12297829382473034410,13902824189954408688,14757395258967641292],[67555025218437360,12297829382473034410,14757395258967641292,18374966859414961920],[67555025218437360,12297829382473034410,14757395258967641292,18442521884633399280],[3688504376926679856,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14770906264011328764,17361641481138401520,18374966859414961920],[12297829382473034410,14703351238792891404,17361641481138401520,18374966859414961920],[67555025218437360,12297829382473034410,14770906264011328764,18374966859414961920],[12297829382473034410,14757395258967641292,14770906264011328764,18374966859414961920],[12297829382473034410,14770906264011328764,18374966859414961920],[67555025218437360,12297829382473034410,14703351238792891404,18374966859414961920],[12297829382473034410,14757395258967641292,18374966859414961920,18442521884633399280]]
set_option maxRecDepth 32768 in
theorem f0_l3 : LevelN true f0_T 3 f0_d3 := levelStep_fast (nl := 22) (nx := (toC16 f0_d2)) (decHints [] 62 [17366125354467459295,16086873206310248461,1005429575931261440,62892125070614368,12686070607030259192,17942586931405193439,16095880418449915917,1005992526153119744,63015270423257040,17297761023504158207,18230816963958935775,16073643903879680269,1004321270089513216,1215919182860836641,10380219969956744691,17870529337366810847,16087154728531607821,1007681378429301776,62858040193376048,8392188]) f0_cfg f0_l2 rfl rfl (by decide +kernel)
def f0_d4 : List (List Nat) := [[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920],[723401728380766730,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[47851476196393130,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[12297829382473034410,14757395258967641292,18229723555195321596,18374966859414961920],[868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[12297829382473034410,14757395258967641292,17361641481138401520,18432388630850633676],[57421771435671756,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280],[12297829382473034410,14757395258967641292,18374966859414961920,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[67555025218437360,12297829382473034410,14757395258967641292,18374966859414961920],[1080880403494997760,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
theorem f0_l4 : LevelN true f0_T 4 f0_d4 := levelStep_fast (nl := 79) (nx := (toC16 f0_d3)) (decHints [] 119 [17438183017224863967,16091376810232590349,1006555476374976000,62962493881900944,17297761023508352508,17442686621147205855,16091658285477736717,1006573068577797648,1215885098001424273,17369818686265822716,17726413599535014111,16073925409189642509,1005464759800033824,2368737333309661010,12830185932545199608,17879536747075801311,16132472196023960077,1004637926267420448,3521589568600071971,15136024543708253684,17447190628796793055,16083214028123398669,1006608252983440944,3521730306240470931,4759739867067518460,17312083202616275167,16083214028391781389,1005499944205679152,2368702148836908850,7209688237473926651,17595809352075448543,16101509918521029389,1006625844917826880,4674635318106840980,15280147428372909563,17658860309499494623,16069984717102887181,3648]) f0_cfg f0_l3 rfl rfl (by decide +kernel)
def f0_d5 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
theorem f0_l5 : LevelN true f0_T 5 f0_d5 := levelStep_fast (nl := 30) (nx := (toC16 f0_d4)) (decHints [] 30 [17438183017224863967,16091376810232590349,1006555476374976000,62962493881900944,17297761023508352508,17442686621147205855,16091658285477736717,1006573068577797648,1215885098001424273,13700604]) f0_cfg f0_l4 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
theorem f0_floor : LowN true f0_R f0_T 6 := lowSearch f0_B f0_l5 (by decide +kernel)

def f1_T : Nat := 4389950722111454444
def f1_R : List Nat := [0,1,2,3]
def f1_E : List (Nat × Nat × Nat) := [(0, 4, 5),(1, 0, 2),(2, 1, 5),(3, 4, 12)]
set_option maxRecDepth 32768 in
theorem f1_B : baseOK f1_T f1_R f1_E = true := by decide +kernel
def f1_t : Tabs := ([],[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 32768 in
theorem f1_tp : TabsP true f1_R f1_T f1_t := mkTabsP (by simp [f1_t,Tabs.cuts]) (by decide +kernel)
def f1_pm : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def f1_qm : List Nat := [1,2,16,256,512,16384,32768]
set_option maxRecDepth 32768 in
theorem f1_cfg : DagCfg true f1_R f1_T f1_E f1_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 f1_pm f1_qm (toC16 f1_t.cuts) (toC16 (f1_t.kws.map mkKwM)) := mkDagCfg f1_B f1_tp (by decide +kernel)
def f1_d1 : List (List Nat) := [[14757395258967641292,17303093792615755808],[14766402595663432940,17294086455919964160],[14721365912184474700,17339123139398922400]]
set_option maxRecDepth 32768 in
theorem f1_l1 : LevelN true f1_T 1 f1_d1 := levelStep_fast (nl := 0) (nx := []) (decHints [] 0 []) f1_cfg (LevelN_nil true f1_T 0) rfl rfl (by decide +kernel)
def f1_d2 : List (List Nat) := [[14757395258967641292,17361641481138401520,18384537154654240546],[14757395258967641292,16204198715729174752,17294086455919964160],[14757395258967641292,17357137812790505696,18374966859414961920],[12297829382473034410,14757395258967641292,17303093792615755808],[14757395258967641292,17361641481138401520,18383974196110753568],[2314885530818453536,14757395258967641292,17294086455919964160],[58547688522645712,14757395258967641292,17361641481138401520],[2459565876494606882,14757395258967641292,17303093792615755808],[14757395258967641292,17303093792615755808,18374966859414961920],[14757395258967641292,17303093792615755808,17361641481138401520],[14757395258967641292,17303093792615755808,18384537154654240546],[14757395258967641292,17303093792615755808],[1081443362038484738,14757395258967641292,18384537154654240546],[14757395258967641292,17361641481138401520,17447774138291909154],[14757395258967641292,17072280789786094828,17294086455919964160],[14757395258967641292,17339123139398922400,18374966859414961920],[14766402595663432940,17361641481138401520,18374966859414961920],[45036683478958240,14757395258967641292,17294086455919964160],[14757395258967641292,17294086455919964160,17339123139398922400],[11574427654092267680,14757395258967641292,17294086455919964160],[61925439783567580,14757395258967641292,17361641481138401520],[47851476196393130,14757395258967641292,17339123139398922400],[14699973487531969536,14757395258967641292,17339123139398922400],[14757395258967641292,17307597460963651632,18422818335611355050],[57421771435671756,14757395258967641292,17339123139398922400],[67555025218437360,14757395258967641292,17339123139398922400],[45036683478958240,14757395258967641292,17339123139398922400],[67555025218437360,14757395258967641292,17316604797659443280],[14757395258967641292,17361641481138401520,18386788988828188458],[12153149036796881064,14757395258967641292,17294086455919964160],[67555025218437360,14766402595663432940,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f1_l2 : LevelN true f1_T 2 f1_d2 := levelStep_fast (nl := 3) (nx := (toC16 f1_d1)) (decHints [] 14 [17294067760429531359,16068858794915856397,1004303674950676736,62804164039728896,1052144]) f1_cfg f1_l1 rfl rfl (by decide +kernel)
def f1_d3 : List (List Nat) := [[2459565876494606882,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,17216961135462248174,17361641481138401520,18374966859414961920],[14757395258967641292,16204198715729174752,17361641481138401520,18374966859414961920],[1157442765409226768,14757395258967641292,17361641481138401520,18374966859414961920],[14757395258967641292,17361641481138401520,18374966859414961920,18441958926089912302],[66992066674950382,14757395258967641292,17361641481138401520,18374966859414961920],[14757395258967641292,17216961135462248174,17294086455919964160,17361641481138401520],[67555025218437360,14757395258967641292,17216961135462248174,17361641481138401520],[12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546],[12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520],[14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[2314885530818453536,14757395258967641292,17361641481138401520,18374966859414961920],[14757395258967641292,15046755950319947984,17361641481138401520,18374966859414961920],[2459565876494606882,14757395258967641292,17361641481138401520,18384537154654240546],[14757395258967641292,17361641481138401520,18374966859414961920,18384537154654240546],[14757395258967641292,17361641481138401520,18384537154654240546],[9570295239278626,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,14757395258967641292,15924971278159633664,17361641481138401520],[2459565876494606882,14757395258967641292,17294086455919964160,17361641481138401520],[67555025218437360,2459565876494606882,14757395258967641292,17361641481138401520],[5787213827046133840,11574427654092267680,14757395258967641292,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17294086455919964160],[14757395258967641292,17072280789786094828,17361641481138401520,18374966859414961920],[5787213827046133840,14757395258967641292,17361641481138401520,18374966859414961920],[14757395258967641292,17361641481138401520,18374966859414961920,18420003542893920160],[45036683478958240,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,14757395258967641292,17294086455919964160,17361641481138401520],[11574427654092267680,14757395258967641292,17294086455919964160,18374966859414961920],[11574427654092267680,14757395258967641292,17294086455919964160],[67555025218437360,11574427654092267680,14757395258967641292,17361641481138401520],[1080880403494997760,11574427654092267680,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18014673391583296000],[70369817935872250,12297829382473034410,14757395258967641292,17361641481138401520],[11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18377781652132396810],[12297829382473034410,14757395258967641292,17361641481138401520,17654379923751630080],[723401728380766730,12297829382473034410,14757395258967641292,17294086455919964160],[14757395258967641292,15914838024376868060,17361641481138401520,18374966859414961920],[14757395258967641292,17361641481138401520,18374966859414961920,18397485201154441040],[22518341739479120,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,14757395258967641292,17294086455919964160,17361641481138401520],[67555025218437360,5787213827046133840,14757395258967641292,17361641481138401520],[47851476196393130,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,14757395258967641292,17361641481138401520,18422818335611355050],[12297829382473034410,14757395258967641292,17339123139398922400,18374966859414961920],[1083695196212432650,12297829382473034410,14757395258967641292,18374966859414961920],[14699973487531969536,14757395258967641292,17361641481138401520,18422818335611355050],[57421771435671756,14757395258967641292,17361641481138401520,18422818335611355050],[3684563667122271010,14757395258967641292,17361641481138401520,18374966859414961920],[14757395258967641292,17294086455919964160,17361641481138401520,18422818335611355050],[67555025218437360,14757395258967641292,17361641481138401520,18422818335611355050],[14757395258967641292,17339123139398922400,17361641481138401520,18374966859414961920],[14757395258967641292,17339123139398922400,18374966859414961920,18422818335611355050],[14757395258967641292,17339123139398922400,18374966859414961920],[1083695196212432650,14757395258967641292,18374966859414961920,18422818335611355050],[14757395258967641292,14766965554206919918,17361641481138401520,18374966859414961920],[14757395258967641292,17316604797659443280,17361641481138401520,18374966859414961920],[14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[47851476196393130,14757395258967641292,17294086455919964160,17361641481138401520],[47851476196393130,67555025218437360,14757395258967641292,17361641481138401520],[14757395258967641292,16927600444109941482,17361641481138401520,18374966859414961920],[3038287259199220266,14757395258967641292,17361641481138401520,18374966859414961920],[12153149036796881064,14757395258967641292,17361641481138401520,18374966859414961920],[6076574518398440532,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17294086455919964160,18229723555195321596],[12297829382473034410,14757395258967641292,17361641481138401520,18158790778715962368],[70932776479359228,12297829382473034410,14757395258967641292,17361641481138401520],[12587190073825341102,14757395258967641292,17361641481138401520,18374966859414961920],[11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18378344610675883788],[12297829382473034410,14757395258967641292,17361641481138401520,17510262536618963712],[3472328296227680304,12297829382473034410,14757395258967641292,17294086455919964160],[14757395258967641292,17197820544983690922,17361641481138401520,18374966859414961920],[2497847057451721386,14757395258967641292,17361641481138401520,18374966859414961920],[12316969972951591662,14757395258967641292,17361641481138401520,18374966859414961920],[12259548201515919906,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17365019232399323388,18374966859414961920],[12297829382473034410,14757395258967641292,17307597460963651632,18374966859414961920],[13522827173100698538,14757395258967641292,17361641481138401520,18374966859414961920],[9847833801217706154,14757395258967641292,17361641481138401520,18374966859414961920],[14757395258967641292,17361641481138401520,18062524867779689130,18374966859414961920],[768438411859724970,14757395258967641292,17361641481138401520,18374966859414961920],[67555025218437360,12297829382473034410,14757395258967641292,17294086455919964160],[14757395258967641292,17294086455919964160,17361641481138401520,18062524867779689130],[768438411859724970,14757395258967641292,17294086455919964160,17361641481138401520],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520],[12295014589755599520,14757395258967641292,17361641481138401520,18374966859414961920],[6147507294877799760,14757395258967641292,17361641481138401520,18374966859414961920],[45036683478958240,67555025218437360,14757395258967641292,17361641481138401520],[22518341739479120,67555025218437360,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520],[12658122850304700330,14757395258967641292,17361641481138401520,18374966859414961920],[11577242446809702570,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
theorem f1_l3 : LevelN true f1_T 3 f1_d3 := levelStep_fast (nl := 31) (nx := (toC16 f1_d2)) (decHints [] 73 [17438183017224863967,16086873206310244365,1006274001129829632,62944901679079296,3936255375052283,17654356623972368607,16136412849455980557,1008525799618113552,1215778445439590161,3534748536343170546,17586801946662211807,16091658281182818317,1006291593332651280,1215690484409753344,10452276464481013234,17875032528972484831,16136412832544530701,1004602745871530768,1215920282407067569,8146431187520327165,17442686621148184799,16118679926191624461,862977327493392]) f1_cfg f1_l2 rfl rfl (by decide +kernel)
def f1_d4 : List (List Nat) := [[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,14757395258967641292,17361641481138401520,18374966859414961920],[4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920],[723401728380766730,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,14757395258967641292,17361641481138401520,18374966859414961920],[12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[47851476196393130,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,14757395258967641292,17361641481138401520,18374966859414961920],[6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[57421771435671756,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520],[1080880403494997760,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
theorem f1_l4 : LevelN true f1_T 4 f1_d4 := levelStep_fast (nl := 93) (nx := (toC16 f1_d3)) (decHints [] 146 [17294067829149008095,16082369602387906573,1005992525884683264,62927309476257648,12686070607021870577,18302874970314506463,16073643869788434445,1007118425271431696,62875632380469057,9299360457427062267,18091205585964437727,16132190720778813709,1004338863097640720,2368666964498374418,3462693210051120628,17735420601221517535,16109954176412250637,1007716561761204768,63035061718540242,2525940158226959860,17667866817264300255,16114457767718121997,1006326779063696160,2368756025056616193,12902243595302669819,18244328119323930847,16069984760052572941,1005218468960530752,62878930918498116,9515533445698162171,17582299107244458207,16119524334747189517,1008560987261762624,5827382000515866596,11749312195093138929,17442686960449769695,16091658286551479565,1005464762199177744,5827504046054891394,8434668504339516914,17807478740720373983,16079273417104106253,1004954588065691728,1215744360461688741,14199281524935888381,966602150111]) f1_cfg f1_l3 rfl rfl (by decide +kernel)
def f1_d5 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
theorem f1_l5 : LevelN true f1_T 5 f1_d5 := levelStep_fast (nl := 32) (nx := (toC16 f1_d4)) (decHints [] 32 [17438183017224863967,16091376810232590349,1006555476374976000,62962493881900944,17297761023508352508,17442686621147205855,16091658285477736717,1006573068577797648,1215885098001424273,17369818686265822716]) f1_cfg f1_l4 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
theorem f1_floor : LowN true f1_R f1_T 6 := lowSearch f1_B f1_l5 (by decide +kernel)

def f2_T : Nat := 4539134736135503614
def f2_R : List Nat := [0,1,2,3]
def f2_E : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 0, 2),(2, 0, 4),(3, 6, 14)]
set_option maxRecDepth 32768 in
theorem f2_B : baseOK f2_T f2_R f2_E = true := by decide +kernel
def f2_t : Tabs := ([],[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 32768 in
theorem f2_tp : TabsP true f2_R f2_T f2_t := mkTabsP (by simp [f2_t,Tabs.cuts]) (by decide +kernel)
def f2_pm : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def f2_qm : List Nat := [1,256,16384,32768]
set_option maxRecDepth 32768 in
theorem f2_cfg : DagCfg true f2_R f2_T f2_E f2_t 0 0 15 12 4 16 18764998447377 281474976710655 f2_pm f2_qm (toC16 f2_t.cuts) (toC16 (f2_t.kws.map mkKwM)) := mkDagCfg f2_B f2_tp (by decide +kernel)
def f2_d1 : List (List Nat) := []
set_option maxRecDepth 32768 in
theorem f2_l1 : LevelN true f2_T 1 f2_d1 := levelStep_fast (nl := 0) (nx := []) (decHints [] 0 []) f2_cfg (LevelN_nil true f2_T 0) rfl rfl (by decide +kernel)
def f2_d2 : List (List Nat) := [[14699973487531969536,17216961135462248174,17361641481138401520],[14757395258967641292,17506321826814554866,18374966859414961920],[14757395258967641292,17294086455919964160,18085043209519168250],[14902075604643794638,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17307597460963651632],[12297829382473034410,14703351238792891404,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f2_l2 : LevelN true f2_T 2 f2_d2 := levelStep_fast (nl := 0) (nx := (toC16 f2_d1)) (decHints [] 0 []) f2_cfg f2_l1 rfl rfl (by decide +kernel)
def f2_d3 : List (List Nat) := [[14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[2459565876494606882,14757395258967641292,17361641481138401520,18374966859414961920],[14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920],[723401728380766730,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520],[57421771435671756,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f2_l3 : LevelN true f2_T 3 f2_d3 := levelStep_fast (nl := 6) (nx := (toC16 f2_d2)) (decHints [] 8 [17438183017224863967,16086873193425350669,1343091200]) f2_cfg f2_l2 rfl rfl (by decide +kernel)
def f2_d4 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
theorem f2_l4 : LevelN true f2_T 4 f2_d4 := levelStep_fast (nl := 8) (nx := (toC16 f2_d3)) (decHints [] 8 [17438183017224863967,16091376810232590349,1879963136]) f2_cfg f2_l3 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
theorem f2_floor : LowN true f2_R f2_T 5 := lowSearch f2_B f2_l4 (by decide +kernel)

def f3_T : Nat := 7957419012188434030
def f3_R : List Nat := [0,1,2]
def f3_E : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 0, 2),(2, 3, 7)]
set_option maxRecDepth 32768 in
theorem f3_B : baseOK f3_T f3_R f3_E = true := by decide +kernel
def f3_t : Tabs := ([],[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 32768 in
theorem f3_tp : TabsP true f3_R f3_T f3_t := mkTabsP (by simp [f3_t,Tabs.cuts]) (by decide +kernel)
def f3_pm : List Nat := [2,4,8,32,64]
def f3_qm : List Nat := [1,16,128]
set_option maxRecDepth 32768 in
theorem f3_cfg : DagCfg true f3_R f3_T f3_E f3_t 0 0 7 5 3 8 4681 32767 f3_pm f3_qm (toC16 f3_t.cuts) (toC16 (f3_t.kws.map mkKwM)) := mkDagCfg f3_B f3_tp (by decide +kernel)
def f3_d1 : List (List Nat) := [[12297829382473034410,14178673876263027908],[11719107999768421026,14757395258967641292]]
set_option maxRecDepth 32768 in
theorem f3_l1 : LevelN true f3_T 1 f3_d1 := levelStep_fast (nl := 0) (nx := []) (decHints [] 0 []) f3_cfg (LevelN_nil true f3_T 0) rfl rfl (by decide +kernel)
def f3_d2 : List (List Nat) := [[11574427654092267680,12297829382473034410,14757395258967641292],[723401728380766730,12297829382473034410,14757395258967641292],[12297829382473034410,13889313184910721216,14757395258967641292],[868082074056920076,12297829382473034410,14757395258967641292]]
set_option maxRecDepth 32768 in
theorem f3_l2 : LevelN true f3_T 2 f3_d2 := levelStep_fast (nl := 2) (nx := (toC16 f3_d1)) (decHints [] 2 [68953309407]) f3_cfg f3_l1 rfl rfl (by decide +kernel)
def f3_d3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f3_l3 : LevelN true f3_T 3 f3_d3 := levelStep_fast (nl := 4) (nx := (toC16 f3_d2)) (decHints [] 4 [17438183017224863967,12301]) f3_cfg f3_l2 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
theorem f3_floor : LowN true f3_R f3_T 4 := lowSearch f3_B f3_l3 (by decide +kernel)

def f4_T : Nat := 17795682518166861558
def f4_R : List Nat := [0,1,2]
def f4_E : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 0, 2),(2, 0, 4)]
set_option maxRecDepth 32768 in
theorem f4_B : baseOK f4_T f4_R f4_E = true := by decide +kernel
def f4_t : Tabs := ([],[],[[]],[1,2,4,5,6,7],[0,3])
set_option maxRecDepth 32768 in
theorem f4_tp : TabsP true f4_R f4_T f4_t := mkTabsP (by simp [f4_t,Tabs.cuts]) (by decide +kernel)
def f4_pm : List Nat := [2,4,16,32,64,128]
def f4_qm : List Nat := [1,8]
set_option maxRecDepth 32768 in
theorem f4_cfg : DagCfg true f4_R f4_T f4_E f4_t 0 0 3 6 2 4 1365 4095 f4_pm f4_qm (toC16 f4_t.cuts) (toC16 (f4_t.kws.map mkKwM)) := mkDagCfg f4_B f4_tp (by decide +kernel)
def f4_d1 : List (List Nat) := [[868082074056920076,18085043209519168250],[723401728380766730,18229723555195321596]]
set_option maxRecDepth 32768 in
theorem f4_l1 : LevelN true f4_T 1 f4_d1 := levelStep_fast (nl := 0) (nx := []) (decHints [] 0 []) f4_cfg (LevelN_nil true f4_T 0) rfl rfl (by decide +kernel)
def f4_d2 : List (List Nat) := [[14757395258967641292,17361641481138401520,18085043209519168250],[723401728380766730,14757395258967641292,17361641481138401520],[12297829382473034410,17361641481138401520,18229723555195321596],[868082074056920076,12297829382473034410,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f4_l2 : LevelN true f4_T 2 f4_d2 := levelStep_fast (nl := 2) (nx := (toC16 f4_d1)) (decHints [] 4 [17366125423186936031,13]) f4_cfg f4_l1 rfl rfl (by decide +kernel)
def f4_d3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f4_l3 : LevelN true f4_T 3 f4_d3 := levelStep_fast (nl := 4) (nx := (toC16 f4_d2)) (decHints [] 4 [17438183017224863967,12301]) f4_cfg f4_l2 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
theorem f4_floor : LowN true f4_R f4_T 4 := lowSearch f4_B f4_l3 (by decide +kernel)

def f5_T : Nat := 6221254864074593878
def f5_R : List Nat := [0,1,2]
def f5_E : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 0, 2),(2, 0, 4)]
set_option maxRecDepth 32768 in
theorem f5_B : baseOK f5_T f5_R f5_E = true := by decide +kernel
def f5_t : Tabs := ([],[],[[]],[1,2,4,6],[0,3,5,7])
set_option maxRecDepth 32768 in
theorem f5_tp : TabsP true f5_R f5_T f5_t := mkTabsP (by simp [f5_t,Tabs.cuts]) (by decide +kernel)
def f5_pm : List Nat := [2,4,16,64]
def f5_qm : List Nat := [1,8,32,128]
set_option maxRecDepth 32768 in
theorem f5_cfg : DagCfg true f5_R f5_T f5_E f5_t 0 0 15 4 4 16 4369 65535 f5_pm f5_qm (toC16 f5_t.cuts) (toC16 (f5_t.kws.map mkKwM)) := mkDagCfg f5_B f5_tp (by decide +kernel)
def f5_d1 : List (List Nat) := [[12297829382473034410,18229723555195321596]]
set_option maxRecDepth 32768 in
theorem f5_l1 : LevelN true f5_T 1 f5_d1 := levelStep_fast (nl := 0) (nx := []) (decHints [] 0 []) f5_cfg (LevelN_nil true f5_T 0) rfl rfl (by decide +kernel)
def f5_d2 : List (List Nat) := [[12297829382473034410,14757395258967641292,18229723555195321596],[12297829382473034410,17361641481138401520,18229723555195321596],[12297829382473034410,18229723555195321596],[868082074056920076,12297829382473034410,17361641481138401520],[3472328296227680304,12297829382473034410,14757395258967641292]]
set_option maxRecDepth 32768 in
theorem f5_l2 : LevelN true f5_T 2 f5_d2 := levelStep_fast (nl := 1) (nx := (toC16 f5_d1)) (decHints [] 2 [233832671]) f5_cfg f5_l1 rfl rfl (by decide +kernel)
def f5_d3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f5_l3 : LevelN true f5_T 3 f5_d3 := levelStep_fast (nl := 5) (nx := (toC16 f5_d2)) (decHints [] 5 [17438183017224863967,17194496013]) f5_cfg f5_l2 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
theorem f5_floor : LowN true f5_R f5_T 4 := lowSearch f5_B f5_l3 (by decide +kernel)

def f6_T : Nat := 8536140394893047414
def f6_R : List Nat := [0,1,2]
def f6_E : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 0, 2),(2, 0, 4)]
set_option maxRecDepth 32768 in
theorem f6_B : baseOK f6_T f6_R f6_E = true := by decide +kernel
def f6_t : Tabs := ([],[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxRecDepth 32768 in
theorem f6_tp : TabsP true f6_R f6_T f6_t := mkTabsP (by simp [f6_t,Tabs.cuts]) (by decide +kernel)
def f6_pm : List Nat := [2,4,16,32,64]
def f6_qm : List Nat := [1,8,128]
set_option maxRecDepth 32768 in
theorem f6_cfg : DagCfg true f6_R f6_T f6_E f6_t 0 0 7 5 3 8 4681 32767 f6_pm f6_qm (toC16 f6_t.cuts) (toC16 (f6_t.kws.map mkKwM)) := mkDagCfg f6_B f6_tp (by decide +kernel)
def f6_d1 : List (List Nat) := [[12297829382473034410,15914838024376868060],[13455272147882261178,14757395258967641292]]
set_option maxRecDepth 32768 in
theorem f6_l1 : LevelN true f6_T 1 f6_d1 := levelStep_fast (nl := 0) (nx := []) (decHints [] 0 []) f6_cfg (LevelN_nil true f6_T 0) rfl rfl (by decide +kernel)
def f6_d2 : List (List Nat) := [[12297829382473034410,14757395258967641292,18085043209519168250],[5787213827046133840,12297829382473034410,14757395258967641292],[12297829382473034410,14757395258967641292,18229723555195321596],[3472328296227680304,12297829382473034410,14757395258967641292]]
set_option maxRecDepth 32768 in
theorem f6_l2 : LevelN true f6_T 2 f6_d2 := levelStep_fast (nl := 2) (nx := (toC16 f6_d1)) (decHints [] 2 [68953309407]) f6_cfg f6_l1 rfl rfl (by decide +kernel)
def f6_d3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f6_l3 : LevelN true f6_T 3 f6_d3 := levelStep_fast (nl := 4) (nx := (toC16 f6_d2)) (decHints [] 4 [17438183017224863967,12301]) f6_cfg f6_l2 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
theorem f6_floor : LowN true f6_R f6_T 4 := lowSearch f6_B f6_l3 (by decide +kernel)

def f7_T : Nat := 7668058320836127338
def f7_R : List Nat := [0,1,2]
def f7_E : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 4, 6),(2, 2, 6)]
set_option maxRecDepth 32768 in
theorem f7_B : baseOK f7_T f7_R f7_E = true := by decide +kernel
def f7_t : Tabs := ([],[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 32768 in
theorem f7_tp : TabsP true f7_R f7_T f7_t := mkTabsP (by simp [f7_t,Tabs.cuts]) (by decide +kernel)
def f7_pm : List Nat := [2,8,32,64]
def f7_qm : List Nat := [1,4,16,128]
set_option maxRecDepth 32768 in
theorem f7_cfg : DagCfg true f7_R f7_T f7_E f7_t 0 0 15 4 4 16 4369 65535 f7_pm f7_qm (toC16 f7_t.cuts) (toC16 (f7_t.kws.map mkKwM)) := mkDagCfg f7_B f7_tp (by decide +kernel)
def f7_d1 : List (List Nat) := [[12297829382473034410,13889313184910721216]]
set_option maxRecDepth 32768 in
theorem f7_l1 : LevelN true f7_T 1 f7_d1 := levelStep_fast (nl := 0) (nx := []) (decHints [] 0 []) f7_cfg (LevelN_nil true f7_T 0) rfl rfl (by decide +kernel)
def f7_d2 : List (List Nat) := [[12297829382473034410,13889313184910721216,14757395258967641292],[12297829382473034410,13889313184910721216,17361641481138401520],[12297829382473034410,13889313184910721216],[868082074056920076,12297829382473034410,14757395258967641292],[3472328296227680304,12297829382473034410,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f7_l2 : LevelN true f7_T 2 f7_d2 := levelStep_fast (nl := 1) (nx := (toC16 f7_d1)) (decHints [] 2 [233832671]) f7_cfg f7_l1 rfl rfl (by decide +kernel)
def f7_d3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
theorem f7_l3 : LevelN true f7_T 3 f7_d3 := levelStep_fast (nl := 5) (nx := (toC16 f7_d2)) (decHints [] 5 [17438183017224863967,17194496013]) f7_cfg f7_l2 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
theorem f7_floor : LowN true f7_R f7_T 4 := lowSearch f7_B f7_l3 (by decide +kernel)

def f8_T : Nat := 7378697629483820646
def f8_R : List Nat := [0,1]
def f8_E : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 0, 2)]
set_option maxRecDepth 32768 in
theorem f8_B : baseOK f8_T f8_R f8_E = true := by decide +kernel
def f8_t : Tabs := ([],[],[[]],[1,2],[0,3])
set_option maxRecDepth 32768 in
theorem f8_tp : TabsP true f8_R f8_T f8_t := mkTabsP (by simp [f8_t,Tabs.cuts]) (by decide +kernel)
def f8_pm : List Nat := [2,4]
def f8_qm : List Nat := [1,8]
set_option maxRecDepth 32768 in
theorem f8_cfg : DagCfg true f8_R f8_T f8_E f8_t 0 0 3 2 2 4 5 15 f8_pm f8_qm (toC16 f8_t.cuts) (toC16 (f8_t.kws.map mkKwM)) := mkDagCfg f8_B f8_tp (by decide +kernel)
def f8_d1 : List (List Nat) := []
set_option maxRecDepth 32768 in
theorem f8_l1 : LevelN true f8_T 1 f8_d1 := levelStep_fast (nl := 0) (nx := []) (decHints [] 0 []) f8_cfg (LevelN_nil true f8_T 0) rfl rfl (by decide +kernel)
def f8_d2 : List (List Nat) := [[12297829382473034410,14757395258967641292]]
set_option maxRecDepth 32768 in
theorem f8_l2 : LevelN true f8_T 2 f8_d2 := levelStep_fast (nl := 0) (nx := (toC16 f8_d1)) (decHints [] 0 []) f8_cfg f8_l1 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
theorem f8_floor : LowN true f8_R f8_T 3 := lowSearch f8_B f8_l2 (by decide +kernel)

namespace Core
def tt : Nat := 6800152237359169134
def rr : List Nat := [0,1,2,3,4]
def ee : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 0, 2),(2, 3, 7),(3, 4, 12),(4, 4, 20)]
theorem bb : baseOK tt rr ee = true := by decide +kernel
theorem z0 : SliceProp true rr tt (4042322160,6,[0,4,1,3],false) := mkSlice (w := 4) bb f0_B f0_floor (by decide +kernel)
theorem z1 : SliceProp true rr tt (17361641477096079360,6,[0,4,1,3],false) := mkSlice (w := 36) bb f0_B f0_floor (by decide +kernel)
theorem z2 : SliceProp true rr tt (858993459,6,[3,0,2,4],false) := mkSlice (w := 0) bb f1_B f1_floor (by decide +kernel)
theorem z3 : SliceProp true rr tt (3689348813882916864,6,[3,0,2,4],false) := mkSlice (w := 32) bb f1_B f1_floor (by decide +kernel)
theorem z4 : SliceProp true rr tt (4278255360,5,[1,0,2,4],false) := mkSlice (w := 8) bb f2_B f2_floor (by decide +kernel)
theorem z5 : SliceProp true rr tt (18374966855136706560,5,[1,0,2,4],false) := mkSlice (w := 40) bb f2_B f2_floor (by decide +kernel)
theorem z6 : SliceProp true rr tt (255,4,[0,1,2],false) := mkSlice (w := 0) bb f3_B f3_floor (by decide +kernel)
theorem z7 : SliceProp true rr tt (1095216660480,4,[0,1,2],false) := mkSlice (w := 32) bb f3_B f3_floor (by decide +kernel)
theorem z8 : SliceProp true rr tt (61680,4,[0,1,3],false) := mkSlice (w := 4) bb f4_B f4_floor (by decide +kernel)
theorem z9 : SliceProp true rr tt (264913582817280,4,[0,1,3],false) := mkSlice (w := 36) bb f4_B f4_floor (by decide +kernel)
theorem z10 : SliceProp true rr tt (15728880,4,[0,1,4],false) := mkSlice (w := 4) bb f5_B f5_floor (by decide +kernel)
theorem z11 : SliceProp true rr tt (67555025202708480,4,[0,1,4],false) := mkSlice (w := 36) bb f5_B f5_floor (by decide +kernel)
theorem z12 : SliceProp true rr tt (16711680,4,[0,2,1],false) := mkSlice (w := 16) bb f6_B f6_floor (by decide +kernel)
theorem z13 : SliceProp true rr tt (4278190080,4,[0,2,1],false) := mkSlice (w := 24) bb f6_B f6_floor (by decide +kernel)
theorem z14 : SliceProp true rr tt (71776119061217280,4,[0,2,1],false) := mkSlice (w := 48) bb f6_B f6_floor (by decide +kernel)
theorem z15 : SliceProp true rr tt (18374686479671623680,4,[0,2,1],false) := mkSlice (w := 56) bb f6_B f6_floor (by decide +kernel)
theorem z16 : SliceProp true rr tt (3342387,4,[0,2,4],false) := mkSlice (w := 0) bb f7_B f7_floor (by decide +kernel)
theorem z17 : SliceProp true rr tt (855651072,4,[0,2,4],false) := mkSlice (w := 8) bb f3_B f3_floor (by decide +kernel)
theorem z18 : SliceProp true rr tt (14355442855575552,4,[0,2,4],false) := mkSlice (w := 32) bb f7_B f7_floor (by decide +kernel)
theorem z19 : SliceProp true rr tt (3674993371027341312,4,[0,2,4],false) := mkSlice (w := 40) bb f3_B f3_floor (by decide +kernel)
theorem z20 : SliceProp true rr tt (808464432,4,[0,4,3],false) := mkSlice (w := 4) bb f6_B f6_floor (by decide +kernel)
theorem z21 : SliceProp true rr tt (3472328295419215872,4,[0,4,3],false) := mkSlice (w := 36) bb f6_B f6_floor (by decide +kernel)
theorem z22 : SliceProp true rr tt (240,3,[0,1],false) := mkSlice (w := 4) bb f8_B f8_floor (by decide +kernel)
theorem z23 : SliceProp true rr tt (1030792151040,3,[0,1],false) := mkSlice (w := 36) bb f8_B f8_floor (by decide +kernel)
theorem z24 : SliceProp true rr tt (3342336,3,[0,2],false) := mkSlice (w := 16) bb f8_B f8_floor (by decide +kernel)
theorem z25 : SliceProp true rr tt (855638016,3,[0,2],false) := mkSlice (w := 24) bb f8_B f8_floor (by decide +kernel)
theorem z26 : SliceProp true rr tt (14355223812243456,3,[0,2],false) := mkSlice (w := 48) bb f8_B f8_floor (by decide +kernel)
theorem z27 : SliceProp true rr tt (3674937295934324736,3,[0,2],false) := mkSlice (w := 56) bb f8_B f8_floor (by decide +kernel)
theorem z28 : SliceProp true rr tt (3145776,3,[0,4],false) := mkSlice (w := 4) bb f8_B f8_floor (by decide +kernel)
theorem z29 : SliceProp true rr tt (13511005040541696,3,[0,4],false) := mkSlice (w := 36) bb f8_B f8_floor (by decide +kernel)
def zz : List SliceD := [(4042322160,6,[0,4,1,3],false),(17361641477096079360,6,[0,4,1,3],false),(858993459,6,[3,0,2,4],false),(3689348813882916864,6,[3,0,2,4],false),(4278255360,5,[1,0,2,4],false),(18374966855136706560,5,[1,0,2,4],false),(255,4,[0,1,2],false),(1095216660480,4,[0,1,2],false),(61680,4,[0,1,3],false),(264913582817280,4,[0,1,3],false),(15728880,4,[0,1,4],false),(67555025202708480,4,[0,1,4],false),(16711680,4,[0,2,1],false),(4278190080,4,[0,2,1],false),(71776119061217280,4,[0,2,1],false),(18374686479671623680,4,[0,2,1],false),(3342387,4,[0,2,4],false),(855651072,4,[0,2,4],false),(14355442855575552,4,[0,2,4],false),(3674993371027341312,4,[0,2,4],false),(808464432,4,[0,4,3],false),(3472328295419215872,4,[0,4,3],false),(240,3,[0,1],false),(1030792151040,3,[0,1],false),(3342336,3,[0,2],false),(855638016,3,[0,2],false),(14355223812243456,3,[0,2],false),(3674937295934324736,3,[0,2],false),(3145776,3,[0,4],false),(13511005040541696,3,[0,4],false)]
theorem zp : ∀ s ∈ zz, SliceProp true rr tt s := by
  intro s hs
  unfold zz at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z29
  exact absurd hs (by simp)
def cc : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[])]
def tabs : Tabs := (cc.map (mkCut true zz),[],[[]],[1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 25, 26, 27, 28, 30],[0, 4, 7, 8, 16, 21, 23, 24, 29, 31])
theorem tp : TabsP true rr tt tabs := mkTabsP (cutsGood zp (by decide +kernel)) (by decide +kernel)
theorem cfg : DagCfg true rr tt ee tabs 30 30 1023 22 10 1024 1647113066174892460573497989187416341253491228161080918933505025 1684996666696914987166688442938726917102321526408785780068975640575 [2,4,8,32,64,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,4194304,33554432,67108864,134217728,268435456,1073741824] [1,16,128,256,65536,2097152,8388608,16777216,536870912,2147483648] (toC16 tabs.cuts) (toC16 (tabs.kws.map mkKwM)) := mkDagCfg bb tp (by decide +kernel)

def d8 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720]]
def d7 : List (List Nat) := [[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050,18446462603027742720],[47851476196393130,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148948650],[187647121205930,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[6148820867675914240,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676,18446462603027742720],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446687779573189836],[3689292520605548544,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18446462603027742720],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[264913582878960,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[264913582878960,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374686483949813760,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446742978492890880],[12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880],[280375465148160,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[280375465148160,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[71776119077928960,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720]]
def d6 : List (List Nat) := [[2459565876494606882,12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[11574427654092267680,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[12297641735351828480,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[6148820867675914240,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[3472328296227680304,12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920,18432388630850633676,18446462603027742720],[12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720,18446687779573189836],[12297829382473034410,14757395258967641292,16204198715729174752,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,16204198715729174752,17361641481138401520,18374966859414961920,18446462603027742720],[1157442765409226768,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[1157442765409226768,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17216698429492559872,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[1229764173535182848,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17216961135462248174,17294086455919964160,17361641481138401520,18446462603027742720],[67555025218437360,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,17216961135462248174,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17216961135462248174,17361376567555522560,17361641481138401520,18374966859414961920],[264913582878960,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18446462603027742720,18446742978492890880],[280375465148160,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18446462603027742720],[2314885530818453536,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2314885530818453536,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,15046755950319947984,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,15046755950319947984,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520,18446462603027742720],[2459528347070365696,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,15986934255957377024,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,5787213827046133840,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,6148820867675914240,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18446462603027742720],[67555025218437360,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[264913582878960,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880],[280375465148160,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17072280789786094828,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17072280789786094828,17361641481138401520,18374966859414961920,18446462603027742720],[2314885530818453536,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18420003542893920160,18446462603027742720],[45036683478958240,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446639212082995360],[176609055252640,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050,18446462603027742720],[47851476196393130,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148948650],[187647121205930,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[3472328296227680304,11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446687779573189836],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880],[280375465148160,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,15914838024376868060,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,15914838024376868060,17361641481138401520,18374966859414961920,18446462603027742720],[1157442765409226768,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18397485201154441040,18446462603027742720],[22518341739479120,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446550907555369040],[88304527626320,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050,18446462603027742720],[47851476196393130,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148948650],[187647121205930,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446687779573189836],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880],[280375465148160,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720],[12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18422818335611355050,18446462603027742720],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18422818335611355050,18446462603027742720],[12297829382473034410,14757395258967641292,17339123139398922400,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18422818335611355050],[12297829382473034410,14757395258967641292,17316604797659443280,17361641481138401520,18374966859414961920,18446462603027742720],[47851476196393130,6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[47851476196393130,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18446462603027742720],[47851476196393130,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446556061516125440],[12297829382473034410,12321567108377804800,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17216923606038006988,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,17216923606038006988,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18422817605466914560,18446462603027742720],[6125175870115086080,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446650250148948650],[12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446687779573189836],[12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446650250148948650],[12297829382473034410,14757395258967641292,17361553176610775200,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361464872083148880,17361641481138401520,18374966859414961920,18446462603027742720],[187647121205930,6148820867675914240,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[187647121205930,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[187647121205930,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[12297829382473034410,14757395258967641292,15987159432502824140,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18398892232440938240,18446462603027742720],[12250071364765024000,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880],[12297791853048793224,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[6148895926524396612,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446687779573189836],[12297829382473034410,14757395258967641292,17361588498421825728,17361641481138401520,18374966859414961920,18446462603027742720],[280375465148160,12297829382473034410,14757395258967641292,17361641481138401520,18446687779573189836],[12297829382473034410,14757395258967641292,17361641481138401520,18389322083230547712,18446462603027742720],[12297829382473034410,14700029562624999168,14757395258967641292,17361641481138401520,18446462603027742720],[280375465148160,3689292520605548544,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17361641481138401520,18062524867779689130,18374966859414961920,18446462603027742720],[768438411859724970,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,17361641481138401520,18216212550151634124,18374966859414961920,18446462603027742720],[67555025218437360,12297829382473034410,14757395258967641292,17294086455919964160,18446462603027742720],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18062524867779689130,18446462603027742720],[768438411859724970,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18446462603027742720],[12297829382473034410,17294086455919964160,17361641481138401520,18216212550151634124,18446462603027742720],[922126094231669964,12297829382473034410,17294086455919964160,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446726485818470400],[263882790727680,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446463633819894000],[1030792151280,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18084954904991541930,18374966859414961920,18446462603027742720],[723578337436019370,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18229670572478745804,18374966859414961920,18446462603027742720],[12297829382473034410,17361641481138401520,18229670572478745804,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18442520853841248000,18446462603027742720],[1081144286285725440,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[264913582878960,12297829382473034410,14757395258967641292,17361376567555522560,18374966859414961920],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18446742978492890880],[280375465148160,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18084954904991541930,18374966859414961920],[723578337436019370,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18229670572478745804,18374966859414961920],[12297829382473034410,17361376567555522560,17361641481138401520,18229670572478745804,18374966859414961920],[868294004923223244,12297829382473034410,17361376567555522560,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18442520853841248000],[1081144286285725440,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520],[264913582878960,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[264913582878960,280375465148160,12297829382473034410,14757395258967641292,17361641481138401520],[263882790727680,264913582878960,12297829382473034410,14757395258967641292,17361641481138401520],[1030792151280,264913582878960,12297829382473034410,14757395258967641292,17361641481138401520],[280375465148160,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[280375465148160,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[12297829382473034410,14757395258967641292,17361640450346250240,17361641481138401520,18446462603027742720],[12297829382473034410,12297922840961417130,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297642465496268970,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[280375465148160,12297829382473034410,12297922840961417130,14757395258967641292,17361641481138401520,18446462603027742720],[280375465148160,12297642465496268970,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,17361377598347673840,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880]]
def d5 : List (List Nat) := [[2314885530818453536,12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,15046755950319947984,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,17216961135462248174,17361641481138401520,18384537154654240546,18446462603027742720],[12297829382473034410,17216961135462248174,17361641481138401520,18384537154654240546,18446462603027742720],[2459565876494606882,12297829382473034410,15924971278159633664,17216961135462248174,17361641481138401520,18446462603027742720],[2459565876494606882,11574427654092267680,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,5787213827046133840,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,17216961135462248174,17294086455919964160,17361641481138401520,18446462603027742720],[67555025218437360,2459565876494606882,12297829382473034410,17216961135462248174,17361641481138401520,18446462603027742720],[2459565876494606882,12297829382473034410,17216961135462248174,17361376567555522560,17361641481138401520,18374966859414961920],[264913582878960,2459565876494606882,12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,17216961135462248174,17361641481138401520,18446462603027742720,18446742978492890880],[280375465148160,2459565876494606882,12297829382473034410,17216961135462248174,17361641481138401520,18446462603027742720],[5787213827046133840,11574427654092267680,14757395258967641292,17216961135462248174,18374966859414961920,18446462603027742720],[3472328296227680304,11574427654092267680,12297829382473034410,17216961135462248174,18374966859414961920,18446462603027742720],[1157442765409226768,11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920,18446462603027742720],[2314885530818453536,11574427654092267680,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[3472328296227680304,11574427654092267680,17216961135462248174,18374966859414961920,18446462603027742720],[11574427654092267680,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720,18446687779573189836],[1157442765409226768,11574427654092267680,14757395258967641292,17216961135462248174,18374966859414961920,18446462603027742720],[11574427654092267680,14757395258967641292,17216961135462248174,17361641481138401520,18446462603027742720,18446742978492890880],[12297829382473034410,15914838024376868060,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18446462603027742720],[5787213827046133840,15914838024376868060,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720,18446687779573189836],[5787213827046133840,14757395258967641292,16204198715729174752,17216961135462248174,18374966859414961920,18446462603027742720],[5787213827046133840,14757395258967641292,17216961135462248174,17361641481138401520,18446462603027742720,18446742978492890880],[12297829382473034410,17216923606038006988,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[12297641735351828480,12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920,18446687779573189836],[12297641735351828480,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18446742978492890880],[12297829382473034410,15987159432502824140,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[3472328296227680304,12297829382473034410,16204198715729174752,17216961135462248174,18374966859414961920,18446462603027742720],[3472328296227680304,12297829382473034410,17216961135462248174,17361641481138401520,18446462603027742720,18446742978492890880],[12297791853048793224,12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[12297791853048793224,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,17216698429492559872,17216961135462248174,17361641481138401520,18374966859414961920,18446687779573189836],[12297829382473034410,17216961135462248174,17361376567555522560,17361641481138401520,18374966859414961920,18446687779573189836],[12297829382473034410,17216961135462248174,17361588498421825728,17361641481138401520,18374966859414961920,18446462603027742720],[280375465148160,12297829382473034410,17216961135462248174,17361641481138401520,18446687779573189836],[1157442765409226768,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,16204198715729174752,17361641481138401520,18446462603027742720,18446742978492890880],[1157442765409226768,12297829382473034410,15914838024376868060,17361641481138401520,18374966859414961920,18446462603027742720],[1157442765409226768,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880],[12297829382473034410,14757395258967641292,17216698429492559872,17216961135462248174,17361641481138401520,18446742978492890880],[12297829382473034410,17216961135462248174,17361641481138401520,18229670572478745804,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,18374386239965949678,18374966859414961920,18446462603027742720],[1013009672410427118,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,17216961135462248174,17361376567555522560,17361641481138401520,18446742978492890880],[12297829382473034410,17216961135462248174,17361376567555522560,17361641481138401520,18229670572478745804,18374966859414961920],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374386239965949678,18374966859414961920],[1013009672410427118,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17216961135462248174,17361376567555522560,17361641481138401520,18442520853841248000],[12297829382473034410,14757395258967641292,17216961135462248174,17361640450346250240,17361641481138401520,18446462603027742720],[2459565876494606882,12297829382473034410,17072280789786094828,17361641481138401520,18374966859414961920,18446462603027742720],[2314885530818453536,12297829382473034410,14757395258967641292,15046755950319947984,18374966859414961920,18446462603027742720],[2314885530818453536,12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546,18446462603027742720],[2314885530818453536,12297829382473034410,17072280789786094828,17361641481138401520,18374966859414961920,18446462603027742720],[2314885530818453536,12297829382473034410,14757395258967641292,17361641481138401520,18383974196110753568,18446462603027742720],[2314885530818453536,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880],[12297829382473034410,14757395258967641292,15046755950319947984,17361641481138401520,18384537154654240546,18446462603027742720],[2459565876494606882,11574427654092267680,14757395258967641292,15046755950319947984,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,15046755950319947984,17361376567555522560,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,15046755950319947984,18374966859414961920,18446462603027742720],[58547688522645712,12297829382473034410,14757395258967641292,15046755950319947984,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,15046755950319947984,17361376567555522560,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,15046755950319947984,17361376567555522560,18374966859414961920],[12297829382473034410,14757395258967641292,15046755950319947984,17361641481138401520,18446462603027742720,18446742978492890880],[2459565876494606882,11574427654092267680,14757395258967641292,17361641481138401520,18384537154654240546,18446462603027742720],[2459565876494606882,5787213827046133840,14757395258967641292,17361641481138401520,18384537154654240546,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,17303093792615755808,17361641481138401520,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18384537154654240546],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546,18446462603027742720],[12297829382473034410,14757395258967641292,17303093792615755808,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18384537154654240546],[2459565876494606882,12297829382473034410,17216923606038006988,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,5787213827046133840,11574427654092267680,14757395258967641292,18374966859414961920,18446462603027742720],[2459565876494606882,11574427654092267680,17072280789786094828,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,11574427654092267680,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880],[2459565876494606882,5787213827046133840,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880],[2459565876494606882,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,17447774138291909154,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,17447774138291909154,18446462603027742720],[12297829382473034410,14757395258967641292,17361641481138401520,17506092235042726434,18374966859414961920,18446462603027742720],[144715667487203874,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,17361641481138401520,18229670572478745804,18374966859414961920,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18446742978492890880],[12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,17506092235042726434,18374966859414961920],[144715667487203874,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,17361376567555522560,17361641481138401520,18229670572478745804,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18442520853841248000],[2459565876494606882,12297829382473034410,14757395258967641292,15987177248027172096,17361641481138401520,18446462603027742720],[2459565876494606882,12297829382473034410,14757395258967641292,17361640450346250240,17361641481138401520,18446462603027742720],[2459565876494606882,2459808868564401954,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[2459808868564401954,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[3472328296227680304,11574427654092267680,12297829382473034410,17072280789786094828,18374966859414961920,18446462603027742720],[12297829382473034410,17072280789786094828,17361641481138401520,18374966859414961920,18446462603027742720,18446687779573189836],[12297829382473034410,14757395258967641292,17072280789786094828,17361641481138401520,18446462603027742720,18446742978492890880],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18383974196110753568,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,15914838024376868060,18374966859414961920,18446462603027742720],[5787213827046133840,11574427654092267680,12297829382473034410,14757395258967641292,18446462603027742720,18446742978492890880],[280375465148160,5787213827046133840,11574427654092267680,12297829382473034410,14757395258967641292,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17316604797659443280,18374966859414961920,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17361464872083148880,18374966859414961920,18446462603027742720],[176609055252640,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[187647121205930,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[3472328296227680304,11574427654092267680,12297829382473034410,14757395258967641292,18446462603027742720,18446742978492890880],[11574392332281217152,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[6872295447291972684,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17361640450346250240,18446462603027742720],[61925439783567580,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[12297829382473034410,15914838024376868060,17361641481138401520,18374966859414961920,18446462603027742720,18446687779573189836],[61925439783567580,12297829382473034410,14757395258967641292,15914838024376868060,17361641481138401520,18446462603027742720],[12297829382473034410,14757395258967641292,15914838024376868060,17361641481138401520,18446462603027742720,18446742978492890880],[5787213827046133840,12297829382473034410,14757395258967641292,17339123139398922400,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18446550907555369040,18446742978492890880],[5787213827046133840,12297829382473034410,14757395258967641292,17361553176610775200,18374966859414961920,18446462603027742720],[187647121205930,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[5787196166140608576,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,12659491613432581260,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361588498421825728,18374966859414961920,18446462603027742720],[5787213827046133840,12297829382473034410,14757395258967641292,17361377598347673840,18446462603027742720],[6172840429334713770,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[768438411859724970,12297829382473034410,14757395258967641292,17361641481138401520,18422818335611355050,18446462603027742720],[12297829382473034410,14757395258967641292,17339123139398922400,17361376567555522560,18374966859414961920],[47851476196393130,12297829382473034410,14757395258967641292,17361641481138401520,18062524867779689130,18446462603027742720],[47851476196393130,12297829382473034410,17361641481138401520,18216212550151634124,18446462603027742720],[12297791853048793224,12297829382473034410,17216923606038006988,17361641481138401520,18374966859414961920,18446462603027742720],[6149008514797120170,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6148895926524396612,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[723578337436019370,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446650250148948650],[12297829382473034410,14757395258967641292,17361464872083148880,17361641481138401520,18446742978492890880],[187647121205930,12297829382473034410,14757395258967641292,17361641481138401520,18084954904991541930,18374966859414961920],[187647121205930,12297829382473034410,17361641481138401520,18229670572478745804,18374966859414961920],[187647121205930,12297829382473034410,14757395258967641292,17361640450346250240,17361641481138401520],[5787249148857184368,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297791853048793224,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[11574445314997792944,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[6148895926524396612,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[723578337436019370,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446687779573189836],[12297829382473034410,14757395258967641292,17361641481138401520,18085025548613642986,18374966859414961920,18446462603027742720],[723437050191817258,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[768438411859724970,12297829382473034410,14757395258967641292,17361641481138401520,18062524867779689130,18446462603027742720],[922126094231669964,12297829382473034410,17361641481138401520,18062524867779689130,18446462603027742720],[768438411859724970,12297829382473034410,17361641481138401520,18216212550151634124,18446462603027742720],[3616990980998308386,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12297829382473034410,14757395258967641292,14902110926454845166,17361641481138401520,18374966859414961920,18446462603027742720],[723578337436019370,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[12153113714985830536,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[6076556857492915268,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[12153113714985830536,12297829382473034410,17361641481138401520,18229670572478745804,18374966859414961920,18446462603027742720],[12297829382473034410,17361641481138401520,18229670572478745804,18374386239965949678,18374966859414961920,18446462603027742720],[144715667487203874,12297829382473034410,17361641481138401520,18229670572478745804,18374966859414961920,18446462603027742720],[6076556857492915268,12297829382473034410,17361641481138401520,18229670572478745804,18374966859414961920,18446462603027742720],[280375465148160,12297829382473034410,17361641481138401520,18229670572478745804],[723578337436019370,12297829382473034410,14757395258967641292,17361641481138401520,18084954904991541930,18374966859414961920],[3616990980998308386,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,14902110926454845166,17361376567555522560,17361641481138401520,18374966859414961920],[723578337436019370,12297829382473034410,14757395258967641292,17361641481138401520,18229670572478745804,18374966859414961920],[723578337436019370,12297829382473034410,17361641481138401520,18229670572478745804,18374966859414961920],[723578337436019370,12297829382473034410,14757395258967641292,17361641481138401520,18442520853841248000],[12153113714985830536,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[6076556857492915268,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920],[12153113714985830536,12297829382473034410,17361376567555522560,17361641481138401520,18229670572478745804,18374966859414961920],[12297829382473034410,17361376567555522560,17361641481138401520,18229670572478745804,18374386239965949678,18374966859414961920],[144715667487203874,12297829382473034410,17361376567555522560,17361641481138401520,18229670572478745804,18374966859414961920],[6076556857492915268,12297829382473034410,17361376567555522560,17361641481138401520,18229670572478745804,18374966859414961920],[1081144286285725440,12297829382473034410,17361641481138401520,18229670572478745804],[264913582878960,12297829382473034410,14757395258967641292,17361640450346250240],[264913582878960,12297829382473034410,14757395258967641292,17361377598347673840],[12297642465496268970,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[12297642465496268970,12297829382473034410,12297922840961417130,14757395258967641292,17361641481138401520,18446462603027742720]]
def d4 : List (List Nat) := [[11574427654092267680,15046755950319947984,17216961135462248174,18374966859414961920,18446462603027742720],[12297829382473034410,15046755950319947984,17216961135462248174,17361376567555522560,18374966859414961920],[11574427654092267680,17216961135462248174,17361641481138401520,18384537154654240546,18446462603027742720],[5787213827046133840,17216961135462248174,17361641481138401520,18384537154654240546,18446462603027742720],[12297829382473034410,17216961135462248174,17303093792615755808,17361641481138401520,18446462603027742720],[12297829382473034410,17216961135462248174,17361376567555522560,17361641481138401520,18384537154654240546],[12297829382473034410,17216961135462248174,17361641481138401520,17447774138291909154,18446462603027742720],[2459808868564401954,12297829382473034410,17216961135462248174,17361641481138401520,18446462603027742720],[11574427654092267680,15914838024376868060,17216961135462248174,18374966859414961920,18446462603027742720],[11574427654092267680,17216961135462248174,17361641481138401520,18383974196110753568,18446462603027742720],[3472328296227680304,11574427654092267680,17216961135462248174,18446462603027742720,18446742978492890880],[11574392332281217152,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[11574427654092267680,14757395258967641292,17216961135462248174,17361640450346250240,18446462603027742720],[61925439783567580,5787213827046133840,17216961135462248174,17361641481138401520,18446462603027742720],[12659491613432581260,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[5787213827046133840,17216961135462248174,17361588498421825728,18374966859414961920,18446462603027742720],[5787249148857184368,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[12297791853048793224,17216961135462248174,17361376567555522560,17361641481138401520,18374966859414961920],[1013009672410427118,12297829382473034410,17361641481138401520,18374966859414961920,18446687779573189836],[12297829382473034410,14757395258967641292,16204198715729174752,17361640450346250240,18446462603027742720],[12153113714985830536,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[1013009672410427118,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880],[12153113714985830536,17216961135462248174,17361376567555522560,17361641481138401520,18374966859414961920],[1013009672410427118,12297829382473034410,17361641481138401520,18229670572478745804,18374966859414961920],[1013009672410427118,12297829382473034410,14757395258967641292,17361641481138401520,18442520853841248000],[12297829382473034410,17072280789786094828,17361641481138401520,18384537154654240546,18446462603027742720],[12297829382473034410,17072280789786094828,17361641481138401520,18383974196110753568,18446462603027742720],[12297829382473034410,14757395258967641292,15046755950319947984,17303093792615755808,18446462603027742720],[12297829382473034410,14757395258967641292,15046755950319947984,17361376567555522560,18384537154654240546],[58547688522645712,12297829382473034410,14757395258967641292,15046755950319947984,17361376567555522560],[12297829382473034410,14757395258967641292,15046755950319947984,17361376567555522560,18446742978492890880],[12297829382473034410,15046755950319947984,17361376567555522560,18229670572478745804,18374966859414961920],[12297829382473034410,14757395258967641292,15046755950319947984,17361376567555522560,18442520853841248000],[12297829382473034410,14757395258967641292,15046755950319947984,17361640450346250240,18446462603027742720],[12297829382473034410,17303093792615755808,17361641481138401520,18225219886847425772,18446462603027742720],[12297829382473034410,17361376567555522560,17361641481138401520,18229670572478745804,18384537154654240546],[1081707382268165922,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520],[2459565876494606882,11574427654092267680,14757395258967641292,17361640450346250240,18446462603027742720],[12297829382473034410,17361641481138401520,17447774138291909154,18369900232523579118,18446462603027742720],[12297829382473034410,17361641481138401520,17506092235042726434,18229670572478745804,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,17506320933461357090,18446462603027742720],[11574427654092267680,12297829382473034410,14757395258967641292,17361464872083148880,18446742978492890880],[176609055252640,11574427654092267680,12297829382473034410,14757395258967641292,17361640450346250240],[187647121205930,11574427654092267680,12297829382473034410,14757395258967641292,17361640450346250240],[11574445314997792944,12297829382473034410,14757395258967641292,17361376567555522560,18374966859414961920],[12153113714985830536,17361641481138401520,18374386239965949678,18374966859414961920,18446462603027742720],[280375465148160,12153113714985830536,12297829382473034410,17361641481138401520,18229670572478745804],[280375465148160,12297829382473034410,17361641481138401520,18229670572478745804,18374386239965949678],[280375465148160,144715667487203874,12297829382473034410,17361641481138401520,18229670572478745804],[11574445314997792944,12297829382473034410,18229670572478745804,18374966859414961920,18446462603027742720],[280375465148160,6076556857492915268,12297829382473034410,17361641481138401520,18229670572478745804],[723578337436019370,12153113714985830536,17361641481138401520,18229670572478745804,18374966859414961920],[723578337436019370,6076556857492915268,17361641481138401520,18229670572478745804,18374966859414961920],[12153113714985830536,17361376567555522560,17361641481138401520,18374386239965949678,18374966859414961920],[1081144286285725440,12153113714985830536,12297829382473034410,17361641481138401520,18229670572478745804],[1081144286285725440,12297829382473034410,17361641481138401520,18229670572478745804,18374386239965949678],[12297829382473034410,17361376567555522560,17361606159327350992,18229670572478745804,18374966859414961920],[12297829382473034410,17361376567555522560,17361641481138401520,18229670572478745804,18375529955397402402],[144715667487203874,1081144286285725440,12297829382473034410,17361641481138401520,18229670572478745804],[11574445314997792944,12297829382473034410,17361376567555522560,18229670572478745804,18374966859414961920],[12297829382473034410,17361376567555522560,17361641481138401520,18229670572478745804,18398611049521938244],[1081144286285725440,6076556857492915268,12297829382473034410,17361641481138401520,18229670572478745804]]
def d3 : List (List Nat) := [[1081707382268165922,12297829382473034410,17361641481138401520,18229670572478745804],[11574427654092267680,14757395258967641292,17506320933461357090,18446462603027742720],[280375465148160,12153113714985830536,17361641481138401520,18374386239965949678],[144958659556998946,12297829382473034410,17361641481138401520,18229670572478745804],[280375465148160,11574445314997792944,12297829382473034410,18229670572478745804],[6076762466167357252,12297829382473034410,17361641481138401520,18229670572478745804],[723578337436019370,11574445314997792944,18229670572478745804,18374966859414961920],[1081144286285725440,12153113714985830536,17361641481138401520,18374386239965949678],[1081144286285725440,11574445314997792944,12297829382473034410,18229670572478745804],[6869396000769113924,12297829382473034410,17361641481138401520,18229670572478745804]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem l3 : LevelN true tt 3 d3 := levelStep_fast (nl := 0) (nx := []) (decHints (toC16 []) 0 []) cfg (LevelN_nil true tt 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem l4 : LevelN true tt 4 d4 := levelStep_fast (nl := 10) (nx := (toC16 d3)) (decHints (toC16 [8,6,24,30,32,37,34,36,38,31,33,35,39,12,28]) 39 [11836586345826036539,3685445835384644097,8800843624961]) cfg l3 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem l5 : LevelN true tt 5 d5 := levelStep_fast (nl := 62) (nx := (toC16 d4)) (decHints (toC16 [6,8,0,24,10,28,16,12,4,20,13,17,2,25,22,30,38,31,32,33,35,40,41,71,34,36,37,42,45,47,53,55,56,57,58,60,67,69,73,74,39,43,44,46,48,49,50,51,52,54,59,61,62,63,65,72,75,76,77,78,80,81,82,83,84,85,88,91,64,66,68,70,79,86,87,89,90]) 761 [10050739722083676338,5404516413402188763,3005785655024454523,5413812029979932715,6608376702426618844,6566444360830507803,2537271605843467244,3182691281829866265,3683024616762925875,1384107458274158181,4427163973185654785,15334841518711264000,895379407450946565,2615505900160494859,13022095409869249628,14373192857159040038,6473877699010587480,494141792970443904,13077156720883119813,8613146399387729336,1007304571504794533,16935676529213613348,3857443310630432432,193674611459103607,8217505860595269971,12236650435369348106,12698403623449714560,362879959057335647,914838229188916679,772011217540406449,1263271837636954299,13529159882804851149,1297740401847047091,383110655449870464,1200741125804304,5378555402239321124,1157763753922805762,1153327438256679451,72068112681432849,85570300178165760,778169216291045585,4901999308259750441,7369014891363172352,1224988169622406144,12718732489804222720,12907267113594247425,13781260180784087810,1356794114,18437403795714474240,3612187137901847565,16073629202477259018,4785143945228624,778041940570538001,5827434776840167312,1929036935116164596,9587583567277740255,16071747141433684233,3037590096,17604816207783919632,1275941429589267725,18764998471953,1224979098644788019,3689292593148006673,7349949359804662852,35433939012]) cfg l4 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem l6 : LevelN true tt 6 d6 := levelStep_fast (nl := 172) (nx := (toC16 d5)) (decHints (toC16 [6,8,4,20,16,10,12,0,24,2,17,28,13,25,30,45,35,36,37,38,39,40,41,42,43,57,106,130,131,69,71,72,84,86,88,172,185,201,31,32,33,34,44,47,48,50,51,52,54,56,58,59,60,62,66,68,75,77,79,83,92,105,108,109,110,114,116,118,129,132,133,135,136,137,144,146,147,148,153,155,159,160,162,198,199,200,46,49,53,55,61,63,64,65,67,70,73,74,78,81,82,85,89,90,91,94,95,96,97,98,100,101,102,104,107,115,119,120,122,125,126,127,134,139,141,143,145,150,151,152,154,156,157,158,161,163,164,166,168,169,173,174,177,184,188,189,190,197,22,76,80,87,93,99,103,111,112,113,117,121,123,124,128,138,140,142,149,165,167,170,171,175,176,178,179,180,181,182,183,186,187,191,192,193,194,195,196]) 4646 [14617748481699715481,13382648288092199054,14822291074208021434,15795142182145575807,3590225479265901363,805356202825217907,10902611526468213053,3736713870412427487,8588609911662523243,5371082464925266803,5372910464941451224,11057312606270502408,1005200828867904426,13371392709923125203,4656798244536991920,11865181869058558464,10317992520806685076,9229016865538326751,1006762511254425264,17958555056270231604,3186247318264967949,3657823893329254295,4674511232477168160,3687343145613078710,12710847144381920195,1007094425449607988,7627008756542645780,8882000358835257418,6933136613455705156,4923088233627689990,4218644920846207656,1005200356536695339,55184479206758820,3718622043647025254,807057206579770163,12697744119588453635,3688643055716925873,3691459899889377640,1946530527082885939,7867019216029954075,1007304980022667405,7521021551937589604,5342691895724351494,4946090677512717380,4662574992938255563,12710847758789266648,6643852488831088512,242128691934875871,459367209809432799,6664131969111241531,5355025393043967475,1006439702522564090,3155337241916357,3688560245586857458,6980355075042332895,13065188657886150832,12804490499172724912,1004690704029205169,11724102243587252006,12733190035116771912,1953184696815193584,1953184696819295259,16076480826233975323,7071251411999242336,51035697465705538,9274049675691573350,6148820867389620404,93823560581120,5242880,577222341824579077,1006439563167531702,6598706799168249797,16102395461162737587,13118415115610094160,14271330195434896275,12916243146539397899,4591860390884767542,13360210582945346355,6980379970063238657,1004381556474649486,3995537586583893238,9963162167470720608,12124906953880445748,10034132134852725572,8133244800686306122,17322533136534206210,3509554114934159117,464116326608157107,17658037672938534707,12806092051779554800,3994938280479764480,9322841764537622328,12875852302697838723,3689357061570802097,27266863963288643,4614343396870979686,16129094493082176187,12281561943761718880,4667714912374440004,814223863653352512,12732886382568016657,4278665484620051520,8309386730014182903,16649230626891512185,3688560245573121843,18181277131801562611,8610355680647645197,14969322448271499127,1523484270566461888,7497914372897837062,164396741032039712,7314091468976625157,12914436503735688976,18200126974154209076,8133232131031904467,12109605906063253662,5174478601043620125,27417481828110604,1207265717447217186,16073655486839750879,5787214657715303952,80010021065266449,12731988481173139473,1004725889625428240,10922141450740512595,17513147909608574455,16077851440511703053,16083254796743749248,2687298523112718208,1004409721870742784,2810282874700238873,8174040059646381559,16084902894367838431,1006102140143705472,17586850623723101529,1805362980448958477,6980417803341795681,1229826905290641613,6309788359523848273,76580727361847569,4904719821865487115,6124895493229466948,360287970189639765,9570149208489984,2305993702201690688,2348924005132543298,5765172827205010432,16091485103557248807,5918392205505089680,5918333569636377207,121602847930375963,5776740750644477952,12181658328140611584,9286264583453366103,2843216478183445076,5932685614903592738,2451405292711239426,2316257590600073282,1004338062188094500,9571012730437817,5764610938256425040,121597197186872695,24019124712636496,1501176969304832,1407374883553712,4899916394579100928,1118532,4803766301757440,10812578346630643712,1172795124072,43065817490198528,1263519012951687425,4803766301753361,1099511627776,1229951820370018305,2459547111209837090,72057740637372416,2105890,4919056693532299264,432364328939688209,4504011961008128,76851877296267104,432345635513996800,1152941265985636310,100663313,1794136863980650752,1172794507537,3458765204756631552,510895800197384294,10813864942997893120,7023099882146109592,8075342332781027697,1768095056662683504,1663542886494377494,11592008572028958225,6922315103206400273,9655735193721376776,11591983966268229174,12682418041235900418,1253802134542024705,9838113824079220214,7349937323910856927,5336185043683448832,1155180548295820897,43065817490198529,2459265677750436097,2459547111238139906,72057740637372416,2105890,1244194163885346816,73299656721,1445949376600736000,9803767584827375888,10837086843335428113,8755243519537156319,16071535084055432695,1974380386702036784,16109386202513580255,2459440909787821200,9804214203837710342,9947872917636223199,11592153350530651750,79104405031220838,8174332804767678720,17978615123687702528,17386443210827475469,1229507991458375949,8748654662317598227,798845092500674145,13114869581189505120,811858307431015936,18314652801174289,1229846241859406688,2382703386005873186,600471324590626,4611688226613239824,17896516,76860261364989952,268435456,68719476736,1229786456629706758,52088195135131921,361703209762591888,492730970743,11028742811298318592,10439068302424109090,6147419010397896713,56591794762433605,87961019699200,1073741904,2483579210445234176,4473890,10088063165309911040,15712478832634103120,515468680873657412,8217033317548032005,4613181391822127191,22518341749575152,4919150516801429248,274961793024,4899916416053957973,105576022425668,1501176983588336,360287970189660160,1688850146609284,1118464,8589934848,4611703610613432320,76860260845950020,1911954032398696544,76866124801704209,1157725293814808929,2459565876494467089,1157726003906355234,1229483866789578257,15637237735821938945,72346864910917533,31571436748865570,8183727576151095552,8070461587342893079,11100792542027776279,17510025097891610880,15181879755895972877,1231738556278836733,8143355849750872065,10635092199488884849,5408243783138541575,554188405055271135,1229546529807663104,17592187092993,16068843470461075456,2459547114073098416,153721694452383744,2310346618003529728,33694242,4917930801678581760,6917829263035011348,1229782933934440448,15906639014033265,0,596460863846612992,300235847757824,1172794507264,68719476752,12733945538576121856,17296918867146178688,72076358750079757,16086808390945278400,1184852424406403760,8133425120640237568,11240984676209302582,986533563994149120,17514499960395006208,14631614885304198157,13897940284913725663,1172797665280,510895430830326016,1214579848949792769,1005077731337957649,4503599707119420,1250890120945467395,3689292519763345425,1152921504624742448,68719477009,1004673111309746176,1229114220142930823,1229764173248856081,72057594054705152,0,76860260962995073,1229482722982822064,4803839607771137,1231884581440913664,72169748805215745,1229781765721604319,24262556586242,17388680808864482565,1229782940251618317,1535820954244284753,6994390461393723157,1229782940251586561,16075060549006025041,1229782938247632576,18764998477960,4918531195156824064,6917829263035011348,16068843470726365184,2316257583351990464,5842613622367667268,1007154996128653858,1004584194739855141,333511563519529400,18767413248000,546,24000139924397825,1538600169635867,5787155208555471282,2427536361663299584,121690940520792066,16068931775086309376,291256970885728448,6072048589234765829,13883477250445280529,39421821266706442,6144037992023802948,6148891993927845376,6125195080311574801,1157619720763019605,1229764332448972800,1229846241614028561,4803912901459968,2450522246756835840,131618]) cfg l5 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem l7 : LevelN true tt 7 d7 := levelStep_fast (nl := 153) (nx := (toC16 d6)) (decHints (toC16 [6,4,0,2,8,12,10,16,17,20,24,13,28,22,30,79,145,160,175,43,54,151,153,31,32,33,34,35,36,37,38,39,46,47,48,49,50,51,52,63,64,65,66,67,68,69,70,71,72,73,74,75,84,85,86,87,88,89,90,91,99,100,101,102,103,104,105,107,108,110,112,113,114,121,122,123,124,127,128,129,133,136,138,141,161,162,170,171,174,182,40,41,42,44,45,53,55,56,57,58,59,60,61,62,76,77,78,80,81,82,83,92,93,94,95,96,97,98,106,109,111,115,116,117,118,119,120,125,126,130,131,132,134,135,137,139,140,142,143,144,146,147,148,149,150,152,154,155,156,157,158,159,163,164,165,166,167,168,169,172,173,176,177,178,179,180,181]) 2419 [11366156592060511027,3587856832003030713,3691882059467535283,1006590659726197555,9257353684405791122,17700730665767563649,14395594066835329549,3714281861520411288,2966072610618817331,1006562776173719775,12902240192673214867,6510530714881166832,14714161252298272991,12253582686604270044,15506794236962091805,8749835869247232130,4674517757105895384,2565290648606608892,1517133653504713291,3822981198203863137,2461741443753676869,14825083259857449506,17097513249938743844,12979974606032085577,17551128404690956242,10080478722573452557,16077658113546957369,16091749454532972640,11515369715287741024,16084058469986084018,5071298741113480288,10907963791676678690,3117091422090699300,76923349055856863,229683625570824195,100794880,13118406711708186368,8144309538649014545,106721347371009,7626714512887971936,1229964344246537718,1261437147669336081,17367376053828399377,2438151577292359181,1156113275426971921,1518012214786724113,2382739629107380497,1518013318240792865,5047961696095203345,8094377035078635793,16073440563219732582,13070133171680514416,8083980096027824384,105691092103168,16068843485236494336,1229489735164458096,28822597811597535,1707541557937937,217580225717863936,3458771595673669104,16073347087298854915,2375902893770608,17293822862311870666,1200941575477005,4611686021230096384,13190462766432911360,6980373528850333696,23935753402733829,5788533261299130368,17294021877233309011,2654605851364738829,5910996069655637,3843159504082785557,1513463521929864277,17603685469937532949,1004396175481136653,384213708454535415,4902183518847976714,361696998087524357,13510970914648144,4039149423127699488,2062648938807164944,71584285,293199638751,1125899973951488,2493177360551575552,6414258469834466082,2512202869834450009,2459583642664994338,2459565881075905330,4735068875249558050,1662310268210986035,3482697656723509521,3545198442293965667,1230071010294174515,1229820454690495234,576461942295630091,3701994215512815616,7377796895814451203,3689345296313159686,437130858733973811,5490749963149639680,382935770631951155,7497918357902396912,3689630585446552917,5765504944424825651,5788331139412265812,361697841829740767,1513232564716887893,13574570724295475,13262521459982475296,3689349454066876432,3503800510094525507,14408220272702259,17179870208,16068851680033639920,153720588242718336,405578532839184,216332069683527680,1995682359681027,9162530816,2459565891778650656,517171168592007170,153720766703243487,6417056937211789397,17294485713479410208,1234586777456503053,1310848075679469921,8684911580561875490,382912694260408866,382912694260408866,2459565876494840098,7016996763951239489,9564265244153423282,2597181988778032492,10530016416945095202,16071817507677752700,9162460048,216173335611732191,217032122912510175,9286140956661391904,1004584192419301640,2459802184754139369,155004897838899746,11591983972868882432,17555276578807386114,18329895683653388813,7642034214002501389,656120516309552633,1004312203932739250,4923635420763398810,12322976688883647540,11144476273935467540,4635422550414860834,4635422550414860834,2459570884426474018,1005534900305285184,2788367283112984762,14505426855890914806,2477174091357001433,8584461370768012834,3096980662535287,12695722408405893392,87961215435520,71537009099264,1229797849533775936,1347775544526180352,1157513065165558032,1229781869662310673,1157446068289404928,1301558228093505809,1229790218215821841,1005516408050450689,108331950293250182,382902785282670864,11592058844568617232,16069049152332230666,475946801413792,844455045411039,7455552025963921922,760394810948,194661071602784,6683237548112,16068862690454405216,12323826622051320752,7714094073569474052,1005511427529169863,1005711965584445590,4801082451866617256,1518017712439823860,1446238294882981139,4933841830529785617,4919062190554681668,4803770596725009,73300771840]) cfg l6 rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem l8 : LevelN true tt 8 d8 := levelStep_fast (nl := 31) (nx := (toC16 d7)) (decHints (toC16 [0,2,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60]) 46 [12734658530259505953,12779831119025541809,14630993082129808150,4335871379380285659,23628]) cfg l7 rfl rfl (by decide +kernel)
theorem low : LowN true rr tt 9 := lowSearch bb l8 (by decide +kernel)
end Core
def tt : Nat := 1107339459075915630
def rr : List Nat := [0,1,2,3,4,5]
def ee : List (Nat × Nat × Nat) := [(0, 0, 1),(1, 0, 2),(2, 3, 7),(3, 0, 8),(4, 4, 20),(5, 4, 36)]
theorem bb : baseOK tt rr ee = true := by decide +kernel
theorem z0 : SliceProp true rr tt (6148914691236517205,9,[3,1,2,4,5],false) := mkSlice (w := 0) bb Core.bb Core.low (by decide +kernel)
theorem z1 : SliceProp true rr tt (71777214294589695,9,[0,1,2,4,5],false) := mkSlice (w := 0) bb Core.bb Core.low (by decide +kernel)
def zz : List SliceD := [(6148914691236517205,9,[3,1,2,4,5],false),(71777214294589695,9,[0,1,2,4,5],false)]
theorem zp : ∀ s ∈ zz, SliceProp true rr tt s := by
  intro s hs
  unfold zz at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact z1
  exact absurd hs (by simp)
def cc : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def tabs : Tabs := (cc.map (mkCut true zz),[],[[]],[1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 49, 50, 51, 52, 54, 56, 57, 58, 59],[0, 4, 7, 14, 15, 16, 32, 37, 39, 44, 45, 46, 47, 48, 53, 55, 60, 61, 62, 63])
theorem tp : TabsP true rr tt tabs := mkTabsP (cutsGood zp (by decide +kernel)) (by decide +kernel)
theorem cfg : DagCfg true rr tt ee tabs 2 2 1048575 44 20 1048576 7687704564262408091650526029485488468778488690486939476686911849248701108730175782914991796199458529334349054976436245700579395527514146355935875342059676682858229786447953211926407158686866645519573847981561116812188697751117543609547063447002242017020346369 8061134813471454564702450331367746071149403778627342561766978592325956765086744071570087522699847227396765060321916636335485039665263146015175460486800225477728068298324662539195732386420081192825687147647265448061340763744378078290380812053940375922997109693874175 [2,4,8,32,64,256,512,1024,2048,4096,8192,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,8589934592,17179869184,34359738368,68719476736,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488] [1,16,128,16384,32768,65536,4294967296,137438953472,549755813888,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,9007199254740992,36028797018963968,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808] (toC16 tabs.cuts) (toC16 (tabs.kws.map mkKwM)) := mkDagCfg bb tp (by decide +kernel)

def d9 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem l9 : LevelN true tt 9 d9 := levelStep_fast (nl := 0) (nx := []) (decHints (toC16 [0]) 71 [0,0,0,0,0]) cfg (LevelN_nil true tt 8) rfl rfl (by decide +kernel)
theorem low : LowN true rr tt 10 := lowSearch bb l9 (by decide +kernel)
def physicalTable : Nat := 1107339459075915630
def wit : Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[4,5]⟩,⟨.and,[2,7]⟩,⟨.or,[1,8]⟩,⟨.or,[6,9]⟩,⟨.not,[4]⟩,⟨.and,[1,11]⟩,⟨.or,[5,12]⟩,⟨.and,[6,13]⟩,⟨.and,[2,14]⟩,⟨.not,[15]⟩,⟨.and,[10,16]⟩],17⟩
theorem witLegal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf physicalTable) 12 := ⟨wit,witLegal,by decide,witOK_sound witLegal (by decide +kernel)⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf physicalTable) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := physicalTable) (Tp := tt) (V := 12) (p0 := 1) (p1 := 7) (p2 := 23) (p3 := 55) (by decide +kernel) (by decide +kernel) bb low h hlt
end PEqualNP.Outside.V_meta_128403__k12
theorem PEqualNP.Outside.V_meta_128403__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107339459075915630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107339459075915630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128403__k12.upper, PEqualNP.Outside.V_meta_128403__k12.lower⟩

