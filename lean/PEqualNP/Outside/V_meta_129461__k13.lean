import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129461__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def w0 : Nat := 0x8888888888888888
def w1 : Nat := 0xf0f0f0f0f0f0f0f0
def w2 : Nat := 0xaaaaaaaaaaaaaaaa
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0x2222222222222222
def w5 : Nat := 0x4444444444444444
def w6 : Nat := 0xecececececececec
def w7 : Nat := 0x8a8a8a8a8a8a8a8a
def w8 : Nat := 0xa0a0a0a0a0a0a0a0
def w9 : Nat := 0xa0a0a0a0a0a0a0a
def w10 : Nat := 0xfcfcfcfcfcfcfcfc
def w11 : Nat := 0x3030303030303030
def w12 : Nat := 0xcececececececece
def w13 : Nat := 0xa8a8a8a8a8a8a8a8
def w14 : Nat := 0xc0c0c0c0c0c0c0c0
def w15 : Nat := 0x5050505050505050
def w16 : Nat := 0xeeeeeeeeeeeeeeee
def w17 : Nat := 0xf2f2f2f2f2f2f2f2
def w18 : Nat := 0xd0d0d0d0d0d0d0d0
def w19 : Nat := 0xf4f4f4f4f4f4f4f4
def w20 : Nat := 0xb0b0b0b0b0b0b0b0
def w21 : Nat := 0x4c4c4c4c4c4c4c4c
def w22 : Nat := 0xc8c8c8c8c8c8c8c8
def w23 : Nat := 0x3232323232323232
def w24 : Nat := 0xeaeaeaeaeaeaeaea
def w25 : Nat := 0x2a2a2a2a2a2a2a2a
def w26 : Nat := 0x5454545454545454
def w27 : Nat := 0xc0c0c0c0c0c0c0c
def w28 : Nat := 0xfafafafafafafafa
def w29 : Nat := 0xe0e0e0e0e0e0e0e0
def w30 : Nat := 0xbabababababababa
def w31 : Nat := 0xff00ff00ff00ff00
def w32 : Nat := 0xf8f8f8f8f8f8f8f8
def w33 : Nat := 0x7700770077007700
def w34 : Nat := 0xe0e0e0e0e0e0e0e
def w35 : Nat := 0xee00ee00ee00ee00
def w36 : Nat := 0xfc00fc00fc00fc00
def w37 : Nat := 0xcfcccfcccfcccfcc
def w38 : Nat := 0xfc00fc00fc00fc
def w39 : Nat := 0xfcf0fcf0fcf0fcf0
def w40 : Nat := 0x30f030f030f030f0
def w41 : Nat := 0xf0c0f0c0f0c0f0c0
def w42 : Nat := 0xf0c0f0c0f0c0f0c
def w43 : Nat := 0xcc00cc00cc00cc
def w44 : Nat := 0x3300330033003300
def w45 : Nat := 0xc0ccc0ccc0ccc0cc
def w46 : Nat := 0xcc00cc00cc00cc00
def w47 : Nat := 0xffccffccffccffcc
def w48 : Nat := 0xf000f000f000f000
def w49 : Nat := 0xfff0fff0fff0fff0
def w50 : Nat := 0xf000f000f000f0
def w51 : Nat := 0xf000f000f000f00
def w52 : Nat := 0xb200b200b200b200
def w53 : Nat := 0xd000d000d000d000
def w54 : Nat := 0x1300130013001300
def w55 : Nat := 0xba00ba00ba00ba00
def w56 : Nat := 0xf200f200f200f200
def w57 : Nat := 0x2f002f002f002f00
def w58 : Nat := 0xec00ec00ec00ec00
def w59 : Nat := 0xb300b300b300b300
def w60 : Nat := 0x1010101010101010
def w61 : Nat := 0x2020202020202020
def w62 : Nat := 0xdcdcdcdcdcdcdcdc
def w63 : Nat := 0xf444f444f444f444
def w64 : Nat := 0xe8a8e8a8e8a8e8a8
def w65 : Nat := 0xfaaafaaafaaafaaa
def w66 : Nat := 0xaaa0aaa0aaa0aaa
def w67 : Nat := 0xc888c888c888c888
def w68 : Nat := 0xfcccfcccfcccfccc
def w69 : Nat := 0xeccceccceccceccc
def w70 : Nat := 0x3222322232223222
def w71 : Nat := 0x5000500050005000
def w72 : Nat := 0xa000a000a000a000
def w73 : Nat := 0x3000300030003000
def w74 : Nat := 0x2a002a002a002a
def w75 : Nat := 0xffff0000ffff0000
def w76 : Nat := 0x8080aaaa8080aaaa
def w77 : Nat := 0xaa00aa00aa00aa
def w78 : Nat := 0x3f3f00003f3f0000
def w79 : Nat := 0xffc0ffc0ffc0ffc0
def w80 : Nat := 0xaa80aa80aa80aa80
def w81 : Nat := 0xaaaa0000aaaa0000
def w82 : Nat := 0x3f0000003f0000
def w83 : Nat := 0x2a2a00002a2a0000
def w84 : Nat := 0xf0f00000f0f0000
def w85 : Nat := 0xfff0ff00fff0ff00
def w86 : Nat := 0xf0000000f0000
def w87 : Nat := 0xf0f00000f0f00000
def w88 : Nat := 0xaaaa0000aaaa
def w89 : Nat := 0xcf0c0008cf0c0008
def w90 : Nat := 0xf0f000a0f0f000a
def w91 : Nat := 0xf3000000f3000000
def w92 : Nat := 0x30f0008030f0008
def w93 : Nat := 0xff000000ff000000
def w94 : Nat := 0x30f0000030f0000
def w95 : Nat := 0xccc4ccc4ccc4ccc4
def w96 : Nat := 0x30f000a030f000a
def w97 : Nat := 0x30f020a030f020a
def w98 : Nat := 0xffccccccffcccccc
def w99 : Nat := 0xcccccc00cccccc
def w100 : Nat := 0xcfcc0088cfcc0088
def w101 : Nat := 0xfcf0fcf4fcf0fcf4
def w102 : Nat := 0xf0f0a0a0f0f0a0a
def w103 : Nat := 0x3ff02aa03ff02aa
def w104 : Nat := 0xf3ffa2aaf3ffa2aa
def w105 : Nat := 0xc000c000c000c00
def w106 : Nat := 0xc040c040c040c04
def w107 : Nat := 0xff0c0000ff0c0000
def w108 : Nat := 0xf0faf0faf0faf0fa
def w109 : Nat := 0xff0c0008ff0c0008
def w110 : Nat := 0xff040000ff04
def w111 : Nat := 0xf300f300f300f300
def w112 : Nat := 0xff440000ff44
def w113 : Nat := 0xffff00aaffff00aa
def w114 : Nat := 0xcff00aa0cff00aa
def w115 : Nat := 0xff000000ff00
def w116 : Nat := 0xf300ff00f300ff00
def w117 : Nat := 0xffff0808ffff0808
def w118 : Nat := 0xc0c08080c0c0808
def w119 : Nat := 0xf0ffa0aaf0ffa0aa
def w120 : Nat := 0xff0c0c0cff0c0c0c
def w121 : Nat := 0xffff22aaffff22aa
def w122 : Nat := 0x33ff22aa33ff22aa
def w123 : Nat := 0xffff0a0affff0a0a
def w124 : Nat := 0xc0c0ccccc0c0cccc
def w125 : Nat := 0xffff8888ffff8888
def w126 : Nat := 0xfcf00000fcf00000
def w127 : Nat := 0xffff020affff020a
def w128 : Nat := 0x20a020a020a020a
def w129 : Nat := 0xfcf000a0fcf000a0
def w130 : Nat := 0xcccc8888cccc8888
def w131 : Nat := 0xffffaaaaffffaaaa
def w132 : Nat := 0xcf0f000acf0f000a
def w133 : Nat := 0xcf0f8a0acf0f8a0a
def w134 : Nat := 0xfcf0f0f0fcf0f0f0
def w135 : Nat := 0x30f0a0a030f0a0a
def w136 : Nat := 0xff00aa00ff00aa
def w137 : Nat := 0xf300f000f300f000
def w138 : Nat := 0xfcf0fff0fcf0fff0
def w139 : Nat := 0xffff000affff000a
def w140 : Nat := 0xff00ffaaff00ffaa
def w141 : Nat := 0xcfcc0000cfcc0000
def w142 : Nat := 0xc0cc8088c0cc8088
def w143 : Nat := 0xfff0f0f0fff0f0f0
def w144 : Nat := 0xcf00cc00cf00cc00
def w145 : Nat := 0xf0c0c0c0f0c0c0c
def w146 : Nat := 0xcc00cc44cc00cc44
def w147 : Nat := 0x3300000033000000
def w148 : Nat := 0xf0fff0faf0fff0fa
def w149 : Nat := 0xcc00cccccc00cccc
def w150 : Nat := 0xcfcf0000cfcf0000
def w151 : Nat := 0xfcfc0000fcfc0000
def w152 : Nat := 0xff54ff54ff54ff54
def w153 : Nat := 0xff44ff44ff44ff44
def w154 : Nat := 0x3aa03aa03aa03aa
def w155 : Nat := 0xfc00feaafc00feaa
def w156 : Nat := 0x300030003000300
def w157 : Nat := 0x300abaa0300abaa
def w158 : Nat := 0x300ff000300ff00
def w159 : Nat := 0xff08ff08ff08ff08
def w160 : Nat := 0xff04ff04ff04ff04
def w161 : Nat := 0xf30cf30cf30cf30c
def w162 : Nat := 0xf3aaf3aaf3aaf3aa
def w163 : Nat := 0xcaa0caa0caa0caa
def w164 : Nat := 0xc00aeaa0c00aeaa
def w165 : Nat := 0xcff0c000cff0c00
def w166 : Nat := 0xff0cff0cff0cff0c
def w167 : Nat := 0xcc44cc44cc44cc44
def w168 : Nat := 0xcff00000cff0000
def w169 : Nat := 0xcff08aa0cff08aa
def w170 : Nat := 0xf300fbaaf300fbaa
def w171 : Nat := 0xf0f0fff0f0f0fff0
def w172 : Nat := 0x808080808080808
def w173 : Nat := 0x404040404040404
def w174 : Nat := 0xfcfcf0f0fcfcf0f0
def w175 : Nat := 0xff0cff00ff0cff00
def w176 : Nat := 0xaeaeaaaaaeaeaaaa
def w177 : Nat := 0xa2a2aaaaa2a2aaaa
def w178 : Nat := 0xffaaffaaffaaffaa
def w179 : Nat := 0xfbaaffaafbaaffaa
def w180 : Nat := 0x8aa00aa08aa00aa
def w181 : Nat := 0xfc0cff0cfc0cff0c
def w182 : Nat := 0xcff0c0c0cff0c0c
def w183 : Nat := 0xe0a0e0a0e0a0e0a
def w184 : Nat := 0xf2faf2faf2faf2fa
def w185 : Nat := 0x32fa32fa32fa32fa
def w186 : Nat := 0xce0ace0ace0ace0a
def w187 : Nat := 0xc4c4c4c4c4c4c4c4
def w188 : Nat := 0x33f033f033f033f0
def w189 : Nat := 0xcc88cc88cc88cc88
def w190 : Nat := 0xeeaa0000eeaa
def w191 : Nat := 0xeeaaeeaaeeaaeeaa
def w192 : Nat := 0x22aa22aa22aa22aa
def w193 : Nat := 0xff88ff88ff88ff88
def w194 : Nat := 0x33aa33aa33aa33aa
def w195 : Nat := 0xccaaccaaccaaccaa
def w196 : Nat := 0xcc00eeaacc00eeaa
def w197 : Nat := 0x30f0fcf030f0fcf0
def w198 : Nat := 0xffffcc00ffffcc00
def w199 : Nat := 0xff00cc00ff00cc00
def w200 : Nat := 0xfcf030f0fcf030f0
def w201 : Nat := 0xff003300ff003300
def w202 : Nat := 0x33ff000033ff0000
def w203 : Nat := 0x33cc33cc33cc33cc
def w204 : Nat := 0x30c030c030c030c
def w205 : Nat := 0xffcc0000ffcc0000
def w206 : Nat := 0xfafa0000fafa
def w207 : Nat := 0xf0a0f0a0f0a0f0a
def w208 : Nat := 0x30a030a030a030a
def w209 : Nat := 0xf0f0fafaf0f0fafa
def w210 : Nat := 0xfcf0fefafcf0fefa
def w211 : Nat := 0xfffff0f0fffff0f0
def w212 : Nat := 0xff00f000ff00f000
def w213 : Nat := 0xcfcfcccccfcfcccc
def w214 : Nat := 0xfcf8fcf8fcf8fcf8
def w215 : Nat := 0xfcf4fcf4fcf4fcf4
def w216 : Nat := 0xffff4444ffff4444
def w217 : Nat := 0xccc8ccc8ccc8ccc8
def w218 : Nat := 0xfefa0000fefa
def w219 : Nat := 0xfefafefafefafefa
def w220 : Nat := 0xffaa0000ffaa
def w221 : Nat := 0xfcfafcfafcfafcfa
def w222 : Nat := 0xcccc4444cccc4444
def w223 : Nat := 0xcccc0000cccc0000
def w224 : Nat := 0x30f000c030f000c
def w225 : Nat := 0xcccc0000cccc
def w226 : Nat := 0xfffffcf0fffffcf0
def w227 : Nat := 0xff00fc00ff00fc00
def w228 : Nat := 0xff000300ff000300
def w229 : Nat := 0xffaaaaaaffaaaaaa
def w230 : Nat := 0xaaaaaa00aaaaaa
def w231 : Nat := 0xfcf000f0fcf000f0
def w232 : Nat := 0x3300ff003300ff00
def w233 : Nat := 0xcf0ccf0ccf0ccf0c
def w234 : Nat := 0xccffcc00ccffcc00
def w235 : Nat := 0xeeaaaaaaeeaaaaaa
def w236 : Nat := 0x22aaaaaa22aaaaaa
def w237 : Nat := 0xfefafafafefafafa
def w238 : Nat := 0x20a0a0a020a0a0a
def w239 : Nat := 0x30f0f0f030f0f0f0
def w240 : Nat := 0x33f0fff033f0fff0
def w241 : Nat := 0xcc000000cc000000
def w242 : Nat := 0x30c030c030c030c0
def w243 : Nat := 0xcf0fcc00cf0fcc00
def w244 : Nat := 0xf000ff00f000ff00
def w245 : Nat := 0xfcc00cc0fcc00cc
def w246 : Nat := 0xc0ccccc0c0ccccc
def w247 : Nat := 0xb0a0b0a0b0a0b0a
def w248 : Nat := 0xf3f0f3f0f3f0f3f0
def w249 : Nat := 0xc0a0c0a0c0a0c0a
def w250 : Nat := 0xf3faf3faf3faf3fa
def w251 : Nat := 0xc0f080a0c0f080a
def w252 : Nat := 0xf3f0fbfaf3f0fbfa
def w253 : Nat := 0x3030f0f03030f0f0
def w254 : Nat := 0xeeeeaaaaeeeeaaaa
def w255 : Nat := 0x2222aaaa2222aaaa
def w256 : Nat := 0xffccff00ffccff00
def w257 : Nat := 0x33ccff0033ccff00
def w258 : Nat := 0xff0f0000ff0f0000
def w259 : Nat := 0xbbbbaaaabbbbaaaa
def w260 : Nat := 0x8888aaaa8888aaaa
def w261 : Nat := 0xeeaaffaaeeaaffaa
def w262 : Nat := 0x22aa00aa22aa00aa
def w263 : Nat := 0xfefafffafefafffa
def w264 : Nat := 0x20a000a020a000a
def w265 : Nat := 0xff000000ff0000
def w266 : Nat := 0xf0f0c0c0f0f0c0c
def w267 : Nat := 0xccc0ccc0ccc0ccc0
def w268 : Nat := 0xcfc0ccc0cfc0ccc0
def w269 : Nat := 0xa3aaa3aaa3aaa3aa
def w270 : Nat := 0xc3ccc3ccc3ccc3cc
def w271 : Nat := 0x4c444c444c444c44
def w272 : Nat := 0xa0aaa0aaa0aaa0aa
def w273 : Nat := 0xcfcc4544cfcc4544
def w274 : Nat := 0x2022aaaa2022aaaa
def w275 : Nat := 0x8c888c888c888c88
def w276 : Nat := 0xc0cc4044c0cc4044
def w277 : Nat := 0xafafaaaaafafaaaa
def w278 : Nat := 0xa0a0aaaaa0a0aaaa
def w279 : Nat := 0xc3c3ccccc3c3cccc
def w280 : Nat := 0x20aa22aa20aa22aa
def w281 : Nat := 0xfff0fcf0fff0fcf0
def w282 : Nat := 0xf00fff00f00fff00
def w283 : Nat := 0xcccfcccccccfcccc
def w284 : Nat := 0x33ffaaaa33ffaaaa
def w285 : Nat := 0x33cccccc33cccccc
def w286 : Nat := 0xa0808080a080808
def w287 : Nat := 0xccffaaaaccffaaaa
def w288 : Nat := 0xf0ffaaaaf0ffaaaa
def w289 : Nat := 0xf0000000f000000
def w290 : Nat := 0x303000003030000
def w291 : Nat := 0xfeaafeaafeaafeaa
def w292 : Nat := 0x2aa02aa02aa02aa
def w293 : Nat := 0xfc000000fc000000
def w294 : Nat := 0x3ff000003ff0000
def w295 : Nat := 0xfcff0000fcff0000
def w296 : Nat := 0xfc00ff00fc00ff00
def w297 : Nat := 0xfcfcfc00fcfcfc
def w298 : Nat := 0xfc00fcfcfc00fcfc
def w299 : Nat := 0xaeaaaeaaaeaaaeaa
def w300 : Nat := 0xa2aaa2aaa2aaa2aa
def w301 : Nat := 0xc0000000c000000
def w302 : Nat := 0xf3ff0000f3ff0000
def w303 : Nat := 0xf0fcf0fcf0fcf0fc
def w304 : Nat := 0xc000c000c000c
def w305 : Nat := 0xfbaafbaafbaafbaa
def w306 : Nat := 0x8aa08aa08aa08aa
def w307 : Nat := 0xffffff00ffffff00
def w308 : Nat := 0xc0c00000c0c0000
def w309 : Nat := 0xf3f30000f3f30000
def w310 : Nat := 0xc00ff000c00ff00
def w311 : Nat := 0xf0ff0000f0ff0000
def w312 : Nat := 0xc0c0c000c0c0c
def w313 : Nat := 0xc000c0c0c000c0c
def w314 : Nat := 0xf0fff0f0f0fff0f0
def w315 : Nat := 0xcc000000cc00
def w316 : Nat := 0xffffccccffffcccc
def w317 : Nat := 0x3333000033330000
def w318 : Nat := 0xfcf00000fcf0
def w319 : Nat := 0xccff0000ccff0000
def w320 : Nat := 0xf3fff0f0f3fff0f0
def w321 : Nat := 0xfff00000fff00000
def w322 : Nat := 0xc000cc00c000cc00
def w323 : Nat := 0xf0c00000f0c0000
def w324 : Nat := 0xf0f30000f0f30000
def w325 : Nat := 0xffff0f0cffff0f0c
def w326 : Nat := 0xf0c00000f0c
def w327 : Nat := 0xf0c0ffccf0c0ffcc
def w328 : Nat := 0xfffcf0f0fffcf0f0
def w329 : Nat := 0xf0c00000f0c00000
def w330 : Nat := 0x30f0f00030f0f0
def w331 : Nat := 0xf0fc0000f0fc0000
def w332 : Nat := 0xf0300000f030000
def w333 : Nat := 0xff330000ff330000
def w334 : Nat := 0xfff3f0f0fff3f0f0
def w335 : Nat := 0xfcf00cc0fcf00cc
def w336 : Nat := 0xbbaabbaabbaabbaa
def w337 : Nat := 0x88aa88aa88aa88aa
def w338 : Nat := 0xfbfafbfafbfafbfa
def w339 : Nat := 0x80a080a080a080a
def w340 : Nat := 0xf3f00000f3f00000
def w341 : Nat := 0xc0f00000c0f0000
def w342 : Nat := 0xf3f0f0f0f3f0f0f0
def w343 : Nat := 0xfcfff0f0fcfff0f0
def w344 : Nat := 0x3f0f33003f0f3300
def w345 : Nat := 0xfc00f000fc00f000
def w346 : Nat := 0x3000f0003000f00
def w347 : Nat := 0xcc000000cc0000
def w348 : Nat := 0xf3f0fff0f3f0fff0
def w349 : Nat := 0xf3f3f0f0f3f3f0f0
def w350 : Nat := 0xcc00ff00cc00ff00
def w351 : Nat := 0xccc00000ccc00000
def w352 : Nat := 0x3330fff03330fff0
def w353 : Nat := 0xcfcc0f00cfcc0f00
def w354 : Nat := 0xc0cc0000c0cc0000
def w355 : Nat := 0xc000f000c000f00
def w356 : Nat := 0x30f000f030f000f0
def w357 : Nat := 0xccc0fff0ccc0fff0
def w358 : Nat := 0x3f330f003f330f00
def w359 : Nat := 0x333f0000333f0000
def w360 : Nat := 0xcccf0000cccf0000
def w361 : Nat := 0x3330333033303330
def w362 : Nat := 0xccccc000ccccc
def w363 : Nat := 0xafaaafaaafaaafaa
def w364 : Nat := 0x8088808880888088
def w365 : Nat := 0x4044404440444044
def w366 : Nat := 0x3f3300003f330000
def w367 : Nat := 0xc0ccccccc0cccccc
def w368 : Nat := 0xc00cccc0c00cccc
def w369 : Nat := 0xcf00cc00cf00cc
def w370 : Nat := 0x3f0033003f003300
def w371 : Nat := 0xff0fff00ff0fff00
def w372 : Nat := 0xccc0ccccccc0cccc
def w373 : Nat := 0xccc00cc0ccc00cc
def w374 : Nat := 0xf0fcfcfcf0fcfcfc
def w375 : Nat := 0xccc0c0c0ccc0c0c0
def w376 : Nat := 0xccffccccccffcccc
def w377 : Nat := 0xc0f0c0c0c0f0c0c
def w378 : Nat := 0xfcf0fcfcfcf0fcfc
def w379 : Nat := 0xc0ccc0c0c0ccc0c0
def w380 : Nat := 0xff33ff00ff33ff00
def w381 : Nat := 0x3333330033333300
def w382 : Nat := 0xfff0fff0888088a0
def w383 : Nat := 0xffff000088880000
def w384 : Nat := 0xf0ff0000f0f80000
def w385 : Nat := 0xffffffff888888aa
def w386 : Nat := 0xffffcccccccccccc
def w387 : Nat := 0xffffffffaaaaaaaa
def w388 : Nat := 0xf000f0008000a
def w389 : Nat := 0xfff0fff0ff80ffa0
def w390 : Nat := 0xff00ff008800aa
def w391 : Nat := 0xf0f0f0f0808080a0
def w392 : Nat := 0xf0fff0fff0f8f0fa
def w393 : Nat := 0xff000000880000
def w394 : Nat := 0xccccccff888888aa
def w395 : Nat := 0xffffffff00000000
def w396 : Nat := 0xf0fff000f0fff00
def w397 : Nat := 0xf0fffff0a0aaaaa
def w398 : Nat := 0xcccccccc88888888
def w399 : Nat := 0xfff0ff00aaa0aa00
def w400 : Nat := 0xffff0000aaaa0000
def w401 : Nat := 0xf0ff0f00f0ff0f0
def w402 : Nat := 0xf00f0000f00f0
def w403 : Nat := 0xfffff0f0aaaaa0a0
def w404 : Nat := 0xf00ff000a00aa
def w405 : Nat := 0xffff0000aaaa
def w406 : Nat := 0xffff000000000000
def w407 : Nat := 0xaaaaaaaa
def w408 : Nat := 0xffff0000000f0000
def w409 : Nat := 0xffff00000f0f0000
def w410 : Nat := 0xf0ff0000000f0000
def w411 : Nat := 0xfcfccccccccccccc
def w412 : Nat := 0xf0f0f0f0f0f0
def w413 : Nat := 0xf00ff00fff0ff00
def w414 : Nat := 0xf0fffff00000000
def w415 : Nat := 0xff00fff0ff00
def w416 : Nat := 0xff0000000f0000
def w417 : Nat := 0xf0f0f0f0808080a
def w418 : Nat := 0xffff0000
def w419 : Nat := 0xf0f0f000f0f0f000
def w420 : Nat := 0xf0000000f00000
def w421 : Nat := 0x3333333322222222
def w422 : Nat := 0xfffffffff0f00000
def w423 : Nat := 0xf0f00000
def w424 : Nat := 0xf0f00000a0a00000
def w425 : Nat := 0xf00ff000f00ff00
def w426 : Nat := 0xff00f000ff00f0
def w427 : Nat := 0x3333300033333000
def w428 : Nat := 0xfffff000fffff000
def w429 : Nat := 0xfff0f000fff0f000
def w430 : Nat := 0xf0ff0000f0ff000
def w431 : Nat := 0xff00ff00ff00ff0
def w432 : Nat := 0xf00f0000f00f0000
def w433 : Nat := 0xf0fff000f0fff000
def w434 : Nat := 0xffff00f0ffff00f0
def w435 : Nat := 0xccccccfcccccccfc
def w436 : Nat := 0xfff000f0fff000f0
def w437 : Nat := 0xfff0fff0fff00000
def w438 : Nat := 0xfff0fff0
def w439 : Nat := 0xfff00f00fff00f00
def w440 : Nat := 0xf0f0f0f0
def w441 : Nat := 0xfff00000fff00
def w442 : Nat := 0xf0f0f000f0f0f00
def w443 : Nat := 0xbbbbbbaabbbbbbaa
def w444 : Nat := 0x888888aa888888aa
def w445 : Nat := 0xf0f000f0f0f000f0
def w446 : Nat := 0xfffffffffff00000
def w447 : Nat := 0xfff00000
def w448 : Nat := 0xff00ff00fff0ff00
def w449 : Nat := 0x3300330033333300
def w450 : Nat := 0xffffffff00f000f0
def w451 : Nat := 0xff0f00f0ff0f00f0
def w452 : Nat := 0xffffffff00f00000
def w453 : Nat := 0xffff000000f00000
def w454 : Nat := 0xf0f0f000f0f0f0
def w455 : Nat := 0xffff0000f0f00000
def w456 : Nat := 0xf0ff0000f0ff00
def w457 : Nat := 0xffffffffff0f0000
def w458 : Nat := 0xf0f0f0f0f0f00000
def w459 : Nat := 0xf0ffff00f00000
def w460 : Nat := 0xff000000fff00000
def w461 : Nat := 0xffff0f00ffff0f00
def w462 : Nat := 0xffffffff0f000f00
def w463 : Nat := 0xf0f00000f0f0
def w464 : Nat := 0xff0ff000ff0ff00
def w465 : Nat := 0xf0f0000000f00000
def w466 : Nat := 0xffff0000ffffff00
def w467 : Nat := 0xffff000000ff0000
def w468 : Nat := 0xfcfcccccfcfccccc
def w469 : Nat := 0x3030000030300000
def w470 : Nat := 0xffffffff0f0f0000
def w471 : Nat := 0xfff0ff00
def w472 : Nat := 0x3333303033333030
def w473 : Nat := 0xfffff0f0
def w474 : Nat := 0xffff0000fffff0f0
def w475 : Nat := 0x3330330033303300
def w476 : Nat := 0xf0f0000000000000
def w477 : Nat := 0xf0fffff0f0f0000
def w478 : Nat := 0xf0f0f0f000f000f0
def w479 : Nat := 0xfff0ff0000f00000
def w480 : Nat := 0xf0f0f000
def w481 : Nat := 0xffffffff000f0000
def w482 : Nat := 0xffff00000000
def w483 : Nat := 0xffff0000fff00000
def w484 : Nat := 0xfff0ff00fff00000
def w485 : Nat := 0x5f5f00005f5f0000
def w486 : Nat := 0xf0ff00f0f0ff00f0
def w487 : Nat := 0xff00ff000f00ff00
def w488 : Nat := 0xf0f0000ff0fff00
def w489 : Nat := 0xf0f00000fff0ff00
def w490 : Nat := 0xfffff0f00f0ff0f0
def w491 : Nat := 0xffffff000f0fff00
def w492 : Nat := 0xf00f0000f00f000
def w493 : Nat := 0xffffffff0f0ff0f0
def w494 : Nat := 0xf0ff0f0
def w495 : Nat := 0xf0f00000f0ff0f0
def w496 : Nat := 0xffffff000f0f0f00
def w497 : Nat := 0xcccccc00cccccc00
def w498 : Nat := 0xf0f0000000f0000
def w499 : Nat := 0xf0f0000ff0f0000
def w500 : Nat := 0xf0f00000f0fff00
def w501 : Nat := 0xf0f00000f0f0ff00
def w502 : Nat := 0xf0f00000f0f0f000
def w503 : Nat := 0xff00ff00fff0fff0
def w504 : Nat := 0xffffff00ff0fff00
def w505 : Nat := 0xf0f00000fff00000
def w506 : Nat := 0xf0f00000f0f0f00
def w507 : Nat := 0xfff00000fff0000
def w508 : Nat := 0xff0ff000ff0ff000
def w509 : Nat := 0xf0000000f0
def w510 : Nat := 0xffffffffffff0000
def w511 : Nat := 0xfff00000fff0
def w512 : Nat := 0x3333333033333330
def w513 : Nat := 0xff00ff00ffffff00
def w514 : Nat := 0xff00fff0ff00fff0
def w515 : Nat := 0xf000f0
def w516 : Nat := 0xfffffffff0f0f0f0
def w517 : Nat := 0xff0f0000
def w518 : Nat := 0xffff0000ff0f0000
def w519 : Nat := 0xf000f000f00000
def w520 : Nat := 0xff0fff0fff0f0000
def w521 : Nat := 0xff00ff00ff0000
def w522 : Nat := 0xf0000000f0000000
def w523 : Nat := 0xffffffffff00ff00
def w524 : Nat := 0xff00ff00
def w525 : Nat := 0xfffffffffff0ff00
def w526 : Nat := 0xa0a00000a0a00000
def w527 : Nat := 0xa0aaaaa0a0aaaaa
def w528 : Nat := 0xff00ff00f00000
def w529 : Nat := 0xff00ff00f000f0
def w530 : Nat := 0xf0f0ff00f0f0ff00
def w531 : Nat := 0xaaaaa0a0aaaaa0a0
def w532 : Nat := 0xfffff0f000000000
def w533 : Nat := 0x5555505055555050
def w534 : Nat := 0xff0fff00
def w535 : Nat := 0xf0f0fffff0f00000
def w536 : Nat := 0xffffff00f0f0f000
def w537 : Nat := 0xff000000f00000
def w538 : Nat := 0xff000000ff0f0000
def w539 : Nat := 0xffffff00fff0ff00
def w540 : Nat := 0xffff0000ffff00
def w541 : Nat := 0x3033303030333030
def w542 : Nat := 0xfff0fff0fff0ff00
def w543 : Nat := 0xff0fff0fff0fff00
def w544 : Nat := 0x3030303033333030
def w545 : Nat := 0xf000f000f0f0f000
def w546 : Nat := 0xfffffff0fffffff0
def w547 : Nat := 0xffff0000f0f0
def w548 : Nat := 0xf000f0f0f000f0f0
def w549 : Nat := 0xf0f0f0f0fff0fff0
def w550 : Nat := 0xf0f0f0f0f0f0000
def w551 : Nat := 0xf0f0f0f0fffff0f0
def w552 : Nat := 0xf0f0f0f00000f0f0

def s0_T : Nat := 0x7878787878787878
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x8,0x10,0x20,0x40]
def s0_QM : List Nat := [0x1,0x2,0x4,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w3,w1],[w0,w1],[w4,w2,w1],[w5,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0x0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [0x43210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x4646464646464646
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x40]
def s1_QM : List Nat := [0x1,0x8,0x10,0x20,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w2,w6],[w7,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w8,w2,w3],[w9,w2,w3],[w2,w3,w10],[w11,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x6464646464646464
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x4,0x20,0x40]
def s2_QM : List Nat := [0x1,0x2,0x8,0x10,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w2,w12],[w13,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w2,w3],[w9,w2,w3],[w2,w3,w10],[w11,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x6060606060606060
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[5,6],[0,1,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x20,0x40]
def s3_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w8,w14],[w11,w15]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w8,w3,w1],[w15,w3,w1],[w2,w14,w1],[w11,w2,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 4 [0x1010]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x3210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x1818181818181818
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x8,0x10]
def s4_QM : List Nat := [0x1,0x2,0x4,0x20,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s4_d_2 : List (List Nat) := [[w0,w16,w1],[w2,w3,w17],[w2,w3,w18],[w2,w3,w19],[w2,w20,w3],[w2,w6,w1],[w21,w2,w1],[w2,w22,w1],[w23,w2,w1],[w9,w15,w3],[w3,w24,w1],[w25,w3,w1],[w13,w3,w1],[w26,w3,w1],[w27,w11,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 15 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w3,w1],[w2,w3,w16,w1],[w4,w2,w3,w1],[w5,w2,w3,w1],[w8,w2,w3,w1],[w2,w3,w1,w28],[w9,w2,w3,w1],[w15,w2,w3,w1],[w2,w14,w3,w1],[w2,w3,w1,w10],[w27,w2,w3,w1],[w11,w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 15) (nx := s4_x_2) (decHints s4_P 18 [0xb0ba119876543200,0x1b1b3b2]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 12 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 12) (nx := s4_x_3) (decHints s4_P 12 [0xba1987654320]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 0x3636363636363636
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x4,0x10,0x20]
def s5_QM : List Nat := [0x1,0x8,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_1 : List (List Nat) := [[w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w2,w3,w28],[w3,w1,w28],[w3,w28],[w9,w3,w1],[w15,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0x0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (decHints s5_P 5 [0x43210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x1a1a1a1a1a1a1a1a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x8,0x10]
def s6_QM : List Nat := [0x1,0x4,0x20,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w2,w20],[w24,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w2,w16,w1],[w5,w2,w1],[w2,w14,w1],[w11,w2,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [0x10]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x4a4a4a4a4a4a4a4a
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x8,0x40]
def s7_QM : List Nat := [0x1,0x4,0x10,0x20,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w2,w29],[w30,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w2,w16,w1],[w5,w2,w1],[w2,w14,w1],[w11,w2,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [0x10]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x4848484848484848
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6],[0,1,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x8,0x40]
def s8_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w0,w14],[w27,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w3,w1],[w5,w3,w1],[w2,w14,w3],[w27,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 4 [0x1010]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x2e2e2e2e2e2e2e2e
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x4,0x8,0x20]
def s9_QM : List Nat := [0x1,0x10,0x40,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := [[w2,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 0x7078707870787078
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,6,12,13,14],[0,1,2,7,8,9,10,11,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x8,0x10,0x20,0x40,0x1000,0x2000,0x4000]
def s10_QM : List Nat := [0x1,0x2,0x4,0x80,0x100,0x200,0x400,0x800,0x8000]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x8e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 0x7850785078507850
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,6,11,12,13,14],[0,1,2,3,5,7,8,9,10,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x10,0x40,0x800,0x1000,0x2000,0x4000]
def s11_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x80,0x100,0x200,0x400,0x8000]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2]]
def s11_d_5 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 14 [0x1e11e0201e21e121,0x7e0]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0x4644464446444644
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,6,9,10,14],[0,1,3,4,5,7,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x4,0x40,0x200,0x400,0x4000]
def s12_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x800,0x1000,0x2000,0x8000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0xae0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 0x4640464046404640
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[6,9,10,14],[0,1,2,3,4,5,7,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x40,0x200,0x400,0x4000]
def s13_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x80,0x100,0x800,0x1000,0x2000,0x8000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s13_d_3 : List (List Nat) := [[w2,w3,w32,w31],[w33,w2,w3,w1],[w34,w2,w3,w31],[w2,w3,w35,w1],[w4,w5,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 5 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w2,w3,w1,w31],[w2,w3,w16,w1,w31],[w4,w2,w3,w1,w31],[w5,w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 10 [0x6605413012]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 13 [0x6e01e11e01e15432,0x1]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 0x340034003400340
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0x5555555555555555,5,[1,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[6,8,9],[0,1,2,3,4,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x40,0x100,0x200]
def s14_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 8191 3 13 8192 67117057 549755813887 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0xcfe0]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 0xf780f780f780f78
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,6,8,9,10,11],[0,1,2,7,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800]
def s15_QM : List Nat := [0x1,0x2,0x4,0x80,0x1000,0x2000,0x4000,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x6e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 0x346034603460346
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,6,8,9],[0,3,4,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x4,0x40,0x100,0x200]
def s16_QM : List Nat := [0x1,0x8,0x10,0x20,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x4e0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 0x30c430c430c430c4
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(1,[(3,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,6,7,12,13],[0,1,3,4,5,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x4,0x40,0x80,0x1000,0x2000]
def s17_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x100,0x200,0x400,0x800,0x4000,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,10,11,16,12,13,14,15,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s17_d_2 : List (List Nat) := [[w9,w3,w36],[w9,w37,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w2,w3,w1,w36],[w38,w2,w3,w1],[w2,w3,w39,w31],[w40,w2,w3,w31],[w2,w3,w41,w31],[w42,w2,w3,w31],[w43,w44,w2,w1],[w2,w37,w1,w31],[w2,w45,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 2 [0x32]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 9 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w2,w14,w3,w1,w31],[w2,w3,w1,w10,w31],[w27,w2,w3,w1,w31],[w11,w2,w3,w1,w31],[w2,w46,w3,w1,w31],[w2,w3,w1,w31,w47],[w43,w2,w3,w1,w31],[w44,w2,w3,w1,w31],[w2,w3,w48,w1,w31],[w2,w3,w1,w31,w49],[w50,w2,w3,w1,w31],[w51,w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 9) (nx := s17_x_3) (decHints s17_P 42 [0x2b011032101b0b01,0x401410871065013b,0xa9016b01015b4b01,0x7b]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 12 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 12) (nx := s17_x_4) (decHints s17_P 23 [0x320e012e010012e0,0xab9b8ba948765]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 0x3064306430643064
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,5,6,12,13],[0,1,3,4,7,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x4,0x20,0x40,0x1000,0x2000]
def s18_QM : List Nat := [0x1,0x2,0x8,0x10,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x4e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 0x3060306030603060
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,6,12,13],[0,1,2,3,4,7,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x20,0x40,0x1000,0x2000]
def s19_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 4095 4 12 4096 68736258049 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x8e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 0xfc88fc88fc88fc88
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,7,10,11,12,13,14,15],[0,1,2,4,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x8,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 0xf302f302f302f302
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,8,9,12,13,14,15],[0,2,3,4,5,6,7,10,11])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x2,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def s21_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x800]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0x454045404540454
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,4,6,10],[0,1,3,5,7,8,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x4,0x10,0x40,0x400]
def s22_QM : List Nat := [0x1,0x2,0x8,0x20,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 0x18aa18aa18aa18aa
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff00,5,[0,1,2],false) := mkSlice (w := 8) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(2,[(3,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(1,[(3,0,1)]),(0,[(3,1,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,5,7,11,12],[0,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x8,0x20,0x80,0x800,0x1000]
def s23_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[1,2,0,11,3,5,13,12,14,4,6,7,8,24,10,15],[19,16,17,18,25,9,20,21,22,23,26,27,28]]
def s23_d_1 : List (List Nat) := [[w2,w52]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 1 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[w44,w2,w53],[w54,w2,w48],[w27,w2,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 1) (nx := s23_x_1) (decHints s23_P 1 [0x3]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 3 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w4,w2,w3,w56],[w44,w2,w18,w31],[w2,w3,w53,w31],[w57,w2,w3,w31],[w2,w58,w1,w31],[w54,w2,w1,w31],[w2,w6,w48,w31],[w8,w2,w59,w1],[w2,w55,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 3) (nx := s23_x_2) (decHints s23_P 7 [0x6577334]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 9 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w4,w2,w16,w1,w31],[w2,w3,w29,w1,w31],[w60,w2,w3,w1,w31],[w61,w2,w3,w1,w31],[w4,w2,w3,w17,w31],[w4,w2,w3,w18,w31],[w2,w3,w18,w1,w31],[w2,w3,w18,w31],[w4,w11,w2,w1,w31],[w8,w2,w6,w1,w31],[w2,w3,w6,w1,w31],[w2,w6,w1,w31],[w21,w8,w2,w1,w31],[w15,w8,w2,w3,w31],[w11,w8,w2,w3,w31],[w2,w3,w62,w1,w31],[w2,w30,w3,w1,w31],[w7,w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 9) (nx := s23_x_3) (decHints s23_P 32 [0x1008675035451e42,0x5115258b447b6b4b,0xab25b10]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 18 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w2,w3,w16,w1,w31],[w4,w2,w3,w1,w31],[w8,w2,w3,w1,w31],[w15,w2,w3,w1,w31],[w11,w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 18) (nx := s23_x_4) (decHints s23_P 108 [0x96007911431e1311,0xb0e04b813110e922,0x5b0e131a22a8b7b6,0xeb8dbcbbb1000ea1,0x2b0e00b220b02b11,0xb16fb10e00e0b9b0,0xb050e02b1b221b02,0x3b01001c60c800e1,0xb11e0109b5b13b22,0x3b3]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 5 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 5) (nx := s23_x_5) (decHints s23_P 16 [0x4b0011e280061731,0x9e2]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 0x18a818a818a818a8
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,5,[0,1,2],false) := mkSlice (w := 8) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false) := mkSlice (w := 1) s24_B s9_B s9_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(2,[(0,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(2,[(3,0,1)]),(0,[(3,1,2)]),(2,[(0,1,2)]),(0,[(0,1,2)]),(1,[(3,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x8,0x20,0x80,0x800,0x1000]
def s24_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 15 15 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,0,2,3,4,16,15,12,17,18,19,7,20,26,29,8],[6,22,23,25,27,28,32,11,21,24,30,9,31,5,13,14],[10,33,34,35]]
def s24_d_1 : List (List Nat) := [[w6,w63],[w64,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_1 : LevelN true s24_T 1 s24_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := toC16 s24_d_1
theorem s24_n_1 : 2 = s24_d_1.length := rfl
def s24_d_2 : List (List Nat) := [[w5,w6,w48],[w6,w48,w65],[w66,w6,w48],[w8,w3,w63],[w8,w67,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 2) (nx := s24_x_1) (decHints s24_P 4 [0x5656]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 5 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w2,w3,w29,w48],[w61,w2,w3,w48],[w50,w2,w3,w18],[w4,w11,w2,w48],[w8,w2,w6,w48],[w2,w3,w6,w48],[w2,w6,w48,w31],[w2,w6,w48],[w21,w8,w2,w48],[w0,w8,w3,w48],[w5,w8,w3,w48],[w8,w3,w48,w65],[w66,w8,w3,w48],[w7,w2,w3,w48],[w11,w2,w48,w68],[w2,w69,w48,w1],[w70,w2,w48,w1],[w66,w71,w3,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 5) (nx := s24_x_2) (decHints s24_P 15 [0x8a5690485640644]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 18 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w2,w3,w29,w1,w31],[w2,w3,w16,w48,w1],[w61,w2,w3,w1,w31],[w2,w3,w18,w1,w31],[w4,w11,w2,w1,w31],[w4,w2,w3,w48,w1],[w8,w2,w6,w1,w31],[w2,w3,w6,w1,w31],[w2,w6,w1,w31],[w21,w8,w2,w1,w31],[w11,w8,w2,w3,w31],[w8,w2,w3,w48],[w2,w3,w62,w1,w31],[w7,w2,w3,w1,w31],[w11,w2,w3,w48],[w72,w2,w3,w48,w1],[w2,w3,w48,w1,w65],[w66,w2,w3,w48,w1],[w71,w2,w3,w48,w1],[w2,w3,w48,w1,w68],[w73,w2,w3,w48,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 18) (nx := s24_x_3) (decHints s24_P 72 [0xba29059085406464,0xb0e46bdb40b41b00,0x117b56b1ba000b27,0xab5ab09b2b8beb,0xc72b0c7fb73b9711,0x3bbb4b9bbb01011,0x4c3c1]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 21 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w2,w3,w16,w1,w31],[w4,w2,w3,w1,w31],[w8,w2,w3,w1,w31],[w15,w2,w3,w1,w31],[w11,w2,w3,w1,w31],[w2,w3,w48,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 21) (nx := s24_x_4) (decHints s24_P 126 [0x12c30062431e2322,0x15b900823222c531,0x5b1b5b2a0e2325b1,0x322eb87b6bdb200,0xb030e00b0b4b114b,0x3239b21e02b4b08,0xb3382e0335c0c113,0x8ba2cb11cb0200a,0xb71b57003bcb1e02,0x7c71e02b06cbb1cf,0xe13b2e08c7]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 6 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 6) (nx := s24_x_5) (decHints s24_P 19 [0x1a0021e190082562,0x1e11b2e]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 0x10aa10aa10aa10aa
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,12],[0,2,4,6,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x2,0x8,0x20,0x80,0x1000]
def s25_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w2,w3,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0xae0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 0x7078705070787050
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (0xcccc0000cccc0000,4,[0,2,3],false) := mkSlice (w := 18) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkSlice (w := 17) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xff000000ff0000,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[(0,0,1)]),(5,[(1,1,2)]),(4,[(3,1,2)]),(1,[(2,0,1)]),(6,[(1,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,6,12,13,14,19,20,21,22,28,29,30],[0,1,2,3,5,7,8,9,10,11,15,16,17,18,23,24,25,26,27,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x10,0x40,0x1000,0x2000,0x4000,0x80000,0x100000,0x200000,0x400000,0x10000000,0x20000000,0x40000000]
def s26_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x8000,0x10000,0x20000,0x40000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x80000000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 13 13 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,3,1,2,5,4,6,7,13,9,14,15,16,20,8,11],[10,12,23,17,18,19,21,22,24]]
def s26_d_3 : List (List Nat) := [[w74,w0,w1,w75],[w76,w0,w1,w31],[w77,w76,w3,w1],[w77,w78,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 4 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w78,w2,w3,w1,w79],[w0,w2,w1,w79,w75],[w80,w2,w3,w1,w75],[w74,w2,w3,w1,w75],[w81,w2,w3,w1,w79],[w82,w2,w3,w1,w79],[w83,w2,w3,w1,w31],[w76,w2,w3,w1,w31],[w78,w0,w2,w1,w31],[w77,w78,w2,w3,w1],[w84,w2,w3,w1,w85],[w86,w2,w3,w1,w85]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 4) (nx := s26_x_3) (decHints s26_P 9 [0x1b0b1ba0ba898]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 12 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w27,w2,w14,w1,w31,w75],[w2,w14,w3,w1,w79,w75],[w2,w3,w1,w79,w75],[w78,w2,w14,w3,w1,w31],[w78,w2,w3,w1,w31],[w2,w3,w87,w1,w85,w75],[w2,w3,w1,w85,w75],[w84,w2,w3,w87,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 12) (nx := s26_x_4) (decHints s26_P 38 [0x9b998b1b0b5a8900,0xb4bb5b5b2bab5b81,0x7970e6b96b7b0cb5,0x7b0db77b7]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 8 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w2,w14,w3,w1,w31,w75],[w27,w2,w3,w1,w31,w75],[w2,w3,w87,w1,w31,w75],[w84,w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 8) (nx := s26_x_5) (decHints s26_P 121 [0x843b3b533b23b23b,0xe14400550b5a00e3,0x55345338338b41b0,0x1405500e384b224b,0x50e3844b4b534b41,0x4343410e62626465,0x12b0077ab79b00e1,0x1143346226712b1e,0xb4110e64612b0770,0x71e12]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 4 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 4) (nx := s26_x_6) (decHints s26_P 26 [0x3a383e2021e07e2,0x1b110b1e031341e,0x3e]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 0xf7078000f7078
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s27_B s10_B s10_L (by decide +kernel)
def s27_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,4,5,6,12,13,14,16,17,18,19],[0,1,2,7,8,9,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x8,0x10,0x20,0x40,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000]
def s27_QM : List Nat := [0x1,0x2,0x4,0x80,0x100,0x200,0x400,0x800,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := [[w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x8e0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 0xf0078500f007850
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s28_B s11_B s11_L (by decide +kernel)
def s28_Z : List SliceD := [(0xffff0000ffff,6,[0,1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,6,11,12,13,14,24,25,26,27],[0,1,2,3,5,7,8,9,10,15,16,17,18,19,20,21,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x10,0x40,0x800,0x1000,0x2000,0x4000,0x1000000,0x2000000,0x4000000,0x8000000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x80,0x100,0x200,0x400,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x1efe0]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 0x30707000307070
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,20,28),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,12,13,14,20,21],[0,1,2,3,7,8,9,10,11,15,16,17,18,19,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x10,0x20,0x40,0x1000,0x2000,0x4000,0x100000,0x200000]
def s29_QM : List Nat := [0x1,0x2,0x4,0x8,0x80,0x100,0x200,0x400,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 0xffcf888affcf888a
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) s30_B s22_B s22_L (by decide +kernel)
def s30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,7,11,15,16,17,18,19,22,23,24,25,26,27,28,29,30,31],[0,2,4,5,6,8,9,10,12,13,14,20,21])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x2,0x8,0x80,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x100000,0x200000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 3 3 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[1,0,2,3,4]]
def s30_d_4 : List (List Nat) := [[w88,w3,w1,w31,w75],[w50,w2,w3,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 2 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 2) (nx := s30_x_4) (decHints s30_P 7 [0x410e0132]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 0x3c0ccc403c0ccc4
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0x5555555555555555,7,[1,2,3,4],false) := mkSlice (w := 0) s31_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false) := mkSlice (w := 1) s31_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s31_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (0xaaaa0000aaaa0000,5,[1,2,3],false) := mkSlice (w := 17) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (0x5555000055550000,5,[1,2,3],false) := mkSlice (w := 16) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s31_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (0x505050505050505,4,[1,3,4],false) := mkSlice (w := 0) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (0x8888888888888888,3,[2,3,4],false) := mkSlice (w := 3) s31_B s9_B s9_L (by decide +kernel)
def s31_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xaaaa0000aaaa0000,5,[1,2,3],false),(0x5555000055550000,5,[1,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],true),(0x5500550055005500,4,[1,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0x505050505050505,4,[1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0x8888888888888888,3,[2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1),(2,0,1)]),(6,[(1,0,1)]),(7,[(1,0,1)]),(2,[(2,1,2)]),(2,[(0,1,2)]),(2,[(2,1,3)]),(3,[(1,0,1)]),(2,[(3,1,2)]),(4,[(1,0,1)]),(2,[(0,1,3)]),(2,[(3,1,3)]),(1,[(1,0,1),(0,2,3)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(2,[(0,1,2),(3,0,1)]),(8,[(3,0,1)]),(3,[(2,0,1)]),(2,[(3,1,2),(3,0,1)]),(4,[(2,0,1)]),(2,[(3,1,3),(2,1,3)]),(3,[(0,0,1),(1,0,1)]),(2,[(1,1,2)]),(2,[(1,1,3)]),(0,[(3,1,2),(2,0,1)]),(1,[(3,1,2),(2,0,1)]),(6,[(3,1,2)]),(1,[(2,0,1),(0,2,3)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(9,[(0,0,1)]),(9,[(0,1,2),(0,0,1)]),(6,[(3,0,1)]),(8,[(0,1,2)]),(0,[(3,0,2),(0,0,2)]),(0,[(3,0,2)]),(3,[(0,0,2)]),(4,[(0,0,2)]),(3,[(2,0,2),(3,0,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(1,[(3,1,2),(0,0,2)]),(0,[(3,1,2),(0,0,2)]),(2,[(0,2,3)]),(1,[(0,0,2),(0,2,3)]),(3,[(1,0,2)]),(6,[(0,1,2)]),(1,[(3,0,2)]),(4,[(3,0,2)]),(4,[(2,0,2),(3,0,2)]),(3,[(0,0,1)]),(4,[(3,0,1)]),(4,[(0,0,1)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(7,[(3,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(3,[(3,1,2),(2,1,2)]),(1,[(3,1,2)]),(0,[(3,1,2)]),(3,[(3,1,2)]),(9,[(2,1,2)]),(2,[(2,2,3)]),(4,[(3,1,2)]),(2,[(3,2,3)]),(1,[(3,1,2),(0,2,3)]),(2,[(1,2,3)]),(4,[(1,0,1),(0,0,1)]),(3,[(0,1,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(1,[(0,2,3)]),(2,[(0,2,3),(1,0,3)]),(9,[(0,1,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,6,7,10,11,14,15,22,23,24,25],[0,1,3,4,5,8,9,12,13,16,17,18,19,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x4,0x40,0x80,0x400,0x800,0x4000,0x8000,0x400000,0x800000,0x1000000,0x2000000]
def s31_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 87 87 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[6,3,5,2,0,14,1,7,15,4,48,17,8,38,9,10],[55,28,29,73,52,22,19,49,20,31,51,87,89,23,60,76],[16,21,90,68,101,81,88,109,44,34,91,131,92,93,95,58],[57,130,67,62,98,108,139,140,143,97,111,115,119,122,127,128],[129,145,146,308,66,18,75,94,96,110,118,124,126,135,142,159],[160,161,162,163,164,165,166,169,171,174,176,186,193,198,290,293],[64,77,40,47,99,102,104,107,112,113,114,116,117,120,123,132],[134,136,151,152,153,157,170,175,177,178,188,189,190,195,196,199],[222,225,227,317,336,63,82,83,430,43,100,103,121,125,133,137],[138,141,144,147,150,154,155,156,158,167,168,172,180,182,183,184],[185,191,192,197,205,219,220,280,288,289,294,299,300,301,302,312],[314,315,319,322,65,365,366,367,368,370,382,389,411,419,420,421],[36,37,53,54,41,59,105,106,148,149,181,187,194,200,201,202],[203,204,206,207,208,209,215,217,221,223,224,226,239,241,243,244],[254,255,259,260,266,269,284,285,286,287,292,305,306,307,311,318],[320,321,325,328,333,337,340,342,357,359,362,363,364,383,385,393],[394,398,399,410,412,413,415,416,35,46,478]]
def s31_d_1 : List (List Nat) := [[w3,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_1 : LevelN true s31_T 1 s31_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 0) rfl rfl (by decide +kernel)
def s31_x_1 := toC16 s31_d_1
theorem s31_n_1 : 1 = s31_d_1.length := rfl
def s31_d_2 : List (List Nat) := [[w90,w3,w91],[w92,w3,w93],[w94,w95,w93],[w96,w3,w93],[w97,w93,w98],[w99,w97,w93],[w50,w3,w100],[w101,w93,w98],[w99,w101,w93]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelN true s31_T 2 s31_d_2 := levelStep_fast (nl := 1) (nx := s31_x_1) (decHints s31_P 3 [0xe4f0ce4f]) s31_cfg s31_l_1 s31_n_1 rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
theorem s31_n_2 : 9 = s31_d_2.length := rfl
def s31_d_3_0 : List (List Nat) := [[w102,w3,w36,w93],[w103,w3,w1,w93],[w3,w1,w104,w93],[w105,w102,w3,w93],[w106,w3,w1,w107],[w27,w3,w108,w107],[w27,w3,w1,w109],[w110,w3,w1,w111],[w112,w3,w1,w111],[w90,w3,w111,w75],[w3,w1,w91,w113],[w114,w3,w1,w75],[w90,w3,w111,w113],[w114,w3,w1,w113],[w115,w102,w3,w111],[w3,w1,w116,w117],[w3,w1,w116,w113],[w102,w3,w116,w75],[w118,w51,w3,w93],[w27,w3,w119,w93],[w3,w108,w120,w75],[w3,w1,w120,w113],[w3,w39,w93,w121],[w122,w3,w39,w93],[w97,w46,w3,w93],[w3,w39,w93,w123],[w102,w3,w39,w93],[w97,w3,w1,w93],[w2,w124,w39,w93],[w92,w3,w31,w75],[w3,w39,w93,w125],[w95,w126,w31,w75],[w94,w95,w31,w75],[w95,w39,w93,w75],[w3,w39,w93,w127],[w128,w94,w3,w93],[w96,w3,w31,w75],[w3,w39,w93,w113],[w3,w129,w31,w113],[w96,w3,w31,w113],[w130,w3,w39,w93],[w97,w3,w39,w93],[w97,w3,w93,w75],[w97,w3,w93],[w39,w93,w98,w131],[w99,w39,w93,w131],[w46,w3,w132,w31],[w46,w3,w133,w93],[w40,w122,w3,w93],[w3,w134,w31,w113],[w135,w3,w31,w75],[w136,w3,w134,w75],[w122,w1,w93,w98],[w102,w46,w93,w98],[w99,w122,w1,w93],[w99,w102,w46,w93],[w3,w1,w137,w113],[w3,w138,w31,w113],[w95,w138,w31,w75],[w3,w138,w31,w139],[w3,w138,w93,w131],[w136,w3,w138,w75],[w3,w138,w140,w75],[w3,w100,w1,w31],[w77,w50,w3,w141],[w142,w3,w1,w93],[w102,w45,w3,w93],[w3,w119,w93,w143],[w3,w144,w1,w113],[w3,w144,w1,w121],[w135,w3,w93,w31],[w136,w3,w134,w93],[w3,w134,w93,w113],[w136,w145,w3,w93],[w146,w1,w93,w98],[w145,w3,w93,w113],[w145,w3,w31,w113],[w99,w102,w147,w31],[w99,w136,w147,w1],[w99,w146,w1,w93]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3_0 : LevelN true s31_T 3 s31_d_3_0 := levelStep_fast (nl := 9) (nx := s31_x_2) (decHints s31_P 41 [0xbc01e800e0c551e8,0xf50e7c1c881c1cbc,0xc886b1dfc1dfc8e4,0x7c2d7c1d1de4ffcf,0x3d2be4fc0f]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_d_3_1 : List (List Nat) := [[w3,w148,w93,w143],[w2,w149,w150,w49]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3_1 : LevelN true s31_T 3 s31_d_3_1 := levelStep_fast (nl := 9) (nx := s31_x_2) (decHints s31_P 0 []) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_d_3 : List (List Nat) := (s31_d_3_0 ++ s31_d_3_1)
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := (LevelN_append s31_l_3_0 s31_l_3_1)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 82 = s31_d_3.length := by decide +kernel
def s31_d_4_0 : List (List Nat) := [[w2,w3,w39,w93,w75],[w2,w3,w151,w93,w49],[w2,w3,w138,w31,w75],[w99,w2,w10,w49,w75],[w3,w1,w36,w152,w75],[w3,w1,w36,w153,w75],[w154,w3,w1,w31,w75],[w3,w1,w36,w31,w113],[w102,w3,w36,w31,w75],[w103,w3,w1,w31,w75],[w3,w1,w36,w93,w131],[w136,w3,w1,w36,w75],[w3,w1,w155,w31,w75],[w3,w1,w36,w140,w75],[w2,w3,w134,w31,w75],[w156,w3,w1,w31,w113],[w157,w3,w1,w31,w75],[w50,w158,w2,w3,w75],[w105,w3,w1,w159,w75],[w105,w3,w1,w160,w75],[w2,w3,w1,w161,w75],[w105,w2,w3,w1,w107],[w2,w3,w1,w116,w75],[w3,w1,w162,w31,w75],[w163,w3,w1,w31,w75],[w105,w3,w1,w31,w113],[w3,w1,w104,w31,w75],[w105,w102,w3,w31,w75],[w105,w3,w1,w93,w131],[w136,w105,w3,w1,w75],[w164,w3,w1,w31,w75],[w105,w3,w1,w140,w75],[w165,w2,w3,w1,w75],[w106,w3,w1,w166,w75],[w27,w3,w108,w166,w75],[w27,w3,w1,w166,w113],[w77,w27,w3,w1,w107],[w27,w51,w2,w3,w107],[w3,w1,w111,w160,w75],[w106,w3,w1,w111,w75],[w27,w3,w108,w111,w75],[w27,w3,w1,w111,w113],[w3,w1,w111,w153,w75],[w3,w1,w111,w31,w113],[w167,w3,w1,w111,w75],[w3,w1,w111,w162,w75],[w3,w1,w111,w75,w113],[w3,w1,w111,w113],[w77,w3,w1,w91,w75],[w77,w168,w3,w1,w75],[w102,w3,w111,w31,w75],[w169,w3,w1,w31,w75],[w115,w3,w1,w111,w131],[w136,w3,w1,w111,w75],[w3,w1,w170,w31,w75],[w2,w3,w171,w111,w75],[w172,w3,w1,w116,w75],[w173,w3,w1,w116,w75],[w2,w124,w1,w116,w75],[w2,w3,w174,w175,w75],[w176,w3,w1,w116,w75],[w177,w3,w1,w116,w75],[w3,w1,w116,w178,w75],[w77,w3,w1,w116,w75],[w0,w3,w1,w116,w75],[w5,w3,w1,w116,w75],[w3,w1,w116,w28,w75],[w9,w3,w1,w116,w75],[w3,w1,w116,w179,w75],[w180,w3,w1,w116,w75],[w3,w1,w116,w75,w131],[w88,w3,w1,w116,w75],[w51,w2,w3,w120,w75],[w27,w51,w3,w93,w131],[w99,w27,w51,w2,w75],[w2,w3,w181,w31,w75],[w99,w27,w84,w2,w31],[w77,w3,w1,w120,w75],[w77,w182,w3,w1,w75],[w183,w3,w39,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4_0 : LevelN true s31_T 4 s31_d_4_0 := levelStep_fast (nl := 82) (nx := s31_x_3) (decHints s31_P 71 [0xe5bc0c8bc680c858,0xc861c686b55056b1,0xdfc6b56b557c1c87,0x6c0f01dfc02d6b51,0xd92f6b9dedd0f3d0,0xb9c6b69c9dedf4fe,0x9db2f05f05f0a2f6,0xad1c2fc8fb8f]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_1 : List (List Nat) := [[w3,w184,w39,w31,w75],[w185,w3,w39,w31,w75],[w3,w186,w39,w31,w75],[w187,w46,w39,w31,w75],[w188,w2,w3,w39,w75],[w189,w3,w39,w31,w75],[w190,w3,w39,w31,w75],[w3,w191,w39,w93,w75],[w167,w3,w39,w31,w75],[w3,w39,w31,w75,w121],[w192,w3,w39,w93,w75],[w46,w3,w39,w193,w75],[w46,w3,w39,w153,w75],[w46,w95,w39,w31,w75],[w194,w3,w39,w31,w75],[w195,w3,w39,w31,w75],[w46,w3,w39,w31,w113],[w122,w3,w39,w31,w75],[w97,w46,w3,w31,w75],[w46,w3,w39,w93,w131],[w136,w46,w3,w39,w75],[w196,w3,w39,w31,w75],[w46,w3,w39,w140,w75],[w99,w2,w39,w31,w75],[w197,w2,w3,w31,w75],[w2,w3,w39,w93,w198],[w2,w3,w39,w199,w75],[w2,w3,w200,w31,w75],[w2,w3,w39,w201,w75],[w202,w2,w3,w39,w93],[w203,w2,w3,w39,w75],[w204,w2,w46,w3,w75],[w2,w46,w3,w39,w205],[w3,w32,w39,w31,w75],[w3,w19,w39,w31,w75],[w22,w3,w39,w31,w75],[w206,w3,w39,w31,w75],[w3,w28,w39,w93,w75],[w187,w3,w39,w31,w75],[w3,w39,w31,w75,w123],[w9,w3,w126,w31,w75],[w94,w9,w3,w31,w75],[w9,w3,w39,w93,w75],[w95,w1,w39,w31,w75],[w207,w3,w39,w31,w75],[w208,w3,w1,w31,w75],[w3,w108,w39,w31,w75],[w3,w1,w39,w31,w113],[w102,w3,w39,w31,w75],[w97,w3,w1,w31,w75],[w3,w1,w39,w93,w131],[w136,w3,w1,w39,w75],[w3,w209,w39,w31,w75],[w3,w1,w210,w31,w75],[w3,w1,w39,w140,w75],[w2,w37,w39,w31,w75],[w2,w3,w39,w93,w211],[w2,w3,w39,w212,w75],[w2,w213,w39,w31,w75],[w2,w124,w39,w31,w75],[w84,w2,w3,w39,w93],[w3,w39,w214,w31,w75],[w3,w39,w31,w75,w125],[w0,w3,w39,w93,w75],[w3,w39,w215,w31,w75],[w3,w39,w31,w75,w216],[w5,w3,w39,w93,w75],[w217,w3,w39,w31,w75],[w218,w3,w39,w31,w75],[w3,w39,w219,w93,w75],[w95,w3,w39,w31,w75],[w95,w39,w31,w75],[w3,w39,w31,w75,w127],[w128,w3,w126,w31,w75],[w128,w94,w3,w31,w75],[w128,w3,w39,w93,w75],[w208,w3,w39,w31,w75],[w3,w39,w93,w178,w75],[w220,w3,w39,w31,w75],[w3,w39,w221,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4_1 : LevelN true s31_T 4 s31_d_4_1 := levelStep_fast (nl := 82) (nx := s31_x_3) (decHints s31_P 67 [0x81b1b3bcc5cc8855,0x3bfde0f8fd3be0f5,0x84d2f65d2f885885,0xf8f2fe2f8f2f0e2f,0x3f513f03f900f800,0x523f10ff0f858551,0xf20f10f8f0f515f8,0xe520f15f23]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_2 : List (List Nat) := [[w3,w39,w31,w75,w113],[w3,w39,w31,w113],[w77,w3,w39,w93,w75],[w130,w3,w39,w31,w75],[w97,w3,w39,w31,w75],[w97,w3,w31,w75],[w3,w39,w93,w75,w131],[w3,w39,w93,w131],[w136,w3,w39,w75],[w222,w3,w39,w31,w75],[w3,w39,w210,w31,w75],[w3,w39,w140,w75],[w88,w3,w39,w93,w75],[w2,w223,w3,w39,w93],[w224,w2,w3,w31,w75],[w225,w2,w3,w39,w93],[w2,w3,w39,w93,w226],[w2,w3,w39,w227,w75],[w2,w3,w39,w228,w75],[w94,w2,w3,w39,w93],[w2,w39,w31,w98,w75],[w3,w39,w93,w229,w75],[w230,w3,w39,w93,w75],[w2,w39,w93,w98,w75],[w99,w2,w39,w93,w75],[w2,w3,w231,w31,w75],[w40,w46,w3,w193,w75],[w40,w46,w3,w153,w75],[w40,w194,w3,w31,w75],[w40,w195,w3,w31,w75],[w40,w46,w3,w31,w113],[w46,w3,w133,w31,w75],[w40,w122,w3,w31,w75],[w40,w46,w3,w93,w131],[w136,w40,w46,w3,w75],[w40,w196,w3,w31,w75],[w40,w46,w3,w140,w75],[w40,w232,w2,w3,w75],[w40,w2,w3,w199,w75],[w2,w46,w3,w233,w75],[w40,w203,w2,w3,w75],[w40,w2,w46,w3,w205],[w40,w2,w3,w234,w75],[w99,w202,w2,w1,w31],[w3,w191,w134,w31,w75],[w192,w3,w134,w31,w75],[w99,w2,w134,w31,w75],[w3,w235,w134,w31,w75],[w236,w3,w134,w31,w75],[w3,w28,w134,w31,w75],[w9,w3,w134,w31,w75],[w0,w3,w134,w31,w75],[w5,w3,w134,w31,w75],[w3,w134,w237,w31,w75],[w238,w3,w134,w31,w75],[w3,w134,w31,w178,w75],[w77,w3,w134,w31,w75],[w3,w134,w31,w75,w131],[w88,w3,w134,w31,w75],[w239,w232,w2,w3,w75],[w240,w2,w3,w1,w75],[w84,w2,w241,w3,w49],[w242,w203,w2,w3,w75],[w204,w203,w2,w3,w75],[w2,w3,w243,w49,w75],[w2,w46,w213,w49,w75],[w9,w3,w243,w31,w75],[w2,w124,w46,w1,w93],[w46,w1,w93,w98,w131],[w99,w46,w1,w93,w131],[w42,w2,w3,w244,w75],[w245,w2,w3,w1,w75],[w2,w3,w244,w1,w205],[w246,w2,w1,w31,w205],[w247,w3,w248,w31,w75],[w3,w248,w19,w31,w75],[w207,w3,w248,w31,w75],[w249,w3,w1,w31,w75],[w3,w108,w248,w31,w75],[w3,w1,w250,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4_2 : LevelN true s31_T 4 s31_d_4_2 := levelStep_fast (nl := 82) (nx := s31_x_3) (decHints s31_P 70 [0x1f11f25f501f33f,0xa20df40f530f01f5,0xf0d550f886d50f88,0xe56d840f0e830f43,0xb43f0d8820f53e81,0x3b853f83b6b35f56,0xdc6b5521f53f821f,0x33b3355f45f63fdc,0xf65f43fcdbd0d00f,0x31]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_3 : List (List Nat) := [[w3,w1,w248,w31,w113],[w102,w3,w248,w31,w75],[w251,w3,w1,w31,w75],[w136,w3,w1,w248,w75],[w3,w209,w248,w31,w75],[w3,w1,w252,w31,w75],[w2,w3,w174,w93,w49],[w253,w2,w3,w175,w75],[w3,w254,w1,w116,w75],[w255,w3,w1,w116,w75],[w3,w254,w134,w31,w75],[w255,w3,w134,w31,w75],[w239,w2,w3,w256,w75],[w257,w2,w3,w1,w75],[w232,w2,w3,w1,w258],[w2,w223,w3,w138,w31],[w77,w3,w1,w137,w75],[w259,w3,w138,w31,w75],[w260,w3,w138,w31,w75],[w3,w261,w138,w31,w75],[w262,w3,w138,w31,w75],[w3,w28,w138,w31,w75],[w9,w3,w138,w31,w75],[w0,w3,w138,w31,w75],[w5,w3,w138,w31,w75],[w3,w138,w263,w31,w75],[w264,w3,w138,w31,w75],[w3,w138,w31,w178,w75],[w77,w3,w138,w31,w75],[w3,w138,w31,w75,w131],[w88,w3,w138,w31,w75],[w225,w2,w3,w138,w31],[w2,w3,w138,w93,w75],[w265,w2,w3,w138,w75],[w266,w2,w267,w31,w75],[w225,w84,w2,w267,w31],[w225,w2,w267,w1,w93],[w2,w267,w213,w31,w75],[w84,w2,w267,w3,w93],[w2,w3,w144,w49,w75],[w2,w3,w268,w31,w75],[w99,w84,w2,w3,w49],[w269,w3,w1,w31,w75],[w2,w270,w1,w31,w75],[w271,w37,w1,w31,w75],[w272,w3,w141,w1,w31],[w2,w3,w141,w31,w49],[w167,w37,w1,w31,w75],[w3,w37,w1,w31,w113],[w77,w3,w141,w1,w31],[w3,w273,w1,w31,w75],[w88,w3,w141,w1,w31],[w274,w3,w141,w1,w31],[w9,w3,w141,w1,w31],[w50,w2,w3,w141,w31],[w275,w45,w1,w31,w75],[w271,w45,w1,w31,w75],[w45,w189,w1,w31,w75],[w45,w167,w1,w31,w75],[w45,w3,w1,w31,w113],[w142,w3,w1,w31,w75],[w102,w45,w3,w31,w75],[w45,w3,w1,w93,w131],[w136,w45,w3,w1,w75],[w276,w3,w1,w31,w75],[w45,w3,w1,w140,w75],[w51,w3,w93,w143,w131],[w51,w2,w14,w149,w75],[w277,w3,w1,w116,w75],[w278,w3,w1,w116,w75],[w2,w213,w1,w116,w75],[w9,w84,w3,w116,w75],[w2,w279,w1,w31,w75],[w278,w3,w144,w1,w75],[w9,w84,w3,w144,w75],[w77,w3,w144,w1,w75],[w50,w2,w3,w144,w75],[w280,w3,w144,w1,w75],[w9,w3,w144,w1,w75],[w88,w3,w144,w1,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4_3 : LevelN true s31_T 4 s31_d_4_3 := levelStep_fast (nl := 82) (nx := s31_x_3) (decHints s31_P 34 [0x75f70f60f75fdd6b,0x785fe8fd8f85f33f,0x40dfdc195f1b07d9,0x83f93f83f73f73fa,0xbb2fb2fdc0a5f93f,0xc5fb5f4]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_4 : List (List Nat) := [[w2,w3,w144,w281,w75],[w40,w2,w3,w144,w75],[w2,w3,w282,w1,w75],[w2,w283,w244,w1,w75],[w3,w134,w93,w31,w131],[w284,w3,w1,w93,w31],[w102,w241,w3,w93,w31],[w136,w241,w3,w1,w93],[w3,w134,w31,w229,w75],[w230,w3,w134,w31,w75],[w77,w3,w134,w93,w75],[w2,w134,w31,w98,w75],[w285,w2,w1,w31,w75],[w130,w1,w93,w31,w98],[w145,w3,w93,w31,w131],[w102,w3,w93,w31,w98],[w136,w3,w1,w93,w98],[w230,w145,w3,w31,w75],[w77,w145,w3,w93,w75],[w9,w145,w3,w31,w75],[w286,w145,w3,w31,w75],[w77,w145,w3,w31,w75],[w88,w145,w3,w31,w75],[w99,w147,w1,w31,w131],[w99,w130,w1,w93,w31],[w99,w102,w3,w93,w31],[w99,w136,w3,w1,w93],[w3,w287,w1,w93,w31],[w102,w147,w3,w93,w31],[w136,w147,w3,w1,w93],[w102,w3,w93,w31,w143],[w136,w3,w1,w93,w143],[w3,w1,w288,w93,w31],[w289,w102,w3,w93,w31],[w136,w289,w3,w1,w93],[w2,w149,w150,w1,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4_4 : LevelN true s31_T 4 s31_d_4_4 := levelStep_fast (nl := 82) (nx := s31_x_3) (decHints s31_P 52 [0xf550df1a3fd5fa3f,0x1f650dfd5f9b9ba3,0x1cd650df2b51f2b4,0x1f51f650df1061f7,0xf91f71a1f91f81f7,0xa91fa1a1fb1f1031,0xbac14d01e5f17a1f,0xf5f2bd20df2]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4 : List (List Nat) := ((((s31_d_4_0 ++ s31_d_4_1) ++ s31_d_4_2) ++ s31_d_4_3) ++ s31_d_4_4)
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s31_l_4_0 s31_l_4_1) s31_l_4_2) s31_l_4_3) s31_l_4_4)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 356 = s31_d_4.length := by decide +kernel
def s31_d_5_0 : List (List Nat) := [[w27,w2,w3,w36,w31,w75],[w27,w2,w3,w151,w31,w75],[w2,w3,w39,w10,w31,w75],[w2,w46,w3,w10,w49,w75],[w2,w267,w3,w10,w31,w75],[w2,w3,w36,w10,w49,w75],[w2,w3,w39,w31,w75],[w2,w3,w151,w31,w49,w75],[w290,w2,w3,w31,w49,w75],[w2,w3,w10,w93,w49,w75],[w13,w3,w1,w36,w31,w75],[w26,w3,w1,w36,w31,w75],[w0,w3,w1,w36,w31,w75],[w5,w3,w1,w36,w31,w75],[w3,w1,w36,w291,w31,w75],[w292,w3,w1,w36,w31,w75],[w3,w1,w36,w31,w178,w75],[w77,w3,w1,w36,w31,w75],[w3,w1,w36,w31,w75,w131],[w88,w3,w1,w36,w31,w75],[w2,w3,w36,w39,w31,w75],[w2,w3,w1,w293,w31,w75],[w294,w2,w3,w1,w31,w75],[w2,w3,w1,w36,w93,w75],[w265,w2,w3,w1,w36,w75],[w2,w3,w1,w295,w31,w75],[w77,w156,w3,w1,w31,w75],[w88,w156,w3,w1,w31,w75],[w158,w2,w3,w1,w31,w75],[w2,w3,w1,w151,w93,w31],[w2,w3,w1,w296,w31,w75],[w99,w2,w1,w10,w31,w75],[w2,w3,w10,w31,w143,w75],[w297,w2,w3,w1,w31,w75],[w2,w3,w1,w298,w31,w75],[w27,w2,w3,w39,w31,w75],[w172,w105,w3,w1,w31,w75],[w173,w105,w3,w1,w31,w75],[w105,w2,w3,w1,w166,w75],[w105,w2,w3,w1,w111,w75],[w105,w299,w3,w1,w31,w75],[w105,w300,w3,w1,w31,w75],[w105,w2,w45,w1,w31,w75],[w105,w2,w3,w39,w31,w75],[w301,w2,w3,w1,w31,w75],[w2,w3,w1,w302,w31,w75],[w105,w0,w3,w1,w31,w75],[w105,w5,w3,w1,w31,w75],[w105,w3,w1,w31,w178,w75],[w77,w105,w3,w1,w31,w75],[w105,w3,w1,w31,w75,w131],[w88,w105,w3,w1,w31,w75],[w105,w2,w3,w1,w93,w75],[w265,w105,w2,w3,w1,w75],[w77,w27,w3,w1,w166,w75],[w27,w51,w2,w3,w166,w75],[w27,w42,w2,w3,w31,w75],[w27,w2,w3,w1,w31,w107],[w27,w2,w3,w303,w31,w75],[w304,w2,w3,w1,w111,w75],[w172,w3,w1,w111,w31,w75],[w173,w3,w1,w111,w31,w75],[w77,w27,w3,w1,w111,w75],[w27,w51,w2,w3,w111,w75],[w0,w3,w1,w111,w31,w75],[w5,w3,w1,w111,w31,w75],[w3,w1,w111,w305,w31,w75],[w306,w3,w1,w111,w31,w75],[w3,w1,w111,w31,w178,w75],[w77,w3,w1,w111,w31,w75],[w77,w3,w1,w111,w75],[w3,w1,w111,w31,w75,w131],[w88,w3,w1,w111,w31,w75],[w2,w46,w3,w1,w111,w75],[w43,w2,w3,w1,w111,w75],[w2,w3,w1,w91,w31,w75],[w168,w2,w3,w1,w31,w75],[w2,w3,w1,w111,w75,w307],[w115,w2,w3,w1,w111,w75],[w27,w2,w3,w174,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_0 : LevelN true s31_T 5 s31_d_5_0 := levelStep_fast (nl := 356) (nx := s31_x_4) (decHints s31_P 242 [0x80e58855c85c8553,0xbbc0c7c81cbc50c5,0x4b43b8fc61b54b43,0x4b2d5564881d61b5,0xf9dedd0f63d85c0f,0x469c346585f4f492,0x5a2f2d465910ced9,0xbc26c1b2f346405f,0x48564649c7c1c462,0x61b5b8fb10df43b5,0x8446badc2f508c8f,0x46cc9c4645846b56,0x5d2ffde0f5864546,0x3f00ff2fe2f686b,0xf00f10c95f0f413f,0x20f3b15f23f05910,0xad707001f033f6b5,0xdfc2f6b401f33f0,0xf11f6b25f06b7e1,0xb450f606b47040f3,0xd6b6de0f6bfd6b66,0x53f35f6b43f0e6b0,0x5f645f63f21f6b6b,0x6b46b6b465fcdbd5,0xf6b63fcc46321f46,0x4bdcc31f6b10]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_1 : List (List Nat) := [[w27,w2,w3,w1,w175,w75],[w27,w2,w3,w1,w116,w75],[w308,w2,w3,w1,w309,w31],[w308,w2,w124,w1,w31,w75],[w308,w2,w3,w174,w31,w75],[w308,w2,w3,w1,w175,w75],[w308,w2,w3,w1,w116,w75],[w2,w3,w1,w116,w31,w75],[w2,w3,w1,w116,w75],[w308,w2,w3,w1,w93,w31],[w27,w84,w2,w3,w309,w31],[w2,w223,w3,w1,w309,w31],[w310,w2,w3,w1,w31,w75],[w27,w51,w2,w46,w3,w75],[w27,w2,w3,w1,w31,w205],[w43,w27,w51,w2,w3,w75],[w27,w84,w2,w223,w3,w31],[w27,w51,w2,w37,w31,w75],[w27,w51,w2,w45,w31,w75],[w27,w289,w2,w3,w31,w75],[w27,w2,w3,w311,w31,w75],[w27,w51,w2,w3,w93,w75],[w265,w27,w51,w2,w3,w75],[w27,w84,w2,w213,w31,w75],[w27,w84,w2,w124,w31,w75],[w27,w2,w3,w244,w31,w75],[w27,w84,w2,w3,w93,w31],[w2,w3,w1,w31,w120,w75],[w312,w2,w3,w1,w31,w75],[w27,w2,w1,w31,w98,w75],[w99,w27,w2,w1,w31,w75],[w182,w2,w3,w1,w31,w75],[w313,w2,w3,w1,w31,w75],[w27,w2,w3,w314,w31,w75],[w3,w191,w1,w39,w31,w75],[w192,w3,w1,w39,w31,w75],[w46,w3,w28,w39,w31,w75],[w9,w46,w3,w39,w31,w75],[w2,w46,w3,w39,w49,w75],[w51,w2,w46,w3,w39,w75],[w46,w3,w191,w39,w31,w75],[w3,w191,w39,w31,w75],[w192,w46,w3,w39,w31,w75],[w192,w3,w39,w31,w75],[w0,w46,w3,w39,w31,w75],[w5,w46,w3,w39,w31,w75],[w46,w3,w39,w219,w31,w75],[w128,w46,w3,w39,w31,w75],[w46,w3,w39,w31,w178,w75],[w77,w46,w3,w39,w31,w75],[w46,w3,w39,w31,w75,w131],[w88,w46,w3,w39,w31,w75],[w44,w2,w46,w3,w39,w75],[w44,w2,w3,w39,w31,w75],[w2,w241,w3,w39,w31,w75],[w2,w3,w39,w31,w75,w198],[w315,w2,w3,w39,w31,w75],[w202,w2,w3,w39,w31,w75],[w2,w46,w3,w39,w47,w75],[w156,w2,w46,w3,w39,w75],[w2,w46,w3,w39,w93,w75],[w265,w2,w46,w3,w39,w75],[w0,w3,w1,w39,w31,w75],[w5,w3,w1,w39,w31,w75],[w3,w28,w39,w31,w75],[w9,w3,w39,w31,w75],[w3,w1,w39,w219,w31,w75],[w128,w3,w1,w39,w31,w75],[w3,w1,w39,w31,w178,w75],[w77,w3,w1,w39,w31,w75],[w3,w1,w39,w31,w75,w131],[w88,w3,w1,w39,w31,w75],[w51,w2,w3,w39,w31,w75],[w2,w3,w39,w31,w75,w211],[w84,w2,w3,w39,w31,w75],[w2,w3,w1,w126,w31,w75],[w94,w2,w3,w1,w31,w75],[w2,w3,w1,w39,w93,w75],[w265,w2,w3,w1,w39,w75],[w0,w3,w39,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_1 : LevelN true s31_T 5 s31_d_5_1 := levelStep_fast (nl := 356) (nx := s31_x_4) (decHints s31_P 284 [0xdf44020df75fdd70,0x120df020df60f120,0x8f85fcc70f0770f4,0x73f95fe8f46060fd,0xfc5fb5fa5f93f83f,0x1c464ebeb01d5fa3,0x51f41f2391270323,0x81feb2b92b71f61f,0xf336401241f6491f,0xf8264a1f16481f61,0xf3f5f8465e5f46b1,0x3b50bd1f33b3f5c1,0x1fda0df80e58506f,0xf1f0e58c3f51b88e,0x3f1be3f506f5d3f5,0x1ff5f3b1b3b0df5c,0x6f26ff8f1b1b16fc,0xf02f56f46f81b1b3,0x585851b04f5f3f09,0x8512f76f5866f14f,0x86f34f55824f19f5,0x2fd3fe1f0b44f22f,0x529f5834f76f12f0,0xb10df61b839f43b,0x9f59f80e5484849f,0x9f55658696f0e586,0x4b1f5a9f99f89f57,0x63d0df56e5f2d0df,0xdf44b55d0df4d0df,0xc9f8d0df6b9f86d0,0xd9f4b6f5a6fad0df,0xf9fe9f9c58454f58,0x9f74f910af64f585,0x9f69f99f0469c468,0x8595874fe9fc9f9a,0xdf55e0df0e54e0df,0x56e0]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_2 : List (List Nat) := [[w5,w3,w39,w31,w75],[w3,w39,w219,w31,w75],[w128,w3,w39,w31,w75],[w3,w39,w31,w178,w75],[w77,w3,w39,w31,w75],[w3,w39,w31,w75,w131],[w88,w3,w39,w31,w75],[w2,w267,w3,w39,w31,w75],[w2,w46,w3,w39,w31,w75],[w2,w223,w3,w39,w31,w75],[w2,w3,w39,w31,w75,w316],[w225,w2,w3,w39,w31,w75],[w317,w2,w3,w39,w31,w75],[w156,w2,w3,w39,w31,w75],[w2,w3,w126,w39,w31,w75],[w2,w3,w39,w31,w75,w226],[w318,w2,w3,w39,w31,w75],[w94,w2,w3,w39,w31,w75],[w2,w3,w39,w93,w31,w75],[w2,w3,w39,w93,w75],[w115,w2,w3,w39,w31,w75],[w265,w2,w3,w39,w75],[w2,w45,w46,w1,w31,w75],[w105,w3,w191,w1,w31,w75],[w105,w192,w3,w1,w31,w75],[w40,w46,w3,w191,w31,w75],[w192,w40,w46,w3,w31,w75],[w40,w0,w46,w3,w31,w75],[w40,w5,w46,w3,w31,w75],[w40,w46,w3,w31,w178,w75],[w77,w40,w46,w3,w31,w75],[w40,w46,w3,w31,w75,w131],[w88,w40,w46,w3,w31,w75],[w40,w44,w2,w46,w3,w75],[w40,w2,w241,w3,w31,w75],[w40,w2,w3,w31,w75,w198],[w315,w40,w2,w3,w31,w75],[w40,w202,w2,w3,w31,w75],[w40,w2,w46,w3,w47,w75],[w40,w2,w46,w3,w93,w75],[w265,w40,w2,w46,w3,w75],[w2,w46,w3,w1,w248,w75],[w2,w46,w3,w319,w1,w75],[w99,w2,w46,w1,w31,w75],[w2,w46,w3,w134,w31,w75],[w232,w2,w46,w3,w1,w75],[w202,w2,w241,w3,w1,w31],[w99,w2,w241,w1,w31,w75],[w2,w241,w3,w134,w31,w75],[w2,w3,w1,w134,w31,w75],[w2,w3,w134,w31,w75],[w239,w2,w241,w3,w31,w75],[w232,w2,w241,w3,w1,w75],[w2,w241,w3,w1,w49,w75],[w51,w2,w241,w3,w1,w75],[w84,w2,w241,w3,w1,w31],[w202,w2,w46,w3,w1,w93],[w2,w3,w1,w320,w31,w75],[w202,w2,w223,w3,w1,w31],[w202,w2,w3,w1,w49,w75],[w51,w202,w2,w3,w1,w75],[w202,w2,w3,w1,w93,w31],[w203,w2,w46,w3,w1,w75],[w203,w2,w3,w1,w75],[w42,w2,w46,w3,w1,w75],[w42,w2,w46,w3,w75],[w2,w46,w3,w1,w205,w75],[w2,w46,w3,w1,w205],[w2,w46,w223,w3,w1,w93],[w188,w2,w46,w3,w1,w75],[w84,w2,w46,w3,w49,w75],[w2,w46,w3,w1,w321,w75],[w2,w46,w37,w1,w31,w75],[w51,w2,w46,w37,w1,w75],[w51,w2,w45,w46,w1,w75],[w289,w2,w46,w3,w1,w75],[w2,w46,w3,w1,w311,w75],[w2,w3,w243,w1,w31,w75],[w2,w322,w3,w1,w31,w75],[w2,w46,w213,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_2 : LevelN true s31_T 5 s31_d_5_2 := levelStep_fast (nl := 356) (nx := s31_x_4) (decHints s31_P 352 [0x88e0df0e57e0df55,0xe0df89e0dfb10df8,0x8ce0dfbe0df82e5a,0x585ee0dfde0df0e5,0xdf2af0f0df51af5,0x4af553af5506f52f,0x6f0dfc3f55f0df55,0xf558f0df7f0df1e5,0xdf0e8af0df59f0d,0xafdf0df8cf0df8bf,0x1df0e56af8550e85,0x5201df0e5101df00,0xf5835885857af80e,0x5512f501df0b858a,0x4f5858601df24f58,0xf701df580f0df585,0xf58901df5585801d,0xdf4af589af2af564,0xdf5514fb01df89f0,0xdfce0df9e0df6e0,0xdf0df8aafc01df2f,0x1dfe01df87af5af,0xaf701df601df8aff,0x580c011df1c58559,0x3b81b45858850c0e,0x1b3b56b53b1b86b5,0x5211df3b1b8111df,0x5511df411df311df,0xf711df3b611df86b,0xdf1ba11df911dfc6,0xaf1b3b19f6b35b11,0xb1b3b66fcaf1b3bb,0xcd6feafdcdaf1b3,0xc5e6fcafc6fd20df,0xfaf321df32f14f4d,0xdf42f432f4baf435,0x2f721dff6f32f230,0xdf46921df821df34,0xf37f27f17f07fa21,0x3b9c0bf031dff21d,0xf31bf230df41bf1b,0xcb780fcb0e380f2b,0x2f32fcb41344634f,0x531df70eaf86f072,0xf7007070722631df,0x7072007220722fda,0x9d6f44f200707220,0x47f3bfd1f0218af7,0x3931df46254f780f,0x47f064f31463bf32]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_3 : List (List Nat) := [[w2,w124,w46,w1,w31,w75],[w84,w2,w46,w3,w1,w93],[w2,w46,w1,w31,w98,w75],[w2,w46,w1,w93,w98,w75],[w99,w2,w46,w1,w93,w75],[w2,w46,w3,w1,w143,w75],[w2,w46,w3,w234,w1,w75],[w2,w46,w3,w1,w314,w75],[w42,w2,w223,w3,w31,w75],[w2,w223,w3,w1,w31,w205],[w323,w2,w3,w1,w31,w75],[w2,w3,w1,w324,w31,w75],[w42,w2,w3,w31,w75,w211],[w42,w84,w2,w3,w31,w75],[w323,w42,w2,w3,w31,w75],[w42,w2,w3,w31,w75,w325],[w326,w42,w2,w3,w31,w75],[w42,w2,w3,w324,w31,w75],[w225,w42,w2,w3,w31,w75],[w2,w3,w244,w1,w47,w75],[w2,w3,w327,w1,w31,w75],[w84,w2,w3,w1,w31,w205],[w2,w3,w1,w31,w328,w75],[w2,w3,w87,w1,w31,w205],[w2,w14,w3,w1,w31,w205],[w2,w3,w329,w1,w31,w205],[w2,w3,w1,w31,w205,w328],[w330,w2,w3,w1,w31,w205],[w323,w2,w3,w1,w31,w205],[w2,w3,w1,w331,w31,w75],[w332,w2,w3,w1,w31,w75],[w2,w3,w1,w303,w93,w75],[w2,w223,w3,w1,w31,w333],[w51,w2,w3,w1,w333,w75],[w2,w3,w1,w31,w334,w75],[w84,w2,w3,w1,w31,w333],[w43,w2,w3,w1,w248,w75],[w43,w2,w3,w319,w1,w75],[w43,w232,w2,w3,w1,w75],[w43,w2,w223,w3,w1,w93],[w43,w289,w2,w3,w1,w75],[w43,w2,w3,w1,w311,w75],[w335,w2,w3,w1,w31,w75],[w43,w84,w2,w3,w1,w93],[w43,w2,w3,w1,w143,w75],[w336,w3,w1,w248,w31,w75],[w337,w3,w1,w248,w31,w75],[w0,w3,w1,w248,w31,w75],[w5,w3,w1,w248,w31,w75],[w3,w1,w248,w338,w31,w75],[w339,w3,w1,w248,w31,w75],[w3,w1,w248,w31,w178,w75],[w77,w3,w1,w248,w31,w75],[w3,w1,w248,w31,w75,w131],[w88,w3,w1,w248,w31,w75],[w51,w2,w3,w248,w31,w75],[w84,w2,w3,w248,w31,w75],[w2,w3,w1,w340,w31,w75],[w341,w2,w3,w1,w31,w75],[w2,w3,w1,w342,w31,w75],[w2,w3,w1,w343,w31,w75],[w84,w2,w3,w319,w1,w31],[w2,w3,w319,w1,w93,w31],[w44,w2,w45,w1,w31,w75],[w344,w2,w3,w1,w31,w75],[w44,w2,w124,w1,w31,w75],[w44,w2,w3,w244,w1,w75],[w99,w44,w2,w1,w31,w75],[w84,w2,w223,w3,w174,w31],[w2,w3,w174,w31,w49,w75],[w2,w3,w1,w345,w31,w75],[w346,w2,w3,w1,w31,w75],[w2,w3,w1,w174,w93,w31],[w2,w223,w3,w1,w175,w75],[w2,w223,w3,w1,w116,w75],[w2,w223,w3,w134,w31,w75],[w2,w241,w3,w1,w256,w75],[w2,w223,w3,w1,w93,w256],[w347,w232,w2,w3,w1,w75],[w232,w2,w223,w3,w1,w93]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_3 : LevelN true s31_T 5 s31_d_5_3 := levelStep_fast (nl := 356) (nx := s31_x_4) (decHints s31_P 204 [0x4fcb957f757f0af0,0xdfe01df67fb01df7,0x707e6f0f01dfc31,0x7910722464d2b046,0xc702b84f00784f00,0x84f4bf70074d700e,0x377f007132b6477f,0x70725bf4d072462b,0x75d007075bf24d0,0x37477946462b77f0,0x24bf27922b2b3746,0xb466bf2b72b92164,0x6bf26087f474b464,0x341df64be10df6b4,0xf4641df7bf441df6,0xf941df68bf6b741d,0x44c41dfb41dfa41d,0xc324646cc2464691,0xc9d30dfcc4643c13,0x9bf6c1469c469bf9,0xff41dfe41df70f07,0xf351df251dfabf94,0x9b9bbf9bb]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_4 : List (List Nat) := [[w2,w3,w1,w348,w31,w75],[w232,w2,w3,w48,w1,w75],[w50,w232,w2,w3,w1,w75],[w84,w232,w2,w3,w1,w31],[w2,w223,w3,w1,w349,w31],[w2,w350,w223,w3,w1,w31],[w2,w351,w3,w1,w31,w75],[w352,w2,w3,w1,w31,w75],[w84,w2,w223,w3,w31,w49],[w2,w223,w3,w1,w93,w49],[w2,w223,w3,w1,w31,w321],[w2,w3,w353,w1,w31,w75],[w2,w354,w3,w1,w31,w75],[w289,w2,w223,w3,w1,w31],[w51,w2,w223,w3,w1,w93],[w84,w2,w223,w213,w1,w31],[w84,w2,w124,w223,w1,w31],[w2,w223,w3,w244,w1,w31],[w2,w223,w1,w93,w31,w98],[w99,w2,w223,w1,w93,w31],[w2,w223,w3,w1,w31,w143],[w51,w2,w3,w349,w31,w75],[w2,w3,w1,w137,w31,w75],[w355,w2,w3,w1,w31,w75],[w317,w2,w3,w138,w31,w75],[w2,w350,w3,w138,w31,w75],[w2,w3,w1,w138,w31,w75],[w2,w3,w138,w31,w75],[w356,w2,w350,w3,w31,w75],[w2,w350,w3,w1,w49,w75],[w51,w2,w350,w3,w1,w75],[w2,w357,w3,w1,w31,w75],[w358,w2,w3,w1,w31,w75],[w359,w2,w3,w1,w31,w75],[w2,w267,w1,w31,w75,w316],[w225,w2,w267,w1,w31,w75],[w84,w2,w267,w3,w31,w75],[w2,w267,w3,w1,w93,w75],[w2,w3,w360,w1,w31,w75],[w225,w361,w2,w1,w31,w75],[w2,w3,w213,w31,w49,w75],[w84,w2,w3,w244,w49,w75],[w84,w2,w3,w93,w49],[w99,w2,w3,w1,w49,w75],[w289,w2,w3,w93,w49,w75],[w362,w2,w3,w1,w31,w75],[w105,w363,w3,w1,w31,w75],[w105,w272,w3,w1,w31,w75],[w105,w2,w37,w1,w31,w75],[w272,w3,w37,w1,w31,w75],[w51,w2,w3,w141,w1,w31],[w77,w3,w37,w1,w31,w75],[w88,w3,w37,w1,w31,w75],[w2,w3,w141,w1,w31,w75],[w2,w3,w141,w1,w31],[w156,w272,w3,w1,w31,w75],[w156,w2,w45,w1,w31,w75],[w363,w45,w3,w1,w31,w75],[w272,w45,w3,w1,w31,w75],[w364,w45,w3,w1,w31,w75],[w365,w45,w3,w1,w31,w75],[w0,w45,w3,w1,w31,w75],[w5,w45,w3,w1,w31,w75],[w45,w3,w1,w31,w178,w75],[w77,w45,w3,w1,w31,w75],[w45,w3,w1,w31,w75,w131],[w88,w45,w3,w1,w31,w75],[w366,w2,w3,w1,w31,w75],[w2,w45,w3,w1,w93,w75],[w265,w2,w45,w3,w1,w75],[w51,w2,w3,w31,w143,w75],[w289,w2,w3,w1,w311,w31],[w2,w367,w3,w1,w31,w75],[w289,w2,w3,w31,w143,w75],[w289,w2,w3,w244,w1,w75],[w51,w2,w3,w1,w311,w93],[w368,w2,w3,w1,w31,w75],[w2,w3,w1,w311,w93,w31],[w99,w51,w2,w3,w1,w75],[w51,w2,w3,w93,w143,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_4 : LevelN true s31_T 5 s31_d_5_4 := levelStep_fast (nl := 356) (nx := s31_x_4) (decHints s31_P 241 [0xc3551df2bfcccc46,0xf9133469c46cbf3,0x22462346279bf978,0xf97f152fa4f4b79,0x1df1c46751df4629,0xfa51dfcbf951df85,0x6d51dfc51df3b51d,0x61dff51dfe51df4,0xf361df261df161df,0xf661dfcbfdbf461d,0x6331b3b1c861dfeb,0x70961df7046461c4,0xfbf7d91cf0cffbf0,0x46a7f0cf0c779a7f,0x33c7fb7f1cf47f72,0x2b7d7d2b11332b7d,0xa7fd7f80f92b92b9,0xd1d7f7c2b540df2b,0x8171df64640df7d4,0x371df54fe7f6b54b,0x1df4b9471df1b074,0xf3b4671df571df47,0x4dc1871df1b0771d,0x461a71df1b0971df,0xb71df4b22a71df4b,0xe2871df4bc71df4b,0x171dfd71df571df1,0xcf62cf64f7f64e7f,0x81df61b4664f7f42,0x81df281df3cf3b40,0x4681df08f481df63,0x8f946881df781df,0xc16474d4c4460e49,0x34cf61f344d4]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_5 : List (List Nat) := [[w51,w2,w149,w3,w1,w75],[w84,w2,w3,w1,w175,w75],[w84,w2,w3,w1,w116,w75],[w308,w2,w213,w1,w31,w75],[w84,w2,w3,w144,w1,w75],[w369,w84,w2,w3,w1,w75],[w2,w3,w144,w1,w31,w75],[w2,w3,w144,w1,w75],[w290,w2,w124,w1,w31,w75],[w370,w2,w3,w1,w31,w75],[w2,w124,w3,w1,w93,w31],[w289,w2,w3,w1,w371,w75],[w84,w2,w3,w1,w93,w371],[w84,w2,w283,w1,w31,w75],[w84,w2,w372,w1,w31,w75],[w86,w2,w3,w244,w1,w75],[w84,w2,w3,w244,w1,w93],[w373,w2,w3,w1,w31,w75],[w99,w84,w2,w3,w1,w31],[w84,w2,w3,w93,w31,w143],[w241,w3,w1,w93,w31,w131],[w2,w3,w134,w93,w31,w75],[w2,w241,w1,w31,w98,w75],[w3,w1,w93,w31,w98,w131],[w145,w2,w3,w93,w31,w75],[w145,w2,w3,w1,w31,w75],[w145,w2,w3,w31,w75],[w99,w3,w1,w93,w31,w131],[w99,w147,w2,w1,w31,w75],[w2,w3,w1,w374,w31,w75],[w147,w3,w1,w93,w31,w131],[w3,w1,w93,w31,w143,w131],[w2,w375,w3,w1,w31,w75],[w289,w3,w1,w93,w31,w131],[w2,w14,w376,w1,w31,w75],[w377,w2,w3,w1,w31,w75],[w2,w3,w1,w378,w31,w75],[w2,w14,w149,w1,w31,w75],[w11,w2,w149,w1,w31,w75],[w2,w379,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_5 : LevelN true s31_T 5 s31_d_5_5 := levelStep_fast (nl := 356) (nx := s31_x_4) (decHints s31_P 161 [0x81dfb81df2b075cf,0xf7cf6cf60fd81dfc,0x191df091df4bd81d,0x7f3291df4b462b07,0xb491df4b22391dfb,0x1e2691df4b591df4,0xdf7cf891df791df,0x991df57f52f14605,0x72b8cf007192b2b,0xb4f9ac991df8cf2b,0x4fd7f81f90fcc641,0xcf9b550df18f2b9c,0xfccfbcfe91dfacf9,0xf42f2a1df18f1a1d,0xdf38f67f28f2a1d,0xa1df016a1df48f55,0xf9a1df8a1df4b107,0xba1dfaa1df4b6448,0x1df4bca1df4b224b,0x31dfd4f10011e2da,0x1b1df0b1dffa1dfc,0xdfa64d4fd30df28f,0x4b1df3b1dfd4f2b1,0x16b1df105b1df4cf,0xdf7d7b1dfac9c460,0x6452649b1df8b1,0x46dcab1df05cf]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5 : List (List Nat) := (((((s31_d_5_0 ++ s31_d_5_1) ++ s31_d_5_2) ++ s31_d_5_3) ++ s31_d_5_4) ++ s31_d_5_5)
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s31_l_5_0 s31_l_5_1) s31_l_5_2) s31_l_5_3) s31_l_5_4) s31_l_5_5)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 440 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := [[w27,w2,w3,w10,w31,w75],[w2,w46,w3,w1,w10,w31,w75],[w43,w2,w3,w1,w10,w31,w75],[w2,w223,w3,w1,w10,w31,w75],[w2,w3,w10,w31,w49,w75],[w2,w3,w1,w36,w10,w31,w75],[w2,w3,w1,w36,w31,w75],[w38,w2,w3,w1,w10,w31,w75],[w156,w2,w3,w1,w31,w75],[w2,w3,w1,w151,w10,w31,w75],[w2,w3,w1,w151,w31,w75],[w290,w2,w3,w1,w31,w75],[w2,w3,w1,w10,w93,w31,w75],[w265,w2,w3,w1,w10,w31,w75],[w105,w27,w2,w3,w1,w31,w75],[w105,w2,w3,w1,w31,w75],[w27,w2,w3,w1,w31,w166,w75],[w304,w27,w2,w3,w1,w31,w75],[w27,w2,w3,w1,w111,w31,w75],[w2,w3,w1,w111,w31,w75],[w308,w27,w2,w3,w1,w31,w75],[w308,w2,w3,w1,w31,w75],[w27,w2,w3,w1,w309,w31,w75],[w2,w3,w1,w309,w31,w75],[w27,w2,w46,w3,w1,w31,w75],[w27,w2,w3,w1,w31,w47,w75],[w43,w27,w2,w3,w1,w31,w75],[w27,w44,w2,w3,w1,w31,w75],[w27,w2,w223,w3,w1,w31,w75],[w27,w317,w2,w3,w1,w31,w75],[w27,w51,w2,w3,w31,w75],[w27,w84,w2,w3,w31,w75],[w27,w2,w3,w1,w93,w31,w75],[w265,w27,w2,w3,w1,w31,w75],[w2,w46,w3,w1,w39,w31,w75],[w2,w46,w3,w39,w31,w75],[w2,w3,w1,w39,w31,w75],[w2,w3,w39,w31,w75],[w105,w2,w46,w3,w1,w31,w75],[w40,w2,w46,w3,w31,w75],[w44,w2,w46,w3,w1,w31,w75],[w44,w2,w46,w3,w1,w75],[w2,w241,w46,w3,w1,w31,w75],[w2,w241,w3,w1,w31,w75],[w202,w2,w46,w3,w1,w31,w75],[w202,w2,w3,w1,w31,w75],[w2,w46,w3,w1,w47,w75],[w2,w46,w223,w3,w1,w31,w75],[w317,w2,w46,w3,w1,w31,w75],[w2,w46,w3,w1,w49,w75],[w51,w2,w46,w3,w1,w31,w75],[w51,w2,w46,w3,w1,w75],[w84,w2,w46,w3,w1,w31,w75],[w2,w46,w3,w1,w93,w31,w75],[w2,w46,w3,w1,w93,w75],[w265,w2,w46,w3,w1,w75],[w2,w223,w3,w1,w31,w47,w75],[w42,w2,w3,w1,w31,w75],[w42,w2,w3,w31,w75],[w84,w2,w3,w1,w31,w47,w75],[w2,w3,w1,w31,w205,w75],[w2,w3,w1,w31,w205],[w2,w3,w1,w303,w31,w75],[w2,w3,w1,w31,w333,w75],[w43,w44,w2,w3,w1,w75],[w43,w2,w223,w3,w1,w31,w75],[w43,w317,w2,w3,w1,w31,w75],[w43,w51,w2,w3,w1,w75],[w43,w84,w2,w3,w1,w31,w75],[w43,w2,w3,w1,w93,w75],[w44,w2,w3,w1,w248,w31,w75],[w2,w3,w1,w248,w31,w75],[w147,w2,w3,w1,w31,w75],[w44,w2,w3,w319,w1,w31,w75],[w2,w3,w319,w1,w31,w75],[w44,w2,w223,w3,w1,w31,w75],[w51,w44,w2,w3,w1,w31,w75],[w84,w44,w2,w3,w1,w31,w75],[w44,w2,w3,w1,w93,w31,w75],[w2,w223,w3,w1,w174,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelN true s31_T 6 s31_d_6_0 := levelStep_fast (nl := 440) (nx := s31_x_5) (decHints s31_P 1745 [0x1e25541e34bd00df,0x33d00df4bd00df4b,0xc31c701b3b2bc20c,0x5700b533b1b227c5,0x58521a0f191b3b22,0xe5fc57c33581e58,0xdc0f552d51c0e51d,0xc9ded1b3b5d0f333,0xbf4f92f2201d0c31,0x5f64a2f469c640b0,0x300c0bc8fb8fb2f0,0xb532dc2f0b32230,0xfcc11ad220b550b,0x225700b533b1bfde,0xb2db0e24420e624,0x2f4bdb4b22d2f112,0xc1b3b551e2f2f4be,0x6cbbbb6c221bcbb6,0xbb6cbb646c46bb64,0x3bb3223131bcabbb,0xf00adabbbabc0fab,0x420e624bb03f2200,0x2bb213f2022c0e24,0x1e2bb4b6c4b6c4b2,0x10df6c1b3b192c3d,0xf2add0f310ff0f28,0x1b3b103f0e0f223,0x3b00fd56c1915f22,0x25f01f33f20f5c1b,0xf4440f0e630f411f,0xddb11f2d0b6d5c50,0xb0b53f35f43f110,0xcdbd55f45f63f21f,0x3b1b65fdb025f570,0xb1b0b7b75fdd331f,0x85f70f057060f0b3,0x8f1b3b70f11f0d8f,0xdbdb83f73f95f23e,0x5f6b64a5f4693f64,0x341fd5fa3fc5f6bb,0xdb23db361f51f232,0xf81f1171f0b11fdb,0xb1fa0f1b3b1a1f91,0x4c1f7b7bebf5fe5f,0xfa0fb3f44eb0e67b,0xa0df0e006f0dbbd1,0x7beb2cc1fc3fe1fd,0xbf1f7b7beb7babab,0x31b3b7bc1f17beb7,0x7b642c2c7bebd3f2,0x137b7beb7b64eb46,0x2c2c232c37be3f13,0xabc1f3b0df0071f,0xf1b3b51f03030b7,0xdd33b1bdb7016f32,0xf3b1b0b3307bf8f,0xb70ec26f61f07036,0xe3f1313ab19231b3,0x19dcf36f3b1f1b3b,0xf58f20e0dd231b3b,0xf68f95f0031f3368,0xf02f3356f2246f58,0x8f58f68f68f58f09,0x4ff3f26f16f58f6,0xb3397b99eb20e17b,0x4feb7bd3f117b2b2,0xeb3376f02f66f221,0xf7b36f7b7beb7b7b,0x1f24f19f0d197b12,0xdfeb1b3b1f1f0bd7,0xf3f02f386f34f720,0xf1b3b44f022f012f,0x39f04feb0cd19329,0xb6d0b0769f59f49f,0xf89f852079f96f30,0xd0df82d0dfa9f599,0x6d0df5d0df4d0df3,0xad0dfc9f8d0dfb9f,0xd9fb6fa6f30b0b55,0x6f5564ff9fe9f54f,0xf4e0df74f0af96fa,0xdf0b856e0df5e0d,0xdf6488e0df0b57e,0xbe0df64ae0df469e,0xbee0dfde0dfce0df,0x6d0b30300b20f1c0,0xb0f0df0b1af550b,0xf112f0df2330b2af,0x6f0df55f0df4af3a,0x58f0df857f0df858,0xdf5af0df5589f0df,0xf0df5cf0df855bf0,0xf556af0b51c5af8d,0x1df101df001dfb6,0x1df8af55c2f7af2,0x801df701df601df5,0xf5b01df59af901df,0x51f6afaaf307c01d,0x1e0b6df01dfe01df,0x1df3b1b1e0b2d6af,0xf3b1b111df1b3b01,0xdf411df311df211d,0xcdc711df611df511,0xa11df911dfdbc6f5,0xfdcdccafbafb11df,0xf4b07007eafdafc6,0x2400e202dbb6f0ec,0x22ecf4be6f22d6f2,0xfa6f20ecf4becf4b,0x321df32f1cba07c6,0x2fa911dfd9ffaf0b,0xcbaacb64cb46a644,0x721df3fbf6faacba,0x21df0d921df821df,0xf17fa42f9b07f33a,0x9fcba0210737fa27,0x6a4f21dfa42fbaff,0x31df3011044cb0e,0xaacba42fa11233af,0xbf1bfa0bfaacbacb,0x722072207a80f2,0x1df2531dfcaf64f2,0x1df247f23bf1e263,0xf011a07912257f93,0x7ffaf00bf1ab001d,0x72c7af9122fb076,0xb96f30e070e0770,0x7c1bf17f0c31df33,0x4bf84f0b00b220b,0xf07aaf77f3230b07,0xf78f0e031af88f78,0x6bf225bf3230b388,0x88f78f341df87f00,0x88f78f0b0b78f88f,0xb2bf27f30b79f300,0x3af441df0d0716f0,0x87f741df641df7bf,0x84f137f32afcb910,0x901df7cba07918bf,0xf941df80f1211a5b,0xbaacb9cb9a90e032,0xf007a830dfa7cbac,0xe1adafbd9af4af74,0xa41df2f21df11a20,0xfc41dfa67f2b41df,0xdf229bf2e08bfa87,0x7077090979a00e41,0x1df5f0df4e0df0e0,0xb9b190711eafcdc0,0x676440194ff41dfa,0x1abf300322322346,0x73e0770070251df1,0xfec2e03bf2dd2ec0,0xdd071e0bbfec351d,0xfcbf551df1e0ec22,0x702200851df751d,0x1df200247f1e075e,0xf0071e02951df2f4,0x2bb51df22abfa51d,0x7701c51dfbbf319,0xe07700640467640e,0xd294f21210931df1,0x51dfabf3d51df325,0x2e0101c51df5d5de,0x78e070070220022,0x57f02f8f2f51df0e,0xdf1e025d294f2002,0x1df261df161df061,0x676464040772e036,0x30b35c60f5c0700,0xdbf11461df30231e,0x67640e07700661df,0xbf1fb1a007706404,0x3961df3861df0fbe,0x22e02101fbffbdbf,0x220cf2e20e0631df,0x9230df20707221cf,0xfa7f007ebf1a1101,0xe0ec0fb220719ab7,0x207861df030300b0,0xc070770d7fc7f002,0x19dbf0171df026f5,0xb2b0c7f07fbf12b3,0x661dfa090990e7f2,0x7007077010105d00,0xf371dffbb7f22007,0xdf471df00e7ffbc7,0x671df07d6f322571,0x871df64dbdb771df,0xdfa71df64971df46,0x322d71dfc71dfb71,0xf7fdb220cfd6f232,0x81df0b33db2cfdb,0x3224420e6243cf11,0x4b229b2a232281df,0xc9b1e29b4b3c4b3c,0xb649b3c0722e6f13,0xb3c9b3c9b643c469,0x3221cfe6f21219b9,0x229b11a33cf381df,0x5d919b08f481df9b,0x81df20730b320712,0xf781df20b3f7f076,0x14cf0881df20723c,0x2913c481df132cf9,0xcf273c0708f1aa11,0x1df3d1fab916cbb5,0x21b8]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := [[w2,w3,w1,w174,w31,w75],[w308,w2,w223,w3,w1,w31,w75],[w2,w241,w223,w3,w1,w31,w75],[w2,w223,w3,w1,w31,w256,w75],[w347,w2,w223,w3,w1,w31,w75],[w232,w2,w223,w3,w1,w31,w75],[w232,w2,w3,w1,w31,w75],[w317,w2,w223,w3,w1,w31],[w2,w223,w3,w1,w31,w49,w75],[w51,w2,w223,w3,w1,w31,w75],[w84,w2,w223,w3,w1,w31],[w2,w223,w3,w1,w93,w31],[w317,w2,w3,w1,w349,w31,w75],[w2,w3,w1,w349,w31,w75],[w317,w2,w3,w1,w31,w380,w75],[w317,w2,w350,w3,w1,w31,w75],[w2,w350,w3,w1,w31,w75],[w317,w2,w3,w1,w31,w49,w75],[w51,w317,w2,w3,w1,w31,w75],[w2,w267,w3,w1,w31,w75],[w361,w2,w3,w1,w31,w75],[w84,w2,w3,w31,w49,w75],[w2,w3,w1,w93,w49,w75],[w2,w3,w1,w31,w321,w75],[w105,w51,w2,w3,w1,w31,w75],[w51,w2,w3,w37,w1,w31,w75],[w2,w3,w37,w1,w31,w75],[w156,w51,w2,w3,w1,w31,w75],[w51,w2,w45,w3,w1,w31,w75],[w2,w45,w3,w1,w31,w75],[w289,w51,w2,w3,w1,w31,w75],[w289,w2,w3,w1,w31,w75],[w51,w2,w3,w1,w311,w31,w75],[w2,w3,w1,w311,w31,w75],[w51,w2,w3,w1,w93,w31,w75],[w51,w2,w3,w1,w93,w75],[w265,w51,w2,w3,w1,w75],[w308,w84,w2,w3,w1,w31,w75],[w84,w2,w3,w213,w1,w31,w75],[w2,w3,w213,w1,w31,w75],[w290,w84,w2,w3,w1,w31,w75],[w84,w2,w124,w3,w1,w31,w75],[w2,w124,w3,w1,w31,w75],[w289,w84,w2,w3,w1,w31,w75],[w84,w2,w3,w1,w31,w371,w75],[w86,w84,w2,w3,w1,w31,w75],[w84,w2,w3,w244,w1,w31,w75],[w2,w3,w244,w1,w31,w75],[w84,w2,w3,w1,w93,w31],[w2,w241,w3,w1,w93,w31,w75],[w2,w3,w1,w93,w31,w98,w75],[w2,w3,w1,w31,w98,w75],[w99,w2,w3,w1,w93,w31,w75],[w99,w2,w3,w1,w31,w75],[w147,w2,w3,w1,w93,w31,w75],[w2,w3,w1,w93,w31,w143,w75],[w2,w3,w1,w31,w143,w75],[w289,w2,w3,w1,w93,w31,w75],[w2,w3,w376,w1,w31,w75],[w2,w149,w3,w1,w31,w75],[w2,w3,w1,w314,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelN true s31_T 6 s31_d_6_1 := levelStep_fast (nl := 440) (nx := s31_x_5) (decHints s31_P 1493 [0x6c46bb646cbbbb6c,0x1b1fabbbbb6cbb64,0xbabc81dfd1fab313,0x3bb6cf00d81dfbbb,0x91df8d391bb7cf23,0xd1feb7be3f191df0,0xb291dffb0cba91ab,0x910707f391df0bfa,0x94f491df9b0391df,0x591df007ebfaa911,0x91df07f3c9b12091,0x443c0e69b4691df5,0x7f36cf791df31221,0xb3c9b9b3c9b112a0,0x1dfa7ffaf9b9b3c9,0x9b9b8cf9b991df89,0x19cf2218f1141191,0x1df9107119191199,0x91df00acf017f3c8,0xd9111a1dfccfbcfe,0x138f28f6cf2a1df0,0x23ab39148f027f07,0xf117a1df226a1df3,0x1991e19918a1df38,0xf37f3abb81df3119,0x90e1abbcf36fab8c,0xcf11990e19191191,0x491df20e094ff1f7,0x1df9a1df2691df00,0x8fba1dfb7f67f2aa,0x322eb7b1148fccf3,0xb642c2c7beb9118f,0x27b7beb7b64eb467,0xdf2c227b18f13132,0x4f00da1df7b2cca1,0xba91a2207ab332cd,0x2cfa1df919cf220c,0xacbaacb64cb46a64,0xdf0b1df30110aacb,0x3b1dfd4f2b1df1b1,0xdfa9cf22a11a2233,0x3d307aa5b1df4b1,0x2916b1df2024b1df,0x1df07912d4f7b1df,0x40467645b1df03ca,0xf30e070e00e70e06,0xf233030b0b2d0b5a,0xe0bfc8b1df11ac,0xf0b00ab1df9b1df0,0x20e6240cb1dfbb1d,0x20e32232db32244,0xe0772022db1df112,0xeb1df200e2db2070,0xf2b2b3dfb1df2b7d,0xb3312b112b2b0c1d,0x7d92b92b92b2b7d2,0xcf2bbb1df2b84f2b,0x2b1c1df8c2b338cb,0x90907077012b10e,0xdf17f5bd0f007709,0xb38cccf0cb1df2c1,0x8c0e5b05b3c1df35,0x111e0540df1c1df,0x70640467640e0770,0x4c1df2acf04bf007,0xe5b35b38c1a1df2,0xfdb1af0721e03131,0xf7c1df6c1df5c1d,0x5c27c1df8c1df4b5,0xdf03035bf46f70dc,0xb62646424228b9c1,0xc1df4bac1df4bec4,0x2230e277f2ec2e2b,0xcc1df23022332300,0xbecdc21121dc1df,0xf2ec1df4b0bf7f07,0x21d1df0d1df5fc1d,0x6f030370fc1df50f,0xdf64642d1df46bf5,0x5c5d1df4d1df63d1,0xd1df7d1df6d1df5c,0x330030b50f9d1df8,0xc5cad1df1128f302,0xdfbd1df681dfaaf5,0x8bb0fdd1df071cd1,0xc0e68b4fcf8b2b4c,0xe1dffd1df220d444,0x8bfcfb0f1e1df5b0,0x8b8b4c8b5b5b8b4c,0x8b38fc7f87f02f5b,0x8bfcf14d4c8b2b2b,0xc8b8b4c2e1df0307,0xb4c8b644c468b644,0x1df228f09f62f8b8,0xd0303d7f341df23e,0xbfcf311362f8b4d4,0x13135b918b4e1df5,0xd1df74c8b074e1df,0xdfbd994c8b90e03d,0xdf118b3131300bd1,0x74c8b5b5b8b4c2e1,0xff3f5b78be40df8b,0x1df38b48f5e1df27,0xdf0e05b5b35b36e,0x95b0337e1df0e0f4,0x1100cd1dfcd9907,0xbb91204f62f07077,0xeb7b2c9e1df8e1df,0xfa4f4bebb3fae1df,0x14fa4f19a0f2ae1d,0xe1dfbe1df136a1df,0xf4b626464242213c,0xf2e2a4f4ba4f4bdc,0x30e2a4f22641dfdc,0xee1dfde1df231121,0xb1df312133220022,0x6c4bab7b91abdcff,0x3f252f8d6cfe1df2,0xf131352f19fe1dfb,0xd646452f47a1df66,0xf8da0fa0f8d52f68,0xf3113abb3f8d8d52,0xa0f31130f1df007b,0xd8d881df741dfa0f,0x62f8c9108d1f1df8,0x4c1e1df2f1df4c8b,0xb912bb0f02f1df07,0xdf915b133f1df312,0xf0075b8b5f1df4f1,0xe1df0b4fac2b6f1d,0xf1331b4f916f1df1,0x64acb4f7f1df0c1d,0xcb0fb0f64b4f46ac,0xf1df27bfacacb4fa,0x4cfa51df76fb0f28,0x32b0e1ac3ac8a1df,0x2bb0f31135b1e1df,0xf1f91e1acacb0f2b,0xf1df30303111f1df,0x91991e197f1df003,0x1df37f12f5b990e1,0xb3af1df3e7f8bf9f,0xe15b2b1c1df2b5b5,0xf1dfbf1dfcbcba90,0x6fdf1df80f9b25bc,0xef1df1997f97f4bf,0x9a1dfa41df2df1df,0xb221001fbff1df5b,0x264642497f4b97f4,0x2941df234f25d4b6,0x2df32323225d2e,0x22012121102df2,0x90ffb10012192121,0x302dff6f202df90f,0x64490faa1dfb41df,0xf402df3af6f466fb,0xfb90f01101021324,0xffbfb90ffb90ffb,0xdffbfb5cf32f86ff,0x19f1dffb5e1df2c1,0x2df3c3c4b08faa9,0x1c4fc4f8c302df25,0x1df0e1df5b602df9,0xcc4f01103af1df6e,0x468c64c4f8c5b5b8,0xdf5b10f8c8c64c4f,0x4f2702df371dfc41,0xdd1df5b8cba1df22,0x31318c5b0e1df5b,0xc8b4e1dfac391033,0xf5b0e1df802df4c4,0x762646424223c1d,0x1e2902df22070e,0x121023a02df2329b,0x676464042119b21,0xfb02df30e070e077,0xc02dfa11a2110344,0x7e1df0aa00d02df,0x700640467640770e,0x44f2e02df29f62f0,0x1138b8b2e0e41df2,0x5b338b3]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := (s31_d_6_0 ++ s31_d_6_1)
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := (LevelN_append s31_l_6_0 s31_l_6_1)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 141 = s31_d_6.length := by decide +kernel
def s31_d_7 : List (List Nat) := [[w2,w3,w1,w10,w31,w75],[w27,w2,w3,w1,w31,w75],[w2,w46,w3,w1,w31,w75],[w2,w3,w1,w31,w47,w75],[w43,w2,w3,w1,w31,w75],[w44,w2,w3,w1,w31,w75],[w2,w223,w3,w1,w31,w75],[w317,w2,w3,w1,w31,w75],[w2,w3,w1,w31,w49,w75],[w51,w2,w3,w1,w31,w75],[w84,w2,w3,w1,w31,w75],[w2,w3,w1,w93,w31,w75],[w265,w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 921 [0xc00df3b22b00df1b,0x42624b00df41b3e3,0xdf3b1b6c00df63b,0xf3b1b3bb00df1bc0,0x1e33bb00df1bc00d,0xbb27c21c2bc2e30c,0x2d1d4e3fc330c332,0x12edd0f3d20c0f02,0xf4fbbbb92f9d21bb,0xdf3b63b44910df1b,0x9c30c1e341b66a10,0x8fb8f0b2f005fa2f,0xfcc17b17badc2fc,0xdf3b1b3b910df1be,0xba10df3b1b3e3a10,0x10df3b1b3b910df1,0x30c0e33b910df1ba,0xff2fe2fd2ffd0e,0x2e313f2e303f7b7b,0x74023f7b7b10ff0f,0x8f067498f40672f6,0x98f072f7072f7079,0x72f70098f072f007,0xf15f30b0e0798f0,0xf0ba2f25f01f33f2,0x50f82f40f30f3311,0xdbc0b43f0d1a1a6d,0x40f30f0e035f00bf,0xf063f00b21faa53f,0x5fcdbd0ba0b55f45,0x70070220031f0a06,0x606042624047e0,0x35f02d2f2ec0e07,0x25d2dd082f2020e,0xf075f032023032e,0x85f6e070fec5dec6,0x440e02110012d8f,0xf03072f004066006,0x95f01013e030e0e8,0x5c0e078e070072e0,0x3f073f2e05ce2f1c,0x5ca5f2e093ffbfb8,0x421e0c5f0b5f5cfb,0x24482f06266a8f7,0xf3db3d2d5fa3f320,0x219b41f272f40f30,0x8f72282f061f51f1,0xa8f00782f0a8f70a,0xb782f0a8f70082f0,0xf00240f30f2f2f2d,0x1f00db29b271f073,0x9b0a1f91fdb9bdb8,0x1916149416161410,0xb1f3ab7e192e195e,0x6dc1f3abadf5fe5f,0xda0df06f0d1f0b3f,0x3fab00f7cab1e1f1,0xbe1f3e171f83fdd5,0x1d3f2e1f1fabc3fa,0x49161661142e1e3f,0xd216f3b0df320e14,0x6f020f8f41f232c9,0x195e1911e1f136f2,0x21f203f22c4e192e,0x6f2c2e1e1f1293f2,0x3e372e05e156f2c4,0x604040606044e0,0x63f00e3fc330e07,0x8cc3f09f2e002f2e,0xf2e303303e346f8c,0x14f2e004f00e3f3,0x766740df740e0101,0xfa2f66f44840df06,0x34f24f3d19f12f76,0x8b18b22f86f1e303,0x707840df029f44f1,0x740df003e3740df,0xdf0740df700840df,0x5f45f313f1e37840,0x8b8bf1f81fa5f005,0x49f39f4e300e356f,0x16166114159f08b0,0x9f79f96fad69f449,0xd0df313a9f99f9d8,0x4d0df03d0df22f2,0x1910e36d0df5d0df,0x4e191e139312e31e,0xfb5f70fbd3f0f1e3,0xe3f3f331e1d3f191,0x5e192e1b9f10e313,0xe161494161614119,0x5b1e1450df2e1993,0xf6d8d0df5b10f92f,0xd9fb6fa6fad0dfc9,0xa1fc5f0065fcd41f,0xe9f54f35b1e1e3f1,0x4f05b22ff9f35b,0x1e1b9f2e149f39f,0x44916166114104e1,0xf0300af0e064f0e0,0x5e191101e130e074,0xff4f62f4e1994e19,0x1e11e031f062f23,0x2e102e159f2e]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 13 = s31_d_7.length := rfl
def s31_d_8 : List (List Nat) := [[w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 13) (nx := s31_x_7) (decHints s31_P 38 [0x462e462e464462e4,0x1dfc7c1c3bc0c30e,0x13d0f33d3c0f112d,0x92f119ded3]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def s32_T : Nat := 0x300464403004644
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s32_B s12_B s12_L (by decide +kernel)
def s32_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,6,9,10,14,24,25],[0,1,3,4,5,7,8,11,12,13,15,16,17,18,19,20,21,22,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x4,0x40,0x200,0x400,0x4000,0x1000000,0x2000000]
def s32_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 : List (List Nat) := [[w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0xbe0]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 0x340cccc0340cccc
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,22,23),(1,0,2),(2,18,22),(3,16,24),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0x5555555555555555,7,[1,2,3,4],false) := mkSlice (w := 0) s33_B s23_B s23_L (by decide +kernel)
def s33_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,7,10,11,14,15,22,24,25],[0,1,4,5,8,9,12,13,16,17,18,19,20,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x4,0x8,0x40,0x80,0x400,0x800,0x4000,0x8000,0x400000,0x1000000,0x2000000]
def s33_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x22fe0]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 0x340464003404640
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0x5555555555555555,7,[1,2,3,4],false) := mkSlice (w := 0) s34_B s24_B s24_L (by decide +kernel)
def s34_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[6,9,10,14,22,24,25],[0,1,2,3,4,5,7,8,11,12,13,15,16,17,18,19,20,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x40,0x200,0x400,0x4000,0x400000,0x1000000,0x2000000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x80,0x100,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_7 : List (List Nat) := [[w2,w3,w1,w31,w75]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x1afe0]) s34_cfg (LevelN_nil true s34_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def stop_T : Nat := 0xf300070787050
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,5,13),(4,3,19),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0x3333333333333333,9,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffffffff,8,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0x5555555555555555,8,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0x2222222222222222,7,[2,3,4,5],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0x1111111111111111,7,[2,3,4,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],true) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0x33003300330033,6,[0,2,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x5555555500000000,6,[1,2,3,4],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,2,3,4],false) := mkSlice (w := 33) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,5,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,5,[1,2,3,5],false) := mkSlice (w := 17) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xcccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0x4444444444444444,5,[2,3,4,5],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[1,2,4,5],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xff000000ff0000,5,[0,1,2,5],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,5,[0,2,3,5],false) := mkSlice (w := 18) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x2222222200000000,5,[2,3,4],false) := mkSlice (w := 33) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],false) := mkSlice (w := 5) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xf000f000f000f000,4,[0,1,4,5],true) := mkSlice (w := 12) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0x3030303030303030,4,[0,3,4,5],true) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xcc00cc,4,[0,2,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x1111000011110000,4,[2,3,5],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0x2222000022220000,4,[2,3,5],false) := mkSlice (w := 17) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0x4444000044440000,4,[2,3,5],false) := mkSlice (w := 18) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xaa00aa,4,[1,2,4],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xcccc0000,4,[0,2,3],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xaaaa0000,4,[1,2,3],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0x11001100110011,4,[2,4,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0x22002200220022,4,[2,4,5],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xff0000,4,[0,1,2],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x44004400440044,4,[2,4,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xcc000000cc0000,4,[0,2,5],false) := mkSlice (w := 18) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xaa000000aa0000,4,[1,2,5],false) := mkSlice (w := 17) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x2020202020202020,3,[3,4,5],false) := mkSlice (w := 5) stop_B s9_B s9_L (by decide +kernel)
def stop_Z : List SliceD := [(0x3333333333333333,9,[0,2,3,4,5],false),(0xffffffff,8,[0,1,2,3,4],false),(0x5555555555555555,8,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],false),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0x2222222222222222,7,[2,3,4,5],false),(0x1111111111111111,7,[2,3,4,5],false),(0xcccccccccccccccc,6,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],true),(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33003300330033,6,[0,2,4,5],false),(0xff00ff,6,[0,1,2,4],false),(0x5555555500000000,6,[1,2,3,4],false),(0xaaaaaaaa00000000,6,[1,2,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4,5],false),(0xaaaa0000aaaa0000,5,[1,2,3,5],false),(0xffff0000,5,[0,1,2,3],false),(0xcccccccc,5,[0,2,3,4],false),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0x4444444444444444,5,[2,3,4,5],false),(0xaa00aa00aa00aa,5,[1,2,4,5],false),(0xff000000ff0000,5,[0,1,2,5],false),(0xcccc0000cccc0000,5,[0,2,3,5],false),(0x2222222200000000,5,[2,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],false),(0xf000f000f000f000,4,[0,1,4,5],true),(0x3030303030303030,4,[0,3,4,5],true),(0xcc00cc,4,[0,2,4],false),(0x1111000011110000,4,[2,3,5],false),(0x2222000022220000,4,[2,3,5],false),(0x4444000044440000,4,[2,3,5],false),(0xaa00aa,4,[1,2,4],false),(0xcccc0000,4,[0,2,3],false),(0xaaaa0000,4,[1,2,3],false),(0x11001100110011,4,[2,4,5],false),(0x22002200220022,4,[2,4,5],false),(0xff0000,4,[0,1,2],false),(0x44004400440044,4,[2,4,5],false),(0xcc000000cc0000,4,[0,2,5],false),(0xaa000000aa0000,4,[1,2,5],false),(0x2020202020202020,3,[3,4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(0,[(1,1,2),(1,0,4)]),(3,[(1,1,2)]),(29,[(1,0,1)]),(0,[(1,1,2),(1,2,3),(1,0,4)]),(0,[(0,1,3),(1,5,2),(1,0,4)]),(33,[(1,1,2)]),(39,[(1,0,2)]),(28,[(3,1,2)]),(3,[(2,1,2)]),(0,[(2,1,2),(1,0,4)]),(0,[(0,1,3),(1,0,4)]),(3,[(0,1,3)]),(1,[(0,2,4),(1,5,3),(3,2,4)]),(3,[(0,1,3),(1,5,2)]),(1,[(0,2,4),(1,5,3)]),(1,[(3,2,4),(0,2,4)]),(0,[(1,0,4),(3,1,3)]),(1,[(0,2,4)]),(1,[(3,2,4)]),(3,[(3,1,3)]),(0,[(2,0,4),(1,1,2)]),(8,[(2,0,4)]),(2,[(2,1,2),(3,5,3)]),(34,[(1,1,2)]),(0,[(2,0,4),(3,1,3)]),(0,[(2,1,2)]),(8,[(2,2,3)]),(0,[(1,2,3),(0,5,1)]),(0,[(2,1,2),(0,5,3)]),(0,[(2,1,2),(3,5,3),(0,1,3)]),(0,[(0,1,3),(2,1,2)]),(0,[(3,2,3),(2,1,2)]),(0,[(1,1,2)]),(2,[(1,1,2)]),(2,[(1,1,2),(2,1,2)]),(0,[(1,1,2),(2,1,2)]),(0,[(0,1,3),(1,1,2)]),(13,[(1,1,2)]),(13,[(0,1,3)]),(0,[(2,1,4),(1,1,2)]),(0,[(0,1,3),(1,5,2)]),(0,[(1,1,2),(1,2,3)]),(2,[(1,1,2),(0,5,3)]),(0,[(1,1,2),(0,5,3)]),(0,[(1,1,3),(2,5,2)]),(0,[(3,1,3),(1,5,2)]),(2,[(1,1,2),(3,5,3)]),(0,[(1,1,2),(3,5,3)]),(24,[(1,0,1)]),(2,[(2,1,2)]),(13,[(2,1,2)]),(2,[(2,1,2),(0,5,3)]),(0,[(2,1,2),(3,5,3)]),(13,[(3,1,3)]),(0,[(2,1,2),(3,1,3)]),(2,[(3,2,3),(2,1,2)]),(2,[(0,1,3)]),(2,[(0,1,3),(1,5,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,1,3),(1,2,3)]),(0,[(0,1,3),(1,5,2),(3,1,3)]),(11,[(0,1,2)]),(35,[(3,0,1)]),(2,[(3,1,3),(0,1,3)]),(0,[(3,1,3),(0,1,3)]),(0,[(3,1,3)]),(0,[(0,1,3),(3,2,3)]),(2,[(3,2,3),(0,1,3)]),(0,[(1,1,3)]),(0,[(1,1,3),(0,5,4)]),(0,[(3,1,3),(2,1,3)]),(13,[(2,1,3)]),(13,[(1,1,3)]),(2,[(3,1,3)]),(2,[(3,1,3),(1,5,2)]),(24,[(3,0,2)]),(13,[(2,2,3)]),(13,[(0,2,3)]),(13,[(3,2,3),(2,2,3)]),(13,[(1,2,3)]),(24,[(1,1,2)]),(13,[(3,2,3)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(29,[(3,1,2)]),(0,[(1,2,3),(2,5,1)]),(2,[(3,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,6,12,13,14,19,20,21,22,28,29,30,44,45,48,49,50,51],[0,1,2,3,5,7,8,9,10,11,15,16,17,18,23,24,25,26,27,31,32,33,34,35,36,37,38,39,40,41,42,43,46,47,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x10,0x40,0x1000,0x2000,0x4000,0x80000,0x100000,0x200000,0x400000,0x10000000,0x20000000,0x40000000,0x100000000000,0x200000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x8000,0x10000,0x20000,0x40000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 130 130 70368744177663 18 46 70368744177664 (ofL [70368744177665,4294967296,262144,1125899906842640,68719476736,4194304,18014398509482240,1099511627776,67108864,288230376151715840,17592186044416,1073741824,65536,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[8,22,9,12,4,16,17,37,15,11,13,26,1,23,29,19],[7,40,39,28,18,3,2,0,21,24,35,10,25,46,56,5],[44,30,68,59,20,55,27,33,14,82,52,80,60,99,32,63],[70,53,31,50,54,47,58,130,48,131,64,61,57,206,85,34],[132,135,136,71,43,92,38,147,36,87,95,108,143,145,6,218],[100,138,144,104,186,216,79,94,98,67,74,133,137,141,142,146],[149,167,169,254,279,83,150,139,140,172,178,187,202,214,220,221],[223,231,237,246,247,285,286,134,123,153,155,160,185,188,189,190],[193,213,222,230,296,301,369,386,91,102,151,152,154,156,41,49],[168,170,177,179,184,192,203,205,217,219,224,226,227,228,236,248],[273,278,282,287,293,356,86,107,125,148,165,174,181,182,183,191],[65,198,201,211,215,225,229,244,249,252,253,255,260,264,267,277],[280,294,302,322,346,371,111,116,126,161,164,173,176,180,194,196],[199,200,210,212,232,239,242,251,258,259,263,265,266,269,270,274],[276,290,295,297,303,313,317,325,343,344,345,350,374,375,376,378],[413,436,438,69,73,77,84,93,106,109,75,157,158,163,166,171],[175,195,197,204,209,233,234,235,238,240,241]]
def stop_d_3 : List (List Nat) := [[w381,w1,w382,w383],[w381,w1,w384,w385]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w86,w1,w85,w386,w387],[w381,w1,w382,w75,w385],[w388,w381,w1,w75,w385],[w381,w1,w49,w383,w385],[w381,w1,w389,w75,w385],[w390,w381,w391,w1,w75],[w381,w391,w1,w31,w383],[w381,w1,w392,w75,w385],[w393,w381,w1,w383,w385]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 10 [0xdd8bed3b8bcd5ccd,0xf70dfdd]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 9 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w394,w1,w49,w75,w395],[w396,w3,w1,w85,w395,w387],[w397,w398,w1,w85,w75,w395],[w397,w3,w1,w399,w75,w395],[w397,w3,w1,w85,w400,w395],[w401,w3,w1,w85,w395,w387],[w402,w3,w87,w1,w395,w387],[w3,w87,w1,w85,w403,w395],[w404,w398,w87,w1,w75,w395],[w87,w1,w85,w75,w386,w387],[w405,w398,w87,w1,w85,w395],[w86,w3,w1,w85,w406,w387],[w402,w401,w3,w1,w395,w387],[w407,w396,w3,w1,w85,w395],[w407,w401,w3,w1,w85,w395],[w407,w402,w3,w87,w1,w395],[w407,w402,w401,w3,w1,w395],[w2,w3,w1,w85,w408,w395],[w381,w2,w1,w49,w409,w395],[w381,w1,w49,w75,w385],[w381,w2,w1,w49,w408,w395],[w2,w3,w1,w410,w85,w395],[w86,w2,w1,w411,w85,w395],[w412,w86,w2,w3,w85,w395],[w86,w413,w2,w3,w1,w395],[w414,w2,w3,w1,w85,w408],[w86,w2,w1,w85,w386,w395],[w415,w86,w2,w3,w1,w395],[w3,w1,w85,w408,w395,w387],[w407,w3,w1,w85,w408,w395],[w412,w2,w3,w85,w408,w395],[w416,w381,w2,w1,w409,w395],[w381,w391,w1,w31,w75,w385],[w417,w381,w1,w31,w75,w385],[w390,w381,w1,w75,w385],[w381,w1,w31,w383,w385]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 9) (nx := stop_x_4) (decHints stop_P 77 [0x6b8b6b6b0e8b0e5c,0xb5c8bcddb9d3db0e,0xc8b8b5c8b8b5c5c8,0xbcd5c02f50fed5c5,0x3b70f60f8bc3f3b9,0xf12febeb50f8b9b,0xddf70df0e8bdddd5,0xd3fd3f60fd3f8b8b,0x7d7d3bebeb3b7ddd,0xdd3f70fdd02f1e3b,0x3b3bd3fdd61fd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 36 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w50,w3,w1,w321,w75,w395,w387],[w418,w50,w3,w1,w49,w75,w387],[w3,w1,w85,w49,w75,w395,w387],[w3,w87,w1,w49,w307,w395,w387],[w381,w1,w49,w75,w395,w387],[w3,w419,w1,w49,w75,w395,w387],[w3,w1,w321,w49,w307,w395,w387],[w3,w1,w321,w85,w75,w395,w387],[w50,w3,w1,w85,w75,w395,w387],[w420,w3,w1,w31,w258,w395,w387],[w420,w3,w1,w85,w75,w395,w387],[w50,w265,w3,w1,w258,w395,w387],[w418,w50,w3,w1,w31,w258,w387],[w3,w87,w1,w31,w258,w395,w387],[w418,w3,w1,w31,w258,w387],[w50,w265,w3,w87,w1,w395,w387],[w3,w87,w1,w85,w307,w395,w387],[w265,w3,w87,w1,w85,w395,w387],[w421,w87,w1,w85,w75,w395,w387],[w84,w3,w87,w1,w85,w395,w387],[w84,w3,w1,w85,w75,w395,w387],[w3,w1,w85,w75,w395,w387,w422],[w423,w3,w1,w85,w75,w395,w387],[w3,w424,w1,w85,w75,w395,w387],[w397,w3,w1,w85,w75,w395,w387],[w3,w87,w1,w85,w211,w395,w387],[w86,w3,w87,w1,w85,w395,w387],[w3,w87,w1,w399,w75,w395,w387],[w404,w3,w87,w1,w75,w395,w387],[w3,w87,w1,w85,w406,w75,w387],[w418,w3,w87,w1,w85,w75,w387],[w3,w87,w1,w85,w400,w395,w387],[w405,w3,w87,w1,w85,w395,w387],[w407,w3,w87,w1,w85,w75,w395],[w407,w3,w87,w1,w85,w75,w387],[w3,w419,w1,w85,w75,w395,w387],[w86,w3,w1,w85,w75,w395,w387],[w418,w3,w1,w85,w75,w387],[w425,w84,w3,w87,w1,w395,w387],[w418,w84,w3,w87,w1,w31,w387],[w3,w87,w1,w31,w371,w395,w387],[w401,w3,w87,w1,w31,w395,w387],[w401,w3,w1,w31,w395,w387],[w426,w3,w87,w1,w395,w387],[w3,w87,w1,w31,w403,w395],[w396,w3,w87,w1,w31,w395,w387],[w394,w1,w31,w75,w395],[w407,w50,w3,w1,w321,w75,w395],[w407,w3,w1,w85,w49,w75,w395],[w407,w3,w87,w1,w49,w307,w395],[w407,w381,w1,w49,w75,w395],[w407,w3,w419,w1,w49,w75,w395],[w407,w3,w1,w321,w49,w307,w395],[w407,w3,w1,w321,w85,w75,w395],[w407,w50,w3,w1,w85,w75,w395],[w407,w420,w3,w1,w31,w258,w395],[w407,w420,w3,w1,w85,w75,w395],[w407,w50,w265,w3,w1,w258,w395],[w407,w3,w87,w1,w31,w258,w395],[w407,w50,w265,w3,w87,w1,w395],[w407,w3,w87,w1,w85,w307,w395],[w407,w265,w3,w87,w1,w85,w395],[w407,w84,w3,w87,w1,w85,w395],[w407,w84,w3,w1,w85,w75,w395],[w407,w3,w87,w1,w85,w211,w395],[w407,w86,w3,w87,w1,w85,w395],[w407,w3,w419,w1,w85,w75,w395],[w407,w86,w3,w1,w85,w75,w395],[w407,w425,w84,w3,w87,w1,w395],[w407,w3,w87,w1,w31,w371,w395],[w407,w401,w3,w87,w1,w31,w395],[w407,w401,w3,w1,w31,w395],[w407,w426,w3,w87,w1,w395],[w407,w396,w3,w87,w1,w31,w395],[w427,w2,w1,w49,w75,w395],[w2,w3,w1,w321,w428,w395],[w2,w3,w1,w429,w75,w395],[w430,w2,w3,w87,w1,w31,w395],[w431,w2,w3,w432,w1,w75,w395],[w2,w3,w1,w321,w429,w75,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 217 [0x8bcd6b2e8b771b73,0x8b76b78b6b6b778b,0xd71b51b1b71b7b0f,0xe6b76b6b76b1b1bd,0xb9d39d7db7ed3350,0xf70f60f0eac76b3d,0x33cacdbac6b37712,0x733dbacac6bdb39d,0x72e6b76b77ad722f,0x32f7760f70f751b3,0x5570f7561e566c55,0x556c6c563e560e6c,0x3bed3e5712f5566c,0xb3b9b9b1e51e8b1e,0x1e50e8bcd8b8b0e9,0x733e51e9b3e51e9b,0xb0e70e8bb0f8b8b7,0x1f7711f3360e1b71,0x55771f21f37721f7,0x553b3b21f75542f7,0xb0b998b8b4b4b11f,0xb70b7717c1177118,0x10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w2,w3,w87,w1,w433,w395],[w2,w3,w1,w31,w258,w321,w395],[w50,w2,w3,w1,w321,w434,w395],[w2,w3,w1,w321,w434,w395],[w2,w435,w1,w49,w75,w395],[w50,w2,w3,w1,w258,w321,w395],[w2,w3,w1,w321,w436,w75,w395],[w50,w2,w3,w1,w437,w75,w395],[w2,w3,w1,w321,w85,w75,w395],[w438,w2,w3,w1,w85,w75,w395],[w381,w2,w87,w1,w49,w75,w395],[w2,w3,w87,w1,w436,w75,w395],[w2,w3,w1,w439,w85,w75,w395],[w2,w3,w1,w439,w307,w395],[w2,w3,w1,w49,w409,w307,w395],[w2,w3,w1,w31,w321,w409,w395],[w440,w381,w2,w1,w49,w75,w395],[w440,w2,w3,w419,w49,w75,w395],[w441,w2,w3,w1,w31,w321,w395],[w442,w381,w2,w49,w75,w395],[w381,w2,w1,w85,w75,w395],[w86,w381,w2,w1,w75,w395],[w381,w443,w1,w49,w75,w395],[w381,w444,w1,w49,w75,w395],[w381,w2,w1,w321,w49,w75,w395],[w381,w2,w1,w321,w75,w395],[w438,w381,w2,w1,w49,w75,w395],[w2,w3,w419,w1,w321,w75,w395],[w441,w2,w3,w1,w321,w75,w395],[w441,w2,w3,w1,w75,w395],[w2,w3,w1,w49,w408,w307,w395],[w2,w3,w445,w1,w321,w75,w395],[w2,w3,w1,w31,w321,w408,w395],[w2,w3,w1,w85,w75,w395,w446],[w447,w2,w3,w1,w85,w75,w395],[w2,w3,w1,w448,w321,w75,w395],[w449,w2,w1,w49,w75,w395],[w2,w3,w1,w85,w434,w395],[w2,w3,w1,w258,w85,w75,w395],[w2,w3,w1,w85,w75,w395,w450],[w2,w3,w1,w31,w451,w395],[w2,w3,w1,w31,w258,w395,w452],[w420,w2,w3,w1,w436,w75,w395],[w2,w3,w1,w85,w75,w395,w452],[w420,w2,w3,w1,w31,w409,w395],[w2,w3,w87,w1,w85,w434,w395],[w2,w435,w1,w31,w258,w395],[w2,w3,w1,w31,w258,w451,w395],[w2,w3,w1,w31,w258,w453,w395],[w431,w2,w3,w1,w258,w75,w395],[w50,w2,w3,w432,w1,w75,w395],[w50,w2,w3,w1,w311,w258,w395],[w2,w3,w1,w258,w436,w75,w395],[w454,w2,w3,w87,w31,w258,w395],[w2,w3,w87,w1,w258,w85,w395],[w425,w2,w3,w87,w1,w258,w395],[w2,w3,w1,w31,w258,w395,w422],[w423,w2,w3,w1,w31,w258,w395],[w2,w3,w1,w31,w258,w455,w395],[w440,w418,w2,w3,w1,w31,w258],[w381,w2,w1,w31,w258,w395],[w456,w2,w3,w1,w31,w258,w395],[w418,w2,w3,w1,w31,w258,w457],[w2,w3,w458,w1,w31,w258,w395],[w459,w2,w3,w1,w31,w258,w395],[w50,w265,w2,w3,w1,w453,w395],[w50,w2,w3,w1,w460,w75,w395],[w50,w2,w3,w432,w1,w311,w395],[w2,w3,w445,w1,w85,w75,w395],[w265,w2,w3,w87,w445,w1,w395],[w50,w265,w2,w3,w1,w409,w395],[w2,w37,w87,w1,w85,w75,w395],[w2,w37,w1,w85,w75,w395],[w2,w3,w87,w1,w85,w461,w395],[w2,w3,w1,w85,w461,w395],[w2,w3,w87,w1,w311,w85,w395],[w2,w3,w1,w311,w85,w395],[w381,w2,w1,w311,w395],[w2,w3,w419,w1,w311,w395],[w2,w3,w87,w1,w85,w75,w462]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 242 [0xcb3317c1e14b4b77,0x184b8b8b4b4b8877,0x1770e10b1c0f1e18,0x8bcb9d9d3e6f17c1,0x710e7b0b1998e6f1,0x88199777b7b17887,0xb1710b7710e7b181,0x7b7b4b4b8b8bb0f4,0xb7b5c4b5c4bb0f4b,0xb52f8b0eb0f8b4b4,0x7b7b87b7b4b4b8b8,0xe1b2f1880b19977,0xbc0f414c0f3b2f77,0x8b8b4b84b4b8c0fc,0xb49d27781778784b,0x1b84811cb777b7b0,0x84174130e77b7bcb,0x470b776b0b431214,0x1e14b4b774170b77,0xbfb1e4b1e97e4b44,0x1e13e8b1e1d0f0b0,0x76b0b1e10b8b0b8b,0x4170b1144114b4b7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w2,w3,w1,w85,w75,w462],[w2,w3,w87,w1,w439,w307,w395],[w272,w3,w87,w1,w85,w75,w395],[w463,w84,w2,w3,w87,w85,w395],[w463,w86,w2,w3,w87,w85,w395],[w454,w2,w3,w1,w85,w75,w395],[w454,w84,w2,w3,w87,w31,w395],[w454,w2,w3,w87,w85,w75,w395],[w464,w2,w3,w87,w1,w75,w395],[w464,w2,w3,w1,w85,w75,w395],[w464,w2,w3,w1,w75,w395],[w2,w3,w1,w31,w85,w409,w395],[w2,w3,w87,w143,w85,w75,w395],[w381,w2,w87,w1,w85,w75,w395],[w396,w2,w3,w1,w85,w75,w395],[w396,w2,w3,w87,w1,w85,w395],[w396,w2,w3,w1,w85,w395],[w2,w3,w465,w1,w85,w75,w395],[w2,w3,w87,w1,w85,w466,w395],[w2,w3,w87,w1,w85,w467,w395],[w84,w2,w3,w1,w468,w85,w395],[w84,w469,w2,w3,w1,w85,w395],[w2,w3,w1,w85,w75,w395,w470],[w423,w2,w3,w1,w85,w75,w422],[w440,w2,w3,w1,w85,w75,w422],[w471,w2,w3,w1,w85,w75,w422],[w418,w2,w3,w1,w85,w75,w422],[w2,w3,w87,w1,w85,w409,w395],[w423,w2,w3,w1,w85,w409,w395],[w2,w3,w1,w85,w409,w75,w395],[w2,w3,w1,w85,w409,w395],[w2,w435,w87,w1,w85,w75,w395],[w472,w2,w87,w1,w85,w75,w395],[w401,w2,w3,w1,w85,w75,w395],[w2,w3,w87,w1,w429,w75,w395],[w402,w2,w3,w87,w1,w75,w395],[w473,w2,w3,w87,w1,w85,w75],[w401,w2,w3,w87,w1,w85,w395],[w401,w2,w3,w1,w85,w395],[w402,w2,w3,w87,w1,w395],[w401,w2,w3,w87,w85,w75,w395],[w401,w2,w3,w85,w75,w395],[w2,w3,w87,w1,w85,w474,w395],[w86,w2,w3,w1,w468,w85,w395],[w86,w469,w2,w3,w1,w85,w395],[w86,w475,w2,w3,w87,w1,w395],[w86,w2,w3,w476,w1,w85,w395],[w86,w414,w2,w3,w1,w85,w395],[w2,w3,w87,w1,w85,w408,w395],[w477,w2,w3,w1,w85,w75,w395],[w456,w2,w3,w1,w85,w75,w395],[w2,w3,w478,w1,w85,w75,w395],[w2,w3,w1,w479,w85,w75,w395],[w2,w3,w1,w85,w466,w395],[w2,w3,w1,w85,w467,w395],[w2,w3,w1,w31,w85,w408,w395],[w480,w2,w3,w1,w85,w75,w395],[w440,w2,w3,w419,w85,w75,w395],[w2,w435,w1,w85,w75,w395],[w472,w2,w1,w85,w75,w395],[w402,w2,w3,w1,w75,w395],[w473,w2,w3,w1,w85,w75],[w440,w2,w3,w1,w85,w474,w395],[w2,w3,w1,w85,w474,w395],[w440,w2,w3,w1,w85,w409,w395],[w440,w418,w2,w3,w1,w85,w75],[w2,w3,w1,w85,w75,w395,w481],[w86,w2,w3,w1,w85,w316,w395],[w86,w317,w2,w3,w1,w85,w395],[w86,w2,w3,w1,w85,w406,w395],[w482,w86,w2,w3,w1,w85,w395],[w2,w3,w1,w85,w483,w75,w395],[w471,w2,w3,w1,w85,w466,w395],[w471,w2,w3,w1,w85,w408,w395],[w2,w3,w1,w85,w408,w75,w395],[w2,w3,w1,w85,w408,w395],[w2,w3,w1,w484,w85,w75,w395],[w420,w425,w2,w3,w1,w258,w395],[w420,w464,w2,w3,w1,w75,w395],[w396,w2,w3,w87,w1,w31,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 137 [0x177488147c7c1177,0x141b11fed1140b94,0xd9d7789d2e879d5c,0xe14844b0b4b9d79,0xf1171f60f0b110b,0x70e177117b7b21f7,0x5ff4f7b4b81f7b7,0xe11e7f3f115fe3f,0x77814b8777b7b89d,0x1710b7b1771e870b,0xb1e177119d117177,0x5f22fc0f7b5cc0f0,0x1cf711c0f0cfe3f2,0xb4404f7f90df]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w425,w2,w3,w87,w1,w371,w395],[w425,w396,w2,w3,w87,w1,w395],[w2,w3,w87,w445,w1,w311,w395],[w425,w485,w2,w3,w87,w1,w395],[w425,w84,w2,w3,w1,w395,w422],[w423,w425,w84,w2,w3,w1,w395],[w423,w425,w2,w3,w1,w75,w422],[w440,w425,w2,w3,w1,w75,w422],[w425,w2,w3,w87,w1,w409,w395],[w423,w425,w2,w3,w1,w409,w395],[w2,w3,w87,w1,w486,w395],[w425,w401,w2,w3,w87,w1,w395],[w425,w401,w2,w3,w1,w395],[w84,w2,w3,w87,w1,w487,w395],[w488,w2,w3,w87,w1,w31,w395],[w84,w2,w3,w489,w1,w31,w395],[w84,w2,w3,w465,w1,w31,w395],[w401,w2,w3,w1,w31,w395,w422],[w426,w2,w3,w87,w1,w395,w422],[w396,w2,w3,w1,w31,w395,w422],[w2,w3,w87,w1,w31,w490,w395],[w423,w401,w2,w3,w1,w31,w395],[w423,w426,w2,w3,w87,w1,w395],[w2,w3,w87,w1,w31,w491,w395],[w423,w396,w2,w3,w1,w31,w395],[w402,w401,w2,w3,w1,w75,w395],[w492,w401,w2,w3,w87,w1,w395],[w402,w401,w2,w3,w87,w1,w395],[w492,w401,w2,w3,w1,w395],[w402,w401,w2,w3,w1,w395],[w401,w2,w3,w1,w31,w395,w493],[w494,w401,w2,w3,w1,w31,w395],[w402,w401,w2,w3,w87,w75,w395],[w402,w401,w2,w3,w75,w395],[w495,w2,w3,w87,w1,w31,w395],[w2,w3,w87,w1,w31,w496,w395],[w265,w381,w2,w87,w1,w395],[w265,w396,w2,w3,w87,w1,w395],[w396,w381,w2,w87,w1,w31,w395],[w396,w381,w2,w1,w31,w395],[w396,w2,w497,w87,w1,w31,w395],[w498,w2,w3,w489,w1,w31,w395],[w499,w2,w3,w87,w1,w31,w395],[w499,w2,w3,w465,w1,w31,w395],[w500,w2,w3,w87,w1,w31,w395],[w463,w402,w401,w2,w3,w1,w395],[w463,w402,w2,w3,w1,w395],[w402,w84,w401,w2,w3,w75,w395],[w441,w2,w3,w1,w371,w75,w395],[w2,w3,w1,w31,w371,w453,w395],[w488,w2,w3,w465,w1,w31,w395],[w84,w2,w3,w501,w1,w31,w395],[w84,w2,w3,w502,w1,w31,w395],[w381,w2,w1,w503,w75,w395],[w265,w2,w3,w1,w409,w504,w395],[w416,w2,w3,w1,w409,w307,w395],[w381,w2,w1,w31,w409,w395],[w2,w3,w419,w1,w31,w409,w395],[w440,w2,w3,w419,w503,w75,w395],[w440,w2,w3,w419,w31,w409,w395],[w381,w2,w1,w143,w75,w395],[w2,w3,w419,w143,w75,w395],[w381,w1,w31,w75,w385],[w2,w3,w505,w1,w85,w75,w395],[w2,w3,w502,w1,w85,w75,w395],[w2,w3,w502,w1,w85,w466,w395],[w506,w2,w3,w502,w1,w31,w395],[w2,w3,w465,w1,w85,w467,w395],[w498,w2,w3,w465,w1,w31,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 203 [0xd443c39d40e140b4,0x17b7b776b6b49d49,0x70b0e10b0b7710b1,0x60b110b0b0771e47,0x70b0e10e0b140b37,0xf32f770b17b7b117,0xb9191771e10b142,0x2654b4b2b510b119,0x52b50b110b0b1662,0x10b14cbcb40b10b6,0x470b7711710b117b,0xfe8fa487991e8b0e,0xf77e6f66cccc970d,0x11998b8b4b4b9de8,0x3b2e9b1177818b0b,0x9b9b31f0e9b31f9b,0xb52f8b8b3b5e9b3b,0xfd3f2a0df1e3b0e8,0xf2e8b3b2e8b2cfd3,0x414411e3bf6f3bf8,0x4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 309 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w50,w3,w1,w49,w75,w395,w387],[w3,w87,w1,w31,w49,w75,w395,w387],[w3,w1,w49,w75,w307,w395,w387],[w3,w1,w31,w321,w49,w75,w395,w387],[w3,w1,w31,w321,w75,w395,w387],[w86,w3,w1,w31,w75,w395,w387],[w418,w3,w1,w31,w49,w75,w387],[w420,w50,w3,w1,w31,w75,w395,w387],[w420,w3,w1,w31,w75,w395,w387],[w50,w3,w1,w31,w258,w75,w395,w387],[w3,w1,w31,w258,w75,w395,w387],[w50,w3,w87,w1,w31,w75,w395,w387],[w50,w84,w3,w1,w31,w75,w395,w387],[w50,w265,w3,w1,w75,w395,w387],[w418,w50,w3,w1,w31,w75,w387],[w3,w87,w1,w31,w85,w75,w395,w387],[w3,w87,w1,w85,w75,w395,w387],[w3,w1,w31,w85,w75,w395,w387],[w3,w1,w85,w75,w395,w387],[w420,w3,w87,w1,w31,w75,w395,w387],[w425,w3,w87,w1,w75,w395,w387],[w84,w3,w87,w1,w31,w75,w395,w387],[w84,w3,w87,w1,w31,w395,w387],[w3,w87,w1,w31,w211,w395,w387],[w3,w87,w1,w31,w307,w395,w387],[w265,w3,w87,w1,w31,w395,w387],[w418,w3,w87,w1,w31,w75,w387],[w472,w1,w31,w75,w395,w387],[w426,w3,w1,w75,w395,w387],[w3,w1,w31,w75,w403,w395],[w463,w84,w3,w1,w31,w395,w387],[w84,w3,w1,w31,w371,w75,w395,w387],[w3,w1,w31,w371,w75,w395,w387],[w418,w84,w3,w1,w31,w75,w387],[w381,w1,w31,w75,w395,w387],[w3,w419,w1,w31,w75,w395,w387],[w442,w3,w1,w31,w75,w395,w387],[w407,w50,w3,w1,w49,w75,w395],[w407,w3,w87,w1,w31,w49,w75,w395],[w407,w3,w1,w49,w75,w307,w395],[w407,w3,w1,w31,w321,w49,w75,w395],[w407,w3,w1,w31,w321,w75,w395],[w407,w86,w3,w1,w31,w75,w395],[w407,w420,w50,w3,w1,w31,w75,w395],[w407,w420,w3,w1,w31,w75,w395],[w407,w50,w3,w1,w31,w258,w75,w395],[w407,w3,w1,w31,w258,w75,w395],[w407,w50,w3,w87,w1,w31,w75,w395],[w407,w50,w84,w3,w1,w31,w75,w395],[w407,w50,w265,w3,w1,w75,w395],[w407,w3,w87,w1,w31,w85,w75,w395],[w407,w3,w87,w1,w85,w75,w395],[w407,w3,w1,w31,w85,w75,w395],[w407,w3,w1,w85,w75,w395],[w407,w420,w3,w87,w1,w31,w75,w395],[w407,w425,w3,w87,w1,w75,w395],[w407,w84,w3,w87,w1,w31,w75,w395],[w407,w84,w3,w87,w1,w31,w395],[w407,w3,w87,w1,w31,w211,w395],[w407,w3,w87,w1,w31,w307,w395],[w407,w265,w3,w87,w1,w31,w395],[w407,w472,w1,w31,w75,w395],[w407,w426,w3,w1,w75,w395],[w407,w463,w84,w3,w1,w31,w395],[w407,w84,w3,w1,w31,w371,w75,w395],[w407,w3,w1,w31,w371,w75,w395],[w407,w381,w1,w31,w75,w395],[w407,w3,w419,w1,w31,w75,w395],[w407,w442,w3,w1,w31,w75,w395],[w427,w2,w1,w31,w75,w395],[w2,w3,w1,w49,w75,w428,w395],[w2,w3,w87,w1,w31,w428,w395],[w507,w2,w3,w87,w1,w31,w395],[w431,w2,w3,w1,w75,w395],[w2,w3,w48,w1,w321,w75,w395],[w2,w3,w87,w419,w1,w31,w75,w395],[w420,w2,w3,w87,w1,w31,w75,w395],[w2,w3,w48,w87,w1,w85,w75,w395],[w2,w3,w48,w1,w85,w75,w395],[w265,w2,w3,w48,w87,w1,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 309) (nx := stop_x_6) (decHints stop_P 1952 [0xf1c1c771b1e38b8b,0x30e1ccd331c1c335,0x2f7350f1c31c1ced,0x3f78b8b78b8b1c50,0x2f336b6b3d20dfc,0x50f0e770f0e760f7,0x6b372e36b6b772c7,0xfcd350f6b376b737,0x4c9b4c7ad1c1c570,0x3535cd76b6b7dd9b,0xb4e732c12f731c1c,0xbab6b1baa1b1c1c6,0xb9b4c6b776b776ba,0xbaa1b71c70e1c4c9,0x5f7735f1cabab1c1,0x71c1c773e1c735f3,0x6a378b8b1c71c1c7,0xeb9beb3ad7fb336a,0x7ed1e3ed336b6b9b,0x6b0c0c6b75576b33,0x9b4cc2f761f7576b,0x7c2f2c7d2f774c9b,0xdd6babab6b1baa1b,0x6b776b776b76b6b7,0x4c32f22f1c37c2f5,0xb6b7dd45f79b4c9b,0xe71c373711f53536,0xb6b1baa1b7c2f6b0,0xb776b71f1e76baba,0x21f361f11f535376,0x338b8b1c0e571c37,0x71c1c76b6b22f557,0x6b6b3dd8b8b76b33,0xa6b376b370e3721f,0x9beb7fb338b8b6a6,0x2f0e5773ed33eb9b,0x30e6b0c0c6b71f73,0xd2f776b6b370e3ed,0xc4e2c1c5c0f42f37,0x3c3c7b2f52f31e7a,0x2f77f3fac6b6bac7,0x4f3cacac25f42f5,0x4c72c2c7ac3cacac,0xf76b6b72c9b4c9b,0x6e7d2f73535761f5,0x1baa1b1c3376b76b,0x6b776b776babab6b,0x2c70e2c72c776e2c,0x50ff6fac2c6b6b0e,0xc73c3c7b2f772c77,0x73cf7712fac6b6ba,0xcac6b6bacac73c3c,0xb7ac6b762f773c7a,0x1f2c73ac3cacac76,0xb6b2e72c2c77d2f1,0x776b6b7dd8bfb8bf,0x6bdbdb6b3773755f,0x556b776b7755f0e7,0x1b5572f10f557b2f,0x35fcccc0e1c65f55,0xc55f52f551c1c35f,0x6c556c6c1c10f1e1,0x5e2f54cf7f3f1e56,0x7f3e509f570e51c5,0xe566c558b8b56550,0x553355cf33742f31,0x373564e571c5702f,0x8b76b5571c1c731c,0x3556b6b7ddcccc8b,0x721f76b6b0e37c0f,0xe61ba1ba6c66b76b,0x31e59beb9beb0e50,0x5572f337762f704f,0xb1e57572f1e50c0c,0xb3e569b1e61e55e9,0x5e51e61e51c8b1c8,0x6c6c3b5601fe51e6,0xe51e61e571c1c73b,0x666c2e56c1c1c3b3,0xe61e509f4e50e66c,0x3b6c1c1c3b56ee51,0x663e56c2e56c3b6c,0x507f51c71c70e66c,0xbbce51e67e51e65e,0xc556ce2f1c55bb55,0x665566c551c73e51,0x9b4c65f31c1c5655,0xc6b6b7dd45f79b4c,0x71c1c765f53531c1,0x6b1baa1b73376b0e,0xba6b776b776babab,0xbeb0e50e66c61ba1,0x5572f377355eb9b9,0x1e572f556c550c0c,0x9b1e61e55e9b2e57,0x3f8b8b19f59b3e56,0xe67e51e61e50e8bc,0x9b4c9b4c5601fe51,0x3772c7f6f31e566c,0x5abab51baa1b5335,0xc567e566550e760f,0x5531c73554c9b9b4,0xbab51baa1b51c0e3,0x51c71c5566c6c55a,0x8b8b31c565e5660e,0x2f4d75f33771b1e3,0x36b3d3d4d685f73f,0xf3329f78b8b78b8b,0xf0e727f0e717f785,0x5f3f2f1e3773c7f2,0xcbb0cbb4d7527f7,0xf79b4c9b4c7ad76b,0x3c37f734d7353675,0xcbb1baa1b74d3e73,0xc9b9b4c1c1c0cbb0,0xd1baa1b74d74d774,0x750e74d4d745f77a,0xb0cbb0cbb14f795f,0x791f774c9b9b4c76,0x14f51baa1b714f3c,0xd0cbb0cbb03f4d37,0x5f79b4c9b4c76b7f,0xf0e7373724f63534,0x63530e71baa1b714,0x3d4d3734f395f24f,0x38b8b4d566736b3d,0x8b3374d7703f5573,0x4f3791f733734f8b,0x7f5c57f5c4d647f4,0x1e7ad5cad5c2cac5,0x39f73c3c754fa5f3,0xc57f76cf44fa5f77,0xad776b0cbb0cbb75,0xff2f79b4c9b4c75c,0x336e791f73536795,0x5c57f2e5c1baa1b7,0x75c57f5c57f5c57f,0xd5cad5c2cacac5c7,0x75c775cad5cad5ca,0x73c77f2f49f75cad,0xf7737f73c3c754f7,0x4f3c732e73c3c77c,0x76b3dfb3dfb791f2,0x78bfb8bfb773c3c7,0x567f0e73773767f7,0x61b661c1c66754f5,0xfa5f667d7d4d59f6,0x9f55663b3b556667,0x70e610f77f669f73,0x8b8b553b3b6613f6,0x36b5f33744f35566,0x6b3d3d674d6785f3,0x8b6674d7734d3737,0xe3747f3667d7d8b,0x65565e9c1e9b34f7,0xe8b2e65565e9b0e5,0xb5653e6553e65561,0xe71e3b0e565569e3,0x656561e3b2e65561,0x5654e65513f2e63b,0x510f663b77f4d60e,0xcbb59f34d766775,0x79b4c9b4c76b0cbb,0xd7759f635374d45f,0xe9b1baa1b7330e74,0x5e9b0e565565e9c3,0xe8b29f8b8b2e6556,0xb5654e6554e65560,0xb4c553b3b0cbb0cb,0x773c749f3559b4c9,0xe717f1baa1b63363,0x3b0cbb0cbb1e6550,0x73554c9b9b4c553b,0x1baa1b64d0e36637,0xfe5b665654d773b6,0x561e51e21e91e504,0xe21e61e20e98cf99,0x8cf12e9331e21e93,0xc5f10b3380b10b44,0x6533441120f10b11,0xdf4410b41e24b4b,0x421220010b332fc,0x4b4b7712100140cb,0xbdbdb0b33410b411,0xd0df110b1e41e9f,0xdb1dbfb1e01e91e3,0x71e35e05e91e03e3,0x1e120f9cf10117b7,0xb240070e04411c5f,0x880f2c140b022c10,0xb0b1040b0b810b11,0x10b18810b0b17710,0x110070b440b10b2e,0x6b0b10014040479f,0xb1240b44b4b12b77,0x70b33110]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w2,w3,w1,w31,w508,w75,w395],[w2,w3,w1,w433,w75,w395],[w2,w3,w1,w31,w258,w49,w75,w395],[w50,w2,w3,w1,w31,w321,w75,w395],[w50,w2,w3,w1,w49,w75,w434,w395],[w2,w3,w1,w49,w75,w434,w395],[w509,w2,w3,w1,w49,w75,w395],[w50,w2,w3,w1,w258,w49,w75,w395],[w50,w2,w3,w1,w49,w75,w395,w450],[w50,w2,w3,w1,w321,w75,w395],[w50,w2,w3,w1,w49,w75,w395,w510],[w418,w50,w2,w3,w1,w49,w75,w395],[w2,w3,w87,w1,w85,w49,w75,w395],[w2,w3,w1,w85,w49,w75,w395],[w425,w2,w3,w87,w1,w49,w75,w395],[w2,w3,w87,w1,w49,w75,w307,w395],[w2,w3,w87,w1,w49,w307,w395],[w115,w2,w3,w87,w1,w49,w75,w395],[w2,w3,w87,w1,w31,w321,w75,w395],[w2,w3,w1,w31,w439,w75,w395],[w463,w2,w3,w1,w49,w307,w395],[w2,w3,w1,w31,w49,w409,w75,w395],[w440,w2,w3,w1,w49,w75,w307,w395],[w440,w2,w3,w1,w31,w321,w75,w395],[w381,w2,w1,w31,w49,w75,w395],[w2,w3,w419,w31,w49,w75,w395],[w2,w3,w1,w31,w321,w307,w395],[w381,w2,w1,w49,w75,w307,w395],[w381,w2,w1,w49,w75,w395],[w2,w3,w419,w1,w49,w75,w395],[w2,w3,w419,w49,w75,w307,w395],[w442,w2,w3,w49,w75,w307,w395],[w2,w3,w1,w321,w49,w75,w307,w395],[w2,w3,w1,w321,w49,w307,w395],[w2,w3,w1,w321,w75,w307,w395],[w511,w2,w3,w1,w49,w307,w395],[w86,w2,w3,w1,w75,w307,w395],[w2,w3,w1,w85,w75,w307,w395],[w438,w2,w3,w1,w49,w75,w307,w395],[w2,w3,w445,w1,w49,w75,w395],[w2,w3,w1,w436,w49,w75,w395],[w2,w3,w1,w436,w75,w395],[w115,w2,w3,w1,w321,w49,w75,w395],[w115,w2,w3,w1,w321,w75,w395],[w115,w86,w2,w3,w1,w75,w395],[w265,w2,w3,w1,w31,w321,w395],[w2,w3,w1,w47,w321,w49,w75,w395],[w2,w3,w1,w321,w85,w49,w75,w395],[w438,w2,w3,w1,w31,w321,w75,w395],[w2,w3,w1,w31,w321,w85,w75,w395],[w2,w3,w1,w321,w85,w75,w395],[w420,w2,w3,w1,w31,w321,w75,w395],[w2,w3,w1,w31,w321,w75,w395,w446],[w447,w2,w3,w1,w31,w321,w75,w395],[w512,w2,w1,w31,w75,w395],[w2,w3,w1,w31,w49,w408,w75,w395],[w2,w3,w458,w1,w31,w49,w75,w395],[w2,w3,w1,w31,w437,w49,w75,w395],[w2,w3,w1,w31,w437,w75,w395],[w2,w3,w1,w513,w49,w75,w395],[w50,w2,w3,w1,w85,w75,w395],[w50,w2,w3,w1,w31,w258,w75,w395],[w420,w2,w3,w1,w31,w434,w395],[w420,w2,w3,w1,w31,w258,w75,w395],[w420,w2,w3,w1,w31,w258,w395],[w420,w2,w3,w1,w31,w75,w395,w450],[w420,w50,w2,w3,w1,w93,w75,w395],[w420,w2,w3,w1,w85,w75,w395],[w420,w2,w3,w1,w31,w75,w395,w452],[w440,w420,w2,w3,w1,w31,w75,w395],[w50,w2,w3,w87,w1,w31,w434,w395],[w50,w265,w2,w3,w1,w434,w395],[w50,w426,w2,w3,w1,w75,w395],[w2,w3,w87,w1,w31,w434,w395],[w50,w2,w435,w1,w31,w75,w395],[w50,w2,w3,w419,w31,w75,w395],[w50,w2,w3,w1,w514,w75,w395],[w509,w2,w3,w1,w31,w258,w395],[w2,w435,w1,w31,w75,w395],[w2,w3,w1,w31,w258,w75,w395,w450]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 309) (nx := stop_x_6) (decHints stop_P 1350 [0xcb5bcb77abbbabbb,0x471e0404007b15b,0xbaa1b8440e100404,0x1db1db0bdbfb1e91,0x916e93e3db1db1db,0xe41e31e179f2e17e,0x48187f4004407e33,0x489f82884187f142,0xc114b4b7b17716b0,0x44141164f17c4417,0xb0e823f4b871881,0x411818177182c88,0x4a1f4017b7b3397f,0xfcd97f164f189f41,0x870d5f11b1e04475,0xb885c0e0b14ed71b,0x7b885c4b8f2f50f6,0x1841f440e810e80b,0xf7c0e10b88e5f878,0x85f02f2c0b17c133,0x30b7c2e10b0b4b4b,0xf7c10b43f2e0b113,0xbbabbb02c2004141,0x5bcb5bcb17b77ab,0x2c74f8470e04040e,0xe4001153f11814,0xb10b14b4b1baa1b0,0x70b3e177334453f0,0x6a7f0303f5f48311,0xa33c16f706ff5f13,0x4b1ba3c07a7f1323,0x8894b5b85b98894b,0x3e98998b8b5889c9,0xb868221898989898,0x1e81418477581888,0xe84b4b0e7822181,0x3826f88148400221,0xb88b0f0e94b7b7b3,0x80b0e80b10b99776,0x3f1e884f1e818b7f,0xb0f4b8788b18b996,0xb0b4bacfb0f4b99f,0x4b9914b5c884b5c4,0xf6b0b0bb0f8b4b8b,0xb8b6b11b0f6b88b0,0xf0e98b29fb0fc3f6,0xf0b06f0b8b0b1133,0x6f88b63f818ccfbc,0x7f60f6b0b1718b83,0xb1e1440e1884b4b1,0xb1776b80b73f16f0,0x7812e80b10b81887,0x7b17780b0b144781,0xf17811e8b7f87b88,0x27f70f141f817cbc,0xc810e8110b884b4b,0xccf17b1177883387,0xf1dcf88173f0b144,0x344810b14b4b11a9,0x2c881813e8188773,0x10b63f87b887b177,0x1776b886b178180b,0x484f87b882c87b7b,0x11e8180b880b10b4,0x5f36fecf18787178,0xf1144812e4990e3e,0xe933dbfbdbfb7cfc,0x1e37c11a1f813e43,0xbdbfbdbfbdbfb1e9,0xde93e3db1dbfbdbf,0xa1f1e37c1143f1e4,0xb7c18a1f85e37c11,0x77112c41f1fcf117,0x7ba9f7c117c7c144,0x7716b17c11887c11,0x40e80087117c7b1,0x21814b4b187740cb,0x30f987b30f331484,0xf11b23a0e811487b,0xc0840e8113ae5fb9,0xb5c37f12f6b5c6b5,0x73f110b2c0e7b5c7,0xf3f0df788110b0b1,0x887f441f181187c7,0xb15f0df1ba73f0df,0x2fe5b7ac7fb9f1,0xe0561e51e258851e,0xf48301e286861e29,0x2d5f17b9f0301bec,0xbcb17b77abbbabbb,0x4844242d5f15bcb5,0x11baa1b01b1b0118,0x8eb83f84b8833aa1,0x48aa8a0b0e30e80b,0x85c86b80e3833874,0x8cb848848185c87b,0x78d7f846f8893f18,0x488200844895f61f,0x893f881882b3b880,0x46f1817787af0df1,0x9fcb10e81887bfd8,0xf0126d7f14fc2f8c,0x85c87b85c86b81e7,0xf78f7f846f8cb881,0xa1ba8c9ff7f91fd2,0x281ba3c82f11ba1b,0x882b3b8220880f7c,0x444b4b7711e87181,0x8bc82b83b8580033,0x74480e0687812280,0x222b2b60e5007b17,0x7c6620b1893f808f,0x5b89c85802002001,0xe28823f884b84b5b,0xb4b688b8001df180,0x48584b84b888b8b4,0x477878220e842cb2,0xcb24421882b81418,0x86b8448448778228,0xf0e80b0e8001df7b,0xe5b7787af0df101d,0xb561e51e25882e53,0xe24b4b823f84bde5,0x3a1e286863e21e61,0x1d9f3a21b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w515,w2,w3,w1,w31,w258,w75,w395],[w50,w51,w2,w3,w1,w258,w75,w395],[w50,w2,w3,w87,w1,w31,w258,w395],[w463,w50,w2,w3,w1,w31,w258,w395],[w50,w2,w3,w1,w93,w258,w75,w395],[w86,w50,w2,w3,w1,w258,w75,w395],[w50,w265,w2,w3,w1,w258,w75,w395],[w50,w265,w2,w3,w1,w258,w395],[w50,w2,w3,w1,w31,w258,w395,w510],[w418,w50,w2,w3,w1,w31,w258,w395],[w454,w2,w3,w1,w31,w258,w75,w395],[w84,w2,w3,w1,w31,w258,w75,w395],[w2,w3,w87,w1,w31,w258,w75,w395],[w2,w3,w87,w1,w31,w258,w395],[w463,w2,w3,w1,w31,w258,w395],[w2,w3,w1,w31,w258,w75,w395,w516],[w440,w2,w3,w1,w31,w258,w75,w395],[w2,w3,w1,w31,w258,w371,w75,w395],[w86,w2,w3,w1,w31,w258,w75,w395],[w2,w3,w1,w31,w258,w307,w395],[w265,w2,w3,w1,w31,w258,w395],[w2,w3,w1,w31,w258,w75,w395,w457],[w517,w2,w3,w1,w31,w258,w75,w395],[w2,w3,w1,w31,w258,w395,w510],[w418,w2,w3,w1,w31,w258,w395],[w50,w265,w2,w3,w1,w75,w395,w450],[w50,w2,w3,w1,w31,w453,w75,w395],[w50,w2,w3,w1,w503,w75,w395],[w50,w2,w3,w1,w31,w518,w75,w395],[w50,w431,w2,w3,w1,w75,w395],[w50,w2,w3,w1,w311,w75,w395],[w50,w2,w3,w1,w311,w395],[w2,w3,w87,w445,w1,w31,w75,w395],[w50,w2,w3,w87,w1,w85,w75,w395],[w50,w425,w2,w3,w87,w1,w75,w395],[w50,w2,w3,w87,w1,w93,w75,w395],[w50,w265,w2,w3,w87,w1,w75,w395],[w50,w265,w2,w3,w87,w1,w395],[w50,w472,w2,w1,w31,w75,w395],[w473,w50,w2,w3,w1,w31,w75],[w463,w50,w265,w2,w3,w1,w395],[w50,w84,w2,w3,w1,w93,w75,w395],[w50,w2,w3,w1,w31,w455,w75,w395],[w50,w2,w3,w1,w31,w409,w75,w395],[w440,w50,w265,w2,w3,w1,w75,w395],[w50,w2,w3,w1,w436,w75,w395],[w50,w381,w2,w1,w31,w75,w395],[w50,w442,w2,w3,w31,w75,w395],[w519,w2,w3,w1,w31,w75,w395],[w50,w2,w3,w1,w31,w520,w75,w395],[w2,w3,w1,w31,w520,w75,w395],[w50,w2,w3,w458,w1,w31,w75,w395],[w50,w521,w2,w3,w1,w75,w395],[w2,w37,w87,w1,w31,w75,w395],[w2,w3,w87,w1,w31,w461,w395],[w2,w3,w87,w1,w311,w31,w395],[w2,w3,w1,w311,w307,w395],[w2,w3,w87,w1,w31,w75,w462],[w2,w3,w87,w1,w31,w439,w75,w395],[w51,w2,w3,w87,w1,w85,w75,w395],[w51,w2,w3,w1,w85,w75,w395],[w51,w2,w3,w87,w1,w307,w395],[w51,w381,w2,w1,w75,w395],[w51,w2,w3,w419,w1,w75,w395],[w463,w2,w3,w87,w1,w85,w75,w395],[w463,w2,w3,w1,w85,w75,w395],[w463,w84,w2,w3,w87,w31,w395],[w463,w2,w3,w87,w85,w75,w395],[w454,w2,w3,w87,w1,w31,w75,w395],[w454,w2,w3,w87,w31,w75,w395],[w425,w2,w3,w87,w1,w75,w395],[w2,w3,w522,w87,w1,w85,w75,w395],[w2,w3,w522,w1,w85,w75,w395],[w84,w2,w3,w522,w87,w1,w31,w395],[w420,w2,w3,w87,w1,w85,w75,w395],[w425,w2,w3,w87,w1,w85,w75,w395],[w425,w2,w3,w1,w85,w75,w395],[w2,w3,w1,w31,w85,w75,w395,w422],[w423,w2,w3,w1,w31,w85,w75,w395],[w2,w3,w87,w1,w93,w85,w75,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 309) (nx := stop_x_6) (decHints stop_P 1260 [0x501df18f41e9f886,0x601df020e8048288,0x8408121197f41802,0xf22f4488181887b8,0x232e8233444b4b03,0x80f4f9f1418032f,0xfdfd0e10084146f1,0x828f117b7b24f11f,0x38f1af08cb100af8,0xf117b6b10e0f9f10,0x770077170b18880,0x3641c01df3003730,0x8012afa1b73138f6,0xb7786b1087f41884,0x80b443af87b884b4,0x1878338f01df8844,0x78148cb148811e81,0x31480e4814b4b187,0x9f1b81011df1ba73,0x8156f7b116b0e7ad,0xb77fd1714af1b1b8,0x11b81b71b88738f7,0xf1b2af0e771f76b1,0x81311df771b7011d,0xa311df10d9f71b23,0x3887cb3440e388ba,0x881321b85af3443e,0x1e9fbdbdb0b44884,0xb1e41e3e9f110b44,0x18f1e144993318f0,0xb1dbfb501df3e10b,0xb1e3443e01e933d,0xe10b0e43e9fbdbdb,0xbfb1e01e91e348f1,0x5e05e91e03e3db1d,0x892f021466f221e3,0x410428f08f01866f,0x40243f24080af141,0x201010040e2400b0,0x404114292f42b2b0,0x4b4b34f21f100140,0x559c5b4b4b5b3311,0xb8b612210e04b9c,0xa14b8b1e04b8b8b6,0xb2bebadcdca776a6,0x10e0112210e01eb2,0x330b14b4b1142421,0x71000e12b2b02020,0x6323810047c170b7,0x82f6311b0b0c01df,0x37058f18158f8436,0x7f1e41e9fbdbdbfb,0xb00443e3601df11e,0xf98999c8585b84b5,0x88b83af180e288a2,0x880e9898b8b4b4b6,0x1770044872200850,0x5b5bcbbbababbb7b,0xa1b180e1b1e818cb,0xabbbabbb042771ba,0x404045bcb5bcb77,0x481baa1b81b1b104,0xbaa020204856f242,0x4480083382283382,0xcc7d0db9cdb9c1e3,0x911df4015b95b97d,0x3cccc300441176f1,0x65501e511cc00100,0xf1b11df4024b94b9,0x103663004411c11d,0xdbfbdbfb12600200,0x40e0117b4b94b977,0x37734411b3f1a3f,0xdbfb1e911210e010,0xdb1db1db1db1db0b,0x2e11e986f1ce93e3,0xe30e41e31e1021df,0x14b94b977dcadca5,0x44116af1121df40,0x4174f1101003aa30,0xf2dac00321df2c20,0x3fb11df74f2c911d,0xc6b0e1413c121dfa,0x1176f7b112d6b11a,0x11df0e10b1882c7b,0x7116af711b3f0e1c,0x81814b4b776b0b3c,0xf321df2e14470b11,0x4b771179f110b153,0xa2fbe93317c1e14b,0xe97e4b3e986f14e9,0xe1d0f0b0bfb1e4b1,0xb8b0b8b1e13e8b1,0x1df1e10b12c0b6e1,0x114b4b776b0b1102,0x96f10b10b70b1144,0x12c17b17b16b16b1,0x1e10e7170e174f88,0x50121e020b17710b,0x77112c2c166196f6,0x40868f177196f11,0x2cb0494f147af80f,0xf418af477f9f2014,0xfb112c2c0e177194,0x114b94b977dbfbdb,0x8af87c0e1377317c,0x7716b6b140ba21df,0xb21df17af117b7b1,0xf480f7170e1c21df,0xa3f0b128f0117c94,0x17b16b16b17c10b1,0xe18112c166f1817b,0xdbfbdbfb7171b3f0,0xb0e141414b94b977,0x181377310b0e4110,0xa4f318811b4a6a68,0xb8af78f41841f1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w2,w3,w87,w1,w85,w75,w307,w395],[w2,w3,w87,w1,w85,w307,w395],[w115,w2,w3,w87,w1,w85,w75,w395],[w265,w2,w3,w87,w1,w85,w75,w395],[w265,w2,w3,w87,w1,w85,w395],[w2,w3,w87,w1,w85,w75,w395,w523],[w524,w2,w3,w87,w1,w85,w75,w395],[w84,w2,w3,w87,w1,w85,w75,w395],[w84,w2,w3,w87,w1,w85,w395],[w84,w2,w3,w1,w85,w75,w395],[w2,w3,w87,w1,w85,w75,w395,w422],[w2,w3,w1,w85,w75,w395,w422],[w423,w2,w3,w87,w1,w85,w75,w395],[w423,w2,w3,w1,w85,w75,w395],[w2,w3,w87,w419,w1,w85,w75,w395],[w509,w2,w3,w87,w1,w85,w75,w395],[w2,w3,w87,w1,w85,w75,w211,w395],[w2,w3,w87,w1,w85,w211,w395],[w2,w3,w87,w85,w75,w211,w395],[w2,w3,w87,w1,w85,w75,w395,w516],[w440,w2,w3,w87,w1,w85,w75,w395],[w2,w3,w87,w1,w321,w85,w75,w395],[w86,w2,w3,w87,w1,w85,w75,w395],[w86,w2,w3,w87,w1,w85,w395],[w2,w3,w87,w1,w85,w75,w395,w525],[w471,w2,w3,w87,w1,w85,w75,w395],[w2,w3,w87,w1,w85,w75,w395,w510],[w418,w2,w3,w87,w1,w85,w75,w395],[w440,w2,w3,w1,w31,w85,w75,w395],[w2,w3,w1,w93,w85,w75,w395],[w115,w2,w3,w1,w85,w75,w395],[w265,w2,w3,w1,w85,w75,w395],[w2,w3,w1,w85,w75,w395,w523],[w524,w2,w3,w1,w85,w75,w395],[w471,w2,w3,w1,w31,w85,w75,w395],[w2,w3,w419,w1,w85,w75,w395],[w509,w2,w3,w1,w85,w75,w395],[w2,w3,w1,w85,w75,w211,w395],[w2,w3,w1,w85,w75,w395,w516],[w440,w2,w3,w1,w85,w75,w395],[w86,w2,w3,w1,w85,w75,w395],[w2,w3,w1,w85,w75,w395,w525],[w471,w2,w3,w1,w85,w75,w395],[w2,w3,w1,w85,w75,w395,w510],[w418,w2,w3,w1,w85,w75,w395],[w420,w2,w3,w87,w1,w31,w258,w395],[w420,w425,w2,w3,w87,w1,w75,w395],[w420,w425,w2,w3,w1,w75,w395],[w420,w2,w3,w1,w31,w75,w395,w422],[w423,w420,w2,w3,w1,w31,w75,w395],[w425,w84,w2,w3,w87,w1,w31,w395],[w425,w2,w3,w87,w1,w307,w395],[w265,w425,w2,w3,w87,w1,w395],[w425,w2,w3,w87,w445,w1,w75,w395],[w425,w2,w3,w87,w1,w311,w395],[w425,w526,w2,w3,w87,w1,w75,w395],[w527,w425,w2,w3,w87,w1,w75,w395],[w425,w8,w2,w3,w87,w1,w75,w395],[w9,w425,w2,w3,w87,w1,w75,w395],[w407,w425,w2,w3,w87,w1,w75,w395],[w425,w84,w2,w3,w87,w1,w75,w395],[w425,w84,w2,w3,w87,w1,w395],[w425,w84,w2,w3,w1,w75,w395],[w425,w2,w3,w87,w1,w75,w395,w422],[w425,w2,w3,w1,w75,w395,w422],[w423,w425,w2,w3,w87,w1,w75,w395],[w423,w425,w2,w3,w1,w75,w395],[w425,w2,w3,w87,w1,w211,w395],[w425,w2,w3,w87,w1,w75,w395,w516],[w440,w425,w2,w3,w87,w1,w75,w395],[w2,w3,w87,w1,w31,w371,w75,w395],[w84,w2,w3,w87,w1,w93,w31,w395],[w115,w84,w2,w3,w87,w1,w31,w395],[w84,w2,w3,w87,w1,w31,w395,w510],[w418,w84,w2,w3,w87,w1,w31,w395],[w2,w3,w87,w1,w31,w371,w395],[w84,w2,w3,w87,w1,w31,w395,w422],[w423,w84,w2,w3,w87,w1,w31,w395],[w524,w84,w2,w3,w87,w1,w31,w395],[w2,w3,w87,w1,w31,w211,w395,w422]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 309) (nx := stop_x_6) (decHints stop_P 1197 [0x2f0b1031df49af2c,0x41e10b0b7b7b44f4,0xb77231df0b131df,0xe18187c0b43e0b1,0x110bb3fa3f122140,0x7fc0f10b0b210b0b,0xb771e12b2b7b7b4,0x331df13c16788742,0xb0e14531df431df,0x52f1e0b2c2c0b96f,0x96f760df760dfa5f,0xb6b0b9d9d0b7c0b,0xb880e15c0b7b0b5c,0xf70b831df0b2c0b0,0xb760df760df54fb2,0xc779d9d0b0b10b10,0xb5c6b5c3c3c7aaf3,0x1df3c777b5c7b5c6,0xb31df3c0b10b3ca3,0xb13cc31df3c8183c,0xf77baf0e7aaf3c10,0x7b5c5c6b6b5c3caa,0x1dfe31df31e75c7b,0x770e3caaf041dff3,0x6f2c141df0e0b0e1,0x88f2cac2d0b108f6,0xaf441df0b1341df1,0xff3f0b0b641df3cc,0x1df1e10b0b7b7b39,0xf3e0b77841df0b74,0xb1e177110b0b941d,0x177b41df1a41df10,0xc41df713c3c7373e,0xb113ca31df37baf,0x7c0b68f0e10b178f,0xf25f1e0bb3fa3f0b,0xdf0be41dfd41df6c,0x51df0b7c0b68ff41,0x3c3c770b0b151df0,0x1df7251df431df71,0x70b73c351df33cb3,0x18817c31df304f0e,0xa0b0b677a4f1323a,0x17b7b17716b6b11b,0xdf12217af0b14b4b,0xb16b144717188451,0xf166f10b17b17b16,0x10b1440e71718841,0x8118818181818188,0x181818cb84884818,0x84810b227b14b877,0xe0b78877880e7174,0x1b1b81b81b80b880,0xb16b18118871b0e8,0x551df10b17b17b16,0xf0e1daf0e1651df1,0x1b18811b1b7788ea,0x6b0b0b5c8a88faf1,0xb0b5c49ff6f6b0b,0xf0b70b112c11887b,0x1df0b0e1880b0b98,0xb886b86b80b73fb5,0x80b82c7b88c51df7,0x81880e787893f10e,0x77ac16b112d16b81,0x1df17b112c17b7b1,0xb70b10b0e10b11d5,0x10bf181820f10b10,0x1f51df7113c71171,0xad0b6b0b0b5c3c3c,0x70b70e0b7b0b0b5c,0xb3c10b13c8182e0b,0xc7b7b5c5c6b6b5c0,0x61df3c78898f775,0x31df261df1161df1,0xad3c3c0b0b041dff,0xb70b0b1e7b51dfad,0x5c86b8361df3c0b0,0x841f0e81185c87b8,0xdf7b87cf3cf78a6f,0x80b0b80b661df561,0xc3c861df761df10e,0xe0b7b885c6b885c3,0x8961df1e8780b880,0xb5c5c6b6b5c83c18,0x7f0e710b98f5c7b7,0xb61df1daf1a61dfc,0x3c3c88d61dfc61df,0x117b6b116b0e7887,0x818e61df0b113c7b,0x75c76b75c171e171,0x788c7f70b0b3c77b,0x1df0e762f76b110e,0x61df8028f1711736,0x1df80af14a21df8f,0xfbdbdbfbc21df107,0x731f61df1194b4b9,0xb46a31af3c771137,0xb4f6a38f3c82f181,0xb0b10b7c271df40,0x4b977dbfbdbfb0e1,0xc137731a8f1e14b9,0x2b17c1147c414117,0x4b77fbfb92f20b11,0xe1471df66f77114b,0xdf1b3fa3f117b7c0,0x977dbfbdbfb11471,0xe1377317c114b94b,0x571df6bdb5cac7c0,0xbfb5cdb960dffb6b,0x1db1dbfb5c960df6,0xdfb0b6bfbdb571df,0xbdbfbdbfb5c3dfb3,0x10b0b7ca8f1e10b6,0x5f960df960df1141,0x2bf1bf117b7b67f5,0xb9fbdbdbfb0e1414,0x16b377317c1194b4,0x1bf3c71e17c7b177,0xfb0e74741e733bf7,0x1bf74b94b9dbfbdb,0x3730e73131971df7,0x2bf3c4bf733c3bf7,0xbdbdbfb3c73c73bf,0xf7b71df7794b4b9f,0xdf1e10b12bf3e73b,0x17b7b77116b6bc71,0xc77e71df1d71df1e,0xc4bf1313770b0e17,0xb12844183971df3,0x4f94f0e080f4280f,0x1b6006121b0b7c4b,0x17b7b59f65f7272f,0xa3e0b4f2271df0b0,0xf6af71df0b661bf6,0xc4f181df0081df2b,0x481df381df71b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w2,w3,w87,w1,w31,w307,w395,w422],[w265,w2,w3,w87,w1,w31,w395,w422],[w528,w2,w3,w87,w1,w31,w75,w395],[w2,w3,w87,w1,w31,w448,w75,w395],[w2,w3,w87,w1,w448,w75,w395],[w2,w3,w87,w1,w487,w75,w395],[w2,w3,w87,w1,w31,w409,w75,w395],[w2,w3,w87,w1,w31,w409,w395],[w423,w2,w3,w87,w1,w31,w211,w395],[w423,w2,w3,w87,w1,w31,w307,w395],[w423,w265,w2,w3,w87,w1,w31,w395],[w472,w2,w87,w1,w31,w75,w395],[w401,w2,w3,w87,w1,w31,w75,w395],[w401,w2,w3,w1,w31,w75,w395],[w2,w3,w87,w1,w212,w75,w395],[w426,w2,w3,w87,w1,w75,w395],[w473,w2,w3,w87,w1,w31,w75],[w401,w2,w3,w87,w1,w31,w395],[w401,w2,w3,w1,w31,w395],[w426,w2,w3,w87,w1,w31,w395],[w426,w2,w3,w87,w1,w395],[w401,w2,w3,w87,w31,w75,w395],[w401,w2,w3,w31,w75,w395],[w529,w2,w3,w87,w1,w31,w75,w395],[w2,w3,w87,w1,w31,w503,w75,w395],[w2,w3,w87,w1,w31,w474,w395],[w440,w2,w3,w87,w1,w31,w307,w395],[w440,w265,w2,w3,w87,w1,w31,w395],[w2,w3,w87,w31,w143,w75,w395],[w381,w2,w87,w1,w31,w75,w395],[w396,w2,w3,w87,w1,w31,w75,w395],[w396,w2,w3,w1,w31,w75,w395],[w265,w2,w3,w87,w1,w307,w395],[w381,w2,w87,w1,w31,w307,w395],[w396,w2,w3,w87,w1,w31,w307,w395],[w396,w2,w3,w87,w1,w31,w395],[w396,w2,w3,w1,w31,w307,w395],[w2,w3,w87,w1,w530,w31,w75,w395],[w2,w3,w1,w530,w31,w75,w395],[w115,w265,w2,w3,w87,w1,w395],[w2,w3,w87,w489,w1,w31,w75,w395],[w2,w3,w489,w1,w31,w75,w395],[w2,w3,w465,w87,w1,w31,w75,w395],[w2,w3,w465,w1,w31,w75,w395],[w2,w3,w87,w478,w1,w31,w75,w395],[w2,w3,w87,w1,w31,w466,w395],[w2,w3,w87,w1,w31,w467,w395],[w477,w2,w3,w87,w1,w31,w75,w395],[w472,w531,w1,w31,w75,w395],[w531,w3,w1,w212,w75,w395],[w426,w531,w3,w1,w75,w395],[w531,w3,w1,w31,w75,w532],[w472,w533,w1,w31,w75,w395],[w533,w3,w1,w212,w75,w395],[w426,w533,w3,w1,w75,w395],[w472,w2,w1,w212,w75,w395],[w426,w472,w2,w1,w75,w395],[w472,w2,w1,w31,w75,w532],[w473,w472,w2,w1,w31,w75],[w440,w472,w2,w1,w31,w75,w395],[w463,w426,w2,w3,w1,w395],[w440,w426,w2,w3,w1,w75,w395],[w473,w2,w3,w1,w212,w75],[w426,w2,w3,w1,w75,w532],[w473,w426,w2,w3,w1,w75],[w463,w401,w2,w3,w1,w31,w395],[w463,w2,w3,w1,w31,w371,w395],[w440,w463,w84,w2,w3,w31,w395],[w84,w401,w2,w3,w31,w75,w395],[w463,w2,w3,w1,w31,w409,w395],[w2,w3,w1,w31,w371,w75,w395,w470],[w84,w2,w3,w1,w93,w371,w75,w395],[w440,w2,w3,w1,w31,w371,w75,w395],[w2,w3,w1,w93,w371,w75,w395],[w265,w2,w3,w1,w371,w75,w395],[w534,w2,w3,w1,w31,w371,w75,w395],[w454,w84,w2,w3,w1,w31,w75,w395],[w454,w84,w2,w3,w31,w75,w395],[w84,w381,w2,w1,w31,w75,w395],[w84,w396,w2,w3,w1,w31,w75,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 309) (nx := stop_x_6) (decHints stop_P 1869 [0x41b683773581df7,0xb0b41b867887781,0xdeb3c3cdcadca0b2,0x182c82c3c77adeba,0xb770b7aa70b0b47,0x4b94b977dcadca0e,0x71df44112c12c411,0x11f71df0e13aa31f,0xe606a0a1b7f31df,0xaf66cccc10f10faa,0x4bf82f041dfa4fb,0xf6010faa0d0acba,0x7681df10b60b0b01,0xf10b63881df781df,0xb630b1a81df7981d,0x22b02b5b2b5b7710,0x88f4b0265501e52b,0xe6004b4b11d51df1,0xcaf1020126002001,0xabbb0201341df200,0x2e02cb5b5bcbbbab,0x40bf8b81df844102,0x22550051baa1b5e0,0x12b222b2b002b655,0x106060020e020010,0xb965501e52626122,0x20f1441df4024b94,0x200103663004411,0x10bfcaf80e181260,0x2b655222e5122110,0xe01e60e022b222e,0x2606a6a562626022,0x22b01e2bdcadca6,0x1e1f51df1641df1,0xf0e020012020e010,0x1df0bd81df0bc81d,0xbc69f4cf53b53b94,0xb741df1022bbc2b,0x1df1d71df0b841df,0x3b6781df381df6e7,0x11e0bc2b2bbc3b55,0x61f81df0b0be81df,0x2b5bc6191df091df,0x3be2f5650b511e05,0x2b610b2b11e0577f,0xe00b1610b65e06bc,0xb2b12b2b7750b511,0xb61e010b0b10210,0x10b12b10b1550b61,0x1e01941df0bc71df,0x3b53b52b5bc60b16,0xc513f3b09f561e05,0xb61e02b2bbc2b2bb,0x1df481df60206bc2,0x2200291df13e0688,0xf1a41df11e2b62e5,0xb1e51e6001e1b41d,0x22001391df1e11e2,0xe1561e51e25e51e6,0x1e21e61e21e61e21,0x11b36380b3804838,0x2b2b6522aa0b20b6,0xf11161df1c41df22,0xb30e21200aa2491d,0x330b1033591df210,0x144178f417b0e730,0x5b2b5201100770e0,0xaf92262e52b295b9,0xf1e620b991884f89,0x91df21220b0e2133,0x1df21031df220146,0x5b5bcbbbababbb79,0x20407c04414004cb,0x65251baa1b0b4f44,0x62212e2b4f17c2b2,0xb652110b1140b414,0xf22691df22b224b4,0xb4b2b520b332791d,0xdf9910b9226522b4,0xb210b66991df2891,0xa91df0b1691df210,0x22791df10b2891df,0x5cf3b3b07c0a8f00,0xb131df222b2bb5f,0xf581dfa8f0b231df,0x41444b4b7c7ca81d,0x226525332b4f40b4,0x2120b10b991df22b,0xbbb0b022c10b4262,0x25bcb5bcb65abbba,0x182c80b42210b424,0xb10e21baa1b04404,0x147c41492f20b222,0x66224b4b60e517c1,0xbbb022c181df13c4,0x25bcb5bcb77abbba,0x101b182c83c1b244,0x11baa1b0b91df0e4,0xdf62c1470e1181df,0xabbbc4f1331dfc91,0x115bcb5bcb77abbb,0x1b1b182c8331df1b,0xe1c4f11baa1b15bf,0xc91df24551df2440,0x224b94b965dcadca,0xdf4411daf1431df4,0xadca12003aa32e91,0x1df4664b94b977dc,0x100e401411eaf153,0xdf201b1201103aa3,0xe21e9c1e01e51351,0x1e51e21e51e01e61,0xe51e21e61e29e056,0x561e51e21e51e01,0xe29e01e61e21e11e,0x1e01e11e51e21e61,0x51e21e01e51e61e2,0x1e62b2e21e0561e,0xe21e51e01e51e27e,0xb2e21e11e0561e51,0x1e21e61e2be01e62,0x1e61e21e11e01e5,0xe00e56551e21e51e,0xe51e21e61e25e022,0xe56551e21e51e01,0x2e01e61e21edb1e0,0x1e51e21e61e25e02,0x1e51e61e21e01e1,0xe21e00e56551e21e,0x1e51e27e01e62b2,0x51e01e61e21e4b1e,0x1e29e0561e51e21e,0x21e01e51e11e21e6,0xe22b21e01e51e61e,0x561e51e21e01e61,0x21e9b1e01e51e27e,0xe51e21e51e01e61e,0x61e21e61e29e0561,0x1e21e61e01e5651e,0x51e01e21e11e01e5,0xb1e21e022e01e21e,0xb069c559c5b9b9b5,0x660062264b0b0b4,0x7e20e60b0e06068b,0xe11e51e20200e22b,0x1e51e01e51e61e01,0xb81181e01e61e056,0x606bc2b2bbc3b553,0x600cc0e60b600622,0x1e01e61e565660e0,0x21e51e01e51e21e6,0x22e01e21e11e01e,0xe21e01e11e51e21e,0x1e51e21e01e51e61,0x7e01e62b2e21e056,0xe01e61e5651e61e2,0x1e21e01e11e51e21,0xb2e21e01e21e01e5,0x22b22b252525e02,0xdf1120e062621212,0x17b60650a1df1f91,0xe60072e0771e101,0x660e070e6cc060e0,0x2b02b050502060b,0x1a1df1606020101,0x710f66ccaa62651e,0xb0b0066aa370df66,0x7c04001b4a6a6810,0xb4b77a1b70638418,0x88a9f2a1df144004,0x7718cb0440800844,0x7484810b447b14b8,0x94f018a3a1df11b1,0xb711e7194f440011,0xb8991221e55b995,0x2b2b51e620b963f8,0x60e210e20b10b652,0x1b4f7c1242]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w84,w2,w3,w445,w1,w31,w75,w395],[w84,w488,w2,w3,w1,w31,w75,w395],[w488,w2,w3,w1,w31,w75,w395],[w84,w2,w3,w478,w1,w31,w75,w395],[w84,w2,w3,w1,w31,w466,w395],[w84,w2,w3,w1,w31,w467,w395],[w84,w2,w3,w1,w535,w31,w75,w395],[w84,w2,w3,w458,w1,w31,w75,w395],[w381,w2,w1,w31,w75,w395,w516],[w2,w3,w419,w31,w75,w395,w516],[w2,w3,w1,w31,w455,w307,w395],[w2,w3,w1,w31,w75,w536,w395],[w537,w2,w3,w1,w31,w75,w395],[w265,w529,w2,w3,w1,w75,w395],[w265,w2,w3,w1,w31,w455,w395],[w529,w2,w3,w1,w538,w31,w75,w395],[w2,w3,w1,w538,w31,w75,w395],[w2,w3,w1,w31,w455,w75,w539,w395],[w2,w3,w1,w31,w75,w539,w395],[w537,w2,w3,w1,w31,w455,w75,w395],[w2,w3,w1,w503,w75,w307,w395],[w2,w3,w1,w460,w31,w503,w75,w395],[w2,w3,w1,w460,w31,w75,w395],[w416,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w31,w409,w75,w504,w395],[w2,w3,w1,w31,w75,w504,w395],[w416,w2,w3,w1,w31,w409,w75,w395],[w2,w3,w1,w31,w409,w307,w395],[w265,w2,w3,w1,w31,w409,w395],[w2,w3,w1,w31,w75,w496,w395],[w440,w381,w2,w1,w31,w75,w395],[w440,w2,w3,w419,w1,w31,w75,w395],[w440,w2,w3,w419,w31,w75,w395],[w440,w442,w2,w3,w31,w75,w395],[w2,w3,w1,w143,w75,w307,w395],[w420,w454,w2,w3,w1,w31,w75,w395],[w381,w2,w1,w93,w75,w395],[w2,w3,w419,w1,w93,w75,w395],[w540,w2,w3,w1,w75,w395],[w381,w2,w419,w1,w31,w75,w395],[w442,w381,w2,w1,w31,w75,w395],[w265,w381,w2,w1,w75,w395],[w381,w443,w1,w31,w75,w395],[w381,w444,w1,w31,w75,w395],[w265,w2,w3,w419,w1,w75,w395],[w480,w2,w3,w419,w1,w31,w75,w395],[w265,w2,w3,w445,w1,w75,w395],[w541,w2,w1,w31,w75,w395],[w2,w3,w505,w1,w31,w75,w395],[w2,w3,w465,w478,w1,w31,w75,w395],[w499,w2,w3,w478,w1,w31,w75,w395],[w499,w2,w3,w1,w31,w75,w395],[w2,w3,w502,w1,w31,w75,w395],[w2,w3,w502,w1,w31,w466,w395],[w506,w2,w3,w1,w31,w466,w395],[w2,w3,w465,w1,w31,w467,w395],[w498,w2,w3,w1,w31,w467,w395],[w2,w3,w458,w1,w31,w542,w75,w395],[w2,w3,w1,w31,w542,w75,w395],[w519,w2,w3,w458,w1,w31,w75,w395],[w2,w3,w1,w31,w543,w75,w395],[w544,w2,w1,w31,w75,w395],[w449,w2,w1,w31,w75,w395],[w2,w3,w545,w1,w31,w75,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 309) (nx := stop_x_6) (decHints stop_P 1478 [0xf2081df42017c422,0x5b5bcbbbababbbc4,0xe4111b001b4004cb,0x1771baa1b14a1df0,0xca2c4f1e1081df7b,0x41142294b4b9adcd,0xf2b2653aa325a1df,0x4b4b9adcdca26a1d,0x1c4f0e4114114669,0x20e1c4f2b1773aa3,0xb5b9b9b2021b021b,0xb0b59c59c669b5b9,0x262689892e60b660,0x61b1b0b0b55660b6,0xb4b66aa0b622881e,0x220b0b66eb6eb4,0x226770df60b440b6,0x5bcb66abbbabbbaa,0xb61b21b20b0b5bcb,0xbaa1b40408484660,0xb5b5bcbbbababbb1,0xbaa1b70e811b1b8c,0xb8aa20e020b0b771,0x382284484b1e300e,0xaa330b30b0b8b8b3,0x7aa404046600ebeb,0xb210b0b4b4bcc0b7,0x80388223740b40b0,0xcb5bcb77abbbabbb,0x4004870df704045b,0x640b87881baa1b88,0xb5bcb77abbbabbb0,0x870b0b02020b85bc,0xf41baa1b4040870e,0x888b8b33aa78870d,0xe80e0b447a1df88b,0x3a383e38aa8a8871,0xcb77abbbabbb0e82,0xaf746467ad5bcb5b,0x470ea870df40b0b5,0xabbb87781baa1b88,0x1bcb5b5bcbbbab,0x78771b001b70e81b,0xf87780b0b80b45f7,0x7abbbabbba648a1d,0xb85bcb5bcb45f0e,0x1b4a4a0e8703030e,0xa1df78870df41baa,0xdf6cc664b4b66aa9,0x46ba1df337f5faa1,0x26770df679a1df47,0xa466782fcccc1ea2,0x74b4bcccc77aa4a4,0x234748a1df43358f,0xbcbcc0e6abbbabbb,0x1b01b6591df5bcb5,0x1b4a4a60b84840,0x9c559c5b9b9b5b1b,0x98b87a1df8d3f966,0xbaa1df6d3f0e2669,0xb68b06f669b9b60,0xb1b21ba0e60b1e6,0x716f1ba3cba1df21,0x1df1b21b21b5560b,0x60bda1df226788ca,0x61b60b1b7b51df0e,0x2e022885501e60b6,0x30e60bcc0e61b01b,0xb1144ea1df10e93,0xf10b813311fa1df1,0xb2e587af10441120,0x91e51e61e21e92e4,0xa1df99561e51e21e,0x1e92921e61e20e9e,0x10b224b4b60e51e2,0x1fa1df10b441120f,0x1e11e91e52166221,0x31e21e51e91e31e4,0xe31e21e91e21e93e,0xb2b95b95b2b51e21,0x1884f80b92264e52,0x6221880b1e61e299,0x91221e55b995b226,0x620b2e2963f80b89,0xf80b60e521e2b51e,0x60e21660e20b18b7,0x63f8118585899182,0xb4b2b2e568682921,0xe51e61e24b22b4b2,0x2691df2561e51e21,0xb55b5b1e2621e61e,0x99f4b4b59bde5de5,0x9b3e51e9b1e50e4b,0x3b2e5b55b5b1e51e,0x5b5b31f0e5b31f5b,0xc1e4b1e9c9b5e5b5,0x1df9b9c9b9b9c559,0xe4bacf4b4b1e9b0b,0x54b4b1e9b2b552b0,0x41459b52e9b2b4b5,0xb60e52110b0e140b,0x20b4240b222b24b4,0x1df210b61b20e61e,0xc1e17c0e16a98fba,0x2f44929933254417,0x2fe5b32e292f0e29,0x3e9b1e9c1e4b1e00,0xbabbb5e9b1e4b9e0,0x4405bcb5bcb77abb,0xb004182c81b1df40,0x551df1211001baa1,0xababbb15bf25bf14,0x44004cb5b5bcbbb,0xb1771baa1b15bf40,0x5abbbabbb1c91df7,0xb1df4225bcb5bcb6,0xa1df0e4204182c82,0x6a1df0e21baa1b06,0x4b94b965dcadca12,0x4411daf13b1df422,0x126bf0e23aa326bf,0x142294b4b9adcdca,0xf2b2653aa326bf41,0x4b977dcadca0e26b,0x1eaf15b1df4114b9,0xbf0e13aa317bf441,0x194b4b9adcdca117,0x1773aa317bf41141,0xbbabbb481e17bf7b,0x815bcb5bcb1877ab,0x1b02208110e84242,0xabbb1856f2141baa,0x5bcb5bcb77abbb,0xaa1b8221810e0404,0x61e4b1e002fe5b1b,0x9c06fe5b9e69e07e,0x3f84b7e64b884b1e,0x68668687e64b4b88,0xcb66abbbabbb1e68,0xb0ea0b4885bcb5b,0xb880b1baa1b64464,0x660]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 464 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w3,w1,w31,w49,w75,w395,w387],[w50,w3,w1,w31,w75,w395,w387],[w3,w87,w1,w31,w75,w395,w387],[w3,w1,w31,w75,w211,w395,w387],[w463,w3,w1,w31,w75,w395,w387],[w84,w3,w1,w31,w75,w395,w387],[w3,w1,w31,w75,w307,w395,w387],[w265,w3,w1,w31,w75,w395,w387],[w418,w3,w1,w31,w75,w387],[w407,w3,w1,w31,w49,w75,w395],[w407,w50,w3,w1,w31,w75,w395],[w407,w3,w87,w1,w31,w75,w395],[w407,w3,w1,w31,w75,w211,w395],[w407,w463,w3,w1,w31,w75,w395],[w407,w84,w3,w1,w31,w75,w395],[w407,w3,w1,w31,w75,w307,w395],[w407,w265,w3,w1,w31,w75,w395],[w2,w3,w1,w31,w75,w428,w395],[w507,w2,w3,w1,w31,w75,w395],[w2,w3,w48,w1,w49,w75,w395],[w2,w3,w48,w87,w1,w31,w75,w395],[w84,w2,w3,w48,w1,w31,w75,w395],[w265,w2,w3,w48,w1,w75,w395],[w50,w2,w3,w1,w31,w49,w75,w395],[w50,w2,w3,w1,w49,w75,w395],[w2,w3,w87,w1,w31,w49,w75,w395],[w463,w2,w3,w1,w31,w49,w75,w395],[w440,w2,w3,w1,w31,w49,w75,w395],[w2,w3,w1,w31,w49,w75,w307,w395],[w2,w3,w1,w49,w75,w307,w395],[w115,w2,w3,w1,w49,w75,w395],[w265,w2,w3,w1,w31,w49,w75,w395],[w2,w3,w1,w31,w321,w49,w75,w395],[w2,w3,w1,w31,w321,w75,w395],[w2,w3,w1,w31,w75,w546,w395],[w511,w2,w3,w1,w31,w49,w75,w395],[w511,w2,w3,w1,w31,w75,w395],[w86,w2,w3,w1,w31,w75,w395],[w438,w2,w3,w1,w31,w49,w75,w395],[w2,w3,w1,w31,w49,w75,w395,w510],[w418,w2,w3,w1,w31,w49,w75,w395],[w420,w50,w2,w3,w1,w31,w75,w395],[w420,w2,w3,w1,w31,w75,w395],[w50,w2,w3,w1,w31,w75,w434,w395],[w2,w3,w1,w31,w75,w434,w395],[w509,w50,w2,w3,w1,w31,w75,w395],[w509,w2,w3,w1,w31,w75,w395],[w50,w2,w3,w1,w31,w258,w75,w395],[w2,w3,w1,w31,w258,w75,w395],[w50,w2,w3,w1,w31,w75,w395,w450],[w515,w50,w2,w3,w1,w31,w75,w395],[w50,w51,w2,w3,w1,w75,w395],[w50,w2,w3,w87,w1,w31,w75,w395],[w50,w2,w3,w1,w31,w75,w211,w395],[w463,w50,w2,w3,w1,w31,w75,w395],[w50,w84,w2,w3,w1,w31,w75,w395],[w50,w2,w3,w1,w31,w75,w395,w516],[w440,w50,w2,w3,w1,w31,w75,w395],[w50,w2,w3,w1,w93,w75,w395],[w50,w2,w3,w1,w31,w75,w307,w395],[w50,w265,w2,w3,w1,w31,w75,w395],[w50,w265,w2,w3,w1,w75,w395],[w50,w2,w3,w1,w31,w75,w395,w510],[w418,w50,w2,w3,w1,w31,w75,w395],[w2,w37,w1,w31,w75,w395],[w2,w3,w1,w31,w75,w461,w395],[w2,w3,w1,w31,w461,w395],[w2,w3,w1,w311,w31,w75,w395],[w2,w3,w1,w311,w31,w395],[w2,w3,w1,w31,w75,w462],[w51,w2,w3,w87,w1,w31,w75,w395],[w51,w2,w3,w1,w75,w307,w395],[w463,w2,w3,w87,w1,w31,w75,w395],[w463,w2,w3,w87,w31,w75,w395],[w2,w3,w522,w87,w1,w31,w75,w395],[w2,w3,w87,w1,w31,w85,w75,w395],[w2,w3,w87,w1,w85,w75,w395],[w2,w3,w1,w31,w85,w75,w395],[w2,w3,w1,w85,w75,w395],[w420,w2,w3,w87,w1,w31,w75,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 464) (nx := stop_x_7) (decHints stop_P 5722 [0xa20df338b1c1cd0f,0x4c1c9b1c4cd0f0e3,0x338bd0f8bd0f9b8b,0xa20dfd0f0e3a20df,0xe3cd1e390f8bdbdb,0xbdb1c1e31c71ced2,0xf9e350f33cd331cd,0xf1c5751cc3f02f90,0xb90f1c1b2e31b360,0xf1e390f1cabdbabd,0x90f7dbdb90f6b370,0x8b9b8b4cd0f90f33,0x12f3cd1e34cd0f9b,0x1b3d2fc2f575761f,0xbdbabdb8d8d1b2e3,0x38bd0f8bd0f8d8da,0xdf338bd0f8bd0f1e,0xbdbdb8dd0f0e3330,0x7722f0e3cd0e38d8,0xe38ddbdb8d1e332f,0x371f1e38d6e311f2,0xc8d338d7dbdb8d6b,0xc9bcc4c6c9bcc4c6,0xccc6ccc6ccc6ccc6,0xcfc66cfccc66c556,0x1f370e56d6c55fc6,0x61f52fe6fc0f42f2,0xb6bd05ff4f33b2f7,0xb56d6d1b6a8ca8c1,0x5722fed76d6dab5a,0xc8c605ff4f0e5e3f,0xf7515f576d556d68,0x66d6b556d76776f3,0x6d0e56d5525f658c,0xb6c1c1c3b6d8c40f,0x54c56c2e56c3b6c3,0x660cf59b54c0e54c,0xf51c71c73e50e66c,0x536e51e65bd3e5e3,0xe51e61cf57530e53,0x1b5aa55a51b1b05f,0xbab55ab5f90df0e5,0xc0e59b54c5560e5a,0x1e530e57535fc554,0xe51b1b55a5aa551b,0x6c3b6c3b55ab5ab0,0x66c661e56c3b6c3b,0x6504f2e51e73e50e,0x5601fe51e676e51e,0x4c6c9b1c9bcc4c1c,0x1c2a0dfe8f31c0e5,0x1b6fc05ff4f3760f,0xb500f1c1b6a1ca1d,0xc1c1c6c00f1cab5a,0xc5bd56ccc6ccc6cc,0xd6cbd66cbdcc6bd6,0x1c32f1c700f6c55b,0x1c6504f0e505ff4f,0x77675571c551c61d,0x51d600f6b5500f76,0xf00f0e500f552cf6,0x38b3b8b3b00f1d40,0xe54c54c58b2e51e,0xe36c33f8f59b54c,0x515f50e350f333e5,0xe51e33cf2e5f6f2e,0x56e356e353353e31,0x350e31b1b333e533,0x3355ab5ab0e51b3a,0xc6c9b8b9b8b4c6c5,0x3537760f0e761f74,0x5ab56b71b2e31b2e,0xcc338b6c8b6c77ab,0xd338b8b58b56c0e3,0xe36b8b556b6c0e3d,0x1e37755f3f7311f1,0x36b9e350e36b556b,0x6b3370e56b53373e,0xa0e1b3aa34eaebaa,0xeb31eebbba0c0cbb,0xa0c0caaeb55eb3eb,0xcf5525f371f70f3a,0xc0ca37353a0c0ca2,0x8b8bfbaa0c0c1ea0,0xbfb1e33dfb3dfb3d,0xdfb0c3dbbfb0c3db,0xfb8bfb390f33dfb3,0x4cfb0e3e30df338b,0x8bfb9b8b4cfb9b8b,0x55f2e362f5e38bfb,0x372f3362f3e34d77,0x2f4d67674cf65f4e,0xbbfb1e31b2e31b3e,0x8bfb0c3dbbfb0c3d,0xb1e33dfb3dfb3d8b,0xb4cfb38d33dfb3df,0x2f1e34cfb9b8b9b8,0xf5cf676707f09f36,0xfb8bfb1b2e31b319,0x4e38bfb8bfb1e38b,0xe3f2f7775f0e362f,0x40fbb2e3b5e385f6,0x40f3b0c40fbb3b0c,0xb40f3b40f3b40f3b,0x4c3bfc6d40f3b663,0x7d3b9b7d4c3b9b7d,0x663b7d3b7d3b7d3b,0xf29f371e63b7d63b,0xf707f95f37f27f17,0xc1b61d03f91f3314,0x775f55f71b6a8ca8,0x8c603f91f0e624f6,0x77644f7634f6768c,0xb6bb665569e3b2e6,0xe50c60c6bb50c5b,0xc64c63b656565e3b,0x1e647f69b64c5654,0xe61d1e65624f61e7,0xf676356536366553,0x1b665650e651e6a5,0xc6bb51b5aa66a51b,0x565569e3b0c5bb60,0x8c664c6659b64c1e,0xa61b566536657635,0x72e65565e3b1b6a5,0x5653e654f665661e,0xc40fbb3b5652e676,0xf2e3b0c40fbb3b0,0x40f3b40f3b40f3b4,0x3bbd00f40f3b663b,0xe64c3b9b7d9b7d4c,0x37e2f4d6cf39f370,0x1da1d1b68c03f91f,0x7d3b7d3b7d3b1b6a,0xf3b6240df63b7d3b,0xf2f4d763b7d6240d,0xd6654f0e603f91f7,0x3b2e6776766761d1,0x656561e32e3b8b8b,0x530c6bb50c5bb63b,0x56561e38b3b8b3b3,0xb64c5654c64c68b6,0xf60e372f3e349f69,0xf665657cf0e65534,0xe31bbe363367e367,0xdbb3b0c3dbb3b1b2,0xb3d3b3b8b8b3b0c3,0x3d3b63d63b1e33d3,0x9b8b9b8b4c3b36b3,0x77e2f0e707f74c3b,0x8b3b1b2e31b2e363,0x8b63b0e37d338b3b,0x44f7385f5e38b8b6,0xe51e9ae364e37766,0x2bb2ab2bb2e21e41,0x292e21e41e93e3ab,0xf25b2cb25b2cb2cb,0x7f20e469f441e959,0x1e300e2028bf2e27,0x2e2324e427e424e4,0xabdbbb11b230e21b,0x5b95b9cb9bb1abdb,0x38e41101015d1cb9,0xbdbfb1e91b2e31b,0xe93e3db1db11e4db,0xe113f11e47e91e41,0x1e41e93e37e41e31,0x9443e3db1dbfb5e0,0xf0440445e95e00e4,0x35e07e469f44b5,0xfb53b511e35e08cf,0xb2b1776b6bdbfbdb,0xfc5f14144b94b913,0x40df15d20f14248b,0x613f11277f211008,0xd0df1fc0df411617,0x11037730044110,0xb0db09cf1e177011,0x440e079f10904b0f,0x50b5130701040e01,0x17b110b2b1776b0,0xe0100610b612210e,0x41e91dbdb0e17011,0xe30e410101187f41,0x1db0bdbfb1e41e91,0xe90e49443e3db1db,0xcf15e420e49bf44b,0x1e9fb8db87e31e19,0x48841e389f8180e4,0x9009499433db00fb,0x1064f34348487e4,0xbf9c40df81c80303,0xf8cb3e49abf8abfa,0x41f3d5fa1f897f23,0x40df5e0935f1c938,0xfcd1c31cc40df1cc,0x9abf95e0362fc40d,0xf6e00e439abf9abf,0xbfb343f33f35e0e5,0x955fed5003bdbfbd,0xbe40dfe40df4b94b,0x853f874f4012b003,0x1fb1f30010144f5f,0xb0840df013e0103b,0x26f0b16f06fa7f0,0xdbdb100d060e020e,0x8184410194b4b9fb,0xb317300b7f014a1f,0x2b003b17b775003,0x84f110171e011e01,0xfb07060e020e00e1,0x340394b4b9fbdbdb,0xa0063f11b1f30343,0xb3150df8b0330c00,0xe0372e03309b00e,0x1b060acf0e399f03,0x884b1f31b1b030e0,0x9433db88fb5883b4,0xb2e4844bcf89e949,0x48408080ccf80b10,0x8236f1834348482e,0x80228020ec0e822,0x5c97b7b93e3441e3,0x116b6b885c6b0b0b,0x5c50f6b36b886b6b,0x97b9897b90b9372f,0xf8a2f9a2f7b9a2f1,0xb9dcf73fa2f7b9a2,0x4f1106fa7f0e4397,0xa1f88ecfa9f0b0b8,0xfb9f399f0b3fcf0b,0xf85f0df18c7f3f0d,0xa1f88ec93f53f883,0x1330e4346f8383f8,0x7f5e493e43780e37,0xa2f44c9faf0df44d,0xfbdbfbdbfb1e91e4,0x3e3db1dbfbdbfbdb,0x1e37c1116f0e4de9,0x5e382f7c11f7fe7f,0x1180e0881e918db8,0x80080025d88a2f48,0x49335883b1e34418,0xbf8410b0e48443e9,0x38128208f1844849,0xb00bbfdbfbdbfb3e,0x4b930f30f65f02f6,0x40e0107b0030f4b9,0x453f101df841e040,0xb9f8e5f064f84e7f,0xf3002018e7f3f0df,0xf070e010e03b1fb1,0xbbf6b7b7bbbf0d9,0x6bbbbbf16b6b16b0,0xb116bab6bbbbbfab,0xf74cfbbfc3f6b76,0xf17b30f7b17b003,0xbcb30f5b7bcb30f3,0x730f7b77b117b5b7,0xc26f0e5f64f08cf1,0x70010026f402140f,0xc18fece9f410acf0,0xf115d501dff7f41e,0x17108f1f7f1c7f36,0xf9fa601df1b70e07,0x851e01e517171b7a,0xb0ab0bb0bb01e258,0x11e0561e5ab0ab0b,0xb0cb0cb02b2e2188,0xe01e628f05b0cb05,0x208686b6f0101e2e,0xaa1e01b1b001e20,0x94b4b9fbdbdb11b,0xf014a1f818441044,0xb775003b31730030,0x8013e0102b003b17,0x7063e01815f0df1,0x2cb2bb2ab2ab2bb2,0xc2404022cb25b25b,0x21b20e040e21242f,0xe22e5002e51b0e2a,0x21e12b002b561e51,0x600200201011e61e,0xbb01e21e612e2060,0x5b0cb0bb0ab0ab0,0x30f00e0f2e0cb05b,0x7b1cbc1b0e0a01b0,0x71c116b18811e01c,0x1ce2f850df60f1c,0x950df18950df811e,0x950df7b1950df1bc,0x183f81de07bc7bbc,0xdbfb17178181882f,0x34044094b4b9fbdb,0xaf11b1f1b0343,0xeb3a50df33dc00a,0xe346f033e0308b0,0xcab1f33e03070d9f,0x37bdb1dbfb330ca0,0x334b94b99beb9beb,0x33f30101af0e333f,0x1b331b1221343431,0x221020c01df138f,0xbdbdbfb11e313301,0x374700b1f94b4b9f,0xa006ab1fa44332af,0xb0ca0ca313367600,0xeb9beb3ad3370f36,0x3f3b1f1e343f339b,0xb1f31b1b37227374,0xb8db828833131ba3,0xf83af88118984b9f,0x8cbf86b838a0f3c1,0x11df10e8185d87b,0x78311df84af56f88,0x885af80b8809f12f,0xb8bbcbfab8ab6bbb,0x80e1cb5d5b85b7bc,0xc1f4af56fecec48f,0x7b5d1b7a8a66f1b8,0x8816b0b0bcbf6b7b,0xcbf61f6b76b116b1,0x18817b0b0b5d707f,0x188175d7b77b117b,0x10b92f0b70b1120f,0xb553b17178181818,0xf123f113b2b2b3b3,0xc1f1228011df1897,0x1dbfb16b6776c1f1,0x3f14b94b97b177db,0xf18810404158f112,0x8876f1840414911d,0xbb2e2529e5371371,0x2b561e5ab2bb2ab2,0x5b2cb22b2e21e11e,0xe197f111e65b2cb2,0x2420242e2b11df20,0x4202242213e21e60,0xb2264e21e6b6f212,0x8db85d881b2a0e21,0x89988c11df4b89fb,0x387318b3f88a3f0b,0xf88183b82b83b858,0x7687886f182288a1,0xab2ab2bb28181887,0x2021df5b22cb2bb2,0x1228bf22cbcb225b,0x86e51b0e2a21b1e2,0x811e2b561e51e258,0x118a1f811e61e218,0x1e286863e21e61e2,0xf7b7b80ffd6b6bfd,0x6f821189fd5f1180,0x121df786f1814af5,0xfdfddbfbdbfb76af,0xfc1f4b94b95cfc2f,0x4041321dfd5f1c1,0x48468f496f421df,0x88af94f8868f07af,0xdfa21df3a0fa0f38,0xd6bfd6b7b7bfdb21,0xb6bbbfd16b6b16bf,0xd11fd6bab6bbbfda,0xf719ffdd2f6b76bf,0xf17b7b17b80f7b80,0xb7bcb80f5b7bcb80,0x7b7c1f7b1c1f17b5,0x1411c1f89f1780f,0x9af78f0a4f4c21df,0x131df7a4f031df11,0xe0f331df417231df,0x1531df110431df41,0x4af56f7171631df1,0x831dfa731df1b75d,0x1a31df7aaf171b7a,0x33eb8b8bebadcdca,0x121df77311df341f,0xbfb331b0e3a380e3,0x341f34b94b9dbfbd,0x3b31df30404a0f0e,0x31a0f1c31df34043,0x984b9fb8db81b338,0xe31df818baf380e3,0x33eb88b8adcdca38,0x83e3a3836af87838,0xbb5f4f31df480e3,0xe10b0e43e9fbdbdb,0x4e40be41e3321df1,0x1e93e4141df041df,0x1e03e3db1dbfb1e0,0xb3b553b1e35e05e9,0x8f45d20f83b2b2b3,0xf20f001141422848,0x8f421df2b11df258,0xfbdbfb60d0d69af7,0x114b94b975f22fdb,0x441df83af8341df4,0x10013a0fa0f30044,0x641df0b0bcaf0110,0xb2b0b3b550b741df,0x9f00b12210e01bc2,0xdb00d4f0fb60b767,0x4b009097b1778d0,0x1172e011e01841df,0x3300176f0840404,0x424412820941df70,0xb4b9fbdbdb15d814,0x18b3f814840df194,0x3b3b553b31730044,0xf0e21100113b2b2b,0x1776776031df196,0xa41df1e177100110,0xc2b2b0b3b550b101,0xf0f6a4f220b0e01b,0xe0904b0fb0db060b,0xf0840df040e08440,0xf060dff2f32f30a0,0xbb41df13e01060d,0x3eb9b9beba0c0ca,0xb331b131df660b0e,0x98b0db00fb0e3031,0xb31e03071e034b00,0x303100c41df34040,0xb1b31b4431b41b0e,0x43394b4b9fbdbdbf,0x11a0f4433baf3a0f,0xbeba0c0ca00d41df,0xdf6692f0033eb9b9,0x1b1b33a3a0f1b231,0x30037730038b8b33,0xdbfba0f0e3e41df3,0x4f41df1e43e9fbdb,0x1e368f21215afc9f,0xfb1e4dbfbdbfb1e9,0xe91e41e93e3db1db,0x41df11caf0e40445,0x81e31e49bf441e3b,0x88a2f48441e93b85,0x205d88531df180e2,0x88fb1e3e0f882280,0x484051df85e933db,0xdf8080a3f80b10b4,0xe3449bf8480e4151,0x580802281885d883,0x82128848441e93b8,0xe918db81e3631df1,0x1e30e48118010881,0x80e4994994334884,0xe3431e480e410b44,0xb80828b6f176f880,0x92b82b7b9160df86,0x94f282911df180e4,0x9181838b31df38af,0x130e411080118981,0xb0b160df97b7b938,0xf11f6b36b116b6b0,0x197b90b9385f160d,0xdf397b99bf7b99bf,0xba41df11741df641,0x33710e3e41df0b30,0x33eb9b9beba0c0ca,0xf1a21df0e211333f,0x1251df181b331baa,0x451df1351df22822,0x34b94b9db1dbfb33,0x413010551df3333f,0xe3133651df134343,0x686aa0fa676a8a11,0xf94b4b9fbdbdbfb,0xc0ca31334334700a,0x343f33eb9b9beba0,0xa31df7b21df26277,0xf0e371f36b1b331b,0xb9331373a0f0e343,0xb9c1e4db009c95b5,0xe45b05b93e3db9cd,0x1e45b95b95b95b91,0x1e35e40303010daf,0x52e2521e450051e9,0x93e3ab2bb2ab2bb2,0x2cb292e2921e4900,0xf21e41e95b2cb25b,0x2200fc2002200ea,0x30e23205fe403030,0xb1e91b230e21b0e2,0x93e352251e45003,0xaf1e42e92291e490,0x923235e40303020e,0x1abdbbb1db00fb1e,0xdbdbfb11e4abdbbb,0xcb990093e3dbdb11,0x90e49445b9cb95b9,0xdf1e4002100fc19e,0x3001100faf14041,0xb2e31b37e410e403,0xe95e37e498f11e41,0xe4db1dbfbdb00fb1,0xe49442e90093e31,0x41df1e4010faf1e9,0xe30e498f44030341,0xea1e4a00a1e91e41,0xe45e91e490093e31,0x5e40303010b51df1,0xd1f3b006d5001e3,0x1df0fc3b00daf2b0,0xeaf20010e0b7fc5,0x600b51df700faf10,0x9776b0dbfbdbfb8c,0xd51df40117b4b94b,0xe037730044110bf1,0x1f51df1170010010,0x4498f14e4a2fbe41,0xbdbfb1e93e487f1,0xe3db1db1db1db1db,0xdf11e9061df1ee93,0xe31e1161df2e1f51,0xb22b252527e30e41,0x66e562620e012122,0x361df1261df15e2b,0x2201e11e60e01e1,0xcbfc7e2121e6a6f2,0x2b561e51e29e58e2,0x1df111e61e21e11e,0x2e21e62a6f20e156,0xdbfb53b511e21e61,0x94b913b2b177dbfb,0xdf661df15d20f14b,0x613f11861df11761,0xa61df1961df11617,0xe137731b61df4411,0x6b2d6b2d11b61df0,0x1f53b53bac2dac2d,0xec2c7b2c7b2c29f2,0xdf112b3b2b3bec2c,0xf8c61dfa61df1961,0x411e61df1d61df48,0x7071dff61df70b0b,0x1df341df74ffc0df,0xf0b110b020c5fd5,0x271df0bb4fc61df2,0xf571df0b471dfa8f,0xb26f3c3bf2bf3c1b,0x60d0d6000b2e4f20,0xacac2d2d2cecac2c,0xac2dac2dacac2d2d,0xac2dac2dac2dac2d,0x2cac17f2d42fac3c,0x2cecec2c2cecec2c,0x2cec2cec2cec2cec,0xdf3c2cec2cec2cec,0x1df361df561df261,0x1df4e61df861dfd6,0xdf3c3cb71df4bf97,0x1dfe71dfd71dfc71,0xdf74f081df3c3cf7,0x381dfc4fd51df181,0xf561df261df481df,0xdf581df3c4bf971d,0xf271df781df3c681,0x81df881df471dfa8,0xc3cb81dfa81df3c9,0xb2c3cd81dfc81df3,0x2d16b0b0b2d6b7b7,0xab8bb2dac12d8ac8,0x6b76b116bab6bbb8,0xb0b0b2c727f2dc0f,0xb2cec12c8ec82c17,0xb117b5b7bcb85b8c,0x3f80d0df172c7b77,0x488bf0b0bf13af85,0x1df0b70b11ec4128,0xf81df148f5d80be8,0x191df8091df193f8,0x8391df1291df83c1,0xb708414830fe9f3c,0x17171b8a491dfa81,0xac2dac2d2cecac2c,0xac2dac2dac2dac2d,0x2cac37f2de6fac3c,0x2cec2cec2cec2cec,0xdf3c2cec2cec2cec,0xec0bf691df53f591,0xcb71df361df791df,0x18f3c991df891df3,0xf3ca91df091df93f,0x5bf3c3cc91dfb91d,0xb3b3b553b3ce91df,0xc61df0e14113b2b2,0x69af78ff91dfecec,0xf6bcbf6bcbf60d0d,0xe17b5d7b5d95f52,0xf10a1df48f8c61df,0xdf2a1df70b0b1a1d,0xe0b110b73a1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w425,w2,w3,w87,w1,w31,w75,w395],[w425,w2,w3,w87,w1,w75,w395],[w425,w2,w3,w1,w75,w395],[w84,w2,w3,w87,w1,w31,w75,w395],[w84,w2,w3,w87,w1,w31,w395],[w2,w3,w87,w1,w31,w75,w395,w422],[w423,w2,w3,w87,w1,w31,w75,w395],[w2,w3,w87,w1,w31,w75,w211,w395],[w2,w3,w87,w1,w31,w211,w395],[w2,w3,w87,w31,w75,w211,w395],[w2,w3,w87,w1,w31,w75,w395,w516],[w440,w2,w3,w87,w1,w31,w75,w395],[w2,w3,w87,w1,w93,w31,w75,w395],[w2,w3,w87,w1,w31,w75,w307,w395],[w2,w3,w87,w1,w31,w307,w395],[w115,w2,w3,w87,w1,w31,w75,w395],[w265,w2,w3,w87,w1,w31,w75,w395],[w265,w2,w3,w87,w1,w31,w395],[w2,w3,w87,w1,w31,w75,w395,w523],[w524,w2,w3,w87,w1,w31,w75,w395],[w2,w3,w87,w1,w31,w75,w395,w510],[w418,w2,w3,w87,w1,w31,w75,w395],[w531,w3,w1,w31,w75,w211,w395],[w533,w3,w1,w31,w75,w211,w395],[w472,w2,w1,w31,w75,w211,w395],[w472,w2,w1,w31,w75,w395],[w463,w2,w3,w1,w31,w211,w395],[w84,w2,w3,w31,w75,w211,w395],[w440,w2,w3,w1,w31,w75,w211,w395],[w2,w3,w1,w212,w75,w211,w395],[w2,w3,w1,w212,w75,w395],[w426,w2,w3,w1,w31,w75,w395],[w426,w2,w3,w1,w75,w211,w395],[w426,w2,w3,w1,w75,w395],[w2,w3,w1,w31,w75,w532,w211],[w473,w2,w3,w1,w31,w75,w211],[w473,w2,w3,w1,w31,w75],[w2,w3,w1,w31,w514,w75,w395],[w463,w84,w2,w3,w1,w31,w75,w395],[w463,w84,w2,w3,w1,w31,w395],[w463,w84,w2,w3,w31,w75,w395],[w463,w2,w3,w1,w31,w75,w395,w516],[w440,w463,w2,w3,w1,w31,w75,w395],[w463,w2,w3,w1,w31,w307,w395],[w463,w265,w2,w3,w1,w31,w395],[w84,w2,w3,w1,w31,w371,w75,w395],[w2,w3,w1,w31,w371,w75,w395],[w84,w2,w3,w244,w1,w31,w75,w395],[w84,w2,w3,w1,w31,w75,w395,w470],[w440,w84,w2,w3,w1,w31,w75,w395],[w84,w2,w3,w1,w93,w31,w75,w395],[w84,w2,w3,w1,w31,w75,w307,w395],[w115,w84,w2,w3,w1,w31,w75,w395],[w265,w84,w2,w3,w1,w31,w75,w395],[w84,w2,w3,w1,w31,w75,w395,w523],[w524,w84,w2,w3,w1,w31,w75,w395],[w84,w2,w3,w1,w31,w75,w395,w510],[w418,w84,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w31,w75,w307,w395,w516],[w265,w2,w3,w1,w31,w75,w395,w516],[w529,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w31,w455,w75,w395],[w547,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w31,w503,w75,w395],[w2,w3,w1,w31,w75,w474,w395],[w2,w3,w1,w31,w409,w75,w395],[w440,w2,w3,w1,w31,w75,w307,w395],[w440,w265,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w31,w143,w75,w395],[w454,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w93,w75,w307,w395],[w381,w2,w1,w31,w75,w307,w395],[w381,w2,w1,w31,w75,w395],[w2,w3,w419,w1,w31,w75,w307,w395],[w2,w3,w419,w1,w31,w75,w395],[w442,w2,w3,w1,w31,w75,w307,w395],[w442,w2,w3,w1,w31,w75,w395],[w265,w2,w3,w1,w75,w307,w395],[w2,w3,w1,w171,w31,w75,w395],[w2,w3,w445,w1,w31,w75,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 464) (nx := stop_x_7) (decHints stop_P 5653 [0xecec13b12b13b551,0x12e4f2101188f002,0xdbfbdbfb6176faf1,0xb14b94b97716b6b1,0xdf1d61df441e17b7,0xdf1a1df10a1dfe61,0x41dff5f1377314a1,0xa1df0e14a1df1e14,0x6b171716a1df0e15,0xdfd61df7b17b16b1,0xa1df1f5f1ecece61,0x18a1df115a1df117,0xa1df6b7b7b81f717,0x6bfbaa1dfdb6bfb9,0x6bca1df6bba1dfdb,0xa1dfb2f6b76b116b,0x81f4b7b981f714fd,0xb7b81f7b81f4b7b9,0xf0e1781f7b77b117,0x370b1dffa1dfea1d,0xf3b1df2b1df1b1df,0x1df0e15b1df1376b,0x7b1df7bf7fa1dfea,0xbfb1e904fe417177,0x93e3db1dbfbdbfbd,0xe30b1df11861df9e,0x2003b02b03b0505,0xb53b600d0108b1df,0xff4f1cdbf1cdbf53,0xcc6fbc2bbc2bbc91,0xf0b971df1202c6fb,0xb1df1ea1df0bb71d,0xa6f21e06f0ff0f60,0xf0bab1df0b9b1df,0xe010fcb1dfbb1df1,0x4e0db1df2e0cbfc7,0xbf1cdbf1c35f1cbc,0xf1c0b1cdbf1e01cd,0xc1c03fdbf05f1c10,0xc6fc6fbcc6fc6fb,0xc6fbcc6f0b0bbc1e,0xbb61df0a6f010fbc,0xfa1df4a1df0b4bf0,0x10ffb1dfeb1df10f,0xa0b0c1df0b10f5e0,0xb53b53b8c8cdcadc,0x62b3b2b3bccebcce,0x71dff61dfc71df76,0xb1df71b1df2a1dfd,0xd8c68cf0feb1df2,0xdf661c1df1b0e6aa,0xc1df0208c0d8ceb1,0xc4c1df10d13c1df2,0x553b0d8c2028c0d8,0xe61b663b2b2b3b3b,0xd6c1df5c1df0d10,0xf8c1df0d7c1df10d,0x8cdcadca8c0d9c1d,0x1df766ccebcceb8c,0xa1dff71df071dfe7,0xffb1df6bf73b1df3,0xc1df8c68caa0d6f0,0x1dfbc1dffb1df66a,0x1f0552255002e5cc,0xb002e2b656d0500d,0x2b00fc02b2b222b2,0x1df1c4f102dc1df0,0x1df0ec1df001e179,0x62e022001011e6fc,0xd1df011221060,0xc602626021d1df01,0x52b5bc02d1df6008,0xe050b511e053b53b,0x2bbc524f3be3f563,0xb2b11e02b2bbc2b,0xb10206bc2b63e01,0xdf05b1df10b381df,0xf1c1df64d1df03d1,0xdf05d1dfee06ac1d,0xe29e53e0610b66d1,0xe11e2b561e522003,0x1df111e622003e21,0xf27d1df20e00e148,0xe622003e21e68d1d,0x8c0ca0ca02206e21,0x9beb9beb5003b8c,0x581df3062b003bcc,0x337bf0b891df0b,0x60e076061baa1b,0x9d1df0010b0b1e06,0x3b3b553b08c2008c,0x1b8c1ba8ca3b2b2b,0xad1df1661b61b22a,0xd2bd1df20d8c10d,0xa0ca009c1df8c1df,0xcc9beb9beb8c8c0c,0xfe81df681df366cc,0x337b1df92f991d,0x771b1b8c0ea0d1b,0xd1dfcd1df6006066,0x153b53b0d8c8c0dd,0xb2b14b94b97753b5,0xf126f4412212b13,0xf1b4f0e405d120f3,0x7319b1df4411f81d,0x1661dfed1df10137,0x1df221caf10761df,0x2216176ebf11229b,0x4b96552255222e51,0x22fc22b2b222b4b9,0x271df422fd1df22b,0xe1df20b441893f8,0xe21a7f36631e1df2,0xdf21221020c5f0b2,0xb262626260e212e1,0xb53b53b53b52b53,0xb15f56522550b515,0xb2b3b4b2b3b534f3,0xb10b2b12b0b2b3b4,0x2b63e1df2b22e4f2,0x10ba8f0b410e263b,0xe1df4e1df445a1df,0x1df2c1df366e1df5,0x1df10b06f0b136bc,0x1df0b600b2020bf5,0x10b62e1dfebf16cd,0x22b22b2525226266,0x88f0028e1df7e1df,0x962e56262e4f2212,0xdf1471df4224b94b,0x6632ab1df4411091,0x122ab1df0e2116f3,0x2b13b1553b9e1df2,0x4140084145d20f81,0x1611220e1010120f,0x776b116b53b53b67,0x27b117b12b4b94b9,0x418191df8571df42,0x21641df1377310b4,0xf212e1df2110b121,0xb10b10b17179e1d,0x100b4faf410b10b1,0xe1df0e100b0110b4,0xb7b81f10b10be4f2,0xbe60df6be60df6b7,0xb0b16b0b0be60df6,0x44fe60dff3f6b710,0xf4b7b81f4b7b81f7,0xbebf0b17b0b0b81,0xb41e1781f7b7ebf1,0xf3746a1df10b1bf0,0xb9cf137cc1df3c1d,0xd1df0b71741df0b0,0x70ca0ca0b10b10bd,0xb3b9b99b953b53b7,0x91df82bf4662b3b2,0x71baa1b0b0b44782,0x60b337aa0daa0d33,0x10b0b00d070d70b6,0x3b550e127270e616,0xfae1df14143b12b1,0x1dfce1df1414be1d,0xf21166ee1df001de,0xca710f1df112fe1d,0xf4669b99b9770ca0,0xc1df4411391df13b,0xc1df6611baa1b10,0x25650ca0ca611611,0x2b222b9b2b9b2b52,0x33115bf1c81df322,0xf1df1baa1b2bb1df,0x208cbb1df0e21d21,0x3b261e2621221120,0x61ba8ca62b63b655,0x6068c1b61b00a1b,0xca0ca220e67610e6,0x9beb9beb5625f650,0x77e91df7d81df322,0x60ea0d1b6cb1df33,0x60d6cb1df2261b1b,0xe21e51e01e562267,0xe11e0561e5ab0501,0xe031f031f02b2e21,0x1e62f1df09c031f0,0x1df0101e28e023e0,0x1e64f1df012e03f,0x1e05f1df6001e202,0x1e21e51e01e500aa,0xe11e00e5655bb050,0xc0e04c04c02b2e21,0x3e01e66f1df02b04,0x7f1df0db01e28e02,0x201e68f1df012e0,0xdcdc1e00c0c001e2,0xe22b21e11e01e500,0x1e51e01e6cb02b01,0x52e02f1df0501e2,0xe023e0561e56f1df,0x2e09f1df04b01e28,0x1e20201e6af1df01,0xf1df61e0bf1df600,0xb5b05b9c5b55b00c,0x2b5b25b4b5b4b5b3,0xc54b5009c65b9b5b,0x47f9c0cf56522559,0xdc1df0841df04b5,0x61224b0df1df0602,0xe22b4e262664b8b,0xe51e2cb0201e2020,0x561e53e01e51e01,0x1ee01e63e01e11e,0xe0202fe01e6ef1df,0x53e01e25e51e0cb0,0x63e02b2e21e1561e,0xe20201e63e01e21e,0x2b2bbc3b553b3e01,0x1d622610b0b106bc,0x60c00c00a0a001d0,0xdf09b00eb0ebcc0e,0x30e061e06070df1,0x60660bff1df07003,0x1e51baa001b1b06,0x3f1df0501e21e51e,0x561e57f1df052e0,0xe090902b2e21e11e,0x23e01e69f1df04b2,0x1e6b6f0101e28e0,0x2df61e033001e202,0x51e45003b1e90000,0x2291e490093e3522,0x30200d1df1e42e9,0x8ab5bb823235e403,0xb15b85b1cb8bb1ab,0x1e2480e0411e048c,0xb53b1b6a8a11b841,0xe53b858115003b52,0xb003b573b7565220,0x12120e13b82b8112,0x76f8001163b2b67b,0x70601205d1df100,0x668117866181e211,0x1e21e01e11e5262,0x1e21e01e51e6401,0xf1df052e04f1df05,0xb02b2e21e0561e58,0xaf1df02b2e0b6f02,0xef1df029e02001e6,0xf61e0102df6001e2,0x2b13b1553b00202d,0xb6716122110076f1,0x5652255003b52b53,0xb2b003b5a5f3b1cf,0x3b2b6b6f2b2b6f22,0x1df206d1df1d1df6,0x526260ff1df060ef,0x561e51e21e51e01e,0xc00c2e05f1df050,0xb01e62b2e21e11e0,0x1df09b2e0070df02,0x1e61e28e023e0bf,0x1e2102df012e0303,0x1e61e565a060020,0x1e51b0601e21e61e,0x2e0a0a01e21e51e0,0x2b2e21e11e0dc0dc,0xf1df02b2e0eb02b0,0xdf0101e24e023e0c,0x20202df012e0002,0xa003ea223ea008ea,0xeb2b12b00eba223e,0xf0941df012b222b1,0x2b53b12210202d1d,0xb8bb1588150b53b5,0x3b7565225ab5bb8a,0x182b812b0b2b3b57,0x2215b1cb85b8cb0e,0xe1b3f881163b2b61,0x70b61221415d8480,0x241818681e210e26,0x61b8a1a81b648220,0xb25252fc1df02262,0x6262001212022b22,0x1010e02b02b05050,0x6552255005606020,0x1012b222b2b002b,0x122106060e0a6f20,0x4d1df0302df02626,0xdf2170df2b25252,0x26212120a6f02b17,0xb5bc4e0402dfae06,0xb04f5650b511e052,0xb610b2b11e0554f3,0xb60502df5e06bc2,0xe28d1df602df2261,0xb02b050501e20e09,0xe560602a6f210102,0x61e21e1561e51e25,0xca261e21e61e21e,0x360b306eb69b6a0c,0x3b668c061baa1b00,0x62e06702b003b500,0x6200670010b61e0,0x1b21ba6a1b61b22a,0x663b2b2b3b3b553b,0xf6270df0e2661771,0x69b6a0c0ca00702d,0xea61b0036738c6eb,0xdf600677661b1b60,0x3e20e67766006502,0x4242e242e4f2e24b,0xe29e532e2440e202,0x3e21e11e2b561e51,0x200e20e184f111e6,0x11e21e62121e6202,0xe14b24b1252520e,0x6263241221422ebf,0x160e210104e15513,0x5150b53b52b53b61,0xb0b2b3b573b75651,0xe163b2b60e12b112,0x6116670b61a41df1,0xe0f07b0570df06b0,0x1df8b1df041015e0,0x50b53b70802df0db,0xf2b0b2bbc39fe8f,0xb902df0016e0e0fe,0xf6f0f0b60b22a4f0,0xb00570df6b7b7be0,0x8ab8bb570df18816,0xf6b76b116bab6bbb,0xe0f76cf570df2a0d,0x5b8cbe0f18817b00,0x7b1e0f17b5b7bcb8,0x80017e0f7b7e0f,0x1df8b1df00480041,0x2df070402df10db,0x2df818b02df11e0a,0x48c1f331df8181c0,0xad02dfa81b75d841,0x4b0fb0db017171b8,0x1e01440e0e0f1090,0xb2b17750b5130701,0x10b612213e07b110,0xcc0a0dc00e12e06,0xd070802df0e0eb,0x3b53b1d1d1b6063e,0xc2bbc670df670df5,0xb10b0b3e060e02bb,0x2f0f21df0f1d0b10,0xb2bbc3b553b60600,0x22f0f10b0b106bc2,0xeb09b0a00c0e01d,0xb1b08c030a02df0e,0xdfcc01d1d1b0e0a1,0x2df61e07670df670,0xbf0f1d0b0b0e0650,0x4402294b4b93b553,0xdf0e41010c1f1a4f,0x1df4411b02df1902,0x716b53b51377319b,0x1017b112b1bc2b17,0xdf10f02df1e02df0,0x6110e2129b1dfb41,0xb4b91e5711221617,0xb483f80b84412294,0x6638e1df20be4f20,0x2bd22b2b26552253,0xe20b10b012df22b2,0x260e210e210200b0,0x21e1df112df22626,0x12df0022b22b2525,0xb4b91e56260e2122,0xf482f17c14412294,0x2b2652536632ab1d,0x862212e2ab1df17c,0x50b4045d0b841400,0xe10e010b12b10b15,0x3b550b60b1611220,0x2df80b42294b4b9,0x30b73ebf10b4418c,0x2120b0b17b112b77,0xb9b9a0c0ca172121,0xa0b1b70b48846699,0xaa0b0301b1b0b0e,0xf750b53b77330b0a,0x60b60b2b0b2bbc45,0x270e616100b00e0b,0xdf312df14041120b,0xb13b551001414412,0x1166512df001bc12,0xb1712df112612df2,0x46699b9b9a0c0ca0,0x71baa1b10c1df411,0x61166160c1df7b17,0x222b9b9b2ba0c0ca,0x1baa1b2bb1df3113,0xb25225658c2812df,0xf1e2bb1df2b222b2,0x262122121020912d,0xf0fa1b61b00a261e,0x2b6bc6553b1b01ba,0x60b610e60e06f0f6,0x9b9beba0c0ca220e,0x1b6cb1df377322eb,0x2cf651b1b60eaf0f,0xf66262cb1dfcc656,0x330ca0ca622667f0,0x66eb6eb8b650b53b,0xb4b94b9a12df69b,0x6060b12df60b60b3,0xe34346363e30b330,0x1b26262c12df0b62,0x6002d12df0b61b33,0xeba0c0ca0b326200,0xe360b000beb9b9b,0x1e12df0b81b331b,0x50b53b3310b10080,0xb34b94b98b8b30b,0x34343361e30b330e,0xdf0b733f12df0b34,0xbba0b310b20b2022,0x5bebcb8bbaabaaba,0x31b01b043cbeb5b8,0xdf2827e12df80e04,0x1b2e31b3222df122,0xe31ea3a1e3a002ea,0xeeb3eb1e3eb00eb3,0x709d1df003002e31,0x3f12df2e30a30330,0xaababb3ea002ea7e,0x3eeb00eb9eaababb,0xeb5bebcbeb5bebcb,0x1df071eaebeb66eb,0xc1b0261b0fc8c0c4,0xf470aa08ca006008,0x522df47422df322d,0xdf76c12df67e12df,0xb2ea1ba0e01ea022,0xbb2ab2ab2bb23ea1,0xb022cb25b25b2cb2,0x40e21242fc21b01,0x2ea1b0e2a21b20e,0x2b3ea1e2a22ea0,0x11ea1e22b21e12b,0x12e20a0a00200201,0x3a1e35ea2a1e21ea,0x31eaababbaababba,0xbeb0e3eb331eeb3e,0x31eeb5bebcb85b8c,0x431b3431b33baf5e,0x33a3e30b70bad1df,0x2df722df6e3622df,0x31b3922df8272882,0xe2a29ea1e31b0e30,0x2ab2bb2ab2bb2bb2,0xb2e21e11e2b3eaab,0x1ea5b2cb25b2cb22,0x21b2e2bd1df21e1,0xe24212e21ea021b2,0x1b0e2a6e21ea1240,0xbabbaea1b2aa2202,0xcb6eeb9eaababbaa,0xb6eb5bebcbeb5beb,0x1df63f71eaebeb6e,0xf01d1b1d061b67d4,0x702df669c1df8c1d,0x22dfa22df471ea1d,0xf67922dfc22df47b,0x1b5eae22df76d22d,0x3b553b3ea1ba00ea,0xf3a70df43394b4b9,0xdf0e2664433622d,0x2a226a6ad22df6a7,0xa30bf22df6a70df2,0x6eb6eb8b6330ca0c,0x1df399f032df69b6,0x60232df6132df6cd,0x6362e30b3332df60,0x1ba3631b1b3364e3,0xf8c70dfa1a117a8a,0x94b4b93b553b922d,0xc70df21277433433,0xba0c0ca30be22df7,0xe3670092feb9b9be,0xcc331ba30b31b1b1,0xdd1dfe41df38b8b3,0x1e9374e360e30b37,0xbb0ab0bb01e41e0,0x41e03e3db1dbfbab,0xb0cb05b0cb00e494,0xd1df02e402e45e95,0x32df4407e4035e0e,0xb0e020e030f04e44,0xbbbfb1e31b030e01,0xb9cb9bbfbabdbabd,0xd532df8e4cb95b95,0x1b3c1fc21df21015,0xdbfbdbfb1e91b2e3,0x1e93e3db1dbfb1e4,0xdf661df3e45e91e4,0x3f02dfe02df11761,0xe41e51e91e37e43e,0x7e21e41e93e35e21,0x32df441e9632df29,0x31e2732df2e20e44,0x4e4832df2442441e,0x2b4b2b4b2b2e55e2,0xe6cb292e24b29889,0x52e252e298891e51,0x1df219873f89562e,0x2df2e2932df2e23e,0x32df213e2921e6a3,0xe262e261e28989b,0xf9c5bc32df55b226,0x4b5b3b5b3b5bd32d,0x65b9b5b95b25b95b,0x6522599c5959c59c,0xcfbcf9549f9cf8f5,0xd1df061df9051dfd,0xdfa12df6012df22f,0x2df122632df96032,0x224e52626698b9b3,0xf22b2b24b94b9655,0xb422932df22b228b,0x4e4f20b441893f80,0xf80b3663020b2442,0xe21660b7e20b18ec,0x26262622e32df210,0xb0bab5bb3b52b53b,0xb51550b553bab5b,0x57cf3bf6f5652255,0x5b2bcb0b5b2bcb3b,0x2b10b2b12b0b2b3b,0xb410e263b2b62b22,0xf15d0becec591df0,0xb4242fcc5f4161d,0x1b6af32dfa0b1b60,0xf1a3f0bccfa9f0b1,0xf0b60b1e2c5f161d,0x16232df132dfb12d,0xb6e32df122732df,0x294b4b91e5262661,0xe422483f80b84412,0x6638bf20be4f20b0,0xf22b2b2655220e53,0xba32df22b22080d,0x200b1e20b18fcf8,0x6260e210e21660e2,0xbb0ab0ab0bb0262,0x41e0cb05b05b0cb,0x40441e040e0e0f,0xb5bc1b0e0a01b0fc,0x6522550b5152e052,0x2b11e0567f3b3cf5,0xdf2b2080df22b10b,0x51df1e06bc2b6080,0x210332df2e024e01,0x958582626610b612,0xcb3e4183f8118981,0x535e21e595593863,0x22b2e22b92b9360e,0xf23969b32df22b3e,0x31e2e32df2e22e1d,0xe01e95e2320e4366,0x51e4ab0bb0ab0bb2,0xb05b0cb2e03e3522,0x6e42e92291e45b0c,0xe0fc05e42e021e0,0x5e41b030e01b0e02,0x3bab5bb3b1e92323,0x251e453b53bab5bb,0xb9cb95b9cb93e352,0x3e42e92291e41e95,0xdf1e2fc88f4e4d7f,0xf0e41b2e31b30212,0x212df1e288f1e4d7,0x231e4042df4e41e3,0x23]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w115,w265,w2,w3,w1,w75,w395],[w420,w265,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w314,w31,w75,w395],[w86,w265,w2,w3,w1,w31,w75,w395],[w2,w3,w548,w1,w31,w75,w395],[w2,w3,w1,w549,w31,w75,w395],[w2,w3,w478,w1,w31,w75,w395],[w2,w3,w1,w31,w75,w466,w395],[w2,w3,w1,w31,w466,w395],[w2,w3,w1,w31,w467,w75,w395],[w2,w3,w1,w31,w467,w395],[w2,w3,w458,w1,w31,w75,w395],[w550,w2,w3,w1,w31,w75,w395],[w521,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w551,w31,w75,w395],[w2,w3,w552,w1,w31,w75,w395],[w2,w3,w1,w31,w513,w75,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 464) (nx := stop_x_7) (decHints stop_P 1094 [0xf5e493e4832df144,0x1e91e51e4244042d,0x1e91e30e4182f1e1,0xe21e93e31e2521e5,0x1e31e29e1df22e92,0x4b93b858088231e2,0x1df18191df881898,0x1818181818387363,0x877181810e811881,0xc1710e810b817b11,0xbb0bb2e01c7b1cb,0xc75e1ab0ab0bb0ab,0xb0cb0cb2e01c0e71,0xb11142df05b0cb05,0x16e07bc7bc7b5e17,0xb6f11e048e010e0,0xb1b004021e044004,0x5d88be11b0aa1e01,0xdf8818984b93b858,0x1818387308f18c02,0x83f8811800881818,0xb817b11877181818,0x1bb11e7b1710e810,0x6b0b0b6bab1bb1ab,0x1cb15b1cb13e75e1,0x1e75e17b0b0b7b5b,0x1414120e1415d11,0xe11b1a1a11b14121,0x2e01e99e10b70b79,0xea1e4ab0bb0ab0bb,0xcb05b0cb2e03e31,0x35e06e45e91e45b,0xe0242df01b2e41b4,0xe41b030e01b0e020,0xbbaababba1e91e35,0x93e31ea1e41eaaba,0xe41e95b9cb95b9cb,0xdf1b2e41b1e45e91,0x42df2121de1df342,0xe41b2e31b3542df4,0x3e3512df11ee1df3,0x21e41ea1e91e37e4,0xb2bb2ab2bb2a2e2a,0x92e2921e41e93e3a,0x41e95b2cb25b2cb2,0x612df2e2fe1df21e,0x41e300e202642df2,0xe2326e41b0e41b6e,0xe91b230e21b0e230,0xe93e3a22a1e41ea1,0x2df1e42e92291e41,0x35e41e3842df2274,0xabba1e41ea1e9232,0xe93e35eaababbaab,0x5b9cb95b9cb91e41,0xe101de1df11e49e9,0x2df116160f1df100,0xee41b0e41b41e371,0xea1e95e31b2e31b3,0x1e41e93e31ea1e41,0x2df11942df1e45e9,0xbb2ea1e35e41e3a4,0xea226eaababbaaba,0xb2bcbeb5b2bcbeb4,0xb1eb2b12beb2beb5,0x2df410e21ea2b222,0x51dfd42dfc42dfb4,0x2df1b21b2fc8c412,0xf1af11b2ea1ba091,0xa912df1e28c1551d,0x2aa28c2ea12213e,0xb0cb0bb0ab0ab0bb,0x42df041e0cb05b05,0xfc01b01b0e040e0e,0x1e01ea1b0e0a01b0,0xeb2b11e04ea222ea,0xe025e01ea2b222b1,0xbba2a22ea12210a2,0x85b1cb8bbaabaaba,0x10801251df8cb15b,0xb3431b21b2430e21,0x2a3a1e35ea1b2e31,0xb332beb2beb3e3a2,0x651df5e312210e32,0x326e31e22e312213,0xab0bb0bb2e01ea32,0xb2e0beaab0ab0bb0,0xdf05b0cb05b0cb0c,0x5e01ea1e61eebf42,0xb04070e0400a7e06,0xa1e01b001b020e01,0xaababbaea1e61b0a,0x5b6cb600feaababb,0x4ea1e65eeb5b6cb6,0x626061b640e67646,0x61e71ba20ea1ba1b,0x3a1e3dea1e63ea3e,0x31eaababbaababba,0x6cb63eb1e31eeb3e,0x52df65b6cb85b8cb,0xdf60e32af3e31e60,0xa1e31e6066808152,0x3431b4e362e3a0e3,0xe31b0e3231b31b34,0x3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 177 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w3,w1,w31,w75,w395,w387],[w407,w3,w1,w31,w75,w395],[w2,w3,w48,w1,w31,w75,w395],[w2,w3,w1,w31,w49,w75,w395],[w50,w2,w3,w1,w31,w75,w395],[w51,w2,w3,w1,w31,w75,w395],[w2,w3,w87,w1,w31,w75,w395],[w2,w3,w1,w31,w75,w211,w395],[w463,w2,w3,w1,w31,w75,w395],[w84,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w31,w75,w395,w516],[w440,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w93,w31,w75,w395],[w2,w3,w1,w31,w75,w307,w395],[w115,w2,w3,w1,w31,w75,w395],[w265,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w31,w75,w395,w523],[w524,w2,w3,w1,w31,w75,w395],[w2,w3,w1,w31,w75,w395,w510],[w418,w2,w3,w1,w31,w75,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 177) (nx := stop_x_8) (decHints stop_P 1748 [0xab0e1b4c1b1b9e4c,0x3f02f50f3edcd33e,0x70f31eab1e1b60fc,0x1e1b3eab1e1b12f3,0xebb1b1b3eab1b61f,0x1f4c31f4c1bbb1be,0x31f4c31f4c31f4c3,0xd2fc2f31e1b31f4c,0xe1b71f11f32f22f3,0x1e95e1b42f321f31,0xdbfbab4bb4ab4bb4,0xe3db1dbfb1e4dbfb,0xe41e944cb494cb43,0x4c0f3e4e1f445e91,0x41b0e4341b4e6f0e,0xe3f4f11b2f2e452f,0xf91e31e405f2e41,0xf490f00fbf9f1f9,0xbb0ab0bbfbf4fbf9,0xffbf90ffbfab90f,0x93c2ffbfcd90f39,0xb9f1f49f1f94f1f0,0xf9f1ff1fcb0f1f0c,0x52f439f1f9f1f9f1,0x5f0f3f2e415fe3f4,0x5fe1fe3f00cf0302,0x8f04f4f90df1cf41,0x8f02cf2a0df3434e,0xa01b362f03cff6ff,0xf365f72f31b0a55f,0xbd4fab8dab8dbbd4,0xf0e4cb91ee1fcb9b,0x9fe2f4cff1f15fe3,0xf2f75f19f5cf07f0,0xd91b3a29fa85f1b3,0x48dd4f8dd4f9e1f8,0x8dd4f8dd4f4d4f8d,0xe1f93d2fd4fed8d3,0xe1f9e1f94994e1f9,0xf415fe3f4439e1f9,0x314f95f37f27f417,0xf434f24f4303f91f,0x54fa5f3343447f44,0xb44ab4abab44bb43,0xb1e439f944cb4bbb,0x9f6cf4e4f1f44cbc,0x3441b467f7cf1e44,0xfb1e91b1b1e459f,0x3e3db1dbfb1e4db0,0x2e45e90e49449009,0x44030301069f417f,0xd1f6dfc1e34e477f,0xbbd1fab6dbbd1ffc,0x1f6dd1f6dd1fab6d,0xd1f6dd1f6dd1f6dd,0xd22fd1f50f6d8c6d,0xfcbfc51f51fcbfc6,0xc51ffc51ffc51f51,0xfc51ffc51ffc51ff,0xf13f8cfc51ffc51f,0xfc5f48cf560dfb5,0x2f9cf0d0dffc0df2,0x3f64f89f487f79fe,0xaa1fa97f1b8c01f2,0x69f27ff3fb2f1b8c,0xfb5f13fe5f41fd5f,0xf8c43f33f8c23f64,0x6f06fa7ff5f53f74,0x84f8c8cb7f26f8c1,0x5003b52b53b8c63f,0xb99fbb5522553b51,0x6abacfab5bb0ab0b,0x2b003b532f3b02f5,0xf2b2b8f22b13b2b1,0xb8f0cbb8fcb2bb8,0x2b6ccfbcfb8f2bcb,0xf41fd5f037f0163b,0x3f01f073f036f2e5,0xa9f4112210dcf067,0xb9ffcf140f8f0ecf,0xf560df261763f0df,0xa01b1bc7f6262636,0xbb21b083fa5f0df6,0xdf2bcb2bb5ab2ab5,0x13fcb2b560df2560,0x19f293f14251fb5f,0xa2a61b2b8f36f241,0x153b53b52b53b1b6,0xf3bc3f56522553b5,0x3b2b12b3b2b3b511,0x5f163b2b62b222b1,0xf36f2b5f13f195f2,0x7fc9f6af0dfd7f46,0x617682f12f7f216e,0xfab0ab00fbb02626,0x1f001f01fcb0bbc8,0x8f40b8f73f0cbbd0,0x4101df62f0001df0,0xad9f1b051f23f64f,0xbd01f00fbd1b1da0,0x8f00fc8f00f00c8f,0xfc8f00fc8f00fc,0x1d71fc8f60f00f1d,0x1fbd01fbd01f00bd,0x1f01fbd01f01fbd0,0x4f0f4f1dbd01fbd0,0xf46f73f023f64f01,0x8f0e9f01daf0dfd7,0x1df9f601df501df1,0x38f1af1d1d0af28f,0xc30c00a0ca0ca1d,0xbba3e1b0ca0ca0ca,0xeb00ebab0cbb0ab0,0xba1e1b1eeb3ebeb3,0xf091f03ebacb0a0c,0x2e1ba1e1b0c9f033,0x431e1b2af3c01df3,0x1dfa1e1b3afa40a0,0x1b1b011dfaa0a0f0,0xabbaab0cab0cbbaa,0x430e1bcb0eaebacb,0xea4af0ea43aa56fa,0xca0ca1ba1b311df0,0xca0ca0c30ca0ca0,0xebeb31eeb3e1b0ca,0x3f0cf31e1b1eeb3,0xe1be9fe7fdcf43f3,0x1b48f35af30e1ba0,0xbfb1e91ba4e1ba1b,0xb4bb4ab4bb4dbfbd,0xe93e3db1dbfb1e4a,0xe491e4cb494cb41,0x3e492f466f0e45e9,0x41e318f1174f424f,0x41b0e4341b4d6f2e,0xb92b591e35e458f4,0xb5522543b5453b53,0xb70f53ab5bb2ab2b,0x949942b92b9321f3,0xd8fcb9d8f2b2d8f2,0xdfd8f2bcb2d8f2cb,0xf1cf4392b976f911,0x5f53f77f434ff90d,0xb11df501dff7f22f,0xa3f19f2f8f2c11df,0xf4435afc01df3b3f,0x486fd6f186f14458,0x21b33262330e4343,0x4ab4ab4bb41b2a6a,0xf0e4cb0e494cb4bb,0xf2e4121df0e4021d,0xb1e91b0e4341b4d8,0x93e352251e453b53,0x4f442e92291e41e,0x1e3601df22a7f0e4,0xb6b23231e46af3e4,0xf1cb9bb1ab6bab1b,0xf321dfcb9d6f7bd6,0xf162f96f421df1e2,0x11b30e4d8f86f168,0x80df97b7b91b3a7a,0x46b6b46b180df6b1,0x80df12f6b36b116b,0xd6f947b97b9342f1,0xd6f7b9d6f19d6f49,0xf44fe8f05f4397b9,0x9f82f1116f06f447,0x486f144348f2af3f,0xc933710e34346af4,0xa430c40ca0ca0ca0,0xab0cbb33e1b0ca0c,0x994eb9eb9ab0cbb3,0xa3cb91e1beb9eb94,0x8f7726f433433cb9,0x33a3a0e31ba1e1b2,0xe36e1b41e1b3434,0xab4bb441b1b33a3a,0xcb0e494cb4bb4ab4,0xe1b94f0e47af0e4,0xdf1e4a21df8af1e4,0xc91b41bc21dfb21,0xa0ca1e40ca0ca0c9,0xb1e91e41e93e1b0c,0x1b0af11b7f1e41e1,0xca4e1b40e1b1e41e,0xca0c30ca0ca0ca0,0x2ab2bba3e1b0c22a,0xb32beb2bebab0cbb,0xba1e1b2b222b3eb2,0xa5f72f3ebacb2a2c,0x4fa1e1b1af2284f3,0xe1b122378faa2a2a,0xa1e1b9afa42a2431,0xab0cab0cbbaa4e1b,0xeacb0eaebacbabba,0x43131df0ea031df0,0xba1e1b43aa231dfa,0xc30ca0ca0ca0ca1,0x1ba1b1b0ca0ca0ca,0xebeb31eeb1e1b61f,0xf65f31e1beb66eb3,0xa1e1b38f6663f354,0xe1ba4e1b73631b]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w2,w3,w1,w31,w75,w395]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 46 [0xabbbabbbabbb1ecb,0xab1babbbabbbabbb,0xf50fdecb1bedbbcd,0x1f12f70f60fc3f02,0x2f1b22fd2f1bc2f6,0xf42f1b21f71f11f3,0x1b52fe6f1b1bc0]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xf300070787050
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129461__k13

theorem PEqualNP.Outside.V_meta_129461__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4274903095734352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4274903095734352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129461__k13.upper, PEqualNP.Outside.V_meta_129461__k13.lower⟩
