import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130470__k13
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
def full : Nat := 0xffffffffffffffff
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
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
  | 0 => 0x2222222222222222 | 1 => 0xc0c0c0c0c0c0c0c | 2 => 0xf000f000f000f0
  | 3 => 0xff000000ff00 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 0x4444444444444444 | 1 => 0x3030303030303030 | 2 => 0xf000f000f000f00
  | 3 => 0xff000000ff0000 | _ => 0xffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999 | 1 => 0xc3c3c3c3c3c3c3c3 | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff | _ => 0xffff00000000ffff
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
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
def SignedPair (w : Sig) (flip : Bool) (p n : Row) : Prop :=
  if flip then bit p w = false ∧ bit n w = true else bit p w = true ∧ bit n w = false
def HasSignedCover (T : Sig) (S : Finset Sig) : Prop :=
  ∃ sign : Sig → Bool, ∀ p n, bit p T = true → bit n T = false →
    ∃ w ∈ S, SignedPair w (sign w) p n
theorem signedGatePair {u d} (hd : allowed u d) (a b : Sig) (flip : Bool) (p n : Row)
    (h : SignedPair (bin d a b) flip p n) :
    SignedPair a (flip ^^ (d == 3)) p n ∨ SignedPair b (flip ^^ (d == 2)) p n := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases flip <;> cases hpa : bit p a <;> cases hpb : bit p b <;>
    cases hna : bit n a <;> cases hnb : bit n b <;>
    simp_all [SignedPair, bit_bin]
theorem signedTight {u T k S} (run : Live u T k S) (tight : S.card = k + 1) :
    HasSignedCover T S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact ⟨fun _ => false, fun p n hp hn => ⟨T, Finset.mem_singleton_self _, hp, hn⟩⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfr, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨sg, covers⟩ := ih tail eq
    let fa := sg (bin d a b) ^^ (d == 3)
    let fb := sg (bin d a b) ^^ (d == 2)
    let s' := fun v : Sig => if v = a then fa else if v = b then fb else sg v
    refine ⟨s', ?_⟩
    intro p n hp hn
    obtain ⟨v, hv, cut⟩ := covers p n hp hn
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rcases signedGatePair hd a b (sg (bin d a b)) p n cut with ca | cb
      · exact ⟨a, Finset.mem_insert_self _ _, by simpa [s', fa] using ca⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by simpa [s', fb, Ne.symm hab] using cb⟩
    · have nva : v ≠ a := fun e => ha (e ▸ hu)
      have nvb : v ≠ b := fun e => hb (e ▸ hu)
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [s', nva, nvb] using cut⟩
def signedPairBits (w : Nat) (flip : Bool) (pair : Nat × Nat) : Bool :=
  if flip then !(w.testBit pair.1) && w.testBit pair.2
  else w.testBit pair.1 && !(w.testBit pair.2)
def blockedSigns : List Nat → List (Nat × Nat) → Bool
  | [], ps => !ps.isEmpty
  | w :: ws, ps =>
    if ps.isEmpty then false else
    let a := ps.filter fun q => !(signedPairBits w false q)
    let b := ps.filter fun q => !(signedPairBits w true q)
    if ps.all (fun q => !(signedPairBits w false q)) then blockedSigns ws b
    else if ps.all (fun q => !(signedPairBits w true q)) then blockedSigns ws a
    else blockedSigns ws a && blockedSigns ws b
theorem blockedSigns_sound (sign : Sig → Bool) {ws : List Nat} {pairs : List (Nat × Nat)}
    (h : blockedSigns ws pairs = true) :
    ∃ q ∈ pairs, ∀ w ∈ ws, signedPairBits w (sign (W w)) q = false := by
  induction ws generalizing pairs with
  | nil =>
    cases pairs with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons q qs => exact ⟨q, List.mem_cons_self .., fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    have extend (b : Bool) (hp : blockedSigns ws (pairs.filter fun q => !(signedPairBits w b q)) = true)
        (ok : ∀ q ∈ pairs, signedPairBits w b q = false → signedPairBits w (sign (W w)) q = false) :
        ∃ q ∈ pairs, ∀ v ∈ w :: ws, signedPairBits v (sign (W v)) q = false := by
      obtain ⟨q,hq,tail⟩ := ih hp
      obtain ⟨hm,miss⟩ := List.mem_filter.mp hq
      refine ⟨q, hm, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ok _ hm (by simpa using miss)
      · exact tail _ hv
    simp only [blockedSigns] at h
    split at h
    · exact False.elim (Bool.noConfusion h)
    · split at h
      next ha =>
        apply extend true h
        intro q hq hq'
        cases he : sign (W w)
        · simpa using (List.all_eq_true.mp ha q hq)
        · exact hq'
      next =>
        split at h
        next hb =>
          apply extend false h
          intro q hq hq'
          cases he : sign (W w)
          · exact hq'
          · simpa using (List.all_eq_true.mp hb q hq)
        next =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨ha,hb⟩ := h
          cases he : sign (W w)
          · exact extend false ha (fun _ _ miss => by simpa [he] using miss)
          · exact extend true hb (fun _ _ miss => by simpa [he] using miss)
def signedHint (T k : Nat) (ws : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  Nat.beq ws.length (k + 1) &&
  pairs.all (fun q => decide (q.1 < 64) && decide (q.2 < 64) && T.testBit q.1 && !(T.testBit q.2)) &&
  blockedSigns ws pairs
theorem signedHint_sound {T k : Nat} {ws : List Nat} {pairs : List (Nat × Nat)}
    (nd : (ws.map W).Nodup) (ok : signedHint T k ws pairs = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  simp only [signedHint, Bool.and_eq_true] at ok
  have len := Nat.eq_of_beq_eq_true ok.1.1
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, len]
  obtain ⟨sign, cover⟩ := signedTight run tight
  obtain ⟨⟨a, b⟩, member, missing⟩ := blockedSigns_sound sign ok.2
  have valid := List.all_eq_true.mp ok.1.2 (a,b) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
  let p : Row := ⟨a, valid.1.1.1⟩
  let n : Row := ⟨b, valid.1.1.2⟩
  have hp : bit p (W T) = true := (bit_W p T).trans valid.1.2
  have hn : bit n (W T) = false := (bit_W n T).trans valid.2
  obtain ⟨w, hw, cut⟩ := cover p n hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have miss := missing v hv
  cases eq : sign (W v) <;>
    simp [SignedPair, signedPairBits, eq, bit_W, p, n] at cut miss <;>
    simp [cut.1, cut.2] at miss
abbrev SignedD := Nat × List (Nat × Nat)
abbrev SignedM := SignedD
def mkSignedM (q : SignedD) : SignedM := q
def signedCfgOK (T : Nat) (q : SignedD) := Nat.beq q.1 T
abbrev Tabs := List CutV × List SignedD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List SignedD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if u then
      match get16 kwms (Nat.sub i n0) with
      | some q => signedHint q.1 k (kidRaw rest a b z ka kb) q.2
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
def suffEx : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, kw) :: ws => match suffEx ws with
    | [] => [(kw, 0)]
    | (so, sd) :: sfs => (Nat.lor kw so, Nat.lor sd (Nat.land kw so)) :: (so, sd) :: sfs
def hasTwoPair1 (only uw kw : Nat) : Bool :=
  let own := Nat.land only kw
  let yes := Nat.land own uw
  !(Nat.beq yes 0) && !(Nat.beq own yes)
def hasTwoPairWI (only : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (_, uw, _, kw) :: ws =>
    let own := Nat.land only kw
    let yes := Nat.land own uw
    if !(Nat.beq yes 0) && !(Nat.beq own yes) then true
    else hasTwoPairWI only ws
def fastAuto (u : Bool) (k rlen o oR dR o0 kz uz ua kaM ub kbM : Nat) (ja jb : Bool)
    (prefWI bsWI : List (Nat × Nat × Nat × Nat)) : Bool :=
  if !u || !(Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))) then false else
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  let d := bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
  let only := Nat.xor o d
  hasTwoPair1 only uz kz ||
  (ja && hasTwoPair1 only ua kaM) ||
  (jb && hasTwoPair1 only ub kbM) ||
  hasTwoPairWI only prefWI ||
  hasTwoPairWI only bsWI
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat))
    (a b z uz kz ua kaM ub kbM oR dR o0 o : Nat) (ka kb : Bool) (hs : List Nat) : Option (List Nat) :=
  if !(Nat.beq o allM) then some hs
  else if fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ka kb prefWI bsWI then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a ua kaM b ub kbM z uz kz oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k rlen then some hs else
  let o0 := Nat.lor oR kz
  if Nat.blt k (Nat.add rlen 1) then
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs
  else
    let oA := Nat.lor o0 kaM
    match (if Nat.blt k (Nat.add rlen 2) then some hs
      else chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else
        let uz0 := Nat.land ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else
        let uz1 := Nat.lor ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else
        let uz2 := Nat.sub ua (Nat.land ua ub)
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z2 uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else
      let uz3 := Nat.sub ub (Nat.land ub ua)
      chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z3 uz3 (Nat.xor uz3 (Nat.sub vb (Nat.land vb va))) oR dR prefWs bsWs prefWI bsWI hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 0 (Nat.land (Nat.lor ua ub) (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefO, prefD, hs =>
    let sf := match sfs with | x :: _ => x | [] => (0, 0)
    let oR := Nat.lor prefO sf.1
    let dR := Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) ((b, ub, vb, kbM) :: prefWI) bs bsWs sfs (Nat.lor prefO kbM) (Nat.lor prefD (Nat.land prefO kbM)) hs'
  | _, _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefO, prefD, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI as asWs sfs prefO prefD hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) ((a, ua, va, kaM) :: prefWI) as asWs sfs (Nat.lor prefO kaM) (Nat.lor prefD (Nat.land prefO kaM)) hs'
  | _, _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] [] winfo s (suffEx winfo) 0 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (signedCfgOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (signedCfgOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
      cases hu : u with
      | false => simp [hu] at hi
      | true =>
        simp only [hu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkSignedM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hcfg : signedCfgOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          have eqT : q.1 = T := Nat.eq_of_beq_eq_true hcfg
          rw [← kidRaw_fin]
          apply signedHint_sound (kidRaw_nd nk)
          simpa only [mkSignedM, eqT] using hi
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
def ExCov (u : Bool) (P Q : List Nat) (o d : Nat) (l : List (Nat × Nat × Nat × Nat)) : Prop :=
  (∀ x ∈ l, WInv u P Q x) ∧
  o < 2 ^ (P.length * Q.length) ∧
  d < 2 ^ (P.length * Q.length) ∧
  (∀ e < P.length * Q.length,
    (o.testBit e = false → ∀ x ∈ l, x.2.2.2.testBit e = false) ∧
    (o.testBit e = true → d.testBit e = false →
      ∀ x ∈ l, ∀ y ∈ l, x.2.2.2.testBit e = true → y.2.2.2.testBit e = true → x.1 = y.1))
theorem exCov_nil (u : Bool) (P Q : List Nat) : ExCov u P Q 0 0 [] :=
  ⟨fun _ h => (by cases h), Nat.two_pow_pos _, Nat.two_pow_pos _,
   fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
theorem exCov_single {u P Q x} (hx : WInv u P Q x) : ExCov u P Q x.2.2.2 0 [x] := by
  refine ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, hx.2.2.1, Nat.two_pow_pos _, fun e _ => ⟨?_, ?_⟩⟩
  · intro ho y hy; rw [List.mem_singleton.mp hy]; exact ho
  · intro _ _ y hy z hz _ _; rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]
theorem exCov_merge {u P Q o1 d1 o2 d2 l1 l2}
    (h1 : ExCov u P Q o1 d1 l1) (h2 : ExCov u P Q o2 d2 l2) :
    ExCov u P Q (Nat.lor o1 o2) (Nat.lor (Nat.lor d1 d2) (Nat.land o1 o2)) (l1 ++ l2) := by
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (h1.1 x) (h2.1 x),
    Nat.or_lt_two_pow h1.2.1 h2.2.1,
    Nat.or_lt_two_pow (Nat.or_lt_two_pow h1.2.2.1 h2.2.2.1) (Nat.and_lt_two_pow _ h2.2.1),
    fun e he => ⟨?_, ?_⟩⟩
  · intro ho x hx
    rw [tb_lor, Bool.or_eq_false_iff] at ho
    rcases List.mem_append.mp hx with hx | hx
    · exact (h1.2.2.2 e he).1 ho.1 x hx
    · exact (h2.2.2.2 e he).1 ho.2 x hx
  · intro ho hd x hx y hy hxb hyb
    rw [tb_lor, Bool.or_eq_true] at ho
    rw [tb_lor, tb_lor, tb_land, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨hd1, hd2⟩, hdisj⟩ := hd
    rcases ho with ho1 | ho2
    · have ho2f : o2.testBit e = false := hdisj.resolve_left (by rw [ho1]; decide)
      have hx1 : x ∈ l1 := (List.mem_append.mp hx).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f x h).symm.trans hxb)
      have hy1 : y ∈ l1 := (List.mem_append.mp hy).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f y h).symm.trans hyb)
      exact (h1.2.2.2 e he).2 ho1 hd1 x hx1 y hy1 hxb hyb
    · have ho1f : o1.testBit e = false := hdisj.resolve_right (by rw [ho2]; decide)
      have hx2 : x ∈ l2 := (List.mem_append.mp hx).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f x h).symm.trans hxb)
      have hy2 : y ∈ l2 := (List.mem_append.mp hy).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f y h).symm.trans hyb)
      exact (h2.2.2.2 e he).2 ho2 hd2 x hx2 y hy2 hxb hyb
theorem exCov_snoc {u P Q o d l x} (hl : ExCov u P Q o d l) (hx : WInv u P Q x) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (l ++ [x]) := by
  have hm := exCov_merge hl (exCov_single hx)
  have hd0 : Nat.lor d 0 = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
  rwa [hd0] at hm
theorem exCov_cons {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor x.2.2.2 o) (Nat.lor d (Nat.land x.2.2.2 o)) (x :: l) := by
  have hm := exCov_merge (exCov_single hx) hl
  have hd0 : Nat.lor 0 d = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.false_or]
  rw [hd0, List.singleton_append] at hm; exact hm
theorem exCov_cons_comm {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (x :: l) := by
  have hm := exCov_cons hx hl
  rwa [show Nat.lor x.2.2.2 o = Nat.lor o x.2.2.2 from Nat.or_comm _ _,
       show Nat.land x.2.2.2 o = Nat.land o x.2.2.2 from Nat.and_comm _ _] at hm
theorem exCov_kmCov {u P Q o d l} (h : ExCov u P Q o d l) : KMaskCov u P Q o (l.map Prod.fst) := by
  refine ⟨h.2.1, fun i j hi hj w hw hm => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  have hlt : i * Q.length + j < P.length * Q.length := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  have h0 := (h.2.2.2 (i * Q.length + j) hlt).1 hm x hx
  have htb := ((h.1 x hx).2.2.2.2 i j hi hj).2.2
  rw [h0] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
theorem suffEx_ne_nil : ∀ l : List (Nat × Nat × Nat × Nat), suffEx l ≠ []
  | [] => by decide
  | _ :: tl => by unfold suffEx; cases suffEx tl <;> exact List.cons_ne_nil _ _
theorem suffEx_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    ExCov u P Q ((suffEx ws).headD (0, 0)).1 ((suffEx ws).headD (0, 0)).2 ws
  | [], _ => exCov_nil u P Q
  | x :: xs, hxs => by
    have ih := suffEx_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := hxs x (List.mem_cons_self ..)
    unfold suffEx
    cases hs : suffEx xs with
    | nil => exact False.elim (suffEx_ne_nil xs hs)
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      exact exCov_cons hx ih
theorem exists_tb_of_ne_zero {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m 0 = false) :
    ∃ e < K, m.testBit e = true := by
  by_contra h
  have hm0 : m = 0 := Nat.eq_of_testBit_eq fun e => by
    rw [Nat.zero_testBit]
    by_cases he : e < K
    · cases hb : m.testBit e
      · rfl
      · exact False.elim (h ⟨e, he, hb⟩)
    · exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm0, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem exists_tb_of_and_ne {K own uw : Nat} (ho : own < 2 ^ K)
    (hne : Nat.beq own (Nat.land own uw) = false) :
    ∃ e < K, own.testBit e = true ∧ uw.testBit e = false := by
  by_contra h
  have heq : own = Nat.land own uw := Nat.eq_of_testBit_eq fun e => by
    rw [tb_land]
    by_cases he : e < K
    · cases hb : own.testBit e
      · rfl
      · cases hu : uw.testBit e
        · exact False.elim (h ⟨e, he, hb, hu⟩)
        · rfl
    · have h0 : own.testBit e = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.false_and]
  rw [← heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem hasTwoPair1_sound {T k o d : Nat} {P Q ws : List Nat} {l : List (Nat × Nat × Nat × Nat)} {x : Nat × Nat × Nat × Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hex : ExCov true P Q o d l) (hx : x ∈ l)
    (hnd : (ws.map W).Nodup) (hlen : ws.length = k + 1)
    (hfin : ((l.map Prod.fst).map W).toFinset = (ws.map W).toFinset)
    (hit : hasTwoPair1 (Nat.xor o d) x.2.1 x.2.2.2 = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  unfold hasTwoPair1 at hit
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
  obtain ⟨hyes_ne, hown_ne⟩ := hit
  have hxinv := hex.1 x hx
  set K := P.length * Q.length
  set own := Nat.land (Nat.xor o d) x.2.2.2
  have hown_lt : own < 2 ^ K := Nat.and_lt_two_pow _ hxinv.2.2.1
  have hyes_lt : Nat.land own x.2.1 < 2 ^ K := Nat.and_lt_two_pow _ hxinv.1
  obtain ⟨e1, he1, hyes1⟩ := exists_tb_of_ne_zero hyes_lt hyes_ne
  rw [tb_land, Bool.and_eq_true] at hyes1
  obtain ⟨e2, he2, hown2, huw2⟩ := exists_tb_of_and_ne hown_lt hown_ne
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  obtain ⟨sg, cover⟩ := signedTight run tight
  have forced : ∀ e, e < K → own.testBit e = true → sg (W x.1) = !(x.2.1.testBit e) := by
    intro e he hown
    have hown' := hown
    dsimp only [own] at hown'
    rw [tb_land, Bool.and_eq_true] at hown'
    obtain ⟨hxd, hkw⟩ := hown'
    have ho_t : o.testBit e = true := by
      cases ho0 : o.testBit e
      · exact False.elim (Bool.noConfusion (((hex.2.2.2 e he).1 ho0 x hx).symm.trans hkw))
      · rfl
    have hd_f : d.testBit e = false := by
      rw [tb_xor, ho_t] at hxd
      cases hd0 : d.testBit e
      · rfl
      · rw [hd0] at hxd; exact False.elim (Bool.noConfusion hxd)
    have hQpos : 0 < Q.length := by
      by_contra hq0
      have he0 : Q.length = 0 := by omega
      dsimp only [K] at he; rw [he0, Nat.mul_zero] at he; omega
    let i := e / Q.length
    let j := e % Q.length
    have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    have hj : j < Q.length := Nat.mod_lt e hQpos
    have eidx : i * Q.length + j = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod e Q.length
    have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
    have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
    let p : Row := ⟨P[i], hpi.1⟩
    let n : Row := ⟨Q[j], hqj.1⟩
    obtain ⟨v, hv, cut⟩ := cover p n ((bit_W p T).trans hpi.2) ((bit_W n T).trans hqj.2)
    rw [← hfin, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w1, hw1, rfl⟩ := hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw1
    have hyinv := hex.1 y hy
    have hy_kw : y.2.2.2.testBit e = true := by
      rw [← eidx, (hyinv.2.2.2.2 i j hi hj).2.2]
      simp only [↓reduceIte]
      cases hs : sg (W y.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1, cut.2] <;> rfl
    have hyx : y.1 = x.1 := (hex.2.2.2 e he).2 ho_t hd_f y hy x hx hy_kw hkw
    rw [hyx] at cut
    have hxu : x.2.1.testBit e = x.1.testBit P[i] := by rw [← eidx]; exact (hxinv.2.2.2.2 i j hi hj).1
    rw [hxu]
    cases hs : sg (W x.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1] <;> rfl
  have f1 := forced e1 he1 hyes1.1
  have f2 := forced e2 he2 hown2
  rw [hyes1.2] at f1
  rw [huw2] at f2
  exact Bool.noConfusion (f1.symm.trans f2)
theorem hasTwoPairWI_mem {only : Nat} : ∀ {ws : List (Nat × Nat × Nat × Nat)},
    hasTwoPairWI only ws = true → ∃ x ∈ ws, hasTwoPair1 only x.2.1 x.2.2.2 = true
  | [], h => by cases h
  | x :: xs, h => by
    unfold hasTwoPairWI at h
    cases hc : !(Nat.beq (Nat.land (Nat.land only x.2.2.2) x.2.1) 0) && !(Nat.beq (Nat.land only x.2.2.2) (Nat.land (Nat.land only x.2.2.2) x.2.1))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨y, hy, hit⟩ := hasTwoPairWI_mem h
      exact ⟨y, List.mem_cons_of_mem _ hy, hit⟩
    · exact ⟨x, List.mem_cons_self .., hc⟩
def lazyD (oR dR o0 kz kaM kbM : Nat) (ja jb : Bool) : Nat :=
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
theorem fastAuto_sound {u : Bool} {R : List Nat} {t : Tabs} {T k rlen o oR dR o0 a b z uz kz ua kaM ub kbM : Nat} {ja jb : Bool}
    {prefWs bsWs : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t)
    (nd : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup)
    (rlen_eq : rlen = (prefWs ++ bsWs).length)
    (hex : u = true → ExCov true t.mts t.xts o (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfin : ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b z ja jb).toFinset)
    (hz_m : ∃ vz, (z, uz, vz, kz) ∈ kidWI)
    (ha_m : ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : ∀ x ∈ bsWI, x ∈ kidWI)
    (h : fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI = true) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
  cases hu : u with
  | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at h; cases h
  | true =>
    subst hu
    simp only [fastAuto, Bool.not_true, Bool.false_or] at h
    cases hlen_b : Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))
    · simp only [hlen_b, Bool.not_false, ↓reduceIte] at h; cases h
    · simp only [hlen_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hkeq : k = (prefWs ++ bsWs).length + (bl ja + bl jb) := by
        have e := Nat.eq_of_beq_eq_true hlen_b; rw [← rlen_eq]; exact e
      have hkid_len : (kidRaw (prefWs ++ bsWs) a b z ja jb).length = k + 1 := by
        cases ja <;> cases jb <;>
          simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons] at hkeq ⊢ <;> omega
      have hfin' : ((kidWI.map Prod.fst).map W).toFinset = ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset := by
        rw [hfin, kidRaw_fin]
      rw [← kidRaw_fin]
      have run1 : ∀ x ∈ kidWI, hasTwoPair1 (Nat.xor o (lazyD oR dR o0 kz kaM kbM ja jb)) x.2.1 x.2.2.2 = true →
          Impossible true (W T) k ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset :=
        fun x hx hit => hasTwoPair1_sound ht.2.2.2.1 ht.2.2.2.2 (hex rfl) hx (kidRaw_nd nd) hkid_len hfin' hit
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((hz | ⟨hja, ha⟩) | ⟨hjb, hb⟩) | hp) | hs
      · obtain ⟨vz, hzm⟩ := hz_m; exact run1 _ hzm hz
      · obtain ⟨va, ham⟩ := ha_m hja; exact run1 _ ham ha
      · obtain ⟨vb, hbm⟩ := hb_m hjb; exact run1 _ hbm hb
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hp; exact run1 x (hp_m x hx) hit
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hs; exact run1 x (hs_m x hx) hit
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o uz kz ua kaM ub kbM oR dR o0 oM : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length)
    (hmc : KMaskCov u t.mts t.xts oM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hex : u = true → ExCov true t.mts t.xts oM (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfinWI : u = true → ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hz_m : u = true → ∃ vz, (nb o a b, uz, vz, kz) ∈ kidWI)
    (ha_m : u = true → ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : u = true → jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : u = true → ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : u = true → ∀ x ∈ bsWI, x ∈ kidWI)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      prefWs bsWs prefWI bsWI a b (nb o a b) uz kz ua kaM ub kbM oR dR o0 oM ja jb hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.beq oM (2 ^ (t.mts.length * t.xts.length) - 1)
  · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hc hmc.2
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hauto : fastAuto u k (s.length - 2) oM oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI with
    | true =>
      cases hu : u with
      | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at hauto; cases hauto
      | true =>
        subst hu
        exact fastAuto_sound ht nk rlen_eq hex (hfinWI rfl) (hz_m rfl) (ha_m rfl) (hb_m rfl) (hp_m rfl) (hs_m rfl) hauto
    | false =>
      simp only [hauto, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hint_sound ht hn ho4 nk sub hi
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM o uz kz oR dR : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_w : WInv u t.mts t.xts (a, ua, va, kaM)) (hb_w : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hfresh : W (nb o a b) ∉ s.map W)
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hwz : u = true → ∃ vz, WInv true t.mts t.xts (nb o a b, uz, vz, kz))
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      a ua kaM b ub kbM (nb o a b) uz kz oR dR prefWs bsWs prefWI bsWI hs = some hs') :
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
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_w.2.2.2.1
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_w.2.2.2.1 hb_w.2.2.2.1 | exact Nat.xor_lt_two_pow ha_w.2.2.2.1 la | exact Nat.xor_lt_two_pow hb_w.2.2.2.1 la
    · exact ha_w.2.2.2.1
    · exact hb_w.2.2.2.1
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  have hkR : KMaskCov u t.mts t.xts oR (prefWs ++ bsWs) := by
    have h := exCov_kmCov hexR; rwa [List.map_append, ← hpWs, ← hbWs] at h
  have hka := kmCov_single ha_w
  have hkb := kmCov_single hb_w
  have hfstR : (prefWI ++ bsWI).map Prod.fst = prefWs ++ bsWs := by rw [List.map_append, hpWs, hbWs]
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  have mkFin : ∀ (ex : List (Nat × Nat × Nat × Nat)),
      (((prefWI ++ bsWI) ++ ex).map Prod.fst).map W = ((prefWs ++ bsWs) ++ ex.map Prod.fst).map W := by
    intro ex; rw [List.map_append, hfstR]
  have hblt0 : Nat.blt k (s.length - 2) = false := by
    rw [rlen_eq]; cases h0 : Nat.blt k (prefWs ++ bsWs).length
    · rfl
    · rw [Nat.blt_eq] at h0; omega
  unfold chkOpKill at hchk
  simp only [hblt0, Bool.false_eq_true, ↓reduceIte] at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkSignedM)
  set nx := toC16 next
  set o0 := Nat.lor oR kz
  have doFF : ∀ {hs0 hs1 : List Nat}, ja = false → jb = false →
      chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs0 = some hs1 →
      Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
    intro hs0 hs1 hja hjb hbr; subst hja hjb
    cases hu : u
    · subst hu
      exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) hbr
    · subst hu
      obtain ⟨vz, hvz⟩ := hwz rfl
      let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
      exact chkBr_ok (kidWI := (prefWI ++ bsWI) ++ [zWI]) ht hn opk nk sub rlen_eq
        (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => exCov_snoc hexR hvz)
        (fun _ => by rw [mkFin [zWI]]; exact kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => ⟨vz, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
        (fun _ hh => Bool.noConfusion hh) (fun _ hh => Bool.noConfusion hh)
        (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ hx))
        (fun _ x hx => List.mem_append_left _ (List.mem_append_right _ hx)) hbr
  cases hblt1 : Nat.blt k (Nat.add (s.length - 2) 1)
  · simp only [hblt1, Bool.false_eq_true, ↓reduceIte] at hchk
    set oA := Nat.lor o0 kaM
    cases h1 : (if Nat.blt k (Nat.add (s.length - 2) 2) = true then some hs
        else chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact doFF rfl rfl hchk
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h3
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) hb_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [bWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h3
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h2
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) ha_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [aWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨va, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h2
          · have hblt2 : Nat.blt k (Nat.add (s.length - 2) 2) = false := by
              rw [rlen_eq]; simp only [bl, Bool.cond_true] at hfit
              cases h2b : Nat.blt k (Nat.add (prefWs ++ bsWs).length 2)
              · rfl
              · rw [Nat.blt_eq] at h2b; change k < (prefWs ++ bsWs).length + 2 at h2b; omega
            simp only [hblt2, Bool.false_eq_true, ↓reduceIte] at h1
            cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h1
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := (((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => exCov_snoc (exCov_snoc (exCov_snoc hexR hvz) ha_w) hb_w)
                (fun _ => by rw [List.append_assoc, List.append_assoc, mkFin ([zWI] ++ ([aWI] ++ [bWI]))]; exact kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))⟩)
                (fun _ _ => ⟨va, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) h1
  · simp only [hblt1, ↓reduceIte] at hchk
    rw [Nat.blt_eq, rlen_eq] at hblt1
    change k < (prefWs ++ bsWs).length + 1 at hblt1
    cases ja <;> cases jb
    · exact doFF rfl rfl hchk
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_true] at hfit; omega
theorem wInv_true_mk {P Q : List Nat} {z uz vz : Nat}
    (hz_lt : z < 2 ^ 64)
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    WInv true P Q (z, uz, vz, Nat.xor uz vz) := by
  refine ⟨hu_lt, hv_lt, Nat.xor_lt_two_pow hu_lt hv_lt, hz_lt, fun i j hi hj => ?_⟩
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  refine ⟨eu, by simp only [↓reduceIte]; exact ev, by simp only [↓reduceIte, tb_xor, eu, ev]⟩
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM oR dR o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bsWI hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 uz kz hkz hwz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha hb hfresh hpWs hbWs hexR (uz := uz) (kz := kz) hkz hwz (hs := hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          a ua kaM b ub kbM (Nat.land a b) 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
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
          exact chk1 hs hs1 0 _ hkz (fun hh => Bool.noConfusion hh) hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out 0 _ hkz (fun hh => Bool.noConfusion hh) hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else
          let uz0 := Nat.land ua ub
          chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
            a ua kaM b ub kbM (Nat.land a b) uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else
            let uz1 := Nat.lor ua ub
            chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
              a ua kaM b ub kbM (Nat.lor a b) uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else
              let uz2 := Nat.sub ua (Nat.land ua ub)
              chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
                t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
                a ua kaM b ub kbM (Nat.xor a (Nat.land a b)) uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.land ua ub).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.mts[i] ∧
                (Nat.land va vb).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_land, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) hbit
            exact chk1 hs hs1 (Nat.land ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.land va vb, hw⟩) hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.lor ua ub).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.mts[i] ∧
                (Nat.lor va vb).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_lor, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.or_lt_two_pow ha.2.2.2.1 hb.2.2.2.1) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) hbit
            exact chk1 hs1 hs2 (Nat.lor ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.lor va vb, hw⟩) hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ua (Nat.land ua ub)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.mts[i] ∧
                (Nat.sub va (Nat.land va vb)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow ha.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) hbit
            exact chk1 hs2 hs3 (Nat.sub ua (Nat.land ua ub)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub va (Nat.land va vb), hw⟩) hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ub (Nat.land ub ua)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.mts[i] ∧
                (Nat.sub vb (Nat.land vb va)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow hb.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) hbit
            exact chk1 hs3 hs_out (Nat.sub ub (Nat.land ub ua)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub vb (Nat.land vb va), hw⟩) hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
      ExCov u P Q oR dR (pWI ++ bWI) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffEx_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ExCov u P Q sf.1 sf.2 tl := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hexR := exCov_merge hexP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
            (Nat.lor prefO sf.1) (Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)) prefWs tlWs prefWI tl hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, prefWI, tl, Nat.lor prefO sf.1, Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1), hs, hs1, ?_, hpWs, htlWs, hexR, hpk_eq⟩
            rw [htlWs, List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ :=
              ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo'' w hw
            refine ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (sf :: sfs) prefO prefD hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (suffEx tl) prefO prefD hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk y hy'
            refine Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk x hx'
            refine Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩
            · exact Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
            · exact Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs = some hs_out) :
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
        s [] [] winfo s (suffEx winfo) 0 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] [] 0 0 hs hs_out hfst.symm rfl hwinfo (exCov_nil u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        pW = pWI.map Prod.fst → bW = bWI.map Prod.fst →
        ExCov u t.mts t.xts oR dR (pWI ++ bWI) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 oR dR pW bW pWI bWI hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb hp1 hp2 hperm hp1w hb1w hexR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hp1w hb1w hexR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hp1w hb1w hexR hpk hd (W_nb d a c) fits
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
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hp1w hb1w hexR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs with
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
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List SignedM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkSignedM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) := by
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
def onMap (m : Nat → Nat) (i : Nat) (f : Nat → Bool) : Bool :=
  (List.range 64).all (fun r => (xN i).testBit (m r % 64) == f r)
def axesOnMap (u : Bool) (m : Nat → Nat) (R' : List Nat) (i : Nat) : Bool :=
  onMap m i (fun _ => false) || onMap m i (fun _ => true) ||
  R'.any (fun j => onMap m i (fun r => (xN j).testBit r) ||
    (u && onMap m i (fun r => !((xN j).testBit r))))
def sliceMapChk (u : Bool) (m : Nat → Nat) (R : List Nat) (T : Nat) (R' : List Nat)
    (G d : Nat) (vs : List Nat) (flip : Bool) : Bool :=
  (!flip || u) && vs.all (fun v => R.contains v) && R.all (axesOnMap u m R') &&
  (List.range 64).all (fun r => d.testBit (m r % 64) && ((T.testBit (m r % 64) ^^ flip) == G.testBit r))
def mappedRow (m : Nat → Nat) (r : Row) : Row := ⟨m r.val % 64, Nat.mod_lt _ (by decide)⟩
theorem onMap_eq {m i g} (h : onMap m i g = true) :
    restrictRows (mappedRow m) (observe (W (xN i))) = fun r => g r.val := by
  funext r
  have e := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  change bit (mappedRow m r) (W (xN i)) = g r.val
  rw [bit_W]
  exact beq_iff_eq.mp e
theorem mapAvail {m i u R'} (h : axesOnMap u m R' i = true) :
    Available u ((rootsW R').map observe) (restrictRows (mappedRow m) (observe (W (xN i)))) := by
  simp only [axesOnMap, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨j,hj,hjv⟩
  · exact Or.inr (Or.inl ⟨false,onMap_eq h⟩)
  · exact Or.inr (Or.inl ⟨true,onMap_eq h⟩)
  · have hav : Available u ((rootsW R').map observe) (observe (W (xN j))) :=
      Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
    rcases hjv with pos | ⟨hu,neg⟩
    · have e : (fun r : Row => (xN j).testBit r.val) = observe (W (xN j)) := by
        funext r; exact (bit_W r _).symm
      rw [onMap_eq pos,e]; exact hav
    · have e : (fun r : Row => !((xN j).testBit r.val)) = inv (observe (W (xN j))) := by
        funext r; exact congrArg Bool.not (bit_W r _).symm
      rw [onMap_eq neg,e]; exact avail_inv hu hav
theorem mkMapSlice {u R T R' E' G d L vs flip} (m : Nat → Nat)
    (hB' : baseOK G R' E' = true) (hL : LowN u R' G L)
    (h : sliceMapChk u m R T R' G d vs flip = true) : SliceProp u R T (d,L,vs,flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceMapChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hvs⟩, haxes⟩, hr⟩ := h
  let f := mappedRow m
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (m r.val % 64) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact mapAvail (haxes i hi)
  refine ⟨⟨f,rootsW R',hdom,hav,?_,?_⟩,hvs⟩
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
def tieRow (vs : List Nat) (d j : Nat) (inv : Bool) (r : Nat) : Nat :=
  let w := rowOf vs 0 r
  Nat.lor w (if w.testBit j ^^ inv then 2^d else 0)
namespace Packed
abbrev BitStream := Nat × Nat × List Nat
def refill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1+63, ws)
def advance (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n,s.2.1-n,s.2.2)
def readHints (code : Nat → Nat × Nat) : Nat → Nat → BitStream → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | n+1, fresh, input, acc =>
    let s := refill input
    let a := code s.1
    let bits := s.1 >>> a.2
    if a.1 = 8192 then readHints code n fresh (advance s (a.2+13)) ((bits &&& 8191)::acc)
    else if a.1 = 8193 then readHints code n (fresh+1) (advance s a.2) (fresh::acc)
    else if a.1 = 8194 then readHints code n fresh (advance s (a.2+4)) (pushRep (acc.headD 0) ((bits &&& 15)+4) acc)
    else readHints code n fresh (advance s a.2) (a.1::acc)
def hints (code : Nat → Nat × Nat) (ops fresh : Nat) (data : List Nat) : List Nat :=
  readHints code ops fresh (0,0,data) []
def readState (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse,st)
  | n+1, st, acc =>
    let s := refill st
    let word := get16D words (s.1 &&& ((1 <<< width)-1))
    readState words width n (advance s width) (word::acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def readStates (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let used := maskWords roots s.1
    let p := readState words width ((s.1 >>> nw) &&& 15) (advance s (nw+4)) []
    mergeWords used p.1 :: readStates roots words width nw n p.2
def states (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  readStates roots words width roots.length n (0,0,data)
def readWords (palette : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let m := (1 <<< width)-1
    let p := get16D palette (s.1 &&& m)
    let q := get16D palette ((s.1 >>> width) &&& m)
    let t := refill (advance s (2*width))
    let r := get16D palette (t.1 &&& m)
    let v := get16D palette ((t.1 >>> width) &&& m)
    (p + (q <<< 16) + (r <<< 32) + (v <<< 48)) :: readWords palette width n (advance t (2*width))
def words (palette : List (List Nat)) (w n : Nat) (data : List Nat) : List Nat :=
  readWords palette w n (0,0,data)
def readCuts : Nat → BitStream → List (Nat × List (Nat × Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let v := s.1
    let j := v &&& 63
    let len := (v >>> 6) &&& 3
    let a := ((v >>> 8) &&& 3, (v >>> 10) &&& 7, (v >>> 13) &&& 7)
    let b := ((v >>> 16) &&& 3, (v >>> 18) &&& 7, (v >>> 21) &&& 7)
    (j, if len = 0 then [] else if len = 1 then [a] else [a,b]) :: readCuts n (advance s (8 + 8*len))
def readPairs : Nat → BitStream → List (Nat × Nat) × BitStream
  | 0, s => ([],s)
  | n+1, st =>
    let s := refill st
    let tail := readPairs n (advance s 12)
    ((s.1 &&& 63,(s.1 >>> 6) &&& 63)::tail.1,tail.2)
def readCores : Nat → BitStream → List (List (Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let t := readPairs (s.1 &&& 15) (advance s 4)
    t.1 :: readCores n t.2
end Packed
theorem weakenMapLower {u R T h l} (bound : l ≤ h) (proof : LowN u R T h) : LowN u R T l :=
  fun p b hr ha => Nat.le_trans bound (proof p b hr ha)

def wBank : List (List Nat) := [[0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xf0f00000f0f0,0xf000f000f000f000,0xffffccccffffcccc,0xf0f00000f0f00000,0xcc00cc00cc00cc00,0xcccc0000cccc,0xf000f000f000f0,0xcccccccc,0xf0f0c0c0f0f0c0c0,0xffffffffcccccccc,0xa0a0a0a0a0a0a0a,0xaaaaaaaa00000000,0xaa00aa00aa00aa00,0xaaaaaaaa],[0xa0a0a0a0a0a0a0a0,0xff000000ff00,0x5050505050505050,0xc0c00000c0c00000,0xffffffffffff0000,0xf0f0f0f000000000,0xff000000ff000000,0xc0ccccc0c0ccccc,0xc000c000c000c000,0x5555555500000000,0xffffffffaaaaaaaa,0xa0a0a0aaaaaaaaa,0x3030f0f03030f0f0,0xff00cc00ff00cc00,0xffffffffc0c0c0c0,0xf0f0f0f0],[0x5500550055005500,0xc0c0f0f0c0c0f0f0,0xcc000000cc000000,0x3030303030303030,0x50f050f050f050f0,0x4444444444444444,0xf0f0f0f0f0f00000,0xffffffff44444444,0xcc00cc00cc00cc,0xaaa0aaa0aaa0aaa,0xfafafafaaaaaaaaa,0xee00ee00ee00ee00,0xf00ff000f00ff00,0xffffc0c0ffffc0c0,0xeeeeeeeeeeeeeeee,0x30f0f0f030f0f0f0],[0xfcfcccccfcfccccc,0xff00ff0000000000,0x8888888888888888,0xfafafafa00000000,0xfafafafafafafafa,0x3300330033003300,0xffffcccc,0xffff00000000,0xf500f500f500f500,0xc0c00000c0c0,0xf0f0f000f0f0f0,0x3300ff003300ff00,0xffffffff0000f0f0,0xc0f0c0f0c0f0c0f0,0xf000c000f000c000,0xfffffffff0f00000],[0xffffffff55550000,0xcccccccc00000000,0xc0c0c0c0,0xa0aaaaa0a0aaaaa,0xf0f0f0f00000000,0xaaaa0000aaaa,0xcccc0c0ccccc0c0c,0xfffffffff0f0f0f0,0xcccccc00cccccc,0xfa00fa00fa00fa00,0xfafafafa,0xffffffffcccc0000,0xaaaaffff00000000,0x3f003f003f003f00,0x55ff44cc55ff44cc,0xcc00cc00ff00ff00],[0xf0f0f0f0c0c0c0c0,0xf0f0f0f00000f0f0,0xaaaaaaaaa0a0a0a0,0xf000f000ff00ff00,0xcccc0000cccccccc,0xc8c8c8c8c8c8c8c8,0xc4c4c4c4c4c4c4c4,0x3f00ff003f00ff00,0xff000f00ff000f00,0xf0f0f0f030303030,0x5555555550505050,0xc0c0c0c0cccccccc,0xeeeeeeee,0x3333000033330000,0xcccc00cccccc00cc,0xcf00cf00cf00cf00],[0xeaeaeaeaeaeaeaea,0xc0ccc0ccc0ccc0cc,0xccccccccc0c0c0c0,0xcccccccccccc,0xff000000ff0000,0xcc00ff00cc00ff00,0x3f3f00003f3f0000,0xc0c00000eaeaaaaa,0xcccc0000eeeeaaaa,0xf0f0f0f050505050,0x2222aaaa2222aaaa,0xcccc0000ffff0000,0xc0c0c0ccccccccc,0xf000f000f000f00,0xa0f0a0f0a0f0a0f0,0xc0c0c0c0c0c0c0c],[0xff00cc00ff00cc,0xccccccc0ccccccc,0xfaaafaaafaaafaaa,0xf0000000f0000000,0xf0f0f0f0a0a0a0a0,0xcccccccc0000cccc,0xeeeeaaaaeeeeaaaa,0x30f030f030f030f0,0xff000000ff00ff00,0xf0fffff00000000,0xff00aa00ff00aa00,0xccccfcfcccccfcfc,0x44cc44cc44cc44cc,0xffffffff0000cccc,0xcccccccc44444444,0xffff000000000000],[0xfff0ff00fff0ff00,0xffff00ccffff00cc,0xcc00cccccc00cccc,0xffccffccffccffcc,0xf0f03030f0f03030,0xf0fffff0c0ccccc,0xc0c00000cccccccc,0xffffffffc0c00000,0x4444cccc4444cccc,0xffffaaaaffffaaaa,0xaa00ff00aa00ff00,0xa000a000a000a000,0x44444444cccccccc,0xffff3333ffff0000,0xf000ff00f000ff00,0xffff0000f0f00000],[0xffc0ffc0ffc0ffc0,0xccff0000ccff0000,0xccc0ccc0ccc0ccc,0xa000b030a000b030,0xf5f5f5f5a0a0a0a0,0xee00aa00ee00aa00,0xa0a2a2a0a0a2a2a,0xeaeaeaeac0c0c0c0,0xf000c000f000c0,0xf5f5f5f500000000,0x50505050f0f0f0f0,0xa0aaa0aaa0aaa0aa,0xa0a0a0a0aaaaaaaa,0x8888cccc8888cccc,0xfafa0000fafa0000,0xfafa0000fafa],[0xf5f50000f5f50000,0x88888888cccccccc,0x3333333300000000,0xf0000000f000,0xcc00cccccccccc,0xfc00fc00fc00fc00,0xf0f00000ffff0000,0xffcccc00ffcccc,0xffff3300ffff3300,0xc000f0f0c000f0f0,0xc000ccccc000cccc,0xc0f000f0c0f000f0,0xc0000000c0000000,0xaaaa0a0aaaaa0a0a,0xbbbbbbbb00000000,0xf5f55555f0f00000],[0xc0c0c0c0ffffc0c0,0x3333cccc3333cccc,0x3000f0003000f000,0x3333ffff00000000,0xff00c000ff00c000,0xaaaafafaaaaafafa,0xe000e000e000e000,0xcccc8888cccc8888,0xcccc4444cccc4444,0xffff0a0affff0a0a,0xfafaaaaafafaaaaa,0xccccc0c0ccccc0c0,0xc0c0ccccc0c0cccc,0xffff0000f0f0,0xffff0f0fffff0000,0xcccccccccccc0000],[0xfc00cc00fc00cc,0xfff0ccc0fff0ccc,0xc000c000c000c0,0xc0c0ffc0c0c0ffc0,0xf000f0f0f000f0f0,0x30f0f0f010f050f0,0x3232fafa3232fafa,0xf030f000f030f0,0xd0d05050d0d05050,0xa0a08080a0a08080,0xcfcf0f0fcccc0000,0xf050f000f050f0,0xaaaaaaaa0000aaaa,0xf0f05050f0f05050,0x2222f2f22222f2f2,0x55ff000055ff0000],[0xaa00faf0aa00faf0,0xaaaafafa0000f0f0,0xf0f000f0f0f000f0,0xfcfcf0f0fcfcf0f0,0x3030c0c03030c0c0,0xcc000000ff00ff00,0x55550000ffff0000,0xaaaa0000ffff0000,0xea00ea00ea00ea00,0xc000c000ff00ff00,0xcfcf0000cfcf0000,0xffffffff30303030,0xffffffff33330000,0xffff000033330000,0xc0c0ffffc0c0c0c0,0xff00f000ff00f000],[0xf0f0000ffff0000,0xf0ff0000f0ff0000,0xffff0f00ffff0f00,0x3030f0f00000f0f0,0xc000c000cccccccc,0xfcfcfcfccccccccc,0xaaaa0000aaaa0000,0xfcfcfcfcfcfcfcfc,0xecececececececec,0xfff0fff0fff0fff0,0xaff0ace0aff0ace,0xffc0c000ffc0c0,0xace0ace0ace0ace,0xf000f030f000f030,0xff00ffccff00ffcc,0xc0cc00ccc0cc00cc],[0xff330000ff330000,0xc0ff0000c0ff0000,0xff003f00ff003f00,0xcc00ccc0cc00ccc0,0xaa00aaaaaa00aaaa,0xffffff00ffffff00,0xff00fff0ff00fff0,0xfffff000fffff000,0xafa3afa0afa3afa,0xcc000000ee00aa00,0x11ff44cc11ff44cc,0xce000a00ee00aa00,0xa0a0a0affffcece,0x54fc44cc54fc44cc,0xc0c00000e0e0a0a0,0xf5f5d5d5f0f0c0c0],[0x10f050f010f050f0,0xc0c03030c0c03030,0xffffffff50504040,0xcece0a0aeeeeaaaa,0xea00c000ea00c000,0x40f040f040f040f0,0xaaaaaaaa88888888,0x8a8a8a8a8a8a8a8a,0x5fff4ccc5fff4ccc,0xfafafafa50505050,0xfafafafac8c8c8c8,0xfafac8c8fafac8c8,0xcece0a0acece0a0a,0xf5f5c4c4f5f5c4c4,0xa0a0a0acececece,0xfafaaaaaf0f00000],[0x55554444ffffcccc,0xaaaa8888ffffcccc,0xfa00aa00fa00aa00,0xfc00cc00fc00cc00,0xcfcfcfcfcfcf0000,0xff0fcc0cff0fcc0c,0xfcfccccc,0xe0e0a0a0e0e0a0a0,0xfc00f000fc00f000,0xcf000f00cf000f00,0xcfcc0f00cfcc0f00,0xf0ffc0ccf0ffc0cc,0xfafaeaeafafaeaea,0x5050404050504040,0xfffffffff0f0c0c0,0xf0f0c0c0],[0xf0f0c0cffffcccc,0x3333ffff3030f0f0,0xffffccccf0f0c0c0,0xf0f0c0c0ffffcccc,0xff00ccffffcccc,0xf0f0f0f000003030,0xaaaaaaaaa000a000,0x5050f0f05050f0f0,0x8800880088008800,0x7777000077770000,0xeaeac0c0eaeac0c0,0x8888f8f88888f8f8,0xeeee0000eeee0000,0xeeeeeeee00000000,0xe0eeeee0e0eeeee,0xdddd0000dddd0000],[0xd0d0d0d0d0d0d0d0,0xc0c0eaeac0c0eaea,0xa000f000a000f000,0xa0a0f0f0,0xa0a0f0f0a0a0f0f0,0xbbbb0000bbbb0000,0xf0f0f0f040404040,0xd5d5c0c0d5d5c0c0,0x4444f4f44444f4f4,0x5f005f005f005f00,0x500ff000500ff00,0xa00ff000a00ff00,0xaf00af00af00af00,0xffffffff50505050,0xafafafaf00000000,0xeecceecceecceecc],[0xeac0eac0eac0eac0,0xaaffaaff00000000,0x55005500ff00ff00,0x55555555cccccccc,0xffff000055550000,0xc0c0c0c0eaeaeaea,0xf0f0aaaafafa,0xaa00aa00ff00ff00,0xd5d5d5d5c0c0c0c0,0x5555f5f50000f0f0,0x2a2aaaaa2a2aaaaa,0x3f3fffff00000000,0xc000ff00c000ff00,0xa0aaaaaaaaaaaaa,0xffff3f3fffff0000,0xf0f0f0f0f0f0],[0xffff0000cccc0000,0xffc0ffc0c0c0c0c0,0xffffffff40404040,0x300ff000300ff00,0xfcfc0000fcfc0000,0xf300f300f300f300,0xc00ff000c00ff00,0xf3f30000f3f30000,0x33ff000033ff0000,0xccccfcfc0000f0f0,0xf0f0ccccfcfc,0x3030ffff30303030,0xff00fff00000f0f0,0xff0000ffff0000,0xaaaafafa,0xaaaaaa00aaaaaa],[0xf000f00ff00ff00,0xff00ff00ff00,0xffff0000,0x5000500050005000,0xc000f000c000f000,0x3000300030003000,0x3300ff000000ff00,0xaaa0aaaaaaaaaaa,0xf000f0f0f0f0f0,0xfffffffff000f000,0xf00ff000000ff00,0x8080808080808080,0x5555000055550000,0xc0c0c0c000000000,0xfffff0f0fffff0f0,0xf000f00000000000],[0xfff0fff00000000,0x2222222222222222,0xbbaabbaabbaabbaa,0xf444f444f444f444,0x3f30ff003f30ff00,0xaff0a0a0aff0a0a,0xfffcccc0fffcccc,0xcffcccc0cffcccc,0xf0f03000f0f03000,0xcfccccc0cfccccc,0x3f00ffc03f00ffc0,0xc000f030c000f030,0xf5c4f5c4f5c4f5c4,0xcc0ccccccc0ccccc,0xf030f030f030f030,0xffff00c0ffff00c0],[0xff3f0000ff3f0000,0xffff3f00ffff3f00,0xff00ffc0ff00ffc0,0xf0f0f000f0f0f000,0xc0c000c0c0c000c0,0xc0ffc0c0c0ffc0c0,0xc000c0c0c000c0c0,0xccf0fc00ccf0fc,0xffff0000ffff00,0xccffccccccffcccc,0xc0f0c0c0c0f0c0c0,0xc0f0f000c0f0f0,0xc0c0f0c0c0c0f0c0,0xfff00000fff0000,0xf0c0f0c0f0c0f0c0,0xaa22aa22aa22aa22],[0xcc000000cc0000,0xcc0ccc0ccc0ccc0c,0xffff4444ffff4444,0xffff5500ffff5500,0xaaaaffaaaaaaffaa,0xffaaffaaffaaffaa,0xe000b030e000b030,0xcc008800ff00aa00,0xcc00cc00ee00ff00,0xff00c800ff00c800,0xfa00c800fa00c800,0xff00c400ff00c400,0xf500c400f500c400,0xf5f5f5f5f5f50000,0xa0a0a0affff0a0a,0xcfcfffffcccccccc],[0xf0000000ff00ff00,0xf0f0f0f030300000,0xf0f03030f0f00000,0xffffffffd5d50000,0xff00ff00,0xff0fc000ff0fc000,0xfcfcc0c0fcfcc0c0,0x3333cccc,0xffffffff3333cccc,0xf000c000ff00cc00,0xaaffbbff00000000,0xeaeafafa00000000,0xee00aa00ee00ee00,0xce00ce00ee00ee00,0xff00cc00ff00c000,0xff00c000ff00cc00],[0xff008800ff008800,0x8080f0f08080f0f0,0x8800ff008800ff00,0x8888ff888888ff88,0x5555ffff4444cccc,0x88888888ffff8888,0xe0e0e0e0,0xcc008800cc008800,0xee000000ee00,0xee00ee0000000000,0x1010f0f01010f0f0,0x1100ff001100ff00,0xf0f0f0f000005050,0xeee0eee0eee0eee,0xee0eee0eee0eee0e,0xcfcf8a8acfcf8a8a],[0xeeee0e0eeeee0e0e,0xe0e0e0eeeeeeeee,0xccff88aaccff88aa,0xee00eeeeeeeeee,0xeeeeeeeeeeee,0xeeeeeeeeeeee0000,0xeeeeeeee0000eeee,0xcccc8888ffffaaaa,0x2020f0f02020f0f0,0x2200ff002200ff00,0xff005500ff005500,0x2222ff222222ff22,0xdddddddddddd0000,0xaaaacccceeee,0xbb00bb00bb00bb00,0x4040f0f04040f0f0],[0x4400ff004400ff00,0xff00ff0044004400,0xcccccccc44440000,0xffffffffffff4444,0x8888cccc,0xffff00004444,0xeeeeffffcccccccc,0x44440000cccccccc,0xf4f4f4f444444444,0x4444ff444444ff44,0xff44ff4444444444,0xddddcccc55550000,0xaaaaffff8888cccc,0xaaaaaaaaaaaa0000,0x44444444ffff4444,0x4444ffff44444444],[0xa000ff00a000ff00,0xffffc8c8ffffc8c8,0x404cccc0404cccc,0xffffffffc8c8c8c8,0xc8fac8fac8fac8fa,0xc8c8fafac8c8fafa,0xfafafafa0000fafa,0xc800c800c800c800,0xfa000000fa00,0xfefefefecccccccc,0x4040404cccccccc,0xc8c8c8c8,0xfafa,0xcececececececece,0xffffc4c4ffffc4c4,0x808cccc0808cccc],[0xffffffffc4c4c4c4,0xc400c400c400c400,0xf5000000f500,0xa0aff0a0a0aff0a,0xa0acece0a0acece,0xf5f5f5f5c4c4c4c4,0xa000f0f0a000f0f0,0xeeccaa00eeccaa00,0xaa00eeccaa00eecc,0x55ff55ff44cc44cc,0xaa00aa00eecceecc,0xa0a0f0f00000f0f0,0xaa00ff000000ff00,0x55555555aaaaaaaa,0xaaaaffaa0000ff00,0xeeeeaaaacccc0000],[0xaaaaeeee0000cccc,0xaaaaaaaacccccccc,0xcc00cc00ee00ee00,0xf0f0a0a0f0f0,0xff00aaaaffaa,0xffffcccc55554444,0xccccaaaaeeee,0x5050f0f00000f0f0,0x5500ff000000ff00,0x5555ff550000ff00,0xdddd5555cccc0000,0x5555dddd0000cccc,0xf0fcccc0f0fcccc,0xff003300ff003300,0xf3f3c0c0f3f3c0c0,0xf3f3f3f3c0c0c0c0],[0xfcfcccccf0f00000,0x4c4ccccc4c4ccccc,0xeaea0000eaea0000,0xeaeaeaea,0xd5d50000d5d50000,0xaf00ff00af00ff00,0x8c8ccccc8c8ccccc,0xafafffff00000000,0xc00cc000c00cc00,0xeaeaaaaaeaeaaaaa,0xffffffff0000c0c0,0x3030000030300000,0xffffffff3f3f0000,0xeaeaeaeaaaaaaaaa,0xc0ccccccccccccc,0xffff0000c0c00000],[0xc0ccccc,0xffff00003f3f0000,0xffc0c0c0ffc0c0c0,0xffffc0c0c0c0c0c0,0xc0c00000c0c0c0c0,0xcc00c000cc00c000,0xfc000000fc00,0xffffffffccccc0c0,0xccffc0f0ccffc0f0,0xfcfcfcfcfcfc0000,0xfcfcfcfc0000fcfc,0xc000cc00c000cc00,0xf3000000f300,0xffffffffc0c0cccc,0xc0cff0c0c0cff0c,0xf0f0ffffc0c0cccc],[0xc0c0c0cffff0c0c,0x3000ff003000ff00,0x3030ff303030ff30,0xccccf0f0ccccf0f0,0x8888c8c88888c8c8,0xaa00fa00aa00fa00,0xaaaafafa00000000,0x4444c4c44444c4c4,0xcc00fc00cc00fc00,0xccccfcfc,0xcc000c00cc000c00,0x3300f3003300f300,0xffffffffcccc0c0c,0xcccccccc0000c0c0,0xc0c0cccccccc,0xcc00fcf0cc00fcf0],[0x3300f3f03300f3f0,0xffff0f0fcccc0c0c,0x3333f3f30000f0f0,0xcc000000cccccccc,0x3000f0f03000f0f0,0xccccffcc0000ff00,0xccffccffccff0000,0xff00ccccffcc,0x3300ffff33003300,0xf0f0fff00000ff00,0xccffccffc0f0c0f0,0x3333333330303030,0xf0fff0f0000ff00,0xcfcfcfcfcccccccc,0xffffffff3030f0f0,0x3030f0f0],[0xf0f0f0f0c0c00000,0x3333ffff0000cccc,0xfcfcf0f0cccc0000,0xffccff00cccc0000,0xf003f000f003f00,0xaa008800aa008800,0x5500440055004400,0xf000c000f000c00,0xff00cc0000000000,0xeaeafafaeaeafafa,0xa0a8a8a0a0a8a8a,0xf00cf000f00cf00,0xffffffffc0c0f0f0,0xc0c0f0f0,0xf0f0f0f00000c0c0,0xf00cfcc0f00cfcc],[0xf0f0fcfc0000cccc,0xccccffffc0c0f0f0,0xf0fcfcf0000cccc,0xff00ffcc0000cccc,0x33330000ffff0000,0xc0c0f0f00000f0f0,0xcc00ff000000ff00,0xffffcccccccc,0xccccccccffff0000,0xf0fff0ffc0ccc0cc,0xf0f0f0fcccccccc,0xf0f0f0f0cccccccc,0xf0f03030f0f0,0xf0f0c0c0f0f0,0xf000f00cfcccfcc,0xc0c0f0f0c0c0c0c0],[0xeeeeaaaaeeeeeeee,0xc000c000f000f000,0xf0f0f000f000f0,0xcc000000cc00cc00,0xcc000000ff00,0xf000fffff000f000,0xf0ffff00f000f0,0x4ccc4ccc4ccc4ccc,0xc888c888c888c888,0xc444c444c444c444,0xccccc000ccccc000,0xffff0cccffff0ccc,0xcccc0ccccccc0ccc,0xfaaafaaaaaaaaaaa,0xccc0ccccccccccc,0x5555555550005000],[0xccccccccc000c000,0xffff0fffffff0000,0xffffc0ccffffc0cc,0xc00cccc0c00cccc,0xffffffffc0ccc0cc,0xcecececeeeeeeeee,0xc4c4c4c444444444,0xf000ff000000ff00,0xf0f0f0ff0f0f0f0,0xff000f00ff00,0xffffccccffffc0c0,0xcccc0c0ccccc,0xffffc0c0ffffcccc,0xc0ccccc0000cccc,0xc000c000cc00cc00,0xf0000000ff00],[0xf000f0f00000f0f0,0x5500ff005500ff00,0x8888000088880000,0xffff8888ffff8888,0x8888888800000000,0xffffffff88888888,0x5555ffff00000000,0xe0e0e0e0e0e0e0e0,0xdd00dd00dd00dd00,0xffffffff0000aaaa,0xdddddddd00000000,0x4c4c4c4c4c4c4c4c,0xa0a0a0a000000000,0xffffffffa0a0a0a0,0xa0a0a0a0,0x5f5f5f5f00000000],[0xffffffff0a0a0a0a,0x8c8c8c8c8c8c8c8c,0xaa00aa0000000000,0x55ff55ff00000000,0x88cc88cc88cc88cc,0xeeeeeeeecccccccc,0xcccccccc88888888,0xcccccccceeeeeeee,0x88888888,0xa0a0a0a0f0f0f0f0,0x4040404040404040,0xa8a8a8a8a8a8a8a8,0xfcfc0000fcfc,0xfcfcfcfc00000000,0xfcfcfcfc,0xa0a0aaaaa0a0aaaa],[0xffff0c0cffff0c0c,0xffffffff0c0c0c0c,0xf0f0ffff00000000,0xf0f00000f0f0000,0xcfcfcfcf00000000,0xffff0f0f00000000,0xcc00cc0000000000,0xffffff00000000,0x88aa88aa88aa88aa,0xccffccff00000000,0xcccc000000000000,0xaaaa8888aaaa8888,0xffffcccc00000000,0x8888aaaa8888aaaa,0xccccffff00000000,0xaaaaaaaaaaaa],[0xffffccccffff0000,0x88888888aaaaaaaa,0xc0c0c0c0f0f0f0f0,0xfcccfcccfcccfccc,0xf0fff0ff00000000,0xaaaaaaaa0a0a0a0a,0xf0f0,0xcccccccc0c0c0c0c,0xaa00aaaaaaaaaa,0xffccffcccccccccc]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[(n0_T,[])],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 1 3 2 2 4 (mkRep 2 2) (2^(2*2)-1) n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := Packed.states n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x606060606060606
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[(n1_T,[])],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4]
def n1_QM : List Nat := [1,8,0x10,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := Packed.states n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x1818181818181818
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[(n2_T,[])],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [8,0x10]
def n2_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d4_0 := Packed.states n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_0 : LevelN true n2_T 4 n2_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 3) rfl rfl (by decide +kernel)
def n2_d4 : List (List Nat) := n2_d4_0
theorem n2_l4 : LevelN true n2_T 4 n2_d4 := n2_l4_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 := lowSearch n2_B n2_l4 (by decide +kernel)

def n3_T : Nat := 0x1a1a1a1a1a1a1a1a
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[(n3_T,[])],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,8,0x10]
def n3_QM : List Nat := [1,4,0x20,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := Packed.states n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2828282828282828
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[(n4_T,[])],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,0x20]
def n4_QM : List Nat := [1,2,4,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := Packed.states n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x2c2c2c2c2c2c2c2c
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[(n5_T,[])],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [4,8,0x20]
def n5_QM : List Nat := [1,2,0x10,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := Packed.states n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n7_T : Nat := 0x3e3e3e3e3e3e3e3e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[(n7_T,[])],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,0x10,0x20]
def n7_QM : List Nat := [1,0x40,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := Packed.states n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0x6e6e6e6e6e6e6e6e
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[(n8_T,[])],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,0x20,0x40]
def n8_QM : List Nat := [1,0x10,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d3_0 := Packed.states n8_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x7e7e7e7e7e7e7e7e
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[(n9_T,[])],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,0x10,0x20,0x40]
def n9_QM : List Nat := [1,0x80]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 1 3 6 2 4 (mkRep 2 6) (2^(6*2)-1) n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n9_d4_0 := Packed.states n9_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 := lowSearch n9_B n9_l4 (by decide +kernel)

def n19_T : Nat := 0x6ee06ee06ee06ee
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[(n19_T,[])],[[],[0]],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400]
def n19_QM : List Nat := [1,0x10,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d4_0 := Packed.states n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 0 []) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 := lowSearch n19_B n19_l4 (by decide +kernel)

def n22_T : Nat := 0x8b808b808b808b8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[(n22_T,[])],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n22_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d4_0 := Packed.states n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 0 []) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 := lowSearch n22_B n22_l4 (by decide +kernel)

def n25_T : Nat := 0xaa80aa80aa80aa8
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[(n25_T,[])],[[],[2]],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,0x20,0x80,0x200,0x800]
def n25_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d4_0 := Packed.states n25_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 0 []) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 := lowSearch n25_B n25_l4 (by decide +kernel)

def n28_T : Nat := 0xbba0bba0bba0bba
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[(n28_T,[])],[[],[2]],[1,3,4,5,7,8,9,11],[0,2,6,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,8,0x10,0x20,0x80,0x100,0x200,0x800]
def n28_QM : List Nat := [1,4,0x40,0x400,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d4_0 := Packed.states n28_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 0 []) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 := lowSearch n28_B n28_l4 (by decide +kernel)

def n29_T : Nat := 0xbfa0bfa0bfa0bfa
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[(n29_T,[])],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x100,0x200,0x800]
def n29_QM : List Nat := [1,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 1 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d4_0 := Packed.states n29_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 0 []) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 := lowSearch n29_B n29_l4 (by decide +kernel)

def n30_T : Nat := 0x18a818a818a818a8
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0x3333333333333333,4,[2,0,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,5,[0,1,2],false),(0x3030303030303030,3,[0,3],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n30_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n30_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n0_B n0_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[(n30_T,[])],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,0x20,0x80,0x800,0x1000]
def n30_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 4 5 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[2,1,0,5,6,3,7,8,9]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n30_st := Packed.states n30_I wBank 10
def n30_d3_0 := n30_st 1 [0xce821]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 0 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
def n30_d4_0 := n30_st 2 [0x30408ce81d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 := levelStep_fast (nl := 1) (nx := n30_x3) (decHints n30_P 2 [0x33]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxHeartbeats 0 in
theorem n30_len4 : 2 = n30_d4.length := by decide +kernel
def n30_d5_0 := n30_st 5 [0x7c101f5c47c2e1f,0x62e09]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 := levelStep_fast (nl := 2) (nx := n30_x4) (decHints n30_P 9 [0x105114423]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
def n30_x5 := toC16 n30_d5
set_option maxHeartbeats 0 in
theorem n30_len5 : 5 = n30_d5.length := by decide +kernel
def n30_d6_0 := n30_st 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 := levelStep_fast (nl := 5) (nx := n30_x5) (decHints n30_P 24 [0x252121e071162432,0x100180020]) n30_cfg n30_l5 n30_len5 rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 := lowSearch n30_B n30_l6 (by decide +kernel)

def n40_T : Nat := 0x2afe2afe2afe2afe
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[(n40_T,[])],[[],[1]],[1,2,3,4,5,6,7,9,11,13],[0,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t := mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x800,0x2000]
def n40_QM : List Nat := [1,0x100,0x400,0x1000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 1 63 10 6 64 (mkRep 6 10) (2^(10*6)-1) n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_P : List (List Nat) := [[0]]
def n40_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n40_d4_0 := Packed.states n40_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n40_P 0 []) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 := lowSearch n40_B n40_l4 (by decide +kernel)

def n45_T : Nat := 0x3efe3efe3efe3efe
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := []
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by simp [n45_Z]
def n45_C : List (Nat × List (Nat × Nat × Nat)) := []
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[(n45_T,[])],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t := mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n45_QM : List Nat := [1,0x100,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 0 1 15 12 4 16 (mkRep 4 12) (2^(12*4)-1) n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_P : List (List Nat) := [[0]]
def n45_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n45_d4_0 := Packed.states n45_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n45_P 0 []) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 := lowSearch n45_B n45_l4 (by decide +kernel)

def n46_T : Nat := 0x6eea6eea6eea6eea
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
def n46_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf000f000f000f000,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n46_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 4) n46_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 8) n46_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 12) n46_B n0_B n0_L (by decide +kernel)
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[(n46_T,[])],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t := mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n46_QM : List Nat := [1,4,0x10,0x100,0x1000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 4 5 63 10 6 64 (mkRep 6 10) (2^(10*6)-1) n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_P : List (List Nat) := [[0,2,1,6,5,7,8,3]]
def n46_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n46_st := Packed.states n46_I wBank 10
def n46_d4_0 := n46_st 1 [0x6e1b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n46_P 0 []) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_d4 : List (List Nat) := n46_d4_0
theorem n46_l4 : LevelN true n46_T 4 n46_d4 := n46_l4_0
def n46_x4 := toC16 n46_d4
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
def n46_d5_0 := n46_st 2 [0x487c101f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5_0 : LevelN true n46_T 5 n46_d5_0 := levelStep_fast (nl := 1) (nx := n46_x4) (decHints n46_P 2 [0x31]) n46_cfg n46_l4 n46_len4 rfl (by decide +kernel)
def n46_d5 : List (List Nat) := n46_d5_0
theorem n46_l5 : LevelN true n46_T 5 n46_d5 := n46_l5_0
def n46_x5 := toC16 n46_d5
set_option maxHeartbeats 0 in
theorem n46_len5 : 2 = n46_d5.length := by decide +kernel
def n46_d6_0 := n46_st 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6_0 : LevelN true n46_T 6 n46_d6_0 := levelStep_fast (nl := 2) (nx := n46_x5) (decHints n46_P 16 [0x279e0611532241e0,0x21]) n46_cfg n46_l5 n46_len5 rfl (by decide +kernel)
def n46_d6 : List (List Nat) := n46_d6_0
theorem n46_l6 : LevelN true n46_T 6 n46_d6 := n46_l6_0
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 7 := lowSearch n46_B n46_l6 (by decide +kernel)

def n60_T : Nat := 0xeac8eac8eac8eac8
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
def n60_Z : List SliceD := []
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by simp [n60_Z]
def n60_C : List (Nat × List (Nat × Nat × Nat)) := []
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[(n60_T,[])],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t := mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n60_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_P : List (List Nat) := [[0]]
def n60_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n60_d3_0 := Packed.states n60_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3_0 : LevelN true n60_T 3 n60_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n60_P 0 []) n60_cfg (LevelN_nil true n60_T 2) rfl rfl (by decide +kernel)
def n60_d3 : List (List Nat) := n60_d3_0
theorem n60_l3 : LevelN true n60_T 3 n60_d3 := n60_l3_0
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 4 := lowSearch n60_B n60_l3 (by decide +kernel)

def n65_T : Nat := 0x8b8b8a808b8b8a8
def n65_R : List Nat := [0,1,2,3,4]
def n65_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,4,20)]
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
def n65_Z : List SliceD := [(0x3333333333333333,5,[2,0,3,4],false),(0x1111111111111111,4,[2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x5050505050505050,4,[3,4,1],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0x3030303030303030,4,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n65_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 0) n65_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n65_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 4) n65_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n65_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 16) n65_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 4) n65_B n7_B n7_L (by decide +kernel)
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[(n65_T,[])],[[],[3]],[3,5,7,11,12,13,15,19,20,21,23,27],[0,1,2,4,6,8,9,10,14,16,17,18,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t := mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [8,0x20,0x80,0x800,0x1000,0x2000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000]
def n65_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x4000,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 7 8 1048575 12 20 1048576 (mkRep 20 12) (2^(12*20)-1) n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_P : List (List Nat) := [[2,1,4,0,5,8,6,3,14,9,15,10,11,18,16,17],[12,13]]
def n65_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n65_st := Packed.states n65_I wBank 10
def n65_d5_0 := n65_st 1 [0x2e43e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_0 : LevelN true n65_T 5 n65_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n65_P 0 []) n65_cfg (LevelN_nil true n65_T 4) rfl rfl (by decide +kernel)
def n65_d5 : List (List Nat) := n65_d5_0
theorem n65_l5 : LevelN true n65_T 5 n65_d5 := n65_l5_0
def n65_x5 := toC16 n65_d5
set_option maxHeartbeats 0 in
theorem n65_len5 : 1 = n65_d5.length := by decide +kernel
def n65_d6_0 := n65_st 6 [0x6e018fc351f8403f,0x2c3f0085e018]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_0 : LevelN true n65_T 6 n65_d6_0 := levelStep_fast (nl := 1) (nx := n65_x5) (decHints n65_P 14 [0x20004000260215]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6 : List (List Nat) := n65_d6_0
theorem n65_l6 : LevelN true n65_T 6 n65_d6 := n65_l6_0
def n65_x6 := toC16 n65_d6
set_option maxHeartbeats 0 in
theorem n65_len6 : 6 = n65_d6.length := by decide +kernel
def n65_d7_0 := n65_st 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l7_0 : LevelN true n65_T 7 n65_d7_0 := levelStep_fast (nl := 6) (nx := n65_x6) (decHints n65_P 44 [0x8141512171013113,0x1b0ba34393236303,0x6b05b404b3b02b20,0x242]) n65_cfg n65_l6 n65_len6 rfl (by decide +kernel)
def n65_d7 : List (List Nat) := n65_d7_0
theorem n65_l7 : LevelN true n65_T 7 n65_d7 := n65_l7_0
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 8 := lowSearch n65_B n65_l7 (by decide +kernel)

def n66_T : Nat := 0x8b8f8f808b8f8f8
def n66_R : List Nat := [0,1,2,3,4]
def n66_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,6,22)]
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
def n66_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 16) n66_B n22_B n22_L (by decide +kernel)
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[(n66_T,[])],[[]],[3,4,5,6,7,11,12,13,14,15,19,20,21,23,27],[0,1,2,8,9,10,16,17,18,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t := mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000]
def n66_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 1 2 131071 15 17 131072 (mkRep 17 15) (2^(15*17)-1) n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_P : List (List Nat) := [[2,3,4,5,6,7,0,8]]
def n66_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n66_st := Packed.states n66_I wBank 10
def n66_d3_0 := n66_st 1 [0x2e636]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l3_0 : LevelN true n66_T 3 n66_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n66_P 0 []) n66_cfg (LevelN_nil true n66_T 2) rfl rfl (by decide +kernel)
def n66_d3 : List (List Nat) := n66_d3_0
theorem n66_l3 : LevelN true n66_T 3 n66_d3 := n66_l3_0
def n66_x3 := toC16 n66_d3
set_option maxHeartbeats 0 in
theorem n66_len3 : 1 = n66_d3.length := by decide +kernel
def n66_d4_0 := n66_st 6 [0x38030c8ac000645c,0x4ac128de5c014322,0x14252700612]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 := levelStep_fast (nl := 1) (nx := n66_x3) (decHints n66_P 1 [0]) n66_cfg n66_l3 n66_len3 rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
def n66_x4 := toC16 n66_d4
set_option maxHeartbeats 0 in
theorem n66_len4 : 6 = n66_d4.length := by decide +kernel
def n66_d5_0 := n66_st 7 [0x7e000fc251f0643e,0x5178103700c6e378,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5_0 : LevelN true n66_T 5 n66_d5_0 := levelStep_fast (nl := 6) (nx := n66_x4) (decHints n66_P 12 [0x524130543210]) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_d5 : List (List Nat) := n66_d5_0
theorem n66_l5 : LevelN true n66_T 5 n66_d5 := n66_l5_0
def n66_x5 := toC16 n66_d5
set_option maxHeartbeats 0 in
theorem n66_len5 : 7 = n66_d5.length := by decide +kernel
def n66_d6_0 := n66_st 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l6_0 : LevelN true n66_T 6 n66_d6_0 := levelStep_fast (nl := 7) (nx := n66_x5) (decHints n66_P 10 [0x6667543210]) n66_cfg n66_l5 n66_len5 rfl (by decide +kernel)
def n66_d6 : List (List Nat) := n66_d6_0
theorem n66_l6 : LevelN true n66_T 6 n66_d6 := n66_l6_0
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 7 := lowSearch n66_B n66_l6 (by decide +kernel)

def n68_T : Nat := 0xbbafffa0bbafffa
def n68_R : List Nat := [0,1,2,3,4]
def n68_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,0,8),(4,6,22)]
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
def n68_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by
  simp only [n68_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 2) n68_B n40_B n40_L (by decide +kernel)
  · exact mkSlice (w := 0) n68_B n45_B n45_L (by decide +kernel)
def n68_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[(n68_T,[])],[[],[2]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,23,24,25,27],[0,2,16,18,22,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t := mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000]
def n68_QM : List Nat := [1,4,0x10000,0x40000,0x400000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 2 3 1023 22 10 1024 (mkRep 10 22) (2^(22*10)-1) n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_P : List (List Nat) := [[3,0,1,4,5,8]]
def n68_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n68_st := Packed.states n68_I wBank 10
def n68_d4_0 := n68_st 1 [0x7480653]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n68_P 0 []) n68_cfg (LevelN_nil true n68_T 3) rfl rfl (by decide +kernel)
def n68_d4 : List (List Nat) := n68_d4_0
theorem n68_l4 : LevelN true n68_T 4 n68_d4 := n68_l4_0
def n68_x4 := toC16 n68_d4
set_option maxHeartbeats 0 in
theorem n68_len4 : 1 = n68_d4.length := by decide +kernel
def n68_d5_0 := n68_st 3 [0x40fce91f8063f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l5_0 : LevelN true n68_T 5 n68_d5_0 := levelStep_fast (nl := 1) (nx := n68_x4) (decHints n68_P 2 [0]) n68_cfg n68_l4 n68_len4 rfl (by decide +kernel)
def n68_d5 : List (List Nat) := n68_d5_0
theorem n68_l5 : LevelN true n68_T 5 n68_d5 := n68_l5_0
def n68_x5 := toC16 n68_d5
set_option maxHeartbeats 0 in
theorem n68_len5 : 3 = n68_d5.length := by decide +kernel
def n68_d6_0 := n68_st 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l6_0 : LevelN true n68_T 6 n68_d6_0 := levelStep_fast (nl := 3) (nx := n68_x5) (decHints n68_P 8 [0x54301221]) n68_cfg n68_l5 n68_len5 rfl (by decide +kernel)
def n68_d6 : List (List Nat) := n68_d6_0
theorem n68_l6 : LevelN true n68_T 6 n68_d6 := n68_l6_0
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 7 := lowSearch n68_B n68_l6 (by decide +kernel)

def n72_T : Nat := 0x18f8c8c818f8c8c8
def n72_R : List Nat := [0,1,2,3,4]
def n72_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,21,29),(4,4,20)]
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
def n72_Z : List SliceD := [(0xff00ff00ff00ff00,7,[1,0,2,4],false)]
set_option maxHeartbeats 0 in
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n72_B n30_B n30_L (by decide +kernel)
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[(n72_T,[])],[[]],[3,6,7,11,14,15,19,20,21,22,23,27,28],[0,1,2,4,5,8,9,10,12,13,16,17,18,24,25,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t := mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [8,0x40,0x80,0x800,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x10000000]
def n72_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000,0x80000000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 1 2 524287 13 19 524288 (mkRep 19 13) (2^(13*19)-1) n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_P : List (List Nat) := [[0]]
def n72_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n72_d7_0 := Packed.states n72_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l7_0 : LevelN true n72_T 7 n72_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n72_P 2 [0x1cfe0]) n72_cfg (LevelN_nil true n72_T 6) rfl rfl (by decide +kernel)
def n72_d7 : List (List Nat) := n72_d7_0
theorem n72_l7 : LevelN true n72_T 7 n72_d7 := n72_l7_0
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 8 := lowSearch n72_B n72_l7 (by decide +kernel)

def n75_T : Nat := 0x2aaaeeea2aaaeeea
def n75_R : List Nat := [0,1,2,3,4]
def n75_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,6,22)]
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
def n75_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n75_B n40_B n40_L (by decide +kernel)
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[(n75_T,[])],[[],[2]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,23,25,27,29],[0,2,4,8,12,16,18,20,22,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t := mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000]
def n75_QM : List Nat := [1,4,0x10,0x100,0x1000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 1 2 16383 18 14 16384 (mkRep 14 18) (2^(18*14)-1) n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_P : List (List Nat) := [[0]]
def n75_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n75_d6_0 := Packed.states n75_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l6_0 : LevelN true n75_T 6 n75_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n75_P 2 [0x3e0]) n75_cfg (LevelN_nil true n75_T 5) rfl rfl (by decide +kernel)
def n75_d6 : List (List Nat) := n75_d6_0
theorem n75_l6 : LevelN true n75_T 6 n75_d6 := n75_l6_0
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 7 := lowSearch n75_B n75_l6 (by decide +kernel)

def n79_T : Nat := 0x3af0fac03af0fac0
def n79_R : List Nat := [0,1,2,3,4]
def n79_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,4,20)]
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
def n79_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[3,2,1,4],false),(0x5050505050505050,5,[1,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xa0a0a0a0a0a0a0a0,5,[1,3,4],false),(0x3333333333333333,4,[2,3,0,4],false),(0xaaaa0000aaaa0000,4,[2,3,1],false),(0xffff0000ffff,4,[2,3,0,1],false),(0x8888000088880000,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n79_B n46_B n46_L (by decide +kernel)
  · exact mkSlice (w := 4) n79_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 3) n79_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 18) n79_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 5) n79_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n79_B n60_B n60_L (by decide +kernel)
  · exact mkSlice (w := 17) n79_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n79_B n60_B n60_L (by decide +kernel)
  · exact mkSlice (w := 19) n79_B n0_B n0_L (by decide +kernel)
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,2)]),(0,[(0,0,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(3,0,3),(2,2,4)]),(0,[(3,0,2),(2,3,4)]),(6,[]),(0,[(0,0,3)]),(7,[]),(8,[])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[(n79_T,[])],[[],[1,2,3,2,1]],[6,7,9,11,12,13,14,15,20,21,22,23,25,27,28,29],[0,1,2,3,4,5,8,10,16,17,18,19,24,26,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t := mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000]
def n79_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x10000,0x20000,0x40000,0x80000,0x1000000,0x4000000,0x40000000,0x80000000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 14 15 65535 16 16 65536 (mkRep 16 16) (2^(16*16)-1) n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_P : List (List Nat) := [[1,5,4,0,7,6,17,21,15,18,26,16,27,20,30,10],[24,37,19,29,12,34,36,40,32,100,25,38,39,41,42,45],[2,22,65,67,69,23,98,8,31,63,35,33,43,61,44,46],[49,66,91,9,28,52,55,57,60,56,64,75,159,53,59,62],[58,175,71,72,73,79,83,77,89,90,104,93,109,115,116,117],[119,3,50,70,68,127,133,128,142,143,147,155,48,54,165,47],[171,170,172,182,185,78,80,189,184,85,87,186,94,95,96,51],[99,214,215,163,220,103,148,120,168,113,169,105,123,84,13,125],[135,136,134,150,158,160,164,166,154,152,176,178,183,76,190,192],[86,88,181,196,200,201,82,195,97,209,210,211,167,213,197,108],[161,218,219,102,216,221,222,199,118,212,121,230,229,106,110,111],[112,122,131,137,141,145,157,132,74,149,173,11,129,92,101,188]]
def n79_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n79_st := Packed.states n79_I wBank 10
def n79_d3_0 := n79_st 7 [0x4ea260081781868,0xae381144d29c8a0,0x144d3ac8aba05045,0x15cc02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l3_0 : LevelN true n79_T 3 n79_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n79_P 0 []) n79_cfg (LevelN_nil true n79_T 2) rfl rfl (by decide +kernel)
def n79_d3 : List (List Nat) := n79_d3_0
theorem n79_l3 : LevelN true n79_T 3 n79_d3 := n79_l3_0
def n79_x3 := toC16 n79_d3
set_option maxHeartbeats 0 in
theorem n79_len3 : 7 = n79_d3.length := by decide +kernel
def n79_d4_0 := n79_st 32 [0x3c0c2d0081c0026c,0x14e4e01022030d81,0x540727002761700c,0x1d43e0040c1c0d8b,0x14040182c32aec2f,0x82b9344d190073,0x495dc5e098e04d,0x712380053935780,0x2832af43d5e45e40,0x4800181732900098,0x481c994300182c32,0x4c0268602b9344d1,0x817934003ac9a09,0x24d5ec7a050444d0,0x1a05006009a40130,0x1da009]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l4_0 : LevelN true n79_T 4 n79_d4_0 := levelStep_fast (nl := 7) (nx := n79_x3) (decHints n79_P 18 [0xb7ba69965b0b0b88,0x82b77a2b1]) n79_cfg n79_l3 n79_len3 rfl (by decide +kernel)
def n79_d4 : List (List Nat) := n79_d4_0
theorem n79_l4 : LevelN true n79_T 4 n79_d4 := n79_l4_0
def n79_x4 := toC16 n79_d4
set_option maxHeartbeats 0 in
theorem n79_len4 : 32 = n79_d4.length := by decide +kernel
def n79_d5_0 := n79_st 108 [0x78040e0bc1c0025e,0xbc110185e0e0072,0x70040180c3e01824,0x7cbe0f806030073,0x406170810309c76,0x737002060507c2,0x185c2a00c2701832,0xbc02002061b05e0,0x38830180e3a01838,0x9c4101c5c2040e2,0x1c6c1780e2e15007,0xac7701c56010010,0xc55010182e8ca07,0x573bc7abe8f4900,0x2c278581415c060b,0x22b8fc4d01cba020,0x4b198282e8080993,0x2c80a2413c050e8,0x134810009abf00,0x10009a540004d3c0,0x1b405004283692,0x2c8003817404058,0x6d0006401cda4200,0x2028e24f0140601c,0x4f0b4182e9200c15,0x3a9000b93c8004c,0x1428339200b00,0x2c00004d5fc00269,0x4d60400268cc6117,0x12e8601613cf1000,0x67014060b0ce2687,0x2000ae5d0142c0a0,0x504c28368600993,0x26013c2d05800368,0x72000aac10005501,0x40b9b40019039369,0x431eb06001640501,0x56187ac28f5841e9,0x89a410044d3cc7,0x79020313587179e6,0x1523f010222685e3,0x1403174a717b102f,0x1893d0b80b0424f0,0x1e620024f208f42e,0x2c58bd8a1e988039,0x3d084282e9221413,0x126808018026d630,0x608fc011c09a0500,0x393ced1f8140196c,0x1543d6340]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l5_0 : LevelN true n79_T 5 n79_d5_0 := levelStep_fast (nl := 32) (nx := n79_x4) (decHints n79_P 95 [0x97bad7b71f660b88,0xbcd5bbd476c7682b,0xbed48bdd1ba4afb5,0xbfd4ec4dcfb3b1b3,0x8bfdab8c4fcab7c9,0xc9b81f9cbb6b0dbb,0xbcb1ccb91f4ab1c0,0xf3c2c462c0bfc6,0xd42d1d1200f3c3b9,0xd1b74d14c3c124c3,0xac4d4c3]) n79_cfg n79_l4 n79_len4 rfl (by decide +kernel)
def n79_d5 : List (List Nat) := n79_d5_0
theorem n79_l5 : LevelN true n79_T 5 n79_d5 := n79_l5_0
def n79_x5 := toC16 n79_d5
set_option maxHeartbeats 0 in
theorem n79_len5 : 108 = n79_d5.length := by decide +kernel
def n79_d6_0 := n79_st 87 [0x185e0180c2f0703e,0x112f01814178830,0x80617801030bc06,0x6038bc0600e5e0,0x3c070505e20c0e2f,0x45e0040e2f01c089,0x181f81c039780403,0x70b07e610fc901f8,0x14022582e3f04c7,0x69060017406000ba,0x174050449e000505,0x1cba020005d00400,0x5f01407278000,0x182e80a1417c16,0x6117490000ba0,0x740004cba028584f,0x49e000725d0b4002,0x5d058002e80a0b,0x4282780008974f50,0x2278be3f3d87e02,0x40113c640089e0b0,0x60089e2c0044f3d,0x6030505d0a002278,0x2e8903f0887e1d0f,0x397404018ba4180c,0x63c282f31c3f0180,0x42827b203f3107e,0x7e780504f2045e4,0x3a320224f2087a41,0x2f1900727802141,0x9343d1f8bc3d2a,0x400cbe018025f010,0x1c07e0e8fc0a1f80,0x7c651f9dc3f0847e,0x4082d9243f00c072,0x6447e01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l6_0 : LevelN true n79_T 6 n79_d6_0 := levelStep_fast (nl := 108) (nx := n79_x5) (decHints n79_P 418 [0xf93e03344f60b800,0xb1f5b0ac6c072ba1,0x4f3ba988b64f54fa,0x1b76dcc1f3b2b0b7,0xbe1fd1f0d2db5cdb,0xb9b403f1f0c6b6bb,0x23084f10302c304c,0xf40302f4d4c3d01d,0x594f409b5d412,0x50a4f410f2c05005,0xf71f4bd22f20f005,0x4fcbc4f411032fb4,0xf42f42d0dd30f5dd,0xf30f449be4f4ec40,0x10f054c62f50f452,0x60f7c5046d7c72f4,0x70f20f0505f9cf4f,0xf15f82f5090f480f,0xf4105a0fa2f92f25,0x2f6d35fc2f460fb2,0x2f2d0545fb0fc2fd,0x1f65ff2fc0f455fe,0x5fb0f03f9c4475f9,0x5f057de0f0d0f508,0xa0f81fc5fb5fa5f9,0x3f10520300213f30,0x51d5f501133f502,0xb453f4943f003bc3,0xfdbad47b8de5f9be,0xf16f06febcb2bf5,0x6f2003ec4726fccf,0x6f201f0373f63f33,0x4b8dcc0356f011f4,0xf4b0d5b4b8dbc63f,0x3f8d166f111bc122,0x76f01fccabfbcc17,0x6f1193f86f23f83f,0x1f2a6fa3f50f4a19,0xf2ed2fc9d240f1b1,0x1117d4bbb8b4b1b6,0x1c6f020393f1132f,0xf211eb15d26b3b22,0xb21f4441f2231f21,0x351fd6fb3f21fcb9,0xf151f031ff0f2020,0x41fdddc1c3f203e6,0x4ff3fe3f20003d3f,0xf1f6f421ccc300c0,0x317f407]) n79_cfg n79_l5 n79_len5 rfl (by decide +kernel)
def n79_d6 : List (List Nat) := n79_d6_0
theorem n79_l6 : LevelN true n79_T 6 n79_d6 := n79_l6_0
def n79_x6 := toC16 n79_d6
set_option maxHeartbeats 0 in
theorem n79_len6 : 87 = n79_d6.length := by decide +kernel
def n79_d7_0 := n79_st 15 [0x7a000fc0e1f0183e,0x61f8042f0087e000,0x447e140fc831f80,0x7c071f8083f0047e,0x40fc031]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l7_0 : LevelN true n79_T 7 n79_d7_0 := levelStep_fast (nl := 87) (nx := n79_x6) (decHints n79_P 466 [0x60b9e082e03333e0,0xf7e011f6c72b27f9,0x3337e004f7bf0fa3,0x9d1be3ffb5bac7e0,0xfa47f37f9e031f8b,0x54e03000353057,0xf11abc3fdbdc3b02,0x1c0c6b14f0200067,0x4c0077f1d3c2ca1f,0x14f2e05be0500b1f,0xd43f87f5d12f42f0,0xcdedbd7e097f20fa,0x1122100033350a7f,0x3e052e0f1f130f10,0xf112d000bb101e1,0xc10bb01e10005004,0x6d17c3e05ce0fd1e,0x1fac0b61f3032e01,0x9c2202f003b5c8c6,0x8c70f2b3f6bb7f11,0x27cd1fc7f90f80f2,0x220c3230302025b6,0x1f020d7f211e270f,0xf3335c0212125c1e,0x83f00db61f8c0000,0xb2f1a0f1a2fc0f22,0xf1c5cfb95cf3fd3f,0xd72f24f62f228ce7,0xf7f21103306d50f4,0x8f160f001f2f112,0xcb111cd4ba7b4b11,0x2b34f30301b0f111,0xf19c100ab1134f1b,0xf1224f112c221c0,0x7252f11c1fe0f21d,0x12280f23c303029d,0x28f118f7d1e2d0f,0x2113f2201f110f02,0x33f182f001110330,0x1d4b8b6c4b22d2f1,0xf113dbc1221190f1,0x3b53e030003530e2,0x2fbc7de0f00253f2,0x3f1141f000eb9,0x22db00033351e0eb,0x48f1151f000eb38f,0x2e0eb0053e0]) n79_cfg n79_l6 n79_len6 rfl (by decide +kernel)
def n79_d7 : List (List Nat) := n79_d7_0
theorem n79_l7 : LevelN true n79_T 7 n79_d7 := n79_l7_0
def n79_x7 := toC16 n79_d7
set_option maxHeartbeats 0 in
theorem n79_len7 : 15 = n79_d7.length := by decide +kernel
def n79_d8_0 := n79_st 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l8_0 : LevelN true n79_T 8 n79_d8_0 := levelStep_fast (nl := 15) (nx := n79_x7) (decHints n79_P 36 [0xb00965e30b3385e3,0xc1bafb1cac6c7fca,0x2b7b00ddb08b09d3,0xc5b6bbb0]) n79_cfg n79_l7 n79_len7 rfl (by decide +kernel)
def n79_d8 : List (List Nat) := n79_d8_0
theorem n79_l8 : LevelN true n79_T 8 n79_d8 := n79_l8_0
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 9 := lowSearch n79_B n79_l8 (by decide +kernel)

def n84_T : Nat := 0x3afa30403afa3040
def n84_R : List Nat := [0,1,2,3,4]
def n84_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
theorem n84_B : baseOK n84_T n84_R n84_E = true := by decide +kernel
def n84_Z : List SliceD := [(0x5555555555555555,5,[2,4,1,3],false),(0xcccccccccccccccc,5,[4,0,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[4,0,3,1],false),(0x5050505050505050,4,[4,1,3],false),(0x555500005555,4,[2,1,3],false),(0xf0f00000f0f0,4,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem n84_Z_ok : ∀ s ∈ n84_Z, SliceProp true n84_R n84_T s := by
  simp only [n84_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n84_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 2) n84_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 4) n84_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 4) n84_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n84_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n84_B n3_B n3_L (by decide +kernel)
def n84_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def n84_t : Tabs := (n84_C.map (mkCut true n84_Z),[(n84_T,[])],[[]],[6,12,13,17,19,20,21,22,23,25,27,28,29],[0,1,2,3,4,5,7,8,9,10,11,14,15,16,18,24,26,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_tp : TabsP true n84_R n84_T n84_t := mkTabsP (cutsGood n84_Z_ok (by decide +kernel)) (by decide +kernel)
def n84_PM : List Nat := [0x40,0x1000,0x2000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000]
def n84_QM : List Nat := [1,2,4,8,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000,0x10000,0x40000,0x1000000,0x4000000,0x40000000,0x80000000]
def n84_C16 := toC16 n84_t.cuts
def n84_K16 := toC16 (n84_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_cfg : DagCfg true n84_R n84_T n84_E n84_t 6 7 524287 13 19 524288 (mkRep 19 13) (2^(13*19)-1) n84_PM n84_QM n84_C16 n84_K16 := mkDagCfg n84_B n84_tp (by decide +kernel)
def n84_P : List (List Nat) := [[2,1,0,4,11,3,7,8,9,10,12,13,5,14,15,16],[17,18,19,20,21]]
def n84_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n84_st := Packed.states n84_I wBank 10
def n84_d5_0 := n84_st 8 [0x5e390f99317b242f,0x40195803020a67b8,0x6507c7b806471c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_0 : LevelN true n84_T 5 n84_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n84_P 0 []) n84_cfg (LevelN_nil true n84_T 4) rfl rfl (by decide +kernel)
def n84_d5 : List (List Nat) := n84_d5_0
theorem n84_l5 : LevelN true n84_T 5 n84_d5 := n84_l5_0
def n84_x5 := toC16 n84_d5
set_option maxHeartbeats 0 in
theorem n84_len5 : 8 = n84_d5.length := by decide +kernel
def n84_d6_0 := n84_st 15 [0x7e100fd951f84a3f,0x61f8463d0007a000,0xc7e038fc281f80,0x7c081b8103f00c6e,0x88fcf51]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_0 : LevelN true n84_T 6 n84_d6_0 := levelStep_fast (nl := 8) (nx := n84_x5) (decHints n84_P 37 [0x8000111001113736,0x1b0b0400505a4392,0x22b00044]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6 : List (List Nat) := n84_d6_0
theorem n84_l6 : LevelN true n84_T 6 n84_d6 := n84_l6_0
def n84_x6 := toC16 n84_d6
set_option maxHeartbeats 0 in
theorem n84_len6 : 15 = n84_d6.length := by decide +kernel
def n84_d7_0 := n84_st 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l7_0 : LevelN true n84_T 7 n84_d7_0 := levelStep_fast (nl := 15) (nx := n84_x6) (decHints n84_P 44 [0x3232827252026212,0x3b1312b10ba10149,0x1b0307b6b05b4b1,0x39b8b3]) n84_cfg n84_l6 n84_len6 rfl (by decide +kernel)
def n84_d7 : List (List Nat) := n84_d7_0
theorem n84_l7 : LevelN true n84_T 7 n84_d7 := n84_l7_0
set_option maxHeartbeats 0 in
theorem n84_L : LowN true n84_R n84_T 8 := lowSearch n84_B n84_l7 (by decide +kernel)

def n90_T : Nat := 0xaac8eac8aac8eac8
def n90_R : List Nat := [0,1,2,3,4]
def n90_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,14,30)]
theorem n90_B : baseOK n90_T n90_R n90_E = true := by decide +kernel
def n90_Z : List SliceD := [(0xffff0000ffff,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n90_Z_ok : ∀ s ∈ n90_Z, SliceProp true n90_R n90_T s := by
  simp only [n90_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n90_B n60_B n60_L (by decide +kernel)
def n90_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n90_t : Tabs := (n90_C.map (mkCut true n90_Z),[(n90_T,[])],[[]],[3,6,7,9,11,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,8,10,12,16,17,18,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_tp : TabsP true n90_R n90_T n90_t := mkTabsP (cutsGood n90_Z_ok (by decide +kernel)) (by decide +kernel)
def n90_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n90_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n90_C16 := toC16 n90_t.cuts
def n90_K16 := toC16 (n90_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_cfg : DagCfg true n90_R n90_T n90_E n90_t 1 2 131071 15 17 131072 (mkRep 17 15) (2^(15*17)-1) n90_PM n90_QM n90_C16 n90_K16 := mkDagCfg n90_B n90_tp (by decide +kernel)
def n90_P : List (List Nat) := [[0]]
def n90_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n90_d5_0 := Packed.states n90_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_l5_0 : LevelN true n90_T 5 n90_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n90_P 1 [0]) n90_cfg (LevelN_nil true n90_T 4) rfl rfl (by decide +kernel)
def n90_d5 : List (List Nat) := n90_d5_0
theorem n90_l5 : LevelN true n90_T 5 n90_d5 := n90_l5_0
set_option maxHeartbeats 0 in
theorem n90_L : LowN true n90_R n90_T 6 := lowSearch n90_B n90_l5 (by decide +kernel)

def n101_T : Nat := 0x3afafafa10f040c0
def n101_R : List Nat := [0,1,2,3,4,5]
def n101_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,7,15),(4,4,20),(5,1,33)]
theorem n101_B : baseOK n101_T n101_R n101_E = true := by decide +kernel
def n101_Z : List SliceD := [(0xff00ff00ff00ff00,8,[5,0,2,4,1],false),(0xff00ff0000ff00ff,9,[0,1,2,3,4],false),(0xffff0000ffff0000,7,[5,0,2,1,3],false),(0xaaaaaaaaaaaaaaaa,7,[5,2,4,1,3],false),(0xcccccccccccccccc,7,[5,0,2,4,3],false),(0xf0f0f0f0f0f0f0f0,7,[5,0,1,4,3],false),(0x50505050,4,[4,1,3],false),(0xf0f0f0f0,5,[4,1,0,3],false),(0xff000000ff000000,5,[5,0,2,1],false),(0x55005500,4,[2,1,4],false),(0xf000f000,4,[1,4,0],false),(0xcccccccc33333333,8,[0,1,2,3,4],false),(0xa0a0a0a0a0a0a0a0,5,[5,1,4,3],false),(0x5050505050505050,5,[5,1,4,3],false),(0xf000f000f000f000,5,[5,0,1,4],false),(0xffff0000ffff,6,[5,2,1,0,3],false),(0xcc00cc00cc00cc00,5,[5,0,2,4],false),(0x3333333333333333,6,[5,2,4,0,3],false),(0x5000500050005000,4,[5,1,4],false),(0xcc33cc33cc33cc33,8,[0,1,2,4,5],false),(0xff000000ff,4,[2,5,0,1],false),(0x33003300330033,4,[2,5,0,4],false),(0x50005000,3,[1,4],false)]
set_option maxHeartbeats 0 in
theorem n101_Z_ok : ∀ s ∈ n101_Z, SliceProp true n101_R n101_T s := by
  simp only [n101_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 8) n101_B n65_B n65_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,3,4] 5 3 false) n79_B n79_L (by decide +kernel)
  · exact mkSlice (w := 16) n101_B n66_B n66_L (by decide +kernel)
  · exact mkSlice (w := 1) n101_B n75_B n75_L (by decide +kernel)
  · exact mkSlice (w := 2) n101_B n66_B n66_L (by decide +kernel)
  · exact mkSlice (w := 4) n101_B n68_B n68_L (by decide +kernel)
  · exact mkSlice (w := 4) n101_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n101_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 24) n101_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 8) n101_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 12) n101_B n1_B n1_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,3,4] 5 1 false) n72_B n72_L (by decide +kernel)
  · exact mkSlice (w := 5) n101_B n40_B n40_L (by decide +kernel)
  · exact mkSlice (w := 4) n101_B n45_B n45_L (by decide +kernel)
  · exact mkSlice (w := 12) n101_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 0) n101_B n90_B n90_L (by decide +kernel)
  · exact mkSlice (w := 10) n101_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n101_B n90_B n90_L (by decide +kernel)
  · exact mkSlice (w := 12) n101_B n7_B n7_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,4,5] 3 1 false) n84_B n84_L (by decide +kernel)
  · exact mkSlice (w := 0) n101_B n60_B n60_L (by decide +kernel)
  · exact mkSlice (w := 0) n101_B n60_B n60_L (by decide +kernel)
  · exact mkSlice (w := 12) n101_B n0_B n0_L (by decide +kernel)
def n101_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[(2,2,4)]),(12,[]),(13,[]),(4,[(0,2,3)]),(14,[]),(0,[(0,2,3)]),(15,[]),(2,[(0,2,3)]),(16,[]),(4,[(0,2,4)]),(2,[(0,2,4)]),(17,[]),(0,[(3,0,4)]),(4,[(2,2,3)]),(0,[(2,2,3)]),(0,[(0,2,4)]),(4,[(3,0,1)]),(2,[(3,0,1)]),(4,[(0,0,1)]),(2,[(0,0,1)]),(0,[(3,1,4)]),(0,[(3,1,4),(1,0,5)]),(18,[]),(11,[]),(1,[(2,1,3)]),(1,[(0,1,2),(0,3,4)]),(11,[(0,2,4)]),(1,[(2,2,4),(0,2,4)]),(1,[(2,2,4)]),(1,[(0,2,4)]),(1,[(0,1,2),(0,3,5)]),(11,[(0,2,3)]),(11,[(2,2,3)]),(1,[(0,2,3)]),(11,[(3,1,4)]),(2,[(2,2,3)]),(2,[(2,1,2)]),(2,[(0,1,2)]),(11,[(3,1,3)]),(1,[(2,1,3),(0,1,3)]),(11,[(3,1,2)]),(1,[(3,1,2)]),(1,[(0,1,2)]),(1,[(3,1,3)]),(1,[(3,2,3)]),(1,[(1,1,3)]),(1,[(0,1,3)]),(2,[(3,0,1),(0,2,3)]),(4,[(3,0,1),(0,2,3),(1,5,6)]),(2,[(0,0,1),(0,2,3)]),(2,[(3,0,1),(0,2,3),(1,5,6)]),(19,[(0,1,2)]),(4,[(3,0,1),(0,2,4)]),(4,[(0,0,1),(0,2,4)]),(2,[(3,0,1),(0,2,4)]),(2,[(0,0,1),(0,2,4)]),(4,[(3,0,1),(2,1,2)]),(4,[(0,1,2),(0,0,1)]),(1,[(0,1,3),(1,1,3)]),(2,[(3,0,1),(2,1,2)]),(2,[(0,1,2),(0,0,1)]),(1,[(0,0,3)]),(4,[(2,1,2)]),(4,[(0,1,2)]),(1,[(2,2,3)]),(1,[(2,3,4)]),(19,[(0,1,3)]),(1,[(1,2,3)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(1,[(2,2,4),(0,1,3)]),(0,[(2,2,4)]),(20,[]),(21,[]),(1,[(2,1,4),(0,1,3)]),(1,[(0,1,3),(1,1,4)]),(1,[(0,3,4),(0,1,5),(1,1,4)]),(1,[(2,2,4),(0,3,4)]),(1,[(0,1,2),(0,1,3)]),(1,[(0,3,4),(2,2,5),(0,2,4)]),(1,[(0,1,2),(1,3,5),(0,1,3)]),(1,[(0,3,4),(2,1,5)]),(1,[(0,3,4),(0,1,5)]),(1,[(0,3,4),(2,2,5)]),(1,[(2,0,3)]),(5,[(2,2,3)]),(5,[(1,2,3)]),(5,[(0,2,3),(1,2,3)]),(5,[(0,2,3)]),(22,[]),(1,[(2,1,4)]),(1,[(1,1,4)]),(1,[(1,1,4),(0,3,5)]),(1,[(0,1,4),(1,1,4)]),(1,[(0,1,4)]),(1,[(2,2,4),(2,3,5)]),(5,[(3,2,3)]),(1,[(3,1,2),(2,3,5)]),(1,[(0,1,2),(1,3,5)]),(4,[(3,0,1),(0,2,3)]),(4,[(0,0,1),(0,2,3)]),(1,[(3,1,4),(2,3,5)]),(11,[(0,1,4)]),(1,[(0,3,4),(0,1,5),(2,0,2)]),(1,[(3,0,1)]),(1,[(3,0,1),(1,3,5)]),(0,[(3,1,3)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,3,5)])]
def n101_t : Tabs := (n101_C.map (mkCut true n101_Z),[(n101_T,[])],[[],[1,2,3,2,1]],[6,7,14,20,21,22,23,28,33,35,36,37,38,39,41,43,44,45,46,47,49,51,52,53,54,55,57,59,60,61],[0,1,2,3,4,5,8,9,10,11,12,13,15,16,17,18,19,24,25,26,27,29,30,31,32,34,40,42,48,50,56,58,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_tp : TabsP true n101_R n101_T n101_t := mkTabsP (cutsGood n101_Z_ok (by decide +kernel)) (by decide +kernel)
def n101_PM : List Nat := [0x40,0x80,0x4000,0x100000,0x200000,0x400000,0x800000,0x10000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n101_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x10000000000,0x40000000000,0x1000000000000,0x4000000000000,0x100000000000000,0x400000000000000,0x4000000000000000,0x8000000000000000]
def n101_C16 := toC16 n101_t.cuts
def n101_K16 := toC16 (n101_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_cfg : DagCfg true n101_R n101_T n101_E n101_t 120 121 17179869183 30 34 17179869184 (mkRep 34 30) (2^(30*34)-1) n101_PM n101_QM n101_C16 n101_K16 := mkDagCfg n101_B n101_tp (by decide +kernel)
def n101_P : List (List Nat) := [[5,13,12,7,2,4,0,17,8,22,10,15,6,26,33,84],[3,19,18,1,21,24,11,48,96,34,97,99,20,83,25,98],[14,62,23,47,53,46,79,9,27,38,30,44,60,58,28,29],[31,123,16,121,32,131,133,74,122,138,146,159,342,42,124,135],[139,145,150,151,161,174,178,190,345,355,129,216,142,144,152,158],[160,162,164,175,177,183,195,294,780,125,126,127,130,132,141,147],[153,154,155,157,173,184,191,193,212,237,367,314,134,220,148,149],[156,163,179,180,181,185,186,188,73,262,299,312,316,319,323,325],[326,328,331,336,343,344,352,354,365,366,378,409,461,495,510,797],[128,143,229,166,168,171,172,182,187,192,194,540,556,627,211,217],[218,222,227,228,249,253,259,272,275,278,291,107,297,301,41,317],[327,335,337,340,341,346,43,348,356,357,779,777,361,382,311,394],[358,422,423,424,428,450,453,454,457,458,459,460,462,463,464,465],[467,479,481,493,494,496,505,509,513,794,57,720,37,39,136,137],[140,223,232,239,241,242,170,176,189,196,541,546,553,554,555,569],[613,198,199,201,203,214,215,633,636,221,219,226,230,652,245,663],[248,664,654,257,264,267,268,274,692,277,290]]
def n101_st := Packed.states xRoots6 wBank 10
def n101_d3_0 := n101_st 4 [0x5030e01382f030e0,0x3670126179420218,0x10c50]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l3_0 : LevelN true n101_T 3 n101_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n101_P 0 []) n101_cfg (LevelN_nil true n101_T 2) rfl rfl (by decide +kernel)
def n101_d3 : List (List Nat) := n101_d3_0
theorem n101_l3 : LevelN true n101_T 3 n101_d3 := n101_l3_0
def n101_x3 := toC16 n101_d3
set_option maxHeartbeats 0 in
theorem n101_len3 : 4 = n101_d3.length := by decide +kernel
def n101_d4_0 := n101_st 14 [0x600501028013e0e1,0x1c17818900660507,0x390221380c390040,0x27d018720087c818,0x8932944e0bca500,0x7c94a13000339921,0x4a50102f0a4e1028,0x10087d8367232c00,0xc506cb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l4_0 : LevelN true n101_T 4 n101_d4_0 := levelStep_fast (nl := 4) (nx := n101_x3) (decHints n101_P 9 [0x30df6d8d6ddd8d8d,0x30f30fb]) n101_cfg n101_l3 n101_len3 rfl (by decide +kernel)
def n101_d4 : List (List Nat) := n101_d4_0
theorem n101_l4 : LevelN true n101_T 4 n101_d4 := n101_l4_0
def n101_x4 := toC16 n101_d4
set_option maxHeartbeats 0 in
theorem n101_len4 : 14 = n101_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n101_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 14) (nx := n101_x4) hs n101_cfg n101_l4 n101_len4 rfl
def n101_d5_0 := n101_st 32 [0xbce901094004ec,0x808038042420202,0x318a902810070e90,0x21a0141f00290814,0x28f82cc330280132,0x61e4198141f1a60,0x220380c4900e0bc,0x61d80309c061e802,0x41a00c3b0011380,0x189200817818748,0x1004fc2b40425401,0x2474808098240424,0x4c1202121028130,0x50060082490860,0x492102801048964a,0x120e2718141f0020,0xe50b418090f1014,0x1952121660204412,0x733f4a705821090e,0x9c528080705e728,0xa0880e39422]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l5_0 : LevelN true n101_T 5 n101_d5_0 := n101_g5 (decHints n101_P 25 [0x6ddd8ddd4cdd8d4b,0x6de1f30f30f6d30f,0x6d02f4b2c4b4bf1f,0x2f4b30f55f]) (by decide +kernel)
def n101_d5_1 := n101_st 32 [0x1004932b40624cb5,0x266684c0080006a1,0x9897000d9050970,0x28484c0002606a12,0x28013a4150280103,0x568d205002748e80,0x5090506723c0419c,0xce5684c0080007,0x19ccd0fc6723c3,0x4c0002607a120a0,0x400c68394043f8ad,0x207a12050d05680,0x384ff004ad0540a0,0x185e7080a0018e,0x3c292cc0a0bca901,0x1ca02044149ca1,0x4e5004fa29404005,0x5190009d20512a00,0x3070e14041c2a40,0x50]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l5_1 : LevelN true n101_T 5 n101_d5_1 := n101_g5 (decHints n101_P 24 [0xfb30df4b1d55f55f,0xdf2cb30df2cb30d,0xb2df0ff0fd30dfb3,0x2f4b0ead4b12f4b4,0x4bf1f2]) (by decide +kernel)
def n101_d5_2 := n101_st 12 [0x1070e90281c020e1,0x42050384b1d20519,0x70983840a0f81c3,0x2728080195670814,0x80a004cd010ac0a,0x6515215014009d08,0x4b60110306cec028,0x1f60d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l5_2 : LevelN true n101_T 5 n101_d5_2 := n101_g5 (decHints n101_P 5 [0x13fbdbdad4c]) (by decide +kernel)
def n101_d5 : List (List Nat) := (n101_d5_0 ++ (n101_d5_1 ++ n101_d5_2))
theorem n101_l5 : LevelN true n101_T 5 n101_d5 := (LevelN_append n101_l5_0 (LevelN_append n101_l5_1 n101_l5_2))
def n101_x5 := toC16 n101_d5
set_option maxHeartbeats 0 in
theorem n101_len5 : 76 = n101_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n101_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 76) (nx := n101_x5) hs n101_cfg n101_l5 n101_len5 rfl
def n101_d6_0 := n101_st 32 [0x328d04000b541077,0x4718562196c0299,0x142b10ce60142b0,0x2159985b0560d96c,0x5c2b150b50ac752d,0x5599a300007c32e3,0x49e00d052cc05338,0x792e2020c4f04e0d,0x1e09c05008cb1004,0x4e5680467080839,0x52b80232c4066097,0x206820962103f80,0x500103410438040,0x4021285f1280097c,0x4100652c250072f,0x7c80809820768080,0x13040ed00010070,0x18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_0 : LevelN true n101_T 6 n101_d6_0 := n101_g6 (decHints n101_P 10 [0xf440df4b4b2c886b,0xe8d440d]) (by decide +kernel)
def n101_d6_1 := n101_st 32 [0x4088103b4100bcbb,0x5a0202c030209280,0x70083cc040401c3,0x928080807676820,0x40084940400c0104,0x5002081da020020,0xe35801040363b4,0x793c05a124f06603,0x552d41d154b54280,0x18c568921e966cc8,0x139434028013a404,0x1a85802568082480,0x44a334040cc013,0x798680507c79808,0x5c330289b0d00a26,0x2512e0e8664bb343,0x4562d41d158b5074,0x60ee02070009cacd,0x19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_1 : LevelN true n101_T 6 n101_d6_1 := n101_g6 (decHints n101_P 25 [0xd6d30f6ddd4bdd4b,0x1f8ce1f4ce1f30f6,0x5ff1f02f0e4c02ff,0xfbf0f02ffbf0f5]) (by decide +kernel)
def n101_d6_2 := n101_st 32 [0x6030f601099004ed,0x6807018241ec1101,0x1d34010060380c4,0x2070189600c07018,0x312c1380c2f80400,0x81896008008400,0x52c1a00c2f81a010,0x601e870080081807,0x6d0bc0c2ec140040,0xc0624a02044061,0x44b004430ad01016,0x2061ec020ec0081,0x10011a80c4b0950,0x20095a02076061da,0x4af0040c0d8ed43,0x7e0fe00a1c5eb3a0,0x13048ed678072bc,0x41e609824041e602,0x1000124a41205c0,0x80002404262028,0x2800048f9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_2 : LevelN true n101_T 6 n101_d6_2 := n101_g6 (decHints n101_P 28 [0x2fadbdad22fad12f,0xf270df8d0d0dfbd2,0xf340df340df13f13,0x3af3af40fad40f12,0xfeded50fed4af4af,0x50]) (by decide +kernel)
def n101_d6_3 := n101_st 32 [0x24a4000480801d31,0x241ca52028000982,0xc013048ed014000,0x988000982404262,0x20394c42d0001202,0x902e04246000240,0x40a0140004929014,0x424a020060082492,0x1048ed010010480,0x1e605002091d2050,0x2048083cc0a00c12,0x24798140912c7d01,0x2812260f30283e0,0x6039ca10824041e6,0x10f1060242cc0633,0x2000121f2030001,0x243c460000243e0,0x585a000487c8000c,0x90f10142405ce,0x905b8441216e0b0,0x73d404018243d424,0xc1200]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_3 : LevelN true n101_T 6 n101_d6_3 := n101_g6 (decHints n101_P 43 [0xf01f01f5af50f50f,0x11f32f50fed32f50,0xb65f11f32f65f50f,0xb24b4b2c24b2c2c4,0x4b4b60f4b60f23f4,0xd2c4b6affd2e4b2c,0x4b0e0df2cf]) (by decide +kernel)
def n101_d6_4 := n101_st 32 [0x3090f301001090ed,0x485d814121760200,0x2c060340e450210,0x2070747180a68156,0x38bd0140e120e701,0x7a80a070e2738002,0x4053f4af0b418038,0x2044071ca0705e5b,0x6138b52a40e2dc0,0x1c738140301c7a8,0x63b401138ad05821,0x1c5b9263f8140081,0x3b4040046e3b4031,0x4001346c81400840,0x34cf01013034ed07,0xa01a0b99e0a0260,0x4000350d014d12ac,0x69b60690a4f82800,0x260000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_4 : LevelN true n101_T 6 n101_d6_4 := n101_g6 (decHints n101_P 53 [0x833f4b4b2c4bfd4b,0xe0df60f21f4b4b2c,0xf12f4b43f2c2c4b1,0x70f4bad80ffd4b70,0xf2c22f52f42f31f,0x4bbd62f33f31f2c8,0x5f62f52f31f4b80f,0x72f1d1d4c4b4b2c7,0x72f]) (by decide +kernel)
def n101_d6_5 := n101_st 32 [0x543c172bd0f04caf,0x26069da0a12e001b,0x4343f04c0d33c300,0x20b99e0a0000981a,0x64050348533c3f03,0xa205684c0001a6,0x4ed010030040d494,0x280206a1a0500206,0x1400c01035070101,0x1a6d84c0081a678,0x50680404ced0540a,0x600a4a0d060099d,0x680a004ed068040,0x5176020e8009da,0x28bb01069004ed1d,0x981e768ce3f8d20,0x4cf0501303ccf010,0x68d00017a0a02e07,0xf27c140040003d0,0x13000079b6428]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_5 : LevelN true n101_T 6 n101_d6_5 := n101_g6 (decHints n101_P 35 [0xf60df4c82f53f7af,0x82f41f1d53ff60df,0xf040df4c1d41f1d,0xf00f72f040df00f0,0xf61f4b90f90f0e51,0xb2d63f2d61f63f8a,0x71f71f4]) (by decide +kernel)
def n101_d6_6 := n101_st 32 [0x4c0f3b40019cbd,0x1e8687e0981e6786,0x5c0f33c14000130,0x66c80a4281e6787e,0x20ad3f87f0980003,0x7a4a018d05b8083,0x103ced01003004,0x38080a80207a1a05,0xf33c1400c0103d0,0x2a0501e6d84c008,0x52bc072bcaf004af,0x5e0995e020260c9d,0x4c193b4af05caf2,0x20ca4a00a2256860,0x2801064ed0100300,0x900a011c67f8fe0,0x572b40405818395,0x19ca09846011d202,0x404c083940400c1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_6 : LevelN true n101_T 6 n101_d6_6 := n101_g6 (decHints n101_P 36 [0xdf7a0dfaaf9af4b,0xfe60df85fe60df5a,0x2d95f2d95f2d7a0d,0xf9a0df13f9a0df4b,0xfbaf4ba5fbaf750d,0xb5f90fa5ff30dfba,0x2fb5f71ff30dfb5f,0xed4c92f9]) (by decide +kernel)
def n101_d6_7 := n101_st 32 [0x304c362b40a04cad,0x3c0099a8980a011c,0x13c970781b278140,0x47480acf8047487e,0x15a0008e30148600,0x11d202842001d20,0x2a014023a800070,0x20005c80a0d80475,0x3a3a40513c0238d1,0x3b8047480a000,0x60e8e3014030e8e3,0x62018000e1e20280,0x1c3a400070083,0x274828000387480a,0x1801000e90141c02,0xa8005a8025815a1,0xc72d41d01400395,0x41e242006001e200,0x5084093a4840000,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_7 : LevelN true n101_T 6 n101_d6_7 := n101_g6 (decHints n101_P 9 [0x471f72fabab50f4c,0xa0fa0f]) (by decide +kernel)
def n101_d6_8 := n101_st 32 [0x14003a5a1000b9,0x10788b201800788a,0x14405000e9164000,0x4001522c800011d2,0xe521c05000cd68,0x1500a001d48980a0,0x40027512014cb38c,0x21aa1682c0c1cad1,0x2d0c0ef2b41e061a,0x10e018006a8602b9,0x8cd21c00020d5,0x4a18006099ca4380,0x4d162b43004c083,0x99d20a03c0999a,0xb52c0132b42600,0xf02a0280084b4a0,0x3641e0001b370,0x683c3c0006a83c13,0x51e4cb02c05218c,0x280]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_8 : LevelN true n101_T 6 n101_d6_8 := n101_g6 (decHints n101_P 9 [0x5f41f5af4ca0f1b3,0x7b39]) (by decide +kernel)
def n101_d6_9 := n101_st 32 [0x3000f100c000e8f1,0x6213006001e26900,0xf80039426000083,0x74854028007400a,0xc77008e30582600,0x11c60187a011c60,0x4031dc073c459020,0x205e568063b81278,0x3088e500c2f2cc0,0x6c568141115a020,0x1120b7088292dc22,0xc72808030527a85,0x58060d8e50580a0,0x41095603052039ea,0x74b900c3d01cf134,0x768061e812788b21,0x95004e501117004,0x6808018ec00a4a02,0x1400b702876004e,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_9 : LevelN true n101_T 6 n101_d6_9 := n101_g6 (decHints n101_P 32 [0x81f70f40fdd12a0f,0xb0f4b81f91f4bcaf,0xfb0f91fcaf31f81f,0x3f4b4b3af4b86bb0,0x3f4b93f4b93f83f7,7]) (by decide +kernel)
def n101_d6_10 := n101_st 32 [0x11a925010c8004ed,0x14008d4768080180,0x4e534c0a004e90,0x56b4c0095a02230,0x70e92c41c2b40135,0x568085915a050020,0xe5070d42b404464,0x2038041ca020060e,0xa070a90281c2b40,0x4c0e1560e06c568,0x500cab2cc042acad,0x141d95a020061d9c,0x4363343b0d8ad0,0x62913c00b4e56896,0x58cd01001354e512,0x568028095a009661,0x403004b1395a8004,0x25881072]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_10 : LevelN true n101_T 6 n101_d6_10 := n101_g6 (decHints n101_P 20 [0x2fa1fa1fabc5fc5f,0xa2f4c30fa3f4c6da,0xfdafc3fd5fb3fa3f,0xa1f0ec0]) (by decide +kernel)
def n101_d6_11 := n101_st 32 [0x300525010010a4ed,0x600852928083900,0x3940400cac394040,0x4018027280801964,0x20e500c010d8e502,0x8101b1ca050020,0x11a2b4040049b3b4,0x99276a360095a02,0x6d4700a004ed0280,0x28e9da050024b1,0x6004e5028d42b40a,0x5a050024c1ca0507,0x3a40147cad478012,0x4008887482a05002,0x6ced0102a004ec02,0x20020d9d8020020,0x1148ec005202b4,0x95a020022d1d802,0x1c3b522004ad0112,0x8009]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_11 : LevelN true n101_T 6 n101_d6_11 := n101_g6 (decHints n101_P 30 [0xf81fb2f4bb2fb0f,0xfb3fa3fa2f32f4cc,0xff1f7be5fcbd5f11,0xfc2f4daf9b8c3f65,0xb1fc2ff5f4b5f00]) (by decide +kernel)
def n101_d6_12 := n101_st 32 [0x414c0139404328ad,0x29215a918025680,0x2b0292dd25004ad0,0x201a105ba060d97c,0x4c1839404060293d,0x3096a1f0005a8083,0xa2e9020289f074,0x68365b03a1516c15,0x1d168b6074522d81,0x3a2d96a0e8c45a8,0x127c1d6a8976a477,0xe7a8b210972d584,0x2d426188b9060290,0x45b0e21496ed60a8,0x6cb62d0612d41849,0xd70c45ab5a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_12 : LevelN true n101_T 6 n101_d6_12 := n101_g6 (decHints n101_P 11 [0xceafb1fb2f91ff5f,0xc2fe5fb2f4b4b2]) (by decide +kernel)
def n101_d6_13 := n101_st 1 [0x1af16cb5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_13 : LevelN true n101_T 6 n101_d6_13 := n101_g6 (decHints n101_P 0 []) (by decide +kernel)
def n101_d6 : List (List Nat) := (((n101_d6_0 ++ (n101_d6_1 ++ n101_d6_2)) ++ ((n101_d6_3 ++ n101_d6_4) ++ (n101_d6_5 ++ n101_d6_6))) ++ ((n101_d6_7 ++ (n101_d6_8 ++ n101_d6_9)) ++ ((n101_d6_10 ++ n101_d6_11) ++ (n101_d6_12 ++ n101_d6_13))))
theorem n101_l6 : LevelN true n101_T 6 n101_d6 := (LevelN_append (LevelN_append (LevelN_append n101_l6_0 (LevelN_append n101_l6_1 n101_l6_2)) (LevelN_append (LevelN_append n101_l6_3 n101_l6_4) (LevelN_append n101_l6_5 n101_l6_6))) (LevelN_append (LevelN_append n101_l6_7 (LevelN_append n101_l6_8 n101_l6_9)) (LevelN_append (LevelN_append n101_l6_10 n101_l6_11) (LevelN_append n101_l6_12 n101_l6_13))))
def n101_x6 := toC16 n101_d6
set_option maxHeartbeats 0 in
theorem n101_len6 : 417 = n101_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n101_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 417) (nx := n101_x6) hs n101_cfg n101_l6 n101_len6 rfl
def n101_d7_0 := n101_st 32 [0x7059282dc0549cab,0x643fb623fb601916,0x4a4112bd29008af6,0x6440105b8064416e,0x7c88008af014882b,0x5e80a1900475a543,0x4022bd2b1fd2a000,0x18fe5a864011dc95,0x2f5b51fdb41fdb,0x5e8560016a158,0x72d87f0005c2f52c,0x61596edb0fe5b0e,0xac022bc7a000bd0,0x158225b8f40316e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_0 : LevelN true n101_T 7 n101_d7_0 := n101_g7 (decHints n101_P 31 [0x2bdd68d07047700,0xb1e206f26b22556b,0x7d40df46b01e26]) (by decide +kernel)
def n101_d7_1 := n101_st 32 [0x70acb62dc310acb7,0x705b8f4db96e658e,0xb70adb92dc2b6,0x60116e3d0005a8f4,0x542b2dc2b008a70a,0x3d0825b8560f96e0,0x47a024b70502b2dc,0x58fedd0fe1586e5b,0xb2dcbd4b0022bdb,0x16e0416e0196e5b8,0x42ddbc1fc144b49f,0x38578102e16e018b,0x1709f0085c2bc051,0x2e13e0f8b84f82a,0x371709f05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_1 : LevelN true n101_T 7 n101_d7_1 := n101_g7 (decHints n101_P 41 [0x5886d81e28886b8b,0xf2e12dffaf2d40df,0xfe1f2e2e12dff12d,0xf4122df202f3e2e1,0x170422df6b12f50b,0x5702]) (by decide +kernel)
def n101_d7_2 := n101_st 32 [0x61ddbd1dc032d8b7,0x56970fe170865f37,0xb8433b8050b8023,0x6df8fe02a5c5780a,0x7c2e06cbe700022b,0x610fe170bc5eb823,0x1c51fdc41fdc31fd,0x785c3a97a171985f,0x471fc2e150bd7187,0xfee40fe4489e5bb,0x32e0bd4bc022bdc9,0x700416e019705b81,0x4c0082cd2f000bd2,0x19a00176]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_2 : LevelN true n101_T 7 n101_d7_2 := n101_g7 (decHints n101_P 42 [0xf4e26b26b1e2666b,0x1a02f0f1f8e1f030,0x12ff0f55f66d40df,0xb113b770aad76ad8,0x541e13]) (by decide +kernel)
def n101_d7_3 := n101_st 32 [0x7728062dccd000b9,0x7a00046229f2988f,0x18000114fc4c4002,0x63f99c0115e670fe,0x487f7347f7307f72,0x3f80a9a156998fe9,0x22bc00228bd414,0x19145b80c4516ee7,0xa008af0148a2bc0,0x457ba03fb9e3f9,0x3274b74d4112bd35,0xa4e95e4e8105b80,0x9c002f49d008af0,0x138065b8800115e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_3 : LevelN true n101_T 7 n101_d7_3 := n101_g7 (decHints n101_P 30 [0x22df04115511122f,0x7700bdbd022f5056,0x70722df0713f66]) (by decide +kernel)
def n101_d7_4 := n101_st 32 [0x7100002f427020b7,0x3e1382a4f84e0115,0xc49f4d87f09c1f2,0x1393e200824f84e,0x1c3727c400249f05,0x200044784e0013a1,0x42700c9709c0327c,0x68800013e138104b,0xf09c0227c400009,0x13e13a6c4f84e011,0x127c400189f10133,0x244f84ee893e1382,0x7509f74c2727c407,0x62613e13baa4f880,0x584c27c4c0249f02,0xe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_4 : LevelN true n101_T 7 n101_d7_4 := n101_g7 (decHints n101_P 54 [0xbb73d71bf21040f2,0xe2772e29922bf9d9,0xe29d9d1e29d229d1,0x2ed16f3e23bf3bf2,0xbf9dc40f3e2ed5af,0xe22df9d9bb73d21]) (by decide +kernel)
def n101_d7_5 := n101_st 32 [0x50004c27c4c75c9f,0x1e570044f8002613,0x27c061309f2b8022,0x4b8062612e57022,0x88f0144c23c4c02,0x1b8fe01a645b8980,0x4002f405094023ad,0x795a1297c9c0fe9b,0x2d094023b938008a,0xfe128365f3b03f9,0x41fddb1fdda1fdd9,0x7eef0feee84a5f3b,0x7807f1e0252dddf1,0x21165f80c4596e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_5 : LevelN true n101_T 7 n101_d7_5 := n101_g7 (decHints n101_P 52 [0x11f2e2f22dff22df,0x74e2aa1e2a4e211f,0xed0722df1e277222,0x340f215af16f011f,0x4b532bf2421bf772,0x4b4b2c65f4b2c2c]) (by decide +kernel)
def n101_d7_6 := n101_st 32 [0x3f81b1f8044e4bf,0x8068207f0020682,0x40de0341001cfe0,0xc9fc4a0fc0581a,0x7804040193f80104,0x98205f8200c80e7,0x410008eb040172fc,0x1fa00800081fa02,0x40073f4040001,0x207e80a0800e778,0x50b400040fd00013,0x200b9de000201c9f,0x8ef118102fc050,0x608046039fa00820,0x40023bc7b040023b,0x2417e110205f88c0,0x4fd01006040fd040,0x300c081ee0302003,0x178102fc1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_6 : LevelN true n101_T 7 n101_d7_6 := n101_g7 (decHints n101_P 47 [0x60f232df21f3e14b,0x2df740df440df21f,0x40df440df440df23,0x532df33f42ffd227,0x3f43f42f43ffd1e2,0xf70f80fcb4770f3,0x52f4b0ecb4bf4bf8,0xf4b72f62f2c4b62f,0xcb72]) (by decide +kernel)
def n101_d7_7 := n101_st 32 [0x70bf0403501cfd,0x2081da080765f82,0x3f414004103bc040,0x6008207b80208012,0x40f700410020f700,0x2020041ee020060,0x41d040b7028102fc,0x78020817e0806c5f,0x3040073dc21040b,0x127e8200400e7b8,0x60d006038f60405d,0x1e6f2123f0660713,0x1fc3303c9e02c340,0x2a97a4f02257a74,0x2c552f49e01caf01,0x708aa5e93c9d15e0,0x1e3154bd279e22bd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_7 : LevelN true n101_T 7 n101_d7_7 := n101_g7 (decHints n101_P 78 [0x1f832df82f53f80f,0xf4ccbcb4b4b4c4c4,0x1f62f53f70f43f21,0x1f1ecb90f51f00f4,0x1f82f00fcbcb60f6,0x1fcb90fcd51f00f5,0x11211a1163f6bcb6,0x10b442df1e10b63f,0x1f3542df5e1371f1,0x3e1a121115a0df7,0xb7a0df90b85f7]) (by decide +kernel)
def n101_d7_8 := n101_st 32 [0x5154112f416154bd,0x5e4f012578282a97,0x2bc3527caf0189f2,0x45b93e0495e0593e,0x289f0cc0627c4901,0x720fe1a07a5d80c2,0x4330449f124112dd,0x9da630fe088944f,0x1f124012dc040d00,0x176008944f866009,0x31fc04124b70d00a,0x82513e020664fa1,0x2dde51fc1d0d0b70,0x44f8660393e2480e,0x2c492dc0712]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_8 : LevelN true n101_T 7 n101_d7_8 := n101_g7 (decHints n101_P 74 [0x942df6095f563f0,0xc9a0df74c9a0df00,0x2f4b5f8a5fbaf1e4,0x92f0c0c12a5fa0f9,0xf8cbaf5fba0f0c0c,0xfa5f91f4fbcaf81,0xfb2106b0fb5f00bb,0xb73f091f0efb92f,0x8b0f585f0b83fa0f,0xdb0083f73f4742df,0x1e]) (by decide +kernel)
def n101_d7_9 := n101_st 32 [0x702c4a27c0b0cc9f,0x120496ef30fe850f,0x1280927c330249f1,0x624bd05b892f396e,0x7c337a89f7a43327,0x57894f613e253d64,0x4af7b4112f4b9018,0x58fe5c812578165c,0x4158bd280112bd3,0x162b17a5000e578,0x77b8562f4a04ecaf,0x7af80ac5e940f795,0x2f456044bd058562,0x45b9400495e0a0ac,0xe0112dc3801]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_9 : LevelN true n101_T 7 n101_d7_9 := n101_g7 (decHints n101_P 14 [0x70942df3e05a0df0,0xbc5f90b93f]) (by decide +kernel)
def n101_d7_10 := n101_st 32 [0x70e1f22dc387c4b7,0x6e020705b8700096,0x2dc0b0e0b70e0072,0x25f9320097e1c012,0x30f6264072fc0426,0x81c061fc0301c0,0x73f8040380c3f8,0x7002100187f01c06,0xc01cfe01020030f,0x1fc0d002061fc100,0x2030073f81a0100c,0x1e7f0020601e7f03,0x300703cfe0100c0,0x40617e05818079bc,0x180c3f40c120bf08,0x7b80c0600e7e8080,0xbf7cc7f05806030,0x6a0600e7e8bc06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_10 : LevelN true n101_T 7 n101_d7_10 := n101_g7 (decHints n101_P 48 [0x3fa3f0ba2fa1fa1f,0xdafc3fc52dfb3f6a,0xfc0fc3fb2fc0fb3f,0xffde5fe5fdafd52d,0x1ff5f33fc2f42fc2,0xf340dfb1feaf5bfb,0x40df340df5bf640d,0xbf5c0dfb3f640df3,0xdaf7bf6bfc3fd5f6,0x8c067bf]) (by decide +kernel)
def n101_d7_11 := n101_st 32 [0x61d801030fe4307f,0x760617e008d4061f,0x30ef01001030ed0,0x600818049fa0a002,0x58bf0740c2dd0d1f,0x60127ebe83f8181,0xb74387f7d47f174,0x713e05a7a4f80c9e,0x3f02c0d048de02d3,0x1d60902e5f826091,0x1000123f40504802,0xe7e808000247e80,0x141201cef000120,0x91f600024041e6,0x7405000123ac0500,0x247e800098247,0x4ef000120e4fd0b4,0x28240b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_11 : LevelN true n101_T 7 n101_d7_11 := n101_g7 (decHints n101_P 103 [0xfac0df8bf08c0df0,0xdf4ccb4ccc0df9b,0x44ca1f4c84c74c8c,0xf8bfa3f4cdc0df4c,0x8c8ce5fc0f4c4c9b,0xdf6bf4c4cb1fc2f,0xfec0df0e8c1e4ccc,0x8c0d0df8ceaffc0d,0x893f506a2fdc0df0,0xdf1d0df652df4a2f,0x3f072df026f00ec0,0xf71f2526f0d0df0d,0xfabf475d0dfd2f36,0xd2f2146f01fbbf36,0x21abf46fbbf672df,0xbfd72dfdbf56fcbf,0xf01f66fd72df56fe,0xe0dffbf6a]) (by decide +kernel)
def n101_d7_12 := n101_st 32 [0x48e900012020f1,0x247687a091760280,0xc01048f7010010,0x6091ee00824041ee,0x7c04048083dc0400,0x5b81409176050245,0x4f7084122fc1d048,0x1010039ee0182403,0x7c3d53f0180e3d41,0x457bec3f80c070,0x31f0b733c072bccf,0x780115e028f85780,0x242ec161f0b71,0x6030485b80012172,0x7c04090bf004242f,0x7b006121661200e5,0x40d038de0180d038,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_12 : LevelN true n101_T 7 n101_d7_12 := n101_g7 (decHints n101_P 143 [0xfebf211221001221,0x212100182df6af66,0x1e0df56f21121212,0xcf36f4ccb5dbffbf,0xd2f0cf75f86f76f0,0xf76fbbf1cf0cf76f,0xf86f01f7e0df872d,0x1f7af4cbf7e0df1c,0xbfae0df9e0df75f0,0xdf7046f2cfbe0dfc,0x4be2f55d82df4ce0,0x4b4b8af3bee0df2c,0xfa1e10f0df115511,0x492df4baaf4b3b9a,0xf3cfe2f263b4f0df,0xc5cf7f0dfee0df4c,0x4b96f3cf4b592df2,0xaf0df96f7f0df8af,0x2df6cfbf0df092df,0x10b66114b5cf4bd9,0x4baf0df4b3be2fa1,0xa6fa6f63b7cf2c]) (by decide +kernel)
def n101_d7_13 := n101_st 32 [0x75007f0180e064f6,0xa07004758300716,0x38fd01800038f50,0x20281c039de02000,0x38fc500002f,0x71fa00030071ea3,0x405038173bc2d000,0x39a03f82c0001c7a,0x160380239c5f038b,0x1c011dc68004578,0x239c580380239cb5,0x6e070745b80c0700,0x3d40e120b70880e2,0x40700e7a8080301c,0x24f502c06038f501,0x71dafb8fe0301c0,0x40e3dc4e1fc04004,0x501c5f80801]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_13 : LevelN true n101_T 7 n101_d7_13 := n101_g7 (decHints n101_P 116 [0xdf4b2c2c4be2f220,0xb0a2dfee0df54ef0,0x4b2c8cf8af1a2df4,0xf22b0f0df2502c4b,0x6f3a2df4b0a2df9a,0x4bb6f5a2dfaaf4bb,0xb24f0df2c3f0df4b,0xef0df45ef0df01e4,0x3cf4b2ff0df2824a,0xce3f4b501df4bb3f,0x5f6f0df4b68a2df2,0xf7f0df2c001df4bd,0x1df2ce3f2cc3f9c,0xe0df5cf4bba2df69,0x6f4b2a6f2c4bdafc,0xf4be3f4bc0facf49,0xcf8cfb2f6d01dfbc,0xdf2a2dfe01dfacf9,0xb2ce01dfaf0df9a2,0xbcf901dfbf0df4b4,0xaa2df]) (by decide +kernel)
def n101_d7_14 := n101_st 32 [0x62fdf81fc1d038b7,0x723f8ca0716e1081,0x2fc011b8bf7e87f7,0x4598dc0397e020dc,0xde02d4127c031b,0x2840011d60581a1,0x73bc04000203f4,0x785a000407e80a10,0x1080ed0142005ce,0x17e02006101ee020,0x2fc1d080b702820,0x7e0581a079bc1084,0x358022bdfc1fdfb1,0x66b00e579ac0895e,0x3c8c020b700c8c2d,0x1180115e029185]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_14 : LevelN true n101_T 7 n101_d7_14 := n101_g7 (decHints n101_P 28 [0x1df7a01dfcf0df4,0xb2a0b26622f01dff,0xf4b4be5ff01df4b4,0x2e2704c6f4bc6]) (by decide +kernel)
def n101_d7_15 := n101_st 32 [0x30009a2e400268bb,0x7c032845b8064d16,0x4c0d2fc971fdfd1,0x60f01a4f81a0b97e,0xd3f405034023a,0x7e8080001a7e8020,0x40d01cef0000d01c,0x69be05800069ba02,0x7d25c002f4140000,0x69fa00026069,0x73bc00034393f42d,0x3c0001a6e80a0682,0x3447f05000034dd0,0x606804679a20115e,0x787f02c06034dd02,0x768960693eff8fef,0x1034cf01001034,0xa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_15 : LevelN true n101_T 7 n101_d7_15 := n101_g7 (decHints n101_P 86 [0x3e35663111df1e5,0x1dfdbd6fdcfccf0c,0x1dccffbe6f4ecf41,0x1d1d5b2dfdcf1ddb,0xd1d1de6f8b2dfd6f,0xbb2dfab2df811df4,0xdf0cab2dfb11df50,0xffbe11dfeb2dfdb2,0xba11df1ddb1ddb2d,0xeb2df111dff11dfd,0xdfb11df1d1d0c2df,0x21df1c2df1d1de11,0xc4ca6f2ecfecf201,0xdff6fccf21ffcf44,0xd6f60ffc521df421,0x721dfc1ffce6f]) (by decide +kernel)
def n101_d7_16 := n101_st 32 [0x1034df00c01034f7,0x6069ee880fe0a80,0x34df0280d2fc040,0x3f83a0696e0202a,0x740d27c21034bf80,0x39be0181a039ee3,0x54327d431fc15034,0x41ae05806069ae06,0x7f1400d27c0b0340,0x265f91a0691f008,0x5008eb068172fc1a,0x7a0d002001fa0d00,0x73f41a010003,0x67e8340280e77834,0x682d000fd0680004,0xb9de0d0001c9fa0,0x41a010013b41a014,0x34018027b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_16 : LevelN true n101_T 7 n101_d7_16 := n101_g7 (decHints n101_P 46 [0x1dfc1f7c2dff6f0c,0x40dff6ffbfcf252,0x21df821df421dffb,0xdfdb4d07f821df5,0x40df040df7c2df24,0xf4d8c2df4d240df0,0xaa331b32c2df9b2d,0xdfbc2df17f17f3e3,0x21dff3f17fc2fbc2,0xf3f27fc]) (by decide +kernel)
def n101_d7_17 := n101_st 32 [0x2010033dc74004bf,0x83a17e0d0145f83,0x68212fc1a074b70,0x397e0d006039ee,0x780f3760203cb71d,0x2200457c063f8163,0x4031f8b70107e2f5,0x7a880017a3f0105b,0x3f1a4012fc7e008a,0x1663480e5f808349,0x303cbf5147f1a408,0x3c0793e0b81e5f82,0x3cfd0140203ceb0,0x202000079fa00800,0x1c0f3bc0001c0f3f,0x6f8160001e6e80a0,0x500003c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_17 : LevelN true n101_T 7 n101_d7_17 := n101_g7 (decHints n101_P 51 [0xe21dfc21dff3f27f,0x3b7270dce21df27f,0x1dff21dff21df1e2,0x37f031113b113b03,0x4d2df231df131df6,0x531df2431df331df,0xf22d2d231df631df,0x1df2d2d5d2df4d2d,0x2d2d631df8d2df33,0x4fdc]) (by decide +kernel)
def n101_d7_18 := n101_st 32 [0xf3f145000bd,0x1e7e8000981e7e8c,0x3903cfd0b4000,0x79ba0282e079de,0x7c140000f3741e00,0x79dca300457a8c3,0x40b0080f33cb5008,0x7c083f8160301e6e,0xf3b44b03c9f1a07,0x280081e67808008,0x103cdf00c0103cf7,0x6079ef028fe0a80,0x3cdf0280f2fc040,0x43f83a0796e0202a,0x740f27c2103cbf81,0x79be0180e079ee3,0x40b00c0f35c1501c,0x160401e6b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_18 : LevelN true n101_T 7 n101_d7_18 := n101_g7 (decHints n101_P 72 [0xfbd2df931df2b37f,0x2d2dbd2df14fcd2d,0x2ded2dfcd2df247f,0xffd2df2d2d14f22d,0xf041dff5f2322024,0xf141df531df6d50d,0x7141df76d2df241d,0x34f231dfb1ff21df,0x1dfeaf3d44f441df,0xf57f54f3d631df33,0xf54f7e2df34f241d,0x31dff30df34f244,0xdc64f44f64f441df,0x30df7e2df2140df4,0x2140dff30dff]) (by decide +kernel)
def n101_d7_19 := n101_st 32 [0x72340f23c5003c9f,0x2e0115f040ff038f,0x35c072bcd7044af3,0x6508105b8065096e,0x5ca1008af014a12b,0xc97ea40fe0328e5,0x4023ac1905cbf04c,0x6802000327e80a0c,0x1901cfd01000064f,0x17a02832039de000,0x500013064fd52000,0x321c9fa168000c9f,0x1fc05064173bc000,0x7048fea480457a92,0x5c04004193b60a1f,0x2223f806008327]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_19 : LevelN true n101_T 7 n101_d7_19 := n101_g7 (decHints n101_P 36 [0xf9d2dfdc8e2dfdc2,0xf05703e1b1e30e2d,0xe2df74fbe2dfae2d,0xdfde2dfa41df74fa,0x2dffe2dfde2dfee2,0x3f67f44c0d41dffe,0x67f84f77f84f74f4]) (by decide +kernel)
def n101_d7_20 := n101_st 32 [0x2064bf01003064f7,0x7f058fe0e8325b81,0xc1901cf7084192,0x402804759740b97e,0x1cef01060000fd2e,0x5f9b00016e5d00a0,0x4ef05c432fc3010c,0x2886039de0200a21,0x22bc0510c023ac0,0x305e8080c17a398,0x5060af00c182dc0b,0x2c0c16e0c0045780,0xb0bd0142c008eb0,0x1615e2680457800,0xc2c2dc4d01cbd01,0xa058578580115e0,0x134092f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_20 : LevelN true n101_T 7 n101_d7_20 := n101_g7 (decHints n101_P 28 [0x351df77f251df84f,0xf72c8776b4f2df98,0x60b90087f46b2b87,0x34007d]) (by decide +kernel)
def n101_d7_21 := n101_st 32 [0x715c7f0707f5287e,0x26568260115ea58b,0x4cb7050132bc040,0x2011d6098105b806,0x8eb2d0002dc3001,0x115ea60fe0282e0,0x4172dc66044af198,0x282e5782e0416e01,0x1405caf05c022bc0,0x1d6a68fc330125e8,0x7078002f43f01402,0x5e0f00c5e87e0115,0x2bc3f004af0fc112,0x5b83c0196e1f80e,0xfc002f41e02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_21 : LevelN true n101_T 7 n101_d7_21 := n101_g7 (decHints n101_P 96 [0xe397f7ab900171e1,0xf3bb127b371e372,0x4b36f4c4c70f1e71,0x31df17fccf7b7b4b,0x777b797f7ab774f2,0xa7f1e7bd0fa4f94f,0x20f127b3331dfd6f,0xf3b7fd2f0c1294f3,0xcf2df8b51dfa4,0xf411df3405d0dfdb,0xb50df40171e1431d,0x7b0035df2df33]) (by decide +kernel)
def n101_d7_22 := n101_st 32 [0x70781527c1e008af,0x3e0f0624f83c0f93,0x2bc1e0dc9f0501e2,0x43f80a4317aa7000,0x64023ac00364b707,0x4f9b23b90c3e80a3,0xbd368002f40b1e4,0x11d66d8005e8be00,0x5000023a4050000,0x474800118047c8,0x23ac23108bd00023,0xa018047180a0180,0x8eb01408008e30,0x6028040f9d60a80a,0x54023ac05018023a,0x7580a208047580a1,0x402024eb02c05008,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_22 : LevelN true n101_T 7 n101_d7_22 := n101_g7 (decHints n101_P 79 [0xf2df97c7f6d51df0,0x3df0b4f5c003dff,0x3161df8b4ff51df2,0xb790909ac09ce393,0xb33007bc4f22ab47,0xbabe0f10fab59ab7,0xb0b840b70010fa,0x7f71e800828883c0,0x703df4474e7fd]) (by decide +kernel)
def n101_d7_23 := n101_st 32 [0x5008eb014a2008eb,0x745580a1d15e1880,0xf5014482bc050,0x20280c001da0180c,0x18003d406000023b,0x89da488005e82c0,0x4000d4023b405000,0x2806089ce1a8845e,0x70b90001c2f40,0x960017a000765e8,0x20f500c01000f5,0x5a02802001da0080,0x4003b401000023,0x5780a0081276828,0x540400c003d40583,0x280076808000107,0x3b40a000bd010,0x16a0e8005e8080b,0x740]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_23 : LevelN true n101_T 7 n101_d7_23 := n101_g7 (decHints n101_P 110 [0x3df861df00761df8,0xf0df88008a61dfa0,0xa50df8778b61df8f,0x8f0f7f06001df7,0xf007d0885d1f818f,0x4fd4fc61dfac0c80,0x2f999e0fab00e0fe,0xc61df9b08113dff,0x4e4f040abf0cd4f8,0x4c7f631dfe6fe0f0,0xdf313df4171dff2f,0x1df2b0b6c94f0071,0x1df7b7a4fbbffb37,0xb6cd0f501ffb0b47,0x6c552b87f74b7b02,0x7b471df571df]) (by decide +kernel)
def n101_d7_24 := n101_st 32 [0x1210002f4000d8bd,0x7b068005e9080017,0xc0001cf51f4002,0x39da00010039ea,0x7405174093b40500,0x5e8420017b070005,0x4ed370002f465000,0x280c039da0284603,0x422f4050d4073b40,0x1ce02806039ce2e8,0x70154f2ac0502007,0x16018007a80a3195,0xed02c00020f50,0x205800011da0580a,0x7550000bd140002f,0x5e8b2001722c8005,0x403000093d4dd000,0x40127a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_24 : LevelN true n101_T 7 n101_d7_24 := n101_g7 (decHints n101_P 56 [0xf771df671df00a7f,0x303df97b007b303d,0x671df0913df7b7b,0x303df046fdb771df,0xc4f0502b6c9871df,0x4f77002c7ac971df,0x71dfb71df0f4f50f,0xdf0990028fe13dfc,0xc71df0b71]) (by decide +kernel)
def n101_d7_25 := n101_st 32 [0x2024ed01400024ed,0x5e91a0015a0000,0xbd1ac002b46b0,0xc1ea278005ac1e,0x3405000133b40300,0x2e76860028007,0xeb014000e4ed014,0x68420115e0a80a00,0x8ed1ec00008e,0x365f0540017c230,0x1fd511fcc31fc00,0x7e130005d90a3fc2,0x1e0002dcde1fcb01,0x2300007e80b0895e,0xbd2e80505cef0b,0x17a6c0005a9b00,0x848]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_25 : LevelN true n101_T 7 n101_d7_25 := n101_g7 (decHints n101_P 95 [0x551b328f0e13df00,0xe35533f71df7b333,0x56f0c12f7f3e3553,0xf7b7d0f3081dfe4f,0x3df303df00b181d,0x35c281dfacfbfdb3,0x503dfe0f04abab07,0x603df3d51df281df,0x1df38f711df05000,0x7b171df54404f81,0xf2df40271df7637f,0x4f2df6b09803df3f,0x22206f2423df222]) (by decide +kernel)
def n101_d7_26 := n101_st 32 [0x7850002f40084cbd,0x2e219de1800a219d,0x58af016152bc050,0x40013aa90005e80b,0x14712bc0585c8f54,0xf0305e85a0c17a0,0x23b405000183b4,0x782c000307a8000c,0x2f3c4002f405860a,0x1da268725e860161,0x134023b4050002c,0x1a2117a1f8585780,0xbc014030b0e71,0x2b97a002945e432,0x1c0027487000bd00,0x1802656800a593a4,0xfc132bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_26 : LevelN true n101_T 7 n101_d7_26 := n101_g7 (decHints n101_P 84 [0x274e299273481df1,0x81df9b6f201df722,0x1f18f08f681df2b5,0xf823df2b581df7bd,0x94e297d0ec0b781d,0xdf330df9923df2e1,0xb81df081df48f981,0xc4c31f1e72e393e3,0x11df2c2c5c5c23f4,0xb7e41df03fa21dfc,0xbd0f77881df75c7a,0xf0e5cd81dfc81df7,0xf3b31dfd11dfe81d,0x5c033d]) (by decide +kernel)
def n101_d7_27 := n101_st 32 [0x3020f500c0004cf5,0x5a00026011da0002,0x4c093b414000133,0x7a85a018007a80a,0x3416000ed0b40002,0x5a0005a9680017a1,0x4f2000bd015162bc,0x18001c9eb0d0005e,0x93b400020393d40,0x17a002985e80b0d8,0x500066008ed87000,0x4c089da0280c0b9d,0x108bd0fc172bc001,0x7380a0182e738cc,0x3a1d000bc0141702,0x7a80b0f15e02a9a5,0x20f507803000,0x11da0f00a001da0f,0x1e0000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_27 : LevelN true n101_T 7 n101_d7_27 := n101_g7 (decHints n101_P 79 [0x3df3981dfc61df12,0x348fd4febf0c12d2,0x81dfe0f127be23df,0xf2f14fe11df10f3b,0xdf3091df7bf81df3,0xb6cd23df071df233,0x3df66ffb291df2b0,0xf2df2b581df94be2,0xb223df571df6cacc,0x771df671dfe81df7,0x971df871df6afdb,0xdb47ff11df32c7ab,0x17717112e290e0df,0xf4f391df1]) (by decide +kernel)
def n101_d7_28 := n101_st 32 [0x7cdd07815000dd,0x3a0f062001ba0f00,0x3737414078003,0x31015f0f8005e83c,0x423d621000bd01,0x76800040847a8060,0x2108ed01400108,0x290c57a9c0015a00,0x364b5014862b40,0x7a816028f2678,0x700c00044f505803,0x519ea028060c1c,0x39c1400c003d4030,0x107a80a01812,0xed01408024e705,0xa80a001d20500a0,0x43c000bd160002f4,0x18127682c0000476,0x8400008ed0142]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_28 : LevelN true n101_T 7 n101_d7_28 := n101_g7 (decHints n101_P 74 [0xf81df0391df491df,0x1df9691df99591df,0x328fe13dfc71dfb7,0x71df7b1e3003df1b,0x791df33791df733f,0xf2e3203df4e3b4f3,0xdf005f0891df791d,0x1dfa91dfa33dfa91,0x1e0dffb0c91df0b9,0xbd91df7b7b5cd0f,0xf3f4f1123e91df32,0x433df3b13df3391d,0xababc4f1e03]) (by decide +kernel)
def n101_d7_29 := n101_st 32 [0x8ed16000008ed,0x365e054001781e00,0x108af0146c2bc000,0x1d17b110005e80a,0x24ed05016000ed00,0x5e9860017a0280c0,0x4050d4093b4d2000,0x680a5215ea88005e,0x2f014092be23000b,0x172130005e80a429,0x2f4b0000bd09800,0x3c3e9bc0017a2880,0x2dc78000b58907d3,0x25b94a0896e6f80c,0x14b7296262dcdf89,0x6f8125b8285]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_29 : LevelN true n101_T 7 n101_d7_29 := n101_g7 (decHints n101_P 76 [0x1df323df1e2503df,0xdf1603df123222e9,0xdf05f007b1e13491,0x91df00ecf91df861,0xe31df021df0437ba,0xb13dfc91dfb91df0,0x91df5524f121df7b,0x3df933df591df7b0,0x91df337bf91df3b1,0x1b3d71df032b37f1,0x803df4e39391e355,0x4e3691df3]) (by decide +kernel)
def n101_d7_30 := n101_st 32 [0x32f554044af54c7f,0x765eaa8a995e0597,0x1fe291fe281fe272,0x20896e4700c5bc54,0x562c2dc8e8acb755,0x470125b8164716ea,0xbd55c112bd561fc,0x617aabaac578165e,0x3b8bc7f8b87f8b4b,0x4623fc603f84c379,0x702c462f4da008af,0x7a230105b8062316,0x2f45f01cbd368092,0x62f96e2f812]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_30 : LevelN true n101_T 7 n101_d7_30 := n101_g7 (decHints n101_P 26 [0x56b047b0062e0600,0xb6030bac3809b040,6]) (by decide +kernel)
def n101_d7_31 := n101_st 32 [0x7160062dc5f008af,0x6e1e002579b60115,0x27c3c020b70f0032,0x23f8780f93e1e02a,0xc023b4db018bd14,0x11da0e004578021,0x40608c023b44608c,0x1004578460101276,0x6008e7560022bc2,0x1220115f190fe0b0,0x70ec022be33004af,0x1600804768960115,0x8e700402024ed0,0x600810011ce01802,0x54dc008af194022b,0x400e7a8061180e7,0x17402024ed08c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_31 : LevelN true n101_T 7 n101_d7_31 := n101_g7 (decHints n101_P 37 [0x10f4370600530840,0x488810f4e0f07ab,0x89b44484088ac6]) (by decide +kernel)
def n101_d7_32 := n101_st 32 [0x41fc2318cbd5647f,0x5ead0fea800457a2,0x8b756c7f374022,0x6011ce358045789e,0x54031cc0239c1600,0x40127a806118127,0x4022f82a008be08c,0x7ab83f9c00115e0d,0x2f008632bd5d008a,0x15e3a804578a2011,0x223e35008af8d002,0x3c47804af15f1b00,0x1ecaf8dc022bc025,0x4578f601012768b0,0x8e700a392be3800,0x18f60]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_32 : LevelN true n101_T 7 n101_d7_32 := n101_g7 (decHints n101_P 28 [0x880761df40058f00,0x22322fc70e7fd7f8,0x82e23d2e2a]) (by decide +kernel)
def n101_d7_33 := n101_st 32 [0x4118af1ec08008e7,0x760115f1d0045787,0x118023b63c008af8,0x47388c0101276816,0x1808008e700c4600,0x11804768782c15e2,0xe716006008e717c,0x6046011da2c00601,0x3008e78f4022bc3,0x19e1e010011ce1e0,0x40081f33c3c05402,0x46011da0147c5787,0x8af8fc022bc1c0,0x27681603004768ee,0xc06008e70180202,0x1e80457c800115e0,0x40239c35008093b4,0x115eac804578061a,0x9040]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_33 : LevelN true n101_T 7 n101_d7_33 := n101_g7 (decHints n101_P 36 [0x8048889b44488ab3,0x810fe0f403dfab0,0xa1df080a1df18f0,0xa1df01a1dfab0088,0x703df1]) (by decide +kernel)
def n101_d7_34 := n101_st 32 [0x8e702c03008e7,0x4578a00115e0581,0x24e7164022bd5a0,0x604004049ce01804,0x8a756c7d908022b,0x7a8060c0047389e0,0x2a008ae00c2328c,0x78d80115e0d80457,0x37290022bd5c008a,0x17a030745b80caf9,0x22cc030e8b71dc07,0x5e3f8ee0497a0187,0x50222bc04088ad0,0x5b9523f8061116e,0xc7d560092f40312,0x2006031eb2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_34 : LevelN true n101_T 7 n101_d7_34 := n101_g7 (decHints n101_P 102 [0xf02a1df28f0ab05c,0xf4e3761df5e32a1d,0x13e2d7f243df0a1d,0xf0bb61df882e1e7f,0xdf143df05f063a1d,0xb8443df888668a61,0x604a1df3543df80,0xdf9501df5c0df52f,0xe3f6bf62f768f5a1,0xf878f87875a1df78,0x9a1df8750df1e888,0xf78f68f0aa1df4b8,0xba1df4b6702b701d,0xb98f2c3838838333,0xb5f2df78f6]) (by decide +kernel)
def n101_d7_35 := n101_st 32 [0x4058063940a018bd,0x2c1095e0306c5e80,0x18073d47d018bd0,0x47a82c2e81276806,0x1c50018bd02c0301,0x2c80c5e8280b00c7,0x93d403018093d4,0x116e030525b82c03,0x1b2f82a018be0589,0xa45f00cb016e030,0x7018af0185a2f806,0x260316e0317a5791,0x585b2f4be018af1,0x63c00c5b80cb096e,0x78b702c5e2f6441f,0xc16e488125e8062,0xf4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_35 : LevelN true n101_T 7 n101_d7_35 := n101_g7 (decHints n101_P 57 [0xa1df8688f6b901df,0xf86b6b87f7bf72fd,0x1df1e8da1df85f2d,0x1dfea1df9a1df6ea,0x1dffa1df4b66b8a0,0xdf638043df6b6b3a,0x8fc43dfaa1df84a1,0x7ab0547054fa1df9,0x1c6b6889b64]) (by decide +kernel)
def n101_d7_36 := n101_st 32 [0x70f4092f43d01cbd,0x5e0187a598061e96,0x3d4dc044af084112,0x208812768061a80e,0x7c3518cbd9147f17,0x6e82257c8e3fc8c3,0x4af13c112de481fc,0x78061a8127a8d608,0x112f82a044be9247,0x4943f9c00895e0d8,0x5168112f852044be,0x5f258225e8c40897,0x44bd9307f23c112,0x60896e2d8225ec9a,0xa6044af14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_36 : LevelN true n101_T 7 n101_d7_36 := n101_g7 (decHints n101_P 33 [0xf2b1df1b1df153df,0xfb33df1c2b603b1d,0x1c0b0b662b2b1a1d,0xb1df3b1df1c1b1df,0xb1df76461b1df6b0,0x6603]) (by decide +kernel)
def n101_d7_37 := n101_st 32 [0x41d8013b451044af,0x2a0096e8b8025f80,0x4bf00c76004f72,0x47b808008d476990,0x10d3004ed00c011a,0x83876a300096e0,0x7f4647f2c87f010,0x78080e15b278ff27,0x37070092f414070a,0x1da0e0105b8060e1,0x32b4ab1fc040043b,0x125e8281d95e0207,0x4ed00c3b2dc3b0,0x5b8960196e25808,0x109f11c4b27c4b02,0x4a03f8962]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_37 : LevelN true n101_T 7 n101_d7_37 := n101_g7 (decHints n101_P 116 [0xdf4b1df78bf353df,0xdf7b1df6b1df85b1,0xdf4b4bac0df4b4b1,0xb1df2c8b1df4b5b1,0x9bf9b1df9b1df4b6,0xab1dfbb1dfab1df7,0x1df8db1dfcb1dfab,0xf74fb1dfdb1df4eb,0x1df0a8f1c1df0c1d,0xc1dfa8f77002103c,0xf4c53f0eab4c1df3,0xc1dfab7c1dfc8fb8,0xe8fabf2fd8f2eab8,0xfc61df00071dfac3,0x4f0c82f00d03dfb8,0xf8f6127e03dfc8fd,0x41f8877f8fa8f09f,0xf1e819f815fcc0df,0xf439f15f09f08829,0x7127972d1df49]) (by decide +kernel)
def n101_d7_38 := n101_st 32 [0x4004b33b401354b7,0x5a00962569aa3b80,0xc013940400c013,0x2768080081072808,0x340a004ad010011b,0x2002768080a8027,0xed0100107ced11c,0x2062009da0200222,0x1944bd004362b40,0x127682805802768,0x705003004e705001,0x4c0095e0a002041c,0x4093d451004af0,0x276802040127a806,0x5c010a4bf0056202,0x8527b8e4018027,0x4b22dc032b0b700c,0x9365f8060096e01,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_38 : LevelN true n101_T 7 n101_d7_38 := n101_g7 (decHints n101_P 201 [0x1df170df459f859f,0xd1dffb1df447e34d,0xf0c1df749f6d1df5,0x9d1df4b8d1df7d1d,0xf815f78fa8f74b4b,0xad1df4bab1df6b1d,0xcf4c4c00f4bbd1df,0x4f34ff3ff6f9b9b0,0x8f94fdd1dfcd1df8,0xdf9b9b889b7d1dfb,0x89b2e869f9b9bed1,0x8fa4f76f4c4c51f8,0x9f880e1df88d1dfc,0xf49b73e1df2e1df7,0xdfbb1df7b1df4e1d,0x1df7e1df6e1df5e1,0xf86f4cbaf4c90f8e,0x1df421dfc6fbcf75,0x1dfd0f77f441dfc2,0xfd0f9e1dffb1dfeb,0xdf7c1df1c1dfcb1d,0xae1df4419f88f8c1,0x1df89fce1dfbe1df,0xa9f25f99f0e1dfed,0xf521df2f1df1f1df,0x4f1df99f3f1df444,0x860df6f1df75f1df,0x1df4c489f47f1df8,0x1df4af1df87b9f8f,0x170dfcf1df425fbf,0xdf61f44c9f89f49f,0x9f9a1dfd8fa7fec0,0x479f69f4d1df39f2,0x721df89b54fc1f1e,0xb353171df5e8f57f,0x9d1dfaa1df544889,0xb12bd1df35fad1df,0xfcd1df30d68f35f4,0x2e1df9bdd1df09]) (by decide +kernel)
def n101_d7_39 := n101_st 32 [0x32fc2a004be4687f,0x243f8020d97c0083,0x45a2f801148be9,0x43f8024e17e908fe,0x7e531fc53004b732,0x196e1f0fe020525,0x4f70100322cf7074,0x2006149ee020e401,0x183d40400d633dc0,0xee0187c5b808018,0x7028032dcc11dc3e,0x105ba2a3b8061b16,0x26cbf020362dc0a0,0x68d8fe020c25e808,0x746d2d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_39 : LevelN true n101_T 7 n101_d7_39 := n101_g7 (decHints n101_P 95 [0xf1f1dfa9f03e1df0,0xf32d1df2f1dfff1d,0x6f1df005f1df4f1d,0xfaf1df0b9f08f1df,0x806cd43df9d1df98,0x4b4b2c002dfaf0df,0x3dfbd1dfd9fad1df,0xcd1df6bd9f2c4b2a,0xdf881c6c80b202df,0xb3e0b660b0b9b4a3,0x66ced1df1c01cff,0xf86c6b371df69f9b,0x7e0dffb6c68413d,0xe1df79f800e1df6b,0x66c4e1df02b6c72,0x5a3df46c46c5]) (by decide +kernel)
def n101_d7_40 := n101_st 32 [0x74700a2fc0a324bf,0x6e0523a5f8144b17,0x1fc0a260b70283e2,0x45da3e3fa3c3fca8,0x28be028442ec1502,0xd97c020365f8081,0x1d054b74807f010,0x68082d17c020a45f,0x7f11c1d2dc04188b,0x1385f83a0f96e910,0x414cb70105b2f404,0x6e0e8885ba463f80,0x2dc1d954b70c41d2,0x63b83a1f16e0ecac,0x31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_40 : LevelN true n101_T 7 n101_d7_40 := n101_g7 (decHints n101_P 111 [0xaf6e1dfcb5e1dfcd,0x2dfcb8c7e1dfd3f7,0xc9e0df81f8e1df50,0xb4a3df86ae1df1c6,0xb2bae0dfcaf9b6c9,0xf2106c080bbe1df6,0x2df89f068b40ce1d,0x45499f64f821df60,0x2df2602dfa9f25f,0x2df2f1df1f1dfa7,0x2df702df3f1dfa8,0x1df0b902df4f1df8,0xbb02df70ba02df5f,0xb02dfa02df902df0,0x1df4ca3df8760df5,0x78f1df06760df07f,0x2dfaf1df0bc02df,0x6d02dfbf1df00bd,0x3df4d02df8c02df5,0xe8e02df760df8bda,0x8613df6b571df6c1]) (by decide +kernel)
def n101_d7_41 := n101_st 32 [0x7076582dc1d95cb7,0x321097e928fe920f,0x1fd641fc84968bf9,0x72e0fe1082657cb6,0x4b7084092f65d1f,0x497a108105b8061,0x4032dc03194b7194,0x7cbc3f8fa0416e3e,0x7700d642dc2901cb,0x52039ee39006039,0x73d403060073d403,0x62e8127a806b280,0x17c7f17408024f50,0x67080e579360397f,0xa8072fa601f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_41 : LevelN true n101_T 7 n101_d7_41 := n101_g7 (decHints n101_P 44 [0xf1df65a3df46c6c5,0xab000f02dfc9f12c,0x871df012df005c7b,0xe0df07f713df1c00,0xe9f6b0813df6b00b,0x4b0b112df6bfa1df,0x1b1df3a1df112df,0]) (by decide +kernel)
def n101_d7_42 := n101_st 32 [0x706c072f81b01cbf,0xe5f4c23f9c00395,0x1caf168072f8520,0x64e00e5fcc43f91e,0x7ca601caf14c072d,0x395eae80e57cc63,0x6651fe64024bd144,0x196e018c65bccc3f,0x671fc1418caf0206,0x16018307acd03fc,0x700cbf2dc5000cb7,0x7a5f8105b8a00416,0x2f40b388af02c612,0x61517d348fe0a0c2,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_42 : LevelN true n101_T 7 n101_d7_42 := n101_g7 (decHints n101_P 15 [0xc06b74701b3df1e0,0xd33df6b0c33df1]) (by decide +kernel)
def n101_d7_43 := n101_st 32 [0x22fa6a1fc0b06cbe,0x205d8162d17c058a,0x2f4af050622f4471,0x62d97a2803e5d816,0x2cbe2bc0b14cb702,0x5ecd63f8282d97a0,0xbd02c752f40b2fc,0x60fe0a09e5b8162a,0x51020b7144032de6,0xa20f976238a25d8,0x2dc031d4b79b47f,0x6a01830049ea3a81,0x2be6e1fc03594093,0x25f1c20495e71012,0x6c092f82a02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_43 : LevelN true n101_T 7 n101_d7_43 := n101_g7 (decHints n101_P 22 [0x60212df3b3df50,0x45f0343dfc13df07,0x3b1df4a1df37067]) (by decide +kernel)
def n101_d7_44 := n101_st 32 [0x7168092f852024be,0x6e5e8125791e0495,0x2bcbe024af14c092,0x6538f00496e53012,0x3c7d2340829c8d00,0x2a16eb30fe718ff3,0x4092f454020b700c,0x59c657ce02a17a35,0x351ad662bce31bc6,0x15a2a0105a8062a1,0x79c8779c4771ac09,0x6e27ce85b8f13996,0x1f8aa1f6761de751,0x1c83eace]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_44 : LevelN true n101_T 7 n101_d7_44 := n101_g7 (decHints n101_P 97 [0x38838883388331b3,0x7b333551b383331b,0x312df777033023df,0x38881e3885e37778,0x4e3a1e355333881e,0x83366333881e3888,0xe0b2b0b3b3881e3,0x4e32b3e1a0b0b7]) (by decide +kernel)
def n101_d7_45 := n101_st 32 [0x700d682cc03290b7,0x6e0c1165b8073b96,0x2dc039e4b700e782,0x6018e61d1e60c052,0x5c73060b700c712d,0x5bad20c16e399245,0xb79ec0329c039e8,0x616e019545a80655,0x360140328ce700e7,0x16e01ace5b4fa019,0x72d803498b600e7e,0x6538074016e01cf,0x390b500ce42de810,0x60d96c150065b006,0xc422dc031b0b700,0x60496e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_45 : LevelN true n101_T 7 n101_d7_45 := n101_g7 (decHints n101_P 94 [0xb2c2c4be2f230b66,0x12dfd9f5b3df35f4,0xf6c412df4b0b0b61,0x81e0b512df9b202d,0xb2b0b3b3c0b0b9b8,0xa2287d9b0e0ba1e0,0xb512df2e1a11222,0x21e10b6b3df10b11,0x32b3c388332220b2,0x111231e2a222e30b,0x111a]) (by decide +kernel)
def n101_d7_46 := n101_st 25 [0x706c082d82a020b6,0x7a040845b8d80416,0x2f4e1a0cafa08612,0x5f1ca1517d420c2,0x6cbe3941b2f82a1b,0xd97d428365f0d80,0x4afa207ba1c7fa18,0x595f450c45e91f44,0x265a8af5a87f23e8,0x14d4695f460b65e9,0x714e8f2dc53a38b7,0x1480f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_46 : LevelN true n101_T 7 n101_d7_46 := n101_g7 (decHints n101_P 30 [0xf94e1a1a12e2a22a,0x340fa712df2b612d,0x12df900b812df933,0x700b9]) (by decide +kernel)
def n101_d7 : List (List Nat) := (((((n101_d7_0 ++ n101_d7_1) ++ (n101_d7_2 ++ (n101_d7_3 ++ n101_d7_4))) ++ ((n101_d7_5 ++ (n101_d7_6 ++ n101_d7_7)) ++ (n101_d7_8 ++ (n101_d7_9 ++ n101_d7_10)))) ++ (((n101_d7_11 ++ (n101_d7_12 ++ n101_d7_13)) ++ (n101_d7_14 ++ (n101_d7_15 ++ n101_d7_16))) ++ ((n101_d7_17 ++ (n101_d7_18 ++ n101_d7_19)) ++ (n101_d7_20 ++ (n101_d7_21 ++ n101_d7_22))))) ++ ((((n101_d7_23 ++ (n101_d7_24 ++ n101_d7_25)) ++ (n101_d7_26 ++ (n101_d7_27 ++ n101_d7_28))) ++ ((n101_d7_29 ++ (n101_d7_30 ++ n101_d7_31)) ++ (n101_d7_32 ++ (n101_d7_33 ++ n101_d7_34)))) ++ (((n101_d7_35 ++ (n101_d7_36 ++ n101_d7_37)) ++ (n101_d7_38 ++ (n101_d7_39 ++ n101_d7_40))) ++ ((n101_d7_41 ++ (n101_d7_42 ++ n101_d7_43)) ++ (n101_d7_44 ++ (n101_d7_45 ++ n101_d7_46))))))
theorem n101_l7 : LevelN true n101_T 7 n101_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n101_l7_0 n101_l7_1) (LevelN_append n101_l7_2 (LevelN_append n101_l7_3 n101_l7_4))) (LevelN_append (LevelN_append n101_l7_5 (LevelN_append n101_l7_6 n101_l7_7)) (LevelN_append n101_l7_8 (LevelN_append n101_l7_9 n101_l7_10)))) (LevelN_append (LevelN_append (LevelN_append n101_l7_11 (LevelN_append n101_l7_12 n101_l7_13)) (LevelN_append n101_l7_14 (LevelN_append n101_l7_15 n101_l7_16))) (LevelN_append (LevelN_append n101_l7_17 (LevelN_append n101_l7_18 n101_l7_19)) (LevelN_append n101_l7_20 (LevelN_append n101_l7_21 n101_l7_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n101_l7_23 (LevelN_append n101_l7_24 n101_l7_25)) (LevelN_append n101_l7_26 (LevelN_append n101_l7_27 n101_l7_28))) (LevelN_append (LevelN_append n101_l7_29 (LevelN_append n101_l7_30 n101_l7_31)) (LevelN_append n101_l7_32 (LevelN_append n101_l7_33 n101_l7_34)))) (LevelN_append (LevelN_append (LevelN_append n101_l7_35 (LevelN_append n101_l7_36 n101_l7_37)) (LevelN_append n101_l7_38 (LevelN_append n101_l7_39 n101_l7_40))) (LevelN_append (LevelN_append n101_l7_41 (LevelN_append n101_l7_42 n101_l7_43)) (LevelN_append n101_l7_44 (LevelN_append n101_l7_45 n101_l7_46))))))
def n101_x7 := toC16 n101_d7
set_option maxHeartbeats 0 in
theorem n101_len7 : 1497 = n101_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n101_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1497) (nx := n101_x7) hs n101_cfg n101_l7 n101_len7 rfl
def n101_d8_0 := n101_st 32 [0x74a07f49c7f5ac7f,0x261917f490ff488f,0x1fc881fce6220bfa,0x45ed2c3fd2a3fd28,0x48b7398022bc000c,0x1917e190105b8061,0x22fc050c8af014,0x30645f8640115e19,0x140c8bf0c8112fc1,0x5c0017a730125f8,0x70ac770ac7fa5c7f,0x7e2e0fe968fe5b8f,0x30b8b700c2e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_0 : LevelN true n101_T 8 n101_d8_0 := n101_g8 (decHints n101_P 750 [0x174473b661112111,0x7155940045e1311b,0xb1370010711663b7,0x19111718d77e11,0xe138b8b174473b11,0x3b3b55946643bdd3,0x38b8b37667773b00,0x10079717773e3b11,0x71e1371b7773b667,0x745547753b6d7411,0x56df669556df0097,0xdf9113bbeb374476,0xf1b1b77856df9756,0x19111ad12ff0f55,0x3911317447a66110,0x51bbb0e1b25253e1,0x68b68b01b02e1b52,0x395534224114747,0xe311777447a66330,0x11210001155773,0xb13b2b2b1256df11,0x1191311b1b56df17,0xab1447441141e155,0x11b13b8811001ad1,0x110013b10b124e13,0x1c1311b1956df19b,0x13b163b61113b1e1,0x6df881100121e13b,0xdf73e16b1311b1a5,0x72111bd744771d56,0xb10b1100171f56df,0x11bd1e15c1311b13,0xf1f44115b1440f41,0xe1bd14af143af4bd,0x311b13b881100121,0x4746dd78873e1ab1,0x466df44102f414ed,0x52117bb566df75b1,0xb11f32f550025551,0x5357b565f52b2b52,0x222020511e2521f,0xfd60f23e52550502,0xe242f23744726626,0xf565626b25b26262,0x47556b0060f2e532,0xf26b233f38b8b374,0x1f6b076df70fe66d,0x56b770df6b52f6b3,0x25b25b2e26b25b1e,0xf9e511f2e525b25b,0x6df476df6b22fd62,0xdf6b41f6b82f6b57,0x2976df876df6b770,0xf271f263f261f90f,0x595f086df85fe76d,0x9286df0094422752,0x3bbeb31e4386df66,0xf92f9b5f44486df9,0xe52221214866dfa0,0x447a663300355531,0xe51221381f3e3557,0xb668b986df0042f1,0xf55521f225574478,0x5f93f83f73fb0f91,0x3f50b560fa2fa1fc,0x21122211c16b2663,0x22b3f0b22fda3f22,0x1f2329b2686df200,0x2226b29]) (by decide +kernel)
def n101_d8_1 := n101_st 32 [0x5224002fc2e020b7,0x5e170045f9120017,0x2fc150b8bf0b8022,0x25f9120317e1703e,0x4bf0c42e2fc2e04,0x497e0a05c5f9122,0x4321fc2e0dcbf224,0x7d303fa603f9703f,0x114bfa687fa647,0x462297e0008a5e8,0x7018452fc23114bd,0x7e0588a5f86a2297,0x2dc03114b7114092,0x3f80a2295e0408a,0x4d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_1 : LevelN true n101_T 8 n101_d8_1 := n101_g8 (decHints n101_P 619 [0x6bd5f26b626266b2,0x2002221122216b12,0x1e2b0f23288786df,0x6df696df449596df,0x96df22b00f525979,0x292796df22217b18,0x243f0202e2996df2,0xf23112b22b22b51f,0x90fa96df4542c86d,0xf5f424c0f244a5f8,0x222112221ab12c0f,0x23c82861f70f2200,0xeaf53b1f1e283f23,0xf35542f93f3a63f5,0x680f6b449c5f3a71,0x1ff96df4545c0df5,0xf443652f57bf5363,0xdf885fa5a0df1a6d,0x5448bfa1f81f4586,0x44bb4a6df43a6df2,0xf57c7a0df595a6df,0xdf6b7a6df454dc0d,0x15155a2f3895f8a6,0x11b174473b661100,0x1151571e15115553,0x6df6699a6df00944,0xa6df93bbeb31e4aa,0xd0dfd2f936f4488b,0x110101154fa6df5,0x71663b3e51550501,0x1bbf3b1e11b13744,0x11b1112b6df1b6df,0x3b5553b565611616,0x38b8b37447553b00,0x1cc3b3b3b6df1e3b,0xe1b5bb50e1b27211,0xe468b68b01b01b40,0x355531e51121215,0x41e3557447a66330,0x15b01f0955194fbf,0x1191ebf11123f,0xb1213b2b2b146f11,0xe123f7b1e166f311,0xa6df551548b6df42,0x111519b6df523fb,0xf311b1213b10b110,0x6946b41e1ac1e123,0x436f554ab6df456f,0x5b4bb76f4bb6df45,0x10b1d2f11c111951,0x111311b12110013b,0xb81868861188119b,0xdf18000885d0df86,0x881888381b8880b6,0xa6df45c474811181,0x1b43b40b4100424f,0x559044011441e134,0x700207126686f772,0xcf72e21122275f23,0x721]) (by decide +kernel)
def n101_d8_2 := n101_st 32 [0x709c7f2747f2287f,0x7a260be260fe138b,0x2fd6c008af000252,0x5b8061296e0184a,0x14af014252fc2502,0x115e128045f80a1,0x41f2fc15094bf094,0x28225f82c1297e12,0x7f094bf0c4252fc2,0x2d80497e0a04a5f8,0x31fe9b1fc250dcbf,0x3a3fd383fa723f91,0x40bea7c7fa787fa,0x1a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_2 : LevelN true n101_T 8 n101_d8_2 := n101_g8 (decHints n101_P 821 [0x6df0086f95596446,0x2238b8b37667770c,0xdfae0df2c6df7af,0xe0df570dfbe0df57,0xf00977544577e2fc,0x74478c6df6697c6d,0xf99c6df9223bbeb3,0xdf3f0dfaaf77ac6d,0x515125b25b3cf4f0,0xbbbeb90d6df6f0df,0x3d6df96f5cf5159b,0xf2a6f2cf0dfbf0df,0xff0df0eb6df0ef0d,0xf68b68b9d470df9d,0x7b6fbd6df8cf9d6d,0xd25b2e25b2922474,0xf925b25b25b25b29,0x9d9ed6dfdc22401d,0xbbbbeb9dc9dc9dc9,0xf29cf9d2701dfe3f,0xbcfacf23e6df2e6d,0x6df27e6df2d01df2,0x9d111df9dc6f9d8e,0xfd6fbe6df9d470df,0x21b234141ecfde6d,0x7447a66330039553,0x3e3711dfe6f33377,0x1b2337fc73aa3232,0x272a21b2e21b21b2,0x3911df3811df371b,0x11df73fc7a3a3322,0x6df5f6df22b11dfa,0xc78f6dfaae11df6f,0x21dfa2021dfa7fcf,0xca77f6ffc2fcf721,0x200221100022557f,0x5c6df2b2b2fb6df2,0x6f0df22dc6df27b2,0x121bf6df322401df,0xb2447414141e2559,0x2e2f88220023cf2a,0x6f322501df7f0df2,0xf662db6df20b2e2f,0xb211225dae3f4c6d,0xf29b22002df6df20,0x22701df5cf22bc6d,0x25d221c1219f6df3,0x12225d5d2265d622,0xf22cc6df88220021,0x121af6df3229cf96,0x44772ef6df71e26b,0x22c1f3f6df2e6df7,0xb2200272007df711,0xdf3d6df221c6df20,0x5c1214f6df3223e6,0x24821df4222c1f22,0xfacf0f0df44217f2,0x224a21df4c1fc11d,0x2200211222c1ff3f,0xcfbf0df229e0df88,0xe2ab121d11df322b,0xf23cf0df32c21df2,0x873a6f2eb6df3227,0xf8e6df743c6df678,0xf49524e21df47f6d,0xf21df2f11dfc6f9a,0x72907df73ff0df32,0x42fe6df8cf39d6df,0x7df72231dfa07df4,0x11df201df747bbc0,0x1df5d9524431df47,0x20021105503b6f53,0x2eb27447f07df662,0x21119551113e2113,0x11a2e138b8b17447,0xe12c4b04f4b3b38f,0xb55206603b017df1,0x8b8b274471126623,0x931df4b222a11223,0x955103f111e22c4b,0x23e1217447a66111,0x51b1e20202021312,0x4768b68b0204e252,0x8b668b119552e147,0x2203e13111217447,0x447a662200295520,0xa111010105e21e17,0x31df112110011131,0x31df617df47f14fb,0x3717df3e13e]) (by decide +kernel)
def n101_d8_3 := n101_st 32 [0x5000102fc10064be,0x5e080045f8000817,0x2fc06040bf040022,0x5f8020817e08022,0x40bf040072fc0404,0x816e080125f8160,0xe2f810020b700c,0x68aa3f8680797c1a,0x34018bf27c6f1547,0x680097e1a0225f8,0x70d0072fc040d0bf,0x7e1a0125f8161a17,0x17c331fc491dc491,0x942f8943f866]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_3 : LevelN true n101_T 8 n101_d8_3 := n101_g8 (decHints n101_P 895 [0x2322a22110024f22,0x241df141df041df2,0x255125511e2b17df,0xdfd17dfcbcb34f12,0x27df64f57f54fe17,0x122b2b1012521002,0xf211000122121212,0x1df74fa41df0e17d,0x1274241e0627dfc4,0xf2441e41dfcbcdcb,0x2444f927dfcbcb67,0x251dfcb77fcb1214,0x288101212100044f,0x1211e02110002121,0xfd27df351df638f2,0xba4f142494f10f97,0x4b71270c0c237dfc,0xcb041dfb31df0c4b,0x1df351dfa7f34fcb,0xcd827df54fcdcdb5,0xdf637dfcdcbc7fcb,0xf17dfb4ff51dfe51,0xbfb737dfd51df67f,0xcb441cb931df04ff,0xcd57f141df14ffb2,0xcbcbc7fcbcdcd97f,0x27dfc4f161dfcbcd,0xbcbe27dfcbe0fcb0,0x4e7f0ecb3bcbd7fc,0xb047dfcb58fcb142,0x47fdb4b4bdbdbcbc,0xf10f84f64f241df,0x1df18f861dfcbcbd,0xf2551347dfcbcb94,0xbcbcd637df21e31d,0xdfe51dfcb121221c,0x1012661212100a61,0x211000122121212,0x861df161dff51df0,0x1216260003b147df,0x128810121210003b,0x4fb4f00211000212,0xa22e100247df18fc,0x6164e10bb61df2e1,0x47df11c61dfa1116,0x1e121a1d4f1e10b4,0x7df11f2f3ae13e4f,0x693e021212525374,0x3bbeb37447947df6,0xdf9a47df0b0b91e0,0x9471df3c47df9271,0x121211e021211e03,0xf0b0b93e02121212,0x57df9671df9e47d,0x971dfde039871df3,0x1df33a0b30bf4f0b,0xe43e05e43557dfb7,0x212128811e021215,0xdf328f88d71df3e0,0x8a837e03081dff71,0x81df596b009b61df,0x81dfd71df257df61,0xf004d57df0381df2,0x81df757dff4fe57d,0x1df781df4171df66,0xc981df0070c1288,0xbcb81df1e0c48f59,0xfb21d81dfc81df47,0x1df2efb48f5271df,0xf4b47df8f81df0e8,0x91df191df040091d,0x7df004db0b391df2,0x8591df1edb59dbd6,0x791df691df4371df,0x6b891df5471dfe4f,0x1df05ff71df457df,0xdf00bb050b91dfa9,0x71df7cd91df59577,0xf91dfe91df081dfc,0xf50b590021212626,0x606f57df0b0b181d,0x7df38b8b374476e0,0x3a0b30b681df0ba5,0x1212121211e02121,0xf0b0b0a1df3e0212,0xdff81dfb81dfa77d,0xdf891df3e67df591,0x77df8e0600603d91,0x33a0b30b1a1df0b9,0x321003677df177df,0x2f315b321aa2315b,0x91df05f35953002f,0x3007447a6639e03e,0x3777df277df33a0b,0x2f2f15b213e02121,0x21215b212c61df1,0xdf33a1df2a1df33e,0x81df067df0b0b281,0xf67df691df191dfc,0xf3b77df3a30b3de0,0x781df0bb57dfc77d,0x8b1e0355bb12210b,0x21210074478b66,0x35e03f91dfa91df3,0x3877df377df33a0b,0x3e77df34a1df1221,0xdf3d77df30b3a1e0,0x121211e0212135a1,0xf0b0b381df3e0212,0xdf291dfd81df167d,0xc57df9e0077df791,0xb881df0b]) (by decide +kernel)
def n101_d8_4 := n101_st 32 [0x51587f2e46f0407f,0x7e1c0ee1c0fe2b0f,0x380c2f8991fea01,0x40d0185f0400617c,0x7c06030bf0300f2f,0x5f8020617e060225,0xbf030072fc04030,0x8fe060125f81606,0x3e1fd3d1fd3c1fea,0x917e068245f2,0x7048022fc00048bd,0x7e030245f8240115,0x2fc01048bf048112,0x2024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_4 : LevelN true n101_T 8 n101_d8_4 := n101_g8 (decHints n101_P 895 [0x7447266101255100,0xb58f002110002121,0x11e021211e0cdcbc,0x68f3e021211e4288,0xdf88f31e4087df88,0xe48a831e4de039a1,0xf6693e0212151511,0xe03bbeb37447387d,0x998f9487df0b0b91,0x1e039ea1df3687df,0x1212121211e02121,0x887df0b0b93e0212,0x1df3a87df90b1df9,0xdf0b3b1dfde0392b,0x5b1df33a0b30b4b1,0x212161613f87df,0xdf0b0b7b1df50b59,0x8b374476e0606197,0xb8b1df0b097df38b,0x1211e021213a0b30,0xb1df3e0212121212,0xfbb1df397df0b0b9,0xf3697dfdb1dfcb1d,0x600603fb1dfeb1d,0xbab1df0b297df8e,0x897df797df33a0b3,0xe05bb53002121113,0x211e0474768b68b7,0x3003131aa203f313,0xa8f1c1df0c1df595,0x7447a6637e0b97df,0x1a1e1663e1666100,0xdf0b3c1df111a22e,0xe1f97dfc8fb8f4c1,0xe26664e20bc97df1,0xf7c1df222a1122a1,0x3ae22a7dfd8f8c1d,0x9ff8fe8f2224f22,0x3f1e12a3e25a7df,0xf15f1138e121a4e1,0xe1339f8a7df29f19,0xf695906b039a7df3,0xc1dfc87df68f7b1d,0xd1df59fba7df49f3,0xdf046d1df05d1df4,0xb1df64b1df78f7d1,0xc1b7df8cba1df48,0xc70c09d1df0c058f,0xbb1df0cbc0c90c50,0x1df0c1df0c70c40c,0x1df0c0c1bd1df2ad,0xb8c15fe8f7c1df4c,0xd3fcd1df49f0c0cd,0xd1df8cd3f0c0c07f,0xc69f7b7dfd3f8cd,0xcbfb8b7dfed1df1e,0x1dffb8fb98ffb5fb,0x4fb0587dffb4fbcb,0xb1c1dffb0e1dffb0,0x8c18c8c1dfb8ffbf,0x3f59ffbfb19ff8f2,0xf8c8cdd1df8cd3fd,0xc8cca7df3efb8c07,0xdf8c8cdb0b8c79f8,0xc04db3e1dfdb02e1,0xbcbdbfb8cdbdb0c8,0xbdb1dfdb8db9db5d,0xdba8fdbda1dfdb4d,0xdb29f09fd8fc8fdb,0x8c8c8d1df4d1dfdb,0xa1df5db7df8c1edb,0xe87df88feb1df6be,0x7b7df39f5e1df050,0xbb6e1df08c8cd3f,0x9a1dffb1df7c958c,0x54e1df69f6b1df,0x74473b6611001215,0xa2e106065e1311b1,0xb174472116619551,0x1e13b7e1df1138b8,0x101132e13b0c7df,0x151591b8e1df1101,0x1c7df68b68b0104e,0x511101011247471b,0x217447a661100195,0x2c7df3e139e1df11,0x10031e1a11d4f113,0xc7df3e13ae1df112,0xe1df121552155233,0x5f99f6c7df5c7dfb,0xdf2f1dfac7dfa9f2,0x11512004f1df3f1,0x121212121212b2b2,0xf1df06c7df210001,0x1d7df7f1df6f1df5,0xdfdc7df0b9f3b000,0x421274141b000af1,0x89f12241489f14,0x1121218820112120,0x1df612121e021000,0x72174d7df024147e,0x1df99fbe1df0c58f,0x2cb7c7df35fc9fcf,0x1dfcf1df25ffb144,0xfd9f8c7df002dfff,0x3b302df0202d]) (by decide +kernel)
def n101_d8_5 := n101_st 32 [0x702c122fc1201cbf,0x6e018245b8240497,0x2fd3f038bf048082,0x6120fe3e0fe070f8,0x340e2faa31fea21f,0x1c5f81c0c97c0,0x40e008bf0000e2f4,0x780c0716e0700457,0x3f0100e2fc01038b,0x17e0581c5f81c039,0x41fc03038b703809,0x405f2823f8dc3fd4,0x80bd000202fc0d0,0x115e100045f800,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_5 : LevelN true n101_T 8 n101_d8_5 := n101_g8 (decHints n101_P 810 [0xa9fdbcbdd7df2414,0xf1f1df602df502df,0x1df15529e1df8e1d,0x12120012211221ae,0x1212121212011662,0xff1dfc9f00210001,0xb1e03bed7df502df,0x12120003b1226161,0x2100011212188201,0xdf35f00b9f02f1df,0xdf0fd7df602df002,0x95101b002d7dfbc7,0x2df1162565b702df,0x2e7df00911655680,0x13bbeb374475d662,0x4e7df95d93e7df91,0xd02df5dc02df1b1b,0x165df02dfe02df,0x71661621e1559661,0x12dfa5e11b13744,0xf3b212df11112df1,0xdf512df412df312d,0xdf111612df3b1ee7,0x7df11b11ae7df9e7,0xa110019551113bbe,0x55362263e1317447,0x1e17447a66230039,0x1a1a11161616a4e3,0xfa712df11a11662e,0xdfa0f7df3e1a812d,0x2aa1166111baa1f7,0xf7df2ea912df1ea2,0xf0955191a12df1a2,0xc4b6b12df15b012d,0x2df4b2bfaf5f7df2,0x12b2b4b8f7df4be1,0xdf110001191022df,0x16e7df17b12b1112,0xe2b111122df39c9c,0xb2b0bf15f7dfa110,0x2b1df7df4b322df4,0x4622df42b522df11,0x2df441008df615b1,0x1bf43c822df06fa0,0x83bf3c106f12bf14,0x211001e02df1ab18,0x11a11881113ec1b1,0xf25555b66113c16f,0xdf38f802df55702d,0xf9f8e7df356df212,0xb61df26b6b2150df,0x6912df712df3c1df,0xe22df608dfb12df6,0x2df108dffaf808df,0x32df232df132df03,0x32df716fef7df2c3,0xdf74312df4b95714,0x2df4b6e22df4b4c1,0x41412df04f2c4b53,0xdfe12dfb8f632df4,0x7df732df532df032,0x64bf908df832df7f,0xdf6418df14a32df4,0xb02df4512df4b518,0x12df4b132df4bc8f,0x1812dfd32df8b51f,0xf8b6840df232df5b,0x6332df15b1bbe32d,0x100011c02df11c16,0x19b1612df1100112,0x2e10b1311b15e7df,0x32df4b113bb12dfa,0x113b4f7df662c4b7,0xb6613b003b225665,0xe3b223bbcc374473,0x1222553b02666207,0xe23b237447266261,0x42dff32df222a112,0xdf3b2a18df142df0,0x95532261611e2242,0x33227447a6613003,0xb3c18dfa5e3342df,0xaa226622aa11aaa3,0xb2ad18df4ea442df,0x2c4b3b23b5523b23,0xdf4b642df4be18df,0x23b23b22b2b028,0x39c9c23b27b22b12,0x18df2a0e2b1223b2,0x228df4b842df4b2e,0x4423b2243b4222b2,0xf3b2243b4542df3b,0x23b2ab2882542d,0xa8181223ec3b2112,0x2e2]) (by decide +kernel)
def n101_d8_6 := n101_st 32 [0x7010202fc01080bf,0x7e058405f8400397,0x2f803080b7080092,0x20697e078fe0681e,0x7c8c1fc0d230bfa9,0xd01a5f2843f9343,0x400034bd0000d2fc,0x781a0115e068045f,0x3f034112fc06034b,0x17e0201a5f802069,0x527c0b034bf03407,0x6e4f81a0497e0581,0x20b700c0d2dc0d0,0x20f93e0a81a4f81a,0x1a000bf03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_6 : LevelN true n101_T 8 n101_d8_6 := n101_g8 (decHints n101_P 684 [0xb7c1dff32df723b7,0x42df2c4ba42df4b4,0x642df8c1df3b4420,0xff18dfb42dfa42df,0xf243b46d42dfc42d,0x4b4bd8f142df728d,0x2342df830df742df,0xb8b23b442df3b8b5,0x23b23b2663b22bb3,0x42df220022110002,0xb121323b23b23b22,0x4bb42df4b222a220,0x131a11161122662c,0xdf3e13f42df11311,0x8b10019551113828,0x1132e12174478b66,0xd39511b3d3e11bdc,0x911155131134d524,0x7a28df669928df00,0xdf9115b395592744,0x3d28df9c28df9b28,0x2df652df552df399,0x115591001852df75,0xf1110027447166a1,0xdfa111a52df1952d,0x338df238df111b52,0xaa5598b668b1311,0xaa113662744711a0,0x33a538df2eac52df,0xaa7e3d52df1b31e2,0xf0955191e52df111,0xdf938dff52df952d,0xdf362dfb38df3162,0x762dff38df5bf462,0x91962df111862df3,0xb2b1a52df1100011,0x11121038df17b1a2,0xa62df1b38df1131a,0xf648dfc62dfb62df,0xf43f62df3e13e62d,0x52df441fc314072d,0x4172df43fc262df2,0x1ab111fc31262df1,0x121a8811001852df,0xe13272df1e131a11,0x2dfc52df695916b2,0x72df426f3840df71,0x72df7fc352df4144,0xdf15b740c0c95715,0xdf3672dff52dfb31,0xcbf158df772df362,0xb872dfa72dfc38df,0xb114fb72df441fbf,0xdfdbf772df462df5,0x2dfe72dfd72dfd38,0xdf14082df43fcaf7,0xdf4dbdb3282dfa58,0xdf382df5bf47f452,0xf582dffc482df662,0xdf99dcf42df3f42d,0xfae1dfe31df4d682,0x762df22442df812d,0x334d158df4d26f4d,0xf148df882df782df,0x4d982df272df848d,0x25b334da82dffcfc,0x4e3468df4d332237,0x3e3aa3373371b3fc,0xa10b1552df11c111,0x19b1b52df1100011,0x1e13111a121e28df,0xc58df382dfdbfcbf,0x3068df2e1a3782df,0x2df16b1e1a1a16a6,0x21f28df881100165,0x1e13882df1e13111,0x110001113168df,0x72df1134da2e1311,0xd58df482dfe72dfa,0xd31311121e13fc13,0xe1a1110011fc3134,0x221b668df2cf1b23,0x92dff82df768df1b,0x5251bb68df192df0]) (by decide +kernel)
def n101_d8_7 := n101_st 32 [0x7068022fc1a000bd,0x7e0d00c5f8340115,0x2fc1a004bf068112,0x45f8340397e0d008,0x187f068092fc0b06,0xd0105b8340196f5,0x40f2fc0d1fc741fc,0x78fc3f8fc0797f53,0x1903cbeaa07f1a47,0x797a0001e5f8,0x70080f2bc0203cbf,0x7e0881e5f80c0797,0x2fc0403cbf0040f2,0x64f8160797e0381e,0xb03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_7 : LevelN true n101_T 8 n101_d8_7 := n101_g8 (decHints n101_P 657 [0x768df222131221b2,0x592df492df392df2,0x202e21b221bf68df,0x17b221b2b9c2b9c0,0x241b7cf1b4241b21,0x1221b42427cf1b24,0x20222ab221b2e213,0x1b8b21b118ec81b0,0x2cfe8f1b8b246f9f,0x6cf4cff82df1b727,0x2dff8f992df868df,0xf968dfa92df4cf09,0xccd92dfc92dfb92d,0xf1b424778df4241b,0x92dff92df192df09,0x1bdc51b21b0a2df2,0x5255bb52511b2255,0x7cc661b1b001b2e2,0x1bbb0e1b511b5744,0xf6cf2e213122a21e,0x1b878dff92dfa92d,0x2220b221b2cc1b22,0xcc1b2111b221b020,0x1b2e2131221b6262,0x18281b0202221b22,0x1b21313e205b2201,0xfc92df992df22525,0x2661b22978df0a2d,0x1111b2e201207447,0x17447a6611001955,0x3e134d1e131a1112,0x23b1a2dfdc9513fc,0x512a2df1b5b1151b,0x669c78df0091e151,0x25b5b957447630df,0x2df3b3bd78df95bb,0xf6a2dfbbbbeb995a,0x19a2df188df7a2d,0x1515932e1003f111,0xca2dfba2dfaa2df1,0x74471663b11588df,0x11da2df3b1110210,0xb668b100191111b1,0xb111b1eb71444178,0x33d52df31b1e1bbb,0xea2df13e31e122aa,0xdffa2df15b955191,0xfb88df1b1b2df988,0x88df5b2dfdcf3b2d,0x1118b2df1b7b2dff,0xb2b9c1001919b2df,0xdf218a2df17b19c2,0x2df1b88df33e1ab2,0x98dfdb2dfcb2dfbb,0xc2df3e11bfb2df7,0x2df441411c2df41b,0x3d2b2df3d1b15b4a,0x1ab111412c2df41b,0x13b88ec10019a2df,0xd1b12b2df13c2df2,0xe11b4c2df1132e13,0xdf6150df916b8b1,0x6c2df8b5c2df1bf5,0xa2df717c2df73d41,0x1b8c2dffa2df15fa,0xf3a8df9c2df3b2df,0xdfcc2dfc88dfbc2d,0xf4ba2df5a2df5ac2,0xf19fdc2df441e78d,0x88dfec2df9c2dfdc,0x3b1d2df0affc2dfd,0xdf95412d2df41b3d,0xf1b4d2dfca8dfca2,0xb2df5d2df5b2df29,0x5b551eb53d6d2df6,0xdf42df1b5b1f42df,0x5b2bb92a2dfdcbb4,0xdc22dc39fe4f5beb,0xdfdc5c2dfdc7b2df,0xdf7d2df1b1bdc3a8,0x2df998df198df8d2,0x3d3ddc9d2df4c]) (by decide +kernel)
def n101_d8_8 := n101_st 32 [0x70dc0f27c0903cbf,0x3e0401e5b8060796,0x1fc1f03c9f0540f2,0x25fa8e3fd523f942,0x8bf000192f40006,0xc97e0c804578320,0x4192fc19044bf018,0x480e5f8080c97e00,0x19024bf02c192fc1,0x320416e018325b8,0x7014432fc60000bf,0xa1617e0c0fe218f,0xbf04c7f0b07f0,0xb8fe0282e5f85a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_8 : LevelN true n101_T 8 n101_d8_8 := n101_g8 (decHints n101_P 749 [0x1b1bdc15bbb52551,0xb3b8dfdc1b227733,0x1c1113e1b333d4e1,0x10013b10b16a2df1,0x33e1a21f78df19b1,0xd2dfec2dfbc2df11,0x13b1b7d2dfea8df5,0x11613b61b0b8df2e,0x11000117a2df16b1,0xb21088df881da2df,0xb8d2df1133e13b13,0x21111b1b8df1e11,0xf111bdc1e15b1b10,0xa8df6d2df0afcc2d,0xe10002e11b3d11bf,0xb11bdc1b11131001,0xf0092252255e13d1,0x74475b8df6694b8d,0x8df96b8df9223551,0xf0e2df338b8df97b,0x203e2df2e2df1e2d,0x7447266a22255902,0x8b6233e211222001,0x44722a00aa55968b,0xea4e2dfaa2236617,0x25e2df233adb8df2,0xf0c8df6e2df95529,0xdfae2df9e2df1c8d,0xde2df2225c8dfbe2,0x27b2a2b2b2200292,0xf31212a2211bb8df,0xffe2dfee2df21c8d,0x2df41e2ac8df0f2d,0xe2dfdd2df442242f,0xe28e2df243f2df48,0x88220023e2df2ab1,0x6b2e231212a2211a,0x4912df4e2df69592,0xdf7ed2df4244f2df,0xdf1b2740c95725f2,0x2df9e2df6e2df041,0x42fb2c8df7f2df6f,0xdf21b141df8f2df4,0x8df9f2df6f2dfae2,0xdf4abf2dfaf2df3c,0x2df4db6d8df24cf2,0xf2dfbe2df241dffd,0x2dfa82df4dce2dfe,0xb20e2df21c22258,0x19b8df29b22002a2,0x7f2df223121222a1,0xa7d8dfef2df9f2df,0x26b1e2aa226a6222,0xb8df88220021e2df,0x29291e231212211a,0x9d8df50508d8df91,0x3dfbd8df9103df9,0x403df2e7044022b3,0x3df603df77503df,0x4955177803df77,0x1b100144103b6614,0x1b71173b1e1c3f31,0xf2122e178c8c7111,0x2b96b90b0b2bb12d,0xe8df2b38b8b37447,0xf7f9a03df6c0e2b2,0xe03dfd03df2bd1f9,0x440637f2b2bf03df,0x59122177013df770,0x7d660b077466495,0xe8df113df38b8b30,0x513dfde8df313dfb,0xf70b0b7613df7d7d,0x75b72771f8df713d,0xf0c0c34f7913df71,0x2cff52df4b4bbe1d,0xe9f7976e2dffa2df,0x7ebeb1e7b13df667,0x75c6f8df9c13df37,0x3df98f8df77e13df,0xf13df45f7123df02,0xb9bf8df749dd8df7,0x44052b323df50507,0xdf1e7503dfff2df0,0x6694004771221423,0xeb3009445c0ef8df,0xe1dfdbdb441df3bb,0xfd82df062df4b4bc,0x9ff8df97e2df0b2d,0x823df75c5c7009df,0xfb23dfa23df923df,0x609dfc23d]) (by decide +kernel)
def n101_d8_9 := n101_st 32 [0x61fc1e000bf5b47f,0x5e3c8fe028f25f83,0x2f405008ab014022,0x5e80a0895e03000,0x1cbd010002f40100,0x17a0280e578000,0x92f40b000bd104,0x18005f80a1b95e00,0x20b700c002dc0,0xa0015e028005f8,0x7000022bc00008bf,0x7e0003e5f82a0017,0x2fc00044bf058002,0x5f8fe0017e18800,0x14092fc1400]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_9 : LevelN true n101_T 8 n101_d8_9 := n101_g8 (decHints n101_P 1028 [0x3932709df315b321,0x3bb97e37447a6633,0x162df505099809df,0xdf033df21211b2df,0x9dfc09df233dfa09,0xeb03bb39e09dfd0,0xdf733df633df3505,0x3dfa33df933df119,0xd60dfc33df0505b3,0xe33dfd33df68b68b,0x3df819dfbbbb4747,0x40b19df7da19df04,0x3122177343df7704,0x34004443df935553,0x34430e19dfa36663,0xe3643df331b37700,0xdf45c414243737a5,0x9df4129df40b4029,0x89f0044f21213422,0x43dfabb23dfab45f,0xf0529df00b43df0a,0xf3613df8808f629d,0xf43df03729df133d,0xdf0153df800053df,0x5e40353df0253,0xc1f5b6dfc0fbd5e4,0x806f7803df003df7,0xdf7cf262df542df8,0xdf223df78e2df2b2,0x553df88453df7423,0xf853df753df653df,0x3df7013df787953d,0xec8a53df343df7f2,0xb6602b2bfaf21218,0x33df889662b55062,0x9df439df90092b92,0x3639df7b7b92b553,0x53df2be53df39c9c,0xf2b2b163df063dff,0x39df45c41424950d,0x20df4747d0040b4b,0x39df363df6b6b348,0x39df333df676744d,0x219291997d663dfe,0xdf4b4b99f0c0c54f,0x2df3b2dff82df362,0x444955047b04099e,0x63df900999d09df9,0x963df2b2b9863df7,0xfb63df39a63df355,0xdfe63dfd63dfc63d,0x8df103df949dff63,0x12df25ffbfb57ffd,0x62df255515642dfe,0x55ae2dfdcf092df4,0x13df79ce8dfa03df,0xf273df5a49df77be,0x573df7b473df373d,0x5773df7b673df050,0x57b2b52b52b873df,0x7b7b12215973df53,0x3df7b007b7b97000,0x3df2b2b7bb73dfa7,0xf9937bd73df355c7,0x5bf4b4ba9fdbdb64,0x5be2df5b2df192df,0x73df797b7413df95,0xf7b7b083dff73dfe,0xb59df4741424a59d,0x59df40b4c59df004,0xdf203df34e59df4d,0xf1dfdbdb941df703,0x662df742dff12df1,0x7ce2df6b2df292df,0x3df683df083df755,0xdf533df44883df78,0x121b83dfa83df269,0x2e395503903032,0x7b3a2b2b3569df33,0x762df1e355669df3,0xdff7f5525517b2df,0x333509df8f8df0f8,0x93dff83dfe83df5,0xb9c050293df193df,0x597b55393df2b9c2,0x9009933000991221,0x2b2b9c593df493df,0x91e5693df7b7b99c,0xf3993d23df9813df,0xdf993df893df793d,0x479df5c441424a93,0x9df4679df579df44,0xfa447d0b44300477,0x1e344331b374879d,0xbee8df66d1f5662b,0xbe53df829df50b52,0x212121212b6c2b2,0x23df01c6c66d1f0,0xf633df3109df9b9b,0x6c0b0b0a3df320,0xdfb63df929df01c0,0xdf3369dfe73df273,0x2b0002b3793dfe83,0x1212103e2b62b62b,0xdf06b002f1df0212,0x733df3209df88123,0xfa29df06b0003b7f,0xdff73df373dfc63d,0x3893dff83df3469,0x9744774473f1df00,0x3dfd63df329df595,0x43df959df083df47,0x4f1df021212121a,0x3df05c74e49df70,0x119df3ae8df0b0bd,0xdf2a3df1a3df31af,0xdf05c000d79df3a3,0x39df0b0bf53df429,0x3df3993df093df3c,0xb745405a3df000a4,0xdf623df4445f9557,0x59df7b7be63dfc43,0x45f46a3df4a43dff,0xdf8a3df7b7a3df7b,0xab00212121210a43,0xdf3213df88e03df0,0x43df0ab0003bb933,0x3463df0b0b063dfd,0x3df003a93df193df,0x33df5bb53aa3df9a,0x5a3dfb29df59533a,0xf3b33df3559355bb,0x6f03df78874bc29d,0x163df5959d29df74,0x3df4069df673df2b,0xf723df49557b94ba,0xa3df3169df7be29d,0x53339df3c33df39c,0x3f29df79689df759,0x3df8b2df862df595,0x449f19dfd33df4f1,0xbf63df039df789df,0x9df70fa3df57b597,0x73df5974477bb98,0x853df183df]) (by decide +kernel)
def n101_d8_10 := n101_st 32 [0x50016b2f4000dcbf,0x7a02886578c00017,0x60bd0086f002aa2,0x997a0285857800,0x392f42d000bd00,0x2da5e80a0b95e0,0x400108bd078002f4,0x28060017a028f257,0x2d000082d403000b,0x15a000045e80a001,0x72f415000bd00002,0x225e82c0017a0003,0xbd0c4002f4000,0x20495e0a0005e8fe,0x2ab1fc000dcbd01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_10 : LevelN true n101_T 8 n101_d8_10 := n101_g8 (decHints n101_P 1226 [0xdf2b9553941b3df4,0x11239df3e33df2b3,0x3b2b2b1256df1121,0x91311b1c89df17b1,0x122df2e2193e1911,0x8df11ab2df266f22,0x2e89df94b3df929d,0x2b7b3df6b3df2500,0x327b28b3df22b2b2,0xf15c1772e29b3df2,0x3b10b1100421399d,0x11171171b2f311b1,0xcb3dfbb3df711b3b,0x21122111803df117,0x699df2b2b2fb6df2,0xfb3df22799df27b2,0x121a99df3220c3df,0x215e40405e42e299,0x3e0212128811e021,0xc7e03bbab33c883c,0xe2b0bf21218ec83,0xb92b9539df439df9,0xf939c9c3b99df7b7,0xf93c3df90e2b2e8d,0xc3df2b0a3df94c3d,0xf2b2b7c3df6c3df5,0xf5c5c8c3df122137,0x3777d0040b0b2a9d,0x9dfac3df3ec820df,0x13df6a9dfcc3df4a,0xc3df0b70b7613df0,0x2917d0d3df8a9dfe,0x922d3df9191d3df9,0xb5f1df0c0ca41df9,0x2df392dfa62df4b4,0x63df97b7bee2dfbb,0x3d3df2b2b9863df7,0x3df4d3df93309df9,0x6f8df96d3df3995d,0x1b9df97b0b9df7b9,0x1a3dfad3df9d3df9,0xf6b9dfcd3dfbd3df,0xfbfb74f499df4b3d,0xb842df322df6f1df,0x92dfb62df27b1217,0xbf8dffe2dfcb2df4,0xf7b93a9df3c3dfac,0xf7b309df7b7b0b9d,0x7bb79dffd3dfed3d,0xf7b0e3df050573df,0xb7b2b2e3df7b1e3d,0xb9df7b37b7b2b7b2,0xf7b97b17b227b13c,0xf2b2b7bb73dfa73d,0x7b5e3df37b7b4e3d,0xf1dfdbdbc41df993,0xf592dfc62df4b4b7,0x3df9ac90f2dfdb2d,0xdf6e3df7b97b7bbc,0xc9df7b7b4a3df7e3,0xdf0045c5c7712211,0xc9df0b0b8c3dfc59,0x5b3df31af3c9df32,0xdfdbdbd41dfcb3df,0x2df942df422df8f1,0xf2dfeb2df692dfd6,0xc9df3a3df75c5c71,0x423df6c9dfce3df4,0xf8c9dfee3dfb23df,0xf3df3211f3df0f3d,0x9df33932cc9df312,0xc9df37b3a2b2b356,0xdfe62df4e393933d,0x9df809df2121fb2,0x1b9df7a9df4c3dfa,0x5f3df3339397c9df,0xf8f3df7f3df6f3df,0x50293dfaf3df9f3d,0xc2b9cd60dfbf3df0,0x3dfdf3dfcf3df2b9,0x221997b8d9df7bef,0x9c593df493df9331,0x4df7b7b99c2b2b,0x3df9330df9033df9,0x4df3993fe3df9fc,0x404df304df204df1,0xf33ed9df5c331221,0x4909df3704df604d,0x9dfa3ec7d0b33300,0xf3904df331b3771e,0x2121a3e37373343d,0x829df50e2b22b2b1,0xb9a9df2b2b0a3df0,0x30b7b0b6e8df0002,0xf0002b2b00039c9c,0x2b32bb04df2ba04d,0x211e0212121212ba,0xc2b0b0a3df212121,0x3df9d3df0929df06,0x3df39c9df6e3dfed,0xe9df02b03104df5f,0x3a0b30bd04df0b5,0x2b38e9dfe04df37e,0xe021215e2b02b07e,0x9df021212121b9f2,0x3dffd3dfad3df0a2,0x4df6f3df3ac9df7e,0xe9df014df37e0320,0x1df2e0212121213a,0xf1a3df21212121af,0xf0d79df4a3df214d,0xdf0b0b5c3df0429d,0x3304df7f3df35a9,0xf0b0be99df0b43df,0x3cd9df0d9df3cc3d,0x3a0b31e0314df4e0,0x7b95383df7b1221,0xdf300414df2b2b7b,0xc43df212137b514,0xbe3df7b7bbd3df,0x614df000b43df7b0,0x130f9df7b30b7b0b,0xd3df7b814df7b122,0xdf0b0b7b0b43df0b,0x212137ba14df3914,0x43df0212121211e0,0xdc3df0b0b6c3df0d,0x37e03404df8f3df3,0xdf31b14df3213a0b,0xdf59293df3112c14,0xb2b30339f3df0b29,0xdf2e06f9df37b3a2,0x221031e0314dfe79,0xf9c2b2b9c0335391,0xf111b00037b37f9d,0x31e03af3df0c29d,0x9df2b522df212100,0xdf9f14df9250dfd2,0xf0e3df2b7c3df1a9,0x24df06e8df5c9d,0x14df839df2ba04df,0xb2b39c9c30e2b7b6,0x24df420df2b2b7b2,0x24df7b1221bf9df1,0xb7b424df007b97b3,0xace29df39c9c30e2,0xdf2bb04dfde3df7b,0x9df7b0e2b7b7b363,0x4df33339df2121ef,0xb303033bf3df3962,0xadf37b32b9c332,0x29df21212b9c1e2b,0x30301e39824df33f,0xb3320adf32ba2b33,0x210c2dff62df3337,0x7bcd3dfac039df21,0xf7b7b92e9dfcf3df,0xdf014dfe04df30ad,0x24df7bb24df7b969,0xc7b124df07b07b0c,0xf3337b37b2b9c2b9,0xadf73312217b20ad,0x70adf001af71af60,0xf5c5c820df0b0bec,0xdf993df8e3dfdd3d,0x5c3524df224df714,0xff04dfbb853df35c,0xff24df331221114d,0x3003134df933034d,0x7b3234dfa30e2b33,0xdf3df3239df1b333,0x611e01e50037b4e3,0x2100552121744726,0x3e0]) (by decide +kernel)
def n101_d8_11 := n101_st 32 [0x52ec7f294772947f,0x7f568ff560de5d8f,0x44bf5b8062feae1,0x40497e0a1ce5f9ce,0x7d0007fabc7f5b,0x580de470ee470fe0,0x6b11fcbc1f4bc1fe,0x97e0b0de5fd643f,0x92fc141bcbf1bc1,0xfe230fe838ff598,0x22feb41fc3c1fc5f,0x460115e1180]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_11 : LevelN true n101_T 8 n101_d8_11 := n101_g8 (decHints n101_P 936 [0x2e56560021212121,0x38b8b374476e0606,0xb30b434df0bc0adf,0x12121211e01e53a0,0x600609e53e021212,0xb634df0be0adf8e0,0x1adf734df33a0b30,0x6693e02121212131,0xe03bbeb31e421adf,0x4df31e431adf8891,0x811e021211e039b3,0xf8893e021211e428,0x39d34df31e451ad,0x43e09e48a831e4de,0x212128811e01e55e,0x8a837e02e58853e0,0x637e03e500112121,0x1e51221007447a6,0x110074478b668b1e,0xdf596b0093e05500,0xac71adf0043c6334,0xdfac4a34df6434df,0xf34df441adf8734,0x4df5991adf00bb04,0x11e0255100bb7c83,0x1770021217447266,0x21211e07cbcb7002,0x472b662b05002551,0x2b5050003bbeb374,0x211e0595357b591e,0x12121211e2b1e021,0x9df7b7b91e2b0502,0xe2bde039033df330,0x212121320adf7b35,0xb144df0050b5921,0x667006006b1adf0b,0x79b0b73e038b8b37,0x1e0212121213a0b3,0xb0b344df21217127,0x379b9b73e0d1adf0,0x603644df544df,0x77e03a0b379b0b76,0x428811e02121379b,0xe4ab8893e021211e,0x8a831e4de039ab31,0x693e0212121211e4,0x3bbeb3744702adf6,0x7b712adf0b0b91e0,0x211e039944df377b,0x121712721211e021,0xb732adf0b0b93e02,0x7de039b44df377b7,0x1377b73a0b377b0b,0x5bb53bb30021211,0x2100474768b68b7e,0x6637e05953001121,0x670802b77007447a,0xb04c44df074a1adf,0x87b844df4244df62,0xdf04022adf4e1adf,0xb82adf00e44df62a,0xe51af644df7c950b,0x73b6611001510001,0x3b1e1555311b1744,0x122e15111b207df1,0xe9f007440ce41df2,0x4ab0004492adf669,0xb1e4a2adf93bbeb3,0x54df354df9254dfa,0x121e2adf44029df4,0xb605066b722df2,0x54df550b555843df,0x7556b662b754df56,0x6b854df38b8b3744,0xb33adf954dfde9df,0x14df2121c60df6b6,0xbb594c54df43adf5,0x229dfe54dfd54df5,0x164df064dff54df4,0x368b68b4b3adf070,0x52121440404031e4,0x3003535553035050,0x9f43e3557447a663,0x44aba2adf55ac74e,0xb364dfc43df154df,0x464df4529dfabaca,0xdf564dfababacab4,0x8ab0ab0012210529,0x13abb54df3954df8,0xdf000d43df0ab212,0x64dfab3ab0bab664,0x37]) (by decide +kernel)
def n101_d8_12 := n101_st 32 [0x70d4022fc06008bf,0x7e1180e5e8020115,0x2fc0b008bf104022,0x45f9440117e01012,0x8b700c022dc0300,0xf97e0a8045f8100,0x4022fc16008af008,0x18125e8fe0115e18,0x2d008af2d4022bc2,0x8c0115e3d804579,0x70f0022bc58008af,0x5e1180456d6a0115,0x2bc35008af018022,0x2578160115e20804,0x8af288022bc0202,0x60]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_12 : LevelN true n101_T 8 n101_d8_12 := n101_g8 (decHints n101_P 942 [0x4dfa54df688946b4,0x453df88964df4486,0x85444adf43ca64df,0x53df88c64df44ab8,0x4df71e454d64df45,0x5f440c67f21214c5,0xf88864df464df004,0x3df3bbf64df3e64d,0x74df074df364dfe6,0x215ac374df274df1,0xb0bacf79df00ac12,0xace4adf355d4adf0,0x4f7575654df57b53,0x3df774df674dfdb8,0x74df415adfacac68,0x653df35adf443349,0xdf45adf454254df5,0x4c74df753dfab074,0x44bb4bbd74df44ab,0x74df174df95e74df,0xf85485adf4853df8,0x53df184df443084d,0x8f13adf669b76649,0x284dff43df80b440,0x9b1c9b12213c9b3c,0x9b5e8df669b354df,0x212139bd54df3000,0xf4adf9b9b274df00,0x9b00b9b0b384df08,0xd5adf9b3000053df,0x4df86b8182868863,0x8838e54df8000845,0x374df0028811e808,0x153df8005adf88,0x4164df48e5adf830,0x84df684df3f54df7,0x34253df884df4437,0x3064df344729df47,0x6464847446b353df,0x8822df28814b3adf,0x8864dff3adf614df,0xf08008f8a64dfab8,0xdf88ec83448284d,0x3a53df34984df485,0x121433474a84df44,0x301e3b84dfab3332,0xdf122153448a830,0xb330df56adf0033,0xacac330df430df0b,0x5754df5955566adf,0x84df484df35554df,0x41444764df714df5,0x222bf2224af44241,0x22ab2e84df3c2df,0x94df32288f84df20,0x2e2294df194df220,0xdf1ab14414441414,0x11b13b8811001394,0x42e11b3b111f3f13,0x494df45c4ab4ab44,0xa3df4407f77f2121,0x6a3df594dfabab7,0xfab3ab88694dfab0,0x4994df894df3794d,0x4df029df1e4ab4ab,0x440c251df21214a9,0x8b94df464df0045f,0xf3bbd94df3c94df8,0xdfe94df564df8a3d,0x4df1a4df0a4dff94,0xf448484129df4449,0x4df83bf288142a4d,0xab88b94dfc7adf91,0xa4df08008f84a4df,0x4a60df88ec834485,0xa4df4229df4a94df,0xa14df21213434442,0xabbbab7a4df6a4df,0xfaa4df9a4df8a4df,0x729df0c84dfba4d,0x4343434448ec82af,0x3ca4dfab33321214,0xfab448a83330301e,0x9df01221abacda4d,0xf3c7adf0b0bac062,0x43df012213ac6a4d,0xdf33a4dfab0bab0d,0x12121211e03abf7a,0x4ea4df43a0b37e02,0x3c7d453df88b94df,0x883c16f21214a4df,0x3cabfa4df00e03df,0x64df063df3ec2af3,0xb4df0b4dfab883c6,0x4150df3c3c2b4df1,0xc553df88ab43b4df,0x4b4df00ab8812215,0x463df3ec2af33cab,0xf5b4dfab83c8abab,0xdf347b4df43c6b4d,0x33003bb321213653,0x4dfab2e3ab1e3a88,0x4df4ab45c753dfe9,0x21214c2df272df8b,0xabab0b4dfab193df,0xab4df9b4df333ab3,0x8ec82af0ab0bb4df,0x2214bbcb4df4abbb,0x88ecdb4df00bb331,0x94df594dfabab2af,0xdfa93df1af853dff,0xab35b4df1b4df764,0xdf4fb4dfeb4df3ab,0x3df3434a9adf30c4,0x333003ab31221395,0x1b3332c4dfa383c8,0xf08f43c4333ab1e3,0x5a4df3c3c9b0f43d,0xbabe03df21212121,0xdf3c3c2b4df00ab0,0x3ec0b300086b4,0x3ca3c303c8]) (by decide +kernel)
def n101_d8_13 := n101_st 32 [0x70200229c03008a7,0x5e0103e5782a0115,0xe87f57c7f0c4022,0x75b0fe240fe110fe,0x1cbd010062f6b71f,0x497a0580c5e80c0,0x4062fc03018b7018,0x303e5f88e0317e0a,0x16018b7018442fc0,0x280317e3f80c5f8,0x7018372fc16024bf,0x7e1e8fe2f0ff5c0f,0x44bf0d4072f6b91,0x58225f882]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_13 : LevelN true n101_T 8 n101_d8_13 := n101_g8 (decHints n101_P 937 [0x4df9b894df9b1221,0xdf0384df3c0b9b0a,0x12139b8a4df30053,0xc4df21211e021212,0xdf33e0d9adf0b0b3,0xb303c03eb4df9b4,0x94df81822e81e03a,0xf80153df01a4df89,0xc83c183c28389a4d,0x213c83c803c03c83,0x4df33e021211e021,0x84df41e03fb4dfab,0x13aa4df0253df34c,0x126c4df315c4df32,0x83030037c4dfab31,0x14729df34033e0a8,0x388ec033ab3bb122,0x113ba4df0353df00,0xdf43a53df00031e0,0xdfab3332121348c4,0x8ecec3c3030339c4,0x89858778ec3c88,0x88381b8644646641,0x2881818ac4df1177,0x8466864877985818,0xdf38e40df8600806,0xdf88adf024df8d22,0x8dc4df5aadf88bc4,0x3df7b53df88ec4df,0xadf8e50df2e878c5,0xdf49f351df71278a,0x70d4df00787bce22,0x14adf938b8b777bc,0xf9baadf771d4df79,0xdfbc864df7bc3d4d,0x877182872d4dfd50,0x844864664daadf00,0xf2d1df87f38eb866,0x9878824adf98f22d,0xdf88d53df85d4df7,0x3932121faadf8c50,0x18289e37447a3300,0x30087d4df9885588,0x7766844864486684,0x378731e8383331b3,0x3df8032df59f97f,0x6b781d4df79856ba,0x4df8f49df88d4df8,0x866888ad4df8889d,0x8bd4df888650df86,0x8886685badf87666,0xdf4d1df10f8dd4df,0x798785cc4df98132,0xdf1e8783df8ed4df,0x6b232df8badf8550,0xf556bf7f5c2df26f,0xb0e4df5a336bbaad,0x1e4df0b4dfaf9df6,0x6540df6b6bbbadf5,0x4df9366695988655,0xc332df558896693e,0x36d4df955fc4df97,0xf224df7c4e4df399,0xdf7c7c5e4df1b4d,0x666e4df38f212123,0x6bd1f6c50005d1f,0x4df7aadf6aadf6b0,0xd0d3eaadf9b9b3d,0x5adfe53df50b0b53,0xe4dfed4df8d4dfb,0xcadf8e8df664e4df,0xdf3e9df150dff9f0,0x6b39e4df8e4df2b4,0xfbe4dfae4df69539,0x6f9f596b8b09ce4d,0x36b38bee4dfde4df,0x695906b06150df59,0xdacadf0f4dffe4df,0xdf5d1df94f3aadfd,0xff03df66ac4df356,0xf6b446b544454aad,0xdf163df420df050d,0x8ad4df86b588534a,0xe8df5e4dfbbadf6b,0xa64dfa39dfbc4df8,0xf2e4df150dff9f66,0xf4df695796b7ebad,0x8886b8b4942d4df2,0xdf7888b6f9f2e4df,0x4df5e4df59746420,0x53f4df695946b4fd,0x473b661100156655,0x55513b155311b174,0xfa4f95c0df2122e1,0x67dcadf009447d1d,0x3bbeb34966644bc6,0x4df91e4bc954adf9,0x4b39dfbc6f4df95f,0x481df21210dadf1e,0x55062b6002bbf1df,0x472b662b62b8f4df,0x2b3b40dfe40df374,0xdf59f4df50e2b2e5,0xbcf4df2bbf4dfaf4,0x1214b4dfdf9df2b2,0x353555363565652,0xa2e3557447a66330,0xdadf88666dadf858,0xfd0f77859f4df587,0x8883df8ff4df8d1d,0xf434105df49dadf8,0xdf8b545f4df5bdad,0x6b46bcda]) (by decide +kernel)
def n101_d8_14 := n101_st 32 [0x7288112fc11024bf,0x7e0a8225f8060896,0x2fc1107cbf11c112,0x25f86a0497a22022,0x287f0046a2fc7600,0x8385f9a60097e3,0x47f0043b2fc1c1fc,0x78960097f5d0fe1d,0x331fc012ccbf12c7,0x280095e02002569,0x700c012fc01024bd,0x7e008105b8060096,0x2fc15004bf0046d2,0x5f8020f97e23802,0x111]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_14 : LevelN true n101_T 8 n101_d8_14 := n101_g8 (decHints n101_P 707 [0x505df44bb405df8b,0x654fdadf4005df95,0xb1221805df4705df,0x9b9b6f4df6c1c9,0xf9b009b9b5e8df70,0x9b0d3665dadf4dad,0xadf9bf8adfb04df3,0xb663df70b0b7668d,0x34a05df42eadf9b9,0xd05df4c05dfb05df,0xdff05df7eadf8b04,0xdf215df115df015,0x40df38b4315df6c4,0x4415df04e39df4b,0x715df6615df515df,0xadf130df5a815df4,0x95af4df55588662f,0xf7c905df357f4df5,0xad1df775b4df524d,0x5dfb15dfa15df971,0xe15df27d15dfbcc1,0xdff15df97bd1df77,0x6110014554777025,0x1191311b174473b6,0x549e9f073e11b177,0x47bc225df7125df,0x325df9ab77ac4754,0xd3adf04ac12217,0xb525df66425df774,0x25df3700464df07a,0x3df90ca7f3725df6,0xcabd3adf9863df76,0xf20bdfabac825dfa,0xdfc25dfb25dfa25d,0xf7464df149df7049,0xf6b778630bdf925d,0x25df46641221d25d,0xb3766777e25df004,0xdfcd1dfb51df38b8,0x5df86b9974adf963,0xf135df90bdf6b8f2,0xe64df249dfbc235d,0x7127a0bdf035df77,0x4e3777a667300797,0x7459335df3777337,0x21218c2df672df74,0x454bb984adfa63df,0x349df535df435df5,0xf735df635dff64df,0x8b68b0725df0835d,0xfbc45eb774747776,0x179a35df7774935d,0x3330034435534122,0x734437b35dfa3666,0x7374e391e31b3775,0xc7f7f15dfa15df73,0x2dfcf1dfdd1df48f,0x72df1e4a42df8853,0xf76f2df9c2df4cf7,0xf325df7125dfe13d,0x25df781d4df7825d,0xdf74c35df4f25dfd,0xdfd35dfa35df7335,0x4045dff35df88e35,0x5df245df1e4145df,0xf3e4545df445df34,0xdf1e48860df8645d,0xdfed1dfd51df4745,0xff13df44ac2df872,0x33035df2d4df925d,0x94adff63df412bdf,0xdf51e4a45df945df,0x474d45dfc45dfb45,0x9444972bdf934449,0xa25df969fe51df55,0x45df399355135df9,0x174df073df055dff,0x55df4b155dfa45df,0xdf425df70b74b4b2,0xcd35df235df663d4,0xb21025df2d15df1b,0x1df4b455df355df4,0xf6cfcbfc9f0c0cf5,0x5df9b9b7f2dfbc2d,0x23df655df0b0b55,0x35df31c1cb25df00,0xcb4adfb63df320f4,0x2bdf1c9be35df9b1,0xf449dfbcbcf45df4,0xbc82bdfb45df274d,0x1755dfbcbc6bc6bc,0xf8835f0c0cb4f212,0x36b6bc25df00123d,0xdfc63df3b7f535df,0xdf6b8f35df86bc4a,0x4df549df055df52b,0x55df92bdfc45df37,0x755df9570955df08,0x55dfa55df045df74,0xcc2dfa72dfc55dfb,0x4245df9537d55df7,0x635dff55dfe55df7,0x59345df065df0073,0x725df3747bc960df,0x65df0c445df47597,0x5dfbc9570265df01,0x545df3735df7436]) (by decide +kernel)
def n101_d8_15 := n101_st 32 [0x32febb1fc31004bf,0x105b8080196e0200,0x287f0106d2fc040,0x6238085f8080a97e,0x7c04110bf0101f2f,0x20625f83a3b83a3,0x6bd1fc361febc1fc,0x78ca3f8423f8023f,0x301cbfaf87f1f47,0x100396e0180e5b8,0x7054072fc6d01cbf,0x7e0383e5f88e0397,0x2f43101cbf110072,0x2e812]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_15 : LevelN true n101_T 8 n101_d8_15 := n101_g8 (decHints n101_P 864 [0x4645df9537465df7,0x3b66110015755447,0xb1441155311b11e4,0xf565df04f4111511,0xf5a03dfb42df732d,0x3e8dfd35df1c8d4d,0x1badf80b44665df4,0x865df66c6765df9b,0xfb65dfa65df965df,0x19bff1dffbfb161d,0x2dfa92dfdbf29b12,0xdf1cc65df9f2dfec,0x9be35df9b1c1c273,0xf9b54bdf889b1c9b,0xb6c0be65df9bd65d,0xf9bb49dff65df9b0,0xf9b39b9b09b0075d,0x8686889b2e83175d,0xffbfbc4f275df886,0xb6b373df2881002d,0x49df86b88f35df86,0xdf8388080375df8c,0xb675df5575df8475,0xf775df040f4bdf49,0x1975df6875df045d,0x75df1b75df2a75df,0x9ffbe81dffbe0f2c,0xc42df832df202dfd,0xffc2dfb92dfd72df,0xf57050573df0af2d,0xf4559d4df1e5573d,0x65dfd75df1e4145d,0xdf66e75df6e65df6,0xf3044400e49dff75,0xf075df3185df085d,0x85df1e4e49df375d,0x85df42badf385df2,0xe72df685df585df4,0x785df443245df0af,0x85dfa885df0285df,0xb85df345dfa85df9,0xdf8660df0bc85df5,0x85df400d85df446b,0xbae85df445df3441,0x5df8095df5f85dff,0x295df04096bdf419,0x395df0385df545df,0xd42df884bf28810b,0xdf588576865773df,0x5df88765df080665,0xb36446444059df87,0xdf8495df1e488b8,0x9f391dfd7f1e5876,0x5df88595df302df7,0xfd92dff72df1e469,0x5873df5bf2df1d2d,0x795df1e51e45882e,0x95df895df88e65df,0xf885df1e4159df49,0xe4395dfe85dfc85d,0x1e48760df8a95df1,0x5dfb95df443645df,0x335571e532121649,0x2215e46a63030343,0x95df00185df57551,0x1dfe7f3e48b668bc,0x455bd4df5973df2e,0xdf175df5544745df,0x444badf4259df475,0x3b66110015445774,0x1517755311b17447,0x7440c58f71271e,0x937eb747bc667e9f,0x47bc755df9571e45,0x2177bdf2d95df174,0x402df07f07f761df,0xf182dfe42dfb32df,0xdfdf2df3d2dfe92d,0xf95df77045400383,0xdf071a5df97bdf66,0xa5df2a5df37006a3,0x5df57b4e5383df33,0x59df6a5df5a5df4a,0x4df76a3df459df73,0xc32df2121df4dfcd,0x76b00f95df64466b,0x483df38b8b376677,0x8a5df7a5df588555,0x6b77474df559df6b,0x14d2df282df070df,0x4dfe4adfd73df212,0x5759bb9447dadfdd,0x4e59dfaa5df9a5df,0xb68b0c7bdf0ba5df,0x45451b321215e468,0x6633003535553435,0x40b4771e3777447a,0x4b18bdf669b87bdf,0xed4df594b4bca5df,0x55df9b12218ff4df,0x9b68bdf0b0b9b7,0xb9a5df39b9be7bdf,0x4bfa5dfea5df4b39,0xdf502dfdbdb861df,0x2df5d2dff92df382,0x73df1b5df0b5dfef,0x889b1c9b9b674dfe,0x86b8bdf9b9ba83df,0x7bdf008bc8182868,0x9b2e838aa5df888f,0x73df602dfdbdb18f,0xb83df86b88774dff,0xf044b5df0c8bdf88,0xf46b5df49b955b5d,0x9b5df8b5df347b5d,0x46d2df482dfab5df,0x5df59bdf004bb5df,0xf8560df59eb5dfdb,0x9df4c7bdf344fb5d,0x5dfdb040c5df0426,0x3c5df42c5df8951c,0xdf5c5df4344c5df4,0x44f9bdfd20df5d20,0x957a5df54a5df555,0xb5df4e1dfa61df35,0x874df183df3b5df2,0x5dffd4df]) (by decide +kernel)
def n101_d8_16 := n101_st 32 [0x75847f53c7fafc7f,0x7e3f8c65fd802097,0x104b702c412f4631,0x2097e208105b806,0x7d061fc7f024bf05,0x5b8160196e058065,0x4bf02c6d2fc0b020,0x797e238165f8160a,0x501fc0b110bf02c1,0x280597e058625f8,0x702c372fc14024bf,0x7e208fe660fe5f8f,0xc092fc751fc511,0x60496e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_16 : LevelN true n101_T 8 n101_d8_16 := n101_g8 (decHints n101_P 664 [0x73b6611001955177,0x3e13177114124744,0x6a77355912211b3d,0x2e34004700307336,0x912211e373c83df7,0x48b668b77a00aa55,0x3772ea2f4dfaa466,0x210abdf775743aa3,0xf6691abdf0097712,0x4df9455474472abd,0xc5df3377205df9a7,0xb84dfd83dfbc5dfa,0xf3a3330abdfcc5df,0x5352e3bb53555abd,0x3a30b320f32121,0x31c1e33abdf39b33,0x213a36a6aa333a33,0xabdf88330037c321,0xf6abdf43e36b1e34,0xb66110014e537abd,0xb11155211b174473,0xf1e15111bb07df13,0xb8b50d1c0e4df5f7,0xdf782df66c60d6b0,0xdf1cfc5df21217d2,0xc31c1c42bdf1ce83,0xb6c0b0d6b6b3331,0xd5df9b4df7e9df,0xf9b1c9baabdf01c,0x6b66b6b1c2e6b1c2,0x1218d2df882df6b6,0xb6b52bdf6bf83df2,0xb4df9e9df3336b36,0x8cabdf06b02d5dfa,0xf1c4d5df56b7c86b,0x5df8b50fabdf5d5d,0xdf539d5df8d5df7d,0x5ebcd5dfbd5dfad5,0xbdf6b830df0dd5df,0xbb35500ebfd5df7b,0xb1e5df500e5df050,0xdbbdf3e5df2e5df6,0xdf982df21215e5df,0xdf55050293df09d2,0x2bdf51e4df1e5293,0x7730df660d555356,0xdf0d5df0bbeb0744,0xadf889df40adf2d5,0xd5df72adfbb4df50,0xb945df7c530e5dfd,0xdf4744eb4fbbdf5e,0x55bba45df54470cb,0xabdf2cbdf6b8e5df,0x93cbdf0094421217,0x957eb51e4630df66,0x1d5dfbbeb4455adf,0x551774c69df3d5df,0x4174473b66110019,0x1b773b1e1ac0df24,0x35321211bfc4e1,0x35553557447a6633,0x24df595921211e35,0x6c5dfe45df69adfe,0xdf073730df660d77,0xfbe5df0440700c84,0xfe69df7d69dfce5d,0xfee5dfde5df7c84d,0xf212133915dfcbad,0x6698cbdf0097799b,0xdf954457447630df,0xfbbeb77edadf975a,0xdff69df1f5df0f5d,0xd660d0dbb0b8bd84,0x17c905df4e4df590,0x20f0d0b0b0d33122,0xdf9b9b20f4cbdf00,0xf5df2f5df1c1c9cb,0xf45df484df793df3,0xf7c7c31c1c32b5df,0xeb4dff04d]) (by decide +kernel)
def n101_d8_17 := n101_st 32 [0x71b4092fc08024b7,0x7e238125f82a0497,0x2fc44024bf07c092,0x25fac40497e18812,0x7c8d1bec11fc3702,0x3fd843f8a83e8a83,0x4030dcb713c7713c,0x79440497a0406e5b,0x121fc03060bf0a47,0xfeb78fe019465f9,0x322cb70c4032dd70,0x61496e390065b80,0xc182dc0358cb70,0x5860196e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_17 : LevelN true n101_T 8 n101_d8_17 := n101_g8 (decHints n101_P 912 [0xb7f33122167c7c6,0xacbdf88b7f5cbdf0,0x893df20f2e7c6b6b,0x33b5df055df584df,0xbfb4df114df36b6b,0xdf20f950bb4f5df8,0x5df5e5df6f5df5f5,0xb6cbdf0538f5df7f,0xbbaf5df9f5df500b,0x5dfbf5df7c320df5,0xf357cbdf0500bbcf,0x5dfdf5df7c95ad5d,0x47447536bff5dfef,0x95dc5df155dfbb57,0x6110013e5006df7c,0x11155312174473b6,0xb1b331b1e51e1513,0x1bb82df31e4cc881,0xe5b93df53ad2df1b,0x106dfa1e51e45882,0xe4cdbdf43206df88,0x211e48a831e41e31,0x94491bdc0df1b21,0xe4edbdf669ddbdf0,0x889a5adf33935571,0x398e5df31e41eadf,0x4579df706df606df,0x91b906df1b1ebdf4,0x31e4cc881b1b331b,0xbdf33134df931b1b,0x45ebdf8894ebdf3e,0xd06dfa398e5df31e,0xe4679df43e06df88,0xdf1e48a831e41e31,0x31b31b3212148eb,0x36016dfa35505550,0x374434a0adf73366,0x1b21214e32e53300,0x55a00a68b8b6ccaa,0x3abb3e5a36637447,0xa705dfaccadfaa3a,0x31b1e5ccaa1b3aa3,0x7df1bfc0df1b1b3,0x16dfa1e531b1b3e,0xdfabebdfaebdfa33,0xe5f93df53aa3a316,0xf3b0adfb89df5bb9,0xe5df3e32c4df084d,0xf1c33122139dbdf9,0xd06df606df33adbd,0xebdfa33416df0b33,0x8331b3339b330039,0x8516df88639b1e38,0xbdbdf6b881828668,0x3008e06df706df88,0x3331b38838883888,0x5355533bb5bb31e8,0xe35bbbb555bbbb55,0x1661060069551112,0xa0b2e131a1744700,0xf255df0b6e4df111,0xe158bdfca5df565d,0xee8df6b50bfbadf1,0x2b0b12210e2b0b0b,0xb7000b660b06006,0x3bba3febdf70b444,0x7e4df2e0b92e0b3b,0xb413adf7d7a0b0b,0x16df315b3213c3c8,0xe37447a2e3595327,0x16df935553312215,0x4437003663060068,0x2130b9e31fbdf734,0x3663916df1c33321,0x38b8b0b08ba8b8b0,0x9b3330a16df33303,0xdf11c111662fbdf3,0x19b1612df1121b16,0x2e10b1311b14fbdf,0x65df4b113bc16dfa,0x13b5fbdf13b2c4b8,0xd16df22a3e210b11,0xdf965df355df1c22,0x6061120b78bdfea5,0x2a2329b26fbdf220,0x621e16df11c111,0x1131a17fbdf19b16,0x110bf16df1a110b1,0xffa5dfa65df455df,0x110b8fbdf10b88bd,0x42df22113b23b222,0xb121323b23b23b22,0x4bb65df4b222a220,0xc16df21212223b2c,0xbdf6c6c0b0bf16df,0x55df7aadf6aadf9f,0x30d0d3afbdf9b9b5,0xadf0a3df6c0b0b1c,0xc5df0b5dfc65dfc5,0xf226df2b2b2f5dff,0x4df37f426dfcfbd,0x2e0b1c21213c4dfc,0xdf0b0b06062e0b6c,0x3a0b30b9b0befb]) (by decide +kernel)
def n101_d8_18 := n101_st 32 [0x700ca32dc03248b7,0x6eb48065b806b796,0x2dc1500cb700d702,0x20416e018ee0183e,0x3c9b1fc0807cb705,0x3f8c23e8c23f9c43,0x42a1f82a054beb10,0x58fc0a8365f0363f,0x151b0bf394152fc1,0xfe0a83e5d8d83f8,0x711c152ed601fc1f,0x7e2d0fc290fc290f,0x621f4621]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_18 : LevelN true n101_T 8 n101_d8_18 := n101_g8 (decHints n101_P 1102 [0x60b0bd1f0b1221,0xb0b626df9b0b0b6,0xb30ba310cdf00cdf,0x326df2e0b1c0e0b3,0xc9b12210b0ba0b0b,0xb5e8df9b926df6c1,0x30b0b5dadf4dadf9,0xb4c4dfd04df39b0d,0x9b0b0b9b88a8bdf9,0x21ccbdf9b9ba26df,0xc32c26df31b26df3,0x16df33a1e3d26df1,0xb3a3360cdf39b3a,0xb212e26df0b12e3,0xdf0e0b426dff26df,0xbdf0b0b1c0b0b036,0x1e0b3330b30b0bdf,0xa9b0b0b90cdf0606,0x3a0cdf1c3312210b,0x60b3336df236df3,0xcdf33136df9b3360,0xb3330b1e3c0cdfb0,0xdf31436df3212e30,0x3636df1c3112536,0x39b30330b0a6a630,0xf1221033e0f0cdf,0x1cdf03366a31c32,0xb0a00111b00039b3,0x2121212100030030,0xbd1f212121211e0,0x9b9b755df3e06c0b,0xe8df666320f1c31c,0x37e03a0b30b9b0b5,0xa36a6aa311cdf9b,0x36df31936df3213a,0x3b36df6b3111b02a,0x33e041cdf8830300,0x36b3b7f12216a360,0xaaa0038851cdf03,0x25512e031e0113a,0x212174472661066,0x75df855df0021210,0x211e0e8bdf5b5df5,0x21211e428811e021,0x5df31e43c883c3e0,0x3c1e4de035f5df5d,0x212121211e483c8,0x374472b662b06600,0x5df91e2b1e03bbeb,0x394d5df3f8bdf967,0x211e2b1e021211e0,0xdf91e2b3e0212121,0x9f36df371cdf9d36,0xdf6d5df35e2bde03,0x5953001121213fcb,0x7447a6633e06060,0xe3146df046df3a30,0x91cdf3a3a303f1b3,0x323321e322a1cdf3,0xdf22b14df9a3df1b,0xdf1b221be9adff5a,0xfa55df4eadfaa8e4,0xf319bdf8b5df485d,0xdfa1e237f5df8d5d,0x289df2936dfa2436,0x5c4df684df24f9df,0x21b21b2a21b23232,0xfa1cadf25b1b25b3,0xf1bbdf33aa3ab05d,0x1100195511130dbd,0xb1f1012074473b66,0x96df13b1a2e127f1,0xdf11311b1607df1c,0xbdf9b5df585dfb55,0x6df3115b31b1e129,0xdf3a3a3e3346df24,0x311e311c1cdf3b1c,0xe1546df1446df113,0x1cdf1d1cdf13b1a2,0xc14dfaa3df311b1e,0xe4dff9adf06adf11,0x5dfc55df5eadfaa9,0x5df339bdfab5df68,0xa1536dfa38f5df9d,0x5f9df389df1a36df,0x131316c4df784df1,0x3aa3ac05dfa2cadf,0x46df31dbdf2bbdf3,0xf146df5953246df0,0xbb33122133346d,0x507447f1cdf669eb,0xf96eadf916adf905,0xb36df636df3349bd,0x3006007c4dfd14df,0x3355bb1221001b33,0x110074478b668b0,0x8ba559122100033e,0xaa06607447338b66,0xe3a3cadf2eaae4df,0x31e0746df033e01,0x44726611e0255100,0x21211e0212121217,0x21215e021212121,0xe02121212121211e,0xf8eadf0b0bbe4df3,0xdfdb5df985dfe55d,0x39f5dfbd5df369b,0xf05df0b4cadf00fe,0xbdf4bbdf33a0b30b,0x1212121e0121232d,0xbce4df3e0121212,0x85dff55df9eadf0b,0xd5df379bdfeb5dfa,0xb5cadfde03af5dfc,0xdf33a0b30b015df0,0x121212133dbdf5bb,0x7447630df6693e02,0xdf0b0b91e05bbeb5,0x389bdf9b85df9cea,0x11e021211e03bbeb,0xb93e021212121212,0xf9946df912cdf0b0,0xadfde03bbeb332cd,0x3a0b30b115df0b6c,0x34dbdfed5df3]) (by decide +kernel)
def n101_d8_19 := n101_st 19 [0x7108bfb147f2f46f,0x7f638fe0fd8c5f83,0x1101f2ec421fc151,0x22d8fe5f0de4e0fe,0x7c531dc531fc5b1f,0x5217f648625fd903,0x5a07f2907f0c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_19 : LevelN true n101_T 8 n101_d8_19 := n101_g8 (decHints n101_P 516 [0x1e021215e43e05e4,0xee4df3e021212881,0x5dffd5df3beadf88,0x9551118a837e03cf,0x20017447a6611001,0xdf7cbdf54e13a111,0x64df9bbdf733b33,0x6633003bb3212134,0xb3215e350057447a,0x300595311203f315,0x21035e07447a6630,0x478b668bebbb3312,0x9eb9330df9ebbb74,0x3bb1afb7f20f33eb,0x25510036e0746df0,0x2121744726611e0,0xff85df165df00210,0x21213e0a9bdf1c5d,0xe021211e428811e0,0x1e4eeadf880f4df3,0x4de03ef5df3e5df3,0x12121211e48a831e,0x744742cdf6693e02,0xfadf0b0b91e03553,0xdf3c9bdf9095df91,0x11e021211e0391e5,0xb93e021212121212,0xf9d46df952cdf0b0,0xfde0391e5df372cd,0xb30b615df0b1f4d,0x2138dbdf4e5df33a,0x4df0050b59212121,0x8b8b60fadf0b0bfe,0xdf3e036637447006,0xa0b30b715df0b8ca,0x21211e0212121213,0xcdf0b0bf46df2121,0xf195df365df3e092,0xf2e5df3b9bdf2c5d,0x82cdf6000603df5d,0xe03a0b30b056df0b,0x11136dbdfbbbdf37,0x4478b668b1001955,0x33e1313b11161267,0x331221230df33595,0x478b668ba2cdf009,0x97c936adf9655674,0xdf7c916df33e9bdf,0x1230df7c9c4df724,0xb66368b1e3559122,0x6dfa333600674478,0x5e3a1]) (by decide +kernel)
def n101_d8 : List (List Nat) := ((((n101_d8_0 ++ n101_d8_1) ++ (n101_d8_2 ++ (n101_d8_3 ++ n101_d8_4))) ++ ((n101_d8_5 ++ n101_d8_6) ++ (n101_d8_7 ++ (n101_d8_8 ++ n101_d8_9)))) ++ (((n101_d8_10 ++ n101_d8_11) ++ (n101_d8_12 ++ (n101_d8_13 ++ n101_d8_14))) ++ ((n101_d8_15 ++ n101_d8_16) ++ (n101_d8_17 ++ (n101_d8_18 ++ n101_d8_19)))))
theorem n101_l8 : LevelN true n101_T 8 n101_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n101_l8_0 n101_l8_1) (LevelN_append n101_l8_2 (LevelN_append n101_l8_3 n101_l8_4))) (LevelN_append (LevelN_append n101_l8_5 n101_l8_6) (LevelN_append n101_l8_7 (LevelN_append n101_l8_8 n101_l8_9)))) (LevelN_append (LevelN_append (LevelN_append n101_l8_10 n101_l8_11) (LevelN_append n101_l8_12 (LevelN_append n101_l8_13 n101_l8_14))) (LevelN_append (LevelN_append n101_l8_15 n101_l8_16) (LevelN_append n101_l8_17 (LevelN_append n101_l8_18 n101_l8_19)))))
def n101_x8 := toC16 n101_d8
set_option maxHeartbeats 0 in
theorem n101_len8 : 627 = n101_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n101_g9 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 627) (nx := n101_x8) hs n101_cfg n101_l8 n101_len8 rfl
def n101_d9_0 := n101_st 32 [0x71147f0b87f0c87f,0x7e1a0fe080fe128f,0x1fc0e1fc121fc0c1,0x63f8343f81a3f840,0x7d0007f0647f03,0x10fe378fe738fe0,0x4111fc061fc021bc,0x780e3f8083f8023f,0x7f0247f02c7f1047,0xee018ee018fe1b8,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l9_0 : LevelN true n101_T 9 n101_d9_0 := n101_g9 (decHints n101_P 3050 [0x101018d15b5b9555,0xf3b6163b6d1de2df,0xdf414f1fe1f1fe2d,0x2f1bf0f13f2df2f2,0x555b56f2df1beb11,0x15b13b13b2e15b95,0xf51522f91b11b15b,0x51b595953b598f2d,0xaf140f3b113f3b59,0x1b11b150fed14af3,0xc3b1b3b32f3b5af1,0x51b203df11f1b3bc,0x6b25b1e255b3e55b,0x1e525b25b25b25b2,0x1e5050560fee521f,0xdf55566556542ffd,0x55543f5554545703,0x2f6b231f80f5570f,0x53f2e03dfd03df25,0x13df200f241f282f,0xdf6b61f6b90f6b3,0x13df71f613df6b67,0x4445444e9f4485f8,0x4c13df404044495f,0x4a5f3e445f464644,0x2e15b15b1f13df44,0x1b11b145b2e43b88,0x1fcaf81f11a0f92f,0x3f73f1b1e4b0f889,0xf41c5f8893f3b1b8,0x1b1e411b11b1e4a1,0xdf5b95551e48cc8,0x2b23df202025b27a,0xb2c23df5b6265d5b,0x5b2d23df5b4245b5,0x3df0e5b2c3fd5f0e,0x55b5555b9133df03,0xb25b25b25d25b1e2,0x33df525b2f925b25,0xc2f5959595959593,0xdfeaf2b1f5d2f5f,0x28c0df27bf6bf25c,0x5d9bf5dac0df28bf,0xdf5d370df5dcc0df,0xdf243dfec0dfdc0,0xdf251528d10000d,0x1622d0df15b5b11d,0x24142ce2df136f26,0x15d0df2d2f1443df,0x5b02121bbf2abf,0x1f1212121215b10,0xdf00fbf56f46f212,0xf3b3b66f053dff43,0xcf1e0df0e0df253d,0x1b86f76f1b553df0,0x43df01cf3b075f3b,0x1b0ebf23f0e43dfd,0x3b6af3b153df01b0,0xf653df1b3bcc3b1b,0x3e05b021211b753d,0x215b2127e0df105b,0xdf4e027af15b2121,0xdf052e0ae0df09e0,0x63df0b0bce0dfe53,0xdf0f0df8afee0df0,0x3fe03aaf9af3363,0x6600604f0df3f0df,0x1e0d53dfc53df1e0,0xf0df3cf1e0be0df4,0xdf005cf7f0df1e06,0x33a0b30be2f0bf53,0x96f003563df463df,0xf0df1e0d63df51e0,0xf0060664e0cf0dfb,0xaf0df41e0ef0dfa6,0xf63dfe63df1e0,0x121001df000ff0df,0xdf2128cf105b2e02,0x1df1b6f212121201,0xf0b0b501df3e0240,0x1df9cf701df973d,0x3acfa01df3c73df9,0x30be3f0b873dfde0,0x3e73dfd73df33a0b,0xb1bcf152515b2000,0x1df162615b296f5,0xb2f73df142415b2d,0xf01df15b2e01df15,0x12105b0005b12121,0xdf5b212c6f121212,0x3df683df00ccf111,0xdf983df3b3becf78,0x3df911df811df711,0x1bb11dfa11df1bc8,0xd11df3b0c11df3b,0xdfd6f0583df483df,0xb883df01b01b0411,0xb460df3b1b3be6f3,0x61be83dfd83df1b3,0x1df515e11df6d166,0x1012d0df1021dff1,0xe2df165b6121df10,0xdf293df414193dfe,0x1b8b18b1bfcf1393,0x7e0df115b15b1f6f,0x5b15b15b3e618cf1,0x521df1b11b421df1,0xfb93df11721dfc1f,0xf3f1e6a21df6c93d,0xf1b0a3df27fc21df,0x31df61bf21dfe21d,0xf1a93df993df1e60,0xf611b11b117f821d,0xdf1a3df1b5e6d93d,0x5253b5b26661b2a3,0xf202025b2131df3b,0x4243b5b265b6231d,0xb28b3b5b24a3df3b,0x2223b23b331df3b8,0xb2e65b62201df25b,0x23b2431df3b23b23,0xdf22631df531df5b,0x931df1e6ba3dfaa3,0xfccea3dfb31df03f,0x1e6e31df6cc47f14,0x4f38f29a3df8a3df,0xcc5e62460df2cc20,0x24f1cc0b3dffa3df,0x15141dff0f1041df,0x101d2f134f241df5,0xa616afcf1441df10,0x144b3df4f2df144f,0x5b5b36b3df5b3df4,0xc6f11101f15b15b1,0x1431df3b1a421df1,0x24f154f5b1b5b15b,0xcb3df1164f57f5b3,0xffb3dfaa74fdb3df,0xc3df67fe41dfd41d,0xdf3251df77f84f32,0x3df197fa187fa6c3,0x1df941df1bb3dfab,0x3df194f3110f31a4,0xdf33aa3ac41dfaeb,0xdf35c3df4c3df3c3,0x6f25b2221b21b351,0x1b21b21b21b21b2b,0xb5b25b25b1b54f5b,0xdfdc3df22d0fa4f5,0xf0d3dfccccc7fec3,0xd3dfb4ff51dfe51d,0xf1b1bc4f161df1b3,0xf460df51b5b252e0,0xdfbc3df2e7fcc2d7,0x21b2b51dfa7f2cc3,0xdf025b20258f221b,0xcc1bccd51dfccfc3,0x61b8b2628b1b1bcc,0x1b1b5d3df4d3df1b,0xf1b41b5b2426d3df,0x1761df24f15b041d,0x1df18f515861dfeb,0xb61df10101abf1a6,0x3df18b3b6163b8b1,0xfcd3df414bd3dffd,0x5b15b15b5b1bdd3d,0x13b11401df17af11,0x5b1b24f15b15b13b,0xf11f2fe4fd4f5b1b,0x3b271df4e3df3e3d,0x71df471df6e3df3b,0x1df1b9e3df671df5,0xdf1b971df871df77,0x1df3b1b71df3bde3,0xdf12e3df1e3df1c7,0xd71df1b1171df071,0xdf3b5e3df128f1b1,0xf1b3bcc3b1b3b371,0x1bce3dfbe3dfae3d,0x5255b5b25b5b2f4f,0xf202025b2f71df5b,0x81dfa626a5b2081d,0x2f3df5b4245b5b21,0xf221b21b761df5b3,0xa2521df1b5b22246,0xb5b25b321b21b5b2,0x381df281dfd4f5b1,0x81df8f3df7f3df22,0x1df881dfaf3dfaa6,0xb81df3df3df48f98,0xdfa2d81dfa3c81df,0xf26f3df5f3df2e81,0xdf23232581df481d,0xf33aa3a781dfa9f3,0x1df8d93ff3dfef3d,0xb9404df304df5bf8,0x9a23df521f522f95,0xc1f111df0056fb2f,0x2fbf2df531df2b2b,0xfa4f57f733df92f6,0xdf9555000281dfe4,0xdf604df62b62b291,0x94691df591df9704,0xf05f9b04dfa04df4,0x4dfeb9b91dfa91d,0x4df5500050014dff,0xe2b0a1df9214df11,0xdf52a1df9414df51,0x9814df54a1df93a1,0x14df588f978f568f,0x8f2b0ba1dfaa1dfc,0x1df0ea1dfda1df09,0xdf01b1df00b1dffa,0x4b1df2b3b1df02b1,0x1df2b9c2b5b1df2b,0xb1dfb24df7b1df6b,0xf24dfbb1dfab1df9,0x1dfccf00fbfdb1df,0xcf2df631df2b2b72,0xf64f833dfa0f72f,0xdf114df381dff2fd,0xb2bfb1df134df214,0xdfa8f1c1df334df2,0xdfc8fb8f734df3c1,0xb0e8fd8fb34df7c1,0x5f009f124df0f8f2,0x49f039f029f019f1,0x9c2b59f2b2d1df2b,0x44df5d1df4d1df2b,0xd1df2e01e57d1df9,0x21212121215b2e08,0xe5134df053e05021,0xad1df9d1df03fe09,0xdfe44df1e0660060,0xf000dd1df41e0f44,0x54df0069f000ed1d,0xdf33a0b30b79f0b3,0x5b0003654df2e1,0x1df5e1df00754df0,0xa54df0060664e06e,0xe09e1df41e0b54df,0xdf000e54dfd54df1,0x2551064df000ce1,0xe02121212121211e,0x5953595950b59052,0xb30b25f0b99fde0,0xb4443464dfa9f33a,0x4445444564df4445,0x6444854df443f1df,0xdf444000764df464,0x53fed964df4445f1,0xd6f0023f6bf223df,0x2e4bd438f88821df,0x71dfa7f941dfe5f,0xf0015ffa1df481df,0xdf88b9fb64df7f1d,0x64df2e4bf1df4af1,0x2dfff1df35fc9ff,0x302df80202dfd9f0,0x1e0f91df4e91df40,0xdf40502df0402df4,0xaf8702df3c2e4602,0xc74df444802df482,0xf4b02df4a02df444,0xfe91dfd02df4c02d,0x2df43c4954dff91d,0xf012df4f02df4e0,0xebf7bf323df82f5,0x4f3c3c17f411df0,0xf171dfb51dfa41df,0xdf0019f0b1df581d,0xc3c212df112df8f1,0x512df412df312df3,0xf812df712df612df,0x2df0a12df3c0912d,0xc2af3cfaf006f0b1,0x9194df6b5b6b6d93,0xdfce0df66f95595b,0xf1e6a21df6ecf501,0xfd33df91f51fff2d,0x6681df271dfc7f74,0xf6b0906b291df966,0x46b022df9656294d,0xb6b0bf9494df6b49,0xa1df9694df6b8b98,0xf5953e6974df5950,0x2df595522df9422d,0x6822df65722df962,0xe1df444df624df1e,0xbf164df212dfb9f0,0xd22df616f3bf2bf1,0x22dfe22df6f9f5e6,0x5b444132df3a4dff,0xf44454445a4df444,0x7a4df4040444332d,0xdf48b48b4441e646,0xbf523df90f32f8a4,0x1e6e6fe3fe2f6af9,0x1dfd51dfc41df1e4,0xd1df4b1df781df37,0x84dfd64df25f79f2,0x32df9a4df2e41e66,0xf6a32df4bf832df7,0x1e41a1df41e6b32d,0xfe32dfd32dfc32df,0xb4df1e46e646f32d,0x2df5b142dfe1f743,0xdf95595b7342df24,0x1df701dfee0df0e0,0x47931dfbcbcf3f71,0x71dfe51dfd41df74,0xf591df7444881df4,0x42df542df070442d,0x42df676bc022df76,0xf942df7557842df7,0x42dfeb7b42dfa42d,0xf5952a1df9d42dfc,0xe42df4545959e64d,0x52df92c4df595744,0xbcbc252df152df50,0x514df7452df352df,0x2df552df7bf1df44,0x7447852df752df65,0x47bc960dfbc952df,0xf1e543c4df7f42df,0xf811df9cf8af1e0d,0x52df2e403f88c21d,0xf51dfe41df5b2e4a,0x3a1df5981df571df,0xf4545588422df2e5,0x52df1e5452e4e42d,0x2dfd52df88c52dfb,0xf52df2e4614df4e5,0x162df062df044404,0x794df4362df262df,0x44645bf4462df2e4,0x8660df8662df6464,0x862df444762df5e4,0xf44cd4df4445b2e4,0xed4df4040444a62d,0xf3e4fd4df4646444,0x95591e4df444d62d,0x1df901df0f0df0cf,0xf1e4b31df8827f91,0xdf948f671dfb4f67,0x22df9cf1df5954a1,0x59452e4632df5885,0xdf88072dff62df59,0xe45a1df4272df172,0xdf572df472df26f1,0x60df8772df1e4672,0xbf0f34be4df1e485,0x51b5b3ce4df1b5b1,0x1bccaa1b1b331b95,0x31b1b3043df1b63f,0xdf3030305f3ebeb9,0xe4dfa636a0bf3de4,0x4df434dbf942df3e,0x3568f95551f4df0f,0x5559595a59b74df5,0x82dfa55eb9f72df,0x4df924df3182dfa3,0xdf2e3412dfc9f374,0xf33aa3a732dfa1a4,0x76f1e536f4df282d,0x1dfa11dfa01df9af,0xdf103df14f6b6be2,0x7f84f143df73f713,0x871df771df161df7,0x5b2e5482df5b81df,0xf2e5622df2e578f5,0xf4e5f72df3e52c4d,0x2df6b6b682df582d,0x44dfa24df882df78,0xdf512df35f554df8,0x2dfa82df982df364,0x55505d82df52cfb8,0xf6b832df6b2a4df0,0x658b56b830df6b7c,0xff82df5f4df658b5,0x5505df5192df305d,0xbebebbb5eb545554,0xfeb9605dfeb5bbb5,0xeb0bb0ebebbb492d,0xb6bb67c8bbb805df,0xfeb4bb4ebebbb8be,0xaf86f9559555905d,0x7cf21dfb11dfacfa,0x83f5a0df65f47f7c,0x1dfc4f251dffc0df,0xdf59588f9c81df97,0x42df595722df9902,0x9872df595052df90,0xc7c6cf4cfbb1e5eb,0x8b1dfa92df992df7,0xfff1df3e1df6d1df,0xdfb92df1f1df612d,0x2dfe92dfd92dfc92,0x7cf92df7c4bf7c03,0x92df382df7c320df,0x5b4441a2df0a2df0,0x15df51e4515df444,0x445a2df4a2df1e46,0x4661e4915df40404,0x2e4b15dfa15df446,0xd0df1b85f1b705df,0x1e4cc881b1b331b0,0xdf3f4f1b1b351df3,0xf374df337d1df9b1,0xda4df88132dfa84d,0xa31a2df192df31e4,0xdf43aa2df889a2df,0x8a831e41e31e49a1,0xf3b80f3be15df3e4,0xf0b5b0b2d0df3bc2,0xf63b003b5b3bca2d,0xdf3be31df2e6031d,0x460dfa433df3ba03,0x50b291dfda2dfa3b,0x1df5225dfea2df0b,0x84df474df00d8faa,0xfea4df2e6822df6b,0xdff62dfb52df152d,0x1e6a4cf582dfa2e4,0xf40b504df025df60,0x2dfa125df0b4fa2d,0x1b2df0b8ba8b0b0b,0xf0c34dfd14df05e6,0x4df60a0a0812dfd9,0x2df666b32df666b9,0xf8f4dfa660d6662b,0x823df31f13faa05d,0x5b2dfdcf3b2dff5f,0xfc11df0075f6b2df,0xf533df93ff7f9f2d,0xfd81dfb71dfd7f87,0xdf9b2df8b2df7b2d,0x4df00e8fba1dfd25,0x52df252dfc84df57,0x82df3e4df072dfc,0x666c15df6cf682df,0xfab2dfb25dfa25df,0xdcb2dfbb2dfc25d,0xd34dfe14dfdb2df,0xeb2df0912df202df,0xf4df3f4df0fb2df0,0xdf9e69a2dfb05df9,0x23df52f40f5e60c2,0xdfd11df001cfb1f9,0x7f633dfc5fd1faf2,0x8fe81dfc71dfe7f9,0xd84df674df00f8f9,0xf172dfd52df352df,0xdf782df182df4e4d,0x4dff14dfd15df992,0xdf0a12df302df0e3,0xf4f4df02c2df01c2,0xaa2dfc05dfaf4d]) (by decide +kernel)
def n101_d9_1 := n101_st 6 [0x711c7f0547f1b47f,0x188fe220fe0f8f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l9_1 : LevelN true n101_T 9 n101_d9_1 := n101_g9 (decHints n101_P 561 [0x1e03c2df0005b000,0xdf5c2df1e0735df5,0x1e00c2df601e66c2,0xdf835df1e04c2df4,0xc2df08b08b000935,0x121211e61e021217,0xdf452df1e63e0212,0xdf35e4df272dfe52,0xe02e6063a92df882,0x3d05dfbf4df35e67,0xd2f38c0df1b41f1b,0x1b9c2df8c2df5b1b,0x3cc2dfbc2dfac2df,0x1bccaa1b1b001b5b,0x10f3b33df1b113df,0xdf05f33d71df1b1b,0x53fc2dfec2df5dc2,0xf774df0029f1b1df,0xdffa4dfaa1bfe84d,0x6e4df26f062df552,0xaf33b92df982df3,0xa636a0b2df31d2df,0x45dfc04df32d2df,0x245df145df434,0xdf01c2dfa0eb2dfa,0xdf402df0244df424,0xaf33d2df000b12,0xaa3ac32dfac94df0,0x1213e05dfcf4df33,0x2121212121211e02,0xb2e05d2df04d2df0,0xb0b2bf3e06d2df05,0x162df652df0b4df0,0xa82df37e4df472df,0x2df07d2df03c92df,0xfbe0c45df052e08d,0xdf0bd94df4e03d2d,0x8b08b03a0b30bd32,0xfdf4df360608b060,0x45df0a45df03f05d,0xd2df09d2df042e0b,0xf35b1b5b3abf1b01,0x5df53ebbd2dfad2d,0x2df0af3dd2df35f4,0x45df8b36a638baed,0xf34cd2df43255dfe,0xbf1b00f1b000055d,0x460dfaa1b1b001b8,0xf3c33df1b213df1b,0xf2b1df328f1b1b94,0xbff84df874df0039,0x2df752df1b4dfaa3,0x2df38e4df572df26,0xa0fb2dfa3d92dfb8,0x344df524df02c2df,0xe00af3006f502df0,0x32dfae94df0e2df1,0x15dfef4df33aa3ae,0x1e2df0005b00030,0x3e2df1e0555df51e,0xdf0060664e04e2df,0xe2df41e06e2df5e2,0x755df655df1e02,0x21211e02121ed2df,0xb16f3e021212121,0x62df852df2b4df0b,0xf2cf39e4df672df3,0xf0e2df00fe03e92d,0xb30bf32df0bf94d,0x1b3115dfff4df33a,0x1b331bcc0df1b61f,0x37e2df1b5b1bfcf3,0xdf1b513df1b1e65b,0x9f5b1df31b1b3f33,0xbf3094dfa74df335,0xe2df9e2df58e2df0,0x662df952df1e653a,0xdf7cf3ae4df772df,0x2df3030b2df33f92,0x4df1e62b2df603be,0xfaf702df3644df82,0x5df594df368b62e3,0x6d55dfc55df434b5,0x15df105df3668b8e,0x32]) (by decide +kernel)
def n101_d9 : List (List Nat) := (n101_d9_0 ++ n101_d9_1)
theorem n101_l9 : LevelN true n101_T 9 n101_d9 := (LevelN_append n101_l9_0 n101_l9_1)
def n101_x9 := toC16 n101_d9
set_option maxHeartbeats 0 in
theorem n101_len9 : 38 = n101_d9.length := by decide +kernel
def n101_d10_0 := n101_st 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l10_0 : LevelN true n101_T 10 n101_d10_0 := levelStep_fast (nl := 38) (nx := n101_x9) (decHints n101_P 66 [0xf1fe1f30f90fdd8d,0xf12f66f0f55f02f,0xbd22fad61f6d51f0,0x1fed4af3af40f13f,0xf65f83f6632fb0f9,0x33f42ffda1f60f21,0x2f31f6680f70fd5f,0x5af50f81fa0f92f5,0xf82f53f72f62fcaf,0x2f68b641f611f673,0x43fb3fa3fa]) n101_cfg n101_l9 n101_len9 rfl (by decide +kernel)
def n101_d10 : List (List Nat) := n101_d10_0
theorem n101_l10 : LevelN true n101_T 10 n101_d10 := n101_l10_0
set_option maxHeartbeats 0 in
theorem n101_L : LowN true n101_R n101_T 11 := lowSearch n101_B n101_l10 (by decide +kernel)

def raw : Nat := 4249985150310432960
def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [15, 2]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n101_T) (V := 13) (p0 := 6) (p1 := 15) (p2 := 47) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n101_B n101_L h hlt

end PEqualNP.Outside.V_meta_130470__k13

theorem PEqualNP.Outside.V_meta_130470__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4249985150310432960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4249985150310432960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130470__k13.upper, PEqualNP.Outside.V_meta_130470__k13.lower⟩
