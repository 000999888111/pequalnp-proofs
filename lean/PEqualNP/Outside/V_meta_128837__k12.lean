import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128837__k12

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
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
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xffff0000ffff0000ffff0000ffff0000
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xffffffff00000000ffffffff00000000
def w5:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w6:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w7:=0xf000f000f000f000f000f000f000f0
def w8:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w9:=0x30303030303030303030303030303030
def w10:=0xfcfc0000fcfc0000fcfc0000fcfc
def w11:=0xf000f000f000f000f000f000f000f000
def w12:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w13:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w14:=0xfcfcfcfc00000000fcfcfcfc00000000
def w15:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w16:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w17:=0x22222222222222222222222222222222
def w18:=0x54545454545454545454545454545454
def w19:=0x88888888888888888888888888888888
def w20:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w21:=0xaaaa0000aaaa0000aaaa0000aaaa
def w22:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w23:=0x50505050505050505050505050505050
def w24:=0xfcfcfcfc00000000fcfcfcfc
def w25:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w26:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w27:=0xfafafafafafafafafafafafafafafafa
def w28:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w29:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w30:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w31:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w32:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w33:=0xf0f00000f0f00000f0f00000f0f0
def w34:=0xcfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc
def w35:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w36:=0xfafafafa00000000fafafafa00000000
def w37:=0x20202020202020202020202020202020
def w38:=0x55555050555550505555505055555050
def w39:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w40:=0xcececececececececececececececece
def w41:=0xfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0c
def w42:=0x55555555000000005555555500000000
def w43:=0xecececececececececececececececec
def w44:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w45:=0x2020202020202020202020202020202
def w46:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w47:=0xf0f0f0f000000000f0f0f0f00000000
def w48:=0xaaaaaaaa00000000aaaaaaaa00000000
def w49:=0xf0f0f0f000000000f0f0f0f000000000
def w50:=0xffffccccffffccccffffccccffffcccc
def w51:=0xfffff0f000000000fffff0f000000000
def w52:=0xffff000000000000ffff00000000
def w53:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w54:=0x33332222333322223333222233332222
def w55:=0x33333030333330303333303033333030
def w56:=0x70707070707070707070707070707070
def w57:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w58:=0xf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0
def w59:=0xffff555500000000ffff555500000000
def w60:=0xffffaaaaffff0000ffffaaaaffff0000
def w61:=0xff00aa00ff00aa00ff00aa00ff00aa
def w62:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w63:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w64:=0x33333333000000003333333300000000
def w65:=0x44444444444444444444444444444444
def w66:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w67:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w68:=0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0
def w69:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w70:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w71:=0x32323232323232323232323232323232
def w72:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w73:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w74:=0xcfcfcfcfcccccccccfcfcfcfcccccccc
def w75:=0xddddddddccccccccddddddddcccccccc
def w76:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w77:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w78:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w79:=0xfcfcfcfcccccccccfcfcfcfccccccccc
def w80:=0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w81:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w82:=0xfefe0000fefe0000fefe0000fefe
def w83:=0xff000000ff000000ff000000ff0000
def w84:=0x3030303000000000303030300000000
def w85:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w86:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w87:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w88:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w89:=0xf500f500f500f500f500f500f500f500
def w90:=0xf888f888f888f888f888f888f888f888
def w91:=0xfa0afa0afa0afa0afa0afa0afa0afa0a
def w92:=0xfefefefefefefefefefefefefefefefe
def w93:=0xf8f8f8f800000000f8f8f8f8
def w94:=0xcccc0000cccc0000cccc0000cccc
def w95:=0xf800f800f800f800f800f800f800f8
def w96:=0xf0f00000f0f00000f0f00000f0f0000
def w97:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w98:=0x10101010101010101010101010101010
def w99:=0x30303030f0f0f0f030303030f0f0f0f0
def w100:=0x33330000333300003333000033330000
def w101:=0x33333300333333003333330033333300
def w102:=0x55550000555500005555000055550000
def w103:=0x55555454555554545555545455555454
def w104:=0x74747474747474747474747474747474
def w105:=0x88f888f888f888f888f888f888f888f8
def w106:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w107:=0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0
def w108:=0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0
def w109:=0xa8a8a8a8aaaaaaaaa8a8a8a8aaaaaaaa
def w110:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w111:=0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
def w112:=0xbabababababababababababababababa
def w113:=0xcccc8888cccc8888cccc8888cccc8888
def w114:=0xcccccccc00000000cccccccc00000000
def w115:=0xf0f03030f0f03030f0f03030f0f03030
def w116:=0xf202f202f202f202f202f202f202f202
def w117:=0xf5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0
def w118:=0xf8f8f8f800000000f8f8f8f800000000
def w119:=0xfdfdfdfd00000000fdfdfdfd00000000
def w120:=0xfefefefe00000000fefefefe00000000
def w121:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w122:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w123:=0xffff0202ffff0202ffff0202ffff0202
def w124:=0xffff0303ffff0000ffff0303ffff0000
def w125:=0xfffffcfc00000000fffffcfc00000000
def w126:=0xffffff00ffffff00ffffff00ffffff00
def w127:=0x3030000030300000303000003030
def w128:=0x700070007000700070007000700070
def w129:=0xf000fc00f000fc00f000fc00f000fc
def w130:=0xf200f200f200f200f200f200f200f2
def w131:=0xf300f300f000f000f300f300f000f0
def w132:=0xf400f400f400f400f400f400f400f4
def w133:=0xfc00fc00f000f000fc00fc00f000f0
def w134:=0xd0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c
def w135:=0xf000f000f000f000f000f000f000f00
def w136:=0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def w137:=0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def w138:=0x30303030000000003030303000000000
def w139:=0x31313131303030303131313130303030
def w140:=0x3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a
def w141:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w142:=0x55005500550055005500550055005500
def w143:=0x55505550555055505550555055505550
def w144:=0x56565656565656565656565656565656
def w145:=0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c
def w146:=0x70007000700070007000700070007000
def w147:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w148:=0x9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a
def w149:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w150:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w151:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w152:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w153:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w154:=0xababababaaaaaaaaababababaaaaaaaa
def w155:=0xacacacacacacacacacacacacacacacac
def w156:=0xaf00af00af00af00af00af00af00af00
def w157:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w158:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w159:=0xc0c0d0d0c0c0d0d0c0c0d0d0c0c0d0d0
def w160:=0xcacacacacacacacacacacacacacacaca
def w161:=0xcfcfcececfcfcececfcfcececfcfcece
def w162:=0xcfcfcfcf00000000cfcfcfcf00000000
def w163:=0xd0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c0
def w164:=0xe4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4
def w165:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w166:=0xececececfcfcfcfcececececfcfcfcfc
def w167:=0xf0f00000f0f00000f0f00000f0f00000
def w168:=0xf200f200f200f200f200f200f200f200
def w169:=0xf3f3f2f2f3f3f2f2f3f3f2f2f3f3f2f2
def w170:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w171:=0xf800f800f800f800f800f800f800f800
def w172:=0xfcfcececfcfcececfcfcececfcfcecec
def w173:=0xfe02fe02fe02fe02fe02fe02fe02fe02
def w174:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w175:=0xff0eff0eff0eff0eff0eff0eff0eff0e
def w176:=0xff0fff0cff0fff0cff0fff0cff0fff0c
def w177:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w178:=0xffff3030ffff3030ffff3030ffff3030
def s1_T : Nat := 0x2e002e002e002e002e002e002e002e
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (5,4)) (RL (5,9)))) (RN (RN (RL (2,0)) (RL (1,9))) (RN (RL (2,10)) (RL (2,6))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0:=[([w3,w2,w0,w5],[1,2,4,5,3,6,7,8])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 5 (rfl)
def s2_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,4,s2_C.map (mkCut true s2_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0:=[([w3,w2,w0],[1,2,4,3])]
noncomputable def s2_D2:=(BL s2_G2x0)
theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 63 (rfl)
def s3_T : Nat := 0x3aa03aa03aa03aa03aa03aa03aa03aa
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s3_t : Tabs := (1,0,s3_C.map (mkCut true s3_Z),RE,RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w3,w2,w0,w5],[1])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 5 (rfl)
def s4_T : Nat := 0x380aa000380aa000380aa000380aa
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,0,16)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,4,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,4,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2,4]),(0x330033003300330033003300330033,3,[0,4,2]),(0xf000f000f000f000f000f000f000f,3,[0,4,1])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s4_t : Tabs := (5,24,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (15,13)) (RL (15,31))) (RL (1,0))) (RN (RN (RL (1,9)) (RL (5,4))) (RL (3,19)))) (RN (RN (RN (RL (16,18)) (RL (17,19))) (RL (3,2))) (RN (RN (RL (16,0)) (RL (1,2))) (RL (5,13))))) (RN (RN (RN (RN (RL (15,11)) (RL (17,21))) (RL (3,18))) (RN (RN (RL (16,24)) (RL (17,0))) (RL (3,11)))) (RN (RN (RN (RL (16,20)) (RL (17,9))) (RL (7,6))) (RN (RN (RL (15,14)) (RL (17,25))) (RL (5,21)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w21,w97,w2,w5],[7,2,9,8,3,1]),([w21,w101,w0,w5],[1,3,9,8,14,2,4]),([w61,w2,w87,w1],[9,3,1,4,8,10,7]),([w21,w70,w2,w5],[12,3,1,5,10,8,7,2]),([w21,w61,w2,w0],[8,5,3,1,10,4,2]),([w21,w46,w2,w5],[11,5,9,1,3,8,2,7]),([w61,w113,w0,w1],[3,1,9,4,2,10,7]),([w21,w54,w0,w5],[3,1,11,8,5,2,4]),([w21,w55,w0,w5],[1,3,9,8,5,2,4])]
noncomputable def s4_D3:=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w157,w2,w0,w5,w1],[3,11,5,10,1,8,2,18,7,6,25]),([w21,w2,w0,w5,w28],[3,2,5,1,4,7,6,25,0]),([w113,w0,w5,w1,w28],[5,2,4,3,1,9,6,11,21,7,0]),([w149,w2,w0,w5,w1],[3,1,12,5,7,2,4,6,10]),([w54,w3,w0,w5,w1],[1,3,11,5,2,4,6,10,0]),([w158,w2,w0,w5,w1],[11,5,19,1,2,4,8,6,3,10,7]),([w61,w3,w2,w0,w1],[5,3,1,4,2,6,8,10,0]),([w21,w96,w2,w0,w5],[3,1,5,6,2,10,9,12,4,15])]
noncomputable def s4_G4x1:=[([w153,w2,w0,w5,w1],[3,11,5,10,1,8,2,4,7,20,25]),([w70,w2,w5,w1,w28],[1,5,3,4,2,21,6,8,26,0]),([w61,w2,w0,w1,w28],[1,4,3,2,5,6,8,27,0]),([w54,w0,w5,w1,w28],[5,2,4,3,1,11,6,8,25,0]),([w2,w87,w5,w1,w28],[3,5,1,2,4,9,6,11,12,7,0]),([w2,w0,w174,w1,w28],[3,2,1,4,9,5,12,6,8,7]),([w70,w3,w2,w5,w1],[2,4,3,1,12,5,6,10,0]),([w2,w0,w5,w1,w28],[3,5,2,1,11,4,6,8,7,25])]
noncomputable def s4_G4x2:=[([w21,w100,w2,w0,w5],[5,4,2,6,1,16,23,11,3,14]),([w21,w2,w0,w5,w1],[3,1,5,2,4,6,10]),([w21,w2,w0,w5,w126],[9,8,3,4,1,7,2,5,0]),([w97,w3,w2,w5,w1],[9,2,4,3,1,16,8,6,15,0]),([w151,w2,w0,w5,w1],[3,1,12,5,7,2,4,6,10]),([w101,w3,w0,w5,w1],[9,1,3,2,4,6,14,10,0]),([w147,w2,w0,w5,w1],[3,1,12,5,7,2,4,6,10]),([w21,w2,w0,w5,w50],[11,5,2,4,14,7,25,8,1,0]),([w46,w3,w2,w5,w1],[9,3,1,2,5,6,11,10,25,0]),([w21,w83,w2,w0,w5],[3,1,4,2,9,8,10,6]),([w55,w3,w0,w5,w1],[9,1,3,5,2,4,6,10,0]),([w21,w2,w0,w5,w32],[9,8,3,5,15,1,7,2,0])]
noncomputable def s4_D4:=(BN (BN (BL s4_G4x0) (BL s4_G4x1)) (BL s4_G4x2))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1)) (LL s4_B s4_W s4_I3 s4_C4x2))
noncomputable def s4_G5x0:=[([w53,w3,w2,w0,w5,w1],[19,18,7,2,13,3,6,4,5,8,1,17,27]),([w3,w2,w0,w27,w5,w1],[3,1,5,13,6,7,2,18,12,4,26]),([w96,w3,w2,w0,w5,w1],[9,3,1,6,15,12,16,4,26,0]),([w3,w2,w0,w5,w121,w1],[3,1,4,2,13,7,5,8,6,20,27]),([w102,w3,w2,w0,w5,w1],[3,1,4,2,6,5,7,9,13,22,0]),([w3,w2,w44,w0,w5,w1],[5,7,2,4,13,6,1,11,3,14,25]),([w17,w3,w2,w0,w5,w1],[2,14,7,18,6,16,5,11,3,1,12,13,25]),([w2,w0,w5,w1,w28],[3,4,5,1,2,11,16,8,17,14,10,15,6,25,7,0]),([w3,w2,w0,w5,w1,w28],[3,4,6,1,2,5,10,13,9,7,25,26,27,0])]
noncomputable def s4_G5x1:=[([w3,w2,w0,w6,w5,w1],[11,5,7,13,9,14,2,8,25,15,16,6,26]),([w21,w2,w0,w5,w1],[3,1,4,2,6,14,11,7,8,15,10,25,0]),([w83,w3,w2,w0,w5,w1],[9,3,1,4,2,5,17,6,8,27,0]),([w3,w2,w0,w5,w1,w50],[11,5,2,4,6,9,14,13,25,1,26,0]),([w3,w2,w0,w5,w1,w32],[9,3,5,8,1,15,16,26,2,6,25,0]),([w20,w3,w2,w0,w5,w1],[19,6,7,1,5,13,4,3,2,12,15,16,26]),([w85,w3,w2,w0,w5,w1],[19,18,24,2,1,5,9,8,13,10,7,0]),([w21,w3,w2,w0,w5,w1],[1,3,2,4,5,6,9,13,7,22,0]),([w3,w2,w0,w5,w1,w126],[3,12,2,1,8,17,28,29,5,0]),([w100,w3,w2,w0,w5,w1],[9,4,2,6,14,11,13,3,25,0])]
noncomputable def s4_D5:=(BN (BL s4_G5x0) (BL s4_G5x1))
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x1 : K true s4_T s4_t 4 s4_D4 s4_G5x1 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LN (LL s4_B s4_W s4_I4 s4_C5x0) (LL s4_B s4_W s4_I4 s4_C5x1))
noncomputable def s4_G6x0:=[([w3,w2,w0,w5,w1],[9,3,1,4,2,6,7,17,8,14,28,29,15,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 48 (rfl)
def s5_T : Nat := 0x280aa000280aa000280aa000280aa
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,3,19)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,19,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (17,19)) (RL (5,21))) (RL (17,16))) (RN (RL (7,19)) (RL (5,4)))) (RN (RN (RN (RL (15,11)) (RL (15,31))) (RL (15,14))) (RN (RL (1,0)) (RL (17,21))))) (RN (RN (RN (RN (RL (15,13)) (RL (17,25))) (RL (5,9))) (RN (RL (3,19)) (RL (1,4)))) (RN (RN (RL (5,13)) (RL (3,2))) (RN (RL (17,9)) (RL (3,11)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0:=[([w21,w20,w2,w5],[13,3,9,2,1,4,8]),([w21,w53,w2,w0],[9,6,1,2,4,3,5]),([w53,w19,w0,w1],[7,1,2,3,9,14,5,6]),([w53,w15,w2,w1],[7,1,2,3,9,4,5,6]),([w21,w17,w0,w5],[12,2,1,3,4,5,8,10])]
noncomputable def s5_D3:=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w15,w3,w2,w5,w1],[1,4,6,2,7,3,13,10,5,12,9,8,0]),([w20,w3,w2,w5,w1],[2,4,6,1,13,3,11,7,10,5,8,0]),([w110,w3,w2,w0,w1],[1,3,6,2,7,4,11,10,8,12,13,9,5]),([w53,w3,w2,w0,w1],[2,3,6,1,11,4,7,10,8,5,0]),([w85,w3,w2,w0,w5],[2,3,4,1,7,11,6,9,5,8,10]),([w21,w3,w2,w0,w5],[1,3,4,2,9,6,7,5,8,10,0]),([w19,w3,w0,w5,w1],[3,4,6,1,2,7,12,13,9,10,5,8,0]),([w17,w3,w0,w5,w1],[3,4,6,1,2,12,11,7,10,5,8,0])]
noncomputable def s5_D4:=(BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
noncomputable def s5_G5x0:=[([w3,w2,w0,w5,w1],[7,1,3,4,6,11,15,2,18,17,9,16,19,0])]
noncomputable def s5_D5:=(BL s5_G5x0)
theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
theorem s5_L : LowN true s5_R s5_T 6 := lowSearchT s5_B s5_I5 48 (rfl)
def s6_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,8,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w165,w0],[1,2]),([w3,w86],[1,3,2])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w3,w12,w0],[1,2,3,4,6,0]),([w9,w3,w0],[1,5,3]),([w3,w44,w0],[3,4,1]),([w65,w3,w0],[3,4,7,2,0])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w3,w2,w0],[1,2,4,6,8,5,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,5,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D0 : BTree StP := BL []
theorem s7_I0 : LevelNT true s7_T 0 s7_D0 := levelEmpty
noncomputable def s7_G1x0:=[([w3,w72],[1,2]),([w67,w2],[1,2])]
noncomputable def s7_D1:=(BL s7_G1x0)
theorem s7_C1x0 : K true s7_T s7_t 0 s7_D0 s7_G1x0 = true := rfl
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := (LL s7_B s7_W s7_I0 s7_C1x0)
noncomputable def s7_G2x0:=[([w13,w3,w2],[1,2,5,3,0]),([w3,w12,w2],[1,2,4]),([w15,w3,w2],[3,4,2]),([w20,w3,w2],[3,4,1,5,0])]
noncomputable def s7_D2:=(BL s7_G2x0)
set_option maxHeartbeats 0 in theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
noncomputable def s7_G3x0:=[([w3,w2,w0],[1,2,3,4,5,0])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 63 (rfl)
def s8_T : Nat := 0x7aa07aa07aa07aa07aa07aa07aa07aa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s8_B s6_B s6_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w3,w2,w0,w5],[1])]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 5 (rfl)
def s9_T : Nat := 0x2eee2eee2eee2eee2eee2eee2eee2eee
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s9_B s2_B s2_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w3,w2,w0,w5],[1])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 5 (rfl)
def s10_T : Nat := 0x35faaaa035faaaa035faaaa035faaaa
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,17,21),(3,18,26),(4,0,16)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0,3,4]),(0x330033003300330033003300330033,4,[0,4,2]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,4,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4]),(0xf000f000f000f000f000f000f000f00,3,[0,4,1])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=6) s10_B s6_B s6_L rfl,mkSlice (w:=0) s10_B s7_B s7_L rfl,mkSlice (w:=2) s10_B s8_B s8_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,mkSlice (w:=8) s10_B s3_B s3_L rfl,mkSlice (w:=8) s10_B s2_B s2_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (4,[])) (RL (1,[(0,1,2)])))) (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (3,[])) (RL (0,[(3,1,2)])))))
def s10_t : Tabs := (8,21,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RL (24,28)) (RL (20,4))) (RL (5,21))) (RN (RN (RL (24,26)) (RL (9,8))) (RL (24,8)))) (RN (RN (RN (RL (18,26)) (RL (1,8))) (RL (16,0))) (RN (RL (19,27)) (RL (11,26))))) (RN (RN (RN (RN (RL (17,21)) (RL (17,0))) (RL (19,21))) (RN (RL (22,28)) (RL (11,27)))) (RN (RN (RN (RL (20,21)) (RL (15,27))) (RL (25,27))) (RN (RL (1,0)) (RL (18,2)))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D4 : BTree StP := BL []
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := levelEmpty
noncomputable def s10_G5x0:=[([w102,w3,w2,w0,w5,w1],[12,1,3,2,5,9,14,8,4,11,19,18,10,6,22,24]),([w85,w3,w2,w0,w5,w1],[7,12,1,2,3,5,11,4,9,8,15,10,6,16,17,13]),([w21,w3,w2,w0,w5,w1],[5,1,3,11,4,2,8,9,12,7,18,10,6,16,17,13,22,23,25,24]),([w3,w2,w167,w5,w1],[28,21,5,4,3,20,1,23,2,11,7,6,26]),([w83,w3,w2,w0,w1],[29,8,4,12,2,13,7,22,3,1,14,10,26]),([w3,w2,w0,w5,w1,w28],[5,1,3,4,9,14,2,12,7,15,8,10,6,11,22,23,25,24])]
noncomputable def s10_D5:=(BL s10_G5x0)
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
noncomputable def s10_G6x0:=[([w3,w2,w0,w5,w1],[23,22,13,8,3,4,5,1,7,9,2,6,27,0])]
noncomputable def s10_D6:=(BL s10_G6x0)
theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearchT s10_B s10_I6 48 (rfl)
def s11_T : Nat := 0x28282828282828282828282828282828
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,8,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D0 : BTree StP := BL []
theorem s11_I0 : LevelNT true s11_T 0 s11_D0 := levelEmpty
noncomputable def s11_G1x0:=[([w19,w15],[1,4,2]),([w20,w17],[1,3])]
noncomputable def s11_D1:=(BL s11_G1x0)
theorem s11_C1x0 : K true s11_T s11_t 0 s11_D0 s11_G1x0 = true := rfl
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := (LL s11_B s11_W s11_I0 s11_C1x0)
noncomputable def s11_G2x0:=[([w15,w3,w2],[3,4,1,2,0]),([w20,w3,w2],[4,3,2,1,0]),([w19,w3,w0],[3,4,1,2,5,0]),([w17,w3,w0],[3,4,2,1,6,0])]
noncomputable def s11_D2:=(BL s11_G2x0)
set_option maxHeartbeats 0 in theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
noncomputable def s11_G3x0:=[([w3,w2,w0],[1,2,3,7,4,8,0])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 63 (rfl)
def s12_T : Nat := 0x1bb01bb01bb01bb01bb01bb01bb01bb0
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x33333333333333333333333333333333,4,[2,3,0]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s7_B s7_L rfl,mkSlice (w:=2) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(2,1,2),(3,3,0)])))) (RN (RN (RL (0,[])) (RL (0,[(0,1,2)]))) (RN (RL (0,[(2,0,2),(3,3,1)])) (RL (0,[(2,1,2)])))))
def s12_t : Tabs := (8,19,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RL (4,6)) (RL (9,0))) (RL (7,6))) (RN (RL (8,10)) (RL (5,6)))) (RN (RN (RN (RL (12,13)) (RL (7,3))) (RL (9,13))) (RN (RL (4,0)) (RL (5,0))))) (RN (RN (RN (RN (RL (5,13)) (RL (12,10))) (RL (4,1))) (RN (RL (11,10)) (RL (12,0)))) (RN (RN (RL (8,0)) (RL (9,1))) (RN (RL (5,1)) (RL (8,1)))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w3,w156,w2,w0],[4,6,7,1,2,5,10,23]),([w3,w2,w11,w122],[1,3,6,8,10,18,2,19,14]),([w152,w2,w0,w5],[10,3,4,6,2,1,5]),([w150,w3,w2,w5],[7,2,1,4,5,10,3,13,26]),([w3,w2,w0,w177],[3,4,6,2,1,5,20]),([w3,w2,w170,w5],[1,3,8,9,5,10,2,4,20]),([w143,w2,w0,w5],[6,2,3,8,1,5,4,12])]
noncomputable def s12_D3:=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0:=[([w3,w2,w11,w0,w5],[1,3,6,5,4,12,7,11,2,20,21,0]),([w3,w2,w0,w5,w122],[1,3,5,6,9,11,2,7,4,21,20,0]),([w23,w3,w2,w0,w5],[4,1,5,2,6,3,7,8,15,24,0]),([w110,w3,w2,w0,w5],[7,1,11,5,9,3,2,16,4,25,20]),([w53,w3,w2,w0,w5],[7,1,8,4,3,5,9,2,6,17,11,21,20]),([w15,w3,w2,w0,w5],[4,1,2,5,6,3,8,10,7,22,20]),([w20,w3,w2,w0,w5],[4,1,12,7,3,5,6,8,13,15,2,21,20]),([w3,w2,w0,w5,w121],[7,1,5,8,3,2,6,16,9,12,4]),([w142,w3,w2,w0,w5],[7,1,5,9,2,3,4,8,17,12,27,0]),([w7,w3,w2,w0,w5],[3,5,1,9,6,7,2,4,11,14]),([w3,w2,w0,w27,w5],[1,4,2,5,3,13,10,8,6,7]),([w135,w3,w2,w0,w5],[3,1,5,6,9,11,4,7,2,14])]
noncomputable def s12_D4:=(BL s12_G4x0)
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
noncomputable def s12_G5x0:=[([w3,w2,w0,w5],[3,20,7,4,2,11,1,6,9,21,0])]
noncomputable def s12_D5:=(BL s12_G5x0)
theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 5 (rfl)
def s13_T : Nat := 0x1bb0b0001bb0b0001bb0b0001bb0b0
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,16,24),(4,0,16)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D5 : BTree StP := BL []
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := levelEmpty
noncomputable def s13_G6x0:=[([w3,w2,w0,w5,w1],[1])]
noncomputable def s13_D6:=(BL s13_G6x0)
theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LL s13_B s13_W s13_I5 s13_C6x0)
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchT s13_B s13_I6 48 (rfl)
def s14_T : Nat := 0x38f8f00038f8f00038f8f00038f8f00
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,0,8),(4,0,16)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s14_B s12_B s12_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D5 : BTree StP := BL []
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := levelEmpty
noncomputable def s14_G6x0:=[([w3,w2,w0,w5,w1],[1])]
noncomputable def s14_D6:=(BL s14_G6x0)
theorem s14_C6x0 : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LL s14_B s14_W s14_I5 s14_C6x0)
theorem s14_L : LowN true s14_R s14_T 7 := lowSearchT s14_B s14_I6 48 (rfl)
def s15_T : Nat := 0x8800880088008800880088008800880
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s15_B s11_B s11_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D3 : BTree StP := BL []
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := levelEmpty
noncomputable def s15_G4x0:=[([w3,w2,w0,w5],[1])]
noncomputable def s15_D4:=(BL s15_G4x0)
theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchT s15_B s15_I4 5 (rfl)
def s16_T : Nat := 0x6060606060606060606060606060606
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,7,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D0 : BTree StP := BL []
theorem s16_I0 : LevelNT true s16_T 0 s16_D0 := levelEmpty
noncomputable def s16_G1x0:=[([w20,w13],[1,2]),([w27,w6],[1,2])]
noncomputable def s16_D1:=(BL s16_G1x0)
theorem s16_C1x0 : K true s16_T s16_t 0 s16_D0 s16_G1x0 = true := rfl
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := (LL s16_B s16_W s16_I0 s16_C1x0)
noncomputable def s16_G2x0:=[([w20,w2,w0],[4,1,2,5,3,0]),([w2,w0,w27],[4,5,2,1,3,0]),([w3,w0,w6],[1,2,3,6,0]),([w13,w3,w0],[1,2,3,5,0])]
noncomputable def s16_D2:=(BL s16_G2x0)
set_option maxHeartbeats 0 in theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := rfl
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0:=[([w3,w2,w0],[1,4,3,6,2,7,0])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 63 (rfl)
def s17_T : Nat := 0x6e006e006e006e006e006e006e006e
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s17_B s16_B s16_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w3,w2,w0,w5],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0x1afa00001afa00001afa00001afa
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13),(4,1,17)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s17_B s17_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D4 : BTree StP := BL []
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := levelEmpty
noncomputable def s18_G5x0:=[([w3,w2,w0,w5,w1],[1])]
noncomputable def s18_D5:=(BL s18_G5x0)
theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_C5x0)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 48 (rfl)
def s19_T : Nat := 0x2880288028802880288028802880288
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s19_B s6_B s6_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0:=[([w3,w2,w0,w5],[1])]
noncomputable def s19_D4:=(BL s19_G4x0)
theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchT s19_B s19_I4 5 (rfl)
def s20_T : Nat := 0x88080000880800008808000088080
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,19,27),(4,3,19)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s20_B s19_B s19_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w3,w2,w0,w5,w1],[1])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 48 (rfl)
def s21_T : Nat := 0xbb00bb00bb00bb00bb00bb00bb00bb0
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,3,1])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s16_B s16_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0:=[([w3,w2,w0,w5],[1])]
noncomputable def s21_D4:=(BL s21_G4x0)
theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchT s21_B s21_I4 5 (rfl)
def s22_T : Nat := 0x2eee00002eee00002eee00002eee
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s22_B s1_B s1_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w3,w2,w0,w5,w1],[1])]
noncomputable def s22_D4:=(BL s22_G4x0)
theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 48 (rfl)
def s23_T : Nat := 0xbb0b0000bb0b0000bb0b0000bb0b0
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,16,24),(4,0,16)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s23_B s19_B s19_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D4 : BTree StP := BL []
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := levelEmpty
noncomputable def s23_G5x0:=[([w3,w2,w0,w5,w1],[1])]
noncomputable def s23_D5:=(BL s23_G5x0)
theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_C5x0)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 48 (rfl)
def stop_T : Nat := 0x8280c7c00005c7c08280c7c00005c7c
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,5,13),(4,2,18),(5,12,44)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[1,0,5,4,2]),(0x33333333333333333333333333333333,6,[2,0,5,4,3]),(0xffff0000ffff0000ffff0000ffff,7,[1,5,0,3,2]),(0xffffffff00000000ffffffff00000000,7,[0,4,1,3,2]),(0xff00ff0000000000ff00ff00000000,6,[0,4,1,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[5,0,4,1,2]),(0xff000000ff000000ff000000ff0000,5,[0,5,1,2]),(0xffffffff00000000ffffffff,6,[1,3,2,0,4]),(0xffff000000000000ffff000000000000,5,[0,1,3,2]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[5,1,3,2]),(0xaaaa000000000000aaaa,4,[1,3,2]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,5,1,3,2]),(0xaaaa000000000000aaaa00000000,4,[1,3,2]),(0xff00000000000000ff,4,[1,2,0]),(0xaaaa000000000000aaaa000000000000,4,[1,3,2]),(0xff00000000000000ff00,3,[1,2,0]),(0xaa00aa0000000000aa00aa,4,[1,2,4]),(0xaa000000aa000000aa000000aa0000,4,[5,1,2]),(0x5555000000000000555500000000,3,[1,2,3]),(0x5500000055000000550000005500,3,[1,2,5]),(0x5555000055550000555500005555,4,[1,2,3,5]),(0x55555555000000005555555500000000,4,[1,2,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[5,4,1,2]),(0x55005500550055005500550055005500,4,[1,2,5,4]),(0xff00ff0000000000ff00ff00,4,[1,2,0,4]),(0xff00ff0000000000ff00ff,5,[1,2,0,4]),(0x55555555555555555555555555555555,5,[1,2,3,5,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[5,4,1,3,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=0) stop_B s10_B s10_L rfl,mkSlice (w:=32) stop_B s13_B s13_L rfl,mkSlice (w:=32) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s14_B s14_L rfl,mkSlice (w:=16) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=48) stop_B s19_B s19_L rfl,mkSlice (w:=17) stop_B s19_B s19_L rfl,mkSlice (w:=1) stop_B s6_B s6_L rfl,mkSlice (w:=16) stop_B s20_B s20_L rfl,mkSlice (w:=33) stop_B s6_B s6_L rfl,mkSlice (w:=0) stop_B s7_B s7_L rfl,mkSlice (w:=49) stop_B s6_B s6_L rfl,mkSlice (w:=8) stop_B s2_B s2_L rfl,mkSlice (w:=1) stop_B s16_B s16_L rfl,mkSlice (w:=17) stop_B s11_B s11_L rfl,mkSlice (w:=32) stop_B s2_B s2_L rfl,mkSlice (w:=8) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=32) stop_B s1_B s1_L rfl,mkSlice (w:=1) stop_B s21_B s21_L rfl,mkSlice (w:=8) stop_B s1_B s1_L rfl,mkSlice (w:=8) stop_B s1_B s1_L rfl,mkSlice (w:=0) stop_B s17_B s17_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=1) stop_B s23_B s23_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (23,[])) (RL (2,[(0,0,4)]))) (RN (RL (3,[(1,2,4)])) (RL (0,[(1,0,1)])))) (RN (RN (RL (3,[])) (RL (1,[(0,0,2)]))) (RN (RL (0,[(0,0,4)])) (RL (3,[(2,0,2)]))))) (RN (RN (RN (RL (4,[])) (RL (4,[(1,2,3),(2,4,0)]))) (RN (RL (18,[])) (RL (0,[(3,0,1)])))) (RN (RN (RL (1,[(0,0,4)])) (RL (8,[(3,2,3)]))) (RN (RL (15,[])) (RL (2,[(0,2,4),(3,3,4)])))))) (RN (RN (RN (RN (RL (22,[])) (RL (2,[(0,2,4)]))) (RN (RL (5,[(3,3,4)])) (RL (3,[(1,2,4),(0,5,0)])))) (RN (RN (RL (13,[])) (RL (0,[(3,3,4)]))) (RN (RL (5,[(2,3,4)])) (RL (2,[(1,0,4),(0,5,3)]))))) (RN (RN (RN (RL (27,[])) (RL (2,[(2,0,4)]))) (RN (RL (2,[(3,0,4)])) (RL (0,[(2,0,3)])))) (RN (RN (RL (0,[(1,0,4)])) (RL (0,[(1,0,4),(2,5,3),(0,2,5)]))) (RL (4,[(1,2,3),(0,4,0)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (4,[(1,2,3),(2,4,1)]))) (RN (RL (2,[(1,0,4)])) (RL (4,[(0,0,3)])))) (RN (RN (RL (2,[])) (RL (1,[(2,0,4),(2,0,2)]))) (RN (RL (1,[(2,0,3),(2,0,4)])) (RL (0,[(3,0,1),(3,5,4)]))))) (RN (RN (RN (RL (25,[])) (RL (0,[(3,1,4)]))) (RN (RL (1,[(2,0,1),(2,0,4)])) (RL (7,[(0,1,2)])))) (RN (RN (RL (16,[])) (RL (0,[(1,0,4),(0,5,1),(3,3,5)]))) (RN (RL (4,[(1,2,3)])) (RL (2,[(2,2,4),(1,5,3)])))))) (RN (RN (RN (RN (RL (6,[])) (RL (3,[(1,2,4),(2,5,3)]))) (RN (RL (0,[(2,0,4)])) (RL (3,[(3,3,4)])))) (RN (RN (RL (7,[])) (RL (0,[(1,3,4),(2,5,1)]))) (RN (RL (10,[(3,1,2)])) (RL (0,[(3,0,1),(1,5,4)]))))) (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,1),(2,0,3)]))) (RN (RL (2,[(0,3,4)])) (RL (11,[(2,0,2)])))) (RN (RN (RL (0,[(1,0,4),(0,5,1)])) (RL (0,[(1,0,4),(0,2,5)]))) (RL (0,[(3,1,4),(1,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (4,[(1,2,3),(0,4,1)]))) (RN (RL (5,[(1,3,4)])) (RL (8,[(2,0,1)])))) (RN (RN (RL (11,[])) (RL (1,[(2,0,3),(0,0,2)]))) (RN (RL (5,[(0,3,4)])) (RL (2,[(3,0,2)]))))) (RN (RN (RN (RL (8,[])) (RL (6,[(2,0,3)]))) (RN (RL (2,[(3,3,4)])) (RL (1,[(0,0,3)])))) (RN (RN (RL (5,[(1,3,4),(0,5,1)])) (RL (0,[(1,1,3)]))) (RN (RL (0,[(1,1,4)])) (RL (5,[(0,3,4),(1,3,4)])))))) (RN (RN (RN (RN (RL (12,[])) (RL (7,[(2,2,3)]))) (RN (RL (9,[(3,2,3)])) (RL (7,[(3,1,2)])))) (RN (RN (RL (20,[])) (RL (0,[(1,3,4)]))) (RN (RL (3,[(2,2,4)])) (RL (0,[(2,0,1)]))))) (RN (RN (RN (RL (26,[])) (RL (7,[(0,2,3)]))) (RN (RL (0,[(1,0,4),(3,1,5)])) (RL (5,[(2,1,3)])))) (RN (RN (RL (1,[(0,0,1)])) (RL (8,[(0,0,1)]))) (RL (1,[(2,0,3)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (3,[(2,2,4),(3,3,4)]))) (RN (RL (0,[(3,0,4)])) (RL (6,[(0,0,3)])))) (RN (RN (RL (5,[])) (RL (0,[(1,0,3)]))) (RN (RL (3,[(0,2,4)])) (RL (9,[(0,2,3)]))))) (RN (RN (RN (RL (21,[])) (RL (14,[]))) (RN (RL (0,[(1,0,4),(3,3,5)])) (RL (1,[(2,0,2)])))) (RN (RN (RL (17,[])) (RL (0,[(1,0,4),(0,3,5)]))) (RN (RL (6,[(2,0,2)])) (RL (2,[(2,2,4),(3,5,3)])))))) (RN (RN (RN (RN (RL (24,[])) (RL (10,[(0,1,2)]))) (RN (RL (3,[(3,2,4)])) (RL (3,[(0,3,4)])))) (RN (RN (RL (1,[(2,0,4)])) (RL (4,[(2,2,3)]))) (RN (RL (12,[(3,1,2)])) (RL (2,[(0,2,4),(0,3,4)]))))) (RN (RN (RN (RL (19,[])) (RL (4,[(0,2,3),(1,2,3)]))) (RN (RL (6,[(0,0,2)])) (RL (6,[(0,0,2),(0,0,3)])))) (RN (RN (RL (1,[(2,0,1)])) (RL (0,[(1,0,4),(3,2,5)]))) (RL (3,[(0,2,4),(3,3,4)]))))))))
def stop_t : Tabs := (124,84,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (51,19)) (RL (38,32))) (RL (53,61))) (RN (RN (RL (3,18)) (RL (53,33))) (RL (36,33)))) (RN (RN (RN (RL (3,7)) (RL (36,0))) (RL (3,19))) (RN (RL (2,1)) (RL (59,61))))) (RN (RN (RN (RN (RL (5,7)) (RL (6,39))) (RL (53,49))) (RN (RL (43,46)) (RL (36,44)))) (RN (RN (RN (RL (10,18)) (RL (2,22))) (RL (14,46))) (RN (RL (34,32)) (RL (38,39)))))) (RN (RN (RN (RN (RN (RL (5,13)) (RL (2,16))) (RL (6,0))) (RN (RN (RL (5,21)) (RL (4,22))) (RL (36,52)))) (RN (RN (RN (RL (2,0)) (RL (3,39))) (RL (42,44))) (RN (RL (34,50)) (RL (6,22))))) (RN (RN (RN (RN (RL (6,7)) (RL (10,15))) (RL (43,44))) (RN (RL (5,1)) (RL (36,32)))) (RN (RN (RN (RL (38,46)) (RL (12,28))) (RL (14,8))) (RN (RL (51,55)) (RL (2,32))))))) (RN (RN (RN (RN (RN (RN (RL (12,44)) (RL (2,19))) (RL (12,20))) (RN (RN (RL (11,13)) (RL (4,16))) (RL (38,7)))) (RN (RN (RN (RL (11,15)) (RL (37,39))) (RL (37,33))) (RN (RL (53,21)) (RL (14,13))))) (RN (RN (RN (RN (RL (4,20)) (RL (2,50))) (RL (53,52))) (RN (RL (53,55)) (RL (42,40)))) (RN (RN (RN (RL (38,44)) (RL (6,18))) (RL (59,63))) (RN (RL (51,49)) (RL (59,57)))))) (RN (RN (RN (RN (RN (RL (12,13)) (RL (2,7))) (RL (2,8))) (RN (RN (RL (3,1)) (RL (59,27))) (RL (10,26)))) (RN (RN (RN (RL (4,0)) (RL (35,7))) (RL (51,54))) (RN (RL (42,46)) (RL (3,0))))) (RN (RN (RN (RN (RL (2,18)) (RL (11,8))) (RL (59,58))) (RN (RL (12,8)) (RL (5,33)))) (RN (RN (RN (RL (51,50)) (RL (10,13))) (RL (5,0))) (RN (RL (10,8)) (RL (11,9)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w34,w3,w30,w1,w4],[20,5,7,6,2,1,25,12,34,4,17,8]),([w29,w18,w11,w1,w4],[4,3,20,6,2,1,22,7,14,17,34]),([w10,w8,w12,w11,w4],[25,4,5,3,2,1,22,7,20,34,14]),([w10,w3,w12,w11,w14],[20,4,5,3,2,1,22,7,25,34,14]),([w10,w29,w3,w11,w4],[5,6,4,3,2,1,7,22,17,34,14])]
noncomputable def stop_D4:=(BL stop_G4x0)
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w8,w2,w0,w36,w5,w1],[7,25,1,2,6,12,3,10,8,5,36,13,92,88]),([w10,w37,w8,w0,w5,w4],[19,3,26,2,9,14,7,106,18,1,39,10,85,88]),([w10,w9,w8,w0,w5,w4],[25,4,3,2,1,6,7,9,5,20,32,18,14,21,10]),([w93,w95,w3,w2,w0,w1],[1,2,4,11,3,6,5,8,9,7,21,19,93]),([w3,w0,w90,w6,w1,w4],[4,19,1,18,14,2,11,8,22,39,12,20,5,29,89,115,132]),([w29,w3,w0,w22,w5,w4],[11,4,18,6,2,1,35,7,3,17,8,13,102,100,90]),([w15,w2,w0,w90,w1,w4],[25,19,26,1,3,8,4,12,21,58,23,14,2,98,88])]
noncomputable def stop_G5x1:=[([w7,w19,w26,w0,w1,w4],[19,1,3,7,16,4,8,29,2,14,89]),([w10,w3,w2,w0,w41,w4],[6,4,5,2,10,3,1,8,7,17,21,18,91,94]),([w23,w105,w2,w0,w1,w4],[25,6,2,1,8,5,7,4,85,98,89]),([w8,w26,w0,w5,w1,w4],[7,3,5,19,9,2,1,29,8,14,10,13,97]),([w39,w26,w0,w5,w1,w4],[9,40,4,19,3,2,1,11,8,89,10,13,86,96]),([w144,w2,w0,w5,w1,w4],[25,4,3,8,1,2,9,5,6,14,10,13,97,104,102]),([w10,w16,w3,w2,w0,w14],[6,4,5,2,1,3,10,7,17,32,14,9,21,18,141]),([w148,w2,w0,w5,w1,w4],[11,9,6,3,2,8,1,58,25,23,12,10,13,87,104,99,107,101])]
noncomputable def stop_G5x2:=[([w10,w3,w12,w11,w6,w4],[4,2,6,5,3,1,22,7,30,17,34,11,14,135,0]),([w8,w2,w0,w25,w22,w4],[25,7,12,2,1,8,3,4,6,23,17,5,14,13,100]),([w3,w12,w11,w14,w6,w1],[4,6,2,5,3,1,7,20,22,25,17,14,35,24,34,29,0]),([w16,w8,w2,w0,w14,w1],[7,32,10,3,1,2,6,5,8,12,13,21,17,92]),([w82,w8,w2,w0,w5,w4],[25,6,7,3,1,2,9,4,11,5,14,10,102,86,106,85]),([w29,w3,w11,w0,w1,w4],[11,7,6,2,1,16,3,5,8,14,4,18,34,91,93]),([w10,w7,w8,w2,w0,w4],[6,4,5,2,1,3,10,7,25,14,9,26,21,18,100,91])]
noncomputable def stop_G5x3:=[([w136,w3,w0,w5,w1,w4],[12,7,3,6,2,1,18,14,8,17,13,98,87]),([w7,w8,w2,w0,w14,w1],[7,25,26,8,5,6,1,12,21,10,17,92,100]),([w10,w16,w8,w2,w0,w4],[6,4,5,2,1,3,10,7,17,32,14,9,21,18,100]),([w29,w18,w0,w5,w1,w4],[20,3,18,4,6,2,1,7,5,14,39,17,8,13,88,90,0]),([w8,w2,w0,w120,w5,w1],[7,25,1,2,6,12,3,10,8,5,36,13,92,88]),([w3,w2,w0,w41,w14,w1],[4,12,2,6,5,10,1,8,7,17,95,92,101]),([w29,w3,w0,w25,w1,w4],[4,11,18,6,2,1,35,7,3,17,8,13,99,91,93]),([w24,w29,w3,w0,w5,w1],[2,4,29,1,3,18,6,5,65,14,7,17,8,13,94])]
noncomputable def stop_G5x4:=[([w19,w15,w11,w6,w1,w4],[6,1,4,5,3,2,9,25,39,20,17,23,19,26,24,34,29,196]),([w8,w12,w11,w6,w1,w4],[6,2,4,5,3,1,7,22,25,20,17,14,35,24,34,29,0]),([w82,w16,w3,w2,w0,w4],[4,5,6,2,1,3,9,7,17,32,20,21,18,100,91]),([w34,w18,w2,w0,w1,w4],[7,5,3,9,6,2,1,4,8,20,44,17,127,88]),([w10,w7,w3,w2,w0,w14],[6,5,2,4,8,1,7,3,10,14,9,26,21,18,111]),([w24,w16,w3,w2,w0,w22],[1,2,3,5,10,6,4,7,8,29,42,21,17,18,94]),([w16,w18,w19,w0,w1,w4],[14,2,1,6,9,5,4,20,7,19,18,22,8,89,88,85]),([w10,w8,w2,w0,w14,w5],[6,4,5,2,1,3,9,8,7,13,21,18,14,10,86]),([w24,w16,w18,w2,w0,w1],[1,2,4,3,5,10,6,7,8,14,42,13,21,17,18]),([w34,w3,w2,w0,w22,w4],[3,6,4,9,2,1,24,7,8,17,100,102]),([w8,w2,w0,w41,w1,w4],[4,12,6,2,5,3,1,10,8,7,17,14,96])]
noncomputable def stop_G5x5:=[([w3,w2,w0,w116,w1,w4],[7,9,11,6,2,1,4,12,8,17,20,85,104,102,103]),([w8,w2,w11,w0,w22,w4],[7,25,8,2,1,4,6,3,5,23,17,14,34,12,100]),([w29,w3,w11,w6,w1,w4],[7,6,2,5,3,35,1,4,22,14,11,17,47,34,65,0]),([w9,w3,w0,w41,w1,w4],[7,6,2,11,1,8,4,10,12,87,21,17,29]),([w16,w103,w2,w0,w1,w4],[7,5,3,6,2,1,9,8,20,85,17,18,91]),([w3,w2,w0,w173,w1,w4],[4,12,6,2,1,11,7,9,8,17,20,23,99,102,103]),([w10,w9,w3,w0,w14,w5],[11,2,1,7,3,6,4,9,5,20,32,18,14,21,10]),([w34,w17,w3,w0,w1,w4],[9,19,26,2,8,5,7,89,4,1,44,98,87,86,88,0]),([w16,w18,w26,w0,w1,w4],[14,9,6,2,26,19,7,5,89,39,18,8,1,88,85]),([w16,w18,w2,w0,w22,w4],[7,3,5,10,6,2,1,8,20,23,100,17,18,88])]
noncomputable def stop_G5x6:=[([w3,w30,w11,w6,w1,w4],[7,6,2,1,5,3,20,14,30,4,17,12,8,34,85,0]),([w34,w3,w2,w0,w14,w1],[4,3,1,2,6,9,24,7,8,34,17,92]),([w8,w2,w0,w118,w5,w1],[25,7,12,6,1,2,3,10,4,8,17,36,13]),([w10,w3,w12,w0,w14,w5],[20,4,2,3,1,5,6,22,7,18,32,39,9,14,0]),([w8,w2,w11,w0,w14,w1],[25,7,6,1,2,4,12,3,8,23,17,14,5,10,34]),([w24,w16,w8,w2,w0,w1],[1,2,7,3,5,10,6,4,8,29,9,13,21,17,18]),([w29,w3,w0,w14,w5,w1],[4,11,18,2,6,1,22,3,35,7,17,8,13,92]),([w3,w12,w11,w22,w6,w4],[4,2,6,5,3,1,7,20,22,29,17,14,35,34,24,30]),([w16,w18,w2,w0,w14,w1],[7,5,3,1,2,6,9,4,8,20,13,21,17,18,111]),([w18,w12,w11,w6,w1,w4],[6,2,4,5,3,1,7,22,20,30,25,17,14,34,127,0])]
noncomputable def stop_G5x7:=[([w104,w8,w0,w5,w1,w4],[5,20,19,1,2,4,9,3,8,22,10,13,85]),([w10,w19,w8,w0,w5,w4],[25,9,14,1,2,5,4,22,6,7,18,3,10,88,85,175]),([w10,w17,w8,w0,w5,w4],[19,7,9,5,3,29,14,26,1,18,2,10,88,85]),([w8,w2,w0,w5,w1,w125],[7,25,6,1,2,12,3,10,8,5,36,13,88,92]),([w7,w13,w3,w26,w1,w4],[7,6,2,26,14,23,8,19,1,9,39,4,5,89,85]),([w10,w29,w3,w0,w5,w4],[6,4,3,2,5,1,18,7,17,8,13,9,14,39,94,0]),([w24,w10,w8,w2,w0,w5],[6,4,2,1,5,3,9,7,29,13,21,18,14,10,94,125]),([w10,w34,w3,w2,w0,w4],[6,4,5,2,1,3,9,8,7,17,14,44,91,135]),([w16,w29,w3,w0,w1,w4],[4,18,3,6,1,32,22,2,7,35,13,39,17,8]),([w10,w16,w19,w3,w0,w4],[6,2,1,3,10,43,5,4,32,22,19,30,14,9,7]),([w17,w3,w0,w41,w1,w4],[12,19,26,2,8,23,20,7,4,5,1,89,98,87]),([w10,w16,w17,w3,w0,w4],[6,2,14,10,26,19,3,32,5,1,9,4,18,39,7])]
noncomputable def stop_G5x8:=[([w10,w8,w12,w0,w5,w4],[25,4,2,3,1,5,18,22,7,20,6,32,39,9,14,0]),([w7,w3,w30,w26,w1,w4],[14,7,6,23,2,19,1,20,29,8,39,5,89]),([w10,w8,w2,w11,w0,w4],[4,6,5,2,1,3,8,7,9,34,44,14,10,91,0]),([w18,w2,w0,w41,w1,w4],[4,23,6,2,5,8,1,7,10,12,17,20,89,86,90]),([w10,w16,w18,w2,w0,w4],[6,5,2,1,7,3,9,8,4,17,14,21,18,112]),([w10,w3,w2,w11,w0,w14],[6,5,2,1,4,3,8,7,9,34,44,14,10,111,0]),([w3,w2,w0,w41,w22,w4],[4,12,6,2,5,10,8,1,7,17,14,100,86,90]),([w15,w2,w0,w91,w1,w4],[19,11,2,7,12,4,8,1,20,89,50,5,86,88,90]),([w3,w2,w0,w14,w5,w123],[4,12,6,1,2,11,3,10,7,36,20,86,92])]
noncomputable def stop_G5x9:=[([w10,w8,w2,w0,w25,w4],[4,6,5,3,2,1,9,8,7,21,18,14,10,91,85]),([w10,w3,w2,w0,w25,w14],[6,5,3,2,1,4,9,7,11,21,18,14,10,111,105,92]),([w7,w13,w38,w2,w1,w4],[4,6,1,2,23,7,5,9,14,34,56,21,25,17,22,100,91]),([w29,w8,w0,w5,w1,w4],[25,18,7,6,2,1,22,3,35,4,17,8,13,85]),([w8,w2,w0,w5,w1,w51],[7,25,6,1,2,12,3,10,8,5,36,13,88,92]),([w10,w18,w2,w0,w14,w5],[4,6,5,2,1,3,9,7,20,13,21,18,14,10,86])]
noncomputable def stop_G5x10:=[([w67,w2,w0,w36,w5,w1],[4,11,1,17,12,2,3,5,6,36,21,13,90,96,88]),([w10,w109,w2,w0,w5,w4],[5,6,7,9,3,1,2,4,11,18,14,10,86,92,88]),([w10,w19,w3,w0,w14,w5],[6,2,1,9,43,14,5,4,32,20,7,3,86,177]),([w10,w17,w3,w0,w14,w5],[11,2,9,26,3,14,5,7,6,32,4,18,39,1,10,86]),([w7,w38,w12,w2,w1,w4],[4,15,6,23,2,7,45,1,25,34,17,5,30,100,91]),([w10,w8,w2,w0,w5,w4],[4,5,6,9,3,1,2,7,25,18,14,10,88,106,85]),([w10,w3,w2,w0,w119,w5],[5,6,4,9,2,1,3,7,11,21,18,14,10,86,92]),([w10,w3,w2,w0,w14,w5],[6,5,2,1,4,9,3,7,11,21,18,14,10,86,92]),([w8,w2,w0,w14,w5,w1],[7,6,25,1,2,12,3,10,8,17,5,36,13,92]),([w8,w2,w0,w22,w14,w5],[7,6,25,1,2,12,3,10,4,8,17,36,13]),([w111,w2,w0,w14,w5,w1],[7,6,25,1,2,12,3,10,8,17,5,36,13,92]),([w13,w9,w38,w5,w1,w4],[7,6,2,1,3,25,4,23,18,21,36,31,14,22,17,34])]
noncomputable def stop_G5x11:=[([w3,w2,w116,w31,w1,w4],[7,11,6,2,1,4,9,23,12,8,17,14,34,85]),([w7,w13,w3,w30,w1,w4],[7,6,2,8,1,14,23,25,11,4,5,17,89,0]),([w18,w2,w0,w25,w22,w4],[4,23,6,2,1,5,3,7,8,10,12,14,13,91]),([w34,w9,w3,w0,w1,w4],[4,11,6,2,1,8,7,9,87,34,24,44,17]),([w7,w66,w2,w0,w1,w4],[5,4,6,1,8,29,2,89,25,86,90,93]),([w7,w15,w2,w0,w36,w1],[25,19,1,17,5,2,4,89,50,90,86]),([w7,w29,w3,w0,w1,w4],[5,4,8,1,11,6,26,7,2,35,39,18,17,91,93]),([w24,w7,w8,w2,w0,w1],[4,29,1,6,5,8,2,3,9,21,10,17,96]),([w8,w2,w0,w5,w124,w4],[7,25,1,2,12,3,6,10,5,36,67,88,92,106,85]),([w8,w2,w0,w25,w14,w1],[25,7,12,6,1,2,3,10,4,8,17,14,13]),([w24,w10,w16,w3,w2,w0],[1,2,6,4,5,3,10,8,7,17,14,9,21,18,94])]
noncomputable def stop_G5x12:=[([w66,w2,w0,w69,w1,w4],[4,6,11,1,8,2,7,85,5,96,89,86]),([w63,w3,w11,w6,w1,w4],[19,1,2,20,3,14,6,30,85,4,24,34]),([w34,w8,w2,w0,w1,w4],[7,3,6,9,2,1,24,4,8,34,17,85])]
noncomputable def stop_D5:=(BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BL stop_G5x3) (BN (BL stop_G5x4) (BL stop_G5x5)))) (BN (BN (BL stop_G5x6) (BN (BL stop_G5x7) (BL stop_G5x8))) (BN (BN (BL stop_G5x9) (BL stop_G5x10)) (BN (BL stop_G5x11) (BL stop_G5x12)))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x11 : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x12 : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LL stop_B stop_W stop_I4 stop_C5x2))) (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LN (LL stop_B stop_W stop_I4 stop_C5x4) (LL stop_B stop_W stop_I4 stop_C5x5)))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x6) (LN (LL stop_B stop_W stop_I4 stop_C5x7) (LL stop_B stop_W stop_I4 stop_C5x8))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x9) (LL stop_B stop_W stop_I4 stop_C5x10)) (LN (LL stop_B stop_W stop_I4 stop_C5x11) (LL stop_B stop_W stop_I4 stop_C5x12)))))
noncomputable def stop_G6x0:=[([w19,w3,w0,w25,w6,w1,w4],[19,1,2,9,43,14,4,11,5,8,7,20,22,3,12,13,29,113,89,85,132]),([w17,w3,w0,w25,w6,w1,w4],[19,26,9,5,7,3,11,2,8,14,4,18,1,39,10,12,13,29,89,85,144]),([w37,w8,w0,w6,w5,w1,w4],[3,19,26,2,8,14,9,25,18,1,39,7,20,12,10,13,87,85,96,0]),([w16,w18,w3,w2,w0,w1,w4],[15,5,28,6,2,1,9,19,8,89,4,72,18,88,85,147,0]),([w9,w3,w68,w2,w5,w1,w4],[7,6,9,3,1,15,27,4,16,42,11,5,10,2,29,13,86,87]),([w7,w3,w12,w2,w1,w32,w4],[4,2,11,15,6,3,30,7,24,45,1,34,12,19,5,10,8,100,91,148,0]),([w16,w9,w3,w0,w6,w1,w4],[4,6,1,2,3,8,7,32,62,10,14,5,9,11,13,18,21,17,47,99]),([w10,w16,w3,w2,w0,w1,w4],[3,4,16,5,9,2,1,31,22,91,6,14,18]),([w7,w13,w3,w2,w1,w32,w4],[4,26,5,6,1,24,7,3,2,31,14,34,12,112,100,11,19,22,47,8,152,0]),([w7,w46,w3,w2,w0,w1,w4],[4,5,30,16,2,1,3,91,24,7,105,94])]
noncomputable def stop_G6x1:=[([w37,w3,w2,w11,w0,w1,w4],[19,2,1,8,3,20,7,85,9,4,5,23,14,12,34,93,95]),([w45,w3,w2,w11,w0,w1,w4],[6,2,1,7,11,4,9,3,12,8,20,23,17,14,34,110,85,91,131,93,95,0]),([w7,w3,w2,w30,w0,w1,w4],[7,6,20,16,1,8,2,3,15,23,5,18,29,85,89,0]),([w8,w3,w2,w11,w0,w1,w4],[5,19,1,2,8,3,11,9,85,4,14,34]),([w18,w2,w0,w22,w6,w5,w4],[2,3,1,4,6,9,5,7,8,21,17,18,20,14,23,10,13,106,88,86,90,0]),([w39,w3,w2,w11,w0,w1,w4],[20,19,1,2,9,3,12,29,8,7,85,14,34,91,142,105]),([w24,w19,w3,w0,w6,w5,w1],[14,19,1,2,9,43,29,4,5,8,7,30,22,3,42,54,13,86,180,90,178]),([w24,w17,w3,w0,w6,w5,w1],[3,19,1,5,7,2,9,29,8,14,26,4,18,39,42,10,54,13,90,86,182]),([w9,w3,w0,w79,w5,w1,w4],[7,6,11,3,1,27,15,9,4,16,22,12,87,10,31,13,86])]
noncomputable def stop_G6x2:=[([w19,w3,w0,w22,w6,w5,w4],[14,1,2,9,4,19,43,11,5,8,7,22,20,3,12,13,32,90,176,88]),([w17,w3,w0,w22,w6,w5,w4],[3,26,9,5,7,19,11,2,8,14,4,18,1,39,12,10,13,32,90,88]),([w8,w2,w0,w92,w5,w1,w4],[3,8,1,2,7,25,9,4,6,5,11,14,12,10,13,88,110,85,106,96,0]),([w82,w3,w2,w0,w6,w5,w4],[6,4,3,2,1,5,9,8,7,17,13,21,18,20,14,23,10,86,91,94,0]),([w18,w2,w0,w25,w6,w1,w4],[6,2,1,4,3,9,5,7,8,21,17,18,14,20,10,23,13,110,130,112,111,157,0]),([w24,w18,w2,w0,w6,w5,w1],[6,3,2,1,4,5,9,7,8,21,17,18,30,14,42,10,13,86,96,157,90,160,0]),([w13,w3,w74,w0,w5,w1,w4],[4,8,2,1,3,6,12,7,29,5,11,9,23,17,14,24,13,86,92,87]),([w7,w3,w2,w0,w79,w1,w4],[7,6,1,27,15,3,24,10,4,16,95,22,28,93]),([w13,w9,w3,w11,w0,w1,w4],[4,16,6,2,1,8,3,9,5,14,12,47,34,0])]
noncomputable def stop_G6x3:=[([w7,w13,w17,w3,w0,w1,w4],[6,26,1,7,16,8,5,14,3,12,20,10,4,24,19,2,0]),([w3,w2,w43,w11,w0,w1,w4],[7,6,2,1,5,3,12,9,8,53,58,17,15,34,85,110,89]),([w3,w2,w40,w11,w0,w1,w4],[7,6,2,1,4,12,9,15,8,3,17,34,85]),([w3,w12,w2,w0,w5,w1,w59],[4,6,2,3,1,7,12,11,8,23,17,5,9,18,36,24,13,95,94,92,106]),([w9,w8,w0,w6,w5,w1,w4],[3,6,2,1,7,8,4,25,9,18,5,14,21,20,17,35,10,32,29,13,98,0]),([w3,w2,w11,w0,w35,w1,w4],[11,4,19,2,1,8,5,3,7,44,9,16,14,10,34,12,110,108,191,188]),([w146,w56,w3,w2,w0,w1,w4],[4,16,11,6,2,1,8,3,14,34,5,109,9,108]),([w105,w3,w2,w0,w1,w4],[85,9,19,5,1,2,27,7,22,31,4,11,38,24,87,99,104,102,103,101,107,0]),([w13,w3,w40,w0,w5,w1,w4],[4,16,8,3,1,2,6,12,5,11,9,20,14,24,13,85,87]),([w16,w8,w2,w0,w6,w1,w4],[6,1,2,4,3,5,10,7,8,14,9,13,21,17,18,32,24,110,130,100,0]),([w13,w9,w3,w5,w1,w32,w4],[4,3,2,1,11,31,5,6,35,7,57,36,14,22,12,19,34,47,8,65,0])]
noncomputable def stop_G6x4:=[([w18,w8,w2,w0,w5,w1,w4],[28,3,6,1,2,5,15,9,19,8,25,20,18,13,87,97,0]),([w98,w39,w2,w0,w5,w1,w4],[3,6,2,1,11,9,40,8,58,12,38,4,89,10,13,86,0]),([w9,w38,w2,w0,w5,w1,w4],[4,3,6,2,1,15,7,9,25,5,23,21,17,30,10,31,34,91,86,0]),([w7,w23,w19,w2,w0,w1,w4],[6,2,41,1,15,3,10,25,16,7,4,85,89,127,0]),([w15,w2,w0,w36,w5,w1],[90,25,3,17,4,12,7,21,15,2,5,88,86,89,0]),([w57,w12,w2,w0,w5,w1,w4],[7,19,2,3,1,4,17,12,25,23,5,21,39,36,24,13,91,86,85,94]),([w8,w2,w0,w25,w1,w4],[25,7,12,3,6,2,1,22,31,15,27,4,19,33,110,89,91,93,85]),([w24,w8,w2,w0,w5,w1],[125,5,9,3,8,4,54,1,2,6,10,7,49,15,13,145,90,94,0]),([w7,w3,w2,w0,w14,w6,w1],[4,6,26,5,1,8,7,10,2,3,14,9,21,17,18,11,24,139,93,0]),([w3,w2,w0,w25,w22,w6,w4],[4,2,1,6,3,9,5,7,8,21,17,18,14,11,10,12,13,100,91,105,150,0])]
noncomputable def stop_G6x5:=[([w20,w9,w3,w2,w11,w1,w4],[6,2,1,11,7,4,15,8,3,20,23,44,10,31,9,5,19,34]),([w7,w3,w26,w0,w1,w4],[16,5,8,1,7,19,26,14,10,3,2,46,89,85,27,88,91,93,0]),([w33,w8,w2,w0,w5,w1,w4],[4,25,33,1,2,5,3,31,100,22,102,6,106]),([w3,w12,w11,w0,w6,w1,w4],[4,6,2,16,5,1,20,22,3,8,30,7,25,14,9,18,34,12,108,0]),([w7,w18,w2,w0,w1,w4],[7,20,8,1,22,2,3,10,15,6,89,46,26,27,85,88,127,91,93]),([w38,w2,w0,w6,w5,w1,w4],[7,6,2,3,1,9,5,4,21,17,18,25,14,22,23,10,31,86,34,91,114,171,94])]
noncomputable def stop_G6x6:=[([w23,w19,w0,w6,w5,w1,w4],[3,6,2,1,8,5,40,25,14,7,43,9,20,23,10,29,13,114,85,88]),([w3,w12,w43,w0,w5,w1,w4],[7,3,6,2,40,11,1,5,12,18,22,8,9,32,13,87,85,0]),([w13,w3,w2,w0,w5,w1,w59],[4,6,2,1,3,8,7,12,5,11,9,23,17,35,14,24,13,98,88,95,92]),([w18,w12,w0,w6,w5,w1,w4],[6,2,3,7,1,5,18,20,4,22,30,39,25,17,9,14,23,8,64,13,0]),([w8,w2,w0,w5,w1,w4],[7,25,12,3,6,2,1,22,31,15,27,115,98,97,102,110,101]),([w108,w2,w0,w5,w1,w4],[111,106,31,5,17,85,25,6,96,7,12,87,99,102,101,86]),([w10,w7,w3,w2,w0,w6,w4],[4,2,8,6,1,7,3,5,10,17,14,9,26,21,18,30,100,112,135,173,0]),([w3,w30,w0,w6,w5,w1,w4],[16,3,6,2,1,7,20,8,14,30,9,23,18,13,85,0]),([w9,w15,w3,w2,w11,w1,w4],[6,2,3,15,1,9,12,11,19,8,20,89,5,4,26,34,109]),([w3,w2,w0,w6,w120,w5,w1],[4,2,6,3,1,9,5,7,8,21,17,18,11,14,12,10,86,13,101,95,92,88,0]),([w3,w68,w2,w6,w5,w1,w4],[4,6,3,1,16,9,5,37,43,27,49,12,10,2,11,15,13,86,92])]
noncomputable def stop_G6x7:=[([w7,w8,w2,w0,w6,w1,w4],[6,26,4,5,8,1,7,10,2,3,14,9,21,17,18,25,24,89,100,0]),([w10,w8,w2,w0,w6,w5,w4],[3,2,1,6,4,5,9,8,7,17,13,21,18,14,10,106,88,163,0]),([w7,w3,w2,w0,w31,w1,w4],[7,5,6,26,16,11,8,1,23,2,85,0]),([w66,w2,w0,w5,w1,w4],[86,15,11,6,49,3,2,21,7,20,88,89,5,90,87,0]),([w63,w3,w0,w6,w5,w1,w4],[3,19,1,2,20,18,8,14,43,30,85,13,87,0]),([w29,w3,w0,w5,w1,w4],[7,15,59,45,1,43,16,33,35,52,57,4,3,19,27,87,98,97,104,99,103,102,107,101,0]),([w3,w12,w2,w0,w5,w1,w51],[4,6,2,3,1,7,12,11,8,23,17,5,9,18,36,24,13,95,94,92,86])]
noncomputable def stop_G6x8:=[([w93,w3,w2,w0,w35,w5,w1],[4,5,19,32,3,8,1,2,9,21,16,7,42,10,13,107,185,93,0]),([w8,w2,w0,w14,w6,w5,w1],[6,3,4,2,1,9,5,7,8,21,17,18,25,14,12,10,13,86,96,0]),([w8,w2,w0,w27,w5,w1,w4],[11,6,1,7,9,85,5,8,4,96,16,110,88,0]),([w23,w8,w2,w0,w5,w1,w4],[25,3,8,1,2,15,6,5,9,85,114,88,86,0]),([w23,w39,w2,w0,w5,w1,w4],[11,3,6,9,40,4,15,96,8,86,7,48,85,89,0]),([w7,w3,w2,w0,w58,w1,w4],[7,5,6,26,16,1,11,8,95,2]),([w7,w3,w68,w2,w1,w4],[111,29,6,8,15,45,5,7,16,24,1,42,105,148,4])]
noncomputable def stop_G6x9:=[([w19,w15,w2,w11,w0,w1,w4],[41,2,1,4,19,3,16,25,12,20,44,58,23,26,14,24,110,98,88,0]),([w9,w3,w0,w14,w6,w5,w1],[7,3,6,1,2,8,4,20,9,32,18,5,14,21,17,35,10,29,13,107,0]),([w3,w2,w0,w41,w6,w1,w4],[4,6,2,5,10,3,1,8,7,21,17,18,14,9,12,26,172,0]),([w13,w57,w2,w0,w5,w1,w4],[7,19,2,1,3,17,12,4,5,25,21,23,35,14,24,13,85,88,91]),([w7,w38,w2,w0,w1,w4],[111,6,41,25,26,5,7,15,1,10,4,2,91,3,100,0]),([w7,w3,w2,w73,w0,w1,w4],[4,2,3,10,5,33,1,91,7,105,14,21,18,24,85,89,93])]
noncomputable def stop_G6x10:=[([w7,w71,w3,w2,w0,w1,w4],[8,4,2,6,1,3,15,10,11,89,24,21,47,85]),([w3,w2,w0,w91,w1,w4],[4,11,12,46,6,15,2,22,1,41,38,20,26,89,27,7,87,102,107,0]),([w7,w106,w3,w0,w1,w4],[5,4,8,1,16,14,2,6,10,89,46,108,26,27,38,85,88,86,91,93]),([w8,w2,w0,w22,w5,w4],[100,1,5,9,8,7,2,3,6,25,15,12,125,17,4,86,85,0]),([w7,w9,w3,w0,w6,w1,w4],[4,8,1,6,26,7,20,14,2,30,5,9,18,21,10,25,17,47,87,99,0]),([w10,w9,w3,w0,w6,w5,w4],[4,3,2,1,8,7,9,30,5,146,17,11,13,14,21,10,62,0]),([w16,w3,w2,w0,w14,w6,w1],[4,6,3,1,2,5,10,7,8,14,9,13,21,17,18,32,24,95,180,141,0])]
noncomputable def stop_G6x11:=[([w7,w3,w2,w26,w0,w1,w4],[16,6,2,3,10,15,1,8,19,89,7,43,24,85,95,93,0]),([w13,w3,w2,w0,w5,w60,w4],[4,6,2,1,3,8,7,12,5,11,9,23,17,35,14,24,13,98,88,95,92]),([w7,w3,w2,w75,w0,w1,w4],[4,6,26,27,16,1,15,3,10,24,95]),([w24,w3,w12,w0,w6,w5,w1],[4,6,3,2,1,5,18,29,22,7,30,11,39,17,9,14,42,8,54,13,164,0]),([w3,w2,w11,w0,w22,w6,w4],[4,2,1,6,5,7,9,3,8,44,17,14,11,10,34,12,156,91,150,0])]
noncomputable def stop_G6x12:=[([w23,w2,w0,w35,w5,w1,w4],[6,2,25,3,8,1,5,7,4,16,98,36,9,10,40,13,154]),([w19,w3,w11,w0,w6,w1,w4],[19,1,2,4,5,9,14,11,8,7,20,22,3,10,34,29,109,89,108,132,0]),([w8,w2,w44,w0,w5,w1,w4],[3,8,1,2,12,9,6,7,53,25,85,4,5,88]),([w39,w2,w44,w0,w5,w1,w4],[9,8,1,2,40,20,12,6,85,38,89,114,86]),([w17,w3,w11,w0,w6,w1,w4],[19,26,5,7,2,9,11,3,8,14,4,1,44,10,34,12,29,89,144,0]),([w3,w155,w2,w0,w5,w1,w4],[5,16,9,3,19,2,1,12,8,114,40,14,10,13,98,104,99,103,102]),([w3,w160,w2,w0,w5,w1,w4],[4,12,19,2,1,11,3,10,7,8,36,13,98,87,104,99,102,103]),([w3,w2,w161,w0,w5,w1,w4],[4,9,6,1,2,7,12,8,100,20,17,13,104,106]),([w18,w26,w0,w6,w5,w1,w4],[14,6,2,9,26,3,19,7,39,18,5,20,23,10,8,1,13,86,87,89,88,90,0]),([w16,w3,w2,w0,w22,w4],[100,1,22,31,15,6,32,7,24,2,16,27,4,105,99]),([w10,w16,w3,w2,w0,w6,w4],[4,2,1,6,3,5,10,8,7,13,17,14,9,21,18,62,100,91,135,0]),([w13,w55,w3,w0,w5,w1,w4],[7,3,6,2,1,8,16,5,4,37,47,30,11,9,36,14,13])]
noncomputable def stop_G6x13:=[([w62,w3,w2,w6,w5,w1,w4],[4,9,8,1,3,2,12,5,6,7,21,10,17,20,14,24,88,13,87,90]),([w9,w3,w2,w76,w5,w1,w4],[7,3,6,2,9,15,12,20,26,19,5,88,25,21,67,63,10,13,90,87]),([w3,w2,w0,w36,w6,w5,w1],[4,2,6,3,1,9,5,7,8,21,17,18,11,14,12,10,90,13,95,92,88,0]),([w7,w3,w2,w0,w36,w1],[92,38,22,6,46,11,24,1,7,2,15,8,3,89,88,0]),([w3,w12,w2,w0,w5,w60,w4],[4,6,2,3,1,7,12,11,8,23,17,5,9,18,36,24,13,95,94,92,106]),([w3,w12,w0,w22,w6,w5,w4],[4,2,3,6,1,22,18,20,7,5,32,39,17,9,14,8,12,30,13,29,0]),([w16,w18,w2,w0,w1,w4],[7,15,64,10,52,2,1,19,22,16,31,4,89,28,27,88,86,127,0]),([w9,w3,w73,w0,w5,w1,w4],[7,3,20,8,2,1,5,9,4,32,30,18,14,21,17,10,31,13,88,87])]
noncomputable def stop_G6x14:=[([w13,w37,w3,w0,w5,w1,w4],[6,3,26,7,1,16,14,8,19,9,11,4,23,12,24,13,2,85,0]),([w9,w3,w26,w0,w5,w1,w4],[7,3,20,19,2,1,8,9,40,29,87,23,14,36,10,13,89,0]),([w8,w2,w11,w0,w1,w4],[7,5,19,1,2,27,3,9,15,25,12,4,22,31,33,110,89,85,91,93]),([w10,w3,w2,w0,w14,w6,w5],[4,3,6,2,1,5,9,8,7,17,13,21,18,14,10,105,166,94,0]),([w13,w39,w3,w0,w5,w1,w4],[6,14,1,2,20,12,5,4,8,9,85,7,22,48,3,19,24,13,87,123]),([w9,w3,w2,w77,w5,w1,w4],[7,15,8,2,9,3,4,12,11,26,30,18,87,17,13,94])]
noncomputable def stop_G6x15:=[([w17,w3,w0,w6,w5,w1,w4],[3,19,26,9,11,2,8,14,5,7,18,1,39,10,32,29,13,87,97,195]),([w56,w3,w2,w11,w0,w1,w4],[16,4,11,8,2,1,6,3,109,5,14,9,10,34,99]),([w9,w3,w2,w0,w36,w5,w1],[7,2,1,6,3,8,4,9,11,5,12,21,17,35,36,10,13,95,92]),([w9,w18,w2,w0,w5,w1,w4],[3,7,6,2,1,8,15,9,116,5,21,17,10,13]),([w24,w3,w2,w0,w22,w6,w5],[4,3,2,1,6,5,9,7,8,21,17,18,29,14,42,10,13,105,125,90,94,150,0]),([w103,w2,w0,w6,w5,w1,w4],[7,6,2,3,1,9,5,4,8,21,17,18,20,14,23,10,86,13,91,98,94,0]),([w154,w2,w0,w6,w5,w1,w4],[7,6,2,3,1,9,5,4,8,21,17,18,11,14,12,10,105,13,88,98,92,90]),([w13,w3,w2,w0,w5,w1,w51],[4,16,3,8,1,2,6,12,5,11,9,35,14,24,13,95,92])]
noncomputable def stop_G6x16:=[([w62,w9,w3,w2,w5,w1,w4],[4,3,8,1,2,6,7,10,15,23,21,20,9,5,17,13,87]),([w3,w72,w2,w0,w69,w1,w4],[7,19,12,15,3,8,4,96,20,48,50,10,18,85,92,89]),([w139,w3,w2,w0,w5,w1,w4],[4,9,2,6,3,55,7,8,11,96,17,50,36,10,13,104,99,107]),([w8,w2,w49,w0,w5,w1,w4],[7,25,3,22,51,15,8,38,12,10,96,2,13]),([w18,w2,w11,w0,w6,w1,w4],[6,2,1,4,5,7,9,3,8,44,17,14,20,10,34,23,156,110,200,157,0]),([w24,w16,w3,w2,w0,w1],[1,2,3,16,4,22,31,27,54,19,10,15,52,5,28,93,94,167])]
noncomputable def stop_G6x17:=[([w3,w2,w0,w171,w35,w1,w4],[11,4,19,2,1,8,5,3,9,21,7,16,14,10,12,34,110,99,95,93]),([w18,w19,w0,w6,w5,w1,w4],[3,6,2,1,9,43,4,5,7,14,19,20,22,23,8,13,86,98,130,89,88,90,0]),([w3,w2,w76,w6,w5,w1,w4],[7,3,8,1,5,40,12,9,2,19,58,11,15,23,10,26,24,13,88,87,90]),([w71,w3,w0,w6,w5,w1,w4],[4,5,3,6,2,1,11,9,7,8,14,21,17,23,10,32,88,13,87,90]),([w3,w2,w40,w0,w89,w1,w4],[4,9,8,1,7,20,85,6,12,96,17,95]),([w54,w3,w0,w6,w5,w1,w4],[5,3,19,26,7,9,32,2,8,14,18,1,39,12,10,91,13,87,97,94]),([w3,w12,w0,w25,w6,w1,w4],[4,6,2,3,1,5,18,20,7,22,30,39,25,17,9,14,8,32,13,109,0]),([w18,w2,w0,w6,w5,w1,w4],[6,2,3,1,7,9,5,4,8,130,21,17,18,20,23,86,98,89,88,90]),([w10,w8,w2,w0,w5,w1,w4],[4,5,9,33,1,2,3,22,31,7,88,6,18,14,10]),([w10,w3,w2,w0,w14,w5,w4],[6,5,4,16,9,3,27,15,22,31,18,10,1,92]),([w10,w3,w2,w0,w14,w5,w1],[16,4,5,9,2,1,3,22,31,33,6,18,14,10])]
noncomputable def stop_G6x18:=[([w3,w26,w0,w6,w5,w1,w4],[7,3,6,2,5,9,26,14,19,4,39,18,23,10,8,1,86,13,98,89,147,88,90,0]),([w17,w18,w0,w6,w5,w1,w4],[3,19,26,9,5,2,8,72,14,4,18,1,39,23,10,13,89,87,98,88,90]),([w15,w3,w2,w11,w6,w1,w4],[19,26,5,3,44,15,2,8,12,4,9,23,1,11,24,34,55,109,89,184,0]),([w20,w3,w2,w11,w6,w1,w4],[19,2,1,5,4,12,9,7,3,8,44,10,31,14,11,24,34,55,109,89,158]),([w3,w2,w0,w172,w5,w1,w4],[7,9,3,8,1,2,12,19,100,5,13,106,97,104,102]),([w3,w75,w0,w6,w5,w1,w4],[7,6,5,14,26,9,16,3,27,1,86,4,96,18,12,10,13,95,92,88]),([w8,w3,w2,w0,w25,w1,w4],[5,9,3,6,2,1,11,12,19,8,85,4,14,13]),([w16,w3,w2,w0,w92,w1,w4],[6,2,1,4,5,3,9,7,8,20,21,17,18,32,24,89,88,130,100,92,155,0]),([w45,w18,w2,w0,w5,w1,w4],[6,3,1,2,7,5,9,8,20,23,85,17,18,14,10,13,86,89,130,88,90,0]),([w45,w3,w2,w0,w25,w1,w4],[6,2,1,4,12,11,3,7,9,8,20,23,17,14,13,110,91,201,95,93,85,0]),([w3,w2,w77,w6,w5,w1,w4],[4,8,2,3,9,18,12,15,22,26,7,17,11,37,24,13,88,87,94]),([w37,w112,w2,w0,w5,w1,w4],[8,3,2,11,7,9,1,4,6,5,23,21,49,36,10,13,85,89,88,90,96,0])]
noncomputable def stop_G6x19:=[([w3,w2,w43,w0,w5,w1,w4],[7,9,3,8,1,2,12,6,85,5,17,98,87,104]),([w3,w2,w40,w0,w5,w1,w4],[4,9,8,1,2,7,12,6,85,20,17,104]),([w37,w3,w26,w0,w5,w1,w4],[3,6,2,14,7,9,19,20,1,23,25,39,12,10,8,13,87,86,90,96,0]),([w3,w2,w166,w0,w5,w1,w4],[7,9,15,8,5,96,3,16,6,18,107,10,13,97,87,104,99,103,102]),([w8,w2,w0,w14,w5,w1,w4],[7,25,31,3,22,16,10,15,27,6,1,13]),([w34,w3,w2,w0,w1,w4],[4,16,5,79,2,1,24,31,27,108,19,22,123,98,97,103,102,107,101,0])]
noncomputable def stop_G6x20:=[([w10,w19,w3,w0,w6,w5,w4],[3,2,1,6,4,9,43,5,22,19,8,13,7,30,14,37,86,128,88,132,178,0]),([w10,w17,w3,w0,w6,w5,w4],[3,2,6,5,7,1,9,19,14,8,13,4,18,30,26,39,37,10,88,86,144,182,0]),([w3,w12,w2,w0,w36,w5,w1],[4,2,6,3,1,7,12,11,8,23,17,5,9,18,36,24,13,90,95,92,88]),([w16,w3,w12,w0,w6,w1,w4],[4,6,1,3,2,5,18,32,62,7,22,14,13,39,17,9,24,8,109,0]),([w9,w8,w2,w0,w5,w1,w4],[15,6,1,2,7,8,3,9,25,87,5,12,21,17,35,10,13]),([w64,w8,w2,w0,w5,w1,w4],[12,3,51,7,8,33,49,5,10,96,90,2,36,94]),([w10,w3,w2,w0,w6,w5,w4],[4,3,2,1,6,5,9,8,7,128,17,21,18,30,37,103,88,91,94,0]),([w10,w84,w3,w2,w0,w5,w4],[4,3,6,5,2,1,9,7,11,30,37,21,18,14,10,86,90,92,88,91,128,0]),([w7,w57,w2,w0,w1,w4],[100,5,1,112,15,2,29,24,21,3,85,91,89])]
noncomputable def stop_G6x21:=[([w3,w2,w30,w0,w5,w1,w4],[20,7,3,6,1,2,8,23,98,199,17,18,97,87,104]),([w13,w71,w3,w0,w5,w1,w4],[4,16,3,6,2,1,8,23,47,20,11,9,36,5,14,13]),([w13,w54,w3,w0,w5,w1,w4],[3,19,26,7,8,1,5,12,14,32,23,2,20,9,24,13,97,91,87]),([w3,w2,w163,w0,w5,w1,w4],[4,11,6,3,16,23,96,8,7,18,36,107,24,13,87,104,99,102,103]),([w8,w2,w0,w22,w6,w5,w4],[2,3,1,4,6,9,5,7,8,21,17,18,25,14,12,10,13,86,100,125,0]),([w24,w7,w3,w2,w0,w6,w1],[4,6,1,26,8,7,5,2,10,3,14,9,21,17,18,29,172,140,95,173,0]),([w16,w3,w2,w0,w14,w1],[141,16,15,6,4,5,1,2,32,9,24,8,19,95,92,86])]
noncomputable def stop_G6x22:=[([w7,w19,w3,w0,w6,w1,w4],[6,1,4,5,2,3,8,11,14,10,43,9,7,20,22,19,24,29,122,115,109]),([w7,w17,w3,w0,w6,w1,w4],[6,26,5,7,1,8,11,14,3,10,19,2,9,4,18,39,24,122,29,0]),([w13,w3,w26,w0,w5,w1,w4],[7,3,6,1,2,16,5,8,14,23,9,12,19,26,13,98,89,147,87,0]),([w13,w3,w75,w0,w5,w1,w4],[7,6,14,1,27,16,5,12,3,55,11,9,4,24,13,95,96,92,87]),([w8,w2,w0,w5,w1,w50,w4],[7,12,3,2,1,31,4,15,8,100,22,13,6,88]),([w10,w3,w2,w11,w0,w6,w4],[4,2,1,6,5,8,3,7,9,17,34,44,14,30,10,37,131,112,151,0])]
noncomputable def stop_G6x23:=[([w10,w8,w3,w2,w0,w5,w4],[19,5,9,3,2,1,15,28,106,11,4,30,18,85,88,0]),([w10,w45,w3,w2,w0,w5,w4],[1,3,2,4,5,6,9,7,17,11,30,37,21,18,14,10,86,106,85,91,128,94,0]),([w9,w3,w0,w25,w6,w1,w4],[7,6,2,1,3,8,4,20,9,30,18,5,14,21,25,17,10,35,32,13,104]),([w3,w2,w0,w6,w5,w124,w4],[4,6,2,3,1,9,5,7,8,21,17,18,11,14,12,10,13,88,95,92,103,94,0]),([w7,w13,w9,w3,w0,w1,w4],[4,8,1,6,26,16,14,7,5,35,10,24,2,87,0]),([w9,w3,w2,w0,w5,w1,w51],[7,6,2,1,3,8,4,9,11,5,12,44,17,35,36,10,13,95,92]),([w7,w3,w2,w0,w88,w1,w4],[4,5,2,1,3,91,10,7,14,21,18,105,11,94,112,85]),([w7,w3,w2,w0,w80,w1,w4],[7,5,6,26,11,8,2,111,28,63,92,85,93])]
noncomputable def stop_G6x24:=[([w15,w2,w0,w35,w5,w1,w4],[19,25,3,1,5,2,7,16,44,21,9,4,50,36,67,40,17,13,98,116,162]),([w19,w8,w0,w6,w5,w1,w4],[14,19,1,2,9,43,8,25,5,3,7,22,12,29,13,115,97,85,0]),([w17,w8,w0,w6,w5,w1,w4],[5,3,19,26,7,9,2,11,8,14,18,1,39,12,10,29,13,87,97,85,0]),([w3,w40,w0,w6,w5,w1,w4],[4,6,2,5,3,1,20,9,7,8,30,21,17,14,12,10,85,13,87]),([w134,w3,w2,w0,w5,w1,w4],[7,2,5,3,8,29,6,23,96,17,50,14,24,13,97,104,99,107]),([w3,w12,w11,w6,w1,w4],[164,4,6,5,11,15,30,3,2,7,16,22,19,1,33,109,35,24,108,0]),([w10,w9,w3,w2,w0,w5,w4],[6,4,3,2,1,8,7,15,9,17,13,5,37,21,30,10,146]),([w3,w2,w0,w6,w5,w1,w51],[4,6,2,3,1,9,5,7,8,44,17,18,11,14,12,10,86,13,94,95,92,0])]
noncomputable def stop_G6x25:=[([w56,w3,w0,w6,w5,w1,w4],[4,3,6,2,1,16,8,20,32,30,5,87,9,10,13,115]),([w7,w15,w2,w0,w27,w1,w4],[5,19,29,8,1,4,2,89,50,16,85,86,90,0]),([w7,w42,w15,w2,w0,w1,w4],[5,27,19,29,1,26,16,89,38,28,96,85]),([w7,w3,w2,w0,w1,w59],[100,5,1,7,10,15,29,91,2,3,16,24,4,92]),([w8,w2,w0,w25,w6,w1,w4],[6,2,1,4,3,9,5,7,8,21,17,18,14,25,10,12,13,89,85,145,0]),([w84,w8,w2,w0,w5,w1,w4],[3,6,7,2,1,25,12,10,8,29,49,17,5,36,13,90,85,110,106,92,0]),([w10,w18,w2,w0,w6,w5,w4],[3,2,1,6,4,5,9,8,7,17,13,21,18,30,14,37,10,86,112,160,0]),([w9,w3,w0,w22,w6,w5,w4],[7,3,2,1,8,4,9,20,5,32,18,14,21,17,35,10,30,13,29,87,103]),([w24,w10,w3,w2,w0,w6,w5],[4,3,1,2,6,5,9,8,7,17,13,21,18,30,14,37,10,90,160,151,0]),([w9,w3,w2,w58,w5,w1,w4],[7,6,2,1,3,8,4,9,11,5,12,42,21,17,36,10,13,92,87]),([w7,w3,w68,w2,w0,w1,w4],[7,5,6,16,29,8,45,1,15,95])]
noncomputable def stop_G6x26:=[([w9,w3,w2,w31,w5,w1,w4],[4,6,2,1,3,8,7,9,11,5,12,23,17,36,10,13,87,85]),([w9,w3,w2,w30,w5,w1,w4],[6,9,7,3,2,1,8,23,11,40,18,85,20,36,10,13,87]),([w8,w2,w0,w5,w1,w81,w4],[3,1,2,7,5,9,6,4,8,18,14,25,10,12,13,88,86,110,85,96,0]),([w7,w3,w2,w0,w22,w6,w4],[4,26,6,5,8,1,7,10,2,3,14,9,21,17,18,11,24,139,100,91,140,0]),([w3,w2,w0,w25,w14,w6,w1],[4,6,2,1,3,9,5,7,8,21,17,18,14,11,10,12,13,111,92,93,105,0]),([w3,w2,w0,w6,w5,w123,w4],[4,6,2,3,1,9,5,7,8,21,17,18,11,14,12,10,13,88,85,91,103,94,0]),([w7,w18,w2,w0,w6,w1,w4],[6,26,4,5,8,1,7,10,2,3,14,9,21,17,18,20,139,85,127,122,140,0]),([w3,w74,w0,w6,w5,w1,w4],[4,6,2,5,3,1,29,9,7,8,30,21,17,14,12,10,92,13,87])]
noncomputable def stop_G6x27:=[([w9,w3,w2,w0,w5,w60,w4],[4,6,2,1,3,8,7,9,11,5,12,44,17,35,36,10,13,95,92]),([w3,w2,w0,w14,w5,w1,w81],[4,3,9,2,1,6,5,7,8,21,17,18,14,11,10,12,13,86,90,95,92,0]),([w7,w55,w3,w2,w0,w1,w4],[4,2,1,15,10,3,7,91,11,105,24,21,47]),([w7,w3,w2,w31,w1,w4],[85,5,6,1,2,27,7,16,24,15,22,23,11,4,12,33,89,91,93,0]),([w7,w3,w2,w30,w1,w4],[85,6,20,1,10,23,2,15,27,7,16,30,33,127,5,91,93,0]),([w3,w12,w26,w0,w5,w1,w4],[16,3,19,2,7,20,23,43,29,8,1,40,5,9,14,36,13,86,89,88,90]),([w8,w3,w2,w0,w14,w5,w1],[5,9,1,2,19,15,8,11,3,12,4,10,13]),([w45,w3,w2,w0,w14,w5,w1],[6,3,4,12,1,2,11,10,7,8,20,23,17,36,13,90,95,92,86,0])]
noncomputable def stop_G6x28:=[([w20,w23,w2,w0,w69,w1,w4],[20,41,1,6,2,5,7,4,89,96,86,0]),([w7,w23,w3,w12,w2,w1,w4],[23,6,15,2,1,8,11,24,20,19,59,45,4,89,85,43,5]),([w13,w9,w23,w3,w5,w1,w4],[6,3,1,2,23,16,8,15,20,32,18,28,12,48,4,19,13,87]),([w63,w3,w2,w11,w0,w1,w4],[20,19,1,85,3,23,8,4,14,29,34,56,96,100,0]),([w29,w3,w0,w6,w5,w1,w4],[7,3,6,2,5,18,1,4,22,87,14,39,17,8,13,0]),([w3,w12,w0,w14,w6,w5,w1],[4,6,3,2,1,22,18,20,7,5,32,39,17,9,14,12,8,29,13,0]),([w33,w7,w3,w12,w2,w1,w4],[3,4,2,24,16,15,1,11,33,7,45,30,100,91,18,6,5]),([w3,w12,w73,w0,w5,w1,w4],[4,8,2,3,20,18,5,37,1,7,32,30,39,17,22,9,14,13,94]),([w3,w2,w0,w6,w119,w5,w1],[4,2,6,3,1,9,5,7,8,21,86,17,18,11,14,12,10,13,98,101,95,92,0]),([w67,w3,w2,w11,w0,w1,w4],[5,19,1,3,23,85,29,8,4,14,34,56,105,93,96,100]),([w33,w7,w13,w3,w2,w1,w4],[4,2,16,3,1,5,33,22,10,6,31,7,14,11,105,91]),([w9,w57,w2,w0,w5,w1,w4],[7,19,2,1,3,17,4,21,25,31,5,12,35,36,13,91,85])]
noncomputable def stop_G6x29:=[([w3,w159,w2,w0,w5,w1,w4],[20,7,3,8,1,23,100,19,18,29,56,13,97,87,106,104,102,107,101]),([w3,w2,w0,w41,w1,w4],[4,5,12,6,2,27,16,1,10,109,7,37,26,19,22,113,98,97,103,102,107,101,0]),([w10,w16,w3,w2,w0,w4],[6,3,16,4,22,31,1,2,27,15,10,62,5,19,28,91,99,135,0]),([w7,w3,w2,w58,w1,w4],[111,6,11,8,1,5,2,15,24,7,16,42,105,4,93,92])]
noncomputable def stop_G6x30:=[([w19,w15,w0,w6,w5,w1,w4],[14,19,26,5,40,1,8,3,25,20,9,12,43,32,29,13,2,116,88,0]),([w7,w3,w12,w2,w27,w1,w4],[6,2,4,11,15,23,8,7,45,59,20,1,12,16,19,5,28,24,148]),([w7,w13,w3,w2,w27,w1,w4],[6,2,4,8,5,1,24,7,23,9,14,12,56,11,16,19,47,89,85,152]),([w13,w3,w2,w0,w36,w5,w1],[4,2,1,6,3,8,7,12,5,11,9,23,17,35,14,24,13,97,95,92,0]),([w7,w3,w2,w0,w117,w1,w4],[5,4,6,2,11,8,1,89,28,96,95,85]),([w8,w12,w0,w6,w5,w1,w4],[6,2,3,7,1,5,18,25,4,22,39,20,17,9,14,12,8,32,29,13,0]),([w7,w8,w2,w0,w1,w4],[100,5,1,6,10,27,7,2,29,15,3,24,28,12,89,110,91,93]),([w33,w13,w9,w3,w5,w1,w4],[16,4,33,1,2,22,3,5,11,31,9,6,57,36,14])]
noncomputable def stop_G6x31:=[([w3,w2,w11,w0,w31,w1,w4],[4,16,11,6,2,1,8,5,3,14,85,34]),([w3,w30,w26,w0,w5,w1,w4],[16,3,19,1,2,7,20,14,23,29,8,9,18,13,87,86,88,0]),([w7,w3,w2,w0,w78,w1,w4],[4,5,6,2,41,1,20,7,89,28,86,90,85]),([w7,w13,w23,w3,w2,w1,w4],[6,2,1,23,15,8,16,5,127,9,28,11,4,19,0]),([w3,w2,w0,w6,w5,w60,w4],[4,6,2,3,1,9,5,7,8,44,17,18,11,14,12,10,13,88,95,106,92,94]),([w9,w3,w2,w0,w14,w5,w1],[7,6,2,1,3,8,4,9,11,5,12,21,17,35,36,10,13,95,92]),([w7,w3,w2,w74,w0,w1,w4],[7,6,2,8,1,15,3,10,24,4,111])]
noncomputable def stop_G6x32:=[([w17,w137,w3,w0,w5,w1,w4],[23,3,19,26,2,24,14,6,87,1,8,13]),([w13,w9,w3,w27,w5,w1,w4],[6,2,3,1,4,8,20,32,7,35,18,12,23,14,16,19,47,65,13]),([w63,w23,w2,w0,w5,w1,w4],[20,3,6,23,96,7,8,85,4,18,86,88,90,87]),([w8,w2,w0,w35,w5,w1,w4],[19,25,3,2,8,1,5,7,9,98,36,10,13,97,110,115,185,0]),([w7,w3,w2,w43,w0,w1,w4],[7,6,1,8,2,3,10,24,53,5,85,12,17,89]),([w7,w3,w2,w40,w0,w1,w4],[7,6,1,8,2,4,15,3,10,24,12,17,85])]
noncomputable def stop_G6x33:=[([w37,w3,w0,w6,w5,w1,w4],[3,19,26,7,2,8,20,14,9,30,4,18,1,39,12,10,13,85,97]),([w13,w17,w3,w11,w0,w1,w4],[6,26,7,5,1,3,8,14,12,23,19,2,20,9,11,4,24,34,89,0]),([w3,w72,w2,w0,w89,w1,w4],[7,23,19,28,1,4,8,85,20,95,96]),([w8,w2,w0,w6,w5,w1,w4],[6,2,3,1,7,9,5,4,8,21,17,18,25,14,12,10,13,97,110,85,106,96,0]),([w39,w3,w0,w6,w5,w1,w4],[14,19,1,2,20,43,9,5,4,8,30,7,22,3,12,85,13,115]),([w9,w29,w3,w0,w5,w1,w4],[7,15,8,1,2,4,3,6,11,16,30,35,87,47,13]),([w7,w3,w2,w77,w0,w1,w4],[4,11,22,8,2,15,3,16,1,7,91,24,105,93]),([w3,w2,w40,w0,w69,w1,w4],[7,10,19,3,15,12,8,4,96,20,50,92,85]),([w7,w3,w2,w0,w60,w4],[100,5,1,7,10,15,29,91,2,3,16,24,4,92]),([w3,w2,w0,w22,w14,w6,w5],[4,3,6,2,1,9,5,7,8,21,17,18,11,14,12,10,13,86,90,105,141,0]),([w108,w2,w0,w80,w5,w1,w4],[19,2,25,3,17,5,7,28,26,111,36,63,13,92,85,96])]
noncomputable def stop_G6x34:=[([w7,w3,w2,w76,w0,w1,w4],[16,11,7,6,1,5,8,2,89,19,86,90,95,93]),([w145,w3,w2,w0,w5,w1,w4],[5,16,23,3,19,28,2,8,1,116,40,14,13,97,104,99,107,101]),([w140,w3,w2,w0,w5,w1,w4],[4,23,19,2,11,28,3,8,7,1,36,13,87,97,104,99,107,101]),([w67,w2,w0,w27,w5,w1,w4],[11,6,1,4,23,16,85,5,8,96,116,89,88,90,0]),([w8,w2,w0,w5,w1,w32,w4],[7,25,1,22,2,31,6,100,4,34,8,110,88,86,106,96,0]),([w9,w18,w0,w6,w5,w1,w4],[3,6,2,1,7,8,4,20,9,30,18,5,14,21,25,17,10,64,13,116]),([w55,w3,w0,w6,w5,w1,w4],[7,5,3,6,2,1,32,9,4,8,14,21,88,17,37,10,13,87,91,94]),([w10,w3,w2,w0,w25,w6,w4],[4,2,1,6,3,5,9,8,7,17,13,21,18,14,30,10,37,105,112,128,151,0]),([w111,w2,w0,w6,w5,w1,w4],[7,6,2,3,1,9,5,4,8,21,17,18,25,14,12,10,13,91,85,97,106,94,0]),([w109,w2,w0,w6,w5,w1,w4],[7,6,2,3,1,9,5,4,8,21,17,18,11,14,12,10,13,95,106,97,92,96,0]),([w46,w9,w3,w2,w5,w1,w4],[4,1,2,15,6,8,7,9,3,37,21,10,5,17,13,87]),([w131,w3,w2,w0,w58,w1,w4],[7,5,6,26,16,1,11,8,95,2]),([w7,w3,w2,w0,w1,w51],[112,11,2,105,5,16,7,1,15,3,24,10,4,92])]
noncomputable def stop_G6x35:=[([w95,w3,w2,w0,w35,w1,w4],[7,5,8,2,19,11,1,10,4,9,21,40,24,104,115,92,0]),([w62,w3,w2,w0,w175,w1,w4],[5,6,1,7,8,2,20,89,4,12,85,86,90]),([w3,w2,w0,w168,w31,w1,w4],[4,16,11,6,2,1,8,5,3,14,23,85,34]),([w15,w2,w0,w78,w5,w1,w4],[20,3,6,2,5,90,7,88,4,14,28,89,86,85]),([w3,w2,w0,w169,w5,w1,w4],[7,6,5,1,32,23,8,100,4,17,29,56,13,104,106,97,107,101]),([w3,w2,w0,w6,w5,w1,w59],[4,6,2,3,1,9,5,7,8,44,17,18,11,14,12,10,13,88,95,106,92,94]),([w47,w8,w2,w0,w5,w1,w4],[25,3,27,7,6,29,12,10,96,90,1,36,13,85,110,94]),([w7,w99,w3,w2,w0,w1,w4],[7,5,6,26,1,11,8,111,2,21,92,85])]
noncomputable def stop_G6x36:=[([w3,w2,w0,w31,w5,w1,w4],[7,5,6,1,2,32,8,23,203,98,17,104,97]),([w3,w2,w31,w6,w5,w1,w4],[4,9,6,2,3,1,23,5,7,8,37,87,17,11,14,10,13,85]),([w17,w3,w31,w6,w5,w1,w4],[23,3,19,26,7,9,2,8,14,37,85,4,18,1,10,13,87]),([w3,w2,w30,w6,w5,w1,w4],[7,3,8,1,2,18,9,23,40,15,6,37,80,11,12,13,85,87]),([w17,w3,w30,w6,w5,w1,w4],[14,6,1,23,3,19,2,7,26,37,85,80,5,9,12,13,87]),([w9,w3,w2,w0,w5,w1,w59],[4,6,2,1,3,8,7,9,11,5,12,44,17,35,36,10,13,95,92]),([w10,w3,w12,w0,w6,w5,w4],[4,3,2,6,1,5,18,30,22,7,17,8,11,13,39,9,14,37,62,0]),([w46,w3,w2,w6,w5,w1,w4],[4,9,1,6,3,2,12,5,7,8,21,10,88,17,30,14,24,13,87,94]),([w3,w2,w30,w11,w0,w1,w4],[11,7,6,2,1,3,16,8,20,98,5,14,23,34,85,89,0]),([w8,w2,w0,w14,w5,w1],[25,7,12,1,2,15,6,22,31,33,16,27,10,3,19,32,52,86,92,0]),([w46,w3,w2,w0,w176,w1,w4],[5,1,4,30,6,2,8,3,112,7,12,85,91,94])]
noncomputable def stop_G6x37:=[([w20,w15,w2,w11,w0,w1,w4],[20,41,1,2,19,5,3,7,89,4,50,14,85,88,0]),([w7,w107,w3,w2,w0,w1,w4],[5,4,6,29,27,16,26,1,89,96]),([w10,w8,w2,w0,w5,w4],[4,19,22,31,33,1,2,8,15,28,7,5,9,3,88,175,18,96,94,163,0]),([w3,w2,w58,w6,w5,w1,w4],[4,9,6,2,3,1,37,5,7,8,21,49,86,17,11,14,10,13,87,92]),([w10,w3,w2,w0,w14,w5],[6,16,4,22,31,2,1,33,27,15,28,5,9,3,177,18,86,166,0]),([w7,w3,w2,w115,w0,w1,w4],[4,1,11,22,2,15,112,10,7,3,21,91,105]),([w128,w56,w3,w2,w0,w1,w4],[6,16,11,2,8,4,1,3,15,108,9,109,115]),([w104,w3,w0,w6,w5,w1,w4],[4,3,6,1,2,5,43,20,9,30,7,22,14,19,8,64,13,87,115,0]),([w7,w62,w3,w2,w0,w1,w4],[4,20,6,1,8,16,5,2,7,89,86,90]),([w130,w3,w2,w0,w31,w1,w4],[7,5,6,26,16,11,8,1,23,85,2,104]),([w9,w3,w0,w6,w5,w1,w4],[7,3,6,2,1,8,20,4,9,32,30,87,5,14,21,17,10,13])]
noncomputable def stop_G6x38:=[([w7,w56,w3,w2,w0,w1,w4],[6,16,11,2,8,4,1,3,15,108,9,5,10,104]),([w7,w20,w23,w2,w0,w1,w4],[5,41,1,6,2,20,7,4,89,85,86,96,0]),([w24,w16,w3,w2,w0,w6,w1],[4,6,2,1,3,5,10,7,8,14,9,13,21,17,18,54,92,93,167,0]),([w19,w3,w0,w14,w6,w5,w1],[14,19,9,1,2,43,4,11,5,8,7,20,22,3,12,32,13,179,86,90,0]),([w3,w2,w0,w90,w1,w4],[4,11,12,8,1,2,9,38,89,6,41,26,109,42,27,132,29,103,107,101,99,0]),([w13,w3,w30,w0,w5,w1,w4],[7,6,3,16,2,1,8,14,18,11,12,23,13,97,85,0]),([w17,w3,w0,w14,w6,w5,w1],[3,19,9,5,7,26,11,2,8,14,4,18,1,39,12,10,32,13,86,90,0]),([w66,w15,w2,w0,w5,w1,w4],[11,3,6,2,90,5,20,88,89,85,86,98]),([w7,w3,w12,w0,w6,w1,w4],[4,8,1,5,6,26,7,20,2,22,30,14,109,39,18,25,17,10,24,0]),([w3,w2,w0,w14,w6,w5,w1],[4,6,3,2,1,9,5,7,8,21,17,18,11,14,12,10,13,86,101,95,92,0])]
noncomputable def stop_G6x39:=[([w16,w19,w3,w0,w6,w1,w4],[6,1,2,4,3,10,5,32,43,14,9,13,7,64,22,19,24,8,54,115,89,0]),([w16,w17,w3,w0,w6,w1,w4],[6,26,14,5,7,10,2,32,3,19,9,13,4,18,1,39,72,24,8,54,89,147,0]),([w132,w3,w2,w0,w78,w1,w4],[4,5,6,2,41,1,20,7,28,89,86,90,85]),([w15,w2,w164,w0,w5,w1,w4],[5,3,6,2,20,90,7,88,85,89,86,98]),([w24,w9,w3,w0,w6,w5,w1],[7,3,6,1,2,8,4,29,9,30,11,18,5,14,21,17,65,10,54,13,101]),([w10,w7,w3,w2,w0,w4],[112,5,30,4,1,26,6,16,15,10,3,8,28,7,93,135]),([w133,w3,w2,w0,w80,w1,w4],[7,5,6,26,11,8,111,2,21,63,31,84,92,85])]
noncomputable def stop_G6x40:=[([w19,w26,w0,w5,w1,w4],[23,3,19,26,16,25,7,2,10,27,14,1,88,40,29,42,116,89,0]),([w7,w65,w15,w2,w0,w1,w4],[8,45,19,26,15,5,20,28,89,7,1,85]),([w8,w2,w43,w0,w5,w1,w4],[9,3,8,1,2,12,6,53,5,7,85,17,87]),([w20,w3,w2,w0,w91,w1,w4],[20,41,1,6,2,5,89,29,85,86,96,0]),([w9,w3,w11,w0,w6,w1,w4],[7,6,2,1,4,8,20,3,30,5,14,109,44,9,25,17,10,34,0]),([w34,w3,w2,w0,w6,w1,w4],[4,6,1,2,5,9,3,7,8,14,10,34,44,17,108,143,0]),([w129,w3,w2,w0,w88,w1,w4],[4,5,2,1,3,9,91,7,100,14,21,18,32,94,112])]
noncomputable def stop_G6x41:=[([w3,w2,w0,w118,w35,w5,w1],[11,4,19,3,9,1,8,2,5,21,7,36,12,10,13,154,101,95,92,0]),([w38,w12,w2,w0,w5,w1,w4],[7,6,2,15,1,4,41,3,23,12,5,9,18,25,34,86,94,0]),([w3,w2,w11,w0,w14,w6,w1],[4,6,2,1,5,7,9,3,8,44,17,14,11,10,34,12,156,93,0]),([w7,w3,w86,w2,w0,w1,w4],[4,11,6,2,5,8,1,15,89,21,86,85]),([w20,w66,w2,w0,w5,w1,w4],[20,6,4,90,5,89,85,88,86,96,0]),([w3,w12,w0,w79,w5,w1,w4],[4,6,1,3,16,12,15,27,22,11,7,9,5,24,56,13,86,87]),([w8,w2,w11,w0,w6,w1,w4],[6,2,1,4,5,7,9,3,8,44,17,14,25,10,34,12,89,145,0]),([w7,w3,w2,w0,w14,w1],[111,6,11,22,8,1,7,15,2,24,33,46,16,4,92]),([w3,w2,w0,w6,w5,w1,w125],[4,6,2,3,1,9,5,7,8,21,17,18,11,14,12,10,105,13,88,92,101,0])]
noncomputable def stop_G6x42:=[([w7,w3,w2,w0,w35,w1,w4],[7,5,8,1,19,11,26,4,2,9,21,10,16,24,109,115,186,187]),([w9,w3,w43,w0,w5,w1,w4],[6,2,1,7,3,11,8,40,5,9,12,85,4,32,10,13,87]),([w16,w8,w2,w0,w1,w4],[100,1,22,31,7,15,32,6,24,2,3,16,27,4,85,110]),([w18,w2,w0,w14,w6,w5,w1],[6,3,4,2,1,9,5,7,8,21,17,18,20,14,23,10,13,90,111,86,0]),([w57,w2,w0,w6,w5,w1,w4],[7,19,2,3,1,17,21,4,5,31,39,25,14,12,86,13,88,91,85,94]),([w16,w3,w2,w0,w22,w6,w4],[4,1,2,3,6,5,10,7,8,14,9,13,21,17,18,32,24,105,100,128,141,0]),([w16,w3,w2,w0,w1,w81,w4],[4,2,1,5,3,9,6,7,8,14,21,17,18,32,24,91,105,85,128,92,155,0]),([w24,w8,w2,w0,w6,w5,w1],[6,3,2,1,4,5,9,7,8,21,17,18,29,14,49,10,13,90,145,125,0]),([w16,w18,w2,w0,w6,w1,w4],[6,1,2,4,3,5,10,7,8,14,9,13,21,17,18,64,89,85,127,0]),([w13,w38,w2,w0,w5,w1,w4],[16,4,3,6,2,1,41,23,5,25,9,14,34,91,171,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BL stop_G6x6))) (BN (BN (BN (BL stop_G6x7) (BL stop_G6x8)) (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BL stop_G6x11))) (BN (BN (BN (BL stop_G6x12) (BL stop_G6x13)) (BN (BL stop_G6x14) (BL stop_G6x15))) (BN (BN (BL stop_G6x16) (BL stop_G6x17)) (BN (BL stop_G6x18) (BL stop_G6x19)))))) (BN (BN (BN (BN (BN (BL stop_G6x20) (BL stop_G6x21)) (BN (BL stop_G6x22) (BL stop_G6x23))) (BN (BN (BL stop_G6x24) (BL stop_G6x25)) (BL stop_G6x26))) (BN (BN (BL stop_G6x27) (BN (BL stop_G6x28) (BL stop_G6x29))) (BN (BN (BL stop_G6x30) (BL stop_G6x31)) (BL stop_G6x32)))) (BN (BN (BN (BL stop_G6x33) (BN (BL stop_G6x34) (BL stop_G6x35))) (BN (BL stop_G6x36) (BL stop_G6x37))) (BN (BN (BL stop_G6x38) (BN (BL stop_G6x39) (BL stop_G6x40))) (BN (BL stop_G6x41) (BL stop_G6x42))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x35 : K true stop_T stop_t 5 stop_D5 stop_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x36 : K true stop_T stop_t 5 stop_D5 stop_G6x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x37 : K true stop_T stop_t 5 stop_D5 stop_G6x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x38 : K true stop_T stop_t 5 stop_D5 stop_G6x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x39 : K true stop_T stop_t 5 stop_D5 stop_G6x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x40 : K true stop_T stop_t 5 stop_D5 stop_G6x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x41 : K true stop_T stop_t 5 stop_D5 stop_G6x41 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x42 : K true stop_T stop_t 5 stop_D5 stop_G6x42 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)) (LL stop_B stop_W stop_I5 stop_C6x6))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10)) (LL stop_B stop_W stop_I5 stop_C6x11))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13)) (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LL stop_B stop_W stop_I5 stop_C6x17)) (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LL stop_B stop_W stop_I5 stop_C6x19)))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x20) (LL stop_B stop_W stop_I5 stop_C6x21)) (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25)) (LL stop_B stop_W stop_I5 stop_C6x26))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LN (LL stop_B stop_W stop_I5 stop_C6x28) (LL stop_B stop_W stop_I5 stop_C6x29))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x30) (LL stop_B stop_W stop_I5 stop_C6x31)) (LL stop_B stop_W stop_I5 stop_C6x32)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x33) (LN (LL stop_B stop_W stop_I5 stop_C6x34) (LL stop_B stop_W stop_I5 stop_C6x35))) (LN (LL stop_B stop_W stop_I5 stop_C6x36) (LL stop_B stop_W stop_I5 stop_C6x37))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x38) (LN (LL stop_B stop_W stop_I5 stop_C6x39) (LL stop_B stop_W stop_I5 stop_C6x40))) (LN (LL stop_B stop_W stop_I5 stop_C6x41) (LL stop_B stop_W stop_I5 stop_C6x42))))))
noncomputable def stop_G7x0:=[([w107,w3,w2,w0,w5,w1,w4],[86,96,5,3,32,95,16,88,28,4,55,15,101,87,0]),([w3,w2,w0,w25,w6,w1,w4],[143,4,6,16,2,28,5,15,1,8,33,31,19,22,109,105,89,18,11,113,91,121,0]),([w57,w2,w0,w5,w1,w4],[88,25,12,15,2,94,91,7,21,5,3,6,17,1,16,87,0]),([w62,w3,w2,w0,w5,w1,w4],[86,15,6,5,4,16,20,2,89,24,88,3,90,87,98,99,0]),([w3,w2,w0,w5,w60,w4],[86,95,16,4,94,32,10,12,5,15,3,101,0])]
noncomputable def stop_G7x1:=[([w13,w15,w3,w2,w0,w5,w1,w4],[15,6,1,2,5,16,8,3,19,12,26,114,11,28,4,23,49,35,24,13,89,85,0]),([w13,w48,w3,w2,w0,w5,w1,w4],[3,6,22,12,4,2,27,42,33,5,7,90,92,11,9,16,1,17,50,35,14,24,98,93,161,0]),([w3,w12,w2,w0,w5,w1,w32,w4],[4,15,1,16,11,6,2,3,37,30,7,5,31,57,82,12,34,8,129,94,86,134,133,136,0]),([w3,w2,w115,w0,w5,w1,w4],[88,11,15,2,1,22,7,3,10,8,91,6,4,16,94,87,0]),([w3,w2,w0,w5,w1,w51],[105,88,15,16,32,12,10,3,94,4,5,101,0]),([w19,w15,w2,w0,w5,w1,w4],[85,41,1,25,12,4,2,16,3,6,38,88,114,49,27,21,40,58,43,29,15,153,162,0]),([w65,w15,w2,w0,w5,w1,w4],[86,15,28,114,45,89,88,5,20,16,3,7,17,90,98,0]),([w20,w23,w2,w0,w5,w1,w4],[86,15,6,20,2,16,5,89,71,88,7,4,48,3,90,40,116,98,0]),([w24,w3,w2,w0,w6,w5,w1],[143,4,6,16,15,5,9,8,2,1,33,28,22,31,90,19,192,18,29,94,96,107,124,0])]
noncomputable def stop_G7x2:=[([w3,w86,w2,w0,w5,w1,w4],[86,15,11,6,28,2,16,4,5,3,89,87,88,90,0]),([w3,w2,w87,w0,w5,w1,w4],[100,86,91,5,28,94,11,12,16,4,17,106,97,87,99,0]),([w3,w2,w0,w22,w6,w5,w4],[4,15,2,16,1,6,5,28,31,3,27,22,9,19,86,176,190,18,11,119,13,105,90,106,129,102,0]),([w9,w3,w2,w11,w0,w1,w4],[7,8,1,2,15,19,33,11,4,9,16,30,31,121,27,109,105,5,3,35,10,89,91,93,118,120,0]),([w99,w3,w2,w0,w5,w1,w4],[86,15,11,6,2,1,5,16,4,3,8,28,95,87,13,0]),([w7,w3,w12,w2,w0,w1,w4],[4,6,2,15,108,16,1,8,3,11,24,7,30,133,19,59,45,148,12,33,5,10,18,100,109,89,120,91,95,0]),([w7,w13,w3,w2,w0,w1,w4],[7,6,1,16,2,8,5,3,108,15,24,123,19,22,152,12,33,11,10,47,105,109,89,85,113,91,0]),([w3,w2,w77,w0,w5,w1,w4],[88,11,15,2,12,22,3,4,1,16,149,26,91,7,94,24,87,0]),([w7,w3,w114,w2,w0,w1,w4],[111,27,15,28,11,6,7,16,5,93,105,24,92,4,1,87,0]),([w3,w2,w76,w0,w5,w1,w4],[86,15,11,6,2,7,5,40,53,24,89,88,90,114,98,0]),([w23,w3,w2,w0,w6,w5,w1,w4],[3,8,1,2,5,16,6,15,9,4,28,68,19,18,11,23,10,86,13,87,89,159,88,90,0]),([w42,w3,w2,w0,w6,w5,w1,w4],[3,6,5,9,28,15,27,4,1,86,96,16,2,7,17,69,18,11,26,12,13,87,93,92,88,0])]
noncomputable def stop_G7x3:=[([w9,w3,w2,w49,w0,w5,w1,w4],[7,6,3,38,15,11,9,1,8,51,86,5,101,12,16,35,29,31,2,10,76,13,87,0]),([w9,w3,w2,w0,w27,w5,w1,w4],[3,19,2,8,1,7,4,15,9,11,20,5,23,21,16,28,10,13,121,120,124,0]),([w20,w3,w72,w2,w0,w5,w1,w4],[41,1,20,85,12,4,28,7,6,96,23,48,89,86,114,88,0]),([w7,w3,w2,w0,w1,w28,w4],[100,5,1,10,15,91,2,3,29,89,24,28,17,4,85]),([w3,w12,w0,w6,w5,w1,w4],[7,15,6,2,16,11,1,5,43,30,33,22,57,52,87,32,18,4,3,19,27,9,206,115,0]),([w7,w23,w3,w2,w0,w1,w4],[139,6,2,11,1,15,5,16,159,10,89,122,3,4,71,85,108,0]),([w7,w42,w3,w2,w0,w1,w4],[122,29,92,28,15,27,5,3,4,93,24,6,7,108,100,89,0]),([w9,w3,w112,w2,w0,w5,w1,w4],[3,19,1,2,8,15,28,20,9,11,45,4,5,23,7,35,13,97,98,0]),([w33,w7,w3,w2,w0,w1,w4],[112,2,5,29,15,4,16,1,3,8,46,126,26,105,6,7,108,93,0]),([w47,w3,w12,w2,w0,w5,w1,w4],[4,3,6,16,27,29,2,11,12,7,124,42,1,5,18,36,24,73,13,26,86,133,134,92,93,94]),([w52,w3,w12,w2,w0,w5,w1,w4],[4,3,61,12,29,15,6,42,11,1,8,90,107,27,2,17,5,9,18,24,13,70,102]),([w52,w13,w3,w2,w0,w5,w1,w4],[4,3,74,12,6,1,61,42,15,8,5,90,92,27,2,11,9,17,35,24,13,70,125,93])]
noncomputable def stop_G7x4:=[([w9,w3,w2,w44,w0,w5,w1,w4],[3,6,2,1,8,7,15,9,87,53,97,5,21,17,11,10,13,98,0]),([w8,w2,w0,w5,w1,w4],[7,5,12,3,19,1,2,125,8,10,16,85,15,25,33,114,22,31,110,99,96,0]),([w15,w3,w2,w11,w0,w1,w4],[183,11,6,22,26,15,19,12,3,16,2,8,89,1,184,4,204,109,85,88,0]),([w20,w3,w2,w11,w0,w1,w4],[11,6,1,2,89,41,12,15,22,3,20,4,38,55,27,158,16,7,109,131,95,85,93,88,0]),([w3,w2,w0,w14,w5,w1],[86,95,16,4,1,32,10,8,6,12,15,5,165,87,13,103,0]),([w13,w3,w2,w0,w5,w1,w32,w4],[4,3,1,16,2,5,6,37,91,11,31,103,14,22,82,12,34,8,170,87,137,123,138,0]),([w3,w2,w0,w35,w5,w1,w4],[5,4,3,19,1,52,2,32,9,38,87,31,33,10,98,22,27,21,97,104,99,107,101,103,102,0]),([w56,w3,w2,w0,w5,w1,w4],[16,4,11,3,8,1,2,9,19,87,33,31,30,10,98,32,52,27,5,104,99,97,103,102,107,101,0]),([w10,w3,w2,w0,w6,w5,w1,w4],[16,33,1,4,2,5,31,10,22,3,6,18,30,14,37,119,88,91,94,0])]
noncomputable def stop_G7x5:=[([w13,w47,w3,w2,w0,w5,w1,w4],[4,16,3,6,27,5,2,12,93,92,11,9,42,1,35,14,22,24,73,13,26,87,123,137,0]),([w7,w19,w3,w2,w0,w1,w4],[85,10,41,1,15,2,11,6,4,108,38,122,28,27,7,25,29,89,86,99,126,93,95,0]),([w7,w3,w2,w44,w0,w1,w4],[122,2,5,53,24,8,16,20,1,6,7,28,181,22,15,25,27,89,85,86,108,95,93,0]),([w7,w17,w3,w2,w0,w1,w4],[85,19,26,10,27,3,11,15,1,7,16,24,122,29,28,2,4,60,89,126,93,95,108,0]),([w7,w65,w3,w2,w0,w1,w4],[122,45,15,28,5,8,108,4,202,1,38,10,7,60,20,22,6,27,89,86,85,93,95,0]),([w20,w3,w2,w0,w5,w1,w4],[86,85,20,6,12,28,2,89,5,88,90,16,98,87,99,0]),([w15,w3,w2,w0,w5,w1,w4],[86,85,5,6,12,28,96,89,11,88,4,87,99,101,0]),([w94,w7,w3,w2,w0,w1,w4],[112,45,15,28,7,30,16,24,22,6,108,193,1,105,8,83,126,93,86,0]),([w20,w3,w2,w0,w89,w1,w4],[85,20,41,1,12,22,2,89,6,28,96,16,158,97,99,208,0])]
noncomputable def stop_G7x6:=[([w70,w3,w2,w0,w5,w1,w4],[100,86,91,20,4,28,94,12,5,16,99,87,0]),([w10,w3,w2,w0,w5,w4],[88,15,2,5,9,94,4,91,16,30,8,37,3,1,146,10,87,0]),([w3,w2,w0,w14,w6,w5,w1,w4],[4,3,6,16,27,9,5,15,22,31,86,18,11,12,10,1,117,13,95,92,0]),([w3,w2,w0,w78,w5,w1,w4],[86,7,5,6,3,2,28,20,89,87,88,90,16,4,14,99,0]),([w3,w68,w2,w0,w5,w1,w4],[86,33,29,16,4,6,5,45,15,8,1,42,95,136,87,0]),([w3,w2,w0,w5,w1,w59],[86,95,16,4,94,32,10,12,5,15,3,88,101,0]),([w7,w3,w2,w49,w0,w1,w4],[111,51,22,11,15,7,8,38,24,93,3,16,10,105,2,108,0]),([w3,w2,w0,w117,w5,w1,w4],[86,96,11,95,28,88,55,15,4,2,5,3,16,97,87,99,101,0])]
noncomputable def stop_G7x7:=[([w37,w3,w2,w0,w5,w1,w4],[85,20,9,1,8,2,3,7,6,15,16,30,31,12,27,4,5,23,33,102,103,101,107,114,0]),([w45,w3,w2,w0,w5,w1,w4],[85,9,5,1,6,2,3,27,7,16,22,31,11,15,12,20,23,4,33,102,103,101,107,99,104,0]),([w7,w3,w2,w0,w27,w1,w4],[122,11,2,22,6,15,27,4,1,3,10,38,46,142,7,21,16,89,85,93,108,95,0]),([w8,w3,w2,w0,w5,w1,w4],[85,5,9,19,1,2,3,15,8,106,96,11,114,4,87,97,0]),([w3,w2,w11,w0,w6,w1,w4],[143,4,6,16,2,5,9,15,8,1,33,19,22,31,109,89,11,10,131,91,121,113,95,0]),([w39,w3,w2,w0,w5,w1,w4],[85,20,9,1,19,2,3,8,4,96,12,106,7,15,87,97,99,104,102,103,0]),([w127,w9,w3,w2,w0,w5,w1,w4],[7,15,1,2,4,8,3,9,11,6,22,37,21,17,35,30,10,31,13,129,102,0]),([w138,w9,w3,w2,w0,w5,w1,w4],[4,3,6,38,8,33,9,11,51,7,124,2,5,12,21,35,36,10,95,92,0]),([w33,w9,w3,w2,w0,w5,w1,w4],[16,4,33,1,2,15,11,8,31,102,103,9,6,5,37,30,46,77,87,0])]
noncomputable def stop_G7x8:=[([w9,w23,w3,w2,w0,w5,w1,w4],[3,8,1,2,15,6,16,11,9,97,5,23,4,28,20,68,19,10,13,87,98,0]),([w3,w2,w0,w6,w5,w1,w28,w4],[3,2,1,38,19,5,9,28,15,86,16,106,17,4,18,11,22,12,31,33,6,91,87,174,94,0]),([w9,w42,w3,w2,w0,w5,w1,w4],[3,6,15,27,9,29,28,4,11,1,96,86,5,12,16,2,25,17,69,35,13]),([w3,w2,w0,w88,w5,w1,w4],[88,2,5,3,1,7,9,30,16,91,119,4,94,87,14,10,99,0]),([w3,w2,w0,w80,w5,w1,w4],[86,11,6,3,2,16,5,4,28,8,95,117,87,36,13,99,0])]
noncomputable def stop_G7x9:=[([w19,w3,w0,w6,w5,w1,w4],[14,6,2,1,9,4,43,5,38,52,22,3,87,86,19,31,85,33,27,7,20,89,88,90,113,0]),([w3,w2,w44,w0,w6,w5,w1,w4],[3,8,1,2,7,9,6,40,87,15,53,86,20,10,13,98,89,181,88,90,0]),([w17,w3,w0,w6,w5,w1,w4],[14,6,1,9,5,16,2,33,43,7,22,52,19,86,85,87,3,26,40,31,27,18,89,88,90,115,0]),([w17,w3,w2,w0,w6,w5,w1,w4],[15,6,1,9,3,7,26,19,8,87,2,86,85,5,21,11,10,13,89,88,90,0]),([w3,w2,w0,w6,w92,w5,w1,w4],[6,2,3,4,1,9,5,7,8,21,17,18,20,14,23,10,86,13,98,89,88,90,118,113,119,117,0]),([w3,w2,w0,w6,w5,w1,w4],[7,15,6,2,1,5,28,31,3,16,87,113,119,117,8,97,19,11,118,98,102,107,0]),([w98,w9,w3,w2,w0,w5,w1,w4],[3,8,1,2,6,7,15,9,53,20,4,5,23,25,21,17,35,10,13,98,97,0]),([w55,w3,w2,w0,w5,w1,w4],[88,15,2,9,1,11,7,37,3,8,4,6,16,91,94,10,87,103,0])]
noncomputable def stop_G7x10:=[([w17,w9,w3,w2,w0,w5,w1,w4],[15,6,1,2,3,9,7,8,19,87,26,98,97,20,21,10,13,0]),([w141,w15,w3,w2,w0,w5,w1,w4],[3,19,26,8,1,16,28,12,85,5,98,4,23,21,2,89,0]),([w3,w2,w0,w27,w6,w5,w1,w4],[19,2,3,4,5,8,1,9,7,86,21,16,18,11,14,28,23,10,13,87,98,118,113,117,89,142,88,90,0]),([w20,w13,w3,w2,w0,w5,w1,w4],[3,6,2,1,41,5,4,12,7,85,89,16,23,11,28,48,35,14,24,13,87,123,137,0]),([w21,w13,w3,w2,w0,w5,w1,w4],[15,1,2,5,12,38,6,3,16,8,22,23,4,19,11,9,85,66,35,24,13,86,138,91,0]),([w9,w3,w2,w0,w5,w1,w4],[7,15,8,1,2,19,3,28,20,4,9,16,87,120,30,31,27,5,11,98,97,103,102,107,101,121,0]),([w33,w3,w2,w0,w6,w5,w1,w4],[16,33,1,4,2,5,8,22,3,31,9,161,6,57,11,14,46,77,88,91,169,86,94,0]),([w3,w2,w49,w0,w6,w5,w1,w4],[4,3,6,16,22,1,5,9,15,51,38,86,18,11,31,138,2,10,8,76,13,93,92,94,0])]
noncomputable def stop_G7x11:=[([w42,w15,w2,w0,w5,w1,w4],[86,96,5,17,3,32,12,28,88,7,4,15,38,101,98,89,0]),([w9,w3,w2,w0,w5,w1,w28,w4],[3,2,1,15,9,11,19,38,30,28,106,97,5,12,17,4,35,31,33,6,91]),([w18,w2,w0,w6,w5,w1,w4],[3,19,1,2,7,5,9,27,28,15,16,4,22,33,130,31,86,116,18,20,89,88,90,0]),([w13,w9,w3,w0,w5,w1,w4],[7,15,8,1,2,19,16,5,20,35,33,32,4,30,22,47,87,3,65,52,27,9,123,0]),([w3,w2,w74,w0,w5,w1,w4],[86,15,12,8,10,1,2,3,4,16,6,29,95,13,87,101,0])]
noncomputable def stop_G7x12:=[([w15,w2,w0,w27,w5,w1,w4],[86,11,15,6,2,5,3,49,21,16,4,7,88,90,40,89,17,98,114,0]),([w18,w3,w2,w0,w6,w5,w1,w4],[3,19,1,2,8,5,9,28,15,4,18,20,23,86,13,87,98,89,88,90,0]),([w3,w2,w43,w0,w5,w1,w4],[7,12,3,19,1,2,31,5,40,27,53,85,22,6,15,33,114,58,97,10,104,103,102,107,101,87,0]),([w15,w3,w12,w2,w0,w5,w1,w4],[15,6,1,3,11,16,26,12,19,2,8,86,96,4,23,20,49,5,28,43,24,13,87,88,0]),([w3,w2,w40,w0,w5,w1,w4],[4,16,12,3,19,1,2,31,20,15,8,85,30,33,87,96,10,97,104,103,102,107,0]),([w20,w3,w12,w2,w0,w5,w1,w4],[3,6,2,1,41,20,4,7,12,11,16,23,48,5,28,43,36,24,13,86,133,134,85,89,88,96,0]),([w21,w3,w12,w2,w0,w5,w1,w4],[15,1,20,12,3,6,16,2,11,23,8,86,94,4,19,66,5,9,18,24,13,136,98,0]),([w48,w3,w12,w2,w0,w5,w1,w4],[3,6,30,12,11,42,33,7,2,4,27,90,92,16,1,17,50,5,9,18,36,24,149,93,88,0])]
noncomputable def stop_G7x13:=[([w9,w15,w3,w2,w0,w5,w1,w4],[15,6,1,2,3,11,16,8,19,28,26,98,97,5,12,4,9,20,21,35,13,87,0]),([w7,w15,w3,w2,w0,w1,w4],[85,5,19,26,27,24,15,3,28,16,22,1,11,122,205,4,21,89,108,93,95,0]),([w7,w20,w3,w2,w0,w1,w4],[85,5,41,1,2,6,7,24,15,20,3,28,22,38,122,27,89,16,71,108,126,93,95,0]),([w9,w48,w3,w2,w0,w5,w1,w4],[3,6,30,9,11,7,2,31,33,4,27,28,92,90,5,12,16,1,17,50,35,36,93,129,0]),([w7,w48,w3,w2,w0,w1,w4],[140,11,8,22,92,3,4,6,24,93,15,10,17,85,126,89,0]),([w10,w3,w2,w0,w6,w5,w4],[16,33,1,4,2,6,22,31,52,28,15,5,19,9,3,27,146,128,119,88,18,30,91,94,0]),([w3,w2,w30,w0,w5,w1,w4],[7,20,3,19,1,2,40,23,15,27,85,30,6,37,33,97,116,25,18,104,103,102,107,101,87,0]),([w17,w3,w2,w30,w0,w5,w1,w4],[3,19,26,23,2,11,7,8,85,20,98,60,63,89,42,116,87,88,86,0]),([w3,w12,w2,w49,w0,w5,w1,w4],[4,6,3,15,11,1,12,38,7,51,8,86,94,23,5,9,18,29,42,2,24,56,13,87,0]),([w84,w3,w2,w0,w6,w5,w1,w4],[4,3,6,2,1,9,5,7,8,21,86,17,18,11,14,12,10,13,117,113,118,119,95,92,0]),([w7,w3,w2,w0,w1,w50,w4],[112,2,24,15,4,22,3,16,1,8,30,28,59,168,105,67,27,108,93,0]),([w46,w3,w2,w0,w5,w1,w4],[88,2,15,5,1,12,4,16,30,6,3,91,8,94,24,87,103,99,0])]
noncomputable def stop_G7x14:=[([w7,w3,w2,w0,w6,w1,w4],[4,6,2,5,27,16,15,1,3,28,10,22,113,19,46,108,9,33,18,11,126,93,85,89,91,95,118,120,0]),([w3,w2,w0,w79,w5,w1,w4],[86,15,12,8,10,1,4,16,3,22,6,117,95,13,87,0]),([w20,w15,w2,w0,w5,w1,w4],[85,20,41,1,12,2,7,19,3,28,16,88,4,5,15,27,90,40,50,114,86,0]),([w15,w48,w2,w0,w5,w1,w4],[90,85,5,3,17,12,7,6,25,4,28,86,183,16,97,94,153]),([w8,w3,w2,w0,w6,w5,w1,w4],[15,6,2,1,5,28,9,3,19,8,4,18,11,12,13,85,87,97,106,96,0]),([w45,w3,w2,w0,w6,w5,w1,w4],[3,6,1,4,2,9,5,7,8,21,17,18,11,14,12,10,13,85,97,113,118,119,117,106,96,0]),([w33,w13,w3,w2,w0,w5,w1,w4],[16,4,33,1,2,5,8,22,3,37,119,12,6,11,14,81,91,169,0])]
noncomputable def stop_G7x15:=[([w13,w17,w3,w0,w5,w1,w4],[14,6,1,2,12,16,5,7,37,33,52,22,87,19,24,3,26,40,27,20,9,85,89,86,123,88,90,0]),([w20,w9,w3,w2,w0,w5,w1,w4],[3,6,2,1,41,20,4,7,28,11,16,9,5,12,68,35,36,13,120,121,89,85,0]),([w21,w9,w3,w2,w0,w5,w1,w4],[15,1,2,20,31,3,6,38,10,11,86,102,4,19,5,12,44,66,35,67,13,124,98,0]),([w13,w3,w2,w0,w27,w5,w1,w4],[19,2,3,8,1,4,5,23,7,89,11,9,49,16,14,12,13,87,142,137,123,138,0])]
noncomputable def stop_G7x16:=[([w15,w3,w2,w43,w0,w5,w1,w4],[3,19,26,5,2,12,16,28,8,98,7,9,21,85,1,89,87,86,88]),([w20,w3,w2,w40,w0,w5,w1,w4],[41,1,6,20,85,12,4,28,7,96,16,9,48,89,87,86,0]),([w106,w3,w0,w5,w1,w4],[86,89,2,87,16,4,10,6,88,11,5,3,90,99,0]),([w9,w3,w2,w0,w6,w5,w1,w4],[7,15,8,1,2,6,4,3,9,87,21,17,10,13,121,120,129,124,0]),([w64,w3,w2,w0,w6,w5,w1,w4],[4,3,6,9,1,38,33,51,8,87,7,15,86,93,22,21,11,10,31,92,94,0]),([w19,w3,w2,w11,w0,w1,w4],[89,2,12,6,1,41,109,11,4,38,9,42,27,132,7,14,29,86,85,88,131,93,95,90,0]),([w17,w3,w2,w11,w0,w1,w4],[89,2,12,6,11,3,1,27,15,42,19,26,16,7,9,144,29,4,109,131,95,85,93,88,0]),([w21,w7,w3,w2,w0,w1,w4],[139,29,1,85,15,5,2,91,24,10,4,3,66,89,93,0]),([w38,w2,w0,w5,w1,w4],[86,91,2,7,32,10,16,23,15,5,94,3,87,0])]
noncomputable def stop_G7x17:=[([w33,w3,w12,w2,w0,w5,w1,w4],[16,33,1,4,2,15,11,8,37,7,94,86,12,6,5,31,57,30,81,87,0]),([w15,w3,w2,w0,w6,w5,w1,w4],[15,6,1,5,16,2,3,28,19,26,8,4,9,21,43,11,12,86,13,85,87,89,88,96,0]),([w20,w3,w2,w0,w6,w5,w1,w4],[3,6,2,1,41,5,4,28,7,86,85,16,9,68,43,11,14,12,13,87,113,118,89,88,96,0]),([w21,w3,w2,w0,w6,w5,w1,w4],[15,1,5,31,38,6,3,10,22,16,2,86,91,4,19,66,18,11,12,13,85,117,94,0]),([w48,w3,w2,w0,w6,w5,w1,w4],[3,6,22,9,4,2,5,31,33,7,28,90,92,16,1,17,50,18,11,14,12,27,119,98,93,88,0]),([w3,w2,w0,w6,w5,w1,w32,w4],[4,3,1,16,5,6,2,31,86,91,57,11,14,22,37,46,78,9,34,8,87,170,94,118,113,117,0]),([w9,w39,w3,w2,w0,w5,w1,w4],[15,6,1,2,41,4,3,9,20,28,11,12,7,35,13,97,98,120,121,0]),([w23,w19,w2,w0,w5,w1,w4],[89,2,6,10,1,116,15,41,88,40,25,42,7,4,38,29,3,27,98,154,0]),([w3,w12,w2,w0,w27,w5,w1,w4],[19,2,15,4,11,8,1,7,23,3,20,49,16,5,9,18,12,13,86,88,90,134,133,136,0]),([w13,w3,w2,w49,w0,w5,w1,w4],[4,3,6,16,22,1,8,15,5,12,51,38,11,117,35,42,2,24,56,13,92,93]),([w37,w9,w3,w2,w0,w5,w1,w4],[15,6,1,2,3,7,8,19,9,26,20,4,12,25,21,35,10,13,97,98,0])]
noncomputable def stop_G7x18:=[([w9,w64,w3,w2,w0,w5,w1,w4],[7,3,6,38,9,1,8,33,51,11,87,93,92,4,5,29,21,36,10,31,0]),([w7,w9,w3,w2,w0,w1,w4],[4,6,1,27,16,15,2,3,11,28,30,120,10,19,46,108,105,9,33,5,47,85,89,91,93,121,113,0]),([w7,w64,w3,w2,w0,w1,w4],[105,38,33,16,51,5,11,8,93,15,24,10,2,111,92,0]),([w9,w3,w2,w0,w5,w1,w32,w4],[7,3,1,2,11,6,4,31,15,30,16,5,37,46,78,9,34,8,149,88,121,120,124,0]),([w9,w3,w2,w0,w5,w1,w178,w4],[7,3,1,2,4,9,15,19,11,30,31,45,22,37,21,6,35,10,34,8,129,88])]
noncomputable def stop_G7x19:=[([w8,w2,w0,w6,w5,w1,w4],[15,6,2,1,7,5,28,31,33,16,27,4,22,9,3,19,115,114,18,25,110,106,96,97,0]),([w13,w3,w2,w11,w0,w1,w4],[4,16,6,2,1,27,5,3,12,15,37,109,33,19,22,137,11,9,35,24,105,89,118,91,93,108,0]),([w7,w3,w2,w0,w1,w32,w4],[112,11,4,26,1,5,79,15,16,3,46,126,29,105,7,8,93,108,0]),([w47,w9,w3,w2,w0,w5,w1,w4],[4,16,3,6,27,29,2,11,9,136,31,1,5,35,36,10,75,13,26,92,120,121,93]),([w52,w9,w3,w2,w0,w5,w1,w4],[4,3,61,9,29,15,6,28,11,8,1,107,90,27,2,5,12,17,35,13,70])]
noncomputable def stop_G7x20:=[([w3,w2,w0,w31,w5,w1,w4],[4,16,5,3,19,1,2,27,23,11,15,85,22,37,33,97,104,87,103,102,107,101,99,0]),([w17,w3,w2,w0,w31,w5,w1,w4],[3,19,26,8,23,7,11,2,85,4,5,98,60,63,42,89,87,86,90,0]),([w63,w3,w2,w0,w5,w1,w4],[85,23,19,1,11,2,3,7,8,96,87,106,18,97,0]),([w67,w3,w2,w0,w5,w1,w4],[85,23,5,19,1,2,3,8,16,96,87,106,11,97,101,107,0]),([w52,w7,w3,w2,w0,w1,w4],[140,92,61,5,91,29,3,24,10,15,4,16,93,100]),([w13,w3,w2,w0,w5,w1,w28,w4],[3,2,1,38,19,40,41,5,12,15,23,11,9,91,17,4,35,24,33,6,106,174,87,0]),([w9,w3,w2,w162,w0,w5,w1,w4],[7,6,3,27,15,16,11,9,124,4,5,12,35,1,10,13,86]),([w7,w47,w3,w2,w0,w1,w4],[105,16,29,5,27,6,7,15,93,3,24,10,4,1,111,108,0]),([w23,w3,w12,w2,w0,w5,w1,w4],[3,8,1,2,15,11,6,16,23,86,4,12,20,48,19,5,9,18,13,87,88,90,0]),([w42,w3,w12,w2,w0,w5,w1,w4],[3,6,15,12,29,27,4,1,11,55,86,96,16,2,25,23,17,69,5,9,18,24,13,88]),([w9,w3,w0,w6,w5,w1,w4],[7,15,8,1,2,11,5,28,19,30,33,9,16,4,22,87,32,3,31,52,27,115,0]),([w3,w2,w0,w58,w5,w1,w4],[86,15,11,8,1,2,5,4,16,6,95,42,3,13,87,101,99,0])]
noncomputable def stop_G7x21:=[([w13,w23,w3,w2,w0,w5,w1,w4],[3,8,1,2,6,16,5,15,23,116,11,9,4,12,48,19,13,159,89,0]),([w13,w42,w3,w2,w0,w5,w1,w4],[3,6,27,4,1,5,12,15,26,55,87,11,9,16,2,7,23,17,69,35,24,13,96,97,93,92,0]),([w18,w2,w0,w5,w1,w4],[86,89,2,6,15,10,7,23,16,20,5,3,88,90,116,87,0]),([w9,w3,w2,w0,w5,w1,w50,w4],[7,3,2,1,4,9,15,8,87,88,22,103,21,17,11,10,31,13,0]),([w3,w2,w73,w0,w5,w1,w4],[88,15,2,9,37,4,5,16,1,33,119,26,91,94,38,10,87,0]),([w3,w12,w2,w0,w5,w1,w28,w4],[3,2,1,16,19,15,23,11,30,24,86,106,17,4,5,9,18,41,33,6,94]),([w3,w12,w2,w11,w0,w1,w4],[4,6,2,16,1,15,109,27,20,12,37,33,134,7,19,59,30,11,3,5,9,24,93,95,89,121,91,131,108,0]),([w3,w2,w0,w6,w5,w1,w81,w4],[4,2,3,6,1,9,5,7,8,21,17,18,30,14,37,10,13,88,119,91,94,118,113,117,0]),([w3,w2,w0,w14,w6,w5,w1],[4,15,6,16,2,1,5,28,31,33,27,22,9,86,3,19,179,165,18,11,117,95,0])]
noncomputable def stop_G7x22:=[([w3,w2,w0,w36,w5,w1],[90,95,32,4,6,3,12,10,88,5,7,15,97,101,103,0]),([w16,w3,w2,w0,w6,w1,w4],[4,6,2,16,1,15,5,10,33,31,8,22,113,28,19,108,100,155,3,118,18,32,92,120,0]),([w71,w3,w2,w0,w5,w1,w4],[86,15,6,9,7,2,23,3,89,4,88,90,16,11,10,87,98,0]),([w3,w26,w0,w5,w1,w4],[86,14,89,6,2,11,5,7,10,16,23,3,88,90,0]),([w3,w2,w26,w0,w5,w1,w4],[86,15,6,23,10,7,2,3,40,89,88,90,116,87,98,0]),([w54,w3,w2,w0,w5,w1,w4],[100,86,91,23,7,9,94,11,106,87,99,0]),([w3,w2,w75,w0,w5,w1,w4],[86,96,12,3,10,95,16,88,29,15,87,97,0])]
noncomputable def stop_G7x23:=[([w20,w3,w2,w0,w69,w1,w4],[85,20,41,1,12,3,2,6,7,28,15,38,122,96,5,40,48,89,207,0]),([w3,w2,w0,w6,w5,w1,w50,w4],[7,2,15,1,9,8,4,3,87,86,91,21,17,30,5,10,31,13,168,94,0]),([w47,w3,w2,w0,w6,w5,w1,w4],[4,3,6,16,27,5,2,9,86,93,31,1,18,11,14,22,12,10,75,13,26,87,113,118,92,94,0]),([w52,w3,w2,w0,w6,w5,w1,w4],[4,3,74,9,6,1,61,28,15,5,8,90,92,27,2,17,18,11,12,13,70,125,93,102]),([w17,w3,w2,w0,w5,w1,w4],[12,19,26,3,98,11,10,197,8,189,97,198,23,1,4,87,194,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BL stop_G7x3) (BL stop_G7x4))) (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BN (BN (BL stop_G7x7) (BN (BL stop_G7x8) (BL stop_G7x9))) (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BL stop_G7x12))))) (BN (BN (BN (BN (BL stop_G7x13) (BL stop_G7x14)) (BN (BL stop_G7x15) (BL stop_G7x16))) (BN (BL stop_G7x17) (BL stop_G7x18))) (BN (BN (BL stop_G7x19) (BL stop_G7x20)) (BN (BN (BL stop_G7x21) (BL stop_G7x22)) (BL stop_G7x23)))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LL stop_B stop_W stop_I6 stop_C7x2)) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11)) (LL stop_B stop_W stop_I6 stop_C7x12))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LL stop_B stop_W stop_I6 stop_C7x14)) (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LL stop_B stop_W stop_I6 stop_C7x16))) (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x19) (LL stop_B stop_W stop_I6 stop_C7x20)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LL stop_B stop_W stop_I6 stop_C7x22)) (LL stop_B stop_W stop_I6 stop_C7x23)))))
noncomputable def stop_G8x0:=[([w9,w3,w2,w0,w5,w1,w4],[7,15,8,1,2,19,33,28,11,4,9,124,120,87,121,16,30,129,3,31,5,35,97,102,107,0]),([w64,w3,w2,w0,w5,w1,w4],[86,93,4,8,32,51,42,15,16,10,38,5,87,13,99,0]),([w15,w3,w2,w0,w5,w1,w4],[11,3,19,1,90,2,8,16,12,15,85,5,88,26,28,86,40,89,4,21,13,87,99,153,96,0]),([w20,w3,w2,w0,w5,w1,w4],[11,41,2,1,3,86,6,4,96,12,38,28,20,88,85,15,7,5,89,16,99,48,13,87,101,104,0]),([w21,w3,w2,w0,w5,w1,w4],[86,91,2,32,15,12,10,38,16,5,94,103,3,97,101,88,0]),([w48,w3,w2,w0,w5,w1,w4],[90,11,12,6,93,3,4,8,10,107,5,15,7,17,13,103,97,0]),([w3,w2,w0,w5,w1,w50,w4],[88,12,2,15,91,94,4,10,3,16,1,103,30,22,87,0]),([w7,w3,w2,w0,w1,w4],[7,5,6,2,16,99,1,24,46,15,11,22,3,93,8,126,4,19,102,0]),([w47,w3,w2,w0,w5,w1,w4],[86,93,4,6,16,29,27,15,5,10,12,3,1,13,87,99,0]),([w52,w3,w2,w0,w5,w1,w4],[90,12,11,93,4,3,88,16,10,61,5,15,107,103,0]),([w3,w2,w0,w6,w5,w1,w4],[4,15,6,2,16,1,5,28,31,33,113,117,8,87,118,119,9,3,19,22,18,11,97,102,107,104,99,103,101,0]),([w3,w2,w0,w5,w1,w32,w4],[88,11,15,2,91,94,4,5,16,1,46,103,37,3,8,87,104,99,101,0])]
noncomputable def stop_G8x1:=[([w13,w3,w2,w0,w5,w1,w4],[87,16,8,1,15,4,2,12,37,5,33,123,19,138,137,3,161,11,9,35,22,24,97,99,104,102,107,0]),([w94,w3,w2,w0,w5,w1,w4],[88,45,15,9,87,7,91,94,16,103,8,22,30,10,1,0]),([w3,w2,w0,w5,w1,w28,w4],[86,91,2,32,12,15,10,38,16,94,5,103,3,6,97,87,0]),([w3,w12,w2,w0,w5,w1,w4],[87,7,15,59,45,1,12,16,37,20,33,133,136,134,3,149,19,8,11,5,9,18,30,24,97,102,107,0]),([w3,w114,w2,w0,w5,w1,w4],[86,93,4,6,16,31,27,87,3,1,5,11,36,10,13,101,99,0]),([w23,w3,w2,w0,w5,w1,w4],[86,89,2,6,15,32,5,16,10,88,23,90,4,12,48,3,87,0]),([w42,w3,w2,w0,w5,w1,w4],[86,93,28,27,29,15,4,12,88,5,3,107,2,7,87,97,0]),([w3,w2,w11,w0,w1,w4],[93,4,11,12,6,16,112,15,8,2,3,5,9,1,105,34,89,99,102,0])]
noncomputable def stop_G8x2:=[([w3,w2,w0,w27,w5,w1,w4],[86,89,32,8,2,15,6,5,4,10,23,90,7,21,16,3,12,88,87,104,99,101,0]),([w33,w3,w2,w0,w5,w1,w4],[88,2,15,5,91,4,94,32,16,1,46,103,37,6,3,87,0]),([w3,w2,w49,w0,w5,w1,w4],[86,93,4,8,22,15,32,51,16,10,38,12,3,2,13,87,0]),([w19,w3,w2,w0,w5,w1,w4],[87,9,41,1,15,2,90,4,38,85,11,88,6,86,27,7,25,12,89,10,13,99,104,0]),([w3,w2,w44,w0,w5,w1,w4],[86,89,2,6,12,15,10,7,20,5,3,88,87,90,25,16,11,104,99,0]),([w17,w3,w2,w0,w5,w1,w4],[12,3,19,1,90,27,2,7,15,85,40,11,88,23,26,10,87,86,89,60,13,99,0]),([w65,w3,w2,w0,w5,w1,w4],[86,28,89,8,45,87,15,88,7,11,60,4,5,20,90,0])]
noncomputable def stop_D8:=(BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2)))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2)))
noncomputable def stop_G9x0:=[([w3,w2,w0,w5,w1,w4],[4,16,11,12,15,6,2,1,22,31,33,99,8,101,104,103,3,19,10,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (17859010595622200195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 329440597867109911040479559504459965315
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨2, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨2, by omega⟩ ⟨18, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨18, by omega⟩ ⟨51, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨2, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨18, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨51, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [12]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_128837__k12

theorem PEqualNP.Outside.V_meta_128837__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17859010595622200195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17859010595622200195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128837__k12.Main.upper, PEqualNP.Outside.V_meta_128837__k12.LB.lower⟩
