import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127225__k12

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
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xffff0000ffff0000ffff0000ffff0000
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xffffffff00000000ffffffff00000000
def w5:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w6:=0xffccffccffccffccffccffccffccffcc
def w7:=0xffccffcc00000000ffccffcc00000000
def w8:=0xffcc0000ffcc0000ffcc0000ffcc
def w9:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w10:=0x44444444444444444444444444444444
def w11:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w12:=0xffccffcc00000000ffccffcc
def w13:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w14:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w15:=0x33303330333033303330333033303330
def w16:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w17:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w18:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w19:=0x55445544554455445544554455445544
def w20:=0xff00ffccff00ffccff00ffccff00ffcc
def w21:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w22:=0x30303030303030303030303030303030
def w23:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w24:=0xfffc0000fffc0000fffc0000fffc
def w25:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w26:=0xcccc0000cccc0000cccc0000cccc
def w27:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w28:=0xff00ff0000000000ff00ff00000000
def w29:=0xfffcfffc00000000fffcfffc00000000
def w30:=0x88888888888888888888888888888888
def w31:=0xfafafafafafafafafafafafafafafafa
def w32:=0x300030003000300030003000300030
def w33:=0xf000f000f000f000f000f000f000f0
def w34:=0xffffccccffffccccffffccccffffcccc
def w35:=0xcfcfcfcfcccccccccfcfcfcfcccccccc
def w36:=0xf0f00000f0f00000f0f00000f0f0
def w37:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w38:=0xffff000000000000ffff00000000
def w39:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w40:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w41:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w42:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w43:=0xf0f0f0f000000000f0f0f0f00000000
def w44:=0x33003300330033003300330033003300
def w45:=0x55545554555455545554555455545554
def w46:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w47:=0xff00ffcc00000000ff00ffcc00000000
def w48:=0x5544000055440000554400005544
def w49:=0x54545454545454545454545454545454
def w50:=0xffccfffcffccfffcffccfffcffccfffc
def w51:=0xffff4444ffff4444ffff4444ffff4444
def w52:=0xffffcccc00000000ffffcccc00000000
def w53:=0xfffcfffc00000000fffcfffc
def w54:=0xf0f00000f0f00000f0f00000f0f0000
def w55:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w56:=0xcccc8888cccc8888cccc8888cccc8888
def w57:=0xfafa0000fafa0000fafa0000fafa
def w58:=0x300030fffcfffc00300030fffcfffc
def w59:=0x330033000000000033003300000000
def w60:=0x30fffc0030fffc0030fffc0030fffc
def w61:=0xff00aa00ff00aa00ff00aa00ff00aa
def w62:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w63:=0x33333333000000003333333300000000
def w64:=0x50505050505050505050505050505050
def w65:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w66:=0xbb88bb88bb88bb88bb88bb88bb88bb88
def w67:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w68:=0xffcc0f0cffcc0f0cffcc0f0cffcc0f0c
def w69:=0xffccaa88ffccaa88ffccaa88ffccaa88
def w70:=0xffff0030ffff0030ffff0030ffff0030
def w71:=0xfffffafafffffafafffffafafffffafa
def w72:=0xffffcccc00000000ffffcccc
def w73:=0x4444000044440000444400004444
def w74:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w75:=0x3f0c3f0c3f0c3f0c3f0c3f0c3f0c3f0c
def w76:=0x3f3c3f3c3f3c3f3c3f3c3f3c3f3c3f3c
def w77:=0x55554444555544445555444455554444
def w78:=0xcccccccc00000000cccccccc00000000
def w79:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w80:=0xf3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0
def w81:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w82:=0xff00fffcff00fffcff00fffcff00fffc
def w83:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w84:=0xffff8888ffff8888ffff8888ffff8888
def w85:=0xaaaa0000aaaa0000aaaa0000aaaa
def w86:=0xc000c000c000c000c000c000c000c
def w87:=0xee00ee00ee00ee00ee00ee00ee00ee
def w88:=0x33003330330033303300333033003330
def w89:=0xbbb8bbb8bbb8bbb8bbb8bbb8bbb8bbb8
def w90:=0xc0c0c0c0ccccccccc0c0c0c0cccccccc
def w91:=0xf0f00000f0f00000f0f00000f0f00000
def w92:=0xf0f0f0f000000000f0f0f0f000000000
def w93:=0xf0f0fffcf0f0fffcf0f0fffcf0f0fffc
def w94:=0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w95:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w96:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w97:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w98:=0xffccffccff00ff00ffccffccff00ff00
def w99:=0xfffc0000fffc0000fffc0000fffc0000
def w100:=0xfffcfffcf0f0f0f0fffcfffcf0f0f0f0
def w101:=0xffff5544ffff5544ffff5544ffff5544
def w102:=0xffffffccffffffccffffffccffffffcc
def w103:=0xff00ffcc00000000ff00ffcc
def w104:=0xfcfc0000fcfc0000fcfc0000fcfc
def w105:=0x300030f0f0f0f000300030f0f0f0f0
def w106:=0xff000000ff000000ff000000ff0000
def w107:=0x3030303000000000303030300000000
def w108:=0xcfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc
def w109:=0xf000f0c0f000f0c0f000f0c0f000f0c
def w110:=0xf3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c
def w111:=0x30f030f030f030f030f030f030f030f0
def w112:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w113:=0x45454545444444444545454544444444
def w114:=0x4f4f4f4f444444444f4f4f4f44444444
def w115:=0x55005544550055445500554455005544
def w116:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w117:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w118:=0xbbbabbbabbbabbbabbbabbbabbbabbba
def w119:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w120:=0xf0c0f0c0ffccffccf0c0f0c0ffccffcc
def w121:=0xf0f00030f0f00030f0f00030f0f00030
def w122:=0xf0f03030f0f03030f0f03030f0f03030
def w123:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w124:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w125:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w126:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w127:=0xfcfcfcfc00000000fcfcfcfc00000000
def w128:=0xfcfcfcfcccccccccfcfcfcfccccccccc
def w129:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w130:=0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w131:=0xffccffccccccccccffccffcccccccccc
def w132:=0xffcfffcf00000000ffcfffcf00000000
def w133:=0xffcfffcfffccffccffcfffcfffccffcc
def w134:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w135:=0xfff0fffcfff0fffcfff0fffcfff0fffc
def w136:=0xffff003300000000ffff003300000000
def w137:=0xffff5050ffff5050ffff5050ffff5050
def w138:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w139:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w140:=0xff00fffc00000000ff00fffc
def w141:=0xffccfffc00000000ffccfffc
def w142:=0xc0c00000c0c00000c0c00000c0c
def w143:=0x5050000050500000505000005050
def w144:=0xffcc0000cccc0000ffcc0000cccc
def w145:=0x330030003300300033003000330030
def w146:=0xf0003000f0003000f0003000f00030
def w147:=0xf300f30000000000f300f300000000
def w148:=0xff008800ff008800ff008800ff0088
def w149:=0xc0c0c0ccccccccc0c0c0c0ccccccccc
def w150:=0xc3c0c3c0c3c0c3c0c3c0c3c0c3c0c3c
def w151:=0xf000f000f000f000f000f000f000f00
def w152:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w153:=0xf0c0f0cffccffcc0f0c0f0cffccffcc
def w154:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w155:=0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c
def w156:=0x22222222222222222222222222222222
def w157:=0x33223322332233223322332233223322
def w158:=0x33333030333330303333303033333030
def w159:=0x333c333c333c333c333c333c333c333c
def w160:=0x33ff22aa33ff22aa33ff22aa33ff22aa
def w161:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w162:=0x50505454505054545050545450505454
def w163:=0x55505550555055505550555055505550
def w164:=0x55550000555500005555000055550000
def w165:=0x55555050555550505555505055555050
def w166:=0x55555500555555005555550055555500
def w167:=0x5f4f5f4f554455445f4f5f4f55445544
def w168:=0x70707070707070707070707070707070
def w169:=0x72727272727272727272727272727272
def w170:=0x8c8c88888c8c88888c8c88888c8c8888
def w171:=0x8f8f88888f8f88888f8f88888f8f8888
def w172:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w173:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w174:=0xaf00aa00af00aa00af00aa00af00aa00
def w175:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w176:=0xb8b8b8b8b8b8b8b8b8b8b8b8b8b8b8b8
def w177:=0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w178:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w179:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w180:=0xcececececececececececececececece
def w181:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w182:=0xf000f000f000f000f000f000f000f000
def w183:=0xf000f0c0f000f0c0f000f0c0f000f0c0
def w184:=0xf030f030f030f030f030f030f030f030
def w185:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w186:=0xf0f3f0f3f0f0f0f0f0f3f0f3f0f0f0f0
def w187:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w188:=0xf300f300f300f300f300f300f300f300
def w189:=0xf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0
def w190:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w191:=0xfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0c
def w192:=0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w193:=0xff00ff0cff00ff0cff00ff0cff00ff0c
def w194:=0xff00fffc00000000ff00fffc00000000
def w195:=0xff0cff0c00000000ff0cff0c00000000
def w196:=0xff0cff0cffccffccff0cff0cffccffcc
def w197:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w198:=0xffc0ffc0ffccffccffc0ffc0ffccffcc
def w199:=0xffccff0cffccff0cffccff0cffccff0c
def w200:=0xffccffc0ffccffc0ffccffc0ffccffc0
def w201:=0xffccfffc00000000ffccfffc00000000
def w202:=0xfffc0030fffc0030fffc0030fffc0030
def w203:=0xfffcfffc00300030fffcfffc00300030
def w204:=0xfffcfffcffccffccfffcfffcffccffcc
def w205:=0xffff0030fffff0f0ffff0030fffff0f0
def w206:=0xffff0033ffff0000ffff0033ffff0000
def w207:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w208:=0xffff3030ffff3030ffff3030ffff3030
def w209:=0xffff5454ffff5454ffff5454ffff5454
def w210:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w211:=0xfffffcfc00000000fffffcfc00000000
def w212:=0xffffff00ffffff00ffffff00ffffff00
def w213:=0xffffffcc00000000ffffffcc00000000
def s1_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,7,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w180,w0],[1,3]),([w1,w187],[1,3,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w74,w1,w0],[2,3,1,5,0]),([w1,w0,w31],[2,3,4]),([w1,w67,w0],[4,5,2]),([w156,w1,w0],[4,5,3,1,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w3,w1,w0],[1,2,6,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w181,w0],[1,2]),([w3,w175],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w3,w27,w0],[1,2,3,4,6,0]),([w22,w3,w0],[1,5,3]),([w3,w67,w0],[3,4,1]),([w10,w3,w0],[3,4,7,2,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w3,w1,w0],[1,2,4,6,8,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w3,w1,w0],[1,2,4,3])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x25e025e025e025e025e025e025e025e
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (0,[(1,0,2)]))))
def s4_t : Tabs := (4,16,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (2,0)) (RL (1,0))) (RN (RL (4,0)) (RL (9,8)))) (RN (RN (RL (3,11)) (RL (9,5))) (RN (RL (1,5)) (RL (9,13))))) (RN (RN (RN (RL (9,11)) (RL (6,5))) (RN (RL (4,5)) (RL (6,10)))) (RN (RN (RL (2,10)) (RL (4,8))) (RN (RL (3,5)) (RL (4,12)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w74,w3,w11,w5],[2,1,4,3,17]),([w39,w3,w0,w11],[9,10,15,17,18,19])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w3,w0,w11,w5],[10,13,4,8,1,2,3,17,14,18,20,0]),([w74,w3,w1,w0,w5],[2,4,1,3,5,7,6,12,17,0]),([w3,w1,w0,w31,w5],[1,3,2,4,7,6,8,5,11,17])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0:=[([w3,w1,w0,w5],[9,1,5,4,18,19,6,2,7,3,16,8,17,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0x3ee03ee03ee03ee03ee03ee03ee03ee
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s2_B s2_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w3,w1,w0,w5],[1])]
noncomputable def s5_D4:=(BL s5_G4x0)
theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0x2e002e002e002e002e002e002e002e
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,8,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (5,4)) (RL (5,9)))) (RN (RN (RL (2,0)) (RL (1,9))) (RN (RL (2,10)) (RL (2,6))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w3,w1,w0,w5],[1,2,4,5,3,6,7,8])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 5 (rfl)
def s7_T : Nat := 0xf72fa000f72fa000f72fa000f72fa
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,6,[2,0,4,3]),(0xcc00cc00cc00cc00cc00cc00cc00cc,4,[0,2,4]),(0x11111111111111111111111111111111,4,[2,3,4]),(0x330033003300330033003300330033,4,[0,2,4]),(0x33333333333333333333333333333333,5,[0,2,3,4]),(0x3030303030303030303030303030303,3,[0,4,3]),(0xcccc0000cccc0000cccc0000cccc,3,[2,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[2,0,1,4]),(0xff000000ff000000ff000000ff00,3,[2,0,1])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s7_B s4_B s4_L rfl,mkSlice (w:=2) s7_B s1_B s1_L rfl,mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSlice (w:=0) s7_B s1_B s1_L rfl,mkSlice (w:=0) s7_B s5_B s5_L rfl,mkSlice (w:=0) s7_B s3_B s3_L rfl,mkSlice (w:=2) s7_B s3_B s3_L rfl,mkSlice (w:=8) s7_B s6_B s6_L rfl,mkSlice (w:=8) s7_B s3_B s3_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (3,[(1,0,1)]))) (RN (RL (0,[])) (RL (0,[(2,0,2)])))) (RN (RN (RL (1,[])) (RL (0,[(2,0,1)]))) (RL (2,[(3,1,2)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,2),(3,3,4)]))) (RL (3,[(1,0,2)]))) (RN (RN (RL (3,[])) (RL (0,[(2,1,2)]))) (RL (2,[(1,0,1)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (2,[(0,1,2)]))) (RL (0,[(1,1,2)]))) (RN (RN (RL (7,[])) (RL (0,[(1,1,2),(2,0,2)]))) (RL (4,[])))) (RN (RN (RN (RL (8,[])) (RL (0,[(1,0,1)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (1,[(1,0,2)])) (RL (1,[(2,0,2)]))) (RL (0,[(1,0,2)]))))))
def s7_t : Tabs := (25,44,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RN (RL (9,11)) (RL (19,25))) (RL (7,11))) (RN (RN (RL (5,20)) (RL (1,21))) (RL (13,25)))) (RN (RN (RN (RL (13,15)) (RL (5,0))) (RL (4,2))) (RN (RL (17,20)) (RL (14,28))))) (RN (RN (RN (RN (RL (14,15)) (RL (4,0))) (RL (9,25))) (RN (RN (RL (12,8)) (RL (18,20))) (RL (17,24)))) (RN (RN (RN (RL (7,15)) (RL (14,11))) (RL (16,2))) (RN (RL (9,24)) (RL (16,20)))))) (RN (RN (RN (RN (RN (RL (3,11)) (RL (12,10))) (RL (16,0))) (RN (RN (RL (4,20)) (RL (14,24))) (RL (12,28)))) (RN (RN (RN (RL (19,23)) (RL (17,11))) (RL (6,20))) (RN (RL (16,24)) (RL (5,21))))) (RN (RN (RN (RN (RL (7,21)) (RL (16,8))) (RL (3,2))) (RN (RN (RL (18,24)) (RL (16,10))) (RL (19,21)))) (RN (RN (RN (RL (1,0)) (RL (18,26))) (RL (13,11))) (RN (RL (9,8)) (RL (19,20))))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w57,w0,w5,w84],[4,16,2,32,1,17,5,44]),([w57,w54,w30,w5],[1,2,12,42,20,8,6,32])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w57,w1,w0,w5,w18],[9,2,1,3,13,15,24,12,23,17,39,36,47]),([w61,w56,w0,w2,w18],[21,13,1,7,9,24,4,3,29,45,51]),([w0,w5,w18,w138],[21,38,3,1,32,52,5,48,46,45]),([w170,w65,w0,w5,w2],[21,2,22,6,15,1,12,4,16,17,53,51]),([w160,w0,w5,w2,w18],[21,12,32,5,4,45,34,15,3,52]),([w56,w0,w5,w2,w71],[2,1,22,13,15,24,12,4,20,17,21,16,23,51]),([w171,w3,w0,w5,w2],[21,1,8,2,6,22,16,9,17,38,49,58]),([w30,w65,w0,w5,w2],[21,12,22,6,2,16,1,4,17,47,45,49]),([w3,w1,w31,w134,w2],[1,2,14,25,18,46,3,23,47])]
noncomputable def s7_G4x1:=[([w148,w3,w0,w2,w84],[28,21,8,2,4,57,1,49]),([w174,w65,w1,w0,w2],[1,15,11,6,2,27,8,17,36,4,50,49]),([w30,w0,w5,w2,w71],[12,7,1,22,5,4,20,42,13,21,16,23,49]),([w61,w30,w0,w2,w18],[21,13,1,7,9,24,4,3,29,45,49]),([w1,w0,w81,w2,w71],[1,2,9,15,5,7,12,4,11,16,36,51,49]),([w1,w0,w5,w137,w18],[1,2,20,13,10,9,24,12,17,16,47,45,48]),([w169,w0,w31,w5,w2],[2,22,23,1,12,7,45,33])]
noncomputable def s7_G4x2:=[([w54,w30,w31,w5,w2],[12,2,6,22,1,8,20,4,45,46,0]),([w62,w56,w0,w5,w2],[2,5,22,15,1,13,16,21,12,4,34,51]),([w3,w40,w0,w124,w2],[8,1,4,3,5,22,29,47,28,46]),([w57,w30,w0,w5,w2],[1,2,13,12,16,23,20,22,24,17,45,0]),([w62,w30,w0,w5,w2],[2,5,22,15,1,13,16,21,12,4,34,49]),([w62,w1,w0,w81,w2],[15,5,9,2,1,7,13,12,4]),([w0,w31,w5,w2,w84],[2,32,8,4,5,21,17,46,16,20,38,56,0]),([w57,w54,w3,w1,w5],[14,2,3,1,6,25,13,28,47,46,0])]
noncomputable def s7_D4:=(BN (BN (BL s7_G4x0) (BL s7_G4x1)) (BL s7_G4x2))
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C4x1 : K true s7_T s7_t 3 s7_D3 s7_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C4x2 : K true s7_T s7_t 3 s7_D3 s7_G4x2 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LN (LN (LL s7_B s7_W s7_I3 s7_C4x0) (LL s7_B s7_W s7_I3 s7_C4x1)) (LL s7_B s7_W s7_I3 s7_C4x2))
noncomputable def s7_G5x0:=[([w3,w1,w31,w5,w16,w2],[1,18,25,3,11,6,17,61,4,46,59,49]),([w33,w3,w1,w31,w5,w2],[1,10,3,14,2,18,6,46,35,17,9,4,45,49]),([w3,w1,w91,w31,w5,w2],[1,14,2,3,25,18,6,46,23,31,10,45,47,0]),([w64,w3,w1,w5,w16,w2],[10,1,20,17,16,25,6,3,35,46,4,18,51,49,50]),([w1,w0,w125,w5,w2],[46,48,13,2,14,5,11,9,18,47,4]),([w3,w1,w0,w125,w5,w2],[11,6,14,2,18,47,46,9,4,48,45])]
noncomputable def s7_G5x1:=[([w30,w0,w31,w5,w2],[61,2,22,23,12,1,13,16,46,24,20,4,17,45,0]),([w54,w30,w3,w0,w5,w2],[12,2,21,1,22,47,46,6,24,4,9,17,45,0]),([w85,w1,w0,w5,w2,w25],[1,2,27,3,8,5,10,7,9,22,13,18,47]),([w3,w173,w1,w0,w5,w2],[1,14,7,19,6,18,3,46,5,4,30,53,45]),([w65,w1,w0,w5,w2],[47,11,6,1,3,15,2,10,7,48,45,5,12,4,49,0]),([w3,w65,w1,w0,w5,w2],[1,11,6,2,10,14,47,15,4,45,48,49,0]),([w154,w3,w1,w0,w5,w2],[16,10,5,7,14,3,19,1,4,50]),([w56,w0,w5,w2,w18],[55,34,13,2,5,15,16,1,9,27,54,45,7,0])]
noncomputable def s7_G5x2:=[([w26,w0,w5,w2,w18],[55,11,32,2,3,47,15,45,4,7,9,46,48]),([w64,w1,w0,w5,w2,w18],[2,1,20,15,6,45,30,47,3,4,17,37,16,48,52,0]),([w1,w0,w5,w2,w18,w71],[1,2,13,9,3,15,24,12,4,17,39,11,10,52,45,48,46,0]),([w61,w3,w1,w0,w2],[57,6,7,48,16,3,30,1,5,4,19,46])]
noncomputable def s7_G5x3:=[([w36,w1,w0,w5,w2,w18],[2,1,3,8,7,5,15,27,9,13,18,47,66]),([w117,w1,w0,w5,w2],[55,11,13,47,3,26,48,33,4,19,46]),([w3,w117,w1,w0,w5,w2],[11,6,26,55,48,47,33,4]),([w3,w1,w0,w5,w2,w71],[1,2,3,6,10,14,13,9,8,5,4,17,25,11,18,49,58,50,0]),([w61,w1,w0,w2,w18],[1,13,11,7,9,63,15,16,48,3,2,5,26,52,45,57,0]),([w1,w0,w31,w5,w2,w18],[1,2,3,9,13,14,45,24,47,4,17,25,46,56,0]),([w3,w1,w0,w197,w2],[59,6,48,20,46,14,15,4,47]),([w143,w1,w0,w5,w2,w18],[2,1,13,9,20,15,16,11,3,24,12,4,17,37,18,52,45,48,0])]
noncomputable def s7_G5x4:=[([w40,w0,w5,w2,w18],[52,3,21,32,5,12,15,48,1,4,45,46,47,0]),([w116,w1,w0,w5,w2],[56,48,9,1,18,11,2,46,50]),([w3,w116,w1,w0,w5,w2],[1,11,18,2,56,10,46,50,9,48]),([w30,w0,w5,w2,w18],[55,34,13,2,5,15,16,1,9,12,45,4,20,7,54,47,0]),([w1,w0,w81,w2,w18],[52,13,11,1,7,15,8,9,2,5,36,45,55,48,62,0]),([w3,w1,w0,w81,w2,w18],[1,11,6,2,62,52,19,17,48,55])]
noncomputable def s7_G5x5:=[([w163,w3,w1,w0,w5,w2],[10,6,11,2,19,8,20,48,45,33,4,53]),([w165,w3,w1,w0,w5,w2],[6,2,19,1,10,31,8,3,20,16,12,4,17,49,58,50]),([w166,w3,w1,w0,w5,w2],[11,6,19,2,14,26,8,20,4,58,53,48]),([w61,w3,w1,w0,w2,w18],[1,11,6,7,57,63,48,49,0])]
noncomputable def s7_G5x6:=[([w54,w3,w1,w31,w5,w2],[14,2,1,6,10,3,45,9,21,4,46,47,0]),([w3,w1,w0,w124,w5,w2],[8,10,3,1,2,5,7,47,9,4,6,50,46,0]),([w54,w64,w3,w1,w5,w2],[14,1,2,10,20,11,6,30,31,46,3,21,35,4,45]),([w106,w3,w40,w0,w2],[57,28,47,1,33,3,8,5,19,40,29,26,49,0]),([w1,w185,w0,w5,w2,w18],[5,2,9,15,1,7,20,16,12,4,13,3,39,11,18]),([w26,w3,w0,w5,w2,w25],[3,12,8,1,5,10,28,47,4,9,48,46,49]),([w1,w0,w5,w2,w18,w25],[1,2,3,8,27,5,9,7,4,13,10,15,47]),([w3,w1,w0,w190,w5,w2],[8,10,3,1,2,5,7,14,47,9,4,31,46]),([w3,w40,w0,w16,w2],[59,4,23,3,8,48,1,24,2,29,49,46]),([w3,w1,w0,w134,w2],[46,3,48,2,11,19,18,47,8,23,25,45,49,0]),([w62,w1,w0,w5,w2,w18],[7,5,9,15,2,1,3,13,12,4,11,37,10,46,0])]
noncomputable def s7_G5x7:=[([w3,w1,w0,w5,w2,w137],[20,31,2,1,14,10,46,13,3,24,22,17,47,0]),([w30,w3,w0,w5,w2,w25],[2,12,1,8,5,43,22,4,13,9,7,47,46,45,0]),([w85,w36,w1,w0,w5,w2],[2,1,3,8,7,5,18,27,15,10,23,13,47]),([w57,w3,w1,w0,w5,w2],[1,3,6,2,14,18,45,10,13,5,23,17,46,53,0]),([w152,w3,w1,w0,w5,w2],[19,16,1,2,10,3,5,7,27,33,4,50]),([w62,w3,w1,w0,w5,w2],[1,3,2,10,19,7,11,6,37,27,21,12,4,45,47,0]),([w3,w0,w5,w2,w84],[8,21,2,28,4,5,12,51,45,7,46,54,0]),([w3,w0,w5,w2,w138],[48,28,8,3,21,29,49,5,45,46,0]),([w3,w40,w0,w5,w2,w25],[3,8,1,12,4,5,28,26,48,29,46,47,49])]
noncomputable def s7_D5:=(BN (BN (BN (BN (BL s7_G5x0) (BL s7_G5x1)) (BL s7_G5x2)) (BN (BN (BL s7_G5x3) (BL s7_G5x4)) (BL s7_G5x5))) (BN (BL s7_G5x6) (BL s7_G5x7)))
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C5x1 : K true s7_T s7_t 4 s7_D4 s7_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C5x2 : K true s7_T s7_t 4 s7_D4 s7_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C5x3 : K true s7_T s7_t 4 s7_D4 s7_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C5x4 : K true s7_T s7_t 4 s7_D4 s7_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C5x5 : K true s7_T s7_t 4 s7_D4 s7_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C5x6 : K true s7_T s7_t 4 s7_D4 s7_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C5x7 : K true s7_T s7_t 4 s7_D4 s7_G5x7 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LN (LN (LN (LN (LL s7_B s7_W s7_I4 s7_C5x0) (LL s7_B s7_W s7_I4 s7_C5x1)) (LL s7_B s7_W s7_I4 s7_C5x2)) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x3) (LL s7_B s7_W s7_I4 s7_C5x4)) (LL s7_B s7_W s7_I4 s7_C5x5))) (LN (LL s7_B s7_W s7_I4 s7_C5x6) (LL s7_B s7_W s7_I4 s7_C5x7)))
noncomputable def s7_G6x0:=[([w3,w1,w0,w31,w5,w2],[45,2,19,1,6,14,18,3,7,10,64,46,56,50,47,0]),([w36,w3,w1,w0,w5,w2],[46,3,7,1,14,6,18,19,31,8,69,48,10,41,45,49,60,0]),([w54,w3,w1,w0,w5,w2],[47,14,8,1,11,3,30,7,48,10,45,6,5,4,41,60,46,0]),([w3,w1,w0,w5,w129,w2],[48,45,6,2,10,3,16,49,35,15,18,50,46,0]),([w3,w40,w0,w5,w2],[49,3,11,19,45,1,28,4,5,12,8,29,46,53,48,0]),([w64,w3,w1,w0,w5,w2],[46,10,1,20,2,6,14,19,45,65,3,16,17,49,50,47,0]),([w164,w3,w1,w0,w5,w2],[47,31,14,8,45,3,48,19,4,7,30,54,46,0]),([w30,w3,w0,w5,w2],[45,2,6,51,21,1,8,7,22,12,46,20,5,4,9,0]),([w26,w3,w0,w5,w2],[45,2,28,51,20,10,5,1,7,12,47,3,9,25,46,49,0]),([w1,w0,w5,w2,w18],[1,2,13,54,11,9,8,15,3,48,27,7,45,52,5,0]),([w3,w1,w0,w5,w2,w18],[45,6,2,11,1,19,30,54,48,7,14,52,46,49,0])]
noncomputable def s7_G6x1:=[([w85,w1,w0,w5,w2],[45,2,5,13,18,26,48,8,3,7,1,27,9,67,68,54,0]),([w106,w3,w1,w0,w5,w2],[47,6,51,11,3,19,26,50,8,14,49,45,46,0]),([w3,w1,w0,w5,w2,w25],[8,1,14,3,2,31,10,5,60,30,7,48,6,26,46,25,45,49,0]),([w33,w3,w1,w0,w5,w2],[48,46,10,49,11,19,45,7,3,2,0]),([w3,w1,w0,w5,w16,w2],[48,51,19,8,3,18,49,11,10,7,45,46,0]),([w3,w1,w91,w0,w5,w2],[46,48,7,3,14,11,19,18,47,45,23,6,10,25,49,0]),([w3,w1,w0,w5,w2,w212],[48,8,6,35,49,19,26,3,51,12,40,45,46,47,0])]
noncomputable def s7_D6:=(BN (BL s7_G6x0) (BL s7_G6x1))
set_option maxHeartbeats 0 in theorem s7_C6x0 : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C6x1 : K true s7_T s7_t 5 s7_D5 s7_G6x1 = true := rfl
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LN (LL s7_B s7_W s7_I5 s7_C6x0) (LL s7_B s7_W s7_I5 s7_C6x1))
noncomputable def s7_G7x0:=[([w3,w1,w0,w5,w2],[8,53,19,11,14,6,7,10,1,3,45,49,5,0])]
noncomputable def s7_D7:=(BL s7_G7x0)
theorem s7_C7x0 : K true s7_T s7_t 6 s7_D6 s7_G7x0 = true := rfl
theorem s7_I7 : LevelNT true s7_T 7 s7_D7 := (LL s7_B s7_W s7_I6 s7_C7x0)
theorem s7_L : LowN true s7_R s7_T 8 := lowSearchT s7_B s7_I7 48 (rfl)
def s8_T : Nat := 0xaddfa000addfa000addfa000addfa
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8),(4,4,20)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s4_B s4_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D5 : BTree StP := BL []
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := levelEmpty
noncomputable def s8_G6x0:=[([w3,w1,w0,w5,w2],[1])]
noncomputable def s8_D6:=(BL s8_G6x0)
theorem s8_C6x0 : K true s8_T s8_t 5 s8_D5 s8_G6x0 = true := rfl
theorem s8_I6 : LevelNT true s8_T 6 s8_D6 := (LL s8_B s8_W s8_I5 s8_C6x0)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearchT s8_B s8_I6 48 (rfl)
def s9_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,10,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D0 : BTree StP := BL []
theorem s9_I0 : LevelNT true s9_T 0 s9_D0 := levelEmpty
noncomputable def s9_G1x0:=[([w168,w1],[1,3,2]),([w161,w0],[1,3,2])]
noncomputable def s9_D1:=(BL s9_G1x0)
theorem s9_C1x0 : K true s9_T s9_t 0 s9_D0 s9_G1x0 = true := rfl
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := (LL s9_B s9_W s9_I0 s9_C1x0)
noncomputable def s9_G2x0:=[([w172,w1,w0],[1,5,7,3,2,0]),([w64,w1,w0],[1,8,2]),([w30,w1,w0],[2,4,3,5,1,0]),([w10,w1,w0],[2,6,1])]
noncomputable def s9_D2:=(BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0:=[([w3,w1,w0],[9,10,6,7,4,8,0])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 63 (rfl)
def s10_T : Nat := 0xacacacacacacacacacacacacacacacac
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,6,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D1 : BTree StP := BL []
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := levelEmpty
noncomputable def s10_G2x0:=[([w3,w1,w0],[2,4,5,1,3,6])]
noncomputable def s10_D2:=(BL s10_G2x0)
theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
theorem s10_L : LowN true s10_R s10_T 3 := lowSearchT s10_B s10_I2 63 (rfl)
def s11_T : Nat := 0x8bf08bf08bf08bf08bf08bf08bf08bf0
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s2_B s2_L rfl,mkSlice (w:=1) s11_B s9_B s9_L rfl,mkSlice (w:=2) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,1)]))) (RL (1,[(0,0,2)]))) (RN (RN (RL (0,[])) (RL (1,[(3,0,2)]))) (RL (1,[(0,0,2),(3,3,1)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(3,1,2)]))) (RL (0,[(0,1,2),(1,3,0)]))) (RN (RL (0,[(0,1,2)])) (RL (1,[(0,0,1)])))))
def s11_t : Tabs := (11,21,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (11,10)) (RL (6,10))) (RL (4,1))) (RN (RN (RL (6,14)) (RL (6,12))) (RL (15,14)))) (RN (RN (RN (RL (8,12)) (RL (15,3))) (RL (6,2))) (RN (RL (8,0)) (RL (9,3))))) (RN (RN (RN (RN (RL (15,13)) (RL (5,13))) (RL (4,2))) (RN (RL (4,0)) (RL (9,10)))) (RN (RN (RN (RL (8,10)) (RL (5,3))) (RL (8,1))) (RN (RL (11,3)) (RL (9,1)))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w3,w40,w126,w5],[1,20,3,2,15,4,5,27]),([w111,w3,w1,w5],[6,7,1,4,8,2,5,28]),([w3,w119,w0,w5],[1,6,8,4,9,12,3,22,23]),([w3,w1,w126,w5],[1,2,16,5,10,27,23,22]),([w111,w3,w40,w5],[1,10,3,9,2,14,12,8,28]),([w3,w55,w0,w5],[1,10,15,5,2,9,24,22])]
noncomputable def s11_D3:=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0:=[([w3,w27,w1,w0,w5],[1,7,5,6,4,29,2,11,10,24]),([w3,w1,w182,w0,w5],[1,2,4,8,6,7,9,3,5,17,23,24]),([w3,w1,w0,w5,w16],[1,2,5,4,13,18,17,3,6,7,24,23,22,0]),([w44,w3,w0,w5],[1,10,3,32,4,5,2,8,7,13,22,25,31]),([w14,w3,w1,w0,w5],[7,1,8,6,2,4,9,5,22,30,23]),([w3,w40,w0,w5],[1,10,4,2,7,26,3,21,25,22,0]),([w3,w40,w1,w0,w5],[6,7,26,22,25,2,3,0]),([w37,w3,w1,w0,w5],[6,1,11,16,2,14,9,12,3,25,22,23]),([w33,w3,w1,w0,w5],[2,1,8,4,13,7,6,5,3,19,24,23,22,0]),([w151,w3,w1,w0,w5],[2,1,4,5,6,18,3,7,9,19,24,23])]
noncomputable def s11_D4:=(BL s11_G4x0)
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
noncomputable def s11_G5x0:=[([w3,w1,w0,w5],[24,2,6,7,5,1,4,11,3,23,22,0])]
noncomputable def s11_D5:=(BL s11_G5x0)
theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 5 (rfl)
def s12_T : Nat := 0x2ca02ca02ca02ca02ca02ca02ca02ca
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,0,2])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s10_B s10_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s12_t : Tabs := (1,12,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (1,0)) (RL (9,5))) (RL (9,11))) (RN (RN (RL (6,4)) (RL (7,10))) (RL (9,8)))) (RN (RN (RN (RL (6,2)) (RL (1,5))) (RL (3,11))) (RN (RN (RL (3,2)) (RL (6,14))) (RL (1,4))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w37,w3,w1,w0],[1,9,2,4,13]),([w1,w0,w31,w5],[3,6,5,1,8,4,2,9,7]),([w74,w1,w0,w5],[3,5,6,1,8,7,11,2])]
noncomputable def s12_D3:=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0:=[([w3,w1,w0,w5],[1,3,5,2,12,6,10,4,7,13,0])]
noncomputable def s12_D4:=(BL s12_G4x0)
theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 5 (rfl)
def s13_T : Nat := 0xaafcaafcaafcaafcaafcaafcaafcaafc
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s10_B s10_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w3,w1,w0,w5],[1])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 5 (rfl)
def s14_T : Nat := 0xaca0aca0aca0aca0aca0aca0aca0aca
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s14_B s3_B s3_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0:=[([w3,w1,w0,w5],[1])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 5 (rfl)
def s15_T : Nat := 0x2eee2eee2eee2eee2eee2eee2eee2eee
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s15_B s3_B s3_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w3,w1,w0,w5],[1])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 5 (rfl)
def s16_T : Nat := 0x2ef0ee002ef0ee002ef0ee002ef0ee
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,6,22)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3,4]),(0xffff0000ffff0000ffff0000ffff,4,[2,0,1,3]),(0x33333333333333333333333333333333,4,[0,2,3,4]),(0x30303030303030303030303030303030,3,[0,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2,4]),(0xf000f000f000f000f000f000f000f0,3,[0,1,4]),(0xff000000ff000000ff000000ff0000,3,[0,1,2])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s12_B s12_L rfl,mkSlice (w:=0) s16_B s13_B s13_L rfl,mkSlice (w:=0) s16_B s14_B s14_L rfl,mkSlice (w:=4) s16_B s3_B s3_L rfl,mkSlice (w:=0) s16_B s15_B s15_L rfl,mkSlice (w:=4) s16_B s3_B s3_L rfl,mkSlice (w:=16) s16_B s3_B s3_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (1,[]))) (RN (RL (5,[])) (RL (1,[(1,1,2)])))) (RN (RN (RL (3,[])) (RL (2,[]))) (RN (RL (6,[])) (RL (0,[(1,0,2)])))))
def s16_t : Tabs := (9,33,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (13,20))) (RL (6,22))) (RN (RL (7,22)) (RL (17,25)))) (RN (RN (RL (12,28)) (RL (3,10))) (RN (RL (1,8)) (RL (19,23))))) (RN (RN (RN (RL (3,9)) (RL (7,23))) (RN (RL (18,22)) (RL (17,11)))) (RN (RN (RL (2,0)) (RL (18,16))) (RN (RL (18,11)) (RL (13,11)))))) (RN (RN (RN (RN (RL (12,8)) (RL (1,16))) (RN (RL (19,22)) (RL (15,28)))) (RN (RN (RL (17,16)) (RL (2,8))) (RN (RL (14,11)) (RL (18,24))))) (RN (RN (RN (RL (21,22)) (RL (6,4))) (RN (RL (21,23)) (RL (13,9)))) (RN (RN (RL (12,4)) (RL (2,10))) (RN (RL (1,9)) (RL (21,28))))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D1 : BTree StP := BL []
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := levelEmpty
noncomputable def s16_G2x0:=[([w87,w23,w2],[4,2,1,6])]
noncomputable def s16_D2:=(BL s16_G2x0)
theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := rfl
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0:=[([w87,w0,w6,w2],[1,4,2,10,8,6,0]),([w0,w5,w17,w83],[2,10,3,1,20,15,4,8,23]),([w67,w23,w5,w2],[1,4,2,3,6,27,9,0]),([w23,w5,w83,w2],[9,4,2,20,3,27,1,6,0])]
noncomputable def s16_D3:=(BL s16_G3x0)
set_option maxHeartbeats 0 in theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
noncomputable def s16_G4x0:=[([w87,w1,w0,w5,w2],[2,10,4,9,1,8,13,6,26,33,34,0]),([w3,w0,w5,w17,w6],[1,2,3,5,7,11,14,22,9,20,8,12,42,0]),([w0,w5,w6,w83,w2],[2,9,10,4,1,3,13,15,6,36,34,0]),([w3,w1,w23,w5,w2],[7,1,24,17,5,35,14,13,18,37,34,38,0]),([w157,w1,w0,w5,w2],[14,21,9,5,2,13,10,4]),([w1,w0,w5,w83,w2],[2,9,10,4,13,1,3,7,26,8,15,6,35]),([w3,w23,w5,w6,w2],[1,5,2,3,7,11,14,22,18,23,36,35,0]),([w67,w0,w5,w6,w2],[1,2,9,10,4,3,6,15,35,34,40,0])]
noncomputable def s16_D4:=(BL s16_G4x0)
set_option maxHeartbeats 0 in theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
noncomputable def s16_G5x0:=[([w3,w1,w91,w0,w5],[35,19,1,16,12,5,7,8,2,38,36,28,3,37]),([w1,w0,w5,w129,w2],[36,7,5,1,2,12,11,17,13,21,6,32,34,0]),([w37,w3,w0,w5,w2],[36,7,1,5,12,2,19,16,8,37,39,3,31]),([w1,w67,w0,w5,w2],[35,9,1,16,2,5,10,4,8,6,25,3,34,40,0]),([w3,w0,w5,w6,w2],[36,1,7,5,2,12,3,6,11,30,41,39,37,0]),([w3,w1,w0,w5,w6,w2],[1,11,17,2,5,36,41,21,39,37,38,0]),([w36,w3,w1,w0,w5],[37,35,19,16,12,7,8,1,11,29,3,34,38])]
noncomputable def s16_D5:=(BL s16_G5x0)
set_option maxHeartbeats 0 in theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
noncomputable def s16_G6x0:=[([w3,w1,w0,w5,w2],[1,7,11,24,17,34,2,25,12,35,37,5,14,18,38,36,0])]
noncomputable def s16_D6:=(BL s16_G6x0)
theorem s16_C6x0 : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := rfl
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LL s16_B s16_W s16_I5 s16_C6x0)
theorem s16_L : LowN true s16_R s16_T 7 := lowSearchT s16_B s16_I6 48 (rfl)
def s17_T : Nat := 0x88bbfff088bbfff088bbfff088bbfff0
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s11_B s11_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D5 : BTree StP := BL []
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := levelEmpty
noncomputable def s17_G6x0:=[([w3,w1,w0,w5,w2],[1])]
noncomputable def s17_D6:=(BL s17_G6x0)
theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_C6x0)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchT s17_B s17_I6 48 (rfl)
def s18_T : Nat := 0x8bf0f0008bf0f0008bf0f0008bf0f0
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,0,4),(3,16,24),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s11_B s11_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D5 : BTree StP := BL []
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := levelEmpty
noncomputable def s18_G6x0:=[([w3,w1,w0,w5,w2],[1])]
noncomputable def s18_D6:=(BL s18_G6x0)
theorem s18_C6x0 : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LL s18_B s18_W s18_I5 s18_C6x0)
theorem s18_L : LowN true s18_R s18_T 7 := lowSearchT s18_B s18_I6 48 (rfl)
def s19_T : Nat := 0x1aa01aa01aa01aa01aa01aa01aa01aa
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s2_B s2_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0:=[([w3,w1,w0,w5],[1])]
noncomputable def s19_D4:=(BL s19_G4x0)
theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchT s19_B s19_I4 5 (rfl)
def s20_T : Nat := 0xaffcaffcaffcaffcaffcaffcaffcaffc
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s1_B s1_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D3 : BTree StP := BL []
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := levelEmpty
noncomputable def s20_G4x0:=[([w3,w1,w0,w5],[1])]
noncomputable def s20_D4:=(BL s20_G4x0)
theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_C4x0)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchT s20_B s20_I4 5 (rfl)
def s21_T : Nat := 0x3aa03aa03aa03aa03aa03aa03aa03aa
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s3_B s3_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0:=[([w3,w1,w0,w5],[1])]
noncomputable def s21_D3:=(BL s21_G3x0)
theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 5 (rfl)
def s22_T : Nat := 0xacfcacfcacfcacfcacfcacfcacfcacfc
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s3_B s3_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D2 : BTree StP := BL []
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := levelEmpty
noncomputable def s22_G3x0:=[([w3,w1,w0,w5],[1])]
noncomputable def s22_D3:=(BL s22_G3x0)
theorem s22_C3x0 : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_C3x0)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearchT s22_B s22_I3 5 (rfl)
def s23_T : Nat := 0x2fe02fe02fe02fe02fe02fe02fe02fe
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s3_B s3_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D2 : BTree StP := BL []
theorem s23_I2 : LevelNT true s23_T 2 s23_D2 := levelEmpty
noncomputable def s23_G3x0:=[([w3,w1,w0,w5],[1])]
noncomputable def s23_D3:=(BL s23_G3x0)
theorem s23_C3x0 : K true s23_T s23_t 2 s23_D2 s23_G3x0 = true := rfl
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := (LL s23_B s23_W s23_I2 s23_C3x0)
theorem s23_L : LowN true s23_R s23_T 4 := lowSearchT s23_B s23_I3 5 (rfl)
def stop_T : Nat := 0x30bfbc333037340030bfbc33303734
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,2,18),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,8,[3,5,2,4,1]),(0xffffffff00000000ffffffff00000000,7,[2,0,3,1,4]),(0xff000000ff000000ff000000ff,6,[5,0,2,1]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,3,5,1,4]),(0xffff0000ffff0000ffff0000ffff,7,[5,0,3,2,1]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[3,5,1,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[5,0,2,4,1]),(0xff00ff0000000000ff00ff,5,[2,0,4,1]),(0x55550000000000005555,4,[3,1,2]),(0x5555000000000000555500000000,4,[3,1,2]),(0xffff000000000000ffff00000000,5,[0,3,1,2]),(0x5500550000000000550055,4,[2,4,1]),(0x550055000000000055005500000000,4,[2,4,1]),(0xffff000000000000ffff,5,[3,2,0,1]),(0x11111111000000001111111100000000,3,[2,3,4]),(0xaaaa0000aaaa0000aaaa0000aaaa,4,[5,2,3,1]),(0x11110000111100001111000011110000,3,[2,3,5]),(0xf0f0f0f000000000f0f0f0f,4,[3,0,4,1]),(0x22222222222222222222222222222222,4,[2,3,4,5]),(0x22220000222200002222000022220000,3,[2,3,5]),(0xf0f00000f0f00000f0f00000f0f,4,[5,3,1,0]),(0xaaaaaaaa00000000aaaaaaaa00000000,4,[2,1,3,4]),(0x22222222000000002222222200000000,3,[2,3,4])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s7_B s7_L rfl,mkSlice (w:=32) stop_B s8_B s8_L rfl,mkSlice (w:=0) stop_B s11_B s11_L rfl,mkSlice (w:=1) stop_B s16_B s16_L rfl,mkSlice (w:=0) stop_B s17_B s17_L rfl,mkSlice (w:=1) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=0) stop_B s1_B s1_L rfl,mkSlice (w:=32) stop_B s1_B s1_L rfl,mkSlice (w:=32) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s2_B s2_L rfl,mkSlice (w:=32) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=32) stop_B s3_B s3_L rfl,mkSlice (w:=1) stop_B s13_B s13_L rfl,mkSlice (w:=16) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSlice (w:=1) stop_B s15_B s15_L rfl,mkSlice (w:=17) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=33) stop_B s23_B s23_L rfl,mkSlice (w:=33) stop_B s3_B s3_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(1,0,4),(3,1,5)]))) (RL (0,[(1,0,4),(0,1,5)]))) (RN (RL (12,[(3,1,2)])) (RL (1,[(1,0,3),(2,5,1)])))) (RN (RN (RL (1,[])) (RL (0,[(3,3,4),(1,5,0)]))) (RN (RL (0,[(1,0,4),(0,1,5),(3,3,5)])) (RL (4,[(3,1,4)]))))) (RN (RN (RN (RL (17,[])) (RL (4,[(0,3,4),(1,5,2)]))) (RN (RL (2,[(0,2,3)])) (RL (0,[(3,0,4)])))) (RN (RN (RL (6,[])) (RL (4,[(3,1,4),(1,2,4),(3,5,6)]))) (RN (RL (3,[(1,1,3),(0,5,4)])) (RL (0,[(1,0,4),(1,0,2)])))))) (RN (RN (RN (RN (RL (18,[])) (RL (0,[(1,0,4),(0,5,3),(1,2,5)]))) (RN (RL (1,[(1,2,3),(3,4,5)])) (RL (0,[(1,0,4),(3,0,2)])))) (RN (RN (RL (20,[])) (RL (0,[(2,0,4)]))) (RN (RL (0,[(2,2,4)])) (RL (1,[(3,1,3),(1,2,3),(3,4,6)]))))) (RN (RN (RN (RL (2,[(1,2,3)])) (RL (2,[(3,1,3),(3,0,3)]))) (RN (RL (4,[])) (RL (0,[(1,3,4),(0,5,2)])))) (RN (RN (RL (3,[])) (RL (1,[(2,0,4),(1,5,2)]))) (RN (RL (0,[(1,2,4),(2,0,4)])) (RL (0,[(3,2,4),(1,0,2)]))))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (2,[(0,0,3)]))) (RN (RL (1,[(1,2,3)])) (RL (3,[(2,1,3),(1,5,0)])))) (RN (RN (RL (10,[])) (RL (3,[(3,1,2)]))) (RN (RL (0,[(1,0,4),(3,3,5)])) (RL (7,[(0,1,3)]))))) (RN (RN (RN (RL (13,[])) (RL (0,[(3,2,4)]))) (RN (RL (0,[(1,0,4),(2,2,4)])) (RL (0,[(3,3,4)])))) (RN (RN (RL (3,[(1,1,3),(0,2,5)])) (RL (0,[(3,3,4),(1,5,2)]))) (RN (RL (0,[(1,0,4),(3,2,5)])) (RL (6,[(1,2,4),(2,5,1)])))))) (RN (RN (RN (RN (RL (19,[])) (RL (2,[(3,0,3)]))) (RN (RL (2,[(0,1,3)])) (RL (0,[(1,2,3)])))) (RN (RN (RL (0,[])) (RL (0,[(1,0,4),(2,5,2),(0,3,5)]))) (RN (RL (4,[(3,1,4),(1,2,4)])) (RL (5,[(2,1,3)]))))) (RN (RN (RN (RL (8,[(1,0,1)])) (RL (3,[(2,2,4)]))) (RN (RL (0,[(3,2,4),(1,5,0)])) (RL (0,[(1,3,4)])))) (RN (RN (RL (15,[])) (RL (0,[(2,0,4),(2,2,4)]))) (RN (RL (1,[(3,1,3),(1,5,4)])) (RL (0,[(3,2,4),(3,0,2)])))))))) (RN (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(1,0,2),(2,5,4)]))) (RN (RL (0,[(1,2,4)])) (RL (0,[(0,2,4),(1,5,0)])))) (RN (RN (RL (2,[(2,2,3)])) (RL (1,[(2,0,3),(1,2,3)]))) (RN (RL (0,[(1,0,4),(0,5,1),(3,2,5)])) (RL (1,[(3,1,3),(1,5,4),(1,2,3)]))))) (RN (RN (RN (RL (2,[])) (RL (2,[(3,0,3),(0,1,3)]))) (RN (RL (6,[(0,2,4)])) (RL (0,[(3,0,2)])))) (RN (RN (RL (8,[])) (RL (2,[(0,0,3),(3,1,3)]))) (RN (RL (2,[(0,0,3),(0,1,3)])) (RL (0,[(0,2,4),(1,0,2)])))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,0,4),(1,0,2),(2,6,4)]))) (RN (RL (11,[(3,1,2)])) (RL (0,[(3,0,4),(1,5,2)])))) (RN (RN (RL (9,[(1,0,1)])) (RL (0,[(1,0,4),(3,0,2),(1,6,4)]))) (RN (RL (0,[(1,0,4)])) (RL (10,[(3,0,2)]))))) (RN (RN (RN (RL (5,[(1,0,2)])) (RL (3,[(1,1,3),(3,2,5)]))) (RN (RL (13,[(3,2,3)])) (RL (0,[(2,2,3)])))) (RN (RN (RL (21,[])) (RL (0,[(1,2,4),(2,5,0)]))) (RN (RL (0,[(1,0,4),(0,3,5)])) (RL (0,[(3,2,4),(1,0,2),(2,6,4)]))))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (6,[(3,1,4),(1,5,3)]))) (RN (RL (5,[(2,0,2)])) (RL (0,[(2,2,3),(1,5,0)])))) (RN (RN (RL (2,[(3,1,3)])) (RL (0,[(1,0,4),(0,2,5)]))) (RN (RL (0,[(1,2,4),(1,0,4)])) (RL (1,[(3,1,3),(1,2,3),(0,4,6)]))))) (RN (RN (RN (RL (22,[])) (RL (3,[(2,1,3)]))) (RN (RL (0,[(1,0,4),(1,2,5)])) (RL (0,[(3,0,2),(1,5,4)])))) (RN (RN (RL (3,[(1,1,3)])) (RL (0,[(1,3,4),(2,5,2)]))) (RN (RL (4,[(3,3,4),(1,5,2)])) (RL (3,[(2,2,3)])))))) (RN (RN (RN (RN (RL (7,[])) (RL (1,[(3,1,3),(1,2,3)]))) (RN (RL (0,[(1,0,2),(1,5,4)])) (RL (0,[(1,0,2)])))) (RN (RN (RL (9,[])) (RL (0,[(1,0,4),(3,3,5),(3,1,5)]))) (RN (RL (0,[(1,0,4),(2,2,5)])) (RL (0,[(0,2,4)]))))) (RN (RN (RN (RL (2,[(3,2,3)])) (RL (1,[(3,1,3)]))) (RN (RL (1,[(1,0,3)])) (RL (0,[(0,2,4),(1,5,3)])))) (RN (RN (RL (0,[(1,0,4),(0,5,1),(1,2,5)])) (RL (0,[(3,3,4),(3,5,2)]))) (RN (RL (1,[(2,0,3)])) (RL (0,[(2,2,4),(1,5,0)])))))))))
def stop_t : Tabs := (129,105,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (35,3)) (RL (28,60))) (RN (RL (4,1)) (RL (40,16)))) (RN (RN (RL (10,11)) (RL (52,49))) (RL (20,16)))) (RN (RN (RN (RL (39,55)) (RL (28,22))) (RN (RL (9,1)) (RL (42,46)))) (RN (RN (RL (8,0)) (RL (44,46))) (RL (25,17))))) (RN (RN (RN (RN (RL (39,38)) (RL (28,16))) (RN (RL (8,1)) (RL (36,7)))) (RN (RN (RL (10,14)) (RL (20,0))) (RL (12,6)))) (RN (RN (RN (RL (21,22)) (RL (53,56))) (RL (25,56))) (RN (RN (RL (41,56)) (RL (47,33))) (RL (41,33)))))) (RN (RN (RN (RN (RN (RL (2,6)) (RL (13,14))) (RN (RL (40,32)) (RL (4,38)))) (RN (RN (RL (53,55)) (RL (8,14))) (RL (12,7)))) (RN (RN (RN (RL (13,15)) (RL (52,48))) (RL (52,56))) (RN (RN (RL (10,26)) (RL (40,0))) (RL (5,1))))) (RN (RN (RN (RN (RL (5,7)) (RL (8,6))) (RN (RL (34,38)) (RL (25,11)))) (RN (RN (RL (53,60)) (RL (12,1))) (RL (36,32)))) (RN (RN (RN (RL (25,27)) (RL (5,15))) (RL (24,17))) (RN (RN (RL (24,56)) (RL (41,11))) (RL (40,33))))))) (RN (RN (RN (RN (RN (RN (RL (2,3)) (RL (13,11))) (RN (RL (29,55)) (RL (36,6)))) (RN (RN (RL (39,15)) (RL (9,3))) (RL (2,0)))) (RN (RN (RN (RL (34,6)) (RL (20,18))) (RL (20,17))) (RN (RN (RL (34,50)) (RL (36,38))) (RL (35,50))))) (RN (RN (RN (RN (RL (9,11)) (RL (53,57))) (RN (RL (43,11)) (RL (8,18)))) (RN (RN (RL (21,23)) (RL (8,16))) (RL (24,19)))) (RN (RN (RN (RL (4,0)) (RL (13,1))) (RL (44,60))) (RN (RN (RL (35,33)) (RL (29,60))) (RL (36,33)))))) (RN (RN (RN (RN (RN (RL (2,18)) (RL (44,32))) (RN (RL (12,0)) (RL (35,1)))) (RN (RN (RL (43,50)) (RL (36,0))) (RL (10,6)))) (RN (RN (RN (RL (39,51)) (RL (10,0))) (RL (39,33))) (RN (RN (RL (24,16)) (RL (2,50))) (RL (53,54))))) (RN (RN (RN (RN (RL (52,60)) (RL (5,6))) (RN (RL (53,61)) (RL (40,17)))) (RN (RN (RL (39,7)) (RL (45,60))) (RL (2,1)))) (RN (RN (RN (RL (25,26)) (RL (20,6))) (RL (44,38))) (RN (RN (RL (40,56)) (RL (20,60))) (RL (5,3)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w15,w19,w0,w7,w2],[56,1,7,3,4,5,13,19,22,20,10,12,26,117]),([w76,w3,w1,w17,w4],[3,4,2,6,1,5,44,12,16,23,15,26,129]),([w60,w15,w3,w0,w4],[4,7,3,1,2,5,23,12,26,16,6,34,10,150]),([w89,w1,w0,w7,w2],[2,56,1,23,4,5,7,47,54,12,3]),([w15,w10,w0,w7,w2],[23,3,4,1,56,7,54,5,13,20,12]),([w15,w45,w0,w7,w2],[7,1,56,3,4,5,13,19,22,20,10,12,26,117])]
noncomputable def stop_G4x1:=[([w24,w58,w3,w1,w0],[4,2,22,3,1,5,6,20,12,10,13,106]),([w76,w3,w1,w7,w2],[2,3,1,4,6,5,7,10,12,16,20,44,15,26]),([w14,w15,w3,w7,w2],[5,1,4,2,7,3,6,10,12,19,22,20,26,107]),([w8,w15,w3,w0,w7],[4,3,1,2,6,5,20,12,26,13,11,19,10,116]),([w89,w1,w0,w17,w4],[2,23,4,56,5,7,1,45,10,3]),([w53,w60,w3,w1,w0],[4,5,1,7,3,2,34,10,12,16,6,135,124]),([w12,w60,w3,w1,w0],[4,5,1,3,6,2,34,10,12,16,11,135,124]),([w13,w15,w3,w7,w2],[6,5,3,1,4,2,22,10,12,13,19,20,26]),([w24,w15,w3,w0,w7],[4,7,3,1,2,5,20,12,26,13,6,19,10,116]),([w8,w58,w3,w1,w0],[4,2,22,3,1,5,6,20,12,10,13,106])]
noncomputable def stop_D4:=(BN (BL stop_G4x0) (BL stop_G4x1))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1))
noncomputable def stop_G5x0:=[([w8,w10,w1,w0,w7,w6],[33,3,1,5,143,107,37,106,2,10,23,111]),([w15,w3,w0,w17,w9,w4],[2,1,7,3,4,5,30,50,16,6,22,34,23,12,44,10,26,150,0]),([w144,w3,w1,w0,w7,w6],[3,2,4,15,48,1,41,12,33,10,36,8,117,163,106,131]),([w12,w10,w1,w0,w17,w6],[3,33,4,1,2,6,5,37,16,107,30,12,23,106,179]),([w3,w1,w23,w17,w9,w4],[2,1,6,4,3,5,59,35,16,20,7,15,30,34,12,36,10,28,26]),([w114,w1,w0,w6,w2,w4],[3,4,18,42,111,107,34,37,23,106,115]),([w14,w3,w1,w17,w9,w4],[2,1,4,3,53,5,25,6,12,10,7,23,22,44,34,28,26,35,115,112]),([w167,w1,w0,w6,w2,w4],[3,4,18,42,111,117,34,63,40,115,106]),([w8,w66,w1,w0,w4],[138,106,3,2,5,6,4,9,13,1,18]),([w10,w0,w7,w131,w6,w2],[3,4,42,1,2,109,5,20,10,26,6,54,37,47]),([w48,w8,w1,w0,w5,w7],[6,3,47,1,33,2,13,106,67,17,5,20,52,10,109,117])]
noncomputable def stop_G5x1:=[([w12,w19,w1,w0,w17,w6],[3,33,4,2,6,1,41,16,117,30,12,40,112,106,129]),([w12,w1,w0,w6,w2,w51],[3,33,4,6,1,54,63,23,106,37,60,42,20]),([w12,w1,w0,w6,w2,w101],[3,33,4,6,1,54,23,106,47,60,42,104,20,109,124]),([w3,w1,w0,w47,w135,w2],[2,7,27,1,3,46,28,5,48,29,6,50,10,36,35,117,116]),([w13,w3,w1,w17,w9,w4],[2,1,3,7,4,5,59,55,6,12,10,16,23,22,44,34,69,26,150]),([w8,w19,w1,w0,w7,w6],[33,3,1,6,2,106,41,16,47,22,10,40,117,111]),([w24,w3,w1,w0,w7,w6],[4,3,2,1,49,6,28,5,16,57,7,10,8,117,106,116])]
noncomputable def stop_G5x2:=[([w45,w1,w0,w5,w29,w2],[2,3,4,6,1,22,17,5,21,38,27,29,10,12,112,111]),([w8,w3,w1,w0,w20,w7],[6,3,2,1,14,22,27,57,13,33,47,106,10,8,117,113]),([w10,w1,w0,w6,w29,w2],[3,4,1,42,111,5,23,20,6,54,10,37,106]),([w13,w19,w1,w0,w17,w4],[2,6,18,4,9,5,7,1,3,16,22,34]),([w45,w1,w0,w6,w29,w2],[2,3,4,1,6,8,41,5,20,11,7,15,10,12,112,111]),([w3,w1,w0,w6,w203,w2],[2,4,3,1,6,41,8,5,16,20,11,19,15,12,113,106]),([w19,w1,w0,w7,w16,w2],[5,4,6,1,9,2,18,22,109,117,0]),([w103,w8,w3,w1,w0,w20],[3,6,2,14,22,1,27,28,13,33,23,40,106,117,124]),([w12,w8,w3,w1,w0,w20],[1,3,6,2,14,19,8,27,28,60,33,40,106,117,113])]
noncomputable def stop_G5x3:=[([w1,w0,w7,w9,w2,w18],[6,1,3,20,5,23,13,2,47,50,53,42,12,35,4,131]),([w3,w27,w1,w17,w9,w4],[2,1,4,31,3,6,59,35,5,16,23,7,12,10,15,30,28,0]),([w15,w19,w0,w6,w2,w4],[4,6,3,1,2,30,40,5,16,56,20,12,10,26,109,112,0]),([w12,w48,w8,w1,w0,w6],[3,33,1,6,2,54,127,106,5,47,60]),([w12,w15,w3,w0,w6,w2],[6,5,3,4,1,30,8,2,10,50,26,109,15,20,12]),([w53,w15,w3,w0,w6,w2],[6,5,1,3,30,4,8,2,109,10,50,26,15,20,12]),([w8,w3,w1,w0,w47,w20],[6,3,2,27,14,1,22,13,33,106,47,57,10,8,117,113]),([w12,w48,w8,w1,w0,w5],[1,3,6,23,33,60,2,106,5,67,17,20,21,109,117])]
noncomputable def stop_G5x4:=[([w89,w1,w0,w6,w2,w4],[2,3,4,1,6,23,45,109,51,56,54,77,12,10,106,0]),([w15,w10,w0,w6,w2,w4],[4,3,1,6,23,2,30,5,45,16,56,20,12,10,106,109,0]),([w19,w1,w0,w6,w29,w2],[3,4,1,42,2,6,41,40,111,5,20,15,10,106]),([w15,w45,w0,w6,w2,w4],[11,2,3,30,4,1,8,5,16,20,12,10,26,112,117,0]),([w15,w118,w0,w6,w2,w4],[23,50,4,3,1,51,2,5,45,20,12,10,112,109]),([w3,w1,w0,w17,w29,w9],[2,7,4,1,3,5,16,23,41,6,22,34,50,12,10,36,26,28,131,124]),([w49,w1,w0,w5,w29,w2],[3,17,4,29,6,5,1,7,45,52,37,10,12,111]),([w3,w41,w0,w7,w6,w2],[2,6,4,3,7,1,5,37,20,34,15,10,12,19,26,22,109,107,114])]
noncomputable def stop_G5x5:=[([w13,w10,w1,w0,w17,w4],[1,4,23,2,5,6,7,18,3,16,45]),([w3,w35,w0,w21,w2,w4],[2,7,44,9,4,5,1,21,106,114,107,113]),([w13,w3,w1,w0,w17,w7],[2,7,4,9,5,1,6,18,3,16,22,34]),([w1,w0,w46,w5,w51,w4],[7,2,1,37,23,45,3,4,106,51,13,5,10,108]),([w10,w1,w0,w7,w16,w2],[4,1,29,23,2,5,6,7,9,109,107,0]),([w8,w1,w0,w69,w4],[127,106,3,2,1,5,9,6,37,11,18]),([w12,w13,w3,w1,w0,w17],[1,5,4,11,9,2,18,6,34,3,16,19])]
noncomputable def stop_G5x6:=[([w12,w8,w10,w1,w0,w5],[1,3,33,2,6,19,17,21,109,106,5,107,60]),([w12,w8,w10,w1,w0,w6],[3,33,4,1,2,6,5,47,107,63,16,138,106]),([w12,w3,w41,w0,w6,w2],[5,6,3,4,1,19,35,2,10,26,20,107,15,12,114])]
noncomputable def stop_G5x7:=[([w8,w10,w1,w0,w5,w7],[33,1,47,3,2,6,22,106,13,17,5,52,10,107,109]),([w13,w22,w3,w1,w17,w4],[1,2,8,4,3,6,36,5,44,10,33,7,55,16,23,0]),([w19,w1,w0,w7,w9,w2],[4,7,2,3,1,5,13,37,20,6,19,22,10,33,12,61,26,41,57,0]),([w19,w1,w0,w17,w7,w6],[3,6,2,1,33,4,16,117,5,7,12,10,57,61,131,112]),([w15,w3,w0,w7,w6,w2],[6,2,4,3,1,50,5,109,34,15,20,10,12,30,26,0]),([w60,w3,w1,w0,w9,w4],[2,1,4,7,3,5,57,23,22,12,26,16,47,6,34,69,10,150,0]),([w1,w0,w7,w6,w2,w51],[33,1,3,4,6,54,37,47,106,7,10,42,23,20]),([w3,w1,w0,w21,w29,w2],[2,7,4,1,9,5,6,24,3,36,13,22,110]),([w1,w0,w7,w6,w2,w101],[33,1,3,4,6,54,41,47,106,7,10,42,20,135]),([w8,w3,w1,w0,w47,w6],[3,2,4,14,1,6,117,16,33,47,57,22,10,8,106,116])]
noncomputable def stop_G5x8:=[([w12,w8,w19,w1,w0,w6],[3,33,4,6,1,2,106,57,61,16,23,19,117]),([w12,w8,w3,w1,w23,w0],[26,5,1,6,2,9,18,11,4,34,15,16,3]),([w8,w19,w1,w0,w5,w7],[33,6,2,1,21,22,17,106,117,109,13,10]),([w58,w3,w1,w0,w5,w2],[7,1,2,4,3,6,38,5,17,21,27,13,29,22,12,122,106]),([w24,w3,w1,w0,w5,w7],[7,4,3,1,2,6,27,5,17,21,106,12,13,10,117]),([w10,w1,w0,w7,w9,w2],[4,3,1,23,2,5,6,13,20,7,54,33,12,63,37,47,0]),([w13,w3,w1,w11,w17,w4],[3,1,2,4,31,32,112,10,53,7,33,59,23,6]),([w45,w1,w0,w7,w9,w2],[4,7,2,3,1,5,13,20,6,19,22,10,59,12,61,26,41,57,109,0]),([w3,w1,w0,w7,w99,w9],[2,7,4,1,3,5,13,20,41,6,19,22,50,10,12,36,26,35,28,131]),([w58,w3,w1,w0,w6,w2],[1,2,4,3,6,61,5,109,16,63,20,11,7,15,68,12,106,0]),([w12,w8,w19,w1,w0,w5],[6,1,3,2,19,33,17,21,106,111,60,107,135])]
noncomputable def stop_G5x9:=[([w12,w24,w3,w1,w0,w6],[4,3,2,6,1,8,5,10,28,117,12,16,40,11,19,43,106,124]),([w53,w24,w3,w1,w0,w6],[4,1,3,2,6,8,5,10,28,117,12,16,40,11,7,43,106,124]),([w8,w66,w1,w0,w6,w4],[3,1,4,33,5,54,2,138,6,106,194,143]),([w10,w1,w0,w17,w7,w6],[3,1,33,4,2,107,16,5,7,12,10,47,63,106,163]),([w53,w24,w3,w1,w0,w5],[4,7,1,3,2,6,38,27,5,17,21,10,12,13,106,135,124]),([w12,w24,w3,w1,w0,w5],[4,6,1,3,2,19,27,5,17,21,106,10,12,60,135]),([w159,w3,w0,w5,w2,w4],[7,2,4,21,1,44,9,6,17,38,27,5])]
noncomputable def stop_G5x10:=[([w12,w8,w1,w0,w6,w18],[3,42,5,1,20,53,127,47,2,60,6,23,111]),([w15,w3,w1,w0,w7,w2],[8,1,32,2,3,4,50,7,5,20,12,109,117,0]),([w66,w1,w0,w9,w2,w4],[1,4,13,2,23,6,3,45,56,33,12,10,108,194,106,220,109]),([w8,w1,w0,w7,w6,w18],[42,2,3,1,54,20,53,120,13,10,23,5,47,106]),([w19,w35,w0,w6,w2,w4],[3,4,6,42,5,30,111,117,40,112]),([w3,w1,w7,w9,w2,w25],[2,7,12,1,43,41,28,5,46,6,13,50,35,4]),([w105,w13,w3,w1,w7,w2],[2,7,4,1,6,5,36,39,3,33,18,49,12,13,20,44,22,26,111]),([w8,w3,w1,w120,w0,w4],[2,15,4,3,18,8,43,9,5,6,16,34,1,115,112]),([w1,w0,w69,w9,w2,w4],[1,20,6,3,23,2,45,11,56,54,33,12,10,129,108,106,131])]
noncomputable def stop_G5x11:=[([w10,w35,w0,w6,w2,w4],[3,4,42,6,37,107,5,111,23,106]),([w8,w13,w3,w1,w0,w7],[9,22,4,5,2,6,18,1,3,13,19]),([w113,w35,w0,w6,w2,w4],[4,33,23,2,6,5,117,111,3,42,112,131]),([w48,w8,w1,w0,w7,w6],[3,33,1,6,2,54,120,5,106,13,10,23]),([w8,w1,w0,w69,w6,w4],[3,1,54,33,5,127,2,106,144,120]),([w15,w3,w0,w21,w2,w4],[7,2,4,21,9,5,44,6,24,1,106,107])]
noncomputable def stop_G5x12:=[([w10,w1,w0,w47,w20,w2],[3,27,42,1,47,5,107,111,13,2,10,106]),([w3,w1,w0,w194,w82,w2],[2,7,27,3,41,1,46,5,28,13,29,6,22,10,36,106,122]),([w53,w3,w1,w0,w17,w9],[5,1,7,3,4,2,34,10,26,16,23,61,6,22,30,12,55,116,129,0]),([w12,w3,w1,w0,w17,w9],[5,1,3,4,6,2,34,10,26,25,16,23,61,11,19,30,12,14,129,0]),([w3,w27,w1,w7,w9,w2],[2,4,1,43,3,6,59,28,5,16,20,7,10,12,50,15,35,0]),([w8,w3,w1,w0,w7,w9],[2,4,22,3,1,5,6,20,12,26,25,13,47,57,19,10,14,0]),([w24,w3,w1,w0,w7,w9],[2,4,22,3,1,5,6,20,12,26,13,47,57,19,10,49,116,0])]
noncomputable def stop_G5x13:=[([w13,w3,w1,w7,w100,w2],[2,39,4,7,5,26,6,18,111,12,13,20,19,22,1]),([w3,w1,w80,w9,w2,w4],[2,4,1,53,3,14,5,74,51,20,30,34,12,10,26,106,110,108,107]),([w13,w22,w3,w1,w7,w2],[2,4,8,1,46,3,6,5,33,36,7,16,20,107,0]),([w3,w1,w0,w201,w50,w2],[2,4,3,7,1,41,5,15,28,16,20,22,10,36,12,106,122]),([w75,w3,w1,w9,w2,w4],[2,4,1,3,7,59,5,19,6,12,10,13,20,44,26,106,130,107]),([w13,w15,w3,w6,w2,w4],[6,2,4,1,3,44,8,5,30,12,10,16,15,34,20,26,110,0]),([w13,w3,w1,w7,w9,w2],[2,4,3,7,1,5,59,49,6,10,12,13,20,19,22,68,26,113,0]),([w58,w3,w1,w0,w9,w2],[5,4,1,7,3,2,61,19,10,26,13,63,20,6,30,22,68,12,113,0]),([w12,w3,w1,w0,w68,w2],[6,1,2,4,14,5,18,11,16,20,15,3,49,9,106,124]),([w3,w1,w130,w9,w2,w4],[2,12,1,31,6,3,25,46,16,5,7,30,36,4,35,112]),([w8,w3,w41,w0,w6,w4],[2,6,3,1,4,22,5,106,20,12,26,13,34,74,10,19,126])]
noncomputable def stop_G5x14:=[([w3,w1,w23,w7,w9,w2],[2,4,6,3,1,5,59,28,16,20,7,34,50,15,10,36,12,35,26]),([w141,w3,w1,w0,w50,w2],[3,2,4,7,1,8,5,15,10,16,20,19,12,106,124,113,135]),([w12,w3,w1,w0,w50,w2],[3,2,4,6,1,8,5,10,16,20,11,19,15,12,106,124,114,135]),([w109,w3,w1,w0,w47,w2],[2,7,27,1,46,5,6,18,48,3,29]),([w13,w3,w1,w11,w7,w2],[2,3,4,1,31,32,7,59,107,5,12,13,33,20,6]),([w14,w15,w3,w6,w2,w4],[2,4,1,11,44,3,43,5,6,30,12,10,20,26,106,107,0]),([w3,w1,w0,w7,w50,w2],[2,4,3,7,1,28,5,15,16,20,22,10,36,12,35,106,117,116])]
noncomputable def stop_G5x15:=[([w3,w1,w0,w21,w7,w2],[2,7,1,4,9,5,6,24,3,36,13,107]),([w3,w1,w0,w80,w7,w2],[2,11,1,4,9,5,50,18,107,114,113]),([w14,w3,w1,w7,w9,w2],[2,4,1,3,7,5,59,28,6,10,12,13,20,19,22,35,26,113,0]),([w12,w3,w1,w0,w6,w70],[3,2,4,6,1,40,35,5,10,16,117,11,19,12,106,114]),([w8,w3,w35,w0,w6,w4],[6,3,2,1,14,4,40,5,28,106,10,117,115,116]),([w8,w3,w1,w0,w133,w4],[2,3,1,14,15,4,5,28,20,6,26,16,22,34,10,8,116,112]),([w12,w8,w33,w3,w1,w0],[24,5,19,6,9,4,2,1,3,60]),([w15,w3,w0,w7,w9,w2],[2,4,7,3,1,5,50,13,6,19,22,20,10,12,30,26,113,0]),([w60,w3,w1,w0,w6,w4],[4,2,3,1,6,57,5,106,16,47,11,7,34,69,10,109,110,0]),([w3,w1,w0,w7,w6,w70],[2,3,4,6,1,41,5,28,16,11,22,10,36,12,35,117,106]),([w3,w1,w0,w7,w6,w205],[2,39,49,4,6,5,41,1,28,16,11,7,35,106,117]),([w12,w3,w1,w0,w5,w70],[6,1,3,2,19,4,5,17,21,27,106,10,60,135,124])]
noncomputable def stop_G5x16:=[([w13,w1,w0,w69,w2,w4],[6,23,2,1,11,18,45,54,33,42,3,106,129]),([w24,w3,w1,w0,w5,w29],[2,7,4,3,1,6,27,5,17,21,38,29,12,13,10,106,116]),([w3,w1,w0,w17,w7,w9],[2,7,4,1,3,5,16,20,41,6,22,34,50,12,10,36,26,28,35,131]),([w8,w15,w3,w0,w6,w4],[6,2,3,1,4,40,5,115,20,12,30,26,34,23,43,10,106,0]),([w3,w1,w68,w9,w2,w4],[2,4,1,7,3,36,5,15,16,20,44,34,12,10,55,26,112,150]),([w36,w3,w1,w7,w9,w2],[2,6,1,4,5,7,41,28,3,10,36,12,13,20,19,50,22,35,26]),([w24,w3,w1,w0,w6,w29],[2,4,3,1,15,8,5,11,28,20,12,16,40,7,10,106,116]),([w48,w1,w0,w6,w136,w4],[3,62,6,1,20,53,23,47,106,5,7,113,131,109]),([w73,w1,w0,w47,w20,w2],[3,42,1,6,13,47,53,5,2,27,10,106,131,107,111])]
noncomputable def stop_G5x17:=[([w24,w15,w3,w0,w5,w4],[7,4,3,1,5,17,6,27,19,21,38,29,12,26,10,106]),([w24,w15,w3,w0,w6,w4],[6,4,2,3,8,1,5,106,20,12,30,26,11,34,40,43,10,0]),([w8,w3,w1,w0,w6,w29],[2,3,1,14,15,4,40,28,20,6,16,33,106,22,10,116]),([w8,w3,w1,w0,w6,w132],[2,3,1,14,15,4,57,20,6,16,33,47,106,22,10,8,116]),([w115,w1,w0,w47,w20,w2],[6,3,27,42,1,2,41,117,16,7,10,57,106,111]),([w13,w1,w0,w7,w2,w18],[7,1,23,2,20,5,6,9,3,13,53,4])]
noncomputable def stop_G5x18:=[([w108,w3,w1,w21,w2,w4],[7,3,21,2,4,1,5,19,106,13,20,12,10,26,110,107,108]),([w10,w1,w0,w17,w9,w4],[1,3,4,23,2,5,6,16,7,30,45,33,10,47,37,63,0]),([w150,w3,w1,w6,w2,w4],[3,2,4,1,53,25,32,5,51,20,44,34,28,35,110,109,108]),([w13,w19,w1,w0,w7,w2],[9,7,4,2,5,1,6,18,3,13,19,22]),([w45,w1,w0,w17,w9,w4],[1,7,2,3,4,5,16,23,6,22,30,34,12,59,10,57,26,41,61,129]),([w15,w3,w0,w6,w29,w2],[6,2,40,50,4,3,1,5,34,15,20,10,12,26,111]),([w30,w1,w0,w17,w9,w4],[174]),([w3,w1,w0,w6,w202,w4],[2,3,4,1,6,41,5,35,16,11,22,34,36,115,10,110,109]),([w13,w3,w41,w6,w2,w4],[2,4,1,6,3,7,5,36,19,12,10,33,20,15,34,26,110,108]),([w88,w3,w0,w50,w2,w4],[3,1,2,4,7,30,22,106,6,34,20,10,112]),([w13,w66,w1,w0,w2,w4],[9,18,13,4,6,2,5,1,3,60]),([w13,w3,w1,w7,w16,w2],[2,52,4,7,9,5,1,36,18,13,19,22,114,0])]
noncomputable def stop_G5x19:=[([w76,w3,w1,w5,w2,w4],[3,2,6,4,1,44,21,17,5,27,38,16,29,15,26,106,122]),([w19,w1,w0,w17,w9,w4],[1,7,2,3,4,5,16,23,37,6,22,30,34,12,33,10,57,26,41,61]),([w45,w1,w0,w6,w99,w4],[2,3,4,1,6,8,41,5,16,11,7,34,12,10,117]),([w110,w3,w1,w5,w2,w4],[3,2,6,4,1,36,44,5,21,16,17,29,15,27,18,26,106,122]),([w76,w3,w1,w6,w2,w4],[2,3,4,1,6,70,31,5,106,16,23,20,44,15,109,0]),([w14,w3,w1,w7,w16,w2],[2,4,1,9,5,7,18,3,52,13,19,22,109,114,107,0]),([w110,w3,w1,w6,w2,w4],[3,2,4,1,36,6,70,5,16,20,44,15,34,26,106,109]),([w3,w1,w0,w68,w7,w2],[2,7,4,1,36,5,15,18,16,20,3,49,9,106,116])]
noncomputable def stop_G5x20:=[([w13,w10,w1,w0,w7,w2],[4,1,23,2,5,7,54,3,37,47,13,20,33,42]),([w75,w3,w1,w0,w7,w2],[2,4,7,9,5,1,6,18,3,36,13,107]),([w140,w3,w1,w0,w82,w2],[7,3,2,27,22,1,8,5,46,10,13,29,6,124,113,135]),([w14,w3,w41,w6,w2,w4],[2,4,1,7,11,3,5,19,64,12,10,106,37,20,26,130,107]),([w58,w3,w1,w0,w7,w2],[7,4,2,3,48,5,26,39,1,20,6,22,12]),([w12,w8,w32,w3,w1,w0],[5,26,1,6,3,2,4,34,10,20,15,12,40,23,19,14,16,11,0]),([w8,w3,w1,w0,w7,w16],[2,22,9,4,5,18,1,6,13,19,28,3,0]),([w15,w3,w27,w6,w2,w4],[2,4,1,6,30,5,43,3,20,44,12,10,50,26,106,130,107]),([w15,w3,w23,w6,w2,w4],[2,6,1,4,3,30,43,5,16,15,34,20,44,12,10,50,26,130])]
noncomputable def stop_D5:=(BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BN (BL stop_G5x2) (BL stop_G5x3)) (BN (BL stop_G5x4) (BL stop_G5x5)))) (BN (BN (BN (BL stop_G5x6) (BL stop_G5x7)) (BN (BL stop_G5x8) (BL stop_G5x9))) (BN (BL stop_G5x10) (BL stop_G5x11)))) (BN (BN (BL stop_G5x12) (BN (BL stop_G5x13) (BN (BL stop_G5x14) (BL stop_G5x15)))) (BN (BN (BL stop_G5x16) (BL stop_G5x17)) (BN (BL stop_G5x18) (BN (BL stop_G5x19) (BL stop_G5x20))))))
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
set_option maxHeartbeats 0 in theorem stop_C5x13 : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x14 : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x15 : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x16 : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x17 : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x18 : K true stop_T stop_t 4 stop_D4 stop_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x19 : K true stop_T stop_t 4 stop_D4 stop_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x20 : K true stop_T stop_t 4 stop_D4 stop_G5x20 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LL stop_B stop_W stop_I4 stop_C5x3)) (LN (LL stop_B stop_W stop_I4 stop_C5x4) (LL stop_B stop_W stop_I4 stop_C5x5)))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x6) (LL stop_B stop_W stop_I4 stop_C5x7)) (LN (LL stop_B stop_W stop_I4 stop_C5x8) (LL stop_B stop_W stop_I4 stop_C5x9))) (LN (LL stop_B stop_W stop_I4 stop_C5x10) (LL stop_B stop_W stop_I4 stop_C5x11)))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x12) (LN (LL stop_B stop_W stop_I4 stop_C5x13) (LN (LL stop_B stop_W stop_I4 stop_C5x14) (LL stop_B stop_W stop_I4 stop_C5x15)))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x16) (LL stop_B stop_W stop_I4 stop_C5x17)) (LN (LL stop_B stop_W stop_I4 stop_C5x18) (LN (LL stop_B stop_W stop_I4 stop_C5x19) (LL stop_B stop_W stop_I4 stop_C5x20))))))
noncomputable def stop_G6x0:=[([w10,w1,w0,w5,w9,w2,w4],[4,1,3,29,2,6,7,45,5,17,21,13,33,12,10,37,171,151,106,168]),([w114,w1,w0,w5,w2,w4],[111,9,33,63,108,19,23,4,6,24,3,94,17,42,107,106,0]),([w45,w1,w0,w5,w9,w2,w4],[4,1,7,2,3,6,5,17,19,21,27,38,13,29,30,59,12,10,41,26,128,136,112,135,0]),([w3,w1,w0,w21,w16,w2,w4],[2,7,4,1,8,9,5,24,6,19,130,13,14,110,0]),([w8,w3,w1,w0,w7,w6],[2,14,39,15,48,4,1,9,5,57,154,18,142,120,22,106,143,107,0]),([w3,w1,w0,w6,w100,w2,w4],[2,4,18,6,41,8,5,11,26,39,111,20,15,34,12,109])]
noncomputable def stop_G6x1:=[([w10,w1,w0,w6,w9,w2,w4],[4,1,3,2,6,23,5,45,16,20,51,7,54,77,33,12,10,108,160,106,107,0]),([w8,w10,w1,w0,w5,w6,w4],[3,1,33,45,17,125,21,106,16,5,10,144,107,0]),([w1,w0,w6,w9,w2,w18,w4],[1,20,5,3,6,23,53,45,2,7,123,54,77,42,12,10,4,106,127,118,120,0]),([w45,w1,w0,w6,w9,w2,w4],[4,1,2,3,6,40,5,16,23,20,11,7,15,34,43,59,12,10,26,109,108,112,117,0]),([w3,w1,w0,w6,w204,w2,w4],[2,3,4,1,14,120,40,5,15,20,34,12,10,26,111,110,106,109]),([w3,w1,w0,w6,w133,w2,w4],[2,3,4,1,14,111,61,6,5,20,15,34,12,10,26,110,115,106,109,0]),([w42,w3,w1,w0,w5,w2,w52],[28,2,7,4,24,15,9,8,112,126,25,13,106])]
noncomputable def stop_G6x2:=[([w43,w10,w1,w0,w6,w2,w4],[26,3,18,42,111,63,107,1,5,34,23,0]),([w10,w1,w0,w7,w6,w2,w4],[3,4,42,177,111,39,107,1,37,47,125,106]),([w12,w3,w1,w0,w11,w6,w2],[2,4,1,3,31,40,35,32,53,107,51,5,20,6,19,12,114,183]),([w14,w15,w3,w5,w16,w2,w4],[5,4,1,30,21,9,7,38,2,19,17,27,6,13,93,108,110]),([w12,w3,w1,w0,w17,w6],[127,5,3,14,4,6,9,2,61,48,1,18,31,30,8,120,117,179,142,0]),([w48,w8,w1,w0,w6,w4],[106,3,1,62,6,47,23,5,2,9,48,18,125,54,20,109,0]),([w3,w1,w0,w7,w131,w6,w2],[2,14,4,3,32,5,111,41,20,109,10,1,12,28,132,120,0]),([w48,w8,w1,w0,w5,w4],[106,3,1,6,5,60,47,23,17,9,62,21,24,45,67,110,143,108]),([w38,w3,w1,w0,w46,w5,w4],[35,2,7,9,39,27,112,3,25,107,13,11,19,52,106,124,126,115])]
noncomputable def stop_G6x3:=[([w49,w1,w0,w5,w9,w2,w4],[4,1,7,2,3,29,6,45,5,17,21,13,30,59,12,10,37,109,136,112,202,0]),([w3,w1,w191,w11,w5,w2,w4],[2,4,1,31,25,11,8,22,108,3,14,13,106]),([w14,w3,w35,w0,w5,w2,w4],[2,4,1,8,7,9,5,24,114,3,17,11,106,27,111,0]),([w19,w1,w0,w7,w6,w2,w4],[3,4,5,48,42,111,39,26,117,1,41,57]),([w12,w3,w1,w0,w6,w2,w25],[2,1,6,40,35,5,18,9,11,46,16,19,12,49,3,4,106,116]),([w19,w1,w0,w5,w9,w2,w4],[4,1,7,2,3,6,5,17,19,21,27,38,13,29,30,33,12,10,41,26,161,136,112,111,135]),([w12,w3,w1,w0,w6,w16,w2],[5,4,52,18,6,40,9,2,1,109,11,15,43,35,107,113,176,0]),([w19,w1,w0,w6,w9,w2,w4],[4,1,3,6,2,40,5,16,23,20,11,7,15,34,70,33,12,10,26,161,125,112,117,0]),([w43,w19,w1,w0,w6,w2,w4],[26,5,61,111,3,42,117,1,18,34,40,0]),([w3,w1,w0,w7,w6,w2,w25],[2,6,1,41,5,9,11,18,28,46,49,16,7,12,3,4,106,124,0]),([w3,w1,w0,w7,w6,w16,w2],[2,4,6,52,18,9,5,1,111,11,82,15,114,109,137,107,172,0])]
noncomputable def stop_G6x4:=[([w1,w0,w6,w2,w51,w4],[106,1,3,37,51,23,54,33,4,2,18,5,219,7,160,20,173,0]),([w1,w0,w6,w2,w101,w4],[106,1,3,62,125,54,23,47,48,2,5,18,110,0]),([w32,w3,w1,w6,w2,w25,w4],[1,2,12,3,31,28,75,6,35,46,118,14,49,16,5,30,11,4,112,108]),([w8,w19,w1,w0,w5,w6,w4],[3,1,17,33,6,125,21,38,112,16,5,10,110,109,106,0]),([w24,w3,w1,w0,w5,w6,w4],[4,3,2,1,6,49,106,21,38,118,27,16,112,10,110,0])]
noncomputable def stop_G6x5:=[([w3,w1,w0,w11,w20,w2,w4],[2,27,1,8,25,31,3,11,110,13,106,6,7,107,115]),([w8,w13,w3,w1,w0,w6,w4],[2,18,4,15,9,5,11,1,40,3,28,16,23,34,14,69,121,0]),([w12,w32,w3,w1,w0,w5,w2],[5,4,6,1,3,17,30,38,21,27,10,26,19,14,8,16,29,11,15,12,135,109,124,0]),([w8,w3,w1,w0,w20,w4],[106,1,3,2,6,19,28,8,46,39,27,14,18,112,13,115,110,0])]
noncomputable def stop_G6x6:=[([w3,w1,w0,w11,w21,w2,w4],[2,4,1,8,31,21,7,32,9,110,114,13,6,11,107]),([w3,w1,w0,w195,w21,w2,w4],[2,7,4,21,89,9,5,105,107,26,36,1,113,110]),([w12,w22,w3,w1,w0,w6,w2],[4,2,65,1,8,46,35,6,5,11,107,16,40,20,3,30,114,183]),([w19,w1,w0,w17,w6,w4],[3,31,62,4,18,6,2,9,48,41,5,125,61,167,112,110,0]),([w3,w1,w0,w6,w29,w2],[120,2,1,14,3,4,15,8,9,5,41,11,18,111,32,109,0]),([w3,w1,w0,w6,w132,w2],[120,119,32,1,49,3,4,2,109,111,33,28,106,0]),([w12,w32,w3,w1,w0,w6,w2],[5,4,3,1,6,61,2,34,10,26,14,8,16,63,20,11,30,15,68,12,127,114,117,0]),([w8,w13,w3,w1,w0,w5,w4],[4,2,22,24,8,9,6,5,38,27,3,13,17,19,14,69,106,115]),([w3,w1,w0,w46,w20,w2,w4],[2,11,1,8,25,31,3,22,106,110,13,6,107,115])]
noncomputable def stop_G6x7:=[([w56,w1,w0,w11,w5,w2,w4],[58,1,37,45,3,23,5,72,17,107,108,53,106,129]),([w3,w55,w0,w11,w5,w2,w4],[2,27,24,8,7,25,5,21,30,106,110,6,50,108,107]),([w3,w90,w0,w11,w5,w2,w4],[2,4,8,7,25,3,107,110,13,106,114,11,1,116]),([w22,w3,w1,w0,w7,w6,w2],[4,2,65,1,46,41,3,6,28,11,16,5,20,71,50,111,107,132,137,0]),([w32,w3,w1,w0,w7,w6,w2],[4,2,3,6,1,41,5,28,14,16,20,11,34,50,15,10,36,12,35,26,137,132,120,0]),([w73,w1,w0,w46,w5,w2,w4],[1,37,3,7,23,106,17,5,13,72,108,51,107,201,131,0])]
noncomputable def stop_G6x8:=[([w10,w1,w0,w17,w6,w4],[3,1,4,33,9,6,2,5,45,37,125,18,63,51,144,162,221,106,107,0]),([w28,w10,w1,w0,w16,w2,w4],[4,9,6,2,5,30,109,111,7,1,29]),([w15,w3,w0,w6,w2,w4],[123,31,2,8,15,18,32,3,5,30,9,50,175,39,4,109,0]),([w3,w1,w0,w6,w206,w4],[106,1,3,2,4,8,111,6,14,9,18,112,11,115,114,142]),([w3,w1,w0,w5,w7,w9,w2],[2,4,7,1,3,6,5,17,21,38,27,13,29,19,50,22,10,14,12,25,26,109,132,116,0]),([w1,w0,w5,w51,w25,w4],[106,1,37,7,23,5,6,17,81,24,125,60,42,4,26]),([w3,w1,w0,w6,w99,w9,w4],[2,1,4,3,6,40,5,16,23,20,11,7,15,34,43,12,14,10,26,127,123,118,106,120,0]),([w3,w55,w0,w6,w16,w2,w4],[5,4,18,9,2,30,8,1,6,7,123,14,50])]
noncomputable def stop_G6x9:=[([w3,w1,w0,w11,w7,w6,w2],[2,4,1,41,31,3,32,53,28,51,5,20,66,6,7,10,12,111,107,132,137,0]),([w22,w3,w1,w0,w20,w2,w4],[8,1,65,2,27,6,3,110,126,106,11,16,30,115,114]),([w8,w3,w1,w23,w0,w6,w4],[2,1,4,15,9,5,11,18,57,16,47,34,3,8,43,14,146,0]),([w13,w3,w1,w0,w17,w4],[5,7,9,18,31,4,2,36,6,48,121,192,8,55,3,129,116,126,118,0]),([w3,w1,w0,w11,w82,w2,w4],[2,27,1,8,31,3,7,32,112,126,13,29,6,22,10,106,114]),([w3,w1,w0,w7,w16,w2],[111,9,7,18,50,4,2,5,172,1,52,25,32,109,114,137,0]),([w8,w3,w1,w23,w0,w5,w4],[4,2,6,1,28,9,5,11,24,31,146,27,16,17,3,43,106])]
noncomputable def stop_G6x10:=[([w12,w8,w3,w1,w0,w5],[138,6,21,5,1,14,8,17,4,9,19,106,24,107,142,0]),([w8,w10,w1,w0,w5,w4],[106,3,1,9,5,47,23,17,11,19,62,21,24,45,13,6,107,111,108]),([w8,w3,w1,w0,w5,w7],[143,2,6,24,14,3,28,9,27,5,11,1,106,17,52,116,154,0]),([w13,w3,w1,w0,w7,w2,w4],[4,2,7,9,5,48,36,6,8,55,109,3,113,22,68,1]),([w12,w8,w3,w1,w0,w6],[5,39,4,48,15,1,14,9,2,40,193,3,18,106,127,28,19,138,154,142,117,0]),([w8,w10,w1,w0,w6,w4],[106,3,1,4,47,23,9,5,2,51,18,33,125,16,6,222,107,0]),([w19,w1,w0,w6,w16,w2,w4],[4,1,6,2,52,40,9,5,18,109,11,15,34,108,110,125,0]),([w146,w3,w1,w0,w20,w2,w4],[22,1,2,27,6,3,28,5,46,35,14,8,120,13,29,19,36,10,106,110,107,108])]
noncomputable def stop_G6x11:=[([w24,w3,w1,w0,w5,w4],[106,1,3,2,7,4,28,8,9,6,39,27,19,21,24,38,112,13]),([w3,w1,w0,w21,w9,w2,w4],[2,4,1,7,9,5,6,24,19,13,3,21,8,14,106,110,130,165,107,0]),([w8,w19,w1,w0,w5,w4],[112,3,1,5,9,6,57,40,17,19,62,21,24,38,13,110,111,108]),([w10,w1,w0,w6,w16,w2,w4],[4,1,52,29,23,2,5,6,45,109,51,108,9,18,106,125,0]),([w8,w19,w1,w0,w6,w4],[112,3,1,5,62,4,57,40,6,9,2,48,18,125,106,110,0]),([w3,w1,w0,w7,w9,w2],[2,32,7,3,8,1,9,41,28,5,48,6,4,22,39,137,50,36,35,155,0]),([w24,w3,w1,w0,w6,w4],[106,1,3,2,4,28,8,6,9,48,39,49,18,112,118,110,0]),([w3,w1,w0,w20,w135,w2,w4],[2,6,27,1,19,40,3,5,46,123,13,23,29,43,14,10,9,106,110,120,107,0])]
noncomputable def stop_G6x12:=[([w3,w27,w1,w0,w17,w6,w4],[2,18,9,4,5,6,41,1,35,106,16,11,3,66,30,36,121,0]),([w43,w3,w1,w0,w21,w2,w4],[7,4,2,9,5,6,24,21,107,26,113,1,13,19,36,109,110,0]),([w3,w1,w0,w17,w7,w6],[120,2,14,3,9,18,15,4,5,41,11,1,127,7,28,163,107,154,0]),([w48,w8,w1,w0,w5,w6,w4],[3,1,33,6,45,17,125,21,67,5,20,10,144,106,110,0]),([w3,w1,w122,w0,w20,w2,w4],[2,6,1,8,65,22,3,106,126,110,13,115,107,114])]
noncomputable def stop_G6x13:=[([w44,w49,w1,w0,w11,w2,w4],[4,1,29,8,37,2,3,45,7,5,11,13,30,12,10,110,109]),([w14,w15,w3,w0,w5,w2,w4],[5,8,4,24,9,7,17,38,44,6,3,30,106,93,27,108,107,0]),([w3,w1,w23,w0,w17,w6,w4],[2,1,6,4,9,5,11,18,41,35,16,15,30,34,3,14,28,121,0]),([w77,w1,w0,w5,w2,w52],[106,24,131,3,22,37,8,6,38,112,21,4,58]),([w28,w15,w3,w1,w0,w2,w4],[2,3,4,50,5,30,32,39,109,26,114,1,7,29,44,12,135]),([w38,w1,w0,w11,w5,w18,w4],[5,47,58,7,39,23,17,29,3,60,106,1,6,11,72,129,116]),([w3,w41,w0,w6,w2,w4],[119,32,31,3,7,2,4,1,19,6,191,39,118,5,12,109,110,0]),([w3,w1,w41,w0,w6,w2,w4],[2,3,32,31,1,28,4,119,35,5,7,36,12,10,191,110,0]),([w8,w59,w3,w1,w0,w6,w4],[3,2,55,1,4,6,57,5,127,117,16,47,34,96,138,154,112]),([w8,w28,w3,w1,w0,w6,w4],[3,2,4,6,138,57,5,14,115,117]),([w86,w15,w3,w0,w5,w2,w4],[5,27,24,7,21,9,2,1,6,4,17,44,38,3,106,107,0])]
noncomputable def stop_G6x14:=[([w10,w1,w0,w11,w6,w2,w4],[4,1,3,29,23,37,45,106,53,2,5,10,148,166]),([w10,w1,w0,w79,w5,w2,w4],[4,1,23,3,2,6,37,7,17,107,13,106,5,136,111]),([w10,w1,w0,w46,w5,w2,w4],[1,37,3,2,7,23,106,22,13,17,107,5,108,51,158,111,0]),([w10,w1,w0,w94,w5,w2,w4],[4,24,23,5,7,17,37,6,107,111,106,39,136]),([w39,w49,w1,w0,w5,w2,w4],[2,45,7,3,4,29,1,6,17,21,5,8,13,12,10]),([w12,w3,w1,w0,w6,w2,w34],[3,2,14,4,35,117,8,106,120,16,54,19,12,115,110,107]),([w15,w3,w1,w0,w6,w2,w4],[2,3,32,31,1,8,4,123,6,5,40,20,43,12,10,110,175,0]),([w12,w3,w1,w0,w6,w2,w102],[3,2,14,4,1,6,40,106,28,16,33,23,20,19,15,12,97,120,109,117,179,142]),([w8,w3,w1,w0,w20,w6,w4],[3,1,2,14,6,115,106,16,112,10,107,110,142,0])]
noncomputable def stop_G6x15:=[([w15,w10,w1,w0,w5,w2,w4],[3,4,29,23,45,1,2,5,30,56,17,44,21,12,10,145,108,109,0]),([w1,w0,w11,w6,w2,w18,w4],[1,29,2,23,25,45,3,20,106,6,7,53,51,10,5,127,107]),([w8,w1,w0,w6,w18,w4],[106,3,1,2,81,9,47,23,11,5,48,18,115,20,6,111,0]),([w3,w1,w0,w11,w5,w7,w2],[2,4,1,25,31,3,32,7,13,5,17,29,11,52,10,12,109,114,132,107,137]),([w3,w1,w0,w11,w98,w2,w4],[2,4,18,8,25,7,3,110,106,13,11,107,114,116]),([w14,w3,w1,w0,w17,w6,w4],[5,1,4,9,2,53,18,25,112,6,3,51,71,7,36,35,146,0]),([w3,w1,w0,w7,w6,w2,w34],[2,3,1,41,4,14,28,15,127,16,33,20,22,103,10,12,106,111,132,107]),([w3,w1,w0,w46,w6,w2,w4],[2,9,1,3,11,8,25,106,110,16,107,6,7,115,113]),([w3,w1,w0,w94,w6,w2,w4],[2,4,18,6,8,39,110,111,106,11,114,115,109,116]),([w3,w1,w0,w7,w6,w2,w102],[2,3,4,14,1,6,57,127,16,33,47,20,22,15,10,12,86,106,154,132,163]),([w3,w1,w0,w93,w6,w2,w4],[2,9,1,6,28,3,8,112,46,16,15,7,10,106,118,113,109]),([w3,w1,w0,w79,w6,w2,w4],[2,4,1,6,25,8,3,110,106,16,11,7,107,115,113]),([w15,w118,w1,w0,w5,w2,w4],[1,29,3,4,23,45,2,30,5,7,33,56,17,44,21,12,10,204,128,108,0])]
noncomputable def stop_G6x16:=[([w49,w1,w0,w11,w6,w2,w4],[4,1,2,8,37,29,3,45,53,5,51,6,7,12,10,110,109]),([w107,w49,w1,w0,w5,w2,w4],[37,4,29,3,17,6,63,5,19,30,45,1,52,12,10,107,111]),([w19,w1,w0,w11,w6,w2,w4],[4,1,2,3,31,40,41,32,53,110,51,6,7,10,161,106,112]),([w39,w3,w1,w0,w6,w2,w4],[2,4,3,1,6,41,31,28,119,106,16,5,29,11,7,15,36,12,10,35,115]),([w3,w1,w0,w6,w2,w52],[120,112,18,3,15,14,2,8,1,111,20,11,114,106,109]),([w12,w3,w1,w0,w6,w9,w2],[5,4,3,1,6,40,2,34,10,26,16,23,20,11,19,15,43,14,12,35,127,137,117,0]),([w53,w3,w1,w0,w6,w9,w2],[5,4,1,3,6,8,2,34,10,26,16,40,20,11,7,15,43,55,12,35,127,137,113,117,0]),([w13,w3,w1,w0,w17,w6,w4],[5,18,11,4,9,2,15,1,3,16,7,34,14,36,8,126,192,0]),([w153,w3,w1,w0,w6,w2,w4],[3,2,4,1,14,6,9,5,48,40,111,15,10,109,120]),([w3,w35,w0,w6,w2,w4],[120,2,30,4,187,14,46,8,6,5,3,20,109,0]),([w3,w1,w35,w0,w6,w2,w4],[2,3,4,1,65,8,117,111,12,115,106,114,116,0]),([w3,w1,w0,w6,w2,w213],[120,112,18,3,15,14,2,8,1,111,20,11,114,106,109]),([w3,w1,w0,w7,w6,w100,w2],[2,4,6,5,41,11,26,39,111,20,18,34,15,12,8,1,28,137,109,0])]
noncomputable def stop_G6x17:=[([w39,w10,w1,w0,w5,w2,w4],[45,3,4,29,2,1,6,7,17,21,5,23,13,12,10]),([w10,w1,w0,w5,w2,w52],[106,111,9,3,37,23,5,6,24,17,4,22,108]),([w10,w1,w35,w0,w5,w2,w4],[3,4,1,63,42,23,17,30,111,107,5,37,136,106,0]),([w112,w3,w1,w11,w5,w2,w4],[1,31,25,32,4,108,8,74,3,66,106]),([w53,w3,w1,w0,w5,w9,w2],[5,4,19,1,3,6,17,38,21,27,10,26,13,29,30,55,12,35,113,109,135,124,0]),([w3,w1,w0,w96,w6,w2,w4],[2,4,3,1,6,8,31,123,16,5,29,11,15,12,10,106,108,110,114]),([w3,w1,w0,w7,w6,w9,w2],[2,4,3,6,1,5,16,20,11,34,7,15,10,14,12,8,26,137,132,114,120,0]),([w145,w3,w1,w0,w6,w2,w4],[3,2,4,1,106,25,6,118,14,16,112,20,30,15,36,10,35,109,113]),([w12,w3,w1,w0,w5,w9,w2],[5,4,19,6,1,3,17,38,21,27,10,26,60,29,30,14,12,35,114,109,135,124,0]),([w8,w3,w1,w0,w5,w7,w6],[2,3,4,1,15,14,27,17,21,106,143,29,6,33,10,28,116,138,0]),([w162,w1,w0,w46,w5,w2,w4],[7,46,1,37,8,16,17,45,3,5,13,112,117,128,108]),([w113,w1,w35,w0,w5,w2,w4],[4,3,1,35,42,23,30,17,111,117,5,37,136,112,0])]
noncomputable def stop_G6x18:=[([w44,w10,w1,w0,w11,w2,w4],[4,1,29,3,45,23,37,106,13,2,5,10,157,200]),([w28,w3,w1,w0,w9,w2,w4],[2,4,7,3,28,5,19,39,26,135,1,13,29,6,30,36,12,115]),([w59,w3,w1,w0,w9,w2,w4],[2,4,3,1,40,7,28,5,23,19,43,13,117,20,6,50,22,34,36,12,10,26,118,137,116]),([w33,w3,w1,w0,w7,w6,w2],[5,4,6,24,9,41,2,1,21,28,109,53,11,15,36,111,137,0]),([w12,w33,w3,w1,w0,w6,w2],[5,4,1,21,6,35,9,2,109,18,8,61,11,15,68,107,113,0]),([w12,w8,w3,w1,w0,w5,w6],[3,2,1,4,14,6,138,17,21,106,117,33,8,143,124,0]),([w72,w3,w1,w123,w0,w5,w2],[24,2,22,4,8,30,9,38,25,106,13,112,15]),([w3,w55,w0,w5,w9,w2,w4],[2,4,24,7,21,64,9,17,38,30,6,27,50,5,1,14,25,106,0]),([w3,w1,w6,w9,w2,w25,w4],[2,1,12,3,31,70,49,6,46,123,16,23,5,7,11,75,4,112,118,0]),([w8,w3,w1,w92,w0,w6,w4],[2,9,6,4,40,48,28,5,3,22,39,18,10,1,117,116])]
noncomputable def stop_G6x19:=[([w13,w10,w1,w0,w6,w2,w4],[9,18,4,6,2,5,45,51,23,3,16,7,54,33,87,108,0]),([w75,w3,w1,w0,w6,w2,w4],[2,14,4,1,6,5,106,121,107,3,16,119,66,113,0]),([w24,w3,w1,w0,w11,w5,w4],[4,2,1,28,31,3,7,8,112,27,13,6,11,10,107,108,106,150]),([w42,w3,w1,w0,w6,w2,w4],[2,4,1,28,11,9,15,8,18,106,16,112,7,126]),([w3,w1,w0,w7,w9,w2,w4],[2,4,7,3,5,48,39,26,28,117,20,6,50,22,36,12,35,1,116]),([w155,w3,w1,w0,w6,w2,w4],[2,4,1,8,6,14,28,112,18,11,16,20,7,15,86,106,115])]
noncomputable def stop_G6x20:=[([w13,w10,w1,w0,w5,w2,w4],[4,1,23,2,7,5,6,29,33,45,3,13,17,87,42,62,109,106,136,111]),([w42,w10,w1,w0,w5,w2,w4],[47,4,1,2,7,5,23,33,106,37,13,17,58,44,51,22,62,136,109,111]),([w39,w3,w27,w1,w5,w2,w4],[27,5,1,31,3,6,17,21,4,64,43,16,29,7,12,10,15]),([w39,w14,w3,w1,w5,w2,w4],[27,2,1,14,35,3,7,26,5,21,17,11,19,43,6,12,10,13,29,25,107]),([w33,w14,w3,w1,w21,w2,w4],[4,1,5,9,7,2,24,11,19,43,6,13,130,0]),([w32,w14,w3,w1,w6,w2,w4],[4,2,1,32,14,5,28,53,35,43,3,6,141,10,51,20,34,106,110,107,0]),([w8,w3,w1,w0,w6,w16,w4],[2,1,4,52,6,9,40,5,18,115,16,23,11,34,43,28,106,0]),([w13,w3,w1,w0,w5,w7,w2],[2,4,7,1,9,6,5,24,17,14,38,27,3,13,19,22,36,109,107,0])]
noncomputable def stop_G6x21:=[([w13,w3,w1,w5,w9,w2,w4],[2,4,1,3,7,6,59,5,21,17,19,27,38,49,12,10,13,29,44,36,55,26,128]),([w3,w1,w0,w5,w29,w9,w2],[2,4,7,1,3,6,5,17,19,21,38,27,13,29,50,10,14,12,25,26,111,122,116,0]),([w8,w22,w3,w1,w0,w6,w4],[1,2,65,46,4,8,28,112,3,11,16,6,123,110,106]),([w8,w63,w3,w1,w0,w6,w4],[3,2,55,1,8,6,112,28,107,48,16,22,113,106,110,116]),([w8,w32,w3,w1,w0,w6,w4],[2,1,3,4,15,57,5,11,20,12,26,14,8,16,47,34,69,10,123,112,106,142,0]),([w3,w1,w0,w68,w6,w2,w4],[2,4,1,14,6,112,18,11,121,16,106,20,15,3,36,0]),([w12,w19,w1,w0,w5,w6,w2],[3,4,42,1,17,6,109,21,27,117,110,111,182,0]),([w12,w13,w3,w1,w0,w5,w2],[5,19,6,1,4,17,9,8,24,38,3,60,14,68,27,113,107]),([w72,w42,w3,w1,w0,w5,w2],[24,28,2,22,4,9,38,15,8,106,112,25,13,80])]
noncomputable def stop_G6x22:=[([w3,w1,w0,w11,w5,w29,w2],[2,4,1,8,25,7,3,32,5,13,17,29,114,11,14,10,12,111,110,122,0]),([w8,w22,w3,w1,w0,w5,w4],[46,8,1,65,2,4,28,6,3,112,11,16,108,106,123]),([w13,w3,w1,w6,w9,w2,w4],[2,4,1,3,11,40,59,5,15,49,43,12,10,16,23,20,7,34,36,55,26,130,0]),([w3,w1,w0,w6,w29,w9,w2],[2,4,1,3,6,40,5,16,23,20,11,7,34,15,43,10,14,12,26,120,137,114,109,0]),([w12,w13,w3,w1,w0,w6,w2],[5,4,1,6,9,2,18,11,40,34,3,35,16,23,19,15,14,68,155,0]),([w3,w1,w0,w128,w6,w2,w4],[2,3,4,1,8,117,111,5,48,12,119,115,106,116]),([w8,w32,w3,w1,w0,w5,w4],[1,2,4,3,6,31,27,17,21,12,14,8,16,5,11,53,10,118,138,123,108,112,143]),([w3,w1,w0,w95,w50,w2,w4],[2,4,1,49,52,7,112,18,16,106,29,22,15,27,115,114,198,0])]
noncomputable def stop_G6x23:=[([w8,w3,w1,w0,w11,w6,w4],[2,1,4,3,31,28,32,8,112,25,53,51,6,22,10,110,106]),([w15,w3,w0,w5,w9,w2,w4],[2,4,1,7,3,6,30,19,5,17,21,27,38,50,13,29,44,12,10,76,26,128,0]),([w14,w3,w1,w5,w96,w2,w4],[4,1,2,32,3,44,11,21,17,38,5,108,10,67]),([w14,w3,w1,w6,w9,w2,w4],[2,4,1,32,5,70,14,53,3,6,10,51,23,20,7,34,130,106,110,108,107,0]),([w14,w3,w1,w0,w5,w7,w2],[2,4,1,107,9,5,7,36,24,27,114,3,13,17,11,109,0]),([w32,w13,w3,w1,w6,w2,w4],[2,4,1,3,11,14,78,5,15,69,33,8,49,55,12,10,16,20,44,34,68,26,108,0]),([w13,w19,w1,w0,w5,w2,w4],[7,2,4,1,40,5,6,33,19,3,13,17,29,78,42,62,27,38,26,109,112,136,111]),([w12,w3,w1,w23,w0,w5,w2],[5,6,1,4,35,17,9,24,11,30,38,16,15,3,43,14,27,113,107]),([w8,w3,w1,w0,w93,w5,w4],[2,1,6,8,31,3,46,9,28,112,13,15,22,10,106,108]),([w42,w77,w1,w0,w5,w2,w4],[37,7,4,1,8,33,106,28,136,13,58,44,51,22,62,126,131,135]),([w3,w1,w0,w47,w20,w2],[120,2,27,3,14,22,18,46,5,41,6,1,29,107,28,110,113,0])]
noncomputable def stop_G6x24:=[([w14,w3,w1,w5,w9,w2,w4],[2,4,1,3,7,14,5,21,17,11,19,27,38,6,12,10,13,29,44,25,26,130,106,108,107]),([w8,w3,w1,w0,w11,w5,w4],[4,2,1,8,31,3,32,11,28,112,13,6,22,10,108,106]),([w13,w19,w1,w0,w6,w2,w4],[9,18,2,6,4,5,1,11,40,3,16,23,7,15,34,33,78,108,0]),([w12,w3,w1,w23,w0,w6,w2],[5,4,1,6,9,2,18,11,61,34,16,63,30,15,3,8,43,14,114,0]),([w15,w3,w0,w6,w9,w2,w4],[2,1,4,6,8,3,5,16,11,7,15,34,40,20,43,12,10,30,26,175,123,0]),([w3,w1,w0,w17,w6,w9,w4],[2,1,3,6,4,5,16,20,11,15,7,34,12,14,10,8,26,174,123,162,120,127,0]),([w3,w1,w0,w6,w50,w2,w4],[2,4,3,1,49,6,112,16,106,20,7,15,10,123,118,113,109,0]),([w8,w3,w1,w0,w93,w6,w4],[2,1,6,3,31,28,15,8,112,46,9,4,16,10,118,106]),([w32,w13,w3,w1,w5,w2,w4],[2,4,1,3,6,36,14,44,5,33,7,8,49,55,21,12,10,16,17,29,15,27,18,26,0]),([w24,w3,w1,w0,w5,w16,w4],[7,4,2,1,9,5,8,24,6,19,21,27,13,17,52,3,28,38,106,0])]
noncomputable def stop_G6x25:=[([w38,w1,w0,w6,w18,w4],[127,42,111,5,39,11,47,6,23,106,115]),([w15,w3,w27,w1,w5,w2,w4],[4,2,1,43,32,3,14,30,5,50,6,17,29,44,52,12,10,38,108,130,107,0]),([w14,w3,w55,w5,w16,w2,w4],[5,30,4,21,9,24,2,1,7,17,27,38,44,25,108]),([w3,w90,w0,w6,w2,w4],[120,2,4,14,3,107,8,9,110,6,109,111,106,114]),([w3,w1,w120,w0,w6,w2,w4],[2,3,4,18,55,6,111,61,9,5,15,34,110,115,106,109,0]),([w12,w8,w3,w1,w0,w6,w2],[3,2,49,1,6,15,127,40,106,28,4,33,19,117,193,0]),([w3,w1,w23,w5,w9,w2,w4],[2,4,1,6,3,31,49,17,64,21,27,55,16,5,29,7,30,15,12,10,25,108,0]),([w3,w1,w0,w5,w6,w70,w4],[2,3,4,1,6,49,112,21,38,123,16,106,10,27,110,114,0])]
noncomputable def stop_G6x26:=[([w12,w10,w1,w0,w5,w6,w2],[3,4,42,1,17,109,6,21,27,107,106,111,182,0]),([w56,w1,w0,w6,w2,w4],[120,20,1,3,33,106,5,23,2,18,37,6,53,56,107,125,119,144]),([w3,w35,w0,w11,w5,w2,w4],[2,4,7,1,8,25,30,3,5,32,13,111,17,29,11,22,12,10,107,110]),([w3,w1,w23,w6,w9,w2,w4],[2,4,1,6,3,70,59,5,49,16,77,20,11,64,15,34,8,12,10,55,26,108,0]),([w88,w3,w1,w0,w2,w4],[106,1,3,2,4,141,31,123,22,39,7,56,19,113,122,112,0])]
noncomputable def stop_G6x27:=[([w12,w10,w1,w0,w6,w2],[107,3,4,42,1,63,23,2,6,5,9,109,18,37,51,54,106,132,0]),([w1,w0,w7,w6,w2,w18],[120,42,3,18,29,2,54,47,48,1,9,5,111,127,132,106,0]),([w3,w27,w1,w6,w9,w2,w4],[2,4,1,31,70,59,3,6,5,16,23,20,11,12,10,64,15,106,108,107,0]),([w37,w3,w1,w0,w7,w6,w2],[2,3,4,1,117,25,17,111,6,10,36,12,28,106]),([w3,w1,w0,w82,w2,w4],[106,1,3,2,7,27,8,19,49,39,46,18,112,118,13,29,6,113,0]),([w10,w1,w0,w7,w6,w2],[3,4,42,1,9,6,2,5,37,111,54,39,47,107,51,18,132,106,177,0]),([w3,w27,w1,w5,w9,w2,w4],[2,4,1,43,31,3,6,14,5,16,17,29,7,52,12,10,64,30,15,25,27,106,108,107,0]),([w3,w1,w0,w11,w17,w6,w4],[2,1,4,41,31,3,32,53,35,51,5,66,6,7,12,10,106,118,167,162,110,0])]
noncomputable def stop_G6x28:=[([w39,w3,w1,w0,w16,w2,w4],[8,2,7,4,1,9,5,24,6,25,19,108,13,76,3,115,113]),([w14,w3,w1,w21,w16,w2,w4],[5,4,1,9,2,7,24,43,121,19,6,21,13,44,110]),([w22,w3,w1,w0,w17,w6,w4],[2,1,65,46,4,41,3,6,35,11,16,5,71,30,106,118,162,167,110,0]),([w32,w3,w1,w0,w17,w6,w4],[2,1,3,6,4,41,5,35,14,16,20,11,15,30,34,12,36,10,28,26,118,127,162,120,0])]
noncomputable def stop_G6x29:=[([w10,w1,w0,w21,w2,w4],[106,21,1,4,62,5,24,2,7,9,54,23,37,13,19]),([w3,w1,w0,w80,w2,w4],[106,1,141,4,18,11,14,9,107,2,56,33,147]),([w28,w3,w1,w0,w21,w2,w4],[19,21,4,2,9,55,5,7,113,122,1,13,114]),([w3,w1,w0,w193,w2,w4],[106,1,21,2,7,24,27,8,9,6,14,107,110,13,130]),([w36,w3,w1,w0,w7,w6,w2],[5,6,18,41,2,4,11,1,49,28,3,9,16,20,7,15,85,106,124,0]),([w12,w19,w1,w0,w5,w2],[117,182,21,4,17,6,5,40,61,9,24,11,108,110,109]),([w72,w77,w1,w0,w5,w2],[106,24,129,3,22,37,38,15,21,135,8,4]),([w3,w1,w183,w0,w20,w2,w4],[2,6,27,1,19,5,46,18,28,11,35,13,29,3,8,43,14,108]),([w3,w1,w0,w196,w2,w4],[106,1,3,2,6,4,8,9,111,14,110,11,107,108]),([w3,w1,w0,w198,w2,w4],[106,18,3,2,6,4,111,14,110,26,107,11,9,108,109])]
noncomputable def stop_G6x30:=[([w10,w1,w0,w20,w2,w4],[106,3,1,27,37,5,23,51,88,2,18,22,33,107,13,6,144,160,0]),([w19,w1,w0,w7,w6,w2],[3,4,42,1,6,5,48,9,2,41,15,39,57,111,117,18,132,106,0]),([w12,w19,w1,w0,w6,w2],[117,3,4,42,2,6,61,40,1,5,9,109,18,41,11,15,112,132,0]),([w3,w1,w0,w200,w2,w4],[106,1,52,2,126,18,6,107,30,14,110,56,27])]
noncomputable def stop_G6x31:=[([w1,w0,w11,w5,w2,w51,w4],[37,1,23,45,7,3,4,5,13,106,108,51,10,218]),([w26,w1,w0,w5,w51,w4],[106,1,3,29,5,37,23,27,13,26,16,62,21,24,45,7,60,2,0]),([w3,w27,w1,w0,w7,w6,w2],[5,9,18,4,2,6,41,1,28,107,16,11,3,66,50,36,0]),([w24,w3,w1,w0,w6,w9,w4],[2,1,4,3,15,8,5,11,20,12,118,26,16,40,34,43,49,10,28,106,112,0]),([w3,w1,w23,w6,w16,w2,w4],[2,4,1,6,14,9,5,43,18,11,16,30,15,34,8,3,108,126,114,0]),([w73,w1,w0,w20,w2,w4],[106,3,1,51,23,29,107,13,33,5,2,53,27,6,88,18,144,108,160,131,0]),([w3,w1,w23,w11,w6,w2,w4],[2,4,1,31,3,25,32,53,59,51,33,20,5,6,64,8,43,28,35,106,108,107,0]),([w24,w3,w1,w0,w5,w9,w4],[2,1,4,22,3,6,27,5,17,21,38,29,12,26,13,19,49,10,28,150,106,112,0]),([w14,w15,w3,w1,w5,w2,w4],[2,4,1,31,43,32,3,14,44,5,30,21,7,17,29,108,231,0]),([w8,w3,w1,w0,w6,w136,w4],[2,3,55,15,1,28,8,112,6,16,22,106,138,111,116,0]),([w26,w3,w1,w0,w47,w20,w2],[2,3,1,22,46,25,117,120,27,10,36,32,28,106,113,0])]
noncomputable def stop_G6x32:=[([w15,w3,w0,w11,w5,w2,w4],[2,7,4,1,8,30,3,32,5,50,108,13,19,17,29,44,21,12,10,76,38]),([w147,w3,w1,w0,w21,w2,w4],[19,21,4,9,2,55,5,7,107,24,13,111]),([w14,w3,w1,w6,w16,w2,w4],[2,4,1,32,5,43,53,18,3,121,6,9,51,108,34,147,110,0]),([w13,w22,w3,w1,w5,w2,w4],[2,8,46,4,1,3,6,14,44,5,33,7,36,55,16,17,29,38,107,0]),([w42,w22,w3,w1,w5,w2,w4],[8,4,2,1,3,44,14,15,25,112,21,7,55,16,58,106,107]),([w3,w1,w0,w186,w6,w2,w4],[2,4,1,6,41,8,9,5,11,18,111,15,34]),([w33,w13,w3,w1,w6,w2,w4],[2,9,24,31,6,36,4,5,14,11,3,8,16,78,7,15,69,68,108,0]),([w26,w3,w1,w0,w5,w52],[106,24,3,2,38,9,27,22,25,8,15,131,21,112])]
noncomputable def stop_G6x33:=[([w14,w10,w1,w5,w16,w2,w4],[4,29,1,45,2,5,23,21,7,52,13,17,51,44,108,106,173]),([w49,w1,w0,w127,w5,w2,w4],[3,5,4,6,19,17,37,8,39,29,12,1,111,112,136]),([w14,w3,w1,w41,w5,w2,w4],[4,1,2,25,3,7,14,108,19,21,12,10,13,5,43,27,18,26,106,107,0]),([w13,w22,w3,w1,w6,w2,w4],[2,46,1,4,8,3,14,6,5,33,11,36,55,16,40,20,44,31,107,108,0]),([w15,w3,w0,w6,w16,w2,w4],[2,30,4,18,8,9,6,5,1,109,15,3,50,110])]
noncomputable def stop_G6x34:=[([w13,w3,w1,w11,w5,w2,w4],[3,2,4,1,8,31,32,7,59,106,13,33,17,29,5,6,11,36,107]),([w42,w3,w1,w11,w5,w2,w4],[3,2,4,1,25,31,7,14,112,21,13,58,44,11,22,8,107]),([w33,w14,w3,w1,w6,w2,w4],[4,1,2,9,11,5,28,31,35,3,43,107,18,6,141,67,32,0]),([w109,w3,w1,w0,w20,w2,w4],[18,2,6,27,19,5,46,1,40,3,13,23,29,14,36,9,108,0]),([w1,w0,w192,w11,w5,w2,w4],[1,58,37,23,45,29,3,7,108,11,5,12,10,106]),([w1,w0,w11,w5,w2,w209,w4],[1,37,23,45,11,3,13,4,5,106,108,10,136]),([w13,w3,w1,w11,w6,w2,w4],[2,4,1,3,59,31,40,53,32,106,51,33,23,20,5,6,7,36,108,107,0]),([w13,w3,w1,w0,w21,w2,w4],[6,9,4,24,2,19,5,1,21,13,14,8,36,130])]
noncomputable def stop_G6x35:=[([w3,w1,w0,w21,w6,w2,w4],[2,21,4,1,14,6,106,110,16,107,7,115,113,165,0]),([w3,w1,w0,w80,w6,w2,w4],[2,4,1,14,53,106,110,146,51,107,71,3,141,113,0]),([w36,w3,w1,w6,w9,w2,w4],[2,1,4,3,6,43,49,5,11,14,12,10,16,70,20,7,123,15,34,75,26,112,118,0]),([w8,w3,w1,w0,w6,w9,w4],[2,1,3,4,15,40,5,11,20,12,26,16,23,34,43,14,10,28,118,106,112,142,0]),([w176,w1,w0,w11,w5,w2,w4],[4,37,1,45,23,3,7,5,29,108,58,51,12,10,106]),([w10,w1,w0,w5,w21,w2,w4],[4,1,33,21,29,5,17,7,6,45,24,13,106,136]),([w3,w1,w0,w97,w6,w2,w4],[2,52,4,1,14,6,5,106,107,16,29,30,115,108,113,178,114]),([w14,w108,w3,w1,w5,w2,w4],[4,1,25,2,14,11,3,19,108,12,10,43,13,5,27,35,26,106,107,0]),([w3,w1,w0,w130,w6,w2,w4],[2,9,1,14,6,25,112,18,46,11,16,30,3,35,106,115,0]),([w13,w3,w1,w6,w16,w2,w4],[2,4,14,1,11,9,5,40,15,18,3,16,23,7,34,36,121,108,0]),([w8,w3,w1,w0,w5,w9,w4],[2,1,4,22,3,6,27,5,17,21,38,29,12,26,13,19,14,10,28,123,143,112,138]),([w115,w1,w0,w20,w2,w4],[117,3,27,6,41,1,40,5,13,46,2,106,33,16,18,112,125,0])]
noncomputable def stop_G6x36:=[([w112,w3,w1,w5,w2,w4],[106,24,21,25,74,8,9,66,27,38,108,107,130]),([w19,w1,w0,w5,w7,w2],[195,21,4,17,42,41,5,24,9,111,6,22,132,110,27,108,117,0]),([w3,w1,w41,w0,w9,w2,w4],[2,4,1,3,31,32,28,119,8,35,13,7,5,36,12,10,141]),([w10,w1,w0,w5,w7,w6,w2],[3,4,29,1,42,2,17,111,21,5,6,10,106,107,151,0]),([w1,w0,w21,w2,w18,w4],[106,21,1,7,24,2,23,20,5,6,42,9,60,72,107,115,116,165]),([w59,w19,w1,w0,w6,w2,w4],[62,4,3,1,5,111,117,34,42,41,57,109,112,125,132]),([w3,w1,w0,w17,w9,w4],[2,31,18,53,3,4,8,6,5,174,118,48,39,23,30,36,28,116,124,136,123,121,0]),([w3,w1,w0,w6,w70,w4],[106,1,3,2,4,8,6,48,49,39,18,112,123,114,110,109,0]),([w3,w1,w0,w50,w2,w4],[106,1,3,2,4,8,7,49,9,39,15,48,18,112,118,22,113,0]),([w28,w19,w1,w0,w6,w2,w4],[3,4,109,42,41,111,117,1,57]),([w88,w3,w1,w0,w95,w2,w4],[31,2,4,52,1,49,22,112,7,56,29,30,18,27,106,115,108,0])]
noncomputable def stop_G6x37:=[([w66,w1,w0,w6,w2,w4],[109,33,29,6,1,3,9,144,2,5,51,119,111,0]),([w3,w27,w1,w6,w16,w2,w4],[5,4,1,9,2,6,43,31,146,16,11,3,15,108,109,121,113,114,0]),([w13,w3,w1,w0,w7,w6,w2],[2,9,11,1,4,5,15,18,3,16,34,7,14,36,8,114,155,0]),([w12,w36,w3,w1,w0,w6,w2],[2,18,11,35,15,5,40,1,4,3,9,16,20,19,49,85,106,116,0]),([w8,w33,w3,w1,w0,w6,w4],[1,2,9,6,4,28,5,24,21,115,8,16,57,11,31,69,106,0]),([w103,w3,w1,w0,w20,w2],[107,3,27,2,6,49,22,35,8,18,117,46,1,13,106,120,138,0]),([w1,w0,w69,w6,w2,w4],[127,42,54,20,3,1,2,5,37,11,45,106,56,29,9,18,144,109,120,0]),([w3,w1,w0,w11,w5,w2,w52],[2,4,1,8,31,3,7,25,112,13,58,11,22,10,106,114,116]),([w105,w3,w1,w0,w7,w6,w2],[4,5,11,41,48,39,2,111,15,26,18,20,12,35,28,132,137,140,120,0])]
noncomputable def stop_G6x38:=[([w59,w10,w1,w0,w6,w2,w4],[62,4,3,1,45,109,5,37,107,42,47,111,106,160,132]),([w28,w10,w1,w0,w6,w2,w4],[3,4,109,42,37,111,107,1,47]),([w13,w1,w0,w6,w2,w18,w4],[18,5,20,6,45,2,53,23,9,3,7,54,42,36,4,108,121,0]),([w3,w1,w23,w0,w7,w6,w2],[2,4,6,1,9,5,11,18,41,28,16,34,50,15,3,14,35,155,0]),([w10,w1,w0,w5,w7,w2],[111,29,3,42,1,4,37,5,6,17,151,7,24,132,52,9,106,0]),([w10,w1,w0,w98,w2,w4],[106,111,9,3,18,5,6,23,37,4,2,107,7]),([w12,w1,w0,w6,w2,w18],[127,42,3,54,1,23,5,20,2,11,35,109,18,9,106,132,107,183,0]),([w3,w1,w0,w11,w5,w2,w211],[2,4,8,25,7,3,112,126,13,58,11,22,10,106,114,116,122]),([w28,w14,w3,w1,w16,w2,w4],[5,26,19,2,114,9,107,109,1,3,13,44,7]),([w3,w1,w0,w68,w2,w4],[106,1,119,48,4,18,36,8,15,2,55,121,113,112,0]),([w3,w1,w0,w199,w2,w4],[106,1,21,2,7,24,4,8,6,14,46,110,107,16,115,165])]
noncomputable def stop_G6x39:=[([w75,w3,w1,w0,w2,w4],[106,18,119,4,7,8,9,1,2,14,107,5,13,0]),([w39,w3,w1,w0,w9,w2,w4],[17,27,38,6,21,19,5,41,26,3,1,28,13,29,76,36,12,10,35,128]),([w14,w3,w1,w21,w9,w2,w4],[5,4,1,9,2,7,24,14,11,19,6,3,13,44,121,106,110,107]),([w13,w3,w1,w0,w7,w2],[5,7,18,9,4,2,28,36,8,6,1,48,32,155,22,49,3,111,140,116,137,0]),([w59,w13,w3,w1,w0,w2,w4],[2,4,36,7,9,5,55,6,1,40,35,23,19,3,13,22,34,121,155,109,116]),([w8,w43,w3,w1,w0,w6,w4],[2,26,6,8,3,18,9,5,14,39,1,16,40,22,34,84,28,106,113,117,116,112,0]),([w8,w3,w1,w121,w0,w6,w4],[2,1,65,15,8,73,28,4,3,112,20,6,9,22,106,126]),([w19,w1,w0,w5,w7,w6,w2],[3,4,2,1,42,6,17,21,27,111,112,5,29,15,10,117,195,0]),([w28,w13,w3,w1,w0,w2,w4],[2,7,4,9,5,19,36,55,6,8,113,109,1,3,13])]
noncomputable def stop_G6x40:=[([w14,w3,w1,w0,w7,w6,w2],[2,4,1,9,5,53,41,18,28,107,6,3,51,71,7,36,0]),([w26,w3,w1,w0,w7,w6,w2],[2,3,1,46,117,25,15,6,4,16,102,10,36,32,28,163,106,111,132]),([w8,w3,w1,w0,w7,w6,w4],[3,2,4,6,48,5,39,57,142,14,47,22,1,117,116]),([w8,w3,w1,w0,w7,w6,w2],[2,14,15,1,3,6,120,57,49,106,4,33,22,10,8,132,154,0]),([w8,w3,w1,w121,w0,w5,w4],[1,65,2,6,22,8,28,4,3,112,9,27,13,108,106])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BN (BL stop_G6x3) (BL stop_G6x4))) (BN (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BL stop_G6x7)) (BN (BL stop_G6x8) (BL stop_G6x9)))) (BN (BN (BL stop_G6x10) (BN (BL stop_G6x11) (BL stop_G6x12))) (BN (BN (BL stop_G6x13) (BN (BL stop_G6x14) (BL stop_G6x15))) (BN (BN (BL stop_G6x16) (BL stop_G6x17)) (BL stop_G6x18))))) (BN (BN (BN (BN (BN (BL stop_G6x19) (BL stop_G6x20)) (BN (BL stop_G6x21) (BL stop_G6x22))) (BN (BN (BL stop_G6x23) (BL stop_G6x24)) (BN (BL stop_G6x25) (BL stop_G6x26)))) (BN (BL stop_G6x27) (BN (BL stop_G6x28) (BN (BL stop_G6x29) (BL stop_G6x30))))) (BN (BN (BN (BL stop_G6x31) (BN (BL stop_G6x32) (BL stop_G6x33))) (BN (BL stop_G6x34) (BL stop_G6x35))) (BN (BN (BL stop_G6x36) (BL stop_G6x37)) (BN (BL stop_G6x38) (BN (BL stop_G6x39) (BL stop_G6x40)))))))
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
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LL stop_B stop_W stop_I5 stop_C6x2)) (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LL stop_B stop_W stop_I5 stop_C6x4))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)) (LL stop_B stop_W stop_I5 stop_C6x7)) (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x13) (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LL stop_B stop_W stop_I5 stop_C6x17)) (LL stop_B stop_W stop_I5 stop_C6x18))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LL stop_B stop_W stop_I5 stop_C6x20)) (LN (LL stop_B stop_W stop_I5 stop_C6x21) (LL stop_B stop_W stop_I5 stop_C6x22))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x23) (LL stop_B stop_W stop_I5 stop_C6x24)) (LN (LL stop_B stop_W stop_I5 stop_C6x25) (LL stop_B stop_W stop_I5 stop_C6x26)))) (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LN (LL stop_B stop_W stop_I5 stop_C6x28) (LN (LL stop_B stop_W stop_I5 stop_C6x29) (LL stop_B stop_W stop_I5 stop_C6x30))))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x31) (LN (LL stop_B stop_W stop_I5 stop_C6x32) (LL stop_B stop_W stop_I5 stop_C6x33))) (LN (LL stop_B stop_W stop_I5 stop_C6x34) (LL stop_B stop_W stop_I5 stop_C6x35))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x36) (LL stop_B stop_W stop_I5 stop_C6x37)) (LN (LL stop_B stop_W stop_I5 stop_C6x38) (LN (LL stop_B stop_W stop_I5 stop_C6x39) (LL stop_B stop_W stop_I5 stop_C6x40)))))))
noncomputable def stop_G7x0:=[([w3,w1,w0,w5,w9,w2,w4],[118,31,17,6,4,24,21,145,32,19,5,9,8,39,30,14,25,113,122,134,149,171,119,121,0]),([w3,w1,w11,w5,w2,w25,w4],[106,1,118,2,25,19,31,5,8,11,3,13,112,12,46,108,64,116,124,107]),([w3,w1,w0,w5,w96,w2,w4],[123,108,31,11,4,5,32,1,3,8,2,30,39,233,12,114,122,145,0]),([w3,w1,w0,w6,w9,w2,w4],[2,32,31,3,18,6,40,9,48,149,5,118,4,15,39,119,43,14,140,106,113,133,164,115,0]),([w8,w3,w1,w0,w5,w6,w4],[2,3,1,4,6,115,14,9,89,156,5,39,106,27,21,24,38,17,142,143,0]),([w3,w55,w1,w0,w5,w16,w2,w4],[2,4,24,30,9,5,8,1,21,32,50,17,7,52,14,25,38,109,108,171,110,0])]
noncomputable def stop_G7x1:=[([w3,w78,w1,w0,w11,w5,w2,w4],[5,26,8,39,25,7,114,3,110,13,109,19,1,11,98,106,169,118,116,0]),([w43,w3,w1,w0,w6,w2,w4],[120,26,2,35,3,18,14,9,15,65,8,5,11,109,1,84,107,140,133,148,108,0]),([w3,w1,w0,w7,w6,w2,w4],[120,2,39,4,14,9,5,48,15,140,41,111,1,28,107,119,0]),([w38,w3,w1,w0,w6,w2,w4],[127,112,15,14,5,39,113,8,48,4,115,114,109,0]),([w43,w10,w1,w0,w5,w2,w4],[111,29,108,151,63,42,30,3,26,24,17,6,94,52,106,109,122,0]),([w38,w10,w1,w0,w5,w2,w4],[106,111,223,22,37,17,6,5,23,4,92,109,136,184]),([w22,w44,w3,w1,w0,w2,w4],[141,46,123,2,8,3,4,50,30,5,1,110,109,7,6,44,10,113,114,181,166,148,200,107])]
noncomputable def stop_G7x2:=[([w33,w3,w1,w0,w6,w2,w4],[119,9,24,2,115,5,21,31,28,11,32,35,109,53,8,16,36,113,206,110,149,152,0]),([w38,w3,w1,w0,w5,w25,w4],[106,114,5,129,7,6,115,2,43,27,116,112]),([w1,w0,w5,w2,w51,w4],[125,45,42,24,13,23,37,5,108,168,33,3,151,4,6,106,128,136,0]),([w22,w3,w1,w5,w2,w25,w4],[112,126,123,6,2,35,46,3,12,30,25,129,7,43,14,56,44,116,108,106])]
noncomputable def stop_G7x3:=[([w14,w3,w1,w0,w11,w5,w2,w4],[5,4,1,8,31,32,2,25,9,108,24,13,11,7,118,106,0]),([w26,w3,w1,w0,w11,w5,w2,w4],[1,2,8,3,25,106,22,118,110,4,13,107,73,123,139,108,116,0]),([w3,w1,w0,w5,w2,w207,w4],[106,24,121,22,25,2,1,8,14,112,107,13,58,4,44,11,19,128,134,126,113]),([w3,w1,w0,w6,w2,w34,w4],[106,1,2,3,25,8,4,73,14,115,18,15,112,127,20,148,133,119,110,113,140,0]),([w3,w1,w0,w6,w2,w102,w4],[106,1,2,3,4,14,28,8,6,115,48,39,18,112,20,15,156,140,133,119,113,0]),([w10,w1,w0,w5,w2,w34,w4],[106,3,125,37,15,17,1,23,5,24,19,33,107,13,4,58,144,108,111,185,0]),([w26,w3,w1,w0,w46,w5,w2,w4],[2,1,8,3,22,25,106,118,15,110,196,9,107,126,116,0])]
noncomputable def stop_G7x4:=[([w3,w1,w0,w5,w2,w139,w4],[106,1,118,2,25,21,22,8,39,24,112,13,58,4,11,19,14,32,126,113,122,128,134,121]),([w3,w1,w0,w17,w6,w4],[167,1,14,115,15,41,3,9,2,48,4,127,5,18,31,120,8,110,156,124,0]),([w28,w3,w1,w0,w16,w2,w4],[109,7,114,9,5,52,115,30,2,4,32,107,0]),([w77,w1,w0,w5,w2,w34,w4],[106,125,1,37,33,15,8,24,129,22,112,4,58,108,110,131,0]),([w86,w3,w1,w0,w5,w16,w2,w4],[4,2,1,7,9,5,24,8,6,19,30,27,13,17,52,21,14,25,38,118,110,0]),([w26,w22,w3,w1,w0,w5,w2,w4],[1,8,2,3,25,106,15,123,110,4,16,107,118,158,108,116,0]),([w104,w3,w1,w0,w11,w5,w2,w4],[1,2,8,31,3,22,32,11,25,112,118,4,13,29,10,139,108,126,106,0]),([w14,w3,w1,w0,w5,w16,w2,w4],[4,2,1,8,9,5,7,24,108,19,109,21,13,11,14,27,38,110,145,0])]
noncomputable def stop_G7x5:=[([w14,w43,w3,w1,w0,w5,w2,w4],[4,35,2,7,24,9,5,8,108,107,26,113,3,13,11,19,122,114,0]),([w26,w3,w1,w122,w0,w5,w2,w4],[1,2,8,3,22,25,106,123,110,201,4,15,107,108,118,116,0]),([w10,w1,w0,w5,w16,w2,w4],[125,45,108,7,4,17,30,29,1,5,21,23,2,109,6,9,24,106,111,0]),([w3,w1,w0,w127,w11,w5,w2,w4],[2,4,8,25,7,39,5,19,3,26,32,13,17,29,114,11,12,1,153,111,107,0]),([w3,w1,w0,w5,w2,w210,w4],[106,1,146,22,25,2,108,24,56,33,6,19,43,107,14,18,217,113]),([w8,w3,w1,w0,w5,w4],[115,17,21,1,156,27,6,9,106,19,5,8,28,24,138,143,0]),([w3,w1,w0,w5,w2,w208,w4],[106,126,22,3,1,2,38,108,6,21,39,35,56,46,19,114,112,128]),([w3,w1,w0,w6,w2,w25,w4],[106,1,2,6,9,49,48,8,5,115,18,46,75,126,116,4,112,113,109,0]),([w3,w1,w0,w6,w16,w2,w4],[2,4,31,6,8,52,1,9,5,115,226,11,18,108,32,109,113,82,110,149,119,0]),([w42,w3,w1,w0,w5,w2,w34,w4],[28,2,1,22,4,9,25,15,14,24,112,8,197,80,46,126,0]),([w8,w3,w1,w0,w6,w4],[156,1,3,15,9,14,2,40,106,4,11,28,142,115,18,5,34,110,0]),([w10,w1,w0,w5,w2,w25,w4],[106,1,125,17,22,37,5,6,23,24,81,42,56,19,108,111,109,0])]
noncomputable def stop_G7x6:=[([w3,w1,w0,w11,w5,w6,w2,w4],[2,4,1,3,31,32,11,118,17,21,67,5,108,29,66,6,12,10,110,149,133,139,153,0]),([w3,w1,w41,w0,w5,w2,w4],[118,108,31,25,1,5,4,32,2,7,3,19,39,213,8,52,12,35,113,122,110,0]),([w3,w1,w0,w5,w6,w9,w2,w4],[2,4,1,3,31,6,17,21,27,118,16,5,29,11,15,14,12,10,8,109,123,145,133,113,0]),([w37,w3,w1,w184,w0,w5,w2,w4],[17,4,1,3,6,8,110,25,2,106,30,118,16,79,107,119,113])]
noncomputable def stop_G7x7:=[([w1,w0,w11,w5,w2,w18,w4],[118,108,45,17,1,23,58,29,11,5,47,60,39,3,106,72,12,129,4,116,0]),([w3,w1,w0,w11,w6,w2,w4],[2,4,1,8,3,31,25,53,32,157,9,5,106,18,119,118,73,48,107,51,66,113,133,108,130,149,0]),([w37,w3,w1,w0,w11,w5,w2,w4],[17,4,1,3,8,110,25,2,11,106,7,123,67,79,107,157,113]),([w3,w1,w0,w79,w5,w2,w4],[118,17,38,6,4,5,8,24,19,25,9,207,107,3,27,110,113,108,0]),([w3,w1,w0,w46,w5,w2,w4],[118,31,17,15,24,9,32,21,8,196,19,25,5,107,108,113,0]),([w3,w1,w0,w94,w5,w2,w4],[111,114,19,8,5,26,39,116,24,110,17,29,6,12,108,0]),([w10,w1,w0,w11,w5,w2,w4],[4,1,37,29,21,45,108,23,7,2,19,5,11,39,17,106,151,13,12,173,168,139,158,0]),([w28,w3,w1,w0,w11,w5,w2,w4],[5,26,19,39,114,25,3,32,109,1,13,17,29,11,52,12,38,91,107,188,0]),([w37,w3,w1,w0,w79,w5,w2,w4],[17,4,1,3,6,8,2,25,110,106,7,16,11,79,107,108,115,113,0]),([w72,w3,w1,w0,w5,w2,w34],[112,129,3,22,24,25,2,38,15,21,8,14,58,4,176,124,113,107,0]),([w15,w3,w1,w0,w5,w2,w4],[123,31,17,24,32,9,21,8,30,171,5,50,39,108,7,4,44,141,113,122,145,0]),([w158,w3,w1,w0,w5,w2,w4],[106,126,3,1,2,6,4,38,30,46,21,39,25,35,112,7,56,58,128,134])]
noncomputable def stop_G7x8:=[([w63,w10,w1,w0,w5,w2,w4],[107,3,4,151,5,23,111,37,17,6,9,7,1,100,109,106]),([w44,w3,w1,w0,w11,w2,w4],[118,31,18,2,4,25,22,3,8,166,9,107,5,19,32,141,11,64,113,108,157,181,0]),([w49,w1,w0,w11,w5,w2,w4],[108,8,4,29,1,45,2,7,37,21,19,5,11,39,112,139,17,12,228,136,202,0]),([w39,w3,w1,w0,w5,w2,w4],[118,31,17,24,6,4,21,5,32,199,19,25,9,39,8,35,113,122,108,110,0]),([w22,w3,w1,w0,w6,w2,w4],[119,46,65,8,2,4,3,1,15,123,148,106,187,11,5,71,114,133,157,149,130,113,126,0]),([w37,w22,w3,w1,w0,w5,w2,w4],[17,4,1,3,8,110,25,2,6,106,118,30,16,76,107,148,113]),([w63,w3,w1,w0,w6,w2,w4],[120,117,4,3,2,14,8,6,5,9,109,11,1,34,114,133,148,110,0]),([w32,w3,w1,w0,w6,w2,w4],[119,32,31,2,3,48,28,4,35,15,1,5,39,161,123,14,8,36,12,140,133,149,106,115,113,0]),([w3,w1,w0,w5,w2,w52],[111,116,8,22,5,9,6,24,17,21,4,106,114,108,122,0]),([w3,w1,w35,w0,w5,w2,w4],[111,32,2,3,25,30,1,65,14,46,116,5,4,35,8,17,29,108,122,0]),([w22,w3,w1,w0,w5,w6,w2,w4],[46,2,1,4,3,31,119,123,11,16,5,17,83,6,52,10,109,110,133,145,113,158,114,169,0]),([w32,w3,w1,w0,w5,w6,w2,w4],[4,2,1,3,31,6,17,21,27,123,14,16,5,29,11,15,12,10,25,109,118,108,133,113,161,114,0])]
noncomputable def stop_G7x9:=[([w13,w3,w1,w0,w6,w2,w4],[5,9,18,31,11,32,14,40,2,15,164,121,119,4,48,49,55,3,106,36,109,113,130,149,0]),([w10,w1,w0,w5,w6,w2,w4],[125,45,21,42,4,17,29,24,5,6,109,11,107,133,119,9,111,185,0]),([w3,w1,w0,w128,w5,w2,w4],[111,108,32,8,4,31,3,1,131,25,33,2,19,107,48,12,10,0]),([w104,w3,w1,w0,w5,w2,w4],[106,118,1,2,21,22,25,8,39,24,112,4,13,29,32,11,19,128,134,122,113,126,0]),([w107,w3,w1,w0,w11,w5,w2,w4],[35,32,2,4,1,8,7,3,5,114,153,31,13,17,29,11,12,107,108,139,111,0]),([w13,w3,w1,w0,w5,w2,w4],[121,31,17,24,6,9,5,32,8,14,164,19,55,3,4,36,119,113,122,145,152,0]),([w42,w3,w1,w0,w5,w2,w4],[121,15,17,24,5,4,25,9,1,197,19,8,14,106,28,55,46,113,122,0]),([w44,w10,w1,w0,w2,w4],[125,42,1,4,3,29,181,30,7,23,37,109,2,18,5,106,159,111,9,141,0]),([w1,w0,w6,w2,w18,w4],[3,1,42,115,2,133,54,23,48,20,5,18,45,119,127,120,29,9,4,106,129,116,0])]
noncomputable def stop_G7x10:=[([w14,w10,w1,w0,w5,w2,w4],[106,1,4,29,5,17,33,23,37,7,108,11,62,45,3,13,19,125,168,151,0]),([w26,w10,w1,w0,w5,w2,w4],[106,3,1,125,37,107,17,15,5,23,4,13,22,24,128,108,0]),([w28,w14,w3,w1,w0,w5,w2,w4],[26,2,19,55,5,11,27,14,9,114,107,109,1,3,13,17,0]),([w19,w1,w0,w5,w6,w2,w4],[125,31,21,42,24,4,17,15,109,9,5,11,27,117,119,111,133,0]),([w86,w3,w1,w0,w5,w2,w4],[106,1,4,2,21,25,7,8,9,107,6,14,110,30,3,152,13,24,27,38,134,118]),([w14,w3,w1,w0,w188,w2,w4],[107,121,2,4,1,5,11,24,25,8,110,30,3,13,44,106,118,152,141]),([w142,w3,w1,w0,w5,w2,w4],[106,1,121,2,22,25,107,8,24,110,3,4,13,44,11,126,128,134,118,0]),([w14,w3,w1,w0,w6,w2,w4],[106,1,5,4,14,25,107,2,53,8,9,6,3,51,71,7,18,110,157,119,121,0]),([w26,w3,w1,w0,w6,w2,w4],[106,1,3,2,25,8,107,115,73,15,14,110,4,18,148,133,119,0]),([w8,w3,w1,w0,w6,w2,w4],[106,1,3,2,6,28,8,115,48,39,15,14,18,112,4,156,133,119,109,113,0])]
noncomputable def stop_G7x11:=[([w56,w1,w0,w5,w2,w4],[129,144,45,67,58,42,17,29,5,56,23,3,37,108,9,131,106,0]),([w63,w3,w1,w0,w11,w5,w2,w4],[2,4,8,25,32,3,1,7,107,5,114,19,13,17,29,11,99,12,108,139,110,229]),([w38,w1,w0,w5,w18,w4],[129,6,47,3,2,115,7,116,23,184,106,124,224,0]),([w39,w3,w1,w0,w11,w5,w2,w4],[17,27,38,11,3,5,19,4,1,21,32,31,8,13,29,64,6,12,10,25,118,199,0]),([w3,w1,w23,w0,w6,w2,w4],[119,9,18,2,48,31,28,14,35,15,5,32,4,189,30,3,8,43,49,55,147,106,115,164,109,113,0]),([w12,w3,w1,w0,w5,w6,w2],[109,21,27,5,6,14,176,17,38,9,11,107,113,24,15,0])]
noncomputable def stop_G7x12:=[([w36,w3,w1,w11,w5,w2,w4],[106,1,118,2,22,25,31,21,8,108,11,5,14,12,10,13,4,19,116,124,107,0]),([w12,w3,w1,w0,w6,w2],[5,3,4,49,234,140,6,40,35,1,15,9,2,107,11,127,109,18,106,170,0]),([w3,w1,w123,w0,w5,w2,w34,w4],[2,1,8,25,22,4,9,15,24,112,14,214,32,126,108,121,114,0]),([w3,w1,w0,w11,w5,w16,w2,w4],[2,4,1,32,7,8,5,24,108,9,109,13,11,19,3,38,121,145,113,0]),([w3,w1,w0,w11,w5,w2,w25,w4],[2,1,8,25,11,46,5,112,126,22,24,13,108,3,106,116,124]),([w15,w3,w1,w0,w5,w16,w2,w4],[32,2,24,4,21,8,30,5,1,50,9,109,108,7,17,52,3,38,110,113,141,0]),([w3,w1,w0,w7,w6,w2],[170,9,14,6,1,39,2,41,32,48,120,5,4,28,140,15,18,49,113,106,0])]
noncomputable def stop_G7x13:=[([w10,w78,w1,w0,w5,w2,w4],[107,3,4,111,5,37,9,23,6,106,17,39,1,7,101,109,108,125,0]),([w3,w1,w0,w21,w2,w4],[152,6,1,9,21,8,19,4,106,2,24,5,121,107,119,14,113,130,0]),([w3,w119,w1,w0,w5,w2,w4],[106,1,21,2,121,108,107,4,25,13,53,152,110]),([w14,w3,w1,w0,w5,w21,w2,w4],[5,4,1,7,2,24,110,121,27,38,106,6,21,13,44,11,0]),([w3,w1,w0,w97,w2,w4],[108,11,4,18,2,9,106,30,52,1,107,15,203,178,147,114,33,130,0]),([w3,w27,w1,w0,w6,w2,w4],[106,18,119,9,107,2,5,14,25,16,11,3,66,30,43,147,0]),([w3,w78,w1,w0,w6,w2,w4],[120,5,39,26,14,110,8,113,6,9,107,109,1,11,95,114,119,106,0]),([w3,w1,w0,w20,w2,w4],[115,186,1,3,19,8,2,6,27,107,5,14,46,18,120,29,108,110,116,0]),([w3,w55,w1,w0,w5,w2,w4],[106,24,21,2,27,25,30,8,107,147,9,110,56,7,108,82,1,128,0]),([w3,w178,w1,w0,w5,w2,w4],[106,24,146,2,25,107,6,9,126,56,7,64,43,110,108,128,0]),([w3,w90,w1,w0,w5,w2,w4],[106,111,21,2,30,4,107,110,131,8,122,108,114,0])]
noncomputable def stop_G7x14:=[([w14,w3,w1,w0,w21,w2,w4],[106,1,5,4,14,2,7,9,24,8,107,11,119,21,13,44,121,108,0]),([w3,w1,w0,w5,w2,w52,w34],[106,172,2,21,25,38,15,24,131,14,22,112,58,4,8,114,122,0]),([w26,w3,w1,w0,w5,w34,w4],[106,1,2,3,25,115,107,27,15,9,8,14,110,13,22,32,46,24,0]),([w3,w1,w0,w5,w16,w9,w2,w4],[2,4,1,7,9,5,8,24,6,19,13,17,30,52,21,3,121,27,38,109,108,119,113,0]),([w14,w3,w1,w11,w5,w2,w4],[106,1,2,4,32,31,25,8,3,7,14,110,21,11,108,107,5,13,0]),([w14,w3,w1,w5,w16,w2,w4],[121,31,17,1,4,21,11,32,14,5,43,108,2,19,230,9,44,109,107,0]),([w26,w3,w1,w0,w20,w2,w4],[106,1,3,2,25,22,8,115,107,14,110,27,15,18,186,0])]
noncomputable def stop_G7x15:=[([w3,w1,w0,w5,w97,w2,w4],[108,11,4,24,2,30,21,9,147,1,106,15,203,107,27,38,33,178,114,0]),([w3,w27,w1,w0,w5,w6,w2,w4],[5,9,1,14,27,17,6,107,146,16,11,3,66,119,38,106,109,121,113,114,0]),([w44,w3,w27,w1,w0,w2,w4],[106,18,141,9,107,5,2,147,25,6,43,56,7,3,64,0]),([w14,w44,w3,w1,w0,w2,w4],[106,1,2,4,25,8,107,5,121,7,18,30,3,11,13,44,110,166,141,0]),([w33,w14,w3,w1,w5,w2,w4],[121,108,31,25,1,5,4,32,2,7,21,24,19,3,43,14,9,13,11,35,109,107,232,0]),([w3,w1,w0,w5,w21,w2,w4],[121,17,38,6,21,4,5,9,24,19,152,107,27,110,113,119,145,0]),([w14,w22,w3,w1,w5,w2,w4],[106,1,4,108,3,83,14,107,21,44,27,38,7,43,2,110,0]),([w3,w1,w0,w189,w5,w2,w4],[107,114,5,19,9,111,116,6,1,43,27,117,122])]
noncomputable def stop_G7x16:=[([w22,w3,w1,w0,w5,w2,w34,w4],[8,2,1,25,4,3,15,112,123,22,16,58,10,129,108,116,106,158,110,114,169,0]),([w36,w3,w1,w0,w6,w2,w4],[106,18,119,48,4,8,2,5,115,15,49,9,75,116,109,113,0]),([w3,w1,w92,w0,w6,w2,w4],[120,119,9,31,8,48,2,5,3,4,14,140,111,15,18,107,0]),([w3,w1,w179,w0,w5,w2,w4],[106,1,118,2,35,108,4,11,32,90,3,39,25,52,128,112,122,113,0]),([w13,w3,w1,w0,w5,w6,w2,w4],[2,4,1,11,14,9,5,15,31,24,17,121,27,3,16,8,110,108,164,0]),([w14,w1,w0,w5,w2,w18,w4],[106,1,121,17,60,5,23,24,47,108,58,29,11,3,72,42,107,129,116,0]),([w3,w1,w0,w11,w5,w9,w2,w4],[2,4,1,31,3,32,7,17,11,21,118,13,5,29,64,6,12,10,25,145,139,108,153,0]),([w3,w1,w0,w11,w5,w2,w139,w4],[2,1,25,8,4,31,7,3,112,13,58,126,11,22,10,32,106,139,108,118,153,0]),([w19,w1,w0,w6,w2,w4],[3,4,1,42,133,48,15,40,41,117,5,112,2,125,9,18,119,148,0]),([w3,w1,w0,w5,w7,w6,w2],[111,32,21,2,6,24,14,9,172,5,17,11,1,109,18,25,114,110,0]),([w3,w1,w0,w95,w2,w4],[108,46,7,18,115,5,19,2,4,1,106,52,198,114,56,205,0]),([w3,w27,w1,w5,w16,w2,w4],[146,31,108,15,5,9,1,2,43,30,4,21,32,56,7,3,114,107,109,227,121,123,0])]
noncomputable def stop_G7x17:=[([w10,w1,w0,w6,w2,w4],[3,4,1,42,29,106,37,2,6,23,5,177,133,125,18,51,54,9,119,16,45,148,190,107,0]),([w37,w10,w1,w0,w5,w2,w4],[106,3,1,4,5,107,17,37,11,23,21,109,6,79,9,24,27,45,133,108,0]),([w3,w1,w0,w11,w5,w2,w34,w4],[2,1,8,25,4,3,22,112,116,13,58,15,73,80,7,10,106,108,139,124,110,153,0]),([w43,w3,w1,w0,w11,w5,w2,w4],[35,26,2,7,24,8,9,108,5,32,114,109,13,11,19,107,139,0]),([w38,w3,w1,w0,w11,w5,w2,w4],[5,35,90,39,114,4,3,8,112,11,124,22,92,106,107,126,0]),([w59,w3,w1,w0,w6,w2,w4],[120,55,2,4,3,1,15,31,41,9,109,5,11,18,28,91,170,133,119,115,107,140,0]),([w28,w3,w1,w0,w6,w2,w4],[109,3,4,5,6,41,113,14,9,115,2,11,15,28,107,0]),([w3,w177,w1,w0,w5,w2,w4],[106,1,121,108,107,2,4,11,25,72,3,43,24,128,110,0]),([w149,w3,w1,w0,w5,w2,w4],[106,111,108,1,4,3,110,48,52,116,107,0])]
noncomputable def stop_G7x18:=[([w28,w10,w1,w0,w5,w2,w4],[109,3,4,17,6,42,29,37,111,125,5,7,52,9,45,107,188,0]),([w37,w3,w1,w0,w6,w2,w4],[106,1,3,17,4,25,8,107,115,2,6,14,110,16,11,24,119,0]),([w3,w1,w23,w0,w5,w6,w2,w4],[2,4,1,6,14,31,9,5,11,24,17,27,147,119,16,15,3,25,189,121,126,114,0]),([w3,w1,w0,w5,w7,w2],[111,116,5,6,32,22,24,17,9,25,14,3,52,18,114,122,108,170,0]),([w73,w26,w1,w0,w5,w2,w4],[106,3,1,125,37,17,16,23,5,24,129,58,13,108,131,0]),([w3,w1,w0,w98,w2,w4],[111,9,6,39,2,116,5,22,18,8,110,4,34,38,114,130,0])]
noncomputable def stop_G7x19:=[([w14,w3,w1,w0,w5,w6,w2,w4],[2,4,1,110,5,121,11,106,24,38,6,3,67,83,27,108,147,107,0]),([w3,w27,w1,w11,w5,w2,w4],[106,1,2,32,25,14,21,8,74,31,66,4,108,3,107,5,7,12,10,0]),([w26,w38,w3,w1,w0,w5,w4],[106,129,3,2,22,27,25,115,15,8,112,116,124,184,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BL stop_G7x3) (BL stop_G7x4))) (BN (BL stop_G7x5) (BN (BN (BL stop_G7x6) (BL stop_G7x7)) (BL stop_G7x8)))) (BN (BN (BN (BL stop_G7x9) (BN (BL stop_G7x10) (BL stop_G7x11))) (BN (BL stop_G7x12) (BL stop_G7x13))) (BN (BN (BL stop_G7x14) (BL stop_G7x15)) (BN (BL stop_G7x16) (BN (BN (BL stop_G7x17) (BL stop_G7x18)) (BL stop_G7x19))))))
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
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LL stop_B stop_W stop_I6 stop_C7x2)) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7)) (LL stop_B stop_W stop_I6 stop_C7x8)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11))) (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15)) (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18)) (LL stop_B stop_W stop_I6 stop_C7x19))))))
noncomputable def stop_G8x0:=[([w3,w1,w0,w5,w16,w2,w4],[115,31,17,6,209,9,1,21,30,32,109,7,5,4,24,113,2,8,108,0]),([w22,w3,w1,w0,w5,w2,w4],[108,8,46,65,4,5,1,30,15,3,123,114,169,158,7,14,2,44,21,126,134,139,113,0]),([w63,w3,w1,w0,w5,w2,w4],[111,116,8,55,32,5,6,9,7,17,122,35,3,31,114,128,134,108,107,0]),([w3,w1,w0,w5,w2,w34,w4],[115,216,1,21,15,8,17,25,14,19,9,4,124,24,106,5,116,32,108,134,122,0]),([w33,w3,w1,w0,w5,w2,w4],[108,115,22,31,24,5,9,2,25,21,32,109,113,8,56,6,35,211,0]),([w43,w3,w1,w0,w5,w2,w4],[111,30,32,116,35,5,22,9,17,122,14,3,8,108,6,128,134,0]),([w38,w3,w1,w0,w5,w2,w4],[111,124,2,8,22,6,49,21,5,4,122,17,114,116,150,106,0]),([w3,w1,w0,w11,w5,w2,w4],[139,1,9,25,32,31,8,118,17,11,21,19,153,108,5,24,4,64,14,113,134,180,0]),([w3,w1,w0,w5,w2,w25,w4],[115,31,17,6,208,19,8,1,25,49,5,106,9,24,124,116,108,46,0])]
noncomputable def stop_G8x1:=[([w14,w3,w1,w0,w5,w2,w4],[5,25,4,24,106,9,7,17,38,14,108,19,8,121,107,180,11,27,3,44,113,122,139,130,0]),([w26,w3,w1,w0,w5,w2,w4],[115,31,17,24,212,14,25,3,15,8,124,46,116,22,5,32,110,4,29,108,134,0]),([w1,w0,w5,w2,w18,w4],[115,45,6,42,17,134,23,24,13,58,5,47,124,3,29,116,56,9,108,128,0]),([w3,w1,w0,w5,w6,w2,w4],[115,31,17,21,159,15,9,14,24,32,140,113,5,11,25,108,134,122,0]),([w3,w27,w1,w0,w5,w2,w4],[108,9,24,2,25,30,15,14,27,106,107,38,225,146,33,7,3,64,43,134,180,130,122,113,114,0]),([w3,w78,w1,w0,w5,w2,w4],[111,116,5,9,39,8,6,22,17,122,26,110,1,21,114,108,130,0]),([w44,w3,w1,w0,w2,w4],[115,31,22,190,18,9,30,32,2,14,8,25,5,3,109,113,6,134,159,0])]
noncomputable def stop_G8x2:=[([w3,w1,w0,w6,w2,w4],[159,1,9,14,6,8,25,2,32,31,3,140,115,18,5,11,4,15,49,134,0]),([w37,w3,w1,w0,w5,w2,w4],[115,31,17,21,24,210,9,15,27,5,3,109,110,11,113,8,25,108,159,0]),([w36,w3,w1,w0,w5,w2,w4],[108,115,7,5,24,4,2,32,25,19,49,124,9,56,106,6,43,18,116,215,0]),([w3,w1,w92,w0,w5,w2,w4],[111,108,8,19,9,131,2,122,33,3,14,6,32,24,128,134,0]),([w10,w1,w0,w5,w2,w4],[33,4,37,45,29,24,2,7,134,21,23,125,6,19,5,42,185,17,9,108,128,0]),([w28,w3,w1,w0,w5,w2,w4],[109,6,115,17,14,32,5,9,113,7,25,3,52,122,114,0])]
noncomputable def stop_D8:=(BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2)))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2)))
noncomputable def stop_G9x0:=[([w3,w1,w0,w5,w2,w4],[128,7,1,9,14,25,32,31,2,8,6,115,21,122,24,5,17,4,22,49,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (18433022459793885387 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 340029247820757916956827630114058520779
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
theorem hle12 : wiresLe ⟨2, by omega⟩ ⟨3, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨3, by omega⟩ ⟨35, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨2, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨3, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨35, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127225__k12

theorem PEqualNP.Outside.V_meta_127225__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433022459793885387 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433022459793885387 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127225__k12.Main.upper, PEqualNP.Outside.V_meta_127225__k12.LB.lower⟩
