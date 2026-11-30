import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114709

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
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKF u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (List.all_eq_true.mp h p hp))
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

abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xffff0000ffff0000ffff0000ffff0000
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xffffffffffffffff0000000000000000
def w7:=0x50505050505050505050505050505050
def w8:=0x55005500550055005500550055005500
def w9:=0xaaaaaaaaaaaaaaaa
def w10:=0xaaaaaaaa00000000aaaaaaaa
def w11:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w12:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w13:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w14:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w15:=0xffffffffffffffffaaaaaaaaaaaaaaaa
def w16:=0x50f050f050f050f050f050f050f050f0
def w17:=0x5f005f005f005f005f005f005f005f00
def w18:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w19:=0xffffffff55550000ffffffff55550000
def w20:=0xffffffff00000000aaaaaaaa
def w21:=0x55550000555500005555000055550000
def w22:=0xffffffffffffffff5555000055550000
def w23:=0xffffffffaaaaaaaa
def w24:=0xffffffffffffffffffffffff00000000
def w25:=0xf0f0f0f0f0f0f0f0
def w26:=0xff00ff00ff00ff00
def w27:=0x44444444444444444444444444444444
def w28:=0xf0f0f0f000000000f0f0f0f0
def w29:=0xff00ff0000000000ff00ff00
def w30:=0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w31:=0x5050505050505050
def w32:=0x5500550055005500
def w33:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w34:=0x30303030303030303030303030303030
def w35:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w36:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w37:=0xf0f00000f0f00000f0f00000f0f00000
def w38:=0xfafafafafafafafafafafafafafafafa
def w39:=0xff000000ff000000ff000000ff000000
def w40:=0x505050500000000050505050
def w41:=0x550055000000000055005500
def w42:=0x50500000505000005050000050500000
def w43:=0x55000000550000005500000055000000
def w44:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w45:=0xf000f000f000f000f000f000f000f000
def w46:=0x88888888888888888888888888888888
def w47:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w48:=0xaaaaaaaa
def w49:=0xa0a0a0a0a0a0a0a0
def w50:=0xaa00aa00aa00aa00
def w51:=0xa0a0a0a000000000a0a0a0a0
def w52:=0xaa00aa0000000000aa00aa00
def w53:=0xcccc0000cccc0000cccc0000cccc
def w54:=0xf0f00000f0f00000f0f00000f0f0
def w55:=0xa0a00000a0a00000a0a00000a0a00000
def w56:=0xaa000000aa000000aa000000aa000000
def w57:=0xfffff000fffff000fffff000fffff000
def w58:=0xffffffff88888888ffffffff88888888
def w59:=0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
def w60:=0xff00ff00ff00ff00aa00aa00aa00aa00
def w61:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w62:=0xffffffff55005500ffffffff55005500
def w63:=0xffffffffcc00cc00ffffffffcc00cc00
def w64:=0xfffffffff000f000fffffffff000f000
def w65:=0x55ff000055ff000055ff000055ff0000
def w66:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w67:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w68:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w69:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w70:=0xff00ff00aa00aa00ff00ff00aa00aa00
def w71:=0xffffffff00000000ffffffffaaaaaaaa
def w72:=0xffffffff0000ccccffffffff0000cccc
def w73:=0xffffffff0000f0f0ffffffff0000f0f0
def w74:=0xffffffff50500000ffffffff50500000
def w75:=0xffffffff55000000ffffffff55000000
def w76:=0xffffffffffffffff5050000050500000
def w77:=0xffffffffffffffff5500000055000000
def w78:=0xffffffffffffffffa0a0a0a0a0a0a0a0
def w79:=0xffffffffffffffffaa00aa00aa00aa00
def w80:=0xaaaa0000aaaa0000aaaa0000aaaa
def w81:=0x5f5f00005f5f00005f5f00005f5f0000
def w82:=0xafaf0000afaf0000afaf0000afaf0000
def w83:=0xf0f0f0f050505050f0f0f0f050505050
def w84:=0xf0f0f0f0f0f0f0f05050505050505050
def w85:=0xff00ff0055005500ff00ff0055005500
def w86:=0xff00ff00ff00ff005500550055005500
def w87:=0xffffffff00000000aaaaaaaa00000000
def w88:=0xffffffff00000000ffffffff50505050
def w89:=0xffffffff00000000ffffffff55005500
def w90:=0xffffffffaa00aa00ffffffffaa00aa00
def w91:=0xffffffffaaaaaaaa0000000000000000
def w92:=0xffffffffffffffff0000000050505050
def w93:=0xffffffffffffffff0000000055005500
def w94:=0x5050f0f05050f0f05050f0f05050f0f0
def w95:=0x50f0f0f050f0f0f050f0f0f050f0f0f0
def w96:=0x5500ff005500ff005500ff005500ff00
def w97:=0x5f00ff005f00ff005f00ff005f00ff00
def w98:=0xaaff0000aaff0000aaff0000aaff0000
def w99:=0xecececececececececececececececec
def w100:=0xf0f0f0f050f050f0f0f0f0f050f050f0
def w101:=0xf0f0f0f0f0f0f0f050f050f050f050f0
def w102:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w103:=0xff00ff005f005f00ff00ff005f005f00
def w104:=0xff00ff00ff00ff005f005f005f005f00
def w105:=0xffffffff50505050ffffffff50505050
def w106:=0xffffffffffffffff5050505050505050
def w107:=0xffffffffffffffff5500550055005500
def w108:=0xffffffffffffffffffffffffaaaaaaaa
def w109:=0xf0f0f0f0
def w110:=0xff00ff00
def w111:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w112:=0xf000f000f000f000f000f000f000f00
def w113:=0x22222222222222222222222222222222
def w114:=0x33003300330033003300330033003300
def w115:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w116:=0x70707070707070707070707070707070
def w117:=0xffff5500ffff5500ffff5500ffff5500
def w118:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w119:=0xffffccccffffccccffffccccffffcccc
def w120:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w121:=0xffffffff0c0c0c0cffffffff0c0c0c0c
def w122:=0xffffffff30303030ffffffff30303030
def w123:=0xffffffffffffffff00000000aaaaaaaa
def w124:=0xeeee0000eeee0000eeee0000eeee
def w125:=0xfcfc0000fcfc0000fcfc0000fcfc
def w126:=0x50005000500050005000500050005000
def w127:=0xaaaaaaaaaaaaaaaafafafafafafafafa
def w128:=0xaaaaaaaaaaaaaaaaffaaffaaffaaffaa
def w129:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w130:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w131:=0xffff5050ffff5050ffff5050ffff5050
def w132:=0xffffffff00000000fffffffff0f0f0f0
def w133:=0xffffffff00000000ffffffffff00ff00
def w134:=0xffffffffffffffff00000000f0f0f0f0
def w135:=0xffffffffffffffff00000000ff00ff00
def w136:=0xf0f0f0f0a0a0a0a0
def w137:=0xff00ff00aa00aa00
def w138:=0xaaaa000000000000aaaa0000
def w139:=0xf0f0f0f000000000a0a0a0a0
def w140:=0xff00ff0000000000aa00aa00
def w141:=0xffffaaaa00000000ffffaaaa
def w142:=0xfafa0000fafa0000fafa0000fafa
def w143:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w144:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w145:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w146:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w147:=0x3f003f003f003f003f003f003f003f00
def w148:=0x40404040404040404040404040404040
def w149:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w150:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w151:=0xaaaaaaaa00aa00aaaaaaaaaa00aa00aa
def w152:=0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a
def w153:=0xaaaaaaaaaaaaaaaa00aa00aa00aa00aa
def w154:=0xaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a
def w155:=0xaaaaaaaafafafafaaaaaaaaafafafafa
def w156:=0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa
def w157:=0xaf00af00af00af00af00af00af00af00
def w158:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w159:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w160:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w161:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w162:=0xf0f0f0f000000000f0f0f0f050505050
def w163:=0xf0f0f0f0f0f0f0f00000000050505050
def w164:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w165:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w166:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w167:=0xff00ff0000000000ff00ff0055005500
def w168:=0xff00ff00ff00ff000000000055005500
def w169:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w170:=0xffff0a0affff0a0affff0a0affff0a0a
def w171:=0xffff8888ffff8888ffff8888ffff8888
def w172:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w173:=0xfffffc00fffffc00fffffc00fffffc00
def w174:=0xffffffff0000fcfcffffffff0000fcfc
def w175:=0xffffffffa8a8a8a8ffffffffa8a8a8a8
def w176:=0xfffffffffc00fc00fffffffffc00fc00
def w177:=0x50505050
def w178:=0x55005500
def w179:=0xa0a0a0a0
def w180:=0xaa00aa00
def w181:=0x50f050f050f050f0
def w182:=0x5f005f005f005f00
def w183:=0xa0a0f0f0a0a0f0f0
def w184:=0xaa00ff00aa00ff00
def w185:=0xaaaaaaaafafafafa
def w186:=0xaaaaaaaaffaaffaa
def w187:=0xf0f0f0f050505050
def w188:=0xff00ff0055005500
def w189:=0xffffffff50505050
def w190:=0xffffffff55005500
def w191:=0xffffffffa0a0a0a0
def w192:=0xffffffffaa00aa00
def w193:=0x50f050f00000000050f050f0
def w194:=0x5f005f00000000005f005f00
def w195:=0xa0a0f0f000000000a0a0f0f0
def w196:=0xaa00ff0000000000aa00ff00
def w197:=0xaaaaaaaa00000000fafafafa
def w198:=0xaaaaaaaa00000000ffaaffaa
def w199:=0xeaeaeaea00000000eaeaeaea
def w200:=0xeeeeeeee00000000eeeeeeee
def w201:=0xf0f0f0f00000000050505050
def w202:=0xfafafafa00000000fafafafa
def w203:=0xff00ff000000000055005500
def w204:=0xffff0a0a00000000ffff0a0a
def w205:=0xffff222200000000ffff2222
def w206:=0xffffffff0000000050505050
def w207:=0xffffffff0000000055005500
def w208:=0xffffffff00000000a0a0a0a0
def w209:=0xffffffff00000000aa00aa00
def w210:=0x4444000044440000444400004444
def w211:=0x5050000050500000505000005050
def w212:=0x8888000088880000888800008888
def w213:=0xa0a00000a0a00000a0a00000a0a0
def w214:=0xc0c00000c0c00000c0c00000c0c0
def w215:=0xeaea0000eaea0000eaea0000eaea
def w216:=0xff000000ff000000ff000000ff00
def w217:=0xffaa0000ffaa0000ffaa0000ffaa
def w218:=0xfff00000fff00000fff00000fff0
def w219:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w220:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w221:=0xee00ee00ee00ee00ee00ee00ee00ee
def w222:=0xf000f000f000f000f000f000f000f0
def w223:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w224:=0xff000000ff000000ff000000ff0000
def w225:=0xff00aa00ff00aa00ff00aa00ff00aa
def w226:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w227:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w228:=0xf00ff000f00ff000f00ff000f00ff00
def w229:=0xf0f00000f0f00000f0f00000f0f0000
def w230:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w231:=0xfff00000fff00000fff00000fff0000
def w232:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w233:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w234:=0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def w235:=0x30f030f030f030f030f030f030f030f0
def w236:=0x32323232323232323232323232323232
def w237:=0x33303330333033303330333033303330
def w238:=0x33330000333300003333000033330000
def w239:=0x33333030333330303333303033333030
def w240:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w241:=0x3f3f00003f3f00003f3f00003f3f0000
def w242:=0x44004400440044004400440044004400
def w243:=0x44444c4c44444c4c44444c4c44444c4c
def w244:=0x4444cccc4444cccc4444cccc4444cccc
def w245:=0x4c444c444c444c444c444c444c444c44
def w246:=0x4ccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc
def w247:=0x5050505050505050f0f0f0f050f050f0
def w248:=0x50505050f0f0f0f05050505050f050f0
def w249:=0x50507070505070705050707050507070
def w250:=0x50f0000050f0000050f0000050f00000
def w251:=0x54545454545454545454545454545454
def w252:=0x5500550055005500ff00ff005f005f00
def w253:=0x55005500ff00ff00550055005f005f00
def w254:=0x55505550555055505550555055505550
def w255:=0x55554444555544445555444455554444
def w256:=0x55555050555550505555505055555050
def w257:=0x55555500555555005555550055555500
def w258:=0x55555555000000005555555550505050
def w259:=0x55555555000000005555555555005500
def w260:=0x55555555555555550000000050505050
def w261:=0x55555555555555550000000055005500
def w262:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w263:=0x5f0000005f0000005f0000005f000000
def w264:=0x66666666666666666666666666666666
def w265:=0x70507050705070507050705070507050
def w266:=0x70f070f070f070f070f070f070f070f0
def w267:=0x77007700770077007700770077007700
def w268:=0x77770000777700007777000077770000
def w269:=0x80808080808080808080808080808080
def w270:=0x88008800880088008800880088008800
def w271:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w272:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w273:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w274:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w275:=0xa000a000a000a000a000a000a000a000
def w276:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w277:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w278:=0xa0ff0000a0ff0000a0ff0000a0ff0000
def w279:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w280:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w281:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w282:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w283:=0xaaaa2222aaaa2222aaaa2222aaaa2222
def w284:=0xaaaa2a2aaaaa2a2aaaaa2a2aaaaa2a2a
def w285:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w286:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w287:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w288:=0xaaaaaaaa00000000aaaaaaaaa0a0a0a0
def w289:=0xaaaaaaaa00000000aaaaaaaaaa00aa00
def w290:=0xaaaaaaaaaaaaaaaa00000000a0a0a0a0
def w291:=0xaaaaaaaaaaaaaaaa00000000aa00aa00
def w292:=0xaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa
def w293:=0xaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0a
def w294:=0xaaaaaaaaaaaaaaaaaaaaaaaafafafafa
def w295:=0xaaaaaaaaaaaaaaaaaaaaaaaaffaaffaa
def w296:=0xaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaea
def w297:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w298:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w299:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w300:=0xacacacacacacacacacacacacacacacac
def w301:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w302:=0xaf0f0000af0f0000af0f0000af0f0000
def w303:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w304:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w305:=0xb8b8b8b8b8b8b8b8b8b8b8b8b8b8b8b8
def w306:=0xbabababababababababababababababa
def w307:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w308:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w309:=0xc000c000c000c000c000c000c000c000
def w310:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w311:=0xcacacacacacacacacacacacacacacaca
def w312:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w313:=0xcccc0000cccc0000cccc0000cccc0000
def w314:=0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w315:=0xcccc4444cccc4444cccc4444cccc4444
def w316:=0xcccc4c4ccccc4c4ccccc4c4ccccc4c4c
def w317:=0xcccc8888cccc8888cccc8888cccc8888
def w318:=0xccff0000ccff0000ccff0000ccff0000
def w319:=0xcececececececececececececececece
def w320:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w321:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w322:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w323:=0xe2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2
def w324:=0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def w325:=0xea00ea00ea00ea00ea00ea00ea00ea00
def w326:=0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
def w327:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w328:=0xeecceecceecceecceecceecceecceecc
def w329:=0xeeee0000eeee0000eeee0000eeee0000
def w330:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w331:=0xeeeecccceeeecccceeeecccceeeecccc
def w332:=0xf0f03030f0f03030f0f03030f0f03030
def w333:=0xf0f05050f0f05050f0f05050f0f05050
def w334:=0xf0f07070f0f07070f0f07070f0f07070
def w335:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w336:=0xf0f0f0f000000000f0f0f0f0a0a0a0a0
def w337:=0xf0f0f0f050500000f0f0f0f050500000
def w338:=0xf0f0f0f050f000f0f0f0f0f050f000f0
def w339:=0xf0f0f0f0f0f0f0f000000000a0a0a0a0
def w340:=0xf0f0f0f0f0f0f0f05050000050500000
def w341:=0xf0f0f0f0f0f0f0f050f000f050f000f0
def w342:=0xf0f0f0f0f0f0f0f0f0f0f0f050505050
def w343:=0xf0f0f0f0f0f0f0f0f0f0f0f050f050f0
def w344:=0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0
def w345:=0xf300f300f300f300f300f300f300f300
def w346:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w347:=0xf500f500f500f500f500f500f500f500
def w348:=0xf5f50000f5f50000f5f50000f5f50000
def w349:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w350:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w351:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w352:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w353:=0xff00ff0000000000ff00ff00aa00aa00
def w354:=0xff00ff0055000000ff00ff0055000000
def w355:=0xff00ff005f000f00ff00ff005f000f00
def w356:=0xff00ff00ff00ff0000000000aa00aa00
def w357:=0xff00ff00ff00ff005500000055000000
def w358:=0xff00ff00ff00ff005f000f005f000f00
def w359:=0xff00ff00ff00ff00ff00ff0055005500
def w360:=0xff00ff00ff00ff00ff00ff005f005f00
def w361:=0xff00ff00ff00ff00ff00ff00aa00aa00
def w362:=0xff330000ff330000ff330000ff330000
def w363:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w364:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w365:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w366:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w367:=0xffccffccffccffccffccffccffccffcc
def w368:=0xfff00000fff00000fff00000fff00000
def w369:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w370:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w371:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w372:=0xffff00ccffff00ccffff00ccffff00cc
def w373:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w374:=0xffff2222ffff2222ffff2222ffff2222
def w375:=0xffff3030ffff3030ffff3030ffff3030
def w376:=0xffff3300ffff3300ffff3300ffff3300
def w377:=0xffff4400ffff4400ffff4400ffff4400
def w378:=0xffff4444ffff4444ffff4444ffff4444
def w379:=0xffff5000ffff5000ffff5000ffff5000
def w380:=0xffff8800ffff8800ffff8800ffff8800
def w381:=0xffffa000ffffa000ffffa000ffffa000
def w382:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w383:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w384:=0xffffc000ffffc000ffffc000ffffc000
def w385:=0xffffdd00ffffdd00ffffdd00ffffdd00
def w386:=0xfffff500fffff500fffff500fffff500
def w387:=0xffffff00ffffff00ffffff00ffffff00
def w388:=0xffffffff00000000aaffaaff00000000
def w389:=0xffffffff00000000afafafaf00000000
def w390:=0xffffffff00000000ffffffffa0a0a0a0
def w391:=0xffffffff00000000ffffffffaa00aa00
def w392:=0xffffffff00004444ffffffff00004444
def w393:=0xffffffff00005050ffffffff00005050
def w394:=0xffffffff00008888ffffffff00008888
def w395:=0xffffffff0000a0a0ffffffff0000a0a0
def w396:=0xffffffff0000c0c0ffffffff0000c0c0
def w397:=0xffffffff3c3c3c3cffffffff3c3c3c3c
def w398:=0xffffffff44004400ffffffff44004400
def w399:=0xffffffff50005000ffffffff50005000
def w400:=0xffffffff50f050f0ffffffff50f050f0
def w401:=0xffffffff5f005f00ffffffff5f005f00
def w402:=0xffffffff80808080ffffffff80808080
def w403:=0xffffffff88008800ffffffff88008800
def w404:=0xffffffff88aa88aaffffffff88aa88aa
def w405:=0xffffffff8c8c8c8cffffffff8c8c8c8c
def w406:=0xffffffffa000a000ffffffffa000a000
def w407:=0xffffffffa0aaa0aaffffffffa0aaa0aa
def w408:=0xffffffffaaaa8888ffffffffaaaa8888
def w409:=0xffffffffaaaaa0a0ffffffffaaaaa0a0
def w410:=0xffffffffaaaaaaaaffffffff00aa00aa
def w411:=0xffffffffaaaaaaaaffffffff0a0a0a0a
def w412:=0xffffffffaaffaaff0000000000000000
def w413:=0xffffffffafafafaf0000000000000000
def w414:=0xffffffffb0b0b0b0ffffffffb0b0b0b0
def w415:=0xffffffffc000c000ffffffffc000c000
def w416:=0xffffffffdd00dd00ffffffffdd00dd00
def w417:=0xfffffffff0f0f0f0ffffffff50505050
def w418:=0xfffffffff0f0f0f0ffffffffa0a0a0a0
def w419:=0xfffffffff500f500fffffffff500f500
def w420:=0xffffffffff00ff00ffffffff55005500
def w421:=0xffffffffff00ff00ffffffffaa00aa00
def w422:=0xffffffffffffffff00000000a0a0a0a0
def w423:=0xffffffffffffffff00000000aa00aa00
def w424:=0xffffffffffffffff50f050f050f050f0
def w425:=0xffffffffffffffff5f005f005f005f00
def w426:=0xffffffffffffffffaaaaaaaa00aa00aa
def w427:=0xffffffffffffffffaaaaaaaa0a0a0a0a
def w428:=0xfffffffffffffffff0f0f0f050505050
def w429:=0xfffffffffffffffff0f0f0f0a0a0a0a0
def w430:=0xffffffffffffffffff00ff0055005500
def w431:=0xffffffffffffffffff00ff00aa00aa00
def w432:=0xffffffffffffffffffffffff50505050
def w433:=0xffffffffffffffffffffffff55005500
def w434:=0xffffffffffffffffffffffffa0a0a0a0
def w435:=0xffffffffffffffffffffffffaa00aa00
def s1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,6,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0:=[([w0,w2,w4],[1,3,2,4,5,6])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s2_t : Tabs := (1,0,s2_C.map (mkCut true s2_Z),RE,RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D3 : BTree StP := BL []
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := levelEmpty
noncomputable def s2_G4x0:=[([w0,w2,w4,w3],[1])]
noncomputable def s2_D4:=(BL s2_G4x0)
theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_C4x0)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 5 (rfl)
def s3_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,9,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RL (3,1)) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w0,w2,w4,w3],[1,2,4,5,8,3,6,7,9])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 5 (rfl)
def s4_T : Nat := 0xa880a880a880a880a880a880a880a880
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s4_B s1_B s1_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D3 : BTree StP := BL []
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := levelEmpty
noncomputable def s4_G4x0:=[([w0,w2,w4,w3],[1])]
noncomputable def s4_D4:=(BL s4_G4x0)
theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 5 (rfl)
def s5_T : Nat := 0xeaaac880eaaac880eaaac880eaaac880
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,1,17)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0xffff0000ffff0000ffff0000ffff,5,[1,0,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s5_B s2_B s2_L rfl,mkSlice (w:=8) s5_B s3_B s3_L rfl,mkSlice (w:=4) s5_B s3_B s3_L rfl,mkSlice (w:=0) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,3)]))) (RL (3,[]))) (RN (RL (2,[])) (RL (0,[]))))
def s5_t : Tabs := (5,23,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (7,5)) (RL (7,2))) (RL (17,3))) (RN (RN (RL (14,10)) (RL (25,24))) (RL (7,6)))) (RN (RN (RN (RL (11,9)) (RL (11,2))) (RL (17,9))) (RN (RN (RL (11,3)) (RL (29,13))) (RL (17,13))))) (RN (RN (RN (RN (RL (17,16)) (RL (25,9))) (RL (14,6))) (RN (RN (RL (7,3)) (RL (29,28))) (RL (21,5)))) (RN (RN (RN (RL (14,12)) (RL (21,20))) (RL (11,10))) (RN (RL (17,1)) (RL (17,20)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w0,w2,w4,w3,w131],[2,1,6,4,7,10,12,17,3,5,25]),([w16,w0,w2,w3,w1],[3,6,14,2,7,12,1,8,9,11,24]),([w0,w2,w4,w3,w117],[2,1,7,13,5,4,6,19,3,8,26]),([w17,w0,w2,w4,w1],[2,1,6,12,7,8,5,3,11,9,15])]
noncomputable def s5_D4:=(BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
noncomputable def s5_G5x0:=[([w12,w0,w2,w4,w3,w1],[4,5,18,3,14,6,13,1,24,7,2,9,25,0]),([w7,w0,w2,w4,w3,w1],[1,7,8,10,4,2,3,25,5,12,9,11,26,0]),([w11,w0,w2,w4,w3,w1],[4,7,8,1,14,10,5,2,13,6,16,12,3,9,11,24,0]),([w80,w0,w2,w4,w3],[4,5,10,1,6,7,8,2,3,28,20,21,26,25,24]),([w0,w2,w45,w4,w3,w1],[4,2,8,22,23,1,3,13,9,24,25]),([w8,w0,w2,w4,w3,w1],[1,6,8,4,5,2,24,10,13,3,9,14,26,0])]
noncomputable def s5_D5:=(BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0:=[([w0,w2,w4,w3,w1],[2,27,8,5,10,26,6,4,7,1,25,24,3,14,11,0])]
noncomputable def s5_D6:=(BL s5_G6x0)
theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 48 (rfl)
def s6_T : Nat := 0xa888a880a888a880a888a880a888a880
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s4_B s4_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D4 : BTree StP := BL []
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := levelEmpty
noncomputable def s6_G5x0:=[([w0,w2,w4,w3,w1],[1])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 48 (rfl)
def s7_T : Nat := 0xeee0eae0eee0eae0eee0eae0eee0eae0
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,13,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (5,4)) (RL (9,1))) (RN (RL (9,8)) (RL (25,17)))) (RN (RN (RL (6,4)) (RL (6,10))) (RL (6,2)))) (RN (RN (RN (RL (9,10)) (RL (22,20))) (RL (21,20))) (RN (RN (RL (5,1)) (RL (21,17))) (RL (9,3))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w0,w2,w4,w3,w1],[1,3,4,9,5,6,10,12,13,2,7,8,11])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 48 (rfl)
def s8_T : Nat := 0xeaeaeae8eaeaeae8eaeaeae8eaeaeae8
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s2_B s2_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D4 : BTree StP := BL []
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := levelEmpty
noncomputable def s8_G5x0:=[([w0,w2,w4,w3,w1],[1])]
noncomputable def s8_D5:=(BL s8_G5x0)
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 48 (rfl)
def s9_T : Nat := 0xeaeaea00eaaae800eaeaea00eaaae800
def s9_R : List Nat := [0,1,2,3,4,5]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,1,17),(5,9,41)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[0,3,1,2,4]),(0xff000000ff000000ff000000ff00,5,[0,1,2,5]),(0xffff0000ffff0000ffff0000ffff,6,[3,0,1,2,5]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4,5])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s5_B s5_L rfl,mkSlice (w:=8) s9_B s2_B s2_L rfl,mkSlice (w:=0) s9_B s6_B s6_L rfl,mkSlice (w:=2) s9_B s7_B s7_L rfl,mkSlice (w:=4) s9_B s7_B s7_L rfl,mkSlice (w:=8) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,2,3)]))) (RL (1,[(1,2,3)]))) (RN (RN (RL (0,[(0,1,3)])) (RL (0,[(1,0,3),(0,5,2)]))) (RL (0,[(2,1,2)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(3,0,1),(1,5,4)]))) (RL (2,[(0,0,3)]))) (RN (RN (RL (0,[(0,2,3)])) (RL (0,[(0,0,2),(1,5,3)]))) (RL (0,[(2,0,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,4)]))) (RL (1,[(1,1,3)]))) (RN (RN (RL (0,[(2,0,4)])) (RL (0,[(1,0,2),(0,5,3)]))) (RL (0,[(2,3,4)])))) (RN (RN (RN (RL (0,[(0,0,3),(3,5,2)])) (RL (0,[(2,0,3)]))) (RL (0,[(1,2,4)]))) (RN (RL (0,[(3,0,2)])) (RL (0,[(2,1,3)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,2,3),(1,2,3)]))) (RL (1,[(2,0,3)]))) (RN (RN (RL (0,[(0,1,2)])) (RL (0,[(0,0,3),(1,5,2)]))) (RL (0,[(1,3,4)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,1)]))) (RL (0,[(2,2,4)]))) (RN (RL (0,[(0,0,3)])) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,0,1)]))) (RL (2,[(0,0,2)]))) (RN (RN (RL (0,[(3,0,3)])) (RL (0,[(1,0,2)]))) (RL (0,[(0,1,2),(1,5,4)])))) (RN (RN (RN (RL (0,[(0,0,2),(3,5,3)])) (RL (0,[(1,0,3)]))) (RL (0,[(0,1,3),(1,5,4)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(2,2,3)])))))))
def s9_t : Tabs := (45,62,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RL (11,9)) (RL (13,5))) (RN (RL (54,38)) (RL (21,5)))) (RN (RN (RL (14,6)) (RL (30,28))) (RN (RL (14,42)) (RL (49,33))))) (RN (RN (RN (RL (13,9)) (RL (13,8))) (RN (RL (30,22)) (RL (21,4)))) (RN (RN (RL (14,10)) (RL (14,7))) (RN (RL (17,3)) (RL (11,7)))))) (RN (RN (RN (RN (RL (41,9)) (RL (14,38))) (RN (RL (17,33)) (RL (21,22)))) (RN (RN (RL (11,10)) (RL (13,44))) (RN (RL (23,7)) (RL (13,7))))) (RN (RN (RN (RL (17,9)) (RL (14,8))) (RN (RL (17,5)) (RL (49,48)))) (RN (RN (RL (54,52)) (RL (19,22))) (RL (17,7)))))) (RN (RN (RN (RN (RN (RL (17,1)) (RL (41,42))) (RN (RL (23,22)) (RL (45,44)))) (RN (RN (RL (54,22)) (RL (43,42))) (RN (RL (17,18)) (RL (11,26))))) (RN (RN (RN (RL (13,12)) (RL (11,8))) (RN (RL (14,44)) (RL (11,42)))) (RN (RN (RL (17,16)) (RL (14,9))) (RN (RL (15,7)) (RL (21,1)))))) (RN (RN (RN (RN (RL (41,33)) (RL (17,20))) (RN (RL (41,40)) (RL (19,2)))) (RN (RN (RL (11,3)) (RL (14,26))) (RN (RL (25,9)) (RL (19,1))))) (RN (RN (RN (RL (14,12)) (RL (30,26))) (RN (RL (14,28)) (RL (11,2)))) (RN (RN (RL (54,50)) (RL (19,3))) (RL (41,39))))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w0,w44,w3,w57,w5],[6,1,12,3,5,8,20,4,26,22,19,64]),([w0,w44,w3,w1,w73],[6,1,9,2,26,8,12,32,29,7,5,64]),([w0,w14,w3,w173,w5],[6,8,1,10,3,18,27,15,20]),([w0,w14,w3,w1,w174],[6,18,12,8,1,10,15,7,2])]
noncomputable def s9_G4x1:=[([w0,w35,w3,w1,w63],[11,5,15,26,2,4,1,7,19,63]),([w0,w35,w3,w1,w58],[8,9,20,2,12,26,1,5,24,22,7,19]),([w0,w35,w3,w61,w5],[11,5,15,1,10,3,26,20,63]),([w0,w44,w3,w1,w122],[1,9,6,2,26,5,4,31,7,19,63,64]),([w0,w44,w3,w1,w30],[8,9,20,2,26,5,4,1,24,22,7,19]),([w0,w44,w3,w1,w64],[6,1,26,12,2,8,5,32,24,7,19,64]),([w0,w14,w3,w1,w175],[8,26,12,20,2,9,1,46,24,22,7,19]),([w0,w14,w3,w1,w176],[6,18,8,1,10,15,2,7,4]),([w0,w35,w3,w1,w121],[5,9,11,2,12,14,1,24,7,19,64,63]),([w0,w35,w3,w1,w72],[11,5,9,2,26,13,10,1,12,23,7]),([w0,w324,w3,w1,w5],[1,9,20,2,26,3,4,24,22,7,19,63]),([w0,w14,w3,w1,w397],[6,18,12,2,9,1,27,7,19,63])]
noncomputable def s9_D4:=(BN (BL s9_G4x0) (BL s9_G4x1))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LL s9_B s9_W s9_I3 s9_C4x1))
noncomputable def s9_G5x0:=[([w0,w14,w166,w3,w1,w5],[6,3,18,8,15,2,10,1,7,4,63,0]),([w0,w14,w2,w3,w57,w5],[6,3,10,12,5,18,16,4,11,8,13,63,68,64]),([w0,w14,w2,w3,w1,w73],[6,18,12,2,17,5,9,4,8,25,13,7,63]),([w34,w0,w4,w3,w1,w58],[6,12,1,26,27,8,15,13,9,2,5,7,63,64])]
noncomputable def s9_G5x1:=[([w7,w0,w2,w3,w57,w5],[1,12,5,17,3,10,8,21,6,32]),([w7,w0,w2,w3,w1,w73],[1,12,2,17,8,9,5,6,25,13,11,20,32,7]),([w265,w0,w2,w3,w1,w5],[1,12,17,2,3,6,8,9,20,4,25,22,7,66]),([w249,w0,w2,w3,w1,w5],[1,12,2,3,6,14,8,9,4,23,25,20,24,22,7,19,65,66]),([w54,w0,w44,w3,w1,w5],[26,1,12,3,6,8,2,5,4,9,20,29,22,7,19,64,0]),([w0,w2,w4,w3,w1,w419],[6,1,13,14,4,2,8,12,16,24,7,19,67,64,65]),([w0,w2,w4,w3,w1,w176],[6,8,14,13,4,2,15,16,11,67,7,19,63,64,65,0]),([w0,w2,w4,w3,w57,w64],[6,1,4,11,8,16,2,12,10,14,61,25,7,68]),([w0,w2,w38,w3,w57,w5],[1,17,3,12,5,10,16,6,18,44,11,32,83,0]),([w0,w2,w38,w3,w1,w73],[1,9,2,5,6,18,25,16,8,11,12,32,29,40,7,64,0])]
noncomputable def s9_G5x2:=[([w33,w0,w2,w3,w57,w5],[6,4,3,5,11,12,16,8,1,44,14,20,22,19,68,64,63]),([w33,w0,w2,w3,w1,w73],[6,9,2,5,11,12,8,16,15,1,25,40,14,7,63,64]),([w34,w0,w4,w3,w1,w72],[11,12,2,1,6,17,22,9,10,15,5,41,7]),([w0,w44,w45,w3,w1,w5],[6,1,3,2,26,8,12,5,4,20,24,22,7,19,64,0]),([w34,w0,w4,w3,w61,w5],[11,4,3,1,6,10,15,24,13,5,26,16,68,64,63])]
noncomputable def s9_G5x3:=[([w0,w305,w4,w3,w1,w5],[13,6,3,26,1,15,9,27,4,20,2,25,7,19]),([w125,w0,w14,w3,w1,w5],[26,8,15,4,3,6,12,2,1,18,20,7,19,63,0]),([w0,w2,w4,w3,w1,w414],[6,9,2,1,15,14,13,27,4,5,7,66]),([w0,w2,w4,w3,w1,w406],[8,11,4,2,3,13,9,1,18,6,24,23,7,19,66,63]),([w0,w2,w4,w3,w1,w175],[8,14,13,12,2,9,27,20,26,36,4,1,5,7,63,64,0]),([w0,w2,w4,w3,w1,w408],[6,8,13,9,19,4,3,17,5,34,21,2,63,64]),([w0,w2,w4,w3,w1,w409],[8,11,9,19,4,43,17,3,1,21,2,64,63]),([w34,w0,w4,w3,w1,w63],[11,4,1,2,6,22,13,15,26,16,5,7,19,72,64,63]),([w115,w0,w4,w3,w1,w30],[8,11,4,2,3,13,9,1,27,24,36,14,6,25,7,63]),([w0,w2,w4,w3,w1,w407],[8,11,9,2,4,43,17,3,10,1,21])]
noncomputable def s9_G5x4:=[([w33,w0,w2,w3,w1,w30],[11,9,5,14,2,13,16,8,4,1,24,7,19,64,63]),([w7,w0,w2,w3,w1,w122],[1,15,12,17,2,5,9,6,13,25,11,20,7,4]),([w0,w2,w325,w4,w1,w5],[18,1,15,12,17,2,3,10,14,7,64,67]),([w0,w323,w4,w3,w1,w5],[1,15,11,5,3,10,18,12,2,9,31,7]),([w0,w14,w4,w3,w61,w5],[6,3,10,4,21,1,18,11,13,15,8,5,64]),([w0,w36,w4,w3,w1,w63],[5,2,4,1,16,22,11,26,15,6,7,19,72,63,0]),([w0,w2,w4,w3,w1,w416],[8,11,5,16,14,4,2,15,7,19,67,63,65]),([w27,w0,w4,w3,w1,w63],[5,16,4,1,2,22,14,20,15,11,8,7,19,63]),([w0,w2,w4,w3,w1,w415],[6,3,1,4,2,5,16,14,22,12,20,29,7,19]),([w0,w2,w4,w3,w61,w63],[6,5,16,4,11,15,2,10,14,59,22,68,7]),([w0,w2,w38,w3,w1,w122],[1,12,2,5,6,18,16,13,4,11,31,7,19,64,0]),([w0,w14,w4,w3,w1,w72],[6,12,2,1,10,9,18,11,13,15,22,23,5,7])]
noncomputable def s9_G5x5:=[([w205,w0,w2,w4,w3,w1],[11,13,12,10,8,14,2,5,15,9,23,7,65,67]),([w204,w0,w2,w4,w3,w1],[6,8,9,13,14,2,1,17,12,4,7,65,64]),([w199,w0,w2,w4,w3,w1],[3,4,2,20,18,1,15,5,9,19,23,7,64]),([w0,w14,w2,w3,w1,w30],[11,9,2,5,4,27,14,13,47,1,8,25,7,64,63]),([w240,w0,w14,w3,w1,w5],[6,9,2,3,18,10,12,1,27,29,7,63,0]),([w33,w0,w35,w3,w1,w5],[11,9,2,3,12,1,5,14,29,20,24,22,7,4,19,63,64,0]),([w53,w0,w35,w3,w1,w5],[26,13,4,3,11,9,5,2,1,20,23,25,7,19,63,0])]
noncomputable def s9_G5x6:=[([w0,w99,w38,w3,w1,w5],[1,9,17,3,10,16,2,13,12,11,18,32,7,64,0]),([w7,w0,w2,w3,w1,w30],[1,12,17,2,5,8,9,4,64,36,22,7]),([w0,w300,w2,w3,w1,w5],[8,11,3,14,9,2,16,4,20,1,12,24,22,7,19,65,66]),([w0,w311,w2,w3,w1,w5],[5,16,6,1,3,10,18,12,2,32,31,7]),([w0,w14,w4,w3,w1,w58],[6,1,12,2,9,8,26,5,51,13,24,22,23,7,19,63,64]),([w0,w2,w4,w3,w1,w398],[6,1,13,4,2,22,30,5,14,11,29,23,7,19,66,65]),([w0,w2,w4,w3,w1,w399],[8,11,5,4,2,1,30,25,14,6,24,23,7,19,66,65]),([w0,w2,w4,w3,w117,w62],[8,13,14,12,1,5,2,10,4,56,20,30,7,68]),([w0,w2,w38,w3,w1,w30],[8,9,17,5,2,13,4,16,1,11,22,7,64,0])]
noncomputable def s9_G5x7:=[([w148,w0,w69,w3,w1,w5],[12,2,3,10,9,1,6,14,18,39,8,24,32,31,7]),([w7,w0,w99,w3,w1,w5],[1,12,17,2,3,9,13,11,20,4,18,25,22,7,64]),([w27,w0,w102,w3,w1,w5],[1,12,2,3,8,6,14,4,26,9,24,22,20,31,25,7,19,63]),([w0,w36,w102,w3,w1,w5],[1,9,2,3,34,8,26,15,4,6,31,25,7,19,63,0]),([w243,w0,w4,w3,w1,w5],[1,4,2,3,11,9,5,6,24,22,14,20,31,25,7,19,64])]
noncomputable def s9_G5x8:=[([w0,w2,w4,w3,w1,w405],[6,9,2,5,16,8,4,11,14,24,1,7,19,66,65]),([w33,w0,w2,w3,w1,w64],[6,4,2,5,11,12,16,14,8,1,25,24,7,19,71,63]),([w27,w0,w4,w3,w1,w58],[5,12,2,9,1,13,8,6,26,24,14,23,25,7,19,63]),([w0,w2,w4,w3,w1,w402],[6,9,2,1,4,3,5,11,14,20,8,24,23,7,19,66]),([w0,w2,w4,w3,w1,w403],[6,8,13,9,2,4,3,5,26,14,11,24,23,7,19,66,64]),([w0,w36,w4,w3,w1,w58],[13,9,2,1,12,8,34,15,26,6,5,23,25,7,19,0]),([w0,w99,w4,w3,w1,w30],[8,11,13,9,2,3,4,27,1,36,14,20,25,7,63]),([w34,w0,w44,w3,w1,w5],[26,12,2,3,6,33,1,5,23,20,31,25,7,4,19,64,63,0]),([w0,w2,w4,w3,w1,w404],[6,8,13,9,2,4,3,10,17,5,34,21])]
noncomputable def s9_G5x9:=[([w266,w0,w2,w3,w1,w5],[11,1,12,5,2,3,14,4,6,8,9,23,25,20,24,22,7,19]),([w46,w0,w35,w3,w1,w5],[8,9,2,3,12,1,20,26,29,5,24,22,7,4,19,63,0]),([w262,w0,w2,w3,w1,w5],[5,16,30,2,3,10,8,17,1,9,4,7]),([w0,w2,w102,w3,w1,w58],[6,8,13,9,2,3,4,5,26,14,20,24,22,23,7,19,64]),([w0,w47,w35,w3,w1,w5],[26,5,3,2,11,15,10,1,13,7,4,63,0]),([w0,w14,w2,w3,w1,w64],[6,18,12,5,2,25,4,16,1,8,13,29,7,19,63])]
noncomputable def s9_G5x10:=[([w116,w0,w2,w3,w1,w58],[13,6,12,2,3,8,9,5,23,26,14,11,32,24,22,7,19,64]),([w0,w36,w4,w3,w1,w121],[5,12,2,1,11,18,15,8,9,6,31,7,19,63,0]),([w0,w36,w4,w3,w1,w72],[5,9,2,10,1,22,11,12,15,6,13,26,41,23,7,0]),([w0,w2,w4,w3,w1,w392],[6,1,13,9,2,22,12,5,14,11,4,29,23,7,19,66]),([w27,w0,w4,w3,w1,w121],[5,16,12,2,9,1,8,6,11,24,22,14,20,7,19]),([w27,w0,w4,w3,w1,w72],[5,12,2,1,10,9,13,11,15,22,6,14,23,7]),([w11,w0,w44,w3,w1,w5],[8,12,2,3,5,20,26,4,30,23,1,24,22,7,19,64,0]),([w7,w0,w2,w3,w1,w64],[1,12,5,2,8,25,14,20,16,6,13,32,24,7,19,64]),([w296,w2,w4,w3,w1,w5],[6,3,10,1,15,14,12,5,2,9,23,7]),([w0,w2,w4,w3,w1,w174],[6,9,2,8,14,13,17,10,4,11,7,65,67,0])]
noncomputable def s9_G5x11:=[([w0,w2,w4,w3,w380,w5],[6,8,13,9,3,2,4,5,26,14,20,22,25,7,19,63,64]),([w0,w2,w334,w3,w1,w5],[6,9,2,3,1,4,11,8,14,20,24,22,23,25,7,19,65,66]),([w0,w2,w4,w3,w1,w394],[6,8,13,9,2,4,3,5,26,14,11,24,23,7,19,66,64]),([w264,w0,w4,w3,w1,w5],[1,15,12,13,34,2,26,3,9,5,23,25,7,4,19]),([w0,w36,w4,w3,w61,w5],[5,1,3,10,24,16,11,15,26,6,34,63,82,0]),([w0,w2,w4,w3,w385,w5],[8,11,5,16,3,10,4,14,6,67,15,63]),([w0,w2,w4,w3,w377,w5],[6,1,15,13,3,14,4,5,30,20,25,9,19,65,66]),([w27,w0,w4,w3,w61,w5],[5,16,4,1,3,10,24,14,6,11,15,8,63]),([w246,w0,w4,w3,w1,w5],[6,8,4,2,3,9,5,1,14,24,22,20,23,25,7,19]),([w0,w2,w4,w3,w381,w5],[8,11,3,4,2,13,9,1,18,20,22,25,19,65,63]),([w0,w316,w4,w3,w1,w5],[6,8,9,2,3,4,5,11,14,20,1,24,22,31,25,7,19]),([w0,w2,w4,w3,w1,w395],[8,11,4,2,3,13,9,17,1,18,6,7,66,63]),([w0,w2,w4,w3,w386,w5],[6,1,13,3,10,4,8,14,11,67,12,16,64]),([w0,w2,w4,w3,w379,w5],[8,11,5,3,10,18,1,4,30,13,9,65]),([w0,w2,w4,w3,w1,w393],[8,11,5,9,2,1,12,25,14,6,4,29,23,7,19,66]),([w0,w129,w69,w3,w1,w5],[1,12,17,3,10,15,18,8,2,6,46,9,32,7,0]),([w2,w326,w4,w3,w1,w5],[6,1,15,3,10,14,12,5,2,30,23,7]),([w234,w2,w4,w3,w1,w5],[6,9,2,3,1,4,5,11,14,20,8,24,22,23,25,7,19]),([w0,w2,w4,w3,w384,w5],[6,3,1,15,14,4,5,16,20,12,9,19,65,66]),([w284,w2,w4,w3,w1,w5],[6,9,2,3,1,4,5,11,14,20,8,24,22,23,25,7,19]),([w0,w2,w4,w3,w1,w396],[6,9,2,3,1,5,12,22,14,20,4,29,23,7,19,66]),([w150,w0,w14,w3,w1,w5],[8,9,2,3,12,1,26,20,29,46,24,22,7,4,19,63,0]),([w0,w2,w4,w3,w173,w5],[6,8,13,4,10,3,20,11,14,15,67,16,63,64,0]),([w245,w0,w4,w3,w1,w5],[1,4,2,3,11,9,5,6,24,22,14,20,31,25,7,19,64])]
noncomputable def s9_G5x12:=[([w0,w14,w4,w3,w1,w63],[6,4,1,2,18,5,22,11,15,33,13,8,23,7,19,64]),([w0,w2,w38,w3,w1,w64],[1,12,2,5,6,18,25,16,8,11,32,24,7,19,71,64,0]),([w215,w0,w2,w4,w3,w5],[2,3,10,18,1,15,12,9,14,64,65,67])]
noncomputable def s9_D5:=(BN (BN (BN (BN (BL s9_G5x0) (BL s9_G5x1)) (BL s9_G5x2)) (BL s9_G5x3)) (BN (BN (BL s9_G5x4) (BN (BL s9_G5x5) (BL s9_G5x6))) (BN (BN (BL s9_G5x7) (BL s9_G5x8)) (BN (BL s9_G5x9) (BN (BN (BL s9_G5x10) (BL s9_G5x11)) (BL s9_G5x12))))))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x3 : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x4 : K true s9_T s9_t 4 s9_D4 s9_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x5 : K true s9_T s9_t 4 s9_D4 s9_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x6 : K true s9_T s9_t 4 s9_D4 s9_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x7 : K true s9_T s9_t 4 s9_D4 s9_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x8 : K true s9_T s9_t 4 s9_D4 s9_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x9 : K true s9_T s9_t 4 s9_D4 s9_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x10 : K true s9_T s9_t 4 s9_D4 s9_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x11 : K true s9_T s9_t 4 s9_D4 s9_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x12 : K true s9_T s9_t 4 s9_D4 s9_G5x12 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LL s9_B s9_W s9_I4 s9_C5x1)) (LL s9_B s9_W s9_I4 s9_C5x2)) (LL s9_B s9_W s9_I4 s9_C5x3)) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x4) (LN (LL s9_B s9_W s9_I4 s9_C5x5) (LL s9_B s9_W s9_I4 s9_C5x6))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x7) (LL s9_B s9_W s9_I4 s9_C5x8)) (LN (LL s9_B s9_W s9_I4 s9_C5x9) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x10) (LL s9_B s9_W s9_I4 s9_C5x11)) (LL s9_B s9_W s9_I4 s9_C5x12))))))
noncomputable def s9_G6x0:=[([w112,w7,w0,w2,w3,w1,w5],[1,15,28,17,3,10,11,30,9,13,64,12]),([w54,w7,w0,w2,w3,w1,w5],[8,12,3,10,5,2,1,9,11,16,37,14,4,29,7,65,64,0]),([w0,w2,w332,w4,w3,w1,w5],[6,9,2,3,10,1,15,14,21,12,13,5,44,65,63]),([w124,w0,w2,w4,w3,w1,w5],[11,16,5,21,4,3,10,14,1,15,63]),([w0,w2,w333,w4,w3,w1,w5],[8,11,3,10,18,4,2,1,9,17,13,7]),([w54,w0,w2,w38,w3,w1,w5],[1,12,3,18,6,10,16,5,2,40,8,13,9,11,4,29,7,64,65,0]),([w33,w0,w2,w45,w3,w1,w5],[11,3,2,12,6,8,4,5,16,14,1,13,20,24,22,7,19,64,68,71,63,0])]
noncomputable def s9_G6x1:=[([w0,w304,w2,w4,w3,w1,w5],[6,9,2,3,1,14,10,27,4,30,11,8,5,13,39,7,69,0]),([w0,w2,w335,w4,w3,w1,w5],[8,11,3,10,18,12,27,2,30,1,15,5,7]),([w0,w2,w35,w4,w3,w1,w5],[1,18,20,3,10,4,2,9,27,63,7,64,0]),([w16,w0,w2,w4,w3,w1,w5],[1,12,27,10,3,11,18,8,2,9,13,4,7]),([w277,w0,w2,w4,w3,w1,w5],[8,12,27,10,3,11,18,2,30,15,1,5,7]),([w112,w0,w14,w2,w3,w1,w5],[11,28,3,10,18,1,33,9,2,64,13,12,6,16,29,68]),([w54,w0,w14,w2,w3,w1,w5],[11,12,3,10,5,2,9,1,18,6,16,4,29,7,65,64,63,0]),([w235,w0,w2,w4,w3,w1,w5],[11,27,10,3,1,15,12,6,2,33,14,5,7]),([w0,w2,w4,w3,w1,w64],[79,14,15,10,1,16,6,35,17,2,3,12,11,4,7,71,0]),([w0,w2,w45,w4,w3,w1,w64],[6,1,14,2,8,4,16,12,79,24,35,7,19,66,64,0])]
noncomputable def s9_G6x2:=[([w0,w2,w4,w3,w1,w378,w5],[6,1,15,13,3,10,18,4,21,5,16,2]),([w0,w2,w161,w4,w3,w1,w5],[6,3,10,1,4,2,9,27,18,11,63,5,7,64]),([w0,w2,w45,w38,w3,w1,w5],[1,3,2,6,18,10,16,12,5,8,11,32,24,13,7,64,67,83,71,0])]
noncomputable def s9_G6x3:=[([w7,w0,w2,w45,w3,w1,w5],[1,2,3,10,5,12,8,17,16,11,37,14,32,7,64,67,0]),([w0,w2,w4,w3,w1,w373,w5],[6,9,3,10,5,16,8,14,15,21,11,64]),([w0,w14,w2,w45,w3,w1,w5],[6,3,18,10,2,5,12,16,1,68,4,29,7,64,63,0]),([w54,w33,w0,w2,w3,w1,w5],[11,12,3,2,6,9,15,8,16,13,5,1,40,14,20,4,7,19,64,65,0]),([w27,w0,w4,w3,w1,w119,w5],[5,12,3,10,21,13,29,6,14,4,24,8,31,2,63,65]),([w115,w11,w0,w4,w3,w1,w5],[4,2,3,1,9,11,27,13,30,14,24,22,6,5,36,20,25,7,19,63,64,69,0]),([w116,w0,w2,w4,w3,w1,w5],[1,12,2,17,10,3,8,9,11,6,5,4,7])]
noncomputable def s9_G6x4:=[([w0,w2,w4,w3,w1,w382,w5],[8,11,3,10,18,4,21,13,15,16,1,2]),([w0,w14,w4,w3,w1,w119,w5],[6,3,10,12,18,21,29,27,1,11,8,4,2,63,64]),([w142,w0,w2,w4,w3,w1,w5],[6,15,1,21,3,10,12,14,5,16,64]),([w0,w2,w4,w3,w1,w172,w5],[6,9,3,10,1,15,14,5,16,12,21,2]),([w286,w0,w2,w4,w3,w1,w5],[8,13,12,27,3,11,17,30,15,1,16,21,64,5,20,4,63,66,0]),([w0,w2,w4,w3,w1,w375,w5],[6,9,3,10,1,15,13,16,14,21,11,63]),([w0,w158,w2,w4,w3,w1,w5],[6,3,10,12,27,1,18,2,9,11,63,5,4,7,64]),([w0,w2,w4,w3,w1,w30],[8,14,13,9,17,28,3,10,4,43,1,15,16,11,21,0]),([w0,w2,w4,w3,w1,w131,w5],[8,11,5,16,3,10,18,4,21,1,15,2])]
noncomputable def s9_G6x5:=[([w150,w0,w2,w4,w3,w1,w5],[8,13,9,27,3,12,2,14,20,4,63,1,64,5,7,19,66,0]),([w273,w0,w2,w4,w3,w1,w5],[8,9,2,17,4,3,10,1,13,5,6,37,7,63,70]),([w285,w0,w2,w4,w3,w1,w5],[8,5,9,27,3,16,17,12,15,6,63,1,20,4,21,64,66,0]),([w34,w46,w0,w4,w3,w1,w5],[9,2,3,6,13,26,1,8,15,12,27,5,20,25,7,4,19,63,64,0]),([w0,w2,w4,w3,w1,w122],[6,15,1,13,9,17,28,10,3,14,4,16,11,21,63,0]),([w34,w0,w47,w4,w3,w1,w5],[6,3,2,26,13,16,15,10,1,4,8,5,11,7,68,63,72,0]),([w53,w34,w0,w4,w3,w1,w5],[6,4,3,2,11,9,16,13,15,41,8,1,5,26,20,7,19,63,68,0]),([w27,w0,w4,w69,w3,w1,w5],[12,2,3,13,6,14,8,27,4,9,63,24,22,20,5,25,7,19,0]),([w0,w2,w4,w3,w1,w171,w5],[6,8,13,9,3,10,14,15,16,21,26,5,2]),([w0,w99,w4,w3,w1,w5],[1,15,11,13,9,17,28,10,3,4,18,16,20,21,63,0])]
noncomputable def s9_G6x6:=[([w0,w2,w4,w347,w3,w1,w5],[6,1,13,3,2,14,10,8,4,64,12,24,7,67,65,66,0]),([w0,w2,w4,w3,w1,w170,w5],[6,1,13,3,4,14,10,8,9,2,29,64,7,65,66,0]),([w8,w12,w0,w2,w4,w1,w5],[1,5,3,2,8,10,13,17,9,67,21,35,12,7]),([w0,w2,w4,w345,w3,w1,w5],[6,3,10,5,16,8,14,15,28,2,11,64]),([w0,w2,w321,w4,w3,w1,w5],[8,18,20,3,10,4,2,9,27,1,7,63]),([w80,w0,w2,w4,w3,w118,w5],[8,13,9,4,3,1,5,10,65,17,73]),([w125,w0,w2,w4,w3,w1,w5],[14,4,3,8,6,2,12,64,63,65,20,7,19,66,0]),([w114,w0,w14,w4,w3,w1,w5],[6,28,3,10,27,18,12,9,1,11,8,4,63,64])]
noncomputable def s9_G6x7:=[([w33,w0,w36,w4,w3,w1,w5],[9,2,3,11,5,18,10,15,1,8,12,29,6,31,7,63,0]),([w53,w0,w36,w4,w3,w1,w5],[13,4,3,26,2,9,15,11,5,10,41,8,1,6,23,7,63,65,0]),([w33,w27,w0,w4,w3,w1,w5],[9,2,3,12,10,1,5,6,8,14,38,29,39,24,31,7,63,69,0]),([w53,w27,w0,w4,w3,w1,w5],[13,4,3,9,10,1,2,5,6,15,38,14,23,7,65,63,0]),([w111,w7,w0,w2,w3,w1,w5],[1,12,2,3,10,17,8,9,11,4,7,64,0]),([w12,w0,w47,w2,w4,w1,w5],[5,2,10,13,3,9,4,14,18,68,63,7,45,21,35,29,23]),([w0,w47,w2,w4,w3,w1,w63],[6,5,2,16,11,4,15,81,14,13,35,7,19,63,66,0]),([w0,w2,w4,w349,w3,w1,w5],[1,15,16,5,12,2,17,3,10,6,11,45,7,64,67])]
noncomputable def s9_G6x8:=[([w0,w2,w130,w4,w1,w5],[15,1,14,12,13,17,28,10,3,42,16,21,5,4,18]),([w11,w0,w2,w38,w3,w1,w5],[8,12,2,3,10,5,13,17,16,1,9,30,23,11,4,7,64,0]),([w12,w0,w2,w45,w4,w1,w5],[8,2,3,1,10,9,12,14,18,68,64,7,45,24,21,35,23]),([w0,w2,w4,w166,w3,w1,w5],[6,3,8,2,14,10,4,64,63,67,7,65,66,0]),([w0,w2,w4,w3,w1,w63],[81,14,16,10,5,15,11,35,17,2,3,4,6,7,72,0]),([w53,w0,w2,w4,w3,w1,w72],[6,5,4,11,13,9,2,10,15,22,17,14,60,23,7,68,66])]
noncomputable def s9_G6x9:=[([w46,w0,w14,w4,w3,w1,w5],[9,2,3,12,10,1,6,8,26,5,29,51,24,23,7,63,64,0]),([w113,w0,w14,w4,w3,w1,w5],[4,2,3,10,9,18,11,1,5,6,63,8,24,23,7,0]),([w0,w44,w2,w4,w3,w1,w5],[18,20,3,10,4,27,2,5,12,64,7,63,0]),([w0,w317,w2,w4,w3,w1,w5],[6,13,3,10,18,9,27,2,5,16,12,4,1,7]),([w0,w301,w2,w4,w3,w1,w5],[8,9,2,17,4,3,10,1,5,64,11,13,7]),([w0,w297,w2,w4,w3,w1,w5],[1,5,16,9,2,3,10,11,21,4,6,34,52,29,65,63]),([w0,w2,w4,w164,w3,w1,w5],[6,1,15,3,10,14,16,5,28,2,64])]
noncomputable def s9_G6x10:=[([w0,w2,w4,w3,w1,w374,w5],[8,14,5,3,4,11,10,13,9,2,63,23,7,65,66,0]),([w80,w54,w0,w2,w4,w3,w5],[1,3,4,9,8,10,17,2,14,18,64,53,65,73]),([w202,w0,w2,w4,w3,w1],[20,18,3,10,15,1,16,5,4,21,17,28]),([w8,w0,w2,w4,w3,w1,w62],[1,5,2,8,13,4,14,30,80,35,24,23,7,19,66,0]),([w141,w0,w2,w4,w3,w1],[20,18,8,3,10,13,9,17,28,4,1,5,15,16,21]),([w141,w0,w2,w4,w3,w1,w118],[8,13,9,10,1,12,5,2,14,58,20,4,29,23,7,17,65,66]),([w11,w0,w14,w2,w3,w1,w5],[12,2,3,10,5,11,27,14,30,13,1,47,4,7,64,63,0]),([w111,w0,w14,w2,w3,w1,w5],[12,2,3,10,1,9,27,6,18,11,64,4,7,0]),([w124,w0,w2,w4,w3,w5],[14,2,15,1,16,5,21,4,10,3,17,42,18,67]),([w200,w0,w2,w4,w3,w1],[20,18,3,10,15,1,16,5,4,21,17,28])]
noncomputable def s9_G6x11:=[([w0,w44,w4,w3,w1,w5],[6,8,5,9,17,28,10,3,4,18,15,1,20,21,64,103,0]),([w0,w2,w129,w4,w3,w1,w5],[1,5,12,17,3,10,18,2,9,51,6,47,4,7,64,63,67,65,66,0]),([w148,w0,w2,w4,w3,w1,w5],[12,17,2,10,3,9,1,6,11,18,8,13,5,4,7,0]),([w210,w0,w2,w4,w3,w1,w5],[5,12,3,6,1,15,9,2,13,11,8,17,18,20,4,23,25,7,19,66,0]),([w274,w0,w2,w4,w3,w1,w5],[5,9,27,3,6,10,2,11,12,8,1,14,39,4,7,70,63,0]),([w34,w7,w0,w2,w3,w1,w5],[12,2,3,10,5,1,17,9,11,33,13,37,23,39,26,7,64,70,0]),([w116,w46,w0,w2,w3,w1,w5],[12,2,3,5,6,8,9,27,14,4,23,25,11,1,26,20,22,7,19,64,63,70,0]),([w0,w2,w4,w3,w1,w62],[80,15,16,14,1,5,35,17,2,18,12,3,4,7,63,64,66]),([w34,w0,w2,w38,w3,w1,w5],[12,2,3,18,6,10,16,33,13,5,1,23,11,31,7,64,0]),([w0,w14,w47,w4,w3,w1,w5],[6,3,2,10,1,4,18,5,15,11,68,33,23,7,63,64,0]),([w256,w0,w2,w4,w3,w1,w5],[1,5,12,17,2,10,3,8,9,64,13,11,4,7]),([w0,w160,w2,w4,w3,w1,w5],[6,3,10,12,27,18,2,9,1,11,64,4,7,63])]
noncomputable def s9_G6x12:=[([w0,w14,w69,w3,w1,w5],[6,9,17,28,10,3,4,8,1,18,15,20,21,63,39,96,0]),([w0,w2,w102,w3,w1,w5],[6,8,5,16,9,17,28,10,3,4,18,15,20,21,64,0]),([w46,w0,w2,w102,w3,w1,w5],[9,2,3,5,4,27,6,8,12,14,18,26,20,22,25,7,19,70,107,63,0]),([w11,w0,w99,w4,w3,w1,w5],[12,2,3,1,27,11,30,13,14,4,18,36,20,22,25,7,19,69,104,64,0]),([w115,w0,w4,w3,w1,w5],[6,1,15,5,16,4,21,2,3,10,17,14,11,20,28]),([w0,w159,w2,w4,w3,w1,w5],[6,13,3,10,18,12,27,5,2,9,4,7,64]),([w0,w315,w2,w4,w3,w1,w5],[6,13,3,10,18,12,17,5,2,9,4,8,7])]
noncomputable def s9_G6x13:=[([w269,w0,w2,w4,w3,w1,w5],[12,2,3,6,27,1,30,14,8,4,18,20,22,25,5,7,19,69,70,0]),([w116,w0,w2,w3,w1,w5],[11,5,16,1,15,12,2,3,10,17,21,14,4,6,20,28]),([w212,w0,w2,w4,w3,w1,w5],[5,9,3,6,8,2,12,13,4,11,1,27,26,14,20,24,22,23,25,7,19,64,66,0]),([w115,w0,w2,w4,w3,w1,w5],[5,4,17,2,9,10,3,13,6,11,8,7]),([w146,w0,w2,w4,w3,w1,w5],[9,2,3,10,8,13,17,4,1,5,6,7]),([w279,w0,w2,w4,w3,w1,w5],[8,5,12,2,17,3,10,13,4,9,11,38,7,64,63,69]),([w283,w0,w2,w4,w3,w1,w5],[13,12,3,10,8,2,17,5,4,9,6,11,38,7,65,63]),([w0,w2,w4,w3,w1,w58],[6,8,13,9,17,28,3,10,4,54,15,16,5,14,21,0]),([w46,w0,w2,w4,w3,w1,w58],[5,9,2,12,27,8,6,3,13,54,26,14,4,25,7,63,66,0]),([w7,w11,w0,w2,w3,w1,w5],[1,12,17,3,2,8,9,5,4,64,13,25,30,23,11,20,22,7,0]),([w80,w53,w0,w2,w4,w3,w5],[5,3,4,9,13,10,17,2,14,18,63,52,65,73])]
noncomputable def s9_G6x14:=[([w0,w2,w35,w3,w1,w5],[1,11,13,9,17,28,10,3,4,18,16,5,20,21,63,105,0]),([w114,w27,w0,w4,w3,w1,w5],[5,28,17,3,10,13,12,9,6,8,63,4]),([w236,w0,w4,w3,w1,w5],[6,1,15,4,21,13,17,28,10,3,42,16,5,18]),([w7,w0,w2,w69,w3,w1,w5],[12,17,2,3,8,11,14,4,13,64,9,25,20,1,22,7,0]),([w0,w306,w2,w4,w3,w1,w5],[13,9,2,17,4,3,10,5,1,63,6,8,7]),([w0,w308,w2,w4,w3,w1,w5],[13,9,2,17,4,3,10,5,1,63,6,8,7])]
noncomputable def s9_G6x15:=[([w267,w0,w2,w4,w3,w1,w5],[8,16,5,28,3,10,6,14,15,2,9,26]),([w17,w0,w2,w4,w3,w1,w5],[15,1,13,28,3,10,11,18,16,2,12]),([w11,w0,w2,w4,w3,w1,w30],[8,12,2,27,30,11,13,14,3,43,1,36,4,22,7,64,66,0]),([w142,w0,w2,w4,w3,w5],[14,2,15,1,16,5,21,4,10,3,17,50,18,67]),([w147,w0,w2,w4,w3,w1,w5],[14,28,3,10,1,15,6,16,5,2,12]),([w0,w2,w320,w4,w3,w1,w5],[6,3,10,1,15,13,28,16,14,2,11,63]),([w0,w303,w2,w4,w3,w1,w5],[8,9,2,17,4,3,10,1,5,64,11,13,7]),([w0,w298,w2,w4,w3,w1,w5],[1,15,16,5,9,2,3,10,21,6,11,12,53,65,64]),([w54,w0,w2,w4,w3,w1,w73],[11,1,12,6,9,8,2,16,25,17,14,4,29,62,7,65,64,66])]
noncomputable def s9_G6x16:=[([w0,w2,w322,w4,w3,w1,w5],[8,14,5,3,2,11,10,16,13,4,63,7,67,65,66,0]),([w0,w2,w4,w164,w1,w5],[6,8,16,5,12,17,28,10,3,18,15,21,1,4,14,50]),([w0,w157,w2,w4,w3,w1,w5],[8,11,5,16,3,10,18,28,2,1,15,12]),([w211,w0,w2,w4,w3,w1,w5],[1,12,3,10,8,9,2,11,18,6,13,17,5,4,29,23,7,66,0]),([w8,w0,w2,w4,w3,w117,w5],[1,5,3,10,8,13,4,14,68,30,21,2,99,0]),([w0,w307,w2,w4,w3,w1,w5],[6,1,15,13,3,10,18,28,2,5,16,12]),([w0,w14,w2,w3,w1,w120,w5],[6,3,10,12,18,21,1,27,23,11,64,13,4,2]),([w251,w0,w2,w4,w3,w1,w5],[1,5,12,17,2,10,3,8,9,13,4,7,63]),([w255,w0,w2,w4,w3,w1,w5],[1,5,12,17,2,10,3,13,9,63,8,6,4,7])]
noncomputable def s9_G6x17:=[([w0,w47,w36,w4,w3,w1,w5],[5,3,2,26,4,11,10,15,13,1,16,6,8,7,63,67,82,72,0]),([w242,w0,w2,w4,w3,w1,w5],[5,2,3,6,1,15,4,13,18,30,11,8,9,20,23,25,7,19,65,66,0]),([w27,w0,w47,w4,w3,w1,w5],[5,2,3,10,1,16,4,17,15,6,13,38,14,7,63,67,0]),([w33,w11,w0,w2,w3,w1,w5],[12,2,3,11,8,14,5,4,13,16,1,30,23,20,24,22,7,19,64,63,0]),([w272,w0,w2,w4,w3,w1,w5],[5,16,12,27,10,3,6,18,2,4,1,7]),([w214,w0,w2,w4,w3,w1,w5],[6,12,3,10,2,9,1,15,14,8,13,27,23,5,7,66,0]),([w0,w2,w4,w3,w1,w121],[6,8,16,5,9,17,28,10,3,4,11,15,14,21,64,0]),([w0,w2,w327,w4,w3,w1,w5],[1,5,16,12,2,17,3,10,11,34,6,45,4,7,67,63]),([w0,w47,w2,w4,w3,w61,w5],[6,3,5,16,11,4,15,68,13,90,14,20,21,19,63,0]),([w0,w2,w4,w3,w1,w72],[6,22,13,9,17,28,10,3,4,11,5,14,15,16,21,41,0]),([w0,w310,w2,w4,w3,w1,w5],[6,3,10,9,27,4,2,18,11,1,64,7,63]),([w0,w314,w2,w4,w3,w1,w5],[6,9,2,3,10,5,16,11,12,8,14,1,4,24,7,65,64])]
noncomputable def s9_G6x18:=[([w27,w46,w0,w4,w3,w1,w5],[5,12,2,3,9,13,1,8,6,63,24,22,29,14,20,23,25,7,4,19,0]),([w270,w0,w2,w4,w3,w1,w5],[5,2,3,6,8,9,4,13,11,1,12,26,14,20,24,22,23,25,7,19,64,65,66,0]),([w46,w0,w36,w4,w3,w1,w5],[5,9,2,3,12,8,1,34,15,26,29,6,13,23,25,7,4,19,63,0]),([w113,w27,w0,w4,w3,w1,w5],[5,4,2,3,10,9,17,13,6,7,63,0]),([w275,w0,w2,w4,w3,w1,w5],[8,2,3,11,4,13,9,1,18,6,5,30,20,24,22,23,25,7,19,63,65,66,0]),([w126,w0,w2,w4,w3,w1,w5],[1,2,3,10,8,4,11,18,30,6,13,9,5,24,23,7,65,66,0]),([w7,w0,w2,w3,w1,w120,w5],[1,12,3,10,21,8,17,23,11,64,13,4,2]),([w149,w0,w2,w4,w3,w1,w5],[5,9,27,10,3,6,18,13,2,4,8,7]),([w0,w2,w4,w3,w117,w5],[8,14,13,21,4,10,3,2,17,1,5,18,15,16,68,55]),([w0,w309,w2,w4,w3,w1,w5],[6,3,2,1,15,14,12,5,16,20,8,13,9,7,4,19,65,66,0]),([w233,w0,w2,w4,w3,w1,w5],[13,2,3,10,8,9,17,4,5,6,11,38,7,67,63]),([w0,w2,w4,w3,w61,w5],[6,24,13,21,4,17,10,3,2,11,5,15,16,14,20,68,0]),([w226,w0,w2,w4,w3,w1,w5],[8,2,3,10,13,9,17,4,1,11,6,37,7,67,64]),([w227,w0,w2,w4,w3,w1,w5],[6,27,10,3,5,16,4,11,2,12,14,1,7]),([w0,w2,w4,w3,w57,w5],[6,8,16,21,4,17,10,3,2,11,1,15,44,14,20,68,0]),([w0,w2,w45,w4,w3,w57,w5],[6,3,1,11,8,4,16,12,68,14,20,22,21,86,19,64,0]),([w0,w2,w4,w3,w1,w73],[6,8,25,9,17,28,10,3,14,1,4,15,16,21,11,40,0])]
noncomputable def s9_G6x19:=[([w145,w0,w2,w3,w1,w5],[11,5,16,12,8,17,28,10,3,18,15,21,1,4,6,42]),([w0,w2,w130,w4,w3,w1,w5],[1,15,11,5,16,3,10,14,28,2,63]),([w53,w0,w14,w4,w3,w1,w5],[6,4,3,9,10,1,2,11,18,15,5,23,7,65,63,64,0]),([w213,w0,w2,w4,w3,w1,w5],[8,12,3,11,2,17,30,1,18,4,6,5,27,20,22,25,13,7,63,66,0]),([w271,w0,w2,w4,w3,w1,w5],[8,5,9,2,17,3,12,10,13,63,1,6,15,21,64,66,0]),([w276,w0,w2,w4,w3,w1,w5],[8,13,30,2,17,3,21,10,1,64,5,11,15,16,63,66,0]),([w282,w0,w2,w4,w3,w1,w5],[8,9,3,10,13,2,17,4,1,11,6,37,7,65,64])]
noncomputable def s9_D6:=(BN (BN (BN (BN (BL s9_G6x0) (BN (BL s9_G6x1) (BL s9_G6x2))) (BL s9_G6x3)) (BN (BL s9_G6x4) (BL s9_G6x5))) (BN (BN (BN (BL s9_G6x6) (BN (BN (BL s9_G6x7) (BL s9_G6x8)) (BL s9_G6x9))) (BN (BL s9_G6x10) (BL s9_G6x11))) (BN (BN (BL s9_G6x12) (BL s9_G6x13)) (BN (BN (BN (BL s9_G6x14) (BL s9_G6x15)) (BL s9_G6x16)) (BN (BN (BL s9_G6x17) (BL s9_G6x18)) (BL s9_G6x19))))))
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x1 : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x2 : K true s9_T s9_t 5 s9_D5 s9_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x3 : K true s9_T s9_t 5 s9_D5 s9_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x4 : K true s9_T s9_t 5 s9_D5 s9_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x5 : K true s9_T s9_t 5 s9_D5 s9_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x6 : K true s9_T s9_t 5 s9_D5 s9_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x7 : K true s9_T s9_t 5 s9_D5 s9_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x8 : K true s9_T s9_t 5 s9_D5 s9_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x9 : K true s9_T s9_t 5 s9_D5 s9_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x10 : K true s9_T s9_t 5 s9_D5 s9_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x11 : K true s9_T s9_t 5 s9_D5 s9_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x12 : K true s9_T s9_t 5 s9_D5 s9_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x13 : K true s9_T s9_t 5 s9_D5 s9_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x14 : K true s9_T s9_t 5 s9_D5 s9_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x15 : K true s9_T s9_t 5 s9_D5 s9_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x16 : K true s9_T s9_t 5 s9_D5 s9_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x17 : K true s9_T s9_t 5 s9_D5 s9_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x18 : K true s9_T s9_t 5 s9_D5 s9_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x19 : K true s9_T s9_t 5 s9_D5 s9_G6x19 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x0) (LN (LL s9_B s9_W s9_I5 s9_C6x1) (LL s9_B s9_W s9_I5 s9_C6x2))) (LL s9_B s9_W s9_I5 s9_C6x3)) (LN (LL s9_B s9_W s9_I5 s9_C6x4) (LL s9_B s9_W s9_I5 s9_C6x5))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x6) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x7) (LL s9_B s9_W s9_I5 s9_C6x8)) (LL s9_B s9_W s9_I5 s9_C6x9))) (LN (LL s9_B s9_W s9_I5 s9_C6x10) (LL s9_B s9_W s9_I5 s9_C6x11))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x12) (LL s9_B s9_W s9_I5 s9_C6x13)) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x14) (LL s9_B s9_W s9_I5 s9_C6x15)) (LL s9_B s9_W s9_I5 s9_C6x16)) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x17) (LL s9_B s9_W s9_I5 s9_C6x18)) (LL s9_B s9_W s9_I5 s9_C6x19))))))
noncomputable def s9_G7x0:=[([w34,w0,w2,w4,w3,w1,w5],[63,6,33,49,3,10,13,14,16,1,21,17,28,92,12,5,39,64,75,67,65,0]),([w11,w0,w2,w4,w3,w1,w5],[8,12,2,3,10,14,13,17,21,11,15,16,1,30,27,4,76,28,64,5,36,63,67,65,74,0]),([w111,w0,w2,w4,w3,w1,w5],[64,1,12,2,3,10,15,6,18,13,17,21,4,16,28,101,11,5,37,76,63,67,65,0]),([w80,w0,w2,w4,w3,w1,w5],[68,10,15,16,1,5,3,9,14,4,18,17,73,2,21,63,64,0]),([w0,w2,w4,w3,w1,w119,w5],[68,14,10,16,5,3,15,9,6,4,63,27,17,20,41,48,21,2,85,64,0]),([w0,w2,w4,w69,w3,w1,w5],[6,9,17,28,10,3,4,14,8,13,63,16,15,20,21,64,1,5,95,67,65,0]),([w0,w2,w4,w3,w1,w120,w5],[68,14,10,15,1,3,16,9,11,4,64,27,17,20,49,40,21,2,88,63,0])]
noncomputable def s9_G7x1:=[([w33,w0,w2,w4,w3,w1,w5],[64,11,12,48,3,10,8,14,15,5,21,17,4,28,94,1,39,63,75,67,65,0]),([w53,w0,w2,w4,w3,w1,w5],[68,14,10,5,15,13,4,3,11,9,2,84,6,49,63,7,64,0]),([w0,w2,w4,w3,w1,w118,w5],[68,10,15,16,14,1,5,9,3,4,8,18,13,27,57,97,7,17,63,64,0]),([w0,w14,w2,w4,w3,w1,w5],[6,9,17,28,10,3,4,18,5,1,20,75,21,64,63,67,65,0]),([w7,w0,w2,w4,w3,w1,w5],[1,15,12,2,3,10,17,21,14,5,11,4,74,28,64,13,37,63,67,65,76,0])]
noncomputable def s9_G7x2:=[([w114,w0,w2,w4,w3,w1,w5],[68,14,10,3,5,63,28,17,6,15,9,12,87,13,4,64,0]),([w0,w47,w2,w4,w3,w1,w5],[68,14,10,16,15,5,2,3,11,72,13,4,17,6,63,33,64,67,0]),([w8,w0,w2,w4,w3,w1,w5],[68,10,1,5,14,8,2,13,3,17,4,30,98,18,9,63,64,67,0]),([w0,w2,w4,w38,w3,w1,w5],[8,9,17,10,3,28,4,64,6,18,5,15,1,50,21,74,36,13,102,67,65,63,0]),([w112,w0,w2,w4,w3,w1,w5],[68,14,10,15,1,3,16,28,17,11,64,9,93,33,12,63,0]),([w54,w0,w2,w4,w3,w1,w5],[68,14,10,1,16,8,12,3,6,89,9,2,11,4,48,64,7,63,0]),([w46,w0,w2,w4,w3,w1,w5],[5,9,2,3,10,16,8,6,17,4,14,15,12,27,21,78,28,63,1,26,64,67,65,77,0]),([w0,w2,w36,w4,w3,w1,w5],[63,5,2,3,4,10,16,21,11,18,1,17,42,28,77,26,8,106,67,65,64,0]),([w113,w0,w2,w4,w3,w1,w5],[63,5,4,2,3,10,16,21,11,18,8,17,15,28,91,6,1,38,78,64,67,65,0]),([w27,w0,w2,w4,w3,w1,w5],[5,16,12,2,3,10,17,21,1,6,14,4,77,28,63,8,38,64,67,65,78,0]),([w0,w2,w45,w4,w3,w1,w5],[68,14,10,15,16,1,2,3,6,71,8,12,17,11,4,64,63,67,0]),([w12,w0,w2,w4,w3,w1,w5],[68,10,15,16,1,5,3,2,14,28,18,17,9,100,12,63,64,0])]
noncomputable def s9_D7:=(BN (BL s9_G7x0) (BN (BL s9_G7x1) (BL s9_G7x2)))
set_option maxHeartbeats 0 in theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x1 : K true s9_T s9_t 6 s9_D6 s9_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x2 : K true s9_T s9_t 6 s9_D6 s9_G7x2 = true := rfl
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LN (LL s9_B s9_W s9_I6 s9_C7x0) (LN (LL s9_B s9_W s9_I6 s9_C7x1) (LL s9_B s9_W s9_I6 s9_C7x2)))
noncomputable def s9_G8x0:=[([w0,w2,w4,w3,w1,w5],[6,8,13,9,17,3,10,2,4,66,14,1,68,5,15,16,21,11,67,0])]
noncomputable def s9_D8:=(BL s9_G8x0)
theorem s9_C8x0 : K true s9_T s9_t 7 s9_D7 s9_G8x0 = true := rfl
theorem s9_I8 : LevelNT true s9_T 8 s9_D8 := (LL s9_B s9_W s9_I7 s9_C8x0)
theorem s9_L : LowN true s9_R s9_T 9 := lowSearchT s9_B s9_I8 47 (rfl)
def s10_T : Nat := 0xeee0eac0eee0eac0eee0eac0eee0eac0
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,43,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RN (RL (21,5)) (RL (25,24))) (RL (26,18))) (RN (RN (RL (6,5)) (RL (9,0))) (RL (6,18)))) (RN (RN (RN (RL (9,8)) (RL (6,0))) (RL (26,19))) (RN (RL (26,24)) (RL (14,12))))) (RN (RN (RN (RN (RL (21,20)) (RL (11,1))) (RL (7,5))) (RN (RN (RL (11,3)) (RL (7,4))) (RL (22,4)))) (RN (RN (RN (RL (6,2)) (RL (21,4))) (RL (14,10))) (RN (RL (21,19)) (RL (22,20)))))) (RN (RN (RN (RN (RN (RL (6,4)) (RL (25,1))) (RL (11,10))) (RN (RN (RL (21,17)) (RL (6,3))) (RL (7,2)))) (RN (RN (RN (RL (9,5)) (RL (22,18))) (RL (6,10))) (RN (RL (6,20)) (RL (13,1))))) (RN (RN (RN (RN (RL (9,1)) (RL (9,3))) (RL (13,5))) (RN (RL (7,3)) (RL (13,12)))) (RN (RN (RN (RL (26,10)) (RL (25,17))) (RL (9,24))) (RN (RL (9,17)) (RL (21,1))))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w0,w328,w4,w3,w1],[18,3,12,2,11,1,8,15,4,22]),([w145,w0,w2,w3,w1],[7,18,3,2,4,10,1,6,11,14,16]),([w0,w2,w350,w3,w1],[2,7,3,6,17,8,1,9,12,15]),([w217,w0,w2,w4,w3],[3,2,5,7,1,4,19,12,16,15,11,6])]
noncomputable def s10_G4x1:=[([w0,w2,w4,w3,w172],[5,14,3,1,8,13,4,18,6,10]),([w299,w2,w4,w3,w1],[5,9,7,3,11,8,1,2,15,4,6]),([w149,w0,w4,w3,w1],[5,2,7,4,1,3,10,9,11,14,6,16]),([w0,w2,w4,w3,w383],[2,7,3,16,8,1,17,9,12,15,22]),([w0,w2,w4,w352,w1],[2,7,3,4,1,10,9,5,24,11,14,6,16]),([w280,w2,w4,w3,w1],[2,5,3,10,21,7,4,9,14,1,6]),([w0,w2,w4,w3,w376],[2,5,12,11,1,3,18,16,10,14,22]),([w0,w2,w4,w3,w57],[2,5,12,3,11,1,10,9,4,14,6,16]),([w0,w2,w4,w3,w368],[2,5,12,3,13,4,1,8,9,6])]
noncomputable def s10_G4x2:=[([w0,w2,w4,w3,w131],[5,12,2,3,11,19,1,15,4,6,7,16]),([w0,w2,w346,w3,w1],[2,5,7,11,1,8,18,6,3,15]),([w0,w2,w161,w3,w1],[5,12,4,13,3,8,10,17,18,14,22]),([w0,w2,w35,w3,w1],[18,12,4,1,8,5,11,7,21,15,2,6]),([w16,w0,w2,w3,w1],[5,12,2,4,1,3,10,6,9,11,14,16]),([w223,w0,w2,w3,w1],[5,12,2,4,1,3,10,6,9,11,14,16])]
noncomputable def s10_G4x3:=[([w244,w0,w4,w3,w1],[5,2,15,11,7,1,3,9,4,14,6,16]),([w146,w2,w4,w3,w1],[2,5,7,3,11,1,10,9,4,14,6,16]),([w232,w2,w4,w3,w1],[2,5,12,3,11,10,1,9,4,14,6,16]),([w241,w0,w2,w4,w3],[5,1,2,3,7,4,10,14,16,9,11,6]),([w0,w159,w4,w3,w1],[2,5,3,15,17,7,4,9,14,1,6]),([w0,w2,w4,w3,w171],[2,5,12,3,11,4,7,9,15,14,19,6]),([w225,w0,w2,w4,w1],[5,4,19,3,12,1,8,2,7,15])]
noncomputable def s10_G4x4:=[([w254,w2,w4,w3,w1],[5,2,3,12,11,1,10,9,4,14,6,16]),([w0,w312,w4,w3,w1],[2,5,3,13,15,4,8,1,9,6]),([w0,w160,w4,w3,w1],[2,5,3,17,1,10,4,9,7,14,6,25]),([w0,w158,w2,w3,w1],[5,12,2,3,4,1,10,9,6,11,14,16]),([w0,w2,w130,w4,w1],[2,3,18,11,7,1,10,4,14,6,16]),([w221,w0,w2,w4,w1],[5,4,19,7,1,8,3,2,6,18,12,15]),([w0,w2,w4,w363,w1],[5,12,4,1,8,2,19,26,3,15,6]),([w0,w2,w4,w3,w364],[2,5,12,4,1,8,9,7,21,15,11,6]),([w0,w2,w3,w369,w1],[2,5,3,11,7,1,10,9,4,14,6,16])]
noncomputable def s10_G4x5:=[([w257,w2,w4,w3,w1],[9,18,3,7,11,8,1,15,4,6]),([w268,w0,w2,w4,w3],[5,1,2,3,7,4,10,14,16,9,11,6]),([w0,w157,w2,w4,w1],[3,2,5,11,7,1,10,9,4,6,16,14]),([w147,w0,w2,w4,w1],[3,2,5,11,7,1,10,4,6,16,9,14]),([w228,w0,w2,w4,w1],[3,2,5,11,7,1,10,4,6,16,9,14])]
noncomputable def s10_G4x6:=[([w0,w2,w4,w366,w1],[5,10,13,3,4,1,8,18,15,2,6]),([w0,w2,w4,w3,w372],[5,12,14,3,17,4,1,8,18,15,6]),([w65,w0,w2,w4,w3],[5,1,2,3,7,4,10,14,16,9,11,6]),([w2,w129,w4,w3,w1],[5,9,12,11,8,1,3,2,15,4,6]),([w0,w2,w318,w4,w3],[2,5,1,3,7,11,10,9,14,4,16,6]),([w2,w330,w4,w3,w1],[5,2,7,11,1,3,10,9,4,14,6,16]),([w0,w2,w329,w4,w3],[2,5,1,8,12,4,9,7,21,15,11,6]),([w0,w82,w2,w4,w3],[5,1,8,2,12,4,9,7,21,15,11,6]),([w0,w2,w4,w351,w3],[2,5,12,1,8,3,11,9,15,4,6]),([w0,w2,w4,w3,w362],[2,5,12,3,11,10,1,9,4,14,6,16]),([w231,w0,w2,w4,w3],[5,1,2,3,7,4,10,14,16,9,11,6])]
noncomputable def s10_G4x7:=[([w0,w2,w4,w348,w3],[2,5,12,1,8,3,13,9,6,4]),([w124,w0,w2,w4,w3],[3,18,1,19,10,4,7,2,16,11,6])]
noncomputable def s10_G4x8:=[([w287,w2,w4,w3,w1],[9,18,3,13,7,17,10,22,16,8]),([w281,w2,w4,w3,w1],[2,5,3,13,7,21,1,8,9,6]),([w125,w0,w2,w4,w3],[5,1,2,10,11,7,18,4,14,3,20]),([w230,w0,w2,w3,w1],[5,2,7,11,10,3,4,1,8,18]),([w0,w319,w4,w3,w1],[18,3,12,2,4,1,8,20,15]),([w0,w331,w4,w3,w1],[2,5,12,4,8,13,17,9,7,24,6,15]),([w237,w0,w4,w3,w1],[2,5,7,20,1,8,3,11,9,15]),([w239,w0,w4,w3,w1],[5,3,19,7,20,1,8,4,15]),([w0,w2,w4,w3,w170],[2,7,3,4,10,8,1,17,9,20]),([w0,w2,w4,w370,w1],[2,5,12,4,13,3,8,9,21,6,25,1]),([w218,w0,w2,w4,w3],[3,1,8,2,5,13,10,9,6,17])]
noncomputable def s10_D4:=(BN (BN (BN (BN (BN (BL s10_G4x0) (BL s10_G4x1)) (BL s10_G4x2)) (BL s10_G4x3)) (BN (BN (BL s10_G4x4) (BL s10_G4x5)) (BN (BL s10_G4x6) (BL s10_G4x7)))) (BL s10_G4x8))
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x1 : K true s10_T s10_t 3 s10_D3 s10_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x2 : K true s10_T s10_t 3 s10_D3 s10_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x3 : K true s10_T s10_t 3 s10_D3 s10_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x4 : K true s10_T s10_t 3 s10_D3 s10_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x5 : K true s10_T s10_t 3 s10_D3 s10_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x6 : K true s10_T s10_t 3 s10_D3 s10_G4x6 = true := rfl
theorem s10_C4x7 : K true s10_T s10_t 3 s10_D3 s10_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x8 : K true s10_T s10_t 3 s10_D3 s10_G4x8 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I3 s10_C4x0) (LL s10_B s10_W s10_I3 s10_C4x1)) (LL s10_B s10_W s10_I3 s10_C4x2)) (LL s10_B s10_W s10_I3 s10_C4x3)) (LN (LN (LL s10_B s10_W s10_I3 s10_C4x4) (LL s10_B s10_W s10_I3 s10_C4x5)) (LN (LL s10_B s10_W s10_I3 s10_C4x6) (LL s10_B s10_W s10_I3 s10_C4x7)))) (LL s10_B s10_W s10_I3 s10_C4x8))
noncomputable def s10_G5x0:=[([w12,w0,w2,w4,w3,w1],[2,7,1,8,17,3,13,5,4,9,12,21,22,0]),([w219,w0,w2,w4,w3,w1],[2,7,8,1,19,12,17,13,3,4,5,41,22]),([w0,w47,w2,w4,w3,w1],[5,12,1,8,23,18,3,2,13,11,15,36,4]),([w220,w0,w2,w4,w3,w1],[5,10,1,7,8,4,18,2,11,3,13,35,6,0]),([w46,w0,w2,w4,w3,w1],[7,4,1,10,11,5,12,2,3,18,19,9,14,6,16,0]),([w0,w2,w36,w4,w3,w1],[12,4,1,8,18,19,9,5,7,21,2,15,11,6,0]),([w113,w0,w2,w4,w3,w1],[7,11,10,8,1,4,18,5,19,2,43,21,6]),([w27,w0,w2,w4,w3,w1],[12,4,17,1,8,7,19,18,2,5,43,15,6]),([w0,w2,w45,w4,w3,w1],[2,5,1,3,29,7,28,4,10,9,14,23,20,6,16,0]),([w216,w0,w2,w4,w3,w1],[3,2,5,7,29,23,1,10,4,8,9,14,17,34])]
noncomputable def s10_G5x1:=[([w0,w2,w4,w38,w3,w1],[2,4,8,1,17,13,19,12,42,3,5,7,6]),([w112,w0,w2,w4,w3,w1],[3,2,5,13,1,8,23,4,9,7,20,30]),([w54,w0,w2,w4,w3,w1],[5,13,2,4,3,20,28,8,7,1,9,10,32,17]),([w229,w0,w2,w4,w3,w1],[5,2,13,4,17,33,12,10,8,9,7,6,1,32]),([w114,w0,w2,w4,w3,w1],[18,7,1,3,8,5,2,11,13,4,15,35,22,0]),([w8,w0,w2,w4,w3,w1],[2,7,1,8,13,23,3,5,17,9,12,4,41])]
noncomputable def s10_G5x2:=[([w0,w2,w4,w3,w365,w1],[12,1,2,8,7,19,4,5,21,3,15,11,6,17,0]),([w33,w0,w2,w4,w3,w1],[5,4,1,8,18,11,3,10,13,7,2,37,6]),([w53,w0,w2,w4,w3,w1],[5,10,4,7,18,11,3,1,2,8,13,27,6,16]),([w0,w2,w4,w39,w3,w1],[2,5,12,13,3,33,4,1,9,6,10,17,8,16,0]),([w7,w0,w2,w4,w3,w1],[19,4,1,8,2,12,5,3,7,26,21,15,11,6,0]),([w21,w0,w2,w4,w3,w1],[2,7,4,17,13,38,5,3,8,9,12,1,39,6]),([w0,w14,w2,w4,w3,w1],[5,4,1,8,3,13,10,18,2,7,15,11,6,0]),([w0,w313,w2,w4,w3,w1],[5,12,4,17,38,2,3,9,13,8,10,14,1,6,0]),([w0,w2,w4,w3,w1,w118],[2,7,4,10,17,19,1,3,24,5,13,6,8,0]),([w0,w2,w4,w3,w367,w1],[5,12,1,8,3,10,18,11,36,13,2,22,4])]
noncomputable def s10_G5x3:=[([w224,w0,w2,w4,w3,w1],[5,2,3,7,10,31,11,17,1,9,4,6,8,34]),([w0,w2,w4,w3,w1,w119],[5,12,4,17,3,10,18,14,13,8,2,6,1,0]),([w222,w0,w2,w4,w3,w1],[5,13,3,2,8,1,7,20,9,4,23,30]),([w0,w2,w37,w4,w3,w1],[2,5,3,4,13,31,7,8,9,10,1,6,25,17,0])]
noncomputable def s10_G5x4:=[([w0,w2,w4,w69,w3,w1],[5,11,1,3,8,4,2,12,9,15,13,10,20,0]),([w0,w2,w4,w3,w1,w120],[2,5,3,4,13,20,1,9,25,10,7,17,8,0]),([w11,w0,w2,w4,w3,w1],[2,4,8,1,19,20,13,5,3,12,42,7,21]),([w111,w0,w2,w4,w3,w1],[2,17,1,4,8,7,19,5,12,3,26,13,20,0]),([w13,w0,w2,w4,w3,w1],[2,7,4,10,17,40,5,8,3,1,9,24,13,6,0]),([w80,w0,w2,w4,w3,w1],[2,7,17,4,10,19,12,8,5,1,3,39,13,6]),([w0,w2,w4,w3,w371,w1],[2,5,1,8,3,13,9,6,23,20,7,4,0]),([w0,w2,w4,w3,w1,w387],[2,5,12,13,3,23,10,9,17,16,8,4,1,0]),([w34,w0,w2,w4,w3,w1],[5,4,8,1,3,20,13,2,10,18,7,37,11]),([w238,w0,w2,w4,w3,w1],[5,7,4,10,3,40,2,13,1,9,11,8,27,6])]
noncomputable def s10_D5:=(BN (BN (BN (BN (BL s10_G5x0) (BL s10_G5x1)) (BL [])) (BL s10_G5x2)) (BN (BL s10_G5x3) (BL s10_G5x4)))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x2 : K true s10_T s10_t 4 s10_D4 s10_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x3 : K true s10_T s10_t 4 s10_D4 s10_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x4 : K true s10_T s10_t 4 s10_D4 s10_G5x4 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LL s10_B s10_W s10_I4 s10_C5x1)) levelEmpty) (LL s10_B s10_W s10_I4 s10_C5x2)) (LN (LL s10_B s10_W s10_I4 s10_C5x3) (LL s10_B s10_W s10_I4 s10_C5x4)))
noncomputable def s10_G6x0:=[([w0,w2,w4,w3,w1],[5,2,7,17,20,8,1,10,3,13,18,19,23,0])]
noncomputable def s10_D6:=(BL s10_G6x0)
theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearchT s10_B s10_I6 48 (rfl)
def s11_T : Nat := 0xa8888888a0808000a8888888a0808000
def s11_R : List Nat := [0,1,2,3,4,5]
def s11_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,7,23),(5,3,35)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4,5])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s11_B s5_B s5_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D6 : BTree StP := BL []
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := levelEmpty
noncomputable def s11_G7x0:=[([w0,w2,w4,w3,w1,w5],[1])]
noncomputable def s11_D7:=(BL s11_G7x0)
theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LL s11_B s11_W s11_I6 s11_C7x0)
theorem s11_L : LowN true s11_R s11_T 8 := lowSearchT s11_B s11_I7 47 (rfl)
def s12_T : Nat := 0xeaaaaaaac0808000eaaaaaaac0808000
def s12_R : List Nat := [0,1,2,3,4,5]
def s12_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,7,23),(5,1,33)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,7,[0,2,3,4,5])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s12_B s5_B s5_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s12_t : Tabs := (1,0,s12_C.map (mkCut true s12_Z),RE,RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D6 : BTree StP := BL []
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := levelEmpty
noncomputable def s12_G7x0:=[([w0,w2,w4,w3,w1,w5],[1])]
noncomputable def s12_D7:=(BL s12_G7x0)
theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LL s12_B s12_W s12_I6 s12_C7x0)
theorem s12_L : LowN true s12_R s12_T 8 := lowSearchT s12_B s12_I7 47 (rfl)
def s13_T : Nat := 0xeaaaeaaaeaaac880eaaaeaaaeaaac880
def s13_R : List Nat := [0,1,2,3,4,5]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,1,17),(5,1,33)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[0,1,2,3,4])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s5_B s5_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D6 : BTree StP := BL []
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := levelEmpty
noncomputable def s13_G7x0:=[([w0,w2,w4,w3,w1,w5],[1])]
noncomputable def s13_D7:=(BL s13_G7x0)
theorem s13_C7x0 : K true s13_T s13_t 6 s13_D6 s13_G7x0 = true := rfl
theorem s13_I7 : LevelNT true s13_T 7 s13_D7 := (LL s13_B s13_W s13_I6 s13_C7x0)
theorem s13_L : LowN true s13_R s13_T 8 := lowSearchT s13_B s13_I7 47 (rfl)
def s14_T : Nat := 0xeaeaea00eaaac800eaeaea00eaaac800
def s14_R : List Nat := [0,1,2,3,4,5]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,1,17),(5,9,41)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,3,4,5])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s14_B s10_B s10_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D6 : BTree StP := BL []
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := levelEmpty
noncomputable def s14_G7x0:=[([w0,w2,w4,w3,w1,w5],[1])]
noncomputable def s14_D7:=(BL s14_G7x0)
theorem s14_C7x0 : K true s14_T s14_t 6 s14_D6 s14_G7x0 = true := rfl
theorem s14_I7 : LevelNT true s14_T 7 s14_D7 := (LL s14_B s14_W s14_I6 s14_C7x0)
theorem s14_L : LowN true s14_R s14_T 8 := lowSearchT s14_B s14_I7 47 (rfl)
def s15_T : Nat := 0xeaeaeac8eaeaeac8eaeaeac8eaeaeac8
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,4,[0,1,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s3_B s3_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D3 : BTree StP := BL []
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := levelEmpty
noncomputable def s15_G4x0:=[([w0,w2,w4,w3,w1],[1])]
noncomputable def s15_D4:=(BL s15_G4x0)
theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchT s15_B s15_I4 48 (rfl)
def s16_T : Nat := 0xa888a080a888a080a888a080a888a080
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,11,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (13,12)) (RL (13,25))) (RL (19,25))) (RN (RN (RL (7,5)) (RL (19,11))) (RL (19,17)))) (RN (RN (RN (RL (19,18)) (RL (19,3))) (RL (13,5))) (RN (RL (7,3)) (RL (13,9))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w0,w2,w4,w3,w1],[1,2,3,4,6,7,10,5,8,9,11])]
noncomputable def s16_D4:=(BL s16_G4x0)
theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchT s16_B s16_I4 48 (rfl)
def s17_T : Nat := 0xeaaac080eaaac080eaaac080eaaac080
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s17_B s3_B s3_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w0,w2,w4,w3,w1],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 48 (rfl)
def s18_T : Nat := 0x88808000888080008880800088808000
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,7,23)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s18_B s4_B s4_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D4 : BTree StP := BL []
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := levelEmpty
noncomputable def s18_G5x0:=[([w0,w2,w4,w3,w1],[1])]
noncomputable def s18_D5:=(BL s18_G5x0)
theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_C5x0)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 48 (rfl)
def stop_T : Nat := 0xeaaaeaaaeaaa0000eaaaaaaac8800000
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,19,27),(4,7,23),(5,1,33),(6,17,81)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,9,[0,2,3,4,5,6]),(0xf000f000f000f000f000f000f000f000,7,[0,1,4,5,6]),(0xffff000000000000ffff0000,7,[0,1,2,3,6]),(0xffff0000ffff0000,7,[0,1,2,3,5]),(0xffffffff00000000ffffffff,8,[4,0,1,2,3,6]),(0xffffffffffffffff,8,[0,1,4,2,3,5]),(0xffff0000ffff0000ffff0000ffff0000,8,[0,1,2,3,5,6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8,[0,1,3,4,5,6]),(0xf0f00000f0f00000f0f00000f0f00000,5,[0,1,3,5,6]),(0xf0f0f0f000000000f0f0f0f0,5,[4,0,1,3,6]),(0xf0f0f0f0f0f0f0f0,5,[0,1,4,3,5]),(0xffffffff,6,[1,4,0,2,3]),(0xff000000ff000000ff000000ff000000,5,[0,1,2,5,6]),(0xff00ff0000000000ff00ff00,5,[4,0,1,2,6]),(0xff00ff00ff00ff00,5,[0,1,4,2,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) stop_B s9_B s9_L rfl,mkSlice (w:=12) stop_B s10_B s10_L rfl,mkSlice (w:=16) stop_B s5_B s5_L rfl,mkSlice (w:=16) stop_B s5_B s5_L rfl,mkSlice (w:=0) stop_B s11_B s11_L rfl,mkSlice (w:=0) stop_B s12_B s12_L rfl,mkSlice (w:=16) stop_B s13_B s13_L rfl,mkSlice (w:=4) stop_B s14_B s14_L rfl,mkSlice (w:=20) stop_B s15_B s15_L rfl,mkSlice (w:=4) stop_B s16_B s16_L rfl,mkSlice (w:=4) stop_B s17_B s17_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=24) stop_B s15_B s15_L rfl,mkSlice (w:=8) stop_B s16_B s16_L rfl,mkSlice (w:=8) stop_B s17_B s17_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(2,1,5),(3,6,0)]))) (RN (RL (1,[(3,0,4)])) (RL (0,[(0,0,2),(1,6,4)])))) (RN (RN (RL (2,[(3,0,2),(1,5,4)])) (RL (0,[(0,0,1),(1,6,4)]))) (RL (0,[(0,2,3)])))) (RN (RN (RN (RL (3,[(2,0,4)])) (RL (4,[(0,1,3),(1,6,4)]))) (RL (0,[(2,0,4),(3,6,2)]))) (RN (RN (RL (5,[(0,0,4),(3,6,3)])) (RL (0,[(3,0,2),(2,2,5)]))) (RL (0,[(0,1,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,0,1),(1,6,4)]))) (RL (0,[(3,0,3),(1,6,5)]))) (RN (RN (RL (1,[(3,0,2),(1,5,3)])) (RL (0,[(3,0,2),(1,6,4)]))) (RL (2,[(1,2,4)])))) (RN (RN (RN (RL (3,[(3,0,3)])) (RL (3,[(0,0,2),(3,5,3)]))) (RL (0,[(1,0,4),(0,6,1)]))) (RN (RN (RL (1,[(1,0,2)])) (RL (6,[(0,0,3),(3,6,2)]))) (RL (0,[(1,0,5),(1,4,5)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(3,0,1)]))) (RN (RL (2,[(1,0,3)])) (RL (0,[(0,0,2),(1,6,5)])))) (RN (RN (RL (1,[(1,3,4)])) (RL (0,[(3,0,3),(0,6,2)]))) (RL (0,[(2,1,5),(1,6,0)])))) (RN (RN (RN (RL (2,[(3,0,3)])) (RL (0,[(0,0,4),(3,6,1)]))) (RL (0,[(1,0,5),(1,6,4)]))) (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,3),(0,1,3)]))) (RL (0,[(2,0,5),(3,6,2)]))))) (RN (RN (RN (RN (RL (1,[(2,0,3)])) (RL (0,[(1,0,5),(3,6,1)]))) (RL (0,[(2,0,5),(2,1,5)]))) (RN (RN (RL (4,[(0,1,3),(3,6,4)])) (RL (0,[(1,0,5),(3,6,2)]))) (RL (2,[(1,3,4)])))) (RN (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(0,1,3),(3,6,0)]))) (RL (0,[(3,0,3),(1,6,4),(1,5,6)]))) (RN (RN (RL (2,[(1,0,4)])) (RL (0,[(0,2,3),(3,6,0)]))) (RL (0,[(1,0,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(2,0,5),(3,6,1)]))) (RN (RL (0,[(3,0,3),(1,6,4)])) (RL (0,[(2,0,4),(0,6,2)])))) (RN (RN (RL (3,[(3,0,2),(1,5,4)])) (RL (0,[(2,0,4),(0,6,1)]))) (RL (0,[(2,1,5)])))) (RN (RN (RN (RL (1,[(1,0,3),(2,5,4)])) (RL (0,[(0,0,1),(3,0,1)]))) (RL (0,[(2,2,5)]))) (RN (RN (RL (0,[(1,0,5),(2,6,4)])) (RL (0,[(0,0,3),(3,6,2)]))) (RL (0,[(1,4,5),(2,1,5)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,4),(3,6,1),(1,5,7)]))) (RL (2,[(2,3,4)]))) (RN (RN (RL (4,[(2,0,1),(1,6,5)])) (RL (0,[(1,0,4),(3,6,2),(1,5,7)]))) (RL (0,[(2,1,4),(1,6,5)])))) (RN (RN (RN (RL (3,[(0,0,2)])) (RL (0,[(3,0,1),(2,1,5)]))) (RL (0,[(1,0,4)]))) (RN (RN (RL (1,[(3,0,3)])) (RL (3,[(0,0,3),(3,5,2)]))) (RL (0,[(1,0,5),(0,6,1)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,3),(2,6,0),(1,5,7)]))) (RN (RL (3,[(2,0,3)])) (RL (0,[(2,0,5),(0,6,2)])))) (RN (RN (RL (1,[(3,0,2),(1,5,4)])) (RL (0,[(3,0,3),(0,6,2),(1,5,7)]))) (RL (0,[(2,2,4),(1,6,0)])))) (RN (RN (RN (RL (3,[(3,0,2)])) (RL (6,[(0,0,2),(3,6,3)]))) (RL (0,[(1,0,4),(0,5,6)]))) (RN (RN (RL (3,[(2,0,2)])) (RL (0,[(0,0,2),(3,6,3)]))) (RL (0,[(2,2,4),(2,6,5)]))))) (RN (RN (RN (RN (RL (1,[(0,0,2)])) (RL (0,[(0,1,3),(3,0,1)]))) (RL (0,[(2,0,5),(2,6,4)]))) (RN (RN (RL (5,[(3,0,2),(1,6,5)])) (RL (0,[(0,2,3),(3,0,2)]))) (RL (0,[(2,0,4),(2,2,4)])))) (RN (RN (RN (RL (3,[(0,0,3)])) (RL (0,[(0,1,3),(0,6,0),(2,2,7)]))) (RL (0,[(3,0,3),(3,6,1)]))) (RN (RN (RL (1,[(0,0,4)])) (RL (0,[(0,0,3),(0,6,2),(2,1,7)]))) (RL (0,[(2,0,4),(0,6,1),(2,2,7)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,5),(0,6,1)]))) (RN (RL (0,[(0,0,1),(3,6,2)])) (RL (0,[(2,2,4),(3,6,0)])))) (RN (RN (RL (2,[(3,0,3),(1,5,4)])) (RL (0,[(2,1,4),(3,6,0)]))) (RL (0,[(2,1,5),(1,6,4)])))) (RN (RN (RN (RL (2,[(3,0,2)])) (RL (0,[(0,0,1)]))) (RL (0,[(2,0,4),(1,6,5)]))) (RN (RN (RL (4,[(0,1,4),(3,6,3)])) (RL (0,[(0,0,3)]))) (RL (0,[(2,0,5),(2,2,5)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,4),(3,6,1)]))) (RL (1,[(3,3,4)]))) (RN (RN (RL (0,[])) (RL (0,[(1,0,4),(3,6,2)]))) (RL (0,[(2,2,4),(1,6,5)])))) (RN (RN (RN (RL (2,[(0,0,3)])) (RL (6,[(0,0,2),(1,6,3)]))) (RL (0,[(1,0,4),(2,0,4)]))) (RN (RN (RL (0,[(0,0,2),(3,6,1)])) (RL (2,[(0,0,3),(3,5,2)]))) (RL (0,[(1,0,5),(0,6,2)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,1,3),(2,6,0),(1,4,7)]))) (RN (RL (3,[(1,0,3)])) (RL (0,[(2,2,5),(3,6,0)])))) (RN (RN (RL (7,[(1,0,4)])) (RL (0,[(3,0,3),(0,6,2),(1,4,7)]))) (RL (0,[(2,1,4),(2,6,5)])))) (RN (RN (RN (RL (1,[(3,0,2)])) (RL (0,[(0,0,5),(3,6,1)]))) (RL (2,[(0,0,4)]))) (RN (RN (RL (3,[(1,0,2)])) (RL (0,[(0,0,3),(0,2,3)]))) (RL (0,[(2,0,5)]))))) (RN (RN (RN (RN (RL (1,[(2,0,4)])) (RL (0,[(1,0,5),(3,6,1),(1,4,7)]))) (RL (0,[(2,2,5),(1,6,0)]))) (RN (RN (RL (2,[(2,0,3)])) (RL (0,[(3,0,2)]))) (RL (0,[(2,1,4)])))) (RN (RN (RN (RL (2,[(2,0,4)])) (RL (0,[(0,0,3),(3,6,1)]))) (RL (0,[(3,0,3),(3,6,2)]))) (RN (RN (RL (0,[(0,1,3),(0,6,0)])) (RL (0,[(0,0,3),(0,6,2)]))) (RL (0,[(3,0,1),(3,6,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (0,[(2,0,5),(0,6,1),(2,2,7)]))) (RN (RL (2,[(2,2,4)])) (RL (0,[(2,0,4),(0,6,2),(2,1,7)])))) (RN (RN (RL (3,[(3,0,3),(1,5,4)])) (RL (0,[(1,0,5),(3,6,2),(1,4,7)]))) (RL (0,[(0,2,3),(1,6,0)])))) (RN (RN (RN (RL (1,[(1,0,4),(2,5,3)])) (RL (0,[(2,0,3),(3,6,1)]))) (RL (0,[(2,2,5),(1,6,4)]))) (RN (RN (RL (5,[(0,0,3),(3,6,4)])) (RL (0,[(0,0,3),(3,0,3)]))) (RL (0,[(2,0,5),(1,6,4)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(3,0,1),(1,6,5)]))) (RL (0,[(2,0,4),(2,1,4)]))) (RN (RN (RL (0,[(1,0,4),(2,6,5)])) (RL (0,[(3,0,2),(1,6,5)]))) (RL (0,[(1,4,5)])))) (RN (RN (RN (RL (1,[(1,0,4)])) (RL (5,[(0,0,3),(1,6,4)]))) (RL (0,[(1,4,5),(2,2,5)]))) (RN (RN (RL (1,[(0,0,3)])) (RL (0,[(0,0,2),(3,0,2)]))) (RL (0,[(1,0,5),(2,0,5)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(2,0,4),(3,6,1)]))) (RN (RL (1,[(2,3,4)])) (RL (0,[(2,0,5),(0,6,2),(2,1,7)])))) (RN (RN (RL (7,[(1,0,5)])) (RL (0,[(3,0,2),(3,6,3)]))) (RL (0,[(2,2,4)])))) (RN (RN (RN (RL (2,[(0,0,2)])) (RL (2,[(0,0,2),(3,5,3)]))) (RL (0,[(1,0,4),(0,6,2)]))) (RN (RN (RL (2,[(1,0,2)])) (RL (0,[(0,0,2)]))) (RL (0,[(1,0,5),(0,4,6)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(3,0,1),(2,1,4)]))) (RL (0,[(2,0,4)]))) (RN (RN (RL (2,[(2,0,2)])) (RL (0,[(3,0,2),(2,2,4)]))) (RL (0,[(0,1,3),(1,6,0)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(0,0,1),(3,6,3)]))) (RL (0,[(2,1,4),(1,6,0)]))) (RN (RN (RL (0,[(0,1,3),(2,6,0)])) (RL (0,[(3,0,3)]))) (RL (0,[(0,0,1),(1,6,5)])))))))))
def stop_t : Tabs := (200,107,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (23,21)) (RL (37,1))) (RN (RL (49,17)) (RL (33,7)))) (RN (RN (RL (33,17)) (RL (110,14))) (RL (33,48)))) (RN (RN (RN (RL (23,7)) (RL (85,71))) (RN (RL (49,21)) (RL (37,21)))) (RN (RN (RL (27,26)) (RL (53,29))) (RL (33,9))))) (RN (RN (RN (RN (RL (81,17)) (RL (41,32))) (RN (RL (97,96)) (RL (81,88)))) (RN (RN (RL (81,80)) (RL (27,90))) (RL (30,58)))) (RN (RN (RN (RL (30,14)) (RL (27,11))) (RL (101,69))) (RN (RN (RL (85,21)) (RL (85,20))) (RL (33,13)))))) (RN (RN (RN (RN (RN (RL (27,19)) (RL (89,17))) (RN (RL (33,36)) (RL (93,29)))) (RN (RN (RL (110,108)) (RL (53,52))) (RL (23,6)))) (RN (RN (RN (RL (33,32)) (RL (23,3))) (RN (RL (89,88)) (RL (31,54)))) (RN (RN (RL (89,25)) (RL (94,78))) (RL (97,65))))) (RN (RN (RN (RN (RL (110,46)) (RL (41,1))) (RN (RL (27,18)) (RL (113,112)))) (RN (RN (RL (23,22)) (RL (61,60))) (RL (23,86)))) (RN (RN (RN (RL (110,102)) (RL (30,54))) (RL (81,16))) (RN (RN (RL (37,36)) (RL (105,73))) (RL (53,21))))))) (RN (RN (RN (RN (RN (RN (RL (27,25)) (RL (85,17))) (RN (RL (33,40)) (RL (33,5)))) (RN (RN (RL (81,65)) (RL (30,10))) (RL (62,54)))) (RN (RN (RN (RL (110,78)) (RL (27,3))) (RN (RL (23,18)) (RL (31,86)))) (RN (RN (RL (31,15)) (RL (37,4))) (RL (81,25))))) (RN (RN (RN (RN (RL (110,106)) (RL (81,73))) (RN (RL (85,84)) (RL (89,80)))) (RN (RN (RL (62,46)) (RL (27,58))) (RL (30,90)))) (RN (RN (RN (RL (30,22)) (RL (30,6))) (RL (33,65))) (RN (RN (RL (37,5)) (RL (89,24))) (RL (81,29)))))) (RN (RN (RN (RN (RN (RL (23,19)) (RL (62,58))) (RN (RL (81,69)) (RL (45,13)))) (RN (RN (RL (81,67)) (RL (35,34))) (RL (94,86)))) (RN (RN (RN (RL (30,28)) (RL (30,15))) (RL (30,78))) (RN (RN (RL (57,25)) (RL (41,8))) (RL (97,1))))) (RN (RN (RN (RN (RL (33,1)) (RL (94,90))) (RN (RL (81,21)) (RL (85,80)))) (RN (RN (RL (94,92)) (RL (57,56))) (RL (23,54)))) (RN (RN (RN (RL (30,26)) (RL (30,86))) (RL (33,0))) (RN (RN (RL (41,40)) (RL (81,77))) (RL (37,32)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0:=[([w0,w2,w343,w3,w1,w5,w6],[11,1,16,3,5,7,23,9,10,8,14,2,20,6,13,17]),([w248,w0,w2,w3,w1,w5,w6],[2,4,6,11,3,5,7,23,9,10,1,8,14,20,13,17]),([w0,w2,w338,w3,w1,w19,w6],[11,1,4,3,9,8,5,7,6,12,22,14,23,2,20]),([w0,w2,w4,w355,w1,w19,w6],[11,1,4,3,9,8,5,7,6,12,22,14,23,2,20]),([w0,w2,w4,w360,w1,w5,w6],[11,1,14,5,7,23,9,10,8,2,4,6,20,13,17,109]),([w252,w0,w2,w4,w1,w5,w6],[1,4,9,10,8,7,5,6,12,13,2,20,17,110,109])]
noncomputable def stop_G6x1:=[([w17,w0,w2,w4,w1,w19,w6],[11,3,1,9,15,4,8,5,7,12,6,22,23,2,20]),([w23,w16,w0,w2,w3,w1,w5],[16,7,11,12,14,9,10,8,4,1,13,3,23,2,6,20,17]),([w247,w0,w2,w3,w1,w5,w6],[2,4,6,11,3,5,7,23,9,10,1,8,14,20,13,17]),([w20,w16,w0,w2,w3,w1,w6],[16,11,8,1,9,10,3,5,7,13,4,12,2,6,14,20]),([w16,w0,w2,w3,w1,w5,w22],[11,4,2,6,3,9,10,8,12,14,21,1,20,26,17,5,13]),([w0,w2,w4,w358,w1,w5,w22],[11,1,4,3,9,10,8,6,12,15,21,18,2,17]),([w0,w2,w341,w3,w1,w5,w22],[11,1,4,3,9,10,8,6,12,14,21,18,2,26,17])]
noncomputable def stop_G6x2:=[([w17,w0,w2,w4,w1,w5,w22],[11,3,1,9,15,4,10,8,12,6,21,2,20,17,5,13]),([w20,w17,w0,w2,w4,w1,w6],[14,11,8,1,9,10,7,5,4,13,6,12,3,2,20]),([w253,w0,w2,w4,w1,w5,w6],[1,4,9,10,8,7,5,6,12,13,2,20,17,112,109])]
noncomputable def stop_G6x3:=[([w23,w17,w0,w2,w4,w1,w5],[14,7,11,12,16,9,10,8,3,1,13,4,23,2,20,6,17]),([w138,w0,w2,w4,w3,w19,w22],[12,16,1,4,14,3,7,10,8,117,51,2,118]),([w13,w0,w2,w4,w3,w19,w22],[12,16,1,4,14,3,8,7,10,9,51,117,2,118]),([w16,w0,w2,w3,w1,w19,w6],[11,4,2,6,3,9,8,5,7,12,22,14,23,1,20]),([w0,w2,w4,w3,w1,w74,w76],[11,1,4,6,3,9,12,14,5,7,25,2,20,26,17,8]),([w0,w2,w4,w3,w1,w75,w77],[11,1,3,15,5,7,23,9,6,12,4,2,20,17,8]),([w0,w2,w4,w3,w1,w74,w22],[11,1,4,6,3,9,12,14,21,8,5,7,2,20,26,118]),([w0,w2,w4,w3,w1,w19,w76],[11,1,4,6,3,9,12,14,10,8,5,7,51,2,20,26,17]),([w0,w2,w4,w3,w1,w75,w22],[11,1,4,3,15,9,12,6,21,8,5,7,2,20,118]),([w0,w2,w4,w3,w1,w19,w77],[11,1,4,3,15,9,12,6,8,5,7,51,23,2,20,17])]
noncomputable def stop_D6:=(BN (BL stop_G6x0) (BN (BL stop_G6x1) (BN (BL stop_G6x2) (BL stop_G6x3))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LN (LL stop_B stop_W stop_I5 stop_C6x1) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))))
noncomputable def stop_G7x0:=[([w16,w0,w2,w3,w1,w5,w400,w6],[11,2,3,9,5,7,25,6,26,10,1,14,30,23,41,20,22,8,116]),([w16,w0,w2,w3,w1,w5,w6,w24],[11,16,2,3,9,19,15,6,23,22,7,21,1,10,18,46,8,5]),([w65,w13,w0,w2,w4,w3,w5,w6],[13,19,6,14,33,10,5,7,1,4,26,11,119,3,74,34,2]),([w9,w0,w2,w4,w3,w1,w5,w123],[12,16,14,13,10,7,1,4,9,3,45,108,6,60,2,20,22]),([w9,w0,w2,w59,w4,w3,w1,w5],[12,3,13,8,10,15,1,9,16,7,5,29,38,21,18,2,4,17,112]),([w49,w7,w0,w2,w3,w1,w5,w6],[12,13,8,3,10,1,9,5,7,14,4,42,41,40,35,20,17,257,109]),([w25,w7,w0,w2,w3,w1,w5,w106],[4,24,7,3,9,8,1,10,13,14,21,112,20,17,123]),([w250,w16,w0,w2,w3,w1,w5,w6],[23,19,3,8,5,11,7,63,1,14,29,2,26,9,36,6,96,10,139]),([w0,w2,w100,w3,w1,w5,w6],[11,12,14,13,10,33,7,5,4,18,6,25,19,15,1,3,2,23,21,22,303]),([w66,w0,w2,w4,w3,w1,w19,w6],[11,12,3,15,9,8,5,7,10,18,31,1,2,4,51,115]),([w25,w0,w2,w83,w3,w1,w5,w6],[11,24,14,36,8,13,1,10,6,4,3,5,42,41,21,15,17,114,110])]
noncomputable def stop_G7x1:=[([w0,w2,w4,w354,w3,w1,w19,w6],[11,1,4,9,5,7,6,12,22,32,8,23,2,20,14,57,3,109]),([w28,w20,w0,w2,w4,w3,w1,w6],[8,11,19,3,22,29,38,1,14,7,9,6,123,5,2,18,108]),([w29,w20,w0,w2,w4,w3,w1,w6],[8,11,1,4,9,27,43,12,16,7,13,5,109,2,20,6,108]),([w20,w0,w2,w4,w3,w1,w15,w24],[12,16,14,13,5,1,4,9,3,108,6,10,21,2,20,24,15,22,7]),([w0,w2,w37,w4,w3,w1,w5,w76],[11,1,3,8,5,38,19,15,63,7,14,2,4,9,36,18,6,118]),([w12,w0,w2,w100,w3,w1,w5,w6],[12,9,8,5,4,7,10,2,26,28,14,11,27,23,25,109,3,34,1,20])]
noncomputable def stop_G7x2:=[([w16,w65,w0,w2,w3,w1,w5,w6],[6,23,2,4,14,8,7,5,11,15,33,1,19,9,34]),([w29,w8,w0,w2,w4,w1,w62,w6],[3,1,10,4,9,5,7,12,6,13,11,111,2,20,109]),([w195,w0,w2,w4,w3,w1,w19,w6],[11,12,3,22,5,7,1,9,16,14,29,8,148,4,25,2,20,6,155,0]),([w196,w0,w2,w4,w3,w1,w19,w6],[11,12,16,9,5,7,2,22,4,148,26,27,8,1,3,23,20,6,153,0]),([w0,w2,w4,w3,w1,w5,w88,w6],[11,1,4,6,19,3,15,9,5,7,25,22,2,8]),([w0,w2,w4,w3,w1,w5,w89,w6],[11,1,3,15,5,7,23,9,19,6,4,22,2,8]),([w0,w2,w340,w4,w3,w1,w5,w22],[11,1,3,9,10,8,38,14,12,44,18,2,16,40,5,4,17,123]),([w0,w2,w4,w3,w1,w5,w417,w6],[11,1,4,6,19,3,15,9,5,7,25,22,2,8]),([w28,w0,w2,w84,w3,w1,w5,w6],[11,19,1,14,22,5,9,7,6,4,3,25,15,42,116,40,112]),([w0,w2,w4,w3,w1,w5,w420,w6],[11,1,3,15,5,7,23,9,19,6,4,22,2,8]),([w29,w0,w2,w4,w86,w1,w5,w6],[11,1,16,9,5,15,7,3,23,19,6,13,2,8,39,4,58,17,116,113])]
noncomputable def stop_G7x3:=[([w7,w0,w2,w3,w1,w5,w6,w78],[1,3,9,10,8,12,13,40,4,14,16,6,11,21,36,35,24,62,17,5,109]),([w0,w2,w4,w3,w1,w5,w78,w24],[11,1,16,3,9,15,7,19,6,22,25,2,110,35,8,114]),([w11,w0,w2,w4,w3,w1,w19,w6],[12,3,22,8,5,7,1,9,16,14,29,11,148,4,2,20,6,115,110,0]),([w9,w25,w7,w0,w2,w3,w1,w5],[1,13,8,4,7,10,24,9,3,14,112,20,17]),([w7,w0,w2,w3,w1,w5,w132,w6],[1,3,9,5,7,6,25,11,4,41,24,14,13,36,16,97,61,98,8,110,108]),([w0,w2,w4,w3,w1,w5,w79,w24],[11,1,14,9,4,19,6,15,7,23,22,117,34,2,8,114]),([w48,w25,w0,w2,w4,w3,w1,w5],[1,13,3,19,6,7,15,11,10,5,18,31,108,9,8,14,2,22,123]),([w48,w26,w0,w2,w4,w3,w1,w5],[1,13,4,11,7,19,6,9,10,15,5,32,2,108,8,16,22,109]),([w20,w0,w2,w59,w4,w3,w1,w6],[11,10,12,9,8,3,5,15,18,1,29,13,16,31,35,21,2,24,4,108]),([w197,w0,w2,w4,w3,w1,w5,w6],[23,24,15,3,22,5,7,11,6,4,9,2,19,1,112]),([w198,w0,w2,w4,w3,w1,w5,w6],[25,24,6,22,4,5,7,11,9,3,15,2,19,1,113])]
noncomputable def stop_G7x4:=[([w10,w17,w0,w2,w4,w1,w5,w6],[3,12,16,13,7,5,15,1,4,9,10,19,6,23,8,11,48,2,22]),([w26,w8,w0,w2,w4,w1,w5,w24],[3,1,7,4,9,19,6,22,11,15,23,2,108,113]),([w23,w0,w2,w68,w4,w3,w1,w5],[7,5,12,11,3,9,15,30,18,1,31,8,21,2,19,4,17]),([w23,w0,w2,w163,w4,w3,w1,w5],[21,12,3,13,8,10,14,2,18,38,5,11,1,4,40,9,16,17,123]),([w8,w65,w0,w2,w4,w1,w5,w6],[1,4,19,6,33,5,7,3,26,14,15,11,23,8,34,9,2]),([w0,w2,w4,w60,w3,w1,w5,w24],[11,1,9,16,19,14,6,23,7,22,10,46,27,5,34,2,4,3,114,117,113]),([w52,w8,w0,w2,w4,w1,w5,w6],[12,9,27,7,4,2,10,8,6,13,3,39,26,28,34,20,17,116,109]),([w17,w278,w0,w2,w4,w1,w5,w6],[11,1,4,8,5,7,19,6,25,33,15,23,13,74,10,9,2,139]),([w51,w17,w0,w2,w4,w1,w5,w6],[12,13,5,7,11,3,10,8,1,9,16,29,14,23,4,30,35,2,20,6,17,252]),([w7,w154,w0,w2,w3,w1,w5,w6],[1,3,9,8,10,5,7,14,12,13,36,2,17,121,112]),([w97,w0,w2,w37,w4,w1,w5,w6],[1,3,11,5,8,23,7,15,19,89,2,29,16,9,36,18,6,115]),([w23,w11,w0,w2,w4,w3,w1,w5],[5,12,3,13,8,7,10,1,9,16,14,30,31,4,11,2,20,6,17,110,126,0])]
noncomputable def stop_G7x5:=[([w9,w0,w2,w4,w3,w1,w5,w134],[12,6,14,13,8,10,7,3,2,9,38,18,1,40,5,21,47,17,108,110,126,118]),([w9,w0,w2,w4,w3,w1,w5,w135],[12,16,15,13,8,10,7,1,4,9,43,58,5,21,47,2,20,6,17,108,111,126]),([w17,w0,w2,w4,w1,w5,w401,w6],[11,1,4,9,5,7,19,6,22,25,23,57,15,10,2,8,116]),([w0,w2,w4,w3,w1,w5,w6,w422],[11,1,16,3,9,10,8,15,21,6,12,18,13,24,35,2,17,5]),([w0,w2,w4,w3,w1,w5,w6,w423],[11,1,14,9,10,8,4,6,24,21,15,18,34,2,17,5]),([w0,w2,w4,w3,w1,w5,w6,w428],[11,1,4,6,3,9,10,8,24,15,21,18,2,17,5]),([w0,w2,w4,w3,w1,w5,w6,w430],[11,1,3,15,9,10,8,6,24,4,21,18,2,17,5]),([w10,w0,w2,w68,w4,w3,w1,w6],[12,3,9,5,7,15,1,13,8,30,11,31,18,2,4,110]),([w0,w2,w4,w3,w1,w5,w6,w427],[12,16,23,3,13,8,18,10,21,14,24,6,15,1,2,17,110,112]),([w0,w2,w4,w3,w1,w5,w6,w426],[12,16,14,21,13,8,18,10,25,4,24,6,111,1,2,5,17,108,113])]
noncomputable def stop_G7x6:=[([w31,w0,w2,w4,w3,w1,w5,w24],[1,3,9,11,4,22,6,19,7,25,15,117,12,16,14,2,112]),([w32,w0,w2,w4,w3,w1,w5,w24],[1,4,9,22,19,6,7,11,3,15,23,110,12,16,14,2,113]),([w0,w127,w2,w4,w3,w1,w5,w24],[12,6,4,3,13,15,23,31,7,22,24,46,10,11,1,5,2,20,112,117,108]),([w0,w128,w2,w4,w3,w1,w5,w24],[12,16,15,3,13,10,5,46,25,6,32,24,7,22,11,1,4,2,20,113,117,108]),([w139,w20,w0,w2,w4,w3,w1,w6],[11,12,3,13,29,38,7,1,52,9,16,8,6,4,65,14,2,20,123]),([w140,w20,w0,w2,w4,w3,w1,w6],[11,12,16,9,27,43,7,2,14,72,26,8,4,3,5,71,13,1,20,6,109]),([w28,w0,w2,w4,w3,w1,w5,w92],[11,19,3,22,5,38,1,15,18,7,14,9,2,4,10,6,8,65,108]),([w29,w0,w2,w4,w3,w1,w5,w93],[11,1,4,9,5,43,19,6,13,7,2,16,8,3,10,15,71,17,108])]
noncomputable def stop_G7x7:=[([w7,w81,w0,w2,w3,w1,w5,w6],[1,3,33,10,5,7,12,9,4,14,16,6,11,25,35,13,73,26,109]),([w20,w11,w0,w2,w4,w3,w1,w6],[8,1,3,13,5,7,12,9,10,16,14,29,11,31,4,2,20,6,112,127,0]),([w0,w2,w4,w3,w1,w5,w6,w432],[11,1,4,6,19,3,15,9,25,22,7,10,21,2,18,46,8,5]),([w0,w2,w4,w3,w1,w5,w6,w433],[11,1,3,15,9,19,6,4,23,22,7,21,2,10,18,46,8,5]),([w66,w13,w0,w2,w4,w3,w5,w6],[12,3,15,10,7,5,1,8,16,13,9,18,31,11,4,17,2,115]),([w48,w20,w0,w2,w4,w3,w1,w15],[12,16,14,13,1,4,9,3,108,10,21,2,20,6])]
noncomputable def stop_G7x8:=[([w52,w16,w0,w2,w3,w1,w5,w6],[12,9,5,7,11,4,6,14,2,10,26,8,27,25,3,28,23,34,1,20,17,110]),([w17,w0,w2,w4,w1,w5,w6,w24],[11,3,1,9,15,19,6,16,23,22,7,10,21,2,18,46,8,5]),([w208,w0,w2,w4,w3,w1,w5,w6],[12,16,3,13,29,11,7,25,6,15,1,19,52,9,4,10,35,2,17,8,110,114]),([w189,w0,w2,w4,w3,w1,w5,w6],[1,4,3,9,11,10,6,25,5,19,22,12,14,15,16,8,7,21,2,18,60,127]),([w209,w0,w2,w4,w3,w1,w5,w6],[12,16,14,9,27,23,7,11,15,2,19,6,72,26,3,10,1,34,4,17,8,111,114]),([w190,w0,w2,w4,w3,w1,w5,w6],[1,4,3,9,11,10,15,23,5,19,6,22,12,16,14,8,7,21,2,18,60,127]),([w66,w0,w2,w4,w3,w1,w5,w22],[11,12,3,15,18,8,10,9,1,5,31,21,2,115,4,17])]
noncomputable def stop_G7x9:=[([w10,w16,w0,w2,w3,w1,w5,w6],[16,12,14,13,7,5,1,3,9,10,11,6,19,23,8,2,48,15,22,110,109]),([w0,w2,w4,w356,w3,w1,w5,w6],[11,1,5,9,10,8,16,24,14,6,26,27,23,18,34,21,2,4,3,17,114,111]),([w0,w2,w4,w359,w3,w1,w5,w6],[11,1,5,7,9,10,8,4,6,12,13,3,39,2,20,14,17,109,108]),([w0,w2,w4,w167,w3,w1,w5,w6],[11,1,5,7,9,4,19,6,8,13,3,127,23,2,14,17,113,116]),([w0,w2,w37,w4,w3,w1,w74,w6],[11,1,3,5,8,7,19,83,14,18,6,29,117,2,4,9,36,15]),([w0,w2,w68,w4,w3,w1,w5,w91],[11,1,3,9,7,5,15,30,2,18,31,8,25,19,4,17]),([w0,w2,w59,w4,w3,w1,w87,w6],[12,38,13,10,8,25,3,15,29,18,5,1,9,2,24,4,17])]
noncomputable def stop_G7x10:=[([w17,w13,w0,w2,w4,w1,w5,w6],[3,1,15,16,19,8,7,5,4,33,10,13,23,9,49,11,2,6]),([w97,w11,w0,w2,w4,w1,w5,w6],[1,3,9,10,7,5,8,12,13,16,30,29,11,109,23,4,35,2,20,6,17,115]),([w179,w0,w2,w4,w3,w1,w5,w6],[12,3,13,11,16,10,8,5,7,1,9,14,23,4,30,29,35,2,20,6,17,109,0]),([w180,w0,w2,w4,w3,w1,w5,w6],[12,16,9,23,14,5,7,11,10,2,26,8,25,3,28,27,34,1,20,4,6,17,123,0]),([w12,w0,w2,w4,w85,w1,w5,w6],[12,9,27,7,10,4,14,2,8,3,6,13,120,26,57,20,17]),([w8,w151,w0,w2,w4,w1,w5,w6],[1,4,9,10,8,7,5,6,12,13,2,20,17,120,111]),([w8,w0,w2,w4,w1,w5,w6,w135],[1,4,9,10,8,6,24,13,15,11,21,18,3,14,2,17,5,108,111]),([w110,w8,w0,w2,w4,w1,w5,w6],[1,9,4,11,10,8,3,7,5,12,13,16,14,39,2,20,6,17,113,108,111]),([w97,w13,w0,w2,w4,w1,w5,w6],[3,1,15,16,19,8,7,5,4,33,10,13,23,9,49,11,2,6]),([w187,w0,w2,w4,w3,w1,w5,w6],[1,3,9,8,11,4,6,10,12,13,5,14,18,16,7,21,2,24,15,17,116,112,127]),([w188,w0,w2,w4,w3,w1,w5,w6],[1,4,9,8,11,3,15,5,12,10,16,13,18,14,7,21,2,24,6,17,116,113,127]),([w139,w0,w2,w4,w3,w1,w5,w6],[12,3,13,29,11,7,16,25,6,15,1,19,52,9,4,10,35,2,17,8,110,114]),([w140,w0,w2,w4,w3,w1,w5,w6],[12,16,9,27,23,7,14,11,15,2,19,6,72,26,3,10,1,34,4,17,8,111,114]),([w293,w0,w2,w4,w3,w1,w5,w6],[12,14,9,16,8,10,5,7,2,3,18,13,11,23,42,1,17,108,123]),([w292,w0,w2,w4,w3,w1,w5,w6],[12,16,13,14,8,10,5,7,1,4,9,11,25,39,2,20,6,17,108,109])]
noncomputable def stop_G7x11:=[([w7,w0,w2,w3,w1,w5,w30,w6],[1,3,9,5,7,12,13,41,4,14,16,6,11,25,35,20,97,61,98,8,109]),([w11,w0,w2,w84,w3,w1,w5,w6],[12,16,13,8,5,3,7,1,9,10,4,14,121,41,40,20,17]),([w11,w0,w2,w4,w104,w1,w5,w6],[12,13,8,5,3,7,10,1,9,16,30,29,11,23,4,109,35,2,20,6,17,112]),([w11,w0,w2,w4,w3,w1,w5,w22],[12,3,18,8,5,10,1,9,14,11,16,30,21,146,4,2,17,115,0]),([w0,w2,w344,w4,w3,w1,w5,w6],[11,1,3,9,10,8,5,7,15,2,18,31,12,13,4,17]),([w0,w2,w163,w4,w3,w1,w5,w6],[11,1,3,9,10,8,5,4,24,14,13,18,126,21,2,16,17,110,114]),([w48,w0,w2,w4,w3,w1,w5,w15],[12,16,14,13,46,1,4,9,3,10,108,8,2,20,6,22,7]),([w20,w0,w2,w4,w167,w3,w1,w6],[11,1,4,9,5,7,6,12,13,32,8,23,3,57,2,20,14,109]),([w0,w2,w336,w4,w3,w1,w5,w6],[11,1,3,9,5,7,15,30,2,31,8,13,19,25,4,36,16,17]),([w290,w0,w2,w4,w3,w1,w5,w6],[12,16,3,13,8,29,7,1,9,10,14,6,110,4,30,11,2,20,17,109,0]),([w0,w2,w4,w3,w1,w5,w411,w6],[12,11,3,5,9,6,23,7,19,16,15,22,14,2,1,112,110]),([w291,w0,w2,w4,w3,w1,w5,w6],[12,16,14,9,8,27,7,2,10,26,23,11,111,3,28,1,20,4,6,15,17,123,0]),([w0,w2,w4,w3,w1,w5,w410,w6],[12,11,4,9,5,14,25,7,19,6,13,16,8,113,2,1,17,108,111])]
noncomputable def stop_G7x12:=[([w17,w55,w0,w2,w4,w1,w5,w6],[1,8,5,7,11,3,15,89,2,25,16,29,13,23,4,9,35,20,10,6,261]),([w97,w55,w0,w2,w4,w1,w5,w6],[1,8,5,7,3,15,89,11,2,25,16,29,13,23,4,9,35,20,10,6,109]),([w0,w2,w4,w103,w1,w5,w6],[11,12,16,13,10,33,7,5,3,18,15,23,19,6,1,4,2,25,21,22,234]),([w16,w13,w0,w2,w3,w1,w5,w6],[16,2,14,8,7,5,19,4,3,33,10,13,11,6,23,9,49,1,15]),([w10,w29,w8,w0,w2,w4,w1,w6],[1,9,5,3,7,10,4,12,6,13,111,2,20]),([w95,w13,w0,w2,w3,w1,w5,w6],[4,2,6,14,19,8,7,5,3,33,10,13,23,9,49,11,1,15]),([w26,w0,w2,w4,w85,w1,w5,w6],[11,1,16,9,8,15,3,5,10,12,4,13,18,39,57,21,2,24,6,17,114,111])]
noncomputable def stop_G7x13:=[([w9,w0,w2,w4,w60,w3,w1,w5],[12,16,13,8,10,5,43,7,14,2,4,9,27,21,6,1,20,3,17,113,118]),([w17,w81,w0,w2,w4,w1,w5,w6],[15,1,3,11,16,8,7,5,25,6,33,2,13,35,9,73,10]),([w40,w0,w2,w68,w3,w1,w5,w6],[1,3,9,5,7,12,13,8,15,11,16,4,19,6,14,53,54,25,17,110]),([w9,w26,w8,w0,w2,w4,w1,w5],[1,13,8,3,7,10,4,12,6,9,113,2,20,17]),([w7,w66,w0,w2,w3,w1,w5,w6],[4,1,3,9,10,8,7,5,12,14,16,11,115,82,13,25,20,26,17,109]),([w23,w12,w0,w2,w4,w3,w1,w5],[5,12,16,9,8,7,10,2,26,4,11,1,126,3,13,20,6,17,108,111,0]),([w21,w13,w0,w2,w4,w3,w19,w6],[1,4,3,5,12,16,7,14,117,22,2,0]),([w0,w2,w4,w39,w3,w1,w75,w6],[11,1,5,4,8,7,12,88,16,9,117,27,2,20,6,3,26,70,15])]
noncomputable def stop_G7x14:=[([w17,w0,w2,w4,w1,w5,w6,w15],[14,1,9,10,16,8,3,12,13,5,4,18,15,106,21,11,2,24,6,17,7,152,0]),([w94,w55,w0,w2,w3,w1,w5,w6],[1,3,8,5,7,11,16,12,13,10,4,15,115,6,75,41,40,25,20,17,122]),([w8,w0,w2,w4,w1,w5,w6,w79],[1,4,9,10,8,6,24,14,15,11,21,18,34,2,17,5]),([w8,w0,w2,w4,w1,w5,w133,w6],[1,4,9,5,7,19,6,22,15,23,11,3,14,2,8,108,111]),([w23,w8,w0,w2,w4,w3,w1,w5],[7,5,12,16,9,10,8,1,4,13,32,14,11,3,69,2,20,6,17]),([w23,w10,w0,w2,w4,w3,w1,w18],[12,16,14,13,1,4,9,3,7,108,2,20,6,116]),([w0,w2,w4,w60,w3,w1,w87,w6],[12,16,23,13,10,8,43,27,18,5,2,6,1,4,26,24,3,17])]
noncomputable def stop_G7x15:=[([w7,w55,w0,w2,w3,w1,w5,w6],[1,3,8,5,7,12,13,10,14,4,35,16,6,42,9,41,40,11,25,20,96,17,255,109]),([w17,w0,w2,w4,w1,w5,w6,w425],[11,1,4,9,8,10,6,24,25,18,13,7,58,15,21,2,17,5,114]),([w17,w0,w2,w4,w1,w5,w6,w78],[11,3,1,9,10,8,15,16,21,6,12,18,13,24,35,2,17,5]),([w94,w11,w0,w2,w3,w1,w5,w6],[16,1,3,8,5,13,7,12,4,10,15,25,122,9,75,41,40,11,20,17]),([w42,w66,w0,w2,w3,w1,w5,w6],[1,3,8,5,7,12,9,10,14,4,6,16,82,53,54,11,25,20,26,17,115]),([w7,w0,w2,w68,w3,w1,w5,w6],[1,4,3,9,8,7,5,19,15,13,16,25,110,12,53,11,41,17]),([w7,w152,w0,w2,w3,w1,w5,w6],[1,3,9,5,7,8,10,14,12,13,4,2,36,20,17,120,110]),([w41,w0,w2,w4,w70,w1,w5,w6],[1,4,9,5,7,11,3,23,15,14,19,6,12,16,13,79,52,2,17,8,111])]
noncomputable def stop_G7x16:=[([w51,w0,w2,w4,w103,w1,w5,w6],[12,13,5,7,11,16,3,10,1,9,8,29,23,4,30,35,2,20,6,17,110,109]),([w9,w0,w2,w4,w3,w1,w5,w78],[12,16,3,13,8,10,7,15,1,9,29,38,6,11,40,21,2,20,17,114]),([w42,w0,w2,w4,w3,w1,w74,w6],[1,3,5,7,14,9,12,4,6,11,10,83,53,22,142,2,20,26,116,115,0]),([w40,w0,w2,w4,w3,w1,w105,w6],[1,3,9,5,7,14,12,13,4,6,11,110,53,10,8,2,20,142]),([w16,w21,w0,w2,w3,w1,w5,w6],[4,2,3,8,5,7,6,12,14,9,10,16,23,13,11,51,1,20,26,17,157,156,0]),([w16,w0,w2,w3,w1,w5,w18,w6],[16,2,3,9,5,7,19,4,13,14,8,12,6,11,56,23,1,61,17,10,156,0]),([w126,w16,w12,w0,w2,w1,w5,w6],[1,9,10,7,5,8,12,13,2,26,109,3,61,62,20,17]),([w52,w0,w2,w4,w85,w1,w5,w6],[12,9,27,7,4,2,10,8,6,13,3,11,120,26,57,20,17,111]),([w9,w0,w2,w4,w3,w1,w5,w79],[12,16,14,13,8,10,7,2,4,9,27,43,6,11,1,58,21,20,3,17,118]),([w12,w0,w2,w101,w3,w1,w5,w6],[12,9,8,5,4,7,10,2,26,28,14,11,27,23,25,109,3,34,1,20]),([w12,w0,w2,w4,w86,w1,w5,w6],[12,9,28,10,5,4,14,2,7,3,6,13,121,26,58,20]),([w12,w0,w2,w4,w3,w1,w5,w22],[12,16,9,8,5,10,2,4,146,28,11,21,1,3,20,6,13,118,119,0]),([w41,w0,w2,w4,w3,w1,w62,w6],[1,4,9,5,7,12,16,13,11,3,15,23,79,10,2,20,6,111,143]),([w42,w0,w2,w4,w3,w1,w19,w6],[1,3,5,7,14,9,12,4,6,11,10,83,16,22,51,2,20,26,115,110,154,0]),([w67,w0,w2,w4,w3,w1,w5,w22],[11,12,16,9,8,10,5,7,32,26,2,6,4,1,19,3,21,17]),([w9,w0,w2,w4,w104,w1,w5,w6],[12,16,3,13,10,8,15,18,1,4,7,9,11,5,21,47,2,24,6,17]),([w9,w0,w2,w101,w3,w1,w5,w6],[12,4,14,13,10,8,6,18,1,3,7,9,11,5,21,47,2,24,15,17]),([w288,w0,w2,w4,w3,w1,w5,w6],[12,16,3,13,30,5,10,7,1,9,14,6,112,4,29,25,2,20,22,109,0]),([w289,w0,w2,w4,w3,w1,w5,w6],[12,16,14,9,28,5,10,7,2,26,23,4,113,3,27,13,1,20,6,15,123,0])]
noncomputable def stop_G7x17:=[([w194,w17,w0,w2,w4,w1,w5,w6],[25,1,4,9,5,11,7,6,2,13,8,16,27,19,10,15,71,17,116]),([w0,w2,w4,w3,w1,w5,w6,w92],[11,1,4,6,3,9,10,8,24,15,21,18,2,17,5]),([w43,w0,w98,w2,w4,w3,w5,w6],[1,4,5,8,7,12,16,10,9,11,13,3,15,119,78,22,44,17,2]),([w8,w0,w98,w2,w4,w39,w5,w6],[1,4,3,8,5,7,22,12,16,10,9,119,11,17,2,27]),([w0,w2,w4,w3,w1,w5,w6,w93],[11,1,3,15,9,10,8,6,24,4,21,18,2,17,5]),([w20,w0,w2,w4,w3,w1,w18,w6],[12,16,14,13,5,7,1,4,9,3,108,2,20,6,81]),([w0,w2,w4,w3,w1,w5,w6,w429],[11,1,3,9,10,8,6,15,21,16,12,13,7,29,31,2,20,17,5]),([w0,w2,w4,w3,w1,w5,w6,w431],[11,1,9,10,8,4,6,24,14,21,15,18,32,2,17,5]),([w20,w0,w2,w4,w3,w1,w6,w108],[12,16,14,13,10,5,7,1,4,9,3,108,2,20,6,81]),([w10,w0,w155,w2,w4,w3,w1,w6],[12,6,4,14,13,5,7,1,9,3,19,15,125,10,2,110]),([w10,w0,w156,w2,w4,w3,w1,w6],[12,16,9,5,7,15,3,1,4,13,19,6,128,10,2,111]),([w20,w0,w2,w4,w60,w3,w1,w6],[11,12,16,8,9,10,5,14,2,6,13,27,4,26,18,1,32,34,21,24,3,108])]
noncomputable def stop_G7x18:=[([w126,w17,w11,w0,w2,w1,w5,w6],[1,9,10,7,5,12,13,8,109,4,61,62,20,17]),([w11,w0,w2,w4,w103,w1,w5,w6],[12,13,8,5,3,7,10,1,9,16,30,29,11,23,4,109,35,2,20,6,17,110]),([w7,w0,w82,w2,w37,w3,w5,w6],[1,19,4,3,8,5,7,13,14,10,11,33,115,41,40,123]),([w7,w0,w2,w4,w3,w1,w5,w92],[1,3,9,8,10,7,5,14,12,13,4,31,6,11,42,2,20,36,17]),([w0,w2,w4,w70,w3,w1,w5,w91],[11,1,7,5,9,16,19,28,8,32,6,26,23,4,2,3]),([w10,w0,w2,w4,w103,w1,w5,w6],[12,16,3,13,7,5,15,1,4,9,10,19,6,23,8,11,48,2,22]),([w0,w2,w4,w3,w1,w88,w6,w15],[12,6,14,13,18,10,1,4,3,5,21,53,108,55,11,2,24,15,7,112]),([w0,w2,w4,w3,w1,w89,w6,w15],[12,16,3,13,18,10,1,4,15,5,21,50,108,55,11,2,24,6,7,113])]
noncomputable def stop_G7x19:=[([w49,w0,w2,w4,w3,w1,w5,w78],[12,3,13,30,11,16,1,9,8,10,5,7,14,55,40,99,29,35,2,20,6,17,149]),([w49,w0,w2,w84,w3,w1,w5,w6],[12,13,8,3,11,10,1,9,5,7,14,4,121,41,40,20,17,112]),([w0,w2,w4,w104,w1,w5,w6],[11,12,16,13,10,33,7,5,3,18,15,23,19,6,1,4,2,25,21,22,239]),([w49,w0,w2,w4,w104,w1,w5,w6],[12,13,8,11,16,3,10,5,7,1,9,30,23,4,29,35,2,20,6,17,112,109]),([w42,w0,w82,w2,w4,w3,w5,w6],[1,3,5,10,7,14,12,4,6,8,9,13,115,82,22,44,11,17,2]),([w0,w2,w4,w3,w1,w5,w76],[140,6,31,19,15,5,1,3,44,10,4,8,25,9,21,2,242,114,17,109]),([w31,w0,w2,w4,w3,w1,w5,w106],[1,3,9,8,14,10,12,13,4,6,11,21,54,7,2,20,17,112,140]),([w31,w0,w2,w59,w3,w1,w5,w6],[1,3,9,8,11,4,10,12,13,5,14,6,18,16,53,54,21,24,15,17,112]),([w16,w0,w2,w3,w1,w5,w90,w6],[11,2,4,6,14,5,7,23,9,15,1,22,19,34,8]),([w50,w0,w2,w4,w3,w1,w5,w79],[12,16,9,28,23,8,2,26,14,6,11,5,7,85,99,27,58,34,1,20,10,4,149]),([w0,w2,w101,w3,w1,w5,w6],[11,12,14,13,10,33,7,5,4,18,6,25,19,15,1,3,2,23,21,22,307]),([w50,w0,w2,w101,w3,w1,w5,w6],[12,9,8,23,14,5,7,2,26,10,28,11,25,3,27,34,1,20,4,123,113]),([w50,w0,w2,w4,w86,w1,w5,w6],[12,9,28,10,4,2,5,7,6,13,3,11,121,26,58,20,113]),([w0,w2,w4,w3,w1,w5,w77],[141,15,32,19,6,5,1,4,44,10,3,8,23,9,21,2,274,114,18,17,123]),([w32,w0,w2,w4,w3,w1,w5,w107],[1,4,9,8,12,16,13,10,11,3,15,21,80,7,2,20,6,17,113,141]),([w32,w0,w2,w4,w60,w1,w5,w6],[1,4,9,10,11,3,5,8,14,6,24,15,13,18,12,16,50,80,21,2,17,113]),([w67,w13,w0,w2,w4,w3,w5,w6],[12,16,10,7,5,8,9,11,2,4,26,32,6,1,3,17,119]),([w183,w0,w2,w4,w3,w1,w5,w22],[11,12,3,18,8,9,10,1,14,31,21,30,2,146,4,5,17,0]),([w184,w0,w2,w4,w3,w1,w5,w22],[11,12,16,9,8,10,2,4,32,26,18,28,21,1,146,3,5,0]),([w25,w23,w0,w2,w4,w3,w1,w5],[5,11,24,3,18,30,13,14,10,1,31,8,2,123,9,17,108]),([w26,w23,w0,w2,w4,w3,w1,w5],[5,11,1,4,9,28,10,12,16,13,32,8,109,2,20,6,108]),([w25,w0,w2,w4,w104,w1,w5,w6],[11,24,3,18,8,13,10,1,15,23,30,5,2,16,7,21,6,66,17,109]),([w26,w0,w2,w101,w3,w1,w5,w6],[11,1,4,9,8,25,6,28,5,2,13,10,18,3,7,21,24,15,67,109])]
noncomputable def stop_G7x20:=[([w10,w0,w2,w4,w3,w1,w30,w6],[12,16,3,9,5,7,10,15,1,13,30,11,6,25,41,35,2,20,116]),([w7,w0,w2,w4,w3,w1,w74,w6],[1,3,9,10,5,7,8,14,22,12,4,31,6,11,42,2,20,36]),([w40,w0,w2,w4,w3,w1,w5,w92],[1,3,9,11,4,6,19,13,14,8,12,7,38,54,10,25,2,15,17,110,114]),([w7,w0,w2,w4,w3,w1,w88,w6],[1,3,9,10,5,7,8,14,13,12,4,31,6,11,42,2,20,36]),([w7,w0,w2,w4,w3,w1,w19,w6],[1,3,9,5,7,8,14,12,22,4,11,31,16,64,2,20,36,110,117,115]),([w10,w0,w2,w4,w3,w1,w90,w6],[12,16,14,13,5,7,10,2,4,9,28,11,6,23,1,57,34,20,3,117]),([w41,w0,w2,w4,w3,w1,w5,w93],[1,4,9,11,3,15,19,6,13,8,12,16,7,43,52,10,23,2,17,111,114]),([w13,w0,w2,w4,w3,w169,w5,w6],[12,16,8,5,7,15,3,10,1,4,19,6,9,17,2,128,119]),([w21,w0,w2,w4,w3,w1,w74,w6],[1,4,3,5,8,7,12,53,14,9,11,117,25,22,2,20,6,26,142,0]),([w21,w0,w2,w4,w3,w1,w75,w6],[1,4,3,5,8,7,12,16,50,9,11,117,23,22,2,20,6,26,143,0]),([w0,w2,w337,w4,w3,w1,w19,w6],[11,1,3,9,5,7,14,12,22,31,4,8,25,2,20,16,36,41,123]),([w21,w0,w2,w4,w3,w1,w19,w22],[1,4,3,12,16,14,9,11,7,8,103,150,51,2,20,6,26,117,154,118,0]),([w10,w0,w2,w4,w3,w1,w91,w18],[12,16,14,13,7,5,1,4,9,3,108,2,20,6,10]),([w23,w0,w2,w4,w70,w3,w1,w5],[7,5,12,16,11,9,28,8,32,2,6,26,4,1,21,19,3]),([w23,w0,w2,w4,w168,w3,w1,w5],[21,12,16,13,8,10,1,4,9,43,11,5,3,58,2,20,6,14,17,109]),([w10,w0,w2,w4,w3,w1,w71,w6],[12,16,14,13,7,10,18,1,4,3,108,9,60,37,2,24,6,15]),([w0,w2,w4,w3,w1,w5,w71,w15],[12,16,14,13,8,1,4,9,3,108,19,6,37,2,15,17,10,7]),([w9,w20,w0,w2,w4,w3,w1,w15],[12,16,14,13,1,4,9,3,10,108,2,20,6,114]),([w31,w20,w0,w2,w4,w3,w1,w6],[1,3,9,11,10,6,4,12,13,5,14,21,18,31,16,7,2,24,15,110,112]),([w32,w20,w0,w2,w4,w3,w1,w6],[1,4,9,11,8,10,13,5,12,16,18,3,15,32,14,7,21,2,24,6,111])]
noncomputable def stop_G7x21:=[([w21,w17,w0,w2,w4,w1,w5,w6],[3,1,4,8,5,7,15,12,6,9,10,14,16,23,13,11,51,2,20,17,152,159,0]),([w20,w7,w0,w2,w4,w3,w1,w6],[12,8,3,9,10,7,5,14,13,2,4,11,1,31,16,64,20,36]),([w109,w7,w0,w2,w3,w1,w5,w6],[24,36,3,13,1,10,8,14,5,7,4,16,11,42,17,112,108,110]),([w181,w16,w0,w2,w3,w1,w5,w6],[23,24,3,26,8,11,5,14,9,10,1,30,2,18,7,6,66,21,62,17,114]),([w50,w16,w0,w2,w3,w1,w5,w6],[12,9,8,11,4,6,14,5,7,2,28,26,23,25,3,27,34,1,20,10,112]),([w95,w0,w2,w3,w1,w5,w6],[11,2,4,3,18,22,8,5,7,10,6,19,15,23,1,25,21,33,298]),([w65,w56,w0,w2,w4,w3,w5,w6],[12,6,8,5,7,11,9,14,2,10,26,4,13,17,77,74,28,27,34,1,119])]
noncomputable def stop_G7x22:=[([w0,w2,w4,w3,w1,w5,w6,w434],[11,1,16,3,9,15,6,25,7,29,2,13,10,35,20,30,22,8,5]),([w0,w2,w4,w3,w1,w5,w390,w6],[11,1,16,3,9,5,7,25,15,6,2,19,13,22,35,8]),([w0,w2,w4,w3,w1,w5,w6,w435],[11,1,14,9,4,19,6,15,23,22,21,10,18,28,34,2,8,5]),([w0,w2,w4,w3,w1,w5,w391,w6],[11,1,14,5,7,23,9,4,19,6,15,22,34,2,8]),([w23,w0,w2,w4,w3,w1,w5,w108],[12,16,14,13,8,1,4,9,10,3,108,2,20,6,17,81]),([w0,w2,w4,w3,w1,w5,w418,w6],[11,1,16,3,9,5,7,25,15,6,2,13,10,35,20,30,22,8]),([w0,w2,w4,w3,w1,w5,w421,w6],[11,1,14,5,7,23,9,4,19,6,15,22,34,2,8])]
noncomputable def stop_G7x23:=[([w51,w0,w2,w4,w3,w1,w30,w6],[12,3,9,29,11,16,1,13,7,10,8,14,6,56,41,100,30,35,2,20,149]),([w21,w0,w82,w2,w4,w3,w5,w6],[9,1,4,3,5,10,7,12,14,8,13,6,115,82,22,44,11,17,2]),([w9,w16,w0,w2,w3,w1,w5,w6],[16,12,14,13,10,8,18,1,3,4,7,9,11,5,2,6,21,47,24,15,17]),([w52,w0,w2,w4,w3,w1,w90,w6],[12,16,27,9,23,14,2,7,10,8,100,28,11,86,57,5,34,1,20,4,6,13,17,149]),([w43,w0,w2,w4,w3,w1,w5,w77],[1,4,8,11,3,15,12,9,16,10,7,43,52,44,141,2,20,6,17,114,119,0]),([w43,w13,w0,w2,w4,w3,w5,w6],[1,4,5,8,7,12,16,10,3,15,22,119,14,44,9,17,2,117]),([w8,w0,w2,w4,w3,w1,w5,w77],[1,4,9,8,10,7,5,6,12,44,32,15,11,3,39,2,20,17]),([w8,w0,w2,w4,w60,w1,w5,w6],[1,4,3,9,10,8,5,6,24,13,14,11,18,113,80,21,2,26,27,17]),([w8,w13,w0,w2,w4,w39,w5,w6],[1,4,3,10,7,27,22,12,16,8,119,9,17,2]),([w8,w0,w2,w4,w3,w1,w5,w22],[1,4,9,8,10,7,5,6,12,44,32,14,11,3,69,2,20,17]),([w96,w13,w0,w2,w4,w39,w5,w6],[1,4,3,10,7,27,22,12,16,8,11,119,9,17,2,139]),([w43,w0,w2,w4,w3,w1,w5,w22],[1,4,8,11,3,15,12,9,16,10,21,43,14,44,2,20,6,17,7,150,113,119,0]),([w0,w2,w4,w361,w3,w1,w5,w6],[11,1,5,7,9,10,8,16,2,32,26,23,6,4,20,3,17]),([w0,w2,w4,w168,w3,w1,w5,w6],[11,1,5,9,10,8,4,6,24,13,3,18,126,21,2,14,17,111,114]),([w10,w29,w0,w2,w4,w85,w1,w6],[3,1,10,4,9,5,7,12,6,13,11,111,2,20,116]),([w48,w0,w2,w4,w3,w1,w71,w6],[12,16,14,13,21,7,1,4,9,3,18,108,60,2,24,6,15,10]),([w20,w0,w2,w162,w4,w3,w1,w6],[11,1,3,9,5,7,14,12,13,4,31,8,25,41,2,20,16,36,123]),([w0,w2,w4,w353,w3,w1,w5,w6],[11,1,5,7,9,16,19,28,8,32,6,26,23,4,2,3]),([w258,w0,w2,w4,w3,w1,w5,w6],[1,4,3,9,8,7,5,6,19,15,13,25,48,2,17,112,116,127]),([w29,w0,w2,w100,w3,w1,w5,w6],[11,1,4,9,5,25,7,6,2,13,19,27,8,3,10,15,71,17,109]),([w259,w0,w2,w4,w3,w1,w5,w6],[1,4,3,9,8,7,5,19,6,13,23,113,14,48,2,17,116,127])]
noncomputable def stop_G7x24:=[([w8,w0,w2,w4,w70,w1,w5,w6],[1,4,3,9,8,7,5,19,6,13,14,23,28,111,79,11,2,26]),([w136,w23,w0,w2,w4,w3,w1,w5],[11,12,3,13,30,10,1,9,16,50,31,5,6,4,21,66,14,2,20,17,123]),([w137,w23,w0,w2,w4,w3,w1,w5],[11,12,16,9,28,10,2,14,68,13,32,26,21,4,3,8,67,5,1,20,6,109]),([w95,w0,w2,w39,w3,w1,w5,w6],[2,4,11,5,10,25,7,6,1,28,9,8,27,20,3,13,70,15,119]),([w263,w17,w0,w2,w4,w1,w5,w6],[25,1,4,8,5,11,7,28,6,2,16,27,9,3,13,70,15,20,10]),([w17,w0,w2,w4,w1,w5,w30,w6],[11,3,1,9,15,16,5,7,25,6,2,19,13,22,35,8]),([w51,w0,w2,w83,w3,w1,w5,w6],[12,13,5,3,7,1,9,10,8,14,4,11,120,41,40,20,17,110]),([w7,w13,w0,w2,w37,w3,w5,w6],[1,19,4,3,8,7,5,14,13,10,33,115,41,40]),([w52,w0,w2,w100,w3,w1,w5,w6],[12,9,5,7,23,14,11,26,10,2,8,27,25,3,28,34,1,20,4,17,123,111])]
noncomputable def stop_G7x25:=[([w7,w17,w11,w0,w2,w1,w5,w6],[1,9,10,7,5,12,13,8,109,4,61,62,20,17]),([w42,w13,w0,w2,w4,w3,w5,w6],[1,3,5,8,7,14,12,6,4,10,22,115,16,44,9,17,2,117]),([w40,w10,w0,w2,w4,w3,w1,w6],[1,3,9,5,7,14,12,13,6,4,110,16,10,2,20,108]),([w16,w0,w302,w2,w3,w1,w5,w6],[11,2,3,8,5,7,25,6,9,1,14,10,33,23,75,26,73,13,139]),([w8,w0,w2,w4,w1,w5,w90,w6],[1,4,9,5,7,19,6,22,14,15,23,11,34,2,8]),([w41,w10,w0,w2,w4,w3,w1,w6],[1,4,9,5,7,12,16,13,3,15,111,14,10,2,20,6,108]),([w94,w13,w0,w2,w37,w3,w5,w6],[1,19,4,3,8,7,5,14,13,10,11,33,115,6,41,40]),([w0,w294,w2,w4,w3,w1,w5,w6],[12,6,4,3,13,8,10,5,7,15,1,22,9,24,11,2,20]),([w0,w295,w2,w4,w3,w1,w5,w6],[12,16,15,3,13,10,8,7,5,1,6,22,4,9,24,11,2,20])]
noncomputable def stop_G7x26:=[([w51,w7,w0,w2,w3,w1,w5,w6],[12,13,5,3,7,1,9,10,8,14,4,42,41,40,35,20,17,256,109]),([w17,w0,w2,w4,w1,w5,w18,w6],[3,1,9,4,5,7,15,19,6,13,14,12,16,8,11,107,23,2,17,10,159,0]),([w11,w0,w2,w83,w3,w1,w5,w6],[12,16,13,5,10,3,7,1,9,8,4,14,120,41,40,20,17]),([w144,w7,w0,w2,w3,w1,w5,w6],[2,8,5,7,3,13,36,10,12,14,1,122,115]),([w23,w40,w0,w2,w4,w3,w1,w5],[12,14,9,7,6,4,1,13,8,3,21,11,19,38,16,10,2,15,17,112,110]),([w23,w41,w0,w2,w4,w3,w1,w5],[12,16,9,7,5,11,3,15,19,6,13,1,21,4,43,14,10,2,17,8,113]),([w10,w0,w2,w100,w3,w1,w5,w6],[12,4,14,13,7,5,6,1,9,3,10,19,23,8,11,48,2,15,22])]
noncomputable def stop_G7x27:=[([w182,w17,w0,w2,w4,w1,w5,w6],[25,1,4,9,8,11,6,28,5,2,13,16,10,18,7,15,67,21,24,114]),([w49,w17,w0,w2,w4,w1,w5,w6],[12,13,8,11,3,10,7,5,1,9,16,30,14,23,4,29,35,2,20,6,17,263]),([w97,w0,w2,w4,w1,w5,w6],[11,1,4,3,9,8,5,7,15,19,6,10,25,22,18,2,23,21,33,266]),([w23,w7,w0,w2,w4,w3,w1,w5],[7,5,12,3,9,10,8,14,2,13,4,1,31,16,11,64,20,36,17]),([w8,w153,w0,w2,w4,w1,w5,w6],[1,4,9,10,8,7,5,6,12,13,2,20,17,121,113]),([w48,w0,w2,w4,w3,w1,w5,w123],[12,16,14,13,11,10,1,4,9,3,108,19,6,60,2,15,22,7]),([w81,w55,w0,w2,w4,w3,w5,w6],[1,15,8,5,7,11,2,3,13,10,26,6,115,12,16,17,75,9,105,29,35]),([w143,w8,w0,w2,w4,w1,w5,w6],[1,4,8,5,7,9,10,6,12,13,2,20,122,119]),([w21,w13,w0,w2,w4,w3,w5,w22],[1,4,3,8,12,16,14,10,118,44,17,9,2,0]),([w0,w2,w4,w357,w3,w1,w5,w22],[11,1,4,9,10,8,6,12,43,44,2,20,14,58,5,3,17,109]),([w0,w2,w4,w39,w3,w1,w5,w77],[11,1,10,4,5,43,6,12,28,7,9,8,16,2,20,3,26,70,15,118])]
noncomputable def stop_G7x28:=[([w9,w17,w0,w2,w4,w1,w5,w6],[3,12,16,13,10,8,15,18,1,4,7,9,11,5,21,47,2,24,6,17]),([w16,w8,w12,w0,w2,w1,w5,w6],[2,9,10,7,5,12,8,6,13,3,109,26,61,62,20,17])]
noncomputable def stop_G7x29:=[([w81,w13,w0,w2,w4,w3,w5,w6],[13,1,16,15,3,33,10,5,7,12,9,11,4,115,75,35,2]),([w16,w56,w0,w2,w3,w1,w5,w6],[2,8,5,7,11,4,6,28,1,23,14,27,9,25,3,26,34,20,10,13,115]),([w8,w56,w0,w2,w4,w1,w5,w6],[1,4,10,28,7,27,9,6,12,13,2,34,39,3,26,20,139,109]),([w50,w8,w0,w2,w4,w1,w5,w6],[12,9,28,10,4,2,7,5,6,13,3,39,26,27,34,20,114,109]),([w95,w56,w0,w2,w3,w1,w5,w6],[2,8,5,7,23,4,6,28,1,11,14,27,9,25,3,77,34,20,10,13,123]),([w96,w56,w0,w2,w4,w1,w5,w6],[1,4,10,28,7,27,11,14,9,2,6,12,13,119,3,74,20,122]),([w95,w12,w0,w2,w3,w1,w5,w6],[2,4,9,8,5,7,6,12,28,77,11,27,14,23,25,3,34,1,20,10,109]),([w96,w12,w0,w2,w4,w1,w5,w6],[14,1,4,9,10,28,7,27,3,6,12,13,2,122,74,20]),([w43,w67,w0,w2,w4,w1,w5,w6],[1,4,10,7,5,11,3,19,6,14,9,8,119,12,16,78,50,52,26,23,2,17]),([w8,w67,w0,w2,w4,w1,w5,w6],[3,1,4,9,10,8,7,5,19,6,14,11,119,78,26,23,2,17]),([w26,w8,w0,w2,w4,w1,w5,w107],[3,1,7,4,9,8,10,12,6,13,21,113,2,20,17,109])]
noncomputable def stop_G7x30:=[([w10,w28,w7,w0,w2,w3,w1,w6],[1,19,9,5,4,10,7,13,3,14,110]),([w193,w16,w0,w2,w3,w1,w5,w6],[23,19,3,26,5,11,7,1,14,9,8,29,2,10,6,65,61,17,116]),([w43,w0,w2,w4,w3,w1,w75,w6],[1,4,5,7,12,16,9,11,3,15,23,88,50,22,2,20,6,8,143,116,0]),([w8,w0,w2,w4,w3,w1,w75,w6],[1,4,9,10,5,7,6,12,22,8,32,15,11,3,39,2,20]),([w8,w0,w2,w4,w3,w1,w89,w6],[1,4,9,10,5,7,6,12,13,8,32,15,11,3,39,2,20]),([w8,w0,w2,w4,w3,w1,w19,w6],[1,4,9,5,7,6,12,22,8,11,3,32,14,69,2,20,111,117,119]),([w43,w0,w2,w4,w3,w1,w19,w6],[1,4,5,7,12,16,9,11,3,15,8,88,14,22,51,23,2,20,6,111,154,119,0]),([w10,w28,w0,w2,w83,w3,w1,w6],[4,1,19,10,3,9,5,7,13,14,11,110,116]),([w28,w0,w2,w4,w103,w1,w5,w6],[11,19,3,22,5,23,7,1,15,9,6,29,16,10,2,18,8,65,109])]
noncomputable def stop_G7x31:=[([w191,w0,w2,w4,w3,w1,w5,w6],[25,12,16,3,13,30,10,18,11,5,1,50,22,6,4,7,35,21,2,24,15,116]),([w206,w0,w2,w4,w3,w1,w5,w6],[1,4,3,9,11,7,6,21,19,15,18,12,14,8,16,10,5,2,17,60,126]),([w192,w0,w2,w4,w3,w1,w5,w6],[23,12,16,14,9,28,10,11,5,2,26,18,68,15,3,7,34,21,1,24,4,6,116]),([w207,w0,w2,w4,w3,w1,w5,w6],[1,4,3,9,11,7,15,21,19,6,18,12,16,8,14,10,5,2,17,60,126]),([w40,w0,w2,w4,w3,w1,w5,w91],[1,3,9,11,4,6,19,15,7,5,13,12,14,25,23,16,2,17,8,142,126]),([w41,w0,w2,w4,w3,w1,w5,w91],[1,4,9,11,3,15,19,6,7,5,13,12,16,23,25,14,2,17,8,143,126])]
noncomputable def stop_G7x32:=[([w7,w0,w2,w4,w3,w1,w5,w76],[1,3,9,8,10,7,5,14,12,44,4,31,6,11,42,2,20,36,17]),([w7,w0,w2,w59,w3,w1,w5,w6],[1,4,3,9,10,8,5,15,12,13,16,11,18,112,54,21,24,40,17]),([w7,w0,w2,w4,w3,w1,w5,w22],[1,3,9,8,10,7,5,14,12,44,4,31,16,11,64,2,20,36,17]),([w20,w12,w0,w2,w4,w3,w1,w6],[8,1,16,9,5,7,10,2,13,4,11,26,127,12,3,20,6,108,113,0]),([w21,w0,w2,w4,w3,w1,w5,w76],[1,4,3,8,7,6,12,14,9,10,54,11,140,44,2,20,26,17,118,115,0]),([w21,w0,w2,w4,w3,w1,w5,w77],[1,4,3,8,7,6,12,52,9,10,16,11,141,44,2,20,26,17,118,119,0]),([w10,w0,w2,w4,w70,w3,w1,w6],[12,16,5,7,9,8,11,28,2,4,32,13,6,1,20,3,10,111,117]),([w0,w2,w339,w4,w3,w1,w5,w6],[11,1,3,9,10,8,5,15,18,2,29,21,24,35,16,4,17,114,110]),([w0,w2,w342,w4,w3,w1,w5,w6],[11,1,3,9,10,8,5,7,14,12,13,4,18,42,2,16,17,123,108]),([w10,w0,w2,w4,w3,w1,w132,w6],[12,6,14,13,18,5,7,3,2,10,11,1,41,8,35,48,108,112,127]),([w10,w0,w2,w4,w3,w1,w133,w6],[12,16,15,13,5,7,10,1,4,9,11,57,8,34,48,2,20,6,108,113,127]),([w9,w0,w2,w4,w3,w1,w87,w15],[12,16,14,13,10,1,4,9,8,3,108,2,20,6,7,118]),([w0,w2,w59,w4,w3,w1,w5,w24],[11,1,3,9,15,16,19,7,22,25,10,2,46,29,5,35,4,18,114,112]),([w0,w2,w162,w4,w3,w1,w5,w6],[11,1,3,9,5,7,8,19,4,14,13,127,25,2,16,36,17,112,116]),([w260,w0,w2,w4,w3,w1,w5,w6],[1,4,3,9,10,8,5,6,24,15,13,18,11,47,2,17,110,114,126]),([w261,w0,w2,w4,w3,w1,w5,w6],[1,4,3,9,10,8,5,6,24,13,11,18,111,14,47,2,17,114,126])]
noncomputable def stop_G7x33:=[([w28,w7,w0,w2,w3,w1,w105,w6],[4,19,1,10,3,9,5,7,13,14,11,110,123]),([w0,w2,w4,w3,w1,w5,w92],[11,12,6,14,13,10,33,5,7,4,25,18,1,3,19,15,22,2,31,21,246]),([w0,w2,w4,w3,w1,w5,w106,w15],[12,6,14,13,10,5,1,4,9,3,8,7,114,2,20,54,17,112,140]),([w0,w2,w4,w3,w1,w5,w93],[11,12,16,15,13,10,33,5,7,3,23,18,1,4,19,6,22,2,32,21,278]),([w0,w2,w4,w3,w1,w5,w107,w15],[12,16,3,13,8,5,1,4,9,10,15,7,21,113,2,20,6,80,17,141]),([w23,w0,w2,w4,w3,w1,w5,w15],[12,16,14,13,8,1,4,9,10,3,108,2,20,6,17,81]),([w31,w0,w2,w4,w3,w1,w87,w6],[1,3,9,6,4,10,25,5,12,13,8,14,18,23,16,21,2,24,15,17,127,140]),([w32,w0,w2,w4,w3,w1,w87,w6],[1,4,9,23,3,15,5,10,12,8,16,13,18,25,14,21,2,24,6,17,127,141]),([w25,w0,w2,w4,w3,w1,w5,w71],[11,24,3,9,7,6,5,8,14,18,1,31,13,108,2,19,15,17,10,110]),([w26,w0,w2,w4,w3,w1,w5,w71],[11,1,4,9,7,15,5,8,12,16,13,32,19,6,108,2,17,10,111])]
noncomputable def stop_G7x34:=[([w42,w0,w2,w4,w3,w1,w5,w76],[1,3,8,11,4,6,12,9,14,10,7,38,54,44,140,2,20,26,17,114,115,0]),([w177,w0,w2,w4,w3,w1,w5,w6],[1,3,9,11,4,6,10,8,12,13,5,7,14,23,16,2,20,17,127,126]),([w40,w0,w2,w4,w3,w1,w5,w413],[1,3,9,11,4,6,19,15,7,5,13,12,14,25,23,16,2,17,8,142,126]),([w12,w0,w2,w4,w3,w1,w19,w6],[12,16,9,8,5,7,2,22,4,148,27,11,1,3,20,6,117,119,111,0]),([w178,w0,w2,w4,w3,w1,w5,w6],[1,4,9,11,3,15,5,7,23,12,10,16,13,8,25,14,2,20,6,17,127,126]),([w41,w0,w2,w4,w3,w1,w5,w412],[1,4,9,11,3,15,19,6,7,5,13,12,16,23,25,14,2,17,8,143,126]),([w20,w8,w0,w2,w4,w3,w1,w6],[12,16,8,9,10,7,5,13,1,4,11,32,14,3,69,2,20,6]),([w42,w0,w2,w4,w3,w1,w5,w22],[1,3,8,11,4,6,12,9,14,10,21,38,16,44,2,20,26,17,7,150,112,115,0]),([w67,w0,w2,w4,w3,w1,w19,w6],[11,12,16,9,8,5,7,2,32,26,4,6,1,119,19,3,51,23]),([w136,w0,w2,w4,w3,w1,w5,w6],[12,3,13,30,11,10,6,18,1,50,5,31,9,16,4,7,21,2,24,15,17]),([w0,w2,w4,w3,w1,w5,w18,w92],[1,4,3,9,7,6,19,13,14,8,11,12,54,56,25,108,2,15,17,10,110]),([w137,w0,w2,w4,w3,w1,w5,w6],[12,16,9,28,23,32,5,10,15,2,26,18,68,14,3,7,21,1,24,4,6]),([w0,w2,w4,w3,w1,w5,w18,w93],[1,4,3,9,7,15,19,6,13,8,11,12,16,52,56,23,108,2,17,10,111]),([w201,w0,w2,w4,w3,w1,w5,w6],[1,3,9,5,11,7,4,6,25,19,13,12,14,15,16,10,2,17,8,114,110,126]),([w203,w0,w2,w4,w3,w1,w5,w6],[1,4,9,5,11,7,3,15,23,19,6,12,16,13,14,10,2,17,8,114,111,126])]
noncomputable def stop_G7x35:=[([w16,w0,w2,w3,w1,w5,w6,w15],[16,2,14,13,10,18,8,4,12,3,5,6,55,21,11,1,24,62,17,7,157,0]),([w13,w0,w2,w4,w165,w3,w5,w6],[12,6,4,14,8,5,7,10,1,3,19,15,9,17,2,125,115])]
noncomputable def stop_G7x36:=[([w7,w0,w2,w3,w1,w5,w6,w134],[1,3,9,10,8,22,40,14,24,4,6,11,21,36,16,2,62,5,110,108]),([w25,w7,w0,w2,w3,w1,w5,w24],[4,24,7,3,9,15,1,22,10,11,6,25,19,108,112]),([w9,w25,w0,w2,w84,w3,w1,w5],[4,1,7,3,13,8,10,24,9,14,21,112,20,17,114]),([w9,w26,w0,w2,w4,w86,w1,w5],[3,1,7,4,13,8,10,12,6,9,21,113,2,20,17,114]),([w9,w0,w127,w2,w4,w3,w1,w5],[12,6,4,14,13,10,8,1,9,3,7,130,24,15,2,20,17,112]),([w9,w0,w128,w2,w4,w3,w1,w5],[12,16,13,8,10,15,3,1,4,9,6,24,132,7,2,20,17,113]),([w185,w0,w2,w4,w3,w1,w5,w6],[23,24,15,3,22,6,4,8,1,10,18,21,9,2,110]),([w186,w0,w2,w4,w3,w1,w5,w6],[25,24,6,22,4,8,10,1,18,21,3,15,9,2,111])]
noncomputable def stop_G7x37:=[([w0,w2,w4,w3,w1,w74,w6],[11,12,6,14,22,18,7,5,8,10,4,25,1,3,19,15,2,31,21,241,116]),([w0,w2,w4,w3,w1,w105,w18,w6],[1,4,3,9,8,5,7,12,14,13,6,10,11,110,2,20,53,142]),([w0,w2,w4,w3,w1,w88,w6],[11,12,6,14,13,18,7,5,8,10,4,25,1,3,19,15,2,31,21,249,139]),([w31,w0,w2,w4,w3,w1,w88,w6],[1,3,9,11,4,6,12,13,5,14,21,18,31,53,7,10,2,24,15,116,112]),([w31,w0,w2,w4,w3,w1,w389,w6],[1,3,9,11,4,6,10,5,12,13,8,14,18,23,16,21,2,24,15,17,127,140]),([w31,w9,w0,w2,w4,w3,w1,w5],[1,3,9,10,14,8,12,13,6,4,112,16,7,2,20,17,108]),([w16,w0,w2,w3,w1,w5,w6,w424],[11,2,3,9,8,10,24,23,14,26,7,29,6,40,1,20,17,5,114]),([w16,w0,w2,w3,w1,w5,w6,w79],[11,2,4,6,14,9,10,8,21,15,18,12,24,34,1,17,5]),([w0,w2,w4,w3,w1,w75,w6],[11,12,16,15,22,18,7,5,8,10,3,23,1,4,19,6,2,32,21,273,116]),([w21,w0,w98,w2,w4,w3,w5,w6],[9,1,4,3,5,10,7,12,16,8,13,15,119,78,22,44,11,17,2]),([w0,w2,w4,w3,w1,w62,w18,w6],[1,4,3,9,8,5,7,12,16,13,15,10,11,111,2,20,6,79,143]),([w8,w0,w2,w4,w3,w1,w5,w93],[1,4,9,8,10,7,5,6,12,13,32,15,11,3,39,2,20,17]),([w0,w2,w4,w3,w1,w89,w6],[11,12,16,15,13,18,7,5,8,10,3,23,1,4,19,6,2,32,21,271,139]),([w32,w0,w2,w4,w3,w1,w89,w6],[1,4,9,11,3,15,12,5,16,13,21,18,32,50,7,2,24,6,10,116,113]),([w32,w0,w2,w4,w3,w1,w388,w6],[1,4,9,11,3,15,5,23,10,12,8,18,16,13,25,14,21,2,24,6,17,127,141]),([w32,w9,w0,w2,w4,w3,w1,w5],[1,4,9,8,12,16,13,10,3,15,113,14,7,2,20,6,17,108]),([w0,w2,w4,w3,w1,w19,w22],[124,6,12,14,1,4,3,10,9,11,5,7,8,18,2,84,31,32,26,200,150,0]),([w138,w21,w0,w2,w4,w3,w19,w6],[12,16,14,5,1,4,7,3,117,22,2,0]),([w25,w0,w2,w4,w3,w1,w88,w6],[11,24,3,18,13,8,10,1,14,31,5,2,4,7,21,6,66,15,108]),([w26,w0,w2,w4,w3,w1,w89,w6],[11,1,4,9,8,6,12,13,5,32,10,16,18,3,7,21,2,24,15,67,108])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BL stop_G7x4)) (BN (BN (BL stop_G7x5) (BN (BL stop_G7x6) (BL stop_G7x7))) (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BN (BN (BL stop_G7x10) (BL [])) (BN (BL stop_G7x11) (BL stop_G7x12)))))) (BN (BN (BN (BL stop_G7x13) (BN (BL stop_G7x14) (BL stop_G7x15))) (BN (BN (BN (BL stop_G7x16) (BL stop_G7x17)) (BN (BL stop_G7x18) (BL stop_G7x19))) (BN (BN (BL stop_G7x20) (BL stop_G7x21)) (BN (BL stop_G7x22) (BL stop_G7x23))))) (BN (BN (BN (BL stop_G7x24) (BN (BL stop_G7x25) (BL stop_G7x26))) (BN (BL stop_G7x27) (BN (BL stop_G7x28) (BL stop_G7x29)))) (BN (BN (BN (BL stop_G7x30) (BL stop_G7x31)) (BN (BL stop_G7x32) (BL stop_G7x33))) (BN (BN (BL stop_G7x34) (BL stop_G7x35)) (BN (BL stop_G7x36) (BL stop_G7x37)))))))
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
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x29 : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x30 : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x31 : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x32 : K true stop_T stop_t 6 stop_D6 stop_G7x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x33 : K true stop_T stop_t 6 stop_D6 stop_G7x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x34 : K true stop_T stop_t 6 stop_D6 stop_G7x34 = true := rfl
theorem stop_C7x35 : K true stop_T stop_t 6 stop_D6 stop_G7x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x36 : K true stop_T stop_t 6 stop_D6 stop_G7x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x37 : K true stop_T stop_t 6 stop_D6 stop_G7x37 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LL stop_B stop_W stop_I6 stop_C7x4)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x10) levelEmpty) (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12)))))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LL stop_B stop_W stop_I6 stop_C7x17)) (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21)) (LN (LL stop_B stop_W stop_I6 stop_C7x22) (LL stop_B stop_W stop_I6 stop_C7x23))))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x24) (LN (LL stop_B stop_W stop_I6 stop_C7x25) (LL stop_B stop_W stop_I6 stop_C7x26))) (LN (LL stop_B stop_W stop_I6 stop_C7x27) (LN (LL stop_B stop_W stop_I6 stop_C7x28) (LL stop_B stop_W stop_I6 stop_C7x29)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x30) (LL stop_B stop_W stop_I6 stop_C7x31)) (LN (LL stop_B stop_W stop_I6 stop_C7x32) (LL stop_B stop_W stop_I6 stop_C7x33))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x34) (LL stop_B stop_W stop_I6 stop_C7x35)) (LN (LL stop_B stop_W stop_I6 stop_C7x36) (LL stop_B stop_W stop_I6 stop_C7x37)))))))
noncomputable def stop_G8x0:=[([w0,w82,w2,w4,w3,w1,w5,w6],[125,122,7,5,19,1,6,11,8,15,3,33,233,130,10,9,2,0]),([w25,w7,w0,w2,w3,w1,w5,w6],[130,10,19,15,1,6,11,8,4,36,22,3,5,25,109,262,112,42,41,21,108,0]),([w52,w12,w0,w2,w4,w3,w1,w5,w6],[12,16,9,5,8,7,2,26,10,27,4,11,1,120,28,133,20,6,17,111,0]),([w10,w28,w0,w2,w4,w3,w1,w6],[120,5,18,1,13,19,8,11,7,10,14,6,3,117,29,183,59,37,90,108,2,15,110,0]),([w10,w29,w0,w2,w4,w3,w1,w6],[120,5,18,1,13,24,8,11,16,7,10,4,117,15,27,218,45,37,92,108,2,6,111,0]),([w48,w9,w0,w2,w4,w3,w1,w5,w6],[12,16,14,13,45,1,4,9,3,7,10,6,18,108,8,21,2,24,15,22,124,0]),([w0,w2,w4,w3,w1,w5,w6,w134],[110,11,3,2,22,18,8,10,29,6,25,19,15,68,1,21,214,179,212,5,108,0]),([w0,w2,w4,w3,w1,w5,w6,w135],[111,11,1,4,9,8,27,10,23,18,15,19,6,50,21,2,213,13,33,179,216,5,108,0])]
noncomputable def stop_G8x1:=[([w8,w0,w2,w4,w3,w1,w5,w62,w6],[1,4,9,5,7,19,6,22,11,3,10,128,15,39,2,8,111,0]),([w28,w0,w2,w4,w3,w1,w5,w6,w15],[19,3,22,18,21,29,12,14,8,6,38,5,9,1,68,15,108,37,2,46,7,110,112,0]),([w0,w2,w59,w4,w3,w1,w5,w6,w15],[12,3,13,8,10,18,15,1,5,21,38,29,14,9,2,55,24,4,147,17,112,0]),([w29,w0,w2,w4,w3,w1,w5,w6,w15],[1,4,9,21,27,8,15,12,16,13,43,5,19,6,50,108,37,2,17,18,46,7,111,113,0]),([w65,w0,w2,w4,w3,w1,w5,w6],[133,129,19,7,5,1,6,11,8,15,4,33,290,138,9,10,2,0]),([w10,w12,w0,w2,w4,w3,w1,w5,w6],[12,16,13,7,5,14,2,10,26,4,120,27,11,19,6,15,1,8,3,48,22,116,111,0]),([w8,w0,w2,w4,w3,w1,w5,w6,w24],[1,4,9,6,24,22,10,7,45,11,3,23,18,14,108,39,21,2,46,111,109,113,0])]
noncomputable def stop_G8x2:=[([w12,w0,w2,w4,w3,w1,w5,w6,w24],[12,16,9,95,7,11,14,23,6,15,18,2,10,24,26,144,3,108,21,1,4,22,46,111,113,0]),([w0,w2,w4,w3,w1,w5,w105,w6],[125,120,7,5,19,1,6,11,9,15,3,22,244,21,142,10,2,18,8,0]),([w0,w2,w4,w3,w1,w5,w62,w6],[128,120,7,5,19,1,6,11,15,13,4,18,276,10,21,143,2,22,8,0]),([w0,w2,w59,w4,w3,w1,w5,w6],[135,134,8,19,10,2,15,18,11,3,5,25,9,230,22,1,38,16,4,68,116,0]),([w0,w2,w4,w3,w1,w5,w15,w24],[108,6,15,18,13,12,7,21,1,46,4,3,5,10,228,16,14,118,38,43,2,29,27,0]),([w0,w2,w84,w4,w3,w1,w5,w6],[121,130,8,19,1,10,5,11,18,14,22,3,25,4,238,7,2,16,15,116,0]),([w109,w0,w2,w4,w3,w1,w5,w6],[144,175,11,1,24,9,3,8,5,23,7,14,22,6,209,108,10,2,20,112,110,0]),([w110,w0,w2,w4,w3,w1,w5,w6],[144,182,11,1,6,9,226,5,8,25,4,7,12,13,108,16,15,10,2,20,17,113,111,0])]
noncomputable def stop_G8x3:=[([w13,w0,w2,w37,w4,w3,w5,w6],[122,33,5,1,19,18,11,7,13,10,14,6,3,117,77,29,118,84,288,76,115,2,22,0]),([w9,w28,w0,w2,w4,w3,w1,w5,w6],[12,14,13,6,8,18,3,7,2,21,59,38,108,9,19,15,110,1,5,22,37,112,0]),([w9,w29,w0,w2,w4,w3,w1,w5,w6],[12,16,13,15,8,18,1,4,7,21,45,43,108,9,19,111,5,37,2,6,17,113,0]),([w10,w8,w0,w2,w4,w3,w1,w5,w6],[12,16,13,7,5,1,4,9,10,3,11,19,6,111,8,14,69,48,2,22,109,116,0]),([w9,w0,w2,w84,w4,w3,w1,w5,w6],[12,14,13,10,8,18,3,2,7,21,4,121,9,1,5,47,24,16,15,17,112,0])]
noncomputable def stop_G8x4:=[([w81,w11,w0,w2,w4,w3,w1,w5,w6],[1,15,8,7,5,3,11,6,12,16,33,9,131,29,13,129,30,2,73,10,0]),([w94,w13,w0,w2,w4,w3,w1,w5,w6],[1,3,10,33,7,5,15,19,4,11,13,122,16,18,49,2,115,0]),([w11,w0,w2,w4,w3,w1,w5,w18,w6],[12,3,13,5,8,7,1,9,16,14,6,29,11,19,136,4,86,2,17,10,110,117,134,0]),([w0,w2,w68,w4,w3,w1,w5,w18,w6],[1,3,9,5,7,15,11,8,12,13,31,30,18,14,2,56,19,4,145,17,110,0]),([w11,w0,w2,w4,w3,w1,w5,w30,w6],[12,3,13,5,7,15,1,16,9,30,11,6,29,19,131,31,2,22,8,136,0]),([w21,w66,w0,w2,w4,w3,w1,w5,w6],[1,3,8,5,7,15,12,16,18,10,11,9,129,134,14,4,2,131,0]),([w21,w11,w0,w2,w4,w3,w1,w5,w6],[1,3,8,5,6,18,12,7,14,10,9,16,30,29,11,134,129,13,4,2,115,131,0]),([w7,w13,w0,w2,w4,w3,w1,w5,w6],[1,3,10,33,7,5,15,19,4,13,11,115,16,9,64,49,2,139,123,0])]
noncomputable def stop_G8x5:=[([w7,w0,w2,w4,w3,w1,w5,w6,w24],[1,3,9,15,10,7,24,4,22,59,11,18,25,16,108,42,21,2,46,110,123,112,0]),([w25,w0,w2,w4,w3,w1,w5,w24],[144,108,11,18,24,7,23,3,13,6,1,46,14,5,118,10,222,2,112,0]),([w26,w0,w2,w4,w3,w1,w5,w24],[144,108,11,22,1,6,7,25,9,15,199,4,12,118,16,46,5,10,2,20,113,0]),([w20,w0,w2,w4,w3,w1,w5,w6,w15],[12,16,14,13,18,5,37,1,4,3,108,19,6,15,22,8,2,7,124,0]),([w40,w28,w0,w2,w4,w3,w1,w5,w6],[1,3,9,5,11,19,14,7,22,6,8,110,12,13,4,30,2,18,65,15,131,120,108,0]),([w41,w29,w0,w2,w4,w3,w1,w5,w6],[1,4,9,5,11,7,111,19,6,13,12,16,8,3,28,2,15,71,17,120,133,108,0]),([w11,w0,w2,w4,w3,w1,w5,w6,w78],[12,3,13,8,10,18,15,1,16,11,21,6,9,30,24,134,38,2,5,135,0]),([w0,w2,w4,w3,w1,w5,w6,w123],[124,19,6,15,45,21,13,1,4,18,3,189,16,14,5,31,10,12,32,2,59,108,109,29,27,7,0]),([w42,w0,w2,w37,w4,w3,w1,w5,w6],[1,3,8,5,11,7,14,19,115,15,12,2,131,10,4,9,36,18,6,122,118,0]),([w11,w0,w2,w4,w3,w1,w5,w6,w15],[12,3,13,8,18,5,1,10,16,14,6,9,30,21,135,4,85,2,24,17,7,112,118,131,0]),([w10,w0,w2,w4,w3,w1,w5,w6,w15],[12,16,14,13,18,10,1,4,5,3,108,37,19,6,15,8,2,22,7,124,0])]
noncomputable def stop_G8x6:=[([w65,w12,w0,w2,w4,w3,w1,w5,w6],[19,6,8,7,5,1,4,11,15,14,33,2,133,27,9,129,28,0]),([w0,w98,w2,w4,w3,w1,w5,w6],[128,122,7,5,19,1,6,11,15,8,4,33,275,132,10,9,2,0]),([w7,w0,w82,w2,w4,w3,w1,w5,w6],[1,3,10,33,5,7,15,19,4,11,13,125,6,42,9,2,115,0]),([w8,w13,w0,w2,w4,w3,w1,w5,w6],[1,4,10,33,7,5,19,6,13,3,11,119,14,9,69,49,2,139,109,0]),([w96,w13,w0,w2,w4,w3,w1,w5,w6],[1,4,10,33,7,5,19,6,11,13,3,122,14,9,49,2,119,0]),([w0,w2,w4,w85,w3,w1,w5,w6],[120,128,7,5,19,1,6,11,9,8,4,188,13,21,3,10,2,14,17,18,114,0]),([w66,w0,w2,w4,w3,w1,w5,w6],[129,131,5,7,11,1,8,15,12,18,3,10,202,134,4,2,0]),([w20,w0,w2,w4,w3,w1,w5,w6],[124,19,6,15,1,4,3,13,5,7,11,18,108,158,127,2,8,22,0])]
noncomputable def stop_G8x7:=[([w17,w11,w0,w2,w4,w1,w5,w6],[1,9,8,5,7,19,3,16,15,11,10,22,109,21,18,30,29,173,6,258,4,2,152,159,0]),([w55,w0,w2,w4,w3,w1,w5,w6],[122,131,5,1,8,11,7,169,3,134,12,14,18,63,29,23,4,9,10,2,115,0]),([w51,w0,w2,w4,w3,w1,w5,w6],[120,131,5,1,11,18,24,8,3,7,9,270,29,15,21,23,4,13,30,2,6,16,17,10,110,114,0]),([w7,w0,w2,w4,w3,w1,w5,w105,w6],[1,3,9,5,7,15,19,22,4,11,10,125,6,42,2,36,8,110,0]),([w52,w0,w2,w4,w3,w1,w5,w6],[120,133,5,2,11,18,24,8,16,7,26,302,27,4,21,25,3,28,13,1,6,14,15,17,10,111,114,0]),([w29,w8,w0,w2,w4,w1,w5,w6],[128,7,6,27,1,15,11,24,9,3,4,8,109,13,283,21,18,111,39,2,17,45,108,0]),([w48,w0,w2,w4,w3,w1,w5,w6],[124,6,15,24,45,4,3,21,13,1,18,186,108,9,31,32,2,7,109,8,5,59,10,0]),([w144,w0,w2,w4,w3,w1,w5,w6],[115,8,2,3,5,7,13,10,18,23,16,160,155,12,162,264,11,42,14,1,169,0]),([w152,w0,w2,w4,w3,w1,w5,w6],[110,2,3,18,5,7,8,13,10,23,16,15,38,24,167,155,269,11,42,1,6,17,131,114,0]),([w151,w0,w2,w4,w3,w1,w5,w6],[111,1,4,9,5,7,8,10,25,14,6,18,43,24,153,167,13,301,11,39,2,15,17,120,114,0])]
noncomputable def stop_G8x8:=[([w9,w11,w0,w2,w4,w3,w1,w5,w6],[12,14,13,10,8,7,1,9,6,3,134,30,21,18,121,5,4,2,24,15,0]),([w12,w13,w0,w2,w4,w3,w1,w5,w6],[12,16,28,27,7,10,14,2,13,4,15,122,11,3,9,49,1,19,6,139,119,0]),([w56,w13,w0,w2,w4,w3,w1,w5,w6],[12,16,28,27,7,10,15,2,4,13,14,11,122,3,9,49,1,19,6,119,0]),([w10,w0,w2,w83,w4,w3,w1,w5,w6],[12,14,13,7,5,4,1,3,9,10,11,120,19,8,48,2,16,36,15,22,110,0]),([w9,w10,w0,w2,w4,w3,w1,w5,w6],[12,16,14,13,10,18,1,4,7,3,108,9,37,19,6,15,5,8,2,22,124,0])]
noncomputable def stop_G8x9:=[([w49,w11,w0,w2,w4,w3,w1,w5,w6],[12,3,13,8,5,7,1,9,30,10,16,14,121,29,134,11,2,20,6,112,0]),([w10,w7,w0,w2,w4,w3,w1,w5,w6],[12,14,13,7,5,4,1,3,9,10,11,19,110,8,16,64,48,2,36,15,22,123,116,0]),([w8,w0,w98,w2,w4,w3,w1,w5,w6],[1,4,10,33,5,7,19,6,13,11,3,128,15,39,9,2,119,0]),([w0,w2,w68,w4,w3,w1,w5,w6],[136,131,7,5,11,1,18,24,8,14,9,16,196,15,3,21,13,2,4,72,17,45,114,0]),([w25,w10,w0,w2,w4,w3,w1,w5,w6],[24,3,18,22,15,1,10,11,6,5,31,108,14,112,8,37,2,19,110,124,0]),([w26,w10,w0,w2,w4,w3,w1,w5,w6],[1,4,9,19,6,22,5,15,11,10,32,2,108,16,113,8,37,18,111,124,0]),([w109,w25,w0,w2,w4,w3,w1,w5,w6],[11,24,3,22,18,23,14,1,10,8,5,9,2,108,21,6,15,112,110]),([w110,w26,w0,w2,w4,w3,w1,w5,w6],[11,1,4,9,25,10,16,2,13,5,8,18,108,21,24,6,15,17,113,111])]
noncomputable def stop_G8x10:=[([w7,w11,w0,w2,w3,w1,w5,w6],[1,19,3,9,8,5,7,22,10,15,4,6,11,25,16,109,18,30,29,21,33,254,0]),([w42,w7,w0,w2,w4,w3,w1,w5,w6],[1,3,8,5,7,14,10,9,12,4,11,130,13,6,42,2,20,36,26,115,125,0]),([w40,w7,w0,w2,w4,w3,w1,w5,w6],[1,3,9,5,7,15,19,13,8,4,12,14,11,110,10,6,42,2,36,41,17,125,130,0]),([w42,w21,w0,w2,w4,w3,w1,w5,w6],[1,3,8,5,7,14,12,6,9,10,130,129,16,11,2,20,125,115,0]),([w7,w21,w0,w2,w4,w3,w1,w5,w6],[1,3,10,7,5,14,9,8,12,4,130,11,16,13,64,2,20,36,26,123,115,125,0]),([w0,w2,w4,w60,w3,w1,w5,w6,w15],[12,16,13,8,10,18,21,5,2,4,135,1,26,55,24,6,3,17,113,0])]
noncomputable def stop_G8x11:=[([w56,w0,w2,w4,w3,w1,w5,w6],[122,133,5,2,8,11,7,6,12,138,297,4,28,27,9,25,3,26,10,1,20,119,0]),([w50,w12,w0,w2,w4,w3,w1,w5,w6],[12,16,9,8,5,7,2,28,26,11,23,121,1,4,27,20,10,6,113,138,0]),([w43,w8,w0,w2,w4,w3,w1,w5,w6],[1,4,8,5,7,6,12,10,9,16,132,11,13,15,3,39,2,20,26,119,128,0]),([w67,w0,w2,w4,w3,w1,w5,w6],[129,133,19,5,7,1,6,11,8,9,4,10,201,138,3,2,0]),([w49,w9,w0,w2,w4,w3,w1,w5,w6],[12,3,13,30,10,16,15,1,9,7,6,21,18,121,4,5,47,2,24,17,112,0]),([w50,w9,w0,w2,w4,w3,w1,w5,w6],[12,16,9,28,10,14,2,18,4,7,26,21,15,121,3,13,5,47,1,24,6,113,0]),([w143,w0,w2,w4,w3,w1,w5,w6],[119,8,1,4,5,7,13,10,14,6,296,9,160,153,178,12,11,39,2,20,122,0]),([w0,w2,w4,w3,w1,w5,w18,w6,w108],[1,4,3,9,5,7,12,16,13,14,8,19,6,108,11,2,15,17,10,137,0])]
noncomputable def stop_G8x12:=[([w56,w12,w0,w2,w4,w3,w1,w5,w6],[12,16,8,5,7,28,2,9,27,11,122,1,10,4,26,133,20,6,119,0]),([w9,w12,w0,w2,w4,w3,w1,w5,w6],[12,16,13,10,28,14,2,7,26,4,18,121,21,15,1,5,3,47,24,6,114,113,0]),([w9,w0,w2,w4,w3,w1,w5,w15],[12,16,14,13,10,8,18,1,4,3,5,7,21,118,231,29,27,9,38,43,37,2,6,15,19,22,137,0])]
noncomputable def stop_G8x13:=[([w49,w0,w2,w4,w3,w1,w5,w6],[121,134,8,19,1,11,5,15,13,10,6,30,25,3,9,7,237,23,4,29,2,16,22,112,116,0]),([w31,w0,w2,w4,w3,w1,w5,w6],[135,130,8,19,11,15,10,18,2,22,6,248,3,21,12,14,112,1,16,116,7,4,5,0]),([w50,w0,w2,w4,w3,w1,w5,w6],[121,138,8,19,2,11,5,6,9,10,306,28,4,26,23,22,7,25,3,27,1,14,15,113,116,0]),([w32,w0,w2,w4,w3,w1,w5,w6],[135,132,8,19,11,6,1,9,10,15,280,22,4,21,12,16,5,113,14,116,7,2,3,18,0]),([w8,w0,w2,w4,w3,w1,w5,w18,w6],[1,4,9,7,5,19,6,13,8,3,136,12,11,16,14,56,2,17,10,111,117,132,0]),([w0,w2,w4,w3,w1,w5,w22],[137,6,180,11,4,14,3,8,146,18,1,5,10,12,44,2,9,118,0]),([w0,w2,w4,w70,w3,w1,w5,w18,w6],[1,4,9,5,7,19,6,11,8,13,28,32,12,16,26,56,2,3,136,111,0]),([w23,w0,w2,w4,w3,w1,w5],[137,6,151,4,14,3,18,126,1,8,21,5,10,12,13,9,2,108,17,0]),([w23,w0,w2,w4,w3,w1,w5,w18],[137,6,15,12,7,1,11,13,4,3,18,5,45,151,16,14,126,8,2,9,108,17,10,0]),([w55,w0,w2,w37,w4,w3,w1,w5,w6],[12,3,63,29,10,7,11,6,1,14,19,18,115,129,8,5,2,16,13,36,15,125,0]),([w0,w2,w4,w165,w3,w1,w5,w6],[115,10,7,19,15,8,5,6,1,4,38,9,3,87,219,164,163,11,76,2,161,171,0]),([w49,w25,w0,w2,w4,w3,w1,w5,w6],[12,3,13,30,18,10,11,14,2,5,1,6,9,112,8,24,16,7,21,66,15,17,147,130,109,0]),([w0,w127,w2,w4,w3,w1,w5,w6],[112,10,24,15,91,6,31,4,23,3,5,8,1,19,9,161,208,87,172,11,93,2,22,147,116,0]),([w31,w25,w0,w2,w4,w3,w1,w5,w6],[1,3,9,8,11,14,18,10,24,13,5,6,112,12,4,29,21,2,66,15,17,134,108,121,0]),([w154,w0,w2,w4,w3,w1,w5,w6],[112,18,2,3,8,5,7,22,23,10,16,31,15,19,170,162,236,11,42,1,6,134,116,0]),([w50,w26,w0,w2,w4,w3,w1,w5,w6],[12,16,9,28,10,11,26,1,4,5,2,15,18,21,113,135,8,14,7,24,6,67,132,0]),([w0,w128,w2,w4,w3,w1,w5,w6],[113,10,24,6,91,15,32,3,25,4,5,8,2,19,177,172,185,11,1,9,94,22,135,116,0]),([w32,w26,w0,w2,w4,w3,w1,w5,w6],[1,4,9,8,11,113,5,23,10,18,12,16,13,3,27,21,2,24,6,15,67,17,121,138,108,0]),([w153,w0,w2,w4,w3,w1,w5,w6],[113,1,4,9,8,5,7,25,10,14,32,6,19,22,170,178,305,11,39,2,15,121,116,0])]
noncomputable def stop_G8x14:=[([w21,w0,w2,w4,w3,w1,w19,w6],[124,6,1,3,12,14,5,7,4,8,11,18,174,148,16,117,2,22,26,0]),([w25,w0,w2,w4,w3,w1,w5,w18,w6],[24,3,18,13,30,11,1,14,5,72,31,8,6,15,108,37,2,19,17,10,46,112,110,0]),([w26,w0,w2,w4,w3,w1,w5,w18,w6],[1,4,9,11,28,5,52,12,16,13,8,32,19,6,15,108,37,2,18,10,46,113,111,0]),([w0,w2,w4,w3,w1,w87,w6,w15],[168,19,6,15,37,108,227,4,18,3,13,10,16,14,8,1,12,38,43,2,29,27,124,110,111,137,0]),([w20,w0,w2,w4,w3,w1,w6],[124,6,158,10,11,4,8,7,14,3,5,127,18,1,12,13,2,108,0]),([w7,w0,w2,w4,w3,w1,w5,w6,w15],[1,3,9,10,8,15,12,5,13,4,18,147,14,21,16,85,2,24,17,7,112,118,125,0]),([w28,w7,w0,w2,w3,w1,w5,w6],[125,19,7,15,1,6,11,5,4,22,3,9,109,8,251,21,110,42,40,18,59,108,0]),([w16,w0,w2,w3,w1,w5,w6],[109,9,8,5,165,7,11,4,6,21,1,294,10,19,22,15,18,3,293,2,0]),([w12,w0,w2,w4,w3,w1,w5,w90,w6],[12,16,9,5,7,11,15,2,22,6,133,19,27,4,32,26,1,8,136,0]),([w9,w8,w0,w2,w4,w3,w1,w5,w6],[12,16,13,10,8,18,1,4,7,3,9,21,113,5,14,102,47,2,24,6,17,109,114,0]),([w9,w0,w2,w4,w3,w1,w5,w71,w6],[12,16,14,13,8,37,7,1,4,9,3,19,6,137,15,2,17,10,108,0])]
noncomputable def stop_G8x15:=[([w0,w2,w4,w3,w1,w5,w30,w6],[131,136,7,5,11,1,18,24,6,22,15,3,268,21,30,16,2,8,45,114,0]),([w11,w0,w2,w4,w3,w1,w5,w6,w24],[12,3,13,15,45,7,18,11,16,1,10,6,24,9,25,4,144,108,21,2,22,46,110,112,0]),([w0,w2,w4,w3,w1,w5,w90,w6],[133,136,7,5,19,1,6,11,9,4,15,22,300,21,14,2,18,8,95,28,114,0]),([w13,w0,w2,w4,w39,w3,w5,w6],[122,33,5,1,18,11,7,13,10,16,12,4,117,9,15,118,84,27,289,76,119,2,22,0]),([w10,w0,w2,w4,w3,w1,w18,w6],[12,16,14,13,18,7,5,1,4,3,10,8,11,117,45,197,28,31,32,37,2,6,15,24,124,0]),([w0,w2,w4,w3,w1,w5,w6,w108],[168,19,6,15,11,7,5,13,1,4,3,18,8,10,192,16,14,12,31,32,2,108,109,17,124,137,0]),([w0,w2,w4,w3,w1,w5,w71,w6],[137,19,6,15,11,7,1,4,13,3,8,223,16,14,9,108,12,31,32,2,28,109,21,18,30,10,0]),([w51,w28,w0,w2,w4,w3,w1,w5,w6],[12,3,13,29,7,11,18,14,2,8,1,6,9,110,5,19,16,22,10,65,15,145,125,109,0]),([w52,w29,w0,w2,w4,w3,w1,w5,w6],[12,16,9,27,7,11,26,1,4,8,2,15,23,19,6,111,136,5,14,10,71,17,128,0])]
noncomputable def stop_G8x16:=[([w7,w0,w2,w4,w3,w1,w5,w6,w106],[1,3,9,8,10,15,24,4,13,11,21,18,7,130,6,42,2,5,112,0]),([w12,w0,w2,w4,w3,w1,w5,w18,w6],[12,16,9,27,28,14,7,2,4,13,8,15,26,11,19,6,111,3,34,56,1,10,145,138,0]),([w43,w0,w2,w4,w3,w1,w5,w6],[129,128,5,1,8,11,7,6,12,132,272,4,16,15,119,14,13,10,2,20,0]),([w32,w8,w0,w2,w4,w3,w1,w5,w6],[1,4,9,8,10,6,12,13,5,16,11,3,18,113,7,15,39,21,2,24,27,132,128,0]),([w8,w0,w2,w4,w39,w1,w5,w6],[128,7,6,27,1,15,11,24,10,28,3,4,109,9,282,132,16,39,2,20,119,0]),([w96,w0,w2,w4,w3,w1,w5,w6],[122,128,5,7,11,1,8,6,9,12,4,10,132,286,14,2,20,0]),([w9,w0,w2,w4,w3,w1,w5,w18,w6],[12,16,14,13,8,18,1,4,7,3,45,108,9,37,19,15,5,2,6,17,10,137]),([w0,w2,w4,w70,w3,w1,w5,w6],[136,133,7,5,11,1,6,9,8,4,195,2,21,24,26,18,14,13,3,52,17,45,114,0]),([w0,w2,w4,w3,w1,w5,w91,w18],[193,19,6,15,7,11,1,4,13,3,18,5,194,16,14,30,28,12,31,32,2,108,112,113,137,124,0])]
noncomputable def stop_G8x17:=[([w0,w155,w2,w4,w3,w1,w5,w6],[110,7,19,15,22,5,18,6,1,4,38,8,3,23,166,163,203,11,90,2,45,145,114,0]),([w43,w0,w2,w4,w39,w3,w1,w5,w6],[1,4,8,5,11,119,7,6,12,16,9,10,133,2,20,3,26,70,15,122,118,0]),([w0,w156,w2,w4,w3,w1,w5,w6],[111,7,19,6,22,5,18,15,2,3,43,8,4,25,166,176,210,11,1,92,45,136,114,0])]
noncomputable def stop_G8x18:=[([w17,w0,w2,w4,w1,w5,w6],[109,8,173,5,18,7,22,10,260,11,15,19,6,259,1,4,21,2,0]),([w21,w12,w0,w2,w4,w3,w1,w5,w6],[1,4,8,5,15,9,7,12,16,10,14,2,28,27,11,133,129,13,3,20,6,119,138,0]),([w41,w8,w0,w2,w4,w3,w1,w5,w6],[1,4,9,5,7,19,6,13,8,28,12,16,11,111,10,15,3,39,2,128,132,0]),([w21,w67,w0,w2,w4,w3,w1,w5,w6],[1,4,8,5,7,19,6,14,9,10,11,129,12,138,16,3,2,133,0]),([w10,w0,w2,w4,w85,w3,w1,w5,w6],[12,16,13,7,5,1,4,9,10,11,3,120,19,6,8,48,2,14,22,111,0]),([w21,w13,w0,w2,w4,w3,w5,w6],[1,4,3,8,5,7,12,16,10,14,13,18,11,26,117,118,287,33,31,32,2,22,44,0]),([w0,w2,w4,w60,w3,w1,w5,w6],[135,138,8,19,1,10,6,9,11,4,5,23,229,26,22,43,14,2,3,50,18,116,0]),([w0,w2,w4,w86,w3,w1,w5,w6],[121,132,8,19,1,10,6,9,5,11,4,23,22,7,224,3,2,14,116,0])]
noncomputable def stop_G8x19:=[([w0,w2,w4,w3,w169,w1,w5,w6],[119,10,7,19,6,8,5,15,2,3,43,9,4,87,207,129,176,1,76,177,164,0]),([w16,w12,w0,w2,w3,w1,w5,w6],[2,26,8,5,7,19,4,14,6,11,10,22,109,28,21,18,27,165,15,3,1,292,157,156,0]),([w8,w12,w0,w2,w4,w1,w5,w6],[1,4,9,8,5,7,10,3,19,6,15,11,23,22,109,14,28,2,18,26,27,21,295,0]),([w26,w8,w0,w2,w4,w1,w5,w6],[132,10,19,6,28,2,15,11,3,9,4,5,23,22,109,284,113,39,21,18,108,0]),([w9,w0,w2,w4,w86,w3,w1,w5,w6],[12,16,13,10,8,18,1,4,7,21,3,121,9,5,47,2,24,6,14,17,113,0]),([w56,w0,w2,w4,w39,w3,w1,w5,w6],[12,16,28,27,7,10,23,15,2,9,4,1,119,129,8,5,11,20,6,14,13,70,128,0])]
noncomputable def stop_G8x20:=[([w55,w11,w0,w2,w4,w3,w1,w5,w6],[12,3,8,5,7,63,1,13,15,29,11,16,10,122,9,131,2,20,6,115,0]),([w51,w11,w0,w2,w4,w3,w1,w5,w6],[12,3,13,5,8,7,1,9,10,29,16,14,120,30,11,2,20,6,17,110,131,0]),([w9,w7,w0,w2,w4,w3,w1,w5,w6],[12,14,13,10,8,18,3,2,7,4,9,21,112,1,5,16,104,47,24,15,17,123,114,0]),([w55,w13,w0,w2,w4,w3,w1,w5,w6],[12,3,63,29,7,10,6,1,15,16,11,13,122,4,18,49,2,19,115,0]),([w51,w10,w0,w2,w4,w3,w1,w5,w6],[12,3,13,29,7,6,15,1,9,10,16,11,19,120,4,8,48,2,22,110,0]),([w52,w10,w0,w2,w4,w3,w1,w5,w6],[12,16,9,27,7,14,2,22,4,10,26,11,19,6,15,120,3,8,48,1,111,0]),([w48,w10,w0,w2,w4,w3,w1,w5,w6],[12,16,14,13,18,1,4,10,3,11,19,6,15,124,37,108,9,5,45,2,0])]
noncomputable def stop_G8x21:=[([w81,w0,w2,w4,w3,w1,w5,w6],[131,129,7,5,11,1,33,6,10,12,15,3,267,134,13,2,73,0]),([w0,w2,w4,w3,w1,w5,w6,w78],[134,135,8,19,10,2,15,18,22,3,11,6,25,235,1,16,38,29,5,116,0]),([w0,w2,w4,w3,w1,w5,w6,w106],[130,121,8,19,1,10,6,9,15,11,3,18,25,247,22,140,7,21,2,5,0]),([w0,w2,w4,w3,w1,w5,w6,w79],[138,135,8,19,1,10,6,9,11,4,15,18,23,304,22,14,43,2,27,5,116,0]),([w12,w0,w2,w4,w3,w1,w5,w6,w15],[12,16,9,28,27,14,10,2,4,13,15,18,26,5,21,113,3,101,55,1,24,6,7,147,133,0]),([w0,w2,w4,w3,w1,w5,w6,w107],[132,121,8,19,1,10,6,15,13,11,4,23,18,279,9,141,7,21,2,22,5,0]),([w94,w0,w2,w4,w3,w1,w5,w6],[122,125,5,7,11,1,18,8,12,3,10,14,265,130,16,2,0]),([w23,w0,w2,w4,w3,w1,w5,w6],[137,6,15,11,12,4,3,13,1,8,10,18,151,126,108,9,2,5,21,24,17,0]),([w23,w0,w2,w4,w3,w1,w5,w18,w6],[12,16,14,13,8,11,18,1,4,3,45,37,19,15,9,6,108,5,2,17,10,0]),([w10,w0,w2,w4,w3,w1,w5,w6,w123],[12,16,14,13,18,10,11,1,4,5,3,37,19,6,15,124,45,2,7,108,0]),([w0,w2,w4,w3,w1,w5,w6,w15,w108],[12,16,14,13,18,8,1,4,10,3,5,108,21,2,24,6,15,17,7,124,0]),([w0,w2,w4,w3,w1,w5,w132,w6],[112,175,11,19,15,6,25,7,18,1,3,5,22,30,2,205,181,8,0]),([w0,w2,w4,w3,w1,w5,w133,w6],[113,182,11,19,6,15,23,7,9,1,4,5,28,2,191,22,181,8,0])]
noncomputable def stop_G8x22:=[([w11,w13,w0,w2,w4,w3,w1,w5,w6],[12,3,30,29,7,16,15,1,33,13,11,122,10,6,4,9,49,2,19,139,115,0]),([w10,w11,w0,w2,w4,w3,w1,w5,w6],[12,14,13,7,5,10,1,9,6,3,131,29,11,19,120,8,4,2,15,22,0]),([w31,w7,w0,w2,w4,w3,w1,w5,w6],[1,3,9,8,10,15,12,5,13,4,18,14,11,112,7,6,42,21,2,24,40,130,125,0]),([w21,w0,w2,w4,w3,w1,w5,w22],[137,6,1,3,12,14,8,11,4,10,18,26,5,180,16,146,2,118,44,0]),([w0,w2,w83,w4,w3,w1,w5,w6],[120,125,7,5,19,1,11,8,15,18,3,13,243,21,4,10,2,16,17,114,0]),([w7,w0,w2,w4,w3,w1,w5,w18,w6],[1,3,9,7,5,15,19,4,13,8,145,12,14,11,16,86,2,36,17,10,110,117,130,0]),([w12,w0,w2,w4,w3,w1,w5,w6,w79],[12,16,9,8,10,11,15,2,18,21,6,138,28,24,4,43,26,1,5,135,0]),([w31,w0,w2,w4,w3,w1,w5,w6,w15],[1,3,9,8,6,12,14,13,10,4,5,18,112,16,55,21,2,24,15,17,108,147,0]),([w32,w0,w2,w4,w3,w1,w5,w6,w15],[1,4,9,8,3,12,16,13,10,5,15,18,113,14,21,55,2,24,6,17,108,135,0])]
noncomputable def stop_G8x23:=[([w42,w0,w2,w4,w3,w1,w5,w6],[129,125,5,1,8,11,7,171,3,130,14,12,115,16,13,6,10,2,20,9,0]),([w40,w0,w2,w4,w3,w1,w5,w6],[136,125,5,1,11,18,24,7,15,13,6,8,245,3,14,21,110,16,10,114,2,4,17,45,0]),([w41,w0,w2,w4,w3,w1,w5,w6],[136,128,5,1,11,18,24,6,7,13,15,8,277,4,16,21,111,14,10,114,2,3,17,45,0]),([w8,w0,w2,w4,w3,w1,w5,w6,w107],[1,4,9,8,10,6,24,13,7,11,3,21,18,132,15,39,2,5,113,0]),([w0,w2,w4,w3,w1,w5,w18,w6,w15],[12,16,14,13,18,8,1,4,15,5,108,37,19,6,3,2,17,10,46,7,0]),([w20,w0,w2,w4,w3,w1,w6,w15],[124,6,15,12,10,1,37,13,18,4,3,8,5,158,16,14,127,2,108,7,0]),([w7,w0,w2,w37,w3,w1,w5,w6],[125,7,19,1,3,6,11,5,4,10,14,36,8,109,130,250,115,42,41,40,0]),([w40,w0,w2,w4,w3,w1,w5,w18,w6],[1,3,9,5,4,7,12,14,13,6,8,19,110,16,11,56,2,15,17,108,145,0]),([w41,w0,w2,w4,w3,w1,w5,w18,w6],[1,4,9,5,3,7,12,16,13,8,15,19,6,111,14,11,56,2,17,108,136,0])]
noncomputable def stop_G8x24:=[([w8,w21,w0,w2,w4,w3,w1,w5,w6],[1,4,10,7,5,6,12,8,9,3,129,132,11,16,14,13,2,20,128,0]),([w8,w0,w2,w4,w3,w1,w5,w6,w15],[1,4,9,10,8,6,12,13,5,3,135,21,18,16,14,55,2,24,17,7,113,118,128,0]),([w43,w21,w0,w2,w4,w3,w1,w5,w6],[1,4,8,5,7,12,16,9,10,11,129,132,14,2,20,6,128,119,0]),([w9,w25,w0,w2,w4,w3,w1,w5],[121,8,18,1,19,5,21,22,7,14,10,6,118,3,30,184,9,37,93,108,2,15,112,0]),([w9,w26,w0,w2,w4,w3,w1,w5],[121,8,1,9,5,21,22,19,16,7,10,4,118,15,2,221,28,37,6,94,108,113,0]),([w109,w28,w0,w2,w4,w3,w1,w5,w6],[11,24,3,22,23,5,7,14,9,19,1,6,108,15,2,18,112,110]),([w110,w29,w0,w2,w4,w3,w1,w5,w6],[11,1,4,9,25,5,7,16,2,13,8,19,6,108,15,17,113,111]),([w0,w2,w4,w3,w1,w19,w6],[124,6,174,4,37,8,5,148,14,3,7,1,18,12,22,2,117,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BL stop_G8x4)) (BN (BL stop_G8x5) (BN (BL stop_G8x6) (BN (BN (BL stop_G8x7) (BL stop_G8x8)) (BL stop_G8x9))))) (BN (BN (BL stop_G8x10) (BN (BN (BL stop_G8x11) (BN (BL stop_G8x12) (BL stop_G8x13))) (BN (BL stop_G8x14) (BN (BL stop_G8x15) (BL stop_G8x16))))) (BN (BN (BL stop_G8x17) (BN (BL stop_G8x18) (BL stop_G8x19))) (BN (BN (BN (BL stop_G8x20) (BL stop_G8x21)) (BL stop_G8x22)) (BN (BL stop_G8x23) (BL stop_G8x24))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x22 : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x23 : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x24 : K true stop_T stop_t 7 stop_D7 stop_G8x24 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LL stop_B stop_W stop_I7 stop_C8x3))) (LL stop_B stop_W stop_I7 stop_C8x4)) (LN (LL stop_B stop_W stop_I7 stop_C8x5) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LL stop_B stop_W stop_I7 stop_C8x8)) (LL stop_B stop_W stop_I7 stop_C8x9))))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x10) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x11) (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LL stop_B stop_W stop_I7 stop_C8x13))) (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LN (LL stop_B stop_W stop_I7 stop_C8x15) (LL stop_B stop_W stop_I7 stop_C8x16))))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x17) (LN (LL stop_B stop_W stop_I7 stop_C8x18) (LL stop_B stop_W stop_I7 stop_C8x19))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x20) (LL stop_B stop_W stop_I7 stop_C8x21)) (LL stop_B stop_W stop_I7 stop_C8x22)) (LN (LL stop_B stop_W stop_I7 stop_C8x23) (LL stop_B stop_W stop_I7 stop_C8x24))))))
noncomputable def stop_G9x0:=[([w0,w2,w37,w4,w3,w1,w5,w6],[109,117,11,220,5,8,118,14,3,7,1,23,19,18,63,29,6,10,2,115,0]),([w0,w2,w4,w3,w1,w5,w6,w24],[108,6,15,117,11,24,215,144,4,18,3,59,1,7,2,13,10,21,118,0]),([w11,w0,w2,w4,w3,w1,w5,w6],[109,8,5,18,253,11,131,7,15,22,19,1,10,134,9,30,29,6,3,21,4,2,0]),([w13,w0,w2,w4,w3,w1,w5,w6],[117,7,19,6,15,5,285,4,3,118,122,8,11,1,33,2,9,10,0]),([w10,w0,w2,w4,w3,w1,w5,w6],[117,7,19,6,15,5,187,4,3,11,120,18,1,22,124,37,2,8,10,0]),([w28,w0,w2,w4,w3,w1,w5,w6],[109,117,11,217,5,18,15,7,19,1,23,3,22,29,108,14,9,6,8,21,110,2,59,0]),([w29,w0,w2,w4,w3,w1,w5,w6],[109,117,11,211,5,18,6,7,1,25,4,13,27,8,24,108,16,15,21,111,2,17,45,0])]
noncomputable def stop_G9x1:=[([w12,w0,w2,w4,w3,w1,w5,w6],[109,8,5,18,291,11,133,7,6,22,28,19,2,10,26,27,4,138,15,21,3,1,0]),([w9,w0,w2,w4,w3,w1,w5,w6],[118,10,19,6,15,8,225,4,3,37,121,18,1,9,137,2,22,5,7,0]),([w0,w2,w4,w3,w1,w5,w18,w6],[117,7,6,15,198,11,5,136,18,4,1,3,8,24,16,14,13,108,37,2,17,10,45,114,0]),([w7,w0,w2,w4,w3,w1,w5,w6],[109,8,5,18,240,7,11,22,125,10,15,3,19,1,130,21,16,2,0]),([w21,w0,w2,w4,w3,w1,w5,w6],[117,7,6,299,118,11,3,14,8,129,1,5,4,12,16,18,10,2,13,26,0]),([w0,w2,w4,w39,w3,w1,w5,w6],[109,117,11,204,5,8,118,6,7,1,25,12,4,16,28,27,15,9,10,2,20,119,0]),([w25,w0,w2,w4,w3,w1,w5,w6],[109,118,11,8,206,18,23,5,3,14,1,22,30,19,10,108,6,112,21,2,15,0]),([w26,w0,w2,w4,w3,w1,w5,w6],[109,118,11,8,190,18,25,5,4,1,16,22,28,12,10,108,15,113,21,2,19,6,0]),([w0,w2,w4,w3,w1,w5,w6,w15],[118,10,19,6,15,232,37,8,135,4,18,3,22,1,16,14,108,5,12,2,7,116,0]),([w8,w0,w2,w4,w3,w1,w5,w6],[109,8,5,18,281,7,11,22,128,10,6,4,19,1,132,21,14,2,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BL stop_G9x1))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1))
noncomputable def stop_G10x0:=[([w0,w2,w4,w3,w1,w5,w6],[11,149,8,5,18,7,22,16,14,10,109,117,4,19,6,15,3,1,118,21,2,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 53 (rfl)


def target (x : Fin 7 → Bool) : Bool := Nat.testBit 311926801104881126576596379483540291584 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem graph_eq_T : stop_T = 311926801104881126576596379483540291584 := rfl
theorem graph_0 : bit ⟨0, by omega⟩ graph = false := by decide +kernel
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graph := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)

theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  have ng : nrm true graph = graph := by
    change (if true && bit ⟨0, by omega⟩ graph then neg graph else graph) = graph
    rw [graph_0]
    rfl
  rw [ng] at out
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

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stop_T L) :
    ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

open PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [15, 0]⟩, ⟨.and, [16, 11]⟩, ⟨.and, [17, 14]⟩], 18⟩

theorem witnessMono : Monotone2 tableWitness := by
  simp [Monotone2, tableWitness]

set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 7 → Bool, tableWitness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem mainProof (s : ℕ) (h : HasCircuitSize 7 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  by_cases h0 : C.gates.countP isNot = 0
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := legal g hg
    refine ⟨?_, hlen⟩
    have hng : isNot g = false := by
      cases h' : isNot g
      · rfl
      · have : 0 < C.gates.countP isNot := List.countP_pos_iff.mpr ⟨g, hg, h'⟩
        omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · simp [isNot, h3] at hng
  · have hpart := countP_part isNot C.gates
    obtain ⟨k, hk, run⟩ := physical_true C legal correct
    have hge : 11 ≤ k := by
      by_contra hlt
      exact excludes (u:=true) (L:=11) stop_L k (by omega) run
    have hsz : tableWitness.size ≤ s := by
      have hlen : tableWitness.size = 12 := rfl
      have hcsz : C.size = C.gates.length := rfl
      omega
    exact ⟨tableWitness, witnessMono, hsz, witnessEval⟩

end PEqualNP.Outside.L_meta_114709

theorem PEqualNP.Outside.L_meta_114709 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926801104881126576596379483540291584 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926801104881126576596379483540291584 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) :=
  PEqualNP.Outside.L_meta_114709.mainProof
