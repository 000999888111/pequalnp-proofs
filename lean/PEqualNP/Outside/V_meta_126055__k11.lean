import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126055__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaacc
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x30300c0c30300c0c30300c0c30300c0c30300c0c30300c0c30300c0c30300c0c
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0xaaaaccccaaaaccccaaaaccccaaaaccccaaaaccccaaaaccccaaaaccccaaaacccc
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x2a0c2a0c2a0c2a0c2a0c2a0c2a0c2a0c2a0c2a0c2a0c2a0c2a0c2a0c2a0c2a0c
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x3a3a0c0c3a3a0c0c3a3a0c0c3a3a0c0c3a3a0c0c3a3a0c0c3a3a0c0c3a3a0c0c
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaaaaaaccaaaaaaccaaaaaaccaaaaaaccaaaaaaccaaaaaaccaaaaaaccaaaaaacc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x3030000c3030000c3030000c3030000c3030000c3030000c3030000c3030000c
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x3a3a2a0c3a3a2a0c3a3a2a0c3a3a2a0c3a3a2a0c3a3a2a0c3a3a2a0c3a3a2a0c
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x323222003a3a2a0c323222003a3a2a0c323222003a3a2a0c323222003a3a2a0c
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (10, 2), (8, 9), (10, 11)]
def r1sG : List Nat := [0, 1, 1, 10, 8, 10]
def r2sG : List Nat := [2, 3, 9, 2, 9, 11]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11038233854466]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (18, 2), (4, 20), (16, 20), (22, 20)]
def r1sG : List Nat := [0, 6, 18, 4, 16, 22]
def r2sG : List Nat := [2, 2, 2, 20, 20, 20]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24284114321922]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd16e99301ebf1bc1155a570a
  | 4, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x110011a000a154000220022050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x270d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19ab4995
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38e381c7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_22 == dom_22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 5 := S_22.noCircuit

def isoMv_19 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_19 : Lower dom_19 roots_19 goal_19 4 :=
  lower_iso isoMv_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (6, 2), (10, 2), (7, 3), (5, 13), (8, 9), (10, 11), (15, 11), (12, 13), (15, 13)]
def r1sG : List Nat := [0, 1, 1, 6, 10, 7, 5, 8, 10, 15, 12, 15]
def r2sG : List Nat := [2, 3, 9, 2, 2, 3, 13, 9, 11, 11, 13, 13]
def mpG : Nat := 0xfff
def pool6G : List Nat := [16557350715906]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 34
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffb2bb38fd8d7772fbd1dfe5f9c4dd13f320d3caec162ad3dd52f27ed5ebc126ca7ea1d2bc6f09b9bc66d40bbbc896f8b5a48316b1703b09a0fae5aa9c77ee499a070b5194c51dbf8451450380d7527a7b9564e872589be95a09177659359c2e5928e31249b13a9a46a4896c43041f4131872cc627969dfb1f38441618e2740f16bd3049088a9733
  | 5, 0 => 0xfd8d7772ef2c2d88db2daeb8d5ebc126cb5d2961c43dd8e2b37f3f5061952de65a09177657e3d3b040208292366ccbf5365e6ce42515589322bb940816bd3049129291b90c3cc1b207006be5
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500ffaaaa00aaaaf0f0ccccaaff00ff
  | 0, 1 => 0xffcc0f0ff3f33333fff0c0c05555ff00
  | 0, 2 => 0xeeee888855ffcc000c0cff88aaa0aa88
  | 0, 3 => 0xfafafcfcee00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7a14444118e440d2c412880440c4544092e44288c440c4144348c458c45440949440c47430c454188a04188804188204
  | 4, 0, 1 => 0x18a8541e044440ef6440c554408ae440c49478e84440893419180490c44440945440c51443444440c504111c04189204
  | 4, 0, 2 => 0x40cac440c8c4
  | 5, 0, 0 => 0x20624a2062259503110aa04094447a06222810311500818888818889540c4462ad0311151a1888a81dc44500c440219031115031100a8c8c445
  | 5, 0, 1 => 0x1032311031508a04088e4
  | 6, 0, 0 => 0x40c444
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x590ff6a00a66e68b38a6f06f
  | 0, 1 => 0xfb8197eef4c7ff8a28599f90
  | 0, 2 => 0xb7ea205ffb10110fb0a60a20
  | 0, 3 => 0xe6ef78b10
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe6fc4fe6c4033bfff03b
  | 0, 1 => 0xfff3bfcc4cc4fc4000019fc4
  | 0, 2 => 0xfff32203b30033bfe6fc4fe6
  | 0, 3 => 0xfe6f7bfc4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xebcf1a94db2daeb8d03b50f2b3874308b37f3f5075b61a7c6754e7bd57e3d3b0563491325121868129bc8302
  | 5, 0 => 0x9a7ddb1072cf6ba82c89b5bf0fdaabe9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 17), (6, 2), (18, 2), (7, 3), (4, 20), (5, 21), (16, 17), (16, 20), (18, 19), (23, 19), (22, 20), (23, 21)]
def r1sG : List Nat := [0, 1, 1, 6, 18, 7, 4, 5, 16, 16, 18, 23, 22, 23]
def r2sG : List Nat := [2, 3, 17, 2, 2, 3, 20, 21, 17, 20, 19, 19, 20, 21]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [25387937694210]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 10
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xca375f43a041c7ff8c38632f785844d077a664ed65bf82004ba2125c319304d2160259fc13e0678d
  | 5, 0 => 0xdbf58b33d0b7ba92bf0ce86ebe8db99aa7c90e059b50d43d8a1670c06de027f764332150435130c2
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc0000330033f000f0aa00ffcc00ccaa00aa0f000f0000ff
  | 0, 1 => 0xff00f0fc00fc050005ff0000fa0000fa00faff00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb9564b53c4b5344b2614ba5349530485724526045340432104
  | 5, 0, 0 => 0xb9534eb5325b53725bd53250b5264b532650b3214b532058b5325053204
  | 6, 0, 0 => 0xb5324
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0403c7e3a28eff0e28a61c5c0ef
  | 0, 1 => 0x3ff8f3e0711fc43800e3bbf38
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30033c4cb02dbf30eeda634fc03b
  | 0, 1 => 0x3fc4fbec019ff13fc4ff9bfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 15
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb95ffa1e89b402ed7d361aab98739f5ac84c1fea6bd5b5e7638776c6784440e600ddce45ebf1d745885da27425b3f9f28da990517eb013411c09a29
  | 5, 0 => 0xfe4b2921e75ece4ec2772336b98739f5b9049c2f9907ccfb89d416e187f6a35c71cc08d46874ab80521f5dd5155da4021475c3a9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210061000001a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x248532ca448
  | 5, 0 => 0x492426490c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 1, 9)] (by decide +kernel) (by decide +kernel) low_19

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (10, 2), (18, 2), (4, 20), (12, 28), (16, 20), (22, 20), (24, 28), (30, 28)]
def r1sG : List Nat := [0, 6, 10, 18, 4, 12, 16, 22, 24, 30]
def r2sG : List Nat := [2, 2, 2, 2, 20, 28, 20, 20, 28, 28]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 4
  | 4 => 18
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xab77a986a6cf612e49853e960a672958
  | 4, 0 => 0xf48b5baedef16efbd9899ccfb32cb90eaffaec99ad08fd04627ac9aa538e19853f38351638aa8b4138a9018d24531d1e1cd96c1912fee7350db698ce0509b91903f3aa1e03cd2636
  | 5, 0 => 0xe7827bf7e374b20ec84f0f71aeb30c786cb956a5586372364f93a7ba360efcfa268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa0aaa151500002aaa8000545454548880888155551102828282844444444
  | 0, 1 => 0xaa22aa2200140016aaaa222550055008888000155115402aaaaaa850500000
  | 0, 2 => 0xaaaaa0a1555554022222200555055002222222351514140282828280005555
  | 0, 3 => 0x40404040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4a0067300ca41988203
  | 4, 0, 0 => 0x29d004b141144942042841542d020429c3346067042b240429c11460230461820429c8042bc2042840e46b02b42a8204
  | 4, 0, 1 => 0x2bc334bb1004
  | 5, 0, 0 => 0x5604135b95810280ac0cd0ac0822a029c204030208215814014ac0830ad2b0205
  | 6, 0, 0 => 0x2b0204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xeda88f22bea1bceaca8e
  | 0, 1 => 0xdd449f3b24a23acffa80
  | 0, 2 => 0xfebeca33a45c6ba53437
  | 0, 3 => 0x282
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3f0fc3ff003f0fc00f
  | 0, 1 => 0xfc00ffff2000320fc3f0
  | 0, 2 => 0xfc3f0003f0fc3f003c0f
  | 0, 3 => 0x0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x972720b2
  | 4, 0 => 0xee481e19e17a4c91d3935756a21bc4597e5c80de63a7ba1b42a0bc1e329236f6
  | 5, 0 => 0xecbe9476e17a4c918f1068275afd4e8e571d9d083c68d64536e74ff507735b39
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100a1000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x8854
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (1, 17), (6, 2), (10, 2), (18, 2), (7, 3), (4, 20), (5, 13), (5, 21), (8, 9), (10, 11), (15, 11), (12, 13), (12, 28), (15, 13), (16, 17), (16, 20), (18, 19), (23, 19), (22, 20), (23, 21), (24, 25), (24, 28), (26, 27), (31, 27), (30, 28), (31, 29)]
def r1sG : List Nat := [0, 1, 1, 1, 6, 10, 18, 7, 4, 5, 5, 8, 10, 15, 12, 12, 15, 16, 16, 18, 23, 22, 23, 24, 24, 26, 31, 30, 31]
def r2sG : List Nat := [2, 3, 9, 17, 2, 2, 2, 3, 20, 13, 21, 9, 11, 11, 13, 28, 13, 17, 20, 19, 19, 20, 21, 25, 28, 27, 27, 28, 29]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 86
  | 5 => 568
  | 6 => 949
  | 7 => 270
  | 8 => 20
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbf7cb546bd7e48fdbd599cfebb652697bb0e910db502cc9ab410aa6fae0c3c2dadc205c2ab83740da92685c8a64318daa41741799da372889a1ce41899caa4ac995f61a597e041129511b8408adcff9e8ab7bd2d896535f2872d18c28533efa47b5cd00774f40d9472ec1d876916605062973dd8608bae255433a1ee51b0080d5127bc634f8b45b04ed05a8d4ce5f6f34caddc914b65874549388ddc492635d641df5fcb3c681aff3be40f1e3a10215338e129ed34805f7e2fef6ce22b5172312a175fd6232e82fc210fb5c81ed8fe031d8927581ca9efe81a0da832180e962615d6b9d915d168c9134078ff0bd59ed70608db2c05a188f5044d78ed02bccdbb
  | 4, 1 => 0xfae9ad91f78874adf4942fa3f130aebeef15d734eec6225dee1afb33edddc430ec042c54ebe0c3fee68a0423e51ad335e4f9de8ae30375b3e2d02644ddf73c25d3deb3e4d05dc81fd02e39c3c8157775c7a5c1f2c79f833a
  | 5, 0 => 0x19d16c1c18dc8356188ba610186343501822217f177cc1a81746e108173f9f86170044ca16d89d5615c083691532ea7614d2f54014a69ca513ff38a713e00a6213db9d6b13b2056312ee72f211610f3910a5eeba10a0d0501073c02c1068a6ce103d93ce0fcb99e10fbe85a90f62f8d50ee9ff420eac3e2f0e62fb990d8db9000d44f9f00cee3d720c877bd20c6bbb550bdb1cbd0b7b404f0b08cf520a55d25709d92e8409a6e4c909951314097758ed0954ddba08c8060d07c42361068127ca06061d7f05d140a2055f11dd055dea8504fc324a044269cd03e2d9b603d8b12803c652850371b5ab030741d602b277ef022d914a01f1c8fc00aa2b0e000f134a
  | 5, 1 => 0x3778b84637758bfe37284ac13681e9be365573aa35ebcfc333ef2d07334854273347c88732d65005328efd31320a72773108771830a004232f6e70312ec823122e2326252defd3a12db9676b2c8979802c866fd52c1ecc392c02e89c2b7f3b162b6dcd712b41e812297b6a7f2958c06e28aa682128a52ac728719f3a2845a22b282284a727f938a127bf1eb026f0bbe426e215c1267f7f7e265ddbd7262cc46e25cdf7d4251543f624d1bf5524a8d9db24a7497d24511771244260d4242ecdbc22b3f442223e53bb21d756de21928606213f8df92048fdb9203f54861fb7bf781f6129ee1f08452c1ebde89d1d2654551d21f03a1bcbec2c1b8081521b6a66aa
  | 5, 2 => 0x54dc7fe052bb87c152588fef5246b94b514dfe405111bb8450f8a1925056c5354fc7e1b54f8e14a64e4b190f4e05f48c4dbc8f094d7d85f44c83fb9a4bf54c2b4b50ad994af433504aaf11ca4a9f11594a797f1a4a0d8c9d4a06a27f47c46cc847700e6146c4f5e946336c08459faa6b4583e9ee454af111454619b14382a70742160b5f4194ff274072ca31402f025f402bdde1400dfeab400ad2203fb821433f440a163ef857353ebb35133dc699f73da161773d4e10283d2373d53d0d603b3ca0cbd53c5b39773c1f706f3b125d073af740333ae367bb3a53bac03a24258439f354ee39dccaf939874fe339757da9393665e138145330380f043e37f3c486
  | 5, 3 => 0x738d6836736be959735c96f97299fe6f72907004719feda2718aee4771249000710ce091710075e970f1d37f705f695e702837b86fc485de6deb0a5b6c90241c6a6bc15b6a5b740d693e3c6468c0def2687537226825398f6823b5bb6814416f674a22f966b7202166a47dde666a30166619bdbc65b0f65a6569cea765036800633f1149632adc6c62c63aa3627d127562770bc762412b2760ea898e602d34955f5a4d3f5f2b89015e4d46ba5e4b21e35e407e805e2782f05cd64ed65c9059855c4d161d5c48ee1e5c0090cf5add450159ce6dbc59bc541e596e46c35934e5e158cfee11589a74a958795887580ab8e457db00ee572d0c9756f46307565d474c
  | 5, 4 => 0x929cf22f92793585926afaee91c261e4918688789161d164912b16cf9108c70a90453b30901ec0158f1ba4928f0654728ee7838f8e7f07338d8293ec8c651cb88b58921f8afba92e8ae3778d8a3e54358a0734fb89f2a15489ccb1c8896ef3ce8890e8ff876c3740870ec8a986ccc36686ba9cf4869a9eed84c4214584b029ac8411a06a83d8b65f836a213482b02487829cf6a68228e4db81bb9fae81b88751815a6e8d80ff756f8082b67d806ecbd07f7d5bb77e2cddcf7e0bb8d27d50e6be7d385bc17c18fe157bfc0f607b5f1de07b28abd57a3dd2e87a1bdef5799f344678f4534b785c38af77d3c1cd77a1e62b779311e0773f478676c9f01274d8816e
  | 5, 5 => 0xabe76d8dabc92f36ab98cc8cab86278eab652502ab3b1dc5a9eb471aa9bedd14a9a23ed3a8b02aa2a8916f12a8362507a7b418d5a78fb4fba75ef688a6d4b09da6d3b7ada631f8aca6272335a559ac9ea53ea318a4b4aea1a4aa6d7da4a43940a4208568a358af0ba34767d9a3231c5ba315c391a222a32ba1fbc30ba1cfd49ea18e8950a14f8280a036a7ff9f651ee69ea181da9de374c49dade8729d33c2ce9d02f0129ca671259c430b059bfed33c9bb599879b9964139b48673a9abfa8a099ed691f996d06a697f67f0096c3d9389686427496703738965e3ef095ee7d6f95e4c05495b6fd7c956544b695635dac954a69169511b840944fdd2692ac422a
  | 5, 6 => 0xcab26786ca763ef9ca32cbefc99d7581c8ae35b2c851a1e1c7d96873c7a7dfa5c6b790c5c6724115c603d213c5d97d67c5c1e245c54349afc4c1c407c368b545c2f2e811c25c697fc20b6fb5c1f3f353c1e7d9a5c152750bbfd2cb8dbeff8a2abec35afdbe0aec90bdaad25dbd8aba23bcdf83bcbbe8ae8abba2e4c9bb63cd01bb366d21bb20a908bb086822ba738a98b9ac5d29b8b771f8b8af50deb7ce1859b7450c68b6d2a38fb6b95b94b602a0eeb4b60512b4280c8ab3ddde91b33998dfb3321d2eb2b11798b0ebf066b0bc1d0cb0ab4079b04f4ae7afe6ce8baebf74b5ae811166ae3b7dc9ae3a9349ae16347aadc7f6aead861d21ad71d58aad1621a9
  | 5, 7 => 0xe8cbc8ede7aff1b3e68a0423e5ad6609e4a472e7e49e5627e47f23d0e3db441ce33c6787e3383a9ee2a0a2b0e29c3e95e13a8640e0675182e064739ce01f0539dfc4e8f7df6ab5efdf559350df4a2745dd8aea58dd89dc25dd88e481dcc0f155dcba5466dca854d0dbcb4907db9eadebdb59c1c8da9eb6e6d9acff5ed9759cb4d94ed698d92c53bed8acd3c0d8923106d7b31797d78eecfed788a1b7d6b4e9b0d5fdb46ad4cdc820d4c6fbe7d37e02f7d3767199d333eb91d2c01124d1e56d79d14344a6d1250926d0e027b0d03caf21cffb8d86cfe4c6c9cf7dfbd2ce8ce90cce50ccfccd68f931ccfee72acc85ce39cbfcc8b6cbd7abfbcbcda022cbaf6331
  | 5, 8 => 0xfffb7dbbfff0d768ff7e4ddeff3db4c2fef7c408fedb95edfead8d9dfdb3aa0bfd7adeb8fd4ff497fce77b3cfb64f3ecfb15d22bfae03559fa899fcffa6aa3a4f8ab5230f89a558ef8106bc8f70e2a80f708a1fef68d1205f66f4baff5a65aadf54ae1f3f49c88f2f41f20acf418e50af3d870d4f38bb931f20ac975f1600116efdba581ef1bc730ef1acf87ef0a560eeed30ec9ee3a5497ee0ebbe2edbff086ed8237eaecf60d2aeccd28b1ec9c7c70ebf9cdd9ebe599dcebcf9c0eeb55df6beb1f6595eadfb7dceab62c87eab2da90e9cb65cce9b2644be9677980e8fefd24
  | 6, 0 => 0x10f82fb010e9d43d10be5368108c470f104bb8b9103ad62110291681100b28751004c5e90f14f6730f0bfb1b0f0ac4260e1175f50df4d7b40ddb4a700d7cdf9a0cfd5be00c5fb18f0c57b3560c0c30e30ae759fb0ae321810addd8b70abeaa720a2eeead0a06781409f7608009c96b1c09c259b109b3068009b26f1e098d674e0976a6d008fbd6240890cd08086a275f0832679e082f08e2079a00ba07685c72074d60e106ea866e067813d8063becaa063034fb05bfe30f0517f4bd0513946504be587104987103046c59100414d78d040405ed0364a72a03600225035f4dfa02f920e9029aafff0106501600bec49800b2a15900ab10a40080bcb5005db616
  | 6, 1 => 0x1f4e17091f33bf081f234ecb1e989f6f1e6103d21e33f1491e14c3041dedd7871d8a038e1d85073f1d6c0d851d010e751ca75af21ca642361c7fa9d61c57d3141c4e1fac1c37d7fb1b8933b41b4de6391b49a3511b0ec2551ae126f51a017b3719dd33541949af1519142d20189066991880f02417f89e0017c271a217ad32821791d0991743637d17279dc916e92c2c16a073f71654c116163424e815fd83de15e7d96d15d1139015cb88a215b4877f15ad770415982d791575c387156782c214e32b0914731b461469b9c61434b78c13f0992913db9d6b1359a39413511d9b12ffbc4a12fcbeaf128d2c2a1286439112516a5e11f3001b11b0f68811929912
  | 6, 2 => 0x32559be5324f4c7a3235091b31eaf02731e8e3c131d5e043316af6633140830c3116ce633100485330db0fd83093e073306ec124303f5ea42fd5c2682f9634912f7e16752f43fc842e440af22e2fcfe22db1a2422d5907342d4a72622d2a35522ccea50d2c9a21ca2bc73ea82ba71cdc2b64e8492a7db65b2a3ce46229c3318f29b82ef52995e29028ae69ed28a52ac7284e3f0727f03fed267c5f2426468c34264626ab25a782f024d6feba2460e8412451b5e92437f0f02404385c2401b1b123a1d14b2331165a22f10c1322c05eb222b77649224c6d81221a68b121ed36e9216c555f20efd0ef20ade5f0204e41f820121d5f1fe940211f8726571f710856
  | 6, 3 => 0x40fdbf6140b22f5340a33cfc408a2c4c40808b0b4039fc4c3fe00d1e3fbe96a43f63e2d23eb4bd733e8876823e546a2a3dad1d9b3da0d34f3d867f143d4e10283d1eaeed3d0d603b3c6289fe3c15c8033b6c13dc3b6583fa3b1c905e3b0cbf523a78af4c3a78543c3a6d9e1c3a3ad1313a3a53b339ec605839da604c39a56de9395e67b739398c84391cb616388d54ec38386ec03824e1f738114aad377f2b04377b388b3758a0b8371ea65236872eec364af2613649594935f3e15035c68cc735a803f935a286133574b175352f2a30352342d834d8e965346b23da343df2123427ef62341abc95341797b43387c6703343e39a32e9ee313287c0293281529b
  | 6, 4 => 0x544e0402544b01635436e8145410f91353fd9cbd53f9558e53cf60ba53bd633d538d03785382dcac52f9d6eb52b9fb644fb8a2904f57f8974ee958f44eb239ba4e9961634df8d8cb4d9995594d67988a4d2fc3374d08c7c24cceb44f4c71d22d4c34eb4f4c2ed2744c0581404ba55ac34b61a9ec4af656f14a0feb7e49f33c6049ecd9e549a95be1489bad8a488542c2485001e447f930a847edaae447d507334782c8ca473cff174729a48e470d064d466d2e50458810cd45705cb8456d0ba04535ec66452bf8d5452392f244648fab43e2d21143a72c2a4371aa2f433e567242f19a6e42da884a42a595e742973adb424b88f141d89894411f0aa0410bb958
  | 6, 5 => 0x66d4d2f8667f883f666290b4660e1e666601b23b65cfffb765b1089e65b0f65a65aa3b366525e0c6644cce1764153759640d5d3f63f10cc0639fdcc262d40d9262b6f13062ae1129628c68fb623f718661534b90613a141d612fe7e261291ba96102f4e360439dfb603fd9005fecd8325febbbc15fd924e85fa419185f25078f5ef01b2a5eb1ea6b5e7940db5dd9c54d5db722105d4222545d0363f15c4cd6fd5a6ef1c65a507e4459f6b9fb59cae207596861d959300b6558f7335c58ef21d3588eb700586185385850561d580fb533577b86cb5731a6be56d4b56b56bd89a055dd411155b299f7555f6b0d554c01e755416cdd551f1e9054a1f24e5461d1ea
  | 6, 6 => 0x790fcc1b78d526dc789ae2c1788a49387801015777ccec0c775e66f3774963b277423cb0770aa11376fde26375c9994275b3601675746e5875611ce674902caf73549a7f72b31aef72909429727696507253fb507234ab517204dca971f09f2f7140d653710075e970e765b670dd6c9770bc92a170b5c16e7090d02c6f9e87496f20099f6efe5e576ef109eb6e3b71716dfd2ce96dd999856dccef076d9ec6196d6ae2636d45ecdd6cdb4d8a6cbf40b06bac47076b4d37b46b36c96b69fbe99b69c608fb6978f2886955723c693cc1b3693aca8968d4455768ae632a68753722686f676267d0738f67b4616767b21269679d2b4c6743729b673ac15666f5d4c3
  | 6, 7 => 0x8d20e45a8d17cf028ce78f538cd1af488cb4ff0c8c5d9d7d8b967e3e8b2aefdc8a31b18c8a2ba6e88a21edbc89b2145989360db789245836891b936288b7257f8854580f8803ed918767514e875dd35786ccc3668681984f8626eb7586202099855da74385268809851dafd98503d61884728b8a82b2d6b182ad89a9827ee24d82087a6f81c2b0bc81ab3e8c8161e53681549f8a8118530b80fea8b480e5d50b8099dd2e7fedd8f37ec4255a7e6883b67e006d167dc220d87d674b5a7cf4a2847c1d87db7c0e738a7be04e037bda91267ba62d657b7cef497b4ee99d7b352e8b7b268c217af0c72d7a776b9d79d9cce8797b96b679582cec79258e217924cb76
  | 6, 8 => 0x9d3ca2d59d02f0129c9fb3909c8c6f529c4c4a2b9c00d9599bac9a199b82d9509b5c9c6e9ab69df19a46519499efd8c2995bcc9499505d3498e3998d98b3bfd598aff4a397ca19049794a00a976aef149745414396e9d2bd96b4274f96a0826695e579eb95b6fd7c95685e6395646979950771c094cc472194696109943bed9d93ebecea93de5da893db43a493a55ab3939e2182939c72a99387205f93173b5d92e46e7292e3478c92d1c9159280870292685561924fe664923bd70692322d099227074a91c33209918c12cf911a8a3a9073b054906ac0ad9028a5d08fc598fb8fbc1fb38f4c091c8ef56faa8ef115148e4314e28e3f7ac88db51b7c8d90fbd8
  | 6, 9 => 0xb3b6144eb30876f8b301c310b2bffb99b27d65efb23dbcbab2150d31b143bae8b10af99db109693fb0b33733b05d3702afaef8bcaf621250af41ccafaed8f1e2ae4f56abadf59f28ad8eaf9eacba9654ac2f4b51abb03f0aaad15876aa9aa165aa187b12a9ca1ae7a9840ffca8363514a7e2a114a7d71f74a7ca9076a7b89cd3a742fea4a6857731a6338bdea6319f7ca62f18d1a625a067a5ed2dd2a57d1fdca5764ce2a54d59c5a4e4dd69a4ce50bca4c56312a46ef862a44ef804a3a1bf48a3368cc4a2a221aea23f864ca222a32ba1866b73a1760cb6a0a49776a093d00b9fed01919fc9c08b9f97b6d89f4ebd9a9ec269cf9d59bf379d560f339d492147
  | 6, 10 => 0xc305114ec2e40980c2df9673c2adf22bc2a448f8c23c86cfc1d7ff42c15dd4f2c157ddf6c1339613c10578c8c0ff7e30c0b5dda2c0a011d4c02a3127bfb60a7abfb5baf2bfa6035cbf8e2810bf0c2df5beb7bba7bea0830dbe94372fbe578163be1a19c4be04fe4bbdbe2cbebd983225bc3ae2e6bb7fb67bbb7d8dedbb36063cbb20a908bb11735ebaa3ba97ba561f09ba240f09ba1b872db9e3b15eb9c3fe32b9b88c03b900fda0b8d6325ab8b156fbb87fb2b3b84036fcb8064da0b7c8edd9b7c7080bb7310097b6cc30d1b6bbcb3fb644fed4b6330e3eb5c05b9db5bf711db5bae030b54b3a73b526a223b4eee7b7b484a469b4830305b456dbe7b3d90978
  | 6, 11 => 0xd2ccdcd4d201ca2dd1e609b0d1cf2b62d16ada60d0ee497bd0aa9e98d058c2fdd054523ad0331386cf462603cf2cbd79cf263b87ce5cfd57ce3c6e99ce0cd204ce0b1b63cdf71ee9cdd2c1e3cdc2b693cd703d80cd39c9f0cd0485f0cc912221cc84d29acc74ca32cc46a1dbcb3a316acb269c0bcb1d54d5cb025c17cafd9891ca877919ca60e90cca5e864fc9ea7394c99102f7c982ef46c93a6d6dc9192637c8bcfecec891d097c8819031c803a936c79b7cfbc79aa72cc79a72c0c76d40f8c757a961c73fa2e0c6e74602c6178718c611f8f9c5d79d6bc5cc6c5ac59885a3c5876883c56b25c3c50f97f7c50a7bcac4b76331c3bac07ac3a4826bc3646e49
  | 6, 12 => 0xe46cd8a6e445cf29e42cfe3fe41b01e5e40a1b75e330a9abe2c2769be29c3e95e290d253e272f31de21922e1e1fb1143e11d824ae07318d5dfdd9d34df8ed17fded58dc3de6f5347dddd91abdd53f4e8dcf9c580dce55545dcd8aac7dc59aa6ddc4bd9bbdbcafc70db7cf637db59c1c8db591624db1c88f3daad38d1da7947a2da58f374da483e24da3d91d6d9dcb49bd96e14f8d9076792d8c8227ad898c7efd8650584d80a6b6cd7e00117d73cbfc6d71220f7d70ce76dd6ec9750d6ba86dbd68e697bd6614fe0d61998cdd60b7ba3d5e24e13d572e585d54e1fabd4af69f3d4842e67d4698a68d42904acd3d22e23d3afd9f1d378bab7d33820add33203ed
  | 6, 13 => 0xf050a6c1efa664a3efa62eabef36106eef08b4aaeedc8d8ceed92b89eed30ec9eea34ae9ee63690cee1bf339ee177980ee154bdbedb5a20bed3243dded079d84ec8f5457ec73071aec6a236fec2950bbebf9cdd9ebbed021ebbaf26aeb959488eb633606eaec09c3eaeab69eeae98318eadbca4aea94b931e99f47b0e96583b3e951663ae93ffdfbe93c3838e939ebd6e91d4d95e916f7eae9148542e8df24a4e8d24311e8756d5fe7bfa2fae7a1aea2e749c6cbe731a007e6da054ae6cc2112e6ba4591e6ad33c8e6a6de37e66fe3d7e65eb8bde60b2032e5ca819be5c16c43e5570a1be5320dd3e50174b2e4f7360ee4e4698be4db7849e4c86da3e4c3a4fa
  | 6, 14 => 0xffce091bff95499cfef4b794febade98fe930854fe8d7fd2fd6f0053fd3b71c7fcbc5b63fc2f5a6ffbc0baccfb5d4ea8faff691bfab3b63afa3008b4fa2f0ec9fa1fa9f7fa105e23f93d6d4cf8a656a9f84ae810f843de63f7c91738f7c2e13ff6bd93cff6ab19b3f670a082f61a527ef6056820f5b7e534f58640ecf52bdc59f517a149f499cb45f4621271f449afd7f43243c9f3853533f36e3d73f36a77b0f368703bf333b5c6f3069da0f2662692f26495b0f23b0a5bf217995cf2132860f201fd3ff1664e3df1499f1ff12d7115f0985d58
  | 7, 0 => 0x431efabb431deb0141fd8d204188c1e5411917063f63e2d23e9fdc7c3e4f75373c148c763a0a7b0a38df2825377f2b04372727c732ab719231c1c2363161aefe30b117c62eb518e42d2c60c42c4f21532bf9d69a2b7ff88c2b24899129bbdef929014be2289999ce27bebc3027b9bfe126b4627825bdec56251e67732515df97242c38c62429127222fed1a021c6893b200041441fe940211fc249c41e69702e1e2551cb1c27b8bd1b578f6c1b2ce8521ad5fb6f19d648321949af151843313c162c98381463a74f13d00c0b13c9711013622b70117fcf9b1070a54c0fb522fd0b13579c0ae759fb07d6cfc00755e2560752e6ef042f0bce00f24c7100dfd255
  | 7, 1 => 0x7cb1f2f17cab4ef27b352e8b7ac588ce799176c177f7b44a77a09d667529471774efc0377308fdf9712a8d6570b86cf86f92c96d6efe5e576da1c3b66b37ad856a3fb16d6a2a83696955366068adf97d66bb1336655ea321636bbcda62c36fa262446dd561b03f6d6011f9b35f9423af5f247df25e59933f5e2e0e305dd68d6a5cc2a3575c5b1f095bd2e1d65b21c40c599be9b258e6f25c579c512c57647bd9573d8064564c935655e50f08551e732d53b9c92352b9fb645171b7b94f96a2a94f6aa5084f6731104ea7eb694e9ea6914c17dab44ad7f59e47e1d63d47dfadaf4782c8ca46261df444a256be4490575344686d624428d30543e767d243932059
  | 7, 2 => 0xb209a2b2b1ed5575b1734439b1391e7cb066581eb063d173af19960baeadce76ae64744fae36bc5dae051815ab856e8da9e72701a468a341a4249164a385b72da25fa3a0a252f922a1cb2f68a1454acba0d53b08a096d74e9fd341cf9ee863539ea754479e973ce39e13164a9dbf89be9d5a4f729d4bf3ff9c66e5ab9bc0cb71992a284c990f53ed981c81d1974979bd966897d695d2cc119515d9ac92b4184b925b8bc491863ebb90a071368fe463b18f5b40ab8efce0908d14c11b8ce78f538c7d293d8bf7695e887f5fa9886ab2df85d40fba858d3dba8508766b840e858a8215fd6d8140b06480f7dc4880c5dacf80abcf997f95d5887f5dffb97d809bfb
  | 7, 3 => 0xf53a7fdff51082ecf414322bf0c4dbcff0bec9aaef362d54ef1030ebeea19148ee32119cec4ef7f4ec4ddb83eb523aecea15b027e95dcf15e7c60b1de5514195e214b9b9e201eb39e05b7550ddad7359dc1ac252d96ae784d8d3f1efd8077a85d44fcaa6d38bc450d36f260fd1e36423d1cf2b62d160a645d100744acf3ca80ccf07b5a9ce7fd506ce6c23d6cd96d6cdcd39c9f0cd144f15cce2aacdcb3a316acaea9644ca575ac7c9ea7394c7c55438c3e14ac6c228986bc13b0927c079b776c0049087beb7bba7bd3d2f9abc666fa9bc37e22abaa62ab4ba91efa4b9e3b15eb9ac9224b7eab974b7e418d8b6945b02b64ae254b4b05ec9b4ae3198b2250ec3
  | 7, 4 => 0xfed8b612fe96cb13fe66fc6bfda2f615fd9f3052fa9d9133f96e2178f93d6d4cf7af5776f7914169f75132b1f65e095df62828bdf5ee16f0
  | 8, 0 => 0xea902df2e39fa026c66c9accc3e14ac6b98e8086b41bdfa3aacb8ff0a78f0814974979bd92b4184b7f5dffb9599be9b2564c93562c356191258c480e1f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0c0c00000003ffefeee00ccccccccffff0000f0f0f0f0cccccc33aaaaaaaa
  | 0, 1 => 0xaaaaaa00333333ffaaaaaaffffffffcccccccc00ffffff005555555533333333
  | 0, 2 => 0xffffaf00f0f0a0a0050505050f0f3f3f0f0f0f0ff0f0e0e0eeeeee00ffffcccc
  | 0, 3 => 0xffffffc005051515ff00ff00c3c3c3c30000fffff0f0f00fffffee00fafaeaea
  | 0, 4 => 0x55555500fafaeac0ffff0f00fafaea00ffffccc0aaaaaaa0000000ffffffffc8
  | 0, 5 => 0x3c3c3c3cccccccc0ffffcc0000ff00ffeeeeeeeec8c8c8c8aaaaaa88fafafafa
  | 0, 6 => 0xf0f0c0fffffffff0000011ff000050ffc0c0c0ccaaaaaacc333333ccaaaaaa80
  | 0, 7 => 0x3333ffc0ffc0eaeaeaeaffff0f0f0f0f0f00fafaaa00ccccccffffffc0c0
  | 0, 8 => 0xfff0fff00000000fffff0c0cffffaaaaccccddddf3f3f3f3cfcfcfcfc0c0c0ff
  | 0, 9 => 0x330033ffffff11f0f0f0f3ffff00ccfcfcfcf0c0c0c0c003030303fafafaaa
  | 0, 10 => 0xffffeaeaee00ee00ffff00f0ffffc8c8ffc8ffc8f0f0f3f3fcfcfcfc33333300
  | 0, 11 => 0xaaaaaafaeaeaea00ccccc0c0ffccff883333222230303030cccccc88fe00fe00
  | 0, 12 => 0xf0f0f000ffffff330f0f0c0c111111110f0f0e0eccc0ccc03f3f0000cfcfcfcc
  | 0, 13 => 0xe0e0e0e0aa0aaa0affccaa88f0f0f0c02a2a2a2affccffcc00003f3f33337777
  | 0, 14 => 0xfafac8c81515151500005555ffff0033ffccffc0ff11ff11fefefe00ffff0505
  | 0, 15 => 0xfff0ffc0ffffccc855555544fefe00003f003f00fffffcfc00370037af00af00
  | 1, 0 => 0xff00ff11aaaaaaeefafafa00ffffeeeecccc8888aaaaaa2232323232003f003f
  | 1, 1 => 0xf0f0f0cfcfcfc00111111fff0c0f0c0f0f0f1f1eaeaeac0ff33ff3355555550
  | 1, 2 => 0x55055505373737373f3f3f3fffff03030000fefeaaaaaabbffff00eeccccc8c8
  | 1, 3 => 0xffffffaa00ee00ee00ff00eeff00ee0000000033fcfcececfffff0f000001111
  | 1, 4 => 0xc0c0c0cf0f0f0fffffffafaffff0101aaaaaaafffaaffaa000000ccff01ff01
  | 1, 5 => 0xccccccfc000000ee00fe00fefefefefe000f000fccc8ccc80000373700330077
  | 1, 6 => 0xeeeeeeaaffccffc8fcfca8a8aaaabbbb0000333f0033003ffffaffc8000000f0
  | 1, 7 => 0x4444fffffefefbfbfbfbfffefffeffff3333aeaeaeaefffcfffcfff3fff3
  | 1, 8 => 0xfac8fac8ff0fff0fff03ff03cccc0c0c00110011f0f03030fffff3f30f0c0f0c
  | 1, 9 => 0xfffffffaff30ff30ffeaffeabbbbbbbbffffbbbbf030f03000000f0f00000303
  | 1, 10 => 0xffbbffbb00000505ffffffeeff05ff05000000550e0e0e0e00000c0cff00ff33
  | 1, 11 => 0xfcfcfcccafafafaf000c000caabbaabbbabababafffafffa0f0f0a0afffffffc
  | 1, 12 => 0xff0cff0c33303330f0f0f5f5ffff303000050005ffeeffee33333030eeeaeeea
  | 1, 13 => 0xffff1111f0f3f0f3cc0ccc0c04040404abababab8c8c8c8cfcfcf8f8ff00ff55
  | 1, 14 => 0xf1f1f1f1eeeeeaeafaeafaeacdcdcdcdb0b0b0b00101010100030003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1d1c001b4031a040041900081340a18070841700081340a16041540a0409144100b0f13412110400410020f0e40a07040d40c070b0040a0709084070400064050204004030201004
  | 4, 0, 1 => 0x1928020840a07042741802042140400142140a260704425040f1341924020442302040f40a07042240a031c00407040d2140a12000840700082142007040041f07040940a07041e4
  | 4, 0, 2 => 0x302003140a0008144031d1c004031d1c09407040b0f41f0704304031d092f428160421410022e0f42d040f1340a240704407040f21410070b0f4031c002c419022b2a40a0704294
  | 4, 0, 3 => 0x2d07040f4381d1c0043707040043607040f40704092140400133540a070f0842d020f0841f07000840400133440302330f40a02041e40302043241902041541702041540a1802084
  | 4, 0, 4 => 0x200083540a24020440711040040a0704304190200084280204354031d3d1c41702000843c040f3b41f07040f41807042140a3a020440a28160840a040f1441002390d40a2602044
  | 4, 0, 5 => 0x100240004020b0f3f4230204304033e1c00412040021410020b294
  | 5, 0, 0 => 0x3e0204091b503020b004f54e030204005100239002150a1007040f5031d4d040050a4c0204005034b02040f5381d4a004950a4448020450347040f1350302040f4650a4504001350a44023d0450a024304005031d4241005
  | 5, 0, 1 => 0x31d511c0050a020700085031d04271350a100409135541d070400503025604155381d023d0855502040021554530204005031d5204095031d51002f50a100200505031d020d085380204092c51f0302040f503020f08215
  | 5, 0, 2 => 0x31d5204005031d60001350302045f215031d025e04510025d002c5035c02000850a0204005b52d02040b0f5000a07000840a0342005a50a10514a005101d0259005580204001b5031d04291350a570204005031d0709085
  | 5, 0, 3 => 0x34767000856603020f085031d04096550a030f08135031d022a6453802040021502160400215383e0200085031d0400635030204620f503530200085440400132150a5107040051d02040961503514a092c5101d020b095
  | 5, 0, 4 => 0x3514a002150a6d02040056a0262001b5031d04091450c44020b005036a020b0950c036c0b0053603040f13503040913215033e02040f50204003f215031d086b135031d3d08135036a02590051d020008695101d0200685
  | 5, 0, 5 => 0x3020b0f0850a7402040050a1002620050c0302590050373020409503720400135031d1807085000a1802044037102040050a7002040050a1d07040f5031d286f0850a036c00085031d6e08135000a0400144031d1604155
  | 5, 0, 6 => 0xa5402040050a7a07040050008132c1b5030204007954c020400215030278000850a10023d045100211040050c03020b095031d3d4a4950a770204005033e00081350a4402040d5031d0204765020400752150a3c040f135
  | 5, 0, 7 => 0x33e4a0049519100204005530204001b536036700085037f02040957e1d02040050342005a2c5031d02047d50a250400135031d07041e57c0256040050302007b0850a2302040050a0400133f50302040006566030200505
  | 5, 0, 8 => 0xa4485020457c0204002c50347020f0850a840283005101d025d095031d2b2a1350a040013755001f07040040a030282085031d1c4a005031d420081503020008805037f07000851d020b003f50a10024a0f5031d0222085
  | 5, 0, 9 => 0xa030204885031d1200085000a07040f4381d0700085106a020b0050351020b0f5038702040050a3c02040951004001321503023d04215033e023d0850a0302048651d0283003f5381d02040950a0207040f50a0302040d5
  | 5, 0, 10 => 0xc10020b0052d0204002150a0304008f5038e02040f50a10070b005030204008d5034767040f5031d022908503478c0008510730204005031d8b04005031d02270850a10020908544280204215031d028a0450389020f085
  | 5, 0, 11 => 0xa036c040f50a1002040d50302042e0f5540204002c54402040d215381d02047650a070400215031104001351d0204009351f44020400544020008215190211040050a1807040050a03020492591030204005101d0290005
  | 5, 0, 12 => 0x19030400135031d514a7650302040f3b5020400801b50a9402040051f03020409503890200505031d07042953603020f085101d0b00135030209082151d0908131b5380204000650a4428041350a100704095101d02000e5
  | 5, 0, 13 => 0xa10022e005031d0476135036a02000e5031d022b9650a3802000850a0216000850a4412040050a440008135031d00954951d025d003f5200302040050a57023d045031d42095a5101d83001350a2d0400135000a2816044
  | 5, 0, 14 => 0xa2802047550a0309081350a10020b0f5022b0400355031d42005a5030262004f536036704225541d022b2a5031d0204975360367040f503780008135030204862150a036c042950302040d215030704092c5036a0b00135
  | 5, 0, 15 => 0x991d07040950a0200087550204002c6950a07040b0053c0204002150a10022a0050a020400985031d6f04155031d0f08135033e0204095381d514a0951d4a00491b50c030b001350a1018070450c0302000e503007b08135
  | 5, 1, 0 => 0x30204009d5039c020008503020b009b51002040d2150a0704003f50a3c0409135441d77020451f1002040051902040064510020008215381d04091351d023d081b50a03040d1350a9a02040050a1d070409584020400215
  | 5, 1, 1 => 0xa0200085b53e0200081b50353022b2a50a034a00495036a02620951f380204095031d041c0059f0a07040050a100204225720204001b50a03026000503280211045231d0204095030400139e5031d04002f5031d6c00085
  | 5, 1, 2 => 0xa41d02040050a1012040050a072b040050a1000081350a10024a0950a03023d08510070400215030211000850a030204a350aa207040050302040fa15541d02040050a840400135380200082c5033e020476503a00204005
  | 5, 1, 3 => 0x31d02820851d020061085000a0704094031d021c0050c2d020b00500031d002f40a1002042950a0302330050a44280208503a602040f50a0207040950a10020427503560008135030908132c50aa5160400519032802045
  | 5, 1, 4 => 0xa02040f3f5383e02040950c030262005381d020430503040f133b5031d0204865031d00086550a2d0200085031d1c00495031d02040d5190302000851d022b2a1b5441d850204500031d1c004030204222150a3802040f5
  | 5, 1, 5 => 0x105c0283005031d180208503040d13215031d0008145030239040d50a03514a0f51d02040969503000813215035c02040050a446c04005031d020876503476704095192b040013584021104005031d4109a75031d0204885
  | 5, 1, 6 => 0x34a00492c50a030422135031d020492503020400a85660302040f5037302000850a10284a005033e514a09503020429215031d04008f5360a0704005101d070b0050a6a07040050353020400503020427215031d0497135
  | 5, 1, 7 => 0x1f570204005236a02040050a034d04005033e0409135101d02040d5000a1807044001704001340a2807040051d070400215101d07830051002040f2150c2d02040050a03022b2a5841902040050a2d07040050a036c04095
  | 5, 1, 8 => 0x1f030204305105c0204005381d0209085036a02aa0050a03020d085560400131b50409132c1b51d020400a95364467040050a024a003f50c0a070400503023d082c5031d02041e5031d6c040f5001904001343c040013215
  | 5, 1, 9 => 0xa10020b095381d02000850a0360001350a10040f135030233002150a03025e04536036704095036a02040d5030200089e50a8428020450a1002590050a0304291350a122b04005037f02000850a030427135514a002c1b5
  | 5, 1, 10 => 0xc0302040d5381d070409503022b562a502070400215101d020b0f5541d04001350a84020008503280256085031d6c042950302040fab51d0204761b50a3c020008510024a00215101d022e00503020409805037f0704095
  | 5, 1, 11 => 0xa3c04003b5033e02043051002040b0f503478c040950a180204005036a022e00503020400ad50a4502040050a106c04005000a1204004205402040051f0a07040050302040b295000704002140a4428044a519ac0204005
  | 5, 1, 12 => 0xa840704005031d4a094950a105204005031d040d1350a030204765038902040f5023d042c1b51f230204005036a020b0f503040f132151d006108135031d5109955031d524a00503022b2a2c51928022b0457c580204005
  | 5, 1, 13 => 0x3020d08215031d02600050204009e1b536106704005031d28160851f030200085035c0400135541d023d04503a60400b0519022b000850a1007000850302af002150c03022e0051902040008503020400ae503020440005
  | 5, 1, 14 => 0xa1004006550a020b003f5035204002c50a0302220851d514a091b5001928020440010020b0f40a4402041550a1002390050353040013503b102040051f380204305031d4a004950a0302047d5036c04002150c03020b0f5
  | 5, 1, 15 => 0xa100400145101d0204275001902000840a44514a0050a380204095033e02090851d7c020008503023900a15030700082c503020478155031d02086b5031d023d085031d0204a35280256041b50367040046503020400b25
  | 5, 2, 0 => 0x35802000850a0302270850302040f0e50a03028a045037202040050a0204093f51d020400b35381d02040f5195102040050a5204003f50a1018020450c03020b295031d026e085031d0233005025600081b50209082c1b5
  | 5, 2, 1 => 0x10441d284a50a1d0700085030204762c5036a02042750a0204b40050a10020f0850353023d045991d07000850a03514a095100283002c50a03022908503040b0f135033e0200085030400652c510020b002150a3c02040f5
  | 5, 2, 2 => 0x1d42005a1b5231d02000850a070400085991902040050a841204005361002040f510020409215541d020008503b60204005360a16040050a3c00081350ab502040050a442816045031d514a0f536030204295381d0008135
  | 5, 2, 3 => 0x1f3802000850a100b00135031d6c040950c030204275102d02040f5031d04221351f1007040050a1002000e5
  | 6, 0, 0 => 0x100204002151dac0204001b6031d07040008603022b1104006001d023d041b5031d02040096603b81d0204006031d02410049603024a00082c684031d12040060a441d2802046660a030200086031d5102090860c03020400216031d02b70400600031d022b2a5
  | 6, 0, 1 => 0x44031d023d046541d02042a006031d04ba00136031d5142000860302040d00216031d024304006360a0304001360a036a040013603a20204004f60a033e020400603470204004f603891d0204096b91d0204001b6031d00085a136031dac022a00610037f0204006
  | 6, 0, 2 => 0x1d28022b041b6031d023904006be031d020400610381d0204006031d510200086031dbd02000860351044a002c6101d02040b0061d020409081b60a441d020008603bc1d0204006bb030204002c610441d040013600031d6c0400545031d0400136032b560400136
  | 6, 0, 3 => 0x99031d0209086031d0267000860a84100204006031d520204006101d020483006003e0204001b5036a1d6c040061903022b040060a03020b00086031d420204096031d020400bf60a0302044a0f60a03280400136031d04001321603890204004f6031d28022b2a6
  | 6, 0, 4 => 0x31d022a00086031d020700086036a1d02830060a031d020908610031d040913600031d5204005032b0400132c60a10020400136031d48020400600380204002c50c0a030400136a21d0200081b60a44020400086031d02045d096471d0200081b6031d040013c06
  | 6, 0, 5 => 0x3020409132c610031d514a006036a02040b0060a03ac0204006000a100400135000a03023d045031d02c2000861d022b00081b657031d02040060003021104005033e02044a096031d02040949644033e0204006c1031d020400603731d02040068403025604006
  | 6, 0, 6 => 0xc441d0204006031d0204c400636031d02040960c031d6c040060003560400135031d023d0476600030409132c50c031d020b0069f101d0204006031d420204006891d0200081b6031d020400c360a03b90204006031d0204005b600031d0700085031dac044a006
  | 6, 0, 7 => 0xa0328022b04684030204002c69f0a0302000860a0302040f2160a030204009b60003514a002c500101d020b005031dc7020400603c61d0204096001d0209081b5031d420400496101d020400756000a44280204503c51d02040060a03020409086031d510704006
  | 6, 0, 8 => 0x101d0283005031d02040f086031d02049000600031d040065510030200082c60c0302040b0061d510204091b61d420200081b60a031d02040d603476a0204096036a020400ab603b91d8c04006031d282b044a6031d020400496031d410409136031d020400656
  | 6, 0, 9 => 0x31d2842040060003040013215031d02040081600031d02047650a03022b000860a0351020b0060c031d020409603020400132169f036a0204006000a4402000850a03a2020008602044a002c1b6035302042a006031d283d044a67a031d02000860a03470200086
  | 6, 0, 10 => 0x74031d020400610031d0262006a5031d02000866a1d0200081b600031d1802045031d0204000e6031d024a09086030204002cc96031d51022a00670031d020400600031d0400145031d020400c860a0389020008600036a020b0050a44510204006036d1d0204006
  | 6, 0, 11 => 0x31d020008a7638a21d020400603280400132c603022b04009e60a03476704006101d02045d0060c9f03020400603ac0256040060003730204005031d77020400699101d02000860a841d0204006033e28044a0060a44026704006000a030209085031d040b00136
  | 6, 0, 12 => 0x54031d0204006000c03020b0057a031d0704006031d51044a096031d0483001361d280200081b60a035102040960a0342020008610030704002c6bb031d02040960a101d020008610031d023d046cb031d0200086031d02ca00086036a8902040060a038e0204006
  | 6, 0, 13 => 0x3471d040913603cd1d023d046031d02040050623031d0204006031d02040d006031d0400133f6031d022b04156031d024a0008644035c02040061d02cc00081b60c03a2020400600031d020f0851d02042a001b60c03470204006036a1d025d006381d022b04006
  | 6, 0, 14 => 0x84039c0204006000a0302040d50a1002040008603ce1d020008636101d0204006031d0400134f6031d5102040f603ac0204002c60a84022b040060003023d042c50a030267040960a0302042e006031d510400a76381d023d0400610441d28020460328022b56046
  | 6, 0, 15 => 0x31d512b4a006360a03020008603020409082c600037f02040050a036a02000860a0302040b0f603d01d020400610033e0204006031d51044a0069f031d0400136031d028c0008657381d0204006031d020409956cf031d020400603a21d514a00600381d0204095
  | 6, 1, 0 => 0x31d51024a09600101d025d005031d513d4a006031d4b02040060a030204003b600030204009e50328022b042c6031d020400466031d020400d1610441d020008603022b560008684031d028300699101d0704006031d040013756031d0267040f60302560400086
  | 6, 1, 1 => 0xa3c02040050a0302cc000860a0302042a00600031d514a0951f031d0204006031d020400d26031d284a0008636036a020400600381d02040053c031d02040960a03280200086031d020008216031d518c040060a101d070400603cd3e0204006031d510008136
  | 6, 1, 2 => 0x360a036704006386a1d02040060aa5440204006031d0204095a6031d02046209610031d020908699031d020422603022b00082c6000a840204005031d850204006031d3d04001360c0a030200086000328025604503891d0400136031d02040d216031d020400d36
  | 6, 1, 3 => 0xa1051020400610441d07040060a034702040f60a0302000850610bb1d020400600030209082c5031d4204001361d020400a71b6031d514a0049603d41d0204006360c03020400600031d514a005000a10020008503020400082161d040008131b61d02044a091b6
  | 6, 1, 4 => 0x3510204092c603420200082c6031d28040095603c61d0409136031d020409c96031d020400d660a4402044a006031d04c400136036a1d040913699031d0008136033e1d0204096d50a030204006031d180704006031d4204005a6381d2802040060003025600085
  | 6, 1, 5 => 0x1d020008131b644031d280413610031d07040960a100207040060a031d0204276031d022b3d04603d71d020008603891d02005a6031d0400134960a10026704006031d04001365603a21d023d04666031d0200086036a1d514a00603510256040060a031d0008136
  | 6, 1, 6 => 0x31d020400d960003020008215d80a030204006001d0008131b594031d02040060a030400081360019022b04005000a1007040050a0302044a09636031d04001361d0200085a1b6031d020008156381d024a00086031d51284a006031d0400641361d7c022b04006
  | 6, 1, 7 => 0x1d510400131b6036aa204001360a440204002160a03020400a76033ea2020400657031d023d046031d02db00086000302040d21503476a0400136031d4202005a60a101d02040f600031d2816045022b5604001b6001f03020400503da6a0204006031d024100086
  | 6, 1, 8 => 0x31d021600086033e022b040061d28044a001b69903025604006031d04cc0013699030204092c6031d020b0008600031d42005a544031d1204006381d51044a006031d02044a0f644031d0008136031d0204dc00603510204002161003024a002c603b91d0204096
  | 6, 1, 9 => 0x31d020400dd600031d023d0450a03020400a16031d028300086bb1d0204003f6022b04002c1b60302cc00082c6033e023d040060a7a1002040060302670400216031d000813a760302042a002c6000a03020422503280200082c60c031d040013638031d0200086
  | 6, 1, 10 => 0x31d4a00085a66a1d024a001b60a030200085a603471d0209086360a030204226031d020008ab6031d4a0008136031d2802047560a0302000813600033e0204095360a0302040f6031d0204de1561f381d02040060a036a02040f60a0302040921600030704002c5
  | 6, 1, 11 => 0x31d020400986bb031d04001360a101d024a006035c0204830060a03a602040069f031d0200086101d020400c9610031d1807046031d02040f216031d0204009b603b81d020008600025604001b50a03df0204006036a1d023d046000204092c1b5000a030008135
  | 6, 1, 12 => 0x31d28023d04603da1d04001367a030204002c60c0a0302040f60a0328044a006000a030204295031d0204aa00600033e020400500381d514a005031d020008756031d022b04cc603891d0209086036a020462006000a0302042750a0351040013610031d022a006
  | 6, 1, 13 => 0x381d04001353c031d0409136036a3e0204006035c1d02040061d020400151b6031d020008e16000a1d07040050a1002044a006031d51020b006000a1002040f5031d9a02040060a030400133b61d7c28020400600991d0704005bb030200082c6031d02e004006
  | 6, 1, 14 => 0x33e2802040060a4402040b006031d023d4a08610441d024a00600541d020400503531d0204006031d510283006a5030204002c603040008132c60302044a092c6031d023d000860a036a024a006000a3c0400135031d420209086031d0704003f6031d040013d26
  | 6, 1, 15 => 0x660a0302040060c0a030204296031d42020008600036a0262005280204002c1b6001f380204005031d0200085b6031d8e020400603020400a72c6bb031d02005a610037f070400600231d0204005c1031d02000860a031d040f1360a4402160400699100204002c6
  | 6, 2, 0 => 0x31d410400a7610031d000813610031d024a09610381d07040060a1002040021603e21d04001360c0a03024a006031d025d00086031d280204646031d513d044a6036a1d020908603a21d07040061d040013a71b684031d04001360a030204590060a44020483006
  | 6, 2, 1 => 0x541d280204006471d0204091b60302044a002160a03020400156033e024a000861d020400ab1b6031d020008496031d026704096031d02042e006000302040f215e4031d020008610031d1204006031d072b04006031d020400e36031d0204cc6460a0302040b096
  | 6, 2, 2 => 0x10031d020429644031d28020860302040021a1600381d023d045031dbd0204006031dac6f04006030200085a2c6031d0207040961d0204004f1b600031d02040d50a031d6c0400603020008132c6a5031d1604006031d514204006031d044a00156000a10024a005
  | 6, 2, 3 => 0x31d040013d9600035c020400500000a0704004031d0204003b6031d0200088160a44470204006031de50204006033e51044a00603c61d020008610440204002c60a4402040075600031d070409536031d0200086000a020704005031d02040b0f600030008132c5
  | 6, 2, 4 => 0x31dac514a00600031d513d4a5031d020008e6600035302040050a030211040060a0302040f13603a60204002160a03040013a761d510200081b60328044a002c6036aa20200086031d282b6f04603476a0200086031d410008136031d28420008603510400132c6
  | 6, 2, 5 => 0x36031d67040061d023d04001b600034767040057a031d02040960a03470204096036a8902000860a03020400ab600031d4100a75891d0204001b6100302560400610030204092c603b91d514a006000a03040f1351f033e02040060c031d020008600383e0204005
  | 6, 2, 6 => 0x1d420204001b6d5031d020400699030400132c6031d02000850610031d284a00603b91d040013603e71d0204006036a1d0704006031dac04001360a101d020b00600031d3d041350a030204004f6001d0204006950a0302b704006381d020400086bb031d0209086
  | 6, 2, 7 => 0xa0302390400699101d0204096031d514a0008600031d1807045031d282b041360a035102000860a1002040b006031d28070400600031d286f045000a036c0400500031d046e1356a1d0204091b6031d04090813603e81d0204006035328020400600033e514a005
  | 6, 2, 8 => 0xa0389020400603471d0008136020400132c1b6031d026f000860a101d02040960a036a020b006031d024a003f60c031d070400600033e04001350a0304001321603da1d02000861d020400491b6000302040b0f5031d020409a76031d020400ea6031de90204006
  | 6, 2, 9 => 0x381d0200085036a1d022a0060a100204003f60a034802040061d020400641b6000400132c1b5031d040008136031d02de00086031d0204eb006031d024a004f60a03023d04006360a4402040060a446a02040060a0302670008603a21d000813603020400152c6
  | 6, 2, 10 => 0x31d020908136cb031d020400644030400132c6441d020400216031d020400a76031d516f0400603891d000813684031d280204610441d0283006031dee0204006031d0204ed006031d020400ec6031d122b04006031d020095086031d2b0008136d8031d0204006
  | 6, 2, 11 => 0x31d09081350036036704005360a0302040960a036a02040960c0a036c040060a031d020f08638030204002c61dac7c02040060c0a03020b0069f0a100204006031d0209085a66aa20204001b6031d028c040960a03420204006476a0204001b6381d510204006
  | 6, 2, 12 => 0x84031d02000860a030204004960a10a2020400603020483002c60a104702040060003020400805031d020400f0600037f0704005ef031d0204006000a10020b0053c031d02000860302040b0021603040013a72c61d0204cc001b60c0a440204006031d510400956
  | 6, 2, 13 => 0xa0302040f08603ac5802040060a10022b04006031d02000813636031d02040f603e21d0200086031d020409216030204002c3f6031d4200085a603891d024a00600034702040f5031d044a0049610bb1d0200086031d020400a16031d510409136031d420008136
  | 6, 2, 14 => 0x31d0204ba00600031d12040050c0a030204096031d020400f16031d02044a76600031d000813510039c020400600381d07040051d024a00081b60a0302040064644031d28044a6031d0200085a6031d02040076600033e023d045031d02620008636031d0204226
  | 6, 2, 15 => 0x30204002c75600031d0204275000a100204095031d510400136031d42024a0060a441d0400136031da6020400603721d0204006a5101d0204006031d180204006031d023d0408645031d0204006031d280400a76031ddf020400610031d6c04006031d000813496
  | 6, 3, 0 => 0xda1d0204001b603510200082c6031d02f2000860a030204cc00603c61d00081360302040021b06031d020008c960a030204000e60c031d02040f61d51044a001b69f030204002160003478c04005036a1d0008136036a1d024a0960a381d0204006033e1d0200086
  | 6, 3, 1 => 0x31d28000813603476a8c040060372022b0400603a2020400216a21d0400131b6034702040021684031d0704006471d0400131b610031d5204006031d024a0049699031d0409136991d0204003f6031d0400133b6031d020400c060a03040b0013600031d5100955
  | 6, 3, 2 => 0xa03024a000860a031d514a006000a03020f08503022b040021603023d04002c61d2b0400131b6031dcc0008136030239040021610031d0700086031d042a00136033e02040008600031d4a00495031d288c040060a031d040913600440204002150a1d0204003f6
  | 6, 3, 3 => 0x1d0409131b544031d02041560a1d020400756036aa2024a0067a031d514a006031dac0200086360a10020400600031d023d0850a106a02040060a035102040f6381d02044a09638441d02040061d020409131b60a03020400506020400082c1b60a0302040d006
  | 6, 3, 4 => 0xa0351044a0060a8444020400699030200082c6031df40204006031d0204590069f0a03040013666031d02040060c031d020429603e71d040013600360302040f5031d024104096cf0a030204006031d02f304006000302040921503b91d020008603420204002c6
  | 6, 3, 5 => 0x3cd1d02040060a44020400136441d0204003f60a10280204006101d020400216031d04de00a761d7c5102040060a03da02040060c031d024a0060a030267040f6001d514a001b50302045d002c610031d0400656031d51023d0460a102d02040060302560400646
  | 6, 3, 6 => 0xa440400135bb031d00081361d020462001b638031d020409600037202040050a03a204001360a034b0204006031d28022b08603020400492c67a031d0400136e21d0204001b60a03470400136031d02040b0960a0302040046610030400132c603d71d0204006
  | 6, 3, 7 => 0x10031d04001461f0a03020400644032802042c60a032b0400136031d040913a76031d0400ea136000a38020400500033e0200085000a0216040050a03020008216036a1d284a006031d02f504006031d022bcc0860c0a10020400644031d514a006031d022b042a6
  | 6, 3, 8 => 0xa038502040060a03020409136031d0204093f6033e510204006000200082c1b50003047800135031d020400686031d5204003f610031d18020460358510204006031d0204db00603720204006460a0302040d2160a03020400d36031d023d042a603020400642c6
  | 6, 3, 9 => 0x31d04ed00136510204002c1b699101d0400136000a030409135031d0204094f6bb031d024a006000a0204003f5031d0095081363603020400216036a020400216a5031d04001366a1d0400131b63e1d0204001b6031d020409ab6031dde0008136031d044a09136
  | 6, 3, 10 => 0x44031d281604600031d040f1350a03e20204006381d28044a00603280204002161d280400131b6031d0204b40060a101d04001360a031d023d046031d021104006030204cc002c6031d02040f136000a03514a005031d040013a7644030200082c60a2d02040b006
  | 6, 3, 11 => 0xa0204007553c031d0008136031df602040060a03020462006031db50204006
  | 7, 0, 0 => 0x3471d280204007001d020400081b6036a1d022b0400700031d023d044a6031d022b040064700031d023d040060003891d02040063603471d02040070a031d02040008700031d51020008699031d020400087036a1d0204004f700031d020400756009f031d020400600000a03040013500031d0204004f6
  | 7, 0, 1 => 0x44031d2802046031d02044a000870a031d5102040070003020400132c600033e02044a00600031d02040049699031d510204007000a031d02000860010031d040013600031d02045d00600036a1d02040960099031d020008610031d02040013744031d02040008700031d4202040068410031d0204007
  | 7, 0, 2 => 0xc031d020400600031d0204cc0060044031d0200086001d510204001b600036aa2020400603da471d02040070003476a020400600031d4104001360a031d0267040077a031d5102040070003c61d020400600001d0200081b5000a030204000860036031d020400600031d0204006460000030400132c5
  | 7, 0, 3 => 0xa599031d020400700031d026f0400684031d022b040070003da1d020400603a21d02040013700031d51044a006000a0351020400600bb031d0204006031d5102044a00700000a0302000857a99031d020400700031d024a000860c036a1d0204007036a1d28020400744031d510204007031d022b6f04007
  | 7, 0, 4 => 0x31d51024a0060000031d040913503da1d280204007000a031d02040f600031d0204091360003020400082c600031d02040095600031d2b04001360000381d020400500031d0204de006000a03026704006031d022b04001370003a21d040013603e21d022b0400710031d0204000870003471d0400136
  | 7, 0, 5 => 0x36a1d02040013703e26a1d020400710031d51020400703b9471d02040070000031d0400135001d02044a001b600031d0204005a600031d0204620060010031d020008600031d0204001360003e21d0204006a544031d02040070084031d02040060000031d514a005003c031d02040060a031d02044a007
  | 7, 0, 6 => 0xa0302040f503a21d02040008703471d0204000870010031d070400600031d28040013610031d020704007031d280204001370003510204002c60003c61d040013600031d020400c9600036a1d040013600033e1d02040060a031d02040021744031d02044a0070000030200082c5031dac022b04007
  | 7, 0, 7 => 0x31dac2802040070003471d02000860000033e0204005000a03020400216031d4202040008700031d28022b04603b96a1d020400700031d0204090867a10031d02040070099030204002c60003b91d020400603891d02040008700031dac02040060000031d023d045031d022b0400087000a0302044a006
  | 7, 0, 8 => 0x31d28020400087003c031d04001360000031d020908510031d02044a007036a1d020400087031d51022b040070044030204002c60003891d020008603a21d51020400703471d51020400700031d022b000860a031d02040b00700031d04de0013600000204002c1b500031d0204000860003a21d0200086
  | 7, 0, 9 => 0x36a1d02000860a031d022b04007031d5102040049700031d510204006000a441d020400699031d022b0400744031d0204830070000031d02000859903a21d02040079903471d020400744031d0216040079f0a031d0204007000302044a002c6031d0204cc0008700031d51020409600031d420200086
  | 7, 0, 10 => 0x1d022b04001b600031d02cc0008644031d02040075700031d02042a00600031d020704006000a031d020409600031d28020008600a21d0204001b69f44031d0204007bb031d02040008700471d0204001b6036a1d5102040070099031d020409600031d026704006000a0302040b0060010031d024a006
  | 7, 0, 11 => 0xa44020400500bb031d0200086360a031d0204007000a03a20204006007a031d0204006000a034702040060010030204002c603a21d02044a007031d2802042a0073699031d020400799036a1d0204007009f0a03020400600001d0204091b5031d512802040070000031d07040054403471d0204007
  | 7, 0, 12 => 0x44036a1d020400700031d020400a760099101d02040060c0a031d020400700000a03020409500a5031d0204006006a1d0204001b600031d04000813600031d02044a0960a031d280204007031d020400085a7031d02040008137031d023d044a007000a03022b0400699031d280204007031d022b044a007
  | 7, 0, 13 => 0x3022b5604006031d510204001371003a21d02040071003471d02040070000031d000813500360a030204006000a036a020400600031d0200085a600031d028c04006036a1d02044a00700031d020008136a5031d28020400700031d02044a00610031d0204003f7001d280204001b6000a101d0204006
  | 7, 0, 14 => 0x99031d04001360a031d0204001370000030204092c500036a1d024a00600000a1002040050010031d02040960003022b04002c6000c0a03020400600031d28044a006000a0328020400600031d02040021610031d022b0400700031d510400136036a1d028c04007031d2802044a0070010441d0204006
  | 7, 0, 15 => 0xc10031d020400700031d02040b0060044031d040013644031d02040013710031d28020400700031d02410400600000302040021500001d0400131b58444031d020400700031d02040015600381d02044a006001d020400131b610036a1d020400703b91d510204007031dac510204007000a031d0400136
  | 7, 1, 0 => 0x3471d020409600031d020400ab600031d044a00136000a0302040013600031d0204003f600031d020483006031d2802040015700031d040013a760003280204002c6031d5102040008703471d022b040070038031d020400600031d021604006031d02040013a77
  | 8, 0, 0 => 0x44031d0204006001d0204001b50a031d020400699031d0204006031d51020400600031d0200085031d02040008600031d0400135031d020400136031d280204006036a1d020400600031d020400500031d0204095031d022b0400603a21d020400603471d0204006
  | 8, 0, 1 => 0x30204002c510031d0204006000a030204005031d02044a006
  | 9, 0, 0 => 0x31d0204005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38904800001c3fcf260c1e7930f0fff002071c79e43cf26edf451268e
  | 0, 1 => 0xa289000061b3e7e8a24f3fffff8f0f3c98307fffe18175db2e2186cf0f
  | 0, 2 => 0xfff9c3071c49a0071c30c238edf6f1c70c37f1c49a43cf260c1fff30f0
  | 0, 3 => 0xffffc780e3b6587f03f041df7289f000ffdff1c7803fffe60c1c71269e
  | 0, 4 => 0x5d76c3071c48243ffc30c1c712000fff987851449a000000f3fffff8f0
  | 0, 5 => 0x1046bb079e4c3c3ffe60c007e07dff3c9b7f71c482428a24101c71e79e
  | 0, 6 => 0xe3893cfffffffc00019f3e000c79fe3890485144824030d91214512080
  | 0, 7 => 0x6787ffc7e2c38e24d3dffe186f1c70c3071c48003cf26ffffff20d0
  | 0, 8 => 0xff8ffd80000003fffc20c1fff26cef3cfcf8f7dfbe7fffe71ffc71279f
  | 0, 9 => 0x30387ffffe5878e3cf3fffe00d0f3cfbf871c4824030c101fc71e68e
  | 0, 10 => 0xfff936f7804c083ffc0fa1fff20d0ff8fc5871c7be7fcf3efe0186c800
  | 0, 11 => 0xa2893cf71c48003cf241a1ff9f8e00c3030700031c03cf261c1e01f020
  | 0, 12 => 0xe38f0007ffffdbc71c20c0186c9011c7083779c4c2c071c0081fff38f0
  | 0, 13 => 0xe3893485004803bff24181c71e09000003077fe7e3c0001be5e186df3f
  | 0, 14 => 0xe3890480e3b6584001b263ffe074fffcfc787e1fe487cf3e0c1ffe1861
  | 0, 15 => 0xff8fc587ffcc3c175db0e1e7800401c06c107fffdfc001c0e9f7813820
  | 1, 0 => 0xfc0fc90d1449a7b8e3c001fff36fef3c9060514498380018e1c00e074f
  | 1, 1 => 0x1c70c3079e7c18030d9f3fc71e090e38f7c8f1c48243f0ffe5ebaed970
  | 1, 2 => 0x5c76c308e3b7dbc71dbedfffe084f000fbdf51449e3fffc0dbde7920d0
  | 1, 3 => 0xfffff7701e01b780fc0dbdf8130200000387f9e4dbc3fffcfa0000c901
  | 1, 4 => 0x104083071c79e7ffffcfbdffe0841a289347ff47fab80000121f87f821
  | 1, 5 => 0xf3c9bf800001a780f00fbde79f7fe0070027f9c4c2c0001be5e006071f
  | 1, 6 => 0xf3c9b777fe7e3c3cf24d81451ef8f000678780181c3ffe3f1600000790
  | 1, 7 => 0x8187fffdffbbefdf3fff9fffefff67a7d964dbbbff3ffe1ff7ffbf
  | 1, 8 => 0xe38f0487e3fe1bff0ff05fe7810600030080f1c31c03fffdfbe3881860
  | 1, 9 => 0xfffffff7e07fc83fe3fd7d5d7ef8fffff7e7f0079c00000305e000080f
  | 1, 10 => 0xfebffd780006087ffffdfdf8ff8610000088882041b80002041f81ff2f
  | 1, 11 => 0xf3cf8785f7cfbbc0100081457278fa28f3c77fc7fef871c009dffffff0
  | 1, 12 => 0xfc4fc3006033c038e3ff63ffec7400070020ffe7fbf830d8e01e7136be
  | 1, 13 => 0xfff64a0f1df9e7fc1260c02081060aeb9747d964c383cf3cfa1f81f931
  | 1, 14 => 0x77dfbe47cf24dbdc71e69efff9c78d1479e0030c1002006000f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcb24280000003cfffffe1861830f3fff428465971c00c3060016db7e8e
  | 0, 1 => 0xb6dbf06679f3ffedb6fdfffffffff30c18007ffffc3124902e39e7cf0c
  | 0, 2 => 0xfffff8665971c0000000e269b7aff34d1c7fe5971c02db6fc19ffeb5fb
  | 0, 3 => 0xfffff86000001c7f03f408082080c000bd7be5971fcfffffe19fffff8e
  | 0, 4 => 0x49240807ffffc33ffd7a19fffff0cfff5a845b6df83000001e7fffff8e
  | 0, 5 => 0xfbefbf99860c003ffd6a1007e05fbb6dbf7f9860c20adb6fd1dfffff8e
  | 0, 6 => 0xcb242f9fffffc3000001e600000f30000079db6dfbff3cf9fff6db7e0c
  | 0, 7 => 0xa5027e07e812db6fd1dffebdff34d1c067ffffc30c3061e7ffe8508
  | 0, 8 => 0xff2ff82000003cfffd6bf7fffff8e30c1879e79f3c30d3471fe00000f3
  | 0, 9 => 0x3302847ffffc332cb8e01ffe85fbfbefb80000000001041019fffff8e
  | 0, 10 => 0xfffffc75a05e813ffd0a11ffeb58afccfd4365973c13efbefe79e7cf0c
  | 0, 11 => 0xb6dbf475b6df830c300001f99fa86cf3e78665971c00c306105f81fa04
  | 0, 12 => 0xcb2e3807ffffc30d3461f6924810034d1c7f9800c003ffd0a1069a38ff
  | 0, 13 => 0x820a3005a6dea3bf33f50d965c700b6dbf477e67ebdc002f5ef9e7cf7d
  | 0, 14 => 0xfff5ac5249205c400000e3ffe8508fccfd027e97ec13ffffe19ffe8579
  | 0, 15 => 0xff2ff827ffad62924902e3ffe8508fc0fd027fffdfec0cc0af36817a04
  | 1, 0 => 0xfc0fd025b6dfbffffffe19fffffff30c18415b6df8333cf9e1807e05fb
  | 1, 1 => 0x34d1c7ffdf7dc0124903e7901c200cb2e3805b6df833fcffe189248100
  | 1, 2 => 0x4804038e79f3df7fffffffffe8d0c000bd7bdb6dfa3bffd0bf66183082
  | 1, 3 => 0xfffffc7016813ec0fc0bf7f81fa0400000007df7dfcffff8e100000000
  | 1, 4 => 0x30c1879e5971fcffffff1dffe8508b6dbf7fff6ffa3800001e7f81fa04
  | 1, 5 => 0x30c1879800003cc0fc0bf7fffffff00d007d9860c20800294ea0660579
  | 1, 6 => 0xb6dbf477e67ea1befbef056db7e8e000a57b819817effffff1c0000000
  | 1, 7 => 0x38fffffffffffff1dffffffffffe7865b6dfbffffbffeffe7ff0c
  | 1, 8 => 0xfccfd437e6febfff07f41861830f3012008065971c03fff9e1869838f7
  | 1, 9 => 0xfffffc77f97fc13fb7fd1dfffff8efffffc765971c0000071ee0000804
  | 1, 10 => 0xfffffc7000001c7ffffffff81fa7500000389a68e3fc00061e7f81fa04
  | 1, 11 => 0xfbefbf9db6dfbfc03001e76ff7f8efffffc77ffffe38d34711dfffffff
  | 1, 12 => 0xfccfd7be7973c132cb8ee3fffc7080000038ff6ffbff3cf8e116db7e8e
  | 1, 13 => 0xfff4284659f1c20c3061e60000071b6dbf471860c3cfefbef05f81fa75
  | 1, 14 => 0x65971c02db6fd1dfdbfe8e30c1879e5971c0000000000020008
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 247 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 247 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 247 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 247 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 83
  | 5 => 993
  | 6 => 1861
  | 7 => 417
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbc3d8873bb585d49b7182660ad71d58aab3b1dc5a68fe73ca626ae2ea33d1ce89fb68e789d6d69ad9c9fb39099d6460f92b2fae5926afaee9161d1648f7713398bef58dc8a5d1ac485a4453a7a0d3d56798b2f82761b0f2872ec23e56f6595756a4557b663f6b30960b276135cdbc749577b34015625f4655169a7375144ec2b500ce7384dbe5dbb4c8658c84bec22de4bab99cb48bf8fb94843aeaa41dac78f4072ca313a24258438b8342332ddcb0932afc92d310ff9552c0e44c829b69cce26a433a9266778fa262cc46e244260d421cd0ac11a020c10180f8dca16bf3a86165a675f10dfd5a010b8144c103d93ce0da3c81e0d8792aa04e0e57502e7a64b
  | 4, 1 => 0xfcd1a624f984104cf7fa7d3cec87d9daeae281e2dd89dc25dd88e481dc554b81daaf0d89d50dab4ad39d660fced71a52ce472d83c69a9a7fc6724115c54349afc5078775c2d44a2fc1c6d2c8
  | 5, 0 => 0x108efc7e108296df103ad621101670cb0fee6b0b0f4b48030ecee3ed0ec06db00e5dd4820e523f560de343b40da567fd0d646c5e0cce44630c94a4800c39d32b0bd7da8e0baecf9e0b9c5aee0b6b9a180b351f790b2410a30ac8a0a40a9b43550a8bb9920a6c841f0a673ee109b306800995d44509675ddd0930826908dbdf9608d8015408a155f80873633a08562ef50776a8b906366c8b0621fe0205a3067a05750e7b0564ce1c0502fe8304a42edf045683f8040405ed0401979203f032c103dc8edf038bc5380387bc95032d700f02d88186020124d101f68851016e1b760108ee2000fce36200f24c7100b1ee9d005db616005d4f10004387e2000893c9
  | 5, 1 => 0x227ceee0226dd3b5222436d221e40fd621c76478218de2e0210a137e20f30a7820685270200d9b281f1c91ad1f16380d1eff11f11ecd51131e996f3c1e831aa81e5ef0821e3aeb441e33f1491e0ae4e91df606c01ddf45331dab422e1c79486b1b72ca4e1b5714491b28fcef1ad56f821abf04951a9d14b119e7e551196d18a9194df6ee194a46f418fbaca71883af39183c79141837a651181be48f1808b74c17c271a216f54f171654c116164d540815d1139015c0ffeb15bfc3b515adab3a1572a7d61540a69c1524a232150f8b9514f8cc4c14dd22e214a943dd1467b5031452d88912fcbeaf12d5e94612a1dbc511e1865a116bf6d4116738361114eaaf
  | 5, 2 => 0x3347905132d97d59321f973d320897a831caf46a31c05f91317c0cbe313b7aa23123e1bd3116ce6330ac17f630930bc12f8f2d3e2ef580582ee161152ea5a3842e29117d2db1a2422d94333e2d90a7812d2883fd2cf0fa6b2ca7ac082c6568bf2c123da02bfbc5a52bc73ea82b585e782b48ecf92b33796e2b26fabf2af894642acc4cc02abca5122a71079b2a489f3a295edd2e29302b102928fc8e28bf11b628b0189f288871c1287b97e72847631927f6f40327e8ef2227b9bfe127b4f02c26fdc3d026d1a62c26a7114026a2ad252672c2452515df9724d1cd5324c5ec49246d031d24687af023f5406423da19db235c04c72322f27f230d21f122c05eb2
  | 5, 3 => 0x444d4e1243e0cf3d43de997843d8208c43cef34c43a72c2a4393fe124300cf7c423da06242164614420032ad41f8e68f41d238bc416ac64941463b8140ef4ea940b0fd7f408a2c4c403b011a3ff70ee73fa41d833ea1ba173e89b7923e62f8c93e0d6e3a3d88b0413d5e332b3cf4bd783c4cb4e63c42c4323bf38b553bd075963b72600f3b7181083b66ce183b3933743a82c7723a78543c3a6e5bef3a62a8dd3a34a7013a297e9f3a0a7b0a39cb0aa839c95c8b39b31a31397273883894d7293854ddcb37e3583137bbec9637a7c9443793490737410d8936d4cf2835c89c5b35a286133579cae5354a3a10350fd7a734f094b334ec6c3234762f683393229c
  | 5, 4 => 0x52b9fb645271b917525f17a35238e3db5184ebe55178e5f0516bb4235169a73750e7573b50da72bb4fc88c7e4faf070a4f6731104f5061624f42237f4f3903d34edae4064ed88a2e4ed383dc4ec2b80f4e8ddb334e8206b44e76f71d4e27ba2e4d8270544d7563724d3b32e74d2dcd814d10993c4cd3829b4c99faec4c789e994c34eb4f4c2bc06d4c04d4184b6449454afb293d4ad8c72c4ad84c9c4ac087c64a2d19484a1a11bd49f8846d49ecd9e5498a4bff495fa5634959abb9493c16bd48ad41be488542c247c5a32f4792ebcd4782c8ca472e25f746c07aba46a082064610a133460f10d545f49da445b8dec9452bf8d5451c49c744f38a6944f11758
  | 5, 5 => 0x623f718661f99b7e613af9376130f361612fe7e2612db62361243f05608816e76068f6426022fc6b5ff5046c5fae663c5f97ae175f8f69855f577ef85eecb0505e88d0bb5e2e0e305e26cc535e0bbb295dd00b4b5dc5c0895daad2395d8737c75d8531b65d41ba435cf560725cf50da65c101a0a5a9e2d395a165e58599be9b2597d1ad25941032958c687ad58ba4fa958615c5c5849258c580999f257e9b11657a64e5c57771f1b574b190957494eed572c8f2b56fb2f4056f8fd8156dd992e5674c9ae55f31b8155c9902c559675975571f03b555bb34d552c0a3e54f2e93354a4b4605493a5435433cf6553df2c9253b57db6537e844d537100b2533586df
  | 5, 6 => 0x74902caf7469299573e784e073600dcb7341ad387318d61772ec23e572e3394172cb48ca72b8b33c7269f917724b11c8716d0c6470f715c170c581d0708fbec3705e3dd76f9eec586f9e87496f748e336f6997a26f4268d16efe5e576e57487b6e1c17936debf8cc6d9720886c72896b6bd736ee6bc02e716b9c80086b94e0a06a943b576a3fb16d69b832bc698869e268d7d5b968afaaab68a21a36687803d3686ce4666853be2b683753e7682842126827ab4367f23a11671d854b6719f72f6714db34670771c365d24b0365d1fcfe65ce9e9e657d9758654896956495965563f10cc063f02bd66392df646344e096633dd5ec62fcc67f62e4e4f962868bef
  | 5, 7 => 0x83968ae8830c4139826cc42b82087a6f81f9570c81c2cba1813e571a8103a3b980fea8b480ab1a66809b275d8023d2b1800a55c57fb1aa7a7f95d5887f7142527f482aa17eb73d177e804f727e5cf0917e54a4f17e39f17e7e35cece7e10e99a7dd5006c7d1a20917d0a4fac7c980ac47c84ef827c7656dd7c2d2d187b84b6357b7b95e57b55cefb7b352e8b7b268c217b0fddf17ab543097a37b5697a28820479e11fdf79b2d57779582cec79562f3d7947ab397912245578c9d6e97868986a780b9354777f1efa77259cd376fa6bf0767661c47634c8a7762d858e7618c1107610e107760b3f117603062475e44db8759f87bd754d81a874fe05e174fc4aaf
  | 5, 8 => 0x94455c60943bed9d937436b092e3478c92ce377092b636c892b4184b9286c56c9276618a9274a7e9921b937f91e758ba91a8c527916cf59690a85a0c90626af89053d0078ff47af38fa719ef8fa4d8888f9a12e98f2a66058f1956e88f1605b98e3af4ef8e13e6488dcfb8968dba68198da52afc8d89772e8d4497018cd32d038cd1af488c96b2e68c6425148c5d9d7d8c5d8b0d8bf165c88be16c0b8bc33b658b77463c89cd7efe89c56b9289b21459892bad068907b859887f5fa9884aa73c880c453687d1c805878d5e3887797da98767e3778714730c8696ea378661b8c08628c7d585e75b918547d22b84e23dbb847c77de84728b8a843bc1e383adff97
  | 5, 9 => 0xa48506e9a4599ddaa4249164a3d91ebea3a11fbca376e39ba34d1c75a2c62570a2a221aea2a0987ba28a7592a2729cf3a2347cc0a210d210a1c7d944a175283ea14070aba13f42a4a0e3dfc0a021ac4fa0141d919f6fd35b9f3615179f31dd8e9ee6cd379eb9ba3d9eb8ae169e76be659e4c40379db93ad99d7bc0129d11554f9cef2a8d9ccab81e9c9fb3909c78908d9bbce83d9bb367c89b5bad5f9ac971ba9a5327d09a37d8b999fa202f99efd8c2997114ce99505d349903374698b3bfd5986fad919838f87b98384ce2980b180697edea8997c76be897b675339794d0179793c7d897164c41970c960a96f3d6d996bdb3fe963013c795a1af4e94a124b3
  | 5, 10 => 0xb7c60648b7959930b76cd38ab75c04b3b65dfe38b5c5bdc5b5bae030b59c7568b57fec17b46a0951b469d263b437d997b41e9817b3d9330ab3d337bbb2bffb99b23a4712b209a2b2b10af99db109693fb0e050c9b00ac050af81fc54aed8f1e2ae8e567cae8c0102adab8c02ad881b03accefedaacc81938acab8d40ac66dde3ac2d214babfc2768aba225aaab8b055eab66f537ab634061ab5a68acaad6bb26aad13639aa89b3a4a9f514a3a9e72701a9840ffca8e14501a8537a75a7ef87d6a7ebc769a7e2a114a7be360fa7b4bb5ea75ad336a7548224a753c0f3a68cb6eda675e934a60163cfa5e43f36a5d607aea5d2da3aa57d1fdca50e0bf3a4c56312
  | 5, 11 => 0xc6f29bdac6e34f22c6bd5995c65574b0c623b3d2c61c75f9c5d79d6bc5b55341c59885a3c580f4e9c56b25c3c4db69fec456137bc437c5fec42554adc3c26647c36293d3c34ce748c322eab9c305114ec2e94eaec2e40980c2b749d8c2ab1ddec28440a3c278c444c2320723c207c6acc13753f3c11343b0c1097994c0cce63ec0baa434c05a8a25c04e948fc00160d4bff4de32bfc7fde7bfc39470bfa4d19cbf90d02bbf835df1bf67ef60bf18d461bec14fb2be9b8a26be56f1e5bde4b4ffbdd79aa8bdd24ba2bdd092debd59acffbc37e22abb32002abb30cc0bbaedb2b7ba2d6f94b9a42a31b93ceebcb935dc79b921b422b8ef936db880ebfbb8020164
  | 5, 12 => 0xd60f0da5d5fb8bd6d5cc0b57d5b3ecedd58fd3e2d5749498d52cfc65d5080501d4e06b27d48d3964d433efd8d3d60ed9d397041bd33acc35d31e1679d31da167d2f55f36d29f4fb8d21307d1d201ca2dd1fd0fa7d1f0a0b9d19247afd1133626d0df9a81d0cf15b9d0af6dd4d09b1db9d078802fd055214ecf7f8aa1cec19f42cead46cacdfcc61fcdf71ee9cd39c9f0ccf0f714cc9550efcc912221cc8c6549cc40ac2ecbf2a73bcb9ef405cb8cd682cb71ec33cb0eb26bcaef5cd6caca33aecaa82da9caa75e71ca3a522cca16c171c9e2d8c3c9c1f71ec97a9991c95b8a82c9395c04c907db18c8fc3013c8ed4b0bc8e8f638c8ab600cc8a4e3f4c75760ed
  | 5, 13 => 0xe90c0839e8ff6617e8d8a2dbe8d1e4fee85df638e7bfa2fae7a42f9be63c0f7ae5c3bbd9e5761f0ee5553527e5320dd3e4b4aea0e46e9247e42413e7e2f43b75e26852b9e25a9bb5e1c51537e1607c2ce11fbf4ae0c3f1ace05b7550e05a3cc6dfd1e149dfc7c81cdfb298d6def088b3de9c9558de9b039dde2770eddddd91abdd8c372adc92891edc45c3c7dc1ac252dbe9d7ecdbc4f449dba2a42bdb9876c4db86646bdb67211fdb2c8c56dae42676dae189fddad7e983da941b16d9f5669dd9bece0dd99ee148d95602ddd95154d1d8b76732d8973bccd866f3dad84753fbd82dd2aed75b952ad745829fd7205053d6fe4232d6e18691d6ba86dbd67fa415
  | 5, 14 => 0xf8c216e2f8801df9f7fbc1b3f7cac75ef7b3b8bff7ac903df76d8b94f74bfc00f741348df72e8de3f70569c9f6c2e2def69c6fc9f663afa6f60f0cd3f5cd59dcf5995079f58d74ebf56f1458f462e6c6f40cb7aef3eb187bf37c1301f2551d55f24e0b12f22f3d77f1d3af0cf1d1cca8f1c2149bf0f34302f0d2acd3f022270df0150e22f00801f0efeb55f6ef7ff5fbef1030ebeecbd261eea19148ee981ab0ee442e28ee28a100ee051660edb0738ded1501b1ed131d44ed06bb5deceef9a1ecc1a277ecbd75c7ec9d107dec5fca7dec3ceee0ebe1efb0ebb46725eb523debea9071f5ea551263ea132764e9994cd9e98eb8e9e9718060e9499c82e9140821
  | 5, 15 => 0xffa3ccfaff271798ff11cac9fecd81dafec1182cfea3bdfdfea17bc8fe6dc03dfe5a2db1fe28def0fd83361bfd14f4ccfcba40d9fcb14dfefc4abcfdfc3e7a74fc2080dcfbf1051afbea0802fba75cf2fb4a35bcfab69df0fa1681d0fa105e23f9ef473cf9e02873f9a9997df97b60c2f95303f3f92b9827f91adeeff8f6b456f8e03f3f
  | 6, 0 => 0x9c00d9a099ad094097b66250974d4bb0930c277090d6eb40906a22c090255e708d8769f08bc1f79087b1dd7080ea58f07c8b25707c0faa807b7eebd074b16f9073c96a50736c0620728aace06eb4e7b06af92550696a89d0663b0240655890d0642b82606289bd1061a0416060de89705f43a9b058920430578eca7057047e905011d9904ef4e1e04cba4a004c01d7304aac46d0496729d04519789043c24ca04362bd2042443e503d1223d03adfe920387bc950384766f03732ac5033350e502d8818602b3f8ad0292e66d020bd3ba01df929b01c0ae8f01a929a8019b5fa400f7b9a500f24c7100e9e49100bc2d0d008bc0c5003d551b0018ca530005fa43
  | 6, 1 => 0x135bcc22134874ce133a9fba1337f34112ec640d12b9fd4d12a8ee7712a81bdc129dfe45128ae7971288ee2a12564ce2121a81bf1201859111fd76cf11c4836511a4e58e11a013d9118433b6117fcf9b116b7904111ab21910de97a010d02a871070a54c105d5473105287fc10273c721008f6b610045c3c0fe263470fcb30640f0d163e0f0a69570edcab7f0ea5cec30e97e0e60e83f8d60e2db84b0e24eb630dc07dda0d94723f0d7a72cd0d7021030d6be9a80d59fc0a0d2f66250d0d3a280d02b7ca0c4320570c3ac9150c14f5d50be223f90b891dbe0b04c0d00afd82840aec4b7d0aea6c850ade87150ad595070a71277e0a60b3610a09a33009e2bbbd
  | 6, 2 => 0x1d39514a1d11a3431ceeb5ef1cebad9e1cd6d2541c9ff0f71c9469691c6200b61c27b8bd1b9dc5711b716d8c1b6f9ca41b4ac88a1b2ce8521ae9aed11ae49aed1a7ccf611a2c63ac1a189c761a1683871a0e1e01199abba71966642e18ec160a18e7cd6b18aef6d2189da5cf183acace183324fe1813da52180e40ae17fa4cf517f3b30d17e28e2a17a8e1701792c8a71754a7a116f49d6616f24c1216dbe4e8168cdff3167f9671166c11a6160cc7a115b1772f156b35141569d81b152a45d114e3a3de14e17f6b14d7b51a14b0b5c6147fb58f1463a74f144dd237143340301424f7351406f3c513c9711013a115d51381e72d137692ce137112781361ad61
  | 6, 3 => 0x25b71e3c25a7ea15258fc2bd258c480e25844394254f218d2535f11e2515df9724e9217024d1cd5324a93af3249b183d24806042243c5d792436027924298d6924133d5a240d8b8823d3edea2346e1472316471122f7a82222e05a1222de71be22dbf21d226f4a3722509d312243e2692221f28521c6893b21c51df821bc96ca21a8620b2180da6d215f04ed215b2480214bc1e12115b8de21011c2e20fd10f420cf24c8205f4d0c20462c59202fbf56200041441fc156e81fbc84251f9db1c61f6ae2841f33e8d71f16380d1ef2cb391eed030f1edb55471ed749601ea518591e8bef141e69702e1e3bac671e2ba0b81e29e5df1e2551cb1dfe608d1d557bf9
  | 6, 4 => 0x2d9599a32d927daa2d8b6b672d56fdb32d2c60c42c9d616b2c8e2c062c56ab272c4f21532c4aca1d2c4520992c3561912be4164f2bb994512b8bef982b48ecf92b42ebdb2b3724822b25634e2b0f472d2b0e19942b0390432b00d0ed2acd4cad2a51d5e52a4be9df2a01ccb429d57b0529bbdef929a354c329514a4f294bb8b029141a6228d3472a28a8ac5c289e87ba2877e84c28526206283a925228343672282de8702802325827bebc3027b9bfe127a809952780e5cb2729d2b427187daf27098cc226d4a99926d38d2826cf288c26b5479226b46278269e8d602696846e2683fb59264f9a5c264c214a262f66e02627e4cb25bfc91825bdec5625b95ee1
  | 6, 5 => 0x3482e16234637c9f3460836034542b65340a509434073bd233eec38a33be143a339c7d0a338293e133531344334dcc1d32f3ca5832f1191432e0fbd83289e929325ff70832519b9532512a9431faa9a731f6994c31f5e56f31d9d01e319d99df3179ff71316c8d41315e8b563152f94b313b98a83128b03631255c9e30e3bb0230c6730730c1036b30b117c630adda62308f182f3084056f300075bb2fd9e9472fd269712fc09f102facb0e42fa473fc2f7bd1d72f61f1a42f1339232f02b83d2efbc28d2ec919862eb518e42ea1a60e2e9aa8242e9a8ca62e71161b2e4bcf092e29f9062e284f132e099d422e0794482dee809a2dbe63ba2da2906d2d9fcbae
  | 6, 6 => 0x3df8dc6a3db884113daaf50d3d8ece203d6fbd983d67fb903d5665d53d5453633cf96d553cb1320b3ca4834a3c9ca5083c714a063c3601cd3c22e08b3bf165523b49ff043b38de103b2bee223b2402533aef42e33acc6e253aa316733a3bae773a3578003a33b4c03a0a7b0a39d640f339cc69d739ae5ff139ab2092398e074e396c74f23938a8d5392a38fa391e28dc391c7cb838e9325f38da5c2638d53c2738d448ec38c0c70e38789ff438584ab2380a1a0a37d3d8fe37c5602337892bca376c07f43754094336ebd36636663ee93623390135e7b92135dae29e359c7ee43571e9f4356aaa2c3564b8d0353077023515855534e6b67634a0090734868e87
  | 6, 7 => 0x4792ebcd4768ece4474aee244746d45646f2fd0b46ec485246a7f74a46a4e68e469950434696769c469194cd468606aa466697ff46462fa7463ec61246261df4460ecf63456bffb44569790945665d144523fb8544d3349a44ce56ea44b0b23144a256be4494497a4489945a44686d6244439571441f3da143d192ba43cef34c43951abd439320594388078c4324b8bf431deb0143172e3042f73de3428d035441f0a53841ae5c7341ac43aa4188c1e54169a659413d8cb140f5e440408b16233ff7a8783fd9bb9f3fd749383fa373bf3f83a28b3f40ca6a3f2c17733f1826db3ee601e03ebdd55e3eaa30213e9fdc7c3e9cd9dd3e87fac83e4f75373e49a493
  | 6, 8 => 0x501a8337500b3c2b500a7aab4fef61944fe384424faf070a4fabd24a4fa50e8c4fa4d6cc4f887b6f4f6aa5084f6731104f58852e4f1921214e8206b44e7adee24e52b71a4e4f22b54dd79d914dc7e76c4da435f84d9f0dca4d8640f64cadb3cd4c9f68ef4c8ec1674c8880ec4c7b51494c6898454c63b9114c5fb0ae4c25c57e4c17dab44c079e4e4c06f15e4bf12aa94bd22be64bb056664b7af4234b6e0de54ae9174e4ad7f59e4ac220864a9023c44a565b544a4e74df4a2494274a14f2c849b6065f498510814975830c48fa91e048efa41d48e2c852489c5013489b10c648868f94486cd201482b9dc7482544d747e1d63d47dfadaf47bdfd5c47a6f377
  | 6, 9 => 0x57a41dad579c512c579754e857715f4357647bd9573d8064570615ad56f98ab456bde1a756ad6a62569c8b905684d0bf56832b8c56664a68565fc1da564c93565606e48855fd634455e50f0855dcb95355c6356e55ac9802556b85ef554f6acd554c2562550d7fce550c351d54ea5b395493a543544d4f7b54206d4c541ed8c053fd7c6d53d382ad53b9c923538c6ae15389b1ec5375a63353478b6e534617a15334a877531f795753176826527cffdb5200147151f42ee851cda93651c7b8e551be297251b5d46851aefe8d5171b7b9513d89c0512422d95107c7d850ff824c50f4855150de898d50c9518450b93b9b50b0460f50a60a2b505e32f450321f92
  | 6, 10 => 0x6011f9b35ff5b7315ff03dda5fdbe46d5fcf43655f9423af5f681a325f4795795f4013645f3ff98c5ee600e35ed2d30d5eb9536e5eb2aebf5e7723c85e434cd05e2e0e305dff9e625d41bc025d2650f05d1d5c4c5cf6ce0f5cf31f445cce308e5c865a945c4f4d8a5c2e13b05c2dad305c2992345bb39c3c5ba44ac45b0f668c5ae5fc255ae5dcc15ae4feb15ad2230b5ab570fb5aa3dacd5a85f2e95a52c6e95a288e6659f696eb59c0120a59bdc1af599be9b2595e5af25943b8345919e26858fdc3c458f770b158f594fe58ee850b58e6f25c58d652b458c905b058c2679458c15e0c58af97845883756a5806bb18580113c757f58c9057c0103057bcbadd
  | 6, 11 => 0x68f6c7c068d180ae68c5e9e468adf97d68916be6688d45ed688783696874cda568548ee6684ee990684073cb682a51de682835df68281ba96804c3ed67dcaf5867b2d6bd67775da167640716675d84af66dc5ccc66d7558c66bb1336662bd7b86625501266249e8f660dae8f65fb51eb65d9036665b193486594f8d265868292655e10cb6554e91f654f3c7a652c653264ecbd9864a41e316464de7f6432baff63fc720b63f4caac6364442e633877d8632c138f6316323b630f1ff862c36fa26294660f627bb88f6262ee0a62446dd56219f6ab61fc8d7361e8526361e28dbb61c0daf561af845961adfed0612db62360c5e0fd60c0382e60a495d360991464
  | 6, 12 => 0x7316c80a72f94ceb72c460437240f9037225db9b71e4d2ad71b15eeb7190ce8d7190885571724203716879bf715c34da713d10907130a46c712a8d6570e14392704e66fa7017e5a06ff1c23a6fe8678e6f92c96d6f8e96c06f7717e56f47a1236f367d346f0c402c6f02c2726eca9dac6e9a9d966e708f1a6e5dbf0a6e48274d6e120c296dc791a46db314ae6d58f2016d5501d46d51c4fe6d1f6a6b6d0d221b6ca34cf36c8dbea86c79498f6c4f30ed6c10cd336be43cfb6bd84e7e6b6e814a6b37ad856b1cb35a6b17bd386b0301756aa2b0246a6259386a4e82cf6a3262896a078ea169ea2256698d0c2f69762fd469535f3f693f6148693753596925c4b4
  | 6, 13 => 0x7b6c62b47b17bfe17afa3a727ad3bdc97ac68b0c7ac6224a7ac588ce7abf87967a72ca7c7a56e92b7a48dc5d79f82a8c79eed6eb79e457ac79cfef9c79921ad9798ca74e79772173796a729a792fe1c6790be50578f1ea3878e54ab57870e8267824af4278147fc57805deee77d735c577d70eaa77b5d474778f0ba9778900f2775edaf1771a614f76d8e6f276c8e5ef76c323a676a7fdce767716f7762d858e7627cb1775d4341275a40bc0755e5ae5753b0f24752a84957529471774f8dff874cebeb774a13adf7480d3d0747db29374677af474466656743e165d74064f5d73eb4b3a73bb450c73a7b608735aedcc734be359732601b8731dd7b3731d9bc0
  | 6, 14 => 0x83311a81832851d28320c26b82fe8f8b82dce69482abb2fc826787e28261afec8243af01822f41f28227ff8681f6ad4781f04f2081d69f5c81b3d79c81788a91814d64868123352e8117467280f7dc4880ddd3b380c14a4380af5cd180abcf9980ab1a66805f02ef804eb4bd7fda44ef7faf392f7fa9ad2a7f8aae677f5dffb97f2d989a7f2a72647f2808637f0f2a6c7f091c4d7ef39ffb7ed609b17eb924137eb73d177eb02ad47e6481407e5187567deb63337dc758897dbbf3e27daf52587da39ca67da1c2f37d901ce57d809bfb7d692b8c7d12b4f97ccea2b57cad49567cab4ef27c8480f57c4eb5d47bd1b70d7b975abd7b8599947b848e5b7b767fdd
  | 6, 15 => 0x8b91934b8b63b0f38b5ca02e8b53ba8a8b2fa19c8b2dd0538acfdfff8a9281028a836d5f8a51f6aa8a404ee78a237b318a162a8289f056ad89c874a889bf670989887964896b1c7889651a83891a9e158919d9c188ee594f88bd056588a01a37887f5fa988625c368800b46c87bee91587b37f1787930d7b878089a38765ed6c875ce98d873d1d23871dd8fc8703813086ee49ea86ed849386b73c6386a2dc17863bde8386201bae860be58985edaaaf85be3aa2859e37c8858f04658559de4085505a0785407bd8851994ff84fcb60b84d40b6f84c5da1d8498f1d9846eb4d1843bd4ea8415d881840e858a83fb34b183c2fd2c83b745b883b67d78833d4ca7
  | 6, 16 => 0x96a2d67c969ae38d968c901396648c2996391f75960b80a895f7f40795d4f21195bfd2c3959e892d95860a2f95795d769578d28c95464249953c154d94b3aab194580ad793cd9f9493a43e42936d46a0936ca401934819399337e7069306114b92ed4ba092b4184b92a89dab92a4d7e892967d77929678d79223d5e3922202d191ee814d91ea2d7e91c7c61d91a0bc9e918cb8dd91516de091223d3590cfc20d90b3b74b90b151ce908c962d902dcbfa8fcf85108fa338c98f7ba52a8f5b40ab8f3d14788f123c0c8e91f7428e878f0f8e8731c38e6481688e1bc80b8dfb57d88d16dd738d14c11b8cafea5b8c44f81c8c33df348c305f5e8bf7695e8bf3ad5b
  | 6, 17 => 0x9ff071979fd341cf9f9a13039f66b86a9f5f58909f52cb529f1172df9ee91bf49eb86ca49ea170819e7a7c519e4291d29e403f7a9e1510ae9dcd98c69db46c1c9d7e8b7c9d7cd1db9cdfe11f9cd626629cc58c569cb4a7be9c66e5ab9c588e859c35f1129c2602879c1bdc9e9be3302e9bd872909bc0cb719b6b593e9b6a94ea9b503fd59b383dea9a7b68d69a19d5549a0787bf99c05aac99a5b105997d9f7d997cc6bd993f05139934b364992da2fb992a284c98f1d36a98c2920b98bc47b1986fad919847749f982aeafe981e408097d8addb97ce60a297c9fc8797c4344e9752602697509669974979bd972276739716b1ad97109229970c960a96af43d9
  | 6, 18 => 0xa775eda3a75eb3a0a713704da70465daa6f4b12fa6b6bb62a684b1daa677c3b4a671209aa63e9811a634b9a0a5d19baca5d11e0ba5c28b0ca5bd5f2aa5b4c229a57c4049a55f001aa53e18ada51c5f71a4fc6b94a4f59311a4e6c552a46ad70ea44f95f2a44d0fd9a4249164a400ccbba3ae418da38ebde1a34fdd95a3383f36a32eaba6a2f36650a2e43582a2e1b633a2df275aa2ce3168a2cb875da2b11961a29644aaa27e1e97a25b67a8a252f922a22dc980a20ef659a1f3f3f2a1c604f0a1a77d80a150b5eba1454acba144b377a13f42a4a122372ba0e1d551a0d53b08a0baf7ada08e387ca08716f7a07c35afa0691387a05eb50ba04d66af9ff48b65
  | 6, 19 => 0xb065cbd7b0360dacb0328fe8b00ac050b008ff98b002d1d9aff50db8afd0b456af803354af7c49f9af70a53daf4e51faaf4313e3af33b28faebc3a59aea949aeae8e567cae865694ae7f0d8dae5e6c28ae4d1aefae209996ae08a91fadf1bda0ade6ed50adbba341adba12e3ad99ae17ad8641a3ad6508b7accf4f66ab899b86ab856e8dab303c00aacb8ff0aac98d84aa9dcc29aa7ba627aa36928faa226dcaaa0f5366a9f77ac7a9e39ea7a985995fa94d20c1a927693ea8fc8faca8e2271ba8cf18a6a87d017ca84eabcda8246ec5a81f03bba802226fa7e69052a7e004aca7d4ea10a7b6aa4fa7b2cc2fa7b112ffa798fb65a78f0814a78582a1a77f607f
  | 6, 20 => 0xb7994444b7818fa0b780f8d1b74dab72b7065085b6cf437bb67e85eab617019cb60a4000b5f80412b5c129b0b5affb01b54a23e8b545393bb5213178b50e62f8b505e8dab504667db4db6cefb4a1e423b49bccb0b48a7366b4783a4fb41bdfa3b3ebbbb7b3999904b3837257b381053cb3803fe5b36f17c4b36b98bbb34153fdb32af961b32329fbb31a485ab2e81e35b2df4680b2d15bf1b2bb820eb2b16c8fb26b89d4b262fd28b25bb59cb207fa7fb1ed5575b1e784d1b1d84ce1b1d1db1cb19878c7b194ffe4b15e9897b157e592b12d6053b12d12abb10b5ab5b0f079f8b0de7155b0d6726db0cb377ab0c3d634b084cadfb07d5c4bb0717212b066581e
  | 6, 21 => 0xc08a78d1c0067883c005b32cbffcfa37bfcbeb1bbf9be436bf94b324bf912d8dbf8267b0bf6167a7bf4c0df3bf431b9abf28cc36bf1616b4bec30c54bec1868fbe6c9239be44fd7fbe24dce1be09b4eabdcd39d9bdb6cc26bdb4a4bcbd80f729bd629839bd002bf6bccee9c3bcc7f0f6bcc463c6bc9688f7bc7024fabc54e12cbbba0a0ebb4b8ffcbb1fd3cfbb07c346bb02a347bac393ecbab02339baa62ab4ba6fbee4ba3a25a6b9ff81bdb9df50e9b9cddc46b9bf24e6b9b34a3fb9ac9224b99cf09cb99bdf84b9968efbb98e8086b95bbb56b931e05cb9204808b8e666bcb8c1dbc3b880ebfbb8752a0bb841db44b8312347b7e835e7b7c7d168b7b3b732
  | 6, 22 => 0xc936b8d6c927ea73c91ffea4c91a9387c9061393c8ed28f2c8bc31c7c877e7c5c83c42f8c7a43634c71c8981c715adffc70c771cc7086cfac6cbcbf0c66c9accc66432ecc63a2983c63860b5c5fd9e63c5cbfa1bc5c818f4c5b6bf5cc5b0aa26c5920f26c5820377c580489ec57bb48ac5375be9c507ef6ac4db5d1dc4d2fd07c4ba6a74c4abb28fc46be923c469f4bcc4577aa2c455e448c44518aec42d5c2ec41e0c58c3e14ac6c3b6d0a5c3a32d4bc395a59bc37e1b7cc3790ddec2e817d0c2834b11c251d361c2492f47c2449abac232085ac2005825c1f7f9e4c1a38aa1c1a21ea2c1835c6fc17e9032c166282ac12d900bc11dcf80c0cdf160c0baba4d
  | 6, 23 => 0xd11a8567d11241b8d0af6dd4d09b624ed082d7c7d06a7d21d042eeffd02401b1d013ffb2d0087832cffb98d1cfdb01bccfd34420cfd2ad51cfcbf3eecfc4bc01cfa901b3cf4eb4a8cf151eefcf1022a0cf07779bceed20aace9f394dce900a5ece8acc57ce535139ce46469cce1e91c9ce1c5d08cdb695dacda4c8dccd144f15ccf00397cc75139ecc6047d2cc59c83acc4d77c2cc3c7f4ecbb28be9cb975ab3cb936ccecb8e3735cb829b85cb63b748cb3968f0cb370373cb09835bcaef5cd6caea9644cabb2853caa7c88dca5afc2cca52abf7ca4256e5ca3a6bceca1b1204ca10c0f8c9fda218c9e0f250c9c7b516c98c361dc9570baec956dd3ac941cbc5
  | 6, 24 => 0xdbaae4e7db71ee7edb6b4eb0db5aecaddb55503ddb32cb6bdb2bc58adb13ea21dafec3e7dae5836fdae42676dab4c1b2da9c9c8bda89d9f0da7a3d0ada6b93a9d9d43574d9a7fe54d976e3a4d96d44aad92a3558d908a030d8e8c029d8b4ee15d87e4608d8534a6bd829a178d8239297d8077a85d7d9ff22d7d1a5a4d7d09b3dd7b7651fd792aaead76592c4d6950074d671f4bfd6467d16d5b9f9add5908825d57dd89ad4fa7943d482c383d44fcaa6d4268c8ad4201d1ed3e33b88d3ad0de6d3a58412d377850fd36b307fd3551ccdd33a790ed3229a7cd32203add302400dd2a2a0b3d27d11ded25ba56cd25733acd196a241d1715c1dd159016ad12bddc4
  | 6, 25 => 0xe4d5abeee48cdc77e4704c9ee42122b1e402c21ee3d93edde3a44e27e39fa026e3775584e36eb5c0e349d21de345b4dce32781ffe325ab6ee2edd61be2d45d72e2c9db56e2c67b84e26c3903e269044ae22e214ae21a3f52e214b9b9e1e46545e1cf0aebe1a48a4fe18bdabfe16d7a84e15a3677e15508f5e122397de0ffe9f1e0f83345e0c63a42e09bdd95e059f5b9e0120207dff71dbcdfeda4b3dfebd1aedfcf816cdfbd70d1df90d1e2df8ff24ddf821d39df6f2322df66f12adf4366f5deacec50de772eb3de666465ddddf8d0ddad7359dd93eb79dd621883dd53e30ddd34499bdce77dd3dcc3a4f2dcb37b25dc943f54dc121738dbea9b31dbdcf146
  | 6, 26 => 0xedb5bf10eda2a1ffed7c80b3ed7a9ed4ed4391caed376bc3ece2f8ceecda12fbecd2adc9ecbcbfd3eca1f8c2ec92cc0aec7f062fec4ddb83ec4327faec16e3e1ec1085feebf938b0ebf44105ebf3701bebd4ade8eba8f1bbeb523aeceb4987d9eb06b406eaad2e7dea902df2ea7abf5dea744dc0e9e75178e9e36613e9df7989e9ca96f4e9b3e61fe99d8a4ce99cf978e98ff635e8f71226e8bf70b9e8af1290e868abd4e83b2f9ee805798de8034ffae7fcf376e7e6b1b9e73aa1c6e73a01ade7383069e72fe04ce709ec39e6d18551e6a263dde6a1530fe6a0a0b6e6775f4fe61fe171e5a5d7f6e567d70be5514195e5307e86e5237dcee50745d4e4e530df
  | 6, 27 => 0xf7687644f75bb3d3f74a156bf73d0b7af717e83af7151687f6f65b19f6e9dcbbf6c107c7f6bee1d4f6b5e703f67ac6d2f65e095df5e8ac2cf5a0ea9bf58854ecf535d4def497fb18f489cb05f414322bf4073968f3be35adf3801733f366cd84f3536250f338b215f2cb78d8f2b88174f2b40e1df230784ef21f72fef20fcc9df1e8a254f1dfb71af1b555d4f1af2564f1a25ae9f16c2f4cf13a74a9f137e23bf133bb46f0cbe5cbf099be39f068d891f05d80aff029b834efdd3853efcacb4eefbb1891ef96ad97ef4cd18bef3838fcef362d54ef14601bef1032abeea19148ee9983a6ee908421ee573519ee408709ee3af611ee259996ee23debdedb6f9f3
  | 6, 28 => 0xffbba740ffb6ba41ffa89875ffa3ccfaff8ee1d6ff52034aff455903ff401c19ff2d688cfefee09efef2b3ebfea975f1fe93e323fe66fc6bfe44338bfe214d9dfdf2ee4ffdcf2c26fdb3a113fda2f615fd90d7d0fd5d4747fd1e2e4dfcf3f22cfcc1e8aefc72d731fc376dc2fc2b0dabfbe7c49afbd848e7fbab1b50fba9c0e5fb9b8740fb6ff64ffb6a01fafb50fe25fb102be2fae231f1fad97269fa82850bfa6a6548fa35fe19f9fc6be8f9fa532cf9ec8f44f9d2e8e6f9c8cd3ff9ad3802f99168d0f9386295f8e4b083f8c81a78f889a2c8f881c38ef85e2a97f8584b56f8055e75f7dfc1eff7d0a10cf7bcdf4af77b6c51f7772e5ef77033caf76bd6d6
  | 6, 29 => 0xffff9b07ffe3fa89ffdef60bffc22d8dffbd0d8e
  | 7, 0 => 0x258c480e249ff5e022f48f8c2200a8ef21c99be521a8620b202fbf561f7d4f3f1f16380d1ea802361e50a10f1e3bac671e29e5df1ceeb5ef1b8aa26a1b25f3a91b0173181a79258e199f5f93184e1a8e17aab85b1701e541162a946a1600da76151f252714e17f6b13f52d3d13195c25116b7904105d54731058cbbe0fec26080f837eb50e7383530d59fc0a0d0dfe170d0d3a280cc122b10c74e5bb0c6da9dc0b9f98b20afc43060ae593d50aa4161f0a4d82f50a26f5fd0a03e2b509e2bbbd0974d4bb090f6918090d6eb408f6698f08211c8608088c3707c232ef078efde60728aace06257e5f055409fa045f366803732ac503254368019d2ee6001d64ce
  | 7, 1 => 0x4cee56dd4c6898454c67d2ee4c5a1acd4975830c47bdfd5c472e25f7472264c64543d8694523fb8544e04f8d43e318934318489242b0cbf64298ab7f428d03544207508d41cff51341690f40415bb28040b192b84093c2374043c9fd3fdbc0b63fd137863f4a3df73c94afaa3b26db903b1e5a1b3a490d123845e13f372bad46361f6a7a357eca0434b0cb8f34a05d4034868e873467e4ca3414ebf1341309da33d80d6533445ff732d3405c3216e1eb315e8b562f96325f2f36eac22ec78b8f2e71161b2d4ee8da2cde55712c56ab272c5545952c3561912b490f632b00d0ed2a4d93002982f0a92941749e281e720c2780884f26a5cf57266c889d264668cd
  | 7, 2 => 0x78a547bc770f4e3f764585d575ff193a73ba35cf736c0bfb704feb47701649ba6f89a1c16f54f8096f367d346e312aad6e1e5c2d6d5a53076c18702d6bf2120f6be726d86be43cfb6ae1d4516ad94e75696d303769676b8f6894e69f65d90366656abff264d14571648bc13a6432baff63f4caac63bbb51462f72036625700df618cfab160e4e3455f84236f5ef517795eb9536e5e5072d55d129b915c34cd135c2e13b05c2e03685b7242625b4f406c5ab570fb5aa47af95a9c45fa58debd5458c2679458af97845767f31d57661a9f569c8b905606e48855604128545eb2a0522a38b651db3928513ae43350ce08e54ee56ad34e94281c4e0ae47e4dc3a3e6
  | 7, 3 => 0x9fcc52739f4e83cf9eb86ca49dcd98c69d7cd1db9cf4740b9b6916489b291c169a610ae79a2d7b7f99dba3bb989ce8d798630106965d278f964b5a88959813a09546424994f8933b94c2c69793cd9f9493b7475f9398e02493788b2f91c7c61d91223d3590b3b74b8fd54a878f9570a78dd2e6d98c9e72d38c58e9438c461a4b8c115cc38af602e58a836d5f89bf670988a81302889a1c7687cc21bc87c4cf6d8734170386981ddb863508a8839f2b3c82dce69481f029b7807787027f5bec7e7f482aa17f2d989a7f162ddf7e71ad8b7e190e847e17e89f7d5c793d7d2e058d7cfbddfb7ce14cc37bec58c87b72526d7aa2b5877aa1ce377a04c1c179cc812e
  | 7, 4 => 0xc522e6d0c4fad20fc4ba6a74c4821a33c41b66cbc33ee7e2c2f4f898c2e94eaec0a4267ec0662372bfe4b3a3bfced975bf55ea1abf431b9abdd900b0bd32e713bd299b96bce62531bc20aa84bc0693bebaa807cfb9bba6c6b98e8086b8e659bdb8a22e58b799c159b762f0afb6e4533cb6ae09a1b5e349fcb53566ecb41bdfa3b366aacdb331484eb2b1ba1eb1419ff1af59c7e4ade2fa2fadd8816dad5db9eeace40d3fabe51739aaecc24aaacb8ff0aa9dcc29aa213212a9df3dc2a99b710ca8c42078a8a88f5da84eabcda7d24483a78f0814a6f26c63a6a2b5e6a5a6b4aca4a088c4a45b0436a443a8c7a2ce3168a22f745fa18c6593a15a27569ff48b65
  | 7, 5 => 0xeb6ff03dea902df2ea290f74e9a3dbc4e8df144be88e01bae884c7c5e631ca24e5c07ab4e4b9276fe4063d6fe39fa026e2f6cc52e2b34df8e269044ae251e373e20eb7c4e0c3f1acdf155b97dec5635dde17f42adc6c9a6ddc66beb4dc4db2cfdc0e4c9adc072e4edb2a61e6dae42676d97bde48d951a140d946d8ecd8f0e129d8534a6bd8344ba8d6950074d5d7a2ced5653317d55cb1a2d503f40fd4876499d4201d1ed33acc35d0acc847cfb7b15bcf291408ceef2316cecfcd40ce8d4acece52c4facd3587facc603af1cba2ea2cca5afc2cca3a6bcec9b67325c8fec4cac7862215c70ba5d0c6adaa0ac67374c4c66c9accc580489ec53c7be8c5375be9
  | 7, 6 => 0xffbd0d8effae031bfe156072fdf2ee4ffde5dfd5fd6f68affc6db732fb679e49fb17a60ffa8b0680f9818a2df93a33a8f8267fbaf760da4af609668af414f67ff3dbecc8f3d9f264f1e8a254f12017d5f114d409f1063df3f01d1233ef882dceeefb8f7eeeac7819ee994bf8ee22fab7ed2257f0ecfb3426ecace8f6eba9b53beba23326
  | 8, 0 => 0xe269044ad5d7a2ceceef2316b762f0af9dcd98c68fd54a8762f72036569c8b9034b0cb8f21a8620b202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20080000d121080c008418a40c00204842030020242101800c430080c2c68900600002100e2030001003101b5480304c000080890406001200e2030010801101800000000140040814406d5200023000001007101800123248000000000006d5240063000010a421018008430080c000000000344304c93006aa0064980000000000128a6498860000210062036a9000318030500324c000000000004c9410c1300
  | 1 => 0x20062901800c9008800006890840c0034002203001820310180000000000006298040c004008520000102041018000202880c004280c40000404842060000c05101800d010480c0020880400000080e203000a00510180105324800000301440c00344802000020860900000c9018800000101440c003200e2030018a0710180002038818006000c40c0021484206002006490000085324800000501c40600400c9203
  | 2 => 0x40818008503880c006001c406000180e206000220510300051038818006081c40c000280e2060010207101800c400880c00000042080004848203001220310000012214800004200440c00310c0206001820510000006028800000100c406001040e20600182601000004d12080c0000108206000080a2000002207103000c502880c004080c406000000000600122201000000012040c004000c400000000a103
  | 3 => 0x19205101800c1324800008018a40c00204022030018042903000c5310818006498240000300062030012203101800003244000064990406002140a2030000c07101800c002880c006000c400000400a20000182051030000201881800629884060034440200001a2021018010813480c0086082406001200220300192011018000031040c000700c406000080e200001800510300050008800000019220a00200c1200
  | 4 => 0x1824090300101324800002000c400002140e20000200469018010810480c006481c40600000811030018a01103000c032480c006889040600244c020000000030830000001840c0064988400000000210000082051030001101880c000881c40600420c1200000000308000006038800006400c40600314062030012201100000810188000040004400002400620300004031000010831480c00070144060021402200
  | 5 => 0x10803103000c521080c000500c4060012448203001a00310180090018800006281c40c003240e2000010a40900000c0038818006080c40000000841060008203103000d0028818000018820c0020402200001022090300000018410002880440000340022060019060101800c530080c008001440c000488420300192601018008501880c006000440000304062060018801103000c9214800004001c400003100a203
  | 6 => 0x188031030000a018818000001420800314062060000001081800c102880c006488040000340412000019001101800c500880c002489040c00324c82060018005100000c10088000024082406003040e203001a20310180040038800004201c40cd5400853000018805103000c5310800002801440c001200620300192031018000a038800004081c40000214c02030018a05103000c401880c006081c4000010002200
  | 7 => 0x248830000032440c0000180200002040e206000a20510180000300418000010220000104022000010a0710300000314418000001c20c00000c110000000408830009010480c000008220000000c5100000002088300000310400000001420c000000e1030000001083000003244180082192400000000e10000000608830010013480c006010a40600324c020000080051000008500880c0042014406003400a203
  | 8 => 0x2081800c9028818006881440600000481060010a0110300091018818004201440c001040a20000082031018000013440c006880c4000034485200000a20510300000320418006281440000324412000019201103000002144180068804400001040e200000000508000000214400000008220600000c51030000060881800d1028818000010020000000c010300000428818000032040c0020814406000440a203
  | 9 => 0x204062060010a03103000c5008800002080c40000000491030000046881800c9018818000800c4000004406200001020510300085028818002081c40600314062000012003103000d1018818000880c40c0032481200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x18301801030041601050041201008040000000240201008200207008180a04018080200
  | 4, 1 => 0x5804010a8042a030600828000084c240108840020f00838060c000040201010041a03
  | 4, 2 => 0x38010d8400c1a0806402050105402000c05c0201
  | 5, 0 => 0x188046026178245c12168485814158241213150a450271309448230e08842200f8043c1d
  | 5, 1 => 0x200fc123e1e84874011e08c243b030e862311c8e046371b0046a06008ac6812198380232
  | 5, 2 => 0x251241209048340c480202412011182402061d11c3646059145c01220048843210248041
  | 5, 3 => 0x494c7c1222024a4011e920a23a1d1409e01150d0480d0684856121f0749c0106934984b
  | 5, 4 => 0xd91cc23204980024d090e8be5e04974b85b2d02824122c9601a012c15cac55008d0a82f
  | 5, 5 => 0x5848246b35024b02b048240269009a03a4d15848246733024ca113202424631d1882444
  | 5, 6 => 0x68481a75048040c12091d0e6721d1c4e01237824dc09220f8020d368f4d843360000c2b
  | 5, 7 => 0x26a00120d07018b8013f804fc321b124d00112048fa013e1ec123e109e8523e3c9e0ee76
  | 5, 8 => 0x3ca1cee86068a45e09429b412400d0483801420c42a5809035060104a085c09248348e81
  | 5, 9 => 0x59e4548e46910880d46024168b450081c0906805142904a247488009cc24212c024f21d
  | 5, 10 => 0x3f0041285048741275070f8882e048b09a94499dc2a12492447a041524024543623c243a
  | 5, 11 => 0x1992d14470324854474c824b8834383866314c17046264b80424962e140682406a542a83
  | 5, 12 => 0x2e039242a04a812a314f910248a2e004989e480f002124e915389b04a1c1a3a23a680248
  | 5, 13 => 0x1988c923353018887852804887f520054609048483031170d8363a00a888e0e1e82412a1
  | 5, 14 => 0x20a243c12092a14e8d18074ec0d11878261e218d8e609371d8748b090004606162680244
  | 5, 15 => 0x57ab95a1216011583224970602001024b03a1d2ac1caa150041a0917a500c6c008b55273
  | 5, 16 => 0x5a2cc3409092c88e361f0482401238ccc80d048ac007721a0c02b12e0049c44581005647
  | 5, 17 => 0x22108220e4a1110686489c83a1e3b805722a5c0fd6e01008a9060b2688c78b65a805440d
  | 5, 18 => 0x5faf8923a00af402b632048381300925782d5d99012012198c28090306d200100a797479
  | 5, 19 => 0x49b83a705c3103c58090f9860100a898409320358223220342400600350409008015844
  | 5, 20 => 0x1d00430ab04b1c3632008f85cc6091dc48be00824166c2e86c1c44048058a4d11848162a
  | 5, 21 => 0x178e87c015b130240d658059406510241c15000383e825b2499212498a82a010c320c679
  | 5, 22 => 0x371119c09118b07433049b51ec8170859a410e8047457071dc5acc0908ce42a06875746c
  | 5, 23 => 0x7025a40603078022a4aa08cc4d68804122b4f20c02831d1d42ad02db3c5468009ccd854
  | 5, 24 => 0x243545633068b484171898560783084926d436b4c922f2b8bc7c0109048346e318b4f001
  | 5, 25 => 0x6da842a064a88c3a154f368240100910585419b651a060d04906d8128b9ae2f073593c09
  | 5, 26 => 0x6e848120d00845b8a70490c240d048547409030601a7e008e8ee0b159d42413150342412
  | 5, 27 => 0x152541aba0682c7cc8128248896452441200048a90ed84f2858c44093184c4e54834243e
  | 5, 28 => 0x631f802af10a48b0df00a682495198758a4413024884421834861d19898b0643d28834de
  | 5, 29 => 0x222cc880939838026c0083854e30204934765c0d9c40d0da4402781f319760d00b84c6e0
  | 5, 30 => 0x92447c1214910e6441535c5c1206ae1cce5008f87a3e4682416e43f29c0230008dc3c0b
  | 5, 31 => 0xd
  | 6, 0 => 0x21a48022d073b5808a069981a09760a9209075834482a06ba9d20974100b0e73b125b640
  | 6, 1 => 0x7902448ed0691080017682488ec78bc01a1f779b81a06223b82401490a402e706bb42412
  | 6, 2 => 0x76b75628300aa05c4976bd012011d0e81a447983920c63b0a9d076223ac1a4976b25de3a
  | 6, 3 => 0x9d9da48480d824ec223d56283203a0241f3b004741f498cc74f149bb5248b49109daec
  | 6, 4 => 0x6b19e8ef7c8d116f015155f00b04900803b158e8247656a49d0f7481b824f621a2c8876
  | 6, 5 => 0x2e0e8800106a2c8c4524bf074013b24920017dbcdf412761108440068e9da3a00901e001
  | 6, 6 => 0x1d1cdde06743c1f440248e86a3a090241a9204824740122034684445a4d26f57e9013c76
  | 6, 7 => 0x491d81a44493fc1aed0083526e8480c012210fbd9268b00a4002b40e9e4880d26bb5f2fe
  | 6, 8 => 0x8119202260910088093b025da922710053000922c249274248ecf52224c464e2c0d1d4ce
  | 6, 9 => 0xc10ec1248109ec0d81848743a1d125da3a49a4de0125a11120f62899012440936c8801
  | 6, 10 => 0x24b9dec122024cbe42292bc9c9204910747606c1120014324dea01068248844223b5d105
  | 6, 11 => 0x200343ee81d3b5ea8a3b24c0c40493b124126dc0837075a048930600998881820025fc09
  | 6, 12 => 0x76a4084927687d243385acdda6e6cc301b0385c28ec1d2211084db849d81c063383a1044
  | 6, 13 => 0x4183516128187dda646d8061c3e15849da8b85825243e7582c80767f22d250d00badd890
  | 6, 14 => 0x93b402900f9241a93499d10f0a7aa420b07499bc745c7b1b90e44760e8250321079243a
  | 6, 15 => 0x7687d242a4942c8876879241b0e5a0260e8b1540dfc122210210db810256a8b76bb1e876
  | 6, 16 => 0x45a2c802d26be4850e3b24e17113b036206c84bd1269324834d8120304884930922d2012
  | 6, 17 => 0x681920441d22d303e76a4c248b3b3b124362204924ef842b874097aa422444741111601
  | 6, 18 => 0xe8c5e81f3b910130b298ea060975910161b76a4e16406dbc4740d58871e29245c0c7484
  | 6, 19 => 0x4804a2a015a24847140482488fa1d1101a4049061f2761d22088eb18bb4ecf54826226f4
  | 6, 20 => 0xea6116f645910243a263d04c8e202012502223b4020d24a2a2ce816900ec1e1d0361703
  | 6, 21 => 0x768341206072d116482e111243a3b0e9f24449848e6f4362487a8b45a2d16e31d3a8270b
  | 6, 22 => 0x78a5c88011d24c743a6dbd4ed031d410ed0e7684892ed7f26210e78b8a4029209121d692
  | 6, 23 => 0x1080624424c3b412f518911ea24178188812581088049198e916ea091d9300606c282483
  | 6, 24 => 0xdbd5ce5849b85270879834880175bb47473248341aa200bd4ec4e24825ea1f82429b664
  | 6, 25 => 0x753ae14097d04854930fba00212492d21c0d0907d3e12789d8031a45c64750745b6c8118
  | 6, 26 => 0x3b1002401480e9163a200e9160949ba1211b1a8e9e0933c998ae3a84a482433483bd68f5
  | 6, 27 => 0x21108890b53271d812091003c0d22110fe9285101b61274291d4097804968128191074ec
  | 6, 28 => 0x22024131c1ec242412821d8803a4910c3e01093485690030b52455499108709850481a3e
  | 6, 29 => 0x939c244985bd4240d41bb58cf32f804800d4c1863a900936d8c8b498f8267624bb5b692
  | 6, 30 => 0x70347406450a4aaf949925eb027c834022f484392444839103e3404bb1262d3b0492040
  | 6, 31 => 0x49124ed1e3b17dd91224824487633049200d761001ac5203a12638483e4023a17135d83a
  | 6, 32 => 0x32005244441035da431d08466ed06c7c74b4760ad16907abe402ed513c5da0d3b11080f6
  | 6, 33 => 0x7a82c131c5a3e4804e26a41d40d4c241ece806a40120d048d8021249a4880921d3f9d012
  | 6, 34 => 0x2224c5e010691074f3058aa0e774984888904939dd0907404824f61d04a06767f07d208b
  | 6, 35 => 0x1524090262204916f545c84b0127ab7488492f90088767b248cce8203d00cf4499264040
  | 6, 36 => 0x481824060f8e888620924c7a90091ce3efa911d83e44068e87449068e8749237384ec92
  | 6, 37 => 0x490188076068ac688b2e03424f50900412903b3b4564916a4a150b5f2c49212181d83e42
  | 6, 38 => 0x3b3a0883e221d803076180413237f2d1b63a04bad20bf6e9da168b3b0e9200922035ce3a
  | 6, 39 => 0x311124927abb8743285804249305bd520db498e81a98034107440400481309093ac1212
  | 6, 40 => 0x201d824c70d89168eb093b1210a4924168db871382444248e888e833035da1245825e103
  | 6, 41 => 0x49a2d263a743a116f92022c36eb43849b6db04a4d210a3b2b9faf57a3b0020184a49ce5c
  | 6, 42 => 0x4936c12db1b3f802f003428880d458ae4c1f92c92163a09260d84249911d86c8e1b002ed
  | 6, 43 => 0x58990dd0749910122376c0c25123b07916092207c80768404812762712402f304bbde201
  | 6, 44 => 0x85bce5444188e8800975925e8761d124630a4922c2529490043d2800bb1def57449c128b
  | 6, 45 => 0x74424ece87590802011d1d9d009221e516442c0f4752b8424e1107498341a4006bd1fd05
  | 6, 46 => 0x332609a9319909eaec490e9300d4e885ec935a110248b75849261f76b3c023a669d87412
  | 6, 47 => 0x9025b6440940a14e80f8e8124445a4d06f173a70129224922163a0920c88295a03412fe
  | 6, 48 => 0x87170b6921882474e827ba9241f1d0e9d60d8184824923b22d26012f47d303e7b0908844
  | 6, 49 => 0xebccec127a824128b3b0341afd03034661b45c080876220f9ea44963b52009843582483
  | 6, 50 => 0x480343ef378835ec773607c2490168c1f2013ca4c1a765a36e152d3c824c81206b692644
  | 6, 51 => 0x7b1101258068ea080d8280422016e048028324b6c74ee2222c80ae4942dfc26840347508
  | 6, 52 => 0x630ea069073bea120d108e88498753b1fa44093d524eb0f0e81a4006a4874ed048b48809
  | 6, 53 => 0x1a154130b85bb61c4421824120d8404925124592486ee6d824801218920888b04911268b
  | 6, 54 => 0x45834f2fe07111eaea4524d20fd06839210a45439d609090f92040068e874121d3b1d840
  | 6, 55 => 0x758f4129222241eaf504818804824b6c743600875ea8b24badde0d223b65f049722dda3a
  | 6, 56 => 0x6bb920ef84900243a76cc1ce765a24080b7742292040048e8ecec06824e60d7882424ed
  | 6, 57 => 0x3b0491e0d85bb208291d260123a490487a0422110844085a49d0e222101faf6068487444
  | 6, 58 => 0x90483d48040
  | 7, 0 => 0x220e874ed221d87509850e9264906c28743a7681889077f3c492f006bb48801480e8880d
  | 7, 1 => 0x22420743a1d0e8743a1d429d09306900ecf6788e880f0480e8750e220e9b60649bb4883a
  | 7, 2 => 0x4987c741f2224074f606835ea3a223c5263a760e81a0d030e930901d111fcf906be424ea
  | 7, 3 => 0x7f3a1d60949a401b0e06911de443b2496893068e888010311002f0068341af91d429ce76
  | 7, 4 => 0x2203488123b3a888444587c1b0b45912068b6d901d48b2224880f4220ea1244068361d07
  | 7, 5 => 0x6c2c883a5a035ce9822035160d068e81a3a45bb41a448439dda0d1d018743a7abcc1af6
  | 7, 6 => 0x77834920d09110744424910740d85a4121031d11074921d03424441d035e83a5a0e80d0a
  | 7, 7 => 0x738e91644200e916097b101e23a78c0df24448240889079badec92768e8743a76a4a0e3a
  | 7, 8 => 0x7783488441d3b00276789d9e644223c01af506bc1203a068341a3a048e8883a1d0361492
  | 7, 9 => 0x2207dd63a77a48923a221d8884406835f2ef78110740d1d110744406910749374261d00d
  | 7, 10 => 0x76b6d244422111da441d112130a1d1121cf42241dfceb45a4dd0763b22c741f068341a0d
  | 7, 11 => 0x691012ec8400610f41d3d0740d798341a4406911d409220ea1244799da060d0fad1d43a
  | 7, 12 => 0x1d24c88060690168127c911e83a8703474062222cece722241300606a2c1b0b0684a16f5
  | 7, 13 => 0x40
  | 8, 0 => 0x6910883a220e81a441d0e8740d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 2 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 4 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 5 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 6 => checkCutEntry dom_23 roots_23 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 86 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 86 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 568 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 560 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 568 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 949 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 944 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 949 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 270 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 256 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 270 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 20 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 20 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_31

def target (x : Fin 6 → Bool) : Bool := (3616990835104164364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126055__k11_aux

theorem PEqualNP.Outside.V_meta_126055__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616990835104164364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616990835104164364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126055__k11_aux.upper, PEqualNP.Outside.V_meta_126055__k11_aux.lower⟩
