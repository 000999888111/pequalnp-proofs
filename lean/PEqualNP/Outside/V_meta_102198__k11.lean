import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102198__k11_aux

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

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xe0a0e0a0a000a000c000c00000000000e0a0e0a0a000a000c000c00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000cc000000c000c00000000000ffffc000cc000000c000c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffe0a0ec00a000c000c00000000000ffffe0a0ec00a000c000c00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_111
def pairsG : List (Nat × Nat) := [(13, 77), (14, 46), (15, 47), (15, 79), (37, 101), (38, 46), (39, 47), (39, 103), (42, 46), (43, 47), (44, 46), (45, 47), (45, 109), (69, 77), (69, 101), (71, 79), (71, 103), (73, 77), (75, 79), (76, 77), (78, 79), (78, 110), (97, 101), (99, 103), (100, 101), (102, 103), (102, 110), (105, 109), (106, 110), (107, 111), (108, 109), (108, 110)]
def r1sG : List Nat := [13, 14, 15, 15, 37, 38, 39, 39, 42, 43, 44, 45, 45, 69, 69, 71, 71, 73, 75, 76, 78, 78, 97, 99, 100, 102, 102, 105, 106, 107, 108, 108]
def r2sG : List Nat := [77, 46, 47, 79, 101, 46, 47, 103, 46, 47, 46, 47, 109, 77, 101, 79, 103, 77, 79, 77, 79, 110, 101, 103, 101, 103, 110, 109, 110, 111, 109, 110]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [78233086013029, 78130411023949, 42946575813934]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x11726744
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000ffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x234756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x28c7faddffffe000ffc01ff0f83e1f0fc739fcff36b583ee28c7e000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6bdffaddfffff099ffe15ff6fc3ebf6fffffffffb6b58fee6bdff099
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 46), (26, 90), (30, 62), (30, 94), (38, 46), (42, 46), (44, 46), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (74, 90), (78, 94), (78, 110), (80, 112), (82, 90), (82, 114), (84, 116), (86, 94), (86, 118), (88, 90), (88, 120), (92, 94), (92, 124), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 26, 30, 30, 38, 42, 44, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 74, 78, 78, 80, 82, 82, 84, 86, 86, 88, 88, 92, 92, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [46, 90, 62, 94, 46, 46, 46, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 90, 94, 110, 112, 90, 114, 116, 94, 118, 90, 120, 94, 124, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [94790437449328, 94687758020698, 112520867753584]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xecf36de
  | 5, 0 => 0xd19c7bab52132857
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0111111111111111111111111111111112aaa80002aaa80002aaa80002aaa800055555555555555550000000000000000aaaaaaaa00000000aaaaaaaa0000000141414141414141414141414141414142200220022002200220022002200220055550000555500000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x1f582ba8c5
  | 6, 0, 0 => 0x1deb46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83c0ff06f36836e6d3f003ff1ff8efffffe0000ffc001fff0c7338d8e5d30000e602f003ff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3d2ff47f76976eed7fadfff7ff8effffff5b8affead9fff5d7338dae7d72152ee47fadfff75b8a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(13, 77), (14, 46), (15, 47), (15, 79), (26, 90), (27, 91), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (37, 101), (38, 46), (39, 47), (39, 103), (42, 46), (43, 47), (44, 46), (45, 47), (45, 109), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (69, 77), (69, 101), (71, 79), (71, 103), (73, 77), (74, 90), (75, 79), (75, 91), (76, 77), (78, 79), (78, 94), (78, 110), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 120), (89, 91), (89, 93), (89, 121), (92, 93), (92, 94), (92, 124), (96, 112), (97, 101), (97, 113), (98, 114), (99, 103), (99, 115), (100, 101), (100, 116), (102, 103), (102, 110), (102, 118), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [13, 14, 15, 15, 26, 27, 29, 30, 30, 31, 31, 37, 38, 39, 39, 42, 43, 44, 45, 45, 48, 49, 50, 51, 52, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 69, 69, 71, 71, 73, 74, 75, 75, 76, 78, 78, 78, 80, 81, 82, 82, 83, 83, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 89, 92, 92, 92, 96, 97, 97, 98, 99, 99, 100, 100, 102, 102, 102, 104, 105, 105, 106, 106, 107, 107, 108, 108, 108]
def r2sG : List Nat := [77, 46, 47, 79, 90, 91, 93, 62, 94, 63, 95, 101, 46, 47, 103, 46, 47, 46, 47, 109, 112, 113, 114, 115, 116, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 77, 101, 79, 103, 77, 90, 79, 91, 77, 79, 94, 110, 112, 113, 90, 114, 91, 115, 116, 93, 117, 94, 118, 95, 119, 90, 120, 91, 93, 121, 93, 94, 124, 112, 101, 113, 114, 103, 115, 101, 116, 103, 110, 118, 120, 109, 121, 110, 122, 111, 123, 109, 110, 124]
def mpG : Nat := 0x3fffffffffffffffffffffff
def pool6G : List Nat := [67204852379694, 86137287028301, 98317911355482, 91720342462064, 117781883924045, 112525396766821, 93721411595853, 66221304925486, 98317410905712, 95894259969637, 94790452468592, 42946843537454, 95791581392986, 115815107669616, 78130676920397, 117884960272485, 117884490510437, 95791648501837, 101289242209886, 112525161868901, 101387521183088, 93721005546096]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 24
  | 6 => 382
  | 7 => 1947
  | 8 => 1218
  | 9 => 61
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xccdd8817927e0e7411001ea9
  | 5, 0 => 0xfd87ccd3f029d95aec3ef370e37b13a8d13b8b1ecd955d54c8f21721c7745592c682eeb0b9ce20beb45cbe01afcfd45691fb18dc6c94514463084b725f3e3ca559d1ac41591f6629470f16c832dece362f5d0c2023d518ac0db1e7a901409ca6
  | 6, 0 => 0x2d0eeafc2c5aabf92c0753bf2b0f807c2a5fe5f229473fab28c897682883519d270d9af62554cb7b253c766322b24235222debe121b7d722212a0d392125599820fb49d2202af72b1d7b666a1a52723219d67d0d1952af83190401e31849ce9517f6bf5a17e4f428172c972316acae3814f3f428149dbdfb1486977c14820ea51405b83b140494ed13cf44f913beb7b61348e38e133958aa11cc76e710e23e2e0f4255c90f1a39050edf522b0e62b4950e49802b0dfdc9e40db06e7d0d40be1b0c6103a70c5bef740b0a5f7a0ad7278f0863b3ff0814510006a787cd0648e933061ee6bc0425aabe03eb20ac035738af02e36a52023b238b0207ef2c01c6b552
  | 6, 1 => 0x520797155192e1584ffb64624e3ca28f4e1284f14db3b1f74c1573b74baef9904ad473fa4a8180af4a722e714a219f004973901c483bc90947bae548468c21304525d655442f1a904320af3f41eed2a141db439641b6d7b94188c3bd406b1781404264fd3f2916b53eb59ecc3df386f93ddbb5d13d4adaa13bbdfa3f3ba1f7003b720c7f3b074060396b60a138d4a83d386e5ce63855afb037ea9a4a37e1ea7f37dbcef537b555da37a0bbaf373c925f3701c37136d5b77a3679b01d358bcbd43521f6df34dac273345d97bb337beae33220154e31489f18311e6e9a30f33ee830d6b87e30b6e0fe304a38dc303a16d8302a7d072f9097362f4399db2d266f0c
  | 6, 2 => 0x7df38ad07de191a77c2d56747ba544237b80659179f5db2079cd74b178d3608f78cacdd3789afcba780b706f76e0827276d3b5217680a13d765218bd7616abbf75b9ee207521280874f4312e73036c7671fb1f4671497d076f757dd26f6609b36f617d356d7af02d6d68f0006d484e216c06cb486b9505566b4bfb0168edc65568223d0b67b257b6675c98386479285a63b0975263562bd46301649a622bb4b86099f8f960468088601e514f5f93c5ed5f0ad68e5f0090775e0cd01e5ce2d4e55cb52d155ca5c0405bbe0abb5bab3b2c5b3a94025a38cecb594311d4591643f2591270ca586ed32e57cc0bcb575b64a156418a0f55f1f0d754a68924543f391b
  | 6, 3 => 0xab445a1fa8e1d684a8d305f3a895137ea7f9c59ba7b4ab6ca730fb40a66d0d72a4416bbaa3f1591fa3d57c0ba38b7b3da22570dba224aebea038174b9fd635639f612b6d9f10b2649ef51ce69aabe5bb9a67cf549a584fad9a49454399a6be22988976e1980c1bfc97cfd25c975c3939965048c595f225009395579092b58e1a91b4c06d916901ee90952a70907e80cf907c231a8f53a7978f2c8d618e427e658cf978fa8cdb9e198c08b4d68b72df238b1a039c8b01b95f88abdbf987bad80586a30823865e3c6785cc9372858214c684c119e584b558c683f60577836b2d9e80f48f6b80d62965802fb1347fe8ce9e7fc6f6717f5a38e27ed0f1177ead8f91
  | 6, 4 => 0xcf8ef8ecced0073acec49cddce854d27ce28adb5cde12d76cdad8ca9cc65880ecc051a96cbdd043fcb07788bcaca242fcab14746c99ab2c4c8f59730c8d866c1c855d5e6c7cedc68c6f4f36dc6d2baefc5b118f6c4d737dbc405e489c18e893ec119bc2bc067cfb8c001035dbfdadce2bf9dad69bf557c39bf2e0c2ebf00ef3abe904810bdf8c20abd559667bd35bea9bd10509cbabd0068b96108cfb9535474b8a6d252b80ece41b606e7e7b5fcfb75b4e89566b3d9c869b3b99553b36cc8c7b32de9fdb3109da1b2d9ff5cb258cee3b21dcc14b1c02771b169cf96b0856746b014c01caf612a56ae5895bdadf4fb33ad2ea661ad1d1fd6ad193da3ac9c22c6
  | 6, 5 => 0xff64e739ff279204fed3f6a6feaaaf92fdfbf72cfd27c16efc8ed786fc3258c9fa3eb93af490ecd5f37dade0f33c7986f3284a41f219fef5f0c19b62f0ba736cee3b405aee31b70fee293099edcfceb6ec4ad625ec0361ccea1a851ae8f7eba8e824142ae80b0cd4e7ac0757e7a05775e74f12ace704dad0e69a245be546c071e507d68be4c9a588e4a5e4b8e3157cc8e0a272b6e05d2cebdf4548b4de766d77ddbfc6c0ddbbc907dd4b8f2edd42f536dc29149ddb5feabedacb5920daa34a47d98f84e0d7e3b02fd780bb5dd755e02bd690940ed4f1d992d4ecb1fdd4813268d46d1391d434528ed26ab654d24490aad12d4ba0cfb98940
  | 7, 0 => 0x8426d4b0814510007b3f6a507a3a9d6079798d6077c0398076ca8b50752c675072f7f9a06eb86ba069a9c1e0693111506702c4b0670001306477c68064302cb062a64c905fab79005d5497305adbcb6059368410587632c05576b580538722e05386cf705315133052a474c0508f76c04d04f7504c9cdcd04c8ed3704c274a2048b09aa0453a71603ffb21a03d14905039fdf87037b8987032b7c5c03037fac02dd727602d6b59702cd2a1102bf725f02af43b602a8b1740285c8da02608f5602225ac90218019b01db182601d9bbc601c0a2e701a3c08d017af4b1014f1671014b17eb0145ee08010daddf00e3454100bd3370006f4674006590fa0013caee
  | 7, 1 => 0x13093ac91306919e12c267c91288ee5b12373fbc1217d21811ed677b11a581a211a24094119b4df5115b862311523d8b11191dab1105c6a51101aadf10e23e2e10c2f5051090d49310667ef81055792e10042c160fa26a3a0f544ec70e9ae28d0e150fb00dfd8ba00dba13390d69f8b30d3721ed0d1410b50cd5dd230cd142340c7697f70c5e15e80c56ccd00c52c6710c51f0e90c19d8830bfe21200bda75390b74babf0b66c6c60b5dff560b54e87e0b4e86960b4507a70b37ca880b1365b80a9bb57a0a91929f0a7fb23b0a6e173a0a4627ff0a3ba75e0a3ab76a0a35e04f098f4acd098bc15f0975d7d209380fd40937917808ff05a5089a90f10891d3ec
  | 7, 2 => 0x199cc2f1196927d3195f3bea195e111b193520121931313f192304301919e216190ee44f190d62d6190a30ae19011df918c6294d18905bcb1881bb0a1874ded0180d010817f3691517c643f817c4581e17bf34b4179f56e0175808f01727759e1724e31416fee69616d5794f16a045db169ee894166030cc161db57d1610978315f78b8c15eb2b8c15e1007b15ce4e6915c9631715a27d0d15670eae15622a0e153e33c315383566152fb4ee152e3375152b014d14e9bf2214be8abf14ba806414a27132149b4fdf146ac20b1441992f1403919013ffcb9c13fc7e5d13f7d32513f3707213d5607813a9910b137d159a13525e14134bd769133bc21e130d36ff
  | 7, 3 => 0x22cbbd5722bed460227764612273fc402271615e224177ba223317b122296db4221a2c9c2210902221704206210f932220d44a1520ae5540208cfc252086e9f02084c1bd205b4efb201b7f3d2014f6c6200418631ff036351fd811c61f8a97fe1f3a81811ec642f01ec5cdd51e89ccb61e4bb9171e0615001df8bd821d1043301cf51ab41cbc460c1caf01861cadccc41c9097a41c8e841f1c71e4881c60ea6b1c5e9a9f1c58d3871c359b2d1c1b4f211bf9dfd31bf5e1041bb5f8361b4450571aefe2661ae869901acd78dd1ac96d751ac91fd31abab8251aa030a61a8af6b41a7a907b1a7698891a65eb411a4307a91a1ea21819edad7f19c15bb219a37236
  | 7, 4 => 0x2a23f4e029ffda8d29e3487529cea10f29bfd84b298ce10529689b07293cc1c1293a71f92931c029291bb89a28f77bf628e7344628ab0abf28a985ec2899f5ac287f38ec287a1f8428727a44283e128928124cda27dc8a7c27db75e527b0a806278a5c50277ca5ed2757fe68274327e326bde4b6267858ab265ef0f4265d76572650a4c826089d152604191425fbf88525efbf8325ba81a2256d331d25615580254d36b0253c7663253a3e04252993fe251ff9a024e08d7224dbb8c024d2d63e24b64aa324a7126b249ed592248f15d7246cacb82457c9732434e1ee24115f1d23e44d0523daaaca237cdf75233cdc412304fb0d2303c0fb22ee679722e906b4
  | 7, 5 => 0x313a5c54311e6e9a30ea050630e893b330cc821c30c1874830be63353065364c3056d599304a38dc30166e862ffe65202fce003c2fca71a22fa77c282fa0901b2f9746aa2f89bf642f3605002f2ce4cc2efc0c8a2edfd7012ed47f692ecfcbc82ea3725f2ea2529b2e5e87332e44bd4a2e31d6302e2d98992e17c79a2df7d7e62dcef4e22dc2dfc42d9f33e42d920e5c2d457aa52d3c4e342d3b36c72d36a8552d0125432cc663a72caedf972c9b14692c76e7bc2c5edd722c15a8582c0bc31d2be875e42bc090202bbf38c12ba14e5f2b6264c42b57f9062b4d2cc72b46e2812b2ee6b12adb17f52ada22932aafe87f2aaf75172a9d14172a7f57d22a6230c0
  | 7, 6 => 0x3a969e1f3a87e91e3a2551873a15bdcf3a04e4963976a0a93969f3d6395d73d2391d2efe38ae67c7386169bc384a29033836f913383173ce37e3a95837a12713375c887136faf04936ee023836d04aee36c2c61036ae2358367e3a473679b01d3675ac1536630e693652973f364a855436286a7d3605e44435e429ae35d2ac59359d674334fd8f9434cc2cbc34c1eb7a34b1ebf2347febe2347ab70e3449c641341521d833eb413633a2557d339b8194335a973e3334c9633315346132bf066232b539f6328181fc328060c932607e9c325632be3233e70f322aa14b3226858532226dfb321b92e7320592b63204fa4d31df1fd531cb1f3231a30c973164e7e8
  | 7, 7 => 0x446036eb444e344d4424224d43dd4b3943c3903843c02be143a169a24398d6e6438a343e434e2aa44345535f42e5da0542b5b8a0428bfec1421ddd714211d02241e127b141dca50e41ba6c90414eaa504128b85840cb0ceb40c821be40bdba3d4062af3140445748404261af3ff50f153fe06fdc3fc23a413fb0c2a33fa462ac3f61959f3f0ca2f23f0028873e97322d3e87bd2c3e43a00d3e06d4c33e02b9c43db910c83dab0aa53da1925e3d6d90453d459d153d24bfa33cabcc2d3c763adf3c74cccf3c5ebc873c58ab683c26095c3c1464d73c10a32f3bdd40a63bce382f3bb55a9d3b8dcaae3b801cbc3b41eb9b3b3a5f5b3b0067963ae486833ac8ab9f
  | 7, 8 => 0x4d76db8b4d3320ad4d005ddb4cdeec904cd1460b4cd089404cbf4ce24cafc42b4c83a5fa4c7a7c9d4c30b8a94bf6ce9c4be803844be2eb4c4bcddd2b4ba9c4c84ba432784b526d134ad022664abd17144ab6d7b14aa191504a77870c49ba20b949a2a269499efa2a498c6bec4982a83a496638ed4958754d494dc8ea493c1125493727804924aa35491384b7490a59da48eba98648d1af4748a6f85548a0f85a48977e174884a17c484b38dc48471d1647bc7a9a47690df2472c79c2472b46ac4723f69446ec3db946d6bdf9468b8dc1466e5e98464e6ea446343317462bb23745cebaee4598f8e74574402345553f88454df6fc453e4e04452fd3f844f1f742
  | 7, 9 => 0x56c64e4356b3e7e056b38935569c25a256650c9956563480563011c75627727b560ede9a560b054655e5f96d55de241e55d15a345596417f5574ae3e556ef3b3555b6abc5551d91655440f99550f262354ff352254f0ea9854c5c3a1549851f05476faa35462dc165442c4755428944e541dc1405410e65d53fe502253e2c52953da855c53a4f46553877f1853274ea552bede4352b0354c529eb812527c3460526e5563522f72ed51b27c0b516161f9510ba27b510786b550ffbcde508cb81250163bdf4fe997fa4fdc9dd44fd24aa64f9b58fd4f8361d94f794c924f3dc68f4f2f8ef04edfaee24ec40e8a4e50438c4e3b135b4deb8f024daf738d4dadc6ff
  | 7, 10 => 0x5e91c3d35e21f32a5e0501665dfd2e695dfc1d035ddd22a35ddd122b5dd1ec855d8b50955d83972d5d8215b45d81b6995d448e255d2251fb5d2039a05cb9cc0e5ca815a85c8581a55c6f7e7f5c6f06355c4423e25c2afb815c09abb45bf9ce315bf685265beec3b25bc1c96e5bb265c85ba47d135b77bc365b73dee65b72c7095b5bdba75b4a2c2d5b2f385c5b2601d15b1e81915ae670115ae63bb05aa9b1995a9269665a659f515a3f1ea55a25d2055a04736659fde2ca59df749a59cf9d9459b96e7759775ad4596704bc593190ac58ee558458b6388d5821f3d6580a6fc65801c42a57fe302e57896fd0577cac465756bf365744d1d6571ac8f057070c4f
  | 7, 11 => 0x67d9a4b6679e9220679d2e7c679287cf6770f194672b96f966fc8cd366f141da66e9d73766e94840669d7bca6604f7c46602c52a66028f3c65a3f96a6566451d6548fcf36501af0364e7d4c564e4a61b64cfb05664ccd9fd647e4f74642b931f640b0b216401096263e67dd563d7187c63d02d0763b3586e63a8c23d63794d076351347a630a18df62ed7c3f62ece91062d1bbfe62c30789629bae856289c89c6279d81662661149625000bf6236c44d621c3cdc61d13c4461c56d4a61c4ca096105ed1760ad96c660927ba86062c174601d7ba9601628c45fe8db155fd6473d5fd157055fbf91bb5f722f0b5f57bf115f24d4995efdb0f25ef28c9d5ec6fa7f
  | 7, 12 => 0x6feafa706fb0790f6f11c6f56f0d31046eb3f09e6e94f23d6e93a4626e7d88a06e7d7d3d6e6c0d696e6463096e57fb536e295eb96def1a866dee6d9f6de910696de78ef06de45cc86dc9ac696dbdcfcb6da50fba6cf2b7d16cf2899a6c8448876c3955c36c269d1a6c0ef7276bfb4b7e6bdbbe3f6bc734426b9178b06b7b391f6b72a6146b5c883c6b34f9f16b181bb96b12ba756af397156ad7cd486aa62f9b6a7ae5b86a7398016a6472616a31dc946a2f34806a09992e6a061bbb69d17f0b699823836989a0f669840b4f6927007e68e6710468e44eaa68c9207468afb5526884795d6880bd9d687ffb5a686ad0bd684a9da7681828b067f50e0767e462e8
  | 7, 13 => 0x7996a38a79945916797f781b792b006d79269ed078af36c178975718786ac26e785591a878273e6277f5cd5477eb28e977d0a06477c14bf177919002779100c67780c70b776a2bd97756b3d07713c9a176ffd32076d780d676aa7e5a76a42ad4769aab27768628ac7655c9c176547652760eb67b75d861e675ae762f7570c6d27567283f75517b827550630f74c34c0c746f70fc746f14e6744b2fc67422bf8973a42ebe73a2ad4573a10f06738459b973631c917332ee947321822a7318b35072e38dfd72d33a1172b66a12725cb801722e46e5721be5d971f9328571ee1d6671cd02fa719cff2c716ac3be713b168570abd6ca708c04e070509656703d20ac
  | 7, 14 => 0x81d5aa26815d8ac98159c9f08141899c80d6296580b0623380980f6f808509f280761e008064937e804fcc118031dae57fefb15a7fb69e797f9880df7f7740317f16c98d7f0d5c5f7ebd748f7e36f1407e1cc0b37e1641fe7e09bf007e0913087ded75287ddea6b47dbea5f77d96e0037d7f39fa7d58310d7cc503b47caee35a7c8e66227c8b92417c674eb07c64985d7c6316e47c5fe4bc7c35fc257bfd909a7bf6f8de7bf5e21c7bd4fcb57bc7e97e7b92d5907b7562417b6994847b6057077b4e07a07b35e3317b35cfc17b2246947b205a2c7af6e92c7ae2c92f7a9af9cf7a94adbc7a7d51517a58dc8c7a38b05679f6d08479f31e1879cdee2c79a807f8
  | 7, 15 => 0x896d434e895e5123895177728945739188f3d1a288dc4f8288db1f0e88d4e9c98850a225884a06e7882b0cf98822531b880cee8687ef607b87e6404787df43fd87de59af87c900928799327c876543ae87629a46875bae1686e9adc286a6bff68698f625868e9052868ac88b85c8c0fd85b558cd85ad787d85325e8684b558c684b54a5f8496e31e848f9194847892e484554d618447b5258429fe2384274dd8841b5931841b1ca48411c8bc8406884283e2b03383d8973a83d55b4e83c67bf483bdb7d783b5fb2483b3d10983af9dc38395fa128374db65836a57f88338b34d83134f6282c7909582bdd06b82af60f1829bc4ac82649a20824d892a82483f67
  | 7, 16 => 0x9254013c9250cf14924cd15b922e1c5991d10b0191b43b41919a97cf91945fd99113a2ba90fb7e4b90faa97290f0952e90eacf4990c20f4b9079741d901edd42901c17b58ff1716e8ff0f3128f81c05e8f4736618f203fe48f1c361b8ed7b53c8ebddac68e999fa78e4eecf88e4a8ecf8e441ff08e40b9f28e1d882c8e112fb38e0bc07a8df3f5888df2c8258de4625f8dc931fe8dc0fb368da15e9c8d98777c8d4c72af8d38fc838d2739828d1a424e8cd964bb8cb4192a8c3351a28c1bf0918c11c3b18befe1b18bee0bd78bd8affb8bd3b9018b5110288b313f378abe55c88aa8e5f58a89fb078a0e8f9289fc154189c1a697899abba3898c180c8973e9a4
  | 7, 17 => 0x9c1b8ba89c1267809bab27c59b8fb2109b0e5f319b02a3d69ad5a06a9a9a9c9d9a8db0ae9a74c3bf9a71029c9a63a1d99a5d01ff9a5a1d339a552cae9a53094c9a4611429a1f04419a1ae87b99d39a8b99a96ef699a7df6a999572f6998ff080993a63059939ddbc9930eee799283a1e9900379898f6b6c898c5d583987b95bc983c5c4797fff7a597bb0c7997b87b5b979656a297457b0a973391219709c67596cc2a1996a425cb96908a20966ae86f9661c83b965daa899614ba7095d7360a95ac90399575994b95738f3a95100f30950e478c942894c893ff3e4593dbdd1893da54a193b4f3169347b7de92addc8092ac19a9928f37499282103692581d02
  | 7, 18 => 0xa458f83ba454e127a3f7377ea3e7e7a7a3c6529da39daa41a3120dc9a30fcefea2d4b0bba2c6791ca28ae4e9a279b444a249654ba1d49452a1c4a359a1bba7cca1b31c21a1af4b50a18c6aafa17419bfa1631757a13bc272a1237ddaa0d8e4b1a0c97d86a0aa0458a02b5c09a01da0619fd08e859f9ed0dc9f66573d9f5f43ea9f5aee8e9f4f3b7b9f3b1ca49f365de99f2dd7079f017de09f0120089ef5815a9ef135449e9ddfd89e85bb699e7e74ea9e5a14da9e57715f9e3c8ef89dede79d9dbfc3e49db3b2ca9d94ea5e9d65f69e9d6308629d2c109c9d1992669d1299bd9d020e569cbee8b19ca0039b9c96a6b49c6c5b109c54ffba9c542b6c9c4501d1
  | 7, 19 => 0xae42d19aae322b3fadf88a58adc0bf04adbefb81ada54cd5ad89a750ad5428b2ad3a037dacf8b329acc4bd5cacbd1471ac9d4b7eac65e7a8ac5bd2c7ac564c50ac52b293ac2c6002ac20b071ac16f3faac05a4c8abe451f8abd1ae2fab951a5aab8d39dcab88b128ab5dfb1eab392a54ab2b35feab122ea8ab0b0b7baafa63baaa1d5a1ca9cc75e1a9c9db72a9c19100a9be5ca7a9b0b1b9a9a9145ba9998792a964a337a9430d46a93d9ef2a92d2baba89574a1a872fa8ea84c7657a7df69cca7d3d57ba7a52599a7466edca74611afa6f71db0a6c8dad4a67bea5ba6292400a5df2d46a5b70c88a5b68e2ca5151a39a4cde5cda4a9a228a46037bda45d8df3
  | 7, 20 => 0xb7006928b6d16adfb6b87180b6a0808bb69bac16b62bb33ab6223002b6149251b611b20ab60a3214b5f4d533b5f12616b5c738d6b5c72fceb5a4d64fb59fa9bab58526fbb57df491b57b861fb55bb435b5574195b54488cab500b7beb4dfd255b40f1e9bb3d7dd0cb398956eb3839ff3b33107d2b2df2d80b2de4f3db2d915e7b2cbb00fb2b73e45b2b65ccfb2b0923cb2ab3aa7b2a1d77eb2789a5bb2754e97b2115aa0b1e2c690b1935d20b17be717b16eab82b12b8a76b11e3baab10fec96b0b93c27b0545d2cb050b63ab03607c1b01f7f16aff6235bafc067caafbc9eafafb0dd90afa095e0af7c2f46af4ca8e9af2ac814aef18a41aec2a81dae996afa
  | 7, 21 => 0xc0b3447cc07bc497c049af93c047c27ebfee87bcbf9f4a40bf96f89dbf83f7c1bf7ad17dbf6b63e0bf16cc31bef15d26beb6a4dfbeb18fb5be8e421abe4a9776be3befbebdb112e4bda6d551bd816734bd67066dbd2f0dafbd18fb95bcf52ed7bce80808bc9dbe19bc7fb6dbbc6cb3e9bc6486b8bc440992bbe8538dbbc864ccbbc3745abb8b5491bb887c7fbb77a7e4bb3418a8bb144307bb0557aabace1b3bba7e2584ba4d14c4ba3f7f97b966b376b951b987b94fde4eb9012b50b8dfe71fb8c36772b89a4bd5b875425cb85cbcd7b84bc6d0b846c6edb8328c42b7ae08a2b7abe818b7a1f54db78e6097b777c4cfb754e947b739b4d9b7103733b710088c
  | 7, 22 => 0xc83e3575c7e6de3bc7d6f5bac7846e85c72e71cbc7185bc7c6f4f36dc6c5b6d5c67ed741c66a243dc66834e2c639282cc627700cc61e73d1c5ce7ccec5ce5269c5c6048cc5bbbe75c5afee9bc577fa23c57678aac56630fac55a2346c544ca0dc5321e52c5248bebc50cc24dc506b13dc4d737dbc490a242c47e3942c47709d4c46b04dbc45af3f8c4539cf7c3d239f0c3bf763cc3a53f24c384fbabc33e8f23c3246cf4c313fc70c2dfd697c2931cfdc28af4dcc25b691bc257be03c2536500c24e5a2fc1ef4465c1e6d52bc1dda3bfc18604b2c17e92afc16ce0f6c1609695c15ab574c138de42c132c639c1322c55c11c134cc1031900c0eda9cac0c99b53
  | 7, 23 => 0xcf407144cf1008b0cf007eb0ced100d5ce8cb071ce85770ace428ef9ce143b7dce0d0bd6cde4a846cdd53e1bcdc71827cd97494dcd88a925cd886acdcd679067cd3d5fe9cd2dcdf1cd203388cd092c9eccfe52ceccf20270ccd5d24dcc9c318dcc88d239cc669e25cc6544b9cc63f5ddcc496e56cc389b7acc32499bcc057ca9cbedf5bbcb82671bcb8040fecb761153cb4be2eacb40666dcb214f4fcb1b72d4cb034330cae83bddcab28e00caaacbaaca5cb037ca468591ca3efc4eca0578e5c9f0a1b0c9f06b21c9dbe0cfc952a32ec945605bc92ddc4bc909674cc8f9ad78c8ee1036c8ca003fc8c84686c8b49109c8844109c871f6cbc8677298c861f688
  | 7, 24 => 0xd69e9c4fd66adc9dd66a4724d654ba97d64c5e49d633f60ad5fe0f03d5c87293d5b26c0fd582a74bd5723b89d56132d8d53a5323d4fca1f7d4f474f5d4f2b33ad4e71ac7d4b8aee9d4a27a0dd46da0e1d466244cd43ee6d4d42cda16d41a7bfbd40d082cd409145fd3e96002d3ce8abdd39c40ead3984e2ad345fb93d2f4a8c9d2f06e18d2b03036d2807de2d258d557d240b5b8d234f3ead2239776d1f036bad1c1258dd1b788efd1a91410d1817556d17678aed17590e0d168923cd1516c83d14c61b5d140e82ed130158dd1154594d0f9b3c2d0e5aa67d0af28cfd0aaf3fad088a228d06dac55d045cd86d02833bad0100f4bd008803ecfcce651cfb91ec9
  | 7, 25 => 0xdca588b8dc9f5b07dc97c0ccdc8abbcedc48edbadc3e8f5edc31a644dc2fbf57dc2f9540dc198727dc185a64dbfccd39dbef145fdbb49797dba99926db9571fcdb8b9fa6db8828b0db80ec10db57c61adb2d59dedb234179db125583daf1cd85dae8fa02dae355f5da600f6bda208f12d9ec8cf9d9e84218d9d3ab74d9c529f5d98f84e0d969bdaed9541a87d92f797bd92e15f4d8c49050d8c02ba6d8b8d13ed8b3a6c1d8ab8c6dd8444f58d83a5d53d818a4a0d7eff94dd7d4ee3dd7c0e84fd7b888aed7b762f6d7a57b10d79fc674d76134f7d755e02bd74fbb92d74b9fccd72f0cbad72631afd723b091d71006a7d7081d77d6cf9d79d6cee20ad6b81969
  | 7, 26 => 0xe4d7559fe4cb9d88e4cb1f2ce4b06ecde485ba91e47c4251e44b8c35e43165f4e42b15fce3fe676ce3d9d697e3aa4360e3a64fdee3a2571ce37b7936e36d6b55e36cade1e329c42fe2e37376e2e25028e2dbfd61e24d3f82e2269ec9e1e899f6e1db0a1ce19c86b9e18e4544e14cbadce13c0a65e123dac1e11b01c6e0f8803fe0d92635e0cbc117e07ee5e7e05786c3e02fe6a6e02ea024e01c9ac7dfe41a30dfdf8bdfdfc005fcdf6f9a27df5e8ecfdf565032df30909bdf2ab0c3df281c36df0374f0deea97d0dedfcd84decb254cde8b973fde83f0e0de50faa1de471fb8de0c226bde096a95dda7b50cdd749ccbdd6ea5dadd4a099fdd1950dedcd3cf97
  | 7, 27 => 0xec1a55b1ebea2dceeba35667eb7388ebeb693e5beb50b2f4eb477ce2eb31f22aeb1ba777eaf3ab7deaf18009eae39d92ead661acead446bdeab89a10eab87239eab46117ea9f905bea993233ea86bbddea80d8dfea4dbb54ea2c7e8ae9fc7404e9e44460e9d6bf0ce9d2a346e96612c8e95de944e8bdf12de8b96856e875cb50e8439837e8314373e825346ae824142ae80cf337e80b0cd4e7e61875e7e545a2e7e1bd1ee7d186bee7cf96f2e7bf7392e7ab016fe7962871e776ca17e772088ce74bdd42e73c13c8e716cb7ce7084873e6750898e63a5bb8e603d098e5fdd998e5e8cc9de5d3c32de5d309aae5ba54d6e5abbc3ae592816be54b256de53031e4
  | 7, 28 => 0xf4f61812f4eb92e3f4ba130ef4b52652f4a87c20f494a606f48dc47df47c8197f425906ef417d57ff41548bef3e928d1f3d3eb8bf3bf6d37f35e7998f346a720f31cbe89f29d48ebf2713c5bf264f621f256d183f25253aef25056e8f24d3e18f1ee5b8bf1cc1a80f19ff405f180fe26f16413b5f0f5b7c2f0c94cbff0af8180f0a226bdf09c7637f05a6807f024e4b7f009cd38f008d9a9f007c874f00314d3f002dabeeff34a12efc8a02fef8f0254ef68ee2cef1f004ceefdf988eec41471ee9f484bee629b17ee5ea42fee5c41c7ee587d50ee330f85ee232b98ee0f2c2aee0badebedd4fa86edb5ee6dedb4ffc6edb1d2a7ed8889f2ed784389ec953893
  | 7, 29 => 0xfc37d61efc16a82bfc09642efbeca637fbb3eaeffb9fd784fb84ea11fb7b65c8fb763187fb44f4a7fb3c0fc5fb10c087faf8861afaa06856fa6b5027fa0eb0fff9ff19d6f9deadd5f9a492cff9573119f95093e6f92d4356f905cab7f8d54773f8c94348f8b26794f870220ef85763bff8444d2df7f624edf7f4781ff7dcf40ff7d05fdbf7bb82e7f7aedcd5f7ae3510f7a652a3f77e567bf771dbe4f766e720f76190cff7610cd8f75ce064f72cb833f7168a5cf6be1b59f6819ca5f64e45d9f610d0d1f5ef30d3f5dd898ff5c84f53f5c63c0bf5aa601df59c2682f583d067f55cc17ef55246cef53ae9b1f5353541f52def05f5240c81f523895df51b9b1b
  | 7, 30 => 0xffeffff2ffef333fffed5e5cffe836c7ffdf9f6affd52eb8ffa8cb86ff713fb6ff68985bff56714eff27f417ff1faa50ff0e5f39ff083842feff169ffed01455fec60661fe9888c1fe4df67ffe3e28e3fdfcc605fdfbf72cfdb3b671fd5d2f32fd3b8b21fc792c06fc5978d2
  | 8, 0 => 0xc773f860c5d09e50c51f0e90c0d30c80bfe0a830bec28f30b8bc3500b66c6c60b0609310abeb7b10ab35a530a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09b19a3509362f25090539cd08f35af2089092cb0833f08107db97c807c4f17b078c2302074f616d074f5184072f7f9a072b442106f85203069910f8068a022605dedabf05576b580542e9eb04d9263804c06354048b09aa04782a160449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c002b1b26b02aad2c5029f3d0302073845019e5401012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1b23c1681afe2ed51acd78dd1ac0a6871ab270b81a8a871e1a69146e19d9378519adf713194af0fa19056fde18f6971718d249fc17beeb9217ba41ff179e92531795e897168f19c115ecdf7b15c9f8f41526407d14e4c638143b447a13fb9da313f2b34813e03d4013b9b29913a0aeff1398ef50137f559c13741cbf13525e14133beb4813172ba71306919e12afea60127e084312125046120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7100673930fd78a7a0fccaf800fc3b1df0f597a970f3fa5900f3ad1d20f0eb80d0ebf39420e0815b50dcb36fc0dadfa5a0d82bce40d3268a60c96cc03
  | 8, 2 => 0x2946da27292cd5a028f77bf628e43b1e28d33cda2877513828501ec7283e128927b71d74279ef9052770017727335ae826e82b01264ef7d7263c19f42629e4ba2617efd52603f20d258b0893254a64ef25050bbd24bbdf5924582c842406283b23d4433c23c8f7f1237cdf7523771c992337f35b22cbe4a522a83ace224ab559224177ba2192b39b21746136216a7a5e211ed87820fe59dd20e76f1520d53b2f20d44a15209f6777207f55312073dbac20413c611f6c42e51f598dcd1f3737ef1f233dd11f1de2f31ec5cdd51e0615001df557b81dedaf2f1d6cc1251d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d8
  | 8, 3 => 0x360b263135d682b235c8138a357b3705351f28e7351a71ab3517af4534fd8f9434fa3e9534f24128343d60ba3415ef49340a2dc333fa8a6f33c660013380ffa7330fd5ca32f7a62632d3b4783281b02f326090e23242a89b321af59831caa44b31a90883316461b031579351311e6e9a30f8a76830ef0df930be63352f407caf2efb36e42efa42272ee480802ecb0af82eaf12402e8161812e5e87332e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d85324f2d0125432c76797b2c54b4db2c07c3d52b7606152b61d0852b1fd4852adb030f2a92cbe42a7f57d22a709c152a4383fa2a2e847a2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2
  | 8, 4 => 0x428f55044273a13c423154884210a9cf41dca50e41a5e610416b83fa4129e34b412705514123d2d440fbaa5140bb7374404f1c0b404bf1993ff68f7c3fb6052e3f96d4a93f6bf1183f236fb03f2081f13ea9d6383e97322d3e95daab3e8e344a3e70b6583dd5d1c13d6e44253d5b38783d4653de3d421e443cecc7523ceb48163cd658e83c82caf53c5a87423c5a08e63c5548163c1a0eb13bef7fd43b6409d33b6203c23ac240543ab903833a93fdb63a5d6d8d39def1f939b588833969f3d63958a0f3394fb8b4392c4c5d391d2efe38e1339038b59803379bce5137839df337599ab23758d8c136c21e2336b8da2f36703f8936650291362d840b360eea82
  | 8, 5 => 0x5169f3c24fd860234fb656414f8361d94f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984ddd2f934d8b8bdc4d625a1e4d1f0d0a4c976bcf4c3413564c197ce34beff0934ba432784b8bd0864b7de2204b68370a4afeb5044a3e12424982a83a4979bcf2493fdda9490f85aa48c49ed04884a17c4881287348729a87485d335648262bfc47aa8650479eb2bf475dbbe84747e7a84732c7a147311ff74729fcca4719203d46f7d7e6467d24f346710d20466ebc01465f8381462e36a1460f732745c4a49d4553225e455186bb454ab35b451c491b44fac76444a1f912449bf73f4464ac9d4424224d43ef3faf43ce3f714328eb01431145a443007ac442a96605
  | 8, 6 => 0x606bdc576067bfc35ffebdc45fe8db155fd157055faa0f485f42f66a5f0aed525f0070025efc72495ee1b02f5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d7a22bc5d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c84385a5c5f392f5c4f4d0e5c19f3645c09abb45b642e405b104e755abc8ed05ab1743c5a659f515a3189ca5a07587a58d9d41758afec95582c6ced57fe302e57897d185709eed657071c3856f6dacc56bc14ea5627727b561f193b55ca6f1f55b0691a555817c954faa4b654b439e8548865cf547a381d52f4ce4052d9dbb352c743405288adbf528778155259d3f651b693ab
  | 8, 7 => 0x6c2af9786c21c35c6bdfc9916bd100ab6b6945db6aad1ab56aa615616a9e979869dfb63469a020e9699823836992b6f76990f250698745fb696c7d4d6905f1de689a8b93686b79bd6820446d67fd978d67e462e867c38335679d2e7c670c27f966a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a658d4dec6589e6d0657e3cb16548fcf3653f837665386bc565141a55650d0185648b31c7640b0b2163edca6b63e0daa363ce40ab637cf86f63794d07632cf89862ece91062e4a82462df2e226256236e623d59bb61ea5a3f61cbcfb861c4ca0961aab76f619d587e61705634615fcb7161437d3a6123ef47611f4c95610435b360de9ed7
  | 8, 8 => 0x781bbe88781b5a2d7761408c775fe21d7703944876f5200b76ce8273769239d8767fbeac7656ba3b7610422375d9148e75ae762f75a33844757c98e9757993917546e97a7506df3b75001a6b74b531aa749a9120744b2fc67433b9e77432ac4a74202eff73f5bfea73f2d57473ed845973d6544573c806ee739aba4d72f0848b72d33a1172973ea3723112c2722f1a6071ed8a39716e180b70c409cc709f29e0709007b3706ee5426ffb47d66ff842d26fe72bac6fe334a96fc605806efb5b9c6ecdba586ecbe70b6e9f6f316e99fac66e6463096def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16d58edfc6ce1db266ccba2d86c6fb5386c3fb0cc
  | 8, 9 => 0x8335bccb82bdd06b82af41db82912c538245fc6c81c436db81a96b4a81825f1681609163815d8ac981544ac580f8674380bf2f2980761e00805cdfa18059a252800163fe7fdacc907fd0a08c7faddb687f4e6f717f3218677f19460a7f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7ddf8e827dbe67387d7af2fe7cd1c3137caee35a7cacc4a47c5cd0ed7c5b23ec7c5139427c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07bc5fc4b7b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4dbe1a7a4a86af79eed83c79eac4a479e4cdcf796de2c779413ee278bbf1df789c2ad6
  | 8, 10 => 0x92251e7691b43b419193bfe8916cbbed913ca0a890bff9e990bdf75290bb5efa904481bd9016997d8ff294fe8fd5b8278f7e85b78ed83cbc8e51afca8dbb17a38d8d8c8c8d7d2b808d7050208d6196138cf9d90f8ca08ee28c39ef2c8bf9ac1f8bd8affb8bd5dd3d8b44b64e8b313f378af104c38abc432d8a59084f8a31c07589bf663989b41fc0897f98c8896c6154891d8b73890870db88f3d1a288d9bf08887fc317887d9a7e8836d17687d44ae6878f7c00878bfb77873abcfc873a7812869920c38679d8ee863e8dca85e9baae85a5fba685618e7785096e7584cb225e84a4eb09848e733984833e2e84554d618429fe2383f51b858379858d8338b34d
  | 8, 11 => 0x9f7083209f665d639ed6f20d9ea809f79e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4e86f59d4346a79cc887c49c702a6a9c2db8489b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd99a889eb9980045f99601a5b99563c299953801d98a02c33988a940b9856c76d980b9786973ed5bb971b78fa971576b396bfd52d9676bde9960e6f8095f6170295beaa3695b644f095a5e4029575775e9501a08594ba15be943c37c09422854893ef512a93ed392e93bc194993b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc3
  | 8, 12 => 0xacd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689abd6dc81abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab80dad7ab623f55ab5143c1ab24231eaaf8f363aaab0016aa83b7faa9fe99aea9dcb0daa8b166afa8a06769a87d0737a854886da850758ba8249728a7d6ccb2a7b45779a7a52599a787170ba7451c10a7325707a6cad64ca6c36e48a69ea38aa641cd3da6132c8fa5e1048ba5b90342a5979a20a595d4a4a54897d8a53e5d47a4c972f6a45d8df3a4219285a390573ea2dc573ea2bcd0bba2856c09a2801d8da250b03aa22ad984a1f93924a1798e48a1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca
  | 8, 13 => 0xbc2f8825bbe65413bb73ec4ebb57e24fbb314856baf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65b94a71c2b917cd8fb91526ddb8d96746b8a6039ab893fc46b87c35b6b873dd03b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522db64c94f2b6074455b5f3d32ab4bc9425b428e0a8b3a73663b398956eb36f1e86b359fd8cb3491b5db3294770b2eae545b2d915e7b29d1a79b2840b19b270e6dfb1e4d48fb1b9b89cb1935d20b1835a13b12b8a76b0ba412eb074c118afe6373aafb0dd90afb0ccd5af22ab5caf18598aaedf1bd4aed3962eae42d19aae13f666adeac070ade1302badb40031ada8e087ad3efc7b
  | 8, 14 => 0xc88e04d1c8200e9bc8056c20c7b2b977c78ef939c74fc98cc705df31c6baaf4ac665ab70c65c11b6c5d12534c5abd77cc5abd254c57e8c6bc577fa23c57678aac5734682c56e85b2c541960cc4fea445c4c3a943c4724e40c401c7bcc3fbbc62c3cac511c3c94e1ec397ce49c35c2706c33e8f23c31a71ffc29e68eec28895cfc24a4dcbc23db30dc22f99e2c2054b3fc1c961a3c1c7c6d9c1a17268c1666d39c1162fb5c0ded9e4c05ae385c01f313fbffa6377bf932072bf344d4bbf043721be91cc00be9151c1be46a967be447e4cbe3cff8dbe33af47be137c31bdadf2e6bda79e73bd803bb0bd29a123bceb6dddbcb2b5c1bca76cc7bc61b383bc493651
  | 8, 15 => 0xd57b2f68d5785759d56e1b5dd5615f69d54dbb4ed54d50f2d513ef94d4f48d21d4e71ac7d4950c5cd46d5c29d4029aa7d3803890d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2cc32a8d292fa8ed29025d1d271b2e9d258d557d2239776d220727dd2093797d18f0176d134612bd0cad57cd0c5d5bfd0a04b2ccfe6e6c3cf7e006acf2bfc21cee4c0d7cecdbb2dce88a557cdfdc547cd8669b3cd75390ecd3d5fe9cd087d4bccf611f9ccc2315bccaea0ebcc48fdc4cbf8a2e1cbc2a3a1cb9ed109cb56e80ccb4cccc0cb0bf4d2caea6e3dcacc134fcaada87dcaa8a944ca61dc07c9d64155c9723d2ac95ae30ec93813c2c8f9ad78c8df9adec8ca003f
  | 8, 16 => 0xe2b31bb3e2699555e24d3f82e1daa23be1b418c1e18cd7c5e17f6a1ee145aa89e11b01c6e079795be052c65fe02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df995cf2df7e4a35df752a01df6958f2df632782df4c7c1bdf333469df3041e7df281c36deea97d0ded08536de2301cdddcd7784dd836026dd4e61d9dd2676c2dcdb46dbdcae7700db9cc1d4db9571fcdb34880bdb22e5a3db1f1e4fdb1011a3dac79d07da67937eda3e4308da3bba91d980a4dad965f631d92f797bd909a4cbd8bf007fd8a058a1d85ec19bd76b586dd7575791d744e4e4d72c1efbd7202886d70629ebd702bf77d6d9413cd64c5e49d6069045d5e16ecbd5a17579
  | 8, 17 => 0xf11ca230f0fd7c3cf0fa02bdf0ca0198f0c94cbff0787967f02010b5f00a7f76efced22eef8f5aa1ef602a22ef56e089ef463ff4ee9ef714ee7ae469ee5c5056ee43f5cfedaebc5ded4cb68ced407379ed235708ec49cb77ec02065ceb9a0147eb937f53eb6e52dfeb693e5be9ece1f0e9c11186e98d012ee98519f3e955a311e93f53c7e90c618ae8b74285e879b903e857eb01e815afe5e7b46f4be7ab016fe7a23e5ee79942e3e7919837e7484ecae6c9add1e6b6c017e682d354e646e807e60659a2e5e6e061e5d309aae5b9d19ce5b3348ae59bb07ae59728e6e548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e39c45fa
  | 8, 18 => 0xff1600c5fea82cddfe9888c1fe4a5a22fe1aa226fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fcd07d12fc959272fc481500fbec77adfbd7cab9fbb7c077fbb07c3ffba678c4fb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3fa3b72c5fa15893bf9cf5244f98822def9305a69f886cad6f8213c27f7e6f7f4f7705476f6e3b16bf6ba45b7f6b1a46cf65a6128f60d202bf5fca222f5d284e5f589f083f50052a3f4e5aef1f4c26ffbf4a87c20f45aea18f43ab31cf42ebc7ef425906ef412b20ef3f7ad9df3e99500f3481209f2d80fa1f2d2750bf2cdd8a2f2b86089f29d48ebf2721ab8f2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9c
  | 8, 19 => 0xff42f187ff27f417
  | 9, 0 => 0xfbec77adfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ec00ec00ec00ec00cc00cc00cc00cc00ec00ec00ec00ec00ec00ec00ec00ec00ffffa0a0ffffa0a00000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffa0a0ececa0a00000000000000000
  | 0, 1 => 0xffff0000ffff00000000000000000000a0a0a0a0a0a0a0a00000000000000000fffff0f000000000f0f0f0f000000000ffffa0a0ececa0a0ffffa0a0ececa0a0ffffffffffffffff0000000000000000ff00f000ff00f000f000f000f000f000cccccccccccccccccccccccccccccccca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 2 => 0xcc00cc00cc00cc00cc00cc00cc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffffa0a0a0a0ffffffffa0a0a0a0f0f0f0f000000000f0f0f0f000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0
  | 0, 3 => 0xaaaaaaaaaaaaaaaa0000000000000000ff00ff0000000000ff00ff0000000000ee00ee00ee00ee00ee00ee00ee00ee00ffff0000ff0000000000000000000000ececececececececccccccccccccccccaaaaaaaaaa00aa000000000000000000ececececececececececececececececf000f000f000f000f000f000f000f000
  | 0, 4 => 0xff00ff00ff00ff00f000f000f000f000ffff0000ffff0000ffff0000ffff000055555555555555555555555555555555ffffffffff00ff000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000f0f0f0f0f000f000f0f0f0f0f000f000
  | 0, 5 => 0xccffccffccffccffccffccffccffccff00ff00ff00ff00ff00ff00ff00ff00fff000f000ff00ff00f000f000ff00ff00ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000cc33cc33cc33cc33cc33cc33cc33cc3300000000ffffffff00000000ffffffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 0, 6 => 0xf0f0f0f0f0f0f0f00000000000000000aaaaaaaaaa00aa00aaaaaaaa00000000ffffffffcc00cc00ffffffffcc00cc00a0a0a0a0a0a0a0a0a0a00000a0a00000aaaaaaaaaaaaaaaaaaaa0000aaaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f33333333cccccccc33333333cccccccc5555555555555555ffffffffffffffff
  | 0, 7 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f000000000ffff0000aaaa0000ffff0000aaaa0000ffffaaaaffffaaaa0000000000000000cccccccccc00cc00cccccccccc00cc00ffffffff00000000f0f0f0f000000000
  | 0, 8 => 0xfff0fff0fff0fff00000000000000000ff00ff0000ff00ffff00ff0000ff00ff0000555500005555ffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa0000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a33333333333333333333333333333333aaaaaaaaa000a000aaaaaaaaa000a000cccccccccccccccccccccccc00000000
  | 0, 9 => 0xe0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c033ff33ff33ff33ff33ff33ff33ff33fffffff0f000000000fffff0f000000000ffff0000ffff0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c000000000fffffffffffffffffffffffffffffffff0f0f0f000000000000000000000ffff0000ffff0000ffff0000ffff
  | 0, 10 => 0xffffffff00000000cccccccc00000000ff00ff00ff00ff00cc00cc00cc00cc00cccccccccccccccc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fc00fc00fc00fc00fc00fc00fc00fc00cccccc00cccccc00cccccc00cccccc00ffff0000ff000000ffff0000ff0000000000ffff0000ffffffffffffffffffff
  | 0, 11 => 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00ffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f0f000f000f000f00000005f5f00005f5fffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aa55aa55aa55aa55aa55aa55aa55aa55
  | 0, 12 => 0xffffffff00000000cc00cc0000000000fffffffff0f0f0f0fffffffff0f0f0f05050505050505050f0f0f0f0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0a0f0a0f0a0f0a0f000f000f000f000fffff0f0fffff0f0f0f0f0f0f0f0f0f0e0a0e0a0a0a0a0a0e0a0e0a0a0a0a0a0ffff0000ffff00000000ffff0000ffff
  | 0, 13 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cccccccccccccccccc00cc00cc00cc00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa0000ffccffccffccffccffccffccffccffccaaaaaaaaaaaaaaaaaaaaaaaa00000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffffffff000f000fffffffff000f000
  | 0, 14 => 0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa00aa00aa00aa00aa00aa00aa00aa0000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fcccccccccccc0000cccccccccccc0000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000
  | 0, 15 => 0xffff0000ffff0000cccc0000cccc00005f5f5f5f5f5f5f5fffffffffffffffff00000000ffffffffffffffff0000000033003300330033003300330033003300f00ff00ff00ff00ff00ff00ff00ff00fffff0000ffff0000aaaa0000aaaa0000ffffffffcc00cc000000000000000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 1, 0 => 0xf0f00000f0f00000f0f00000f0f00000afafafafafafafaf0f0f0f0f0f0f0f0f5555555555ff55ff5555555555ff55ff55555555555555555555ffff5555ffffaaaaa0a0aaaaa0a0000000000000000088888888888888888888888888888888aaaaaaaa55555555aaaaaaaa55555555cc88cc88cc88cc88cc88cc88cc88cc88
  | 1, 1 => 0xfffff0f0fffff0f00000000000000000ff00ff00ff00ff00f000f0000000000000000000ffffffff00ff00ffffffffffcccc3333cccc3333cccc3333cccc3333cccccccccccc0000cccccccc00000000f0f0f0f0f000f000f0f0f0f000000000aaa0aaa0aaa0aaa00000000000000000ff00f000ff00f000ff00f000ff00f000
  | 1, 2 => 0xa0a0a0a0a000a000a0a0a0a0a000a000aaaaaaaaaaaaaaaa5555555555555555ececa0a0ececa0a0ececa0a0ececa0a0f0f0f0f0a000a000f0f0f0f0a000a000fcfcfcfcfcfcfcfc0000000000000000fff0fff0fff0fff0fff0fff0fff0fff00000000000ff00ffffffffffffffffffcccccc00cccccc00cc00cc00cc00cc00
  | 1, 3 => 0xee00ee00ee00ee00cc00cc00cc00cc00cc88cc88cc88cc88cc00cc00cc00cc00e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0afafafafafafafaf00000000000000003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3caaaaaaaaa0a0a0a00000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 1, 4 => 0xffffa0a0a0a0a0a0ffffa0a0a0a0a0a0cc80cc80cc80cc80cc80cc80cc80cc80ffff0000cccc0000000000000000000000ff00ff00ff00ff00ff00fffffffffff0f0f0f0a0a0a0a0f0f0f0f000000000c000c000c000c000c000c000c000c000aaaaaaaaaaaaaaaa88888888888888880000000000000000ffffffffffffffff
  | 1, 5 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ff00ff00ff00ff00cc00cc0000000000cccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c30000ffff0000ffff5555ffff5555ffffcccc8888cccc8888cccc8888cccc8888fa00fa00fa00fa00fa00fa00fa00fa00
  | 1, 6 => 0xcccccccc33333333cccccccc33333333ffff0000ffff0000ff000000ff0000003333333333333333cccccccccccccccc999999999999999999999999999999995f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fff00ff00ff00ff0000ff00ff00ff00ffccccc0c0ccccc0c0ccccc0c0ccccc0c0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 1, 7 => 0xffffffffcccccccc0000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0c0c0c0c0ccccccccc0c0c0c0cccccccc33cc33cc33cc33cc33cc33cc33cc33ccffffffffff00ff00ffffffff00000000ffff0000cccc0000ffff0000cccc0000ffffffff00000000f000f00000000000eeee0000eeee0000eeee0000eeee0000
  | 1, 8 => 0xff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffff0000000000000000ffffffff0fff0fff0fff0fff0fff0fff0fff0fffa8a8a8a8a8a8a8a80000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 1, 9 => 0xcc00cc00cc00cc00cc00cc0000000000aaaa5555aaaa5555aaaa5555aaaa5555ffffffffffccffcc0000000000000000f0f0f0f0f000f000f000f000f000f00000ff00ff00ff00fffffffffffffffffff0a0f0a0f000f000f0a0f0a0f000f000aaaaaaaaaa00aa00aa00aa00aa00aa00ffffaaaa00000000ffffaaaa00000000
  | 1, 10 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 1, 11 => 0xffff0000ffff0000000000000000cfcfcfcfcccccccccfcfcfcfcccccccccccccccccccc8888cccccccccccc8888ffffffffffffffffff00ff00ff00ff00cc88cc00cc88cc00cc88cc00cc88cc00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0cccccccccccccccccccccc00cccccc0011ff11ff11ff11ff11ff11ff11ff11ff
  | 1, 12 => 0xcccc0000cccc0000cccc0000cccc0000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffaaffffffaa0000000000000000ffff0000ffff0000fffff0f0fffff0f0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaaafafafafafafafafafafafafafafafaf
  | 1, 13 => 0xccccccccccccccccccccccccffffffffeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a033333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafafffffcc00ffffcc00ffffcc00ffffcc00
  | 1, 14 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa0f0f0f0f0f0f0f0fffffffffffffffffffffffffffffffffcccccccc00000000ffffffffff00ff00ff00ff00ff00ff00cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555
  | 1, 15 => 0x22222222222222222222222222222222aaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000ffffffffffff0000cc00cc00ff00ff00cc00cc00ff00ff000f000f000f000f000f000f000f000f00333333333333333333333333fffffffffffff0f0fffff0f0fffff0f0fffff0f0ff0fff0fff00ff00ff0fff0fff00ff00
  | 2, 0 => 0xffff0000ffff0000ffffffffffffffff50505050505050500000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffaaaaffffaaaaffffaaaaffffaaaa0000000000000000aaaaaaaaaaaaaaaafcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  | 2, 1 => 0xff000000ff000000ff000000ff000000a0a0ffffa0a0ffffa0a0ffffa0a0ffffff00ff0fff00ff0fff00ff0fff00ff0fccc0cc00ccc0cc00ccc0cc00ccc0cc00ffffffffffffffffccccccccccccccccfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f000f00000000000f000f000000000000f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 2, 2 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffff0f0ffff0000fffff0f0ffff0000ffff000000000000ffff0000000000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000fc00f000fc00f000fc00f000fc00f000ffffff00ffffff00ffffff00ffffff00
  | 2, 3 => 0xff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000ffffccccffffccccffffccccffffccccccfcccfcccfcccfcccfcccfcccfcccfcffff0000ffff00ffffff0000ffff00fff0f0f000f0f0f000f0f0f000f0f0f00000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000
  | 2, 4 => 0xaaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa00000000ffffffff00000000cccccccccc00c000cc00c000cc00c000cc00c000ffffaaaaaaaaaaaa0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa88008800880088008800880088008800
  | 2, 5 => 0xaaaaaaaa00000000aaaaaaaa00000000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffcc00cc00cc00cc00cc00cc00cc00cc000000000000000000
  | 2, 6 => 0x33333030333330303333303033333030fafafafafafafafafafafafafafafafaf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffffff0000ffffffffffff00000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f5555555555555555000000000000000000000000ff00ff0000000000ff00ff000000ffff0000ff000000ffff0000ff00
  | 2, 7 => 0xa0a0a0a0a0a0a0a0fffffffffffffffff0f0f0f0f0f0f0f0f000f000000000001111111111111111111111111111111155555555505050505555555550505050ccccccccccccccccccc0ccc0ccc0ccc0fe00fe00fe00fe00fe00fe00fe00fe00ffffff00ffffff00ff00ff00ff00ff00a0a0a0a0a0a0a0a0a000a000a000a000
  | 2, 8 => 0x1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f00aa00aa00aa00aa00aa00aa00aa00aa50505050505050505050505050505050cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc033333333333333333030303030303030ffaaffaaffaaffaaffaaffaaffaaffaa
  | 2, 9 => 0x5555555555005500555555555500550000005555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffaaaaffffaaaaaaaaaaaaaaaaaaaaccccccccccccccccccccccccc0c0c0c0f0f0f0f0f0f0f0f0c000c000c000c000
  | 2, 10 => 0xff00fa00ff00fa00ff00fa00ff00fa00ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0fcccfcccfcccfcccfcccfcccfcccfcccccccc000ccccc000ccccc000ccccc000ffff0000ffff0000ffffaaaaffffaaaa00005f5f00005f5f00005f5f00005f5feecceecceecceecceecceecceecceecc55555555555555555500550055005500
  | 2, 11 => 0xccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ccccccccccccccccc8c8c8c8c8c8c8c8fffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc00000000ffffffffaaaaaaaaffffffff0000000000ff00f000ff00f000ff00f000ff00f0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a003030303030303030303030303030303
  | 2, 12 => 0xffff000000000000ffff000000ff00ff00ff00ff0fff0fff0fff0fffccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffeeeeeeeeeeeeeeee0000000000000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffff0000ffff000000ff000000ff00003333333333ff33ff3333333333ff33ff
  | 2, 13 => 0x5555555555555555ffffffffffaaffaa0000000000000000cccccfcfcccccfcfcccccfcfcccccfcfffccffccffccffcc0000000000000000e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0f0f0f0f0f0f00000f0f0f0f0f0f00000fafafafa00000000fafafafa00000000ffff0000ffffffffffff0000ffffffff
  | 2, 14 => 0xffffffffffff0000000000000000000000003333000033330000333300003333ff0fff0fff0fff0fff0fff0fff0fff0ffffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00ccffccffccffccffccccccccccccccccccccccccccffccffccccccccccffccff
  | 2, 15 => 0xff00ff00fc00fc00ff00ff00fc00fc00cccccccccc00cc00cc00cc00cc00cc00fff0fff0fff0fff0f0f0f0f0f0f0f0f0cccccccccccccccccccccccc88888888a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa3333333333333333ffffffffffffffffcccccccccccccccccc88cc88cc88cc88ff00ff00ff00f000ff00ff00ff00f000
  | 3, 0 => 0xffff0000ffff0000aaaa0000aaaaafafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafafcc00cc0000000000cc00cc00000000003333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 3, 1 => 0x3333333333333333ffff0000cc000000ffff0000cc0000000000000000000000ffffaaaaffffaaaafff0fff0ff00ff00fff0fff0ff00ff00ff33ff33ff33ff33ff33ff33ff33ff33aaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffffffffaaaaaaaaaaaaaaaacc00cc00cc00cc00cccccccccccccccc
  | 3, 2 => 0xffff0000ffff0000ffffccccffffccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffeeeeffffeeee0000000000000000ffffffffeeeeeeee0000000000000000ffff0000ffff0000ffffff00ffffff00cc88cc88cc00cc00cc88cc88cc00cc00333333333333ffff333333333333ffffff00ff00ff00ff00ee00ee00ee00ee00
  | 3, 3 => 0xafafafafaaaaaaaaafafafafaaaaaaaa5f5f5f5f5f5f5f5f0000000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff00000000ffccffcc00000000fc00fc00fc00fc00cc00cc00cc00cc00fffffffffffffffff000f000f000f000
  | 3, 4 => 0xcc00cc00cccccccccc00cc00ccccccccffffaaaaffffaaaaffff0000ffff0000ff11ff11ff11ff11ff11ff11ff11ff110f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f0f000f0f0f000cccccccccccccc00cccccccccccccc00fafafafafafafafa000000000000000055555555555555554444444444444444
  | 3, 5 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffaaffaaffaaffaaff00ff00ff00ff00cc00cc00cc000000cc00cc00cc000000ff33ff33ff00ff00ff33ff33ff00ff00ccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00ccccccccccccccccc0c0c0c000000000
  | 3, 6 => 0xff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000fffffffffffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaa00aa00aa00aa00aacccccc00cccc0000cccccc00cccc0000
  | 3, 7 => 0xffff0000ffff0000cc000000cc000000f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffcc00000f0f00000f0f00000f0f00000f0fffffaaaaaaaaaaaaffff000000000000fffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00ffffccccffffcccc0000000000000000
  | 3, 8 => 0x33333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffff00ff00ff00ff00ffffffffffffffff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffffffffffffff0000000000ff00ffffffffffaa00aa00ffffffffaa00aa00f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0
  | 3, 9 => 0xafafafafafafafafffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0fffff0000ffff3333ffff0000ffff3333fcfcfcfcfcfcfcfcccccccccccccccccff00ee00ff00ee00ff00ee00ff00ee00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffff33333333ffffffff3333333333333333000000003333333300000000
  | 3, 10 => 0xffff0000ffff0000ffff0000ffff0000a0a00000a0a00000ccc0ccc0ccc0ccc0cc00cc00cc00cc00cccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffff00ff0000000000
  | 3, 11 => 0xffffffffffffaaaa000000000000000033223322332233223322332233223322eeeeaaaaeeeeaaaa00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affff0000ffff00000f0f00000f0f0000ccccc8c8ccccc8c8ccccc8c8ccccc8c800cc00cc00cc00cc00cc00cc00cc00cccccccc00cc00cc00cccccc00cc00cc00
  | 3, 12 => 0xffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaa00000000ffffffff0f0f0f0fffffffff
  | 3, 13 => 0xffff0000ffff0000ffff3333ffff3333a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaffffffffcccc0000ffffffffcccc00000f0f0f0fffffffff0f0f0f0fffffffffff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0fafafafafafafafaf0f0f0f0f0f0f0f00f0f0f0f0f000f000f0f0f0f0f000f00
  | 3, 14 => 0xfffffffffff0fff00000000000000000c0c0c0c000000000c0c0c0c0000000000f0f0f0f0f0f0f0f0fff0fff0fff0fffff88ff88ff88ff88ff88ff88ff88ff88cc000000cc000000cc000000cc0000000f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f
  | 3, 15 => 0x330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaffffeeee00000000ffffeeee0000000000000000ffffffff00000000ff00ff00aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300
  | 4, 0 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaecccccc88cccccc88cccccc88cccccc8833773377337733773377337733773377cc00cc00cc00cc00c000c000c000c00000000000ffffffff00000000f0f0f0f0aaaaaaaaaaaaaaaa8800880088008800
  | 4, 1 => 0xffff0000ffff0000f0f00000f0f0ffffff00ffffff000000000000000000ccccccccccc0ccc0ccccccccccc0ccc0ccccccccccccccccc000c000c000c000ff00ff00aa00aa00ff00ff00aa00aa000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000
  | 4, 2 => 0xff00aa00ff00aa00ff00aa00ff00aa00ffffffff00000000eeeeeeee00000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c055555555555555555050505050505050cccccccccc000000cccccccccc000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 4, 3 => 0xcccccccccccccccccfcfcfcfcfcfcfcff0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0ccccc0c0cccc0000ccccc0c0cccc0000cccccccccc88cc88cccccccccc88cc88ffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ffaa88aa88aa88aa88aa88aa88aa88aa8800000000555555550000000055555555
  | 4, 4 => 0xf0fffffffff00000f0fffffffffffffffff00000000ffffcccc00000000a0a0a0a0a0a0a0a0a0a0a0a0000000000000000000000000ff00ff00ff00ff00fc00fc00fc00fc00f000f000f000f000ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000
  | 4, 5 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e00000000000ff00ff0000000000ff00fffffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000eeeeeeeeeeeeeeeecccccccccccccccc
  | 4, 6 => 0xffccffccffccffcccccccccccccccccc00005555555555550000555555555555a0a0a0a0a0a0a0a08080808080808080aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffff0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0effffffaa00000000ffffffaa00000000000f000f000f000f000f000f000f000f
  | 4, 7 => 0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaffffffff00ff00ffffffffff00ff00ffcceecceecceecceecceecceecceecceeccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0ffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000
  | 4, 8 => 0xffffffff00000f0fffffffff00000f0fff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ffffffffffffffff00000f0f00000f0f00000f0f00000f0fffffffffffffffffffffcccc00000000ffffcccc00000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000
  | 4, 9 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffffffffffff0000555500005555ff00ff00ff00aa00ff00ff00ff00aa00ffffffff00000000c0c0c0c000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 4, 10 => 0xffffffffcccccccccccccccccccccccc33333333333333333f3f3f3f3f3f3f3fccddccddccddccddccddccddccddccddffffffffffffff000000000000000000ccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fffffffffcfcfcfc0000000000000000
  | 4, 11 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ffffffffaaaaaaaa000000000000000033333f3f33333f3f33333f3f33333f3ffafafafaaaaaaaaafafafafaaaaaaaaaf0fff0f0f0fff0f0f0fff0f0f0fff0f000ff00ff00ff00ff00cc00cc00cc00cc
  | 4, 12 => 0xfffffafafffffafa0000000000000000ff00ff00f000f000ff00ff00f000f000ffffc0c0ffffc0c0ffffc0c0ffffc0c054545454545454545454545454545454cccccccccc00cc00cccccccc0000000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00c000c000c000c000
  | 4, 13 => 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a200000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 4, 14 => 0xaaaaaaaaaaaaaaaaafafafafafafafafff00ff00ff00ff00fa00fa00fa00fa00ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0ff00ff00ff00ff00ababababababababababababababababffaaffaaff00ff00ffaaffaaff00ff0000ee00ee00ee00ee00ee00ee00ee00ee
  | 4, 15 => 0xff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc00000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f333333ff333333ff333333ff333333ffffff0000ffff000000000000ffff0000ffffffffccccccccffffffff0000000000000000000000000000ffff0000fffff0f0f0f0f0f0f0f0c0c0c0c000000000
  | 5, 0 => 0xff00ff0000000000ff00ff00000000333f333f333f333f333f333f333f333f0000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff00000000ffffffff333333330000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 5, 1 => 0x55005500550055005500550055005503ff03ff03ff03ff03ff03ff03ff03ffffff0000ffff00003333000033330000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffaaffaaffaaffaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaa
  | 5, 2 => 0xeeeeaaaaeeeeaaaacccc0000cccc0000aaffaaffaaffaaffaaffaaffaaffaaffffffccccffff0000ffffccccffff0000ff03ff03ff03ff03ff03ff03ff03ff03faaafaaafaaafaaafaaafaaafaaafaaaf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cccfcccfcccfcccfcccfcccfcccfcccf
  | 5, 3 => 0xff00ff00ffffffffff00ff00ffffffff0000000000000000fffff0f0fffff0f0ffffffffffff0000ffffffff00000000ffffffffffffffff333333333333333333333333333333330000000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffccccffffcccccccccccccccccccc33333333ffffffff33333333ffffffff
  | 5, 4 => 0x55555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0aaaaaaaaaaffaaffaaaaaaaaaaffaafff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00f0f0f0f0f0f0f0f0000000000000000
  | 5, 5 => 0xff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff33ff33ff33ff33fffffffcfcfffffcfc0000000000000000ccc0ccc0cc00cc00ccc0ccc0cc00cc00ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0
  | 5, 6 => 0xaaaa0000aaaa0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffaa00ffffaa00ffffaa00ffffaa00
  | 5, 7 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffffffff000000ffffffffff000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ccccccccc0c0c0c0ccccccccc0c0c0c0fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee
  | 5, 8 => 0xcccccccccccccccccccc0000cccc0000ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f044444444444444444444444444444444ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 5, 9 => 0xf0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffffffff000000000000fffffffffff0fff0fffffffffff0fff0
  | 5, 10 => 0xff000000ff000000ff000000ff00ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaaffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 5, 11 => 0xffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc
  | 5, 12 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f00000cccc0000cccc0000cccc0000ccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc00000000
  | 5, 13 => 0xff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff0055005500550055005500550055005500ffffff00ffffff00ffff0000ffff0000ffffaaaaffff0000ffffaaaaffff0000fcfcfcfc00000000fcfcfcfc00000000fffffafafffffafafffffafafffffafa
  | 5, 14 => 0xeeeeeeeecccccccceeeeeeeeccccccccffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0fffffffff0f00000fffffffff0f00000
  | 5, 15 => 0xfffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeef0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000ffffffff00000000ffff000000000000
  | 6, 0 => 0xc0c0c0c0c0c0c0c00000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000faf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 6, 1 => 0xfffafffafffafffafffafffafffafffacccccccc88888888cccccccc88888888ff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000cccccccc000000000000000000000000ffaaff00ffaaff00ffaaff00ffaaff00
  | 6, 2 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000ffaaffaa00000000ffaaffaa00000000fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00
  | 6, 3 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ff00cc00ff00cc00ff00cc00ff00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0701804400c0500404400c02004004
  | 5, 0, 0 => 0xc0201c1b01140301c1703c1a500c07014090114030601703c0e500c02064010114030601705804500c0204008011403008150240450500204c090114030081202404500c110140102d4030080702400500c020400f0394020340902004500c0c0080102d40302809020045
  | 5, 0, 1 => 0xc2005c0f07d4020340903c0e5078070241c0694030601702004500c07074090114030280903c0e500c0705c1c06940301c0603c0e5
  | 6, 0, 0 => 0xd4030080705c0f07dc0000c0201c090d00f6000030080705c0f03980000c02024330c80f600026008070583102d8000c003008070240f60000301c2f0b80f07d8000982d024080a40b6000030982005c2802d8000982c01c090942b600003098070a81602d8000981805c080a40b60000301c170a00b03d80000c0709c0903c1f6000030980705c2509180008c2201c09058216
  | 6, 0, 1 => 0x3098170583f02d80000c260f8170580b600003044020540902d80000c26014010200b600003098170a03202d80000c26024160f40b6000260883c0241608580000c0201c09058046000030ec0201c090e98000082c01c0903c1f600002034090200b03d80005011008130240b600003098180e40802d8000983809c0905837600003044020480902d80000c2601c170d80b6
  | 6, 0, 2 => 0x201c090a40f03980000c021304b0583760004a0982201c0905980000813024161240f600003008100580f0dd80000c0201c170cc0f60000301c170a04802d80000c180241603c47600026118070241602d800114030080702444600003008070244303d8000982c01c161082b6000030980705c4102d80000c2601c170901a6000260880702425085800098020f040058216
  | 6, 0, 3 => 0x301c1805c0f07d8000980715c5605855600003098020245402d80000c5301c0903c1f600003008071480f07d80000c021083203c1f6000031442005c1602d80000c260801702c1f60002608807058420858000981e01c090942460005000c0201c0907d80000c020244f03c1f600003098070a04e02d8000982201c400582160004d0981805c1602d80000c11060170580b6
  | 6, 0, 4 => 0x5e00c0705c0f07d80000c021740903c1f60005c00c0201c0905980016c03008070240460d4260081305c0802dc0000c021680103c1f600003008070240f07d80000c021641603c55600003098070245802d80000c020480903c1f6000030982005c1602d80000c02024080c80460000301c1703c2b07d80000c0c008070240b60000201c090cc2903d80000c090c82e03c1f6
  | 6, 0, 5 => 0x300818024160118001980204c0903c1f6000030982d0240802d80000c0201c650240f600026008090586402d80000c0218c0903c1f600026078070242406980000838130090583760002607807058420918000980705c280a40b600003008620240f03980000c26008610240b600003008070241618180000c020540903c1f6000030981805c0802d80000c2601c1717c0b6
  | 6, 0, 6 => 0x30986f05c0802d8000982c01c6e0582b600026008071006a08580000c0201c091b43a600003008070246c03d80000c2601c1d0243a6000031ac0705c0f07d8000982201c091a821600003008070241c07d80000c26060690200b6000030080705c080118001a02604c170580b6000260b007024080ad8000980705c670582b6000030980705c0809180000c0705c2e03c1f6
  | 6, 0, 7 => 0x30980705c7702d80001c090b82903c1f6000030080712c0f07d8000982201c0902021600003008100200b03d800008071082903c1f600051078200241602d80000c020240103c0e60000301c0a0240f07d80000c261d8171d40b6000030987401c09059800098021cc090580b600003008071c80f07d80014003008070240e600071008071c00f07d80000c11008190040b6
  | 6, 0, 8 => 0x3098762007502d80000c021fc59058556000260083812c160dd8000c00301c090b80f60000301c091e82e07d8001f803008070240f60007d0980201c0905980000c0201c7c03c1f6000030987b0241602d8001781e01c0903c1f60003000c0201c4203d80000c0201c7a1081f600c260080705c7907dc0000c2614c011e00b60000201c090202901180000c26028090200b6
  | 6, 0, 9 => 0x30980705c8502d800008070e00903c1f600003008091640f07d80000c07024160b804600003008070248403d80000c5101c170a00b6000030981805c6d02d8000083c024160840f600003008070584201180000c0201c0903c836000030982005c1609180000c26074152080b60002607807024080918000b0070241603c2b600026008070248102d80000c0705c160900f6
  | 6, 0, 10 => 0x3008070240f2258000b007024161202b60005000c0201c4207d80000c0705c161202460004d220870241602d80000c02024860c80f60000309c090580f0dd8000982c024160c82b60002201c090582103d80000c26080170940b60000201c0d0240f07d80000c2605c160c82460000301c170582407180000c020f00903c1f600003008620240801180000c1101c050240b6
  | 6, 0, 11 => 0x30981805c1623d8000982c01c170582b600003098070584e091800098072380905821600003008071000f07d80000c07024440b83a60002601c090588d0ad8001400301c090b81f600003088070240f07d80000c0201c8c0580b600003144180240802d8000981e01c39058246000260080d0240802d80000c0201c8b03c1f6000030988a05c1602d80000c0201c441083a6
  | 6, 0, 12 => 0x51078070242802d80009807024670582b600003044070740902d800088070241612021600003174090580f0ad80000c070242e03c1f600003248180240f07d8000981e080090582460009100c2601c1705980000c0201c4203c1f60001e01c090582403d80000c0201c9003c1f600026088090583208580000c02024010200460000201c0915c0f07d80000c020600903c0e6
  | 6, 0, 13 => 0x2601c170582909180000c020243203c9c600026078090583209180000c260081626c0b600003008170c80f07d80007807024160901c600003008070240f2698000982201c1705821600003008990241602d8002600201c090580b6000030982005c9702d80000c260080702496600003098022540102d80000c26250170580b600003008070240f06980000c020041603c936
  | 6, 0, 14 => 0x3008071380f07d8000981e01c1705824600003008a30240f07d80000c2601c170a02460d403098022880802dc000980201c5728455600003060170580f0dd800280030982005c1660000301c0927c0f07d80000c11060170200b600003008070241c06980000c0204c0903c0e60001e01c090584809180000c0201c9e03c1f6000030989d05c7502d8001340201c0903c1f6
  | 6, 0, 15 => 0x5c00c0201c0902180000c26008152a40b60000301c1d0240f07d8000980201c571541f600003098a805c0802d80000c070242e03c0e6000030982005c0802d800008090c82903c1f6000910981e01c0905980029c26008130240b600003008071080f03980000c26060a60200b60000300807024a507d80000c8801c0903c1f60002601c09058a4085800280030981805c086
  | 6, 1, 0 => 0x2601c092b81608580000c0201c2f03c1f600003098530040802d80000c020600902004600003008070cc4203d80000c2600807058ad60002601c09058ac0918000c003008090c80f600003008091e83207d80000c260600902024600003008071b80f07d80000c26008ab0580b60000300807024aa07d80000c070245603c1f6000030980705c750e980000c0201c1003c1f6
  | 6, 1, 1 => 0x30080705c7a07d8000981e01c090a0246000031440705c1609180000c0212c1603c376000030980705c2407d80000c26060172cc0b60000309807024162c980000c02024160c804600003008072c40f07d80000c0a0241603c37600003098020400802d80000c07024330b80f60000201c170a40f07d80000c0201c1902404600003008072c00901180000c26008af024166
  | 6, 1, 2 => 0x3080170580b03d80000c0201c17058046000260b007024160ad800098072e4090582b600003008072e0090e980000c2601c1705824600026008072dc1602d8000b0b601c090582b6000030080706c0f03980000c26008072d4166000030980201cb402d80000c0201c3903c1f600003008090c84303d8001340221c090588f6000260b0070242b07d8000c0030080705c0f6
  | 6, 1, 3 => 0x26088070242107d80000c02024440c83a600003220870241623d80000c1805c0802c0f600026008071c0bf07d80000c26060172f80b60005000c020243207d80000c020800903c1f600026008bd0202902d80000c2601c162f00b60000300813024080118002ec2601c17058216000260b05d024160ad80000c26008120243a6000032e8020040802d80000c0201c092180f6
  | 6, 1, 4 => 0x30981805c0b0398000080d0241603c37600003008090c80f07d80000c0201c0903cc160000300807020420118000982201c0905821600003098181a4be02d8000c00201c090a40f6000020e0090580f0dd800008070247a0a41f60000301c420b80f07d800280030980705c2860000313027024160dd8000980201c400841f600003098020241630180000c26008150243a6
  | 6, 1, 5 => 0x26008571641615580000c0221cb10588f6000030981805cc502d80000c2601c1702c1a600003060170204802d8000982c01c093102b60005107807024160918000981e01c090901f600026008070241630d80000c2005c161200b60000201c09058290118000500300807024046000030080705c440e980000c2605c083080b60005000c0201c1707d80000c07024080b8046
  | 6, 1, 6 => 0x30980705c9702d80000c0201c6903c1f600003098ca05c1602d80000c2601c173240b600003098021841702d80000c26060081380b600003028090200b03d80000c021d80903c1f6000c8098020480902d80000c0201c0903c9c600026078070241609180000c0201c1703c1f60002601c09058c702d80000c26080161380b6000032d85d024160ad80000cc601c090580b6
  | 6, 1, 7 => 0x260880733c1608580000c26008bd0200b60000300807024ce02d80000c2601c17058cd60000201c090a40f07d8000982005c160a40b600003008090c80f0398000c05000c0201c09600003008072000f07d80008c020f00905821600003098cc05c1602d80000807024440a43a6000cb0982c01c090598001400201c090a41f6
  | 7, 0, 0 => 0xa000c260080735c0970005e0981e01c090200b70002601c27024160a40b70000309807100160b80b70000335807024163540b700003008150241602c0f700003008070241703c1f70000309802054092080b7000260080715c161080b70002600807024670580b7000033500201c090580b7000030980234c16108377000d208c0201c09058217000030980205c250c80b70000309802344090200b70000309807340091d40b7
  | 7, 0, 1 => 0x3098020243202c1f70000300807024e01200b70005e00c0201c0903c1f7000a00980201c3802416700003008070240b07cdf7000a000c26008091641670005e00c26080170580b70000309802378160c80b7000030980201cdd0580b700003098dc024160c82b7000030980201cdb0580b7000030980201c081f00b70000309807024da0b80b70004d0980201c090940b7000030980201cd90580b70000309807024163600b7
  | 7, 0, 2 => 0x30080705c251200b70000201c090942902c0f700066008130241602c0f7000030980201ce60580b70000309802148160c80b7000030980201c09058e570000309802060090200b70000308c0201c090200b7000033900201c090580b700003098e3060090200b70002601c0915c160b80b7000030980201c163880b70000314402024160c80b7000030980201c172840b7000030980201c093840b700003098d3024160b8377
  | 7, 0, 3 => 0x30981805c160c80b7000000c003008070240f6000a000c260083c0241670000000c0201c091e81f6000033a00201ce70580b70000309802024b30c80b700003098020f0091a80b7000030084c024160c80b70000309807058420b80b700003008b6024160c80b7000030980705c163080b70002600807024280a40b70000309892060161080b70000301c170582e02c0f70002601c2f0582e0a40b70000309853024160c80b7
  | 7, 0, 4 => 0x30980201c09020247000030980201cee05c0b700003008070242e03c1f7000a000c260080702425700003008070244802c1f70000300807130093b40b70000300807024be02c0f70000300816108321200b7000030980201c163b00b7000030980201cd02080b700003098023ac090580b700026008072c0820a40b70001100807024080a40b7000033a80201c090cc0f7000030980201c093a40b70000337007024161202b7
  | 7, 0, 5 => 0x30980201cf505855700003008070240f1541f7000031ac0705c1602c0f700003098f401c090582b70000309802024160c80b700003098023cc160c80b70000314c07024161200b7000030980201c093c80b70000201c090582903c37700003008070241602cdf700003098170583202c2b70000300807024163c40b70000300807148161200b7000030980201c093c00b7000030980201cef0580b70005b00c0201c0903c1f7
  | 7, 0, 6 => 0xd2098020f009058217000033e40221cb10580b7000031ac0201c0903c1f70005e00c2605c160c80b700003098f801c090580b700003008070247a0940b7000030980201c251380b7000a000cf70980201c09700003024160c82e1200b70000301c1805c161200b7000a000c02024160c80f7000f600c26008d30241670000300807024b31200b7000030980201c173800b700026008130240802c217000680980204c090580b7
  | 7, 0, 7 => 0x2601c093f0160a40b7000030980201c1702c1f70000309802024083ec0b700071008071c01602c0f7000030085a004161200b7000030988801c090940b7000030980201c163e80b70000300812024161200b700003008070243a03c1f700003008070247f2840b700026008070e0090200b700003098dc01c170582b70000301c170584802c2b70000309802024590200b7000a00980201c090202970000000c0201c09058046
  | 7, 0, 8 => 0x30982201c091a80b7000030080704c0903c1f70000309905024164100b700003008071c81602c0f700003098021bc090200b70000340c26008120240b70000300807024164080f70000309802404010580b7000030980201c0902c9c70002601c17058750a40b7000030980201d003fc0b7000d20980201c09094217000fe00c26008070240b7000031440201c170580b70000309802064010200b7000a03f40300807024167
  | 7, 0, 9 => 0x30980201c172cc0b700003008070247802c0f70000309802024164200b70000300807130170580b7000030085d024161200b70000301c0a0241602c0f700003008b601c170580b7001072800201c0905829700003098020f0090200b7000030980201c0902d0670004d0980201c161080b7000a000c26008071081f7000030440201c161080b7000a000c2608807024167000030985301c170580b7000fe28003008070240f7
  | 7, 0, 10 => 0x300807024c402c0f7000030990d01c090580b7000030980201d0c0580b70000300815024161200b7000030980201d0b284557000a000c2600807100167000030980201c401a80b70000309807060161380b700003008070240b03c0e700003098021d80902c1f70000309817058320b80b70000309802428a20580b70000309802424090200b70002600809094320a40b70000309809158590580b70005e00c0705c161200b7
  | 7, 0, 11 => 0x1154500201c090580b70000300807024160e80f700003098021d8091d40b700003098020241644c0b70000340c02024440c80b70000309802448090580b7000030991101c090580b7000030980201c092fc1f70004d09807024160b80b7000a000c2601c090b81f70000304407024160b80b7000034410f024160c80b70000309807074090940b700003008070250e0200b70000201c161082902c0f7000a000c2600807024da7
  | 7, 0, 12 => 0xa00980201c0915c1670000309807024164640b7000030980201c170580b7000030080712c1602c0f7000033e40201c0903c1f70002600807024a10a40b70000309802024be0c80b7000030980201c09059187000030980201c0923c1f70007100c26008010200b70000309802048170580b700003098070584e02c2b70000340c26008150240b70005e0981e01c390580b70000300807024160cc0f7000030980245c164580b7
  | 7, 0, 13 => 0xa000c2600807058427000030986b05c160c80b7000033a80201c090940f7000030980201c6a1080b70000301c170582e1200b70000346c0201c090580b70004a348260080702416700007024160b82902c0f7000032e802024160c80b70010700c0201c090940b7000a000c0201c170580f70000201c09094480a40b70000309802468090200b70006600813024161200b7000030980201c6902c1f700003008090203202c0f7
  | 7, 0, 14 => 0x309802054170580b70000300807024be1200b7000030990a060090580b7000a000c26248180241670011e0980201c090580b7000034740201ce702c1f700003008070247f02c1f7000030980201d1c0580b70005e00c2601c161380b70000309802274170580b700003098021d8090580b70000309802174170580b7000030980201c6e0940b7000030980204c090200b7000d20982201c090582170000309807024560940b7
  | 7, 0, 15 => 0x30980201c0902d2270000309802484090c80b7000031ac0705c161200b7000030982201c090200b7000030980201c39058247000030980201c090588f7000030980705c160a00b700003008070587a1080b700003008620241603c3770000309802004081080b7000030980201cd04800b700c260080705c1602c798000a000c2601c090582e7000d20980201c4005821700003098070246a0b80b7000030991f01c090580b7
  | 7, 1, 0 => 0x660980204c170580b700003098021c8160c80b7000030988801c161080b7000030980201c4249c0b70012600c26008070240b70000309802025250c80b7000030980201cb00243a70002600807024164900b700003008070587c02c0f7000a000c02024160c8487000030980201c690580b70005e078070241602c0f70002600807024e00a40b7000030980201c2f0940b700071098021c0160c80b7000030988801d230580b7
  | 7, 1, 1 => 0x309802024780c80b70000301c090587a0b80b7000d20980201c16108217000030980201d0b1541f70000309809004080b80b700003098070584e0b80b700003008070243302c0f700003098024b0070240b70000309802024084ac0b70000014003008070241f6000030980201c8002c1f7000030980201c400200b7000fe2800309802024327000030980201d2a058557000260080705c250a40b7000030980201d29059287
  | 7, 1, 2 => 0x30980201cbd0580b70002600807024570200b70000309802024c40c80b7000030980201c0902d327000030980234c09020377000030980705c164c40b70000329c26008070240b70000340c0201c171100b700003098020243202c0e7000034410f01c170580b70000300807024164c00b70002637007024160a42b70005b0980201d2f1080b70005e0981e080090580b70000000c0201c091103a60012e00c260092d024167
  | 7, 1, 3 => 0x30980201c164dc0b70002600807148160a40b7000d209807024160b82170000309802024160c83a7000030080705c0802c0f7000030093601c0903c1f700003098024d4090580b70005100807024160a40b700003098071b81602c2b7001344500201c0902c1f7000030980201c172f80b700026008070242902c1f70002600816108320a40b70000309802024164cc0b700071008071c0161200b7000030980201cb10940b7
  | 7, 1, 4 => 0x2600807024b30a40b70000300807024160900f70000201c4c024160a40b7000030986b01c161380b7000fe00c2600807025027000022d807024160a40b70000309807074161080b70000309802174094e00b7000030980212c160c80b7000fe2800300807024487000032e80201c170580b70000309807025290582b70002614c07024160a40b70005b098070252f0b80b7000030980201c081080b700003008071c8161200b7
  | 7, 1, 5 => 0x30980201c094f00b7000030980201d0b0585570000309892060090200b70002601c0915c560580b700003008070244802c0e7000030980201d3b0580b70005000c0201c090940b7000030980709c0902c1f7000030980201c800580b700026024160c82e0a40b70002601c1805c160a40b7000a000c2600817058327000033e40221c091b40b7000030993a01c090580b7000034e40201c0903c1f70000300807024781200b7
  | 7, 1, 6 => 0x309807158161080b70000300807024161203a7000033a80201c161080f7000030994001c751080b70000309802080090582470010700c0201c161080b7000a01342600807024167000a000c11008070241670013f00c26008070240b70000201c16108480a40b70000309807024080b80b700003098024f8090580b7000030990f060090200b70000300807024c41200b7000030980201c4b3b40b7000030980201c824f40b7
  | 7, 1, 7 => 0x30980201d2105c0b70000000c0201c0903c1f6000030080712c161200b7000260085a004160a40b7000030980201d440580b700003098070241650c2b70002600807024160a40b700003098070bc170580b70002600812024160a40b70000000c26080170580b6000030980201d420580b70000301c4c09c090580b7000030980201c390940b70002601c170582902c2b7000030980201c165040b70002601c2d024160a40b7
  | 7, 1, 8 => 0x5000c0201c0905837700007024160b8480a40b70000201c380241602c0f7000030980201d490580b7000a000c0201c17058487000031440201c090a00b700003008091641602c0f7000a000807024160a40f7000030980205d480580b700003098020241651c0b7000030980705c165180b7000030980201d451080b70000309802060091b40b7000030980201c692f80b700003098070bc2e02c1f70000300809020321200b7
  | 7, 1, 9 => 0x309807014090200b7000030980709c090580b7000030980201c171e00b70005e0980705c160a40b700003098071b8160b80b70000300807024445380b7000260085d024160a40b700003098020587c0c80b70000309802534165300b70000304402024010200b70005e0981e024160c80b7000fe280030980201c177000030980252c090580b7000030980201c095281f7000033a807024160b80f70010700c07024160b80b7
  | 7, 1, 10 => 0xd4030980201c1702c1f8000030980201c0903c0e7000030980201c173100b700003008070240f0dc1f70000308c02024160c80b7000030980201c095400b70004d0988801c090580b70000000c26060170200b60002600815024160a40b7000030083c0241602c0f7000a000c26008070246a7000030980201c0953c0b700003008090041603c377000030980201c1702c0e70000309807025450b80b70000309802024330c80b7
  | 7, 1, 11 => 0xa000d53008070241670000300807024165480b7000030980205c080c80b7000260082c01c0902c1f700003008070587c1200b70002600807024f505821700003098070bc160b80b70005e07807024161200b700003008070242502c0f70000309807544170580b7000263702c01c090582b7000030980201c170583a70000201c0d0241602c0f700003008070584203c1f7000035000201c0903c1f70000309807060390580b7
  | 7, 1, 12 => 0x30980201d590240b70004d0980201c090200b70000309802080090940b70000309802024160c82470000309802004165600b70000301c090582e03c1f7000030995701c090580b7000a000c0201c090587a7000a000c26008090040870000300807024331200b7000a000c26008070584e70002601c170582e0a40b70000300807025560200b7000030995501c170580b70000300807024160901c7000030980201d540580b7
  | 7, 1, 13 => 0xd20980201c091a82170002600807024be0a40b700003098072c4160b80b700003008070241603c377000030980201d5f0580b7000a000c2622007024167000030980201d5e0580b70015d0980201c090580b70005e00c2601c170a00b70015c0980201c090580b70010300807024440a40b70011043c07024160a40b7000350980201c700580b70015b00c0201c0903c1f70000309807024165680b7000020b0b601c090580b7
  | 7, 1, 14 => 0x30080702416120247000260082c01c090580b700026008072e4090580b7000030080722c1602c0f7000261ac0705c160a40b7000ba00807024160a40b70000309802588090580b70010728003008070241f7000a016c26008070252f70000301c090582e5840b7000030980201c173140b7000033e40221c170580b7000030080705c081200b70005000c0201c161080b70000201c090202902c0f7000030980201c165800b7
  | 7, 1, 15 => 0x309807094420b80b7000030980201c170cc0b7000a000c260080702408700003008071080b03c1f70000309807024165980b7000030980201d650580b70005000c07024160b80b700003088070241602c0f70000309905024080b80b7000030980201c095900b700003098180241602c4770002600838024160c80b700003008070241603d637000a009802024160c82970005e0981e01c170580b700003098022c0152080b7
  | 7, 2, 0 => 0x300807024da02c0f7000030980705c1602d6c700003098025ac090580b700003098025a8090200b7000030980205ca20200b700003008071001602c0f700003098070e4160b80b70000309807024fc0580b700026008070e0093b40b7000260082c174090580b700003098025a4090200b700168008070241659c0b700026008130241602c4970000308c0201c170580b70000309802228090580b7000a000c2601c1d024167
  | 7, 2, 1 => 0x3008d30241603c3770013400c0201c0903c1f700026008071c8160a40b7000030980201c081380b7000030980201c095bc1f7000a000c2650007024757000030980201c090596e70000201c38024161200b700003008070242502cdf70010728003008070241670000300809164161200b7000a000807024161202970000301c090b80b03c1f7000033e40221c090588f7000030980201d6d0580b70002600807484090a40b7
  | 7, 2, 2 => 0x3008070584202c0f700003098075c4160b80b700003008070240802c0470002600807024780a40b700003008072401602c0f7000030980201c17058247000a000c26008071b81670000309820024170580b7000030980201c0923c8370000201c0915c1602c0f7000fe28026008070242970000309802024250c80b7000030980201d700580b700003008070247a0200b7001344500201c720580b7000a000c2601c09158167
  | 7, 2, 3 => 0x3098180240802c2b7000d20980201c090202170004d0980201cb10580b70002600807024c40a40b70000309802060090588f7000030980201c095dc1f7000260082c01c090582b7000030080739c165d80b7000030083c024161200b7000030997501c170580b7001740980201c090580b700026008070242902c0e70000309973008070240b7000030997201c170580b7000030988801c090200b7000a000c2600807025457
  | 7, 2, 4 => 0x2600809020320a40b70000309818024170200b70000309807238090580b70009100c2600807024167000260080712c160a40b70000301c090582e02c0f7000030980201d790580b70000300807024251200b7000a000c26008070bc1670000309802080161080b700003248180241602c0f70000309802380420c80b70002600807024160a43a7000030997801c090580b7000033dc26008090c80b700003098020244f02c1f7
  | 7, 2, 5 => 0x30980709c4b0580b7000030980201cee0240b7000030980201d7e0580b7000030085a01c0903c1f70000309820024160b80b7000030997d060090580b700003098dc01c090ac1f70000309807074090200b70005e00c26060090200b70000309809380320b80b7000030980201d7c0580b700026008070e0170580b7000030980205c590580b7000a00980201c1705829700026008070257b0a40b70017a00c260080742c167
  | 7, 2, 6 => 0x30980201c5202c1f7000030440201c0905804700003098020f0170580b70000309802060081080b700003370b601c090582b7000350980201d830580b7000a000c26008072c4167000031440201c0902c1f70005e09807024162b00b7000030980201c166080b700003098021083202c1f70000309807024166040b70000000c0201c0903c0e6000a000c26008076000970000309822024160c80b7000030997f01c090580b7
  | 7, 2, 7 => 0x309807024560200b70000309802100160c80b700003008b601c0902c1f70000309802024012cc0b7000033a80201c090200f700003008620240802c0f70000309802025860c80b7000030980201c093800b70010700c0201c090200b7000030985301c0902c1f7000f900887024160a40b7000030980705c160842b70000201c09020480a40b7000030980201d850580b700003098020244f0580b7000030980201c096100b7
  | 7, 2, 8 => 0x308807024161200b70000309802428010580b7000502800300807024167000a000d8a0980201c0970000309818024080b80b700026008070587c0a40b700003098090c82e02c1f700003098070601702c1f7000030980201c6e0200b7000030980201c170940b70000309802024da0c80b7000030980201d891081f7000030980201d880580b700003008070241661c0b700003008071300902c1f7000030980201c6d1080b7
  | 7, 2, 9 => 0x309807025890b81f700003008170583202c0f70002300807024160a40b7000030980705c0b0ac1f700003008070584202cdf700003098020800925c0b700003098070246d0b80b7000030998b01c161f00b7000030980201cde0580b700003098dc01c090582b70002600807024330a40b7000a000c2600807094427000260080915c160c80b700003008071084802c1f70000309802250090580b700003008070240f0dc0e7
  | 7, 2, 10 => 0x309807640090580b7000030980234c093b4377000030988801cb10580b70000300807100161200b700003098021680102c1f7000033dc260080705c0b70000309802058420c80b7000a000c26008070e416700003098021d8090940b700003098021641602c557000030980201c1663c55700003098020480902c1f7000036380201c170580b70d4260080704c170580b8000036342600807024167000030998c060090580b7
  | 7, 2, 11 => 0x260080705c080a40b700003098dc174090582b7000a000c2601c090942e7000260082c01c093100b7000030985a14c010580b700003008091fc590580b70000301c090b84802c1f7000030985301c090580b7000030980201c166440b70004d008070241602c0f7000a000c0201c0903c1f70000309892024163080b70000300807024da1200b7000030980201c520580b7000260082201c09058217000030980201c2f0200b7
  | 7, 2, 12 => 0x5e0981e01c090a00b7000030980201c690940b70002600807024160a42470005e00c5101c170580b70005e00c2601c1702c1f7000030980201c090599470000309809058320b80b700003098021740902c1f70000309807060170580b70000201c0915c161200b7000030980201c090948f700003008d302416120377000a000d93008070241670000301c090582e02cdf7000030980201ced1080b7000030980201d920580b7
  | 7, 2, 13 => 0x30980218c0902c1f7000fe00c26008071080b70000309807025990580b7000030980705c1602c2b70000309807024ed0b80b700003098070b4090580b70000309807660090582b7000a000d9700807024167000030982201c170580b70000000c0201c090cc0f6000030980201cb10200b700003008b6174090580b7001960980204c090580b700003098020540902c1f7000030980201c090599570000300807058421200b7
  | 7, 2, 14 => 0xa000c0201c090580f700003008070246a02c0f7000034740201ce70940b70000324818024161200b700003008070247f0940b7000030980201c0902d9e70000309802674090580b7000140980204c090580b70000309802168010580b7000030980242c59058557000036700201c1666c0b7000266680201c090580b7000030980201c650240b7000030980201c4203c1f7000030980201cf30580b70000309802048090580b7
  | 7, 2, 15 => 0x309802274090580b7000030980268c090580b70000309802174090580b700003098070242e03c1f7000030980201da20580b700003008070241603da170002600809164160a40b70005000c0201c090200b70000304402060090200b7000fe00c2601c090b80b7000030980705c2e02c1f7000030980201c173680b7000660980204c0902c1f7000030980201c096800b70000301c090582e1200b700003098020259f0c80b7
  | 7, 3, 0 => 0x309802054090580b7000030980201c090a0247000030980201c390200b700003008180241603c3770004d0980201c091b40b700003099a501c090580b7000034410f01c0902c1f70000309802024166900b7000a000c26008200241670000309807060690580b7000260080715c170580b7000030440201c190240b7000030440201cb00240b7000030980234c17058377000a000c26008093803270005e00c2601c170580b7
  | 7, 3, 1 => 0x30980201dac0580b700003099ab01c090580b7000260083c024160a40b7000030980218c090580b7000030980201daa0580b7000030980201d0b0945570000000c2601c170a00b6000030980201c09020047000030980705c166a40b7000030980201da80580b700003008090040802c0f7000030980201c800940b700003008070584e02c0f7000260080769c160a40b7000036980201c0903c1f7000034410f01c520580b7
  | 7, 3, 2 => 0xa000c26008090c81f70000304402024160c80b7000660980204c090580b7000030980204c081080b70000309892060170580b700003220070241602c0f70002600807024166cc217000030986b01c1702c1f7000036c90f01c090580b7000032e80201c0902c1f700003098070242e6c40b7000030980201db00580b700003098026bc090580b700003098026b8090583770002601c3809c090580b7000036b40201c0903c1f7
  | 7, 3, 3 => 0x30980201c096e01f7000030980705c1602db770005b008070252f02c0f70000300807024166d80b7000a000c2600818024087000a000ce400807024167000030980201c096d40b700003098021d8161080b700003098071bc170580b7000030980201db40580b7000030980705c160b80b7000d200807024160840f7001344500201c090940b70002600807024250a40b7000260081e01c090582470004d09802024160c80b7
  | 7, 3, 4 => 0x4500c260080702416700003008070240802c0f7000710980201c7002c1f70000309876024160b80b7000030980709c090940b7000f70980201c090a40b7000030980201c161088f700003099bb008070240b7000036980201c090580f70000309813024080b80b70000300817058321200b700002024160c82902c0f7000a000c26008070246d7000a000c2601c161082e7001ba0980204c090580b70000309802024166e40b7
  | 7, 3, 5 => 0x3098020246a0c80b70000201c0915c7f0580b70000309802024084580b7000a000c0201c09058df70000309807024162900b7000030980201c7202c1f7000030986b01c170580b7000030980705c1602dbe70004d00807024161200b7000a000c0201c091201f70000301c1d0241602c0f700003008070241603c477000260080715c1602c557001bd00c2601c170580b70000309807470160b80b70000300887024166f00b7
  | 7, 3, 6 => 0x3500070247502c0f700003008070401602c0f700003008071fc161080b700003098071a4160b80b70000309802700090580b700003098022a0090200b700003098020240102c0e7000030080705dbf0580b700003098070bc250b80b700003098dc01c093102b70000300807025891e81f70000309892060690580b70000309802080090200b70000309807024160b88f7000a000c26008090583270000309802024011e00b7
  | 7, 3, 7 => 0x30980201c090e81f70000309802714090580b7001c400c2601c170580b70002607807024160842b700003008071b81602c0f700026008071082902c1f7000a000c2600807024ed70002608807024160a40b7000030988801c091b40b700003098021681670c0b7000030980201c4202d3270000301c091581602c0f7000030985301c091e00b7000d200c0201c0903c1f7000030980201c09059c27001c100c2601c170580b7
  | 7, 3, 8 => 0x34740739c160b80b70000301c091fc160b80b70000309802025480580b700003008070246a1200b70002600807100160a40b7000030980201c4b02c1f700003008090587a0c80b700003008b601c093100b700003098020584e0c80b7000710980201c700580b700003008070254502c0f70000309802534090200b7001c90980201c167200b7000030980201c1671c0b700003008070243203c1f700003099c601c090580b7
  | 7, 3, 9 => 0x2601c090b82902c1f70000300809059ce0c80f7000037340201c090580b70004d0980201c170580b7000a000c260080705c1f7000030440201c170580b7000030980201c720580b70000309802730010580b7000030980201c091d43a70002600807024da0a40b700003098070242e02d32700003008070242503c37700003099cb01c090580b7000260080742c57058557000a000c0201c0905848700003099ca01c170580b7
  | 7, 3, 10 => 0x30980201dd40580b7000260082c01c090940b7000d209802024160c8217000030980274c090580b700003099d201c090580b70000309807020420b80b70000309802168011e00b700026008d3024160a437700026009d1024080a40b700003008070bc1602c0f700003008071304b0580b70000309807028090580b700026009d001c090582170000309888024160c80b7001cf00c26008070240b7000fe280030980201c097
  | 7, 3, 11 => 0x3008130241603c377000030980201c090583a7000030980742c160b8557000033e40221c0902c1f70000000c0201c4203c1f6001344500201c161080b70000309807200160b80b70000300809004081200b70002600807058420a40b70000300807024087580b700003008070584e1200b7000030980201dd50580b70000309802660090583770000201c170582902c0f7000030440204c090200b70005b098020252f0c80b7
  | 7, 3, 12 => 0x309802174093100b7000030980201dda0580b700003098070bc167640b70005e1441e01c090580b70002624818024160a40b700003008072c41602c0f70005e0981e01c0902c1f70000309802024080c80b70000322007024161200b70003000c26008071080b7000030980201c4b0580b700003098024d8081080b7000030980201dd80580b70010700dd70080702416700003008070240802cdf700003098d309c09058377
  | 7, 3, 13 => 0x30980709c161080b7000030980201c167780b70013445007024160b80b7000d200807024161202170002601c090582e0a40b70000309807024170a00b7000a000c260080705c1670d40309807060170580b80000309802024592840b7000030980201c0902ddd7000030980201c7c02c1f7000030981d024160c80b7000030980201c171a80b70004d0980201c090588f70000309802024e07700b700003008090583276c0b7
  | 7, 3, 14 => 0x30980705c1602c2470000000c0201c090200460010700c02024160c80b70000309807024ae0580b7000a000c260081302408700002024160c8480a40b70000309807025e10b80b70003000c2601c090b80b7000cb00c26370070241670000309936024080b80b70000308c0201c0902c1f70002600807024167800b7001072800300807024257000030980201c09059df70005b008070252f1200b70000000c070242e03c1f6
  | 7, 3, 15 => 0x30980201c281080b7000030080705c161e80b70000309802798090580b7000030980205c010200b70000300807024081200b7000037940201c090580b700003099e401c090580b700003008070944202c0f70000309809158160c80b7000030980201c0978c0b7000033e40201c090583a7000a000c26008760241670000309802788090580b7000033a802024160c80f70000309940024750c80b7000030980201ca60580b7
  | 7, 4, 0 => 0x30440201c081080b7000030980201ccf0580b7000030980201c090901f7000030980201c161f00b7000030988801c170580b700003008072c00903c1f70005e0981e01c090580b70000309802025450c80b700003008070e41602c0f7000712e80201c700580b7000030980218809058377000260b0070241602c2b70000301c1d024161200b70000309802060092cc0b700003098021b8160c80b70000379c0201c090580b7
  | 7, 4, 1 => 0x301c09158161200b700003098027a8090580b70005b0980201c174bc0b70000309802080390580b7000a0498030980201c09700003098070584e1f00b70000350007024751200b700003009e901c0903c1f70000309807024280b80b7000d20980201c17058217000260083c0241602c2170000309802024167a00b7000a000c26008071a41670000301c090942e02c0f7000031440201c090582470000340c2601c1d0240b7
  | 7, 4, 2 => 0x2600817058320a40b700003098072c0820b80b70000304407024080b80b70000309802024a20200b700003008071b8161200b7000cb00c2601c170580b70000309802024087b00b7000030980201cb11b40b7000a000c260092c01c097001073f803008070240b700003008070584203c37700003098e3060090580b700003098020bc160c80b70000340c0201c091103a7000030982c01c090582b700003099eb01c090580b7
  | 7, 4, 3 => 0xa00980201c090a41f70001100807024160a40b70001400c11008070240b70000301c090582e03c377000037c40201c090580b7000030980201c170200b7000a000c2600807025327000260082c01c161080b7000a000d1d0080739c167000a000c0201c091fc1670002600813024167c00b7000037bc0201c090580b700003008090583203c1f7000a000c2600807025ee70000300807025451200b7001ed0980201c700580b7
  | 7, 4, 4 => 0x3098021d8090200b70000201c38130090580b7000260b007024160b80b700003099f401c170580b7000033a00201df30580b700003098020040802c55700003008070bc161200b7000a000c260080702042700003098022c4160c80b7000030980201c09058247000030988801c090588f700026008070e00902c1f70007100c0201c0903c1f70000309802024167c80b70000309807074170580b700003098020245902c1f7
  | 7, 4, 5 => 0x10728003008070584270013f280030980201c097000a000c2601c090202e70005e00c2601c1705824700003098dc01c090942b70000309802024167d40b700003008200241602c0f70010700c0201c090580f70000309807158170580b700003008093803202c0f700003098020f00902c1f7000033a80201c170580f7000030994001c171d40b7000a000c26008072001670010700c0201c170580b70000201c17058480a40b7
  | 7, 4, 6 => 0x3008070244203c1f70000309802024590580b7000a00980201c0905829700026008070246a0a40b7000030980201c09059f77000bb0980201c0905821700003008072c4161200b7000031440201c090940b70000309802094420c80b7000030980201c175140b70000309802025f60200b7000030980201c090208f70000340c0201c0903c1f700026008071c01602cbf7000030980201cd70240b70005000c02024160c80b7
  | 7, 4, 7 => 0x1072800301c090582e70000300807130090940b700003008b601c090940b70002600807024572840b700003098020e4160c80b7000030985301c090940b7000f600c0201c090580f70002600807025fa7e40b7000030980201c167e00b700026008070e0090580b700003098270241602c377000030980201c690200b700026088070241602c21700003099401d8091d40b7000a04d11400807024167000030980201c520940b7
  | 7, 4, 8 => 0x3099fe01c090580b70000309807025fd0b80b7000030980201ca11080b7001fc0980201c090580b700003008180240802c0f7000030980201da70580b70000309809094320b80b700026008071001602c2170000309807060170940b70000309802060092f80b70002600807024167ec0b700003008090c80b03c1f700030280030980201c0970000309802064010580b7000a000c26009360240870000309802024860c80b7
  | 7, 4, 9 => 0x3008070246d02c0f70000201c090587a0a40b70000301c161082e02c0f70002600809004080a40b70002600807024168040b7000bb00c2601c170580b700026008070584e0a40b70000300807094421200b7000030980201c178000b7000034740201ce70200b700003008070247f0200b7000030982201c09058217000a000c2601c2702416700003098020f0090580b70000300807024161240f7000030980705c167fc0b7
  | 7, 4, 10 => 0x3008074b4090580f700003098071581602c5570000300807130090583770000309807024a10b80b70000314407060090580b70000309802168010940b70000309802026050c80b7000030980201e040580b700003008070e4161200b70000309802048090940b70002600807034090580b7000030980705c2502c2b700003008070258903c1f7000030980201c1680c0b7000030080705c1603c1f7000030980709e020580b7
  | 7, 4, 11 => 0x309802024168280b70000382402024168200b70005b00c26008070243a7000030980201c800200b7000030982201c0902c1f70000301c091fc560580b7000a000c26008070242870000309813060170580b70000301c090942e1200b7000a000c2601c2f0582e7000033700201c0903c1f7000a000c0201c090940f7000030980204c092cc0b700003098020241681c0b70002622007024160a40b7002060980201c090580b7
  | 7, 4, 12 => 0x30980201e0c0580b70002600807024080a40b70000300807024ed02c0f70000340c0201c090588f70005000c0201c170580b70000309802054090940b7000030980201c4002c1f70000309a0b01c170580b7000030980201ce01080b7000a000c26008072c0827000a000c11008070240870005e00c2601c170940b70000309802174090940b7000030980201d0b020557000030980201d2905855700003008090583202c0f7
  | 7, 4, 13 => 0x3098dc01c161082b700026008070245702c1f7000030980201cb10588f7000030980742c560585570000309807024e00b80b7000fd00c0201c090580b700003098020600902c0e700003008070241603c937000030980234c090dc1f7000030980201c8b0580b7000033e426060170580b70000309807614160b80b7000030994001c801d40b70002601c1d024160a40b7000030980201e0d0580b7001344500201c090200b7
  | 7, 4, 14 => 0x2650007024750a40b700003008d3130090583770000309802024083080b7000031440201c161080b70010700807024160a40b7000030980709c090200b7000030980201c4202c1f7000030980705c250b80b7000030982201c090580b7000030980201c098381f7000fe00c0201c0902c0f7000a0098020b00702416700026078070241602c247000030080705c0b03c1f7000034740201c0903c1f7000660980204c090940b7
  | 7, 4, 15 => 0x30980201c400580b700003008b601c161080b700026008071b8160a40b7000034410f01c090940b7000030980201c096180b7000030980201e130580b7000030985301c161080b70000300820024161200b70000309802024e10c80b7000030980201c950240b70000300809380321200b70002601c09158160a40b70000343c07024168480b7000260080702416846107000ea00807024160a40f700003008070241683c0b7
  | 7, 5, 0 => 0x309807148160b80b7000a000c2601c1705875700003098070bc080b80b70000309802025890c81f7000030980201e150580b70000314407024160b80b700003098020246d0c80b7000030985d0241602c2b700003098070242e02c1f70000309816108320b80b7000030980201c098500b7000030981e01c090582470002600807025450a40b700003098920600902c1f7000030980201cb31080b70000300807130161080b7
  | 7, 5, 1 => 0x309a1701c170580b700003008090c84802c1f700003098020041602c93700026008070bc160a40b7000030980201c900580b70000309807024b30b80b70000301c4c024160b80b70002600807858090580b7000032d807024160b80b7000030980201d230580b70002600807024570580b7000030986b01c170940b70000300807024085480b7000030980234c09058377000032e80201c090940b70000309802744090200b7
  | 7, 5, 2 => 0x30980205ce00c80b700003008070240803c37700003008070246d1200b70000301c161082e1200b70000201c090582903c1f7000a000c265cc0201c097000a000c0201c161080f7000030086201c0903c1f700003098072c01d2080b700003008090583202cdf7000030980201c161080b70000300818024081200b70000309802048161080b7000a000c260080909432700026008070252f8600b7000030080705c1602c0f7
  | 7, 5, 3 => 0x309807340171d40b700003008760241602c0f70000309892060090580b7000030980201e1f0580b7000030980201e1e0240b7000030980705c164100b7000030980201e1d0580b70000309802080170580b700003008130240802c0f70d4030980201c170200b8000264500204c090200b70000300807025891201f7000030980201e1c0580b70000309a1b01c170580b7000030980702416869b77000030980705c168640b7
  | 7, 5, 4 => 0x260082c01c090200b7000a000c0201c0909448700003098f8024160c80b700003098f401c170580b7002220980201c090580b700026008072c4160a40b7000260080705c670580b7000710980201c700940b70000309802024ed0c80b7000030985a004160b80b70000309a2101c090580b70000309807024160b80b70000309802174161080b7000a000c2600807024a170000309812024160b80b7000030980201c0905a207
  | 7, 5, 5 => 0xfe00c26008090c80b700003098020f0098940b700003008071a41602c0f7000030980205c3202c1f7000030985d024160b80b700003099ab01c161080b70005e0981e01c09058247001c400c26890070241670000300809058321200b700003008070241623c0f7000030980788c090580b7000030980201c720940b700026008070e04b0580b70000309802054161080b7000660980204c093680b7000a000c07024160b80f7
  | 7, 5, 6 => 0x30980201c171b40b70004d0980201c0902c1f70002600807094420a40b7000660980204c161080b70000300807024ed1200b70000309815024160b80b70000309802328090580b7000030980201c0967c0b70005000807024160a40b700003008078a00903c1f700c2604c18024170580b800003098020243203c1f700003098020243202c9c70000309802060170200b700026008070241689c0b7002260980201c090580b7
  | 7, 5, 7 => 0xa000c26008076201670000340c0201c441080b700003008070240b03d327000034410f01c161080b7000030980201c4b0940b70002600a2a01c090580b7000268a40201c090580b7000a000c2600807024e0700026008070e4160a40b7001072800300807024087000260082c01c6e0580b70006600c0201c0903c1f70000309807014090580b7000030980201c176241f7000030980201c090943a70000309802188090200b7
  | 7, 5, 8 => 0xbb0981e01c090580b70000309818024168c00b7000030980201cbe1080b70006800c2601c170580b70002601c090942e0a40b7000fe00c0201c091200b700003098028bc090580b70006609813024160b80b7000a000c260080705c257000030980705c168b80b7000030080705c4802c1f70002600a2d04c090580b7000030980201e2c0580b70000201c090a40b03c1f7000030980201c9e02c1f70000309a2b01c090580b7
  | 7, 5, 9 => 0x309802024598d40b70000340c07024440b80b70000300807024165580b70000309802048094bc0b70d4030980201ca20580b8000032e80201c161080b700003098070249f02c1f7000030980205c160c80b7000030980201c098d00b70002600807024168cc0b70000309802024168c80b7002310980201c090580b700003008070204202c0f70000309802330090580b7000030980204c0902c0e7000030080705c1602cdf7
  | 7, 5, 10 => 0x309807024be0b80b7000a000c5100807024167000030980201c091b48f70004d0980201c090580b7000a000c26008070241f7000a000c2600816108327000268e40201c090580b7000030981805c1602c3770002600a3801c090580b700003008070242903c1f700003008072001602c0f70000309892060092f80b70000000c2601c1705824600003098078dc170580b7000030980201c098d80b70005b32026008070240b7
  | 7, 5, 11 => 0xa000c0201c4c024167000030980201e3f05c0b7000a000c022d807024167000032e807024160b80b7000a000c2614c070241670023e00c2601c170580b7000000982c01c090582b600003008070247003c1f7000a000c26008071481670000301c090202e02c0f700003098078f4160b80b7000033e40221c090940b7000030980201c173b40b700026008078f0168ec0b7000030080742c1603c55700003008070263a02c0f7
  | 7, 5, 12 => 0x30980228c0902c1f70000309802534081080b70000309807024562840b70024109802024169000b7000a000c26024160c82e7000a000c2601c1805c167000030980201c251f00b7000030080705c161200b700003008070240103c1f70000201c090582902c0f70000308c020f0090580b7000030980201c9e0580b700003098020252a058377000030980201c390a00b7000a000c2600807024b370005e0981e01c090940b7
  | 7, 5, 13 => 0x3098021a4160c80b70000308c0201c090940b70024300c26008070241670002600809380320a40b700003098070249f0580b700003008070254a03c1f7000a000c0201c161084870003000c0201c0902c0f700003009360240802c0f7000030980201c1703c1f70000309802024160c88f700003008070247a02c1f7000030980201c4e02c1f7000039080201ce70580b7000fe00c260080705c0b7000030980201d211080b7
  | 7, 5, 14 => 0xa000c26008070241670000309802920090580b7000030988801c0902c1f70000301c270241602c0f7002470980201c090580b70000300876024161200b7000a000c26008120241670000309a4601c090580b7000030980201c099140b7000fe280030980201c427000030980201c0905a447000030980234c090dc0e7000a000c2601c170582b7000030440201c090200470000300813024081200b70002600820024160a40b7
  | 7, 5, 15 => 0x24e0980201c090580b70000309802934090580b7000a000c07024160b8487000030980201c4202c0e7000033e402930090580b7000d20980201c090841f7000030980201e020580b700071098071c0160b80b7000030980201c0905a4b70000309807484090b80b70000309a4a01c090580b70002600807026490580b7000030980201c781080b70000309975024163ec0b7000030980201c09058cd7000a000c260085a004167
  | 7, 6, 0 => 0x3098dc01c090202b7000a0178030980705c167000030980201c0905a507000030980201c161083a7000a000c260085d024167000030980201c0909424700003098020243202d3270000393c0201c090580f70000309807080170580b70000300807024161208f7000fe28003098070242e7000034740239c160c80b700003008091fc160c80b7000030980234c4b05837700003098071c8160b80b7000030980201cc41080b7
  | 7, 6, 1 => 0x309802020420c80b700003098070242e02c0e7000030081e01c0903c1f70000309802024010200b7000030980201e530580b70002600818024080a40b7000030980201c161380b70000309a5201c170580b700003008070242802c0f7000030980228c090580b700003008071a4161200b70000309802026510200b70000309807024780b80b70000301c2f0582e02c0f700026008090c82902c1f700003098a801c170580b7
  | 7, 6, 2 => 0x30988801c090580b7000030985301c090200b70002600807025890a41f7000030980201e550580b700003008072c08202c0f7000030980201c0905a54700026008070246d0a40b70000300807024167380f70002601c161082e0a40b7000030980201c520200b700003008070241602c04700003098070740902c1f7000030982201ccf0580b70000309807024c40b80b7000031440201c090200b7000a000c2600815024167
  | 7, 6, 3 => 0x5b09802048094bc0b7000030980705c161f00b700003008070244802d327000030980712c160b80b7000d20980201c09058217000030980242c160c85570000308c2201c090580b70000300807130090200b700003098021d8170580b7000260080795c700580b70000309802200160c80b700003008b601c090200b7000030980201c169580b70000309802080090a00b70000309807024160b83a7000030980204c170200b7
  | 7, 6, 4 => 0x309a59024160b80b7000033a80201c0903c1f700026008070e0090940b700003098dc01c6e0582b70010700c0201c0902c1f7000000982201c090582160000309802024590940b7000a00980201c090942970d4030080705c1602c0f8000a019826008130241670000201c091202902c1f70000309807024169600b7000030990a060170580b70000309809020320b80b700003099d001c090582b70000309807060170200b7
  | 7, 6, 5 => 0xc020243203c1f60013445002024160c80b7000030980201c6e02c1f70002600809058320a40b7000030980201c170588f70000309a5d01c090580b7000033e40221c161080b70000309807060090582470000308c0201c400580b70000300807020421200b70000201c090582902cdf70000300807024169700f700003098070245602c1f7000030980201c1696c0b70000309802968090200b7000a000c2601c170582e7
  | 7, 6, 6 => 0xa000c2600807024be700003098020f0090940b70003000c26008090c80b70000309a6101c090580b70000300807200161200b70000309807026600580b7000140980204c090200b70000309802168010200b70005e0981e01c161080b7000030080797c090580f70000309802048090200b7000a000d0300807024447000a000d1043c07024167000020b0070241602c0f7000030980705c0802c2b7000030980202416978377
  | 7, 6, 7 => 0x309a6601c170580b7000033e487024160b80b70005000c0201c090581f70000301c090202e1200b7000039940201ce70580b7000030980201c099900b7000030985301c010580b7000a000c0201c090200f7000030980201e630580b7000030980201c169880b70002600807024ed0a40b700003008d301c0903c1f7000030080742c1612055700003008b601c6e0580b7000263d01e01c090580b70000309807074090580b7
  | 7, 6, 8 => 0x301c170587502c0f70000201c09058480a40b70006609802024167b00b70005e00c2601c170200b700003008071fc170580b70000309802174090200b7000030980201c099a40b7000030980702417058247000030980201c2f02c1f70000308c0201c161080b7000a000c261ac0705c167000030980201c099a00b70000309827024160c80b7000a000cba00807024167000030980201c331080b7000030980201c0905a677
  | 7, 6, 9 => 0x26008070242903c1f7000030980201e6f1080b70000309802054090200b7000030980709c093b40b7000fe0980201c090a40b700026008071c0169b80b70026d00c26008079b0167000260080705c2902c1f70000309807024560580b700026009d1024169ac0b700003098070587c0b80b7000030980201c100580b700003098079a8160b80b7000032480201c0903c1f7000030980201c1702d3270010700c0201c090580b7
  | 7, 6, 10 => 0x30980201c161082470000301c27024161200b70000309802024160fc0b700003098020f8090580b7001c4280030980705c167000030980201c095140b70000309802024280c80b70000308c07024160b80b7000030982f058320b80b700003098074a4170582b700003008090943202c0f7000030981d054090580b70003000c0201c091200b70000300936024081200b7000030980201c6e0580b70000309807024330b80b7
  | 7, 6, 11 => 0x3098021746e0580b700003098022c0820c80b70000304402024080c80b7000660980204c090200b70002607807024168b80b70000309a7501c170580b7000039d02601c170580b70000309a73060090580b70000309802024e00200b7000030980201c099c80b7000a01c426008071c0167000a000c26008074840970000309a7101c170580b7000030980201cb102c1f7000030980201c090901a70000309807024169c00b7
  | 7, 6, 12 => 0x309807024160b8247000a000c260080702478700003008070242103c1f700003008090583203c37700003098020240870c0b70000201c09058299ec0b700003098220f0090580b70027a0980201c700580b70000300807024a102c0f70000300807024169e40f7000030980201c2f0580b70000309802026780580b7000030980201c099dc0b7000a000c26008071c8167000030980705c080b80b70000309a7601c090580b7
  | 7, 6, 13 => 0x5000c0201c0902c1f7000030980212c1602c3770000309802024169f40b7000000981e01c090582460005b00c11008070240b70000000c0201c1703c1f600003098021d8800580b7001344500201c170580b70000300807024281200b7000260080915c590580b7000030998c01c170580b700026008d30e009058377000260080705c160a40b70000301c2f0582e1200b7000034410f01c090200b7000030980201c169f00b7
  | 7, 6, 14 => 0x30980201d800240b7000f91340221c090580b700003098020243210c0b700003008072c0821200b7000030980201c091e81f7000260082c024160c80b700026008070e0161080b70003000c260080705c0b700003098024d8170200b70000309802164161080b7000a00980201c1610829700003008070244402c3a7000a000c2600807024c47000030982201c090940b700003098020f0400580b7000a000c26008070240e7
  | 7, 6, 15 => 0xa000c260080712c167000030980709c170580b70002600876024160a40b7000030980201c400940b7000030980201cb10580b70028200c2600807024167000030080702416a040b7000030986b01c170200b7000031440201c390580b70000309a80060090580b70003000c26008070240f70002600813024080a40b7000030980201c3902c1f7000032e80201c090200b70000309807024169fc0b7000030980201e7e0580b7
  | 7, 7, 0 => 0x309a8901c090580b700c2600813024170200b8000260080702429a200b7000030980234c090943770023e0980702416a1c0b70000300807024e002c0f7000030980201c16a180b700003098020f0161080b70002601c38024160b80b7000030981805c160200b70000309809164160b80b7000030080702416a140b7000a009807024160b8297000030980201c16a100b7002830980201c090580b7000a000c2600809020327
  | 7, 7, 1 => 0x30980201c170a00b7000030980702416a380b700026008071a4160a40b7000032e80201c700580b7000030080705c2502c0f7000020b007024161200b70004d09802060090580b70000304402060090580b7000030080705842a340b70000309802414090200b70000309802a30010580b700003008070241603e8b70000309817058750c80b70002600807024160a48f70000309802a28090580b70002600807024570940b7
  | 7, 7, 2 => 0x30980201c720200b7000030980201c390580b700003370070241603c2b7000a000cf900887024167000030980204c093680b70000309802a48090580b7000a000c0201c09020487000032e80201c010580b7000030983c024160b80b70000309802a44090200b7000030980201e900580b7000030080742c7f058557000710980201c700200b7001072800300809058327000030980201c251080b7000030980702475a3c0b7
  | 7, 7, 3 => 0x33dc26008071080b7000030997505c160c80b70002601c17058294c40b70002600807024162340b70000309807024250b80b70011d0080739c160a40b7000a017826078070241670000201c091fc160a40b700003008070240b03c1f70000309a9401c090580b700003008161083202c0f70000309892060090940b7000030980201c092180b7000030980201c090580470000309802a4c090200b7000030440201c170200b7
  | 7, 7, 4 => 0x300807a640903c1f7000030982201c400580b70000314c070241602c0f70000364c0201c090580b70000309802024089000b7000710980201c16a600b7000030980201c09a5c0b7000030080705c1603c37700026008072f4160a40b70000309807026965180b700003a540201ce70580b7000a000c26008070587c700003008071481602c0f70000301c17058751200b700026008076b80905821700026008070242902d327
  | 7, 7, 5 => 0x34400201c0903c1f7000030980201d710580b70000300809094321200b7000a000c23008070241670000314402080090580b70000340c2601c171d40b700003a7826008070241670000308c0201c091a80b70029d00c0201c0903c1f700003098020800902c1f70002600807020420a40b7000030980201c16a729b70000300807024b302c0f7000a000c26008070243370000309802a68090580b70000309802024a10c80b7
  | 7, 7, 6 => 0x309802a8c090580b70002600807200160a40b7000030980201c4b0200b7000030980201c09a880b70000309802a84090200b70000365c0201c090580b700003098020241673aa07000033dc2601c090b80b7000260082c01c170580b7000030980201c098140b7000034500201c720580b700026a7c07024164c40b7000030980201c090203a7001073f8a000c0201c09700003024160c82e02c0f70000301c1805c1602c0f7
  | 7, 7, 7 => 0x30080742c0903c1f7000030085a0041602c0f70000300807024a11200b700003008070600903c1f70000309802aa0090580b7000030980201c09a9c0b700003008120241602c0f70000309802a98090580b70000309802a94090580b7000030982201c161080b70002601c090202e0a40b7000a000c260080705c0870000301c170580b03c2b7000260080742c160a4557000260080702416a900b7000033e48821c090580b7
  | 7, 7, 8 => 0x30980239c010200b7000030980702416abc0b700003008070240f0ac1f7000030980702416ab80b7000030980201cda1080b7000030980201ca60200b70000309802024e00c80b70000309807058751380b7000030980201c0905aad7000030080721c090588f700000008070242903c1f6000030980201eac0580b7000030980201cb02a40b7000030980201c6e3100b7002abaa82600807024167001140080702416aa40b7
  | 7, 7, 9 => 0x5e00c0705c1602c0f7000033e40221c090200b7000300980201c090a40b700026008380241602c377000fe00c26008070241f70002600936024080a40b7000030085d0241602c0f700107280030080705c16700003098071082e02c1f700003099d7008070241f70000309802080090580b7
  | 8, 0, 0 => 0x30980201c090580b97200000c26ac40201c090580b8000030980201c090597602e00000cea0980201c0902c1f8000035000201c090580b03e00000c2600807058821080b80007100c26008070242502e00000c26008078f0090580b800003008070241602c0f0de00000c2600a5a01c090580b8000030980201c0905a1102e0000980201c0905c160a40b80000309802024160943202e00000eb00980201c090580b80000309914008070242502e00000c2601c09058320b80b8
  | 8, 0, 1 => 0xc26008070246d02dc000000309807058420b80b7000a000c26008070240802e00000c26008d301c0902c1f80000300807024160944802e00000c2601c09058820b80b8000030980201e5f0241602e0000000309802060090200b70000309802078070241602e00000c2600807024b10580b800003098024d8090583202e00000003098020243202c1f7000033e4260080705c1602e00000c260085a01c010580b8000030980201c120241602e0001782600807024160a40b8
  | 8, 0, 2 => 0x30980201eb30241602e00000c262480201c0902c1f80002600807024160b82902e00000c260095501c090580b8000030980201c150241602e00000c0234c07130090580b8000030980201eb20241602e00000c260080702416a1c0b800003098020b0070241602e00000d030980201c090940b8000030980201c0905a3b02e00000c2662c0201c161080b8000030980201c5d0241602e000000030980201c096241f7000030980201d510241602e00000c2600807025000580b8
  | 8, 0, 3 => 0xa000c26008070241611200000c26ad40201c090580b80000000c26008090583202dc0000c2600807024390580b80002600807024160a40b15600000cf90980201c090588f80010728003008070241602e00000003008070241602cdf7000030080702416122b402e00000c260090f01c0902c1f80005b0980201c090582902e00000c024d807024161200b8000033a826008070241602e000000a000c26008070242570000000c0201c091200b07dc0000c2600807024251080b8
  | 8, 0, 4 => 0x30980201c0905a7902e0000986b00807024160a40b8002b800c26008070241602e00000c26008070241670c0b8000030980201c096242502e00000c260080705c160940b8000030980201c099b01602e000000030980201c093b40b7000030080702416122b702e00000c26008d301c090580b8000660980201c130241602e00000c26008072c0161080b8000030980201c093d41602e00000c2600807024e00580b8000030980201eb60241602e000178030980201c090a00b8
  | 8, 0, 5 => 0x3098024d80705c1602e00000c2650002024160c80b80000000c260080705c0b07dc0000c264500201c161080b800003098dc008070242502e00000c26008070240b0841f80000000c0201c090584802dc0000c26008090583202c37800003ae426008070241602e00000c260080705a9c1080b80000309892008070241602e00000c2601cb0024160b80b80000309802a30070241602e0009b4030980201c090580b8000030980201c0960c1602e000178260081e01c090580b8
  | 8, 0, 6 => 0x30980201c09aec1602e00000c2645007024160b80b8000a000c2600807024160ca00000c26008070241602d6c80007100c26008070584202e00000c2600807024167c00b8000260080704c090582902e000000030980201c0903c1f70013400c0201c090580b03e000280d200c2600807024168000030980201c090596f02e00000c0201c090592f02c0f8000d200c26008070246a02e00000c2600aba01c090580b8000a000c2600807024e705a000000fe00c26008070240b7
  | 8, 0, 7 => 0x30980201e910241602e00000d1d0980201c090940b80000000c260080705c1602dc0000c265c80201c090580b8000030980201c870240b07e00000c26008070241602e8b8000f90980201c090582902e00000c26008070241602c218000030980201c0905a1802e00000c260090501c090580b80007100c2601c090582e02e00000c260080742c092840b8000035000201c090584802e00000c0201c090584802c37800c260080704c0905c1602e40000c26008070241602d778
  | 8, 0, 8 => 0x309802890070241602e00000c2600807024169000b80000000c26008760241602dc00000030980204c090200b7000030085a01c090580b03e0009040309802024160c80b800003098dc01c090580b0ae00000c2600807024168c00b800000280030980201c16109c0000c26008070242502d3280000309802a4c070241602e000280030980201c090588280000309802af0070241602e00000c26008070242502c0f80000340c26008070584202e00000c265d40201c090580b8
  | 8, 0, 9 => 0xc26008070241623dc0000c265000201c170580b8000030980201c090580f0de000348030980201c090200b8002bd00c26008070241602e00000c2600807024e70200b8000030980201c09059c802e0004b8030980201c090580b8000002800309807024160b9c0000c2601c09058420b80b8000030980201c170580b0de00000c260080795c090580b8000030989200807024be02e00000c2600807025fa0580b80000340c2601c090582e02e00000c110980201c090200b8
  | 8, 0, 10 => 0x30980201c094a81602e00028003aa826008070241680000309940008760241602e0000980201c09058250a40b800003098dc008070584202e00000c2600807024160842b80013400c26008090583202e00000c26008090592f0c80b80000344026008071481602e00000c2600807024168680b80000000c26008071a41602dc0000c2600807024080c80b80000367026008070584202e00000d100980201c0902c1f8000030980201ea10241602e00000c2600807624161080b8
  | 8, 0, 11 => 0x33e40201c870241602e000098024d807024160a40b8000000980201c090a40b07dc0000c2637007024160b80b8000030980201e990241602e00000c260080739c010580b8000a000c0201c090580b03e000000030980201c0902d3270000000d1d0080739c1602dc0000003008070247f0580b7000a000c26008072c00905a00000c260080742c0902c1f8000030980201c180240b07e00000c26008071c0e70580b8000036c826008070241602e00000c2601c09624160b80b8
  | 8, 0, 12 => 0x309ac2008070241602e00000ec10980201c090580b800107280030980201c0905a00000c2600807024169b80b800003b0026008070241602e00000d100980201c090580b80000000c26008070204202dc000980201c09058297e40b8000030980201ebf0241602e00000c0201c090580802c0f80029d00c26008070241602e0004d00300807024161200b8000030980201c0902c2b07e00000ebe0980201c090580b80000300807024164bc4802e00000c2600807344090580b8
  | 8, 0, 13 => 0x5e00c26008070240b07e00000c260080742c090580b80006600c26008070242502e0002807100c2600807024168000030980201c180241602e00000c26008070584202c0f80000000c2601c090202e02dc0000c260085a024160c80b8000030980201c09096c302e000aac030980201c090580b80000000c260080742c16155c0000c26008d301c4b0580b80000347426008070584202e000000030980201c800580b7000030980201c0905c0b07e000280030991400807024168
  | 8, 0, 14 => 0xc0030980201c0902dc0000003098024d8090200b70013400c260080705c1602e00000c260080705c164bc0b80000309807024160b80b03e00000c260090a01c170580b8000030980201c090944802e00000c26008070241602c2b8000030980201d210241602e00000d1d09807024160b80b80000309802088070241602e0000000000c0201c0903c1f6000004d114008070241602dc009e8030980201c090580b8000000980201c090582902dc00178031440201c090580b8
  | 8, 0, 15 => 0xa000c26008074b40905a00000c260090101c090580b800003098072c01d0241602e00000c26008070242e02c1f8000a000d030980201c0905a00000c2600807064090200b8000030980201c090942902e000000030980709c090580b7000030980201cb00240802e000198030980204c090580b8000030980201c0905c1602e00000c0216807024161200b8000fe280030980201c0905a00000cea0980201c090cc0b80000309940008072001602e00028003099d700807024168
  | 8, 1, 0 => 0x30980201c09059a902e0000980201c090582959c0b80000309ac4008070241602e00000003008070242502c0f7000030980201c090042502e0002800309802024160c80b8000030980201c09059bc02e0000994000807024160a40b8000030980201c0902c5507e00000c2600807024169780b80005e00c26008070241602e00000c2600807024700940b80002600807024160a40b0de000280030980201c09058428000260080704c090580b08600016c030980201c0902c1f8
  | 8, 1, 1 => 0x3098021680705c1602e00000c2624802060090580b80000000c26008072c08202dc00000030440201c090200b70007100c26008070240802e00000c2600807024163ec0b8000a000c26008070258905a00000ec60980201c090580b8000030986b008070240b07e00000c26b140201c090580b8000030980201c090580b6e200000c2600809058080c80b8000030980201c091641602e00000c264500201c090200b80000000c26008070242802dc0000003098070bc160b80b7
  | 8, 1, 2 => 0x30980201c130240b07e00000c269cc0201c090580b80003500c260080705c1602e00000c26008070241602c558000a000c263700201c0905a00000003008070241603c377000030980201c3c0241602e00000c26008070241602db78000a000c0201c090584802e00016c030980201c090580b80005b00c26008120241602e00000c26008071bc090580b8000030980201c09b1c1602e00000c2600807024160b80b8000030980201c091a41602e000198030980201c093680b8
  | 8, 1, 3 => 0xd200c0201c090580b03e00000c260081e01c090940b8000030980201cd005c1602e0006f4030980201c090580b800000098020b0070241602dc001c4030980201c700580b80006600c26008070584202e00000c2600807024166cc0b8000034740201c0939c1602e00000c0201c09624161e80b8000030980245c090583202e000b20030980201c090580b80000300807024160204802e00000c26008070584266c0b8000030980201d090241602e0003f8a000c26008070240b8
  | 8, 1, 4 => 0x33e426008070240b07e0000980234c070e0090580b8000030980201d1a0241602e0001980309807024160b80b800003098028b4070241602e00000c260080702416b280b8000030980201c161084802e00000c0201c090583202c0f8000030980201c090580b0ea000000a000c2600807024087000030980201c090204202e0001c4030980201c010580b8000030986b008070241602e00000c26b240201c090580b8000030980201c090580b6fa00000d030980201c090200b8
  | 8, 1, 5 => 0xa000c26008070241603e00000cea0980201c090940b8000030980201c161082902e00000c260080704c090580b8000030980201c0905aa902e00000c260080742c09058558000a000c260080705c1602e0002800347426008070241680000309802024160c91602e000000030980705c161d40b700003b3426008070241602e00000c2600807024800580b8001c100c26008070241602e00000c2600807026cc0580b80000309a80008070241602e00000c2600acb01c090580b8
  | 8, 1, 6 => 0x30980234c070242502e00000003008070584202c0f70000309802024161103202e00000c2601c090582e0a40b8000030980201c010584202e00000c0201c090588202c0f800003099ca008070241602e0000000309802024250c80b7000030980201c096240802e00000c26008071c0161080b8000030980201c170580802e0004d02600807024160a40b80000041ca000c0201c09059c0000c2601c090582e1200b80002600807024164bc2902e000710030980201c090580b8
  | 8, 1, 7 => 0x30980234c07024160de000b44030980201c090580b8000030980243c070242502e0000000301c090582e02c0f70000309807024010582e02e0000000300807024251200b70000309892008070242502e000b40030980201c090580b8000030980201c090592b02e000000030980201c092840b7000033e426008070241602e00000c26078070241602c2b80000309807024700582e02e00000c0201c0905848b3c0b800003098dc008070240802e00000c2600ace01c090580b8
  | 8, 1, 8 => 0xc2600807024e002dc0000c0201cb00241602c0f8000030980201cb00248202e00000c26008070240802c0f80000309802b48070241602e00000c260081e01c161080b80000347426008070240802e00000c260093601c0902c1f80000309807024160b94602e0003480309802024160c80b800003098070bc090582e02e0000980216807024160a40b80000309802024e70583202e00000c263700201c6e0580b80005e00c26078070241602e00000c26009d001c090580b8
  | 8, 1, 9 => 0x309802024162083202e0002806600c26008070241680000300807024160c84802e00000c260088801c090580b80000000c2637007024160adc0000cea0980201c161080b8000030980201c170584402e00000c2607807024160b80b8000d200c0201c090584802e00000c2600807026d30200b80000000c260080705c2502dc0000c2643c07060090580b8000030980201c090940b08600000c2600807400161080b8000030989201c180241602e00000c26008070241602c248
  | 8, 1, 10 => 0x33a82601c090582e02e00032c030980201c090580b8000030980201c090595802e000000030985301c090580b70007100c0201c090580b03e000000030980201c520580b7000a00980201c090582902e00000c26008070241663c0b8000030980201c0905ab402e00000c2601c090582ea1c0b8000033dc26008070241602e00000c26008074a4170580b80000000c51008070241602dc0000c260093601c090580b80000000c26008070240b07dc000000309802058420c80b7
  | 8, 1, 11 => 0x3098e3008070240802e00000c2601c0905c161d40b80004a00c26008070241602e0000000309809058320b80b70000000c2601c1805c1602dc0000c260080721c090940b80000309802b54070241602e000000030980201c092cc0b70002600807024160202902e000050030980201c090200b80000000c0201c4c0241602dc0000c264e40201c090580b8002d400c26008070241602e00000003008b601c090580b7000030980234c070584202e000280030980201c09058488
  | 8, 1, 12 => 0xa000c26008070247005a00000c265000201c0902c1f800003098d301c090582e02e00000c260090f01c161080b80017a00c26008070241602e00000c26008070240b0dc1f80000000c0201c161084802dc0000c262480201c161080b8000030980201c380241602e000348030980201c170580b8000030980201c1d0241602e000280030980201c090582980000309802024010580b0de00000c0201c09058821200b8000030980201ce705c1602e000b58030980201c090580b8
  | 8, 1, 13 => 0x30989201c090582e02e00000cd60980201c090580b80000028003008070241603dc0000c265000201c091d40b8000030980242c091641602e00000c0201c090584202c0f8000a000c26008070240105a00000d150980201c090580b80000000c260085a0041602dc0000c267d00201c090580b80000000c26008070241602dc0000d03008070241602c0f8000030980201c170583202e0000000309802048090580b7000030980201c161080b07e000000030980705c1602c2b7
  | 8, 1, 14 => 0x6600c26008070240802e00000e0909802024160c80b80015b00c26008070240b07e00000c2600807930090580b800000178030980705c1602dc0000d100980201c090940b80000000c260085d0241602dc0000c2601c090582e02c1f8000030980201c0905a1202e000178030980201c0905824800003098022c0090583202e0000980201c090582902e108000030990f01c090582e02e00000c2600807024560580b80000000c07024160b84802dc0000c2600807058751080b8
  | 8, 1, 15 => 0x30980201d0b0242502e00000c26b640201c090580b8000030980201c180242502e00000c2600807024081200b80000309914008090583202e00000ed80980201c090580b80000309940008070241602e00000c0201c096241602c0f8000030980201c170588202e00000c0201c0905848b5c0b80000000c26008150241602dc0000c26008070241602c378000030980201c161080b08600000c26008090583202ea080000309807024161d42e02e00000cc80980201c090580b8
  | 8, 2, 0 => 0x30980201c090202902e00000c260096901c090580b8000a000c260081e01c0905a00000d030980201cb00240b80000000c2601c170582e02dc000002600807024250a40b70007100c26008090583202e0002ec030980201c090580b80000019826008130241602dc0000c26008070241602d6380000309807024160b80b08600000cdc008070241602c0f8000030990501c090582e02e00000c2600807024167fc0b80000309802b68070241602e00000c0201cb0024161200b8
  | 8, 2, 1 => 0xc0201c090200b03dc0000c2600807024010200b8000030980201c870584202e000000030980201c092f80b7000030980204c180241602e00000c2600807024170940b80000000d03008070244402dc0000c2600807058427200b80000000d1043c070241602dc0000c2600807024700200b80000309adb008070241602e0000980201c09058440a40b80015b00c26008070241602e00000c26008075a8090580b8000030980201c172881602e00000c26008070242502c2b8
  | 8, 2, 2 => 0x30980201c090580ba6e00000c2600a0b01c090580b8000030980201cb005c1602e00000c260080702416a600b8000033a0260080705c1602e000000030986b01c170580b70000340c26008090583202e00000c26008d30241602c3780013400c26008070240b07e00000c2600807024a90580b80005e00c26008070242502e000000032e80201c090580b7000a000cea0980201c0905a00000c2600809058328200b80007100c0201c090584802e00000c2600807026dc0580b8
  | 8, 2, 3 => 0xa000c26008d301c0905a00000cf909802060090580b8000d20980201c090582902e00000c2601c0905a1a0b80b8002de00c26008070241602e0000980201c0939c160a40b80000309807060090580b0ae00000c2600807024520580b8000030980201c170580b4a200000c26008070241602e0e8000030980721c090582e02e00000d1d008070241602c0f8000002800309802024160c9c0000c26b740201c090580b80024100c26008070241602e00000c2600809058420c80b8
  | 8, 2, 4 => 0xa000c262480201c0905a00000c0201c09058421200b80005b00c26008070242502e00000c2600809624160c80b80026d280030980201c0905a000000710980201c700580b7000030980201c090942e02e000000030980201d210240b70000344026008070584202e00000d0300807024161200b8002df00c26008070241602e00000c264500201c170580b80002600807024160c82902e00000c2601c18024170580b8000030980201c0915c1602e000280030980201c099b0168
  | 8, 2, 5 => 0x309802168090041602e000280030980201c090581f8000003f8a000c2600807025c000980201d0b024570580b80000309807024170580b0ae0001c4030980201c170580b8000030980201c090940b156000000030980201c720580b70000309802078070240802e00000c26b800201c090580b80013400c26008070241602e000280030980243c07024168000030980201c0905a8f02e0001780309807060090580b800000280030080702416121c0000c260090a01c090580b8
  | 8, 2, 6 => 0xc2600807024c402dc0000c261685301c090580b80002600807024162082902e00000c02188070241602c0f800026a7c0201c090582902e000280030980201c090587580000000c26008070240b039c00b8c030980201c090580b8000030980201d0b0584202e00000c2600807060161080b80000309802b88070241602e00000d1009807024160b80b8000030980201ee10241602e00000c260085a01c0902c1f80000000c26008070247802dc0000c2637002024160c80b8
  | 8, 2, 7 => 0xa000c260080702416086000000030980201c4b0580b70000340c260080705c1602e00000c2601d0b024160b80b80000309807060090582e02e00000c260080705c164800b8000030980285c070241602e00000c26008070584202c2b8000033a826008070240802e000000030980201c090583a70005e00c2601c0905c1602e00000c0201c0905848b900b80000300807025890584802e0000002600807058420a40b70000390826008070241602e00000c261ac0201c090940b8
  | 8, 2, 8 => 0x3b9826008070241602e000178030980201c161080b80000347426008090583202e00000c260085a01c090580b8000030980234c070240802e00000c2601c090582e02c2b8000030980201c090590402e00000c26008070240b0dc0e80000309a1b008070241602e00000c260080704c090940b80000309802b94070241602e0000002601c090582e0a40b700000280030980201c17059c0000c260080705c161080b8000033700201c090584802e0000000309802024080c80b7
  | 8, 2, 9 => 0x6600c0201c090580b03e00000c2600809004160200b8000030980201c176241602e00000c260090f01c090200b800003ba026008070241602e000000033e40221c090580b70000000c0201c090204802dc0000c262480201c090200b8000a000c2600a2401c0905a000280030980201c0902c1f80003500c26008070241602e00000c2601c0905c160b80b8002e700c26008070241602e00000c2600807024167640b80000309802024160c80b03e00000c263d00201c090580b8
  | 8, 2, 10 => 0x5b00c26008070584202e00000eea0980201c090580b80000309802ba4070241602e000000030980201c090cc0b7000030980201c161082e02e00000c4d0980201c090580b800003098dc0080705c1602e00000d1d00807024161200b80000000c26008070587c02dc00280030980201c87024168000030980201cd00241602e0000005e0981e01c090580b700026008072c0090582902e00000cf90980201c090940b80005e00c2601c090582e02e0004b8a000c2600807024168
  | 8, 2, 11 => 0x309807024160b80b6de000000030980201c170200b70000300807024700580b03e00016c0309807024160b80b800003bac26008070241602e00000c26008070240802c218000030980201c16108ff02e0001a0030980201c090580b8000a000c26008070241602e00000c2600807024168b80b80000300807024160a40b03e0000991400807024160a40b8000030980201c090594e02e00000c26008070584202c5580000000c23008070241602dc0000c261ac07024170580b8
  | 8, 2, 12 => 0x30980201c091c81602e00000c2600807026960580b80000369826008070240b07e00000d1d0980201c170580b80013400c26008071c81602e00000c26008180241602c378000a000d100980201c0905a0001c42600807024700580b80000300807024010580b03e000000030980201c09058247000030980201e370241602e00000c261ac0201c161080b80000309807024160b80b15600000e650980201c090580b8000710980201c090582902e00000c26008070241602da18
  | 8, 2, 13 => 0x30980201c870240802e00000c26008070241602e108000d20980201c090580b08600040c2600807024160a40b8000030980201d170241602e000280030980201d0b024168000a000c26008070600905a000aaca000c2600807024168002ed00c26008070241602e00000c260080704c161080b8000030986b01c090582e02e00000c266b40201c0902c1f800003008070254a0580b03e0008f8030980201c090580b8000030980201c0905aec02e00000c260080705c1602c0f8
  | 8, 2, 14 => 0x33e426008070584202e00000da60980201c090580b80000300807024161200b37e00000c26008070244b0580b8000a000c2600807024160ae00000c2601c13024160b80b8002f000c26008070241602e00000026008070e0090580b70000309802bbc070241602e0001980309802024160c80b80000000c26008091641602dc00000a00980201c090582970000309aee008070241602e0000980201c09058420a40b8000030980201c090594502e00000c260093601c090940b8
  | 8, 2, 15 => 0x2600807025890582902e00000c2600807080090580b8000030980201c093803202e00000c2600807024164580b8000030980201c090580b11e00000c260080702416b3c0b80000000c260083c0241602dc0000c266b40201c090580b80005b00c26008070252f02e00000c2600807730090580b8000a000c26008070241705a000724030980201c090580b80002600807024160a66b02e000348030980201c090582180000309802024160c84802e00000c02078070241602c0f8
  | 8, 3, 0 => 0x3bc426008070241602e000348030980201c0902c1f8000033a80201c090580b03e00000c260080705c161380b8000030980201c0939c0b07e000098dc00807024160a40b80000309802024700583202e00000d100980201c090200b8000033e42601c090582e02e000000030980201c090940b70000309a52008070241602e00000c2600809058320a40b800003098022a0070241602e0002805e00c26008070241680000309802168070247802e0001980300807024161200b8
  | 8, 3, 1 => 0xa016c030980201c0905a00000c0234c070241602c0f8000030980201c090940b0de000280030980201c090582e8000030980201c09bcc1602e00000c0201c09058480a40b8000030980201d0b0240802e00000c260080702416bc80b8000030980201c094a41602e00000c2600807060090200b8000030980201c090587c02e000000033dc26008070240b7000030980201c090c80b07e00000003008090583202c0f70000309802024010583202e00000c260094d01c090580b8
  | 8, 3, 2 => 0x30980742c091581602e0004742600807024160a40b8000d200c26008070241602e00000c92008070241602c0f80000300807024010584802e00000c26008070240802c2b80006600c260080705c1602e000280030980201c09058558000a000c26008070241640a00000c110980201c090580b8000030980201c160944202e00000c265000201c090940b80000300807024700584802e0000002600807024080a40b70000309802024167383202e0000980274407024160a40b8
  | 8, 3, 3 => 0x30980204c090580b0de00000c2600807024160c80b8000a000c261ac0201c0905a00000c260093601c161080b800003bd426008070241602e00000c2601c09058250b80b8000030980201c170584802e000000030980201c4202c1f7000030980201c090594302e0000980201c090582902c0f80000000c26088070241602dc0000c2600a6601c090580b800003008070241602c0f07e00000c260080702416bd00b800003a5426008070241602e00000c2600807024170200b8
  | 8, 3, 4 => 0xa000c260080704c0905a00000c26008071c0170580b8000030993601c090582e02e00000003098070242e02c1f7000030980201c090593d02e0003e44d0980201c090580b80000000c2600807024da02dc0000c2600807bdc090580b8000030980201c170582902e000000030980201c400580b7000030980201c090594c02e00000c260097d01c090580b80000300807024161d40b03e00000c260081e024160c80b80005e00c26008070240802e00000c260080702416bd80b8
  | 8, 3, 5 => 0x1680980201c090582902e000000030980201c161080b7000030081e01c090584802e00000c2600a7501c090580b800026370020b0070241602e00000e740980201c090580b8000033a826008090583202e000000030080705c1602c0f7000030980201c170041602e00000c269c40201c090580b80000309a9f008070241602e00000c0201c090580b0840f8001c4280030980201c0905a0000002600807024570580b70000309af8008070241602e000000030980234c09058377
  | 8, 3, 6 => 0x33a80201c090584802e00000c26009e901c0902c1f8000030998b008070241602e00000c2600807024167b00b800003be826008070241602e0000000309807024160b80b7000030980234c090583202e000280033e42600807024168000030980201c0905af902e0000000309892060090580b7000030998c008070241602e00000c26008072c00902c1f8000030980201c090200b15600000c2600809380160c80b80005b00c26008070240802e00000c2600807024080b80b8
  | 8, 3, 7 => 0x3098020780705c1602e00000c26008090583202c1f8000030980201c0905ad702e00000c26008071c01602c5580000309914008070240b07e00000c260090f024160c80b8000030980201c270241602e0000000300809058321200b70000309892008090583202e00000c265000201c161080b8000030980234c07024ed02e00000c261ac0201c090200b8000030980201c161080b0de0004d0030980201c090940b8000033582601c090582e02e00000c2600807024a20580b8
  | 8, 3, 8 => 0x33e426220070241602e0001982600807024160a40b80000309802024161d43202e00000c260080704c090200b8000030994001c090582e02e00000c2600807064090580b8000030980201cb00241602e00000ce80980201c090580b80007100c26008070240b07e00000c26008070041602c5580000309807024160b80b0de00000c0234c07024161200b80000309802060090580802e00000eaa0980201c090580b80000309807024160b8d502e00000c26008070241602efb8
  | 8, 3, 9 => 0x309802024160c80b08600000c260080702416a700b80029d00c0201c090580b03e00041c030980201c090580b8000a000c2600807024160960000980201c09058480a40b80000300807024161200b07e00000cea0980201c170580b8000030980201c090580ba8200000c0201e990241602c0f800003098027a4070241602e00000c9200807024161200b80000382426008070241602e00000c26008070241602d288000030980201c2f0582e02e00000c26008071d8090580b8
  | 8, 3, 10 => 0xc11008070241602dc001c4030980201c090580b8000030980201c091080b07e00000c26008070584202e9b8002fd00c26008070241602e00000cf90980201c090200b80000300807024161d44802e00000d030980201c0902c1f800003098022c0150241602e00000c265d402024160c80b80002600807024160a53102e00000efc0980201c090580b80000000c26008170583202dc0000c260085a01c090940b8000034400201c090580b03e00000c2600807025f60580b8
  | 8, 3, 11 => 0x2600807024010582902e00000c260080705d830580b80000300807024161200b08600000c2600807024400580b80000309802024160ca4002e00000efe0980201c090580b8000030080742c090580b03e00000c0201c180241602c0f80002600807024700582902e00000d030980201c091d40b8000f600c26008070241602e00000c26008d301c170580b8000a000c260093601c0905a000178030980201c390580b80000013426008070241602dc00000a000c26008070241f7
  | 8, 3, 12 => 0x13400c26008070584202e00000c26008070241603c1f8000030980201c164bc4202e00000c2600807027000580b8000030980221c090583202e00000c26008070258902c1f8000fe00c26008070241602e00000c26bfc0201c090580b8000030980201c170580b07e00000c0201c090580b03c2b8000030980243c0705c1602e00000c26008076b8090580b8000030980201c090580b126000000030080705c161200b700003098920080705c1602e0000000201c090582902c0f7
  | 8, 3, 13 => 0x13400c2601c090582e02e00000c2601c090592f0b80b800026008078f0090582902e00017803008070241602c0f8000030980201c09058ac02e0000980201c0905a110a40b800003098dc008070240b07e000280030980201c090940b800000280030980201c09059c0000c2600807024161080b80000000c26008070246a02dc0000c260080705c161d40b8000030980201d2d0241602e00000c0201c0905c1602c0f8000030980201c0905b0102e00000d030980201c090580b8
  | 8, 3, 14 => 0x30980201c09096ec02e000280030980201c09058378000030980201c0905ae402e00000c2600807025890580b8000033e503008070241602e0000000300807024161e80b70000000c26008090040802dc00000030980201c161380b7000260081e01c090582902e0001780309802080090580b80000309892008071a41602e00000f030980201c090580b80000309802c08070241602e00000c260080705c1602c218000030980201c0905a6b02e00000cdc008b601c090580b8
  | 8, 3, 15 => 0x7100cba008070241602e00000c2600807024163080b80002600807024160a63b02e00000c2600813024160200b80000300807024160b80b03e00000c263700201c090580b8000033e426008072c41602e0003480308c0201c090580b80000000c26220070241602dc0000c26008070241602c9380000309802c14070241602e0002800309940008070241680000367026008070241602e00000c260093601c090200b8000030980201c09c101602e00000d1009802024160c80b8
  | 8, 4, 0 => 0x3098dc0085d0241602e00000d1000807024161200b80000309807024160b90402e00000c26008070241602f078000030980242c090583202e0003a82600807024160a40b80030600c26008070241602e00000c0201c090580b03c5580000309802060090583202e0000005b0980201c094bc0b7000030980201c0902c0f07e00000c2600807024255140b800000348260080702416085c0000d1d0980201c0902c1f80005b00c0201c090580b03e00000c260085a01c161080b8
  | 8, 4, 1 => 0x30080742c090584802e00000c0201c18024161200b80000309802024170583202e0000980234c07024160a40b80000000c2601c1d0241602dc0000c6b008070241602c0f80000309807024160b9d902e00000c26c200201c090580b8001ed00c26008070241602e000000030980201c090200b70000309802744070241602e00000c2600809058327700b80000309802024160c80b0ae00000c2616807024160b80b8000030980201c8705c1602e0000002600809058320a40b7
  | 8, 4, 2 => 0x3098d301c270241602e00000c26008070241602d3280000000cea008070241603dc00000030994001c091d40b7000030080704c090580b03e0000980243c07024160a40b8000264500201c130241602e0001780309802024160c80b80000309b0b008070241602e0000010700c0201c090580b70000000807024161202902dc000989200807024160a40b8000030980201c0905b0a02e00000d1d0980201c090580b8000030980201d980241602e00000c26008070241602f098
  | 8, 4, 3 => 0x2600807024161d42902e00000c0201c0905c161200b80000000c26008070254502dc0000c2600807058081080b80000309802c34070241602e00000c265000201c090200b800003440260080705c1602e00000c260080702416b4c0b80000000c26008071b81602dc0000c26008070240802c3780002600807024160a40b07e00000c263700201c090582b8000a000c26008070584202e00000c0201c090584802c2b80000000c2601c091581602dc0000c26008070241602f0c8
  | 8, 4, 4 => 0x365826008070241602e00000c260080742c170580b80000000c26008070bc1602dc0000c2601c09058080b80b80000309802024160c82e02e00000c2600807060170580b8000033e40201c090580b03e00000c26008070241602c8f8000a04d0030980201c0905a00034803098020f0090580b8000a000c2600807024164be0001780300807024161200b80000309802024160c8fb02e00000c26008070241602cbf8000a000c2601c090582e02e00000c260085301c090580b8
  | 8, 4, 5 => 0x340c2600807024160ea00000c2601c09a58160b80b8000030980201c170580b0ae00000003008070241603c1f70002600807024700580b086000050030980201c090580b8000d200c26008070242502e000000260080705c160a40b70000309802188070241602e00000c26008078a00902c1f80000309802024160c80b15600000c2600807024e70940b8000035a026008070241602e0000980201c090582902c218000030980201c09c381602e00016c0309802024160c80b8
  | 8, 4, 6 => 0x30980201c090580b37e000178030980201c170580b80000300807024161200b156000724030980201c161080b8000030980201c091200b07e0000980201c097e8160a40b80005b00c0201c090584802e00000c261ac02024160c80b8000030980201c090584e02e00000c0201c090582e1200b80000000c26008072c41602dc00198030980201c0902c1f8000030980201c090943202e0008f80309807024160b80b800003098e3008070241602e00000c26c3c0201c090580b8
  | 8, 4, 7 => 0x30980201c0905ac302e00000c2600b1201c090580b8000033e426008070246d02e00000c260080742c1602c5580000000c26008070944202dc0000c0201c090582502c0f8000030980201c090a40b07e0000005000c0201c090580b7000030980204c090583202e000c44030980201c090580b8000030980201e280241602e0000980201c87024160a40b8000a000c260085a01c0905a00000c26c400201c090580b8000030980201c177cc1602e00016c0340c26008070240b8
  | 8, 4, 8 => 0x260081e01c090580b08600000c260080702425be40b8000030980201c090040b07e00000c260094d01c161080b80031500c26008070241602e00000c2600807058441080b80013400c26008070240802e00000c0201d0b0247f0580b80000000c26008070e41602dc0000c260080702425c500b8000d200c26088070241602e00000c26008070247002c1f80006600c26008070241602e00000c263700201c093100b80000309b13008070241602e00000c6b00807024161200b8
  | 8, 4, 9 => 0x34e40201c090580b03e00000c2600807024164c40b80000309807024161102e02e00000d100090f01c090580b8000030980201c170580b15600000cf909802024160c80b800003c5826008070241602e00000c0201c13024161200b8000030980201c161087c02e000348030980201c400580b80005b00c260080705c1602e0000000309807024250b80b7000030093601c090580b03e0006e8030980201c090580b8000030980201c170582e02e00000003008070240b03c1f7
  | 8, 4, 10 => 0x30980201c090041602e00000e4f0980201c090580b80002600807060090582902e000280030980201c09058088000030980201cb00242502e00000c2600807026510580b8000030980201c091b81602e000348030980201c161080b8000030986b0080705c1602e00000c260080739c161080b8000030980201c091c01602e00000c2600b1801c090580b8000030980201c0905b1702e0004d0034500201c090580b8000030980201c090582902e0004402600807024160a40b8
  | 8, 4, 11 => 0x30980201c09059ce02e0000980201c090582902c2b80000000c26008093803202dc0000c260080704c170580b8000d200c2601c090582e02e00000c26008070254a0580b8000030980201c161094c02e00000c2601c0939c160b80b80000309802078070240b07e000c68030980201c090580b80000309802168070240802e000c64030980201c090580b8000030980201c161083202e00000003008070241602c0f7000260080742c090582902e00000cf900807024161200b8
  | 8, 4, 12 => 0x30980201c2f0241602e0000000309802080090580b7
  | 9, 0, 0 => 0x2600807024160a40b700c260080742c090580b800c2600807060090580b800d100980201c090580b800c260080721c090580b8000030980201c170580b700c26008070241602c21800c2600807024161d40b800c26008070241602c1f800c260090f01c090580b80000300807024161200b700c262480201c090580b800c26008d301c090580b80000309802024160c80b700cea0980201c090580b800c260081e01c090580b8
  | 9, 0, 1 => 0xc2600807024164bc0b800c265000201c090580b800c26008070241602c378000030980201c090580b700c260093601c090580b8000030980201c0902c1f700c2600807024160940b800cf90980201c090580b800c260080704c090580b800c261ac0201c090580b800c26008070241602c55816c030980201c090580b800c2600807024160b80b8178030980201c090580b800c2600807024170580b800c26008070241602c2b8
  | 9, 0, 2 => 0xd030980201c090580b81c4030980201c090580b800c264500201c090580b800c26008072c0090580b80000309807024160b80b7000030980201c161080b700c2600807024162080b800c2600807024160c80b8348030980201c090580b800c2600807024e70580b800c2600807024161100b8000030980201c090940b700c2600807024160200b8280030980201c090580b800c260085a01c090580b84d0030980201c090580b8
  | 9, 0, 3 => 0x3008070241602c0f700c2600807024010580b800c2600807024700580b800c2600807024160a40b800c2600807024161200b8198030980201c090580b800c26008070241602c0f800d1d0980201c090580b8000030980201c090200b700c263700201c090580b800c2600807025890580b8000a000c260080702416700c2600807024161080b8
  | 10, 0, 0 => 0x30980201c090580b7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03e0707f03c3fc0fc39ff3c7800000000ee00f000187be1e000000003b833c00361ffc00001fffff00f0000000000fffff800000003ffffffe003ff001fe000ff0ffc00f87ff0038000780383000f001de380000001fbc00f0000000000
  | 0, 1 => 0x7ffffc0000000000000000000198000f0000000000e03e0000000003c0fc39e0000000001fbc00ffffffc6ffdfffffffffffffc000000000380001fe000f00f0000e07cf1e39c0078f3bb03cf307def8000000198000fc0320c6e4d
  | 0, 2 => 0x1e000000003b803c00061ef86606c399b20dfccb2ad6e6d00380007e0383f00f831ff3fffffe0198000ffffffffe4de03e0000000003c0fc39e00380f800198000ff03f0e7e4d000007ffffc03ffffff1bff400e0001e3ce0c003c00778e
  | 0, 3 => 0x1981b0e66c837c0000000003ff00000000000ffc00f80001f8000e0003bc33e00361ffc00001fe00000000000000001e39c007ef3bbc3cf307def86606c380000d000000000001e39c007ef3bbf3cfb37ffff80001c0000f00f0000e07cf
  | 0, 4 => 0xffc007f8003fc3c000381f3c00001fffff000fffff007f0e67e4f19937c80cd354a464bffffffe000ff00000000000000007ffffc003ffffc00003ff001fe000ff0ffc00f8000fffff800000000000000000380f81c0000f00f03f0e7fcf
  | 0, 5 => 0x1e3ff807fffbbc3cffc7fef800ffe01fff00f003ff07800e00007f8003fc3c000381fffffffe00000000ffc00f8000ffc007f8003fc000000000007818e001c3ee30f03318fbe000007fffffffc0000001ffc6606c380000d0ccb2ad6e6d
  | 0, 6 => 0xe03e0707f03c3c00000000006606c380000d0ccb2ad6800fffff800003b83fffffffef8000000198000fc0320006401981b0e66c837f32ca8019807f07e3e03f0f00fc0f18030e1c638078f3bb3c30cf83efb99f93c664df20ffffffffff
  | 0, 7 => 0x1fc1f8ffffc3fc3f03c600c380f81c1e00f0cf03f0e7fcf1ffe00fff003fc3ffc07e0c380f81c1fc0f0ff03f0e7800000000e66c8003ffffc019806606dfffff0df00000000001e39c000003b803cf307defbffffe00000000f03f0e7800
  | 0, 8 => 0xfffe07fff03ffc0000000003ff00001fff00fffc00f8000e67e4800003c83fffffffffc00000399b2000ccb2a006601981b0e66c837c32028400838718ffe1c3113f0c33e08411981b00000000332cab5b93478e7001e3ceec0f3cc1f000
  | 0, 9 => 0x380007e0383c00f001de3b87ffffffff11ff0fffe7841e03e0000000003fffff9e00000001fffff000f03f0007c01e39c0078f3bb000f001de3800001ffffffffffffffffffffffff07f03c3c0000000003ffffe00000fff00000ff80f
  | 0, 10 => 0xfffff8000000003cf307c003ff001fe000ff00f000187be1e39c0078f3bb00000000000190120798d02fc3725cee5dfe000700003f83fc003e1ffc7800001e3cee00f3cc187be000007f8000003ffffc01fc3ffffe00000fffffffffffff
  | 0, 11 => 0x198000e000034332c835b9b7ffffffe000ff0ffffffffffe03e0707f03c3fc000381f3fffffe00000ff0fffffffffffffff8e66c837ffffffff9b7f8ff1c1ffcfefff3fcfffffe03e0707f03c3c00f001de3866f923864d0d0cc8d5d166d
  | 0, 12 => 0xfffff8000000003c00060003fffffc1fc0f0fffffffffcfe03e0701903c03c0fc39ff3c7f07fc1fc0f0f0fc0f187cfe0000706603c3fc000381f3f80f81ffffff0ff03f0e7fcf0000000660003f00c831b93400001fffff00000000ff80f
  | 0, 13 => 0xe0380707803c33c0f039df3c78e7001e3ceec0f000187be000000e66c803f32cab1b9b400000399b200fccb2a00660fff9c7ff8f3ff3fff33fdffc6606c399b20dfccb2ad68001e380007803bb03cf007defbfffffc0000f00ffffffffcf
  | 0, 14 => 0x1981b0e60c037332cab5b9b780001c1980f0ff0320e6fcf198000e000034332003419b400ffe01fff00fffc00f87ffe03e00f80fc3c3c0fc39e0c078e7001e3c0000f3cc1f7b0fffff8078f3bb3fffffffef878e70000000000f3cc1f000
  | 0, 15 => 0x7ffffc0003cf3001ec3ffffffe67fff0ffffffffff000007ffffffffffffffe00387001fe000110f0c00e0041e001ff000ffc03c003f81f3c00001fffff000ccb2a00660fffff800003b80000000000060060019b00cfcc328d6e6d
  | 1, 0 => 0x707f00003c0fc001f007f07e3f9bf0ff0fc0f18030e67e4f1ffffcbccd354a464b99f93c664df20334d5ff99f000000e66c803c000000000060060018300cc0c3081662c1981b719937c8332cab5a6487806001830eec0f3081e7be
  | 1, 1 => 0xe03e07fffffc3c0000000003ff001fe000ff0f0000e0000000007fffffffc00ffc1ffff8718e01e3c1130f3cce0fb11e39c0078f00003cf307c00380f81c0000f00f03f0e7800198000e660037c000000000380001fe000f00ffc00e07ff
  | 1, 2 => 0x300c831b9346606c399b20df334d52919200000007ef003f3cfb31bff780f8000000000f03f0e7e4dfe3fc707ff3fbc0000000003fff81fffc0fffffff0fffff00000007ffc03ffffffffffc7800001e3cee00f000187be
  | 1, 3 => 0x1f8000e0003bc03c00061ef87806001830eec0f000187be0000000660383f00c831bf3c7f07e3f9bf0ff0000000000fe07c7007f078ffc0f3e21c46606c0198000f00000000001fc1ff07f003c3c0fc061f000000000000ffffffff0000f
  | 1, 4 => 0x660003ffffff1b9347800001800eec0f3001e7be000000078f0000000000000000ffe01fff00f003ff07fffe03e000660003fc0fc39e0000000000000e00000000078e1981b0e66c837c30c20598b00000000000000ffffffffff
  | 1, 5 => 0x1fc1f8f80fc3c3c0fc39ff3fff001fe000ff00f000180001e39c0078f3bb3c30cf8210400fffffffffff003ff07fff01f838ff80f87003f0c1de3bffffe00000fff334d5ff99f180180078f03303cf3059ef3e6001f8000fd0fc800f07ef
  | 1, 6 => 0x1e39c7f870c44c3cf307c10400001fffff000ffc00007f0e1c63ff870c44c3cf307defbe11e3c78711cc3c7193662cfffffff99fffc0ff37ce46cbff001fe000ff0003ff07800003800078f38303cf301def87ee7c39fbeeffcfbeedffff
  | 1, 7 => 0xfffff8078f3bb0000000000066000399800dfccb20d6e6d003800078f3bb000f001defb87e71ffe3c11cf0fcce7041fffffff8003fc3ffffffe0000000001e3c000fffff007b0fffff800000003c0003800000000039fbe000cfbee007f0
  | 1, 8 => 0x3ffff8003fc000ffc1fffc00ffffe00000fffc0007ff01800000660033f30c835b9b46606c399b20dfcc800d066dfffff8000000000000001ffc7fffe3ffff0ff0ffff1f830180180066c033c000000000380f81c1fc0f0f0fc0f18030
  | 1, 9 => 0x1e000000003b803c0006000399f92399b2f20ccb2a29662ffffffff8f3ff0000000000380f81c0000f00f0000e07cf003ff807ffc03fffffffffff80001c0000f00f0320e6fcf1981b0e000034332003419b46606c00000000fffffd6800
  | 1, 10 => 0x660003fc0fc39ff3c00ffffffff00ffffff07ff000000007ffc00000ffc0000000001fffff000fffff297f2ffffffffffffffc0fc39ff3fffffffffffffffffffff80019b9b0e7ecbb7f32fab5ffbc7e06c399b2effcfb2adefff
  | 1, 11 => 0xfffff800003ffc00000000007fe7e01e3ceec0ffcf1f7be1e39c0078f03303cf307def3fffffffffffffffc00f87ff1e0000060c3b803cc2061ef86606c0198000fccb2ad6e4d1e39c0078f3bb03cf3061efb81fffc7fff10f307ff27800
  | 1, 12 => 0x78f00003cf3001ec078e6001e30eec0f3c81f7beffc1b7fffffffc000000000000001fffff000fffffe7fffffc007fe603fffffc83fbfff8718ffe1c3113f0fffe78411fc1b0fe6c83ff3fcab7b9f47f07e3f9bf0ffcff2fdee7d
  | 1, 13 => 0x1e39c0078f3bb03cf307dffc7e06c399b20dfcfb2adee6d1981b0e66c837f00c831b9378718ffe1c3000f0c33e0840e03e0707f03c03c0fc39ff3fffffffffffffffffff007f01981b0fe6fc3ff32cab5b9f478001fffffee0fffff187fe
  | 1, 14 => 0x1981b0e66c837ffffff5b9b47f07e3e03f0f0fffffffffffffffffffffffc3cf307c003ffffffe000ff0ffc00f87ff1e01c0000f3b803c03061efb99f81c6640f20334d029192fffff800003bb000003fe03b99f93c6041f203041129002
  | 1, 15 => 0x18030e060804f0208b021046606c399b20dfffffffffff000007ffffc003ffffffffc078001fe000ff00f000187ff1fc000f80003c03f000600c38718ffe1c3113f0c33e0fffe03e07fffffc3ffffff9ffffff07ffe000ff0ffc0ff87ff
  | 2, 0 => 0x7ffffc003ffffffffff80f81c0640f000000000000e03fff07fffc3fc0fff9ff3c00f8001fc000f003f0078001981b7ffffc37ffffff5bff40000000000000ccb2ad6e6de03e0707ff3c3ffcff39ffffe71efff9f31dffcf3bf6e6d
  | 2, 1 => 0x7f8000003ff00001fc3ffffe01980fffc0320ffe4fffc1fff8003fc3ff003e1ffc7800001e00ee00f3c0187befffffffffffffc3cf307defbf8f81c1fc0fefff3f0fffffe0000000000003c0003800007f07e3e03f0f00fc0f18000
  | 2, 2 => 0x1ff9f8ff8ffbf03ff3c7def8780700003c0e00f00c18030e03e07ffffc003fffff9ffc00000000000000fffff000001fc1f8f80fc3c3ff0ffe21c780f81c1fc0f0ff03f0e7fc0e0000700003c03fc00381fffff001fffffff0ffffff87ff
  | 2, 3 => 0xffc007f8003fc3ff00061ffbffffe00000000ffffff80001e39c7fffffbb3ffffc7dff878ff001ffceef0f3fc1ffbe000007ffffc03fffffc01fc380001c1fc0f00f03f0e07cf1ffff807ffc3fc00ffc7e003fffffffffff0f0000000000
  | 2, 4 => 0x1981b0e66c837f0208b021046606c399b20dffffffffe6d1981b0fe6fc37f3fcbf5b9f400001ffffffff00000007be000000000038003c00001ef86606c399b20df00000000001981b0e7ef837f3efbb5bff460000000000c00c0001062c
  | 2, 5 => 0x1981b00000000332cab5a00380f81c1fc0f0fffffffffff00000000000003c0fc39ff3c6606c399b20dffcbfaf7fef064048180340800d01420043fffffffffffff003c00778efffffffffffffc3c00061ef87800000000ee00000000000
  | 2, 6 => 0xe00607f870c40fc30cf82107e6fedf9ff2fdffcbfaf7fefe03e0007e0383fc0fc39ff3fffffffffff000fffffffff01ffff8f99fc3c03f37c640c399f93c664df200000000000000007f8003fc00000001fffffffe00000ff000000ff80f
  | 2, 7 => 0x660003fffffffffff80f81c1fc0f0ff0000e0000e0460f18104400c10448000399f93c0640f00334d5291821e39c0078f3bb03cf007defbfe001f8000ff0ff800f87ffffc007ffffffc3ff003e1ffc000000198000fc0000c064d
  | 2, 8 => 0xffc7fff81fc7c0ff07ce00c00006c019b200f0032a06800e03e0701903c00c03408460878e7001e3ceec0f000180000000000000000000ffc1e00078e0001e3ceec0f3cc1f7bee1c63ff870c44fc00c382107ff06dff9b2ffffff2afefff
  | 2, 9 => 0xe67e4f18003c80cd354a464b99f9200000f200000029002e1fe3ffff0fc7fc3fcf9ff3f80181c01c0103f0030e0841e0000707f03c3fc0fc39bf3c6606dfffff0dfccb2ad6e6d1e39c0078f3bb03cf307de3b80f81c1fc0f0f000000078e
  | 2, 10 => 0xf98007f8003f43ff003c1ffc00001fffff00fc0320c6e4dfe39c7078f3fb3fcf33fdffc0000001e3ce000f3cc007be000007ffffc003fffff5bff7ffffe00000ff000000390021fb9c0e78f3bf33ef337dfff99f93c664df203340028192
  | 2, 11 => 0x1e380007803bb000f001de3878e7001e3ceec0c3c8177aef9bfb000000003fffffde003f8ff000000000fffffff800fffff8e66c837fffffffe00000f8001fff00f003ff0780000000007e0003f00f831bf340700e3e00301000c0300000
  | 2, 12 => 0x7ffffc0000000001fc000ffe01fff00f0ffff1f8301e39c0078f38303cf307def86606c399b20dfccbffd7e6d1fb9f0e7efbbfc000000000381f83c7fc1f0ff07f1e7fcf000007ffffc00000ffc000038718ffffff11ff0c33e0841
  | 2, 13 => 0xcd354a464bfffffff9b2fff00000000001ff9f8078f3bf03cf307defbffe71ffe3cffc00000000000038000660003f00f831f93780f81c1fc0000f03f0e7fc0f9bfb000000003f2febde00000001fffffffffffff007ff
  | 2, 14 => 0xffffffffffc00000000000038718e0000011300000e0801ffc1fff80fffc3ff03fe1ffffff8000000000fffffff8001981b0e66c837fffcabfbfffffe71fe000ff0fffccff7ff1e3ff807fffbbc3cf307def878e7001fffeef0f3cc1f7be
  | 2, 15 => 0xffc00700003f83ff003e1ffc78e7000000ee00f000187befffe07fff03fffc0fc39ff3c78e7001e3ceec0f3cc1f62c000000e66c837f00c831b9b78718ffe1c3113ffffffffff1e39c0078f3bb03cc2079efbff001fe000f00ffc00f87ff
  | 3, 0 => 0xfffff800003ffc000035a0347f07e3f9bf0ffccb2ad6e6d1e3ff8078f3bb03cffc7fef87f07e399b20ffccb2adee6d1e0000000000003c0006000387001fe1c3110f0c33e0041003fc007ff003c00ff01e0006606c399b20dfcfbeedffff
  | 3, 1 => 0x3c30cf821040000000000000fffff007b000000000000003fffff5bff7fff81fe000ff0ffff0fffffffc63ff870ffcfff0cfe3ffc6606c399b20dffffffd6ffdffffffffffffff32cab5b9b47800000000ee00f3cc1f7be
  | 3, 2 => 0x7ffffc003ffffc7dffb80f81c1fc0f0ffffffe7fcf1fb9f7fffffbfc0000000003ffffe39fbeeff0000000000000007ffffc003fffffe1ffc7806000000ee00f3081e7bee1c63ff870ffffc30cf8213fff001fe000ff0cf800d87ff
  | 3, 3 => 0x1fc1f8e66c837f3fcbf7b9b7ffffffe67fff00000000000e0380707e03c3fc0f839ff3f8718ffffff113fffffe0ff1000007f870c003c30cc00103ffffe00000000fffccff000fe000700003f803c00061efbffffffffffffff0000e07cf
  | 3, 4 => 0x1e0000078f3bb03c00061ef86606dfffff0dffffff007f0ffc60ff8107fc3ff047e1ffc7f06c3e0320f00fc0a18030e03e0707f03c3fc0fc381f3c78e7001e3cee00f3cc1f7bef9bfb7e7fcbf7c000000000399f93c664df20030c409192
  | 3, 5 => 0xe03e0706603c3fc0fc39ff3fffffffffffffff03f0e7800ffc1b7fe6cbfffff003e1ffc78000000000000f000187b0ffc63ff8003fc3ff0cfe3ffc78e7001e3ceec0f3ff1ffbeffc007f8003fc332003419b478e7001e3ceec003c007000
  | 3, 6 => 0x3ff807ffc03c0000000003ffffe00000fff00000f800f1981b0e66c837f32cabff9bc78ffe01e3ceef0f3cc1ffbe000000000000000000001fff80001ffffff00fffffe07ff1981b0e66c837c00ca81a0007800001e3c0000f3cc187b0
  | 3, 7 => 0x7ffffc0003c00001ec380001c0000f000000000000ffffffff8f3ff3fffffffffc7f07e000000f000000180001981b0e66c837fffffc00003fffffc1fc0f0ffffffff8001fc1f8f80fc3c03f000600c078e71fffffeec0000000000
  | 3, 8 => 0xe1c63ff870c44fc300380107ff001fe000ff0ff000f87ffe03e0707fffc3fc0fc39ff3fff001fe000ff0ffffffffffffc7fff87fc7cfff0ffe21c7fffffffffffff0000000000fffff8e0000343fffffff9b7800000198000ff0320e6e4d
  | 3, 9 => 0x1fc1f8fe6fc3fffffffffffffffffffffffff0fc0f18030000007ffffc44fffffc01fc7f8ff1c1ffcfef0f3cc1f7be1f8007f8003bc3ff00361fffffe01ffe00ffcfffc0ff7fffffffff870c44fffffffe1078718e00000000f0c33e0800
  | 3, 10 => 0x3ffffc01fc000001fffff000c0320006401e380007803bb03c00061ef878e7001e3ceec0f3cc1f7bee03e0707f03c3fc0fc39ff3fff001fe000ff0ffc33f8fffe03e07ffffffffc0fc39fffffffffffffffffffc00f8000
  | 3, 11 => 0xffffffffffc37c00000000038700dfe182113f0c22e08411981b0e7ef837c00000000006606c380320d00c80a10020000007ffffc0003f03c000c060e6001e3cecc0f3cc177be0039c0078f003000f301c0007800000000ee00f3cc187be
  | 3, 12 => 0x7ffffc003ffffc61fc380f81c1fc0f0ff0ff3e7fcf000007ffffc003ffffc1ffc3ff00038000ef0ffc00f87ff1981f8e66fc37f32cbf5b9b780f81c1fc0f0ff03ffe7fcf1981b0e7ffc37f32fff5b9b400001ffffffff0fc0f187ff
  | 3, 13 => 0x7ffffc003fffff83fc4000000198000fccb2ad6e6dfffff8078f0003fffffffec07f07fffffffff0fc0f187fffe0007f8003f83ff003e1ffc00e01c1fc0e0ff03f0c7fcff9bfb7e7fcbf7fc0fc39ff3c7f07e3e0000f00fc0f18030
  | 3, 14 => 0xfffffffff03ffc000000000000e0000000000003c0070001fc1f8f80fc3c03fffc7e0c3ff061ff830ffcfff08fe7ff000000000000003c00001ec07f07e3e03f0f00fc0f187ff000007ffffc003ffffc01ffc000003e03f0f00000000030
  | 3, 15 => 0x6380070c00c000cc02003ff001fe000ff0ffc00f87be0001b0066c803f00cab1b9347ee7c00000000fffffdf800000007fffffffc0000001ffc6606dffffffffccb2ad6fff000000e66c837c00000019b78718ffe000110f0c33e0841
  | 4, 0 => 0x1fc1f8f80fc3c03c030600c3ffffe00000000fffffe78001f81f0e66f83ff3ecbb7b9f47806001e3ceec0f3cc1e7bee1fe7ff9f3c44fc33df861047800000000ee0000000078e000007fffffffc0000001f3c6606c399b20df0c0001062c
  | 4, 1 => 0xfffff800003ffc000039e03fff001fffffff000000000001e39c007803bb03cf307def878e7001e3ceec000000078effc000e0000343ff003e19b47f07e380320d00fc0f180201fc1ffffffc3c3ffffc61fc0000003e03f0000fc0f00030
  | 4, 2 => 0x198007f8000343ff00341ff7ffffe00000000cfbeedf800003800078038303cf001defb99f93c664df20300d0211821e39c0000000003cf307dec000ffe0000000f0000007800fffffffffffffc0000001ffc00001ffffffff0000000000
  | 4, 3 => 0x1e39c0078f3bb03ff3c7def8000000198000ff03f0c6e4d003800078f00003cf301dec078e7001830eec0f3cc1f7befff9c7ff8f3ff3ff003e1ffffffffffffffff003ff07800198180e60c037332c23599b400001c664df200000000192
  | 4, 4 => 0x1fc1fffffffffc0000061fffffffe00000000fffff1f0000000000660003f00c831a0000000000000000ffc00f87fffe000700003f83c000381f3fffffe00000000fffffff800ffc007f8003fc3ff00381ffffff81ffffffff0000000000
  | 4, 5 => 0xe03e0707f03c3f00f831ff3c0000001fff00f0000000000ffffff07f03c3fc0fc39ff3c78e7001e3ceec0f3cc077beffc007f8003fc3ff003e1fffffffe00000000fcbfaf7800fffff800000003ffcabfa0007ee7c39fbeeff0f3cc1f7be
  | 4, 6 => 0xfff9c7ff8f3ff03cf307defb99f93c664df2000000291920000000660003c00c00198306606c399b20dffcf3bf6e6d000007ffffffffc30cf83ffc7e07c3803e0f00f80e18030ffc1b000000003ffffffa0000007e0003f0000000f00000
  | 4, 7 => 0x1981b0e66c837f3ecab5bff7ffffe01fff00ffffffff8001e39f007efbbbc3cfb87fef878e71ffffffff0f3cc1f7ff000000078f3bb00000001ef800000399b200fc0320c6e4dfffff800000003fffc3fe003ffffe00000000ff3fcff800
  | 4, 8 => 0xfffff8000003c3ffffffe003ff001fe000ff0ffc0ff87ffe67e4f19937c80cd354a4003fffffffffffff00000180001fc1f8000003c3fffffffffc78e7000000000fffff1f000fffff8f80fc3c3ffffffe0c07f07e000000000fc0f18000
  | 4, 9 => 0xe03e07fffffc3fffffc01fc3ffffe00000000fffffff830e03e0707f03c3fc0fc01df3800001c1fc000ff03f0c6fcdfffffffffffffc00000a400bff001fe0000d0ffc00f87fdfffff80000000000f001c00380f81c1fc0f0ff03f0e7fff
  | 4, 10 => 0xfffff8078f3bb03cf307defb8718ffe1c3113ffc3ff88711e3fc8079f7bb03cf747defbffffffffffff000000000001e39c0078f3ffc3cf307deffff001ffe3cff0fffccf87ff183980078c3b3030f205debbfffffc1ffcfef0000000000
  | 4, 11 => 0xe03e0707f03c3fc0fc001f0000000000000000fc0f18030ffc007f8003fc3ff003e19b7ffffe399b20df0000000000ffc7fff870c7cfc30cfe2107e6fec399b20dffcbfaf7e6de03e0707fffc3fc0fff9ff3c00ffe01fff00f003cc07000
  | 4, 12 => 0xf9bfb7ffffff7c0000000003ff001c0000f00ffc00f87cf003807fffff833ffffc1dffb98f91c064cf20330d4291921e39c000003b803cf307c0038718ffe1c3113f0c33e0800ffc007f8003fc3ff003e1fc3ff001fe000ff0000000078e
  | 4, 13 => 0x18030e660807f02c8b1b93400001fe1c311300000000411e39c0078f3bb3fffffffffc00000000000000f3cc1f7be00000707f03c3c0000001f3c78e7001fffeec0f3ff1f7be1981b0e66c837f32cab5bfff80f81c664df00334d521192
  | 4, 14 => 0x1981b0e66c837f3fcbf7b9f7ff001fe000ff0fc800f07efffc007f8003fc3ff00001fc3ff001fe000ff0ffffff87fffffe07fff03fffff003e1ffc6706e3f9b30dfccf2bd6e6dffc1b7f8003fc3ffcabfbffc00e7c01fbe00f003ee07800
  | 4, 15 => 0x3ff807ffc03c00ffc1e00078e7001e3ceec0f3cc1f7b01fc1fff99fffc03f03c606cb87ffffe1c311ff0c33e7841000007ffffc0000000001fc3ffffe01e3ceecfffffff8000000000000000000003fe03f80f81c1fc0f0f003c007000
  | 5, 0 => 0x3ff80000000000ffc1e003871fffe1ff113f0c3fe0841fffff800003ffc000007c03b87181fe1c0113f0c30e0841fffff800000003ffffffe1040000000000000fffffffffffffff800003ffc00003fe00380f81fffc0f0fffff0e7fff
  | 5, 1 => 0x3e4801934000003540400007ffe3ffff01f00fff07800000007ffffc003c30cc00103f8ff1c1ffcfeff03f0e7fcfffc1b7fe6cbffc000000000380f81c1fc0f0ff03f0e7f8effc007f8003fc3ff003e1f3c6606c399b20df000000066d
  | 5, 2 => 0x1981b0e7ef837c3cf3001ec066ffe39fff0dfccbffd7e6d1e39c7ffffc003ffffc7dfc3ff00ffe003ff0ffc03f87fff981b7e66cbf7ff2cabdbfbf80f81c7fcdf2ff03f0e7fdfe03e0007803833c0fc39fe3878e7e01e3feec0f3cf1f7be
  | 5, 3 => 0xffc007ffffffffff003e1ffc0000000000000fffffe7fffffffffffffc003ffffffe003ffffffffffffff0c33e0841e1c63ff870c44c000000000380f81c1fc0f0ff03c0e77cf1e39c7fffffbb03cf307defb8718ffffffffff0c33e0fff
  | 5, 4 => 0xe67e4f19937c80cd3540064380f81c1fc0f0ff03f0e7e4de03e4f07f37c3fc0fd79ff3c00001ffffff0f00000007ffe03e0707f0003fc0fc39ff346606c39fff0dfccb2ad6e6d00380707f03833c0fc01df387f07e3e03f0f00000000000
  | 5, 5 => 0x3ff807ffc03c00fc01e00000ffe01fff00ff0fffe7841fe3fc7ffffffbc000000000078e0000000ee00f3c01f7befffff800000003fffffffffc0000000000000fffffff80000000000003ffc000000003f80f81c1fc0f0ff0320e6fcf
  | 5, 6 => 0x1981b00000037c000035a03478e7039fbeeeccfbee1f7feffffc7ffff3fffffff3fffffffffe0000000000000ff8001fb9f0e66c837f3efbb7f9b47ee7c00000000cfbeedf8001981b7fe6c837fffcab5bff466001fffff0d0fffffd07fd
  | 5, 7 => 0xffffffffffffff3efbb7fffc78e7001e3ceecfffff1f7befffffff8000003ffffffffc3e0fe1c1ff0fcffc3f8f7fef1e39c0078038303cf307de3be6fedc1fc0f0ffcbfaf7fcffff9c7fffffff3ffffffdfffffffe39fbeeffffffffffff
  | 5, 8 => 0x1e39c0078f3bb03cf3001ec3ff001fffff000ffffff87f0fff9f7ffefbffffffbbffffffff81c1fc0f0fffff0fffcf063840018338800c3102464878e71ffe3ceecfffcc1f7feffc1b7ffffffffffffffbfffffffffffffffffffffd6ffd
  | 5, 9 => 0xe03e0000003c3c000039e03ffeffdf9ffefffffbfefffff1e39c7fffffbb3ffffc01fc07ee7c39fbeeffccb2ad6e6dfffffffffffffff2febdffbf80f81c1fc0f0fc0320c6e4dffffffffffffffffffc00003ffffffffc0fffffffffffff
  | 5, 10 => 0xffc00000003fc000003e003fffffffffffeecfffffffffefe3fc0078f3bb3fcff3ffefbffffffffff0dffffffffffdffffffffffffff00c831b937fffffffffffffffc00007f0ffffffffffffffffffffff3ffffffffffffffffffffffff
  | 5, 11 => 0xfffffffe6cbfffffffffffffffffff9ff2fdfffffffffefffffffffffffffffcabfbffffffffffffffff0f3cc007b0fffe0000000003fffc3fe00078e71c1ffceecff3fc1f7feffc1b0e66c837fffcabfb9b7f8ff1ffffffefffffffffff
  | 5, 12 => 0xfffffffffffffffffffff9b7ffffffffffffffffff1f7fee03e07e7fcbc3ff2feb9ffbc78e7000000eec000001f00efffff8060c0333fffffff8b3fffffffffffffff3fcfffffffffffffffffffc0fc001f03ffe7000000000fffccff000
  | 5, 13 => 0xffc00000003b83ff003e1efbffffffffffffffffccff7ffffffffffffffc3ffffffffff99001c6000f203340028192ffc007ffffffc3ffffc01fc06606dfffff000fffffd6ff0fe3fc000000003fcff3fe003e6fedffffffdfffffff7fff
  | 5, 14 => 0x1fb9f0078f3bb33efbb7fefbfffffffffffffcc800d066d180187ffffc333ffffc59ff3fffffffffffff0c3081662cf9bfb7e7fcbf7f32cab5b9b7fffffffffffffccb2ad6800fffe07fffffffffffffffffffffffc1fc0000ffffffffc0
  | 5, 15 => 0xfffffffffffffffffc3fffffff00000000000ffffff8000ffffffffffffffffffffffc07ee7dfffffefffffffdffffe03e00000000000000000003ffffffffffffffffffe7fffe67e4800000000cd354a4003ffffe00000000fffff00000
  | 6, 0 => 0x3800078038300000000003fffffc1ffcfeffffffffffffe3fc707f03c3ffcff3fff3fff06dff9b2fffccb2ad6e6dffffffffffc003ffffc01fc3e6f81f9fc0fdffcbf0f7fef1e39c0078f3bb030c20598b3ffffe399b20dfccb2ad6e6d
  | 6, 1 => 0xffffb7fffcbffffffebffffc78e70018300cc0f3cc1f62cffc007f8000003ff003e1fc3ff000000000000000000000fff9c0078f3bb3fff33fdefbffffe00000000ccb2ad68001e39c0000000000000000003ff001ff9b2ff0fff2af87ff
  | 6, 2 => 0xffffffffffffff32ca801983fffffffffffffffffff87fffffffffffffc3ffffffffffc00001c664d000334d500190ffc1b000000003ffcabfa0006606df9ff20dffcbfad6fedfffff807803833fffffffe3bff001fffc0ff0ffff0f87ff
  | 6, 3 => 0x3fffffffffffffffffffffbefffff8e66c8003fffffff98078001fe000ee0ffc00187fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeabe9747f03d7fd4fc3fff3dfa400daa94ff5df140fb7ff7e90036aa53fd77c503edffef7bfffffff7ffaaebf84d79fffffc955ae02bffffffea1bff401fea94ff5ffd40fb7ff4a38820780393154f01fde3af7bfffffff7ffaaebf84d79
  | 0, 1 => 0x95656fffffd282abafc015c0a22a45198035f8022084c49fffffc955ae02bffffffea1af7bfffffff7fffffffd6ffdfffffffffffffeabafe135e7ff401fea94ff5ffd40fb7ff5e39c22f8f3bb17cf31fdef8a22a45198035fc4320d6e4d
  | 0, 2 => 0x5e10022a853b917c501edef8e62ec799b23dfccb2ad6e6d6aba9347e03d7f54f83fff3ffffff75debb5ffffffffecfeabe940550202bd4fc3fea1baafa551dc0b5ff53f0ffecfbdefffffffdffffffff5bff578e708be3ceec5f3cc7f7be
  | 0, 3 => 0x398bb1e66c8f7e228aa131a7ff40124000800ffd40fb2867f9003eaa53fd77e503edffe5595bfffff4a0aaebf005707ebbd36fef3fff7cfb3ffffce62ec799b23df88a2a84c697ebbd36fef3fff7cfb3fffffaa401d0a80f55f5140fb7cf
  | 0, 4 => 0xffd007faa53fd7ff503edffe5595bfffff4a0fffff007f0c6744e19937080cd354a464bfffffffffffffaaebf84d7995656fffffd283ffffc01fc3ff401fea94ff5ffd40fb7fffffffc955ae02aabafe12003aafa5d1fc0f5ff53f0fffcf
  | 0, 5 => 0x5e3ffa2fdffbb97cffdffef800bfe0156b00a002bf04800ea90076aa53fd7d4503edffffffff2556b80afffffffa86ffd007faa53fd6ab002015e57858e8ab57ee65f1737bfbe0000036aa51fd400000015e4e62ec799b23dfccb2ad6e6d
  | 0, 6 => 0xeabe9747f03d7e80ac213524e62ec799b23dfccb2ad6e6dfffffebfdffbbbfffffffef8a22a45198035fc432084e49398bb1e66c8f7f32caa139a45505a2e03f0a00ac0f00030a1c63ebad5db9a830ce034e319d138664dc20775d57b396
  | 0, 7 => 0x154168b80fc2802b03c000c3aafa5d1fc0f5ff53f0fffcf156e90bd5502a82bac0120c3aafa5d1fc0f5ff53f0fffcf95656df77ec203ffffc01b82f7bfffffff7ffaaebf84d795e39c22f8f3bb17cf31fdefbfffff2556b80afffffffa86
  | 0, 8 => 0xfffe97fff53ffeabac2135e7ff40124000800ffd40fb2864210000000200154501eca1844048799b2080ccb2a00660398bb1e66c8f7e228aa131a68718f741c3113a0c3380841398bb1c6688d7f32cab5b93578e708be3ceec5f3cc7f7be
  | 0, 9 => 0x6aba9347e03d7f54f83fff3e87bff755eb11ba0ebf84841fffffc955ae02bffffffea1a5595bfffff4a0fffff007f05e39c22f8f3bb17cf31fdef800000daa947f5551407b7ffffffffd7fafd7eabafe13525aa6a400000b5f00000ff80f
  | 0, 10 => 0xfffffc955ae02bffffffea1bff401fea94ff5ffd40fb7ff5e39c22f8f3bb028a30114e0b32b65798d37fc6725d6e5dfe90076aa53fd7fc503edffd78c508be3cee45f3cc7b7be95656fffffd283ffffc01fc1aa6a400000b5f55140ffa8f
  | 0, 11 => 0x398a91e6640f7f32c835b9b7fffffffffffffffffffffffeabe9747f03d7fd4fc3fff3d0840000000800551407b286fffffdf77eef7ffffffffbbffaff5dbffcfffff3fcfffffeabe9747f03d7fd4fc3fff3ce691278cd93d5cc995d266d
  | 0, 12 => 0xfffffc955ae02bffffffea1bffffff5febf5fffffffffcfc2340601903001d4741ece185505af4aab7550ac0f00549ea9a9746e03d7fd4d83fff3ffffffffffffffffffffffff6a9a9146602d7f54d83ffb3e5595bfffff4a0aaebf7b576
  | 0, 13 => 0xeab88747a03d77d4f03fdf3d78e708be3ceec5f3cc7f7be398bb1e66c8f7f32cab5b9b4e62ec799b23dfccb2a84e69fff9c7ffaf3ff7fff33fdffce62ec799b23dfccb2ad6e6d5e38822f853bb17cf01fdefbffffff5febf5fffffffffcf
  | 0, 14 => 0x398bb1e66c8f7f32cab5b9b7aa6a5d1b80f5ff5360fffcf398001e2240f5732403499b400bfe0156b00a553ff7fa86eabe942d5522abd4fc3fead978e708be3cca85f3cc7f7b6fffffebfdffbbbfffffffef978e70014288085f3cc7f286
  | 0, 15 => 0x95656fffffd283ffffc01fc35dd5bae67fca07fddf7b3b60000036aa51fd554501edffe8700174080111a0c0080041ea916f42aafd57d453fedf3e5595bfffff4a0eefbf00770fffffebfdffbbaabafe134e0e22e4599b03dfcc328d6e6d
  | 1, 0 => 0x80240747f01003d4fc001f00f72fe7f9bf3ff8ae2f84c79c6744e19937080cd354a464b19d138664dc20334d57b196398bb1e66c8f7e228aa131a460260098302cc4c3085662c398bb28cc990ab32cab5ac51786608ba34eec5f3487f7be
  | 1, 1 => 0xfffffffffffffeabafe135e7ff401fea94ff5ffd40fb7ff0000036aa51fd400000015e4d28d48be3c5b35f3cc80fb15e39c22f8f32a17cf31fdedbaafa5d1fc0f5ff53f0fffcf398a91e6640f7e22882131a7ff401fea94ff5ffd40fb7ff
  | 1, 2 => 0x288a9146600d7f10c835b934e62ec799b23df99a6aadceb3cabd36fef1fff7cfb35bff7aafa551dc0b5ff53f0ffecffebfd76fff3ffea8af2135e7fffa5fffd4fffffff0fffff0000000000000154501eca1978c508be3cee45f3cc7b7be
  | 1, 3 => 0x7f9003eaa53fd77e503edffd786608ba34eec5f3487f7be6a9a9346e03d7f54d83fff3cf72fe7f9bf3ff8ae2f84c79b48755687f06cea80f2021c4e62ec719a235f88a2a84c4980240747f01003d4fc001f025595b2556b355fffff00289
  | 1, 4 => 0xbdeffdd77acd7ffffff5bb35786208ba14eec5f3407f7be95656ebfdfd282abafc014c000bfe0156b00a002bf04800eabe9547702d7fd4fc3ffb3d2840080a00e44551407b78e398bb1e66c8f7f32cab5b9b40000000000000551407b286
  | 1, 5 => 0x154168b80fc2817f53decadbff401fea94ff5ffd40fb7ff5e39c22f8f3bb028a30114e000bfedbfff7ff002bf04d794b78aa9780f93157f0dfde39aa6a400000b5f11040ff88f1c29c22f8f1bb17cf3159ef3ee401f8a90fd5fd940fb7ef
  | 1, 6 => 0x5e39c1452a24657cf31fcb1e5595bfffff4a0fffff007f0a1c63dd070c44fd75cfeeb1e613630d8712cc6c7195662cd7756eb99ff280ef37ca46cbff401fea94ff5aac00805795e39c22f8f3bb17cf31fdef9feefcfbfbefffdfbeefffff
  | 1, 7 => 0xfffffebfdffbbaabafe134e0e62a4799903dfccb20d6e6d4a38822f853bb154f01fdefa87a71754a8119a0e8c84041fffffffffffffffffffffffe5595baff7f4a0fffff007b0fffffc955ae02bffffffea1854858fbfbe4a0dfbee007f0
  | 1, 8 => 0x2ffb6fffdffc00afc135e6552a5fea944aaffd4004ff0388a9166640f7f30c835b9b4e62ec799b23dfccb2ad6e6dfffffc955ae02aabafe1200055bfe2f57f0aa0aebf04830388b91666c0f7e208a2131a7aafa5d1fc0f5fa02b084d49
  | 1, 9 => 0x5e10022a853b917c501edef94c448799b2880ccb2a29662fffffffffffffeabafe135e7aafa5d1fc0f5ff53f0fffcf002ff8055ac02954ffdfea1baa6a5d1b80f5ff5360fffcf398bb1e66c8f7f32cab5b9b6f7bff2556b00afffffd6a84
  | 1, 10 => 0x288a9146600d7f54d83ffb3e55bfffffff4aafffff04ff0002568055ac00000afc000025595bfffff4a0fffff297f2fffffffffffffffffffffffffffffffffffffffffffffff7bbbb3e7ecbf7f76fabfffbdfe6ecfbbb6fffdfb6afffff
  | 1, 11 => 0x6a9a9000002d7c00002120257de7aafe3feec5ffcf7f7be5e39c22f8f3bb17cf31fdefbfffffffffffffffffffffff5e11022e8d3b917cd21edef8e62ec719a235fccb2ad6e4d5e39c22f8f3bb17cf31fdefa01bff0556b00a206bf04800
  | 1, 12 => 0x1421422f8f12817cf3001ec178e608be34eec5f3c87f7befffffffffffffeabafe135e65595bfffff4a0fffff7b7f6ffda97fee53fffffd83ffffe8718f741c3113a0c33808413dcbb1fe6d8fff3bcab5b9f4f72fe7f9bf3ffcef2fd6e7d
  | 1, 13 => 0x5e39c22f8f3bb17cf31fdef9fe6ec799b2bdfdfb6affeef398bb1e66c8f7f32cab5b9b68718f741c3002a0c3380840eabe9747f03d7fd4fc3fff3fffffffffffffffffff84ff9398bb1ee6d8fff32cab5b9f77dd5bfffffee4fffff7b7fe
  | 1, 14 => 0xbdeffdf77ecf7ffffff5bbb45505a2e03f0a05fd4f7b2b6fffffffffffffffffffffffffffffffffffffffffffffff5e11422a8f3b917c531edefb19d0186644c20334d0291926a9a900000293800003fe03b09503040418002041129002
  | 1, 15 => 0x218231c060844e0208a02104e62ec799b23dfddb6affeef95656fffffd283ffffdedfd978400daa94ff55f1407b7ff154000b80502802b000000c28718f741c3113a0c3380841ffffffffffffffffffffffffff45bfeabfff5ffd4ffb7ff
  | 2, 0 => 0x95656fffffd283ffffdedfdb08d0180640c002009000100eabfff47fafd7fd4ffffff3c00ba40154000a002b004800bdefffffffdffffffff5bff400000000000004410052204febfd76fff3ffffcff3ffffee73ef7d9f33dfecf3bd6e6d
  | 2, 1 => 0x954007faa51283ff50001fc1aa6a451980b5fc4320ffe4fffd007faa53fd7ff503edffd78c008be14ee45f3c07b7befffffffffffffffffffffffffafa5dbfd4fffff3f0fffffea900400002003d4503eca185505a2e03f0a00ac0f00030
  | 2, 2 => 0x5f79eabf8ffbb17ff3dfdef8500500a03c0a00a00c00030fffffffffff2abffffffffda5595b2556b000fffff00280154168b80fc2802b03c000c3aafa5d1fc0f5ff53f0fffcffe90076aa53fd7fc503edfffffd5bfffffff5ffffffb7ff
  | 2, 3 => 0xffd007faa53fd7ff503edffffffff2556b80afffffffa86df7deffffffbb3ffffdfdff978ff48bf7ceee5f3fc7ffbe95656fffffd283ffffc01fc3aad01d1fc0f55f53f0fb7cf002ff8055ac02800afc12003fffffffffffffaaebf84d79
  | 2, 4 => 0x398bb1e66c8f7e228aa131a4e62ec799b23dfddb6affeef3dcbf9fe6fcfff3bcbf5b9f400000daa947f500000005795e10022a853b917c501edefaf7bff7ddfb3dfaaebf84c693dabf3efef9fff7efbb5bff460000088102c44c1005262c
  | 2, 5 => 0x398bb08448802b32cab5a813aafa5d1fc0f5ff53f0fffcf0000000000000154501eca18e62ec799b23dfddb6affeef044048180340800901400043ffffffffffffffffffffffffffffffffffffffffffffffd784008aa14ee40a00000538
  | 2, 6 => 0xa1c63dd070c44e830ce02107eefedf9ff2fdffdbfafffefeabe9747f03d7fd4fc3fff3fffffffffffcaafffffffff6156568b91fc2802b27c000c319d138664dc2022495001100000036aa51fd400000015e5aa6a400000b5f00000ff80f
  | 2, 7 => 0x288a9146600d7f54d83ffb3faafa5d1fc0f5ff53f0fffcf80440c10104000810440000319d1384649c00334d5291825e39c22f8f3bb17cf31fdefbfe401faa94ff5ff940fb7fffff56fffffffd7fffffedffca22a45198035fc4320d6e4d
  | 2, 8 => 0x95456cb81fc280ab07c000c0002ec0112200a0022a04800c2340601903000c4340a460978e708be3ceec5f3cc7f7be00000000000000000000000178e708be3ceec5f3cc7f7bea1c63dd070c44e830ce02107ff6edffbb6ffffff6afffff
  | 2, 9 => 0xc6744e19937080cd354a464908400000008000000029002ebfebfd7f0fd7fd7fcffff3e82185501c0113a003080841eabe9747f03d7fd4fc3fff3ef7bfffffff7ffeefbfd6f7d5e39c22f8f3bb17cf31fdefbaafa5d1fc0f5ff53f0fffcf
  | 2, 10 => 0xffd007faa53fd7ff503edffef7bfffffff7ffeefbfd6f7dfeb9c76faf3ff7fcf33fdffd78c508be3cee45f3cc7b7be95656fffffd283ffffd49fd1084000000080000000290027fb9c3efaf3ff77ef33fdfff19d138664dc20334d529192
  | 2, 11 => 0x5e38822f853bb17cf01fdef978e708be3ceec5f3cc7f7befffffc955ae02bffffffea1bfffff2556b80afffffffa86fffffdf77eef7ffffffffbbc00bfe0156b00a002bf0480028aa9347e01d7f54f835bf340500a2400300000c0300000
  | 2, 12 => 0x36aa5128000000015c000bfe0156b00a002bf048005e39c22f8f3bb17cf31fdef8e62ec799b23dfccb2ad6e6d7fbbf3efefbffe2aaba135e7abfa7d5fc1f5ff57f1fffcf95656fffffd282abafc015c28718f741c3113a0c3380841
  | 2, 13 => 0x44100a420bfffffffffffffaaebf84d795e39c22f8f3bb17cf31fdefbffe71ffebcffdaae8c845796aba9147602d7f54f83ffb3faafa5d1fc0c0af53f0fffc6fbbfb48558a02bf6febfea1a5595bfffff7f5fffff007f9
  | 2, 14 => 0xfffffffffff2aaabafe135c082084000001130000080801ffd16ffaafffd7ff53fedffffffff2556b80afffffffa86398bb1e66c8f7f76dabffbbfffe71ffebcffdfffccff7ff5e3ffa2fdffbb97cffdffef978e708be3ceec5f3cc7f7be
  | 2, 15 => 0xffd007faa53fd7ff503edffd78e708be3ceec5f3cc7f7befffe97fff53ffffffc3ffffd78e708be3ceec5f3cc7f7be288a9166640f7f10c835b9b68718f741c3113f5d73fbac75e39c22f8f3bb17cf31fdefbff401fea94ff5ffd40fb7ff
  | 3, 0 => 0x6a9a9000002d7c000035a034f72fe7f9bf3ffcef2fd6e7d5e3ffa2fdffbb97cffdffef8e62ec799b23dfccb2ad6e6d5e1000000020017c501eca1a8710b741c3111a0c3380041002fd0055a002800af012000e62ec799b23dfddb6affeef
  | 3, 1 => 0x25595baff7f4a0fffff007b0000000000000015450148a13fffa5fffd4fffffff0fffffffd63ffaf5ffdfff5cfefffce62ec799b23dfddb6ad6eedffffffffffffffbbeff5bdf5784008aa14ee45f1407b7be
  | 3, 2 => 0x95656fffffd283ffffdedfdbffffff5febf5fffffffffcffffffffffffffeabafe135e7fffffffffffffaaebf84d7995656fffffd283ffffdedfd9786608ba34eec5f3487f7bea1c63dd070cd5e830ce02127ff401fea94ff5ffd40fb7ff
  | 3, 3 => 0x3dcbf9f66ecf7f3bcbf5b9b75dd5bae67fca02ac9f00130eaba9747e03d7fd4f83fff3ed79dffffff5b3fffff80ff181442dd070c002830cc00103fffff2556b80afffffffa86fe90076aa53fd7fc503edffffffffffffffffffffffffff
  | 3, 4 => 0x5e10022a853b917c501edefaf7bfffffff7fffffff84ff9ffd40ffab57fd7ff547edffc550482e0360a00ac0a00030eabe9747f03d7fd4fc3fff3d78e708be3ceec5f3cc7f7befbbfb7e7fcbf7ea2aea135a719d138664dc20334d529192
  | 3, 5 => 0xeabe9747f03d7fd4fc3fff3ffffffffffffffffffffffffffdbb7feedbfffffdabffffd784008aa14ca05f1407b7b6ffd63ffaf5ffdfff5cfefffd78e708be3ceec5f3cc7f7beffd007faa53fd7bb40349df578e708be3ceec5f3cc7f7be
  | 3, 6 => 0x2ff8055ac02800afc12001aa6a400000b5f00000ff80f398bb1e66c8f7f32cabff9bd78ef48be3ceee5f3cc7ffbe000000000000000000000003ffd5bfffffff5ffffffb7ff398bb1e66c8f7e228aa131a578c508be3cca05f3cc7b7b6
  | 3, 7 => 0x95656fffffd283ffffc01fc3aa401d0a80f55a000080549fffffffffffffffffffffffc00000000000000000000000bdeffdf77ecf7fffffe13ba7ffffff5febf5fffffffffcf154168b80fc2802b03c000c37df7bfffffeecaaebf04578
  | 3, 8 => 0xa1c63dd070c44e830ce02107ff401fea94ff5ffd40fb7ffeabe9747f03d7fd4fc3fff3fff401fea94ff5ffd40fb7ffb5c77df87fc6ceab0fe021c7fffffffffffffaaebf84d79fffffdf77eef7ffffffffbbfaa6a551980b5ff5360ffecf
  | 3, 9 => 0x3dcbf9fe6fcfff7fdbfffbfffffffffffffffaaebf84d7995656fffffd6c7ffffc01fc7faff5dbffcfffff3fcfffffffd007faa53fd7ff503edfffffe21ffe94ffdfffc0ff7fffffffdd57ae46fffffffeb1e8718f24143002a0c3380800
  | 3, 10 => 0x15450000a025595bfffff4a0eefbf007705e38822f853bb17cf01fdef978e708be3ceec5f3cc7f7beeabe9747f03d7fd4fc3fff3fff401fea94ff5ffd40fb7ffeabe976ff53fffd4fc3ffffffffffffffffffffffffffff
  | 3, 11 => 0xfffffffffffffeabafe135e68708d74182113a0c22808413dabf3efef9ffe2aaba135e444048280320800880a0002095656fffffd282abafc015c178e708be3ceec5f3cc7f7be0029c0050a002000a301000178c508be3cee45f3cc7b7be
  | 3, 12 => 0x95656fffffd283ffffc01fc3aafa5d1fc0f5ff53f0fffcf95656fffffd283ffffc01fc3ff401fea94ff5ffd40fb7ff398bf9e66ecf7f32cbf5b9b7aafa5d1fc0f5ff53f0fffcf39aff9e77ecf7f32eff5b9b400000daa947f50000000579
  | 3, 13 => 0x95656fffffd283ffffc01fc0a22a45198035fc4320d6e4dfffffebfdff2abfffffffed85505afeabf7f50ac0f00579ffd007faa53fd7ff503edfffaafa5d1fc0f5ff53f0fffcffbbfb7e7fcbf7ff6febfffbc5505a2e03f0a00ac0f00030
  | 3, 14 => 0xfffffffffffffeabafe135e528e2001400808553c07f286154168b80fc2802b03c000c3ff661ffab4ffdfff48ff7ff1400022a8512817c50001ec05505a2e03f0a00ac0f0003095656fffffd283ffffc01fc0000000a0140a00000000030
  | 3, 15 => 0x6380050c008000cc02003ff401fea94ff5ffd40fb7ff288bb146688d7f10cab5b937fffff2556b80afffffffa860000036aa51fd400000015e4e62ecfbbb67ffccb2ad6f7d00000162240f5400000011a68718f741c3113a0c3380841
  | 4, 0 => 0x154168b80fc2802b03c000c3fffff2556b80afffffffa863d8bf1ee6f8fff3acbb5b9f578e708be3ceec5f3cc7f7bea1e67dd172c44e832de02105784008aa14ee45f1407b7be0000036aa51fd400000015e4e62ec799b23dfccb2ad6e6d
  | 4, 1 => 0x6a9a9000002d7c00003fe03fffd5bfffffff5aaebf805795e39c22f8f3bb17cf31fdef978e708be3ceec5f3cc7f7beffd005f2242f57ff503edbbc5505a2c03b0800ac0f0002095656fffffd283ffffc01fc05505a2e03f0a00ac0f00030
  | 4, 2 => 0xbdc007faa51fd7ff50349ff7fffff2556b80afffffffa865e38822f853bb17cf01fdefb19d138664dc20334d5291925e39c22f8f32a17cf31fded8002a40000000a0000004800fffffffffffffeabafe135e400000daa947f50000000579
  | 4, 3 => 0x5e39c22f8f3bb17cf31fdefaa2ba551dc035ff53f0d6ecd5e39c22f8f32a17cf31fded978e708be3ceec5f3cc7f7befff9c7ffaf3ff7fff33fdffffffffffffffffaaebf84d79398981e62c0f7732c23599b400000822044200000000110
  | 4, 4 => 0x36aa51fd400000015e7fffff2556b80afffffffa86288a9146600d7f10c835b9340000000000000551407b286fe90076aa53fd7fc503edffffffff2556b80afffffffa86ffd007faa53fd7ff503edffffffffffffffffaaebf84d79
  | 4, 5 => 0xeabe9747f03d7fd4fc3fff3c00000000000000000000000ffffffd7fafd7fffffffff3d78e708be3ceec5f3cc7f7beffd007faa53fd7ff503edffffffff2556b80afffffffa86fffffc955ae02bffffffea19feefcfbfbefffdfbeefffff
  | 4, 6 => 0xfff9c7ffaf3ff7fff33fdffd0840082204c200000029112288a9146600d7f10c835b934e62ec799b23dfccb2ad6e6d0000036aa51fd400000015e4540582a03e0a00a80e00030fffffc955ae02bffffffea180005a0002b0000000f00000
  | 4, 7 => 0x3d8bb3eeed9fff7edab5bff7fffff2556b80afffffffa865e3bf22fcfbbb97cfb9ffef978e70dbebcffd5f3cc7f7ff0000022a851b9000000014e0e62ec799b23dfccb2ad6e6dfffffc955ae02bffffffea1bfffff2556b80afffffffa86
  | 4, 8 => 0xfffffc955ae02bffffffea1bff401fea94ff5ffd40fb7ffc6744e19937080cd354a464bfffffffffffffaaebf84d790000000000000154501eca1b7df7b2556b808fffff7f286fffffcbd5fe2abffffffead85505a2402b0000ac0f00000
  | 4, 9 => 0xffffffffffffffffffe13fe7fffff2556b80afffffffa86eabe9747f03d7fd4fc3fff3ea2ba5d1fc075ff53f0d6fcdfffffffffffffeabafeb75efff401fea94ff5ffd40fb7fffffffc955ae02bffffffea1baafa5d1fc0f5ff53f0fffcf
  | 4, 10 => 0xfffffebfdffbbbfffffffefa8718f741c3113a0c33808415e3dca2f9f7bb17cf75fdefbfffffffffffffaaebf84d795e39c22f8f3ff57cf31fdeffffc51ffebcff5fffccfb7ff5a3982278c3b3174f21fdebbfffffffffffffaaebf84d79
  | 4, 11 => 0xeabe9747f03d7fd4fc213f2400000000000000000000000ffd007faa53fd7ff503edffffffff7ddfbbdfaaebf84c69a1c63dd070c44e830ce02107eefed79df2bdffdbfaffeefeabfff47fafd7fd4ffffff3c00bfe0156b00a002bf04800
  | 4, 12 => 0xfffffffffffffeabafe135e7ff401f4a80f55ffd40fb7cfdf7deffffffbb3ffffdfdffb18d118264cc20330d4291925e39c22f8f3bb17cf31fdefa8718f741c3113a0c3380841ffd007faa53fd7ff503edfffff401fea94ff5ffd40fb7ff
  | 4, 13 => 0x298ab1c6608d7f12c8b5b934000005008011100000000415e39c22f8f3bb17cf31fdef80000000000000551407b28600000342a01d54000000152578f7a8bf7feec5f3ff7f7be398bb1e66c8f7f32cab5b9b719d138664dc20334d529192
  | 4, 14 => 0x398bb1e66c8f7f32cab5b9b7ff401fea94ff5ffd40fb7ffffd007faa53fd7ff50201fe7ffd5bfffffff5ffffffb7fffffe97fff53ffffffc3ffffce72ee7d9b33dfccf2bd6e6dffdbb7feedbfffffdabffffc00afc0152a00a002ae04800
  | 4, 15 => 0x2ff8055ac02800afc1200178e708be3ceec5f3cc7f7be15416ab88fd2802b03c004c2873af741c311ba0c338484195656fffffd282abafc015c3fffffaff7feeeffffffffbe0000000000000000001ec01baafa5d1fc0f5ff53f0fffcf
  | 5, 0 => 0x2ff8055ac02800afc12002871df741eb113a0c3f808416a9a9000002d7c00003fe03e87185741c0113a0c3080841fffffc955ae02bffffffea180000000000000551407b2866a9a9000002d7c00003fe03ffffa5fffd4fffffff0fffff
  | 5, 1 => 0x244801124000002540000005bfe2556b00a00ebf0480095656fffffd282abafc015c3faff5dbffcfffff3fcfffffffdbb7feedbffeab8aa135e7aafa5d1fc0f5ff53f0fffcfffd007faa53fd7ff503edffce62ec799b23df88a2a84c69
  | 5, 2 => 0x3dabf3efef9fff7efba13fe4e6bfe79dfb3dfccbbfd6e6ddf7deffffff2a3ffffdfdfdbff40bfea97ff5ffd43fb7fffb9bb7e6ecbf7ff6dabfffbfaafa5d3fc4f7ff53f0fffdfeabe9607d0393bd4fc3ffe3978e7a8be3feec5f3cf7f7be
  | 5, 3 => 0xffd007faa53fd7ff503edffc0000000000000551407b286fffffffffff2abffffffffdbfffffffffffffaaebf84d79a1c63dd070c44e830ce02107aafa5d1fc0f5ff53f0fffcfdf7deffffffbb3ffffdfdffa8718ffebd77f7a0c3380d79
  | 5, 4 => 0xc6744e19937080cd35400643aafa5d1fc0f5ff53f0fffcfeabedf47f27d7fd4fd7fff3c00000daa947f50000000579eabe9747f03d7fd4fc3fff3ce62ec799b23dfccb2ad6e6dca3c8747f03933d4fc1fdf385505a2e03f0a00ac0f00030
  | 5, 5 => 0x2ff8055ac02800afc1200000bfe0156b00a002bf04800fffffffffffffeabafe135e578e208be14eec5f3c07f7befffffc955ae02bffffffea180000000000000551407b28600000000000d540000000027aafa5d1fc0f5ff53f0fffcf
  | 5, 6 => 0x288a9000000d7c000035a0357ce78fbfbeeecdfbee7f7feffffd7ffff3fffffff3ffffdaa6a40000080a00000ff8067fbbf1e76eaf7f7efbbffbbdfeefc2152a80adfbeeffa86bdcbb7feed9fffffdab5bff6f795bfffff7f5fffffd27fd
  | 5, 7 => 0xffffffffffffffffffffffff7df7baff7feecfffff7f7befffffffffff2abffffffffdbeafe5d9ff0fdffd3f8fffef5e39c2078a39317cf31fde3beefedf1fe2f5ffdbfafffcffffdeffffffff7ffffffdffffffffffffffffffffffffff
  | 5, 8 => 0x5e39c22f8f3bb17cf3011ee3ffd5bfffffca0ffffffb7f6fffbf7ffefbffffffbbffffffffa5f5fc0f5fffff0fffcf463042098330804c310a464b7de71ffebceecfffcc7f7feffffffffffffffffffffffffffffffffffffffffffd6ffd
  | 5, 9 => 0x6a9a9000002d7c00003fe03ffeffdfbffefffffbfefffffdf7deffffffbb3ffffc11fe1feefcfbfbefffcebaed6f7dffffffffffffffffffffffffaafa5d1fc0f5fe43b0d6f4dffffffffffffffffffe13fe7fffffffffffffffffffffff
  | 5, 10 => 0x6a900000002d5400003ec03fffffffffffeeefffffffffefebfd62fdf3bbbfcff3ffefbfffffffffffffffffffffffffffffffffffffbbeff5bdf7ffffffffffffffffff84ff9fffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 11 => 0xffffffffffffffffffffffffffffffdffbfdfffffffffefffffffffffffffffffffffffffffffffffffffffff84ff9fffe949550202bfffc3fea1b78f71dbffceecff3fc7f7feffdbb5f66caf7fffdabffbbffffffffffffffffffffffff
  | 5, 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffbbfb7e7fcbf7ff6febfffbd2862000000a4c000007f00efffffcb75eeb3bfffffffabbfffffffffffffffffffffffffffffffffffffffffe13fe7ffe7125428808fffccff286
  | 5, 13 => 0xffd006ba853b93ff503edefbfffffffffffffffffffffffffffffffffffffffffffffff1940186204c203344029192fff56fffffffd7ffffe01fe6f7bfffffff4aafffffd6ff4febfd4055a202bfcff3fea1bfffffffffffffffffffffff
  | 5, 14 => 0x7fbbf2afcfbbbb7efbbffefbfffffffffffffeefbfd6f7d9d6defffffdbb3ffffd59ff3fffffffffffffeefbfd6f7dfbbfb7e7fcbf7fb2eeb5bdb7fffffffffffffeefbfd6f7dffffffffffffffffffffffffffffff5febc0affffffffc6
  | 5, 15 => 0xffffffffffffffffffffffffffd5b2556b800ffffffb286fffffffffffffffffffffffffffffffffffffffffffffffeabe940550202a80ac212003fffffffffffffffffffffffc6744c11126000cd354a420bfffff2556b80afffff84a80
  | 6, 0 => 0x4a38820780393000a0011423ffffffffffffffffffffffffebfd747fa3d7ffcff3fff3fff6edffbb6fffeef2ad6f7dfffffffffff2abffffe13fc3eefa5f9fd0fdffdbf0fffef5e39c22f8f3bb138e3159cf3fffff7ddfbbdfeefbfd6e6d
  | 6, 1 => 0xffffb7fffdbffffffebffffd78e7009c38acc5f3cc7f6aeffd007faa53283ff503edfdbff40124000800aac0080000fff9c6bf8f3bb3fff33fdefbfffff2556b80aeefbfd6a045e39c0050a202028a3010003ff449ffbb6ff5fff6afb7ff
  | 6, 2 => 0xffffffffffffffbbefe13de7ffffffffffffffffffffffffffffffffffffffffffffffe119138664d420334d500190ffdbb49448a02bffdabfea1ae6bedf9ff27dffdbfad6fedfffffe97daf93bfffffffe3bffd01fffd4ff5ffff0fb7ff
  | 6, 3 => 0x3ffffffffffffffffffffffffffffdf77ee22bfffffffb9b7d401fea94ee4ffd407b7fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 94 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 94 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 795 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 795 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 795 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 795 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 40
  | 7 => 313
  | 8 => 177
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3c9df10827aceed9
  | 6, 0 => 0xfd262a8ffbfeb414f98593e4f7d0388df68aaa14f2f0831ef12ef95cde998c3cdc3df72dd932fda8cb02d202caa0a1b8b450b50f9d8dc7e598c0d36287c9009273e32b326ad7cd486266114961af1aad5d1250c05aa4260f591f97da56841912541dc1404e12f57f47bef45346f2989c384368dd2c1aa99526a3039d265ef0f41c84e68a14356bdd10c158f0105960d60c0c50dd0b7bac43091b56ef07a3a9d6
  | 7, 0 => 0x30f8a7682e51cea52dc2b55f2db8c1c32bb7946e2ae907422a5c92ff2879f2b527b71d74279ef905278a8ea827658a0527531fb926cf67d326668a4325aa7054249f76b323981680231f235d231151c2228d49a2224d927b21811b9d20e552501ec9a6f71dd37b561c70dd7c19f69888195cd32618780cfb1815c0da1677a176165ad6cc15cc623d14cb53df13fb9da3130cb9c812595b2412344f22120d0f3e1137c776101631ce101383e80f3ad1d20f352e630ce706bd0b790ba90b20270b0b106e100a3b047309e69495097dd11a093c1ffd091783d60819a56c07c4f17b074f5184060a6a3f04bc78390469870f03b2246a02df34f902a3fdd3016e3773
  | 7, 1 => 0x64b2fce363e0daa362ccf2c460fd27c85fc444005f607b675f0aed525ee1b02f5e7a70745e542e935d2738d75c5f392f5c19f3645b2b97465a9e3d9259b50b9859a76ea15973576b592b844c56b5173b536a91e2532dee8452fd198e529265b74e4f973e4e04f6154ddd2f934d51dbb64ce3b64c4bd606374a1cc89e49dd75b749632c6448d2a5ec485aadf0483e998a47f4ffc146f7d7e64654d3a64543405242c0e66d42281bed421dfd1941c9edef406ff8b63f30f0a73e2400eb3d49fa513c7aba583c5a87423c5a08e63b7ba0d23b54e5a03a13611739b588833976f41c3757743e36fff84636e9b4de35b978e2330fd5ca32f7a6263206d5b731e42914
  | 7, 2 => 0x9e2165459d693aad97acbdb197033c9d948a1205937bc7e49334d6a19172b724913362cd9114064c9035c38c9021a2cd8eac1c1c8e51afca8e2cdb3d8d6196138d44168d8c5bedf68c53eb798b4205528a6c67b389a815928955c375890870db88bb8eed85345395846045eb84288f378422344c825fce0d8146080f8114bdd581123de18030abf1800163fe7f19460a7ddf8e827d6d98b07b2df68d7a4dbe1a787d4dbb77fcaf7477ccf2b177552b70758fe13d73ed845973b93c3b72bce2ca72ba791d72562a0c722f1a6070ff8aad70c409cc709007b370584e377050e3036da735336cf379ee6cd6c8606b7f01cc6a5d6d8d68e1bd636889e0736810395f
  | 7, 3 => 0xd63069a2d4f9c91cd4d75b0cd39c51fed271b2e9d1d9204fceb9b6ddce860bb7cd8b460cccf611f9cc8c7c48c8894cafc7f433a2c6ccbd27c62dc337c5734682c412c2bac3487105c227d23ec09d5931c03691f8c00cb497bfb78c9abf9f569dbf6f9b69bf602095befef43fbe31eb63be08d541bdde9a4abdbe8c31bdac5f43bd0f724aba28122bb7a8b42ab76678ceb7599c14b73af671b678c9cab3a760c3b1bad7c1af18598aac61c013ab1bb268a8ed981ba890d603a7776998a7732e94a750c4cfa70bae03a6a5973ba53e5d47a4d55030a4b7ded9a30438a1a20951b7a1a99967a11d15f3a11191f4a0b572eaa04b1ff3a02542769ee8402f9edeaffc
  | 7, 4 => 0xffa51c9efd9c6aa0fcef2995fcd4e632fc7bcbd9fbec77adfb762a92fb48ea22f926833ff8ac6ee8f5fe56ccf494334ef477ebd1f2eaf353f1710cb0f0efa983f00a7f76efb6ebeeecad6d1cec3446d8ec1540f5ebcdba36ebc13645eb5b6847ea43a18aea27aeb4e879b903e804970ae668c321e619fd63e3d1af63e3132718e2a5312be2989782e270f368e0abb1e9e0943642dfc332e7df9f142bdf7e4a35df752a01df358e02debad3e1de4dcd44ddba3b5ddc3ecb7bdc1e7956db89aee9db640746db5565aedb12c36ddb126aabdaeafa2fdac79d07d9b7986dd7c9d0fdd70629eb
  | 8, 0 => 0x55eec6f453af9a6d53a138d5536d36bc53064a7251e8ca485146eedb50a5f51e4d654bd94999d4f84518904744bce07c429afbc4426ce2424223348341bedf3841579f7d41063c8740c7e7073f3c68383ef803273b7a38d33b26574a378e462f375cae673674907335758c3a353ad8eb31e4c1ee31cd2cc22eada9342dbc729b2b6edaf129d9da5e299e18fb298a64c928c93b4a281f54352651bd6224ebbc02227957f71aea0a4d1a017ca419cec221191da051166637bb165c071915d5932113d5d67113753dcd12859ef00ebc67fb0e0eabe20dd52f760a944c7d0a7c280e09cffd82060e4837053879fc0455b23902364b0c01dbcf0800e490f200e34df1
  | 8, 1 => 0xb1c03c6daec60e88ad5b52d7ad2b887fab2c30bbaa913bfaaa8f5ebaaa179779a9167427a3bc95ada31aba409b53d301975a855b96d0746a95cf9faa92e93b1e9222e7708ebfc4d98e6174548d4cfa1f8cf5db518cbc55858c564a1f8bfe1f158a80765f8a5c003188d6de5486ca8c498552cf17847d64f584515c627df89e587ba151157b9511f57b71e4607a73dcc578684b4e77cb5356762e800a75835276748f851c73ce2ab671d9b716712eded3712464306ffad12e6fdeeb236dbc6b376c7230226be59fe46ba28d866af34b8968cac957687be4eb6673a3f364fe0ced62c0d36d60e2837260b4fdac5d9313835b03cc9f586cdc5d5843cc1456cab362
  | 8, 2 => 0xff4ee851faea3f8cf4ea3e47f4d53b27f4062968f3b5d1abf3b5534ff27bd459f110d2ecf0cb414af09436cef08bbb4af023cf4bea6b2033ea52f08fe9b0e5b2e6c5ad87e2a438f4e04b7191def13f23dec9a6b6dbe4cf51d9ce1a0cd8a178c2d2e7ae7fd20732cdd170931fd12c9509d0a58c92cf539ec1cb56f0a8cad798a1ca247a61c749d4ecc6961c3bc37a77fbc2f82f95c2838668c25b793ec0b1d38bc0847af0bf203be4beaa9bedbbec2fc5ba84f501b8c5c946b54ee1f2b5416367b2f317fa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8035080200d4200
  | 6, 0 => 0x20040000d41000035040000141010035040000d41000035040000d41008035080000801000035040000d41000035040000d41000005040401401010035040000d41000035040000141010035040000d41000005040400d41000035040350802000020040000d41000035040000d41000035040000d4100
  | 6, 1 => 0x5040400141010035040000141010035040000141010020040000d4100
  | 7, 0 => 0x400d4100000000000014101000000000000001000000000000001002004000000001002004000000000000000000000001003504000000000000000040000001000000040000001000504040000000000504040000000000000000000000000000000000000003504000000000000000000000001
  | 7, 1 => 0x400000000000000000000000000000000000010000000400000010000000400000010000000000000000000000000000000000000400d4100000000000000000000000040000001000000000000000000000000000000000000040000000000000000000001000000040000000000000040000000
  | 7, 2 => 0xd41000000000400000010000000400801000000000401401010035040000000000000000000000000000000400801000000000400000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4100000000000000000002004000000000
  | 7, 3 => 0xd4100000000000000001000000040000000000000000000001000000000000000000000040000000000000040000001002004000000001000000040000001003504000000001000504040000001000000000000000000000040000001000000000000001
  | 7, 4 => 0x400d4100000000000000000000000000000000000000000000001000000000000001000504040014101000000000000001000000040000001000000000000001000000000000001000000000000001003504000000000000000000000001000000000000001000000040000000000000000000001
  | 7, 5 => 0x10000000400000010000000400000000005040400000010000000000000010000000000000000000000400000010000000000000000000000000000000000000000000010000000400000000000000000801000000000000d4100000000000000000
  | 7, 6 => 0x35040000000010000000000000000000000400000000000000000000000000000000000000020040000000000000000000000000020040000d4100002004000000001000000040000001000000040000001000000040080100000000000000000000000040014101000000000080100
  | 7, 7 => 0x40000000000000000000001000000040000001000000000000001000000040000000000504040000000000000040000001000000000000000000000000000001000504040000000000000000000000000000040000000003504000000001003504000000000000504040080100000000040000000
  | 7, 8 => 0xd41000000000000000010000000400000000035040000000010000000000000000000000000000000005040400000000000000400000000000000400000000020040000d41000000000000000000000000000000000000000400d4100000000000000000000000000000001000000000000000
  | 7, 9 => 0x40000000000000000014101000000040000000000000000000001000504040000000000000000000000000000000000001000000000000001000504040000001000000000000000000000040000000000000000000000
  | 8, 0 => 0x40000000000000040000000000000040000000000000040000000000000040000000000000000000001000000040000000000000040000000000000040000000000000040000001000000000000000000000040000001000000000000000000000000000001000000040000001000000000000000
  | 8, 1 => 0x1000000040000001000000000000001000000040000000000000040000000000000000000000000000040000001000000040000001000000040000000000000000000001000000000000001000000040000001000000000000000000000000000000000000040000000000000000000000
  | 8, 2 => 0x40000000000000040000001000000040000000000000000000000000000000000000000000040000001000000040000000000000000000000000000040000001000000040000001000000040000000000000000000000000000000000000000000000000000000000040000000000000040000001
  | 8, 3 => 0x1000000040000001000000040000001000000000000000000000040000000000000000000000000000000000001000000000000000000000040000000000000000000001000000040000000000000040000000000000000000000000000000000000
  | 8, 4 => 0x1000000000000000000000000000001000000000000001000000040000001000000000000001000000000000001000000040000000000000040000001000000000000001000000040000001000000000000000000000040000001000000000000001000000040000000
  | 8, 5 => 0x1000000040000001000000000000000000000000000000000000000000000000000040000001000000000000000000000000000000000000040000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_368 : ∀ i, 368 ≤ i → i < 382 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 368 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 382 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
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
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1947 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1936 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1947 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))) (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)))))) (range_split (range_split (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072))) (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136)) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)))) (range_split (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 z7_1312))) (range_split (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440))))) (range_split (range_split (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552))) (range_split (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 z7_1616)) (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 z7_1680)))) (range_split (range_split (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)) (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 z7_1808))) (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872)) (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 z7_1936)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1218 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 1216 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1218 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592)))))) (range_split (range_split (range_split (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 (range_split z8_720 z8_736)))) (range_split (range_split (range_split z8_752 z8_768) (range_split z8_784 (range_split z8_800 z8_816))) (range_split (range_split z8_832 z8_848) (range_split z8_864 (range_split z8_880 z8_896))))) (range_split (range_split (range_split (range_split z8_912 z8_928) (range_split z8_944 (range_split z8_960 z8_976))) (range_split (range_split z8_992 z8_1008) (range_split z8_1024 (range_split z8_1040 z8_1056)))) (range_split (range_split (range_split z8_1072 z8_1088) (range_split z8_1104 (range_split z8_1120 z8_1136))) (range_split (range_split z8_1152 z8_1168) (range_split z8_1184 (range_split z8_1200 z8_1216)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 61 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 61 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340281730633376366802525020610556329984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_102198__k11_aux

theorem PEqualNP.Outside.V_meta_102198__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281730633376366802525020610556329984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281730633376366802525020610556329984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102198__k11_aux.upper, PEqualNP.Outside.V_meta_102198__k11_aux.lower⟩
