import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109711__k11_aux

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

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffcccccccc00000000000000000000ffffcccccccc00000000000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffeeeecccc00000000000000000000ffffeeeecccc00000000000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffccccccccc0c0f0f0000000000000ffffccccccccc0c0f0f0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffccff000000000000000000ffffffccffccff000000000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffeeeeccccc0c0f0f0000000000000ffffeeeeccccc0c0f0f0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffeeffccff000000000000000000ffffffeeffccff000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffaaff00ff00f0f0000000000000ffffffaaff00ff00f0f0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccffccffc0f0f0000000000000ffffffccffccffc0f0f0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffeeffccffc0f0f0000000000000ffffffeeffccffc0f0f0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_114
def pairsG : List (Nat × Nat) := [(18, 82), (34, 98), (48, 112), (50, 114), (66, 82), (66, 98), (80, 82), (80, 112), (96, 98), (96, 112)]
def r1sG : List Nat := [18, 34, 48, 50, 66, 66, 80, 80, 96, 96]
def r2sG : List Nat := [82, 98, 112, 114, 82, 98, 82, 112, 98, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [88246016041554]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a000a0000000140000001400000014000000140002000200020002000200020002000250005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000a000a000a000a, 96, 97)] (by decide +kernel) (by decide +kernel) low_114

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (18, 82), (20, 52), (22, 54), (22, 86), (34, 98), (36, 52), (38, 54), (38, 102), (48, 52), (48, 112), (50, 54), (50, 114), (66, 70), (66, 82), (66, 98), (68, 70), (80, 82), (80, 112), (84, 86), (84, 116), (96, 98), (96, 112), (100, 102), (100, 116)]
def r1sG : List Nat := [6, 18, 20, 22, 22, 34, 36, 38, 38, 48, 48, 50, 50, 66, 66, 66, 68, 80, 80, 84, 84, 96, 96, 100, 100]
def r2sG : List Nat := [70, 82, 52, 54, 86, 98, 52, 54, 102, 52, 112, 54, 114, 70, 82, 98, 70, 82, 112, 86, 116, 98, 112, 102, 116]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [72930229765714, 55071184406068, 72731349890146, 72663100961862]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd7cad21b72717b5f0acab954083fb1d3
  | 6, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088008800880000000000000000000000000000000154015401540156a8000002a8000002a8000002a8000550055000000000055005500000000a000a000a000a000a000a000a000a11001100110011001100110011001100002a8000002a8000002a8000002ad50055005500550000000000000000
  | 0, 1 => 0x110011001100110011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x453805453075645325432105
  | 6, 0, 0 => 0x453205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x70000007ffc3c3c3de01fe0cc80ee803e6efc3c3c3ffe000
  | 0, 1 => 0x1ff0644
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55f8998002b32bcbdbdf49feccc95eeaafe6ed434243fff533
  | 0, 1 => 0x1540644
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe7fc9dafa2c26e8c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 7 := S_118.noCircuit

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000500050005000500, 64, 72)] (by decide +kernel) (by decide +kernel) low_114

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (18, 82), (19, 83), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (33, 97), (34, 98), (35, 99), (36, 52), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (69, 71), (69, 101), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 116), (85, 87), (85, 117), (96, 97), (96, 98), (96, 112), (100, 101), (100, 102), (100, 116)]
def r1sG : List Nat := [6, 7, 18, 19, 20, 21, 22, 22, 23, 23, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 48, 48, 49, 49, 50, 50, 51, 51, 65, 66, 66, 66, 67, 67, 67, 68, 69, 69, 80, 80, 81, 81, 84, 84, 85, 85, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [70, 71, 82, 83, 52, 53, 54, 86, 55, 87, 97, 98, 99, 52, 53, 101, 54, 102, 55, 103, 52, 112, 53, 113, 54, 114, 55, 115, 97, 70, 82, 98, 71, 83, 99, 70, 71, 101, 82, 112, 83, 113, 86, 116, 87, 117, 97, 98, 112, 101, 102, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [56243726206516, 110240358024802, 93626382562401, 73766924334150, 110170866791536, 74034033603666, 56175007778356, 53207184328244, 55071199420724]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 68
  | 7 => 28
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe8cc808f
  | 5, 0 => 0xeeb7c54dec6857dbe6854b898e853889618a1a2b3375929e
  | 6, 0 => 0xecd76c89eb787581e422cd46e251893bda2b37cdd52f0985d2e2d68ad20785f6d1b30fc8d01adeb4ccec8202c9410d48c88c2382c1245bdec077cac1b91d70d1b57a6182b4df1b52b4b8240bb456e30bab9137c5a4fc1e0ea1dbf5849b19da83984a0dd7886f96a685c3903d85529163853df46d83ed2f05830026c581da5e067bfee068794506126f50da296bfe2a84684070ad67c37bdf67379cbe62ffda155fce0b355abe33c85946653b57c27f7a55f7a60254e35e6550b8b5ea4f033ec749d7b28a488e74a740b0c6443dc3480b3c3240492535000423fde2521f37548c1d741b30135bf421129ca1ab1169a37f0a53520d07a2669804984a9801739f52
  | 6, 1 => 0xfcf6bc6afcb86c3df3917ff7f01b2b64
  | 7, 0 => 0xfee325e5fe93ff06eda32f29dcd4d7f1da8dfe87d3ddc970cf173baac5580fd0b6e2ddb3ae8b231792f883ab87baa2dc8381e5777fb5030879675eb67364ddb36fad8d066ad3d4086981f9dd64980b2963548af55fbc4a4a5b711ee35b2202474c026c32292c55cc0e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00cc00cc00ff00ff00cc00ccee00ee0000000000ee00ee00000000ff00ee00cc00cc00ff00ee00cc00ccff00ff00ff00ff0000000000000000ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0ff00ee00cc00cc0000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aaff00aa00ff00aa0000000000000000cc00cc00cc00cc0000000000000000ff00ee00ff00ee0000000000000000ee00ee00ee00ee00ee00ee00ee00eeff00ff00cc00cc0000000000000000ff00ee0000000000ff00ee00000000cc00cc00cc00cc00cc00cc00cc00cc
  | 0, 2 => 0xff00ff00ff00ff00ff000000ff0000ff000000ff00000000000000000000ff000000ff000000f0000000f00000aa00aa00ff00ff00aa00aa00ff00ffee00ee00aa00aa00ee00ee00aa00aaee00ee00ee00ee00aa00aa00aa00aaff00aa0000000000ff00aa00000000ff00ff00f000f000f000f000f000f0
  | 0, 3 => 0xff000000ff000000ff000000ffff00ee00ff00ee00ff00ee00ff00eeff00aa00ff00aa00ff00aa00ff00aa33003300330033003300330033003300000000ff00ff0000000000ff00ff3300330033003300ff00ff00ff00ff0000000000000000ff00ff00ff00ff000055000000550000005500000055
  | 0, 4 => 0xcc00cc00cc00cc00cc000000cc0000ff00ff00ff00000000000000000000ff00aa00ff00aa00aa00aa00aa00aaaa00aa00aa00aa00ff00ff00ff00ffcc00cc0000000000cc00cc00000000ff00cc00ff00cc00ff00cc00ff00cccc000000cc000000cc000000cc00000f000f000f000f000f000f000f000f
  | 0, 5 => 0xff00f000ff00f000f000f000f000f0ff00ff00ff00ff00ff00ff00000000ff00aa00aa00aa00ff00aa00aa00aaff00ff0000000000f000f000000000ff00ff000000000000000000000000cc00cc00cc00cc00ff00ff00ff00ff110011001100110011001100110011ee00ee00ee00ee0000000000000000
  | 0, 6 => 0xff00ff00ff00ff00cc00cc00cc00ccff00ff00ff000000ff00ff00ff0000ff00000000000000ff000000000000cc00cc00cc00cc00cc00cc00000000ff00ff0000000000ff000000000000ff000000ff000000ff000000000000ff00cc00cc00cc00ff00cc00cc00ccee00aa00ee00aa00ee00aa00ee00aa
  | 0, 7 => 0xfc00fc00fc00fc00fc00fc00fc00fcff00f000ff00f000ff00f000ff00f0ff00ff00ff00ff00f000f000f000f0ff00ff00f000f000ff00ff00f000f0cc00cc00cc00cc00c000c000c000c0330033003300330000000000000000ff000000cc000000ff000000cc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0xc204e354308120c50c204b294908120451c204611431420445
  | 6, 0, 0 => 0x304f71f11800de081204600374205c11800813db10d60190c204b21806830813c460190c204f35800c204b10d600308121811800d70483d6600305520f11800c204850460030814c811800c2048484600344204811800c24083c46
  | 6, 0, 1 => 0x3081204a1800c204810e60030819cf11806430883e060c20483c499c00c2048944600308b220118090308120460070818cf11806420483db600374121f11800c205210d600204b21b11800e20613c460070c204b11800c23e010d6
  | 6, 0, 2 => 0x3c4204f11800c2070204600304f7c435800c204b704600374204435800c2bc83c4600308120f2980b820483eb600204851b11800ed081204600220f81b1180081b083c4600308118811800c204facd602a0c204f11800c2048a446
  | 6, 0, 3 => 0x30813c4e5800483df6c4600308f72011807420486c46003e0120f11800c20773cd600204f71b1180db50483c460190c120f7d809190c2048600304b21f11800c20743c460190dd08121800b30483c46003c8120f11806430813dc6
  | 6, 0, 4 => 0x3081e8f11800c83e07c460037422201180a990c204f6
  | 7, 0, 0 => 0xc20488cf11c30b50483c470c204884f11ee0c20483c470c20483dc11c38820483c470c20483df11c00c120f7c46d8308120f11c3081dc83c4700374204811835c20483c470030813dc11bb0c20483c470c20483c4adc70c20483c47
  | 7, 0, 1 => 0x30883e0118308120f11670020483db11830be0483c470c20483c435c064308120f60030812c81183f420483c470030813c435990c20483c470c20483db11c30bc0483c47
  | 8, 0, 0 => 0xc20483c46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc007efffffcf000000fcfdc0000007efffdfcfffffff0000000fc0000ffffc0003fc00ff003fce3c38000fe3f300007e0000000
  | 0, 1 => 0x33371cccd72a03ff71000000000007e000000003ff7f000000003337ffcfdfeffc007e0000000000000fffdc0000007ef0f1bcf
  | 0, 2 => 0xffffffff003fc03fc00000000003fc0000003f003ffffcccd7ff033371fcfdf2a03337fcccd72a000000ffcd400ffc38000fe3f3
  | 0, 3 => 0xfc03ff00ffc0303ff7ffffdfff03ff71ffcd7feffff810f0e43003ffff00003ffffff81fffffff000000ffffffffc008e0032801
  | 0, 4 => 0x7ef0003ccfffc00000000003ff71cccd72a033371fffffff000000f0f180003fc7efff1bff000000f0003cc1c3c7fff01c0c
  | 0, 5 => 0xe3ff8000fe3f3ffffffffffc00033371ffcd72afc000000fe000fc0000000000000007effffffffccc80030201003337f0000000
  | 0, 6 => 0xfffffff0f1bcffffc00ffffffc000000ff0000000007ef0f1800fc0000ff0000003fc00ff0000000007efff1bcf033371fccd7ee
  | 0, 7 => 0xe3c3fef0ffbffe3ff80fffe3ffffffff00fe3f3ffc380ffffff300007e00f03c3ffff810000000000000ff003cc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffff6e2249fcfdd60fffffffffffffffffffaaa9e8ffeaa49ffffd7093fc24ff563fce3c39255fe3f3ffffffaaa9e8f
  | 0, 1 => 0x273371cccd72ab7ff75aa8968e4955fea0a1a8fffffffaaa9e8f6f77fffcfdfefffffffaaa9e8ffeaa49ffffd704955fef0f1bcf
  | 0, 2 => 0xfffffffffffff93fc24aa0028c93fc24ff563fc2777f7cccd7af6f3379fcfdf6a6f77ffecedfafb6aa41ffdf570ffebdbffffff3
  | 0, 3 => 0x6c03db00a9c03fffffffffffffb7ff75ffdf7feb6aa010f0e4300155b6000028fb6aa015f5e570000000555617048008a0020801
  | 0, 4 => 0x4955fef0f1bcffffe6daaa9e8cb7ff75eecd7ae273371dddf77a480048f0f1940dbfdfefff7bff015424f0503cc1c3c6daa01c0c
  | 0, 5 => 0xf3ffb6fffe3fffffffffffffffb7bb71ffdf77afeaa49ffffd70feaa49aaa9c004955fef5f7bff90880003020106f77ffa8a9e8f
  | 0, 6 => 0xfffffffaf9fcffffe6dffffffc92a800ff561704955fef0f1bcffeaa49ffffd7093fc24ff563fcdbfdfefff7bff277775fcdd7ee
  | 0, 7 => 0xebd7fef5ffbfff3ffb6fffe3fffffffffffffffffebdbffffff34955fef0f1bcfb6aa010a0840093fc24ff563fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 63 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 63 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 63 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 39
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb8bd78c8
  | 6, 0 => 0xec4a942ee7ff289fe1d11418df952a18dd49ed18c88860fec6ff8b21b726baddb4b96cceb339bef8a7844403a3797612a2653074a1f9c83c9d85a9549213b2fb8f4cbc8c8e604f598c3595b18b4925fd89b41059883462837af90c4c79e044d47088cd5e6cb9249c6b3976c668a04e1866c2c4d14edae85f3b0fcc9431dffca21a6e521218eea43c16ac5a98164fe4561001225c01d8b31b00590545
  | 7, 0 => 0xfdf919b2f8ad5c21f8739231e37a9bc3e1bfe3c0b99b7f08b81bd132b16773e6ab989b5c9c3a8c3985e85c637ec2570e6c19aef866c2c4d16502e0db200bb9b71c990bba1b195de415eddc0214543f84
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x98400c2000001708000001c20000010000000000000a1000000484024200000130800840202010100708000002420000018080284014200000000008000442002100
  | 6, 1 => 0x50800000400002100
  | 7, 0 => 0x80000000200000000000000002000100000000000020000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 17 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 68 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 68 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 28 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 28 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 96, 97)] (by decide +kernel) (by decide +kernel) low_122

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 76), (13, 77), (20, 52), (21, 53), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (36, 52), (37, 53), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 113), (56, 60), (56, 120), (57, 61), (57, 121), (64, 72), (65, 73), (65, 97), (68, 76), (69, 77), (69, 101), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (96, 97), (96, 104), (96, 112), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [8, 9, 12, 13, 20, 21, 24, 25, 28, 28, 29, 29, 33, 36, 37, 37, 40, 41, 44, 44, 45, 45, 48, 48, 49, 49, 56, 56, 57, 57, 64, 65, 65, 68, 69, 69, 80, 80, 81, 81, 84, 84, 85, 85, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [72, 73, 76, 77, 52, 53, 88, 89, 60, 92, 61, 93, 97, 52, 53, 101, 104, 105, 60, 108, 61, 109, 52, 112, 53, 113, 60, 120, 61, 121, 72, 73, 97, 76, 77, 101, 88, 112, 89, 113, 92, 116, 93, 117, 97, 104, 112, 101, 108, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [93703791462512, 110196737258608, 93652251854945]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc000ffffc0000ff03fc00ff000000f0fc3f3f8f0e003cef3c03336cccb72abffffc0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfeaa4ffffd4c24ff03fd46ff04955bf0fc3f3f8f0e157cef3c27336cccb72abffffeaab9acf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 76), (14, 78), (18, 82), (20, 52), (22, 54), (22, 86), (24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 52), (38, 54), (38, 102), (40, 104), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 112), (50, 54), (50, 114), (56, 60), (56, 120), (58, 62), (58, 122), (64, 72), (66, 70), (66, 74), (66, 82), (66, 98), (68, 70), (68, 76), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 8, 10, 12, 14, 18, 20, 22, 22, 24, 26, 28, 28, 30, 30, 34, 36, 38, 38, 40, 42, 44, 44, 46, 46, 48, 48, 50, 50, 56, 56, 58, 58, 64, 66, 66, 66, 66, 68, 68, 80, 80, 80, 84, 84, 84, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [70, 72, 74, 76, 78, 82, 52, 54, 86, 88, 90, 60, 92, 62, 94, 98, 52, 54, 102, 104, 106, 60, 108, 62, 110, 52, 112, 54, 114, 60, 120, 62, 122, 72, 70, 74, 82, 98, 70, 76, 82, 88, 112, 86, 92, 116, 98, 104, 112, 102, 108, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [63970355594804, 72998680807010, 92608591579248, 110201046059120, 72930229765714, 48499884446260, 63901637166644, 92608592753776]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 34
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff54d08e
  | 5, 0 => 0xdf6a1416d510fe089017c34c649354753079e254268e3227
  | 6, 0 => 0xfdfd1678fc4a5fa1e0379701d6936ff5d201c71cca6240cebb368841b6213bcd97485f958f3913ab8e2ce43a8870eb76718be26f6be17097646b093c5a0c8e9359c88df7576f6dfb5204903b4b8d86624b190a203e29456d37c11af0365b98902cc3c198233de51b1f805d221c041e2e10878fbf0c46567f0bd32a630794ed70055a1b150114de3f
  | 7, 0 => 0xdd5a9d66d37497c9ce5d6c26c9dcc0d1c4b9451aa2731a4e9eb586be91edaff877c76deb60b05f564900c2cb45cf79b544996c48407e18383b20f4e134e3af232faee1db2ebb9d3517d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155555554000000015555555400000002aaa80002aaa80002aaa80002aaa800055550000000000005555000000000000aa00aa00aa00aa00aa00aa00aa00aa0155555555555541414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155555554000000000000000000000002aaaa222222222222aaaa2222222222255555555555500000000000000000000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a155551111111111115554000000000002aaaaaaaaaaa80002aaaaaaaaaaa800055555500550055005555550055005500
  | 0, 2 => 0xaaaa0000aaaa0000aaaa0000aaab11111111111111111110000111100002aaa80002aaa80002828000028280000555500005555000055550000000000000000000000000000aaaaaaaaaaaaaaaa4444444444444444444444444444444400000002aaaaaaa800000002aaaaaaac4444444444444440000000000000000
  | 0, 3 => 0xaaaa000088880000aaaa00008888000154015401540154015555555555555556aaaa2222aaaa2222aaaa2222aaaa222444400004444000044440000444400002222222222222222aaaaaaaaaaaaaaaa444444444444444400000000000000022222222222222222aaaaaaaaaaaaaaa85050505050505050505050505050505
  | 0, 4 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a955555555111111115555555511111112222222200000000222222220000000055555555555555555050505050505050aaaaaaaaaaaaaaaa888888888888888955115511540154015511551154015402aaa80002aaa8000000000000000000044444444444444444040404040404040
  | 0, 5 => 0x55555050555550505555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40c20405
  | 5, 0, 0 => 0x24d1031c061031c100c61840cb04061852831c0624810704061850c20406
  | 6, 0, 0 => 0x31c15d101806c61431c060061431c0698018d1431c060191850c701801431d244060050c161101804c60c705761851031c041c01850c758060060c7541018620510704070065031c101804c61431d260050c744041803c50c704e6
  | 6, 0, 1 => 0x61431e341804c61431d060061621c101861031c1021718d1440c701c02440c704060061431e00180188147040601e4c614705801850d260060067c31c101806531850c760061432c1018078614704060067431dc01801850d80106
  | 6, 0, 2 => 0x131850c161861431c100c7
  | 7, 0, 0 => 0x614305801931850c704070061431c041861431c102171851031c101c01431c144061850c705201c04c61431c161a81431c101c61439c704071850c705701e61850c704073c61431c101c61431c101071850c706501c61439070407
  | 7, 0, 1 => 0x91850c704070061431d201861431e30407
  | 8, 0, 0 => 0x1850c70406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38c001e779d9fc001ffff800003f01fe007fe000001fe00000000001e1f87e1efffc001e779d90003d9996e5b5ffffe00000000
  | 0, 1 => 0xfffffffff8000fc000000000000003dff96e5b5fff0000000000e3fc001e779d90003dfe000000fff01ffffffe000001fff87e1e
  | 0, 2 => 0xfc0fe01ff801f0003d980065a003f00000079c003f01fe00000000001fffffffffffc266691a4a03ffe00007fff0003c00000000
  | 0, 3 => 0x1fe0065a000001ffffffff03f3dff96fff500001980065a0fffc3fffffffffffc2000000000003dffffffff1c73ffe188626
  | 0, 4 => 0xe38fd99f7fdfdfc03dffffe5b50000199968000ffffe01e779d9fffff9996e5b500001f9fefe1e03f00000000000003c01866191
  | 0, 5 => 0xe3fc1ffe77ff9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38c4abe779d9fe421ffffa8c093f11fea37fe092401fea328c04928be1f87e1effff5fffffff92497d9996e5b5fffff555cd73f
  | 0, 1 => 0xffffffffffffffe421555c8000b6d7dffb7edf5fff31555cd720f3fd5ffe77ff9b6d7dffb7edf5fff31ffffffe0db68bfffb7ede
  | 0, 2 => 0x6c0ee015c801f2497d9996e5b593f11fea37fe093f11fea37fe000000aaa328c0db68266691a4a01bde0000573f2497d1114c535
  | 0, 3 => 0x92d11fea36de04928bebfb7edeb7f7dffb7fff500911988265a0db682eeeb3acadb6824448120a2497dbbb7edf51c73b54188626
  | 0, 4 => 0xe79fdbbf7fdfdfed7dffffedf5240219996a080ffffffffffffffffffdddef7bf6d2abf9fefe9e93f11540057202497d9996e5b5
  | 0, 5 => 0xf3fd5ffe77ff9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 6 => 27
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf7f4fd23ee5d262bcf097fc5cbfa0de6c6f37fa8bf1ea4f5b9965a73b66e1552affe837bac59e2bfa61d55138f0a28e18894dcf88809ce3f7829dace6d8128256806fd8b653b719e5de930953ffaa2fb3238b51c321fc6b12f2285751fd30ae514e06d24139df4ce080b9222
  | 7, 0 => 0xffa47019fb022fcea6db65159f0900428afe4f4e8a8e20287d931250743552236b3ea211635d6ed15f4485973960d27e2cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2100061000000100001101001210002100c8100061000000002100c810010100101000000112100000010a1000e1000610000001000001210000000000000a100c8100
  | 7, 0 => 0x100000000000000000000000010000100000000000000000001000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 34 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 34 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 78), (15, 79), (18, 82), (19, 83), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (34, 98), (35, 99), (36, 52), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (64, 72), (65, 73), (65, 97), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 70), (68, 76), (69, 71), (69, 77), (69, 101), (80, 82), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 97), (96, 98), (96, 104), (96, 112), (100, 101), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 41, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 56, 56, 57, 57, 58, 58, 59, 59, 64, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 69, 69, 69, 80, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 96, 96, 96, 96, 100, 100, 100, 100]
def r2sG : List Nat := [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 52, 53, 54, 86, 55, 87, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 98, 99, 52, 53, 101, 54, 102, 55, 103, 104, 105, 106, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 53, 113, 54, 114, 55, 115, 60, 120, 61, 121, 62, 122, 63, 123, 72, 73, 97, 70, 74, 82, 98, 71, 75, 83, 99, 70, 76, 71, 77, 101, 82, 88, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117, 97, 98, 104, 112, 101, 102, 108, 116]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [65074178967092, 72998694904162, 93660875343973, 73767057115206, 73801215002706, 74034036360786, 110317365449328, 93712416912496, 62797847348788, 50707513434420, 93712414951536, 93652285539937, 105842309739618, 61762759181876, 62866565776948, 110240358027874, 89349886981202, 93825245671496, 73870135806022, 110240089589346, 72930227008594, 65074178249268, 93712683386962, 92608608422256, 74034035700818, 110240359007842, 93713021879860, 93712414951506]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 15
  | 6 => 121
  | 7 => 753
  | 8 => 468
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe6870760d38575d0d21ba814cbcf5db9bd5c7b8db9f1addb9a89c7e098cefa5f92d3afc980f5ffeb68275b434e7d4904467f010b1f700bba1c5936b7
  | 6, 0 => 0x7d94b18d7bbc94857bb1a489789afcba74f86a357473796c7009635a6fecf7ca6f8ba5c36ed53f5a6e3370a46dbf0fd36a51bf6669d0876e69b4d17466b398d165126de76410cf7e5ddd666d5ac9389d594311d45924739356cd62a94f67317b4f0276a04b5927194a219f004a1e068849ae046e47b6636e466119f04267ee7140a5fb9b3ecc06863d8163fa3ca8038538fccd1237ac8ed83701c37135c26700355dac252e286f672dc3b48c2b7f17e22abbf66e27f23611265f2d6024584a722009f1171f36250d1b978525168247c71459711a12d25e83114f14bb1122589811172bf3101dc71a0ec44a6c0c6bdf5f0a7abb69096c40810493a31401916a9b
  | 6, 1 => 0xf81e4f83f5d78a13f56b91edf02c211feb44f827ea4ffbb8e60aac35e35827f5e1b984cbe0517f28df4548b4dd17ce62dcfe238bd7b84166d6d23dadd3a52e69d1ba0150d17f0d79d12d4ba0c405e489bffa51cab981bfe1b4a46f24b28379ecb1c02771adf4fb33ad0ec643ab0a2261a9e0ef06a8418f0ba7da6ba6a775b0cb9b3a64c39b203309998800d7997e70dc994affca9834e5559804ee8197ee45e39436e0d093d225f5928980008f5d19c98e7bc27b8e3cf9ba8e1707a08cf978fa8cdb9e198732e83886fea3da86cf9bd9832f309981df968e8177b2da7ff7ee7c7f6199d8
  | 7, 0 => 0x14415da414260f3d13cca60e13a74aa01385109f124b489e124a94ac12373fbc11a7f5891170a81410d0e74110c2f50510a1038e1092fa6510820ec2105fae6e0ffd77280f682ec40f4dab8f0f1d5d6a0e9ae28d0e3a65150d6e724e0cfb183d0c902a490c5d80320b918e6c0b54e87e0b4507a70b37ca880aef37990ae790840a35e04f0a16031a0a03363809928d3a09339483089a90f10877c8980877477e0853a23f07b3f6a507afb5330758499e0752c67506e6a5af067fba65060dadcc049c212e044817e303f8ce1903d1490503688d6502a5da0702884e5101b90754016e37730162624001520e140104198300e3454100bd3370008284670016ae53
  | 7, 1 => 0x29413a2629118cb728e7344628b48a2f28a985ec2879f2b528063d3827daf619279f462b277030e426653d7e265d7657263cde682634f4c42604191425e3775c259602d1254128a7251ff9a0247402ee246cacb82457c97323daaaca234d7525231f235d231151c222ee679722cbbd5722bed46020cf6a4720c57e8d20b16fa020ae5540208e2214206c58241fe61bc21fb56d7a1fb278471f33d85e1e502afe1e40eba91dbcaf411db1811b1c71e4881c5e9a9f1bf5e1041bd03fd31bb37d8c1bb123a61b072cbb1ae187861885cd541815c0da179f56e01749637516c4db7e165ad6cc163d2d171626f0081622a10b15e1007b156d47f31557faf4149189b6
  | 7, 2 => 0x3d6763583d4c1ae43d3953f53d306db33d2edc593cf23fa03cd70c963cb5178d3c766e513c1464d73b3596cf3af7f12a3a12801f39f0b0df398eef703880a633381e1c90380135dd377e35a037754f5e37246ae436c2c6103616879a3613f78235bd43ca35a094a8357a787a352a871633a15afa33444f0032f05017327dfa05323e307631e4767f318250eb312906ef30fc9c9530ea050630e893b330cb4cad3096061d2fa77c282f996bda2f3605002ea2529b2e0e63d32dfeff862dd03e132d7e1fcd2ce16d0d2bf013192bdfc8002bbf38c12bb31bf82b895bc02b6bd6b12b2ee6b12b2191372b03cfe62adb17f52a89d37c2a2a827c29e0b7ed2959e7a1
  | 7, 3 => 0x5402e19b53b74a9a536a91e2532dee84530a146a51bd3112519b33e650216f3b4f9b58fd4f475a144eddeff44ed921a54e04f6154dec75334daf738d4ce3b64c4cafc42b4c83a5fa4c76356f4bd606374afb42544ad8304c4aa167104a0ef67449fd1e3349dd75b7498c6bec48a0f85a48471d1648179e3147c2e0ae47b536f44763d512472b46ac464014534585f898457ccba745553f88454df6fc443990f34417dafc432281ad42e5da0542a28491428bfec14264aa9e4234e40241c1df4a417fc094412ec88440cb0ceb4073459e406732c9405a00c3403d4dc33fd892e83fabc81d3f939def3f3f760b3ed82e5f3ea2494b3e7ea2cb3e7a741d3e724307
  | 7, 4 => 0x6cfe579d6cf2899a6ce793366c9d08ea6c51769d6b68de716b3c4b4b6b34f9f16b04a4196b03f0276a99425169a3cd406937a9b76929db10678a2830670e1cb866ad9f406602d47965f834e665da7273656a31066526cf0a64aa09fe6482279c630a18df61d3d5a461b2090b61b207b2612176f4602730d05ff749165fd6dc105f57bf115ee29eb05ee1b02f5ed58aa55ec9502f5ec709475e84028c5d557ca95cf5910d5c6f06355c4483305beaa7ec5be1c1aa5bd7019d5bc1c96e5bb897685b2f385c5a9e3d925a1bbdbb59e6eac6593190ac571f670656cf2e8f56b5173b56b3e7e05676f0ec5672e87f55e5f96d55645e645455a115541e9fcf5410e65d
  | 7, 5 => 0x8255a15a8218446381c1eef581134c2180b062338094519480295af17ebd748f7ea82eef7e95877f7e8f65687e8830077e1cc0b37e0913087ddc08ac7dbea5f77d2177ed7d16a8c67cfc958b7c674eb07c4de4f57c06d0a07be6b32d7ba719f27b804d847b7453dc7b205a2c7aad0ea979bc33b47923b56e78804a3378550142783dceec77238cbc76f2570576b425d4755d61e374fa376273ed845973b93c3b737a66e673728860731958767318b35072fb49e7729fed6872562a0c721be5d972045d5271bb686170ff8aad70f9077f70bf0e7c709b34bc706e7105704324c96ff9f4c36f12358a6ed9ebf36ebc709f6e93a4626dd475796d7144b56d4f5a71
  | 7, 6 => 0x9834e555981c1dba973dbe6997258909971b8fdd96bb7341965f42d895c3dd109575994b956579cb955aa24e93fd4e34937bc7e492cbdb9a9205fc0f91d10b019181ceca9151415f913fc5b2913362cd9113a2ba90fc68cc90faa9729021a2cd9004c8ca8f7116658f7062738f0d1f5a8ebddac68e51afca8dc931fe8d32f1478d321c798d2739828d003f0a8ce6217b8c993b918c1c911a8b76b0ec8af201d28a89fb078a3541e589b5f8108973e9a48959ec9e881ff0b3880948ff87ef607b875bae1686d2dcde868151188645f25585c8c0fd84b001f284a63bd9847892e484634d448462995284601dc6841b1ca483c1774283337b938266625e82649a20
  | 7, 7 => 0xb6a0808bb5582c3eb48a66c7b48743cdb471f2e3b3370593b2050e1db1d6f7a8b1a4cd32b0c05a58b0040d53afeb4d7baeb1f0d4ae996afaad3340f4ac65e7a8ac5bd2c7ac564c50ac2c6002ac2a84c5ab1e6490ab09a06baa5056b2a9f31830a9db4af4a881cff4a84df81ca84b7043a76d6ab2a736751fa71f4004a681b707a62644baa5f12649a5b44f89a500c3e0a4dddfcfa314a13ba2feb719a20e0a97a1bba7cca14e09a6a1237ddaa0c698b2a0ba5741a07a6f98a03607f49f73db939f2dd7079eddb0b79e4b06549e1e2fe69d59fc909b5558ae9aff38ec9af5a81a9ae143e99a9c48d39a757b5a9a74c3bf9a7412fe9a552cae99f2fabf9886f9ef
  | 7, 8 => 0xc98542edc94fc850c92fcd1bc8c84686c83e3575c825cba5c76058dbc6848863c61e73d1c56630fac537b917c53386e3c5330afec5321e52c53154c8c4e97dd7c4a27a40c47e3942c4552337c42598aac3ec82f8c3a53f24c39dfafbc374aec6c33df6e4c3246cf4c30144a4c2aac395c25696b2c244f79fc1f1b7d1c17e92afc15f7128c153693cc1322c55c0e62d03c0c99b53bfd37632bfcc71d9bf3f0888bf127549bf0d2c90be8be309be844f39be6838b1bd816734bcb499b3bc346a2ebbc864ccbbc3745abbb2d512ba567d41ba307dcfba2d1138ba2541ddb9f0fb98b9b17a84b951b987b94cd0e8b9113bbdb8d0c4b4b8327a40b7c8b347b75c83c9
  | 7, 9 => 0xdd4a099fdd455094dd3d3700dd141044dcc11cffdc75ddbcdc198727dbef145fdbbe72bfdb8b2296db71c8ebdb69d66cdb60e298da8f5cb3da1b93c2d9ddc1c6d9c529f5d9baf25ad96e51c4d969bdaed8de652fd8c02ba6d8b3a6c1d83d9c09d72631afd721fc4ad633f60ad5d00441d545c405d5221d85d499d733d46a395dd460756dd45cea96d3cffe8dd39c51fed34b7e3fd2866056d2218c4dd202a09cd16d7dc2d140a754d06952e4d0364520d02833bad008803ecfd71f6ecf407144cf13ae20cefcf6b9cedbb0d1cec6b64ccdd09c0ecd7b9949cd679067cd2dcdf1ccb0237dcc9c318dcc669e25cc478247cc3ff22ccb8a1715cb214f4fca9d12e7
  | 7, 10 => 0xf4959a9af494a606f3c3f0e4f2c866d9f264f621f2536c16f2366f09f234ecb7f1a6c6a7f0eb88a8f0b3f493efd50b66ef2ead6cef189e53ee0f2c2aee0c8738ede010e7edbf1e98ecbb661cec1a5c24ec1a55b1ebf3bc49ebc656c8eb477ce2eaf91bcfea5ac554ea450fffea3b2c37ea2c7e8ae9d2a346e8b96856e8aa65b2e8670ddee7e12112e7ce666ee7bf7392e668c321e619fd63e60aac35e5d3c32de5abbc3ae5a5f15ae5661d35e4d0d922e441dd62e3e10bace3d9d697e3aa4360e31ab5a9e17f25fde13de105e02fe6a6e02ea024e01c9ac7dfc005fcdf358e02df2502f8de50faa1de495e59de096a95dde56c90dd921888dd777b33dd5f9754
  | 7, 11 => 0xffe836c7ff797c13ff206256ff002d24fee102d9feae58c2fe7a18ebfe73b633fe52d258fdac0e7dfd9c6aa0fd022995fcd36892fc792c06fc5978d2fbc6e395fb71f144fb48fb2efb3400ebfaebec65fac76612faa06856fa860c56fa76bac0fa3c768dfa1b706cfa009b7ef9450ecff900f0f7f8f9f519f8cce7b9f873b794f860be5ef80d886bf7ea53a7f7c4f1aef7ae3510f7481018f7470b40f7454094f6be407ff6a6a6fdf6728ad6f665e77af5f5c0d7f59009adf523895df4f61812f4d3bca8
  | 8, 0 => 0x2a23fcd82a134ad929cf964b28d33cda28c93b4a28c111d327b71d742651bd622617efd52603f20d25eb3ab6247c3e7f24582c84242898c823d66c0120e76f1520d53b2f2073dbac1f1de2f31ebe6d631cf51ab41b0398801a69146e1a19358c19cec221198c7073191da0511884162217beeb92179e925315ecdf7b1526407d14e4c638143b447a13e03d4013d5d67113741cbf13525e1412afea6011a74fbc1134d98b10cf47f71088948f105fae6e100ddd370f5b4b4d0f4b63b70dadfa5a0c6a0e1c0c3965cf0c00dc9d0bfe0a830b0609310a944c7d0a7c280e09c00ece092d7b59084ce464065071920455b2390383e8be02c61e3b0207384501203cb5
  | 8, 1 => 0x4f67b15a4ed5f4fa4d5b0f1f4c976bcf48c49ed0487a726248262bfc47b97a1f479eb2bf4763d5124747e7a84729fcca4719203d46a7880d467d24f34553225e451c491b44a1f912431145a441bedf3841a5e610416b83fa4129e34b40cb0052404bf1994005044c3fb6052e3e70b6583db6d5af3ab9038339a40a0839a231d3394fb8b438b59803379bce513758d8c136703f893670394336650291362d840b360b263135d682b234f2412834ee810e3415ef493380ffa7331bd8e231df732030f8a76830ef0df92ecb0af82e8161812e5ad0f42de250752dc2dfc42d9c2f0a2d85324f2d5eedfb2c6d94d32c54b4db2bef5f272b6276682b61d0852b1fd485
  | 8, 2 => 0x6dc9ac696c7230226c6fb5386c53776b6be59fe46ba28d866b6945db6aad1ab56990f250698745fb6845dcd76810f87c6633c4bb66337e2b65cf86ba65a07173650d0185648b31c7641f1403640b0b2162e4a82461c4ca09619d587e61437d3a612176f460de9ed7600ff45b5ffebdc45f63f7835f42f66a5ee1b02f5e76f40d5e46c38d5df314645d220a4f5d16d8ca5cf92bd15cd9d4965c09abb45bd7019d5b104e755b0a368f5b03cc9f5ad63cb15abc8ed05a9e160e5a3189ca58afec955843cc14582b812f56cab362566fec935341743e52f4ce4052d7e4e852c743405288adbf528823fa52564fcc5214412e51e8ca4850d3f88950cb1e214fd86023
  | 8, 3 => 0x8cf5db518ca08ee28c7642ed8bf9ac1f8bd5dd3d8a31c075890870db873e4523873abcfc872cbe0d869920c3863e8dca85ed797e84c7ef06840703068335bccb82bdd06b8269d18281a0fddb80f8674380a4cea980761e00805cdfa17eb1fcf27e439ce07e29734e7dc3de7e7d8efbe07caee35a7b6994847b34b1e67ae5581c7a915ed17a7d51517a4dbe1a796de2c778f08c7778bbf1df789c2ad678684b4e781bbe887761408c76f5200b75f5044775ae762f757993917546e97a7432ac4a73ed845973e2a59b73d6544573c806ee739aba4d737eae2a72f0848b7261ed79723112c2712eded371246430709f29e07014b70e6f7703606e6019a66ddf9bf8
  | 8, 4 => 0xad512624acade3f4ac88f15aac36fad4aba72f48ab5143c1aaab0016aa8f5ebaaa0ea173a9dcb0daa9167427a8eb66f7a87d0737a86d7689a7b45779a7451c10a6132c8fa570bcdca53e5d47a50cc8eba4dddfcfa3bc95ada2856c09a23a47c4a1f93924a0996627a0580e3a9fdffdca9f9d36f59e57715f9e37d6e39ddc40279d7dd3be9d74f3089d5b548d9d4346a79c702a6a9ac5a49b9abe4f199a74c3bf9a24df759a1ae87b99e605dd99563c299953801d9856c76d97c1956c973ed5bb971576b394f64d1294c20398948b2054925f47ca924c0e4490f3b9b090ca03d58fd5b8278f50254b8f0d1f5a8f0439188e53f6198e51afca8d7050208d096234
  | 8, 5 => 0xcee4c0d7ce21b05acdfdc547cd1adb1fcc498e70cb9ed109cb56f0a8ca6f605dca5fb61aca247a61c9c5b1c5c95ae30ec93813c2c88e04d1c887f139c8056c20c78ef939c749d4ecc665ab70c550af1cc4fea445c4c3a943c473b8cdc2938dd3c292d9e1c25b793ec24ca125c24a4dcbc2054b3fc1c7c6d9c1905420c14a58c9c1162fb5bf45b7d7be9151c1bceb6dddbcd86f7ebcb08eaabca76cc7bb004d94ba84f501ba7e2584b9b6b765b94a71c2b8a6039ab7f3667ab7304f88b6e81122b6b9fdb8b655f301b4e46663b3a73663b38388a0b2eae545b2aee19fb1c7f7b8b1aaa775b1969067b1835a13b12b8a76b0ba412eaf29480eaf1936ebae42d19a
  | 8, 6 => 0xf43ab31cf2d80fa1f2becd6af28e22a6f0ca0198f09436cef062e301efa70086ef8f5aa1ef56e089ef463ff4eef680fbeef0d408ee43f5cfed4cb68cea5ac554ea35130de7a23e5ee7919837e6c9add1e6b6c017e60659a2e548998ee5443967e5439b84e4fa4eb6e4491768e3e7eb29e144e1cadffc3c88df80c0bcdf7e4a35deea97d0dd2676c2dc73032bdba8f6f6db9cc1d4db6181a4db1011a3da67937ed92f797bd8233b4ed76b586dd7575791d744e4e4d64c5e49d63718a9d5a17579d57b2f68d56e1b5dd4f48d21d4950c5cd46d5c29d3dcceafd395ba5ad3770f2dd2ffd68cd2ef3c3dd2e7ae7fd1d1994cd170931fd134612bd0a58c92d08ef8b3
  | 8, 7 => 0xfe120a71fdcbb131fcfd74c7fc566e63fc53be82fc481500fc1715cdfbd7cab9fbb7c077fba678c4faea3f8cfa3b72c5f855826cf8213c27f7e43a7df7c4f1aef5fca222f589f083f4eb2b32f4e5aef1
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784cd3d5fe9cd087d4bc56e85b2c2f82f95b398956eac905a35aa83b7faaa179779904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe83f2081f130be63352efa422725b09a14227957f719d9378514675938120d0f3e0ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffaaff00ff00ffffffaaff00ff00ffffffeeffccffcc0000000000000000ffffeeee00000000ffffaaaa00000000ffff0000ffff0000ffff0000ffff0000ffffccccccccccccffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffccccccccffffffff00000000ffeeffeeff00ff00ffaaffaaff00ff00ffffeeee00000000ffffeeee00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccc0000cccc0000cccc0000cccc0000ffffffaaff00ff000000000000000000cccccccccccccccc0000000000000000ffffffff00000000ffffffff00000000
  | 0, 2 => 0xffff0000cccc0000ffff0000cccc0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0eeeeeeee00000000eeeeeeee00000000ffccffc0ffccffc0ffccffc0ffccffc0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffccffccffccffc0ffccffccffccffc0f0f0f0f000000000f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffffffffffffffccccccccccccccccccccccccccccccccffeeffeeff00ff00ffeeffeeff00ff00fffff0f0fffff0f0fffff0f0fffff0f0ffffeeeeccccccccffffeeeeccccccccf0f00000f0f00000f0f00000f0f00000ffff000000000000ffff000000000000ffffffffccccc0c0ffffffffccccc0c0
  | 0, 4 => 0xffffffffffff0000ffffffffffff0000ffeeffaaff00ff00ffeeffaaff00ff00ffffeeeecccccccccccccccccccccccc33333333333333333333333333333333f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0eeeeeeeecccccccc0000000000000000ffffffffccccccccffffffffccccccccccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 0, 5 => 0xffffeeeecccccccc0000000000000000ffffffaaff00ff00ff00ff00ff00ff00ffffffeeff00ff00ffffffeeff00ff00f0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffff0000ffff0000f0f00000f0f00000ffffaaaa00000000ffffaaaa00000000ffccffccff00ff00ffccffccff00ff00
  | 0, 6 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffaaffaaff00ff00ffffffffff00ff000000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000333333330000000033333333ffffccccccccccccffffccccccccccccffff0000ffff00000000ffff0000fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 7 => 0xeeeeeeee00000000aaaaaaaa00000000ffeeffeeff00ff000000000000000000cccccccc00000000cccccccc0000000000000000ffffffff00000000ffffffff0011001100ff00ff0011001100ff00ffffffffff00000000f0f0f0f00000000000000000ffffffffffffffff00000000eeeeeeeecccccccceeeeeeee00000000
  | 0, 8 => 0xcccc3333cccc3333cccc3333cccc3333ffffffffffff0000ffff0000ffff0000ffffeeeeffffeeeeffffeeeeffffeeee0000ffffffff00000000ffffffff0000ffffeeee00000000ffff00000000000011111111ffffffff11111111ffffffffffeeffeeffccffccffeeffeeffccffcc0000005500ff00ff0000005500ff00ff
  | 0, 9 => 0xffff0000eeee0000ffff0000eeee0000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffccccccccccccccccffffffffffffffffeeeeeeeeeeeeeeee0000000000000000ccccccccccccc0c0ccccccccccccc0c0eeeeeeeeccccccccffffffffccccccccffffeeeecccccccceeeeeeeecccccccc
  | 0, 10 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffccccffffccccffffccccffffccccffffeeeeffff0000ffff0000ffff0000ffeeffeeff00ff00ff00ff00ff00ff0000001111333333330000111133333333ff00ff00ff00ff00ffffffffffffffffffccffccffccffcc0000000000000000ffffffaaff00ff00ffaaffaaff00ff00
  | 0, 11 => 0xffffeeeeffff0000ffffeeeeffff0000ffffeeeeccccccccffffaaaa00000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcccccccc33333333cccccccc33333333ffffffeeffccffccffffffeeffccffcc00001111ffffffff00001111ffffffffcccccccccccccccc3333333333333333
  | 0, 12 => 0xffffffff000000000000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaffffeeeeeeeeeeeeffffaaaaaaaaaaaa0000ffff0000ffffffff0000ffff0000eeeeeeeeeeee0000eeeeeeeeeeee000033333333333333330000000000000000eeee0000eeee0000eeee0000eeee0000ffffffff0000000000000000ffffffff
  | 0, 13 => 0xcccc8888cccc8888cccc8888cccc8888ffff0000cccc0000ffff000000000000ffffcccc00000000ffffcccc00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffffffff00000000ffff0000ffff0000ffff000000000000
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffeeeeffffeeeeeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0f0f0f0f000000000eeeeeeeeaaaaaaaa0000000000000000ffffffff00000000ffffffff0000fffffafaaaaafafaaaaafafaaaaafafaaaaaffffaaaacccc8888ffffaaaacccc8888
  | 0, 15 => 0xffffeeeeffffaaaaffffeeeeffffaaaa0000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ccccccccccccccccffffffffccccccccfffff0f0fffff0f0f0f0f0f0f0f0f0f0aaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 0 => 0xccccddddccccddddccccddddccccddddfffffffff0f0f0f00000000000000000fffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffccffccff00ff000000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00ff00ff00ff00ffccffccffccffcc
  | 1, 1 => 0xccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccffffeeeeeeeeeeeeffffeeeeeeeeeeee0f0f0f0f0f0f0f0f0f0f0f0f000000003333333333333333fffffffffffffffff3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 1, 2 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafefeeeeefefeeeeefefeeeeefefeeeee00000000ffffffffffffffffffffffffffffaaaaffffaaaafafaaaaafafaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaaffffffffffffffffffff000000000000ffff0000ffff00000000000000000000cccccccccccccccccccccccc00000000
  | 1, 3 => 0xcccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaafffff0f0fffff0f00000000000000000
  | 1, 4 => 0xffffeeeeffffeeeeffffaaaaffffaaaa00005555000055550000555500005555aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000ffffffccffccffccffffffccffccffccffffff00ff00ff00ffffff00ff00ff00
  | 1, 5 => 0xccccccccccccccccffffccccffffcccc33333333333333333030303030303030ffffffffffffffffffff0000ffff0000ffffaaaaffffffffffffaaaaffffffffaaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ccccccccccccccccc0c0c0c0c0c0c0c033332222333322223333222233332222
  | 1, 6 => 0xfefeaaaafefeaaaafefeaaaafefeaaaaffffffffeeeeeeeeffffffffeeeeeeeefffffffffffff0f0fffffffffffff0f0fffffafafffffafafffffafafffffafaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffaaaaffffaaaa000000000000000000000000ffffffff0000ffffffffffff11111111111111115555555555555555
  | 1, 7 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaa0000555500005555555555555555555503030303030303030303030303030303ccccccccccccccccccccffffccccffffffffffff00000000ffff000000000000ccccccccccccccccfcfcfcfcfcfcfcfcff00ff00ff00ff00fff0fff0fff0fff0
  | 1, 8 => 0xffff000000000000ffff0000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0000000000f0f0f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaffffffffffffffff1111111111111111111111111111111100000000ffffffff00000000ffff0000eeeeeeeeeeeeeeeeffffffffffffffff00001111000011110000111100001111
  | 1, 9 => 0xffff0000ffff0000ffff0000f0f0000000003333000033330000333300003333ffff0000ffff0000fcfc0000fcfc0000ffffffaaffaaffaaffffffaaffaaffaa000000ff00ff00ff000000ff00ff00ffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000ffffffffffff0000ffffffff
  | 1, 10 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaeeeeeeeeeeeeeeeeeeee0000eeee0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ffffff00ffffff00aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeefffffffffffffffff0f00000f0f00000f0f0c0c0f0f0c0c0f0f00000f0f00000
  | 1, 11 => 0xffffaaaa000000000000000000000000ffffcccccccccccc0000000000000000ffeeffeeffaaffaaffeeffeeffaaffaa00000000cccccccc00000000ccccccccffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffffaaaaffffaaaaeeeeaaaaeeeeaaaa00000000000000003333333333333333ffff0000ffff0000f0f0000000000000
  | 1, 12 => 0xffffeeeeffffeeee0000000000000000ffffffffcccccccc0000000000000000aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffffeeeeffffeeeeccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3
  | 1, 13 => 0x11111111555555551111111155555555ffff1111ffff1111ffff1111ffff11113333333333333333333300003333000000000f0f00000f0f00000f0f00000f0f0000ffff3333ffff0000ffff3333ffff11111111111111110000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 14 => 0x555500005555ffffffffffffffffff00ff00ff00ff00ff33ff33ff33ff33ffffaaaaffffaaaaffffaaaaaaaaaaaaffff0000ffff3333ffff0000ffff3333ffccff00ffccff00ffccff00ffccff00ff00ff00ff00ff00ffffffffff00ff00ffff0000fffff0f0ffff0000fffff0f000003333333333330000333333333333
  | 1, 15 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00000000ffffffff0f0f0f0fffffffffffaaffaaffaaffaaffffffffffffffffeeeeaaaaeeeeaaaa0000000000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaa0000eeee0000eeee0000eeee0000eeee
  | 2, 0 => 0xffffffffcccc0000ffffffffcccc0000aaaaaaaaaaaaaaaafafafafafafafafa003300ff003300ff003300ff003300ffeeeeeeeeeeeeeeeeeeeeeeee00000000ffccffccffccffccfffffffffffffffff0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f00000f0f0f0f0f0f00000f0f0f0f0ffff0000ffff0000ffff0f0fffff0f0f
  | 2, 1 => 0xeeeeaaaa00000000eeeeaaaa00000000fffffffffffff0f0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffff0000fcfc0000ffff0000fcfc0000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0f
  | 2, 2 => 0xeeeeeeee000000000000000000000000ffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaafefefefefefefefefefefefefefefefee0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000000f0f00000f0f0f0f0f0f0f0f0f0f
  | 2, 3 => 0xaaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffffffffccccccccccccccccccccccccffffeeeeaaaaaaaaffffeeeeaaaaaaaaeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0
  | 2, 4 => 0xffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffffff00000000ffffcccc00000000ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000cccccccccccccccccccccfcfcfcfcfcfcfcfffffaaaaffffaaaaffffaaaa00000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
  | 2, 5 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffeaeaffffeaeaffffeaeaffffeaeaff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff00000000000000001111111111111111ffffffffffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffffffffffcccccccccccccccc
  | 2, 6 => 0xccccccccffffffffccccccccffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffff00ff00ff00000000000000000000005555555555550000555555555555aaaaaaaaffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaacccc8888cccc8888
  | 2, 7 => 0xffccff00ffccff000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff00000000000000000000ff00ff00ff00ff00ff0fff0fff0fff0ff0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e011111111000000001111111100000000fffff0f0fffff0f0ffff0000ffff0000cccccccccccccccccccc8888cccc8888
  | 2, 8 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffccff00ff00ffffffccff00ff0000000000000000000f0f0f0f0f0f0f0fffffffff00000000f0f0000000000000ffffcccc00000000ffff0000000000000000ffff0000ffffffffffffffffffffffffffff00000000ffffffff0f0f0f0f
  | 2, 9 => 0xffffffffffffaaaaffffffffffffaaaa0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff000000000033003300ff00ff0033003300ff00ffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffffff0f00000000000000000
  | 2, 10 => 0xffffff00ff00ff00ff00ff00ff00ff000000ffff0000ffff0000ffff00000000fcfcfcfcccccccccfcfcfcfcccccccccffffff00ffccff00ffffff00ffccff000000ffffffffffff0000ffffffffffff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 2, 11 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0fffffffffffff0f0ffffffff00000000f0f0f0f0c0c0c0c0f0f0f0f000000000fcfc0000fcfc0000fcfc0000fcfc0000fffffffffffffffff0f0f0f00000000000005555ffffffff00005555ffffffffffffcccccccccccccccccccccccccccc
  | 2, 12 => 0xffff0000ffff0000000000000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff00005555000000000000555500000000ffffeeeeffffeeeeffff0000ffff0000ffffccccffffccccffff0000ffff0000
  | 2, 13 => 0x333333330000000033333333000000000f0f0f0f000000000f0f0f0f00000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000ffff0000ffff0000cccc0000cccc0000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffeeffaaffeeffaaffeeffaaffeeffaaffffffffffffffff0000ffff0000ffff
  | 2, 14 => 0xffffffffffffccccffffffffffffccccfffffffffffffffffffffffff0f0f0f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33330000333300003333000033330000ffffccccffffcccc0000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0
  | 2, 15 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffffff00000000cccccccc000000000f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000
  | 3, 0 => 0xffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000fcfcfcfcfcfcfcfcccccccccccccccccfffffffff0f00000fffffffff0f00000ffffc0c0ffffc0c0ffffc0c0ffffc0c0fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000ffffffffffffffffffffccccffffcccc
  | 3, 1 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffff0000f0f00000ffff0000f0f00000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0
  | 3, 2 => 0x30303030303030303030303030303030ffffffffffffffffffffffffccccccccfffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10070e0683c0060c0640401098018000f0207402005040642801098018101c0d80834006040642401080018300401044260060005c04160a801410040a04426006040102411080018000f020380200500034040c05801400080200414095000200e040081940a040180802006
  | 6, 0, 0 => 0x203604010b000c00040ac541e0800180029020a0021e0030004e030100420006000202e020b04c00c00040104c010f0018000802008022500306008020887820007000200e040089000c000681004230f0018000802008020011300042040e8042a0060406404010988000e0802050221e08001c000d02008181e0030003e080d81004016
  | 6, 0, 1 => 0x203604010d000c000781004010a8018000802038020004b0003e2102008021560001004010a8cc00c001901004010a80180008010043c1018b0001a04010044800600020081d0089000c001083408020080180021040103a010030005204010c03c0060007c1007020043cc00040100401000bd80008020b8021e003000102d020043c006
  | 6, 0, 2 => 0x6c0802008f000c0004010021e1d8018002d06810021e003000082b1d07820006000e408020087820c000401004011c0018101b02008021a0038003e0d02008021e60007c10040e8043cc080200c040109801c0004010dc3c10003060320200878200070007c6c08020043cc0004010021e00029800080d808023500302032140087820007
  | 6, 0, 3 => 0x10321d0087800c001081004151a0018000802038021e00300010020091c20006000a48c020087800c0004114040c05801800020087820440030000843010043c006000200e010f0d400c001081004012100180008021043a01003000100400878800060003c0802008fc00c000401c081e1a00180008020043c001f30003604010047a006
  | 6, 0, 4 => 0x203a010f0d400c00068c80802008018004f010042a1e0030001a0401078680060001c08010f0f000c00040103a1e1a00180008011383c100030009a0200878200060013010040100496c0802008224a08001c0049040100401003000100702004000960407036040100400e001080802151a8018100702004341e00380010040100490006
  | 6, 0, 5 => 0x2008022b84000c000401c360400801810070e010021e0038001a5601004160060002036170100400c00068100401000258000802074020004b0002e02008543c00600020aa020087800c00028100401000258000802150021e003000100401004a60060002036040100400c00290200801081458000802140021e0030001a02008786a006
  | 6, 0, 6 => 0xd810040087800c0002008021e081818005f0c808021e003000105e02008020060001408020087800c080e0a4041a0f001c100401808025d003800360d02008020060401004110988000e0004010041e081718000401004b6100030203202009282000700020b4070200400c0002008021e2c801800040e8043c3c00300010040100420586
  | 6, 0, 7 => 0x20ca04018080200700020c8020087820c000c80802630f0018001f24820080200b000100401004966260008408020b05400c000681004010f001800210b80802150030001a02009843c006
  | 7, 0, 0 => 0x200401098906a007000200802080d000627001303e0802008021370007c0802008e83c10700020e004010043c007000208a0401004de0070009c5204010043c0070002004011504c3c00700020dc020087820007000205204010044800700084da040100420007000200401360786a00700020080235840486a7001a4d00200878206770002004010a8786a0070002036660200802007
  | 7, 0, 1 => 0x200410120d06a007001e810040100420007000200401080d400627001303e0802008203470002008023c8400009700020080200878f00070002008023b84c3c007000200802009d800097000200802009d43c0070007c1004011d03c107000208a02009843c007000200802008780073700020042a0f04068007001c808020087820007000100471008787800700020080200890004b7
  | 7, 0, 2 => 0x1301004010042009700020cc02008a83c007001303e0801004203570002008010f040008270007c108102008021e70007c1004010c03c10710820080200868260080007c1004400043c10700020cc04010906800700020cc04010040062700020fe04010043c0070002004010f040fc00700020080200878fa007000200802009f02000700020080200878f6007000209e020084c3c007
  | 7, 0, 3 => 0x1004790f0407800700020080200854000970002004770f0406a00700020080245040006270001004010f1d87800700020cc02008906a0070014810040084048007000200489440406a007001303e08330100401700020080200a1c3c0070002008023587820867001a408023a078206770021408020884c3c00700131081f04010040170002008020f20c680070002064040100420007
  | 7, 0, 4 => 0x20080245078200070007c102902008021e700020080200879260070007c10040104c3c34700021240200878209170007c10040100520107001a408021807820677000202e020084c3c007000200401478411c0070002004010f20c6a00700020cc04011dc3c007000211a3202008020070002008020f0411800704010320200878004b80022c0802008407800700020cc040122510007
  | 7, 0, 5 => 0x1a4080200a40206770002004014b8786a00700020641701004200070002008024b0043c00700010040136078780070007c1004010043c4b70001004010a8787800700214cc04010443c0070007c10020084c3c3570002008020b04c3c0070001004012e8f00009700254d204010043c107000202e020f040680070021404110f0406a007000200494008a83c0070008408020084c78007
  | 7, 0, 6 => 0x2008023ba7c200070002008020604c3c007002103e08020083c34700020cc17010043c007002781004010043c0070002008020f274680070007c10020f0406835700010040109890780070002004790d0782000700020049c0f041360070008408021e8406800700020080200878009a70002008024c878680070002008024a0043c00700020041a0f040009870002004011504000097
  | 7, 0, 7 => 0x200e66020043c0070002004160f0406a007000100410120d078007000100401080f0006270008404011e8406a0070002004014c8786a00700020be04010043c007000200802008914c0070401032020084c000980002008023b84000097002941004010043c0070029010040128c3c107001994404010043c0070007c1066020083c347001a4080200840486770002142a00200420007
  | 7, 0, 8 => 0x8408020084c2a00700020080235878209870007c1066010043c3570002038020d04c3c00700008022a0f040780070007c10ab02008021e70002008020f0415400700020cc04010583c0070002008025484068007000200802008915000700084cc04010047a007002103e08010043c357000208a04010303c0070002008023c878ec00700020080200a0c00097000214e040100400097
  | 7, 0, 9 => 0x20080200ac0000970007c100401004260970007c10af020080210700020d0020084c3c0070019808020089078007000200401548406a00700010048944040780070002008021184c3c00700020040c0f0406a007000200802008415c0070021408020884000097000215a020084048917000080210120d478007000215804010043c007001303e0401004203c70007c1004158043c107
  | 7, 0, 10 => 0x7c10045c0043c1070002008025b8043c0070007c100401040680970002008020f17468007002d80802008543c00700020d0020f040680075a82008020887820008000208a040108c3c007000202e020084000097000216804012cc3c0070002008020f0d000b270001004010f041620070407008020884c3c00800020cc04010055200700020cc04010303c0070001004770f04078007
  | 7, 0, 11 => 0x2008280f040680070001004011d04c3c0070007c1002008406a0970002004010f1746a0070002008020f0417e0070007c08020084c3c3c7000217c04010043c0070002008020b04000097000200802008797a00700020080244041780070002004010f0d400b2700020080200aec2000700011740200840480070007c1004012e402107000203866010683c0071082038040100426008
  | 7, 0, 12 => 0x7c1004010043ca670002008023a04c3c0070005c04010f0407800700084100401005860070001004010f041840070002008020098c3c0070003408020084c3c00700020081d0084c3c007000200802008fc000970007c106602008020970001004014b8787800700020cc68010043c007003043e0802008021e7002103e08020080209700020cc040108c3c0070002008020087980007
  | 7, 0, 13 => 0x2008023c878200070001004014c8787800700020ac020602c20007001141a04010043c00700020cc04140043c0070032004010f0418e0070001004110f04000867000200802060400009700020080200b183c0070002050010f0406a00700010043a0f040680070003c100401004ba0070007c08020f040683c700020047915078200070002008020f0418a007003101004010043c007
  | 7, 0, 14 => 0x200401058419c0070002004740f0406a00700214100215078200070002004cd0087820007001980802008e83c0070002038020d040000970007ccc04010043c3c70002198a0020043c0070002008010f041960070032804010f04192007002103e04010043c3c700008023a0f0406a0070007c04010f0406a3c70401004110f080200080001004160f040780070002008021804c3c007
  | 7, 0, 15 => 0x2008023584c3c6a70007c08ba010043c107000210202008786a00700020040168878209170002004300f0406a0070002064810200802007000200802680400009700020d0020084000097000100401548407800700010040c0f0407800700020cc04011d03c0070002008020080164097000219e02008782000700034cc04010043c0070002102040107868007000217c17010043c007
  | 7, 1, 0 => 0x1a004010f040780070002004016c0782000700020520401078680070001004010f0f000b270007c10d702008021e700020080200b583c00700020080200879aa00700021a80200878200070002008024804068007001489808020042000700020042a0f2202000700070041a0f0407800700020cc04010c03c0070007c10d3020043c10700084104502008020070007c100401005a41e7
  | 7, 1, 1 => 0x20046b0f0406a6a700084101701004260070002004011507820007000100401098f1b800700020cc0401005200070002008020f0d0004b700021b604010043c0070002004130f0d06a00700020080200b683c007000200401480406a0070001004011d040000970007c080200840780970001004010f17478007000200802008400062700020080200841b2097000208a040100448007
  | 7, 1, 2 => 0x20080218040000970002008020087800df7002b57402008782091700084100401058260070014810040084c3c0070002008020084000de70002008dd140043c0070002004010f0d4004b700210100401004480070001050010f0407800700020cc04011ac3c6a70007c1004010043cc37001303e0802008021070002008023a0400009700034ac04010043c007000205202008786a007
  | 7, 1, 3 => 0x1004010f394780070001004010f041c8677000100401080f1c60070407032020084c3c00800020080200b883c00700020080245040480070007c1004013843c1070001004740f0407800700020cc020f0d06a0070014810040f0406800700020080200a4c48007000211a04010043c00700020080270078200070030498080200802007000214e04010043c0070002102040100400097
  | 7, 1, 4 => 0x1490808020043c0070001004300f040780070002004010f041d6007000200802098d0000970014810010f0406a007000215a04010043cb270002008020087960007040a40802008683c0080002008020087800ea75a820320200878200080001124020087820677000214081020043c00700020080200879d200700020080274078200070002008020087800e770002008020084c00e67
  | 7, 1, 5 => 0x20080200879de00700021dc04010043c00700020080200841da007000200401098d4000970007c104502008021e700020cc04158043c007000202e0200878200070002064020082c2000700020520401004000970007cf4080200802107001481066020043c00700020041a0f041d800700020080235840d40970002056010f0406a0070009d0219010043c0070020408020087878007
  | 7, 1, 6 => 0x1a004010f04000677000214004008404800700021ea04010043c00700021e80200878200070002004101a0d4000970001004130f0d078007000200802008793a007001483e08020042024700020ac047980420007003c8100400878200070001004014804078007003c404010f040780070007c10320200802107001a408020084c3c67700020080200841e0007002145204010043c007
  | 7, 1, 7 => 0x215a020084c3c91700021f204010043c0070000802130f0d4780070406404010f080200080009c320200840480070002008020f0d14c007000a40802008787a007001a408020f0406867700020cc04010d0000970002004010f0d5f0007003dc1004010043c007000a4080200878780070002008f6008782000700010046b0f040786a7000200802008787e007000200401152a420007
  | 7, 1, 8 => 0x83c101a0d478007001a4cc04010043c6770002008020f041fe00700118320200878200070001004010f041fc007003f4a408020043c0070001004014189078007001a404010f0406a67700020cc02008d40009700148100400840000970007c1004798043c1070002008020087800fc704010060200840000980001004010f0f0004b7002e804010f04000917003ec10fa010043c107
  | 7, 1, 9 => 0x1174020084c3c0070001004740f040006770002008010f0420a00700020080200c103c0070040ca40802004200070001005020f0407800700020081d008543c007000202e020b07820007000842e02008f4200070001005010f040780070019808020f0d0780070002200020087820007000200802388044800704010040109878009880021408021d07820007000215a020f04068917
  | 7, 1, 10 => 0x8408020b0f4200070001056010f0407800700020080200878010b700022140200878200070007c10560100416107000221204010043cb270001004110f042100070041c3202008782000700020ccad010043c9170019804010f0d4780070014808010f040780070007c100401004200970007c100401418021e700020d00200878200070007d3c0802008021e70007c1004010053e107
  | 7, 1, 11 => 0x101b0200802006001a4080200840ce0970002032f300878200070002008020f042200070002008023c840480070007c10a0020043c107000200802009d848007001301004013842000700008023a1507820007000100401098f00009700020080200c3c3c00700020080287078200070002004010f0421a0070001174020f0406800700010043a0f220200070002218020087820007
  | 7, 1, 12 => 0x1004010f0422800700020cc46010043c0070007c080200879063c70001004010f44c780070002036290200802007040705204010043c0080001004101a0f00009700084100401004d80070019808ba010043c0070013010040100426007000200802894443c0070001004011d07820007000841004010042a0070007c4e19010043c10700020080200a9800097002e804010f0406a007
  | 7, 1, 13 => 0x20080200c603c007001301002008406a00700020080200878011770001004010f298780070002008021807820007001980802008f0000970007c1004011c4021e700020080200854480070045808020087820007000215a0200841220970002008020f454680070002008020f30c680070000802101a8f000097000a4080200878006770013010040104068007000215a0200a7c20917
  | 7, 1, 14 => 0x2b404010f040789170002004010f0423800700020046b15078206a70001174020084000097003103e0802008021e70407008021d0782000800011740200a7c2000700020051b0f0406a0070002008020084e3400700020080301004200070002038021507820007001301066020080200700021ea68010043c0070013108080200802007000223204010043c0070002004010f30c6a007
  | 7, 1, 15 => 0x20080200c88200070002008023b84048007000224204010043c0070002008020084c66007000208a04010786800700020640401004260070002004010f4806a0070022c3e080200802107000203604010043c0070007c1004011e43c1070007c1004010043c76704010320200974000980001004010f47c780070002004011504048007000201a04010043c0070001004010f0423d1d7
  | 7, 2, 0 => 0x4980802008782000700210100401078680070007c1004010042a1e70003c100401004260070007c100401004ba097000208a02008786a00700020080200b0c00097138203202008400009800020080200c943c4b70001004011d2a4200070002009240087820007000200401080d64600700020640401040680070007c4208020080213700020080200a0c48007040a4080200878006a8
  | 7, 2, 1 => 0x1007020043c006000225a04010043c0070001004300887820007000206466020080200700020092c008782000700148981f04010021070007c1004010042624700020080281078200070001004010f0f0012b7004a81004010043c007000206402008406a007000100401948787800700020080200ca03c4b7002140802088404800700020080200c9c3c0070007c100401004d81e7
  | 7, 2, 2 => 0x130080200840780070002008020087a6400700020042a0f040006a70001004010f4c4780070002008020087a60007000202e0200840480070002032023c878200070002008f30f0406800700020dc0200840000970002008020087a5e007000215a023c8782091700020cc04014b83c007000215604010043c007000215a0200878ec9170401006020087820008002101002008786a007
  | 7, 2, 3 => 0x2008020087a7400700020cd39010043c00700021e6010f0406a00700020d0023a078200070007c1002008a83c107000215e04010042000700020cc040100670007000200e29020043c0070001004019b841b80070007c100401040483470002008020087a6c0070007c100401004206270001004010f30c7800700010053500878200070002008020087a680070002008010f04001337
  | 7, 2, 4 => 0x20082b35878200070007c1004011dc3c1070002008010f040013f7001483e0802004261e7000208a0401004000970007c106602008022470007c100401225101070002008029f078200070006404010f040013d700020093c0087820007002103e0802008022470002008024f840680070002008029d84c3c00700020cc04798043c0070007c100200840483570002008020b04048007
  | 7, 2, 5 => 0x1483e08020782034700020cc04010053e0070009c32020084c3c0070050410ad010043c107000004204010042a00600304981f040100401700020080206040480070002004014f8406a0070007c1004010043c8370002008020087a2600700020080200879f00070002140040084c3c00700020ac02058406800700020080235aa4206a7000208a5601004160070050008020087820007
  | 7, 2, 6 => 0x2008020f042886a7000100401a187820007040100401080027a0980009c32020f0406800700114080200878780070002038020d0404800700020d00200a402000700020ac6601004160070007d0a04010443c10700084100401004ba00700020080294040680970002140040f04068007003041004010043c0070021010040100400097040128402008400009800020ac170100420007
  | 7, 2, 7 => 0x7c1017010043c107000200802a387820007000c80802008407800700084100414004200070002008020089000b27001483e0833010021e7000200802008428c007000200401940406a0970007c1004010052e1e70002140010f0406a0070001004301d07820007000200802008795000700149081f04010021e7000228a040087820007001483e0800878203570002140320200420007
  | 7, 2, 8 => 0x8021e418d4780070009ccc19010043c007000215a023b8782091700210080200878780070001004011e84066007001301004010069c10700010054d0f042980070052c320200878200070002008010f042940070002008020087a9200700020cc04010065009700020d0020084048007000214066020043c0070401004010f040014880009c6419010042000700010041e418d078007
  | 7, 2, 9 => 0x22a804008782000700011e6010f04078007000200471008786a00700010046b1d078206a70009c04010f042a60070002004010f042a4007000001a04010043c0060002004010f042a29170002008020087aa00070000010040e8043c0060053c5204010043c0070007de408020043c1070007c1004010583c1070007008021d078200070007c4204010047a1070007c100401005321e7
  | 7, 2, 10 => 0x2008020087884007001483e080200420097000840802008543c0070001174023b878200070007c10040100552107a5820080200840000980007c1004010303c1070002004010f042ac00700021a60400878200070001174020087820007000103202008543c0070002008023c84c3c0070001004011d040480070007c080200840483c70002008023a24020007000200802aa80426007
  | 7, 2, 11 => 0x200802180404800700158040105840780070002008020087ab20070009c320200840000970007c101c010683c10700020080200d6020007000200957008782000700020080200878012b700020080200ca43c0070022c100401040680070001004014f8407800700021ae04010043c00700021400400840000970002008020f1d8680070002008023a04048007003f4a41f04010021e7
  | 7, 2, 12 => 0xae8200802008782000800020cc04011e43c00700130100401004200070007c1068010043c1070002008020087a620070008410040104c68007000200802ae04000097000100401418f0000970022c1002008406a00700020cc02ad8043c0070007c1004010043cb270040ca41f04010021070002004790f0406a007000100401ad0782067700021020401004480070002004010f1d86a007
  | 7, 2, 13 => 0x20080236078680070002008020087ac4007002b0080200878780070002008020a87868007000100401940407809700022c204010043c0070009d401900878200070028008010f0407800707822c004010042000800020055f0f0406a0070002008022e8d0000970022c106602008020070002064040157820007001483e0400878203c700022a81700878200070007c1004010043c5d7
  | 7, 2, 14 => 0x200802b507820007001303e0802009c21070002004012e8d40009700020080209890680070002008020084c00627000200969798043c00700084100401004004b70007c1004140043c1070002004770f040009170002004010f042d16770008410020084c6a0070002008020087acc00700596c804010043c1070006404010f042c60070002008028d878200070002008023880400097
  | 7, 2, 15 => 0x10043a0f040006a7
  | 8, 0, 0 => 0x2008020084c3c0035400010ad02008ee1e08002000000411408020087800e0002008021e080f0000980002004010f0406ac9004000105602008020b080020000802008021eb58400100004008d601150782000800020080200844200004c0001160020080210000260000802008d61e4404001000042040819010043c00804070080200878200033c8001004010043c1067002000080200803370f040010000401004010f0423c008
  | 8, 0, 1 => 0x2008020087821080040000802008443c101e0020001f348200802008782100013810320200878200080007c1004010043c0b08400000840401004010f001c0008020640401080900100004010056d0087820008001301004010043c100040001004010043c10a8802000080200802130f000970000002064040100420007002141004010683c10004000101c020080210000260014f04198080200878010000401004010f5b020008
  | 8, 0, 2 => 0x2901004010043c10004000100401006341e080020000802008021e085b8010001382008020084c3c008000003e080200802101238000008023cc021e08001c001c02008021e080f00100004198080200878006a800020049c00878203500400010661481004010f0020000802008021e085a00100004198080200acc3c0080002004010f0406a003540001004010043c10004f60001f0401004010f040690001082008020084048008
  | 8, 0, 3 => 0x52c1004010043c100040004e08010043c101a802000081901004010f04001000040100401b887820008000200802ad8043c1000400010040122402130f002000000415804010584000e000406404010f02c200080002008020087ae0100040003e08b201004010f04200021041580802008400100004198080200878de0080009c1004010782034004000981f04010040108002000000401004014f84000e000401004010f042de008
  | 8, 0, 4 => 0x4e19010043c100038001e0802008021e080020001f10820080200878210000401004010809000918000200802448782034004002ca0802008021e08002000000401004019404012e0004010046b00aa42000800020ac04010042024004000000850010021e08001c002704198080200878010000f8200819010043c10800000a41f04010021e083800100401004200035026000fb0f820080200878210000401004010f04066008
  | 8, 0, 5 => 0x1004010f04078c70040003e08020083c101a0020000802008021e083b0010000401004010f042880080001004010f040780035400010660200912010f0020001f0401004010f040490000200802110f040006780007c100401005461e0840001004015c8021e08002000850401004110f040010000001004010f20c780070002004890087820350040003e08023e804010f0420001f04010040109878010270401004010f04000679
  | 8, 0, 6 => 0x200802180043c1000400010040100420241a802000080224804010f040010000401004011507820008000841004010047a100040010a08020080210120020000802008021e08390010000f820cc04010043c008000200802008404974004000106602008021e53002000840f820080200878010000f82004010f0406a0080009c100401004200004c0001004010043c10005ce000085a19808020087801000000200802388043c007
  | 8, 0, 7 => 0x2008020084c3c34004000002104010040109801c0069040100401098780100004008021e080d5360080009c080200878203c004000008b04010040108001c001f0401004010f04123000040100489008400009800020080200840483c004000000802008f21e08001c000802008021e0858c010000f820ac04010043c1080002008020f0406975004000000802008021e3b001c0008b001004010f0400100002008d6011d07820008
  | 8, 0, 8 => 0x2004010f02c2035004000101c02008d61e08002000080205c04010f040010000002008020084c48007428841004010043c10004800d208020083c101a002000000401004013607800e000200912010f040780080002008020f02c2034004000100401004261e61802000000401004010a87800e000f82008020084000098000200401478782035004000000802008025d00025d0a080206404010f04001200bb02008020087820008
  | 8, 0, 9 => 0x7c1004010043c101ac0001004010043c105e0020001f02008021e080f00100004198080200878680080002008020087820d90040001004010043c106480200000040100410120d000e0000020080200840006270007d0a0802008021e084000d2083301004010f002000080c808021e08001230000401004300f040006780002004010f0406835004000106602008021e058020000856810040108090010003482004010f0406a008
  | 8, 0, 10 => 0x7c1004010043c88084000117802008021e08002000000419808020089000e0000020080244a20200070007c1004010043c3d08400000080100420241a801c000802008023a0f040010000f820080200878203c800000981f040100401083802ee0802008021e0800201004010043c0b08000cf2004a82008020087820008138200802008443c10004800100401554021e080020000004008022a0f04000e0004010046b0084048008
  | 8, 0, 11 => 0x10a04010443c100038001004010043c1063802000080200af6010f040010003482008020084000098000203804010683c10004000100401270021e080020000802064041e080d001000045e80802008782000800020080200840480033c0001004010782034005e600021040100401098780100000020080200879060070001004010f04078008ec00010450200802130f0020000802064040109878010000002008023b87820007
  | 8, 0, 12 => 0x1017010043c1000380010453301004010f0020001f042b40802008782100004010041e080d2fa00800084100200878203500400010660206404010f0020000802008021ebe0400100000020080200a5c3c007000200802008682024004000100434008021e08002000080c808021e080d40100004010040108092de008000003e080200802130f3800103202064040108002000080200802101a000130001082008020f04068008
  | 8, 0, 13 => 0x1303e0802008021e084000002102008023d08001c00000401004014c87800e0002008021e080d07800804010320200878200033c8001004010043d7e080020001f0401004010f538210000401004010f042a60080007c1004011ac021e084000d204010043c101e00200004010043c0b080f00100010820cc04010043c008000003e08020083c101a380010040107820241a0020000802008021e08000c500004010046b0f040006a8
  | 8, 0, 14 => 0x1004010055210003800000802008181e08001c00080200802130f0012300004008021e080d51c00800020ac0401004261e00400000040100420241e001c00083681004010f040010000401004019404048008000200802bf8043c10004000100401005a21e08002000000f820cc04010043ce00041980802008784800800001081f0401004010f3800001f04008021e080d5c0008010043c10120d4010000002008020b07820007
  | 8, 0, 15 => 0x2004010f0406a0048c000118102008021e08002000085001032010f040010000415804010f0406a0080007c100401004341e084001481f0401004010f0420000004070041a0f04000e0010820080200840000980002008020f040680048c0208c04010043c100019e40008c001004010f040010000415808020f04068008000208a5602008021e00400010040c8080210000260420802008021a0f040012000f82008020087820678
  | 8, 1, 0 => 0x2008020084420240040000008020a0021e08001c1004010043c100019d232004282008020084c3c008000230604010043c100040004204010043c101e002000ad022e804010f04001000040700802088782000800010320200878203c004000106602008021e00246000000f82008020084012e0000020080200878ba00700020ac6602008021e004000000834008021e08001c00080200b04010f040010000002008020087800b27
  | 8, 1, 1 => 0x1004010f040794c004000d20802008021e0819e00008020083c101a0d40100004070080200840480080002004010f0406a00b3c003080802008021e08002000080200802130f0f0010000001004011d07820007002141004010782034004000001f02008021e080f1c0004010043c10120f0010000401004010f040011d8001a4080200878200033c0003e080200803280f042000080200802130f0d401000b287c1004010043c108
  | 8, 1, 2 => 0x2004010f0406a3c004000106602008021e1a802000000420408020087800f4b0401004010f04000919000001004010c03c100038001004010051e1e080020000856808021e080012300042820cc04010043c0080002008020f0f4203400400010040100420004882600008020083c101a0f0010004282004010f0406a00800020ac0401004200004c000000802008e81e08001c10040c808021e0800013200040100401c287820008
  | 8, 1, 3 => 0x215a0401004261e00400010040100427110f002000080200802130a8780100004198080200879100080001004010f040780048c000118702008021e080020005602008021e080f0010000401004010f0400186800020cc04010043c3d00400010020087910101a802000ca04008021e080d40102104010040108878200090007c1004010043c1004c000106602008021e1e00200008010043c3d080d4010000200a9a010f04078008
  | 8, 1, 4 => 0x200802008406a0004c000000802008021e0012dc00000400802130f0d400e006401004010f0407800800214100401004200004c00010ad020083c101a002000b604010040109878010000206404010f0400067800000102902008021e0038001004011ac02130f00200008022e804010f0400100000020080235878206a70007c100401004221e084000000802008261e1a001c42080e01004010f0400120000020080200a4020007
  | 8, 1, 5 => 0x200802008782000bcc000106602008d6010f0020008502008021e080f00100004008d6010f0406a008000001066020083c34003800100401004261e0019e00008b201004010f04001000041995a04010043c0080002004010d078200048c00000080107820341a801c00080200802101e0001300004010040108090006a8000215a02008782035004000118802008021e080020000802008d61e080d0010000f8203804010043c108
  | 8, 1, 6 => 0x2008020f040696e00400010020087821681a80200004010043c3d080f0010000401004010d04c3c008000200802008404800314003120802008021e08002000000401056010f04000e0000020cc02008786a00700000a408020043c1000380010ad02008021e082460000802008f21e080012300004010041e080d000678003ec1004010043c1000400008020087820351e0020000802008021e3b001230082b01004010887820009
  | 8, 1, 7 => 0x1004019b878203c004000000802008203400025c0004010043c108f0f0010000401004019284c3c008000215a0401004200004c0004e08020080210120020000802008021e085f401000042b4080200a7c2000800020cc04010043c0033c00010047d008021e08002000080e06404010f04001000040100401ad0782000800020080200878200043400008020087910101e002000000401004010980012e0004008021e080d400678
  | 8, 1, 8 => 0x841017010043c10004000080200878203c6e00200069041a004010f040010000401004010f040018c8000200802c58043c10004000000801004203500025c00000200802130f0f000e0004010056d008400009800020cc0401004341e0040003e0802008021e081aa001410401004010f0400100004010040109ca03c00800020098a010043c10004000104602008021e080020000801004341e080d40100004010046b0084000098
  | 8, 1, 9 => 0x4010f0406a3c003800100200ca03c101a802000210401004160f0400100004010040108000ce09800010046b00878203c00400011093301004010f002001070401004010f0400100004010054d00878200080000008020f040683c003800000802008021e53001c00080200a501e080d0010005681004010f04078008006341004010043c10004000006902008021e0819dc00000419808020080012e000401004890084048008
  | 8, 1, 10 => 0x20080200844261e0040001004011e4021e0800200008020083c101a0001300004320080200878200080001004010f040780033c000118e02008021e080020000802008021e0800131000040100401099843c0080007c4e0802008021e084000d20802008e81e080020000802008021a08000130000401004010f04000e6800000cc04010043c3c0038003e0802008021012002000083301004019407801000000215a020087820917
  | 8, 1, 11 => 0x6401004010043c100040016a0802008021e080020000f0401004010800013000000100401080f00009700020080200ca0200004c0001004010043c10ba002000080e0100401098780100004198080200878000980063c1004010043c100040000802008683c101e0020001f04010048900878210002907c1004008782000800020080289004261e0040001004010043c100059e00008010043c101a800130000001174020087820007
  | 8, 1, 12 => 0x2141004011ac3c1000400010040100420241a0020000802008021e418f0010000200803280f04078008000203802008782035004000113902008021e08002000ca0401004010f040010003482008020084048008000001004010043cc30038004e080c808021e0800200008330100401088780100000130100401004200070002038040107820340040001002008443c101a802000083301004010f0016500034820080200a4020008
  | 8, 1, 13 => 0x20386602008021e0040001004010042024c9002001910401004010f040010000415808020607820008
  | 9, 0, 0 => 0x13820080200878200080401004010f040006a8040700802008782000804010040108878200080401004010f040000980001004010f04078007040100401940782000800020080200840000970401004010d078200080401004010f0400067800020cc04010043c0070002004010f0406a00704010046b00878200080002008020f04068007042b4080200878200080002008020084c3c007
  | 9, 0, 1 => 0x401004010f0f4200080401004010f040780080401004010f0406a00842820080200878200080401004010f0400091804158080200878200080007c1004010043c1070401004010f040480081082008020087820008040103202008782000800020080200840480070401004010f0406800834820080200878200080401004010f02c200080f820080200878200080401004890087820008
  | 9, 0, 2 => 0x401004010f22020008
  | 10, 0, 0 => 0x2008020087820007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffcd7ffc03fc0000007f800000000000000000000000000ffffccacd4000000000fff0000ffff000003ffffc000000007f8ffff0000000000000000000000ff00fff003ffc03fcf0fc0f8000000ff0fe3fc3f3c3fffffffff00000000000000000
  | 0, 1 => 0xff00007f8fffffffffc0000000000000000ffccfffcd7ffc03fc000000000fffffcefdc000000000fc000000000f00f03fc3f303000000000f0f0000003c33cc00000000000000000000000000000000007f800000000000000000ff0000000fffffffffc0000000
  | 0, 2 => 0xffff000003c33cc00f000000000000ff0fe3c03c303000000000fcfcfcefdc0000000000000000fff0ffff03fffcfff00e38e7fefcfcfcefdff3befbb000000000fff0ffff1bfffcffff000000000000ff0fe0000000000e38e786ccccccacd732b2aaa
  | 0, 3 => 0xfffffffffffffffff0000007f8f0f0f0cf1bc33cf33000000000fffcffffdfffc03fcf0ffff800ffffff0fe3fffffc30000007f8fffffcefdfc33cf3300fc000000000000003fc3f000000000000ffff0000000000000ff0000000ffffffffffc33cf03
  | 0, 4 => 0xfffff0000ffffffffffffffc00000000000fffcfffcd7ffc03fc0000007f8f0f0f0cf1bc33cf33ffffff8070f0f0f30e43cc30cc00fc0e0000000fc0fc3fc3f3830000007f800000000000000000ff00007f8ffffffffffc33cf33000000000f0f0f00f03c33cf03
  | 0, 5 => 0x7f800000000000000000000000000ff00fff003ffc03fc000000000ffffffffdfffc03fc0000000000000fc0fc3c03c303000000000ff00ffff03fffc3ff00fff00000000000003fc3f000000000000ffffccacd40000000000000000fff0ffff1bffc03fc
  | 0, 6 => 0xf003f07ff0000ff0fe003c0c3c000000000ffffffffffffc03fcff000ffff0000fffffc00003ff0f03f07ffffff00f01c03c0c3c00ffff80700000000003cc30cc0000007f8fffff0cf1bc33cf3300fff00000000fffffc00003fffffc0f8000000ff0fe3fc3f3c3
  | 0, 7 => 0xccccccacd4000000000000000000000000000000000000000000f0f0f0cf18000000000fffffff0000000003ffffffffffffffff0003000020003fc03ff00000000000ff0fe0000000000ffffffffffffffffc00000000000007f8fcfcfcefdc0000000
  | 0, 8 => 0xff000f807f0f00f30e7c33ccccfffff0000ffff000003ffffc0000fffe7fefffffcefdffffffbbfffff00000000ffffffffffc00000000000ffff0000000000000fffffffff0303031023fffffff0000007f8fffcffffdffffcffffffffffff0000000328003fc03
  | 0, 9 => 0xe380000ffff000003f3bec000ffc007ff000000f01ffc3f03c00000ffffffff00000000003ff0000007f8fffffffffffffffff00e38e7fe00000000000000000000000000f0f0f0cf1bc33cf030000007f8ffffffffffc33cf330000007f8fcfcfcefdfc33cf33
  | 0, 10 => 0xf03f00070f0ff03f07c0fc30f00fff07f8fffff0cf1bfffff3300fff0000ffff000003ffffc00000000000ff00fff003ffc03fcffffff80700000310203cc30cc000000000fffffffffffffffff0000007f800000000000000000000000000ffccfffcd7ffc03fc
  | 0, 11 => 0xfff0000fffffcefdfffffc000000007f8ffffccacd4000000000e38e7feccccccacd732b2aaaf0fc0f800ffff00f01c03c0c3c00ffff807f0f0f0cf183cc30cc0000007f8ffffffffdffffcffffffffffff0000031023fffffff0000007f80f0f0f30e43cc30cc
  | 0, 12 => 0xff00000000000000000000000000fffe786ffffccacd7ffffeaa00e38e7feffffccacd732b2aaaff000ffffffff000003ffffc0000e380000fcfcfcefdff3bec00ffffff8070000000000000000000e380000fcfc000003f3bec00ff00000000000000003fffffff
  | 0, 13 => 0x780f0f0c08c13c33ce22000000000ffff0000000000000000000000fffff0cf18000000000e38e786fcfcfcefdf32b2aaafffffffff0000ff0fe3fc3f3c3f0fc0f80000000000000000000ffffffffffffffffffc000000000fff0000ffff0000000000000
  | 0, 14 => 0xf0fc0f8000000000003fc3f00000fffe786ccccccacd732b2aaa00fffe7fefcfcfcefdff3befbbf0fc0f8000000ff0fe0000000000e38e78600000000000000000ff0000000fffffffffc00003ff00ff8e786ccccccacd7febfaaa000000780ffffccacd7c33ce22
  | 0, 15 => 0xfffe786fffffcefdfffffeaaff00007f80000fffffc0000333ff1c7187903033353280c411550000007f8f0f0f0cf1bfffffff000000000ccccccacd400000000000007f8ffffffffffc33cf33f0ffff8000000ff0fe3fc3f3c300e3fe7ffccccccacd733f2ebe
  | 1, 0 => 0xff0001ff9f0f0f3df3bc33cf77fffc0f80000000000000000000fffc0f800fffffffffffc3f3c300e38e786fffffffffffffffff00fffffffccccccacd7fffffff0000000000000000000000000000e38e786ffffccacd732b2aaa000000000fff0ffff1bfffcfff
  | 1, 1 => 0xff000fffff0f0ffffffc33cfff0000007f80000f0cf18000033300e38e7fefffffcefdff3befbb0f03f07ffffff00f01c0000000ffffff807fffffffffffffffffffffff8070000ff0fe3fc3f3c3f0fc0fff8f0f0ffcffbff3fff30000000000000f00f03c03c303
  | 1, 2 => 0xe38e786ccccfcafd7f2bebab00ff8e7fefcfcfcefdfffbffbb00ffffffffffffffffffffffff00fffe786ccccccacd7febfaaa00fffe786cfcfccacd73ef3aaafffffffffffff000000000000000fff0000000000000000000000000007f8f0f0f0cf180000000
  | 1, 3 => 0x7f8f0f0000003c33cc0000e38e786ffffffffff32b2aaa00e3fe786ffffccacd733f2eaafffc0ffff0000fffffffc3f3fff0000f8000000ff0fe000003c300e38e7860000000000000000000e38e786fcfcccacd7f3beeaaf0ffff80000000000000000000
  | 1, 4 => 0xfffe7feffffccacd7ffffeaaff00018790000335328000015500fffffffffffffffffffffffff0fc0f800fffffffffffffffff0000000000000ff0fe3fc3f3c3ff0000000ffffccacd400000000000007f8ffffffff1bfffcfff000000000fffffff003ffc03fc
  | 1, 5 => 0x7f8fffff0cf1bfffff33ffffff80700000f00e03c030c0fffffffffffff000003ffffc0000fffffffffffccacd7fffffff000000000fffffffffc00000000f03f07ffffff00000003c0c000000007f80000f00f03c03c30300fffe0060f0f0c20c43cc3088
  | 1, 6 => 0xff8e786fcfcccacd7ffbfeaaffe38e7fefffffffffff3befbbffffff800fffffffffffffffc3f0fffff86ffffffaff7fffffeb00fc0e0000000cc0cc3fc3f28200fffe7860000000000000000000fffffff0000fffffffffffffff1c718013333335328cd4d555
  | 1, 7 => 0x3f07f8ffff00c01803c0c3000e38e786ffffccacd7f3beeaaff00018793333335328cd4d5550f03f00070f0f00300400c000c0000007f8f0f0ffffffc33cfffff0000000ffff00000000000000000007f8f0f0ffcffbff3fff3000000000ff00ffffe3ffff3ff
  | 1, 8 => 0xfff00000000000003ffffc0000e38e7fe0000fc0fc3f03e3830003f07ffffff00f01c03c0c3c00fffe786fffffffffffffffffff1c7180103030310200c4104400fffffff0000000003ffffc0000e38e7fefffffffffffffffffff000180100000310200000044
  | 1, 9 => 0xfff0000ffff000003fc3f000ff000f80700000f30e400000cc00fff0000f0f0000003ff3fc0000e38e786fffffffcd7fff2bfefffffffff0000000ffc003fc03ff000fffffffffffffc00003ffff00000000000fffffc000000000fffffffffff000003fffffff
  | 1, 10 => 0xe38e786ffffccacd7ffffeaa00e38e7fefcfc000003f3bec0000fffff87ccccccacd73ef3aee00fff0000ffff000003c33cc00000000000fffffff003ffffffc00e38e786fcfcfcefdff3befbbfffffffff0000000003fc3f00000fc000000000000003fc3f000
  | 1, 11 => 0x7f80000000000000000000e38e786fffcffffdffff2bfe0000007f80000000003c33cf3300fc0e000ffffccacd7fc3f28200fffe786fcfcccacd7f3beeaa0000000000f0f0f30e43cc30cc00fff000000000000000000000
  | 1, 12 => 0xfffe7fe00000000000000000ff00007f80000000000000000000e38e7feccccccacd7f3befbb0000000000000000003fffffff0000007f80000000003c33cf3300fffe7fef0f0f0cf1bc33cf330000000000000ff0fe3fc3f3c3f0ffff8070000ff0fe3fcff3cf
  | 1, 13 => 0xff1c718790303031020cd4d555fffff1801ffff031023ffffc44ffffff8070f0f0000003cc30000f00007ff000000f01c000003cfffffffff0000fffffc3cc33ffff1c718010000000000000000000e38e786ccccffffff32b2bfff0fc0f8000000ff0fe3fc3f3c3
  | 1, 14 => 0xff0001879fffffffffffffffff000000000ff0ffff0e7ffc33fc00fffe786ffffccacd732b2aaa00ffff807ffff000003ffffccc000000000fff0fff003fffcffc000000000ffffffffffffc03fc00ffff800ffff000003fffffc3ffffff80700000f30e43cc30cc
  | 1, 15 => 0xf00007f8ffff00f01c0300c3000fffffffffff00f01ffffffff00e38e786fffffffffffffffff00e38e7860000000000000000000fff0000fffffffffffffffff000000000ffff000003ffffc0000ff8e786ffffccacd7febfaaa00000e7fe0000fcefdc00003bb
  | 2, 0 => 0xff0000000ffffffffffc33cc0000e38e786ccccffaff7febfbebfffffffff000f000ffc000300300e38e7fefcfcfcefdc00000000000007f8ffffffffffffffffff0ffff8000000ff0fe3fffffc300fc0f8000000000003fc3f3c300fff0000ffff00f01fffffc3c
  | 2, 1 => 0xfcfcccacd40000000ffffff8000000ff0fe3fc3f3c3ff000ffff0000fffffffffffff00fff0000ffff000003fffffffff00018790000000000000000000fc00000ffff000003ff3fc00fffffffffffffccacd7ffffeaa0003f07ff000000000003c0c3c
  | 2, 2 => 0xff0000000ffffff0fe0000000000e38e7fefcfcccecdf33b2eba00fffffff0000000003fc3f3c300fffe786ccccccacd7ffffeaaf0ff8fffefcfcffefffffbfffb00e00e0000000fc0fc3f03e3830f00007ffffff00f01c03c0c3c
  | 2, 3 => 0xff8ff86ccccccacd7febfbebfffffffff0000000003fffffff00fffffff00000000000000000ff000ffff0000ff0fe000003c3fffc0f8000000fffffffc3f3c3ff00007f8f0f0f0cf1bc33cf3300e38e786fffffcefdf32b2aaa00e00e000fcfcfcefdff03e383
  | 2, 4 => 0xfffe7860000cc0cc3fc3f282ff0000000fffff0cf180000000ffffffffffcfcfcefdff3befbb000000000ff00ffffffffc03ff0000007f80000f0cf1800003330000007f8fffff0ff1fc3fcf3f00fffe786ffffccacd4000000000e38e7feccccfcefdf32b2bbb
  | 2, 5 => 0xe38e786cfcfcfbcf73ef3aeef0fc0f8000000cc0cc3fc3f28200fffe786fffffcafd7fffffab000000000ff00fff003fffffff00fffffff00000000000000000ff1c71801fffffffffffffffff00ffffffffcfcfcefdffffffffffffffffff0f0f0cf1bc33cf33
  | 2, 6 => 0xffffffff0f0f0cf1bfffffff00e38ffffccccccacd732b2bffff0000000f0f0ffcff8000000000e38e786ccccccacd732b2aaa00000000000000000000000000ff1c718790000335328cd4d55500fffffffccccccacd732b2aaa00fffe786f0f0c08c13c33ce22
  | 2, 7 => 0xf0fc0f8000000ff0fe3ffffffffffff000000000000000000000000000000fffffff01fffc0ffcf0e00e0000000ff0fe3f03e383ff000000003030310200000000f0ffff800ffff000003ffffc000000007f8f0f0c08c13c33ce22
  | 2, 8 => 0xf0fc0f8000000fffffffc3f3ffffffff8070f0f0f30e40000000000000000ffffffff1bffc03fc000000000ffff00f01c03c0c3cff000000000000000000000000000000000ffff0000000000000ff000fffffffffffffffffffffff0000000fffffffffc03c0c3c
  | 2, 9 => 0xfffffe786ffffffffffffffeaa000000000f0f0f0cf1bc33cf33f0fffffff0000ff0fe3fffffff00fc0f8000000000003fc3f3c3fffff0000fffffffffc0000000fffffffff000f0000e4003fc0300e38e786ccccccacd7fffffffffffff80000000000000000000
  | 2, 10 => 0xff00fff003ffc03fcff000ffff0000fffffc0000000f000007f8f0f0ffcffbc33cf33000000000fffffff003fffcffcfffffffff0000fffffffffffffff000fffffffffffffc03c0fff0000000000000fffffc00003ff00e38e786ffffccfcdf33f2ebe
  | 2, 11 => 0xf0000f8000000ff0fe000003c30000000000000f00f03c03c303ffffff800fffffffffc0000000f000000000000ff0fe0000000000fc00000f0f0000003ff3fc00fffffffff0000ff0fe00000000fffffffff000033532bfffffff0000007f8f0f0f0cf1bc33cf33
  | 2, 12 => 0xff000ffff0000000000000000000fffe7feccccccacd732b2aaaff0000000fffffffffffffffff000000000fffffffffc000000000000ffff000000000000003ffff00000000000335328000000000fffe7feffff000003ffffc0000fff07f8ffff000003ffffc00
  | 2, 13 => 0xff00000000f0f0f30e400000000f0000000ffff00f01c0000000f0fc0fff80000ff0fe3fc3f3c3ffffffffff0f0f0cf18000000000fff0000f0f0000003c33cc00fffc0f8070000ff3fe7fc3f3cf00e38e786fffcfffcd7fffeffefffffffff0000fffffc00003ff
  | 2, 14 => 0xfffff07f8fffffffffffffff33ffffffffffffffffffffc3f3c30000007f8f0f000c0180300c3000fff00000f0f0000003cc300000fff07f800000000000000000f0fc0f800f0f0ff0fe3ff3ffc300fff07f8f0f0f0cf1bc33cf33fffffffff0000f00f03c03c303
  | 2, 15 => 0xffffffffff0f0ffcffbff3fff3ff0000000f0f0f0cf1800000000003f0000ffff00000003c0c00ffffffffff0f0000003c33cc0000fc007f8f0f0f0cf1bff3ff33f0ffffff8ffffffcffbffffff30f03f07ff00000000000000000f0fff0000ffffff0fe3ffffc00
  | 3, 0 => 0xfff0000fffff0cf1bffffc0000000000000000000000000000f0fc0fff8f0f0f0cf1bc33cf33fffc00000fffffffffffc3f00000fff0000fffff00f03fffff03f00000000f0f0ffcff80000000f00000000ffffff0fe00000000ffffffffffffff0cf1bfffff33
  | 3, 1 => 0xff0000000ffffffffffc03c303f0fc0f800ffffff0fe3fc3f3c3fffc0fff8ffffffffffff3fff3f0fc0fff800000000000000000f0fc0f800f0f0ffcffbfc3f3c300fc00000ffff000003fc3f000fffffffffffffffffffffffc00fffffffffffffff0fe3fffffc3
  | 3, 2 => 0xf0fc0f80000000f00e03c030c0fffffffffffffffffffc33cf33fffc0f800fffffffffc0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdddb6d517fffffffdf7ffd73fcfffffffffaaaaaafa9eabe8fffbb9248444fffffdeffd541700088fff0220ffff550563ffffc00aab6d2ff8fffff5cf7bd73ff33444925113ff00fff003ffc03fcf0fc0f8885555ff0fe3fc3f3c3fffffffffaaaaaafa9eabe8fff
  | 0, 1 => 0xffb6daffcffffffffffd73ff3377cb2d557ffecfffedfffd23fcbb9248444fffffdeffd5417000a0fc028885555f50f63fc3f303002490220f0f0500503c33cc00dddb6d517aaaaaaf896abc03fc222492ff8a0a0a0ca1a8328f33ff9248444fffffffffd5417000
  | 0, 2 => 0x88b6d0220ffff550563d73fc00f0b40a8885555ff0fe3d43f303338208444fcfcfcefdd5016000646db7bbbfff0ffff03fffcfff33e79effefcfcfcefdff3befbb666db7ffbfff0ffff1bfffcffff090080005555ff0fe1541700011e38e786ccccccacd732b2aaa
  | 0, 3 => 0x55555505615417000222492ff8f0f0f0cf1bc33cf3377cb2d557fffcffffdfffd63fcf8ffffaa8ffffff0fe3fffffc3bbb6daffcfffffdefffd73ff3380fc000005555550563fc3f000889240000ffff5505615417000ffb6daeecffffffffffd73ff03
  | 0, 4 => 0xfffff8664ffffffffffffffc0055cb2d517fffcfffdd7ffd63fcbbb6daffcfafaf8ef9fc33cf33dddb6d0070f0f0f30e43cc30ccb0fc0e8885555fd0fe3fc3f38333a69affca8a8a8ea9e8328f33ffb6daffcffffffffffd73ff33202492aa8f0f0f00f03c33cf03
  | 0, 5 => 0xbbb6daffcaaaaa8ea9e8328f33dddb6d517ffaafff897ffc03fcffdb6d557ffffffffffffd73fcb0b40a8885555fd0fe3d43f303646d2799bff50ffff03fffc3ff88fff0220ffff550563ffffc00999248404ffffddadf55417000664925553fff0ffff1bffd43fc
  | 0, 6 => 0xf091b83335555ff0fe157d7c3c55cb2d517ffddfffdf7ffd73fc77000fddf0000aafa9c00003ff0f03f0777aaaa00f01c03c0c3c004925003000000000028c00ccaab6d2ff8fffff5cf7bd73ff3388fff0220aaaa000002abe8c00fffe4fcccfffffffffffc3f3c3
  | 0, 7 => 0x338208444ecececeedd101200077cb2d557aaa8aafa9eabc03fc220000440f0f0f0cf194014000006db7bbb0000000002abe8fff8834d2aa800030000200029c03ff9248444fffffffffd5417000006db7bbb5555550563fffffff33a69affcfcfcfcefdfd33ef33
  | 0, 8 => 0x55249d227f0f05a3587c33ccccfffff8664ffffffffffffffc00bbfffeffefffffdeffffffffbb776db86640000aafa9eabe8c00bb9248444fffffdeffd5417000cc7df7bbb0303031022afe9fff77efbfffffffcffffdffffefff222492ae800000002080028c03
  | 0, 9 => 0x88f7d0220ffff550563f7bfc0087fc00557555555f57ffc3f03c88924799bffff55056154173ff222492ff8f5f5f5cf7bd73ff3333e79effea8a8a8ea9ea3a8fbb222492ee8f0f0f0cf1bc33cf0333a69affcfdfdfdefffd73ff33bbb6daffcfefefcefdfd33ef33
  | 0, 10 => 0x2d276288f5a5af03f07c0fc30faafff2ff8fffff5cf7bfffff33bbfff8664fffffdefffffffc0077cb2d557ffa8fffa9fffc03fc444925003000002100028c00cc444925113ff55fff563ffd73fc666db7ffbaaa0aafa1aabe8fffdddb6d517ffeefffcd7ffd23fc
  | 0, 11 => 0xbbfff8664fffffdefffffffc00bbb6daffcfffffdefffd73ff3333e79effeecececeedfb3bafbbf0fc0f8880000aa0a82a8283c3224925443f0f0f0cf1968d40ccffffffffffffffffffffffffff446db7bbb0000021002abe8fff222492ff8a5a5a5ca7a972bf33
  | 0, 12 => 0xff9248444aaaaaafa9c000000099fffe7a6ffffddadf7ffffeaabbf7deffefffffdeffff7bffbb77000fddf5555fffffd54173ff33e798664fcfcfcefdff3bec00dddb6d0070a0a0a308428c00cc00e790220fcfc540543f3bec00ff9248444aaaaaafa9c0000000
  | 0, 13 => 0x24927a0f0f0d08d13c33ce2288b6d0220ffff550563d73fc00aa9240440fffff5cf79541700033e38e7c6fcfcfcefdf72b6aaafffffffffffffffffffffffffff0fc0f8880000aa0a82a8283c3ffffffffffffffffffffffffff88fff0220ffff550563ffffc00
  | 0, 14 => 0xf0fc0f8885555ff0fe3fc3f3c399fffe7a6eeeeccacd7bbfaeaabbfffeffefefefcefdffbfefbbf0fc0f8885555ff0fe3fc3f3c333e38e7c6a8a8a8ea9e22a0aaaff9248444fffffffffd541700091ff8e786ddddddadf7febfaaa99b6da7a4ffffddadf7d73fe22
  | 0, 15 => 0xbbfffe7e6fffffdefffffffeaa77000addc0000aafa9c0000333ee186185903032352280c41155222492ff8f0f0f0cf1bc33cf33999248404eeeeccacd51012000222492ff8f5f5f5cf7bd73ff33f8ffffaa8ffffff0fe3fffffc311e3be7b7ccccccacd733f2ebe
  | 1, 0 => 0x662493ff9f0f0f2df1bc33cf77fffe4fcccaaaaaafa9ea8283c3fffe4fcccfffffffffffc3f3c311e38e786ddddddadf776b7aaa11efbffbfccccccacd7bbfafff664925553aaa0aafa1aabc03fc99f3ce786ffffddadf776b7aaa444925113ff50fff503ffd43fc
  | 1, 1 => 0x77249fffff0f0faff9fc33cfff220002dd80000a0ca180000333bbf7deffefffffdeffff7bffbb0f03f0777aaaa00f01c03c0c3cdddb6d0075f5f5f35e57cd70ccfdff6f88f5f5fff3fe7fcff3cff2fc9fff8f5f5ffcffbff3fff32024028885050f00f03c03c303
  | 1, 2 => 0x31e78ef8edcdcfcafd7f2bebabb3ff9effefdfdfdefffffbffbb006db7bbb5555550563fffffff99fffe7a6ffffddadf7ffffeaa99fbee786cfcfcdacf73ef3aaaffffffffffffffffffffffffff88fff0220aaaa000002abe8c00222492ff8f0f0f0cf1bc33cf33
  | 1, 3 => 0x222492ff8f0f0f0cf1bc33cf3311e38e786ddddddadf776b7aaa19e3fe7a6eeeeccacd733f2eaaf7fc0fddf5555fffffffc3f3ff70000f8880000aa0a8000003c399f3ce786aaaa88a89622a0aaa11e79e7a6fcfcdcadd7f3beeaaf8ffffaa8aaaaaa0a82abe8fc3
  | 1, 4 => 0xbbfffeffefffffdeffffffffbb6600018590000225208000015511efbffbfddddddadf7ffffffff0fc0f8885555ff0fe3fc3f3c300000000055555505615417000ff9248444fffffffffd5417000eefff7ffbffffffff7bfffffffccdb65113fffffff563ffd73fc
  | 1, 5 => 0x222492ff8f5f5f5cf7bd73ff33dddb6d0070f0f0f30e43cc30ccffffffffffffffffffffffffff99fffffbfffffddadf7fffffff118208404ddddddadf554170000f03f0777aaaa00f01c03c0c3c222492ff8f0f0f0cf1bc33cf3399db6c0060f0f0d20e43cc3088
  | 1, 6 => 0x91ff9e7a6fdfdddadf7ffbfeaafff7deffefffffffffff7bffbbffffffeecfffffffffffffffc3f9fffffaeffffffaff7fffffeb90fc0e0805555dd0de3fc3f28299fffe7a6aaaa88a896abe8eaa006db7bbb0000000002abe8fffcc186100113131311204c45044
  | 1, 7 => 0xa03f0770aaaa00c01803c0c3099f7de7a6ffffddadf7f7bfeaa660001859111133532844051550d03600070a0a00300400c000c222492ff8f0f0f0cf1bc33cf33ff9248444fffffffffd5417000222492ff8f5f5f5cf7bd73ff33444925113ff55fff563ffd73fc
  | 1, 8 => 0x6db02200000000002abe8c0033e79effefcfcfcefdff3befbb0001b0333000000000003c0c3c99fffe7a6ffffddadf7ffffeaacc186100103030310200c41044006db7bbb0000000002abe8fff33e79effefdfdfdeffff7bffbb44000100100000210000000044
  | 1, 9 => 0x88fff0220ffff550563ffffc0055000d00700000a308400000cc88fff0220ffff550563ffffc00ddfbef797fffffffdf7fff7bfe33249aeec0000000a9c0028c03ff924fddffffffffffd54173ff7700084440000aafa9c000000088fff7bbbffff550563fffffff
  | 1, 10 => 0x11e38e786ddddddadf776b7aaa33e79effefcfcfcefdff3befbb11ebaf787ccccccacd73af2aee88fff0220ffff550563ffffc00444925113ff55fff563ffd73fc11e38e786dcdcdcadd772b6aaaffffffffffffffffffffffffffa0fc028885555f50f63fc3f303
  | 1, 11 => 0x999248404aaaa88a8940000000aab6d2ff8aaaaa0ca1a8328f3377ebaf7d7fffcffffdffff6bfe002492bb800000000028328f3399fe4e484ffffddadf7fc3f28299fffe7a6fefedcadd7fbfeeaa0000000000505050060140300088fff0220ffff550563ffffc00
  | 1, 12 => 0xbbfffeffeaaaaa8ea9eabe8fbbffb6daffcaaaaaafa9e8328f3311e79efbeccccccacd7b3bafbb00000000000000000000000000222492ff8a0a0a0ca1a8328f33bbfffeffefafaf8ef9febfcfbb2024028885555f50f63d43f303f0fd2f88b5555ff0fe3fcff3cf
  | 1, 13 => 0xcc1c7183903030310208d49555ccfff1221ffff571563ffffc44dddb6d0070f0f0f30e43cc30cc070000557000000f01c000003c77492fddf0000aafa9c28c03ffcc18610010202021000084004411e38e786ccccccacd732b2aaaf8fe4f888ffffff0fe3fc3f3c3
  | 1, 14 => 0x66000185955557757695417155444925113ff05fff063ffc33fc99fffe7a6ffffddadf7ffffeaa88fff5223ffff550563ffffccc446db5333fff0fff503fffcffc444925113ff55fff563ffd73fc88fff7aa8ffff550563fffffc355492d00700000a308428c00cc
  | 1, 15 => 0xf02d0774aaaa00f01c0300c30006db7bbb0000000002abe8fff55ebaf797ffddfffdf7fff7bfe11e79e7a6a8a888a896a3a8eaa88fff0220ffff550563ffffc000000000005555550561541700099ffce786ffffddadf7febfaaa33000edde0000a8ea9c00003bb
  | 2, 0 => 0xffb6d8664ffffffffffd73fc0011e38e786ddddddadf776b7aaabb924accc000f000afc000300333e79effefcfcfcefdff3befbb666db7ffbfff5ffff7bffffffff0fdbfaa85555ff0fe3fffffc380fc078885555550563fc3f3c388fff0220ffff550563ffffc00
  | 2, 1 => 0x118208404fcfcdcadd55016000ffffffeecfffffffffffffffc377000fddf0000aafa9c00003ff88fff0220ffff550563ffffc006600018590000225208000015588fed0220ffff550563ff3fc00ffffffffffffffffffffffffff0001b0333000000000003c0c3c
  | 2, 2 => 0x338208444a8a8a8ea9c0000000ff9248444fffffffffd541700013e39e7f6ececccecdf33b2eba006db7bbb0000000002abe8fff11efbe7a6ccccccacd7bbfaeaaf3ff9fffefdfdffefffffbfffb30e40e8885454fc0fc3f03e383070000557000000f01c000003c
  | 2, 3 => 0x11ef8ff8eccccccacd7bababebfffffffffaaaaaafa9eabe8fff006db7bbb0000000002abe8fff77000fddf0000aafa9c00003fff7fc0fccc5555fffffffc3f3c3ffb6daffcfafafaff9fc33cf33bbf3ce7c6fffffdefff76b7aaa33e60ecccfcfcfcefdff03e383
  | 2, 4 => 0x99fffe7a6ffffddadf7ffffeaaff9248444fffffffffd5417000ffffffffffefefeffdffbfefff444925113ff00fff003ffc03fc222492ff8a0a0a0ca1a8328f33222492ff8f0f0f0cf1bc33cf3399fffe7a6ffffddadf7ffffeaa33e38efdecccceceedf32b2bbb
  | 2, 5 => 0x11e38e786cdcdcdacf736b3aaaf0fc0f8885555ff0fe3fc3f3c3b9fffefaefffffdaff7fffffab444925113ff00fff003ffc03fc11efbffbf888888a896abe8fffcc186100157575715615c5704433efbfffffcfcfcefdffbfefffffffffffffafafaff9febfcfff
  | 2, 6 => 0x226db7ffbf0f0f0cf1bebfcfff11e38ff9fccccccacd732b2bffff9248444fffffffffd541700099f3ce786eeeeccacd732b2aaaccdb65113aaaaaaf002abc03fc660c318790000225208894855511efbffbfccccccacd7bbfafff99fffe7a6fafad8ad97ebfceaa
  | 2, 7 => 0x446db5333aaa0aaf002abe8ffcf0fc0f8885555ff0fe3fc3f3c3fffff8664aaaaaafa9eabe8c00444925113ff00fff003ffc03fcf0f40e8885555ff0fe3f43f383cc104000003030310200401000f8ffffaa8ffffff0fe3fffffc3222492ff8f0f0f0cf1bc33cf33
  | 2, 8 => 0xf0fc0f8885555ff0fe3fc3f3c3dddb6d0070f0f0f30e43cc30cceedb65553ffffffff7bffd73fc00000000000000000000000000ff9248444fffffffffd5417000aa9240440fffff5cf79541700077000fddf5555fffffd54173ffff9248444fffffffffd5417000
  | 2, 9 => 0xfffffe7e6ffffffffffffffeaa00000000050505005014014000f0fdbfbbb5555ff0fe3fffffff006c078880000000002a8283c3fffff8664ffffffffffffffc0099b6daaac000f0000e4002bc0311e38e786ccccccacd732b2aaaffffffeecaaaaaafa9eabe8fc3
  | 2, 10 => 0xccdb65113ffaafff003ffc03fc77000fddf0000aafa9c00003fff2b49aff8f5f5ffcffbd73ff33ccfff5333fffffff563ffffffc776dbffff0000aafa9eabe8fff77000fddf0000aafa9c00003ff0000000000000000000000000011e38e786ccccccacd732b2aaa
  | 2, 11 => 0xf0900f8885555ff0fe154173c3a0b4028885555f50f63d43f303ffffffeecfffffffffffffffc3f0b40a8885555ff0fe3d43f30380fc90220f5f5550563ff3fc00ffffffffffffffffffffffffff666db7bfb000022520aabe8fffaab6d2ff8fafaf0cf1bc33cf33
  | 2, 12 => 0x77000fddf0000aafa9c00003ffbbfffeffeeeeeeceedfbbfafbbff9248444fffffffffd54170000000000005555550561541700000000799b000000000000003ff66000004000002252080000000bbfffeffefffffdeffffffffbbaafff2ff8fffff5cf7bfffff33
  | 2, 13 => 0xdd92480040f0f0f30e414030000f0240444aaaa00f01c0000000f2fc9fff8f5f5ffcffbff3fff3ffffffffffafafaff9febfcfff88fff0220fafa500503ebfcc00f5fc0f88f5555ff3fe7fc3f3cf55efbf7b7fffcfffdd7fffeffefffffffffaaaaaafa9eabe8fff
  | 2, 14 => 0xfffffaffcfffffffffffffff33ffffffffffffffffffffffffff020090770a0a000c0180300c3088db600000f0f0500603cc3000aafff2ff8aaaaa0ca1aabe8f33f0fc9faa8f5f5ff0fe3ff3ffc3aafff2ff8fafaf0cf1bebfcf33ffffffffffafafaff9febfcfff
  | 2, 15 => 0xffffffffffffffffffffffffffff9248444fafafaff9d40140000803f0220aaaa00000003c0c00ffffffffffafafaff9febfcfffa2fc92ff8f5f5f5cf7bff3ff33faffffff8ffffffcffbffffff30f03f0777aaaa00f01c03c0c3cf8fff8220ffffff0fe3ffffc00
  | 3, 0 => 0xaafff0660fffff5cf7bffffc00889240000aaaa0000000000000f2fc9fff8f0f0facf9beb3cff3fffe48444fffffffffffc3f000a8fff2aa8fffff50f63fffff03f29008440f5f5ffcff95417000f89248000ffffff0fe15417000ffffffffffffffffffffffffff
  | 3, 1 => 0xffb64acccffffffffffd43f303f8fe4f888ffffff0fe3fc3f3c3fffedfffcffffffffffff3fff3f2fc9fff8a0a0aaca9aab28ff3f2fc0fcc8f5f5ffcffbfc3f3c388fe40000ffff550563fc3f000ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 2 => 0xd0d80d00005050f00e03c030c0fffffffffffffffffffffffffffffe4fcccfffffffffffc3f3c3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 403 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 403 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 403 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 403 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
  | 5 => 1
  | 6 => 27
  | 7 => 869
  | 8 => 658
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xad0a8470
  | 6, 0 => 0xfeda1a1ff5186707f2899314f267a8d0eeeb596bee209344ec495d9cebcbcf81e0545588de13e98ed3f17004d34b7e3fabe2d4b6aaf17220a4a7def38c401e298684ffd45e86a02347706ed444dfdc1d39a196612e2a1c6826e2686b1b6aee7217344aae08dabcdd050002f7
  | 7, 0 => 0x13db80c413a61972137d159a13525e14133cb14112e3be4f12210860120d0f3e11ed677b1184775f110d860010a7616c106f59aa0fd0eae90facef040eb4685e0e9bbe830e150fb00e0c5a510d69f8b30d3bfd930c7fb08e0c7697f70c51f0e90c00dc9d0b5267ab0b20270b0ae507220ab2fe060a91bd830a61ec200a5779500a3ba75e09ecdd2d09e815d9093deaba08ff05a50898c72f087b508f0868d31f07b230c6076ca8b5072b8fbc06e2624606ce89bb06b831c80627bcbf05f4b6be054191a10536ccb804f7dfb104c274a204bc7839039d8bc802c0323a029d95b701dfc60501db182601d9bbc601a4701e00ddacaa00d8554d00957acb002483ea
  | 7, 1 => 0x238c1e282346bf04232f81d622ebc6ca2246f0472220601b221f48e121b89a8621aef5ac21811b9d214ee9ae2095c4822086e9f02042ab81201ce9d31ff036351f545e271e6bce7c1e5688dc1df8bd821dd37b561d8ba0af1d79596f1d5ce7251d54a8761d524b421caf01861cadccc41c9b82401c8bd1f21c1edb651c1b4f211c0f84c21bfc3ee21bbca6341bbb81c11bb52a8d1ad7126d1ad303bf1abab8251a7d1fc81a156fdb19a37236198d37cb19832d15196137c71931313f18fa936918b00d691874ded0182e784d17bf34b4175808f0166030cc1641208d162a77ff160187df157da31b155cd01c152e337514e9bf2214a7a45914675938142b7398
  | 7, 2 => 0x35ea7b1d35d2ac593575812334f5a8ff34ee810e34dbcbf6343e2e1c3435bb983431acea341521d833a1d4ea3394978f33153461328181fc327a358732607e9c321c086431932a8630be63352ffe65202fbed9f72f9746aa2f60310a2f4f3ae72f3b37e52ee83a8a2e8bd2fe2e7a9d432e5488252e51cea52e17c79a2de920fd2de73c532cc663a72bef5f272bd80c312bba257a2b7899f42a1e9eae29e3487529ce02d5296451fd2931c029289969d0283e1289279dba68278b7ca52773b8db272ca486270a080326f027f625fe02b425fbf88525b64e9e25b09a14259806bc2595279024e08d7224cca5b624b9d8b02490f636242877e823f4142323d66c01
  | 7, 3 => 0x4bec6c984bd466e34b5bdbda4ab3b23d4a9105ab497533ab493c1125487a72624841fa03480d3d37477d641f47575b0e472ee2034729ca9d46250cd245cebaee4536b55c43c02be1439c06ff4311732d42bf322f42870bdb4238d4a841f812fb41e3a4fe4141bd0540f8443e40bd809d40b38b234074f29f4040ac5a4025e69b3fe461e13fd7371e3fa1949d3f9cedd33f61959f3f4384b93e2400eb3df1af803d7fd1de3d6446dd3c1d7d8b3b8dcaae3b869eb03aad92d93a6dfa2b39c5acda39c4b5a939b6d151398866643927368d38468b1c383a15fa38128bbe3804dfb937d726b937cda43737740d6437535db637235dc336a54b323652973f35ecdf8f
  | 7, 4 => 0x5f97c6c95f4ccf1d5ef28c9d5ec9c80b5e4d2a625e0abc705dd98a345d448e255d2738d75c8581a55c75eba05c6564045c4423e25c35b7855c19f3645c13b8715b71ce475ace75935a3f1ea55a25d20559fde2ca59b96e775991b0c8595a8fb558ff5b2158e63e39587f1ea158344fd1581dde9757b36da457896fd0571ac8f056c60c8356887ab054dc619954d16d1a5442c4755429d84b54204cd054101a5e53fe502253f4d42853da855c52e70f8f52e18ab552564fcc51f84f4f511a28bf50d3f889508cb81250447e7d4fdc9dd44fbafee44f92cc6e4f3155844f29e0d14ee0995c4e6491014d9065bf4d5727714d3882744c7b214e4c76b6584c2d0a24
  | 7, 5 => 0x739dd0d773405c56731e70dd72f059f372b66a12728c1df772436d0b72226be571d703ac71b9222870e818fb70b89b57708c04e0705096566fd68da76f4ed3d16f2616a76e295eb96df22b9e6de78ef06d5cf94d6ce4cf136cb568e46c5f0b096c269d1a6bf5dc346be9d66b6bc734426ba53ddb6b9178b06b704acf6b56f87a6b1685c86af397156abb534b6ab608506a8fa54c6a73980169745b9669201678690039886889e0736810f87c67ba188f674b0ff266e948406602c52a65cee4de65a0717365148ae764e7d4c5642f99e063f6989a63e67dd563e0daa362ccf2c46274322f6107235260c14555604cec405ff310fc5fc99ec35fc444005fbe0286
  | 7, 6 => 0x857a9b8084b54a5f8494ef1284948c63848f9194842f58ea842ce84783e4a920833473b6830fccba82bdd06b82b6e30482b097ff8269d18282483f6781d3c32f81c1a20681a119188159c9f08141899c8090e31c806297bd80564e057dfe23147d9d1b4f7d4e079d7d475ee27d2cd0197d0df1417ceb1ffd7cea88a37caee35a7c2e1b827bf5e21c7b87862a7b5c85697b4e07a07b2246947af6e92c7ae5581c7abc8ee47aa2ea437a9013887a36134c79f6d08479a807f87918179b78af36c178975718786ac26e78273e627825b2727782cff6776d562d77210dc97703b2f77664c19b762e75cc75e24ff77567283f7501708f749cf5a0740f871773a2ad45
  | 7, 7 => 0x9b69b2ca9afabf3e9af7551b9a75bfff9a3e72399a0a5e8b99d39a8b996de2db993a63059907b8ee98f368bc97e462b79743c19996f5652d96ec295d96d95f6596cdc56796908a20965861a192addc80928f37499254013c923e8a8f91f80213919a97cf915194519117501e9099e2959085ce4d9066cae390660a748fcb74758faa386b8f8345458f5a87fa8f212ce38edc8e0a8ec6f8408ec5d16a8e4095808e1bccad8e0bc07a8db7dae48d391bff8d31ab898d2f65d38d0962348c5bedf68c484c108afb01f28a6c67b38a4be14e88856b3a886bb6548850a22588100a5d878ee184876543ae8746381b868ac88b864f6fe98643783e85d645e285ab29b3
  | 7, 8 => 0xb03068afafa095e0af6debc9ae4ba084ae42d19aadeef6edadbfe1a6acbd1471ac3e8436ac2a7b54ac004ad6ab92c3c0ab739c09ab40f1f2aafa63baaa102020aa06d6bfa9e43a3ca9c19100a9873909a964a337a940e727a92d13a9a8d35f4ba8487c74a7bcc1fba76b286fa71d0a4ba7012062a6d67604a67bea5ba66ecf14a640357ba5ed39f8a59c86faa55672b6a4c2c051a46ae2b5a454e127a4291be7a3f671d0a2d128c4a28f9fb3a26cdf26a20951b7a1af4b50a13bc272a00a0aa49f07a1fc9ef5815a9e8f5cc69e5a14da9e57715f9e522e459dfb63cf9dbfc3e49d94ea5e9d4acfdf9d16f8909cdfd1149cda10aa9c2486ca9c1267809c115c8e
  | 7, 9 => 0xc21db6f2c219a844c1816788c17a63ddc1609695c11c134cc10ff2eac03691f8bfee87bcbf9a88d3bf3a9d18be455becbe2daaedbddaefa5bdcde662bda6d551bd67066dbd635636bd57b953bd482c64bd343ab3bd339cbebcd156aebcacd18ebc62989dbc2fee86bc0cf48cbba7e2a8bacbf2a2ba815dacba28122bb98de3f4b9375b9fb9012b50b8c3dad5b89c9b0fb89a4bd5b8342741b8160f6db7b5fe2fb7ae08a2b7abe818b7a1f54db78e6097b739b4d9b655f301b5e91c9cb55bb435b50a61c8b4d485ceb4b86120b4098ec8b398956eb374fb76b2df2d80b2b73e45b2789a5bb1aaa775b14d27d4b12eba5eb11e3baab08b6749b044a1abb032edd5
  | 7, 10 => 0xcfe00e55cf1008b0cf007eb0ce85770ace7c4248ce2f878cce229952ce143b7dcde4a846cddc2cc9cd7581b5cd3d5fe9cd1e72efcd0cb0fbcc76e58bcc493475cc3dd6abcc15e770cb84b91dcb82671bcb781917cadd409ecad384d9ca8e7499ca8941b5ca6dabcfca4f4871ca0578e5c9e741a6c9c41893c952a32ec945605bc90df1b9c8958e33c887f139c8024131c7846e85c76e04fac719b769c6adc326c65ac91bc639282cc5f95e5cc5f8d7a5c5e34eb1c57678aac55f6b4ec5186684c4ce538dc49e94e4c49de94bc463f80ac454b06bc439c78cc3f6374ac3d27677c3aba13ac38904b7c35774aec304c84fc2a9caabc29cc184c292d9e1c26d2e4d
  | 7, 11 => 0xded9db51debbf3e3de770fafde6f68a2de593c3dde1622acde13e98eddbba01fddac1979dd7740f2dd6ea5dadd1950dedcd357f1dc9f5b07dc185a64dbc2816ddbbbd8b2db89aee9db8828b0db57c61adb3e4505db234179dad63e3ad962ace9d92a8695d8726130d7d4e6b9d7b762f6d7a57b10d74b9fccd72c8f8dd723b091d723a94bd71e4fb4d6ecf6dfd6711ffdd654ba97d621e117d6076318d600bbaed600ba5dd5fe0f03d53a5323d528d267d4918872d4467142d40fa247d40d082cd3f0c7d1d31eb0b6d3014440d227c0c0d2270463d1d9051ed1d3c1d7d168923cd15ac8aad127e10ed10a9143d0aad1dcd09a36e9d066fb3cd045cd86cffc8818
  | 7, 12 => 0xf64e45d9f5ef30d3f5aa601df54f39fbf473714bf447d024f3077764f21d9faef1ee5b8bf0efa983effe0a6fefc8a02fef660c43ef5f6388eefdf988eeaa9cb3ee9f484bee5ea42fee5c41c7ee0badebedc161b4edb1d2a7ed853575ed5dcd7aecfd5002ecc37b31ec48cf8feba62559eb7388ebeb5b6847eb51c987eac73b67eab87239e9deb414e984d8d0e9615dc4e6d02b6de676e192e603d098e5fdd998e5eb0704e59e1bbbe5840e29e56d3d5be520dbefe4ae07dde329c42fe316bd54e2cdccd5e2c2be6be2a40986e29b2344e29433f2e293de15e23a58aee2134819e20e9720e1e899f6e13cfe9de0dbc101e0cf0ae9e0a04c60df005d97dedfcd84
  | 7, 13 => 0xffdf9f6affc39132ffa51c9eff7f6ccdff7a5a54ff6babe3ff49b02ffed01455feb05e48fe756334fdacc1effd77de46fd03d696fcef2995fc09642efb48ea22fb44f4a7facdb0a8fac6a98ffa73d564fa6d2ca9f9ca17a8f94afaa9f93ef3d4f906bdb1f905cab7f8d54773f874c9fbf7aedcd5f783d16bf766e720f748b841f72cb833f6d0cfe9f6cd4f05f6be1b59f66241cd
  | 8, 0 => 0x1363b45d13172ba712621fea121250461203cd3d12034bf411f56dd811337061100673930fd78a7a0fccaf800f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0d8df5e50d82bce40d35e4690ce9471e0c773f860c5d09e50b179fc80adca4e30ab35a530a7b81a90a7084620a6e173a0a4627ff0a39349c0a332f510a318f150a1fa6d6089092cb0833f081082f42f2074f616d072f7f9a06f85203069910f8064e1a2f06313f6305dedabf053879fc04f8aa7204d9263804c06354048b09aa0449746d04372296039fa6b5030285c302b2e7c002aad2c5029f3d0302364b0c01dbcf08012c9525011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x2ee480802e33970b2d964cd22d8fa4172d616a342d3767d92c75d4d22b6edaf12adb030f2a9d954d2a709c152a4383fa29c1469029bd37e2299e18fb2946da27292cd5a028f77bf62770017727335ae826e916e925ece7b725c7729b254a64ef25050bbd24ebbc022406283b23ba19b023511c7e2337f35b22a83ace224ab55920d44a15209f6777206ccf5c1f6c42e51f233dd11e1f0c7f1dedaf2f1de9b2d51ca7503e1c92f1f71c726da01c4f9d401bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51ac0a6871ab270b81a3c9bce1a0a904719056fde18f6971718d249fc1795e897168f19c1165c0719155cd01c1527ed7e14d8760713f182571398ef50
  | 8, 2 => 0x4750e8494732c7a14674aa7a465f8381460f732745c4a49d454ab35b4518904744bce07c44542e9c43cfec7243007ac44210a9cf41bf3ebf41a7931141270551411db98441063c8740fbaa5140bb7374404f1c0b400668273ff68f7c3f96d4a93f6bf1183f22939f3ef803273eeef4383ea9d6383e95daab3e26646d3d79f0be3d64d1663d4653de3d09ae7a3ceb48163c1a0eb13bef7fd43b7a38d33a93fdb63a909cad3a5d6d8d39d3396238e13390378e462f37839df337599ab236b8da2f36749073353ad8eb351f28e73517af4534fd8f94340a2dc333fa8a6f326090e2322fe9df321af59831cd2cc231a90883316461b031579351304d10ac2f6adf78
  | 8, 3 => 0x6176ff93613a5556611f4c9560e283725fe8db155faa0f485f0070025ed814615ec4e5225e2929975e10b92b5d9313835c99a7b05c86c96b5c435a695c0969285bbbe13e5b642e405ab1743c5a4f1bf45a2c7f7159e3bf5459e10fc7583fe4dd57b36da45709eed657071c3856dea975561caa3e55802c5955432b305531749d54faa4b65471611c53f2a6e153af9a6d53166aa952993f32520cb6185169f3c25146eedb4f47666b4f3dc68f4ef8d9b44ed7a1fb4ddd2f934d654bd94d1f0d0a4ceeee9e4c197ce34beff0934bc1e32f4b8bd0864b7de2204b68370a4b1a6c944a3e12424982a83a493fdda948f213334881287348729a87485d335647aa8650
  | 8, 4 => 0x7b4f81ea7b0410d47a73dcc57a4a86af7a32246e79eed83c7947844078ddd3687824a8177719b25a7703944876104223757c98e9751a8a6974c2d76b74b531aa7433b9e774202eff741abbac726882b67265fc2771e3484c705be07b6ff842d26fefbffa6fe334a96fdfd4706fdeeb236f18262b6e9f6f316def1a866dd00a476d9071996d7021b16caaddd26c3fb0cc6c2af9786be756ea6b35032c6ad2bbe86a98c82a6a43e06669a020e9694327da687be4eb686b79bd67fe43646718f764668492776673a3f365a9e55465a3f96a658d4dec64fe0ced64ea79b163e0daa3632cf89862e151656256236e623d59bb61f8a7b861ea5a3f61cbcfb861aab76f
  | 8, 5 => 0x96c7ac3d95cf9faa95aafc0f95a5e4029462b9ff93ef512a93ed392e9315886a92e93b1e92e0a5cc92b76c1d9117501e90bdf752904481bd8f7d2c1b8f532f108ed83cbc8e8a72468d9263128d8d8c8c8d6196138cf9d90f8c564a1f8b46ae338af104c38abc432d89aaf21e891d8b7388d05816887fc317887d9a7e87eccaff878f7c00873ff224873a78128679d8ee860986fd85d3cf8784a4eb09848e733984554d6184515c6283f51b858379858d8366f5eb82d244e082912c5381825f168162dfe380bf2f298028538a7fe33ba27fd0a08c7f4e6f717f3218677e66cd0b7e64327c7e22d36f7dbe67387d7af2fe7cd1c3137c5139427be224367b71e460
  | 8, 6 => 0xb270e6dfb1b9b89cb1b2272ab1aaea36b1209a82af18598aaec60e88ae13f666ade478c5adb40031acd12ef0ac905a35ac857047ac0707d9abd1ae2fab8d39dcab8343f3aaf8f363a9873909a854886da8249728a81a4110a7b6a8d1a787170ba7325707a6ccf1cda6c36e48a69ea38aa641cd3da54897d8a4c972f6a4a1cf37a4219285a3a5a005a390573ea2dc573ea2bcd0bba250b03aa22ad984a1227608a0cdf1f5a01ea3699f796eda9f7083209f1e214a9f0c4dd99ea809f79e87d3649e6b37349d99e6009d88b8ae9cf57c319c5f7a039c2db8489b2729919af4a6149a6fb1559a2e810c99f3538198a02c33988a940b980b9786971d1063971b78fa
  | 8, 7 => 0xcb0bf4d2caea6e3dcaada87dcaa8a944c9eba3e0c7b2b977c712a95cc6961c3bc5d12534c5abd254c57678aac541960cc4068671c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc30c1d85c28895cfc2797b39c23db30dc1c961a3c1a17268c188a4c0c11ea7c2c0b1d38bc0847af0c01f313fbffa6377bf932072bf604b5fbeaa9bedbe46a967bdbf2075bda79e73bd803bb0bd29a123bc493651bbe65413bb73ec4ebb57e24fbb314856baf6b536bac7e909bac266c8ba6412eaba5dd02cba193071b917cd8fb8fca74cb8d96746b87c35b6b873dd03b78bf1b0b6ad522db63c66bbb5f3d32ab5c96880b55cf615b4ca53c9b36f1e86b359fd8cb3294770
  | 8, 8 => 0xe0197569dff6d8e6dfdf8bdfdfdc66f4dfdbee33dfb16006dfae7212df632782df3590d5df333469ded08536dd999779dd4e61d9dcdb46dbdcae7700dc400327dbfc84aadb194a79da3f81b9da3e4308da3bba91d9ce1a0cd9997548d980a4dad962ace9d8bf007fd863f1f0d85ec19bd7e537bfd7a55292d7202886d714b7dfd702bf77d6069045d553ab03d544fd3ed4a1fb70d49761c3d4555e61d4289873d4029aa7d3c2bc15d3803890d303e22ad2cc32a8d22a196ad220727dd1866965d12c9509d0a04b2cd051f780cfa4eee7cf7e006acf1e1ca8ceb0de56ce092ae1cd75390ecd6a2309cd087d4bccf611f9ccaea0ebcc905a49cb510693cb4cccc0
  | 8, 9 => 0xf7e6f7f4f7705476f6ba45b7f6968bb6f60d202bf5d284e5f50052a3f4ea3e47f4d53b27f4d26aa8f4afca68f3e99500f3af6996f39a63bcf3481209f2d294c6f2d2750bf2a3282df23707acf2301733f1c13b9ff1551f9cf0fd7c3cf0cb414af0c94cbff09d6ea6f07ed1b1f02010b5efced22eee9ef714ee4e9137edc89cd9ed407379ed235708ec628b55ec49cb77ec02065ceb9a0147eb6e52dfe9ece1f0e9c11186e87f2d23e8518078e7b46f4be7489cb8e7484ecae646e807e642a797e6004226e5b3348ae4f1973be4ee52bee4c3df4fe48b24f7e3db6be9e39c45fae2b31bb3e2699555e25122e0e1f7d916e1daa23be1b418c1e08b28c6e052c65f
  | 8, 10 => 0xffa59132ff4ee851ff1600c5ff11ddb5fea82cddfe1aa226fe02d276fdae81a5fbfa4a8afbb805a1fb8c9ad2fb7f6cb6f9eda84ff9cf5244f98187cef9305a69f891dd94f83aaf27
  | 9, 0 => 0xd54d50f2d292fa8ecbc2a3a1c439c78cbe137c31b777c4cfb34acaf8b2f317faac004ad6a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013dd5d1c13d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe429b9032415d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x851c5460c1400
  | 6, 0 => 0x121020000061101201001d4364413000004165105300000004601420100000631012010000040414201001c5460c1300001c5460c13000000000000001001d43045430000000401012010011c364413000000040012201001c5460c1300000004040e2010000040406201001d443454300000004001620100000000000010011c364413000011c36441300001184144130000118414413000000026500201001d9430143010000000000001
  | 7, 0 => 0x360552010000065041200000000280e200000006504120000000354d4201000006050c201000001040e200000000580620000000000000040000061115201000001640e2010000000000003000000000000400000000000010000061095200000000000e10100000460c12000000016514201000003040a2000000025494200000000000000100000000000030000002841200000000280e2000000000000004000002541220000000611152000000026440201000000000000100000009142010000025494200000000180e201
  | 7, 1 => 0x460d520100000028542000000045514201000000001610100000264c0201000000580e2010000000000001000000180e20100000000000030000015454201000000500e2010000015041200000003040a2000000000000001000000501520100000000000040000060115201000000280e2000000015041200000000000000400000264d420000000064d42000000000000003000000181620100000000c1101000000181420100000000000010000000000003000003040e200000004310d201000000640e2010000043412201
  | 7, 2 => 0x600d5201000001500e200000004040e20100000304542000000010412200000000180e2010000000000004000000541220100000059142010000065002201000000000000400000460c1201000000500e201000001500e200000000000000400000000000040000060504200000000590520100000460412000000005015201000006011520100000018122010000002854200000003040e20000000019012010000000000006000000001610000000058022010000005915200000000000000300000000000010000000000003
  | 7, 3 => 0x45514201000001500e20000000464c42000000062416201000003040e2000000000016100000000000000100000028542000000006412200000000000000100000028122000000000000004000000000000000000068c1200000000645420000000300c120100000000000040000045514200000003045420000000455142000000000000001000000285420000000654c120000000000000010000000000003000006540e20000000354d420100000009152010000000000003000003040a20000000150412000000003812201
  | 7, 4 => 0x6141620000000028122000000062416201000000284120000000068c120000000620d520000000430c5201000004551420000000304542000000030412200000004310d2010000002812200000000000000100000354d420000000460d5201000001500e2000000010412200000000381220000000000000030000060416200000000501520100000455142000000005016201000006250c20100000000000030000000000003000002644020100000360952000000003812201000006241620100000000000040000000000003
  | 7, 5 => 0x3045420000000018d520100000000000040000060416201000000001210100000304122000000000000001000000500e201000000000000300000000000030000042109200000006050420000000354d4200000000381220000000460d520000000000000030000000806201000001040e2000000000812201000003609520000000050122010000001855200000000510120100000620d5200000000000000300000354d4200000000000000100000018142010000003812200000000000000100000600552010000006412200
  | 7, 6 => 0x6141620000000354d4201000000010110100000164d42010000045514201000000480e201000000000000300000460d5200000000000000100000000000040000000000003000003540e201000000281620000000150122000000004901201000006310520000000460d520000000068c12000000001812201000006540e2010000000000001000006048420000000150122000000000000001000000080e2010000000000003000000000000000000068412000000000000004000004551420100000059152010000005841200
  | 7, 7 => 0x68412000000000000004000006141620000000460d5201000000000000400000620d52000000005855200000000000000300000620c52000000000002101000000280620000000604c4200000006141620000000460c120000000150122000000046055201000001504120000000000000030000030416200000006500620000000058022010000060416200000000000000100000150122000000001841200000000580e2000000030412200000006210520000000068142010000006841200000004310d20000000604c4200
  | 7, 8 => 0x30000000812201000000645420000000064122000000001802201000006311520000000364412000000065002201000000291520000000000000010000061095200000000481420100000650c12000000000100101000000180e20100000000000030000000014101000000000000300000104122000000000000000000000000000500000304062000000035414201000000000000300000320c92000000010515200000006050c20100000600d5201000000380620000000000000040000000000001000004310d200
  | 7, 9 => 0x364412000000003914201000000085520100000000000040000006454200000000000000500000610d5201000004140e201000000000000100000154542010000000000003000006150c20000000104402010000000000001000000000000100000305152000000060416200000000010410000000354122010000005802201000000380220100000039152000000001914201000006041620100000000000010000000000003000006150c20000000264c02010000060416201000000000e10100000019052010000036055201
  | 7, 10 => 0x6050c200000000501520100000000000030000026514200000006250c201000000000000300000000000030000062416201000006510520000000000000010000000012101000004640e20100000000000030000060416200000004110520100000000000010000000000004000000580620000000300c12010000062115200000006150c20000000000000030000000000001000000000000100000610d520000000600d5201000001511420000000460952000000005812200000006150c2000000000000001000006510d200
  | 7, 11 => 0x300000610d5200000006110120100000051142010000040101201000000000000300000464d4200000006500e201000006500220100000000000030000005105201000006050c2010000005806200000000000000400000310c520000000165142010000000000000000004310d201000000000000400000018162010000015115200000000000000400000360952000000005806200000006310120100000610d520000000018122000000000000004000000000000400000460952000000046041200000000500e201
  | 7, 12 => 0x650412000000004905201000000000000000000264c020100000310c5200000000391520100000600552010000000000004000001040e20000000610c12010000000000004000000000000300000000000030000000000000000004310d2000000000812201000000585520100000049152000000000000003000000001410100000460c120000000610d520000000310c520000000254942000000003812201000004600e20100000150552000000001915201000000284120000000000000010000000000003000000580e201
  | 7, 13 => 0x1895200000006110120100000164d4201000004310d20000000600d52010000040101201000000010010100000650c1200000003644120000000000000030000010455200000003040a20000000000000040000025494200000000180220100000604c82000000065002201000001505520000000310c5201000006050c200000004310d200000000280e200000000491420100000631012010000005802201000003540620000000150552000000006412200000000000000400000064d42000000000016101
  | 7, 14 => 0x100000264d4200000006041620000000610d5201000000000000500000064d42000000005115201000000000000300000050152010000003855200000006250c20100000604c82000000043402201000002650020100000000d4101000000000000300000624162010000000000001000000000000100000000841000000006412200000003040e200000000285520000000300c12010000003802201000000000000000000050162010000063115201000000000e101000000000000300000434542000000006814201
  | 7, 15 => 0x400000264d42000000060504200000004604120000000064d42000000063115200000000491520100000104122000000001802201000006500220100000064542000000006854200000006141620000000414412000000035416200000000000000300000264d420000000611152010000006454200000004605520100000000000040000005812201000000000000100000000000030000000016101000004310d201000000001210100000068542000000000000001000000000000300000304552000000000000004
  | 7, 16 => 0x812201000004604120000000604c820000000354d42000000003812200000000645420000000000000040000002806200000006500620000000610d520100000000000030000041441200000000000000400000150552000000010440201000000000000300000028122000000003802201000000184120000000058952000000000000004000006041620100000068c1200000000000000000000008152010000000000001000001651420100000000000030000065412200000004551420000000360552010000006854200
  | 7, 17 => 0x64122000000002806200000006500620000000360952000000000000003000004304120000000620d520000000154122000000030406200000002148420000000000000000000000000003000000280620000000650062000000041105201000006211520000000018412000000003806200000001505520000000000000010000015454201000006141620000000354d42000000006814201000004609520000000164d4201000000380220100000304122000000036095200000004341620100000601152010000060504200
  | 7, 18 => 0x620d5200000004110520100000000000000000000012101000000580e2010000005841200000006110120100000304062000000040101201000000185520100000214842000000000000000000000581520100000000141010000042109200000000380620000000620d52000000006854200000006141620000000460d5200000000580220100000214842000000001816201000000180e2010000036095200000000010c1010000000000001000000380620000000631012010000061416200000000000000000000460d5200
  | 7, 19 => 0x380220100000000000030000000000001000006041620100000421092000000000000003000000580e2010000000000001000006005520100000610c1201000003605520100000000000060000006841200000000000000300000028162000000000812201000000385520100000460c120000000000000040000000901201000000000000100000421092000000042109200000002644020100000018022010000065002201000006310520000000064122000000062416201000006048420000000000000010000000000001
  | 7, 20 => 0x60000001812200000000001410100000000000010000063105200000000000000300000460552010000000000003000000181420100000310c520100000610d520100000604842000000030416200000000001610100000611152000000002816200000006041620000000000021010000000000003000001044020100000460022010000000000001000000000000100000304062000000005841200000000580e2000000063105200000006210520000000000000060000041105200000006241620100000604c4200
  | 7, 21 => 0x18122000000000000004000000580e2000000045514201000006210520000000460d52000000041105201000004110520000000604c420000000000000040000000016100000000181620100000000000060000000000004000000000000300000000121010000005016201000000500e2010000041441200000006311520100000414412000000061095200000000580e200000000000000300000620c52000000000000001000006210520000000000000030000041105200000000000000300000000000040000002816200
  | 7, 22 => 0x645420000000000000030000005901201000006311520000000610952000000000000001000000181620100000620c520000000028d52000000063115200000000000000300000650c1200000001501620000000631012010000000000001000000181220000000464142010000001841200000000000000100000610952000000026500201000003644120000000620c52000000001812201000003041620000000320c9200000000505520100000000000060000000000003000003544120000000604162000000000000000
  | 7, 23 => 0x300000000000030000015016200000000000000400000320c920000000304d5200000000000000100000631152000000000014101000003041620000000028952000000035402201000000000000300000320c92000000015412201000000580e201000003540e2000000000000001000006111520100000000000000000061101201000000000000000000401012010000000002101000006041620000000320c9200000001049520000000354d42010000046055201000000581220100000150162000000003812201
  | 7, 24 => 0x30000046095200000000581220000000310c52010000000000001000006211520000000621152000000000000003000000190d2010000000000003000003049520000000000000010000043014201000000000000300000038952000000060055201000000000000400000610c120100000150162000000006454200000004609520000000460d52010000005812200000000000000400000165142010000063115200000000000000400000000c4100000000480220100000650c120000000068142010000000000004
  | 7, 25 => 0x181520100000611152000000000000003000002650020100000000000010000026514200000000081620100000165142010000062115200000000000000100000604162010000000000003000000501620100000354542000000000000004000006311520100000000000000000065412201000001545420100000460952000000062115200000000581220000000610d5200000006050c2000000026514200000000584120000000460d5201000004340e2010000060115201000000000000100000000000030000005012201
  | 7, 26 => 0x1000004341420100000414022010000061115201000006504120000000611152000000060484200000001040e2000000000000001000000381520100000000000010000001915200000004605520100000064122000000004816201000003541220000000460c12000000025494200000000080e20100000644162010000000000004000006050c2000000026514200000000180e2010000000000001000006311520100000028412000000000000003000004310d200000001509520000000354162010000061115200
  | 7, 27 => 0x1610100000624162010000000000001000006544120000000604c8200
  | 8, 0 => 0x10010100000000000030000000012100000000000000300000000061000000000014101000000000210100000000061000000000055101000000000e10100000000c81000000000101101000000000000400000000000010000000054100000000000000300000000061010000000006101000000000000400000000411000000000012100000000000610000000000d5101000000000210100000001011010000000000003000000000e101000000010410100000000121000000000006101000000010c101000000000a100
  | 8, 1 => 0xc91000000000006101000000010c1000000000114101000000000000400000000c51000000000000003000000000000000000000121000000000101101000000000000300000000000030000000000001000000000e1010000000000003000000000000400000000000010000000002101000000010510000000000061010000000108100000000000610100000000161010000000085100000000010c10000000001151010000000012101000000000e10100000000c01010000000016101000000000e1010000000002101
  | 8, 2 => 0x16100000000000610000000000c910000000000121010000000000000000000001410100000000000040000000014101000000001610000000000951000000000006100000000001610100000000d41010000000002101000000000a100000000000000400000000c1101000000010410000000000c41010000000014101000000000000400000001051000000000015101000000000e1010000000000003000000010c100000000000000400000000161000000000006100000000010510000000000021010000000115101
  | 8, 3 => 0x10510100000000d410000000000161010000000000000000000000210100000000c51000000000014101000000000000000000000d5101000000000000300000000121010000000015101000000000e1010000000040101000000000e1000000000000004000000001210100000000121010000000016101000000001510100000000d410000000000c5100000000010110100000000121010000000006100000000000000100000000061010000000000003000000010c101000000000000300000000000040000000002101
  | 8, 4 => 0x141010000000000003000000000e10000000001051010000000000000000000001610100000000000040000000006101000000000e101000000000000400000001091000000000040101000000000000000000000121010000000014101000000010010100000000000010000000000001000000001610100000000121010000000000000000000001610100000000d510100000000d410000000000c1100000000000e101000000000000100000000c010100000000c5100000000000000000000000c81000000000094100
  | 8, 5 => 0x12100000000000000300000000541000000000014101000000005510100000000c5101000000010910000000000000010000000000001000000000e100000000008410000000000000000000000105100000000010d100000000010410000000000000030000000109100000000000000100000000000040000000109100000000000e101000000001210000000000000000000000104101000000009410000000000d4101000000000000100000000000040000000016100000000000000400000000c11010000000000001
  | 8, 6 => 0x6100000000000a1000000000014101000000000e101000000010810000000000d510000000001051010000000000004000000000e1010000000084100000000000e10100000001151000000000041100000000000000100000000000000000000104100000000000000300000000411010000000055101000000008510000000000061010000000012100000000000000300000000841000000000084100000000000610100000000000030000000104100000000000e1000000000012101000000001610000000000d5101
  | 8, 7 => 0xe1000000000000003000000000e1010000000000001000000000a10000000000c4101000000001210100000000d4100000000010d101000000009510000000000d51000000000000001000000010c10100000000c110000000000000030000000040101000000000a100000000000610100000000000000000000041100000000000e10000000000d510000000001001010000000012101000000000e1010000000114101000000000210100000000951000000000016100000000010d101000000000e1010000000108100
  | 8, 8 => 0x100000001141000000000006101000000000e10100000000151010000000000003000000005410000000000d510100000000c81000000000000003000000000e10000000001141000000000000001000000000000400000000c11000000000114101000000000610100000000000010000000000000000000000e100000000000210100000000000010000000014101000000000000100000000021010000000014101000000009510000000000061000000000114100000000000000300000000541010000000006100
  | 8, 9 => 0x161000000000006101000000000000000000000061000000000114101000000000e1010000000054100000000001210000000000411000000000055100000000010510100000000c810000000000000040000000054100000000001410100000000000030000000006101000000010d10100000000c1100000000000a100000000000e10100000000c81000000000115100000000001210100000000c41000000000000004000000000000300000000000010000000055101000000001610000000000121010000000054100
  | 8, 10 => 0x115101000000005410000000001141000000000006100000000001410100000000c110000000000541000000000104101000000001210000000000000010000000006100000000000e100000000004110000000000c4101000000005510000000000061000000000054100000000000e10100000000121000000000014101000000001210100000000121000000000016101000000000610000000000551000000000041101000000000a1000000000000003000000001610100000000141010000000016100000000000e100
  | 8, 11 => 0x108100000000000000100000000c9100000000000000300000000141010000000016100000000000000300000000161000000000000001000000000610000000000541000000000012101000000000210100000000161010000000108100000000001510100000000000030000000054100000000001410100000000021010000000000001000000000610000000000000010000000105100000000001210100000000c5101000000000000100000000c5101000000010c100000000001610000000000161010000000000004
  | 8, 12 => 0x400000000c5100000000000000300000000c9100000000011510100000000c0101000000001210000000000c910000000000c4100000000001610000000000141010000000012101000000000000300000000061000000000000003000000000000300000000000040000000016100000000000000300000000c910000000000000030000000000003000000001610000000001081000000000000000000000000000300000000551000000000012101000000000000400000000161000000000054100000000010d100
  | 8, 13 => 0x121000000000016100000000009410000000000d4100000000000000100000000000010000000000001000000000000400000000c5101000000000a100000000000000400000000061010000000016100000000000210100000000021010000000000000000000000000000000000551000000000000001000000001610100000000021010000000041100000000010410100000000000040000000016101000000010c1000000000054101000000001610000000000541010000000000000000000000610100000000d4100
  | 8, 14 => 0x1000000000610100000000121000000000101101000000000000300000000941000000000000004000000000610100000000000000000000000003000000010c101000000000a1000000000000000000000000e100000000000a10000000000021010000000055101000000010d1010000000094100000000000000000000000061000000000000004000000010910000000001081000000000115100000000000610100000000c110000000000411000000000041100000000000e1000000000000000000000010c100
  | 8, 15 => 0x11410100000000000040000000016101000000009510000000000541010000000000003000000005410000000000000010000000000004000000001610100000000161010000000002101000000010d100000000000e101000000000a100000000001210000000000c1101000000004110100000000c1100000000000000300000000c110000000000000030000000016101000000000e10100000000841000000000000003000000000e1000000000000003000000000e100000000000000400000000000000000000104100
  | 8, 16 => 0xd410100000000c11010000000085100000000001410100000000411000000000095100000000005410000000000d5100000000001610100000000541000000000000003000000000a1000000000000003000000000a100000000001210000000000411000000000000003000000000000400000000d51000000000014101000000010d1000000000101101000000010c1000000000085100000000001610100000000411000000000002101000000000000100000000000040000000041100000000010d1000000000002101
  | 8, 17 => 0x41100000000000e10000000000000000000000000000000000009510000000001141000000000016100000000001210000000000c1100000000000a100000000001210000000000411000000000000003000000000e100000000000a100000000010d10100000000c110000000000c110000000000c11000000000006101000000000a1000000000000001000000004110000000000851000000000002101000000000e10000000000161000000000000003000000000e1000000000014101000000000a1000000000041100
  | 8, 18 => 0x3000000000e10100000000541000000000012101000000000e101000000000a100000000000e10000000001051010000000006101000000000000300000000c8100000000011510100000000c110000000000c0101000000000610100000000411010000000041100000000000a1000000000016101000000000e10000000000c1100000000000a100000000001610000000000000000000000012101000000000e10000000000c110000000000000030000000002101000000000000000000001141000000000012101
  | 8, 19 => 0x12101000000001210000000000000000000000012100000000005410000000000d51000000000006100000000000e10100000000000010000000055100000000000a100000000004010100000000c11000000000054100000000000000300000000021010000000002101000000011510000000000c410000000001151000000000100101000000000e10000000000c410100000000000040000000002101000000001610100000000541000000000012101000000000000400000000c810000000000d510000000000c1100
  | 8, 20 => 0x141010000000000003000000000000400000000541000000000012100000000011510000000000d410100000000c4100000000000a1000000000006100000000001210000000000161010000000115100000000000000300000000c4100000000000000000000000541000000000000004
  | 9, 0 => 0x1000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 5 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 6 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 121 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 121 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_752 : ∀ i, 752 ≤ i → i < 753 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 752 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 753 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split z7_720 (range_split z7_736 z7_752))))))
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
private theorem z8_464 : ∀ i, 464 ≤ i → i < 468 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 464 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 468 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 33 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 33 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282365573998044340850278099712999424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109711__k11_aux

theorem PEqualNP.Outside.V_meta_109711__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365573998044340850278099712999424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365573998044340850278099712999424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109711__k11_aux.upper, PEqualNP.Outside.V_meta_109711__k11_aux.lower⟩
