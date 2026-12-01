import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109589__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000f000f000f0f0000000000000fffff000f000f000f0f0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffcccc88008800aa00000000000000ffffcccc88008800aa00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff000f000f000faf0000000000000fffff000f000f000faf0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcccf000f000f0f0000000000000fffffcccf000f000f0f0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffcccf800f800faf0000000000000fffffcccf800f800faf0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (20, 52), (28, 60), (28, 92), (36, 52), (44, 60), (44, 108), (48, 52), (48, 112), (56, 60), (56, 120), (68, 76), (72, 76), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 112), (100, 108), (100, 116), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 20, 28, 28, 36, 44, 44, 48, 48, 56, 56, 68, 72, 80, 84, 84, 88, 88, 96, 100, 100, 104, 104]
def r2sG : List Nat := [76, 52, 60, 92, 52, 60, 108, 52, 112, 60, 120, 76, 76, 112, 92, 116, 92, 120, 112, 108, 116, 108, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [61694393994292, 92599969657968, 61763381906484]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9bfdd844
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222000000002222222200000001111000011110000111100001111000088880000000000008888000000000004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e03f803e78e000f018c59b4c643ffff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f53fb57e7bead4f6dad79b5ced7ffffd49
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(11, 75), (25, 57), (27, 59), (27, 91), (34, 98), (35, 99), (41, 57), (42, 106), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (66, 98), (67, 75), (67, 99), (73, 75), (74, 75), (74, 106), (80, 112), (81, 113), (82, 114), (83, 91), (83, 115), (88, 120), (89, 91), (89, 121), (90, 91), (90, 122), (96, 98), (96, 112), (97, 99), (97, 113), (104, 106), (104, 120), (105, 107), (105, 121)]
def r1sG : List Nat := [11, 25, 27, 27, 34, 35, 41, 42, 43, 43, 48, 49, 49, 50, 51, 51, 56, 56, 58, 58, 66, 67, 67, 73, 74, 74, 80, 81, 82, 83, 83, 88, 89, 89, 90, 90, 96, 96, 97, 97, 104, 104, 105, 105]
def r2sG : List Nat := [75, 57, 59, 91, 98, 99, 57, 106, 59, 107, 112, 57, 113, 114, 59, 115, 57, 120, 59, 122, 98, 75, 99, 75, 75, 106, 112, 113, 114, 91, 115, 120, 91, 121, 91, 122, 98, 112, 99, 113, 106, 120, 107, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [115806701318242, 115668489429616]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8122bd3d
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca000a000a000a000a000a000a000a00f0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23ca86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0f838f03cfcc368e0db6fff0000ffff000ffc0ffc0e00c737ce3bdc030080034fffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0fa3af4bcfcc769e5db6fffade5ffff6aaffc0ffd4e55d73fce3bdc0721a54b4fffffffab6b9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (20, 52), (21, 53), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (36, 52), (37, 53), (41, 57), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (56, 57), (56, 60), (56, 120), (68, 76), (69, 77), (72, 76), (73, 77), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 112), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 20, 21, 25, 28, 28, 29, 29, 36, 37, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 56, 56, 56, 68, 69, 72, 73, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 97, 100, 100, 101, 101, 104, 104, 105, 105]
def r2sG : List Nat := [76, 77, 52, 53, 57, 60, 92, 61, 93, 52, 53, 57, 60, 108, 61, 109, 52, 112, 53, 57, 113, 57, 60, 120, 76, 77, 76, 77, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 112, 113, 108, 116, 109, 117, 108, 120, 109, 121]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [54002123042868, 93583868260428, 61694408472884, 54002054870073, 54242638908468, 54241633514608]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x52b18992
  | 5, 0 => 0xa835a1206f74985a6ea0368856fc498620b5a447
  | 6, 0 => 0xce189fc0a71d2b888b63455073bf584e3d78b30f33d087b3
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888888888888888888883030303030303030303030303030303cc00cc00cc00cc00cc00cc00cc00cc032323232323232323232323232323232cccc000000000000cccc0000000000032003200320032003200320032003200c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0x3333333300000000333333330000cccccccccccc0000cccccccccccf3333333000000003333333300000000cccc0000cccc0000cccc0000cccc00000330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x517b05a92105317805357605354105
  | 6, 0, 0 => 0x9517c060351705a917806a957606a9541069351706
  | 7, 0, 0 => 0xa951706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccb32a1ccd9af0fc3cff0810f03c0ce0f9f3cfb3eb1cffff000000ff0000c0300800f9f30f03c300f7efffffff000000
  | 0, 1 => 0x3fff0001ffffffff00ffffffc000fffe00003ff0ff01fc0fc3f31f060c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccb32a3ccd9aa0e830ba0810f53d4fe8f9f3dfb7ef7dffffaaeab0ff5ebcd5354f68f9f35f17cf45f7efffffff92a143
  | 0, 1 => 0x154f00014355154f00a143ffeab0fffebcaafff0ff5ffc0ac2b017060c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5bf017396596736920f2f0a15c7bbd6
  | 6, 0 => 0xc3e03a50b31c75feaed23dd2328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8c100c8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4
  | 6, 0 => 0xaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (20, 52), (22, 54), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 52), (38, 54), (38, 102), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 112), (50, 54), (50, 114), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (68, 76), (70, 78), (70, 102), (72, 76), (74, 78), (74, 106), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (96, 112), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 14, 20, 22, 28, 28, 30, 30, 34, 36, 38, 38, 42, 44, 44, 46, 46, 48, 48, 50, 50, 56, 56, 58, 58, 66, 68, 70, 70, 72, 74, 74, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [76, 78, 52, 54, 60, 92, 62, 94, 98, 52, 54, 102, 106, 60, 108, 62, 110, 52, 112, 54, 114, 60, 120, 62, 122, 98, 76, 78, 102, 76, 78, 106, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 98, 112, 102, 108, 116, 106, 108, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [110201049068656, 61694425326132, 94756076794978, 99085875033164, 63970995096628, 55346465492020, 94807616402544]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x29d6492c
  | 6, 0 => 0xfb022fcef5aa3706ef1d8f74c9dcc0d177c76deb4900c2cb408d27343960d27e01993be9
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00000000000000000155555554000000015555555400000002aaaa2222aaaa2222aaaa2222aaaa22255554444000000005555444400000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282855555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00ab400140014001400140014001400140000002aaa80002aaa80002aaa80002aaa8505050505050505050505050505050500000000aaaaaaaa00000000aaaaaaaa00000000000000015555555555555556aaa8000000000002aaa80000000000044444444444444444444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x6318f06631e8066218d066328c063218b06a632186692180663180766532106
  | 7, 0, 0 => 0x6321806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0f0380000003fc0001ffff0000fff6ffe77f8000001ff9d0000ffc07f803f383c0e1e1f0f31c0f07007bbfffffffe000000
  | 0, 1 => 0x1f0fc78783c3000000001e0f3ff003f807fc0f8fc3e3fe110000ffff80003fc000001ffffff0000007f800000332db999dca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8f53b505428ffeab93ffff5cb7fff6ffefffadeab93ffbf5c92ffc07fa9bf3a3d4ede1f0f35c5f1f2afbbffffffff5559a3
  | 0, 1 => 0x170ac48783c3121546ca1e0f36d003f805640e8e838354110000551b000028c000000aaa65c92aac07fa99709732db999dca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7a46740f
  | 6, 0 => 0xd37497c9a2731a4ea17fd5a814e06d24
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 75), (12, 76), (13, 77), (14, 78), (15, 79), (20, 52), (21, 53), (22, 54), (23, 55), (25, 57), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 52), (37, 53), (38, 54), (38, 102), (39, 55), (39, 103), (41, 57), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (66, 98), (67, 75), (67, 99), (68, 76), (69, 77), (70, 78), (70, 102), (71, 79), (71, 103), (72, 76), (73, 75), (73, 77), (74, 75), (74, 78), (74, 106), (80, 112), (81, 113), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (90, 122), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [11, 12, 13, 14, 15, 20, 21, 22, 23, 25, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 66, 67, 67, 68, 69, 70, 70, 71, 71, 72, 73, 73, 74, 74, 74, 80, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 89, 90, 90, 90, 96, 96, 97, 97, 100, 100, 100, 101, 101, 101, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [75, 76, 77, 78, 79, 52, 53, 54, 55, 57, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 52, 53, 54, 102, 55, 103, 57, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 53, 57, 113, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 98, 75, 99, 76, 77, 78, 102, 79, 103, 76, 75, 77, 75, 78, 106, 112, 113, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 91, 93, 121, 91, 94, 122, 98, 112, 99, 113, 102, 108, 116, 103, 109, 117, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [56278725193780, 98231897967691, 56449280259184, 111438719578210, 94687712065868, 56209701549113, 111270510021744, 63902022711604, 97990540932173, 111270512702576, 99330568041550, 94756093506914, 55346446809396, 115806701318242, 95791515001419, 97991379799115, 56209753394228, 56278721842228, 78267647998306, 97990541849677, 111271486704692, 78268048437324, 93583901942348, 115652285320249, 56278655972409, 54071112256564, 63906284450873, 91479033525346]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 171
  | 7 => 1217
  | 8 => 824
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4d285933
  | 5, 0 => 0xc4cd4a28b60dcc99b4b697dfa862e4579816c8098b572bfd6388d27e4664341d3c213cb7
  | 6, 0 => 0x5c2b83fd5b87e26c5b3254f15affaada594311d4591270ca5820fe275390061452c867964e9c85234e4b55b84a722e714a219f0048a02f0f47ba9e7547805fdd432f1956413eb7f93d2f7e003a6f25d838e52c15387b90b537c02c2f3701c371348c67ad3417139f33354f043328cf3f302150a52fe70c722f86394c2f0126312efb64942e5bf54a2d7d67b82a58421c2791853524d9435122ff153e1de4185f1c1dc3f119e1aea0193b8b1718f5381a17f6bf5a11cc76e7114857bd1135b87b105896680f8857ab0decbaba08afeee10852fa3f06b7c8ed0661576105be821805951e0204a320380315280502d5583c022504ed01c6b55201bb66db00fc3b6f
  | 6, 1 => 0xc03e0f00bec7f37dbcc4bd4fb9a6cec1b96108cfb85cf41fb7de0f00b474690eb3fc6a16b2c13eabb1b16441ad6b7ad7ac21325bab29dd55a973f9fba8499949a43bc6aca113693a9e72e92e9e3963ae9d801a9c994391b894b3c58292dd9c539282297d9152a2f38e35c8978d7a59078cf978fa8cdb9e198bc27d948b5bc30b8b1288818ad9627b890e09fe8868fa4f87b4c00f864c444e85eadf04836b2d9e81e679a88004bf607f9ec73d7a923dc179254eca768759c776030a8f74d71f6c73831f23732233a973162d96720c742771b6f8907009635a6e15b7316c61348a68c453fa65650de964c91ab0645e3a13630983e062a1f64460ed7346604a2031
  | 6, 2 => 0xffa506b5fe509d54f6ed9aebf5d78a13f351532df1c5f228f1b6cbe3f029c7f7ef47644aeedcc657eeb9bddeedbc0d53ed0c3b79eaf66373e9836e91e7ac0757e704dad0e3cefd36e0a272b6e043ab03df4548b4df43a9c9dea6f372de13410dd880e2bbd85822b8d6459ad3d5a299cfd5750786d30577ecd12d4ba0d02b7260cff2b097cf52b29fce1371eccd4a5997cc660926cc3b94b4c9439cb4c6e7d77ec5a4a0ebc3ba85c6c14be5be
  | 7, 0 => 0xccb350e0cb2ea660c52c6710c3a54940c1b80000bda75390bb538790ba10a2d0b7a9a260b54e87e0b5267ab0b4745430b37ca880af91c830af567840ad222a80a35e04f0a16031a0a03363809ff173d09a42ae609a2783c099bbbfc09928d3a08ff05a50891d3ec07b3f6a5076ca8b5076b652007392e7e06e6a5af06a5887306931115067fba6506702c4b061fa530061c45b505d95f5205b10ddd04d84fa104d04f7504c274a2046b9328044817e303ec7ec803e90c91036ac18803460249031330370308337902d6b597023627df01d9bbc601c8edaf01c0a2e701b4c16901520e14012c01f600e3454100bd337000b2724200a6187500a4a32e008f734a
  | 7, 1 => 0x1bdec9bd1bbca6341baa94c31b6db82a1aa030a61a9197481a42a17d1a1c587a19f6988819edad7f1901e0c219011df91815c0da17e67a60179f56e0178e88c9175f864b16aee9a816aed34e166030cc16550e64160187df15e7beba15e1007b1565edc315104eee14eff6b114e9bf2214bc4ede14a27132146ac20b13db80c413cca60e13b0aa69138e489613870ab21383b918137d159a1283b6f3127d7552125300e0120d0f3e11eb65c011dd2f5c11ae482d116fd0db1135b87b111ba5e1110d860010c2f505105fae6e0ffdf0b10ff63e310fef18ff0f4dab8f0f34d85c0e6fa2b50e5087eb0e2613790e150fb00dfabeab0de7e27f0d1c85c60cdaac26
  | 7, 2 => 0x274327e3272a9588268b58172688cd3c267a268c267858ab265d7657264359e626041914259602d1250832b524d9435124bbf5dd2465667b2460f18623e7ab3f23daaaca23aa1506231151c222f80cc922d3ded42290d0282281b2db2271615e226dbbd3222e29c821ff3dc521d82d1921b89a8621833ea1214d4358212e288e20d44a1520b904b820ae554020a9d5a320917237208cfc252086e9f02081c225206c5824205b4efb205258932014f6c6200418631ffdbfd21fdd55ed1fb84cc91f72cf5a1ec9a6f71ebb6f221ea2837a1e2ef8a01df8bd821d47b5bc1ceaccc41caf01861c8e841f1c71e4881c5e9a9f1c355ec21c1b4f211bf5e1041be5404a
  | 7, 3 => 0x310737b930f8a76830f34d8830ea050630c1874830be6335305d900f2fe70c722fc86d672fbed9f72fa77c282fa68c182f996bda2f96fda92f4f3ae72f3605002efc0c8a2ec2e0ed2ea2529b2e4b58cd2e2d98992e22eb642e1b1a982dfeff862dd1e7c02dcd83092d9ef2452d8fa4172d65b05f2d20ab452ce0e2382cc663a72c6000622c5edd722c4f33532c46766c2bc41b672b92157d2b895bc02b6ded562b2ee6b12ae907422a994cca2a7cf7832a6c296c2a4e6ff529e3487529bb7521293cc1c128fb3b4428e7344628b48a2f289e16f42891e9e228727a4428557edd2829122c27f85c1027c75fc527af3d69278b7ca52773b8db277030e42757fe68
  | 7, 4 => 0x3f0ca2f23ee677a83e9e3d9f3e5784fc3e4b1ee13dfc328b3df1af803dab0aa53d6d90453d46296d3d3953f53cfe7afe3c6ac7813c58ab683c26095c3bdd40a63bcc64fe3b8dcaae3b7d12d03b6da7023af7f12a3a6dfa2b3a268ca03a12801f39f0b0df399419c3395d73d238d819b0388b982038474df5381e1c90377e35a036c2c61036ae2358367e9fd2366f70bd365c1b033652973f364a855435eac76035d2ac59352a8716350aea9d34f5a8ff34b1ebf23455d12f3406302833b1eab833b070ed33a2557d33a14aa8337549813352c39633386e2b3315346132f29769328181fc327dfa05325fc72432385ea93233e70f31fa49f931b11721318250eb
  | 7, 5 => 0x4d6c88044d5c95d24d00fea84cdeec904cb435194c83a5fa4c5066e54b64531b4b5bdbda4b4d97c54b4226204af7ca634ad8304c4a77870c4a5bd6434a2528ee49dd75b7497785d2496638ed495c4075494d1160494aa0a1493037e248a6f855485aadf048471d164842a79c483e998a47dec64c47bfe5134776b23b474f6aeb46da2e1f4634331746250cd245ccf0244575c7ca45553f8845381c6444ffa6ca446036eb4410f3e74405252043ff596443ed5e42434e2aa4428bfec14281e14a427d6d004251943e424d1e51422a4e424209f01041e127b1416b7ab1412de94d411d361940e2dda140df858b40cb0ceb406ff8b6406732c93fbaa9753f61959f
  | 7, 6 => 0x5b77f64b5b2f385c5af9d14a5aa98e8b5a9d85b65a839dff5a82492a5a659f515a5452de5a3f1ea55a25d2055a0cd13059cac03a59b96e7759775ce9591952a0586b5a9a5843081a57efe95c578368f4575adbb657542c3157105f8756f8a74456cf2e8f56b5173b56b3e7e056a319c956706fb255e5f96d5584b28755699f6454ff0d6654c5ed865476faa3543b8d5a54357bce5430fa3953fe502253e2c52953b74a9a53a4399353416915533f520a5320374052bede43528684325230629b51aa5b7b519206525172d6705135259f50216f3b4fd735c54fd24aa64f9b58fd4f56601e4f0acf314edfaee24e67cd534e04f6154dcd86d54d993b704d9065bf
  | 7, 7 => 0x6b7f01cc6b34f9f16b2975c86b20a8bd6b12ba756af0af7d6ac05b686a5d6d8d6a1c891469cebe9e6989a0f6692745de6884795d6869785c68631a7e6810395f67607f7d6747949566e7107d66e2dce06694eb3d65f834e665b31ead65a3f96a654de6516526cf0a650e033e64e9940364e4a61b6460305f64271bc163f6989a63686534630983e06268a4d762270064620cfb8261e7721761ba7c1961a56128618efb46612176f46105ed1760b4ef9f60927ba860834485603d677f6039df88602730d05fe8db155fce97245f57bf115e0842b65e0501665d5527af5ca815a85c6f06355c5f392f5c5e381e5c36c6935bff5dc45bf9ce315beaa7ec5bbae509
  | 7, 8 => 0x786ac26e77919002776d562d775bdef576f25705768628ac7679e2cb762c3d85761b00327603029975fe789e75b65fd375ae762f759330d2758401bd7567283f755e06ef751f57d874c512ba749613a2746f70fc7415c86473ff179773e0f2557377417d737288607318b35072fb49e7729ab36a720bcf6a71f0a60171d18b377170b811713c407e70ff8aad70e5e35970e2a209709007b3708c04e0705baf72705a60a27047e4447001187e6fe36aab6ed9ebf36ed76ed46ec8488f6ea2cc196e93a4626e8d91ff6e86f26e6e7094f26e295eb96df490486dd475796d7205746d5cf94d6d49040e6d06753f6d0372a86cf2dada6cf2899a6ce793366ca860dd
  | 7, 9 => 0x851263eb84eb44ee848f9194847892e48469c0f9845ae46884554d61840328a083c1538f83af9dc383a1def08395fa128369a58383273451832584e7831c831f82cc10598266625e82649a2081f99a16816a332c8168d1ec812ca25780b06233806bd0107fd7b1b17f6643967f19fcc57eeebb767ee2fe1b7ebd748f7eba98757eb5b3787e59516f7e3cba347e0913087d9d1b4f7d6c15fc7d475ee27d2177ed7d0d2faf7cf068a87cf010357c674eb07c4de4f57b699c7a7b6994847b621a007b4e4f277b3f20127b2246947b205a2c7b0fbf7b7b0f8c157ac9fa527aad0ea979fca58d79f31e1879bc33b479945916793b1da07907e916788830f178804a33
  | 7, 10 => 0x91d10b0191bbdcff91b934fc914fc5009144f39b913362cd90faa97290ba8820903084ac90248a5a8fead0528fd40b988f6d2afa8f4736618f212ce38ebddac68e51afca8e4e612b8e202d428e1d882c8e112fb38de4625f8d4c72af8d391bff8d32f1478d1a424e8c99d4578c8f94688c4661908c3f7de58c3351a28c2d26cf8bbf66068bb7d2648b313f378ac96ee18a8aadd489f3052f89a68d6f898c180c8959ec9e88eb1ddf88bb8eed888c16d288816c49884a06e7884634b087ef607b87d6fd64875cc5a7875bae168733426c86e9adc286d4761386a83d238698f625868b433b8676cf718645f255861c2e0f85eadf0485caad4c8592cd40857a9b80
  | 7, 11 => 0xa0fc0317a0c97d86a0ba5741a0a291f7a03607f4a0331f3ea01091ea9fe9ec669fac8b849f73db939f1d1e889ef5815a9e9a6f8f9e7e74ea9e522e459dbfc3e49d7261319d6834e89d65f69e9d1cd3b69d1992669d12b76f9d0e6ffe9cea299f9c842e129bdb3efb9b78c7539b3a01d29b0e5f319b0d9c679aff38ec9a8db0ae9a552cae9a1ae87b9a0987eb99ffa31e99f0740999d39a8b99a96ef699a7df6a998ff080998af3f999890587993a6305992f409d9907b8ee98f0df749886f9ef981c1dba979656a29749932f97047a5c970011f096ec295d969ef43295cf48e895a9b0fc958b1c4594b4569093b4f316937bc7e4933492f792cbdb9a9299c6cb
  | 7, 12 => 0xb35d48eab32dd002b2df2d80b2c13eabb25f9167b1c24a7fb1a32fb5b151df95b11e3baab1144080b0b64245b0632387aff6235bafdf39f1afa095e0af6debc9af4ca8e9aeb1f0d4ae1e1c33adf88a58adeb3d0aadc0bf04ad5428b2ad49e388acf8891eac9d4b7eac65e7a8ac5d950eac5bd2c7ac2a84c5ac16f3faabc4f88bab8d39dcab40e85fab2fb116aafa63baaaf7b587aaa39cc6aa9420a4aa5056b2aa2558cdaa1d5a1ca9c9ca00a9ac6137a92d13a9a881cff4a7c9973aa791f733a6b7216ca696b787a668c145a626a7f1a5f12649a43281f9a3f43a8ba3120dc9a2feb719a2d7f20ba2d4b0bba2d128c4a2349ef6a1d88848a1bba7cca14e09a6
  | 7, 13 => 0xc1e0a159c1dcdf04c1cd4310c1b77b09c1894602c18604b2c1609695c1275bc5c0f7b388c0c99b53c047c27ebf9f4a40bf7ad17dbf4c849dbe8be309be34ffefbe16caf7be0edd4dbda6d551bd816734bd4bc386bd3c256ebd2c47f6bc8cd5b6bc7cbc86bc5c52a1bc21c0afbbc864ccbbc40b66bb70eca8bb623642bb0fcd8fbb0557aabace1b3bba7e2584ba5aac42ba4e8a93b94cd0e8b9375b9fb9113bbdb8f1c043b8d0c4b4b89a4bd5b81bab46b78e6097b777c4cfb72d5cdeb6fad843b6c19e31b6a0808bb6783b91b5efae6cb5dc57bcb5b165e7b5a4d64fb5892d7cb55bb435b5582c3eb5179399b51290e2b500ac5bb4b86120b4098ec8b3cdb8f7
  | 7, 14 => 0xce08cc85cdacfc59cd938fb9cd886acdcd3d5fe9cd2dcdf1ccb0237dcc88d239cc660926cc478247cc446739cc3dd6abcc057ca9cb82671bcb63756fcb214f4fcaf61bb6caeb4cdeca7fe95aca3cff01c9ca8ba8c9b46058c99f3ed4c98436c4c945605bc90df1b9c8c84686c8bb1e6fc89102e4c863d337c861f688c825cba5c820d431c813aa97c800b15fc79bbfaec7846e85c75b8179c6db6c58c639282cc60b70a5c5c6048cc5bcce23c5bc3e39c5bbbe75c5a4a0ebc5687563c56630fac55a2346c53386e3c53154c8c506b13dc4d47b91c4a55fa2c4a27a40c4972eefc403ad38c3d0f86dc2f1178fc2d5e48fc24e5a2fc2392c1fc220d8d2c1ef4465
  | 7, 15 => 0xd969bdaed95a882ed92f797bd8c49050d8c02ba6d8b84927d8b3a6c1d8b01189d843d19dd8112786d7b21c34d79fc674d74b9fccd739dc77d72631afd6ecf6dfd6e6c563d6cee20ad69fc53ad69e4447d654ba97d64c5e49d63069a2d627f433d600ba5dd5fe0f03d58069dad4fca1f7d4c81b18d475fa2fd46a395dd43ee6d4d41b73c1d40d082cd3c8e790d39c51fed3984e2ad31ed56bd2cd0fbfd2c617f7d2bbd396d275bea4d202a09cd1d9204fd1bba3cbd1b12bfdd130158dd10f2d3ad0e5cc5ed0e5aa67d0ca075ad0563805d020475cd008803ecff37eb9cf8088dccf64d7cccf39f344cf007eb0cefcf6b9ceeac8afceb75b5dce763cc4ce0d269d
  | 7, 16 => 0xe4b2b810e485ba91e411372be3db78dee3ce679fe36cade1e3592ad3e2fde7ffe2f3e19fe2a40986e243d4c0e2269ec9e1ed4496e1e899f6e1da975ce194fc00e16b748fe16874dae160f4f3e13de105e0f8803fe08e32fbe030be83e01b008cdfdd4bbcdfc005fcdf7e4a35df565032df4ebc90df43a9c9df358e02df1b774edeea97d0de50faa1de1a2cf5de096a95ddf24ff3dd777b33dd5b9cdddd4a099fdd455094dd3d3700dd191330dcf620c1dc9f5b07dc348dbadc2300fedc198727dbbbd8b2db8b9fa6db8828b0db57c61adb3f4a84db2e107ddae8fa02da78f9f4da706628da222d67da17b84ad9ec8cf9d9cd7083d9c766add9c529f5d98405e5
  | 7, 17 => 0xf1ee5b8bf1e89c18f0dc726cf0b3f493f05630cdefc08131ef5f6388ef55f99cee9f484bee936416ee84adb0ee694049ee5c41c7ee587d50ee0f2c2aee0bb120edb1d2a7ed853575ed2790bbed145c1aed0991efeca061deec1a5c24ec1a55b1ebcdba36eb50b2f4eb477ce2eb1ba777eb1411dceb07a909eae07d5bead474f3eac536a7eab89a10ea5ac554ea34180eea2a57a9ea29406fea0e9b62ea03d252e9d2a346e9ca9782e95de944e92cd22be9220671e8d3dd55e8bdf12de8b96856e87e4c4ee7e1bd1ee7ce666ee776c717e74bdd42e74256dbe7014dfae69c1567e668c321e64d13a5e603d098e5d3c32de542d710e53031e4e4f43369e4c4065c
  | 7, 18 => 0xfef7f654fee7a18bfe8e9fb3fe85ecddfe3e28e3fd9c6aa0fd3d5f87fcb7da38fcb043e9fc792c06fc6db308fc67ec09fc5978d2fc3b89e7fb9fd784fb914d86fb71f144fb44f4a7fb0291e7fa6d2ca9fa5467bafa4772e4f9f3480af9d88315f9c1622cf992519bf9573119f926833ff8d8aad7f8aa079bf88aecd1f880d5c3f87c35dcf85763bff7fd7f57f7c4f1aef7aedcd5f7ae3510f7a652a3f78595cbf766e720f70fa131f6be1b59f6ac0842f6650233f65173b6f5f6599df5ef30d3f581aa29f4cad83af4ba701cf4a16f80f48dc47df412e784f3e928d1f39be306f380d692f335e1abf2c866d9f2801299f264f621f25e5fc3f2536c16f2366f09
  | 7, 19 => 0xffcfb59f
  | 8, 0 => 0x13d5d67113b9b29913b0aa6913a622901398ef5013172ba712d340b412afea6012859ef0127e0843120d0f3e12034bf411f2fca411aa665d1134d98b10fb98ac10cf47f7105fae6e100673930fd78a7a0f5b4b4d0ebf39420e5087eb0d1f0d050cd5cba30ca67d530c96cc030c8c6ab90c7ea7a60c5d09e50c51f0e90c3965cf0b0609310ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609de22d10958a75709362f25092d7b59090539cd072f7f9a06eb5efe0681adb40542e9eb05133d1404c06354040b579703ec7ec8039fa6b50335e21d030b9f2e02c61e3b029f3d030223e0970207384501dbcf08012c952501203cb50028e6e600274461
  | 8, 1 => 0x28d33cda28ca801e28c93b4a2770017726c984a326bddde3263c19f42629e4ba2603f20d25eb3ab6252c39f925050bbd24bbdf5924582c84242898c823c8f7f122e2f89f224ab55922406769213adaef212e288e211ed87820d53b2f20d44a152073dbac204a082920413c611fdcceb81f6c42e51f598dcd1f233dd11f1de2f31ee09f861e1f0c7f1d6cc1251d4bb7dd1d29cf891d12c60c1cf51ab41cb620801bfa5e071b7a5e6c1afe2ed51a8a871e1a69146e1a64ce4919d9378519cec22119adf713196f8b13194af0fa191da05119056fde18d249fc17beeb92179e9253168f19c1166078f415ecdf7b15c9f8f414e4c6381472a59a143b447a13e03d40
  | 8, 2 => 0x394f0793392c4c5d38fa1ff638b5980337db8c59379bce5137839df33758d8c136c21e2336703f89360b263135fd6649351f28e73517af4534f241283415ef49340a2dc333fa8a6f33b1eab83380ffa73320e7c332c6f131326090e2321af59831e4c1ee31caa44b31b11721316461b0315b8c383157935130f8a76830be63352fd2bb572f636d592f407caf2ee480802ecb0af82e8161812e5ad0f42de250752d9c2f0a2d8fa4172c75d4d22c6412602c54b4db2c07c3d52b7606152b6edaf12b6276682b61d0852b57d14a2b1fd4852adb030f2a92cbe42a68cb132a4383fa2a23fcd82a134ad929cf964b299e18fb2993b03c29488055292cd5a028e43b1e
  | 8, 3 => 0x4f23b3f54ef8d9b44ee79c974ecd20774ea4dd984d8b8bdc4d654bd94d6518eb4d625a1e4c976bcf4c197ce34beff0934bc1e32f4b8cf7014b7de22049d14abc4982a83a497785d248c49ed048812873485d335648262bfc4824f9f147fcc98a47aa8650479eb2bf4747e7a84729fcca465611ed462e36a1460f7327454ab35b451c491b44cc331244a1f9124464ac9d431145a44273a13c4210a9cf41f729fd41bedf3841a8ab9b416b83fa41579f7d4129e34b40bb73743f6bf1183f3c68383ea9d6383e8e344a3e70b6583dc259163db6d5af3d421e443c82caf53c1a0eb13bef7fd43b6409d33ac240543ab903833a4da21a39a231d33958a0f3394fb8b4
  | 8, 4 => 0x62407f8b623d59bb61c4ca0961aab76f619d587e61437d3a612176f460de9ed75ffebdc45fe8db155faa0f485f42f66a5ed814615ec4e5225e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c09abb45bd7019d5b77f64b5b104e755b03cc9f5aec5f875abc8ed05ab1743c5aa50f235a659f515a3189ca5a126cd75a079d6d58d9d41758afec955709eed656cab36256bc14ea555817c954faa4b653af9a6d5398c6f2536d36bc53203740530624a652ffcd5b52f4ce4052d9dbb352c74340528778155259d3f65214412e51e8ca4851b693ab518776db4fd860234fd261444fb656414f3dc68f
  | 8, 5 => 0x7432ac4a74211ddd73f2d57473ed845973d6544573c806ee739aba4d72ddcc4d723112c271d18b37712eded371246430709007b3700d6a296ffb47d66f7703606efb5b9c6ecbe70b6e9f6f316e6019a66def1a866dedef186ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba5f3e66ba28d866b6945db6aad1ab569a020e96990f250698745fb6905f1de68cac95767c3833566c3c21666a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a65a071736589e6d0657e3cb1655ad617648b31c7642c250c630983e062e151656256236e
  | 8, 6 => 0x873a781287229b2986b3f4e8869920c38679d8ee863e8dca85618e7784c7ef06848e733984554d61843c13038379858d8335bccb8315e72a82912c538245fc6c81a96b4a81825f16817d0fd480bf2f29808328c380761e00805cdfa18059a2527f4e6f717ee8f9c37e66cd0b7e5546467e439ce07e29b6107e29734e7dbe67387c6652a27bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b4f81ea7b0410d47a915ed17a72d5957a4a86af79fca58d79eed83c79eac4a4796de2c77947844078bbf1df78684b4e781bbe8877d546257761408c775fe21d77039448768084537656ba3b7610422375ae762f75a338447506df3b7433b9e7
  | 8, 7 => 0x99563c299953801d98a02c339856c76d980b978697f29c199749932f973ed5bb971d1063971b78fa971576b396bfd52d96135d6e95f61702958b1c459575775e9462b9ff93ef512a93b4f316936e5d7d92962d02924c0e4492271bc392251e76916cbbed913ca0a890f3b9b090e1f93d90bb5efa904481bd9016997d8fd5b8278fb8059a8f7e85b78f0d1f5a8ebfc4d98e9eb3de8e51afca8e2d228d8d9263128d8d8c8c8d7050208d2ca4e58cf9d90f8cf5db518ca08ee28c99d4578bfe1f158bf9ac1f8bd5dd3d8b313f378af95f2b8af104c38addefd28abc432d8a80765f8a59084f8a31c075891d8b73890870db888c16d2887fc317878f7c00873abcfc
  | 8, 8 => 0xae320383ae04ca34adeac070adb40031acf8891eac857047ac6a2aeaac0707d9abb93d63aba938e9aba72f48ab8d39dcab8343f3ab346810aae93829aaab0016aa8f5ebaaa83b7faa920f00ca9167427a7451c10a7325707a729c84aa707e295a6ccf1cda6c36e48a69ea38aa699b8eba641cd3da6132c8fa609bc34a51d260fa5131d6fa4f402a5a3bc95ada37e26e0a2dc573ea2856c09a22ad984a1eabffda1893cd7a1227608a0996627a0580e3aa02f27bea01ea3699fdffdca9f7083209eb37de09e7fde839e57715f9ddc40279d7dd3be9d74f3089d5b548d9d4346a79c702a6a9b2729919af4a6149ac5a49b9a6fb1559a24df759a1ae87b99f35381
  | 8, 9 => 0xc35c2706c31a71ffc2f82f95c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fc007f3c7bf6310eabf4b6b8dbe9151c1be3cff8dbd919daabd29a123bcfa3e40bceb6dddbcb47917bca76cc7bc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cba0ff7aab9b6b765b97c442db94a71c2b9344ae2b917cd8fb91526ddb8a6039ab816bc4ab7f3667ab77b7096b777c4cfb7304f88b6e81122b6b9fdb8b6b87180b6ad522db54ee1f2b3a73663b38e477eb38388a0b36f1e86b359fd8cb3294770b2fc440cb2eae545b270e6dfb21132e4b1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eafe6373aafdf0f0d
  | 8, 10 => 0xd88972f7d866e599d76b586dd7575791d744e4e4d64c5e49d57b2f68d54d50f2d4f48d21d4950c5cd4555e61d4289873d4029aa7d3dcceafd3c2bc15d33a43c5d3261dd9d303e22ad2ef3c3dd2e7ae7fd220727dd2093797d170931fd157a9bfd134612bd0ca075ad0a58c92d08ef8b3cfe6bf07cf7e006acf1e1ca8ceeac8afcee4c0d7ce88a557ce21b05acdfdc547cd75390ecd3d5fe9cc498e70cb9ed109cb56f0a8cb0bf4d2caada87dcaa8a944ca6f605dca30b375ca247a61c9c5b1c5c9a9074bc99f71c2c95ae30ec93813c2c8056c20c7d6cdfec78ef939c74fc98cc749d4ecc712a95cc6fce2b0c5abd254c57e8c6bc4c3a943c397e1d1c397ce49
  | 8, 11 => 0xec628b55ec4d3744ec49cb77ec02065ceb9a0147eb96dffceb6e52dfea5ac554e9c11186e9b0e5b2e98d012ee955a311e90c618ae8d3dd55e7b46f4be7a23e5ee6e03b4ae6c9add1e6b6c017e6666fb2e646e807e60659a2e5ccdce0e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e4491768e3e7eb29e3db6be9e39c45fae1b418c1e1424fc0e02ff8c6e01b008cdffc3c88dff6d8e6dfdc66f4df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5dd836026dd2676c2dcdb46dbdba8f6f6db9cc1d4dab46ea1da67937eda3bba91d980a4dad96314cbd92f797bd8d3cd99d8bf007fd8a058a1
  | 8, 12 => 0xffdc5800ffa59132ff42f187ff27f417ff26a433ff11ddb5fea82cddfe1aa226fe02d276fcfd74c7fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa3b72c5f9305a69f891dd94f88aecd1f8213c27f7e6f7f4f7c4f1aef7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f52ca743f4ea3e47f4e5aef1f4abbd70f4a87c20f4a27137f43ab31cf39a63bcf2d80fa1f28e22a6f2806609f2301733f1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0c94cbff07ed1b1f06e3af4ef83ac5cef56e089ef463ff4eee682d4ee9ef714ee936416ee43f5cf
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe01b008cdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa4f402a5a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ffff000000000000ffff000000000000ffffffffaa00aa00faf0faf0aa00aa00f000f000f000f000f000f000f000f000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xfa00fa00fa00fa00fa00fa00fa00fa00fffffffffa00fa000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00ffffffffaa00aa00aa00aa00aa00aa00ff00ff00ff00ff000000000000000000ffffccccccccccccffffccccccccccccffffff00ff00ff00ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000fa00fa00fa00fa00fa000000fa000000ffffccccccccccccffff000000000000ffffffff00000000f0f0f0f000000000ccccccccc800c800ccccccccc800c800ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000
  | 0, 3 => 0xccccccccccccccccc800c800c800c800fcccfcccfcccfcccfcccfcccfcccfcccfaf0faf0faf0faf0faf0faf0faf0faf0ff00ff00fa00fa00aa00aa00aa00aa00f0f0f000f000f000f0f0f000f000f000ffff0000ffffffffffff0000ffffffff5555555555555555555555555555555505ff05ff05ff05ff05ff05ff05ff05ff
  | 0, 4 => 0xffffccccfcfcccccffff0000f0f00000ff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f0f0f0f0f0f0f0f0000000000000ffff0000ffff0000ffff0000ffff33333333333333333333333333333333f000f000f000f000f0f0f0f0f0f0f0f0fffffffffa00fa00fffffffffa00fa00fafafafafafafafafafafafafafafafa
  | 0, 5 => 0xff00ff00ff00ff00ff00000000000000fffffffffffffffff0f0f0f0f0f0f0f0cccccccccccccccc0000000000000000cccccccccccccccccccc0000cccc0000ffff0000fafa0000ffff0000fafa00000000000000000000fffffffffffffffffa00fa0000000000fa00fa000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 6 => 0xfffffa00fffffa00fffffa00fffffa00fa000000fa000000fa000000fa000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffff0000fa000000ffff0000fa000000ffffffffffff0000ffffffffffff000000000000ffffffff00000000fffffffffffffffffafafafa00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 7 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffcccc00000000ffffcccc00000000aaaa888888888888aaaa888888888888ffffffff00000000ff00ff0000000000ccccccccccccccccc8c8c8c8c8c8c8c8fafafafafafafafafafafafa00000000ffffffffffffffffffff000000000000ffff0000ffff00000000ffff0000ffff
  | 0, 8 => 0x3333333333330000ffffffffffffffff0000ff000000ffff0000ff0000003333333333333333000000000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffa00fa00fa00fa00fa00fa000000000005ff05ff05ff05ff55ff55ff55ff55ff00ff00ff00ff00ffff00ff00ff00ff00
  | 0, 9 => 0xffffcccc00000000ffff000000000000cccccccc88888888cccccccc88888888ff00ff00ff00ff00aa00aa00aa00aa00f0f0f0f0f0f0f0f0f0f00000f0f00000ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ccccccccccccccccffffffffffffffff
  | 0, 10 => 0xffff000000000000ffff00000000ff00ff00fa00fa00fa00fa00fa00fa00ffffffff00000000fafafafa00000000fafafafafafafafa0000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ffff0000cccc0000ffff0000cccc0000fa00fa00fa00fa00aa00aa00aa00aa000000ffffffff00000000ffffffff0000
  | 0, 11 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaa888888888888aaaa000000000000ffffffff00000000ffff000000000000ff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000f0f0f0f0f000f000f0f0f0f0f000f000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 12 => 0xcccccccccccccccc8888888888888888cccccccccccccccccccccccc00000000ccccccccc8c8c8c8ccccccccc8c8c8c8aaaaaaaa88888888aaaaaaaa88888888ffff0000aaaa0000ffff0000aaaa0000f0f0f000f0f0f000f0f0f000f0f0f000ffffcccccccccccc00000000000000000000ffffffffffff0000ffffffffffff
  | 0, 13 => 0xffffffffaaaaaaaa0000000000000000ffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00ffff0000ffff0000ffff0000ffff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fafafafa00000000fafafafa00000000ff00ff00ff00ff0000ff00ff00ff00ffffffccccccccccccffff0000cccc0000
  | 0, 14 => 0xfffffffffffffffffa00fa00fa00fa00fa00fa00fa00fa000000000000000000ffff0000ffff0000fafa0000fafa000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffcccccccccccccccccc00cc00cc00cc00ffffffff0000000000000000ffffffffffffffffffffffffffff0000ffff0000
  | 0, 15 => 0xfcfcccccfcfcccccfcfcccccfcfcccccf0f0f0f0f0f0f0f0000000000000000005050505050505050505050505050505fafffafffafffafffafffafffafffaff0000ffff0000ffffffff0000ffff0000cccccccccc00cc00cccccccccc00cc00050f050f050f050f050f050f050f050fffff0000f0f00000ffff0000f0f00000
  | 1, 0 => 0xfcfcccccccccccccfcfcccccccccccccfffffffffafafafafffffffffafafafaff00ff00aa00aa00aa00aa00aa00aa00faf0faf0aa00aa00faf0faf0aa00aa00ffffffffffffffffff00ff00ff00ff00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffccccccccffffffffcccccccc
  | 1, 1 => 0xffffffff00000000ffffffff0000fffffffffafafffffafafffffafafffffafafafa0000fafa0000fafa0000fafa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaafff0fff0fff0fff0fff0fff0fff0fff0fafafafac8c8c8c8fafafafac8c8c8c833333333333333332222222222222222
  | 1, 2 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaacccccccc888888888888888888888888fcfcccccfcfccccc0000000000000000ccccccccccccccccffffffffcccccccc8888888888888888aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffff00ff00ffffffffff00ff00fffffffffafafafafafafafafafafafa
  | 1, 3 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaaff000000ff000000ff000000ff000000ffff0000f0000000ffff0000f0000000ffffffffff00ff00ff00ff00ff00ff0055505550555055505550555055505550fafafafaaaaaaaaafafafafaaaaaaaaa0000ffff0000cccc0000ffff0000ccccccccccccccccccccccccccccffffffff
  | 1, 4 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0000000000000f0f000000000000000000000ffffffffffffffffffffffffffff0000ffffff00ffff0000ffffff00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f000ff00ff00ff00ff00aa00aa00aa00aafaaafaaafaaafaaafaaafaaafaaafaaa
  | 1, 5 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fa00aa00fa00aa00fa00aa00fa00aa0000ffffff00ffffff00ffffff00ffffffffffff00ffffff00ffffff00ffffff00ffffffcc00000000ffffffcc0000000000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 6 => 0xff00ff00ff00ff00ff00cc00ff00cc00ff00ff00f000f000ff00ff00f000f000ffffffff00000000ffffff0000000000ffffccccfcfcccccffffccccfcfccccc0000ffff00ffffff0000ffff00ffffffffff0000ffff00ffffff0000ffff00fffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000
  | 1, 7 => 0x3330333033303330333033303330333ffccffccffccffccffccffccffccffccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0cccccccccc00cc000000000000000000fffffffffffffffff0f0000000000000f0f00000f0f00000f0f00000f0f00000aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 8 => 0xffff0000ff000000ffff0000ff00aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00ff00ffffffffffffffff55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ff00ff00ff00ff00fa00fa00fa00fa0000ff00ff00ff00ff55ff55ff55ff55ff
  | 1, 9 => 0xffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddaa00aa00aa00aa00aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aaaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffff00ff00ff00ffffff00ff00ff00ff00ff00fa00fa00ff00ff00fa00fa00
  | 1, 10 => 0xffffffffffffffffcccccccccccccccc55005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffffffffff00000000cccccccc0000000005050505555555550505050555555555fe00fe00fe00fe00fe00fe00fe00fe00f0fff0fff0fff0fff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 11 => 0xfffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaff05ff05ff05ff05ff05ff05ff05ff05ccccccccccccccccffffccccffffccccffccffcc00000000ffccffcc00000000000000000000000000ff00ff00ff00ff33333333333333333030303030303030ff00ff00ff00ff00f000f000f000f000
  | 1, 12 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000ff00ff00ff00ff00fff0fff0fff0fff055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa5555555555005500555555555500550000000000ffffffff0000ffffffffffffff00000000000000ff00000000000000
  | 1, 13 => 0xfafaaaaaaaaaaaaafafaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaafffffcfc00000000fffffcfc00000000ff00fa00ff00fa00ff00fa00ff00fa00faf0aa00faf0aa00faf0aa00faf0aa00ffffccccffffcccc0000000000000000ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfc
  | 1, 14 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaafffcfcfcfc00000000fcfcfcfc00000000ffff0000ffff0f0fffff0000ffff0f0fffffaaaaaaaaaaaaaaaaaaaaaaaaaaaafafafafafafafafafafa0000fafa0000ffccccccccccccccffccccccccccccccffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000
  | 1, 15 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000fffffffff000f000fffffffff000f00000000000ffff000000000000ffff0000fffffffffffffffffafafafafafafafaccccccccccccccccffccffccffccffcc
  | 2, 0 => 0xfa00fa00aa00aa00fa00fa00aa00aa00ffffffff00000000ffffffffffffffff00000000555555555555555555555555fefefefefefefefefefefefefefefefefffff0f0fffff0f0fffff0f0fffff0f0fcfcccccfcfcccccf0f00000f0f00000ffffffff0000ffffffffffff0000ffffccccccccccffccffccccccccccffccff
  | 2, 1 => 0xffff000000000000ffff0000ffff0000ff00ff00fc00fc00ff00ff00fc00fc00fffffffff0f00000fffffffff0f000000000000000ff00ffffffffffffffffffff00ff00ff00ff00ff55ff55ff55ff5500000000ffffffff0000000000000000ffff0000ffff0000ffff0000f0f00000ffffffffaaaaaaaafafafafaaaaaaaaa
  | 2, 2 => 0xff00ff00ff00ff00ee00ee00ee00ee00f0f0f0f0f0f0f0f0f0f0000000000000fafafafafafafafafa00fa00fa00fa0005000500050005000500050005000500aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc000000ff00ffffffffff00ff00ffffffffff00000000ffffcccc00000000ffffcccc
  | 2, 3 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffaaffaaffaaffaaffaaffaaffaaffaaffff0000eeee0000ffff0000eeee0000aaaa0000aaaaaaaaaaaa0000aaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaacc00cccccc00cccccc00cccccc00ccccfeccfeccfeccfeccfeccfeccfeccfecc
  | 2, 4 => 0xffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 2, 5 => 0xaa00aa00aa00aa00aa000000aa00000000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0000ffff3333ffff0000ffff3333ffff0f0f0f000f0f0f000f0f0f000f0f0f0000fa00fa00fa00fa00fa00fa00fa00faaa00aa00aa00aa00aa00aa0000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 2, 6 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000ffff0000f0f00000ffff0000f0f000003333333333330000333333333333ffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffffffff00000000ffffaaaa00000000ffffff00ffffff00000000000000000000ff00ff00ff00ff00ff00ffffffffff
  | 2, 7 => 0xffffccccffffccccffffccccffffccccaaaaaa00aa00aa00aaaaaa00aa00aa00cccccccccccccccccccc000000000000ccccccccfcfcfcfcccccccccfcfcfcfcfaf0faf0faf0faf0aa00aa00aa00aa00ffff0000ffff3333ffff0000ffff3333ffff0000fffff0f0ffff0000fffff0f033333333333333333300330033003300
  | 2, 8 => 0xffffffffffff0000ffff0000ffff0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffffaaaaaaaaaaaaaaaaffffffccffffffcc0000000000000000fff0ff00ff00ff00fff0ff00ff00ff00ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff00000000ffff0000aaaa0000ffff0000aaaa
  | 2, 9 => 0xf0f0f0f0f000f000f0f0f0f0f000f00ccffccccccffccccccffccccccffccccffff000000ff0000ffff000000ff0000ffff0000ff000000ffff000000000000fac8fac8fac8fac8fac8fac8fac8fac8aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffff
  | 2, 10 => 0xffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555ffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafa0000cccccccccccc0000ccccccccccccff00fc00ff00fc00ff00fc00ff00fc00
  | 2, 11 => 0xaaaafafaaaaafafaaaaafafaaaaafafaffffffff00000000fffff0f000000000ff00ff00ff00ff00ff00ff00cc00cc00ffffeeee00000000ffffeeee0000000033333333330033003333333333003300fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff0000000000003333ffffffff00003333ffffffff
  | 2, 12 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccccccccccdddddddddddddddd55445544554455445544554455445544aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000fffffffffcfc0000fcfc0000fcfc0000fcfc0000
  | 2, 13 => 0xffffffff00000000ffffcccc00000000ffff0000ffffffffffff0000ffff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccff00ff00ff00ff00ff00f000ff00f00003033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcf
  | 2, 14 => 0xffffffff00000000fff0fff00000000005550555055505550555055505550555000f000f000f000f000f000f000f000ff5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0ff00ff00ff00ff00ff00ff00ffffffffcccccccccccccccc00cc00cc00cc00cceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefafafafafa00fa00fafafafafa00fa00
  | 2, 15 => 0xffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff0000000000000000000055555555555555555555555500000000fafafa00fafafa00fafafa00fafafa0005055555050555550505555505055555fcccfcccfcccfccc0000000000000000fffffffff0f0f0f00000000000000000
  | 3, 0 => 0xffff0000fffffffffffffffffffffafac8c8fafac8c8fafac8c8fafac8c85555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbff00f000ff00f000ff00f000ff00f000
  | 3, 1 => 0x8888cccc8888cccc8888cccc8888cccc00000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff000033333333222222223333333322222222ffffffffffffffffff00ff0000000000ffffffffff000000ffffffffff000000ffffffffffffff000000000000000000
  | 3, 2 => 0xffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaa33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffffffff000000ff000000
  | 3, 3 => 0xaaaaaaaaaaaaaaaaaaaa0000000000000000000000ff00ff0000000000ff00fffffff0f0fffff0f00000000000000000ffff0000000000000000000000000000ffffffff00003333ffffffff00003333ffff0000ffff5555ffff0000ffff5555f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0
  | 3, 4 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa0000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff000000000000ffff0f0fffff0000ffff0f0ffffffffafffafffafffafffafffafffafffa00000000000000000000ffff0000ffff
  | 3, 5 => 0xfcccfcccfcccfcccf000f000f000f000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff000000ffff5555ffff0000ffff5555ffffffff0000f0f00000ffff000000000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 3, 6 => 0xffff0000ffff00000000000000000000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 3, 7 => 0xfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333ccccccccffffffffccccccccffffffffaaaaffffaaaaffffaaaaffffaaaafffffffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff
  | 3, 8 => 0xaaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0f000000000f0f0f0f00000000ffaaffaaffaaffaa000000000000000000000000555555550000000055555555ffccffccffccffcc000000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee
  | 3, 9 => 0xffffffaaffffffaaffffffaaffffffaaff000000ff000000000000000000000000000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffcccccccccccccccccccccccc
  | 3, 10 => 0xfff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ffccccccffccccccffccccccffcccccc
  | 3, 11 => 0xffffffffffffffffffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0
  | 3, 12 => 0xffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa0303030303030303030303030303030300000000000000003333333333333333ffffaaaaaaaaaaaaffffaaaaaaaaaaaaccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0
  | 3, 13 => 0x330033003300330033003300330033ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ffffaaaa00000000ffffaaaa00000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc
  | 3, 14 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f0000000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa000f0f00000f0f00000f0f00000f0f0000fff0fff000000000fff0fff000000000
  | 3, 15 => 0xffffffffffffff00ffffffffffffff00ffccffccffccffcccccccccccccccccc00005555000055550000555500005555fffff0f000000000fffff0f000000000fff00000fff00000fff00000fff00000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00
  | 4, 0 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000aaaa0000aaaa0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000fcfcfcfcfcfcfcfcccccccccccccccccff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc
  | 4, 1 => 0xfcfcfcfcfcfcfcfc0000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0
  | 4, 2 => 0xffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffcccccccc0000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfc
  | 4, 3 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fff0ff00fff0ff00fff0ff00fff0ff00
  | 4, 4 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x400c02004005
  | 5, 0, 0 => 0x110500f01c00501013008010340060000403c070480050100800c070040060441000c020040060000403c070040e50240401c010340560000401c010300b50280902007018056
  | 6, 0, 0 => 0x440a0240801c06001c000440a0400f01c006000110401d008230018000441008801034006000210100f01c01001800044140202001c006000110400f01c1f001800044100201e07400600011040070041c0018000440406c01034006000110680f01c01001800044140200706400600011010070041800180005c1601c01018056000110401501c010018110401300801034007
  | 6, 0, 1 => 0x110100f01c230018000441000430060006000040bc07004060158110102e008010340070002a04410074020058000441003c070002d6000110400f01c2c0018000442b03c070040060002a0441003c0708d800084100a407004006000110500701828001800044270200701800600010098070040600180004016094010180560100801c130040d001c000440f01c01090006
  | 6, 0, 2 => 0x40f0070040602d8040201300801018007000110400f01c3b0018000440407402004006000100203a01c01015800028390200701805604409010070040d001c000440801c01018386000110dc3601c0100180004407004180900060001002025004350158000443403c07004006000330100f01c010018000400f01c010c8006000110400f01c010c58000a8110500801c066
  | 6, 0, 3 => 0x1102007018470018000444603c07004006000110400f08c300018000441003c07000456000440400801c010198000441010c01018006000110404201c010018000101601c010180560001001c0106032001800010070040d0140b60001104007004410018000441010007004066000100203f004060018000a8110100f01c0160001104007060000b58000f810020070f4006
  | 6, 0, 4 => 0x100205501c011518000441014c1d004006000111480f01c010018000a811040220040d600011040071442300180002007004061400060001105008018300018000441d008010900060004f02007004060018000441001c4e134006000110400f130010018000104b01c010184a6000110400f01c010018000441003c490040060001103c0708c240018001202a0441003c076
  | 6, 0, 5 => 0x10074020043200180004414020071740060005c16c07004061698000441006c01034006000110100f0043000180a0100801c060140b70001104007004180018000404b164010184a6000110400f01c5800180004410074020002d60001003c0708c320018000a81103c070042460001103c07004570018000441015807004006028040200703400015c000a8110400f004306
  | 6, 0, 6 => 0x110400f188010018000440403c070002d6000110e40801c061858000440401c01144006000110400f094010018000a81003c070043260001103c07004600018000441003c070044a60001402007018320018000441001c010300b60002a0441003c070b58000441703c07004006000110205f004060018001780801c01018006000110280403c070018000a81104007004516
  | 6, 0, 7 => 0x110500801c0d0018000405503c07004006000100206a01c010c58000440f004300900060001104007004061a58000f81003c07004006000111a00801c060018000500801c060000560000a1700801c060018000441003c0708c006000110400f01c670018000441003c071980060000403c07004320018000441003c071940060003e0400801c640018000446303c07004006
  | 6, 0, 8 => 0x110400708c180018001b81003c070040560001103c07090000b580004410020010186d60001101c01144240018000680f01c010c80060440a010070340002dc000100f01c01000056000110400f0c0000b58000a8110400f01c016000110400f01c4e00180004407004061b0006000110400f1ac0100180004414020070180060003e0100801c3d0018000100801c01030006
  | 6, 0, 9 => 0x111e00f01c01001800044101dc07004766000111d40f01c010018000405c03c070040060001001c01018740018000447301c010180060001104007144000b58001184b01c010184a6000110400f01c720018000400801c01018716000110100f01c010018000447003c070045a60000f01c01090320018000441001c011346f60001003c010c0320018000441003c070040e6
  | 6, 0, 10 => 0x441003c07048006000110400f16401001800120110400f01c006000111ec0801c010198110400800c07004007000110400f01c7a0018000400f01c320002d60001104002004790018000a811040070041860001001c01144320018090100801c01018057
  | 7, 0, 0 => 0x110400801c012140070001104008210070040070001104083004060c00b700011040070184d19c0070001104007198060a00070001104007034230a0007000112080700406204007000110102f01c01018007000800f81002007018007000110207f01c0609000700011040080b80608c7e70006e05c0801c010180570001002020154070040070002a04410020070047d700011040081f0070040070000401c01018280c8007
  | 7, 0, 1 => 0x10020070048c0c8007000100208b01c010c8007000110408a0080608c0070001104007018670a0007000110400822407004007000110400801c0622000704410010070040d0000b8000110100821c070180070001111808004060c0007000110402e004060a07e7000110404b03c07004007000110400801830000457000110680801c01018007000110402003c010c000700086040081a80700400700011040070184d08c007
  | 7, 0, 2 => 0x110200608c30090007000940441002007018007000110200701824000457000480a8110400801c937000110800f01c01090007000111c01003c07004007000110100801c01248007000480a81104008018307000111c00801c012485a70001120c07004060900b70002a04410020250040670001104008094010d4007000910104b01c010180070001104008240070040070008f0400801c01018007000112380823407004007
  | 7, 0, 3 => 0x3e04007004060a0007000110283902007018007000110409c01c010180b7000110400801c01030007000040200700419000057000110400801c0126c007000110400801c010600070001104008268070002d7000000441003c010c00060001102007004062640070001104008064300002d70002a04404020070182d7000110400801c98018007000110281002007034007000110400801c97258007000110400801c06000957
  | 7, 0, 4 => 0x1102007064240002d70006e0400809401018057000110281002007018007000040202001c010000570002a0441001c010340b7000110100801c010184a7000480a811020070182470001104008080300002d70002a04410020620040670002a044100202001c01700011040080800713800700011004060c0280900070001a02007004190c8007000110400f0b80700400700011040080e8070040070002a0441001c020040d7
  | 7, 0, 5 => 0x110204c00406090007000110400801c0125c00700011040070040628400700011020a001c01090007000110100801c011f40070006e0400801c0106405700011020070049f15c0070002a04463020070040670001118c0801c4e01800700011020070040609000700004020070040615c0070001a0202001c010c8007000110409e03c07004007000112740801c01018007000000440f01c01090006000110408a03c07004007
  | 7, 0, 6 => 0x6e0400808007004057000040200704c01018007000100209a01c010c80070001002001064300c80070002a0100801c010183270001104008004640c00070001104007004062a40070001104008004062a00070001129c0829801018007000a50100801c01018007000110202001c240002d70002a0441005807004067000a402007004060c8007000110401601c010d400700011040a300406288007000101700801c01248007
  | 7, 0, 7 => 0x11040a003c070040070001102007004640900070001104007004af0a00070002a0441001c010342870001104008004ae0c00070001101008094010180070001002020004300c800700011040082b407004007000112ac07004062b0007000910404b01c7a018007000110400f01c01000057000112ac9e004060c0007000110e40801c010185a7000aa0400801c010180070002a04410020071980670002a0441002007034237
  | 7, 0, 8 => 0x112d010020070180070001102007004062cc007000110ac0801c01018007000040200701823000057000111180801c060002d70006e0401601c01018057000110402003c070002d70002a0441001c010184d7000111c00801c010645a7000112c80801c01018007000a51b810020070040670001114808004060c0007000110408301c0602c2d70000801c01064240c8007000b1020b0004060900070002a0441002007018677
  | 7, 0, 9 => 0x2a0441001c010182870001104007004b80a00070006e0400801c660180570001104007138060a0007000111c008080070045a70001104007004350a000700011040b701c010180070001a02007018230c80070001102852020070180070001102007004ae09000700011040b601c010340070002a0441022802004067000b50400801c010180070000808007004240c8007000100207f01c060c8007000110100700801034007
  | 7, 0, 10 => 0x2a04408004060c024700011040be14c0701800700011020bd004062f0007000110400801c06128bb700011010070040d0000b70002a0f810020070040670000401c0101828000057000110400801c7a0184a700011020010183015c0070001104008080071c8007000000441001c01144006000110100801cba00406700011040060c0280002d70001129c082e401018007000110100818801018007000110100808007004007
  | 7, 0, 11 => 0x1020c07004060c80b70001104008280070002d70001104008004c60c0007000c50a811040070040d7000110400801c01310007000910404b16401018007000c304410020c20040670001104020304070040070006e0400801c0608c05700011040081302c018007000110400f0d807004007000000441003c070002d60001105004020070180070001104007004063000070001a01c01018280c8007000110400801c062fc007
  | 7, 0, 12 => 0x4602007004060c80070002a0441002007004cd7000100200608c300c80070001002007018320004570001102007004cc0900070001104007004cb0a00070001104008004ca0c0007000100800f01c010c8007000110405b01c01034007000113241001c01034007000110101601c0101800700011040c808007004007000101700801c010640070001101c060a0240002d70001104008130060002d700011020070040631c007
  | 7, 0, 13 => 0x110400801c0134c00700011040d201c0101800700011040d1004060a00070001102007004c6090007000111e00801c01064007000330100801c010340070001104008004063400070001017008080070040070001104008160060c00070001133c0801c01018007000110400801cce018007000110100801c66018007000110100801c0d08c0070003e0400801c0132c0070006e04007004060a0057000112ac1003c07004007
  | 7, 0, 14 => 0x1104008164010184a7000110100801c0619c0070000801c0608c240c800700011010070040d0a00070001102007004ca090007000110400f01cd7004007000110400801cd608c007000480a81002007018327000110400801cd508c0070000402007004d4018007000110400807807064007000110405b01c0101800700011010080b8010187e7000110400f0a40700400700011020201d40700400700010004060c0280c8007
  | 7, 0, 15 => 0x436c0801c01018007000330100801c01018007000110400f01c010000b70001102007160060900070001104007004063680b70001002007004060c8007000110400801c01018317000000400f01c010c80060001101007004061340070001002007064320002d7000110400801c06364007000111e00808007004007000b1040082c0060002d7000110400736001034007000110405b13001018007000111c00801c0608c5a7
  | 7, 1, 0 => 0x1104008080071e8007000910404b004060c0007000100202001c320002d7000110400801c0137c007000110400801c0137800700011040dd01c011f4007000111c007004060a05a7000110108a0080101800700007004060a0240c8007000100204c004060c8007000112ac9e01c060002d700010020a001c010c8007000111180801c012300070001104007004d60a00070001104007004d50a00070002a044dc0400801c067
  | 7, 1, 1 => 0x1105c08004060c0007000110400801c013900070002a0441002007004b870002a0441002007138067000110400801c0138c0070002a0441002007004357000110400801c01388007000910441003c070040070001104008004920c00070001002007004063840070001102804020060c000700048044100200706400700011040071c8060a00070001102804020070f400700011324e001c010180070001101007004060a0007
  | 7, 1, 2 => 0x1102007018570002d700011020070049209000700011040083ac07004007000111c00801c01018ea7000110400801ce90180070001002007004640c80070002a0680801c01018327000101700801c0608c0070002a04410020e801c067000e70400801c013980070009112c070040609000700048044100202001c007000110400803c0708c0070002a0100801c010180570002a04410394070040670002a04410020060c02d7
  | 7, 1, 3 => 0x1002007004ae0c800700011010083bc07004007000110400801cee08c0070002a0441002007004cb7000111e00801c0608c0070001102001018301800070001017007004060a0007000ed0400801c01018007000ab27807004060c80070001104007004060600070002a0440801c060902d7000e70441003c07004007000110400f01c010a00070001104008164010640070001104008004060c04a700011040ec01c01018007
  | 7, 1, 4 => 0x1104007004ee0a000700011040be03c07004007000113d40801c01018007000111e007004060a0007000110280801c061800070001102007004060904a7000110100801c013d000700011040083cc07004007000110680801c0106400700011040dd0800700400700011010f2020070180070005202007004060c8007000113c40801c010180070001002007004063c00070001104008004301f40070006e0400801c010d4057
  | 7, 1, 5 => 0x801c01018570c800700011040071e8060a00070001001c060a0320002d7000fb0100801c0101800700011020070047d0900070001a02007004063e800700011040f903c070040070001106808080070040070001104007064230a00070002a04404020070040d7000110401e01c060a000700011040080740200400700011040f802007018007000110400801c013dc0070002a04008004060c032700004020f601c01018007
  | 7, 1, 6 => 0x101020070040615c0070002a0440402007004067000110400801d00018007000110100801c012e0007000110100801c4e018007000113fc0823407004007000110100801c010d4007000110400801c01018fe7000113f40801c010180070002a0200700406090327000110402001c230a0007000113f00801c01018007000112900801c010180070002a0441002007004d670002a0441002007004d570001002007004cc0c8007
  | 7, 1, 7 => 0x110400842007004007000110400841c07004007000910404b01c060002d70001002007004ca0c80070001140c1003c07004007000110202500406090007001060a80402007004067000110400801c011e4007000480441001c060a0007000110400801c01414007000110410403c070040070001002007004c60c80070001140c082e4060002d70002a04410020071c80670001101008018300002d7000110400801d02018007
  | 7, 1, 8 => 0x1101c020040d0900070001118c08004060c000700011028100202001c007000110100801c0132c0070001105c0801c060002d70010d0100801c010180070010c04410020070040670001002007160060c8007000110410b01c010180070001104001034300000b700011040081640608c0070000402007004060010a7000114240801c01018007000110400f01c011f400700011040081fc07034007000110281002007064007
  | 7, 1, 9 => 0x110408301c010340b70001101c01034240000b7000910400700406444007000110407c01c010a00070001002007004064400070002a0450f020070040670001104016004060c0007000110410e01c010180070002a0405c02007004067000110680801c0608c007000210441003c07004007000110206200406090007000110202001c010900070001104059004060a00070006e0100801c010180570002a044100200f01c017
  | 7, 1, 10 => 0x110405301c010340070002a0441002007004ee70002a04478020070040670001106807004060a00070001102007018600002d7000110400801c01450007000110405b01c01248007000111180801c01034007000110400801c0144c007000114480801c010180070001104008198060c00070001104008034230c0007000110400801c0d00045700103020b9004060c8007000110400801c061282d70000402001018300c8007
  | 7, 1, 11 => 0x110402003c070040070001702007004060c80070001104008018670c0007000110100845801018007000110100801c013580070440a0100801c060000b80001104001034300a0007000110408301c010180b7000110100801c013540070001002007004920c80070002a04410020070642370001104008454070040070002a044100201e01c0670001105807004060900070000a0100801c060c8007000110400801c7d0002d7
  | 7, 1, 12 => 0x1104008094060002d70001104001018300a0007000110ac0808007004007000110202e004060907e70002a044100202001c2370002a0441001c01064287000110100801c72018007000110400745c01018007000110200719806090007000111180801c01018007000110200703423090007044100200704c0103400800011040010184d0c00070002a04410020071e80670002a0400801c060c82d7000480a8110400801c0d7
  | 7, 1, 13 => 0x110400801c9708c007000000441003c070040060000801c01018600c8007000110400801c014680070001102007464060900070002a04410080070042870001101c010184d0900070003e04008004060c0007000110401d01c010000b7000480a8110400801c067000910404b01c012300070001102007018670900070001002007004060c84a7000110411803c070040070001101c0103428090007000110400813001034007
  | 7, 1, 14 => 0x3e02007004060900070001104007004970a00070001a020070051b0c80070001104008188060002d70005c0100801c01018007000701700801c010185a70000a0f810020070180070001101c010182809000700011040070080d0002d7000110400801c06000617000110100803c070040070001104008080070b00070001122802004060900070001104007004ee14400700010020070047d0c8007000110281001c060a0007
  | 7, 1, 15 => 0x114840801c010180070001002025004060c8007000112ac9e01c01034007000110100801c013b8007000110400801d200180070001118c0801c060002d7000110405b01c010640070001147c0700406478007000110400f01c0608c007000110411d03c07004007000110400801c012304a700011040080740708c0070002a044100205900406700011040070340002c2d7000b1040082c001034007000114700801c01018007
  | 7, 2, 0 => 0x110400801c014a0007000110100801d27018007000111480801c01034007000110112601c01018007000330100801c01064007000110406a03c0700400700011040084940101800700011040d208007004007000110401601c060002d70002a0441a02007004067000110401d01c010a0007000110100801c1908c007000110412401c0101800700010020070040648c057000100200701832488007000110100807807018007
  | 7, 2, 1 => 0x110400808007004317000110400801c014b40070001102007004064b000700011010080800708c0070001101007004190a0007000112ac9e01c010180070002a0441001c0608c2870001001c020040d0c80070001104008004064ac0070002a04410020010343070001104007004064a8007000110401601c014a4007000100e40801c01018057000110100801c7a0180070000402007018320002d7000110405b08007004007
  | 7, 2, 2 => 0x11040070184d0002d7000110400801c064c42d7000110102001c010a000700011020070040d15c0070001104007004064c0007000110405b01c014bc0070004804404020070180070001104007034280002d70001001c01034320000b70002a250110400801c06700011020b9004064b800700011040080b8061f82d7000110400808c303300070003301008080070040070001002062004060c8007000100202001c010c8007
  | 7, 2, 3 => 0x1005807004060c8007000110400801c0101934700011040070b0060a0007000040200101830000057000110400801c064cc007000110408301c013280b700011040010c0cc0a0007000860441003c070040070002a04410020070049370002a0440801c010342470006302007004060c8007001320400801c010180070002a04410020010183070001104008004b80c00070001104008138060c00070001104008004350c0007
  | 7, 2, 4 => 0x1102007004b80900070001102007138060900070001102007004350900070001002007198060c8007000330441003c070040070001002007034230c8007000110408d03c070040070013902007004060c800700011020070040615c007000110400801c064e00070002a0440a0400801c06700011040084dc010180070001a02001018300c80070001102007004064d8007000110408a008060002d7000110400801c064d4007
  | 7, 2, 5 => 0x10020074f0060c8007000110402001c01060007000110400801c014ec007000100202e004060c87e7000111480801c011900070001104008004cb0c0007000110405b01c0608c0070001702007004060000570002a044100200700497700011040ec080070040070003e1c00801c01018007000114e80801c0101800700011020060c0240002d70000a0100801c060000570002a0440801c01018247000110100816401018007
  | 7, 2, 6 => 0x2a044100201d01c0170005c02007004060005a70014204541020070040670001102007004065000070013f1700801c010180070001104007354230a0007000110100801c014f8007000330100801c0608c0070001001c010184d0c8007000110100801d3d0180070001002007018670c80070001104008080070ec0070001001c01034280c80070001104008074010007e70006e04008004060c0057000040200700497000057
  | 7, 2, 7 => 0x110414603c07004007000110407703c070040070003301007004060a00070006e0200700406090057000110400801c4e5140070000801c01018600000570001001c01018280c8007000110400801c010194470002a0441003c07004067000911184b01c010180070001140c082e4010340070001022802004060c80070001101007018230a00070001102007004cb09000700011010080040d0c0007000110114301c01018007
  | 7, 2, 8 => 0x110100801c010f400700011040085240101800700008004060c0240c80070001102804020070340070001104007004de0a00070001104008004d60c00070002a0440402007004197001480441020c070040670001104008004d50c0007000110400801c01514547001470100801c010180070006e0400801c0125c057000000441001c01060006000910404b01c01034007044040202e01c01034008000110402f01c01018007
  | 7, 2, 9 => 0x110400801d4e018007000115340801c01018007000910404b01c01018007000112ac9e01c013180070002a044040202001c0170001104007004e30a00070002a04410020070342d700011040081c8060c0007000110400822c0708c0070001105c0801c01034007000115300801c010180070001101008004060c0007000110400852c07004007000110400801c01528007000112381003c07004007000111c008004060c05a7
  | 7, 2, 10 => 0x1105c0801c01018007000110400801c010344a7000110200701860544007000110403c01c010180b7000110415001c0101800700011040081647a01800700011040070048c0a0007000110408b01c010a00070002a04410020070b006700011040080040653c0070001102804020070180070001102007004d60900070001102007004d50900070002a04410020010c0cc7000111180801c010184a7044100201300801018008
  | 7, 2, 11 => 0x115580801c01018007000110400801c01554007000110dc1003c07004007000110400f01c01000547000110400803c010c0007000115500801c0101800700010020b00040654c0070000402007018000142d700011040081fc0706400700011020070040d180007000110100801c0125c007000110100806c010180070002a0441003c0700400700011020071c8060900070001104008130012480070002a044100215201c017
  | 7, 2, 12 => 0x6e0400801c060142d7000110408301c010640b7000110400801c011f4007000111e008004060c0007000110200f01c010900070002a0441016c07004067000110100f01c010180070001002007004065600070001101008074070040070001102007004061800070002a0400801c01034327000110400801c010184a700011020070040655c0070000402007004063980070001017008004060c00070001a02007018320002d7
  | 7, 2, 13 => 0x2a0cc04020070040670002a0400801c01018327000110680801c0146c0070001002007004b80c80070001002007138060c80070001002007004350c8007000110400801c010195a7001590400801c01018057000111180801c0106400700011040070040d0140b700011040082680708c0070001104008064230c00070002a0440402007018237000110400801c190004570001104008094010340070005c0200700406090007
  | 7, 2, 14 => 0x111180808007004007000110409a01c010a00070015c0400801c010180070001104008080230c00070001104001064300a00070001102007004ee0900070002a0440401c01018287000110400808007000457000110100801c0d0002d70001a0100801c010180070001104083080070040b700011040085181d00400700011040081e8060c00070002a0441001c0135428700010020060c0320002d7000110400801c0656c007
  | 7, 2, 15 => 0x1104020004300a000700011020071e8060900070000801c06090320002d700048044100200724c0070004804410020060c0007000110400801cd60002d7000110100801c2c018007000110400801cd50002d7000110400818801034007000111c00801c2c0185a7000110100800430330007000110200706423090007000110201e01c06090007000110401601c01018057000480a8110400801c197000110415d01c01018007
  | 7, 3, 0 => 0x110800700428090007000110407f01c060a0007000114fc0858007018007000110401601c01034007000480440801c06090007000113240401c0103400700011020070055f0900070002a04410020070048c70002a044100208b01c017000110202001c230900070001101c0106428090007000110400813001064007000480a811040080800770001002007004cb0c80070015e0400801c01018007000111c00801c061682d7
  | 7, 3, 1 => 0x110401601c010180070001002007004d60c8007000110402003c0708c007000b1040082c0010640070001002007004d50c8007000110400803c070002d700011020070049f090007000101700801c2c018007000112d07802007018007000110408301c0608c0b7000110105b01c010180070006e0441003c07004007000111c05b01c010185a7000110401402007018007000110400801c0114400700004020070040d0c8007
  | 7, 3, 2 => 0x110404b01c010184a70001002007005630c8007000110402e0080103400700010020071c8060c80070001101007004d50a0007000112ac9e01c010640070001102059004060900070002a044103e00801c0670000402007004060c80070001127807004065880070001002007004065850a70001106808004060c00070007002007004060c85a7000101700801c060002d7000111180801c0608c00700011040080b8010347e7
  | 7, 3, 3 => 0x11040070040d0016670002a044100209a01c0170002a0441002001064307000000441003c0708c006000110400801d65018007000112ac9e18801018007000112ac9e08007004007000110408a00801034007000111480801c01064007000110402001c014a8007000110400801cee0002d7000111e00801c060002d70001111807004060a0007000110400801c01590007000110400608c300a0007000110400701828000457
  | 7, 3, 4 => 0x2a0441002020004307000110400801d680180070001104007064280002d7000110100801c01230007000110100822c07004007000100200f01c010c800700011040070040659d667044040202e008010180080001101c0608c2809000700011040081300608c00700011020010343009000700011040082800708c007000111480808007004007000480a81104007018287000101705b01c010180070003e0400801c01034007
  | 7, 3, 5 => 0x910404b01c010184a7000c5044105b407004067000110200101830090007000110402001c280002d70001104007004ae0000b7000110416c01c01018007000110404c004060a00070001102007018245ac00700011040a001c010a00070001102810020060c00070002a0440801c010642470001102810020070f4007000110416a01c010180070001104007004060a000700011020070041915c007000110400801c065a4007
  | 7, 3, 6 => 0x40203c01c010180070001104007018285c80070001002007064230c8007000b1040082c00608c007000100201e01c060c8007000110400f01d71004007000c50441001c0103400700011040085c0070040070002a04408080070042470002a044100207f01c0670001104008004970c00070016f0400801c010180070001002007004ee0c80070007802007004060c80070016e02007004060c8007000110202001c0115c007
  | 7, 3, 7 => 0x1104008074010c00070001102007004970900070003e040085180701800700011040085d007004007000100202001c230c80070001001c01064280c8007000b1040b0004060a00070001104007004640a00070001104008164060002d7000110417301c01018007000112ac9e01c0608c007000100205501c0101800700010020071e8060c8007000110400818801318007000110280801c06090007000000441007402004006
  | 7, 3, 8 => 0x105dc0801c010180070002a0441002007018457000110400801c013d0007000110408a008012b80070002a044100800f01c01700011040f202007018007000480400801c060c8007000800441003c07004007000110400801c015d8007000110400808007160007044090100801c01018008000110400f004060c0007001590404b01c01018007000110400f01c01060007000110400403c070040070001104002004065d4007
  | 7, 3, 9 => 0x1104007004ca0000b7000110400801c012bc007000110400801c065e02d7000110201d01c010900070001114807004060a00070000801c010186015c00700010020070051b0c80070001140c082e4010640070001101008268070040070001104007004ae0a00070001101008004190c0007000110680801c060002d70002a04446020070040670000004414020070180060001008007004280c80070002a044100200608c307
  | 7, 3, 10 => 0x11040085ec07004007000113fc1003c07004007000110400f01c01000767000e7040081a80700400700011028040200706400700011020070182315c0070001101008080010c000700004020070040d0000570002a04410004060c0287000110400801c015e80070001105c08094010180070001104008034300002d70001103c0700406090007000110400801c06001797000910404b01c01064007000113701002007018007
  | 7, 3, 11 => 0x1104007004cc0a000700011028040202001c0070001101c010182815c007000110400801c010197f70002a044100200700406700011040085f8010180070000402007004060017d7000110400801c015f0007000000a8110400f01c01600011040080b0060c0007000910404b080070040070002a04410020070642d70001002059004060c80070001105c0801c010640070001a020070040d0c80070002a0440801c0608c247
  | 7, 3, 12 => 0x6e0400801c01034057000110400801c010644a70001a02007004060c8007000110400801c016040070002a044100202001c2d700011040080b8580187e7000110401d03c07004007000110418001c010340070001105c080800700400700011010081fc070180070002a04407004060a02470002a044100204c0040670000402007004060000570002a04410020a001c0170001102007034240002d7000114fc1002007190007
  | 7, 3, 13 => 0x1102870020070180070001001c0608c280c80070001002001034300c80070018704470020070040670001104007004ca0a0007000110400861807004007001480441001c01034007000110400801c0161400700011020070041918000700011040070040661000700011020070b0060900070001160c0801c01018007000110400f01c015140070001104007004c60a0007000110400801c0101982700011020010c0cc090007
  | 7, 3, 14 => 0x110400801c0662c007000110418a01c010180b7000110108301c010180b7000110202001c011800070001104007160060a00070006e0400801c01018057001890100801c01018007000e70441001c01134007000110405b004060c00070001105c1601c01018007000110400801c970002d70001104008164012300070001104008080070044a7000110408303c07004007000114fc5202007018007000110400801c01019887
  | 7, 3, 15 => 0x3301008004060c00070001104007004061440070001002001018300c8007000110418d01c010180070001140c082e40608c0070001104008344010180070001105c0801c66018007000110100801c065440070001101008018230c0007000110100801c06000457000110102003c07004007000110408301c720180b70002a0400801c01064327000116309e01c010180070002a2c410020b00040670002a0441002007004647
  | 7, 4, 0 => 0x1116c07004060900070002a0441002007004ae7000110400809401064007000110419201c010180070001104008074070002d70002a0400808007004327000910404b01c0608c007000110400700591034007000110419001c010180b70001104001354300a0007000111c00801c010345a70002a044ab278070040670000402007004060140b700011020070198f0900070001104008004066387e70000801c01034240c8007
  | 7, 4, 1 => 0x801c01018240c8007000110400801c01658007000110400801c013540070001105c0801c0608c007000110400f01c010005a7000330280402007018007000480a8110100801c0670002a04452020070040670001104008654010180070000a0400801c060c8007000110200700594090007000114fc1003c070040070001140cb9004060a0007000110400f01c060002d70001101001018300a0007000110400801c0664c007
  | 7, 4, 2 => 0x19b0400801c01018007000116680801c01018007000110100801c06000617000111c008130010185a70001104007004920a00070001002007004970c8007000110280401c060a0007000110100801c010180070001101c0135428090007000100219900406660007000111c00801c010185a70001104007538060a00070001153407004060a0007000000440403c07004006001970100801c01018007000110100801c190002d7
  | 7, 4, 3 => 0x11040080c0cc0002d70001012c0700406678007000110400801c066742d7000110e40801c010199c70002a0441002007004cc7000110400801c0608c4a70002a0440801c010185770001101008080070002d7001060100801c010180070002a0441001c060a02d700011040081880106400700011040080048c0c00070000a0f804020070180070001105c07004060a0007000110100813001018007000110100828007004007
  | 7, 4, 4 => 0x11041a103c0700400700011020070048c090007000110208b01c010900070002a0441002007004c670001104007004060a04a70001003c07004060c8007000110400801c231f400700011040c801c01018007000330200700406180007000100201d01c010c80070001104016094010180070001102007004066805a700011020070182318000700011040c101c01018007000101700801c01034007000110100801c0167c007
  | 7, 4, 5 => 0x110400801da400045700011040070040668c007000101700801c010180070001118c08080070040070001102007004066880070000402007004190c8007000110100849401018007000b1010082c0010180070002a0400801c0608c327000110100801c011900070002a0441002007004ca7000111e00801c010340070001101c0101828180007000110400803c07004007000110401601c01064007000110400809466018007
  | 7, 4, 6 => 0x2a04007004060a0327000110405b01c2c0180070001002007034320002d70001104008080071940070001002007005a70c80070001104016080070040070001017008130010180070002a0441002007160067000110207501c01018007001a60441002007004067000110200700406694007000111180801c7a018007000390100801c0101805700011040080780703400700011040070047d0a00070001143c0801c01018007
  | 7, 4, 7 => 0x1104025004060a00070002a0440402001018307000b10441003c0700400700010020070b0060c8007000116ac0801c0101800700010020010c0cc0c8007000110405b01c060002d700011040080800719800700011041aa01c01018007000111e00801c01018007000115b80801c01018007000110100801c012b800700011040080b8010647e7001a904007004066a000700011040080940608c007000040202001c010c8007
  | 7, 4, 8 => 0x1101007018280002d700011040081880608c007000110100801c064d4007000110402001c011340070002a2441012c07004067000110400f01c01090007000110408a0080106400700011040080800719c0070001104007354280002d700011040070080d08c007000330100801c060002d70001102007004066b00070002a04503020b9004067000480441002007034007000110400801d27018007000110412601c01018007
  | 7, 4, 9 => 0xb11e0082c001018007000106b807004066b4007000110209a01c010900070004804410020070180070001102001064300900070002a0441702007004067000111180816401018007000110400801c015146f70001105c0801c010d4007000110400f01c010c80070002a0441002007004927000110100801c013300070003e0400801c010640070001104007034230000b70002a0440a0100801c067000110401601c66018007
  | 7, 4, 10 => 0x110400822c070002d7000110401601c0608c007000110400801c016c80070001016c07004060c8007000110100801c013180070003e040080800700400700011040083e40700454700011040070040d2880070001104008164010340070001104007005b10a0007000110400801c016c0007000113249e01c010180070001118c0801c0608c0070001104062004060a0007000110402001c010a0007000110400801daf018007
  | 7, 4, 11 => 0x110100801c580180070002a0440801c010186070001001c01354280c8007000110680801c01034007000110400801c01019b970001102007004066e1b770002a04410020220040670001118c07004060a00070000402007018230c8007001066d81002007004067000110400801c016d4007000110400801c0127c0070000402007004066d0007000110100801c01328007000110400801c016cc007000110202000430090007
  | 7, 4, 12 => 0x11040dd01c01018007
  | 8, 0, 0 => 0x111c010020070040d0020000441002020004060c000800011040040202001c01002000000110680801c01018007000910400801c01018320020000441002007004060006f800011041bd02007004060020000441002007004066f000800080044100200700419002000044040214601c01018008000110400801dbb004060020000440801c016e80609000800011040082680700406002000044100200700406584008000110400402007004190020000441001c01018300a0008
  | 8, 0, 1 => 0x1102007004060905700200039c1002007004060c8008000110400801c016f806002000044080800700406090008000111c01002007004060020000002a04410020070041970001002007004060a032002000044100201e01c0101800800011040080b8070040d0020000441002007004066a0008000110400801cb0018000b6000044100203c01c01018008000000441001c0608c28001c0000011040080040d0c000700080044100202001c01002000044100204b01c01018008
  | 8, 0, 2 => 0x110400801c01019a0002000000110281002007018007000102f80801c0101832002000700110400801c010180080001140c1002007018000b6000044100202e01c01018008000000a8110400808007005c00044100209e01c01034008000113fc100202001c0100200000011020070040d0900070009104410020070048c002000044102280801c010340080002a044040200700406002000044106fc0801c0101800800000044100200101830001c00044700400813001018008
  | 8, 0, 3 => 0x3304004020070040600200004410020070040670800800000044100200700497001c00044100202001c015140080006e0441002007004350020000441047408004060c0008000110402003c0700406002000044100100801c0608c008000110400827807004060020000441020c0801c01064008000000440801c0101824001c00045c10400801c01018008000110408a02007004060020000441001d71004060a000800048044100200700406002000244100204b01c01018008
  | 8, 0, 4 => 0x110400801c01019c4002000000110400807407004007000110400828c07004060020000441002007004066e0008000800441001c01018280020000451d0200700406090008000110200700406090001fa0000441002007004060017d8000110400401c01018280020000441020c08080070040080002a0441002007004060c2000044100200700406001c38000110400801c010195300200004410020070040d00005800010020072c001018320020000a86e0441002007004068
  | 8, 0, 5 => 0x114fc100202001c01002000044100202001c060002d8000110408301c010180002e000000110100801c01064007000110400801c010197500200004410020072e401034008000000a8110400801c0608dc0004410020a001c01018008000110400801c010640016a000044ff0400801c0608c008000114fc100200700419002000044100200700406001c58001030400801c0101832002000000110400f01c01018007000110400801c0101800016000044082f40700406090008
  | 8, 0, 6 => 0x4410020010c0cc001c0004410020075140608c0080001104007005450184d00200004410020075140619c00800000044040202001c01001c00624110400801c01018008000c30441002007004060020000002a0441001c01018287000110400801dc800406002000000110400801c0d0002d7000110408a02007004ae002000044100202001c010005a8000110400801c0171c06002000044ff04007004060a000800011040085b40700406002000044100200700406718008
  | 8, 0, 7 => 0x110400801dca004060020000440402007004060c0008000110400858007004060020000a8110400801d71004068000110100801c01018006720001b8110100801c01018008000117241002007004060020000441001c01514060a00080002a045b60400801c0101a000200114fc1002007018008000112ac10020070040d0020000441020c0801c0608c008000110400801c010180502e0000cc1104008004060c0008000480a8110400801c0600200004410020070040659c008
  | 8, 0, 8 => 0x110400801c060007e0b60005082a0441002007004068000000400801c0103432001c0004410020070040673400800011730100200700406002000044ab0400801c0101800800011041a10202001c01002000044100200772c01018008001970441002007004060020000cc110200700406090008000110281002007004060020000451f0200700406090008000110400801cd70040d002000044100200700801034008000100202001c01018320020000441020c07004060a0008
  | 8, 0, 9 => 0x44040200701823001c00044c90100801c01018008000910444602007004060020002c4110400801c010640080002a200110400801c0101a0000441002007018230005a800011040085180101830002000418110400801c0101800800011040080b80716006002000000110405b01c01018007000110411d02007018000b600004410020070040d0000b80002a044100100801c0101a000044107400801c010180080001173c100200700406002000044100200700406001ce8
  | 8, 0, 10 => 0x1d20a8110400801c0101a000044700400801c01248008000000440401c0101828001c000a81104141020070040680013f0f81002007004060020002c41104008080070040080001104007004060a00016a00004410020070041909000800011041d102007004060020000441002007004060000b8000000441001c0135428001c000453f04007004060a00080009104410020070040d002000044100201601c01018008000000cc040200700406001c000001002007004060c8007
  | 8, 0, 11 => 0x11040080b802004060020000441074c0801c01018008000110400808007004320020000a81104008004060c0008000110400801c01034280020000441002007004064b8008000104740801c0101832002000044100200700406638008000910441002007004060020000400801c01018320007e80002a04410020073080101a000044100202001c010900080002a044ff0400801c0101a0000441002007004190c8008000b104410020b000406002000044085180700406090008
  | 8, 0, 12 => 0x2a0441020c0801c0101a0000441002007004060016680002a0440801c0101824002000044102f80801c01034008000330441002007018000b60000441002007004060a0008000110408a02002004060020000441002007004067580080002a04410020070054501a000045d50400801c0101800800011041d40200700406002000044100200700406000ea8000110100801d7100406002000000110400822c07004007000110400801c010184d0020000400801c01018323e8008
  | 8, 0, 13 => 0x11040087740700406002000044ab0400801c01318008000110400801c0608c24002000044100200700406001dc800011040390200700406002000044100204b01c01064008001db04410020070040600200004410020072c001034008000110400801dda00406002000200110100801c01018008000b104410020070182300200004410021d901c01018008000110400801c0101923002000760110400801c0101800800011041d70200700406002000044101180801c01018008
  | 8, 0, 14 => 0x44100200106430001c000002a0440402007004067000330400801c01018320020000441001c0101828090008000c50441002007004060020000a8110400801c010185a80001140c10020070040d002000044ff0100801c01018008000111c01002007004190020000441002007018230c8008000110400801c01019b40020000a8114fc1002007004068000110400812c2001c01002000044107780801c0101800800011040083e407004060020002c41104007004060a0008
  | 8, 0, 15 => 0x110408a020070041900200077c110400801c01018008000114fc1002007004cb002000044040200700545018008000110400801c010187d002000045030400801c01018008000110400838007004060020000001104008080010c0007000110404b01c010180002e0000440801c01018242f000800011040084100700406002000044100202e01c0106400800011040be0214601c060020000447004008080070040080001104007004060a032002000000110400826807004007
  | 8, 1, 0 => 0x44080800700424001c0004410228080800700400800000044100207f01c06001c001b81104008004060c0008000110400778801018280020000400851807004060c80080001104083020071c806002000244110404b01c010180080002a0441002007018000b60000440801de100406090008000110400862807004060020000440420c0801c01018008001e004410020070040600200004410020200b80700400800011040082780700419002000000110200700419090007
  | 8, 1, 1 => 0x110400860007004060020000441027807004060000b8000000441020c070040602dc00044700400801c0608c008000110408a01c010180002e0000453f0100801c01018008000110404b01c01018280020001b8110200700406090008000110400801c0106400016000044101480801c01018008000110400801c010180012a000044100219001c01018008000110400812c07018230020000441002007005ba01800800011040082782001c01002000044ab0409e01c01018008
  | 8, 1, 2 => 0x111c01001c0101828002000520110400801c01018008000110400801c01019e50020000a81002007004060c8008000110400801c01019e400200004410020070040615c0080001104007004060a1a8002000045e30400801c0101800800000044460200700406001c000001104008018230c000700000044100200701800115c00000110402003c070040070002a2c4110400801c0101a0000440402007004060005a8000110400808007004000160000440801c0101830090008
  | 8, 1, 3 => 0x1129c040200700406002000044100209e01c0608c008000000440801c0608c24001c00044102280801c0608c008000110400801c13004060020000a8110400801c01018328000001202a0441002007019c007a4110400801c01018008000a50441002007004060020000001104001018300a0007000110400801cb90041900200004410021e801c0101800800011041e70200700406002000798110400801c0101800800011040080b807018230020000a8110400801c01018248
  | 8, 1, 4 => 0x110400801c0101962002000244110400801c010184a800011040085c401018300020000400801c01018320010a8000110409e01c01018280020000441002007005910180080000004407004060a024001c00000110400813001018007000110408a01c0101828002000044820400801c010180080000004410020a001c01001c00045ea0400801c01018008000110400801c01034001fa000000000441003c07004006000000441002007064000b5c00044100b807004060a0008
  | 8, 1, 5 => 0x110400801cd700419002000044107b80801c010180080001140c10020b900406002000044100200700801064008000112ac100206200406002000044ab040080800700400800011040082f407004060020000441001008004060c0008000117b41002007004060020000440801c0101824478008000110400801c0608c00016000044100200101830001ec8000117ac100200700406002000044100200700406204008000112ac1002007004190020000001104008080070002d7
  | 8, 1, 6 => 0x110400801c010640002e000044100206a01c010180080002a044100204b01c0101a0000441002007018300002d8000000400801c0106432001c002c4110100801c0101800800080044100200101830002000564110400801c01018008000002c410020b000406001c000441001c010182800005800011040a301c01018280020000441002007004067bc008000110400801c01018fa002000044100207f01c010180080006e0441002007018000b60000440801d7100406090008
  | 8, 1, 7 => 0x11040080b801018001fa0000440402007004060c800800091044100200700419002000000111480801c010180070002a044700400801c0101a0000441002001018307c4008000800440801c0101824002000044100202001c010000b8000110400801cb901823002000000100202001c010c80070001104017020070040600200004404020070040609000800000044ab2780700406001c00044100202001cd700400800011041f002007004060020000440a0400402007018008
  | 8, 1, 8 => 0x1002007004060c0320020000001104007018280002d7000110400801c01350060020000441002007004061800080002a044100202e01c0101a0002441104008080070040080006e0400801c01018320020000441001c01019670a0008000860441002007004060020000cc110400801c01034008000110400801c01018004c60000441001cb9004060a0008000000a81104008004060c1c00044107cc0801c0101800800011040087c80700406002000044ff04008004060c0008
  | 8, 1, 9 => 0xb10447802007004060020000441036c0801c01018008000330441002007004060020000a8110400827807004068000110400801c01019f5002000044100208d01c01018008000110411f02007004060020000002a0440801c010182470002a044102280801c0101a0000441002001514060c0008000480a8110400801c0101a0000441002007004190a0008000112ac10020070182300200000011020070040615c007000113fc0801c01018240020007d0110400801c01018008
  | 8, 1, 10 => 0x11040087e007004060020000441002007018230000b8000110100812c07004060020000440801c01514060900080001104008518070040d0020000001002007018230c8007000110f8100200700406002000044102f80801c01064008000106b80801c010183200200039c110400808007004008000110400801c0201823002000044100202001c010a000800011040087dc0700406002000044ab04007004060a0008000110400801df6004060020000441020c08004060c0008
  | 8, 1, 11 => 0x110409c020070040600200004410020f908007004008000111c0040200700406002000045f90400801c01018008000910441002007018230020000453f04008004060c00080001104007004060a00002e000044100100801c060002d8000110400801cb0004190020000001001c01018280c800700011040be0202001c010020000448302007004060900080002a04410020070040601600039c1118c0801c01018008000110400735c01018280020000441001c02004060a0008
  | 8, 1, 12 => 0x114fc0801c01018240020000a8110400801cb9004068000002441012c0700406001c00044040202e01c0101800800010020075c401018320020000a8110400801c010340080001140c100200700419002000044107ec0801c01018008000910441001c010182800200030c2a0441002007004068000112381002007004060020000001140c082e40101800700000044040200101830001c000a811040085b407004068001fa0441002007004060020000441002001018300005a8
  | 8, 1, 13 => 0x1104008080070047d0020000441002007004067f4008000000a8110400801c060b5c00044040209e01c010180080001140c100202001c010020000001105c0801c01018007000110108a0200700406002000044ff0400801c060002d8000e704410020070182300200004410020f601c0101800800011040084102001c010020000441002007018230a00080001102007004060900016a000045fc0400801c01018008000000440a0100801c06001c000441018c0801c01018008
  | 8, 1, 14 => 0x110400801d45018000b60000a8112ac100200700406800000044100200700406129c0004410020077f801018008000110100801ca6004060020002001002007004060c8008000110400801c01018001520000441001c0101828001668000e70441001c01018280020000458c0400801c01018008000700405c02007004060020110400402007004060000b9000fb0441002007004060020000a8110400801c01018008000110400801c010199e0020000400402007004060c8008
  | 8, 1, 15 => 0x110400801c010180042a0001b8100200700406000058000ff0400801c01018320020000a8110400801cd70040680002a04410020070080101a0000441a02007004060c80080000004410020070047d001c004182a0441002007004068000110408302007018000b60007fc110400801c01018008000110400801cb001823002000044102f807004060a0008000110100801c01018000160006a4110400801c01018008000000440801c0101860001c000441002007004d5018008
  | 8, 2, 0 => 0x110100801cb90040600200004410020070040600203800000044100202500406001c000441002007808010180080001002007004060c9980020001b8110400801c010180580001104008004060c024002000045030400801c0608c008000110200700406090006de0000a8110400801c010180b800011040072c00101828002000434110400801c01018008000110400880407004060020002c41104008004060c0008000000a81002007004060c9c00044108000801c01018008
  | 8, 2, 1 => 0x44100206200406001c00000110400808007004007000110400801de100406002000000110400700801034007000118101002007004060020000447002007004060005a80001020c0801c0101832002000000110100801c060002d7000114fc7002007004060020000450304007004060a0008000110400801c060005a0b60000441002001018300c8008000110400803c07004060020000a8910441002007004068000b10440801c01018240020000400801c01514060c8008
  | 8, 2, 2 => 0x110400801c01018006720001b8110400801c0101800800000044630200700406001c00404110200700406090008000100219901c01018320020000a8e70441002007004068000110400801c010343000200039c110400801c4e018008000112ac0402007004060020000441002007004190007e80002a0441002007004060a200000011040070040d0000b7000110400801c013b8060020000440801c01018240c8008000110280402007004060020001b8110400801c01034008
  | 8, 2, 3 => 0x44100200703423001c000440402007004060000b800011040088140700406002000044100204b004060c0008000000100801c0101832001c000a811040be0200700406800011040be02007004b8002000044100202001c0608c008000110411d0202001c010020000441002007004063680080001002007004060c80016a000000110401601c0101800700011040082d80700406002000044040200735c01018008000110100801c02004060020004fc1002007004060c8008
  | 8, 2, 4 => 0x441001c010184d001c002c4110400801c060002d8000110204b01c0101824002000044100205b01c0101800800011324100200700406002000244110100801c01018008000111c0100200101830002000044106b80801c01018008000000441001c0103428001c00040040200700406000058000c50a8110400801c0101a000044101700801c0101800800000044100202e004061f9c000a8110400801cb0004068000110402001c010182800200004410020201a807004008
  | 8, 2, 5 => 0x110400801c0608c001fa0000003e0400801c01018007000330441002007004190020000448204007004060a0008000111c00801c0101824002000218110400808007004008000118201002007004060020000441002007004d50a0008000000441001c0101828001c00044100202e004060c00080002a045030400801c0101a0000441002007018240002d800000044102280200406001c000441081c0801c01018008000110400801c0101a060020000681002007004060c8008
  | 8, 2, 6 => 0x1104007004060a0001fa0000cc110400808007004008000110202e01c0101824002000044100202023407004008000116d81002007004060020000441001c0101828204008000110400801c01018ac002000044100200700406478008000110400827801018300020000441002007360010180080000004408004060c024001c000441022808004060c0008000110411d020070182300200039c110100801c01018008000110400801c060c8000b60000440402007004060a0008
  | 8, 2, 7 => 0x11824100200700406002000044100214601c0106400800011040040200700406002000044700400801c010185a80001104008004060c000016000508110400801c0101800800010020070040609032002000044100200700406001ec8000110209e01c01018240020000448a02007004060900080008004410020070040d002000044042f80801c01018008000110e40402007004060020002c41002007004060c8008000110411d01c0101828002000044100100801c01034008
  | 8, 2, 8 => 0x110400801c0125c0001600004404020e001c01018008000110400801e0c00406002000044100200700406001788000110200700406090000160000002a04410020070040d70001104008004060c1c60020000460b0400801c010180080001102007004066e024002000044100204b01c060002d800011040085182001c010020000a81104008080070040680009104410020071e806002000828110400801c01018008000110100801cb0004060020000400801c01018326b4008
  | 8, 2, 9 => 0x10020076ec01018320020000441002007004064440080000004410020060c0000b5c000400801c01019610c80080002a0441002007004190020000002a0441002007004067000111c01002007018000b60000cc110400801c0608c008000110400801c01019f1002000044100200700497018008001d2044100200700406002000044108340801c01018008000111c010020070b0060020000448e040080800700400800011041410200700406002000045030100801c01018008
  | 8, 2, 10 => 0x110400801c0183806002000044ab04008004060c00080002a0441002007004061fa00061c110400801c01018008000100204b01c0101832002000244110400816401018008000110407802007004060020000a81104008080070040080001151c1002007004060020000001a02007004060c800700011020072e40101824002000044100202e01c060002d80001104083020070040d0020000cc1104007004060a000800080044100200700464002000000040200700406000057
  | 8, 2, 11 => 0x110100808007004060020000453f0400801c01034008000110400835c01018300020001c01002007004060c8008002100441002007004060020000006e0400801c01018057000800445202007004060020000441020c0801c010180080006e0441702007004060020000441002007004060020f8000110400827807018000b6000044700405b01c010180080002a044104740801c0101a0000001102007018240002d7000110408a02007018000b6000044100202001c01000548
  | 8, 2, 12 => 0x110400801c01018e6002000000110400801c01354007000110400801e11004060020000440801cd700406090008000110200700801018240020000441002007018000142d8000100202e01c0101832002000000110100801c01034007000110400866407004060020000441002001018300000b8000110414601c010182800200004410020070040d0005a80000004008004060c032001c00045e30100801c01018008000112ac0801c01018240020000441001c0101828288008
  | 8, 2, 13 => 0x110400814c0700406002000044100221401c0101800800011040080800f01c010020000441020c0801c010180b800000044040200700406001c000a8110400801c0608c0080001102007004060900002e00004410020070040600213800000044700200700406169c000400827807004060c800800091044100200101830002000044108480801c0101800800000020070040609032001c000408a02007004060c8008000110400801c010180016a000000110400801c01358007
  | 8, 2, 14 => 0x110111d02007004060020000441a0400801c010180080001002007004060c8000160000453f0400851807018008000e7044100200101830002000044a70400801c01018008000110100801c01018001fa0000441002001018300a0008000110400801c01018006760000a83304410020070040680006e0441002025004060020002441102007004060900080001104008004060c1d600200004410020072e4060002d8000110400801c01018008560000a81104007004060a0008
  | 8, 2, 15 => 0x112ac1002007018000b60002c4110400801c010340080001002007005c70183200200039c11020070040609000800011040be02001018300020001b81104008080070040080001102007004060a024002000000101700801c01018007000110400801c01064300020000441085c0801c01018008001a90441001c0101828002000044106840801c010180080001104007004d501828002000000110400803c070040070006e044100200700419002000044100221601c01018008
  | 8, 3, 0 => 0x6e0441005807004060020002c4110400801c01018008000110408302007004ca002000044108640801c01018008000112f80801c0101824002000044100208b01c0101800800000044100200706423001c000441002007008060002d800000044100201e01c06001c0004410020070040d09000800010020072e401018320020000a8110400851807004068000000441002007004ee001c00044108600801c0101800800000044780200700406001c00044100200700406001b78
  | 8, 3, 1 => 0x110400801c01019ad002000044ab0209e01c010180080001140c1002001018300020000461c0400801c0101800800011020072c0010182400200039c110400801c01514008000110400801c01018240020001b8110400801c6601800800000044100202001c23001c000001104007004190a0007000110100801c010186000200086c110400801c01018008000110400801c060000b0b6000868110400801c01018008000000400801c060c8000b5c0004410020070040d0c8008
  | 8, 3, 2 => 0x110400801c018800600200087c110400801c01018008000110400801c0608c300020000400801cd7004060c80080001140c0801c01018240020000461e0400801c0101800800010020070080101832002000404110400801c010180080006e044100200701823002000044100221d01c01018008000910441002007018000b6000000110402001c010a0007000330440402007004060020000441002007004060c800800000120110400801c06001c002ac1002007004060c8008
  | 8, 3, 3 => 0x110400812c070040d00200039c110400801c060002d8000110400801de2004060020000001104008164010180070001104008080075c4010020000441002007018280002d80001002007004060c80002e0001b81104007004060a0008
  | 9, 0, 0 => 0x244110400801c010180080441002007004060000b80001002007004060c8007044100200735c01018008044100200700801018008044ab0400801c01018008000110400801c060002d704410020072e401018008044100200700406000058044100209e01c01018008000110200700406090007044102280801c01018008044100202e01c010180080001104008004060c0007044700400801c01018008044100204b01c01018008
  | 9, 0, 1 => 0x1b8110400801c01018008000110400808007004007000110400801c010640070a8110400801c01018008044100214601c010180080cc110400801c01018008044104740801c010180080441002007004060007e8000110400801c01018007000110400801c01034007044100202001c01018008045030400801c0101800804410020072c001018008044102f80801c0101800839c110400801c010180080441002007004060a0008
  | 9, 0, 2 => 0x441002007004060c80080441002007004060900082c4110400801c01018008000110100801c010180070441002007004060005a80453f0400801c010180080441020c0801c010180080441002007005450180080002a0441002007004067044ff0400801c01018008200110400801c01018008044100100801c0101800804410020075c4010180080001104007004060a0007000110400801c0608c0070441002007004060c0008
  | 10, 0, 0 => 0x110400801c01018007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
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
  | 0, 0 => 0x3f000ff001f80000ff0fcff1fee38c1cccd0d96039cccdcaccf55ffff000000000000000000000000000000000000ffff0000000000ffff1c0000c000000ffdfccce1500000000000000000ff000ff01e0000e0f0e71e7e3e0f0ef3f0d99fffffffffffff00000000000000
  | 0, 1 => 0xe0001c0000c000000ffd00ffe1fffff1c0000c0000000000000000e0001c0000c000000ccd00cce15ffff1c0000c000000ccd00cce15fc00ff0007e00000000000000000000e0f0e71e7fffff0ef3f0d99fc00ff0007e00ffff0000000000fc00ff0007e00fc00fff00ffe1f
  | 0, 2 => 0xfffff8000ffff0000000000fc00ff0007e00fc00fff0000000e0001c0000c00000000000ffe000000e0f0e71e7ffff0000000000ffff0000000000000ff0fc000000000000000000e3e0f0ef3f0c19ffff000000000fffffffff000000000fffff8000ffff00000fffe0
  | 0, 3 => 0xe0f0e71e70000f0c00f0c190000e0f0e71e7e3e0ffef3ffd9fe3f01cff00df80000ffdfcffffffc001c0000c000000ccd00cce1500000000000000000ff000ff01e0000fffffffffffff00000fffff1c73e3332f269fc6333235330aa1fffe3ffff3ffffff002ff001e0
  | 0, 4 => 0xe0ffe71e7ffff00000ff1e0fc0000fff81fffc00fff00001e003f000ff001f80000ff0fc00000ffff000007fff0000fffff0001fffff1f0f18e181c1f0f10c0f26600000000000000000ff0fcff1feffff1c0000c00fffffffffffe1fe3fc1cffd0dfe039cffdfefffff
  | 0, 5 => 0xfc00ff0007e00fc000000000000fffffffffffff0000ff0fcff1fe0000e0f0e71e7000000000000000000e0f0e71e7e3e000000f0d8000001cffd0000ffff00000fffe00000000000000ffffffffffffffe0000000000000000ffd000000003ff00fff81ff03ff000ff001e0
  | 0, 6 => 0xe000fffff8c00ffffffd00fffff00001c0000000000000000ffe00e38c1cccd0d96039cccdca0000000001c0000000ffff00000ffe00fffffffff8000ffffffffffffe00000fffffffff000000000fffffffff1cffd0dfe00000000000000fc0fff00ffe07ffff00f0300e01
  | 0, 7 => 0x3f0ff00ffe070000ff0fc00e010000000000000fffff0ef300000000000c0c0186039cc0cc2c0d11ffff000000000fc00fff00000000000e0f0e71e70380f0cf2f0d99e3fc1cffd0dfe039cffdfe00000fffffffffffffffff00000000000000fffff80000000fffff0001f
  | 0, 8 => 0xffff1f0f18e180000ffffffffff0000ff0000000ffff00000ffe00ffff1f0f18e18000000000000000000ffffffffffffffffff00000000f0000f800703ffff003ff01ee0001c0000c000000ffd00000001fffe3ffff3ffffff332ff331ea03ff00fff81fffc00fff00ffe1f
  | 0, 9 => 0xffff0000000000000000c0c0186e3e0f0ef3c0d11fc00ff0007e000000ccd00cce1503f000ff001f8000000000ff1e0fc00000000000fc00fff0000000ffffff0007e000000000000000003f000cc001900000ff0fccc1540000e0f0e71e7ffffffffffffff
  | 0, 10 => 0xffff0000000000000fffff00000fc001c0000c000000ffd00ffe1fffff000000000039cffdfe00000e3fc1cffd0dfe000000000000000000e00007000e000ffe00ffc1f0000e0f0e0000ffff00000f0d80e0001c0000c000000ccd00cce15fffffffff80000000ffffffffe0
  | 0, 11 => 0xfc0f00ff07e07000000f03ff1e10000000007fffffff000000001f000000c0c0186039c0000000000ffff000000000ffff0000000000fc00ff0007e00fc0000000ffe000000fffff80000000000000000003f00000000000000ff0fcff01e0000e0f0e71e70000f00f0f0198
  | 0, 12 => 0xe0f0e71e70380c0cc2c0d110000e0f0e71e7e3e0f0ef300000000000f0c01e6e3e0f0ef3f0d99e38c00c0c0186039cccdcac0d1100001cccd0000ffff00000ccf40000000ff000000000ff000ff1fe0000e0f0e71e700000000000000fffffffffffff0000ffffffffff
  | 0, 13 => 0xffff1cccd0d9600000000000000ffffffffffffffffffffff0000003f000ff001f8ffff00f0300e01fc0000ffffe0003fffff00001ff038000ff001900000cc0c8ff1f4e3fc000000000039cffdfe00000fc00ff0007e0003ff000ff001e00000e0f0e71e7ffff00000f0d80
  | 0, 14 => 0xfffffffffffff0000ffd00ffe1fe0001c0000c00000000000000000000fffff8000039c00000fffe003ffff0007e0003ff000ffffe1f03ffff00001fffc00000ffffe000000e0f0e71e7e000f0e00f0c19ffff000000000000000000ffffffffffffffffffffff00000fffe0
  | 0, 15 => 0xe0ffe71e7e3e0f0ef3ffdf903f000ff001f8000000000000001c03e3002f201fc630020100000e3ff1cfff8dff03ffffdfffffffffff000007fffffff00000fffe00000e00007000e3e0f0ef3f0c191c0fe300ff207ffff0020300000000000ff00000ffff00000ff1e0
  | 1, 0 => 0xe0f0e71e7e3e0f0ef3f0d99ffff1cffd0dfefffffffffffffffc001c0000c000000ccd00cce15e3f01c0000c000000ffdfccce15ffffffffffffffc00fff00ffe1f03fffffff81ffffff000fffffe0000000fff800003ff00000001e0ffffe0f0e71e7ffffffffff0d99
  | 1, 1 => 0xffff000000000fffffffff0001fe3fcfffff8dfeffffffdfefffff00001cffd0000039c00000fffe0e38c1c0000c00039cccdcacce15e38c1cffd0d96039cccdcaffff5fff0ffff07ff8fc00ffffcfffffe3fc00f0c01e6039cffdfef0d99ffff1f0f18e18001c0c1080c244
  | 1, 2 => 0xffff1cccd0d96039cccdcaccf55000000c0c01860380c0cc2c0d110000e0ffe71e7000000000000000000e0f0e71e7ffffffffff0d99000000c0c0186039cccdcaccf55e38c1cccd0d96039c00000ccf40ffffff0007e00fffffffffffe1fffff1cffd0dfe039cffdfefffff
  | 1, 3 => 0xffff1cccd0d96039cfffffccf550000ff0000000fc0000000ffe000000000000000ffff00000ff000ffffff0007e00fc00fff00ffe1f1c70e33307268fc0033234330aae3fc1cccd0d96039cffdfeccf55ffff0000071e70000fffff000190000e0f0e71e7e3e0f0ef3fffff
  | 1, 4 => 0x3f000ff001f8ffffff0fcff1fe0000000000000000000000000000000fffffffffffffffffffffff0000ffffffe00ffff00000fffff03ff00fff81ff03ffff0ffff1fe03f000ff001f80000000fc001e003ff00fff81ff039c000ca00140e38c1cccd0d96039cffdcafff5f
  | 1, 5 => 0xe3ff1cfff8dff039cccdcaccf55e3801ccc00d900000ccdc8ccf55e0001c0000c000000ccd00ffe15ffff00fffffff03fffffff001fffc00ffffffe00fffffff00ffffffc00000000000ffffffff30000003ff00fff81ff03fffffff001fffc0fff00ffe07ffff00f0300000
  | 1, 6 => 0xfc00ff0007e00fc00f0e00ffe19fc00000000000fc00fff00ff01effff000000000fffffff00000000000e0ffe71e7fffff0ef3ffdf9ffff00fffffff0000fffff001ff0000fffff81ffffff00000fffe0ffff00ff001f8fffffffffff1fe03f00000000000000ff0fc00000
  | 1, 7 => 0xffff1f0f18e181c1f0010c00260fc00fff0e7fe7ffe0ffff3fff9fffff00ff07fff0000fffffff1ff03f00000001f80000ff0fc0001e0000e0000700000000000000000fffffffffffff00000000000000000000ff00000000000000ff1e0e0001cc0c0d860380ccdc2ccf15
  | 1, 8 => 0xffff000007e000000fffff0001fe0001cccd0c00039cccd00ccf55fc00ff0007e00ffffffffffffff0000e3332f061fc6330231330a803f000ff001f8ffffffffffffff00000000000000000ff0fcff1fefc00ff0007e000000ffd00ffe1f03ff00fff81ffffff332ff331ea
  | 1, 9 => 0xfffff8000fc0000000fffe00000e3f3ef3efe3e0f0ef3f3dbbe0001c0000c00039cccdcaccf55e00c1c00d0c06039c00d0200e0100001cccd0186039cc0cc2ccf51e38c1cccd0d960000ccd00cce15fc00ff0007e00fffffff00ffe1ffc001c0000c00fc00fff00ffe1f
  | 1, 10 => 0xfffffffffffffe3e0f0ef3f0d991c00e30007200fc00332003300ae3ff1cfff8dff03ffccdffccff5ffff000000000e3e0f0ef3000001c03e3332f269fc6300201330aae000fc0007c00e000fff00ffe1f03ff00fff81ff0000ff0fcff1fefc0fff00ffe07ffff0000000e00
  | 1, 11 => 0xffff1cffd0dfe039cccdcaccf55e38c1cfff8d9603ffccdcaccff5fc03ff002fe01fc63fff01ffe1f0000e0f0e71e7fffff0ef3ffff9fc00000000000ffe0ffff300000000000000000003ff000ff001e0ffff1f0f18e1800000f00c0f066fc00ff0007e000000ff000ff01e
  | 1, 12 => 0xffff1cccd0d96fffffffffccf55ffff000000000039cccdca00000fc00ff0007e00fc00ffffcfffff1c73e3332f269fc00332003300ae3ff1cccd0d9603ffccdffccf551c73e30007200fc63332353300a0000fffffffff0000ffffffffff0000000000000fc000000000000
  | 1, 13 => 0xe38c1cccd0d96039cccdcaccf55e3fc1cffd0dfe039cccdcaccf5503f0000000000ffffffeff00000e000ff0000c00fc00ffd00ffe1fe0001cff00c000000ccd00ffff50000ffffff1e7000000000000000000e0f0e71e7e3e0ffffff0d9f0000e0f0e71e7e3e0ffeffffdff
  | 1, 14 => 0xe38c1cccd0d9603ffccdffccff503f0000000000e3e0ffeff000000000ffffffe07ffff00000fffe1e38c1cccd0d96039cccdcaccf55e3fc1cffd0dfe039c00000fffe00000e0f0e71e7ffe0f0ef3f0d990000ffccd0000ffff00000fff400000fffffffff000000000fffe0
  | 1, 15 => 0xe38cfffff8d96ffffccdcaffff5ffffffccd7f96000000000000000000fffff8000ffff00000ccf400000ffff00000ffff00000fffe0ffff000000000fffffffffff01e0000fffff8000000000000fffe0fffffffffffff039cffdfefffff0000e0f0e71e7ffe0ffff3fff9f
  | 2, 0 => 0xe0001c0000c000000ffd00cce15ffff000000000ffffffffffffff0000e3332f269fc6333235330aae3fcfcfff7dffe3fcffffffffff03f0fffff81f8ffffff0fcffffe0000e0ffe71e7000000000ff1e0ffff000007ffffffffffff0001f0000e0ffff1ffe3e0f0ef3f0df9
  | 2, 1 => 0xffff00000fffe0fc00e00007000fc00fff00ffc1fffff00ff00000fffffffffff1e0000000fff81fffffffffffffffffc00ff0007e00fc63fff35ffebf0000fffffffff000000000000000000fffff8000ffff00000ff1e0ffff1cccd0d96039cffdfeccf55
  | 2, 2 => 0xfc00ff0007e00e000fcf00fce1d03f000ff001f800000000000000e3fc1cffd0dfe0000ffd00ffe1f1c00e30007200fc000020000000e38c1fcfd8f9e039cccdcacff770000fffff8000ffff00000f0d8003fffffffffff03ff000fffffff0000ffffff1e7000000000ffff9
  | 2, 3 => 0xffffff0007ffffc00fffffffe1ffc00000007e000000fff000001fff8cffccd7f96ff9cfffcafff5f0000fcfcf0000ffff00000fcfc000001cccd0d96039c00000ccf55ff8c1cccd0d96039cccdcaccf550000e000071e7e000f0ef3f0c19e000fcf0e7de7e3e0ffff3fff9f
  | 2, 4 => 0xe0f0e71e7e3e0f0ef3f0d99fc00ff0007e00fc00fff00ffe1f03f000ff001f80000ff0fcff1fefc00ff0007e00fc00ccd00ffe150000000000000000000000fffff0000e0f0e71e7000000000f0d990000fffff8000ffff00000ffe000000e0f0e71e7e3fff0efff0df9
  | 2, 5 => 0xe0001c0000c00000000000cce00fc0f000007e07000000f0300001e3ff1cccd0dff039cccdffccf55ffff1f0f1ffff0000fffff0f27ffc00ff00ffe00ffff00f0000e0103fc00ffd01fe039c000fe001e0e0001c0000c000000ccd0000000e38c1cccd0d96039cfffffccf5f
  | 2, 6 => 0x3f000fff81ff0000ff0fcff1feffff0000001f80000fffff0001effff1f0f18e1800000f10c0f266fffffffffffff000000000001e0ffff1f0f18e181c1f000000f260ffff000000000ffffccdca00000fc00ffffffe000000000000000003ff00fff81ff03ff000fffffff
  | 2, 7 => 0xffffff1e7fffff0ef3ffff9e0001c0000c00039cccd00cce150000e0f0e71e7e3e000000000000000e0ffe71ffe3e0f0ef3ffdffe3f01cff00df80000ccd00cce150000fffff8e18ffff00000fffe60000fffff81f8ffff00000ffffeffff1f0f18e181c000f1000f206
  | 2, 8 => 0xfffffffff8000ffff00000fffe003f0e0ffe71ffe3e0ffeffffdfffffffffffffff039cccdcaccf55fc00fffffffe700000000000000fc00ff0007e00fc00fff00ffe1f0000fffff8000ffffffffffffff0000000000000ffff00000fffe0ffff000000d960000fffff00015
  | 2, 9 => 0xfc0fff0007e00ffff00f0300e010000e0ffff1e7e3fff0ef3f0df9000000fff8000ffff00000001e00000ff0000000ffff0000000000e0001cf0c0de60380ffdf2fff9fe38f1cccf8d9703ffccdcbccf5503ff00ff001ff0000ff0ffff1fe03ff00fff81ffffffffffffffff
  | 2, 10 => 0xffff000007fff0000ffffffffff0000fffff8000ffff00000fffff1c03e3002f201fc6333235330aa0000e0ffe0000ffff00000ffde00000ff00ffe0700000000000e01e38c1cccd0d96039cffdfefffff0000e0f0e71e70000f0ef3f0d990000ff0007000fc00ffe00ffe1f
  | 2, 11 => 0xe3fc1cccd0dfe039cffdfeccf5fffff000000000ffffff0fc00000fc00ff0007e00fc00fff00f0c19e38c000000000fffffcffb00000ffff1f0000e001c1f0f10c0f206ffffffff07ff800000000000000ffffff0007e00fffffffff00000fffffffffffff00000f10cfffff
  | 2, 12 => 0xfffffffffffff03ff000ff001e003ff00fff81ff000000000000000000e0f0e71e7ffe3f3ef7f3dbb1c00e33027261fc60332313308ae38c1cffd0dfe039cccdcafffff03ff0000001ff0000000ff00000fffffffffffff000000000fffff0000e0ffe0000e3e000000ffde0
  | 2, 13 => 0xffff000000000fffff0ef3000000000fffffffffffff00000fffe00000000000000fc00fff00ffe1ffc00ff0007e00fc00fffffffe1f0000e0f0e71e70000f0ef300019fc00ff0007e00fc00ff000ffe1effff1f0018e181c1f0f10c002060000e0f0e71e7fffff0ff3f0f99
  | 2, 14 => 0xffff000000000fc00ffffc000001c73e3332f269fc6300235000a0000f0000f800703ff00003000001ff0e3ff073f8fc00ff2fcff1fefc00ff0007e00fc00fff00fffff0000e0f0e71e703e0000f300180e38cfcfcf7df7e3fcfcffbfcfdde3fc1c0000c00039cffdfeffe1f
  | 2, 15 => 0xfffffff0e7fe70000000000000003f000ff001f80000ff0fcffffffffffffff8000000000000000001c73e3332f269fc633323500000e0001cffd0c00039cffd00fffff1c73e3002f269fc63332350000a0000e0f0e71e700000000000000ffff00ff001f800000000000000
  | 3, 0 => 0xffff000007fffffffffffffffff00001cffd01e6039cf0cf2ffff91c73e03027061fc63332353008803ff00fff81ff03ff00000001e00000fff0e0000ffff00000fff80ffffe0ffe71ff00000000000000e3ff1ccfd8d9e039fccdceccf750000ff0000000fc00ff000ffe1e
  | 3, 1 => 0xc0c71e70380f0ef3c0d190000000000000ffff00f0300e01fc00ff0007e00fc00fff00cce15fc00ffffffe00ffff00000fffe0ffff1c0c10c101c1f0f10c0c244ffffffffffffffc00fff0000000ffffff0000000fffffffffffe00ffffffffffe0000000000000000
  | 3, 2 => 0xfffffffff8000fffffffff00000e38c1cccd0d96039cccdcafffff03f000ff001f80000fffffff1ffe38c1c0000d960000ccdcacce15ffff1f0f18e181c1f0f10c00000fc00ff0007e00fc00fff00ffe00fc00ff0007e00e000f0e00f0c19ffffffffffffffc0000000ffe00
  | 3, 3 => 0xe38c1cccd0d96039c0000000000000000fff81ff000000000001e003f0fffff81f800000000000000000000000000000000000000000ffff000000e18fffffffff000060000ffffff269ffff00000fffea03f0fffffffff0000ff0fcfffff000000ff001f8000000000ff1fe
  | 3, 4 => 0xe0001cccd0d960000ccd00ccf550000000000000fffffffffffe1fffff000007fff0000fffff00000ffff1fcfd8f9e039cccdcaccf5503ff00fff81ff03ff000ff00000ffffff00fffff0000fffff00e1ffffcffffd7ffeff9cffffefffff00000000000000000fffff0001f
  | 3, 5 => 0xe0f0e71e70000ff000ff01efc00ffffffffffc00fff00fffff0000ff0007e00000000000ffe1fffffe3332ffff0000fffff330bf000000ff00000ffff0000000000fc00ff0007e00fc00fff00ff01effff00fff81fffffffffff001e003ff00000000003ff000ff00000
  | 3, 6 => 0xffff000007fff000000000000000000000000000fffffffff00000ffff1cccd0f9e039ccfdceccf570000000007fff0000000000001f1c73e3332f269fc6300000330a01c00e3332f200fc6333200330aae3fc1cffd0dfe039cccdfeccff5e38c1cfff8dff039cccdcaccff5
  | 3, 7 => 0xfff0ffffe7fffffe0ffffffffff0000fffff8000e3e000000f0d80e38cffccd0d96ff9cccdcafff55ffff000000e1800000f10c000060000fffffffffe3e0f0ef3fffffffff1cccd7fff039cfffffccf5f03f0ffffff1ff00000000000000fffffffffffff0000fffff0001f
  | 3, 8 => 0xe38cfffffffff039cccdcaffffffc0f000000000ffff00f0300000ff8cffccd7f96000000000000000000e3332f269000000000330aafc00fff0e7fe7000000000000000000000000000fc6333235330aafc00fffffffe7ffffffff3ffffffffffcfcf7df7ffffffffffcfdd
  | 3, 9 => 0xff8cfffffff96fffffffcafffff0000ff00000000000000000000000001f0f18e180000000000f266fffffffffffffffffccdcaffff5fffffffffffffe3fcfcffbfcfdd0000ffffff1e7e3e0f0ef3f0d990000fffff8000ffffff000ffffeffffe0f0e71e7e3e0f0ef3f0d99
  | 3, 10 => 0xfff0ffff07ff8fc00fff00ffe1ffc00ff0007e00fc0000f0000e01fc00fffff8000fffffff00fffe0ff8cfffcf7ff7fffcffffbfffdffff000ff001f8fc00ffffcff1fee38c1cccd0d96ffffffffffffff0000ffccd0000ff9c00000fff400000fff0e71e7ffe0f0ef3fff99
  | 3, 11 => 0xffffffffffffffffffffffffe1f03f0ffff001f8fc00ff0fcffffeffff00ff001f80000ff0fcff1fee38cfffff8d9600000000000000fffffff0e7fe7ffffffffffff9f0000fffff8000000000000ff1e00000fffff8000fc0000000ffe00ffffffff07ff8ffffffffffffff
  | 3, 12 => 0xfc00ffffffe00fc00fff00ffe1ffffffffff8d96fffffffffffff5fc0f1f0018e001c1f001000020000000000000001c1f0f10c0f266e38c1cccd0d96ffffccdcaccf5503ffe0ffff1ffe3fff0efff0df9ffffe0f0e7fffe3e0ffffff0d9fffffffffffffffffffffffff1fe
  | 3, 13 => 0x3ff000f18018001f0000c00060ff8c1cccd0d96ff9cfffcaccf5503f0ffffff1ffffffffeffffffffc0fff00ffe0700000000000000e38c000000000ffffccdca0000003f0fffff8000ffffff0fcfffe0ffffffffff1e7fffffffffffff903f0e0f0e71e7e3e0ffefff0d99
  | 3, 14 => 0xfffffffffffffe3e0ffeffffdfffffffffffffff000000000ff1e00073003328069006300035000a0ffffffccd7f96ffffffffffff5ffffffffffffffff9cfffcafff5ffc001c0000c00fc00fff00cce150000ff00f8000ffff0000000e00fff0000000000fc00ffffc00000
  | 3, 15 => 0xffffffffffe00fffffffffffffffc00fff0e7fe7e3e0f0ef3f0d991c730000072690000332350000a03f0000000000ffffff0fc000000000ffff00000fc0000000fffe0ffffffffffffffffffffffccf55ffffffffffffffffff0ef3ffff9e000ff0000c00fc00ccd00ffe15
  | 4, 0 => 0xfff0ff0007e00fc00ffffcffe1f0000fffff8000039c00000ccf40fff0ffff07ff80000ff0fcff1fefff0ffffffff8ffffffffcffffffff0ffff07ff80000000000000003f0e0ffe71ffe3e0f0ef3f0d99fc00e00007000fc00fff00f0c19fffffffffffffffe0ffff3fff9f
  | 4, 1 => 0x3f0e0ffe71ff00000000000000ff8cffccd7f96039cccdcaccf55ffffffffffffffc00ffffcffffffffffffffffff0000ff0fc00000fc00000000000fffffff0000000fffffffffffffffffffffffffe0e38cffffffdf7fffffcffbffffdfffffffffffffffffff0fcffffe
  | 4, 2 => 0xfff0e0000ffe000000fff8003f0fffff81f80000ff0fcff1feffffe0f0e71e700000000000000fc00ff0000000fc00fff00ffe00fc0000000000000000000000000fc00e0f0e71e7ffe0ffff3f0d99fffffffffffff0000ff000ff01effffe0ffe71fffffffffffffdff
  | 4, 3 => 0xfffffffffffffffffffffff0d9903f0fffff81f8ffff00000fffe00000ff0007000fc00f0e00ffe19ffffffffffffffffffff00fffffffff00ff001f8fffffffff00000fffffffff81f8fffffffffffffeff8c000000000ff9cfffca00000fc00ffff07e00fc00fff00fffff
  | 4, 4 => 0xe38cfffff8d96039cccdcaccf55
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4bf049ff02bf848a5ff0fcff1fee38c3cccd1d96279cccdcaccf55ffff92aabc1459252aaaa300000924a92aab8000ffff5555c557e0ffffbeeefddd7fffffffffddff54920495502ab84800ff000ff01e2495e4f0e75e7e3e0f0ef3f0d99fffffffffffff9252aaaa3aa81f
  | 0, 1 => 0xe9207d5543eba6d08ffd00ffe1ffffffffffffff9252aaaa3aa81fe1003c4441c922508ccd00cce15ffffbeeefddd7b75aeefa3cce15fd20ff5547eba9000aaa00aa81fb6dff6faff5e7fffff5ffff5ff9ff6affffffebafffffff5cffffffd20ff5547ebafd08fff00ffe1f
  | 0, 2 => 0x924afffff8000ffff5555cfffe0fd20ff5547ebafd08fff00ffe1fe9207d5543eba6d08ffd00ffe1fb6dff6faff5e7fffff5ffff5ff9ffff92aabc145daf7ffaff551e02495e4f0e75e7e3e0f0ef3f0d99ffff92aabc145fffffffff557e0924afffff8000ffff5555cfffe0
  | 0, 3 => 0x2495e4f0e75e7e340f0ea3f0c196db5edf5e7fffebe0ffef3ffd9febf07dff43ffa6dadffdfcffffffd20ff5547ebab508eef00eee1f4b6049ff02ab848a5ff05cff1fe924afffffbebaffff5555cfffff1c73c3332e269d86333235330aa16df82aabc14592f7002ff001e0
  | 0, 4 => 0xb6dfffffff5e7fffff5fffffff9fd20920004000fd08fff00556004bf049ff02bf848a5ff0fcff1fe6db5000007fff0000aaaa30001fdb6a1b0f18a181c1f0f10c0f2664920495502ab848a5ff05cff1fefffffffffffffffffffffffffffebfc7dffd3ffe6fbdffdfefffff
  | 0, 5 => 0xfd20ff5547ebafd08fff00ffe1ffffffffffffffdaf7ffaffff9ff2495e4f0e75e78240a0aa3a08192495e4f0e75e7e3e0f0ef3f0d99924afffff8000ffff5555cfffe000000000000006dad5555c557e0e9201000000006d08ffd005560002df00aab814502f7000ff001e0
  | 0, 6 => 0xfb6afffffbebaffffffd5cfffff80007d55400006d0855500ffe00e38c3cccd1d96279cccdcaccf55924afffff8000ffff5555cfffe0fffffffffc145ffffffffffffe000006d5543eba000000000aa81ffffffffffffff9252aaaa3aa81fb40fb600fd407b75a00f0300e01
  | 0, 7 => 0x4bf024aa4154248a5ff0fc559e1b6df92aabc145fffff5fff557e0a28c34c8d1586279cc4dcac4f51ffff92aabc145ff5afffa3556002495e4f0e75e7e3e0f0ef3f0d99ebfc7dffd3ffe6fbdffdfeffffffffffffffffffffffffffffffff924afffff8000925200000aa800
  | 0, 8 => 0x4920090500a1800000a0000a006924afffff8000ffff5555cfffe0db6a1b0f18a1810120a0000a00600006d5543eba6dad5555cfffff492f4955baabd4a52ff003ff01ee9207d5543eba6d08ffd00ffe1f16df82aabc145daf7112ff111e002df00aab81456f5a555a355600
  | 0, 9 => 0xb6df92aabc145fffff5fff557e02495a4e0e55c7e3e0f0ef3d0d91fd20ff5547ebab508eef00eee1f4bf049ff02bf848a5ff0fcff1fefd20920004000fd08fff0055600fffffffffffff9252aaaa3aa81f4bf008ee009d048a5ff0fcdd1f42495e4f0e75e7efedf5ffff5ff9
  | 0, 10 => 0x6db50000041450000aaaa300000fd20ff5547ebafd08fff00ffe1fffff92aabc145fffffffff557e0ebfc7dffd3ffe0210aa8a2aa81f6d20ed5547ebae900ffe00ffc1f924af6faf8000ffff5555cf5fe0e9207d5543eba2508eed00eee1f6db56d55441450000aaaa3aa800
  | 0, 11 => 0x264549ff0540748a555a5fff1e1924a92aabbebaffff5555c557ffa28c34c8d1586279cc4dcac4f51ffff92aabc145fffffffff557e0fd20ff5547ebafd08fff00ffe1f924afffff8000925200000aa8004bf049ff02bf848a5ff0fcff1fe2495e4f0e75e7c2e0f0af3f0999
  | 0, 12 => 0x2495e4f0e75e7a3c0e0ee3e0d192495e4f0e75e7e3e0f0ef3f0d992495e4f0e75e7e3e0f0ef3f0d99e38c34c8d1586279cccdcac4f51924abeeef8000ffff5555cddfe04b6049ff02ab848a5ff05cff1feb6dff6faff5e79252a0aa3a08196db56d5547fff0000aaaa3aa81f
  | 0, 13 => 0xffffbeeefddd79252aaaa388815fffffffffffffffffffffffffff4bf049ff02bf82508aa5a0aa61e6f6a00aabfeba02f7aaa5c001ff43c049ff0099048a5dd0dcff1f4ebfc10aa901446fbdffdfe557e0fd20ff5547eba90a5aaa5caa9ffb6dff6faff5e7fffff5ffff5ff9
  | 0, 14 => 0xfffffffffffffff5afffa3ffe1fe9207d5543eba0000aa800aa81f924afffff8000ffff5555cfffe002df6dfffbfff02f7000ffaa9ff9095ff5540145fd08555a3ffe002495e4f0e75e7e340f0ea3f0c19ffff92aabc1459252aaaa300000fffffffffffffffffffffffffff
  | 0, 15 => 0x26d5edffe75e7ebe5f5effffdf94bf049ff02bf80000aa0a0aa01e140382002c00190420020100000ebff7dfffbfff6fffffdfffffff6db5000007fff6dadfffff557ff2495e4f0e75e7e3e0f0ef3f0d99140f8200bc00592520020300000924adbffb8000ffff5555cff7e0
  | 1, 0 => 0x26d5e4fae75e7ebe5f5efff5df9ffffffffffffffffffffffffffffd20be4445c92b508eef00cce15ebf03cee41dd26dadffdfcddff5fffffffffffffff5afffa3ffe1f92dffffff8145ffff555fffffe0024a00aab800002f70005c001e0fffff6faff5e7ffffffffff5ff9
  | 1, 1 => 0xffff92aabc145fffffffff557e0fbfefffffbffeffffffdfefffff82487dffd00006fbd5555cfffe0e38c3cccd1d96279cccdcaccf55e3cc7dffd1d966fbdddddeffff5fff0ffff47ffafdadffffcfffffebfc74fad35e66fbdffdfef5ff9db6a1b0f18a18141e0e1080e246
  | 1, 2 => 0xffffbeeefddd7b7deeefebccf552495a4e0e55c7a3c0e0ee3c0d1126d5edffe75e78240a0aa3aa8192495e4f0e75e7efedf5ffff5ff9208424c0c1586278cc4dcac4f51e38c3cccd1d96279cccdcaccf55ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 3 => 0xefbd3cccd5dd7279ceefebccf559000ff5540000fd0855500ffe00924adbffb8000ffff5555cff7e0fffffffffffffff5afffa3ffe1f1c70c33306268d82133234330aaebfc3ceed1dd66fbdffdfeddff56db50000075e70000aaaa3000192495e4f0e75e7e3e0f0ef3f0d99
  | 1, 4 => 0xdbfadbffbabf8ffffff5fcff7fe024000aa0000048a55505c551e000006d5543eba6dad5555cfffff924afffffbebaffff5555cfffff4bff49ffbabfd4af7ff0ffff1fe02d000aa0014000a5000fc001e002df00aab814502d6000eb00140ebac7dddd3fbe6f9cffdcafff5f
  | 1, 5 => 0xe3df3ceef9dd727deccdebccf55e3803ccc41d92258cccdc8ccf55e1007d5541c926d08ddd00ffe156fff00aabffff02f7aaaff001ffff6affffffebafffffff5cfffffffff92aabc145fffffffff557e002df00aab814502f7000ff001e0b40fb600fd407b75a00f0300e01
  | 1, 6 => 0xfd20ff5547ebafd08fff00ffe1ffd20db5506ab8fd08fff00ff61effff92aabc145fffffffff557e0b6dfffffff5e7fffff5fffffff96db5000007fff0000aaaa30001f924afffff8000ffff5555cfffe0ffffdbffbebfdfffffffffff7fe4bf000aa0014048a5ff0fc551e0
  | 1, 7 => 0x924a120a18000141f0010c00260fdb5fff5e7fffffe8ffff3fff9f6ff549ff07fff48a5ffaffff1ff49b0000002bf80000aa0a00001e2495e4f0e75e78240a0aa3a0819fffffffffffffdaf7ffaffff9ff024049ff0000048a55505cff1e0e1843cc4c1d962788ccdc2ccf15
  | 1, 8 => 0x6db5000007fff0000aaaa30001fe3083cccd1c92279cccd48ccf55fd20ff5547ebafdadfff5cfffff1453c3332e061d86331235330a84bf049ff02bf86dadff5fcff7fe000000000000048a55505c551e0fd20ff5547ebafd08fff00ffe1f02df00aab81454af7110ff111e0
  | 1, 9 => 0x924afffff8000ffff5555cfffe02495e5f1e77efe3e0f0ef3f2d9be1003c4441c92258cccd48ccf55a00c3400d1406271800d0200e01a28c3cccd1586279cc4dcaccf51e38c3cccd1d962718ccd82cce15ff6affffffebafffffff5cffffffd20ff5547ebafd08fff00ffe1f
  | 1, 10 => 0xffffffffffffff3f2faef3fad9f1c20c31106228d800332003300ae3df3ceef9dd727ffccdffccff5ffff92aabc145f3f2faef3505801403c3112e2299042002012200aed20fd5547ebaed08fff00ffe1f4bff49ffbabfd4af7ff0ffff1feb40fb600fd407b75a00f0300e01
  | 1, 11 => 0xfffffffffffffb7deeefebeef5fe3ce3ceef9d9627ffccddeccff5fd23ff556febbfd4afff01ffe1f2495e4f0e75e7efedf5ffff5ff9fdb592a0a4145ffe8ffff355780000000000000000a50005c001e0db6a1b0f18a1818170f00c0f066fd20ff5547ebad800ffa00ff81f
  | 1, 12 => 0xffffbeeefddd7fffffffffddff5ffff92aabc145b7deeefeb44740fd20ff5547ebafdadfff5cfffff1c73c3332e269d842332213300ae3df3ceef9dd727ffccdffccff51c73c3332e269d86333235330aa00006d5543eba000000000aa81f9000920000000fd085550055600
  | 1, 13 => 0xe3cc3ceed1d966fbdddddeddff5ebfc7dffd3ffe279ceedeaeef5fffff92aabc145fffffffff557e0f920ff5543ebafd08ffd00ffe1fe3407dff41c926dadddd5cffff5b6dfffffff5e79252a0aa3aa8192495e4f0e75e7e3e0f0ef3f0d992495e4f0e75e7ebe5f5efff5df9
  | 1, 14 => 0xe38c3cccd1d9627bdccddeccff56ff580aaa4145ebe5ffeff555e0924afffff9402ffff5555cfffe1f3cebeeef9d96b7deccdcaccf55ebfc7dffd3ffe6fbdffdfefffffb495f6f0e75e7ffe8f5ff3f5f99924afffff8000ffff5555cfffe000006d5543eba000000000aa81f
  | 1, 15 => 0xf3cefffff9d96ffffddddeffff5fffffffffffff9252aaaa3aa81f924afffff8000ffff5555cfffe0924afffff8000ffff5555cfffe0ffffdbffbebfdfffffffffff7fe00006d5540000000000000aa800fffffffffffffffffffffffffff2495e4f0e75e7efe8f5ff3f5f99
  | 2, 0 => 0xe9203c4441c926d08ffd00dde15ffff92aabc145fffffffff557e00000411102228482111014330aaeffdfdfff7fffeffdffffffffffdbfafffffabf8ffffff5fcffffe26d5edffe75e7cae5f5affff9f9ffff92aabfffffffffffff557ff2495e4f0e75e7e3e0f0ef3f0d99
  | 2, 1 => 0x924a92aab8000ffff5555c557e0fd20ff5547ebafd08fff00ffe1fffffdbffbc145fffffffffff7e000000000000006dad5555c557e0fd20ff5547ebafd29fff14ffebf00006d5543eba000000000aa81f924afffff8000ffff5555cfffe0ffffbeeefddd7fffffffffddff5
  | 2, 2 => 0xfd20ff5547ebaf508fef00fee1f4bf049ff02bf848a5ff0fcff1feebfc7dffd3ffe6f18ffda2ffe1f140082000400090000020000000e38c3dcdd1f9e279cccdcacef57924afffff8000ffff5555cfffe002df6dfffbfff02f7000ffaa9ff00006d55434a2000000000aa819
  | 2, 3 => 0xfdb5ff5547ffffd08fffa3ffe1f6d20000007eba0000aaa000001fffacffddd7fbeff9cfffcafff5f924afefef8000ffff5555cfdfe082083cccd1c92279c44548ccf55ffacbeccd5d96b79ceefcaccf552495e450475e7e100f0ea3f0c19edb5fdf5e7fffefe8ffff3fff9f
  | 2, 4 => 0xb6dff6faff5e7f3f2f0ef3f0d99ff6affffffebaff5afff00ffe1fdbfadbffbabf8daf7ff0fcff1fefd20ff5547ebafd08fff00ffe1f0000000000000000000000000002495e4f0e75e78240a0aa3a0819924afffff8000ffff5555cfffe02495e4f0e75e7e3e5f0efff0df9
  | 2, 5 => 0xe1003c4441c922508ccd00cce152405000005407000000a0300001e39d3cccd1dd7279cccdebccf556db5090507fff0000aaaa30a01fb40ab600fd402b75a00f0000e0102dc00aa9014402b5000fe001e0e1003c4441c922508ccd00cce15e38c3cccd1d96279cccdcaccf55
  | 2, 6 => 0x4bf049ff02bf848a5ff0fcff1fe6db5000006bfd0000aaaa30001e4920090500a1800000a0000a006fffffffffffff9252aaaa3aa81fdb6a1b0f18a181c1f0f10c0f266ffff92aabc145fffffffff557e0ff6affffffeba9252aaa00aa81f02df00aab814502f7000ff001e0
  | 2, 7 => 0xb6dfffffff5e7fffff5fffffff9e3083cccd1c92279cccd48ccf552495e4f0e75e7e3e0f0ef3f0d992495edf5e7fffe3e0f0ef3fad9febf07dff43ffa2508eeda0eee1f924afffff8a18ffff5555cfffe6924afffffaab8ffff5555cffffedb6a1b0f18a181c1a0f1000f206
  | 2, 8 => 0xfffffffffc145ffffffffffffe06ff5edffe7fffebe5ffeffffdfffffffffffffffb7deeefebeef5ffffffffffffff9252aaaa3aa81fff60ffff47ebafdadfff5cfffff924afffff8000ffff5555cfffe000000000000006dad5555c557e06db5000005dd70000aaaa300015
  | 2, 9 => 0xb40fb600fd407b75a00f0300e0126dfe4faff5e7e3f7f0efff0df9924a92aab8000ffff5555c557e0924afffff8000ffff5555cfffe0e9b47df5c3ffe6fa8ffdf2fff9fe38f3cccf9d9727deccdcbccf554bf549ff02bfd48a5ff0ffff1fe02df00aab81456fff555ff557e0
  | 2, 10 => 0x6db5000007fff0000aaaa30001f924afffff8000ffff5555cfffe0140382002c001d86311215110a0924afffff8000ffff5555cfffe0000024004140200000000000801e38c3cccd1d966fbdddddeddff524956450475e70000a0aa3a0819fd20ff5547ebafd08fff00ffe1f
  | 2, 11 => 0xebbc3cccd3ffe279ceedeaccf5fffff92aabc145fffffffff557e0fd20ff5547ebafd08fff00ffe1ff7df92aabc145fffffdfff557e0db6a1b0f18a181c1f0f10c0f266fffffffffffff9252aaaa3aa81ffffffffffffffffffffffffffff49206d5543eba00000a000aa81f
  | 2, 12 => 0xfffffffffffff92f7aaaffaa9ff02df00aab81450252000a3000002495e4f0e75e7ebe1f1ef7f1db91c31c33126269d860332313308ae38c7dddd3fbe279cccdcaeef5f00950000001450000000a300000fffffffffffff9252aaaa3aa81f0240edffe0000ebe55545cffde0
  | 2, 13 => 0xffff92aabc145fffffffff557e0924afffffbebaffff5555cfffff00000000000006d085550055600fd20ff5547ebafd08fff00ffe1f2495e4f0e75e78240a0aa3a0819fd20ff5547ebafd08fff00ffe1fd92a120018a18141a0a100002062495e4f0e75e7e7e8f0ff3f0f99
  | 2, 14 => 0xffff92aabc145fffffffff557e0145382222c041906300235000a0000f0000b8005025200003000005ff0cbff06bf8d8a5ff2fcff1fefd20ff5547ebafd08fff00ffe1f2495e4f0e75e782e0a0af3a0999e79dfcfcf7df7e7fcfcffbfcfddebfc7dffd3ffe6fbdffdfefffff
  | 2, 15 => 0xfffffffffffff9252aaaa3aa81f4bf049ff02bf848a5ff0fcff1fefffffffffc1459252aaaa3aa8001c73c3332e269d86333235330aaeb687dffd3eba6fbdffd5cfffff1c3382002e2699042222210000a6db5edf5e7fff8240aaaa3aa81fffffdbffbebfd9252aaaa3aa01e
  | 3, 0 => 0x6db5000007fff6dadfffff557ffa2dc7dffd35e66fbdf5dfeffff91c73c2322e061d86333235310a802df00aab814502f7000ff001e0924afffff8000ffff5555cfffe0fffffffffffff9252aaaa3aa81fe3ce3cced9d96279fccdceccf75d920ff5542ab8fd08ff500ffe1e
  | 3, 1 => 0x249524c0c75e72380e0ee3c0d19000000000000025080050000600fd20ff5547ebafd08fff00ffe1fff6affffffebafffffff5cfffffdb6a1a0e188101c1f0f10c0d264fffffffffffffff5afffa3ffe1ffffffffffc145ffffffffffffe0fffffffffffff9252aaaa3aa81f
  | 3, 2 => 0xfffffffffc145ffffffffffffe0e38c3cccd1d96279cccdcaccf554bf049ff02bf848a5ff0fcff1fee1843c4441d962508ccd82cce15db6a1b0f18a181c1f0f10c0f266fd20ff5547ebafd08fff00ffe1ffd20ff5547ebaf100fae00fac1ffffffffffffffff5afffa3ffe1f
  | 3, 3 => 0xe38c3cccd1d96279cccdcaccf55000000000000000000000000000dbfafffffabf89252aa0a0aa81e924a92aab800092520000000000ffff92aabcb5dfffffffff557e6924afffffa228ffff5555cfffea4bf06dff43ffa48a5ff0fcff9ff0000495502ab8000000000aa01e
  | 3, 4 => 0xe1003c4441c922508ccd00cce1500000000000006dad5555c557e06db5000007fff0000aaaa30001ffbee3fcfd9f9e379ecedcacef5702df00aab814502f7000ff001e06db5240047fff0000aaaa30081ffffcffffd7ffeffbdffffefffff000000000000000000000000000
  | 3, 5 => 0x6db5edf5e7fffca40ffaa3ff81ffd20ff5547ebafd08fff00ffe1f00006d5543eba000000000aa81f6db5411107fff0000aaaa32201f924adbffb8000ffff5555cff7e0fd20ff5547ebafd08fff00ffe1fffff92aabc145fffffffff557e002df00aab814502f7000ff001e0
  | 3, 6 => 0x6db5000007fff0000aaaa30001f00000000000006dad5555c557e0ebac3cccd1f9e279ccedcaccf570000000003eba0000000000001f1c73c3332e269d86333235330aa1c62c3332e228d86333214330aae3dc3ceed1dd627bdccdfeccff5e38c3cccd1d96279cccdcaccf55
  | 3, 7 => 0xfff5ffffe7fffffedffffffffff924afffff8000f3f250450fad80f38cffddd1d96ff9cdddcafff554920000000a1800000a000000062495edf5e7fffe3e0f0ef3fad9fefbd3cccd7fff279ceefebccf5ffffffffffffff9252aaaa3aa81ffffffffffffff9252aaaa3aa81f
  | 3, 8 => 0xe38c7dddd3fbe279cccdcaeef5fb40f9200bc005b75a00f0300600ffacffddd7fbe9210aaa82aa81f00004111022280000000002200afdb5fff5e7fff9240aaaa3aa81f0000000000000482111014110a0ffffffffffffffffffffffffffffffffefeffdf7ffffffffffdffd
  | 3, 9 => 0xffeefffffffbefffffffdefffff9000ff5540000900000000aa8000000090500a180000000000a006fffffffffffffffffffffffffffffffffffffffff7fefeffbfefdfb6dfffffff5e7f3f2f0ef3fad99db6afffffaab8ffffff55cffffefffff6faff5e7f3f2faef3f0d99
  | 3, 10 => 0xfff0ffff47ffafd08fffa0ffe1fb400b60045402b50800f0000e01ff6afffffc000fffffff5cfffe0ffbdfffdf7ffffffcffffbfffdffff0dbff06bf8fdadffffcff7fee38c3cccd1d966fbdddddeddff59208ffddd0000ff9c55548fff40b495fff5e75e7ffe8f5ff3fff99
  | 3, 11 => 0xfffffffffffffffffffffffffffdbf0ffff42bf8fdadff5fcffffeffffdbffbebfddaf7ffaffff1fef3cefffff9d96925288882aa815fffffffffffffffffffffffffff924afffff8000daf75505cff9e0924afffff8000ff5a55500ffe00fffffffffffffffffffffffffff
  | 3, 12 => 0xff6affffffebaff5afff00ffe1ffffffffffddd7fffffffffffff5900a120018000141a001000020000000000000000c0d0510c05260f3cebeeef9d96ffffddddeddff526dfe4faff5e7e3f7f0efff0df96db5e4f0e7fffe3e0faef3f0d9ffffffffffffffffffffffffffff
  | 3, 13 => 0x24a000a1800000170000c00060ffacbeccd5d96ff9cfffcaddf55fffffffffffffffffffffffffffb40fb600fd407925200a0300801f3ce92aab8104ffffdddde557e0dbfafffff8140ffffff5fcfffe0ffffffffff5e7fffffffffffff96ff5e4fae75e7ebe5ffefff5df9
  | 3, 14 => 0xffffffffffffffbf7ffeffffdfffffffffffffffdaf7ffaffff9ff0053002228041006300035000a0ffffffffffffffffffffffffffffffffffffffffffdefffebfff5ffd20be4445c92fd08fff00dde15900ab600f8000b75a0050000e00fff092aa04140fdadffffc557e0
  | 3, 15 => 0xffffffffffffffffffffffffffffdb5fff5e7ffff3e0faef3fad9f0c310000062690000222210000adbfa92aab8140ffffff5fc557e09240ffff40000fdad5555cfffe0fffffffffffffffffffffffffffffffffffffffffffffffffffffff100ff5541c92fd08ddd00ffe15
  | 4, 0 => 0xfff0ffff47ffafdadffffcfffff924afffff8000b7de44548eef40fff0ffff47ffad8a5ffafcff9fffffaffffffffaffffffffcffffffff0ffff47ffa9000aaaa0aa81f6ff5edffe7fffe3e0faef3fad9ffd20f650474a2fd08fff00f5e19ffffffffffffffffaffff3fff9f
  | 4, 1 => 0x6ff5edffe7fff8240aaaa3aa81fffacffddd7fbeb79ceefcaeef5fffffffffffffffffffffffffffffffffffffffffdaf7ffaffff9ffff6a92aabc000fffffff5c557e0ffffffffffffffffffffffffffff7dfffffffdf7fffffdfffffffdfffffffffffffffffffffffffff
  | 4, 2 => 0x9000fff5e0000ffe855550fff80dbfafffffabf8daf7ff0fcff9fefffff6faff5e79252aaaa3a0819fd20ff5544000fd08fff00ffe00fd209200040009000aaa0000000fdb5f6f0e75e7ffe8ffff3f5f99fffffffffffffda52ffaa3ff81ffffffffffffffffffffffffffff
  | 4, 3 => 0xfffffffffffffffffffffffffffdbfafffffabf8ffffff5fcffffeb400ff55474a2fd08f5f00ffe19fffffffffffffffffffffffffffffffdbffbebfdfffffffffff7fefffffffffebfdfffffffffffffeffac928894104ff9cfffca55740ff60ffff47ebafdadfff5cfffff
  | 4, 4 => 0xf3cefffff9d96b7deccdcaeef55
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 545 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 545 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 545 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 545 then wireAt i else 0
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
  | 5 => 1
  | 6 => 29
  | 7 => 482
  | 8 => 420
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x14892dad
  | 6, 0 => 0xedd6c0a1e27d698ae04287acd2866873ca70540bbe34ffefb05433b3adc25d45ad65494bab83590aa7cda8559ed96321964cad3788311a1879a5fa8e743815e56cf255a664fe45086333b45e4ac2604047a31b9f3ce5c90332abe6ee32614f1e2ceb890126dfc6b124985e9821ff3dc50b7a9a26
  | 7, 0 => 0x22ee679722e2f89f2277646122508b8921a2013420e552502095c482202c095d200923701e6fda161e4bb9171d4bb7dd1cf51ab41cbc460c1cadccc41c8dd8af1c463f541b69c1021a64ce49196f8b13193520121931313f17f6394e175808f016d9da46165ad6cc1557faf414fe3c5e1399e5af12f79db5129de70a12468c3812373fbc12344f22122445000ffd77280dcbec5d0d69f8b30d4662230cd142340cbe7aec0ca67d530c51f0e90b9cd77b0ae507220ac65b250a6e173a0a448bfe0975d7d209380fd408ec05ad08d25643072f7f9a06eb5efe060df97304f27c6e04bc78390469870f039d8bc802dd72760285c8da02309e34019b0ddb00ddacaa
  | 7, 1 => 0x487a726247f5327946866525461b34f445805f4b452fd3f8449cab7f4345d1d14313e077426c37d541d1236f4128b85840f254fc4062af31403b1c1940383abf3fea01423e492b2e3e06d4c33da1925e3c41a1ca3c3132a73c1464d739b5888339a231d3393070e13926d0fb391876fc389862be37235dc336e9b4de35bd43ca356e70cb347febe233fed9d1336609f7335a973e3293c93d32607e9c318162f630e893b330cc821c300b87312fd2bb572fce003c2f3b37e52f2ce4cc2eecde952dd7bb7d2d3c4e342cf0b8ef2b9b32122b6264c42b57d14a2a9d141728a985ec285c4dd928370b722795f4ba26cf67d326bde4b625b09a14254d36b023d66c01
  | 7, 2 => 0x68ca457668bb60346889e07367fe6ecb679e92206770f19466c3c2166682dd5d65a07173655ad61764e7d4c56409cfc163e0daa3639ff5ea62ccf2c462a06cac61c4ca0961b8fef3610723525fd8f5d75f58cc9f5ec9c80b5ea479365e7a48b85e73693b5d81b6995d2738d75c75eba05c09abb45bd7019d5bc1c96e5baf4fea5ba40c035b72c7095b5bdba75b2597be5b1887d35795859a577cac4657725e56570aca4e566cd1dc5432c211542fb27453ba1c8253877f1853404fd452ffcd5b51b27c0b4f794c924f3dc68f4f3155844f29e0d14d6518eb4d5727714cafc42b4bef3d264b453a6c4ab7752c4a476bf949d14abc4982a83a48eba98648d1af47
  | 7, 3 => 0x8a89fb078a6c67b389a81592898d9a64896d434e890870db88e82bac87e64047868e905285ab29b385325e86846045eb84408b86842ce84783ff176483b60a8a83b3d10982bdd06b82af60f18159c9f080761e00800163fe7f7740317f16c98d7ed72b9e7e36f1407e1a41d17d573e807d0a8db37b4e07a07b3c6fc47b2cdee67b040a537abdbb327a71e2597947844079069f87782763937752afe9774daf857516bf66744bcde373fad5ba73ed845973b93c3b7378819a72f8aabc7261ed79722f1a60719899b9705096567029b86d7020e91c6fb564ed6ee49ddb6ed607c66def1a866dc9ac696c99d2e26bdbbe3f6bc734426af397156a77f3216a739801
  | 7, 4 => 0xa9fd05ada94040b6a933221da920f00ca8dc3fafa84c7657a7d3d57ba6b39975a699b8eba5b70c88a5b5c75aa51e3323a5131d6fa4f402a5a48c7509a454e127a3d01aa3a3ba5e21a28cf627a25204a3a243637da20951b7a1eabffda144e972a13bc272a11191f4a0e44839a00a0aa49ee8402f9e57715f9dede79d9d693aad9c542b6c9c115c8e9b69b2ca9a9a9c9d98df513a98d5e95c98d1428797acbdb19757991a9412f55d93e0da4193646bf0928f3749925ff3039185352091607a00914b90ad913e8f9f9113a2ba90f27a0090274c788ff1716e8f599bbe8f0d1f5a8ecc3aa18ec5d16a8deb1aab8da15e9c8d6196138cc75b0d8b41cc588b02c9b0
  | 7, 5 => 0xcd88a925cd679067ccf611f9cc312688cbd7efceca299d24ca1b98ddc994b0ecc952a32ec871f6cbc7d6cdfec61e73d1c4b4984bc45af3f8c3a53f24c1e6d52bc1d83ae8c11c134cc07bc497c03691f8bfee87bcbf9eb5febec32b5fbda223f5bd0f724abb907953bae5d9d9ba389469b9344ae2b894ad2bb8326cf4b7cf8f64b7ae08a2b7a1f54db7599c14b732ac36b6b87180b678c9cab5f12616b5c738d6b56a96cab55e57c8b3e0c6e7b398956eb38e477eb2de4f3db21bc137b21132e4b1d6f7a8b17be717b12b8a76b03607c1af31cc0faedcd46bae99b408ae42d19aae27b593ac52b293ac013418abc7603fabb90372ab755dceaaab4b85aa66fef0
  | 7, 6 => 0xf08555aff06e3af4f01e2c64efacdc0aeefdf988eee682d4eed6a05ceda1b045ed36b700ec3446d8ebca6b59eb7388ebeab87239ea86bbdde97b99cce965b42be75ca57ce6bc9ed9e651a75de6264571e5cf861ae4cb9d88e3d9d697e2e37376e2e25028e2134819e1a18727e13c4d92e123dac1e11b01c6e045310ae02ea024e01c9ac7dfcc4edcdf6a9961dedfcd84dede61eade6f68a2de635fcddda7b50cdd8c6fafdd1950dedc2f9540dc1e7956dbef145fdbb46fdbdb126aabdab46ea1da208f12d633f60ad5c22955d4f9c91cd4c3fe82d4a27a0dd3dcceafd2a1eb78d02833bad0070b00cfb91ec9cf1008b0ce21b05ace143b7dcde0cba1cdd1fc9c
  | 7, 7 => 0xffd52eb8ff27f417fd3b8b21fb8547f4fb7b65c8fb70e3a1fb003052fad9257cfaa06856fa01c57bf9fde3c6f905cab7f8b0cc1bf7cb9982f6bc8ae0f6b7773af6a6a6fdf619bb40f55246cef4c76597f4abbd70f4a87c20f494a606f4737d4cf323f456f29d48ebf28e22a6f24d3dedf2426102f23eb278f0efa983f0eb88a8f0befecff0af8180
  | 8, 0 => 0x2406283b23d66c0123ba19b02337f35b22a83ace227957f7209f67771f54e0291dedaf2f1cca14431c4f9d401b5837d81b23c1681aea0a4d1a3c9bce1795e897165c071915d59321158378621526407d13753dcd13741cbf136fccfe1203cd3d11f56dd811984aaf113370610fc3b1df0f3fa5900f0eb80d0e5d0d590e1ba54d0e0815b50dcb36fc0d82bce40c773f860c0d30c80bfe0a830a944c7d0a39349c09d68ccf09b19a3508f35af2089092cb084ce4640833f081082f42f207db97c807c4f17b069910f8068a022605dedabf053879fc04f8aa7204d926380449746d03b7b65302364b0c0225911702211b0c011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x44bce07c4328eb0143007ac4426ce24241a5e6104127055141082a1640fbaa51404f1c0b404bf1993ff68f7c3f2081f13ef803273e95daab3dd5d1c13d64d1663d5b38783d4653de3cecc7523cc3a4413c5a87423bec44403b7a38d33a9b4ae03a93fdb63a5d6d8d39b9f00639b58883393070e138e13390386f3fd6378e462f375cae6736b8da2f367490733665029135758c3a353ad8eb343d60ba32f7a62631cd2cc230290db42f2d3de32efa42272ed6cecf2eaf12402e4d59812dc2dfc42dbc729b2d85324f2d4e2c012b0034712a709c1529c14690298a64c92946da27281f543527b71d742795f4ba2651bd6225b09a14256fb55b254a64ef24ebbc02
  | 8, 2 => 0x701cc08b6ff842d26fe334a96fdeeb236fc23a426db13d6a6d9071996aa615616a49ed7c6992b6f7696c7d4d687be4eb686b79bd67fd978d670c27f96673a3f3658d4dec653f8376650d018564fe0ced64ea79b1640b0b2163e0daa3638c7ff9632cf89862e4a824615fcb71611f4c9560e283725f0070025e7a48b85df503545d9313835c4f4d0e5b642e405ad97149586cdc5d5843cc1457071c3856f6dacc56e8bb2355ca6f1f548865cf547a381d53f2a6e153a138d55288adbf5169f3c25146eedb4f47666b4d1f0d0a4d0926484b8bd0864942a334487a726248729a8747b97a1f475dbbe84732c7a14719203d4674aa7a46710d20455186bb44fac764
  | 8, 3 => 0x9980045f988a940b96d0746a95a5e40294ba15be93ed392e92e0a5cc92b76c1d9222e770920fb90a9176e31190bdf7528faf63b68e6174548dbb17a38d6196138c564a1f8870e3ea87eccaff87d44ae6878bfb77873e452386ca8c4985e9baae85096e75847d64f584515c6282bdd06b8162dfe380f867438033a9f3800163fe7fe33ba27fd0a08c7f3218677eb1fcf27e7070f57e1a41d17df89e587d7af2fe7cd1c3137c5139427b9511f57b34b1e67b0689127a7d51517a73dcc57a71e259789c2ad677eaa22876f5200b769239d875c248c775835276757c98e975799391755088bc744b2fc673f5bfea722f1a6071ed8a39716e180b70c409cc709f29e0
  | 8, 4 => 0xc56e85b2c4fea445c401c7bcc3c94e1ec32161ebc28895cfc2838668c1c961a3c1a17268c11ea7c2bffa6377bf932072bf203be4bf043721beaa9bedbe46a967be137c31bca839f7bc493651bbe65413bb5aa7dabb3c7291b8d96746b8acea46b873dd03b5f3d32ab398956eb2f317fab288bb04b1c03c6db07786a3afb0ccd5aec60e88ae99b408ae42d19aad2b887facd12ef0ac905a35ac03c689aaa5def9aa179779a9dcb0daa87d0737a854886da8249728a7d86a90a7d6ccb2a7b45779a787170ba4b1058ea4219285a31aba40a1f93924a11191f49f9d36f59f665d639f1e214a9ea809f79e6b37349e2ebeaa9d99e6009c2db8489a2e810c99e605dd
  | 8, 5 => 0xeb2abf7bea52f08fe7919837e7484ecae682d354e5b9d19ce4f1973be42de242e2b31bb3e2699555e1daa23be11b01c6e052c65fdf752a01ddcd7784dd4e61d9dcae7700db22e5a3da3e4308d9ce1a0cd98aad38d8a178c2d85ec19bd7a55292d7202886d70629ebd6d9413cd5a17579d5785759d56e1b5dd544fd3ed4faffb6d4a70246d3770f2dd33ae6d7d3360f72d2ef6187d2cc32a8d292fa8ed12c9509d0a04b2ccfa4eee7cf2bfc21cd2c68a3cd221a8ccd12eb77cd087d4bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb644391cb4cccc0caea6e3dcacc134fc88e04d1c7b2b977c7a1eb60c6961c3bc665ab70c65c11b6c5d12534c5b466f5c57106b6
  | 8, 6 => 0xff4ee851ff1600c5fdcbb131fdae81a5fbb07c3ffb7f6cb6fb7dff07fb692170fb443382fad91c3efa8ae9a3fa15893bf98822def83aaf27f7cf37def6b1a46cf649ea54f50052a3f4d53b27f4985f28f42190f3f4063ffcf3f7ad9df3b5d1abf3481209f2d2750bf2becd6af29d48ebf2721ab8f110d2ecf0cb414af0ca0198efced22eeda38237ed4cb68ced407379
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x108100000200400000000c200000590c2000000000001800000484000000082200000000e100000000b08000000038408000002c204000000a102000000000080000028400000000c204000001210200000000000010c0288000000218204000000000200200861010000021040a184c082600000010c100002188010100100430800006aa1840000430c02000021880100000981048000000100202006010c200
  | 1 => 0xc1102000828610000118304808008600440000000c810300218091000010c2008000000180200004311420000000800800001a430800000000420000430062000021a861000000040040800000282040000094102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x22c10412812481c1185042101042042003082082041
  | 7, 0 => 0x60c4d74d33533164cc3cf5544d021349140c30c3cf3ce34c
  | 7, 1 => 0x75161e04c4cc79b6cd5dd6c835128c45371b3d868a4cc299
  | 7, 2 => 0x2166c24e13d368f0486cf7cc04f80f55051878c30c7cf44f
  | 7, 3 => 0x3e00424d33137886da6154e26c23d06d374c4cc30c053308
  | 7, 4 => 0x4d350f20a7e09214c84cf3533cf59b3d36d80608c14d1555
  | 7, 5 => 0x64130c4cf6594d396630f3256136d331378c05330f74f5cd
  | 7, 6 => 0x20a31249331f7994c821330f3134ca2207994132934e53cf
  | 7, 7 => 0x20c3196d37d152558c3e735148f7d268c44f31331b212314
  | 7, 8 => 0x5524d04e1a4c4d34d34e828c2935d50548175db4d6314313
  | 7, 9 => 0x202a8d6cf3d38154d94cc4d334d54829322194c20f31348c
  | 7, 10 => 0x9523084d658f3593cf8102945e54d135320f8103e00484cc
  | 7, 11 => 0x4d730221b4e14db55a21421b04f7cc6ccb2b3193cf20d4c1
  | 7, 12 => 0x5cc4d321331779b3cc61b30d55d58c31060c7516d375275b
  | 7, 13 => 0x21332f4d3b8f6ccb5b3d62a15813534d15d34d344c58f21a
  | 7, 14 => 0x6db4d38426823130933c860d5216546903cf69a4d331d814
  | 7, 15 => 0x413
  | 8, 0 => 0x4cf4d53da3e54db30f3cf3d331651330f3cf4cf30f68c311
  | 8, 1 => 0x44f3cf4d348d4cc5534cc84f4cc30f317c133d33cc3d6359
  | 8, 2 => 0x32531730c3cc31334f79330f30f4cd41631330f3083cf40c
  | 8, 3 => 0x30f4db3cf31358f4cf3133214cf3d93194d945378c32530f
  | 8, 4 => 0x30c44a3183d330c31484c7535924934483d03d33dd3cf4d3
  | 8, 5 => 0x3104cc4db30c31350c4d350c7cc5cc84f3137d76d6310320
  | 8, 6 => 0x3d054f20c30f56531830f4cc5c868f20c4dd64f3cc4e530f
  | 8, 7 => 0x31330f3cf3d230d21f34c3cc3134d23cf30f4cc30f3d864c
  | 8, 8 => 0x3083cc4d35133d85d57cc3184de74c74c3d33cf4cc5cf3da
  | 8, 9 => 0x3cf5934cf31558f4cf31331130c4d12133cc4d33cc3cc21b
  | 8, 10 => 0x34f30c30f30f4e150c30f3cc4cf30c7d331a3de31a31330c
  | 8, 11 => 0x64c7653d454c4187cf40c3cf75244c30c3e14cc30f4da84c
  | 8, 12 => 0x3d530c30f3cf3d335478f31378c30c3df3cf30c4cf4d360f
  | 8, 13 => 0x3d33d2
  | 9, 0 => 0xf3cf30f30c30c3cf30c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 171 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 171 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1217 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 1216 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1217 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056)))) (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 (range_split z7_1200 z7_1216)))))))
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
private theorem z8_816 : ∀ i, 816 ≤ i → i < 824 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 816 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 824 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 (range_split z8_736 z8_752)) (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 48 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282302030598655367281061945380175872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109589__k11_aux

theorem PEqualNP.Outside.V_meta_109589__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302030598655367281061945380175872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302030598655367281061945380175872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109589__k11_aux.upper, PEqualNP.Outside.V_meta_109589__k11_aux.lower⟩
