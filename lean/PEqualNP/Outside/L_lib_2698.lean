import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2698_aux

def lin (a b : ℤ) (z : ℝ × ℝ) := (a : ℝ)*z.1+(b : ℝ)*z.2

theorem sound {K : Set (ℝ × ℝ)} {a b c d k : ℤ} {g : Fin 3 → ℤ}
    (h : ∀ z ∈ K, (k : ℝ)-1 < lin a b z ∧ lin a b z < (k : ℝ)+3 ∧
      ∀ j : Fin 3, lin a b z = (k : ℝ)+(j.val : ℝ) →
        (g j : ℝ) < lin c d z ∧ lin c d z < (g j : ℝ)+1) :
    ¬ ∃ x y : ℤ, ((x : ℝ), (y : ℝ)) ∈ K := by
  rintro ⟨x, y, hxy⟩
  obtain ⟨hlo, hhi, hj⟩ := h _ hxy
  dsimp [lin] at hlo hhi hj
  have lo : k - 1 < a*x + b*y := by exact_mod_cast hlo
  have hi : a*x + b*y < k + 3 := by exact_mod_cast hhi
  let j : Fin 3 := ⟨(a*x+b*y-k).toNat, by omega⟩
  have he : a*x + b*y = k + (j.val : ℤ) := by dsimp [j]; omega
  obtain ⟨hp, hq⟩ := hj j (by exact_mod_cast he)
  have hp' : g j < c*x+d*y := by exact_mod_cast hp
  have hq' : c*x+d*y < g j+1 := by exact_mod_cast hq
  omega

theorem int_preimage {a b c d t m : ℤ} (det : a*d-b*c=1)
    {z : ℝ × ℝ} (h : lin a b z = t) (h' : lin c d z = m) :
    ∃ x y : ℤ, ((x : ℝ),(y : ℝ)) = z := by
  have hd : (a:ℝ)*d - b*c = 1 := by exact_mod_cast det
  refine ⟨d*t-b*m, a*m-c*t, Prod.ext ?_ ?_⟩ <;>
    push_cast <;> rw [← h, ← h'] <;> unfold lin <;>
    first | linear_combination z.1 * hd | linear_combination z.2 * hd

def form (a b : ℤ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (a : ℝ) • LinearMap.fst ℝ ℝ ℝ + (b : ℝ) • LinearMap.snd ℝ ℝ ℝ

theorem slice_gap {K : Set (ℝ × ℝ)} (cv : Convex ℝ K)
    (free : ¬ ∃ x y : ℤ, ((x : ℝ),(y : ℝ)) ∈ K)
    {a b c d : ℤ} (det : a*d-b*c=1) (t : ℤ) (T : ℕ)
    (bound : ∀ z ∈ K, |lin c d z| ≤ (T : ℝ)) :
    ∃ g : ℤ, g.natAbs ≤ T ∧ ∀ z ∈ K, lin a b z = t →
      (g : ℝ) < lin c d z ∧ lin c d z < (g : ℝ)+1 := by
  let S := (form c d) '' (K ∩ (form a b) ⁻¹' {(t : ℝ)})
  have scv : Convex ℝ S := (cv.inter ((convex_singleton (t : ℝ)).linear_preimage (form a b))).linear_image _
  have avoid (m : ℤ) : (m : ℝ) ∉ S := by
    rintro ⟨z, ⟨hz, ht⟩, hm⟩
    obtain ⟨x,y,he⟩ := int_preimage det (show lin a b z = t from ht) (show lin c d z = m from hm)
    exact free ⟨x,y,he ▸ hz⟩
  by_cases hn : S.Nonempty
  · obtain ⟨v, hv⟩ := hn
    have hab : |v| ≤ (T : ℝ) := by
      obtain ⟨z,hz,rfl⟩ := hv
      exact bound z hz.1
    let g := ⌊v⌋
    have hvlo : (g : ℝ) ≤ v := Int.floor_le _
    have hvhi : v < (g : ℝ)+1 := Int.lt_floor_add_one _
    have gh : g.natAbs ≤ T := by
      have hl : -(T:ℤ) ≤ g := Int.le_floor.mpr (by push_cast; exact (abs_le.mp hab).1)
      have hu : g ≤ (T:ℤ) := by exact_mod_cast hvlo.trans (abs_le.mp hab).2
      omega
    refine ⟨g, gh, ?_⟩
    intro z hz ht
    have hzS : lin c d z ∈ S := ⟨z, ⟨hz, ht⟩, rfl⟩
    constructor
    · by_contra! h
      exact avoid g (scv.ordConnected.out hzS hv ⟨h,hvlo⟩)
    · by_contra! h
      apply avoid (g+1)
      push_cast
      exact scv.ordConnected.out hv hzS ⟨hvhi.le,h⟩
  · exact ⟨0, by simp, fun z hz ht => (hn ⟨_,z,⟨hz,ht⟩,rfl⟩).elim⟩

def mix (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)

theorem mix_mem {K : Set (ℝ × ℝ)} (cv : Convex ℝ K) {p q : ℝ × ℝ}
    (hp : p ∈ K) (hq : q ∈ K) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : mix p q t ∈ K :=
  cv hp hq (by linarith : 0 ≤ 1-t) ht (by ring)

theorem between_mix {a b v : ℝ} (h : a < b) (hlo : a ≤ v) (hhi : v ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*a+t*b = v := by
  refine ⟨(v-a)/(b-a), div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem obstruct {K : Set (ℝ × ℝ)} (cv : Convex ℝ K)
    (free : ¬ ∃ x y : ℤ, ((x : ℝ),(y : ℝ)) ∈ K)
    {a h y : ℝ} (hp : (a,y) ∈ K) (hq : (a+h,y) ∈ K)
    {u v : ℝ × ℝ} (hu : u ∈ K) (hv : v ∈ K) (w : 3 ≤ v.2-u.2) : h < 3/2 := by
  by_contra! big
  let Y := ⌈(2*y+u.2)/3⌉
  have yl := Int.le_ceil ((2*y+u.2)/3)
  have yh := Int.ceil_lt_add_one ((2*y+u.2)/3)
  obtain ⟨t,ht,ht',et⟩ := between_mix (a:=u.2) (b:=v.2) (v:=3*Y-2*y)
    (by linarith) (by dsimp [Y]; linarith) (by dsimp [Y]; linarith)
  let z := mix u v t
  have hz : z ∈ K := mix_mem cv hu hv ht ht'
  let X := ⌈(2*a+z.1)/3⌉
  have xl := Int.le_ceil ((2*a+z.1)/3)
  have xh := Int.ceil_lt_add_one ((2*a+z.1)/3)
  obtain ⟨s,hs,hs',es⟩ := between_mix (a:=a) (b:=a+h) (v:=(3*X-z.1)/2)
    (by linarith) (by dsimp [X]; linarith) (by dsimp [X]; linarith)
  apply free
  refine ⟨X,Y,?_⟩
  have hm := mix_mem cv (mix_mem cv hp hq hs hs') hz (t:=1/3) (by norm_num) (by norm_num)
  convert hm using 1
  apply Prod.ext
  · change (X:ℝ) = (1-1/3)*((1-s)*a+s*(a+h))+(1/3)*z.1
    linarith
  · change (Y:ℝ) = (1-1/3)*((1-s)*y+s*y)+(1/3)*((1-t)*u.2+t*v.2)
    linarith

def delta (K : Set (ℝ × ℝ)) := {p : ℝ × ℝ | ∃ u ∈ K, ∃ v ∈ K, p = v-u}

theorem delta_cv {K : Set (ℝ × ℝ)} (cv : Convex ℝ K) : Convex ℝ (delta K) := by
  rintro p ⟨u, hu, v, hv, rfl⟩ q ⟨s, hs, t, ht, rfl⟩ a b ha hb hab
  refine ⟨_,cv hu hs ha hb hab,_,cv hv ht ha hb hab,?_⟩
  simp only [smul_sub]
  abel

theorem stronger {K : Set (ℝ × ℝ)} (cv : Convex ℝ K) {h : ℝ} (pos : 0 < h)
    (hplus : (h,0) ∈ delta K) (hminus : (-h,0) ∈ delta K)
    {v : ℝ × ℝ} (hv : v ∈ delta K) (wide : 2*h < v.2) :
    ∃ (m : ℤ) (H : ℝ), h < H ∧ ((m:ℝ)*H,H) ∈ delta K := by
  let m := round (v.1 / v.2)
  have hr := abs_sub_round (v.1/v.2)
  have hp : 0 < v.2 := by linarith
  let H := 2*h*v.2/(v.2+2*h)
  have eqH : H * (v.2+2*h) = 2*h*v.2 := by
    dsimp [H]
    exact div_mul_cancel₀ _ (by positivity)
  have hl : h < H := by
    apply (lt_div_iff₀ (by linarith : 0 < v.2+2*h)).mpr
    nlinarith [mul_pos pos (sub_pos.mpr wide)]
  have hu : H < v.2 := by
    apply (div_lt_iff₀ (by linarith : 0 < v.2+2*h)).mpr
    nlinarith [sq_pos_of_pos hp]
  let t := H/v.2
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  have ht' : t < 1 := (div_lt_one hp).mpr hu
  have te : t*v.2 = H := div_mul_cancel₀ _ hp.ne'
  have base : (1-t)*h = H/2 := by
    apply (mul_left_inj' hp.ne').mp
    nlinarith [eqH,congrArg (fun z : ℝ => z*h) te]
  have v0 := mix_mem (delta_cv cv) hminus hv ht ht'.le
  have v1 := mix_mem (delta_cv cv) hplus hv ht ht'.le
  let lo := (1-t)*(-h)+t*v.1
  let hi := (1-t)*h+t*v.1
  have tv : t*v.1 = H*(v.1/v.2) := by dsimp [t]; ring
  have hh : 0 ≤ H := by linarith
  have hh' : |v.1/v.2-(m:ℝ)| ≤ 1/2 := hr
  obtain ⟨hlow,hhigh⟩ := abs_le.mp hh'
  obtain ⟨s,hs,hs',es⟩ := between_mix (a:=lo) (b:=hi) (v:=(m:ℝ)*H)
    (by dsimp [lo,hi]; linarith) (by dsimp [lo]; rw [tv]; nlinarith [mul_le_mul_of_nonneg_left hhigh hh])
    (by dsimp [hi]; rw [tv]; nlinarith [mul_le_mul_of_nonneg_left hlow hh])
  refine ⟨m,H,hl,?_⟩
  convert mix_mem (delta_cv cv) v0 v1 hs hs' using 1
  apply Prod.ext
  · exact es.symm
  · change H = (1-s)*((1-t)*0+t*v.2)+s*((1-t)*0+t*v.2)
    rw [te]; ring

def prim (a b : ℤ) := ∃ c d : ℤ, a*d-b*c=1
def ray (a b : ℤ) (t : ℝ) : ℝ × ℝ := (t*a,t*b)

theorem max_ray {K : Set (ℝ × ℝ)} (cp : IsCompact K) {e : ℝ} (ep : 0 < e)
    (seed : ray 1 0 e ∈ delta K) :
    ∃ a b : ℤ, ∃ h : ℝ, prim a b ∧ 0 < h ∧ ray a b h ∈ delta K ∧
      ∀ i j : ℤ, prim i j → ∀ r : ℝ, ray i j r ∈ delta K → r ≤ h := by
  classical
  have dcp : IsCompact (delta K) := by
    convert (cp.prod cp).image (continuous_snd.sub continuous_fst) using 1
    ext p
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      exact ⟨(u,v),⟨hu,hv⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      exact ⟨u,hu,v,hv,rfl⟩
  obtain ⟨z,_,hmax⟩ := dcp.exists_isMaxOn ⟨_,seed⟩ continuous_norm.continuousOn
  let R := ‖z‖+1
  have bd (w) (hw : w ∈ delta K) : ‖w‖ ≤ R := by have hh : ‖w‖ ≤ ‖z‖ := hmax hw; dsimp [R]; linarith
  let A : ℤ := ⌈R/e⌉
  let F := ((Finset.Icc (-A) A) ×ˢ (Finset.Icc (-A) A)).filter (fun p => prim p.1 p.2)
  let fld := fun p : ℤ × ℤ => (ray p.1 p.2) ⁻¹' delta K
  let U := ⋃ p ∈ (F : Set (ℤ × ℤ)), fld p
  have compact : IsCompact (Set.Icc e R ∩ U) := by
    apply isCompact_Icc.inter_right
    apply F.finite_toSet.isClosed_biUnion
    intro p hp
    apply dcp.isClosed.preimage
    unfold ray
    fun_prop
  have belong (i j : ℤ) (pp : prim i j) (r : ℝ) (er : e ≤ r) (ok : ray i j r ∈ delta K) :
      r ∈ Set.Icc e R ∩ U := by
    have nr := bd _ ok
    change max ‖r*(i:ℝ)‖ ‖r*(j:ℝ)‖ ≤ R at nr
    rw [max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (ep.trans_le er)] at nr
    have one : (1:ℝ) ≤ |(i:ℝ)| ∨ (1:ℝ) ≤ |(j:ℝ)| := by
      rcases pp with ⟨c,d,hd⟩
      by_cases hi : i=0
      · right
        have : j ≠ 0 := by rintro rfl; simp [hi] at hd
        exact_mod_cast (show (1:ℤ) ≤ |j| by have := abs_pos.mpr this; omega)
      · left; exact_mod_cast (show (1:ℤ) ≤ |i| by have := abs_pos.mpr hi; omega)
    have ri : r ≤ R := by
      rcases one with hi|hj
      · nlinarith [mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hi)]
      · nlinarith [mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hj)]
    have co (x : ℤ) (hx : r*|(x:ℝ)| ≤ R) : x ∈ Finset.Icc (-A) A := by
      have le : |(x:ℝ)| ≤ R/e := (le_div_iff₀ ep).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr er) (abs_nonneg (x:ℝ))])
      have : |x| ≤ A := by exact_mod_cast le.trans (Int.le_ceil _)
      exact Finset.mem_Icc.mpr (abs_le.mp this)
    refine ⟨⟨er,ri⟩, Set.mem_iUnion.mpr ⟨(i,j),Set.mem_iUnion.mpr ⟨?_,ok⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨co i nr.1, co j nr.2⟩,pp⟩
  obtain ⟨h,hh,hm⟩ := compact.exists_isMaxOn ⟨e,belong 1 0 ⟨0,1,by decide⟩ e le_rfl seed⟩ continuous_id.continuousOn
  obtain ⟨⟨a,b⟩,hp⟩ := Set.mem_iUnion.mp hh.2
  obtain ⟨hf,hv⟩ := Set.mem_iUnion.mp hp
  refine ⟨a,b,h,(Finset.mem_filter.mp hf).2,ep.trans_le hh.1.1,hv,?_⟩
  intro i j pp r hr
  by_cases er : e ≤ r
  · exact hm (belong i j pp r er hr)
  · exact (le_of_not_ge er).trans hh.1.1

def frame (a b c d : ℤ) := (form d (-c)).prod (form (-b) a)

theorem flat_core {K : Set (ℝ × ℝ)} (cv : Convex ℝ K)
    (free : ¬ ∃ x y : ℤ, ((x : ℝ),(y : ℝ)) ∈ K)
    {a b c d : ℤ} (det : a*d-b*c=1) {h : ℝ} (pos : 0 < h) (ch : ray a b h ∈ delta K)
    (maximal : ∀ i j : ℤ, prim i j → ∀ r : ℝ, ray i j r ∈ delta K → r ≤ h) :
    ∀ u ∈ K, ∀ v ∈ K, lin (-b) a v - lin (-b) a u < 3 := by
  let F := frame a b c d
  let L := F '' K
  have cvL : Convex ℝ L := cv.linear_image _
  have detR : (a:ℝ)*d - b*c = 1 := by exact_mod_cast det
  have inv (p : ℝ × ℝ) :
      (a:ℝ)*(F p).1+c*(F p).2=p.1 ∧ (b:ℝ)*(F p).1+d*(F p).2=p.2 := by
    change _*lin d (-c) p+_*lin (-b) a p=_ ∧ _*lin d (-c) p+_*lin (-b) a p=_
    unfold lin; push_cast; constructor
    · linear_combination p.1 * detR
    · linear_combination p.2 * detR
  have freeL : ¬ ∃ x y : ℤ, ((x:ℝ),(y:ℝ)) ∈ L := by
    rintro ⟨x,y,p,hp,eq⟩
    obtain ⟨h1,h2⟩ := inv p
    rw [eq] at h1 h2
    apply free
    refine ⟨a*x+c*y,b*x+d*y,?_⟩
    convert hp using 1
    exact Prod.ext (by push_cast; exact h1) (by push_cast; exact h2)
  obtain ⟨x,hx,y,hy,he⟩ := ch
  have dy : F y - F x = (h,0) := by
    rw [← map_sub, ← he]
    apply Prod.ext
    · change (d:ℝ)*(h*a)+((-c:ℤ):ℝ)*(h*b)=h
      push_cast; linear_combination h*detR
    · change ((-b:ℤ):ℝ)*(h*a)+(a:ℝ)*(h*b)=0
      push_cast; ring
  have xy1 := congrArg Prod.fst dy
  have xy2 := congrArg Prod.snd dy
  change (F y).1 - (F x).1 = h at xy1
  change (F y).2 - (F x).2 = 0 at xy2
  have hpx : F x ∈ L := ⟨x,hx,rfl⟩
  have hpy : F y ∈ L := ⟨y,hy,rfl⟩
  intro u hu v hv
  by_contra! wide
  change 3 ≤ (F v).2-(F u).2 at wide
  have small := obstruct cvL freeL (a:=(F x).1) (y:=(F x).2) hpx (h:=h)
    (by convert hpy using 1; exact Prod.ext (by dsimp; linarith) (by dsimp; linarith))
    (u:=F u) ⟨u,hu,rfl⟩ (v:=F v) ⟨v,hv,rfl⟩ wide
  obtain ⟨m,H,hh,p,qh,q,rh,eq⟩ := stronger cvL pos ⟨F x,hpx,F y,hpy,dy.symm⟩
    ⟨F y,hpy,F x,hpx,Prod.ext (by change -h=(F x).1-(F y).1; linarith) (by change 0=(F x).2-(F y).2; linarith)⟩
    (v:=F v-F u) ⟨F u,⟨u,hu,rfl⟩,F v,⟨v,hv,rfl⟩,rfl⟩ (by change 2*h < (F v).2-(F u).2; linarith)
  obtain ⟨p,hp,rfl⟩ := qh
  obtain ⟨q,hq,rfl⟩ := rh
  have h1 := congrArg Prod.fst eq
  have h2 := congrArg Prod.snd eq
  change (m:ℝ)*H=(F q).1-(F p).1 at h1
  change H=(F q).2-(F p).2 at h2
  apply hh.not_ge (maximal (a*m+c) (b*m+d) ⟨-a,-b,by linear_combination det⟩ H ?_)
  refine ⟨p,hp,q,hq,Prod.ext ?_ ?_⟩
  · change H*((a*m+c:ℤ):ℝ)=q.1-p.1
    push_cast
    linear_combination (inv q).1 - (inv p).1 + a*h1 + c*h2
  · change H*((b*m+d:ℤ):ℝ)=q.2-p.2
    push_cast
    linear_combination (inv q).2 - (inv p).2 + b*h1 + d*h2

def narrow (K : Set (ℝ × ℝ)) (a b : ℤ) :=
  ∀ u ∈ K, ∀ v ∈ K, |lin a b v - lin a b u| < 3

theorem flat {K : Set (ℝ × ℝ)} (cp : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (free : ¬ ∃ x y : ℤ, ((x : ℝ),(y : ℝ)) ∈ K) : ∃ a b : ℤ, prim a b ∧ narrow K a b := by
  let Z := Set.range ((↑) : ℤ → ℝ)
  have closed : IsClosed (Z ×ˢ Z) := Real.isClosed_range_intCast.prod Real.isClosed_range_intCast
  obtain ⟨e,ep,es⟩ := cp.exists_cthickening_subset_open closed.isOpen_compl (by
    rintro ⟨x,y⟩ hp ⟨⟨i, rfl⟩,⟨j,rfl⟩⟩; exact free ⟨i,j,hp⟩)
  let L := Metric.cthickening e K
  have incl : K ⊆ L := Metric.self_subset_cthickening _
  obtain ⟨x,hx⟩ := ne
  have ray0 : ray 1 0 e ∈ delta L := by
    refine ⟨x,incl hx,(x.1+e,x.2),Metric.closedBall_subset_cthickening hx _ ?_,?_⟩
    · simp [Metric.mem_closedBall,Prod.dist_eq,abs_of_pos ep,ep.le]
    · ext <;> simp [ray]
  obtain ⟨a,b,h,⟨c,d,det⟩,hp,hs,hm⟩ := max_ray (cp.cthickening (r:=e)) ep ray0
  have fl : ¬ ∃ i j : ℤ, ((i : ℝ),(j : ℝ)) ∈ L := by
    rintro ⟨i,j,hij⟩; exact es hij ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  have width := flat_core (cv.cthickening e) fl det hp hs hm
  refine ⟨-b,a,⟨-d,c,by linear_combination det⟩,?_⟩
  intro u hu v hv
  exact abs_lt.mpr ⟨by linarith [width v (incl hv) u (incl hu)],width u (incl hu) v (incl hv)⟩

def boxed (N : ℕ) (K : Set (ℝ × ℝ)) := ∀ z ∈ K, 0 ≤ z.1 ∧ z.1 ≤ N ∧ 0 ≤ z.2 ∧ z.2 ≤ N

theorem reduce_large {N : ℕ} {K : Set (ℝ × ℝ)} (box : boxed N K)
    {a b : ℤ} (big : (4*(N+1):ℝ) < |(a:ℝ)|) (small : |(b:ℝ)| ≤ |(a:ℝ)|)
    (width : narrow K a b) :
    ∃ i j : ℤ, i ≠ 0 ∧ i.natAbs ≤ 4*(N+1) ∧ j.natAbs ≤ 4*(N+1) ∧ narrow K i j := by
  have an : (a:ℝ) ≠ 0 := by rintro h; rw [h,abs_zero] at big; linarith [Nat.cast_nonneg (α:=ℝ) N]
  obtain ⟨p,q,qpos,qle,err⟩ := Real.exists_int_int_abs_mul_sub_le ((b:ℝ)/a) (Nat.succ_pos N)
  have qr : 0 < (q:ℝ) := by exact_mod_cast qpos
  have qbd : (q:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast qle
  have eqerr : |(q:ℝ)*((b:ℝ)/a)-p| ≤ 1/((N:ℝ)+2) := by convert err using 1; push_cast; ring_nf
  have unit : |(b:ℝ)/a| ≤ 1 := by rw [abs_div, div_le_one (abs_pos.mpr an)]; exact small
  have err1 : |(q:ℝ)*((b:ℝ)/a)-p| ≤ 1 := eqerr.trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N]))
  have pb : |(p:ℝ)| ≤ (N:ℝ)+2 := by
    have eq : (p:ℝ) = (q:ℝ)*((b:ℝ)/a) - (q*((b:ℝ)/a)-p) := by ring
    calc
      _ = _ := congrArg abs eq
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by rw [abs_mul,abs_of_pos qr]; nlinarith [mul_nonneg qr.le (sub_nonneg.mpr unit)]
  have natbd (x : ℤ) (hx : |(x:ℝ)| ≤ (N:ℝ)+2) : x.natAbs ≤ 4*(N+1) := by
    have : (x.natAbs:ℝ) ≤ 4*((N:ℝ)+1) := by rw [Nat.cast_natAbs,Int.cast_abs]; linarith
    exact_mod_cast this
  refine ⟨q,p,qpos.ne',natbd q (by rw [abs_of_pos qr]; linarith),natbd p pb,?_⟩
  intro u hu v hv
  let dx := v.1-u.1
  let dy := v.2-u.2
  have w : |(a:ℝ)*dx+(b:ℝ)*dy| < 3 := by
    convert width u hu v hv using 2; dsimp [dx,dy,lin]; ring
  have dyb : |dy| ≤ (N:ℝ) := by
    obtain ⟨_,_,yu,yu'⟩ := box _ hu
    obtain ⟨_,_,yv,yv'⟩ := box _ hv
    exact abs_le.mpr ⟨by dsimp [dy]; linarith,by dsimp [dy]; linarith⟩
  have frac : |(q:ℝ)/a| ≤ 1/4 := by
    rw [abs_div,abs_of_pos qr,div_le_iff₀ (abs_pos.mpr an)]; linarith
  have fr2 : (1/((N:ℝ)+2))*(N:ℝ) ≤ 1 := by
    rw [one_div_mul_eq_div,div_le_one (by positivity)]; linarith
  have eq : lin q p v - lin q p u =
      ((q:ℝ)/a)*(a*dx+b*dy) - (q*((b:ℝ)/a)-p)*dy := by
    dsimp [lin,dx,dy]; field_simp; ring
  rw [eq]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ (1/4 : ℝ)*3 + (1/((N:ℝ)+2))*N := by
      rw [abs_mul,abs_mul]; gcongr
    _ < 3 := by linarith

theorem swap_width {K : Set (ℝ × ℝ)} {a b : ℤ} :
    narrow (Prod.swap '' K) b a ↔ narrow K a b := by
  constructor
  · intro H p hp q hq
    simpa [lin,add_comm] using H p.swap ⟨p,hp,rfl⟩ q.swap ⟨q,hq,rfl⟩
  · rintro H _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    simpa [lin,add_comm] using H p hp q hq

theorem small_row {K : Set (ℝ × ℝ)} {N : ℕ} (box : boxed N K)
    {a b : ℤ} (pp : prim a b) (w : narrow K a b) :
    ∃ i j : ℤ, (i ≠ 0 ∨ j ≠ 0) ∧ i.natAbs ≤ 4*(N+1) ∧ j.natAbs ≤ 4*(N+1) ∧ narrow K i j := by
  have lift (i : ℤ) : i.natAbs ≤ 4*(N+1) ↔ |(i:ℝ)| ≤ 4*((N:ℝ)+1) := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs]; norm_cast
  by_cases ha : |(a:ℝ)| ≤ 4*((N:ℝ)+1)
  · by_cases hb : |(b:ℝ)| ≤ 4*((N:ℝ)+1)
    · refine ⟨a,b,?_,(lift a).mpr ha,(lift b).mpr hb,w⟩
      obtain ⟨c,d,h⟩ := pp
      by_contra! hz
      simp [hz.1,hz.2] at h
    · obtain ⟨i,j,hi,h1,h2,hw⟩ := reduce_large (K:=Prod.swap '' K) (N:=N)
        (by rintro _ ⟨z,hz,rfl⟩; obtain ⟨h1,h2,h3,h4⟩ := box z hz; exact ⟨h3,h4,h1,h2⟩)
        (lt_of_not_ge hb) (ha.trans (le_of_not_ge hb)) (swap_width.mpr w)
      exact ⟨j,i,Or.inr hi,h2,h1,swap_width.mp hw⟩
  · rcases le_total |(b:ℝ)| |(a:ℝ)| with h|h
    · obtain ⟨i,j,hi,h1,h2,hw⟩ := reduce_large box (lt_of_not_ge ha) h w
      exact ⟨i,j,Or.inl hi,h1,h2,hw⟩
    · obtain ⟨i,j,hi,h1,h2,hw⟩ := reduce_large (K:=Prod.swap '' K) (N:=N)
        (by rintro _ ⟨z,hz,rfl⟩; obtain ⟨h1,h2,h3,h4⟩ := box z hz; exact ⟨h3,h4,h1,h2⟩)
        ((lt_of_not_ge ha).trans_le h) h (swap_width.mpr w)
      exact ⟨j,i,Or.inr hi,h2,h1,swap_width.mp hw⟩

theorem primitive_reduce {B : ℕ} {a b : ℤ} {K : Set (ℝ × ℝ)}
    (nz : a ≠ 0 ∨ b ≠ 0) (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B) (w : narrow K a b) :
    ∃ i j : ℤ, prim i j ∧ i.natAbs ≤ B ∧ j.natAbs ≤ B ∧ narrow K i j := by
  have hg : 0 < a.gcd b := nz.elim (Int.gcd_pos_of_ne_zero_left b) (Int.gcd_pos_of_ne_zero_right a)
  obtain ⟨g,i,j,hg',cop,ea,eb⟩ := Int.exists_gcd_one' hg
  obtain ⟨u,v,hv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr cop
  have gr : (1:ℝ) ≤ g := by exact_mod_cast hg'
  subst a; subst b
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at ha hb
  refine ⟨i,j,⟨-v,u,by linear_combination hv⟩,(Nat.le_mul_of_pos_right _ hg').trans ha,
    (Nat.le_mul_of_pos_right _ hg').trans hb,?_⟩
  intro x hx y hy
  have ww := w x hx y hy
  have eq : lin (i*(g:ℤ)) (j*(g:ℤ)) y - lin (i*(g:ℤ)) (j*(g:ℤ)) x =
      (g:ℝ)*(lin i j y - lin i j x) := by unfold lin; push_cast; ring
  rw [eq,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ g)] at ww
  nlinarith [mul_nonneg (sub_nonneg.mpr gr) (abs_nonneg (lin i j y-lin i j x))]

theorem bounded_completion {B : ℕ} (bp : 1 ≤ B) {a b : ℤ} (pp : prim a b)
    (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B) :
    ∃ c d : ℤ, a*d-b*c=1 ∧ c.natAbs ≤ B ∧ d.natAbs ≤ B := by
  obtain ⟨c,d,det⟩ := pp
  by_cases h : b=0
  · subst b
    simp only [zero_mul,sub_zero] at det
    refine ⟨0,d,by simpa using det,by simp,?_⟩
    have hm := congrArg Int.natAbs det
    simp only [Int.natAbs_mul,Int.natAbs_one] at hm
    have hd : d.natAbs = 1 := by simpa using (Nat.dvd_one.mp (show d.natAbs ∣ 1 from ⟨a.natAbs, by simpa [Nat.mul_comm] using hm.symm⟩))
    simpa [hd] using bp
  · let s := d%b
    let t := c-a*(d/b)
    have expr := Int.emod_add_mul_ediv d b
    have det' : a*s-b*t=1 := by
      dsimp [s,t]
      linear_combination det + a*expr
    have sn : 0 ≤ s := Int.emod_nonneg _ h
    have sb : s < |b| := Int.emod_lt_abs _ h
    have babs : |b| ≤ (B:ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb
    have sbb : s.natAbs ≤ B := by
      have hh : |s| ≤ (B:ℤ) := by rw [abs_of_nonneg sn]; omega
      rw [Int.abs_eq_natAbs] at hh; exact_mod_cast hh
    refine ⟨t,s,det',?_,sbb⟩
    have te : b*t=a*s-1 := by linarith
    have bd : |b| * |t| ≤ |a| * s+1 := by
      rw [← abs_mul,te]
      simpa [abs_mul,abs_of_nonneg sn] using abs_sub (a*s) (1:ℤ)
    have az : |a| ≤ (B:ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast ha
    have bz := abs_pos.mpr h
    have : |b| * |t| ≤ |b| * (B:ℤ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr az) sn, mul_nonneg (show (0:ℤ) ≤ B by positivity) (show 0 ≤ |b|-s-1 by omega)]
    have := (le_of_mul_le_mul_left this (by omega : 0 < |b|))
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this

theorem box_lin {K : Set (ℝ × ℝ)} {N B : ℕ} (box : boxed N K) {a b : ℤ}
    (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B) {z : ℝ × ℝ} (hz : z ∈ K) :
    |lin a b z| ≤ ((2*N*B:ℕ):ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := box _ hz
  have co (i : ℤ) (hn : i.natAbs ≤ B) : |(i:ℝ)| ≤ B := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hn
  have h := abs_add_le ((a:ℝ)*z.1) ((b:ℝ)*z.2)
  rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h3] at h
  unfold lin
  push_cast
  linarith [mul_le_mul (co a ha) h2 h1 (by positivity : (0:ℝ) ≤ B),
    mul_le_mul (co b hb) h4 h3 (by positivity : (0:ℝ) ≤ B)]

end PEqualNP.Outside.L_lib_2698_aux

open PEqualNP.Outside.L_lib_2698_aux

theorem PEqualNP.Outside.L_lib_2698 : ∀ (N : Nat) (K : Set (ℝ × ℝ)), IsCompact K → Convex ℝ K →
 (∀ z ∈ K, 0 ≤ z.1 ∧ z.1 ≤ N ∧ 0 ≤ z.2 ∧ z.2 ≤ N) →
 ((¬ ∃ x y : ℤ, ((x : ℝ), (y : ℝ)) ∈ K) ↔
 ∃ a b c d k : ℤ, ∃ g : Fin 3 → ℤ,
   let B := 4*(N+1)
   let T := 2*N*B+2
   a*d-b*c = 1 ∧ a.natAbs ≤ B ∧ b.natAbs ≤ B ∧ c.natAbs ≤ B ∧ d.natAbs ≤ B ∧
   k.natAbs ≤ T ∧ (∀ j, (g j).natAbs ≤ T) ∧
   ∀ z ∈ K, let u := (a : ℝ)*z.1+(b : ℝ)*z.2
            let v := (c : ℝ)*z.1+(d : ℝ)*z.2
            (k : ℝ)-1 < u ∧ u < (k : ℝ)+3 ∧
              ∀ j : Fin 3, u = (k : ℝ)+(j.val : ℝ) →
                (g j : ℝ) < v ∧ v < (g j : ℝ)+1) := by
  intro N K cp cv box
  constructor
  · intro free
    by_cases ne : K.Nonempty
    · obtain ⟨a,b,pp,w⟩ := flat cp cv ne free
      obtain ⟨i,j,nz,ib,jb,w'⟩ := small_row box pp w
      obtain ⟨i,j,pp,ib,jb,w'⟩ := primitive_reduce nz ib jb w'
      obtain ⟨c,d,det,cb,db⟩ := bounded_completion (by omega) pp ib jb
      let B := 4*(N+1)
      let T := 2*N*B+2
      have con : Continuous (lin i j) := by unfold lin; fun_prop
      obtain ⟨p,hp,hmin⟩ := cp.exists_isMinOn ne con.continuousOn
      let k := ⌈lin i j p⌉
      have klo := Int.le_ceil (lin i j p)
      have khi := Int.ceil_lt_add_one (lin i j p)
      have kb : k.natAbs ≤ T := by
        have h0 := abs_le.mp (box_lin box ib jb hp)
        have lu : k ≤ ((2*N*B:ℕ):ℤ) := Int.ceil_le.mpr (by simpa only [Int.cast_natCast] using h0.2)
        have ll : -((2*N*B:ℕ):ℤ) ≤ k := by
          exact_mod_cast h0.1.trans klo
        dsimp [T]; omega
      have vc (z) (hz : z ∈ K) : |lin c d z| ≤ (T:ℝ) := by
        have := box_lin box cb db hz
        dsimp only [T]; rw [Nat.cast_add,Nat.cast_ofNat]
        linarith only [this]
      choose g hg gs using fun (s : Fin 3) => slice_gap cv free det (k+s.val) T vc
      refine ⟨i,j,c,d,k,g,det,ib,jb,cb,db,kb,hg,?_⟩
      intro z hz
      have low : lin i j p ≤ lin i j z := hmin hz
      have high := (abs_lt.mp (w' p hp z hz)).2
      change (k:ℝ)-1 < lin i j z ∧ lin i j z < (k:ℝ)+3 ∧ _
      refine ⟨by dsimp [k]; linarith,by dsimp [k]; linarith,?_⟩
      intro s hs
      apply gs s z hz
      push_cast
      exact hs
    · refine ⟨1,0,0,1,0,fun _ => 0,by decide,by simp; omega,by simp,by simp,by simp; omega,by simp,by simp,?_⟩
      exact fun z hz => (ne ⟨z,hz⟩).elim
  · rintro ⟨a,b,c,d,k,g,_,_,_,_,_,_,_,h⟩
    exact sound h
